import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import PiTower.Verified.Round8S2U2EffectiveBounds
import PiTower.Verified.Round8Height2SuperRootTranscendence
import PiTower.Verified.Round8ElementaryEMeasure
import PiTower.Verified.Round8BivariateGelfondResultant
import PiTower.Verified.SiegelAndSubharmonicBounds
import PiTower.Verified.TijdemanZeroEstimate

/-!
# Unconditional Effective Two-Logarithm Cubic Lower Bound (`HasTwoLogCubicBound`) &
# Super-Liouville Exclusion for `s_2` (`x^x = 2`) and Every Transcendental `superRoot2 N`

Wave 11 Track B (`W11-B1`).

Proves unconditionally in Lean 4 (complete proofs, standard axioms `{propext, Classical.choice, Quot.sound}` only):
1. **Section 1 — Elementary Rolle Real-Zero Bound (`rolle_real_exp_sum_zero_count_le`):**
   Pure real exponential sum `∑ j : Fin M, c j * Real.exp (ω j * x)` with injective `ω` and some `c j ≠ 0`
   has at most `M - 1` real zeros.
2. **Section 2 — Elementary `G_m^2` Multiplicity Zero Estimate (`gm2_deriv_zero_count_le`):**
   Using UFD factorization on `Polynomial (Polynomial ℤ)`, Sylvester resultant `resY`, and Rolle's theorem,
   for coprime `w₁, w₂ ≥ 1` and `degX P < L₁ ≤ w₂`, `degY P < L₂` with injective frequencies
   `i * log α + j * log β`, `P` cannot vanish along `w₁ X ∂_X + w₂ Y ∂_Y` to order `T₁` at all
   `((α^s, β^s))` (`s < S₁`) when `3 * L₁ * L₂ ≤ S₁ * T₁`.
3. **Section 3 — Unconditional `HasTwoLogCubicBound N C` (`∀ N ≥ 2`):**
   Sharp approximate multiplicity Schwarz (`approx_schwarz_interpolation_bound_mult_sharp`) +
   Baker–Gel'fond–Rolle proof of `exists_hasTwoLogCubicBound`.
4. **Section 4 — Unconditional Super-Liouville Exclusion & O3 Controls:**
   `unconditional_superRoot2_super_liouville_exclusion`, `unconditional_s2_super_liouville_exclusion`,
   `unconditional_s2_not_super_liouville`, plus O3 controls.
-/

namespace PiTower.Round8EffectiveTwoLogAndS2SuperLiouville

open scoped Polynomial BigOperators Real Nat
open Polynomial Complex Finset Metric
open PiTower.Round8Height2SuperRootTranscendence
open PiTower.Round8S2U2EffectiveBounds
open PiTower.Round8ElementaryEMeasure
open PiTower.Round8BivariateGelfondResultant
open PiTower.SiegelAndSubharmonicBounds
open PiTower.TijdemanZeroEstimate

/-! ## Section 1: Elementary Rolle Real-Zero Bound for Real Exponential Sums -/

theorem rolle_real_exp_sum_finset_lt {ι : Type*} (s : Finset ι) (c ω : ι → ℝ)
    (hω : Set.InjOn ω (s : Set ι)) (hc : ∃ j ∈ s, c j ≠ 0)
    (Z : Finset ℝ) (hZ : ∀ x ∈ Z, ∑ j ∈ s, c j * Real.exp (ω j * x) = 0) :
    Z.card < s.card := by
  classical
  induction s using Finset.induction_on generalizing c ω Z with
  | empty =>
    rcases hc with ⟨j, hj, _⟩
    exact absurd hj (Finset.notMem_empty j)
  | @insert a t hat ih =>
    have hcard_ins : (insert a t).card = t.card + 1 := Finset.card_insert_of_notMem hat
    by_cases hca : c a = 0
    · have hc_t : ∃ j ∈ t, c j ≠ 0 := by
        rcases hc with ⟨j, hj, hcj⟩
        rcases Finset.mem_insert.mp hj with rfl | hjt
        · exact absurd hca hcj
        · exact ⟨j, hjt, hcj⟩
      have hω_t : Set.InjOn ω (t : Set ι) :=
        hω.mono (Finset.coe_subset.mpr (Finset.subset_insert a t))
      have hZ_t : ∀ x ∈ Z, ∑ j ∈ t, c j * Real.exp (ω j * x) = 0 := by
        intro x hx
        have hx0 := hZ x hx
        rw [Finset.sum_insert hat, hca, zero_mul, zero_add] at hx0
        exact hx0
      have hlt := ih c ω hω_t hc_t Z hZ_t
      omega
    · by_cases hct : ∀ j ∈ t, c j = 0
      · have hZ_empty : Z = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          have hx0 := hZ x hx
          rw [Finset.sum_insert hat] at hx0
          have hsum_t : ∑ j ∈ t, c j * Real.exp (ω j * x) = 0 :=
            Finset.sum_eq_zero fun j hj => by rw [hct j hj, zero_mul]
          rw [hsum_t, add_zero] at hx0
          exact (mul_ne_zero hca (Real.exp_ne_zero _)) hx0
        rw [hZ_empty, Finset.card_empty, hcard_ins]
        omega
      · push Not at hct
        rcases hct with ⟨j₀, hj₀, hcj₀⟩
        have ht_ne : t.Nonempty := ⟨j₀, hj₀⟩
        by_cases hZ1 : Z.card ≤ 1
        · have ht_pos : 1 ≤ t.card := Finset.Nonempty.card_pos ht_ne
          rw [hcard_ins]
          omega
        · have hZ2 : 2 ≤ Z.card := by omega
          let G : ℝ → ℝ := fun x => c a + ∑ j ∈ t, c j * Real.exp ((ω j - ω a) * x)
          let G' : ℝ → ℝ := fun x =>
            ∑ j ∈ t, (c j * (ω j - ω a)) * Real.exp ((ω j - ω a) * x)
          have hG_eq : ∀ x : ℝ,
              G x = Real.exp (-(ω a * x)) * ∑ j ∈ insert a t, c j * Real.exp (ω j * x) := by
            intro x
            rw [Finset.sum_insert hat, mul_add, Finset.mul_sum]
            have h1 : Real.exp (-(ω a * x)) * (c a * Real.exp (ω a * x)) = c a := by
              calc Real.exp (-(ω a * x)) * (c a * Real.exp (ω a * x))
                  = c a * (Real.exp (-(ω a * x)) * Real.exp (ω a * x)) := by ring
                _ = c a * Real.exp (-(ω a * x) + ω a * x) := by rw [← Real.exp_add]
                _ = c a := by simp
            rw [h1]
            refine congrArg (fun u : ℝ => c a + u) (Finset.sum_congr rfl fun j _ => ?_)
            calc c j * Real.exp ((ω j - ω a) * x)
                = c j * Real.exp (-(ω a * x) + ω j * x) := by congr 2; ring
              _ = c j * (Real.exp (-(ω a * x)) * Real.exp (ω j * x)) := by rw [Real.exp_add]
              _ = Real.exp (-(ω a * x)) * (c j * Real.exp (ω j * x)) := by ring
          have hGZ : ∀ x ∈ Z, G x = 0 := fun x hx => by rw [hG_eq x, hZ x hx, mul_zero]
          have hderivG : ∀ x : ℝ, HasDerivAt G (G' x) x := by
            intro x
            have hsum_d : HasDerivAt (fun y : ℝ => ∑ j ∈ t, c j * Real.exp ((ω j - ω a) * y)) (G' x) x := by
              refine HasDerivAt.fun_sum fun j _ => ?_
              have hlin : HasDerivAt (fun y : ℝ => (ω j - ω a) * y) (ω j - ω a) x := by
                simpa using (hasDerivAt_id x).const_mul (ω j - ω a)
              have hexp := (Real.hasDerivAt_exp ((ω j - ω a) * x)).comp x hlin
              exact (hexp.const_mul (c j)).congr_deriv (by ring)
            have htot := (hasDerivAt_const x (c a)).add hsum_d
            exact htot.congr_deriv (zero_add _)
          let e : Fin Z.card ↪o ℝ := Z.orderEmbOfFin rfl
          have he_mem : ∀ k : Fin Z.card, e k ∈ Z := fun k => Finset.orderEmbOfFin_mem Z rfl k
          have hrolle : ∀ i : Fin (Z.card - 1),
              ∃ y : ℝ, e ⟨i.1, by omega⟩ < y ∧ y < e ⟨i.1 + 1, by omega⟩ ∧ G' y = 0 := by
            intro i
            let k₀ : Fin Z.card := ⟨i.1, by omega⟩
            let k₁ : Fin Z.card := ⟨i.1 + 1, by omega⟩
            have hk_lt : k₀ < k₁ := by simp [k₀, k₁]
            have he_lt : e k₀ < e k₁ := e.strictMono hk_lt
            have hcont : ContinuousOn G (Set.Icc (e k₀) (e k₁)) :=
              fun y _ => (hderivG y).continuousAt.continuousWithinAt
            have heq0 : G (e k₀) = G (e k₁) := by
              rw [hGZ (e k₀) (he_mem k₀), hGZ (e k₁) (he_mem k₁)]
            obtain ⟨y, hy_mem, hy_deriv⟩ := exists_deriv_eq_zero he_lt hcont heq0
            refine ⟨y, hy_mem.1, hy_mem.2, ?_⟩
            rw [← (hderivG y).deriv]
            exact hy_deriv
          choose y hy_lo hy_hi hy_zero using hrolle
          have hy_mono : StrictMono y := by
            intro i j hij
            have hi1_le_j : (⟨i.1 + 1, by omega⟩ : Fin Z.card) ≤ ⟨j.1, by omega⟩ := by
              change i.1 + 1 ≤ j.1
              exact hij
            have he_le : e ⟨i.1 + 1, by omega⟩ ≤ e ⟨j.1, by omega⟩ := e.monotone hi1_le_j
            exact lt_of_lt_of_le (hy_hi i) (le_trans he_le (hy_lo j).le)
          let Z' : Finset ℝ := Finset.univ.image y
          have hZ'_card : Z'.card = Z.card - 1 := by
            rw [Finset.card_image_of_injective _ hy_mono.injective, Finset.card_univ, Fintype.card_fin]
          have hω'_inj : Set.InjOn (fun j => ω j - ω a) (t : Set ι) := by
            intro x hx y hy hxy
            have hx_ins : x ∈ ((insert a t : Finset ι) : Set ι) :=
              Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hx))
            have hy_ins : y ∈ ((insert a t : Finset ι) : Set ι) :=
              Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hy))
            exact hω hx_ins hy_ins (sub_left_injective hxy)
          have hc'_ne : ∃ j ∈ t, c j * (ω j - ω a) ≠ 0 := by
            refine ⟨j₀, hj₀, mul_ne_zero hcj₀ ?_⟩
            intro hsub
            have hω_eq : ω j₀ = ω a := sub_eq_zero.mp hsub
            have hj₀_eq_a : j₀ = a :=
              hω (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hj₀))
                (Finset.mem_coe.mpr (Finset.mem_insert_self a t)) hω_eq
            exact hat (hj₀_eq_a ▸ hj₀)
          have hZ'_zero : ∀ z ∈ Z', ∑ j ∈ t, (c j * (ω j - ω a)) * Real.exp ((ω j - ω a) * z) = 0 := by
            intro z hz
            rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
            exact hy_zero i
          have hih := ih (fun j => c j * (ω j - ω a)) (fun j => ω j - ω a) hω'_inj hc'_ne Z' hZ'_zero
          rw [hZ'_card] at hih
          rw [hcard_ins]
          omega

theorem rolle_real_exp_sum_zero_count_lt {M : ℕ} (c ω : Fin M → ℝ)
    (hω : Function.Injective ω) (hc : ∃ j : Fin M, c j ≠ 0)
    (Z : Finset ℝ) (hZ : ∀ x ∈ Z, ∑ j : Fin M, c j * Real.exp (ω j * x) = 0) :
    Z.card < M := by
  have hlt := rolle_real_exp_sum_finset_lt Finset.univ c ω (hω.injOn)
    (let ⟨j, hj⟩ := hc; ⟨j, Finset.mem_univ j, hj⟩) Z hZ
  simpa using hlt

theorem rolle_real_exp_sum_zero_count_le {M : ℕ} (c ω : Fin M → ℝ)
    (hω : Function.Injective ω) (hc : ∃ j : Fin M, c j ≠ 0)
    (Z : Finset ℝ) (hZ : ∀ x ∈ Z, ∑ j : Fin M, c j * Real.exp (ω j * x) = 0) :
    Z.card ≤ M - 1 :=
  Nat.le_pred_of_lt (rolle_real_exp_sum_zero_count_lt c ω hω hc Z hZ)


/-! ## Section 2: Elementary `G_m^2` Multiplicity Zero Estimate (`gm2_deriv_zero_count_le`) -/

noncomputable def xEulerDeriv (w₁ : ℕ) (p : Polynomial ℤ) : Polynomial ℤ :=
  Polynomial.C (w₁ : ℤ) * Polynomial.X * p.derivative

noncomputable def eulerDeriv (w₁ w₂ : ℕ) (P : Polynomial (Polynomial ℤ)) : Polynomial (Polynomial ℤ) :=
  ∑ j ∈ P.support,
    Polynomial.C (xEulerDeriv w₁ (P.coeff j) + Polynomial.C ((w₂ * j : ℕ) : ℤ) * P.coeff j) *
      Polynomial.X ^ j

theorem coeff_xEulerDeriv (w₁ : ℕ) (p : Polynomial ℤ) (i : ℕ) :
    (xEulerDeriv w₁ p).coeff i = ((w₁ * i : ℕ) : ℤ) * p.coeff i := by
  unfold xEulerDeriv
  rw [mul_assoc, Polynomial.coeff_C_mul]
  cases i with
  | zero => simp
  | succ k =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
    push_cast
    ring

theorem coeff_coeff_eulerDeriv (w₁ w₂ : ℕ) (P : Polynomial (Polynomial ℤ)) (j i : ℕ) :
    ((eulerDeriv w₁ w₂ P).coeff j).coeff i = ((w₁ * i + w₂ * j : ℕ) : ℤ) * ((P.coeff j).coeff i) := by
  unfold eulerDeriv
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hj : j ∈ P.support
  · rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, Polynomial.coeff_add, coeff_xEulerDeriv, Polynomial.coeff_C_mul]
      push_cast
      ring
    · intro b _ hbj
      simp [hbj.symm]
    · intro hnot
      exact absurd hj hnot
  · have hsum0 : (∑ x ∈ P.support,
        if j = x then xEulerDeriv w₁ (P.coeff x) + Polynomial.C ((w₂ * x : ℕ) : ℤ) * P.coeff x
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hne : j ≠ x := fun h => hj (h ▸ hx)
      simp [hne]
    rw [hsum0, Polynomial.coeff_zero, Polynomial.notMem_support_iff.mp hj]
    simp

theorem degX_eulerDeriv_le (w₁ w₂ : ℕ) (P : Polynomial (Polynomial ℤ)) :
    degX (eulerDeriv w₁ w₂ P) ≤ degX P := by
  refine degX_le_iff.mpr fun j => ?_
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [coeff_coeff_eulerDeriv]
  have hi_deg : (P.coeff j).natDegree < i := lt_of_le_of_lt (natDegree_coeff_le_degX P j) hi
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi_deg, mul_zero]

theorem degY_eulerDeriv_le (w₁ w₂ : ℕ) (P : Polynomial (Polynomial ℤ)) :
    degY (eulerDeriv w₁ w₂ P) ≤ degY P := by
  unfold degY
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro j hj
  ext i
  rw [coeff_coeff_eulerDeriv, Polynomial.coeff_zero]
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj, Polynomial.coeff_zero, mul_zero]

theorem coeff_coeff_iterate_eulerDeriv (w₁ w₂ : ℕ) (P : Polynomial (Polynomial ℤ))
    (t j i : ℕ) :
    (((eulerDeriv w₁ w₂)^[t] P).coeff j).coeff i =
      ((w₁ * i + w₂ * j : ℕ) : ℤ) ^ t * ((P.coeff j).coeff i) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', coeff_coeff_eulerDeriv, ih]
    ring

private theorem poly_eq_sum_range_of_natDegree_le {R : Type*} [Semiring R]
    (p : Polynomial R) {N : ℕ} (hp : p.natDegree ≤ N) :
    p = ∑ i ∈ Finset.range (N + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ i := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hp)) fun i _ hi => ?_
  have hi_gt : p.natDegree < i := by
    rw [Finset.mem_range, not_lt] at hi
    exact hi
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi_gt, map_zero, zero_mul]

private theorem evalIntHom_eq_sum_range (α : ℂ) (p : Polynomial ℤ)
    {N : ℕ} (hp : p.natDegree ≤ N) :
    evalIntHom α p = ∑ i ∈ Finset.range (N + 1), ((p.coeff i : ℤ) : ℂ) * α ^ i := by
  have hp_sum := poly_eq_sum_range_of_natDegree_le p hp
  conv_lhs => rw [hp_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [evalIntHom]

theorem bivarEval_eq_sum_range (α β : ℂ) (P : Polynomial (Polynomial ℤ))
    {N_X N_Y : ℕ} (hNX : degX P ≤ N_X) (hNY : degY P ≤ N_Y) :
    bivarEval α β P =
      ∑ j ∈ Finset.range (N_Y + 1), ∑ i ∈ Finset.range (N_X + 1),
        (((P.coeff j).coeff i : ℤ) : ℂ) * α ^ i * β ^ j := by
  have hP := poly_eq_sum_range_of_natDegree_le P hNY
  have hev : bivarEval α β P =
      ∑ j ∈ Finset.range (N_Y + 1), evalIntHom α (P.coeff j) * β ^ j := by
    conv_lhs => rw [hP]
    simp only [bivarEval, map_sum, map_mul, map_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [bivarEvalHom]
  rw [hev]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [evalIntHom_eq_sum_range α (P.coeff j) ((natDegree_coeff_le_degX P j).trans hNX),
    Finset.sum_mul]

noncomputable def evalCurve (w₁ w₂ : ℕ) (α β : ℂ) (P : Polynomial (Polynomial ℤ)) (u : ℂ) : ℂ :=
  bivarEval (α * Complex.exp ((w₁ : ℂ) * u)) (β * Complex.exp ((w₂ : ℂ) * u)) P

@[simp]
theorem evalCurve_zero_arg (w₁ w₂ : ℕ) (α β : ℂ) (P : Polynomial (Polynomial ℤ)) :
    evalCurve w₁ w₂ α β P 0 = bivarEval α β P := by
  simp [evalCurve]

theorem evalCurve_add (w₁ w₂ : ℕ) (α β : ℂ) (P Q : Polynomial (Polynomial ℤ)) (u : ℂ) :
    evalCurve w₁ w₂ α β (P + Q) u = evalCurve w₁ w₂ α β P u + evalCurve w₁ w₂ α β Q u :=
  bivarEval_add _ _ P Q

theorem evalCurve_mul (w₁ w₂ : ℕ) (α β : ℂ) (P Q : Polynomial (Polynomial ℤ)) (u : ℂ) :
    evalCurve w₁ w₂ α β (P * Q) u = evalCurve w₁ w₂ α β P u * evalCurve w₁ w₂ α β Q u :=
  bivarEval_mul _ _ P Q

theorem evalCurve_eq_sum_range (w₁ w₂ : ℕ) (α β : ℂ) (P : Polynomial (Polynomial ℤ))
    {N_X N_Y : ℕ} (hNX : degX P ≤ N_X) (hNY : degY P ≤ N_Y) (u : ℂ) :
    evalCurve w₁ w₂ α β P u =
      ∑ j ∈ Finset.range (N_Y + 1), ∑ i ∈ Finset.range (N_X + 1),
        (((P.coeff j).coeff i : ℤ) : ℂ) * α ^ i * β ^ j *
          Complex.exp (((w₁ * i + w₂ * j : ℕ) : ℂ) * u) := by
  unfold evalCurve
  rw [bivarEval_eq_sum_range _ _ P hNX hNY]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have hexp : Complex.exp ((i : ℂ) * ((w₁ : ℂ) * u)) * Complex.exp ((j : ℂ) * ((w₂ : ℂ) * u)) =
      Complex.exp (((w₁ * i + w₂ * j : ℕ) : ℂ) * u) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc (((P.coeff j).coeff i : ℤ) : ℂ) * (α ^ i * Complex.exp ((i : ℂ) * ((w₁ : ℂ) * u))) *
        (β ^ j * Complex.exp ((j : ℂ) * ((w₂ : ℂ) * u)))
      = (((P.coeff j).coeff i : ℤ) : ℂ) * α ^ i * β ^ j *
          (Complex.exp ((i : ℂ) * ((w₁ : ℂ) * u)) * Complex.exp ((j : ℂ) * ((w₂ : ℂ) * u))) := by ring
    _ = (((P.coeff j).coeff i : ℤ) : ℂ) * α ^ i * β ^ j *
          Complex.exp (((w₁ * i + w₂ * j : ℕ) : ℂ) * u) := by rw [hexp]

theorem hasDerivAt_evalCurve (w₁ w₂ : ℕ) (α β : ℂ) (P : Polynomial (Polynomial ℤ)) (u : ℂ) :
    HasDerivAt (evalCurve w₁ w₂ α β P) (evalCurve w₁ w₂ α β (eulerDeriv w₁ w₂ P) u) u := by
  have hfunP : evalCurve w₁ w₂ α β P = fun v =>
      ∑ j ∈ Finset.range (degY P + 1), ∑ i ∈ Finset.range (degX P + 1),
        (((P.coeff j).coeff i : ℤ) : ℂ) * α ^ i * β ^ j *
          Complex.exp (((w₁ * i + w₂ * j : ℕ) : ℂ) * v) := by
    funext v
    exact evalCurve_eq_sum_range w₁ w₂ α β P le_rfl le_rfl v
  have hfunD : evalCurve w₁ w₂ α β (eulerDeriv w₁ w₂ P) u =
      ∑ j ∈ Finset.range (degY P + 1), ∑ i ∈ Finset.range (degX P + 1),
        ((((eulerDeriv w₁ w₂ P).coeff j).coeff i : ℤ) : ℂ) * α ^ i * β ^ j *
          Complex.exp (((w₁ * i + w₂ * j : ℕ) : ℂ) * u) :=
    evalCurve_eq_sum_range w₁ w₂ α β (eulerDeriv w₁ w₂ P)
      (degX_eulerDeriv_le w₁ w₂ P) (degY_eulerDeriv_le w₁ w₂ P) u
  rw [hfunP, hfunD]
  refine HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun i _ => ?_
  have hlin : HasDerivAt (fun v : ℂ => ((w₁ * i + w₂ * j : ℕ) : ℂ) * v)
      ((w₁ * i + w₂ * j : ℕ) : ℂ) u := by
    simpa using (hasDerivAt_id u).const_mul ((w₁ * i + w₂ * j : ℕ) : ℂ)
  have hexp := (Complex.hasDerivAt_exp (((w₁ * i + w₂ * j : ℕ) : ℂ) * u)).comp u hlin
  have hmul := hexp.const_mul ((((P.coeff j).coeff i : ℤ) : ℂ) * α ^ i * β ^ j)
  refine hmul.congr_deriv ?_
  rw [coeff_coeff_eulerDeriv]
  push_cast
  ring

theorem differentiable_evalCurve (w₁ w₂ : ℕ) (α β : ℂ) (P : Polynomial (Polynomial ℤ)) :
    Differentiable ℂ (evalCurve w₁ w₂ α β P) :=
  fun u => (hasDerivAt_evalCurve w₁ w₂ α β P u).differentiableAt

theorem contDiff_evalCurve (w₁ w₂ : ℕ) (α β : ℂ) (P : Polynomial (Polynomial ℤ)) :
    ContDiff ℂ ⊤ (evalCurve w₁ w₂ α β P) :=
  (differentiable_evalCurve w₁ w₂ α β P).contDiff

theorem deriv_evalCurve (w₁ w₂ : ℕ) (α β : ℂ) (P : Polynomial (Polynomial ℤ)) :
    deriv (evalCurve w₁ w₂ α β P) = evalCurve w₁ w₂ α β (eulerDeriv w₁ w₂ P) :=
  funext fun u => (hasDerivAt_evalCurve w₁ w₂ α β P u).deriv

theorem iteratedDeriv_evalCurve (w₁ w₂ : ℕ) (α β : ℂ) (P : Polynomial (Polynomial ℤ)) (t : ℕ) :
    iteratedDeriv t (evalCurve w₁ w₂ α β P) = evalCurve w₁ w₂ α β ((eulerDeriv w₁ w₂)^[t] P) := by
  induction t generalizing P with
  | zero => simp
  | succ t ih =>
    rw [iteratedDeriv_succ', deriv_evalCurve, ih, Function.iterate_succ_apply]

theorem iteratedDeriv_evalCurve_zero (w₁ w₂ : ℕ) (α β : ℂ) (P : Polynomial (Polynomial ℤ))
    (t : ℕ) :
    iteratedDeriv t (evalCurve w₁ w₂ α β P) 0 = bivarEval α β ((eulerDeriv w₁ w₂)^[t] P) := by
  rw [iteratedDeriv_evalCurve, evalCurve_zero_arg]

theorem dvd_X_sub_C_pow_of_iteratedDeriv_comp_exp_eq_zero :
    ∀ (k : ℕ) (f : Polynomial ℂ) {x₀ : ℂ} {w : ℕ},
      x₀ ≠ 0 → 1 ≤ w →
      (∀ t < k, iteratedDeriv t (fun u : ℂ => f.eval (x₀ * Complex.exp ((w : ℂ) * u))) 0 = 0) →
      (Polynomial.X - Polynomial.C x₀) ^ k ∣ f := by
  intro k
  induction k with
  | zero =>
    intro f x₀ w _ _ _
    simp
  | succ k ih =>
    intro f x₀ w hx₀ hw hvan
    have hroot : f.IsRoot x₀ := by
      have h0 := hvan 0 (Nat.zero_lt_succ k)
      simpa using h0
    obtain ⟨g, hfg⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    subst f
    let phi : ℂ → ℂ := fun u => x₀ * Complex.exp ((w : ℂ) * u) - x₀
    let h : ℂ → ℂ := fun u => g.eval (x₀ * Complex.exp ((w : ℂ) * u))
    have hcomp_eq : (fun u : ℂ => ((Polynomial.X - Polynomial.C x₀) * g).eval (x₀ * Complex.exp ((w : ℂ) * u))) =
        phi * h := by
      funext u
      simp [phi, h, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hphi_diff : Differentiable ℂ phi := by
      intro u
      exact ((differentiableAt_const x₀).mul ((Complex.differentiable_exp.comp
        ((differentiable_const ((w : ℂ))).mul differentiable_id)) u)).sub (differentiableAt_const x₀)
    have hh_diff : Differentiable ℂ h :=
      g.differentiable.comp ((differentiable_const x₀).mul
        (Complex.differentiable_exp.comp ((differentiable_const (w : ℂ)).mul differentiable_id)))
    have hphi_sm : ContDiff ℂ ⊤ phi := hphi_diff.contDiff
    have hh_sm : ContDiff ℂ ⊤ h := hh_diff.contDiff
    have hphi0 : phi 0 = 0 := by simp [phi]
    have hderiv_phi0 : deriv phi 0 = (w : ℂ) * x₀ := by
      have hd : HasDerivAt phi ((w : ℂ) * x₀) 0 := by
        have hlin : HasDerivAt (fun u : ℂ => (w : ℂ) * u) (w : ℂ) 0 := by
          simpa using (hasDerivAt_id (0 : ℂ)).const_mul (w : ℂ)
        have hexp := (Complex.hasDerivAt_exp ((w : ℂ) * 0)).comp (0 : ℂ) hlin
        have hmul := (hexp.const_mul x₀).sub (hasDerivAt_const (0 : ℂ) x₀)
        refine hmul.congr_deriv ?_
        simp [mul_comm]
      exact hd.deriv
    have hderiv_phi0_ne : deriv phi 0 ≠ 0 := by
      rw [hderiv_phi0]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hx₀
    have hg_van : ∀ m : ℕ, m < k → iteratedDeriv m h 0 = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ihm =>
        intro hm
        have hmul0 := hvan (m + 1) (Nat.succ_lt_succ hm)
        rw [hcomp_eq, iteratedDeriv_mul (hphi_sm.contDiffAt.of_le le_top)
          (hh_sm.contDiffAt.of_le le_top)] at hmul0
        rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hmul0
        have h0_term : (((m + 1).choose 0 : ℂ) * iteratedDeriv 0 phi 0 * iteratedDeriv (m + 1 - 0) h 0) = 0 := by
          simp [iteratedDeriv_zero, hphi0]
        have hhi_sum : (∑ x ∈ Finset.range m,
            ((m + 1).choose (x + 1 + 1) : ℂ) * iteratedDeriv (x + 1 + 1) phi 0 *
              iteratedDeriv (m + 1 - (x + 1 + 1)) h 0) = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          have hx_lt : x < m := Finset.mem_range.mp hx
          have hsub_lt : m + 1 - (x + 1 + 1) < m := by omega
          rw [ihm _ hsub_lt (lt_trans hsub_lt hm), mul_zero]
        rw [h0_term, add_zero, hhi_sum, zero_add] at hmul0
        simp only [zero_add, Nat.choose_one_right, Nat.add_sub_cancel, iteratedDeriv_one, Nat.cast_add,
          Nat.cast_one] at hmul0
        have hne_m1 : ((m : ℂ) + 1) ≠ 0 := by
          exact_mod_cast Nat.succ_ne_zero m
        exact (mul_eq_zero.mp hmul0).resolve_left (mul_ne_zero hne_m1 hderiv_phi0_ne)
    have hg_dvd := ih g hx₀ hw hg_van
    rw [pow_succ']
    exact mul_dvd_mul_left _ hg_dvd

theorem isCoprime_X_sub_C_of_ne {a b : ℂ} (hab : a ≠ b) :
    IsCoprime (Polynomial.X - Polynomial.C a) (Polynomial.X - Polynomial.C b) := by
  refine ⟨Polynomial.C ((b - a)⁻¹), Polynomial.C ((a - b)⁻¹), ?_⟩
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hsum_inv : (b - a)⁻¹ + (a - b)⁻¹ = 0 := by field_simp [hba, hab']; ring
  have hconst : (b - a)⁻¹ * (-a) + (a - b)⁻¹ * (-b) = 1 := by field_simp [hba, hab']; ring
  calc Polynomial.C ((b - a)⁻¹) * (Polynomial.X - Polynomial.C a) +
        Polynomial.C ((a - b)⁻¹) * (Polynomial.X - Polynomial.C b)
      = Polynomial.C ((b - a)⁻¹ + (a - b)⁻¹) * Polynomial.X +
          Polynomial.C ((b - a)⁻¹ * (-a) + (a - b)⁻¹ * (-b)) := by
        simp only [map_add, map_mul, map_neg]
        ring
    _ = 1 := by rw [hsum_inv, hconst]; simp

theorem sum_le_natDegree_of_dvd_X_sub_C_pow {f : Polynomial ℂ} (hf : f ≠ 0)
    (A : Finset ℕ) (x : ℕ → ℂ) (hx : Set.InjOn x (A : Set ℕ)) (e : ℕ → ℕ)
    (hdvd : ∀ s ∈ A, (Polynomial.X - Polynomial.C (x s)) ^ e s ∣ f) :
    ∑ s ∈ A, e s ≤ f.natDegree := by
  classical
  have hprod_dvd : (∏ s ∈ A, (Polynomial.X - Polynomial.C (x s)) ^ e s) ∣ f := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a t hat ih =>
      rw [Finset.prod_insert hat]
      have hx_t : Set.InjOn x (t : Set ℕ) :=
        hx.mono (Finset.coe_subset.mpr (Finset.subset_insert a t))
      have hdvd_t := ih hx_t fun s hs => hdvd s (Finset.mem_insert_of_mem hs)
      have hdvd_a := hdvd a (Finset.mem_insert_self a t)
      have hcop : IsCoprime ((Polynomial.X - Polynomial.C (x a)) ^ e a)
          (∏ s ∈ t, (Polynomial.X - Polynomial.C (x s)) ^ e s) := by
        refine IsCoprime.prod_right fun s hs => ?_
        have hne_as : a ≠ s := fun h => hat (h ▸ hs)
        have hx_ne : x a ≠ x s := fun h => hne_as (hx (Finset.mem_coe.mpr (Finset.mem_insert_self a t))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hs)) h)
        exact ((isCoprime_X_sub_C_of_ne hx_ne).pow_left).pow_right
      exact hcop.mul_dvd hdvd_a hdvd_t
  have hdeg_le := Polynomial.natDegree_le_of_dvd hprod_dvd hf
  have hdeg_prod : (∏ s ∈ A, (Polynomial.X - Polynomial.C (x s)) ^ e s).natDegree = ∑ s ∈ A, e s := by
    rw [Polynomial.natDegree_prod _ _ (fun s _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero (x s)))]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  rwa [hdeg_prod] at hdeg_le

theorem weight_inj_of_coprime {w₁ w₂ : ℕ} (hw₂ : 1 ≤ w₂) (hcop : Nat.Coprime w₁ w₂)
    {i₁ i₂ j₁ j₂ : ℕ} (hi₁ : i₁ < w₂) (hi₂ : i₂ < w₂)
    (heq : w₁ * i₁ + w₂ * j₁ = w₁ * i₂ + w₂ * j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hi_eq : i₁ = i₂ := by
    rcases le_total i₁ i₂ with h12 | h21
    · have hj21 : j₂ ≤ j₁ := by nlinarith
      have hdvd : w₂ ∣ w₁ * (i₂ - i₁) := ⟨j₁ - j₂, by zify [h12, hj21]; linarith⟩
      have hdvd_i : w₂ ∣ (i₂ - i₁) := hcop.symm.dvd_of_dvd_mul_left hdvd
      have h0 : i₂ - i₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_i (by omega)
      omega
    · have hj12 : j₁ ≤ j₂ := by nlinarith
      have hdvd : w₂ ∣ w₁ * (i₁ - i₂) := ⟨j₂ - j₁, by zify [h21, hj12]; linarith⟩
      have hdvd_i : w₂ ∣ (i₁ - i₂) := hcop.symm.dvd_of_dvd_mul_left hdvd
      have h0 : i₁ - i₂ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_i (by omega)
      omega
  subst hi_eq
  have hj_eq : j₁ = j₂ := by
    have hmul : w₂ * j₁ = w₂ * j₂ := by omega
    exact Nat.mul_left_cancel hw₂ hmul
  exact ⟨rfl, hj_eq⟩

private theorem isUnit_bivar_iff_local (u : Polynomial (Polynomial ℤ)) :
    IsUnit u ↔ u = 1 ∨ u = -1 := by
  constructor
  · intro hu
    rcases isUnit_iff_exists_inv.mp hu with ⟨v, huv⟩
    have hu0 : u ≠ 0 := fun h0 => by simp [h0] at huv
    have hv0 : v ≠ 0 := fun h0 => by simp [h0] at huv
    have hdegY : degY u + degY v = 0 := by rw [← degY_mul hu0 hv0, huv, degY_one]
    have huY0 : u.natDegree = 0 := by unfold degY at hdegY; omega
    obtain ⟨a, ha⟩ := Polynomial.natDegree_eq_zero.mp huY0
    have hdegX : degX u + degX v = 0 := by rw [← degX_mul hu0 hv0, huv, degX_one]
    have huX0 : a.natDegree = 0 := by have := degX_C a; rw [ha] at this; omega
    obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp huX0
    have ha_unit : IsUnit a := Polynomial.isUnit_C.mp (ha ▸ hu)
    have hc_unit : IsUnit c := Polynomial.isUnit_C.mp (hc ▸ ha_unit)
    rcases Int.isUnit_iff.mp hc_unit with rfl | rfl
    · left; rw [← ha, ← hc]; simp
    · right; rw [← ha, ← hc]; simp
  · rintro (rfl | rfl)
    · exact isUnit_one
    · exact isUnit_neg_one (α := Polynomial (Polynomial ℤ))

theorem not_dvd_eulerDeriv_of_irreducible {w₁ w₂ : ℕ} (_hw₁ : 1 ≤ w₁) (hw₂ : 1 ≤ w₂)
    (hcop : Nat.Coprime w₁ w₂) {Q : Polynomial (Polynomial ℤ)} (hQ_irr : Irreducible Q)
    (hQ_X : 1 ≤ degX Q) (hQ_Y : 1 ≤ degY Q) (hQ_lt : degX Q < w₂) :
    ¬ Q ∣ eulerDeriv w₁ w₂ Q := by
  intro ⟨R, hR⟩
  have hQ0 : Q ≠ 0 := hQ_irr.ne_zero
  have hDQ0 : eulerDeriv w₁ w₂ Q ≠ 0 := by
    intro h0
    have hleadY : Q.coeff (degY Q) ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
    let i₀ := (Q.coeff (degY Q)).natDegree
    have hleadX : (Q.coeff (degY Q)).coeff i₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hleadY
    have hcoeff0 := congrArg (fun P : Polynomial (Polynomial ℤ) => (P.coeff (degY Q)).coeff i₀) h0
    rw [coeff_coeff_eulerDeriv, Polynomial.coeff_zero, Polynomial.coeff_zero] at hcoeff0
    have hw_pos : ((w₁ * i₀ + w₂ * degY Q : ℕ) : ℤ) ≠ 0 := by
      exact_mod_cast (by nlinarith : w₁ * i₀ + w₂ * degY Q ≠ 0)
    exact (mul_ne_zero hw_pos hleadX) hcoeff0
  have hR0 : R ≠ 0 := fun h0 => hDQ0 (by simp [h0] at hR; exact hR)
  have hR_degX : degX R = 0 := by
    have h := degX_eulerDeriv_le w₁ w₂ Q
    rw [hR, degX_mul hQ0 hR0] at h
    omega
  have hR_degY : degY R = 0 := by
    have h := degY_eulerDeriv_le w₁ w₂ Q
    rw [hR, degY_mul hQ0 hR0] at h
    omega
  obtain ⟨rPoly, hrPoly⟩ := Polynomial.natDegree_eq_zero.mp hR_degY
  have hrPoly_deg : rPoly.natDegree = 0 := by
    have := degX_C rPoly
    rw [hrPoly] at this
    omega
  obtain ⟨lam, hlam⟩ := Polynomial.natDegree_eq_zero.mp hrPoly_deg
  have hR_eq : R = Polynomial.C (Polynomial.C lam) := by rw [← hrPoly, ← hlam]
  have hlam_all : ∀ j i, (Q.coeff j).coeff i ≠ 0 → ((w₁ * i + w₂ * j : ℕ) : ℤ) = lam := by
    intro j i hij
    have heq := congrArg (fun P : Polynomial (Polynomial ℤ) => (P.coeff j).coeff i) hR
    rw [coeff_coeff_eulerDeriv, hR_eq, mul_comm Q _, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul] at heq
    exact mul_right_cancel₀ hij heq
  have hj₀_ne : Q.coeff (degY Q) ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
  let i₀ := (Q.coeff (degY Q)).natDegree
  have hi₀_ne : (Q.coeff (degY Q)).coeff i₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hj₀_ne
  have hlam_eq : ((w₁ * i₀ + w₂ * degY Q : ℕ) : ℤ) = lam := hlam_all (degY Q) i₀ hi₀_ne
  have hunique : ∀ j i, (Q.coeff j).coeff i ≠ 0 → i = i₀ ∧ j = degY Q := by
    intro j i hij
    have hj_lam := hlam_all j i hij
    have hnat : w₁ * i + w₂ * j = w₁ * i₀ + w₂ * degY Q := by
      exact_mod_cast hj_lam.trans hlam_eq.symm
    have hi_lt : i < w₂ := lt_of_le_of_lt ((Polynomial.le_natDegree_of_ne_zero hij).trans
      (natDegree_coeff_le_degX Q j)) hQ_lt
    have hi₀_lt : i₀ < w₂ := lt_of_le_of_lt (natDegree_coeff_le_degX Q (degY Q)) hQ_lt
    exact weight_inj_of_coprime hw₂ hcop hi_lt hi₀_lt hnat
  have hQ_mono : Q = Polynomial.C (Polynomial.C ((Q.coeff (degY Q)).coeff i₀) * Polynomial.X ^ i₀) *
      Polynomial.X ^ (degY Q) := by
    ext j i
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with hj
    · subst hj
      rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs with hi
      · subst hi; rfl
      · by_contra hne
        exact hi (hunique (degY Q) i hne).1
    · rw [Polynomial.coeff_zero]
      by_contra hne
      exact hj (hunique j i hne).2
  have hi₀_eq : i₀ = degX Q := by
    by_contra hne
    have hlt : i₀ < degX Q := lt_of_le_of_ne (natDegree_coeff_le_degX Q (degY Q)) hne
    have hdegX_mono : degX Q ≤ i₀ := by
      rw [hQ_mono]
      refine degX_le_iff.mpr fun j => ?_
      rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs
      · exact Polynomial.natDegree_C_mul_X_pow_le _ _
      · simp
    omega
  have hi₀_pos : 1 ≤ i₀ := by omega
  have hsplit : Q = Polynomial.C (Polynomial.X : Polynomial ℤ) *
      (Polynomial.C (Polynomial.C ((Q.coeff (degY Q)).coeff i₀) * Polynomial.X ^ (i₀ - 1)) *
        Polynomial.X ^ (degY Q)) := by
    have hi₀_add : i₀ = 1 + (i₀ - 1) := by omega
    have hpow_split : Polynomial.C ((Q.coeff (degY Q)).coeff i₀) * Polynomial.X ^ i₀ =
        Polynomial.X * (Polynomial.C ((Q.coeff (degY Q)).coeff i₀) * Polynomial.X ^ (i₀ - 1)) := by
      nth_rw 2 [hi₀_add]
      rw [pow_add, pow_one]
      ring
    calc Q = Polynomial.C (Polynomial.C ((Q.coeff (degY Q)).coeff i₀) * Polynomial.X ^ i₀) *
          Polynomial.X ^ (degY Q) := hQ_mono
      _ = Polynomial.C (Polynomial.X *
            (Polynomial.C ((Q.coeff (degY Q)).coeff i₀) * Polynomial.X ^ (i₀ - 1))) *
          Polynomial.X ^ (degY Q) := by rw [hpow_split]
      _ = Polynomial.C (Polynomial.X : Polynomial ℤ) *
          (Polynomial.C (Polynomial.C ((Q.coeff (degY Q)).coeff i₀) * Polynomial.X ^ (i₀ - 1)) *
            Polynomial.X ^ (degY Q)) := by rw [map_mul, mul_assoc]
  rcases hQ_irr.isUnit_or_isUnit hsplit with hu1 | hu2
  · rcases (isUnit_bivar_iff_local _).mp hu1 with h1 | h1
    · have hc := congrArg degX h1
      rw [degX_C, Polynomial.natDegree_X, degX_one] at hc
      omega
    · have hc := congrArg degX h1
      rw [degX_C, Polynomial.natDegree_X, degX_neg, degX_one] at hc
      omega
  · have hC0 : Polynomial.C ((Q.coeff (degY Q)).coeff i₀) * Polynomial.X ^ (i₀ - 1) ≠ 0 :=
      mul_ne_zero (Polynomial.C_ne_zero.mpr hi₀_ne) (pow_ne_zero _ Polynomial.X_ne_zero)
    have hdeg_pos : degY (Polynomial.C (Polynomial.C ((Q.coeff (degY Q)).coeff i₀) *
        Polynomial.X ^ (i₀ - 1)) * Polynomial.X ^ (degY Q)) = degY Q := by
      rw [degY_mul (Polynomial.C_ne_zero.mpr hC0) (pow_ne_zero _ Polynomial.X_ne_zero),
        degY_C, zero_add]
      exact Polynomial.natDegree_X_pow (degY Q)
    rcases (isUnit_bivar_iff_local _).mp hu2 with h2 | h2
    · have hc := congrArg degY h2
      rw [degY_one, hdeg_pos] at hc
      omega
    · have hc := congrArg degY h2
      rw [degY_neg, degY_one, hdeg_pos] at hc
      omega

theorem exists_iteratedDeriv_evalCurve_ne_zero {w₁ w₂ : ℕ} (hw₂ : 1 ≤ w₂)
    (hcop : Nat.Coprime w₁ w₂) {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0)
    {Q : Polynomial (Polynomial ℤ)} (hQ : Q ≠ 0) (hQ_lt : degX Q < w₂) :
    ∃ t : ℕ, iteratedDeriv t (evalCurve w₁ w₂ α β Q) 0 ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  have hdegX_t : ∀ t : ℕ, degX ((eulerDeriv w₁ w₂)^[t] Q) ≤ degX Q := by
    intro t
    induction t with
    | zero => exact le_rfl
    | succ t iht =>
      rw [Function.iterate_succ_apply']
      exact (degX_eulerDeriv_le w₁ w₂ _).trans iht
  have hdegY_t : ∀ t : ℕ, degY ((eulerDeriv w₁ w₂)^[t] Q) ≤ degY Q := by
    intro t
    induction t with
    | zero => exact le_rfl
    | succ t iht =>
      rw [Function.iterate_succ_apply']
      exact (degY_eulerDeriv_le w₁ w₂ _).trans iht
  have heval_sum : ∀ g : Polynomial ℂ,
      ∑ j ∈ Finset.range (degY Q + 1), ∑ i ∈ Finset.range (degX Q + 1),
        (((Q.coeff j).coeff i : ℤ) : ℂ) * α ^ i * β ^ j *
          g.eval ((w₁ * i + w₂ * j : ℕ) : ℂ) = 0 := by
    intro g
    rw [g.as_sum_range_C_mul_X_pow]
    simp_rw [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    have hswap : ∑ j ∈ Finset.range (degY Q + 1), ∑ i ∈ Finset.range (degX Q + 1),
        (((Q.coeff j).coeff i : ℤ) : ℂ) * α ^ i * β ^ j *
          ∑ t ∈ Finset.range (g.natDegree + 1), g.coeff t * ((w₁ * i + w₂ * j : ℕ) : ℂ) ^ t =
        ∑ t ∈ Finset.range (g.natDegree + 1), g.coeff t *
          (∑ j ∈ Finset.range (degY Q + 1), ∑ i ∈ Finset.range (degX Q + 1),
            ((((eulerDeriv w₁ w₂)^[t] Q).coeff j).coeff i : ℤ) * α ^ i * β ^ j) := by
      calc ∑ j ∈ Finset.range (degY Q + 1), ∑ i ∈ Finset.range (degX Q + 1),
            (((Q.coeff j).coeff i : ℤ) : ℂ) * α ^ i * β ^ j *
              ∑ t ∈ Finset.range (g.natDegree + 1), g.coeff t * ((w₁ * i + w₂ * j : ℕ) : ℂ) ^ t
          = ∑ j ∈ Finset.range (degY Q + 1), ∑ i ∈ Finset.range (degX Q + 1),
              ∑ t ∈ Finset.range (g.natDegree + 1),
                (((Q.coeff j).coeff i : ℤ) : ℂ) * α ^ i * β ^ j *
                  (g.coeff t * ((w₁ * i + w₂ * j : ℕ) : ℂ) ^ t) := by
            simp_rw [Finset.mul_sum]
        _ = ∑ j ∈ Finset.range (degY Q + 1), ∑ t ∈ Finset.range (g.natDegree + 1),
              ∑ i ∈ Finset.range (degX Q + 1),
                (((Q.coeff j).coeff i : ℤ) : ℂ) * α ^ i * β ^ j *
                  (g.coeff t * ((w₁ * i + w₂ * j : ℕ) : ℂ) ^ t) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = ∑ t ∈ Finset.range (g.natDegree + 1), ∑ j ∈ Finset.range (degY Q + 1),
              ∑ i ∈ Finset.range (degX Q + 1),
                (((Q.coeff j).coeff i : ℤ) : ℂ) * α ^ i * β ^ j *
                  (g.coeff t * ((w₁ * i + w₂ * j : ℕ) : ℂ) ^ t) := Finset.sum_comm
        _ = ∑ t ∈ Finset.range (g.natDegree + 1), g.coeff t *
              (∑ j ∈ Finset.range (degY Q + 1), ∑ i ∈ Finset.range (degX Q + 1),
                ((((eulerDeriv w₁ w₂)^[t] Q).coeff j).coeff i : ℤ) * α ^ i * β ^ j) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            symm
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [coeff_coeff_iterate_eulerDeriv]
            push_cast
            ring
    rw [hswap]
    refine Finset.sum_eq_zero fun t _ => ?_
    have hbt := bivarEval_eq_sum_range α β ((eulerDeriv w₁ w₂)^[t] Q) (hdegX_t t) (hdegY_t t)
    have ht0 := hall t
    rw [iteratedDeriv_evalCurve_zero, hbt] at ht0
    rw [ht0, mul_zero]
  let S : Finset (ℕ × ℕ) := Finset.range (degY Q + 1) ×ˢ Finset.range (degX Q + 1)
  have hQ_leadY : Q.coeff (degY Q) ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
  let i₀ := (Q.coeff (degY Q)).natDegree
  have hQ_leadX : (Q.coeff (degY Q)).coeff i₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_leadY
  let p₀ : ℕ × ℕ := (degY Q, i₀)
  have hp₀_mem : p₀ ∈ S := Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_self _),
     Finset.mem_range.mpr (Nat.lt_succ_of_le (natDegree_coeff_le_degX Q (degY Q)))⟩
  let lam : ℕ × ℕ → ℂ := fun p => ((w₁ * p.2 + w₂ * p.1 : ℕ) : ℂ)
  let g : Polynomial ℂ := ∏ q ∈ S.erase p₀, (Polynomial.X - Polynomial.C (lam q))
  have hg_sum := heval_sum g
  rw [← Finset.sum_product'] at hg_sum
  change ∑ p ∈ S, (((Q.coeff p.1).coeff p.2 : ℤ) : ℂ) * α ^ p.2 * β ^ p.1 * g.eval (lam p) = 0 at hg_sum
  have hzero_other : ∀ p ∈ S, p ≠ p₀ → g.eval (lam p) = 0 := by
    intro p hp hp_ne
    have hp_er : p ∈ S.erase p₀ := Finset.mem_erase.mpr ⟨hp_ne, hp⟩
    dsimp [g]
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero hp_er (by simp)
  rw [Finset.sum_eq_single p₀ (fun p hp hp_ne => by rw [hzero_other p hp hp_ne, mul_zero])
    (fun h => absurd hp₀_mem h)] at hg_sum
  have hcoef_ne : (((Q.coeff p₀.1).coeff p₀.2 : ℤ) : ℂ) * α ^ p₀.2 * β ^ p₀.1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hQ_leadX) (pow_ne_zero _ hα)) (pow_ne_zero _ hβ)
  have hg_p₀_ne : g.eval (lam p₀) ≠ 0 := by
    dsimp [g]
    rw [Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun q hq => ?_
    have hq_ne : q ≠ p₀ := (Finset.mem_erase.mp hq).1
    have hq_mem : q ∈ S := (Finset.mem_erase.mp hq).2
    have hq2_lt : q.2 < w₂ :=
      lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hq_mem).2)) hQ_lt
    have hp₀2_lt : p₀.2 < w₂ :=
      lt_of_le_of_lt (natDegree_coeff_le_degX Q (degY Q)) hQ_lt
    intro hsub
    have hlam_eq : lam p₀ = lam q := sub_eq_zero.mp (by simpa using hsub)
    have hnat_eq : w₁ * p₀.2 + w₂ * p₀.1 = w₁ * q.2 + w₂ * q.1 :=
      Nat.cast_injective (R := ℂ) hlam_eq
    obtain ⟨hi, hj⟩ := weight_inj_of_coprime hw₂ hcop hp₀2_lt hq2_lt hnat_eq
    exact hq_ne (Prod.ext hj.symm hi.symm)
  exact (mul_ne_zero hcoef_ne hg_p₀_ne) hg_sum

noncomputable def vanishOrder (f : ℂ → ℂ) (hf : ∃ t : ℕ, iteratedDeriv t f 0 ≠ 0) : ℕ :=
  by classical exact Nat.find hf

theorem vanishOrder_congr {f g : ℂ → ℂ} (hfg : f = g)
    (hf : ∃ t : ℕ, iteratedDeriv t f 0 ≠ 0) (hg : ∃ t : ℕ, iteratedDeriv t g 0 ≠ 0) :
    vanishOrder f hf = vanishOrder g hg := by
  subst hfg
  rfl

theorem iteratedDeriv_lt_vanishOrder_eq_zero {f : ℂ → ℂ} {hf : ∃ t : ℕ, iteratedDeriv t f 0 ≠ 0}
    {t : ℕ} (ht : t < vanishOrder f hf) : iteratedDeriv t f 0 = 0 := by
  classical
  exact by_contradiction fun hne => Nat.find_min hf ht hne

theorem iteratedDeriv_vanishOrder_ne_zero {f : ℂ → ℂ} (hf : ∃ t : ℕ, iteratedDeriv t f 0 ≠ 0) :
    iteratedDeriv (vanishOrder f hf) f 0 ≠ 0 := by
  classical
  exact Nat.find_spec hf

theorem vanishOrder_mul_le {f g : ℂ → ℂ} (hf_sm : ContDiff ℂ ⊤ f) (hg_sm : ContDiff ℂ ⊤ g)
    (hf : ∃ t : ℕ, iteratedDeriv t f 0 ≠ 0) (hg : ∃ t : ℕ, iteratedDeriv t g 0 ≠ 0)
    (hfg : ∃ t : ℕ, iteratedDeriv t (f * g) 0 ≠ 0) :
    vanishOrder (f * g) hfg ≤ vanishOrder f hf + vanishOrder g hg := by
  classical
  let m := vanishOrder f hf
  let n := vanishOrder g hg
  refine Nat.find_min' hfg ?_
  rw [iteratedDeriv_mul (hf_sm.contDiffAt.of_le le_top) (hg_sm.contDiffAt.of_le le_top)]
  rw [Finset.sum_eq_single m]
  · have hch : ((m + n).choose m : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right m n)).ne'
    have hmn : m + n - m = n := Nat.add_sub_cancel_left m n
    rw [hmn]
    exact mul_ne_zero (mul_ne_zero hch (iteratedDeriv_vanishOrder_ne_zero hf))
      (iteratedDeriv_vanishOrder_ne_zero hg)
  · intro r hr hrm
    have hr_le : r ≤ m + n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rcases lt_or_gt_of_ne hrm with hlt | hgt
    · rw [iteratedDeriv_lt_vanishOrder_eq_zero hlt, mul_zero, zero_mul]
    · have hsub : m + n - r < n := by omega
      rw [iteratedDeriv_lt_vanishOrder_eq_zero hsub, mul_zero]
  · intro hm_not
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_right m n))) hm_not

theorem vanishOrder_const_mul {f : ℂ → ℂ} {c : ℂ} (hc : c ≠ 0)
    (hf_sm : ContDiff ℂ ⊤ f) (hf : ∃ t : ℕ, iteratedDeriv t f 0 ≠ 0)
    (hcf : ∃ t : ℕ, iteratedDeriv t (fun u => c * f u) 0 ≠ 0) :
    vanishOrder (fun u => c * f u) hcf = vanishOrder f hf := by
  have heq : ∀ t : ℕ, iteratedDeriv t (fun u => c * f u) 0 = c * iteratedDeriv t f 0 := fun t =>
    iteratedDeriv_const_mul c (hf_sm.contDiffAt.of_le le_top)
  apply le_antisymm
  · refine Nat.find_min' hcf ?_
    rw [heq]
    exact mul_ne_zero hc (iteratedDeriv_vanishOrder_ne_zero hf)
  · refine Nat.find_min' hf ?_
    have h := iteratedDeriv_vanishOrder_ne_zero hcf
    rw [heq] at h
    exact right_ne_zero_of_mul h

theorem irreducible_sum_vanishOrder_le {w₁ w₂ L₁ L₂ S₁ : ℕ} (hw₁ : 1 ≤ w₁) (hw₂ : 1 ≤ w₂)
    (hcop : Nat.Coprime w₁ w₂) {α_r β_r : ℝ} (hα : 1 < α_r) (hβ : 1 < β_r)
    (hL₁_le : L₁ ≤ w₂)
    (hfreq : Function.Injective (fun p : Fin L₁ × Fin L₂ =>
      (p.1.1 : ℝ) * Real.log α_r + (p.2.1 : ℝ) * Real.log β_r))
    {Q : Polynomial (Polynomial ℤ)} (hQ_irr : Irreducible Q)
    (hQX_lt : degX Q < L₁) (hQY_lt : degY Q < L₂) :
    let hne : ∀ s : ℕ, ∃ t : ℕ,
        iteratedDeriv t (evalCurve w₁ w₂ ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) Q) 0 ≠ 0 :=
      fun s => exists_iteratedDeriv_evalCurve_ne_zero hw₂ hcop
        (pow_ne_zero s (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hα).ne'))
        (pow_ne_zero s (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hβ).ne'))
        hQ_irr.ne_zero (lt_of_lt_of_le hQX_lt hL₁_le)
    ∑ s ∈ Finset.range S₁,
        vanishOrder (evalCurve w₁ w₂ ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) Q) (hne s) ≤
      3 * degX Q * degY Q + degX Q + degY Q := by
  intro hne
  have hα_pos : 0 < α_r := zero_lt_one.trans hα
  have hβ_pos : 0 < β_r := zero_lt_one.trans hβ
  have hαC_inj : Set.InjOn (fun s : ℕ => ((α_r : ℂ) ^ s)) ((Finset.range S₁ : Finset ℕ) : Set ℕ) := by
    intro s₁ _ s₂ _ hsq
    have hnorm : α_r ^ s₁ = α_r ^ s₂ := by
      have hn := congrArg norm hsq
      simpa [norm_pow, Complex.norm_real, abs_of_pos hα_pos] using hn
    exact (pow_right_strictMono₀ hα).injective hnorm
  have hβC_inj : Set.InjOn (fun s : ℕ => ((β_r : ℂ) ^ s)) ((Finset.range S₁ : Finset ℕ) : Set ℕ) := by
    intro s₁ _ s₂ _ hsq
    have hnorm : β_r ^ s₁ = β_r ^ s₂ := by
      have hn := congrArg norm hsq
      simpa [norm_pow, Complex.norm_real, abs_of_pos hβ_pos] using hn
    exact (pow_right_strictMono₀ hβ).injective hnorm
  by_cases hQY0 : degY Q = 0
  · obtain ⟨q, hq⟩ := Polynomial.natDegree_eq_zero.mp hQY0
    have hq_ne : q ≠ 0 := fun h0 => hQ_irr.ne_zero (by rw [← hq, h0]; simp)
    have hq_deg : q.natDegree = degX Q := by
      have := degX_C q
      rw [hq] at this
      exact this.symm
    let qC : Polynomial ℂ := q.map (Int.castRingHom ℂ)
    have hqC_ne : qC ≠ 0 :=
      (Polynomial.map_eq_zero_iff Int.cast_injective).not.mpr hq_ne
    have hqC_deg : qC.natDegree = degX Q := by
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hq_deg]
    have hdvd : ∀ s ∈ Finset.range S₁,
        (Polynomial.X - Polynomial.C ((α_r : ℂ) ^ s)) ^
          vanishOrder (evalCurve w₁ w₂ ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) Q) (hne s) ∣ qC := by
      intro s _
      refine dvd_X_sub_C_pow_of_iteratedDeriv_comp_exp_eq_zero _ qC
        (pow_ne_zero s (Complex.ofReal_ne_zero.mpr hα_pos.ne')) hw₁ fun t ht => ?_
      have hfun : (fun u : ℂ => qC.eval ((α_r : ℂ) ^ s * Complex.exp ((w₁ : ℂ) * u))) =
          evalCurve w₁ w₂ ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) Q := by
        funext u
        rw [evalCurve, ← hq, bivarEval_C, evalIntHom_apply, Polynomial.aeval_def, Polynomial.eval_map]
        rfl
      rw [hfun]
      exact iteratedDeriv_lt_vanishOrder_eq_zero ht
    have hsum_le := sum_le_natDegree_of_dvd_X_sub_C_pow hqC_ne (Finset.range S₁)
      (fun s => (α_r : ℂ) ^ s) hαC_inj _ hdvd
    rw [hqC_deg] at hsum_le
    omega
  · have hQY_pos : 1 ≤ degY Q := Nat.pos_of_ne_zero hQY0
    by_cases hQX0 : degX Q = 0
    · let qY : Polynomial ℤ :=
        ∑ j ∈ Finset.range (degY Q + 1), Polynomial.C ((Q.coeff j).coeff 0) * Polynomial.X ^ j
      have hQ_eq_qY : Q = qY.map Polynomial.C := by
        ext j i
        rw [Polynomial.coeff_map]
        cases i with
        | zero =>
          simp only [qY, Polynomial.coeff_C_zero, Polynomial.finsetSum_coeff,
            Polynomial.coeff_C_mul_X_pow]
          by_cases hj : j ≤ degY Q
          · rw [Finset.sum_eq_single j]
            · simp
            · intro b _ hbj; simp [hbj.symm]
            · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hnot
          · have hj_gt : Q.natDegree < j := by unfold degY at hj; omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj_gt, Polynomial.coeff_zero]
            symm
            refine Finset.sum_eq_zero fun b hb => ?_
            have hb_lt : b ≤ degY Q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
            have hne : j ≠ b := by omega
            simp [hne]
        | succ k =>
          have hi_gt : (Q.coeff j).natDegree < k + 1 := by
            have := natDegree_coeff_le_degX Q j
            omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi_gt, Polynomial.coeff_C_succ]
      have hqY_ne : qY ≠ 0 := fun h0 => hQ_irr.ne_zero (by simp [hQ_eq_qY, h0])
      have hqY_deg : qY.natDegree = degY Q := by
        have hinjC : Function.Injective (Polynomial.C : ℤ → Polynomial ℤ) := Polynomial.C_injective
        have := congrArg degY hQ_eq_qY
        unfold degY at this ⊢
        rw [Polynomial.natDegree_map_eq_of_injective hinjC] at this
        exact this.symm
      let qYC : Polynomial ℂ := qY.map (Int.castRingHom ℂ)
      have hqYC_ne : qYC ≠ 0 :=
        (Polynomial.map_eq_zero_iff Int.cast_injective).not.mpr hqY_ne
      have hqYC_deg : qYC.natDegree = degY Q := by
        rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hqY_deg]
      have hdvd : ∀ s ∈ Finset.range S₁,
          (Polynomial.X - Polynomial.C ((β_r : ℂ) ^ s)) ^
            vanishOrder (evalCurve w₁ w₂ ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) Q) (hne s) ∣ qYC := by
        intro s _
        refine dvd_X_sub_C_pow_of_iteratedDeriv_comp_exp_eq_zero _ qYC
          (pow_ne_zero s (Complex.ofReal_ne_zero.mpr hβ_pos.ne')) hw₂ fun t ht => ?_
        have hfun : (fun u : ℂ => qYC.eval ((β_r : ℂ) ^ s * Complex.exp ((w₂ : ℂ) * u))) =
            evalCurve w₁ w₂ ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) Q := by
          funext u
          rw [evalCurve, hQ_eq_qY]
          have hcomp : (evalIntHom ((α_r : ℂ) ^ s * Complex.exp ((w₁ : ℂ) * u))).comp
              (Polynomial.C : ℤ →+* Polynomial ℤ) = Int.castRingHom ℂ := by
            ext c
            simp [evalIntHom]
          change (qY.map (Int.castRingHom ℂ)).eval ((β_r : ℂ) ^ s * Complex.exp ((w₂ : ℂ) * u)) =
            bivarEvalHom ((α_r : ℂ) ^ s * Complex.exp ((w₁ : ℂ) * u))
              ((β_r : ℂ) ^ s * Complex.exp ((w₂ : ℂ) * u)) (qY.map Polynomial.C)
          simp only [bivarEvalHom, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_map,
            hcomp]
          rfl
        rw [hfun]
        exact iteratedDeriv_lt_vanishOrder_eq_zero ht
      have hsum_le := sum_le_natDegree_of_dvd_X_sub_C_pow hqYC_ne (Finset.range S₁)
        (fun s => (β_r : ℂ) ^ s) hβC_inj _ hdvd
      rw [hqYC_deg] at hsum_le
      omega
    · have hQX_pos : 1 ≤ degX Q := Nat.pos_of_ne_zero hQX0
      have hQ_lt_w₂ : degX Q < w₂ := lt_of_lt_of_le hQX_lt hL₁_le
      have hnot_dvd : ¬ Q ∣ eulerDeriv w₁ w₂ Q :=
        not_dvd_eulerDeriv_of_irreducible hw₁ hw₂ hcop hQ_irr hQX_pos hQY_pos hQ_lt_w₂
      let R_Q : Polynomial ℤ := resY Q (eulerDeriv w₁ w₂ Q)
      have hR_ne : R_Q ≠ 0 := resY_ne_zero_of_irreducible_not_dvd hQ_irr hQY_pos hnot_dvd
      have hR_deg : R_Q.natDegree ≤ 2 * degX Q * degY Q := by
        have h1 := natDegree_resY_le Q (eulerDeriv w₁ w₂ Q)
        have h2 := degX_eulerDeriv_le w₁ w₂ Q
        have h3 := degY_eulerDeriv_le w₁ w₂ Q
        calc R_Q.natDegree ≤ degX Q * degY (eulerDeriv w₁ w₂ Q) +
              degX (eulerDeriv w₁ w₂ Q) * degY Q := h1
          _ ≤ degX Q * degY Q + degX Q * degY Q :=
              Nat.add_le_add (Nat.mul_le_mul_left _ h3) (Nat.mul_le_mul_right _ h2)
          _ = 2 * degX Q * degY Q := by ring
      obtain ⟨U, V, hbez, _⟩ := exists_bezout_resY Q (eulerDeriv w₁ w₂ Q) (by omega)
      let RC : Polynomial ℂ := R_Q.map (Int.castRingHom ℂ)
      have hRC_ne : RC ≠ 0 :=
        (Polynomial.map_eq_zero_iff Int.cast_injective).not.mpr hR_ne
      have hRC_deg : RC.natDegree ≤ 2 * degX Q * degY Q := by
        rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
        exact hR_deg
      have hdvd_tan : ∀ s ∈ Finset.range S₁,
          (Polynomial.X - Polynomial.C ((α_r : ℂ) ^ s)) ^
            (vanishOrder (evalCurve w₁ w₂ ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) Q) (hne s) - 1) ∣ RC := by
        intro s _
        let xs : ℂ := (α_r : ℂ) ^ s
        let ys : ℂ := (β_r : ℂ) ^ s
        refine dvd_X_sub_C_pow_of_iteratedDeriv_comp_exp_eq_zero _ RC
          (pow_ne_zero s (Complex.ofReal_ne_zero.mpr hα_pos.ne')) hw₁ fun t ht => ?_
        have hfunRC : (fun u : ℂ => RC.eval (xs * Complex.exp ((w₁ : ℂ) * u))) =
            evalCurve w₁ w₂ xs ys (Polynomial.C R_Q) := by
          funext u
          simp only [evalCurve, bivarEval_C, evalIntHom_apply, Polynomial.aeval_def, RC,
            Polynomial.eval_map]
          rfl
        have hfunBez : evalCurve w₁ w₂ xs ys (Polynomial.C R_Q) =
            evalCurve w₁ w₂ xs ys U * evalCurve w₁ w₂ xs ys Q +
              evalCurve w₁ w₂ xs ys V * evalCurve w₁ w₂ xs ys (eulerDeriv w₁ w₂ Q) := by
          funext u
          have hc := congrArg (fun P => evalCurve w₁ w₂ xs ys P u) hbez
          simpa [evalCurve_add, evalCurve_mul] using hc
        rw [hfunRC, hfunBez]
        have hU_sm : ContDiffAt ℂ t (evalCurve w₁ w₂ xs ys U) 0 :=
          ((contDiff_evalCurve w₁ w₂ xs ys U).of_le le_top).contDiffAt
        have hQ_sm : ContDiffAt ℂ t (evalCurve w₁ w₂ xs ys Q) 0 :=
          ((contDiff_evalCurve w₁ w₂ xs ys Q).of_le le_top).contDiffAt
        have hV_sm : ContDiffAt ℂ t (evalCurve w₁ w₂ xs ys V) 0 :=
          ((contDiff_evalCurve w₁ w₂ xs ys V).of_le le_top).contDiffAt
        have hDQ_sm : ContDiffAt ℂ t (evalCurve w₁ w₂ xs ys (eulerDeriv w₁ w₂ Q)) 0 :=
          ((contDiff_evalCurve w₁ w₂ xs ys (eulerDeriv w₁ w₂ Q)).of_le le_top).contDiffAt
        have hUQ_sm : ContDiffAt ℂ t (evalCurve w₁ w₂ xs ys U * evalCurve w₁ w₂ xs ys Q) 0 :=
          hU_sm.mul hQ_sm
        have hVDQ_sm : ContDiffAt ℂ t
            (evalCurve w₁ w₂ xs ys V * evalCurve w₁ w₂ xs ys (eulerDeriv w₁ w₂ Q)) 0 :=
          hV_sm.mul hDQ_sm
        rw [iteratedDeriv_add hUQ_sm hVDQ_sm]
        have hterm1 : iteratedDeriv t (evalCurve w₁ w₂ xs ys U * evalCurve w₁ w₂ xs ys Q) 0 = 0 := by
          rw [iteratedDeriv_mul hU_sm hQ_sm]
          refine Finset.sum_eq_zero fun r hr => ?_
          have hr_le : r ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hsub_lt : t - r < vanishOrder (evalCurve w₁ w₂ ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) Q) (hne s) := by
            omega
          rw [show evalCurve w₁ w₂ xs ys Q = evalCurve w₁ w₂ ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) Q from rfl,
            iteratedDeriv_lt_vanishOrder_eq_zero hsub_lt, mul_zero]
        have hterm2 : iteratedDeriv t
            (evalCurve w₁ w₂ xs ys V * evalCurve w₁ w₂ xs ys (eulerDeriv w₁ w₂ Q)) 0 = 0 := by
          rw [iteratedDeriv_mul hV_sm hDQ_sm]
          refine Finset.sum_eq_zero fun r hr => ?_
          have hr_le : r ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hDQ_eq : iteratedDeriv (t - r) (evalCurve w₁ w₂ xs ys (eulerDeriv w₁ w₂ Q)) 0 =
              iteratedDeriv (t - r + 1) (evalCurve w₁ w₂ ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) Q) 0 := by
            rw [iteratedDeriv_evalCurve, iteratedDeriv_evalCurve, ← Function.iterate_succ_apply]
          have hsub_lt : t - r + 1 < vanishOrder (evalCurve w₁ w₂ ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) Q) (hne s) := by
            omega
          rw [hDQ_eq, iteratedDeriv_lt_vanishOrder_eq_zero hsub_lt, mul_zero]
        rw [hterm1, hterm2, add_zero]
      have htan_sum : ∑ s ∈ Finset.range S₁,
            (vanishOrder (evalCurve w₁ w₂ ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) Q) (hne s) - 1) ≤
          2 * degX Q * degY Q :=
        (sum_le_natDegree_of_dvd_X_sub_C_pow hRC_ne (Finset.range S₁)
          (fun s => (α_r : ℂ) ^ s) hαC_inj _ hdvd_tan).trans hRC_deg
      let Z₀ : Finset ℕ := (Finset.range S₁).filter
        (fun s => 1 ≤ vanishOrder (evalCurve w₁ w₂ ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) Q) (hne s))
      let M_dim := (degX Q + 1) * (degY Q + 1)
      let e_pair : Fin (degX Q + 1) × Fin (degY Q + 1) ≃ Fin M_dim := finProdFinEquiv
      let c_real : Fin M_dim → ℝ := fun idx =>
        let p := e_pair.symm idx
        ((Q.coeff p.2.1).coeff p.1.1 : ℝ)
      let ω_real : Fin M_dim → ℝ := fun idx =>
        let p := e_pair.symm idx
        (p.1.1 : ℝ) * Real.log α_r + (p.2.1 : ℝ) * Real.log β_r
      have hω_inj : Function.Injective ω_real := by
        intro idx₁ idx₂ h_eq
        let p₁ := e_pair.symm idx₁
        let p₂ := e_pair.symm idx₂
        let q₁ : Fin L₁ × Fin L₂ := (⟨p₁.1.1, by omega⟩, ⟨p₁.2.1, by omega⟩)
        let q₂ : Fin L₁ × Fin L₂ := (⟨p₂.1.1, by omega⟩, ⟨p₂.2.1, by omega⟩)
        have h_eq' : (q₁.1.1 : ℝ) * Real.log α_r + (q₁.2.1 : ℝ) * Real.log β_r =
            (q₂.1.1 : ℝ) * Real.log α_r + (q₂.2.1 : ℝ) * Real.log β_r := h_eq
        have hq := hfreq h_eq'
        have hp_eq : p₁ = p₂ := Prod.ext
          (Fin.ext (congrArg (fun q : Fin L₁ × Fin L₂ => q.1.1) hq))
          (Fin.ext (congrArg (fun q : Fin L₁ × Fin L₂ => q.2.1) hq))
        exact e_pair.symm.injective hp_eq
      have hc_ne : ∃ idx : Fin M_dim, c_real idx ≠ 0 := by
        have hleadY : Q.coeff (degY Q) ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_irr.ne_zero
        let i₀ := (Q.coeff (degY Q)).natDegree
        have hleadX : (Q.coeff (degY Q)).coeff i₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hleadY
        let p : Fin (degX Q + 1) × Fin (degY Q + 1) :=
          (⟨i₀, Nat.lt_succ_of_le (natDegree_coeff_le_degX Q (degY Q))⟩,
           ⟨degY Q, Nat.lt_succ_self _⟩)
        refine ⟨e_pair p, ?_⟩
        dsimp [c_real]
        rw [Equiv.symm_apply_apply]
        exact Int.cast_ne_zero.mpr hleadX
      let Z_R : Finset ℝ := Z₀.image (Nat.cast : ℕ → ℝ)
      have hZ_R_van : ∀ x ∈ Z_R, ∑ idx : Fin M_dim, c_real idx * Real.exp (ω_real idx * x) = 0 := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨s, hsZ, rfl⟩
        have hs_ord : 1 ≤ vanishOrder (evalCurve w₁ w₂ ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) Q) (hne s) :=
          (Finset.mem_filter.mp hsZ).2
        have hev0 := iteratedDeriv_lt_vanishOrder_eq_zero (t := 0) hs_ord
        rw [iteratedDeriv_evalCurve_zero, Function.iterate_zero_apply,
          bivarEval_eq_sum_range _ _ Q le_rfl le_rfl] at hev0
        have heq_sum :
            ((∑ idx : Fin M_dim, c_real idx * Real.exp (ω_real idx * (s : ℝ)) : ℝ) : ℂ) =
              ∑ j ∈ Finset.range (degY Q + 1), ∑ i ∈ Finset.range (degX Q + 1),
                (((Q.coeff j).coeff i : ℤ) : ℂ) * ((α_r : ℂ) ^ s) ^ i * ((β_r : ℂ) ^ s) ^ j := by
          push_cast
          rw [Fintype.sum_equiv e_pair.symm
            (fun idx : Fin M_dim =>
              (c_real idx : ℂ) * Complex.exp ((ω_real idx : ℂ) * (s : ℂ)))
            (fun p : Fin (degX Q + 1) × Fin (degY Q + 1) =>
              (((Q.coeff p.2.1).coeff p.1.1 : ℤ) : ℂ) *
                Complex.exp ((((p.1.1 : ℝ) * Real.log α_r + (p.2.1 : ℝ) * Real.log β_r) * (s : ℝ) : ℝ) : ℂ))
            (fun idx => by
              dsimp only [c_real, ω_real]
              push_cast
              rfl)]
          rw [Fintype.sum_prod_type]
          rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hexp_split : Complex.exp ((((i.1 : ℝ) * Real.log α_r + (j.1 : ℝ) * Real.log β_r) * (s : ℝ) : ℝ) : ℂ) =
              ((α_r : ℂ) ^ s) ^ i.1 * ((β_r : ℂ) ^ s) ^ j.1 := by
            have hreal : Real.exp (((i.1 : ℝ) * Real.log α_r + (j.1 : ℝ) * Real.log β_r) * (s : ℝ)) =
                (α_r ^ s) ^ i.1 * (β_r ^ s) ^ j.1 := by
              rw [add_mul, Real.exp_add]
              congr 1
              · rw [← Real.rpow_natCast α_r s, ← Real.rpow_natCast (α_r ^ (s : ℝ)) i.1,
                  ← Real.rpow_mul hα_pos.le, Real.rpow_def_of_pos hα_pos]
                congr 1; ring
              · rw [← Real.rpow_natCast β_r s, ← Real.rpow_natCast (β_r ^ (s : ℝ)) j.1,
                  ← Real.rpow_mul hβ_pos.le, Real.rpow_def_of_pos hβ_pos]
                congr 1; ring
            rw [← Complex.ofReal_exp, hreal]
            push_cast
            ring
          rw [hexp_split]
          ring
        rw [← heq_sum] at hev0
        exact Complex.ofReal_eq_zero.mp hev0
      have hrolle_lt := rolle_real_exp_sum_zero_count_lt c_real ω_real hω_inj hc_ne Z_R hZ_R_van
      have hZ_card : Z₀.card = Z_R.card :=
        (Finset.card_image_of_injective Z₀ Nat.cast_injective).symm
      have hZ_le : Z₀.card ≤ degX Q * degY Q + degX Q + degY Q := by
        have hlt : Z₀.card < (degX Q + 1) * (degY Q + 1) := hZ_card ▸ hrolle_lt
        have hexp : (degX Q + 1) * (degY Q + 1) = degX Q * degY Q + degX Q + degY Q + 1 := by ring
        omega
      have hsplit_ord : ∑ s ∈ Finset.range S₁,
            vanishOrder (evalCurve w₁ w₂ ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) Q) (hne s) ≤
          Z₀.card + ∑ s ∈ Finset.range S₁,
            (vanishOrder (evalCurve w₁ w₂ ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) Q) (hne s) - 1) := by
        have h1 : ∀ s ∈ Finset.range S₁,
            vanishOrder (evalCurve w₁ w₂ ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) Q) (hne s) =
              (if 1 ≤ vanishOrder (evalCurve w₁ w₂ ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) Q) (hne s) then 1 else 0) +
                (vanishOrder (evalCurve w₁ w₂ ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) Q) (hne s) - 1) := by
          intro s _; split_ifs with h <;> omega
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_boole]
        simp [Z₀]
      have h3_mul : 3 * degX Q * degY Q = degX Q * degY Q + 2 * degX Q * degY Q := by ring
      linarith only [hsplit_ord, hZ_le, htan_sum, h3_mul]

private theorem multiset_sum_mul_le_sum_mul_sum {α : Type*} (m : Multiset α) (f g : α → ℕ) :
    (m.map (fun x => f x * g x)).sum ≤ (m.map f).sum * (m.map g).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have hf0 : 0 ≤ (s.map f).sum := Nat.zero_le _
    have hg0 : 0 ≤ (s.map g).sum := Nat.zero_le _
    nlinarith

theorem gm2_deriv_zero_count_le {w₁ w₂ L₁ L₂ S₁ T₁ : ℕ} (hw₁ : 1 ≤ w₁) (hw₂ : 1 ≤ w₂)
    (hcop : Nat.Coprime w₁ w₂) {α_r β_r : ℝ} (hα : 1 < α_r) (hβ : 1 < β_r)
    (_hL₁_pos : 1 ≤ L₁) (_hL₂_pos : 1 ≤ L₂) (hL₁_le : L₁ ≤ w₂)
    (hfreq : Function.Injective (fun p : Fin L₁ × Fin L₂ =>
      (p.1.1 : ℝ) * Real.log α_r + (p.2.1 : ℝ) * Real.log β_r))
    {P : Polynomial (Polynomial ℤ)} (hP : P ≠ 0) (hPX : degX P < L₁) (hPY : degY P < L₂)
    (hvan : ∀ s < S₁, ∀ t < T₁,
      bivarEval ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) ((eulerDeriv w₁ w₂)^[t] P) = 0) :
    S₁ * T₁ ≤ 3 * degX P * degY P + degX P + degY P := by
  classical
  let M : Multiset (Polynomial (Polynomial ℤ)) := UniqueFactorizationMonoid.factors P
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hP
  have hM_irr : ∀ Q ∈ M, Irreducible Q := fun Q hQ =>
    UniqueFactorizationMonoid.irreducible_of_factor Q hQ
  have hM_ne : ∀ Q ∈ M, Q ≠ 0 := fun Q hQ => (hM_irr Q hQ).ne_zero
  have hM_degX : (M.map degX).sum = degX P := by
    have hprod_deg : ∀ m : Multiset (Polynomial (Polynomial ℤ)), (∀ A ∈ m, A ≠ 0) →
        (m.map degX).sum = degX m.prod := by
      intro m hm
      induction m using Multiset.induction_on with
      | empty => simp
      | @cons a s ih =>
        have ha : a ≠ 0 := hm a (Multiset.mem_cons_self a s)
        have hs : s.prod ≠ 0 := Multiset.prod_ne_zero (fun h => hm 0 (Multiset.mem_cons_of_mem h) rfl)
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons]
        rw [degX_mul ha hs, ih (fun b hb => hm b (Multiset.mem_cons_of_mem hb))]
    rw [hprod_deg M hM_ne]
    conv_rhs => rw [← hu]
    have huc : (u : Polynomial (Polynomial ℤ)) = u.val := rfl
    rcases (isUnit_bivar_iff_local u.val).mp u.isUnit with hu1 | hum1
    · rw [huc, hu1, mul_one]
    · rw [huc, hum1, show M.prod * (-1 : Polynomial (Polynomial ℤ)) = -M.prod by ring, degX_neg]
  have hM_degY : (M.map degY).sum = degY P := by
    have hprod_deg : ∀ m : Multiset (Polynomial (Polynomial ℤ)), (∀ A ∈ m, A ≠ 0) →
        (m.map degY).sum = degY m.prod := by
      intro m hm
      induction m using Multiset.induction_on with
      | empty => simp
      | @cons a s ih =>
        have ha : a ≠ 0 := hm a (Multiset.mem_cons_self a s)
        have hs : s.prod ≠ 0 := Multiset.prod_ne_zero (fun h => hm 0 (Multiset.mem_cons_of_mem h) rfl)
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons]
        rw [degY_mul ha hs, ih (fun b hb => hm b (Multiset.mem_cons_of_mem hb))]
    rw [hprod_deg M hM_ne]
    conv_rhs => rw [← hu]
    have huc : (u : Polynomial (Polynomial ℤ)) = u.val := rfl
    rcases (isUnit_bivar_iff_local u.val).mp u.isUnit with hu1 | hum1
    · rw [huc, hu1, mul_one]
    · rw [huc, hum1, show M.prod * (-1 : Polynomial (Polynomial ℤ)) = -M.prod by ring, degY_neg]
  have hQ_le_P : ∀ Q ∈ M, degX Q ≤ degX P ∧ degY Q ≤ degY P := by
    intro Q hQ
    have hdvd_X : degX Q ≤ (M.map degX).sum :=
      Multiset.le_sum_of_mem (Multiset.mem_map.mpr ⟨Q, hQ, rfl⟩)
    have hdvd_Y : degY Q ≤ (M.map degY).sum :=
      Multiset.le_sum_of_mem (Multiset.mem_map.mpr ⟨Q, hQ, rfl⟩)
    rw [hM_degX] at hdvd_X
    rw [hM_degY] at hdvd_Y
    exact ⟨hdvd_X, hdvd_Y⟩
  have hα_pos : 0 < α_r := zero_lt_one.trans hα
  have hβ_pos : 0 < β_r := zero_lt_one.trans hβ
  have hP_lt_w₂ : degX P < w₂ := lt_of_lt_of_le hPX hL₁_le
  have hP_ord_ex : ∀ s : ℕ, ∃ t : ℕ,
      iteratedDeriv t (evalCurve w₁ w₂ ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) P) 0 ≠ 0 :=
    fun s => exists_iteratedDeriv_evalCurve_ne_zero hw₂ hcop
      (pow_ne_zero s (Complex.ofReal_ne_zero.mpr hα_pos.ne'))
      (pow_ne_zero s (Complex.ofReal_ne_zero.mpr hβ_pos.ne'))
      hP hP_lt_w₂
  have hQ_ord_ex : ∀ (s : ℕ) (Q : Polynomial (Polynomial ℤ)), Q ∈ M → ∃ t : ℕ,
      iteratedDeriv t (evalCurve w₁ w₂ ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) Q) 0 ≠ 0 :=
    fun s Q hQ => exists_iteratedDeriv_evalCurve_ne_zero hw₂ hcop
      (pow_ne_zero s (Complex.ofReal_ne_zero.mpr hα_pos.ne'))
      (pow_ne_zero s (Complex.ofReal_ne_zero.mpr hβ_pos.ne'))
      (hM_ne Q hQ) (lt_of_le_of_lt (hQ_le_P Q hQ).1 hP_lt_w₂)
  have hT_le_ord : ∀ s < S₁, T₁ ≤ vanishOrder (evalCurve w₁ w₂ ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) P) (hP_ord_ex s) := by
    intro s hs
    by_contra hlt
    push Not at hlt
    have h0 := hvan s hs _ hlt
    have hne := iteratedDeriv_vanishOrder_ne_zero (hP_ord_ex s)
    rw [iteratedDeriv_evalCurve_zero] at hne
    exact hne h0
  let ordQ : ℕ → Polynomial (Polynomial ℤ) → ℕ := fun s Q =>
    if hQ : Q ≠ 0 ∧ degX Q < w₂ then
      vanishOrder (evalCurve w₁ w₂ ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) Q)
        (exists_iteratedDeriv_evalCurve_ne_zero hw₂ hcop
          (pow_ne_zero s (Complex.ofReal_ne_zero.mpr hα_pos.ne'))
          (pow_ne_zero s (Complex.ofReal_ne_zero.mpr hβ_pos.ne'))
          hQ.1 hQ.2)
    else 0
  have hord_subadd : ∀ s : ℕ,
      vanishOrder (evalCurve w₁ w₂ ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) P) (hP_ord_ex s) ≤
        (M.map (ordQ s)).sum := by
    intro s
    let xs : ℂ := (α_r : ℂ) ^ s
    let ys : ℂ := (β_r : ℂ) ^ s
    have hxs_ne : xs ≠ 0 := pow_ne_zero s (Complex.ofReal_ne_zero.mpr hα_pos.ne')
    have hys_ne : ys ≠ 0 := pow_ne_zero s (Complex.ofReal_ne_zero.mpr hβ_pos.ne')
    have hprod_ord : ∀ m : Multiset (Polynomial (Polynomial ℤ)),
        (∀ Q ∈ m, Q ≠ 0) → degX m.prod < w₂ →
        ∀ hmp : (∃ t, iteratedDeriv t (evalCurve w₁ w₂ xs ys m.prod) 0 ≠ 0),
        vanishOrder (evalCurve w₁ w₂ xs ys m.prod) hmp ≤ (m.map (ordQ s)).sum := by
      intro m
      induction m using Multiset.induction_on with
      | empty =>
        intro _ _ hmp
        have h1 : evalCurve w₁ w₂ xs ys (0 : Multiset (Polynomial (Polynomial ℤ))).prod = fun _ => 1 :=
          funext fun u => by simp [evalCurve]
        have h0 : iteratedDeriv 0 (evalCurve w₁ w₂ xs ys (0 : Multiset (Polynomial (Polynomial ℤ))).prod) 0 ≠ 0 := by
          rw [h1]; simp
        simp only [Multiset.map_zero, Multiset.sum_zero]
        exact Nat.find_min' hmp h0
      | @cons a t ih =>
        intro hm hdeg_prod hmp
        have ha_ne : a ≠ 0 := hm a (Multiset.mem_cons_self a t)
        have ht_ne : t.prod ≠ 0 :=
          Multiset.prod_ne_zero (fun h => hm 0 (Multiset.mem_cons_of_mem h) rfl)
        have hdeg_split : degX (a ::ₘ t).prod = degX a + degX t.prod := by
          rw [Multiset.prod_cons, degX_mul ha_ne ht_ne]
        have ha_deg : degX a < w₂ := by omega
        have ht_deg : degX t.prod < w₂ := by omega
        have ha_ex := exists_iteratedDeriv_evalCurve_ne_zero hw₂ hcop hxs_ne hys_ne ha_ne ha_deg
        have ht_ex := exists_iteratedDeriv_evalCurve_ne_zero hw₂ hcop hxs_ne hys_ne ht_ne ht_deg
        have hmul_fun : evalCurve w₁ w₂ xs ys (a ::ₘ t).prod =
            evalCurve w₁ w₂ xs ys a * evalCurve w₁ w₂ xs ys t.prod := by
          funext u
          rw [Multiset.prod_cons, evalCurve_mul]
          rfl
        have hmp' : ∃ k, iteratedDeriv k (evalCurve w₁ w₂ xs ys a * evalCurve w₁ w₂ xs ys t.prod) 0 ≠ 0 :=
          hmul_fun ▸ hmp
        have hmul_le : vanishOrder (evalCurve w₁ w₂ xs ys (a ::ₘ t).prod) hmp ≤
            vanishOrder (evalCurve w₁ w₂ xs ys a) ha_ex +
              vanishOrder (evalCurve w₁ w₂ xs ys t.prod) ht_ex := by
          have h1 := vanishOrder_mul_le (contDiff_evalCurve w₁ w₂ xs ys a)
            (contDiff_evalCurve w₁ w₂ xs ys t.prod) ha_ex ht_ex hmp'
          rw [vanishOrder_congr hmul_fun hmp hmp']
          exact h1
        have hih := ih (fun Q hQ => hm Q (Multiset.mem_cons_of_mem hQ)) ht_deg ht_ex
        have ha_ord : ordQ s a = vanishOrder (evalCurve w₁ w₂ xs ys a) ha_ex := by
          have hdif : ordQ s a = vanishOrder (evalCurve w₁ w₂ ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) a)
              (exists_iteratedDeriv_evalCurve_ne_zero hw₂ hcop
                (pow_ne_zero s (Complex.ofReal_ne_zero.mpr hα_pos.ne'))
                (pow_ne_zero s (Complex.ofReal_ne_zero.mpr hβ_pos.ne'))
                ha_ne ha_deg) := by
            dsimp only [ordQ]
            rw [dite_eq_left_of_eq_true (eq_true (And.intro ha_ne ha_deg))]
          exact hdif.trans (vanishOrder_congr rfl _ ha_ex)
        rw [Multiset.map_cons, Multiset.sum_cons, ha_ord]
        omega
    have hM_deg_lt : degX M.prod < w₂ := by
      have hM_eq_P : degX M.prod = degX P := by
        conv_rhs => rw [← hu]
        have huc : (u : Polynomial (Polynomial ℤ)) = u.val := rfl
        rcases (isUnit_bivar_iff_local u.val).mp u.isUnit with hu1 | hum1
        · rw [huc, hu1, mul_one]
        · rw [huc, hum1, show M.prod * (-1 : Polynomial (Polynomial ℤ)) = -M.prod by ring, degX_neg]
      omega
    have hM_ex := exists_iteratedDeriv_evalCurve_ne_zero hw₂ hcop hxs_ne hys_ne
      (Multiset.prod_ne_zero (fun h => hM_ne 0 h rfl)) hM_deg_lt
    have hM_le := hprod_ord M hM_ne hM_deg_lt hM_ex
    have hP_eq_M : vanishOrder (evalCurve w₁ w₂ xs ys P) (hP_ord_ex s) =
        vanishOrder (evalCurve w₁ w₂ xs ys M.prod) hM_ex := by
      have huc : (u : Polynomial (Polynomial ℤ)) = u.val := rfl
      rcases (isUnit_bivar_iff_local u.val).mp u.isUnit with hu1 | hum1
      · have hP_eq : evalCurve w₁ w₂ xs ys P = evalCurve w₁ w₂ xs ys M.prod := by
          rw [← hu, huc, hu1, mul_one]
        exact vanishOrder_congr hP_eq (hP_ord_ex s) hM_ex
      · have hP_eq : evalCurve w₁ w₂ xs ys P = fun u₀ => (-1 : ℂ) * evalCurve w₁ w₂ xs ys M.prod u₀ := by
          funext u₀
          rw [← hu, huc, hum1, evalCurve_mul]
          have hneg1 : evalCurve w₁ w₂ xs ys (-1) u₀ = -1 := by simp [evalCurve]
          rw [hneg1, mul_comm]
        have hcf : ∃ t, iteratedDeriv t (fun u₀ => (-1 : ℂ) * evalCurve w₁ w₂ xs ys M.prod u₀) 0 ≠ 0 :=
          hP_eq ▸ hP_ord_ex s
        have hcm := vanishOrder_const_mul (c := (-1 : ℂ)) (by norm_num)
          (contDiff_evalCurve w₁ w₂ xs ys M.prod) hM_ex hcf
        exact (vanishOrder_congr hP_eq (hP_ord_ex s) hcf).trans hcm
    exact hP_eq_M.le.trans hM_le
  have hsum_ST : S₁ * T₁ ≤ ∑ s ∈ Finset.range S₁,
      vanishOrder (evalCurve w₁ w₂ ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) P) (hP_ord_ex s) := by
    calc S₁ * T₁ = ∑ _s ∈ Finset.range S₁, T₁ := by simp [Finset.sum_const]
      _ ≤ ∑ s ∈ Finset.range S₁,
          vanishOrder (evalCurve w₁ w₂ ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) P) (hP_ord_ex s) :=
        Finset.sum_le_sum fun s hs => hT_le_ord s (Finset.mem_range.mp hs)
  have hsum_swap : ∀ m : Multiset (Polynomial (Polynomial ℤ)),
      ∑ s ∈ Finset.range S₁, (m.map (ordQ s)).sum =
        (m.map (fun Q => ∑ s ∈ Finset.range S₁, ordQ s Q)).sum := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simp
    | @cons Q R ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Finset.sum_add_distrib, ih]
  have hM_bound : ∀ Q ∈ M, ∑ s ∈ Finset.range S₁, ordQ s Q ≤ 3 * degX Q * degY Q + degX Q + degY Q := by
    intro Q hQ
    have hQX_lt : degX Q < L₁ := lt_of_le_of_lt (hQ_le_P Q hQ).1 hPX
    have hQY_lt : degY Q < L₂ := lt_of_le_of_lt (hQ_le_P Q hQ).2 hPY
    have hQ_ne : Q ≠ 0 := hM_ne Q hQ
    have hQ_lt_w₂ : degX Q < w₂ := lt_of_lt_of_le hQX_lt hL₁_le
    have hirr := irreducible_sum_vanishOrder_le (S₁ := S₁) hw₁ hw₂ hcop hα hβ hL₁_le hfreq
      (hM_irr Q hQ) hQX_lt hQY_lt
    have heq_sum : ∑ s ∈ Finset.range S₁, ordQ s Q =
        ∑ s ∈ Finset.range S₁,
          vanishOrder (evalCurve w₁ w₂ ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) Q)
            (exists_iteratedDeriv_evalCurve_ne_zero hw₂ hcop
              (pow_ne_zero s (Complex.ofReal_ne_zero.mpr hα_pos.ne'))
              (pow_ne_zero s (Complex.ofReal_ne_zero.mpr hβ_pos.ne'))
              hQ_ne hQ_lt_w₂) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      have hdif : ordQ s Q = vanishOrder (evalCurve w₁ w₂ ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) Q)
          (exists_iteratedDeriv_evalCurve_ne_zero hw₂ hcop
            (pow_ne_zero s (Complex.ofReal_ne_zero.mpr hα_pos.ne'))
            (pow_ne_zero s (Complex.ofReal_ne_zero.mpr hβ_pos.ne'))
            hQ_ne hQ_lt_w₂) := by
        dsimp only [ordQ]
        rw [dite_eq_left_of_eq_true (eq_true (And.intro hQ_ne hQ_lt_w₂))]
      exact hdif.trans (vanishOrder_congr rfl _ _)
    rw [heq_sum]
    exact hirr
  have hmult_le : (M.map (fun Q => ∑ s ∈ Finset.range S₁, ordQ s Q)).sum ≤
      (M.map (fun Q => 3 * degX Q * degY Q + degX Q + degY Q)).sum :=
    Multiset.sum_map_le_sum_map _ _ hM_bound
  have hM_poly_sum : (M.map (fun Q => 3 * degX Q * degY Q + degX Q + degY Q)).sum =
      3 * (M.map (fun Q => degX Q * degY Q)).sum + (M.map degX).sum + (M.map degY).sum := by
    clear hsum_ST hord_subadd hT_le_ord hsum_swap hM_bound hmult_le
    induction M using Multiset.induction_on with
    | empty => simp
    | @cons Q R ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      rw [ih]
      ring
  have hM_prod_ineq : (M.map (fun Q => degX Q * degY Q)).sum ≤ degX P * degY P := by
    rw [← hM_degX, ← hM_degY]
    exact multiset_sum_mul_le_sum_mul_sum M degX degY
  calc S₁ * T₁ ≤ ∑ s ∈ Finset.range S₁,
        vanishOrder (evalCurve w₁ w₂ ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) P) (hP_ord_ex s) := hsum_ST
    _ ≤ ∑ s ∈ Finset.range S₁, (M.map (ordQ s)).sum :=
        Finset.sum_le_sum fun s _ => hord_subadd s
    _ = (M.map (fun Q => ∑ s ∈ Finset.range S₁, ordQ s Q)).sum := hsum_swap M
    _ ≤ (M.map (fun Q => 3 * degX Q * degY Q + degX Q + degY Q)).sum := hmult_le
    _ = 3 * (M.map (fun Q => degX Q * degY Q)).sum + (M.map degX).sum + (M.map degY).sum := hM_poly_sum
    _ ≤ 3 * (degX P * degY P) + degX P + degY P := by
        rw [hM_degX, hM_degY]
        nlinarith
    _ = 3 * degX P * degY P + degX P + degY P := by ring

theorem exists_gm2_deriv_ne_zero {w₁ w₂ L₁ L₂ S₁ T₁ : ℕ} (hw₁ : 1 ≤ w₁) (hw₂ : 1 ≤ w₂)
    (hcop : Nat.Coprime w₁ w₂) {α_r β_r : ℝ} (hα : 1 < α_r) (hβ : 1 < β_r)
    (hL₁_pos : 1 ≤ L₁) (hL₂_pos : 1 ≤ L₂) (hL₁_le : L₁ ≤ w₂)
    (hfreq : Function.Injective (fun p : Fin L₁ × Fin L₂ =>
      (p.1.1 : ℝ) * Real.log α_r + (p.2.1 : ℝ) * Real.log β_r))
    {P : Polynomial (Polynomial ℤ)} (hP : P ≠ 0) (hPX : degX P < L₁) (hPY : degY P < L₂)
    (hcount : 3 * L₁ * L₂ ≤ S₁ * T₁) :
    ∃ s₀ < S₁, ∃ t₀ < T₁,
      bivarEval ((α_r : ℂ) ^ s₀) ((β_r : ℂ) ^ s₀) ((eulerDeriv w₁ w₂)^[t₀] P) ≠ 0 := by
  by_contra hvan
  push Not at hvan
  have hle := gm2_deriv_zero_count_le hw₁ hw₂ hcop hα hβ hL₁_pos hL₂_pos hL₁_le hfreq hP hPX hPY hvan
  have hlt : 3 * degX P * degY P + degX P + degY P < 3 * L₁ * L₂ := by
    zify
    have h1 : (degX P : ℤ) ≤ (L₁ : ℤ) - 1 := by omega
    have h2 : (degY P : ℤ) ≤ (L₂ : ℤ) - 1 := by omega
    have hL1 : (1 : ℤ) ≤ L₁ := by exact_mod_cast hL₁_pos
    have hL2 : (1 : ℤ) ≤ L₂ := by exact_mod_cast hL₂_pos
    have hprod : (degX P : ℤ) * (degY P : ℤ) ≤ ((L₁ : ℤ) - 1) * ((L₂ : ℤ) - 1) :=
      mul_le_mul h1 h2 (Int.natCast_nonneg _) (by omega)
    nlinarith
  omega

/-! ## Section 3A: Sharp Approximate Multiplicity Schwarz Interpolation (`approx_schwarz_interpolation_bound_mult_sharp`) -/

/-- Rescaled unit-coefficient truncated inverse `(1 + X/δ)^(-1)` mod `X ^ T`, factoring out `δ⁻¹`. -/
noncomputable def geomInvPolyUnit (T : ℕ) (δ : ℂ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range T, Polynomial.C ((-1 : ℂ) ^ j * δ⁻¹ ^ j) * Polynomial.X ^ j

theorem coeff_geomInvPolyUnit (T : ℕ) (δ : ℂ) (j : ℕ) :
    (geomInvPolyUnit T δ).coeff j = if j < T then (-1 : ℂ) ^ j * δ⁻¹ ^ j else 0 := by
  unfold geomInvPolyUnit
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hj
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [hb.symm]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hj) hnot
  · refine Finset.sum_eq_zero fun b hb => ?_
    have hne : j ≠ b := by
      have hb' := Finset.mem_range.mp hb
      omega
    simp [hne]

theorem geomInvPoly_eq_C_inv_mul_unit (T : ℕ) (δ : ℂ) :
    geomInvPoly T δ = Polynomial.C (δ⁻¹) * geomInvPolyUnit T δ := by
  unfold geomInvPoly geomInvPolyUnit
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, ← Polynomial.C_mul]
  congr 2
  rw [pow_succ']
  ring

theorem norm_coeff_geomInvPolyUnit_le (T : ℕ) {δ : ℂ} (hδ : 1 ≤ ‖δ‖) (j : ℕ) :
    ‖(geomInvPolyUnit T δ).coeff j‖ ≤ 1 := by
  rw [coeff_geomInvPolyUnit]
  split_ifs with hj
  · rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_inv]
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hδ)
  · simp

theorem truncPoly_C_mul (T : ℕ) (c : ℂ) (P : Polynomial ℂ) :
    truncPoly T (Polynomial.C c * P) = Polynomial.C c * truncPoly T P := by
  unfold truncPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.C_mul, mul_assoc]

theorem prod_range_sub_eq_factorial (s : ℕ) :
    ∏ u ∈ Finset.range s, (s - u) = s.factorial := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.prod_range_succ']
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, ih, Nat.factorial_succ, mul_comm]

theorem prod_erase_norm_sub_eq_factorial {S s : ℕ} (hs : s < S) :
    ∏ u ∈ (Finset.range S).erase s, ‖(s : ℂ) - (u : ℂ)‖ =
      (s.factorial : ℝ) * ((S - 1 - s).factorial : ℝ) := by
  have hdisj : Disjoint (Finset.range s) (Finset.Ioo s S) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    rw [Finset.mem_range] at hu1
    rw [Finset.mem_Ioo] at hu2
    omega
  have hunion : (Finset.range S).erase s = Finset.range s ∪ Finset.Ioo s S := by
    ext u
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ioo]
    omega
  rw [hunion, Finset.prod_union hdisj]
  congr 1
  · have hleft : ∏ u ∈ Finset.range s, ‖(s : ℂ) - (u : ℂ)‖ =
        ((∏ u ∈ Finset.range s, (s - u) : ℕ) : ℝ) := by
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun u hu => ?_
      have hu_lt : u < s := Finset.mem_range.mp hu
      have hcast : ((s : ℂ) - (u : ℂ)) = (((s - u : ℕ) : ℝ) : ℂ) := by
        rw [Nat.cast_sub hu_lt.le]
        push_cast
        ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [hleft, prod_range_sub_eq_factorial]
  · have hbij : ∏ u ∈ Finset.Ioo s S, ‖(s : ℂ) - (u : ℂ)‖ =
        ((∏ k ∈ Finset.range (S - 1 - s), (k + 1) : ℕ) : ℝ) := by
      rw [Nat.cast_prod]
      refine Finset.prod_nbij' (fun u => u - (s + 1)) (fun k => s + 1 + k) ?_ ?_ ?_ ?_ ?_
      · intro u hu
        rw [Finset.mem_Ioo] at hu
        rw [Finset.mem_range]
        omega
      · intro k hk
        rw [Finset.mem_range] at hk
        rw [Finset.mem_Ioo]
        omega
      · intro u hu
        rw [Finset.mem_Ioo] at hu
        omega
      · intro k _
        omega
      · intro u hu
        rw [Finset.mem_Ioo] at hu
        have hcast : ((s : ℂ) - (u : ℂ)) = -((((u - (s + 1) + 1 : ℕ) : ℝ) : ℂ)) := by
          have hsub : u - (s + 1) + 1 = u - s := by omega
          rw [hsub, Nat.cast_sub hu.1.le]
          push_cast
          ring
        rw [hcast, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    have hfac_nat : ∀ m : ℕ, ∏ k ∈ Finset.range m, (k + 1) = m.factorial := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.prod_range_succ, ihm, Nat.factorial_succ, mul_comm]
    rw [hbij, hfac_nat (S - 1 - s)]

theorem factorial_pair_lower_bound {S s : ℕ} (hS : 2 ≤ S) (hs : s < S) :
    ((S : ℝ) / 12) ^ (S - 1) ≤ (s.factorial : ℝ) * ((S - 1 - s).factorial : ℝ) := by
  let m : ℕ := S - 1
  have hm1 : 1 ≤ m := by omega
  have hsm : s ≤ m := by omega
  have hS_le_2m : (S : ℝ) ≤ 2 * (m : ℝ) := by
    exact_mod_cast (show S ≤ 2 * m by omega)
  have hm_fac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hexp_pow : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp (m : ℝ) :=
    Real.pow_div_factorial_le_exp (m : ℝ) (Nat.cast_nonneg m) m
  have hexp_le_3 : Real.exp (m : ℝ) ≤ (3 : ℝ) ^ m := by
    have h1 : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by
      rw [← Real.exp_nat_mul, mul_one]
    have he3 : Real.exp 1 ≤ (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
    rw [h1]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le he3 m
  have hm_pow_le_fac : (m : ℝ) ^ m ≤ (3 : ℝ) ^ m * (m.factorial : ℝ) := by
    have h1 : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ (3 : ℝ) ^ m := hexp_pow.trans hexp_le_3
    have h2 := (div_le_iff₀ hm_fac_pos).mp h1
    simpa [mul_comm] using h2
  have hchoose_le : (m.choose s : ℝ) ≤ (2 : ℝ) ^ m := by
    have hnat : m.choose s ≤ 2 ^ m := by
      rw [← Nat.sum_range_choose m]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    exact_mod_cast hnat
  have hchoose_eq : (m.choose s : ℝ) * ((s.factorial : ℝ) * ((m - s).factorial : ℝ)) =
      (m.factorial : ℝ) := by
    rw [← mul_assoc]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hsm
  have hm_prod_le : (m : ℝ) ^ m ≤ (6 : ℝ) ^ m * ((s.factorial : ℝ) * ((m - s).factorial : ℝ)) := by
    calc (m : ℝ) ^ m ≤ (3 : ℝ) ^ m * (m.factorial : ℝ) := hm_pow_le_fac
      _ = (3 : ℝ) ^ m * ((m.choose s : ℝ) * ((s.factorial : ℝ) * ((m - s).factorial : ℝ))) := by
          rw [hchoose_eq]
      _ ≤ (3 : ℝ) ^ m * ((2 : ℝ) ^ m * ((s.factorial : ℝ) * ((m - s).factorial : ℝ))) := by
          gcongr
      _ = (6 : ℝ) ^ m * ((s.factorial : ℝ) * ((m - s).factorial : ℝ)) := by
          rw [← mul_assoc, ← mul_pow]
          norm_num
  have hbase : (S : ℝ) / 12 ≤ (m : ℝ) / 6 := by linarith
  have hpow_le : ((S : ℝ) / 12) ^ m ≤ ((m : ℝ) / 6) ^ m :=
    pow_le_pow_left₀ (by positivity) hbase m
  have hm_div_6 : ((m : ℝ) / 6) ^ m ≤ (s.factorial : ℝ) * ((m - s).factorial : ℝ) := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    simpa [mul_comm] using hm_prod_le
  exact hpow_le.trans hm_div_6

/-- **Sharp Approximate Multiplicity Schwarz Interpolation Bound (`2 ≤ S`, `1 ≤ T`, `S ≤ r`):**
Improves `approx_schwarz_interpolation_bound_mult` by replacing `(6 * r) ^ (S * T)` with
`(72 * r / S) ^ (S * T)` via factorial denominator cancellation `s! * (S - 1 - s)! ≥ (S / 12)^(S - 1)`,
eliminating the spurious `B^3 log B` loss when `r = O(S)`. -/
theorem approx_schwarz_interpolation_bound_mult_sharp {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {S T : ℕ} (hS2 : 2 ≤ S) (hT1 : 1 ≤ T)
    {r M_R ε : ℝ} (hSr : (S : ℝ) ≤ r) (hMR : 0 ≤ M_R) (hε : 0 ≤ ε)
    (hderiv : ∀ s : ℕ, s < S → ∀ t : ℕ, t < T → ‖iteratedDeriv t F (s : ℂ)‖ ≤ ε)
    (hcircle : ∀ w : ℂ, ‖w‖ = 5 * r → ‖F w‖ ≤ M_R)
    {z₀ : ℂ} (hz₀ : ‖z₀‖ ≤ r) :
    ‖F z₀‖ ≤
      M_R * (1 / 2 : ℝ) ^ (S * T) +
        2 * ε * (S : ℝ) * (2 : ℝ) ^ ((S + 2) * T) * (6 * r) ^ (2 * T) *
          (72 * r / (S : ℝ)) ^ (S * T) := by
  classical
  have hS1 : 1 ≤ S := by omega
  have hr1 : (1 : ℝ) ≤ r := le_trans (by exact_mod_cast hS1) hSr
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS1
  let prodLinear : ℕ → Polynomial ℂ := fun s =>
    ∏ u ∈ (Finset.range S).erase s, (Polynomial.C ((s : ℂ) - (u : ℂ)) + Polynomial.X) ^ T
  let Qinv : ℕ → Polynomial ℂ := fun s =>
    ∏ u ∈ (Finset.range S).erase s, (geomInvPoly T ((s : ℂ) - (u : ℂ))) ^ T
  let QinvUnit : ℕ → Polynomial ℂ := fun s =>
    ∏ u ∈ (Finset.range S).erase s, (geomInvPolyUnit T ((s : ℂ) - (u : ℂ))) ^ T
  let Pjet : ℕ → Polynomial ℂ := fun s =>
    ∑ t ∈ Finset.range T, Polynomial.C (((t.factorial : ℂ)⁻¹) * iteratedDeriv t F (s : ℂ)) *
      Polynomial.X ^ t
  let H : ℂ → ℂ := fun z =>
    ∑ s ∈ Finset.range S, (Pjet s * truncPoly T (Qinv s) * prodLinear s).eval (z - (s : ℂ))
  have hH_diff : Differentiable ℂ H := by
    unfold H
    refine Differentiable.fun_sum fun s _ => ?_
    exact (Pjet s * truncPoly T (Qinv s) * prodLinear s).differentiable.comp
      (differentiable_id.sub (differentiable_const (s : ℂ)))
  -- Step 1: `X ^ T ∣ prodLinear s * truncPoly T (Qinv s) - 1`.
  have hdiv_one : ∀ s ∈ Finset.range S,
      (Polynomial.X : Polynomial ℂ) ^ T ∣ prodLinear s * truncPoly T (Qinv s) - 1 := by
    intro s _
    have hprod_div : (Polynomial.X : Polynomial ℂ) ^ T ∣ prodLinear s * Qinv s - 1 := by
      have hmul : prodLinear s * Qinv s =
          ∏ u ∈ (Finset.range S).erase s,
            ((Polynomial.C ((s : ℂ) - (u : ℂ)) + Polynomial.X) *
              geomInvPoly T ((s : ℂ) - (u : ℂ))) ^ T := by
        unfold prodLinear Qinv
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun u _ => ?_
        rw [mul_pow]
      rw [hmul]
      have hgen : ∀ A : Finset ℕ, (∀ u ∈ A, u ≠ s) →
          (Polynomial.X : Polynomial ℂ) ^ T ∣
            (∏ u ∈ A, ((Polynomial.C ((s : ℂ) - (u : ℂ)) + Polynomial.X) *
              geomInvPoly T ((s : ℂ) - (u : ℂ))) ^ T) - 1 := by
        intro A hA
        induction A using Finset.induction with
        | empty => simp
        | insert a t hat ih =>
          rw [Finset.prod_insert hat]
          have hne_as : (s : ℂ) - (a : ℂ) ≠ 0 := by
            intro h0
            apply hA a (Finset.mem_insert_self a t)
            exact Nat.cast_injective (sub_eq_zero.mp h0).symm
          have ha_dvd : (Polynomial.X : Polynomial ℂ) ^ T ∣
              ((Polynomial.C ((s : ℂ) - (a : ℂ)) + Polynomial.X) *
                geomInvPoly T ((s : ℂ) - (a : ℂ))) ^ T - 1 :=
            X_pow_dvd_pow_sub_one_of_dvd (X_pow_dvd_mul_geomInvPoly_sub_one T hne_as) T
          exact X_pow_dvd_mul_sub_one_of_dvd ha_dvd (ih fun u hu => hA u (Finset.mem_insert_of_mem hu))
      exact hgen ((Finset.range S).erase s) fun u hu => (Finset.mem_erase.mp hu).1
    have htrunc_div : (Polynomial.X : Polynomial ℂ) ^ T ∣ Qinv s - truncPoly T (Qinv s) :=
      X_pow_dvd_sub_truncPoly T (Qinv s)
    have hrew : prodLinear s * truncPoly T (Qinv s) - 1 =
        (prodLinear s * Qinv s - 1) - prodLinear s * (Qinv s - truncPoly T (Qinv s)) := by ring
    rw [hrew]
    exact dvd_sub hprod_div (dvd_mul_of_dvd_right htrunc_div _)
  -- Step 2: `iteratedDeriv t (fun z => F z - H z) (s₀ : ℂ) = 0` for all `s₀ < S, t < T`.
  have hvan : ∀ s₀ ∈ Finset.range S, ∀ t < T,
      iteratedDeriv t (fun z => F z - H z) (s₀ : ℂ) = 0 := by
    intro s₀ hs₀ t ht
    obtain ⟨R₀, hR₀⟩ := hdiv_one s₀ hs₀
    have hF_an : AnalyticAt ℂ (fun w : ℂ => F (w + (s₀ : ℂ))) 0 :=
      (hF.comp (differentiable_id.add (differentiable_const _))).analyticAt 0
    obtain ⟨G, hG_an, hG_eq⟩ := hF_an.exists_eq_sum_add_pow_mul T
    have hPjet_eval : ∀ w : ℂ,
        ∑ i ∈ Finset.range T,
          (w ^ i / (i.factorial : ℂ)) • iteratedDeriv i (fun u : ℂ => F (u + (s₀ : ℂ))) 0 =
        (Pjet s₀).eval w := by
      intro w
      unfold Pjet
      rw [Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcomp : iteratedDeriv i (fun u : ℂ => F (u + (s₀ : ℂ))) 0 = iteratedDeriv i F (s₀ : ℂ) := by
        simpa using congrFun (iteratedDeriv_comp_add_const i F (s₀ : ℂ)) 0
      rw [hcomp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        smul_eq_mul]
      ring
    have hother : ∀ s ∈ (Finset.range S).erase s₀,
        ∃ P_other : Polynomial ℂ, ∀ w : ℂ,
          (Pjet s * truncPoly T (Qinv s) * prodLinear s).eval (w + (s₀ : ℂ) - (s : ℂ)) =
            w ^ T * P_other.eval w := by
      intro s hs
      have hs₀_mem : s₀ ∈ (Finset.range S).erase s :=
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hs).1.symm, hs₀⟩
      have hProd_eq : prodLinear s = (Polynomial.C ((s : ℂ) - (s₀ : ℂ)) + Polynomial.X) ^ T *
          ∏ u ∈ ((Finset.range S).erase s).erase s₀,
            (Polynomial.C ((s : ℂ) - (u : ℂ)) + Polynomial.X) ^ T := by
        unfold prodLinear
        rw [← Finset.mul_prod_erase ((Finset.range S).erase s)
          (fun u => (Polynomial.C ((s : ℂ) - (u : ℂ)) + Polynomial.X) ^ T) hs₀_mem]
      let P_base : Polynomial ℂ :=
        Pjet s * truncPoly T (Qinv s) *
          ∏ u ∈ ((Finset.range S).erase s).erase s₀,
            (Polynomial.C ((s : ℂ) - (u : ℂ)) + Polynomial.X) ^ T
      refine ⟨P_base.comp (Polynomial.X + Polynomial.C ((s₀ : ℂ) - (s : ℂ))), fun w => ?_⟩
      have hX_val : (Polynomial.C ((s : ℂ) - (s₀ : ℂ)) + Polynomial.X).eval (w + (s₀ : ℂ) - (s : ℂ)) = w := by
        simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
        ring
      have hP_eval : (prodLinear s).eval (w + (s₀ : ℂ) - (s : ℂ)) =
          w ^ T * (∏ u ∈ ((Finset.range S).erase s).erase s₀,
            (Polynomial.C ((s : ℂ) - (u : ℂ)) + Polynomial.X) ^ T).eval (w + (s₀ : ℂ) - (s : ℂ)) := by
        rw [hProd_eq, Polynomial.eval_mul, Polynomial.eval_pow, hX_val]
      have hcomp_eval : (P_base.comp (Polynomial.X + Polynomial.C ((s₀ : ℂ) - (s : ℂ)))).eval w =
          (Pjet s).eval (w + (s₀ : ℂ) - (s : ℂ)) *
            (truncPoly T (Qinv s)).eval (w + (s₀ : ℂ) - (s : ℂ)) *
            (∏ u ∈ ((Finset.range S).erase s).erase s₀,
              (Polynomial.C ((s : ℂ) - (u : ℂ)) + Polynomial.X) ^ T).eval (w + (s₀ : ℂ) - (s : ℂ)) := by
        dsimp only [P_base]
        rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
          show w + ((s₀ : ℂ) - (s : ℂ)) = w + (s₀ : ℂ) - (s : ℂ) by ring,
          Polynomial.eval_mul, Polynomial.eval_mul]
      simp only [Polynomial.eval_mul, hP_eval, hcomp_eval]
      ring
    choose P_other hP_other using hother
    let E_rem : ℂ → ℂ := fun w =>
      G w - (Pjet s₀ * R₀).eval w -
        ∑ s ∈ (Finset.range S).erase s₀,
          (if h : s ∈ (Finset.range S).erase s₀ then (P_other s h).eval w else 0)
    have hE_an : AnalyticAt ℂ E_rem 0 := by
      have h1 : AnalyticAt ℂ (fun w => (Pjet s₀ * R₀).eval w) 0 :=
        (Polynomial.differentiable _).analyticAt 0
      have h2 : AnalyticAt ℂ (fun w => ∑ s ∈ (Finset.range S).erase s₀,
          if h : s ∈ (Finset.range S).erase s₀ then (P_other s h).eval w else 0) 0 := by
        refine Finset.analyticAt_fun_sum _ fun s hs => ?_
        have heq : (fun w => if h : s ∈ (Finset.range S).erase s₀ then (P_other s h).eval w else 0) =
            fun w => (P_other s hs).eval w := funext fun w => by simp [hs]
        rw [heq]
        exact (Polynomial.differentiable _).analyticAt 0
      exact (hG_an.sub h1).sub h2
    have hFH_eq : ∀ w : ℂ, F (w + (s₀ : ℂ)) - H (w + (s₀ : ℂ)) = w ^ T * E_rem w := by
      intro w
      have hH_split : H (w + (s₀ : ℂ)) =
          (Pjet s₀ * truncPoly T (Qinv s₀) * prodLinear s₀).eval (w + (s₀ : ℂ) - (s₀ : ℂ)) +
            ∑ s ∈ (Finset.range S).erase s₀,
              (Pjet s * truncPoly T (Qinv s) * prodLinear s).eval (w + (s₀ : ℂ) - (s : ℂ)) := by
        unfold H
        rw [← Finset.add_sum_erase (Finset.range S) _ hs₀]
      have hs₀_term : (Pjet s₀ * truncPoly T (Qinv s₀) * prodLinear s₀).eval (w + (s₀ : ℂ) - (s₀ : ℂ)) =
          (Pjet s₀).eval w + w ^ T * (Pjet s₀ * R₀).eval w := by
        have harg : w + (s₀ : ℂ) - (s₀ : ℂ) = w := by ring
        rw [harg]
        have hR₀_eval : (prodLinear s₀).eval w * (truncPoly T (Qinv s₀)).eval w =
            1 + w ^ T * R₀.eval w := by
          have h1 := congrArg (Polynomial.eval w) hR₀
          simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one,
            Polynomial.eval_pow, Polynomial.eval_X] at h1
          linear_combination h1
        simp only [Polynomial.eval_mul]
        calc (Pjet s₀).eval w * (truncPoly T (Qinv s₀)).eval w * (prodLinear s₀).eval w
            = (Pjet s₀).eval w * ((prodLinear s₀).eval w * (truncPoly T (Qinv s₀)).eval w) := by ring
          _ = (Pjet s₀).eval w * (1 + w ^ T * R₀.eval w) := by rw [hR₀_eval]
          _ = (Pjet s₀).eval w + w ^ T * ((Pjet s₀).eval w * R₀.eval w) := by ring
      have hsum_other : ∑ s ∈ (Finset.range S).erase s₀,
            (Pjet s * truncPoly T (Qinv s) * prodLinear s).eval (w + (s₀ : ℂ) - (s : ℂ)) =
          w ^ T * ∑ s ∈ (Finset.range S).erase s₀,
            (if h : s ∈ (Finset.range S).erase s₀ then (P_other s h).eval w else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        simp only [hs, ↓reduceDIte, hP_other s hs]
      have hFw : F (w + (s₀ : ℂ)) = (Pjet s₀).eval w + w ^ T * G w := by
        have h1 := hG_eq w
        rw [hPjet_eval w, smul_eq_mul] at h1
        exact h1
      rw [hFw, hH_split, hs₀_term, hsum_other]
      dsimp only [E_rem]
      ring
    have hcomp_deriv : iteratedDeriv t (fun z => F z - H z) (s₀ : ℂ) =
        iteratedDeriv t (fun w => w ^ T * E_rem w) 0 := by
      have h1 : (fun w => F (w + (s₀ : ℂ)) - H (w + (s₀ : ℂ))) = fun w => w ^ T * E_rem w :=
        funext hFH_eq
      rw [← h1]
      simpa using (congrFun (iteratedDeriv_comp_add_const t (fun z => F z - H z) (s₀ : ℂ)) 0).symm
    rw [hcomp_deriv]
    have hpow_sm : ContDiffAt ℂ t (fun w : ℂ => w ^ T) 0 :=
      ((analyticAt_id.pow T).contDiffAt).of_le le_top
    have hE_sm : ContDiffAt ℂ t E_rem 0 := hE_an.contDiffAt.of_le le_top
    change iteratedDeriv t ((fun w : ℂ => w ^ T) * E_rem) 0 = 0
    rw [iteratedDeriv_mul (n := t) (x := (0 : ℂ)) hpow_sm hE_sm]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjt : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjT : j < T := lt_of_le_of_lt hjt ht
    have hpoly_pow : (fun w : ℂ => w ^ T) = fun w : ℂ => (Polynomial.X ^ T : Polynomial ℂ).eval w := by
      funext w; simp
    rw [hpoly_pow, PiTower.BorelDworkRationality.iteratedDeriv_polynomial_eval_zero,
      Polynomial.coeff_X_pow]
    simp [hjT.ne]
  -- Step 3: Sharp bound `‖H w‖ ≤ B_H` for all `‖w‖ ≤ 5 * r`.
  let B_H : ℝ := ε * (S : ℝ) * (2 : ℝ) ^ ((S + 2) * T) * (6 * r) ^ (2 * T) *
    (72 * r / (S : ℝ)) ^ (S * T)
  have hBH_nonneg : 0 ≤ B_H := by dsimp only [B_H]; positivity
  have hratio_ge1 : (1 : ℝ) ≤ 72 * r / (S : ℝ) := by
    rw [one_le_div hS_pos]
    linarith
  have hH_bound : ∀ w : ℂ, ‖w‖ ≤ 5 * r → ‖H w‖ ≤ B_H := by
    intro w hw
    have h6r1 : (1 : ℝ) ≤ 6 * r := by linarith
    unfold H
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ s ∈ Finset.range S,
        ‖(Pjet s * truncPoly T (Qinv s) * prodLinear s).eval (w - (s : ℂ))‖ ≤
          ε * (T : ℝ) ^ 2 * (2 : ℝ) ^ (S * T) * (6 * r) ^ (2 * T) *
            (72 * r / (S : ℝ)) ^ (S * T) := by
      intro s hs
      have hs_lt : s < S := Finset.mem_range.mp hs
      have hs_le : (s : ℝ) ≤ r := le_trans (by exact_mod_cast hs_lt.le) hSr
      have hz_norm : ‖w - (s : ℂ)‖ ≤ 6 * r := by
        calc ‖w - (s : ℂ)‖ ≤ ‖w‖ + ‖(s : ℂ)‖ := norm_sub_le _ _
          _ = ‖w‖ + (s : ℝ) := by simp
          _ ≤ 5 * r + r := add_le_add hw hs_le
          _ = 6 * r := by ring
      have hP_bd : ‖(Pjet s).eval (w - (s : ℂ))‖ ≤ (T : ℝ) * ε * (6 * r) ^ T := by
        unfold Pjet
        rw [Polynomial.eval_finsetSum]
        refine (norm_sum_le _ _).trans ?_
        calc ∑ t ∈ Finset.range T,
              ‖(Polynomial.C (((t.factorial : ℂ)⁻¹) * iteratedDeriv t F (s : ℂ)) *
                Polynomial.X ^ t).eval (w - (s : ℂ))‖
            ≤ ∑ _t ∈ Finset.range T, ε * (6 * r) ^ T := by
              refine Finset.sum_le_sum fun t ht => ?_
              have ht_lt : t < T := Finset.mem_range.mp ht
              simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
                norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
              have hfac1 : (t.factorial : ℝ)⁻¹ ≤ 1 := by
                apply inv_le_one_of_one_le₀
                exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos t)
              have hd_le : ‖iteratedDeriv t F (s : ℂ)‖ ≤ ε := hderiv s hs_lt t ht_lt
              have hcoef : (t.factorial : ℝ)⁻¹ * ‖iteratedDeriv t F (s : ℂ)‖ ≤ ε := by
                calc (t.factorial : ℝ)⁻¹ * ‖iteratedDeriv t F (s : ℂ)‖
                    ≤ 1 * ε := mul_le_mul hfac1 hd_le (norm_nonneg _) zero_le_one
                  _ = ε := one_mul _
              have hz_pow : ‖w - (s : ℂ)‖ ^ t ≤ (6 * r) ^ T :=
                (pow_le_pow_left₀ (norm_nonneg _) hz_norm t).trans (pow_le_pow_right₀ h6r1 ht_lt.le)
              exact mul_le_mul hcoef hz_pow (by positivity) hε
          _ = (T : ℝ) * ε * (6 * r) ^ T := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
      let c_s : ℂ := ∏ u ∈ (Finset.range S).erase s, ((s : ℂ) - (u : ℂ))⁻¹ ^ T
      have hQinv_eq : Qinv s = Polynomial.C c_s * QinvUnit s := by
        unfold Qinv QinvUnit
        have hprod : ∏ u ∈ (Finset.range S).erase s, (geomInvPoly T ((s : ℂ) - (u : ℂ))) ^ T =
            ∏ u ∈ (Finset.range S).erase s,
              Polynomial.C (((s : ℂ) - (u : ℂ))⁻¹ ^ T) *
                (geomInvPolyUnit T ((s : ℂ) - (u : ℂ))) ^ T := by
          refine Finset.prod_congr rfl fun u _ => ?_
          rw [geomInvPoly_eq_C_inv_mul_unit, mul_pow, Polynomial.C_pow]
        rw [hprod, Finset.prod_mul_distrib]
        congr 1
        exact (map_prod Polynomial.C _ _).symm
      have htrunc_Q_eq : truncPoly T (Qinv s) = Polynomial.C c_s * truncPoly T (QinvUnit s) := by
        rw [hQinv_eq, truncPoly_C_mul]
      have hc_s_bd : ‖c_s‖ ≤ (((S : ℝ) / 12) ^ (S - 1))⁻¹ ^ T := by
        have hprod_norm : ‖c_s‖ = ((∏ u ∈ (Finset.range S).erase s, ‖(s : ℂ) - (u : ℂ)‖)⁻¹) ^ T := by
          dsimp only [c_s]
          rw [norm_prod]
          simp_rw [norm_pow, norm_inv]
          rw [Finset.prod_pow]
          congr 1
          simp only [Finset.prod_inv_distrib]
        rw [hprod_norm, prod_erase_norm_sub_eq_factorial hs_lt]
        refine pow_le_pow_left₀ (by positivity) ?_ T
        have hS12_pos : (0 : ℝ) < (S : ℝ) / 12 := by positivity
        exact inv_anti₀ (pow_pos hS12_pos _) (factorial_pair_lower_bound hS2 hs_lt)
      have hQunit_bd : ‖(truncPoly T (QinvUnit s)).eval (w - (s : ℂ))‖ ≤
          (T : ℝ) * (2 : ℝ) ^ (S * T) * (6 * r) ^ T := by
        have hcoeff_bd : ∀ k : ℕ, k < T → ‖(QinvUnit s).coeff k‖ ≤ (2 : ℝ) ^ (S * T) := by
          intro k hk
          have hdy := norm_coeff_prod_pow_dyadic ((Finset.range S).erase s)
            (fun u => geomInvPolyUnit T ((s : ℂ) - (u : ℂ))) T
            (fun u hu j => by
              have hus : u ≠ s := (Finset.mem_erase.mp hu).1
              have hge1 : (1 : ℝ) ≤ ‖(s : ℂ) - (u : ℂ)‖ := by
                have hdiff_Z : (s : ℤ) - (u : ℤ) ≠ 0 := by omega
                have hcast : ((s : ℂ) - (u : ℂ)) = (((s : ℤ) - (u : ℤ) : ℤ) : ℂ) := by push_cast; ring
                rw [hcast, Complex.norm_intCast]
                exact_mod_cast Int.one_le_abs hdiff_Z
              exact norm_coeff_geomInvPolyUnit_le T hge1 j) k
          have hcard : ((Finset.range S).erase s).card = S - 1 := by
            rw [Finset.card_erase_of_mem hs, Finset.card_range]
          rw [hcard] at hdy
          have hexp : (S - 1) * T + k ≤ S * T := by
            have hS_sub : S - 1 + 1 = S := Nat.sub_add_cancel hS1
            calc (S - 1) * T + k ≤ (S - 1) * T + T := Nat.add_le_add_left hk.le _
              _ = (S - 1 + 1) * T := by ring
              _ = S * T := by rw [hS_sub]
          exact hdy.trans (pow_le_pow_right₀ (by norm_num) hexp)
        unfold truncPoly
        rw [Polynomial.eval_finsetSum]
        refine (norm_sum_le _ _).trans ?_
        calc ∑ k ∈ Finset.range T,
              ‖(Polynomial.C ((QinvUnit s).coeff k) * Polynomial.X ^ k).eval (w - (s : ℂ))‖
            ≤ ∑ _k ∈ Finset.range T, (2 : ℝ) ^ (S * T) * (6 * r) ^ T := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk_lt : k < T := Finset.mem_range.mp hk
              simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
                norm_mul, norm_pow]
              have hz_pow : ‖w - (s : ℂ)‖ ^ k ≤ (6 * r) ^ T :=
                (pow_le_pow_left₀ (norm_nonneg _) hz_norm k).trans (pow_le_pow_right₀ h6r1 hk_lt.le)
              exact mul_le_mul (hcoeff_bd k hk_lt) hz_pow (by positivity) (by positivity)
          _ = (T : ℝ) * (2 : ℝ) ^ (S * T) * (6 * r) ^ T := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
      have hProd_bd : ‖(prodLinear s).eval (w - (s : ℂ))‖ ≤ (6 * r) ^ ((S - 1) * T) := by
        unfold prodLinear
        rw [Polynomial.eval_prod, norm_prod]
        have hfac : ∀ u ∈ (Finset.range S).erase s,
            ‖((Polynomial.C ((s : ℂ) - (u : ℂ)) + Polynomial.X) ^ T).eval (w - (s : ℂ))‖ ≤
              (6 * r) ^ T := by
          intro u hu
          have hu_lt : u < S := Finset.mem_range.mp (Finset.mem_of_mem_erase hu)
          have hu_le : (u : ℝ) ≤ r := le_trans (by exact_mod_cast hu_lt.le) hSr
          rw [Polynomial.eval_pow, norm_pow]
          have harg : (Polynomial.C ((s : ℂ) - (u : ℂ)) + Polynomial.X).eval (w - (s : ℂ)) = w - (u : ℂ) := by
            simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]; ring
          rw [harg]
          have hwu : ‖w - (u : ℂ)‖ ≤ 6 * r := by
            calc ‖w - (u : ℂ)‖ ≤ ‖w‖ + ‖(u : ℂ)‖ := norm_sub_le _ _
              _ = ‖w‖ + (u : ℝ) := by simp
              _ ≤ 5 * r + r := add_le_add hw hu_le
              _ = 6 * r := by ring
          exact pow_le_pow_left₀ (norm_nonneg _) hwu T
        calc ∏ u ∈ (Finset.range S).erase s,
              ‖((Polynomial.C ((s : ℂ) - (u : ℂ)) + Polynomial.X) ^ T).eval (w - (s : ℂ))‖
            ≤ ∏ _u ∈ (Finset.range S).erase s, (6 * r) ^ T :=
              Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hfac
          _ = ((6 * r) ^ T) ^ ((Finset.range S).erase s).card := by simp
          _ = (6 * r) ^ ((S - 1) * T) := by
              rw [Finset.card_erase_of_mem hs, Finset.card_range, ← pow_mul, mul_comm T (S - 1)]
      have hcp : (((S : ℝ) / 12) ^ (S - 1))⁻¹ ^ T * (6 * r) ^ ((S - 1) * T) ≤
          (72 * r / (S : ℝ)) ^ (S * T) := by
        have hpow1 : (((S : ℝ) / 12) ^ (S - 1))⁻¹ ^ T = (((S : ℝ) / 12)⁻¹) ^ ((S - 1) * T) := by
          rw [← inv_pow, ← pow_mul, mul_comm (S - 1) T]
        have hdiv : ((S : ℝ) / 12)⁻¹ * (6 * r) = 72 * r / (S : ℝ) := by
          field_simp [hS_pos.ne']; ring
        have hmul_eq : (((S : ℝ) / 12) ^ (S - 1))⁻¹ ^ T * (6 * r) ^ ((S - 1) * T) =
            (72 * r / (S : ℝ)) ^ ((S - 1) * T) := by
          rw [hpow1, ← mul_pow, hdiv]
        rw [hmul_eq]
        exact pow_le_pow_right₀ hratio_ge1 (Nat.mul_le_mul_right T (Nat.sub_le S 1))
      rw [htrunc_Q_eq, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul,
        Polynomial.eval_C, norm_mul, norm_mul, norm_mul]
      calc ‖(Pjet s).eval (w - (s : ℂ))‖ *
            (‖c_s‖ * ‖(truncPoly T (QinvUnit s)).eval (w - (s : ℂ))‖) *
            ‖(prodLinear s).eval (w - (s : ℂ))‖
          ≤ ((T : ℝ) * ε * (6 * r) ^ T) *
              ((((S : ℝ) / 12) ^ (S - 1))⁻¹ ^ T * ((T : ℝ) * (2 : ℝ) ^ (S * T) * (6 * r) ^ T)) *
              (6 * r) ^ ((S - 1) * T) := by gcongr
        _ = ε * (T : ℝ) ^ 2 * (2 : ℝ) ^ (S * T) * ((6 * r) ^ T * (6 * r) ^ T) *
              ((((S : ℝ) / 12) ^ (S - 1))⁻¹ ^ T * (6 * r) ^ ((S - 1) * T)) := by ring
        _ ≤ ε * (T : ℝ) ^ 2 * (2 : ℝ) ^ (S * T) * (6 * r) ^ (2 * T) *
              (72 * r / (S : ℝ)) ^ (S * T) := by
            have h6sq : (6 * r) ^ T * (6 * r) ^ T = (6 * r) ^ (2 * T) := by
              rw [← pow_add, two_mul]
            rw [h6sq]
            gcongr
    calc ∑ s ∈ Finset.range S,
          ‖(Pjet s * truncPoly T (Qinv s) * prodLinear s).eval (w - (s : ℂ))‖
        ≤ ∑ _s ∈ Finset.range S,
            ε * (T : ℝ) ^ 2 * (2 : ℝ) ^ (S * T) * (6 * r) ^ (2 * T) *
              (72 * r / (S : ℝ)) ^ (S * T) := Finset.sum_le_sum hterm
      _ = (S : ℝ) * (ε * (T : ℝ) ^ 2 * (2 : ℝ) ^ (S * T) * (6 * r) ^ (2 * T) *
            (72 * r / (S : ℝ)) ^ (S * T)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ B_H := by
          have hT2 : (T : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * T) := by
            have hT_pow : (T : ℝ) ≤ (2 : ℝ) ^ T := by
              exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 2) (n := T)).le
            calc (T : ℝ) ^ 2 ≤ ((2 : ℝ) ^ T) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hT_pow 2
              _ = (2 : ℝ) ^ (2 * T) := by rw [← pow_mul, mul_comm]
          have hpow_sum : (2 : ℝ) ^ (2 * T) * (2 : ℝ) ^ (S * T) = (2 : ℝ) ^ ((S + 2) * T) := by
            rw [← pow_add]
            congr 1
            ring
          calc (S : ℝ) * (ε * (T : ℝ) ^ 2 * (2 : ℝ) ^ (S * T) * (6 * r) ^ (2 * T) *
                (72 * r / (S : ℝ)) ^ (S * T))
              ≤ (S : ℝ) * (ε * (2 : ℝ) ^ (2 * T) * (2 : ℝ) ^ (S * T) * (6 * r) ^ (2 * T) *
                  (72 * r / (S : ℝ)) ^ (S * T)) := by gcongr
            _ = ε * (S : ℝ) * ((2 : ℝ) ^ (2 * T) * (2 : ℝ) ^ (S * T)) * (6 * r) ^ (2 * T) *
                  (72 * r / (S : ℝ)) ^ (S * T) := by ring
            _ = B_H := by rw [hpow_sum]
  -- Step 4: Apply `schwarz_interpolation_bound_mult` to `fun z => F z - H z`.
  let Z : Finset ℂ := (Finset.range S).image (Nat.cast : ℕ → ℂ)
  have hZ_card : Z.card = S := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hZ_zero : ∀ c ∈ Z, ∀ t < T, iteratedDeriv t (fun z => F z - H z) c = 0 := by
    intro c hc t ht
    obtain ⟨s₀, hs₀, rfl⟩ := Finset.mem_image.mp hc
    exact hvan s₀ hs₀ t ht
  have hZ_norm : ∀ c ∈ Z, ‖c‖ ≤ r := by
    intro c hc
    obtain ⟨s₀, hs₀, rfl⟩ := Finset.mem_image.mp hc
    have hs_lt : s₀ < S := Finset.mem_range.mp hs₀
    simpa using (by exact_mod_cast hs_lt.le : (s₀ : ℝ) ≤ S).trans hSr
  have hFH_circle : ∀ w : ℂ, ‖w‖ = 5 * r → ‖F w - H w‖ ≤ M_R + B_H := by
    intro w hw
    exact (norm_sub_le _ _).trans (add_le_add (hcircle w hw) (hH_bound w hw.le))
  have hsch := schwarz_interpolation_bound_mult (hF.sub hH_diff) Z (fun _ => T) hZ_zero
    hr_pos.le (by linarith : r < 5 * r) (add_nonneg hMR hBH_nonneg) hZ_norm hz₀ hFH_circle
  have hsum_mult : ∑ _c ∈ Z, T = S * T := by simp [hZ_card]
  have hratio : 2 * r / (5 * r - r) = (1 / 2 : ℝ) := by
    have hsub : 5 * r - r = 4 * r := by ring
    rw [hsub]
    field_simp [hr_pos.ne']
    norm_num
  rw [hsum_mult, hratio] at hsch
  have hz₀_5r : ‖z₀‖ ≤ 5 * r := hz₀.trans (by linarith)
  have hpow_le1 : (1 / 2 : ℝ) ^ (S * T) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  calc ‖F z₀‖ = ‖(F z₀ - H z₀) + H z₀‖ := by ring_nf
    _ ≤ ‖F z₀ - H z₀‖ + ‖H z₀‖ := norm_add_le _ _
    _ ≤ (M_R + B_H) * (1 / 2 : ℝ) ^ (S * T) + B_H := add_le_add hsch (hH_bound z₀ hz₀_5r)
    _ = M_R * (1 / 2 : ℝ) ^ (S * T) + B_H * (1 / 2 : ℝ) ^ (S * T) + B_H := by ring
    _ ≤ M_R * (1 / 2 : ℝ) ^ (S * T) + B_H * 1 + B_H := by gcongr
    _ = M_R * (1 / 2 : ℝ) ^ (S * T) +
          2 * ε * (S : ℝ) * (2 : ℝ) ^ ((S + 2) * T) * (6 * r) ^ (2 * T) *
            (72 * r / (S : ℝ)) ^ (S * T) := by
        dsimp only [B_H]; ring

/-! ## Section 3B: Unconditional `HasTwoLogCubicBound N C` (`∀ N ≥ 2`) -/

theorem pow_four_le_two_pow_pred {n : ℕ} (hn : 20 ≤ n) : n ^ 4 ≤ 2 ^ (n - 1) := by
  refine Nat.le_induction (by norm_num) (fun k hk ih => ?_) n hn
  have h19 : k - 1 + 1 = k := by omega
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [← h19, pow_succ']
  have hk2 : 20 * k ≤ k ^ 2 := by nlinarith
  have hk3 : 20 * k ^ 2 ≤ k ^ 3 := by nlinarith
  have hk4 : 20 * k ^ 3 ≤ k ^ 4 := by nlinarith
  have hstep : (k + 1) ^ 4 ≤ 2 * k ^ 4 := by nlinarith
  calc (k + 1) ^ 4 ≤ 2 * k ^ 4 := hstep
    _ ≤ 2 * 2 ^ (k - 1) := Nat.mul_le_mul_left 2 ih
    _ = 2 ^ k := hpow.symm
    _ = 2 ^ (k + 1 - 1) := rfl

theorem abs_pow_sub_pow_le {M x y : ℝ} (hM : 1 ≤ M) (hx : |x| ≤ M) (hy : |y| ≤ M) (t : ℕ) :
    |x ^ t - y ^ t| ≤ (t : ℝ) * M ^ t * |x - y| := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hrew : x ^ (t + 1) - y ^ (t + 1) = x * (x ^ t - y ^ t) + (x - y) * y ^ t := by ring
    have hxt : |x * (x ^ t - y ^ t)| ≤ M * ((t : ℝ) * M ^ t * |x - y|) := by
      rw [abs_mul]
      exact mul_le_mul hx ih (abs_nonneg _) (by positivity)
    have hyt : |(x - y) * y ^ t| ≤ |x - y| * M ^ (t + 1) := by
      rw [abs_mul, abs_pow]
      have h1 : |y| ^ t ≤ M ^ t := pow_le_pow_left₀ (abs_nonneg _) hy t
      have h2 : M ^ t ≤ M ^ (t + 1) := by
        rw [pow_succ']
        exact le_mul_of_one_le_left (pow_nonneg (by positivity) _) hM
      exact mul_le_mul_of_nonneg_left (h1.trans h2) (abs_nonneg _)
    calc |x ^ (t + 1) - y ^ (t + 1)|
        = |x * (x ^ t - y ^ t) + (x - y) * y ^ t| := by rw [hrew]
      _ ≤ |x * (x ^ t - y ^ t)| + |(x - y) * y ^ t| := abs_add_le _ _
      _ ≤ M * ((t : ℝ) * M ^ t * |x - y|) + |x - y| * M ^ (t + 1) := add_le_add hxt hyt
      _ = ((t + 1 : ℕ) : ℝ) * M ^ (t + 1) * |x - y| := by
          rw [pow_succ', Nat.cast_add, Nat.cast_one]
          ring

noncomputable def expSumFun {ι : Type*} [Fintype ι] (c ω : ι → ℂ) (z : ℂ) : ℂ :=
  ∑ p : ι, c p * Complex.exp (ω p * z)

theorem hasDerivAt_expSumFun {ι : Type*} [Fintype ι] (c ω : ι → ℂ) (z : ℂ) :
    HasDerivAt (expSumFun c ω) (expSumFun (fun p => c p * ω p) ω z) z := by
  unfold expSumFun
  refine HasDerivAt.fun_sum fun p _ => ?_
  have hlin : HasDerivAt (fun w : ℂ => ω p * w) (ω p) z := by
    simpa using (hasDerivAt_id z).const_mul (ω p)
  have hexp := (Complex.hasDerivAt_exp (ω p * z)).comp z hlin
  refine (hexp.const_mul (c p)).congr_deriv ?_
  ring

theorem differentiable_expSumFun {ι : Type*} [Fintype ι] (c ω : ι → ℂ) :
    Differentiable ℂ (expSumFun c ω) :=
  fun z => (hasDerivAt_expSumFun c ω z).differentiableAt

theorem deriv_expSumFun {ι : Type*} [Fintype ι] (c ω : ι → ℂ) :
    deriv (expSumFun c ω) = expSumFun (fun p => c p * ω p) ω :=
  funext fun z => (hasDerivAt_expSumFun c ω z).deriv

theorem iteratedDeriv_expSumFun {ι : Type*} [Fintype ι] (c ω : ι → ℂ) (t : ℕ) (z : ℂ) :
    iteratedDeriv t (expSumFun c ω) z = ∑ p : ι, c p * ω p ^ t * Complex.exp (ω p * z) := by
  induction t generalizing c z with
  | zero => simp [expSumFun]
  | succ t ih =>
    rw [iteratedDeriv_succ', deriv_expSumFun, ih]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [pow_succ']
    ring

noncomputable def auxBivarPoly {L₁ L₂ : ℕ} (c : Fin L₁ × Fin L₂ → ℤ) : Polynomial (Polynomial ℤ) :=
  ∑ j : Fin L₂, Polynomial.C (∑ i : Fin L₁, Polynomial.C (c (i, j)) * Polynomial.X ^ i.1) *
    Polynomial.X ^ j.1

theorem coeff_auxBivarPoly {L₁ L₂ : ℕ} (c : Fin L₁ × Fin L₂ → ℤ) (j : ℕ) :
    (auxBivarPoly c).coeff j =
      if hj : j < L₂ then ∑ i : Fin L₁, Polynomial.C (c (i, ⟨j, hj⟩)) * Polynomial.X ^ i.1 else 0 := by
  unfold auxBivarPoly
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro k _ hk
      have hne : j ≠ k.1 := fun h => hk (Fin.ext h.symm)
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · refine Finset.sum_eq_zero fun k _ => ?_
    have hne : j ≠ k.1 := fun h => hj (h ▸ k.isLt)
    simp [hne]

theorem coeff_coeff_auxBivarPoly {L₁ L₂ : ℕ} (c : Fin L₁ × Fin L₂ → ℤ) (j i : ℕ) :
    ((auxBivarPoly c).coeff j).coeff i =
      if hj : j < L₂ then if hi : i < L₁ then c (⟨i, hi⟩, ⟨j, hj⟩) else 0 else 0 := by
  rw [coeff_auxBivarPoly]
  by_cases hj : j < L₂
  · simp only [hj, ↓reduceDIte, Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hi : i < L₁
    · simp only [hi, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp
      · intro k _ hk
        have hne : i ≠ k.1 := fun h => hk (Fin.ext h.symm)
        simp [hne]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    · simp only [hi, ↓reduceDIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : i ≠ k.1 := fun h => hi (h ▸ k.isLt)
      simp [hne]
  · simp only [hj, ↓reduceDIte, Polynomial.coeff_zero]

theorem degY_auxBivarPoly_lt {L₁ L₂ : ℕ} (hL₂ : 1 ≤ L₂) (c : Fin L₁ × Fin L₂ → ℤ) :
    degY (auxBivarPoly c) < L₂ := by
  by_cases h0 : auxBivarPoly c = 0
  · rw [degY, h0, Polynomial.natDegree_zero]
    exact hL₂
  · rw [degY, Polynomial.natDegree_lt_iff_degree_lt h0, Polynomial.degree_lt_iff_coeff_zero]
    intro j hj
    rw [coeff_auxBivarPoly, dite_eq_right_of_eq_false (eq_false (not_lt.mpr hj))]

theorem degX_auxBivarPoly_lt {L₁ L₂ : ℕ} (hL₁ : 1 ≤ L₁) (c : Fin L₁ × Fin L₂ → ℤ) :
    degX (auxBivarPoly c) < L₁ := by
  unfold degX
  refine (Finset.sup_lt_iff hL₁).mpr fun j _ => ?_
  by_cases h0 : (auxBivarPoly c).coeff j = 0
  · rw [h0, Polynomial.natDegree_zero]
    exact hL₁
  · rw [Polynomial.natDegree_lt_iff_degree_lt h0, Polynomial.degree_lt_iff_coeff_zero]
    intro i hi
    rw [coeff_coeff_auxBivarPoly]
    split_ifs <;> omega

theorem auxBivarPoly_ne_zero {L₁ L₂ : ℕ} {c : Fin L₁ × Fin L₂ → ℤ} (hc : ∃ p, c p ≠ 0) :
    auxBivarPoly c ≠ 0 := by
  obtain ⟨⟨i, j⟩, hij⟩ := hc
  intro h0
  have hcoeff := congrArg (fun P : Polynomial (Polynomial ℤ) => (P.coeff j.1).coeff i.1) h0
  rw [Polynomial.coeff_zero, Polynomial.coeff_zero, coeff_coeff_auxBivarPoly,
    dite_eq_left_of_eq_true (eq_true j.isLt), dite_eq_left_of_eq_true (eq_true i.isLt)] at hcoeff
  exact hij hcoeff

theorem bivarEval_iterate_eulerDeriv_auxBivarPoly {L₁ L₂ w₁ w₂ : ℕ}
    (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) (c : Fin L₁ × Fin L₂ → ℤ) (α β : ℂ) (t : ℕ) :
    bivarEval α β ((eulerDeriv w₁ w₂)^[t] (auxBivarPoly c)) =
      ∑ p : Fin L₁ × Fin L₂,
        (c p : ℂ) * ((w₁ * p.1.1 + w₂ * p.2.1 : ℕ) : ℂ) ^ t * α ^ p.1.1 * β ^ p.2.1 := by
  have hdegX : degX ((eulerDeriv w₁ w₂)^[t] (auxBivarPoly c)) ≤ L₁ - 1 := by
    have h1 : degX ((eulerDeriv w₁ w₂)^[t] (auxBivarPoly c)) ≤ degX (auxBivarPoly c) := by
      clear hL₂
      induction t with
      | zero => exact le_rfl
      | succ k ih => rw [Function.iterate_succ_apply']; exact (degX_eulerDeriv_le w₁ w₂ _).trans ih
    have h2 := degX_auxBivarPoly_lt hL₁ c
    omega
  have hdegY : degY ((eulerDeriv w₁ w₂)^[t] (auxBivarPoly c)) ≤ L₂ - 1 := by
    have h1 : degY ((eulerDeriv w₁ w₂)^[t] (auxBivarPoly c)) ≤ degY (auxBivarPoly c) := by
      clear hL₁ hdegX
      induction t with
      | zero => exact le_rfl
      | succ k ih => rw [Function.iterate_succ_apply']; exact (degY_eulerDeriv_le w₁ w₂ _).trans ih
    have h2 := degY_auxBivarPoly_lt hL₂ c
    omega
  have hev := bivarEval_eq_sum_range α β ((eulerDeriv w₁ w₂)^[t] (auxBivarPoly c)) hdegX hdegY
  rw [Nat.sub_add_cancel hL₁, Nat.sub_add_cancel hL₂] at hev
  rw [hev, ← Fin.sum_univ_eq_sum_range]
  have heq_inner : ∀ j : Fin L₂,
      ∑ i ∈ Finset.range L₁,
          ((((eulerDeriv w₁ w₂)^[t] (auxBivarPoly c)).coeff j.1).coeff i : ℤ) * α ^ i * β ^ j.1 =
        ∑ i : Fin L₁,
          (c (i, j) : ℂ) * ((w₁ * i.1 + w₂ * j.1 : ℕ) : ℂ) ^ t * α ^ i.1 * β ^ j.1 := by
    intro j
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_coeff_iterate_eulerDeriv, coeff_coeff_auxBivarPoly,
      dite_eq_left_of_eq_true (eq_true j.isLt), dite_eq_left_of_eq_true (eq_true i.isLt)]
    push_cast
    ring
  simp_rw [heq_inner]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']

/-- Pure-`ℕ` parameter accounting package for `two_log_cubic_large_coprime`. -/
private structure LargeCoprimeParams (N a b : ℕ) where
  K_N : ℕ
  B_min : ℕ
  B : ℕ
  S : ℕ
  L₁ : ℕ
  T : ℕ
  L₂ : ℕ
  S₁ : ℕ
  E_lower : ℕ
  E_Hc : ℕ
  E_MR : ℕ
  E_err : ℕ
  E_BH : ℕ
  E_Lambda : ℕ
  ha_le : a ≤ (N + 1) * b
  hS₁_eq : S₁ = 6 * S
  hK_eq : K_N = Nat.log 2 (N + 1) + 1
  hE_lower_eq : E_lower = 3 * T * B + L₁ * S₁ * B
  hE_Hc_eq : E_Hc = B + 3 * T * B + 2 * L₁ * S * B + L₂ * S * K_N
  hE_MR_eq : E_MR = E_Hc + B + 5 * L₁ * S₁ * B + 5 * L₂ * S₁ * K_N
  hE_err_eq : E_err = E_Hc + 2 * B + 2 * T * B + L₁ * S₁ * B + L₂ * S₁ * K_N
  hE_BH_eq : E_BH = E_err + 3 * T * B + B + 1 + 10 * S * T + 2 * T
  hE_Lambda_eq : E_Lambda = E_lower + E_BH + 3
  hK_ge2 : 2 ≤ K_N
  hN1_lt : N + 1 < 2 ^ K_N
  hB_ge20 : 20 ≤ B
  hB_min_lt_B : B_min < B
  hK_le_B : K_N ≤ B
  hb_lo : 2 ^ (B - 1) ≤ b
  hb_lt : b < 2 ^ B
  ha_lt : a < 2 ^ (2 * B)
  hS_ge2 : 2 ≤ S
  hT_pos : 1 ≤ T
  hL₁_pos : 1 ≤ L₁
  hL₂_pos : 1 ≤ L₂
  hL_eq : L₁ * L₂ = 2 * S * T
  hST_eq : S₁ * T = 3 * L₁ * L₂
  hS_le_S₁ : S ≤ S₁
  hL_le_b : L₁ * L₂ ≤ b
  hL₁_lt_a : L₁ < a
  hL₁_add_L₂ : L₁ + L₂ ≤ 2 ^ B
  hL_le_pow : L₁ * L₂ ≤ 2 ^ B
  hT_le_pow : T ≤ 2 ^ B
  hS_le_pow : S ≤ 2 ^ B
  h6S₁_le_pow : 6 * S₁ ≤ 2 ^ B
  hsum_L_lt : b * L₁ + a * L₂ ≤ 2 ^ (3 * B)
  hmain_exp : E_lower + T * B + E_MR + 2 ≤ S * T
  hLambda_exp : E_Lambda ≤ 1_000_000_000 * K_N * B ^ 3
  hB1_le_Lambda : B + 1 ≤ E_Lambda
  hE_err_le_BH : E_err ≤ E_BH

private theorem exists_largeCoprimeParams {N a b : ℕ} (hN : 2 ≤ N)
    (hb_gt : 2 ^ (128_000_000 * (Nat.log 2 (N + 1) + 1)) < b)
    (hab : b < a) (ha_le : a ≤ (N + 1) * b) : Nonempty (LargeCoprimeParams N a b) := by
  let K_N := Nat.log 2 (N + 1) + 1
  let B_min := 128_000_000 * K_N
  let B := Nat.log 2 b + 1
  let S := 40 * B
  let L₁ := 8000 * K_N * B
  let T := 1_600_000 * K_N * B ^ 2
  let L₂ := 16000 * B ^ 2
  let S₁ := 6 * S
  let E_lower := 3 * T * B + L₁ * S₁ * B
  let E_Hc := B + 3 * T * B + 2 * L₁ * S * B + L₂ * S * K_N
  let E_MR := E_Hc + B + 5 * L₁ * S₁ * B + 5 * L₂ * S₁ * K_N
  let E_err := E_Hc + 2 * B + 2 * T * B + L₁ * S₁ * B + L₂ * S₁ * K_N
  let E_BH := E_err + 3 * T * B + B + 1 + 10 * S * T + 2 * T
  let E_Lambda := E_lower + E_BH + 3
  have hK_ge2 : 2 ≤ K_N := by
    have hlog : 1 ≤ Nat.log 2 (N + 1) := by
      rw [Nat.le_log_iff_pow_le (by decide) (by omega)]
      omega
    exact Nat.succ_le_succ hlog
  have hN1_lt : N + 1 < 2 ^ K_N := Nat.lt_pow_succ_log_self (by decide) (N + 1)
  have hb_pos : 0 < b :=
    lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hb_gt.le
  have hb_lt : b < 2 ^ B := Nat.lt_pow_succ_log_self (by decide) b
  have hb_lo : 2 ^ (B - 1) ≤ b := Nat.pow_log_le_self 2 hb_pos.ne'
  have hB_min_lt_B : B_min < B :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hb_gt.trans hb_lt)
  have hB_ge20 : 20 ≤ B := by
    have h1 : 256_000_000 ≤ B_min := by
      dsimp only [B_min]
      linarith only [hK_ge2]
    linarith only [h1, hB_min_lt_B]
  have hK_le_B : K_N ≤ B := by
    have h1 : K_N ≤ B_min := Nat.le_mul_of_pos_left K_N (by decide)
    linarith only [h1, hB_min_lt_B]
  have ha_lt : a < 2 ^ (2 * B) := by
    calc a ≤ (N + 1) * b := ha_le
      _ < 2 ^ K_N * 2 ^ B := by gcongr
      _ = 2 ^ (K_N + B) := (pow_add 2 K_N B).symm
      _ ≤ 2 ^ (2 * B) := Nat.pow_le_pow_right (by decide) (by omega)
  have hB1 : 1 ≤ B := by omega
  have hK1 : 1 ≤ K_N := by omega
  have hS_ge2 : 2 ≤ S := by dsimp only [S]; linarith only [hB_ge20]
  have hT_pos : 1 ≤ T := by
    dsimp only [T]
    exact Nat.mul_pos (Nat.mul_pos (by decide) hK1) (Nat.pow_pos hB1)
  have hL₁_pos : 1 ≤ L₁ := by
    dsimp only [L₁]
    exact Nat.mul_pos (Nat.mul_pos (by decide) hK1) hB1
  have hL₂_pos : 1 ≤ L₂ := by
    dsimp only [L₂]
    exact Nat.mul_pos (by decide) (Nat.pow_pos hB1)
  have hL_eq : L₁ * L₂ = 2 * S * T := by dsimp only [L₁, L₂, S, T]; ring
  have hST_eq : S₁ * T = 3 * L₁ * L₂ := by dsimp only [S₁, L₁, L₂, S, T]; ring
  have hS_le_S₁ : S ≤ S₁ := by dsimp only [S₁]; omega
  have hL_le_b : L₁ * L₂ ≤ b := by
    have hprod_eq : L₁ * L₂ = B_min * B ^ 3 := by dsimp only [L₁, L₂, B_min]; ring
    have hpow4 : B_min * B ^ 3 ≤ B ^ 4 := by
      calc B_min * B ^ 3 ≤ B * B ^ 3 := Nat.mul_le_mul_right _ hB_min_lt_B.le
        _ = B ^ 4 := by ring
    exact (hprod_eq.trans_le hpow4).trans ((pow_four_le_two_pow_pred hB_ge20).trans hb_lo)
  have hL₁_lt_a : L₁ < a := by
    have h1 : L₁ ≤ L₁ * L₂ := Nat.le_mul_of_pos_right L₁ hL₂_pos
    exact lt_of_le_of_lt (h1.trans hL_le_b) hab
  have hL₁_add_L₂ : L₁ + L₂ ≤ 2 ^ B := by
    have h1 : L₁ ≤ L₁ * L₂ := Nat.le_mul_of_pos_right L₁ hL₂_pos
    have h2 : L₂ ≤ L₁ * L₂ := Nat.le_mul_of_pos_left L₂ hL₁_pos
    have h3 : L₁ * L₂ ≤ 2 ^ (B - 1) := by
      have hprod_eq : L₁ * L₂ = B_min * B ^ 3 := by dsimp only [L₁, L₂, B_min]; ring
      have hpow4 : B_min * B ^ 3 ≤ B ^ 4 :=
        calc B_min * B ^ 3 ≤ B * B ^ 3 := Nat.mul_le_mul_right _ hB_min_lt_B.le
          _ = B ^ 4 := by ring
      exact (hprod_eq.trans_le hpow4).trans (pow_four_le_two_pow_pred hB_ge20)
    have hBm1 : B - 1 + 1 = B := by omega
    have h2B : 2 ^ (B - 1) + 2 ^ (B - 1) = 2 ^ B := by
      calc 2 ^ (B - 1) + 2 ^ (B - 1) = 2 * 2 ^ (B - 1) := by ring
        _ = 2 ^ (B - 1 + 1) := (pow_succ' 2 _).symm
        _ = 2 ^ B := by rw [hBm1]
    linarith only [h1, h2, h3, h2B]
  have hL_le_pow : L₁ * L₂ ≤ 2 ^ B := hL_le_b.trans hb_lt.le
  have hB_le_B2 : B ≤ B ^ 2 := by
    calc B = B * 1 := (mul_one B).symm
      _ ≤ B * B := Nat.mul_le_mul_left B hB1
      _ = B ^ 2 := by ring
  have hB2_le_B3 : B ^ 2 ≤ B ^ 3 := by
    calc B ^ 2 = B ^ 2 * 1 := (mul_one _).symm
      _ ≤ B ^ 2 * B := Nat.mul_le_mul_left _ hB1
      _ = B ^ 3 := by ring
  have hT_le_pow : T ≤ 2 ^ B := by
    have h1 : T ≤ L₁ * L₂ := by
      have hcoeff : 1_600_000 * K_N * B ^ 2 ≤ 128_000_000 * K_N * B ^ 2 :=
        Nat.mul_le_mul_right (B ^ 2) (Nat.mul_le_mul_right K_N (by decide))
      calc T = 1_600_000 * K_N * B ^ 2 * 1 := by dsimp only [T]; ring
        _ ≤ 128_000_000 * K_N * B ^ 2 * B := Nat.mul_le_mul hcoeff hB1
        _ = L₁ * L₂ := by dsimp only [L₁, L₂]; ring
    exact h1.trans hL_le_pow
  have hS_le_pow : S ≤ 2 ^ B := by
    have h1 : S ≤ T := by
      have hcoeff : 40 ≤ 1_600_000 * K_N :=
        le_trans (by decide : 40 ≤ 1_600_000) (Nat.le_mul_of_pos_right _ hK1)
      calc S = 40 * B := rfl
        _ ≤ 1_600_000 * K_N * B ^ 2 := Nat.mul_le_mul hcoeff hB_le_B2
        _ = T := rfl
    exact h1.trans hT_le_pow
  have h6S₁_le_pow : 6 * S₁ ≤ 2 ^ B := by
    have h1 : 6 * S₁ ≤ L₁ * L₂ := by
      have hcoeff : 1440 ≤ 128_000_000 * K_N :=
        le_trans (by decide : 1440 ≤ 128_000_000) (Nat.le_mul_of_pos_right _ hK1)
      calc 6 * S₁ = 1440 * B := by dsimp only [S₁, S]; ring
        _ ≤ 128_000_000 * K_N * B ^ 3 :=
            Nat.mul_le_mul hcoeff (hB_le_B2.trans hB2_le_B3)
        _ = L₁ * L₂ := by dsimp only [L₁, L₂]; ring
    exact h1.trans hL_le_pow
  have hsum_L_lt : b * L₁ + a * L₂ ≤ 2 ^ (3 * B) := by
    calc b * L₁ + a * L₂ ≤ a * L₁ + a * L₂ := by gcongr
      _ = a * (L₁ + L₂) := by ring
      _ ≤ 2 ^ (2 * B) * 2 ^ B := Nat.mul_le_mul ha_lt.le hL₁_add_L₂
      _ = 2 ^ (3 * B) := by rw [← pow_add]; congr 1; ring
  have hmain_exp : E_lower + T * B + E_MR + 2 ≤ S * T := by
    let M : ℕ := K_N * B ^ 3
    have hexp_eq : E_lower + T * B + E_MR + 2 = 43_200_000 * M + 2 * B + 2 := by
      dsimp only [M, E_lower, E_MR, E_Hc, S₁, S, L₁, T, L₂]; ring
    have hST_eq' : S * T = 64_000_000 * M := by dsimp only [M, S, T]; ring
    have hB3_le_M : B ^ 3 ≤ M := Nat.le_mul_of_pos_left _ hK1
    have h2B2_le_M : 2 * B + 2 ≤ M := by
      have h2B2_le_B2 : 2 * B + 2 ≤ B ^ 2 := by
        calc 2 * B + 2 ≤ 2 * B + B := by linarith only [hB_ge20]
          _ = 3 * B := by ring
          _ ≤ B * B := Nat.mul_le_mul_right B (by linarith only [hB_ge20])
          _ = B ^ 2 := by ring
      exact (h2B2_le_B2.trans hB2_le_B3).trans hB3_le_M
    rw [hexp_eq, hST_eq']
    linarith only [h2B2_le_M]
  have hLambda_exp : E_Lambda ≤ 1_000_000_000 * K_N * B ^ 3 := by
    let M : ℕ := K_N * B ^ 3
    let Q : ℕ := K_N * B ^ 2
    have hexp_eq : E_Lambda = 666_560_000 * M + 3_200_000 * Q + 4 * B + 4 := by
      dsimp only [M, Q, E_Lambda, E_lower, E_BH, E_err, E_Hc, S₁, S, L₁, T, L₂]; ring
    have hM_rhs : 1_000_000_000 * K_N * B ^ 3 = 1_000_000_000 * M := by dsimp only [M]; ring
    have hQ20 : 20 * Q ≤ M := by
      calc 20 * Q = K_N * B ^ 2 * 20 := by dsimp only [Q]; ring
        _ ≤ K_N * B ^ 2 * B := Nat.mul_le_mul_left _ hB_ge20
        _ = M := by dsimp only [M]; ring
    have h4B4_le_M : 4 * B + 4 ≤ M := by
      have h4B4_le_B2 : 4 * B + 4 ≤ B ^ 2 := by
        calc 4 * B + 4 ≤ 4 * B + B := by linarith only [hB_ge20]
          _ = 5 * B := by ring
          _ ≤ B * B := Nat.mul_le_mul_right B (by linarith only [hB_ge20])
          _ = B ^ 2 := by ring
      exact (h4B4_le_B2.trans hB2_le_B3).trans (Nat.le_mul_of_pos_left _ hK1)
    rw [hexp_eq, hM_rhs]
    linarith only [hQ20, h4B4_le_M]
  have hB1_le_Lambda : B + 1 ≤ E_Lambda := by
    have h1 : B ≤ E_Hc := by
      dsimp only [E_Hc]; simp only [add_assoc]; exact Nat.le_add_right B _
    have h2 : E_Hc ≤ E_err := by
      dsimp only [E_err]; simp only [add_assoc]; exact Nat.le_add_right E_Hc _
    have h3 : E_err ≤ E_BH := by
      dsimp only [E_BH]; simp only [add_assoc]; exact Nat.le_add_right E_err _
    dsimp only [E_Lambda]
    calc B + 1 ≤ B + 3 := Nat.add_le_add_left (by decide) B
      _ ≤ E_BH + 3 := Nat.add_le_add_right (h1.trans (h2.trans h3)) 3
      _ ≤ E_lower + E_BH + 3 := Nat.add_le_add_right (Nat.le_add_left E_BH E_lower) 3
  have hE_err_le_BH : E_err ≤ E_BH := by
    dsimp only [E_BH]; simp only [add_assoc]; exact Nat.le_add_right E_err _
  exact ⟨⟨K_N, B_min, B, S, L₁, T, L₂, S₁, E_lower, E_Hc, E_MR, E_err, E_BH, E_Lambda,
    ha_le, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hK_ge2, hN1_lt, hB_ge20, hB_min_lt_B, hK_le_B, hb_lo, hb_lt, ha_lt,
    hS_ge2, hT_pos, hL₁_pos, hL₂_pos, hL_eq, hST_eq, hS_le_S₁, hL_le_b, hL₁_lt_a,
    hL₁_add_L₂, hL_le_pow, hT_le_pow, hS_le_pow, h6S₁_le_pow, hsum_L_lt,
    hmain_exp, hLambda_exp, hB1_le_Lambda, hE_err_le_BH⟩⟩

private theorem two_log_cubic_large_coprime_noninj {N a b : ℕ} (hN : 2 ≤ N)
    (hb2 : 2 ≤ b) (hab : b < a)
    (hpow_ne : (a : ℤ) ^ a ≠ (N : ℤ) ^ b * (b : ℤ) ^ a)
    {L₁ L₂ B : ℕ} (hL₁_le : L₁ ≤ 2 ^ B)
    (hnot_inj : ¬ Function.Injective (fun p : Fin L₁ × Fin L₂ =>
      (p.1.1 : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) + (p.2.1 : ℝ) * Real.log (N : ℝ))) :
    (1 / 2 : ℝ) ^ (B + 1) ≤
      |(a : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) - (b : ℝ) * Real.log (N : ℝ)| := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hr_gt1 : (1 : ℝ) < (a : ℝ) / (b : ℝ) := (one_lt_div hb_pos).mpr (by exact_mod_cast hab)
  have hlogr_pos : 0 < Real.log ((a : ℝ) / (b : ℝ)) := Real.log_pos hr_gt1
  have hlogN_ge_half : (1 / 2 : ℝ) ≤ Real.log (N : ℝ) := by
    have h2N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    calc (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) h2N
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  set Λ : ℝ := (a : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) - (b : ℝ) * Real.log (N : ℝ)
  have hΛ_ne : Λ ≠ 0 := by
    intro h0
    have hlog := height2_two_log_form_eq_log_ratio hN (by omega) hab
    rw [← show Λ = (a : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) - (b : ℝ) * Real.log (N : ℝ) from rfl, h0] at hlog
    have hrat_pos : (0 : ℝ) < ((a : ℝ) ^ a) / ((N : ℝ) ^ b * (b : ℝ) ^ a) := by positivity
    rcases Real.log_eq_zero.mp hlog.symm with h | h | h
    · linarith
    · apply hpow_ne
      have heq_R : (a : ℝ) ^ a = (N : ℝ) ^ b * (b : ℝ) ^ a :=
        (div_eq_one_iff_eq (mul_ne_zero (pow_ne_zero b hN_pos.ne') (pow_ne_zero a hb_pos.ne'))).mp h
      exact_mod_cast heq_R
    · linarith
  have hEx : ∃ p₁ p₂ : Fin L₁ × Fin L₂,
      (p₁.1.1 : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) + (p₁.2.1 : ℝ) * Real.log (N : ℝ) =
        (p₂.1.1 : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) + (p₂.2.1 : ℝ) * Real.log (N : ℝ) ∧
      p₁ ≠ p₂ := by
    by_contra h
    push Not at h
    exact hnot_inj h
  obtain ⟨p₁, p₂, heq_ω, hne_p⟩ := hEx
  let u : ℤ := (p₁.1.1 : ℤ) - (p₂.1.1 : ℤ)
  let v : ℤ := (p₁.2.1 : ℤ) - (p₂.2.1 : ℤ)
  have huv_eq : (u : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) + (v : ℝ) * Real.log (N : ℝ) = 0 := by
    dsimp only [u, v]
    push_cast
    linarith
  have hu_ne : u ≠ 0 := by
    intro hu0
    rw [hu0, Int.cast_zero, zero_mul, zero_add] at huv_eq
    have hv0 : v = 0 := by
      have : (v : ℝ) = 0 := (mul_eq_zero.mp huv_eq).resolve_right hlogN_pos.ne'
      exact Int.cast_injective this
    apply hne_p
    have hp1 : p₁.1.1 = p₂.1.1 := by omega
    have hp2 : p₁.2.1 = p₂.2.1 := by omega
    exact Prod.ext (Fin.ext hp1) (Fin.ext hp2)
  have ha_mul : (u : ℝ) * Λ = -(((u * (b : ℤ) + v * (a : ℤ) : ℤ) : ℝ)) * Real.log (N : ℝ) := by
    dsimp only [Λ]
    have hmul_a := congrArg (fun x : ℝ => (a : ℝ) * x) huv_eq
    push_cast
    linear_combination hmul_a
  have hcoef_ne : u * (b : ℤ) + v * (a : ℤ) ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, neg_zero, zero_mul] at ha_mul
    exact hΛ_ne ((mul_eq_zero.mp ha_mul).resolve_left (Int.cast_ne_zero.mpr hu_ne))
  have hcoef_ge1 : (1 : ℝ) ≤ |((u * (b : ℤ) + v * (a : ℤ) : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hcoef_ne
  have hu_abs_le : |(u : ℝ)| ≤ (L₁ : ℝ) := by
    have hnat : u.natAbs ≤ L₁ := by
      have hp1 : p₁.1.1 < L₁ := p₁.1.isLt
      have hp2 : p₂.1.1 < L₁ := p₂.1.isLt
      dsimp only [u]
      omega
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast hnat
  have hu_abs_pos : (0 : ℝ) < |(u : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hu_ne)
  have hprod_ge : (1 / 2 : ℝ) ≤ |(u : ℝ)| * |Λ| := by
    calc (1 / 2 : ℝ) = 1 * (1 / 2 : ℝ) := by ring
      _ ≤ |((u * (b : ℤ) + v * (a : ℤ) : ℤ) : ℝ)| * |Real.log (N : ℝ)| := by
          refine mul_le_mul hcoef_ge1 ?_ (by positivity) (by positivity)
          exact hlogN_ge_half.trans (le_abs_self _)
      _ = |-(((u * (b : ℤ) + v * (a : ℤ) : ℤ) : ℝ)) * Real.log (N : ℝ)| := by
          rw [abs_mul, abs_neg]
      _ = |(u : ℝ) * Λ| := by rw [← ha_mul]
      _ = |(u : ℝ)| * |Λ| := abs_mul _ _
  have hL₁_real : (L₁ : ℝ) ≤ (2 : ℝ) ^ B := by exact_mod_cast hL₁_le
  have hL₁_pos_R : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  calc (1 / 2 : ℝ) ^ (B + 1) = (1 / 2 : ℝ) / (2 : ℝ) ^ B := by rw [pow_succ', one_div, inv_pow]; ring
    _ ≤ (1 / 2 : ℝ) / |(u : ℝ)| := by gcongr; exact hu_abs_le.trans hL₁_real
    _ ≤ |Λ| := (div_le_iff₀ hu_abs_pos).mpr (by linarith)

private theorem exists_siegel_bivarPoly {N a b : ℕ} (p : LargeCoprimeParams N a b) :
    ∃ c : Fin p.L₁ × Fin p.L₂ → ℤ,
      (∃ idx, c idx ≠ 0) ∧
      (∀ idx, |c idx| ≤ ((2 ^ p.E_Hc : ℕ) : ℤ)) ∧
      ∀ s < p.S, ∀ t < p.T,
        bivarEval (((a : ℝ) / (b : ℝ) : ℂ) ^ s) ((N : ℂ) ^ s)
          ((eulerDeriv b a)^[t] (auxBivarPoly c)) = 0 := by
  let A : (Fin p.S × Fin p.T) → (Fin p.L₁ × Fin p.L₂) → ℤ := fun st ij =>
    ((b * ij.1.1 + a * ij.2.1 : ℕ) : ℤ) ^ st.2.1 *
      (a : ℤ) ^ (ij.1.1 * st.1.1) *
      (b : ℤ) ^ ((p.L₁ - 1 - ij.1.1) * st.1.1) *
      (N : ℤ) ^ (ij.2.1 * st.1.1)
  let E_A : ℕ := 3 * p.T * p.B + 2 * p.L₁ * p.S * p.B + p.L₂ * p.S * p.K_N
  let B_A : ℕ := 2 ^ E_A
  let Hc : ℕ := 2 ^ p.E_Hc
  have hA_bd : ∀ st ij, |A st ij| ≤ (B_A : ℤ) := by
    intro st ij
    dsimp only [A]
    have hnonneg : 0 ≤ ((b * ij.1.1 + a * ij.2.1 : ℕ) : ℤ) ^ st.2.1 *
        (a : ℤ) ^ (ij.1.1 * st.1.1) *
        (b : ℤ) ^ ((p.L₁ - 1 - ij.1.1) * st.1.1) *
        (N : ℤ) ^ (ij.2.1 * st.1.1) := by positivity
    rw [abs_of_nonneg hnonneg]
    have h1_nat : (b * ij.1.1 + a * ij.2.1) ^ st.2.1 ≤ 2 ^ (3 * p.T * p.B) := by
      have hbase : b * ij.1.1 + a * ij.2.1 ≤ 2 ^ (3 * p.B) := by
        have hle : b * ij.1.1 + a * ij.2.1 ≤ b * p.L₁ + a * p.L₂ := by
          have hi := ij.1.isLt.le
          have hj := ij.2.isLt.le
          gcongr
        exact hle.trans p.hsum_L_lt
      calc (b * ij.1.1 + a * ij.2.1) ^ st.2.1
          ≤ (2 ^ (3 * p.B)) ^ st.2.1 := Nat.pow_le_pow_left hbase _
        _ = 2 ^ (3 * st.2.1 * p.B) := by rw [← pow_mul]; congr 1; ring
        _ ≤ 2 ^ (3 * p.T * p.B) := Nat.pow_le_pow_right (by decide) (by
            have ht := st.2.isLt.le
            nlinarith)
    have h2_nat : a ^ (ij.1.1 * st.1.1) * b ^ ((p.L₁ - 1 - ij.1.1) * st.1.1) ≤
        2 ^ (2 * p.L₁ * p.S * p.B) := by
      have hsum_exp : ij.1.1 * st.1.1 + (p.L₁ - 1 - ij.1.1) * st.1.1 ≤ p.L₁ * p.S := by
        have hi : ij.1.1 ≤ p.L₁ - 1 := Nat.lt_iff_le_pred p.hL₁_pos |>.mp ij.1.isLt
        have hs : st.1.1 ≤ p.S := st.1.isLt.le
        calc ij.1.1 * st.1.1 + (p.L₁ - 1 - ij.1.1) * st.1.1
            = (ij.1.1 + (p.L₁ - 1 - ij.1.1)) * st.1.1 := by ring
          _ = (p.L₁ - 1) * st.1.1 := by rw [Nat.add_sub_cancel' hi]
          _ ≤ p.L₁ * p.S := Nat.mul_le_mul (Nat.sub_le p.L₁ 1) hs
      calc a ^ (ij.1.1 * st.1.1) * b ^ ((p.L₁ - 1 - ij.1.1) * st.1.1)
          ≤ (2 ^ (2 * p.B)) ^ (ij.1.1 * st.1.1) * (2 ^ (2 * p.B)) ^ ((p.L₁ - 1 - ij.1.1) * st.1.1) := by
            gcongr
            · exact p.ha_lt.le
            · have hb_le : b ≤ 2 ^ p.B := p.hb_lt.le
              exact hb_le.trans (Nat.pow_le_pow_right (by decide) (by omega))
        _ = (2 ^ (2 * p.B)) ^ (ij.1.1 * st.1.1 + (p.L₁ - 1 - ij.1.1) * st.1.1) := (pow_add _ _ _).symm
        _ ≤ (2 ^ (2 * p.B)) ^ (p.L₁ * p.S) := Nat.pow_le_pow_right (Nat.one_le_pow _ 2 (by decide)) hsum_exp
        _ = 2 ^ (2 * p.L₁ * p.S * p.B) := by rw [← pow_mul]; congr 1; ring
    have h3_nat : N ^ (ij.2.1 * st.1.1) ≤ 2 ^ (p.L₂ * p.S * p.K_N) := by
      have hN_le : N ≤ 2 ^ p.K_N := by have := p.hN1_lt; omega
      have hexp : ij.2.1 * st.1.1 ≤ p.L₂ * p.S := Nat.mul_le_mul ij.2.isLt.le st.1.isLt.le
      calc N ^ (ij.2.1 * st.1.1) ≤ (2 ^ p.K_N) ^ (ij.2.1 * st.1.1) := Nat.pow_le_pow_left hN_le _
        _ ≤ (2 ^ p.K_N) ^ (p.L₂ * p.S) := Nat.pow_le_pow_right (Nat.one_le_pow _ 2 (by decide)) hexp
        _ = 2 ^ (p.L₂ * p.S * p.K_N) := by rw [← pow_mul]; congr 1; ring
    have hprod_nat : (b * ij.1.1 + a * ij.2.1) ^ st.2.1 *
        a ^ (ij.1.1 * st.1.1) * b ^ ((p.L₁ - 1 - ij.1.1) * st.1.1) *
        N ^ (ij.2.1 * st.1.1) ≤ B_A := by
      calc (b * ij.1.1 + a * ij.2.1) ^ st.2.1 *
            a ^ (ij.1.1 * st.1.1) * b ^ ((p.L₁ - 1 - ij.1.1) * st.1.1) *
            N ^ (ij.2.1 * st.1.1)
          = (b * ij.1.1 + a * ij.2.1) ^ st.2.1 *
              (a ^ (ij.1.1 * st.1.1) * b ^ ((p.L₁ - 1 - ij.1.1) * st.1.1)) *
              N ^ (ij.2.1 * st.1.1) := by ring
        _ ≤ 2 ^ (3 * p.T * p.B) * 2 ^ (2 * p.L₁ * p.S * p.B) * 2 ^ (p.L₂ * p.S * p.K_N) := by
              gcongr
        _ = B_A := by dsimp only [B_A, E_A]; rw [← pow_add, ← pow_add]
    exact_mod_cast hprod_nat
  have hcard : (Fintype.card (Fin p.L₁ × Fin p.L₂) * B_A * Hc + 1) ^ Fintype.card (Fin p.S × Fin p.T) <
      (Hc + 1) ^ Fintype.card (Fin p.L₁ × Fin p.L₂) := by
    have hι : Fintype.card (Fin p.S × Fin p.T) = p.S * p.T := by simp
    have hκ : Fintype.card (Fin p.L₁ × Fin p.L₂) = p.L₁ * p.L₂ := by simp
    rw [hι, hκ]
    refine siegel_height_criterion (K := p.L₁ * p.L₂ * B_A) (H := Hc) (M := p.S * p.T)
      (N := p.L₁ * p.L₂) ?_ ?_ ?_
    · have := p.hL₁_pos; have := p.hL₂_pos
      have : 1 ≤ B_A := Nat.one_le_pow _ 2 (by decide)
      nlinarith
    · have hst_le : p.S * p.T ≤ 2 * (p.S * p.T) := Nat.le_mul_of_pos_left _ (by decide)
      rw [p.hL_eq, Nat.mul_assoc]
      exact hst_le
    · have hK_le_Hc : p.L₁ * p.L₂ * B_A ≤ Hc := by
        have hEH : p.E_Hc = p.B + E_A := by rw [p.hE_Hc_eq]; dsimp only [E_A]; ring
        calc p.L₁ * p.L₂ * B_A ≤ 2 ^ p.B * 2 ^ E_A := Nat.mul_le_mul p.hL_le_pow le_rfl
          _ = 2 ^ (p.B + E_A) := (pow_add 2 _ _).symm
          _ = Hc := by rw [← hEH]
      have hdiff : p.L₁ * p.L₂ - p.S * p.T = p.S * p.T := by
        rw [p.hL_eq, Nat.mul_assoc]
        omega
      rw [hdiff]
      have hST_pos : 0 < p.S * p.T := Nat.mul_pos (by have := p.hS_ge2; omega) p.hT_pos
      exact Nat.pow_lt_pow_left (lt_of_le_of_lt hK_le_Hc (Nat.lt_succ_self Hc)) hST_pos.ne'
  obtain ⟨c, hc_ne, hc_bd, hAx⟩ := siegel_pigeonhole_int A B_A Hc hA_bd hcard
  refine ⟨c, hc_ne, hc_bd, fun s hs t ht => ?_⟩
  have hb_ne : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by
    have := p.hL_le_b; have := p.hL₁_pos; have := p.hL₂_pos; nlinarith)
  have hmul_zero : (b : ℂ) ^ ((p.L₁ - 1) * s) *
      bivarEval (((a : ℝ) / (b : ℝ) : ℂ) ^ s) ((N : ℂ) ^ s)
        ((eulerDeriv b a)^[t] (auxBivarPoly c)) = 0 := by
    rw [bivarEval_iterate_eulerDeriv_auxBivarPoly p.hL₁_pos p.hL₂_pos, Finset.mul_sum]
    have hsum_eq : ∑ ij : Fin p.L₁ × Fin p.L₂,
        (b : ℂ) ^ ((p.L₁ - 1) * s) *
          ((c ij : ℂ) * ((b * ij.1.1 + a * ij.2.1 : ℕ) : ℂ) ^ t *
            (((a : ℝ) / (b : ℝ) : ℂ) ^ s) ^ ij.1.1 * ((N : ℂ) ^ s) ^ ij.2.1) =
        ((∑ ij : Fin p.L₁ × Fin p.L₂, A (⟨s, hs⟩, ⟨t, ht⟩) ij * c ij : ℤ) : ℂ) := by
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun ij _ => ?_
      have hi : ij.1.1 ≤ p.L₁ - 1 := Nat.lt_iff_le_pred p.hL₁_pos |>.mp ij.1.isLt
      have hdiv_pow : ((b : ℂ) ^ ((p.L₁ - 1) * s)) * (((a : ℂ) / (b : ℂ)) ^ s) ^ ij.1.1 =
          (a : ℂ) ^ (ij.1.1 * s) * (b : ℂ) ^ ((p.L₁ - 1 - ij.1.1) * s) := by
        have h1 : (p.L₁ - 1) * s = ij.1.1 * s + (p.L₁ - 1 - ij.1.1) * s := by
          rw [← Nat.add_mul, Nat.add_sub_cancel' hi]
        rw [← pow_mul, div_pow, mul_comm s ij.1.1, h1, pow_add]
        have hden : (b : ℂ) ^ (ij.1.1 * s) ≠ 0 := pow_ne_zero _ hb_ne
        field_simp [hden]
      have h1 : (b : ℂ) ^ ((p.L₁ - 1) * s) *
            ((c ij : ℂ) * ((b * ij.1.1 + a * ij.2.1 : ℕ) : ℂ) ^ t *
              (((a : ℝ) / (b : ℝ) : ℂ) ^ s) ^ ij.1.1 * ((N : ℂ) ^ s) ^ ij.2.1) =
          (c ij : ℂ) * ((b * ij.1.1 + a * ij.2.1 : ℕ) : ℂ) ^ t * (N : ℂ) ^ (ij.2.1 * s) *
            ((b : ℂ) ^ ((p.L₁ - 1) * s) * (((a : ℂ) / (b : ℂ)) ^ s) ^ ij.1.1) := by
        rw [← pow_mul (N : ℂ) s ij.2.1, mul_comm s ij.2.1]
        push_cast
        ring
      rw [h1, hdiv_pow]
      dsimp only [A]
      push_cast
      ring
    rw [hsum_eq, hAx (⟨s, hs⟩, ⟨t, ht⟩), Int.cast_zero]
  exact (mul_eq_zero.mp hmul_zero).resolve_left (pow_ne_zero _ hb_ne)

private theorem two_log_cubic_eval_lower_bound {N a b : ℕ} (hN : 2 ≤ N)
    (p : LargeCoprimeParams N a b) (c : Fin p.L₁ × Fin p.L₂ → ℤ)
    {s₀ t₀ : ℕ} (hs₀ : s₀ < p.S₁) (ht₀ : t₀ < p.T)
    (hval_ne : bivarEval ((((a : ℝ) / (b : ℝ) : ℝ) : ℂ) ^ s₀) (((N : ℝ) : ℂ) ^ s₀)
      ((eulerDeriv b a)^[t₀] (auxBivarPoly c)) ≠ 0) :
    (1 / 2 : ℝ) ^ p.E_lower ≤
      ‖((Real.log (N : ℝ) / (a : ℝ) : ℝ) : ℂ) ^ t₀ *
        bivarEval ((((a : ℝ) / (b : ℝ) : ℝ) : ℂ) ^ s₀) (((N : ℝ) : ℂ) ^ s₀)
          ((eulerDeriv b a)^[t₀] (auxBivarPoly c))‖ := by
  have hcast_ab : ((((a : ℝ) / (b : ℝ) : ℝ) : ℂ)) = (a : ℂ) / (b : ℂ) := by push_cast; rfl
  have hcast_N : (((N : ℝ) : ℂ)) = (N : ℂ) := by push_cast; rfl
  rw [hcast_ab, hcast_N] at hval_ne ⊢
  set val := bivarEval (((a : ℂ) / (b : ℂ)) ^ s₀) ((N : ℂ) ^ s₀)
    ((eulerDeriv b a)^[t₀] (auxBivarPoly c))
  have hb_pos_nat : 0 < b := by have := p.hL_le_b; have := p.hL₁_pos; have := p.hL₂_pos; nlinarith
  have ha_pos_nat : 0 < a := lt_of_lt_of_le p.hL₁_pos p.hL₁_lt_a.le
  have hb_ne : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos_nat.ne'
  let Z_int : ℤ := ∑ ij : Fin p.L₁ × Fin p.L₂,
    c ij * ((b * ij.1.1 + a * ij.2.1 : ℕ) : ℤ) ^ t₀ *
      (a : ℤ) ^ (ij.1.1 * s₀) * (b : ℤ) ^ ((p.L₁ - 1 - ij.1.1) * s₀) * (N : ℤ) ^ (ij.2.1 * s₀)
  have hmul_int : (b : ℂ) ^ ((p.L₁ - 1) * s₀) * val = (Z_int : ℂ) := by
    dsimp only [val, Z_int]
    rw [bivarEval_iterate_eulerDeriv_auxBivarPoly p.hL₁_pos p.hL₂_pos, Finset.mul_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun ij _ => ?_
    have hi : ij.1.1 ≤ p.L₁ - 1 := Nat.lt_iff_le_pred p.hL₁_pos |>.mp ij.1.isLt
    have hdiv_pow : ((b : ℂ) ^ ((p.L₁ - 1) * s₀)) * (((a : ℂ) / (b : ℂ)) ^ s₀) ^ ij.1.1 =
        (a : ℂ) ^ (ij.1.1 * s₀) * (b : ℂ) ^ ((p.L₁ - 1 - ij.1.1) * s₀) := by
      have h1 : (p.L₁ - 1) * s₀ = ij.1.1 * s₀ + (p.L₁ - 1 - ij.1.1) * s₀ := by
        rw [← Nat.add_mul, Nat.add_sub_cancel' hi]
      rw [← pow_mul, div_pow, mul_comm s₀ ij.1.1, h1, pow_add]
      field_simp [pow_ne_zero (ij.1.1 * s₀) hb_ne]
    have h1 : (b : ℂ) ^ ((p.L₁ - 1) * s₀) *
          ((c ij : ℂ) * ((b * ij.1.1 + a * ij.2.1 : ℕ) : ℂ) ^ t₀ *
            (((a : ℂ) / (b : ℂ)) ^ s₀) ^ ij.1.1 * ((N : ℂ) ^ s₀) ^ ij.2.1) =
        (c ij : ℂ) * ((b * ij.1.1 + a * ij.2.1 : ℕ) : ℂ) ^ t₀ * (N : ℂ) ^ (ij.2.1 * s₀) *
          ((b : ℂ) ^ ((p.L₁ - 1) * s₀) * (((a : ℂ) / (b : ℂ)) ^ s₀) ^ ij.1.1) := by
      rw [← pow_mul (N : ℂ) s₀ ij.2.1, mul_comm s₀ ij.2.1]
      push_cast
      ring
    rw [h1, hdiv_pow]
    push_cast
    ring
  have hZ_ne : Z_int ≠ 0 := by
    intro h0
    have hmul0 : (b : ℂ) ^ ((p.L₁ - 1) * s₀) * val = 0 := by rw [hmul_int, h0, Int.cast_zero]
    exact hval_ne ((mul_eq_zero.mp hmul0).resolve_left (pow_ne_zero _ hb_ne))
  have h1_le_norm : (1 : ℝ) ≤ (b : ℝ) ^ ((p.L₁ - 1) * s₀) * ‖val‖ := by
    have hZ_ge1 : (1 : ℝ) ≤ ‖(Z_int : ℂ)‖ := by
      rw [Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs hZ_ne
    have hnorm_eq : ‖(Z_int : ℂ)‖ = (b : ℝ) ^ ((p.L₁ - 1) * s₀) * ‖val‖ := by
      rw [← hmul_int, norm_mul, norm_pow, Complex.norm_natCast]
    linarith
  have hb_pow_le : (b : ℝ) ^ ((p.L₁ - 1) * s₀) ≤ (2 : ℝ) ^ (p.L₁ * p.S₁ * p.B) := by
    have hb_le : (b : ℝ) ≤ (2 : ℝ) ^ p.B := by exact_mod_cast p.hb_lt.le
    have hexp : (p.L₁ - 1) * s₀ ≤ p.L₁ * p.S₁ := Nat.mul_le_mul (Nat.sub_le p.L₁ 1) hs₀.le
    calc (b : ℝ) ^ ((p.L₁ - 1) * s₀) ≤ ((2 : ℝ) ^ p.B) ^ ((p.L₁ - 1) * s₀) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hb_le _
      _ ≤ ((2 : ℝ) ^ p.B) ^ (p.L₁ * p.S₁) := pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hexp
      _ = (2 : ℝ) ^ (p.L₁ * p.S₁ * p.B) := by rw [← pow_mul]; congr 1; ring
  have hval_ge : (1 / 2 : ℝ) ^ (p.L₁ * p.S₁ * p.B) ≤ ‖val‖ := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (p.L₁ * p.S₁ * p.B) := by positivity
    rw [one_div, inv_pow, inv_le_iff_one_le_mul₀ hpos]
    calc (1 : ℝ) ≤ (b : ℝ) ^ ((p.L₁ - 1) * s₀) * ‖val‖ := h1_le_norm
      _ ≤ (2 : ℝ) ^ (p.L₁ * p.S₁ * p.B) * ‖val‖ := by gcongr
      _ = ‖val‖ * (2 : ℝ) ^ (p.L₁ * p.S₁ * p.B) := mul_comm _ _
  have hlogN_ge : (1 / 2 : ℝ) ≤ Real.log (N : ℝ) := by
    have h2N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    calc (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) h2N
  have hslope_ge : (1 / 2 : ℝ) ^ (3 * p.B) ≤ Real.log (N : ℝ) / (a : ℝ) := by
    have ha_pos_R : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos_nat
    have ha_le_R : (a : ℝ) ≤ (2 : ℝ) ^ (2 * p.B) := by exact_mod_cast p.ha_lt.le
    have hpow_ge : (2 : ℝ) ^ (2 * p.B + 1) ≤ (2 : ℝ) ^ (3 * p.B) :=
      pow_le_pow_right₀ (by norm_num) (by have := p.hB_ge20; omega)
    calc (1 / 2 : ℝ) ^ (3 * p.B) ≤ (1 / 2 : ℝ) ^ (2 * p.B + 1) := by
          rw [one_div, inv_pow, inv_pow]
          exact inv_anti₀ (by positivity) hpow_ge
      _ = (1 / 2 : ℝ) / (2 : ℝ) ^ (2 * p.B) := by rw [pow_succ', one_div, inv_pow]; ring
      _ ≤ Real.log (N : ℝ) / (a : ℝ) := div_le_div₀ (by positivity) hlogN_ge ha_pos_R ha_le_R
  have hslope_pow : (1 / 2 : ℝ) ^ (3 * p.T * p.B) ≤ ‖((Real.log (N : ℝ) / (a : ℝ) : ℝ) : ℂ) ^ t₀‖ := by
    have hnn : 0 ≤ Real.log (N : ℝ) / (a : ℝ) := by positivity
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
    have hpow_t : ((1 / 2 : ℝ) ^ (3 * p.B)) ^ t₀ ≤ (Real.log (N : ℝ) / (a : ℝ)) ^ t₀ :=
      pow_le_pow_left₀ (by positivity) hslope_ge t₀
    have hexp_t : (1 / 2 : ℝ) ^ (3 * p.T * p.B) ≤ (1 / 2 : ℝ) ^ (3 * p.B * t₀) := by
      rw [one_div, inv_pow, inv_pow]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by nlinarith [ht₀.le]))
    have h3 : ((1 / 2 : ℝ) ^ (3 * p.B)) ^ t₀ = (1 / 2 : ℝ) ^ (3 * p.B * t₀) := by rw [← pow_mul]
    rw [← h3] at hexp_t
    exact hexp_t.trans hpow_t
  rw [norm_mul]
  calc (1 / 2 : ℝ) ^ p.E_lower = (1 / 2 : ℝ) ^ (3 * p.T * p.B) * (1 / 2 : ℝ) ^ (p.L₁ * p.S₁ * p.B) := by
        rw [p.hE_lower_eq, pow_add]
    _ ≤ ‖((Real.log (N : ℝ) / (a : ℝ) : ℝ) : ℂ) ^ t₀‖ * ‖val‖ := by
        gcongr

private theorem two_log_cubic_perturbation_bound {N a b : ℕ} (hN : 2 ≤ N)
    (hb : 1 ≤ b) (hab : b < a) (p : LargeCoprimeParams N a b)
    (c : Fin p.L₁ × Fin p.L₂ → ℤ) (hc : ∀ idx, |c idx| ≤ ((2 ^ p.E_Hc : ℕ) : ℤ))
    {s t : ℕ} (hs : s ≤ p.S₁) (ht : t < p.T) :
    let α_r : ℝ := (a : ℝ) / (b : ℝ)
    let ω : Fin p.L₁ × Fin p.L₂ → ℝ := fun ij =>
      (ij.1.1 : ℝ) * Real.log α_r + (ij.2.1 : ℝ) * Real.log (N : ℝ)
    ‖iteratedDeriv t (expSumFun (fun ij => (c ij : ℂ)) (fun ij => (ω ij : ℂ))) (s : ℂ) -
        ((Real.log (N : ℝ) / (a : ℝ) : ℝ) : ℂ) ^ t *
          bivarEval ((α_r : ℂ) ^ s) (((N : ℝ) : ℂ) ^ s) ((eulerDeriv b a)^[t] (auxBivarPoly c))‖ ≤
      (2 : ℝ) ^ p.E_err * |(a : ℝ) * Real.log α_r - (b : ℝ) * Real.log (N : ℝ)| := by
  intro α_r ω
  let ω₀ : Fin p.L₁ × Fin p.L₂ → ℝ := fun ij =>
    (Real.log (N : ℝ) / (a : ℝ)) * ((b * ij.1.1 + a * ij.2.1 : ℕ) : ℝ)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hα_gt1 : 1 < α_r := (one_lt_div hb_pos).mpr (by exact_mod_cast hab)
  have hα_pos : 0 < α_r := zero_lt_one.trans hα_gt1
  have hF_eval : iteratedDeriv t (expSumFun (fun ij => (c ij : ℂ)) (fun ij => (ω ij : ℂ))) (s : ℂ) =
      ∑ ij : Fin p.L₁ × Fin p.L₂,
        (c ij : ℂ) * (ω ij : ℂ) ^ t * ((α_r : ℂ) ^ s) ^ ij.1.1 * ((N : ℂ) ^ s) ^ ij.2.1 := by
    rw [iteratedDeriv_expSumFun]
    refine Finset.sum_congr rfl fun ij _ => ?_
    have hexp : Complex.exp ((ω ij : ℂ) * (s : ℂ)) =
        ((α_r : ℂ) ^ s) ^ ij.1.1 * ((N : ℂ) ^ s) ^ ij.2.1 := by
      have hreal : Real.exp (ω ij * (s : ℝ)) = (α_r ^ s) ^ ij.1.1 * ((N : ℝ) ^ s) ^ ij.2.1 := by
        dsimp only [ω]
        rw [add_mul, Real.exp_add]
        congr 1
        · rw [← Real.rpow_natCast α_r s, ← Real.rpow_natCast (α_r ^ (s : ℝ)) ij.1.1,
            ← Real.rpow_mul hα_pos.le, Real.rpow_def_of_pos hα_pos]
          congr 1; ring
        · rw [← Real.rpow_natCast (N : ℝ) s, ← Real.rpow_natCast ((N : ℝ) ^ (s : ℝ)) ij.2.1,
            ← Real.rpow_mul hN_pos.le, Real.rpow_def_of_pos hN_pos]
          congr 1; ring
      have hcast : ((ω ij : ℂ) * (s : ℂ)) = ((ω ij * (s : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, ← Complex.ofReal_exp, hreal]
      push_cast; rfl
    rw [hexp]; ring
  have hP_eval : ((Real.log (N : ℝ) / (a : ℝ) : ℝ) : ℂ) ^ t *
      bivarEval ((α_r : ℂ) ^ s) (((N : ℝ) : ℂ) ^ s) ((eulerDeriv b a)^[t] (auxBivarPoly c)) =
      ∑ ij : Fin p.L₁ × Fin p.L₂,
        (c ij : ℂ) * (ω₀ ij : ℂ) ^ t * ((α_r : ℂ) ^ s) ^ ij.1.1 * ((N : ℂ) ^ s) ^ ij.2.1 := by
    rw [Complex.ofReal_natCast, bivarEval_iterate_eulerDeriv_auxBivarPoly p.hL₁_pos p.hL₂_pos,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij _ => ?_
    have hω₀_pow : ((Real.log (N : ℝ) / (a : ℝ) : ℝ) : ℂ) ^ t *
        ((b * ij.1.1 + a * ij.2.1 : ℕ) : ℂ) ^ t = (ω₀ ij : ℂ) ^ t := by
      rw [← mul_pow]
      congr 1
      dsimp only [ω₀]
      push_cast
      rfl
    calc ((Real.log (N : ℝ) / (a : ℝ) : ℝ) : ℂ) ^ t *
          ((c ij : ℂ) * ((b * ij.1.1 + a * ij.2.1 : ℕ) : ℂ) ^ t *
            ((α_r : ℂ) ^ s) ^ ij.1.1 * ((N : ℂ) ^ s) ^ ij.2.1)
        = (c ij : ℂ) * (((Real.log (N : ℝ) / (a : ℝ) : ℝ) : ℂ) ^ t *
            ((b * ij.1.1 + a * ij.2.1 : ℕ) : ℂ) ^ t) *
            ((α_r : ℂ) ^ s) ^ ij.1.1 * ((N : ℂ) ^ s) ^ ij.2.1 := by ring
      _ = _ := by rw [hω₀_pow]
  rw [hF_eval, hP_eval, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hα_le_K : α_r ≤ (2 : ℝ) ^ p.K_N := by
    have h1 : α_r ≤ (N + 1 : ℝ) := by
      dsimp only [α_r]
      rw [div_le_iff₀ hb_pos]
      exact_mod_cast p.ha_le
    have h2 : (N + 1 : ℝ) ≤ (2 : ℝ) ^ p.K_N := by exact_mod_cast p.hN1_lt.le
    exact h1.trans h2
  have hK_pow_B : (2 : ℝ) ^ p.K_N ≤ (2 : ℝ) ^ p.B :=
    pow_le_pow_right₀ (by norm_num) p.hK_le_B
  have hα_le_B : α_r ≤ (2 : ℝ) ^ p.B := hα_le_K.trans hK_pow_B
  have hN_le_K : (N : ℝ) ≤ (2 : ℝ) ^ p.K_N := by
    exact_mod_cast (show N ≤ 2 ^ p.K_N by have := p.hN1_lt; omega)
  have hN_le_B : (N : ℝ) ≤ (2 : ℝ) ^ p.B := hN_le_K.trans hK_pow_B
  have hlogα_nn : 0 ≤ Real.log α_r := Real.log_nonneg hα_gt1.le
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hlogα_le : Real.log α_r ≤ (2 : ℝ) ^ p.B :=
    ((Real.log_le_sub_one_of_pos hα_pos).trans (by linarith)).trans hα_le_B
  have hlogN_le : Real.log (N : ℝ) ≤ (2 : ℝ) ^ p.B :=
    ((Real.log_le_sub_one_of_pos hN_pos).trans (by linarith)).trans hN_le_B
  have hLsum_R : ((p.L₁ + p.L₂ : ℕ) : ℝ) ≤ (2 : ℝ) ^ p.B := by exact_mod_cast p.hL₁_add_L₂
  let M_ω : ℝ := (2 : ℝ) ^ (2 * p.B)
  have hM_ge1 : (1 : ℝ) ≤ M_ω := one_le_pow₀ (by norm_num)
  let Λ : ℝ := (a : ℝ) * Real.log α_r - (b : ℝ) * Real.log (N : ℝ)
  have hterm : ∀ ij : Fin p.L₁ × Fin p.L₂,
      ‖(c ij : ℂ) * (ω ij : ℂ) ^ t * ((α_r : ℂ) ^ s) ^ ij.1.1 * ((N : ℂ) ^ s) ^ ij.2.1 -
          (c ij : ℂ) * (ω₀ ij : ℂ) ^ t * ((α_r : ℂ) ^ s) ^ ij.1.1 * ((N : ℂ) ^ s) ^ ij.2.1‖ ≤
        (2 : ℝ) ^ p.E_Hc * (2 : ℝ) ^ p.B * (2 : ℝ) ^ (2 * p.T * p.B) *
          (2 : ℝ) ^ (p.L₁ * p.S₁ * p.B) * (2 : ℝ) ^ (p.L₂ * p.S₁ * p.K_N) * |Λ| := by
    intro ij
    have hfac : (c ij : ℂ) * (ω ij : ℂ) ^ t * ((α_r : ℂ) ^ s) ^ ij.1.1 * ((N : ℂ) ^ s) ^ ij.2.1 -
        (c ij : ℂ) * (ω₀ ij : ℂ) ^ t * ((α_r : ℂ) ^ s) ^ ij.1.1 * ((N : ℂ) ^ s) ^ ij.2.1 =
        (c ij : ℂ) * ((ω ij : ℂ) ^ t - (ω₀ ij : ℂ) ^ t) *
          ((α_r : ℂ) ^ s) ^ ij.1.1 * ((N : ℂ) ^ s) ^ ij.2.1 := by ring
    rw [hfac, norm_mul, norm_mul, norm_mul]
    have hc_bd : ‖(c ij : ℂ)‖ ≤ (2 : ℝ) ^ p.E_Hc := by
      rw [Complex.norm_intCast, ← Int.cast_abs]
      exact_mod_cast hc ij
    have hω_nn : 0 ≤ ω ij := by dsimp only [ω]; positivity
    have hω_le : ω ij ≤ M_ω := by
      dsimp only [ω, M_ω]
      calc (ij.1.1 : ℝ) * Real.log α_r + (ij.2.1 : ℝ) * Real.log (N : ℝ)
          ≤ (ij.1.1 : ℝ) * (2 : ℝ) ^ p.B + (ij.2.1 : ℝ) * (2 : ℝ) ^ p.B := by gcongr
        _ = ((ij.1.1 + ij.2.1 : ℕ) : ℝ) * (2 : ℝ) ^ p.B := by push_cast; ring
        _ ≤ ((p.L₁ + p.L₂ : ℕ) : ℝ) * (2 : ℝ) ^ p.B :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast (show ij.1.1 + ij.2.1 ≤ p.L₁ + p.L₂ by
              have := ij.1.isLt; have := ij.2.isLt; omega)) (by positivity)
        _ ≤ (2 : ℝ) ^ p.B * (2 : ℝ) ^ p.B := by gcongr
        _ = (2 : ℝ) ^ (2 * p.B) := by rw [← pow_add, two_mul]
    have hω₀_nn : 0 ≤ ω₀ ij := by dsimp only [ω₀]; positivity
    have hω₀_le : ω₀ ij ≤ M_ω := by
      dsimp only [ω₀, M_ω]
      have hba_le : ((b * ij.1.1 + a * ij.2.1 : ℕ) : ℝ) ≤ (a : ℝ) * ((p.L₁ + p.L₂ : ℕ) : ℝ) := by
        exact_mod_cast (show b * ij.1.1 + a * ij.2.1 ≤ a * (p.L₁ + p.L₂) by
          have hi := ij.1.isLt.le; have hj := ij.2.isLt.le
          calc b * ij.1.1 + a * ij.2.1 ≤ a * ij.1.1 + a * ij.2.1 := by gcongr
            _ = a * (ij.1.1 + ij.2.1) := by ring
            _ ≤ a * (p.L₁ + p.L₂) := by gcongr)
      calc (Real.log (N : ℝ) / (a : ℝ)) * ((b * ij.1.1 + a * ij.2.1 : ℕ) : ℝ)
          ≤ (Real.log (N : ℝ) / (a : ℝ)) * ((a : ℝ) * ((p.L₁ + p.L₂ : ℕ) : ℝ)) := by gcongr
        _ = Real.log (N : ℝ) * ((p.L₁ + p.L₂ : ℕ) : ℝ) := by field_simp [ha_pos.ne']
        _ ≤ (2 : ℝ) ^ p.B * (2 : ℝ) ^ p.B := mul_le_mul hlogN_le hLsum_R (Nat.cast_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ (2 * p.B) := by rw [← pow_add, two_mul]
    have hdiff_le : |ω ij - ω₀ ij| ≤ |Λ| := by
      have hrew : ω ij - ω₀ ij = ((ij.1.1 : ℝ) / (a : ℝ)) * Λ := by
        dsimp only [ω, ω₀, Λ]
        push_cast
        field_simp [ha_pos.ne']
        ring
      have hfrac_nn : 0 ≤ (ij.1.1 : ℝ) / (a : ℝ) := by positivity
      have hfrac_le1 : (ij.1.1 : ℝ) / (a : ℝ) ≤ 1 := by
        rw [div_le_one ha_pos]
        exact_mod_cast (ij.1.isLt.trans p.hL₁_lt_a).le
      rw [hrew, abs_mul, abs_of_nonneg hfrac_nn]
      calc ((ij.1.1 : ℝ) / (a : ℝ)) * |Λ| ≤ 1 * |Λ| := mul_le_mul_of_nonneg_right hfrac_le1 (abs_nonneg _)
        _ = |Λ| := one_mul _
    have hpow_diff : ‖(ω ij : ℂ) ^ t - (ω₀ ij : ℂ) ^ t‖ ≤
        (2 : ℝ) ^ p.B * (2 : ℝ) ^ (2 * p.T * p.B) * |Λ| := by
      have hcast : (ω ij : ℂ) ^ t - (ω₀ ij : ℂ) ^ t = (((ω ij) ^ t - (ω₀ ij) ^ t : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_eq_abs]
      have habs := abs_pow_sub_pow_le hM_ge1
        (by rwa [abs_of_nonneg hω_nn]) (by rwa [abs_of_nonneg hω₀_nn]) t
      have ht_le : (t : ℝ) ≤ (2 : ℝ) ^ p.B := by
        exact_mod_cast (ht.le.trans p.hT_le_pow)
      have hM_pow : M_ω ^ t ≤ (2 : ℝ) ^ (2 * p.T * p.B) := by
        dsimp only [M_ω]
        rw [← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by nlinarith [ht.le])
      calc |(ω ij) ^ t - (ω₀ ij) ^ t| ≤ (t : ℝ) * M_ω ^ t * |ω ij - ω₀ ij| := habs
        _ ≤ (2 : ℝ) ^ p.B * (2 : ℝ) ^ (2 * p.T * p.B) * |Λ| := by gcongr
    have hα_pow : ‖((α_r : ℂ) ^ s) ^ ij.1.1‖ ≤ (2 : ℝ) ^ (p.L₁ * p.S₁ * p.B) := by
      rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα_pos, ← pow_mul]
      have hexp : s * ij.1.1 ≤ p.L₁ * p.S₁ := by nlinarith [ij.1.isLt.le, hs]
      calc α_r ^ (s * ij.1.1) ≤ ((2 : ℝ) ^ p.B) ^ (s * ij.1.1) := pow_le_pow_left₀ hα_pos.le hα_le_B _
        _ ≤ ((2 : ℝ) ^ p.B) ^ (p.L₁ * p.S₁) := pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hexp
        _ = (2 : ℝ) ^ (p.L₁ * p.S₁ * p.B) := by rw [← pow_mul]; congr 1; ring
    have hN_pow : ‖((N : ℂ) ^ s) ^ ij.2.1‖ ≤ (2 : ℝ) ^ (p.L₂ * p.S₁ * p.K_N) := by
      rw [norm_pow, norm_pow, Complex.norm_natCast, ← pow_mul]
      have hexp : s * ij.2.1 ≤ p.L₂ * p.S₁ := by nlinarith [ij.2.isLt.le, hs]
      calc (N : ℝ) ^ (s * ij.2.1) ≤ ((2 : ℝ) ^ p.K_N) ^ (s * ij.2.1) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hN_le_K _
        _ ≤ ((2 : ℝ) ^ p.K_N) ^ (p.L₂ * p.S₁) := pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hexp
        _ = (2 : ℝ) ^ (p.L₂ * p.S₁ * p.K_N) := by rw [← pow_mul]; congr 1; ring
    calc ‖(c ij : ℂ)‖ * ‖(ω ij : ℂ) ^ t - (ω₀ ij : ℂ) ^ t‖ *
          ‖((α_r : ℂ) ^ s) ^ ij.1.1‖ * ‖((N : ℂ) ^ s) ^ ij.2.1‖
        ≤ (2 : ℝ) ^ p.E_Hc * ((2 : ℝ) ^ p.B * (2 : ℝ) ^ (2 * p.T * p.B) * |Λ|) *
            (2 : ℝ) ^ (p.L₁ * p.S₁ * p.B) * (2 : ℝ) ^ (p.L₂ * p.S₁ * p.K_N) := by gcongr
      _ = (2 : ℝ) ^ p.E_Hc * (2 : ℝ) ^ p.B * (2 : ℝ) ^ (2 * p.T * p.B) *
            (2 : ℝ) ^ (p.L₁ * p.S₁ * p.B) * (2 : ℝ) ^ (p.L₂ * p.S₁ * p.K_N) * |Λ| := by ring
  calc ∑ ij : Fin p.L₁ × Fin p.L₂,
        ‖(c ij : ℂ) * (ω ij : ℂ) ^ t * ((α_r : ℂ) ^ s) ^ ij.1.1 * ((N : ℂ) ^ s) ^ ij.2.1 -
            (c ij : ℂ) * (ω₀ ij : ℂ) ^ t * ((α_r : ℂ) ^ s) ^ ij.1.1 * ((N : ℂ) ^ s) ^ ij.2.1‖
      ≤ ∑ _ij : Fin p.L₁ × Fin p.L₂,
          (2 : ℝ) ^ p.E_Hc * (2 : ℝ) ^ p.B * (2 : ℝ) ^ (2 * p.T * p.B) *
            (2 : ℝ) ^ (p.L₁ * p.S₁ * p.B) * (2 : ℝ) ^ (p.L₂ * p.S₁ * p.K_N) * |Λ| :=
          Finset.sum_le_sum fun ij _ => hterm ij
    _ = ((p.L₁ * p.L₂ : ℕ) : ℝ) *
          ((2 : ℝ) ^ p.E_Hc * (2 : ℝ) ^ p.B * (2 : ℝ) ^ (2 * p.T * p.B) *
            (2 : ℝ) ^ (p.L₁ * p.S₁ * p.B) * (2 : ℝ) ^ (p.L₂ * p.S₁ * p.K_N) * |Λ|) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod]
    _ ≤ (2 : ℝ) ^ p.B *
          ((2 : ℝ) ^ p.E_Hc * (2 : ℝ) ^ p.B * (2 : ℝ) ^ (2 * p.T * p.B) *
            (2 : ℝ) ^ (p.L₁ * p.S₁ * p.B) * (2 : ℝ) ^ (p.L₂ * p.S₁ * p.K_N) * |Λ|) := by
          gcongr; exact_mod_cast p.hL_le_pow
    _ = (2 : ℝ) ^ p.E_err * |Λ| := by
          have hpow_eq : (2 : ℝ) ^ p.B * ((2 : ℝ) ^ p.E_Hc * (2 : ℝ) ^ p.B *
              (2 : ℝ) ^ (2 * p.T * p.B) * (2 : ℝ) ^ (p.L₁ * p.S₁ * p.B) *
              (2 : ℝ) ^ (p.L₂ * p.S₁ * p.K_N)) = (2 : ℝ) ^ p.E_err := by
            rw [p.hE_err_eq]
            simp only [← pow_add]
            congr 1
            ring
          calc _ = ((2 : ℝ) ^ p.B * ((2 : ℝ) ^ p.E_Hc * (2 : ℝ) ^ p.B *
                (2 : ℝ) ^ (2 * p.T * p.B) * (2 : ℝ) ^ (p.L₁ * p.S₁ * p.B) *
                (2 : ℝ) ^ (p.L₂ * p.S₁ * p.K_N))) * |Λ| := by ring
            _ = (2 : ℝ) ^ p.E_err * |Λ| := by rw [hpow_eq]

private theorem two_log_cubic_circle_bound {N a b : ℕ} (hN : 2 ≤ N)
    (hb : 1 ≤ b) (hab : b < a) (p : LargeCoprimeParams N a b)
    (c : Fin p.L₁ × Fin p.L₂ → ℤ) (hc : ∀ idx, |c idx| ≤ ((2 ^ p.E_Hc : ℕ) : ℤ))
    {w : ℂ} (hw : ‖w‖ = 5 * (p.S₁ : ℝ)) :
    let α_r : ℝ := (a : ℝ) / (b : ℝ)
    let ω : Fin p.L₁ × Fin p.L₂ → ℝ := fun ij =>
      (ij.1.1 : ℝ) * Real.log α_r + (ij.2.1 : ℝ) * Real.log (N : ℝ)
    ‖expSumFun (fun ij => (c ij : ℂ)) (fun ij => (ω ij : ℂ)) w‖ ≤ (2 : ℝ) ^ p.E_MR := by
  intro α_r ω
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hα_gt1 : 1 < α_r := (one_lt_div hb_pos).mpr (by exact_mod_cast hab)
  have hα_pos : 0 < α_r := zero_lt_one.trans hα_gt1
  have hα_le_K : α_r ≤ (2 : ℝ) ^ p.K_N := by
    have h1 : α_r ≤ (N + 1 : ℝ) := by
      dsimp only [α_r]
      rw [div_le_iff₀ hb_pos]
      exact_mod_cast p.ha_le
    exact h1.trans (by exact_mod_cast p.hN1_lt.le)
  have hα_le_B : α_r ≤ (2 : ℝ) ^ p.B := hα_le_K.trans (pow_le_pow_right₀ (by norm_num) p.hK_le_B)
  have hN_le_K : (N : ℝ) ≤ (2 : ℝ) ^ p.K_N := by
    exact_mod_cast (show N ≤ 2 ^ p.K_N by have := p.hN1_lt; omega)
  have hlogα_nn : 0 ≤ Real.log α_r := Real.log_nonneg hα_gt1.le
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  unfold expSumFun
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ ij : Fin p.L₁ × Fin p.L₂,
      ‖(c ij : ℂ) * Complex.exp ((ω ij : ℂ) * w)‖ ≤
        (2 : ℝ) ^ p.E_Hc * (2 : ℝ) ^ (5 * p.L₁ * p.S₁ * p.B) *
          (2 : ℝ) ^ (5 * p.L₂ * p.S₁ * p.K_N) := by
    intro ij
    rw [norm_mul]
    have hc_bd : ‖(c ij : ℂ)‖ ≤ (2 : ℝ) ^ p.E_Hc := by
      rw [Complex.norm_intCast, ← Int.cast_abs]
      exact_mod_cast hc ij
    have hω_nn : 0 ≤ ω ij := by dsimp only [ω]; positivity
    have hre_eq : ((ω ij : ℂ) * w).re = ω ij * w.re := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hre_le : ω ij * w.re ≤ ω ij * (5 * (p.S₁ : ℝ)) := by
      have hwre : w.re ≤ 5 * (p.S₁ : ℝ) := (Complex.re_le_norm w).trans hw.le
      exact mul_le_mul_of_nonneg_left hwre hω_nn
    have hexp_eq : Real.exp (ω ij * (5 * (p.S₁ : ℝ))) =
        α_r ^ (5 * ij.1.1 * p.S₁) * (N : ℝ) ^ (5 * ij.2.1 * p.S₁) := by
      dsimp only [ω]
      rw [add_mul, Real.exp_add]
      congr 1
      · rw [← Real.rpow_natCast α_r (5 * ij.1.1 * p.S₁), Real.rpow_def_of_pos hα_pos]
        congr 1; push_cast; ring
      · rw [← Real.rpow_natCast (N : ℝ) (5 * ij.2.1 * p.S₁), Real.rpow_def_of_pos hN_pos]
        congr 1; push_cast; ring
    have hexp_bd : ‖Complex.exp ((ω ij : ℂ) * w)‖ ≤
        (2 : ℝ) ^ (5 * p.L₁ * p.S₁ * p.B) * (2 : ℝ) ^ (5 * p.L₂ * p.S₁ * p.K_N) := by
      rw [Complex.norm_exp, hre_eq]
      refine (Real.exp_le_exp.mpr hre_le).trans ?_
      rw [hexp_eq]
      have h1 : α_r ^ (5 * ij.1.1 * p.S₁) ≤ (2 : ℝ) ^ (5 * p.L₁ * p.S₁ * p.B) := by
        have hexp : 5 * ij.1.1 * p.S₁ ≤ 5 * p.L₁ * p.S₁ := by nlinarith [ij.1.isLt.le]
        calc α_r ^ (5 * ij.1.1 * p.S₁) ≤ ((2 : ℝ) ^ p.B) ^ (5 * ij.1.1 * p.S₁) :=
              pow_le_pow_left₀ hα_pos.le hα_le_B _
          _ ≤ ((2 : ℝ) ^ p.B) ^ (5 * p.L₁ * p.S₁) :=
              pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hexp
          _ = (2 : ℝ) ^ (5 * p.L₁ * p.S₁ * p.B) := by rw [← pow_mul]; congr 1; ring
      have h2 : (N : ℝ) ^ (5 * ij.2.1 * p.S₁) ≤ (2 : ℝ) ^ (5 * p.L₂ * p.S₁ * p.K_N) := by
        have hexp : 5 * ij.2.1 * p.S₁ ≤ 5 * p.L₂ * p.S₁ := by nlinarith [ij.2.isLt.le]
        calc (N : ℝ) ^ (5 * ij.2.1 * p.S₁) ≤ ((2 : ℝ) ^ p.K_N) ^ (5 * ij.2.1 * p.S₁) :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hN_le_K _
          _ ≤ ((2 : ℝ) ^ p.K_N) ^ (5 * p.L₂ * p.S₁) :=
              pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hexp
          _ = (2 : ℝ) ^ (5 * p.L₂ * p.S₁ * p.K_N) := by rw [← pow_mul]; congr 1; ring
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    calc ‖(c ij : ℂ)‖ * ‖Complex.exp ((ω ij : ℂ) * w)‖
        ≤ (2 : ℝ) ^ p.E_Hc * ((2 : ℝ) ^ (5 * p.L₁ * p.S₁ * p.B) *
            (2 : ℝ) ^ (5 * p.L₂ * p.S₁ * p.K_N)) :=
          mul_le_mul hc_bd hexp_bd (norm_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ p.E_Hc * (2 : ℝ) ^ (5 * p.L₁ * p.S₁ * p.B) *
            (2 : ℝ) ^ (5 * p.L₂ * p.S₁ * p.K_N) := by ring
  calc ∑ ij : Fin p.L₁ × Fin p.L₂, ‖(c ij : ℂ) * Complex.exp ((ω ij : ℂ) * w)‖
      ≤ ∑ _ij : Fin p.L₁ × Fin p.L₂,
          (2 : ℝ) ^ p.E_Hc * (2 : ℝ) ^ (5 * p.L₁ * p.S₁ * p.B) *
            (2 : ℝ) ^ (5 * p.L₂ * p.S₁ * p.K_N) := Finset.sum_le_sum fun ij _ => hterm ij
    _ = ((p.L₁ * p.L₂ : ℕ) : ℝ) *
          ((2 : ℝ) ^ p.E_Hc * (2 : ℝ) ^ (5 * p.L₁ * p.S₁ * p.B) *
            (2 : ℝ) ^ (5 * p.L₂ * p.S₁ * p.K_N)) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod]
    _ ≤ (2 : ℝ) ^ p.B *
          ((2 : ℝ) ^ p.E_Hc * (2 : ℝ) ^ (5 * p.L₁ * p.S₁ * p.B) *
            (2 : ℝ) ^ (5 * p.L₂ * p.S₁ * p.K_N)) := by
          gcongr; exact_mod_cast p.hL_le_pow
    _ = (2 : ℝ) ^ p.E_MR := by
          rw [p.hE_MR_eq]
          simp only [← pow_add]
          congr 1
          ring

/-- Effective two-logarithm cubic lower bound for large coprime `(a, b)`. -/
theorem two_log_cubic_large_coprime {N a b : ℕ} (hN : 2 ≤ N)
    (hb_gt : 2 ^ (128_000_000 * (Nat.log 2 (N + 1) + 1)) < b)
    (hab : b < a) (ha_le : a ≤ (N + 1) * b) (hcop : Nat.Coprime b a)
    (hpow_ne : (a : ℤ) ^ a ≠ (N : ℤ) ^ b * (b : ℤ) ^ a) :
    Real.exp (-((64_000_000_000 * ((Nat.log 2 (N + 1) + 1 : ℕ) : ℝ)) *
        (Real.log (b : ℝ)) ^ 3)) ≤
      |(a : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) - (b : ℝ) * Real.log (N : ℝ)| := by
  obtain ⟨p⟩ := exists_largeCoprimeParams hN hb_gt hab ha_le
  clear hb_gt
  have hb2 : 2 ≤ b := le_trans (Nat.le_self_pow (by have := p.hB_ge20; omega) 2) p.hb_lo
  have hb_pos_nat : 0 < b := lt_of_lt_of_le (by decide) hb2
  have ha_pos_nat : 0 < a := lt_of_lt_of_le hb_pos_nat hab.le
  let α_r : ℝ := (a : ℝ) / (b : ℝ)
  let ω : Fin p.L₁ × Fin p.L₂ → ℝ := fun ij =>
    (ij.1.1 : ℝ) * Real.log α_r + (ij.2.1 : ℝ) * Real.log (N : ℝ)
  set Λ : ℝ := (a : ℝ) * Real.log α_r - (b : ℝ) * Real.log (N : ℝ)
  have hLambda_half : (1 / 2 : ℝ) ^ p.E_Lambda ≤ |Λ| := by
    by_cases hfreq : Function.Injective ω
    · obtain ⟨c, hc_ne, hc_bd, hvan⟩ := exists_siegel_bivarPoly p
      have hα_gt1 : 1 < α_r := (one_lt_div (by exact_mod_cast hb_pos_nat)).mpr (by exact_mod_cast hab)
      have hβ_gt1 : 1 < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hN)
      have hcount : 3 * p.L₁ * p.L₂ ≤ p.S₁ * p.T := by rw [p.hST_eq]
      obtain ⟨s₀, hs₀, t₀, ht₀, hval_ne⟩ := exists_gm2_deriv_ne_zero
        (w₁ := b) (w₂ := a) hb_pos_nat ha_pos_nat hcop hα_gt1 hβ_gt1
        p.hL₁_pos p.hL₂_pos p.hL₁_lt_a.le hfreq
        (auxBivarPoly_ne_zero hc_ne) (degX_auxBivarPoly_lt p.hL₁_pos c)
        (degY_auxBivarPoly_lt p.hL₂_pos c) hcount
      have hlower := two_log_cubic_eval_lower_bound hN p c hs₀ ht₀ hval_ne
      let F := expSumFun (fun ij => (c ij : ℂ)) (fun ij => (ω ij : ℂ))
      have hF_diff : Differentiable ℂ F := differentiable_expSumFun _ _
      let ε : ℝ := (2 : ℝ) ^ p.E_err * |Λ|
      have hε_nn : 0 ≤ ε := by dsimp only [ε]; positivity
      have hderiv_S : ∀ s < p.S, ∀ t < p.T, ‖iteratedDeriv t F (s : ℂ)‖ ≤ ε := by
        intro s hs t ht
        have h0 : bivarEval ((α_r : ℂ) ^ s) (((N : ℝ) : ℂ) ^ s)
            ((eulerDeriv b a)^[t] (auxBivarPoly c)) = 0 := by
          have h0' := hvan s hs t ht
          have hcast_ab : (α_r : ℂ) = ((a : ℝ) / (b : ℝ) : ℂ) := by
            dsimp only [α_r]; exact Complex.ofReal_div _ _
          rw [hcast_ab, Complex.ofReal_natCast]
          exact h0'
        have hpert := two_log_cubic_perturbation_bound hN hb_pos_nat hab p c hc_bd
          (hs.le.trans p.hS_le_S₁) ht
        dsimp only at hpert
        dsimp only [α_r] at h0
        rw [h0, mul_zero, sub_zero] at hpert
        dsimp only [F, ε, ω, α_r, Λ]
        exact hpert
      have hcircle : ∀ w : ℂ, ‖w‖ = 5 * (p.S₁ : ℝ) → ‖F w‖ ≤ (2 : ℝ) ^ p.E_MR :=
        fun w hw => two_log_cubic_circle_bound hN hb_pos_nat hab p c hc_bd hw
      let B_HS : ℝ := 2 * ε * (p.S : ℝ) * (2 : ℝ) ^ ((p.S + 2) * p.T) *
        (6 * (p.S₁ : ℝ)) ^ (2 * p.T) * (72 * (p.S₁ : ℝ) / (p.S : ℝ)) ^ (p.S * p.T)
      have hsphere_bd : ∀ z ∈ Metric.sphere (s₀ : ℂ) 1,
          ‖F z‖ ≤ (2 : ℝ) ^ p.E_MR * (1 / 2 : ℝ) ^ (p.S * p.T) + B_HS := by
        intro z hz
        have hz_dist : dist z (s₀ : ℂ) = 1 := Metric.mem_sphere.mp hz
        have hz_norm : ‖z‖ ≤ (p.S₁ : ℝ) := by
          calc ‖z‖ = ‖(z - (s₀ : ℂ)) + (s₀ : ℂ)‖ := by ring_nf
            _ ≤ ‖z - (s₀ : ℂ)‖ + ‖(s₀ : ℂ)‖ := norm_add_le _ _
            _ = dist z (s₀ : ℂ) + (s₀ : ℝ) := by rw [← dist_eq_norm, Complex.norm_natCast]
            _ = 1 + (s₀ : ℝ) := by rw [hz_dist]
            _ ≤ (p.S₁ : ℝ) := by exact_mod_cast (by omega : 1 + s₀ ≤ p.S₁)
        have hS_le_S₁R : (p.S : ℝ) ≤ (p.S₁ : ℝ) := by exact_mod_cast p.hS_le_S₁
        exact approx_schwarz_interpolation_bound_mult_sharp hF_diff p.hS_ge2 p.hT_pos
          hS_le_S₁R (by positivity) hε_nn hderiv_S hcircle hz_norm
      have hcauchy : ‖iteratedDeriv t₀ F (s₀ : ℂ)‖ ≤
          (t₀.factorial : ℝ) * ((2 : ℝ) ^ p.E_MR * (1 / 2 : ℝ) ^ (p.S * p.T) + B_HS) := by
        have hc0 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le t₀ zero_lt_one
          hF_diff.differentiableOn.diffContOnCl hsphere_bd
        simpa only [one_pow, div_one] using hc0
      have hfac_bd : (t₀.factorial : ℝ) ≤ (2 : ℝ) ^ (p.T * p.B) := by
        have h1 : t₀.factorial ≤ p.T ^ p.T := (Nat.factorial_le ht₀.le).trans (factorial_le_pow_self p.T)
        have h2 : p.T ^ p.T ≤ (2 ^ p.B) ^ p.T := Nat.pow_le_pow_left p.hT_le_pow p.T
        have h3 : ((t₀.factorial : ℕ) : ℝ) ≤ ((2 ^ (p.T * p.B) : ℕ) : ℝ) := by
          exact_mod_cast h1.trans (h2.trans_eq (by rw [← pow_mul, mul_comm p.B p.T]))
        simpa using h3
      have hterm1_bd : (t₀.factorial : ℝ) * ((2 : ℝ) ^ p.E_MR * (1 / 2 : ℝ) ^ (p.S * p.T)) ≤
          (1 / 2 : ℝ) ^ (p.E_lower + 2) := by
        calc (t₀.factorial : ℝ) * ((2 : ℝ) ^ p.E_MR * (1 / 2 : ℝ) ^ (p.S * p.T))
            ≤ (2 : ℝ) ^ (p.T * p.B) * ((2 : ℝ) ^ p.E_MR * (1 / 2 : ℝ) ^ (p.S * p.T)) := by gcongr
          _ = (2 : ℝ) ^ (p.T * p.B + p.E_MR) * (1 / 2 : ℝ) ^ (p.S * p.T) := by
              rw [← mul_assoc, ← pow_add]
          _ ≤ (1 / 2 : ℝ) ^ (p.E_lower + 2) :=
              two_pow_mul_half_pow_le (by have := p.hmain_exp; omega)
      have hterm2_bd : (t₀.factorial : ℝ) * B_HS ≤ (2 : ℝ) ^ p.E_BH * |Λ| := by
        have hS_pow : (p.S : ℝ) ≤ (2 : ℝ) ^ p.B := by exact_mod_cast p.hS_le_pow
        have h6S₁_pow : (6 * (p.S₁ : ℝ)) ^ (2 * p.T) ≤ (2 : ℝ) ^ (2 * p.T * p.B) := by
          have h1 : 6 * (p.S₁ : ℝ) ≤ (2 : ℝ) ^ p.B := by exact_mod_cast p.h6S₁_le_pow
          calc (6 * (p.S₁ : ℝ)) ^ (2 * p.T) ≤ ((2 : ℝ) ^ p.B) ^ (2 * p.T) :=
                pow_le_pow_left₀ (by positivity) h1 _
            _ = (2 : ℝ) ^ (2 * p.T * p.B) := by rw [← pow_mul]; congr 1; ring
        have hratio_eq : 72 * (p.S₁ : ℝ) / (p.S : ℝ) ≤ (2 : ℝ) ^ 9 := by
          have hS0 : (p.S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := p.hS_ge2; omega)
          rw [p.hS₁_eq]
          push_cast
          have hcalc : 72 * (6 * (p.S : ℝ)) / (p.S : ℝ) = 432 := by field_simp [hS0]; norm_num
          rw [hcalc]
          norm_num
        have hratio_pow : (72 * (p.S₁ : ℝ) / (p.S : ℝ)) ^ (p.S * p.T) ≤ (2 : ℝ) ^ (9 * (p.S * p.T)) := by
          calc (72 * (p.S₁ : ℝ) / (p.S : ℝ)) ^ (p.S * p.T)
              ≤ ((2 : ℝ) ^ 9) ^ (p.S * p.T) := pow_le_pow_left₀ (by positivity) hratio_eq _
            _ = (2 : ℝ) ^ (9 * (p.S * p.T)) := by rw [← pow_mul]
        have hBH_nonneg : 0 ≤ B_HS := by dsimp only [B_HS]; positivity
        calc (t₀.factorial : ℝ) * B_HS
            ≤ (2 : ℝ) ^ (p.T * p.B) *
                (2 * ((2 : ℝ) ^ p.E_err * |Λ|) * (2 : ℝ) ^ p.B * (2 : ℝ) ^ ((p.S + 2) * p.T) *
                  (2 : ℝ) ^ (2 * p.T * p.B) * (2 : ℝ) ^ (9 * (p.S * p.T))) := by
              refine mul_le_mul hfac_bd ?_ hBH_nonneg (by positivity)
              dsimp only [B_HS, ε]
              gcongr
          _ = ((2 : ℝ) ^ (p.T * p.B) * (2 : ℝ) ^ 1 * (2 : ℝ) ^ p.E_err * (2 : ℝ) ^ p.B *
                (2 : ℝ) ^ ((p.S + 2) * p.T) * (2 : ℝ) ^ (2 * p.T * p.B) *
                (2 : ℝ) ^ (9 * (p.S * p.T))) * |Λ| := by ring
          _ = (2 : ℝ) ^ p.E_BH * |Λ| := by
              congr 1
              rw [p.hE_BH_eq]
              simp only [← pow_add]
              congr 1
              ring
      by_contra hlt
      push Not at hlt
      have hF_bd : ‖iteratedDeriv t₀ F (s₀ : ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p.E_lower + 2) + (2 : ℝ) ^ p.E_BH * |Λ| := by
        calc ‖iteratedDeriv t₀ F (s₀ : ℂ)‖
            ≤ (t₀.factorial : ℝ) * ((2 : ℝ) ^ p.E_MR * (1 / 2 : ℝ) ^ (p.S * p.T) + B_HS) := hcauchy
          _ = (t₀.factorial : ℝ) * ((2 : ℝ) ^ p.E_MR * (1 / 2 : ℝ) ^ (p.S * p.T)) +
                (t₀.factorial : ℝ) * B_HS := by ring
          _ ≤ (1 / 2 : ℝ) ^ (p.E_lower + 2) + (2 : ℝ) ^ p.E_BH * |Λ| := add_le_add hterm1_bd hterm2_bd
      have hpert0 := two_log_cubic_perturbation_bound hN hb_pos_nat hab p c hc_bd hs₀.le ht₀
      dsimp only at hpert0
      have hpert0' : ‖iteratedDeriv t₀ F (s₀ : ℂ) -
            ((Real.log (N : ℝ) / (a : ℝ) : ℝ) : ℂ) ^ t₀ *
              bivarEval ((α_r : ℂ) ^ s₀) (((N : ℝ) : ℂ) ^ s₀) ((eulerDeriv b a)^[t₀] (auxBivarPoly c))‖ ≤
          (2 : ℝ) ^ p.E_BH * |Λ| := by
        refine hpert0.trans ?_
        have : (2 : ℝ) ^ p.E_err ≤ (2 : ℝ) ^ p.E_BH := pow_le_pow_right₀ (by norm_num) p.hE_err_le_BH
        gcongr
      have hBH_lam : (2 : ℝ) ^ p.E_BH * |Λ| ≤ (1 / 2 : ℝ) ^ (p.E_lower + 3) := by
        calc (2 : ℝ) ^ p.E_BH * |Λ|
            ≤ (2 : ℝ) ^ p.E_BH * (1 / 2 : ℝ) ^ p.E_Lambda := by gcongr
          _ ≤ (1 / 2 : ℝ) ^ (p.E_lower + 3) := by
              refine two_pow_mul_half_pow_le ?_
              rw [p.hE_Lambda_eq]
              omega
      have htri : (1 / 2 : ℝ) ^ p.E_lower ≤
          (2 : ℝ) ^ p.E_BH * |Λ| + ((1 / 2 : ℝ) ^ (p.E_lower + 2) + (2 : ℝ) ^ p.E_BH * |Λ|) := by
        calc (1 / 2 : ℝ) ^ p.E_lower
            ≤ ‖((Real.log (N : ℝ) / (a : ℝ) : ℝ) : ℂ) ^ t₀ *
                bivarEval ((α_r : ℂ) ^ s₀) (((N : ℝ) : ℂ) ^ s₀)
                  ((eulerDeriv b a)^[t₀] (auxBivarPoly c))‖ := hlower
          _ = ‖(((Real.log (N : ℝ) / (a : ℝ) : ℝ) : ℂ) ^ t₀ *
                  bivarEval ((α_r : ℂ) ^ s₀) (((N : ℝ) : ℂ) ^ s₀)
                    ((eulerDeriv b a)^[t₀] (auxBivarPoly c)) -
                  iteratedDeriv t₀ F (s₀ : ℂ)) + iteratedDeriv t₀ F (s₀ : ℂ)‖ := by ring_nf
          _ ≤ ‖iteratedDeriv t₀ F (s₀ : ℂ) -
                  ((Real.log (N : ℝ) / (a : ℝ) : ℝ) : ℂ) ^ t₀ *
                    bivarEval ((α_r : ℂ) ^ s₀) (((N : ℝ) : ℂ) ^ s₀)
                      ((eulerDeriv b a)^[t₀] (auxBivarPoly c))‖ +
                ‖iteratedDeriv t₀ F (s₀ : ℂ)‖ := by
              rw [norm_sub_rev]
              exact norm_add_le _ _
          _ ≤ (2 : ℝ) ^ p.E_BH * |Λ| + ((1 / 2 : ℝ) ^ (p.E_lower + 2) + (2 : ℝ) ^ p.E_BH * |Λ|) :=
              add_le_add hpert0' hF_bd
      have h18 : (1 / 2 : ℝ) ^ (p.E_lower + 3) = (1 / 2 : ℝ) ^ p.E_lower * (1 / 8 : ℝ) := by
        rw [pow_add]; norm_num
      have h14 : (1 / 2 : ℝ) ^ (p.E_lower + 2) = (1 / 2 : ℝ) ^ p.E_lower * (1 / 4 : ℝ) := by
        rw [pow_add]; norm_num
      have hpos_E : (0 : ℝ) < (1 / 2 : ℝ) ^ p.E_lower := by positivity
      linarith
    · have hL₁_le_pow : p.L₁ ≤ 2 ^ p.B := (Nat.le_mul_of_pos_right p.L₁ p.hL₂_pos).trans p.hL_le_pow
      have hnoninj := two_log_cubic_large_coprime_noninj hN hb2 hab hpow_ne hL₁_le_pow hfreq
      have hpow_le : (1 / 2 : ℝ) ^ p.E_Lambda ≤ (1 / 2 : ℝ) ^ (p.B + 1) := by
        rw [one_div, inv_pow, inv_pow]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) p.hB1_le_Lambda)
      exact hpow_le.trans hnoninj
  have hB_le_log : (p.B : ℝ) ≤ 4 * Real.log (b : ℝ) := by
    have hlog2_half : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hpow_R : ((2 ^ (p.B - 1) : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast p.hb_lo
    have hlog_pow : ((p.B - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (b : ℝ) := by
      calc ((p.B - 1 : ℕ) : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (p.B - 1)) := (Real.log_pow 2 (p.B - 1)).symm
        _ = Real.log ((2 ^ (p.B - 1) : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ Real.log (b : ℝ) := Real.log_le_log (by positivity) hpow_R
    have hBm1_le : ((p.B - 1 : ℕ) : ℝ) ≤ 2 * Real.log (b : ℝ) := by
      have h1 : ((p.B - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ≤ ((p.B - 1 : ℕ) : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlog2_half (Nat.cast_nonneg _)
      linarith
    have hB_le_2 : (p.B : ℝ) ≤ 2 * ((p.B - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show p.B ≤ 2 * (p.B - 1) by have := p.hB_ge20; omega)
    linarith
  have hlog2_lt1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlogb_nn : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b))
  have hexp_eq : (1 / 2 : ℝ) ^ p.E_Lambda = Real.exp (-((p.E_Lambda : ℝ) * Real.log 2)) := by
    have hhalf : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
    rw [hhalf, ← Real.exp_nat_mul]
    congr 1; ring
  have hexp_arg : (p.E_Lambda : ℝ) * Real.log 2 ≤
      (64_000_000_000 * ((Nat.log 2 (N + 1) + 1 : ℕ) : ℝ)) * (Real.log (b : ℝ)) ^ 3 := by
    have hLam_R : (p.E_Lambda : ℝ) ≤ 1_000_000_000 * (p.K_N : ℝ) * (p.B : ℝ) ^ 3 := by
      exact_mod_cast p.hLambda_exp
    calc (p.E_Lambda : ℝ) * Real.log 2 ≤ (p.E_Lambda : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hlog2_lt1 (Nat.cast_nonneg _)
      _ = (p.E_Lambda : ℝ) := mul_one _
      _ ≤ 1_000_000_000 * (p.K_N : ℝ) * (p.B : ℝ) ^ 3 := hLam_R
      _ ≤ 1_000_000_000 * (p.K_N : ℝ) * (4 * Real.log (b : ℝ)) ^ 3 := by
          gcongr
      _ = (64_000_000_000 * ((Nat.log 2 (N + 1) + 1 : ℕ) : ℝ)) * (Real.log (b : ℝ)) ^ 3 := by
          rw [p.hK_eq]
          ring
  have hexp_bd : Real.exp (-((64_000_000_000 * ((Nat.log 2 (N + 1) + 1 : ℕ) : ℝ)) *
      (Real.log (b : ℝ)) ^ 3)) ≤ (1 / 2 : ℝ) ^ p.E_Lambda := by
    rw [hexp_eq, Real.exp_le_exp]
    linarith
  exact hexp_bd.trans hLambda_half

private def largeB0 (N : ℕ) : ℕ :=
  2 ^ (128_000_000 * (Nat.log 2 (N + 1) + 1))

private theorem two_le_largeB0 (N : ℕ) : 2 ≤ largeB0 N := by
  have hK1 : 1 ≤ Nat.log 2 (N + 1) + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hexp : 1 ≤ 128_000_000 * (Nat.log 2 (N + 1) + 1) := by omega
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ (128_000_000 * (Nat.log 2 (N + 1) + 1)) := Nat.pow_le_pow_right (by decide) hexp

/-- **UNCONDITIONAL Effective Two-Logarithm Cubic Lower Bound (`∀ N ≥ 2`):**
`HasTwoLogCubicBound N C` holds unconditionally with an explicit positive constant `C > 0`
for all integers `N ≥ 2`. -/
theorem exists_hasTwoLogCubicBound (N : ℕ) (hN : 2 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ HasTwoLogCubicBound N C := by
  let K_N : ℕ := Nat.log 2 (N + 1) + 1
  let B_0 : ℕ := largeB0 N
  let C_large : ℝ := 64_000_000_000 * (K_N : ℝ)
  let M_small : ℕ := ((N + 1) * B_0 + 2) ^ ((N + 2) * B_0)
  let C_small : ℝ := 8 * Real.log (M_small : ℝ)
  let C : ℝ := max C_large C_small
  have hB0_ge2 : 2 ≤ B_0 := two_le_largeB0 N
  have hClarge_pos : 0 < C_large := by
    have hK1 : (1 : ℝ) ≤ (K_N : ℝ) := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le _) : 1 ≤ K_N)
    dsimp only [C_large]; linarith
  have hC_pos : 0 < C := lt_of_lt_of_le hClarge_pos (le_max_left _ _)
  refine ⟨C, hC_pos, fun a b hb2 hab ha_le hpow_ne => ?_⟩
  let g := Nat.gcd a b
  let a' := a / g
  let b' := b / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a (by omega)
  have ha_eq : g * a' = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hb_eq : g * b' = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hb'_pos : 1 ≤ b' :=
    Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right a b)) hg_pos
  have hb'_lt : b' < a' := Nat.lt_of_mul_lt_mul_left (by rw [ha_eq, hb_eq]; exact hab)
  have ha'_le : a' ≤ (N + 1) * b' := by
    refine Nat.le_of_mul_le_mul_left ?_ hg_pos
    calc g * a' = a := ha_eq
      _ ≤ (N + 1) * b := ha_le
      _ = (N + 1) * (g * b') := by rw [hb_eq]
      _ = g * ((N + 1) * b') := by ring
  have hcop : Nat.Coprime b' a' := (Nat.coprime_div_gcd_div_gcd hg_pos).symm
  have hpow'_ne : (a' : ℤ) ^ a' ≠ (N : ℤ) ^ b' * (b' : ℤ) ^ a' := by
    intro heq
    apply hpow_ne
    have hpow_g := congrArg (fun x : ℤ => x ^ g) heq
    have hlhs : ((a' : ℤ) ^ a') ^ g = (a' : ℤ) ^ a := by
      rw [← pow_mul, mul_comm a' g, ha_eq]
    have hrhs : ((N : ℤ) ^ b' * (b' : ℤ) ^ a') ^ g = (N : ℤ) ^ b * (b' : ℤ) ^ a := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm b' g, hb_eq, mul_comm a' g, ha_eq]
    rw [hlhs, hrhs] at hpow_g
    have hmul_g := congrArg (fun x : ℤ => (g : ℤ) ^ a * x) hpow_g
    calc (a : ℤ) ^ a = ((g * a' : ℕ) : ℤ) ^ a := by rw [ha_eq]
      _ = (g : ℤ) ^ a * (a' : ℤ) ^ a := by push_cast; rw [mul_pow]
      _ = (g : ℤ) ^ a * ((N : ℤ) ^ b * (b' : ℤ) ^ a) := hmul_g
      _ = (N : ℤ) ^ b * ((g : ℤ) ^ a * (b' : ℤ) ^ a) := by ring
      _ = (N : ℤ) ^ b * ((g * b' : ℕ) : ℤ) ^ a := by push_cast; rw [mul_pow]
      _ = (N : ℤ) ^ b * (b : ℤ) ^ a := by rw [hb_eq]
  let Λ : ℝ := (a : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) - (b : ℝ) * Real.log (N : ℝ)
  let Λ' : ℝ := (a' : ℝ) * Real.log ((a' : ℝ) / (b' : ℝ)) - (b' : ℝ) * Real.log (N : ℝ)
  have hg_ne0 : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  have hratio : (a : ℝ) / (b : ℝ) = (a' : ℝ) / (b' : ℝ) := by
    rw [← ha_eq, ← hb_eq]
    push_cast
    field_simp [hg_ne0]
  have hΛ_eq : Λ = (g : ℝ) * Λ' := by
    dsimp only [Λ, Λ']
    rw [hratio, ← ha_eq, ← hb_eq]
    push_cast
    ring
  have hΛ'_le_Λ : |Λ'| ≤ |Λ| := by
    have hgR_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
    have hgR_ge1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
    rw [hΛ_eq, abs_mul, abs_of_pos hgR_pos]
    exact le_mul_of_one_le_left (abs_nonneg _) hgR_ge1
  have hlogb_ge : (1 / 2 : ℝ) ≤ Real.log (b : ℝ) := by
    have hb2R : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb2
    calc (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      _ ≤ Real.log (b : ℝ) := Real.log_le_log (by norm_num) hb2R
  by_cases hb'_small : b' ≤ B_0
  · have ha'_B0 : a' ≤ (N + 1) * B_0 := ha'_le.trans (Nat.mul_le_mul_left (N + 1) hb'_small)
    let U : ℕ := a' ^ a'
    let V : ℕ := N ^ b' * b' ^ a'
    have hU_pos : 0 < U := Nat.pow_pos (by omega)
    have hV_pos : 0 < V := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos hb'_pos)
    have hUV_ne : U ≠ V := fun h => hpow'_ne (by exact_mod_cast h)
    have hM_ge2 : 2 ≤ M_small := by
      have h1 : 2 ≤ (N + 1) * B_0 + 2 := Nat.le_add_left 2 _
      have h2 : 0 < (N + 2) * B_0 := Nat.mul_pos (by omega) (by omega)
      exact h1.trans (Nat.le_self_pow h2.ne' _)
    have hU_le : U ≤ M_small := by
      have hbase : a' ≤ (N + 1) * B_0 + 2 := ha'_B0.trans (Nat.le_add_right _ 2)
      have hexp : a' ≤ (N + 2) * B_0 := ha'_B0.trans (Nat.mul_le_mul_right B_0 (by omega))
      calc a' ^ a' ≤ ((N + 1) * B_0 + 2) ^ a' := Nat.pow_le_pow_left hbase _
        _ ≤ ((N + 1) * B_0 + 2) ^ ((N + 2) * B_0) := Nat.pow_le_pow_right (by omega) hexp
    have hV_le : V ≤ M_small := by
      have hN_base : N ≤ (N + 1) * B_0 + 2 := by
        have h1 : N ≤ (N + 1) * B_0 := le_trans (Nat.le_succ N) (Nat.le_mul_of_pos_right (N + 1) (by omega))
        exact h1.trans (Nat.le_add_right _ 2)
      have hb_base : b' ≤ (N + 1) * B_0 + 2 := hb'_small.trans (le_trans (Nat.le_mul_of_pos_left B_0 (by omega)) (Nat.le_add_right _ 2))
      have hexp : b' + a' ≤ (N + 2) * B_0 := by
        calc b' + a' ≤ B_0 + (N + 1) * B_0 := Nat.add_le_add hb'_small ha'_B0
          _ = (N + 2) * B_0 := by ring
      calc N ^ b' * b' ^ a'
          ≤ ((N + 1) * B_0 + 2) ^ b' * ((N + 1) * B_0 + 2) ^ a' := by gcongr
        _ = ((N + 1) * B_0 + 2) ^ (b' + a') := (pow_add _ _ _).symm
        _ ≤ ((N + 1) * B_0 + 2) ^ ((N + 2) * B_0) := Nat.pow_le_pow_right (by omega) hexp
    have hΛ'_log := height2_two_log_form_eq_log_ratio hN hb'_pos hb'_lt
    have hinv := inv_max_le_abs_log_div_of_ne hU_pos hV_pos hUV_ne
    have hratio_UV : ((U : ℝ) / (V : ℝ)) = ((a' : ℝ) ^ a') / ((N : ℝ) ^ b' * (b' : ℝ) ^ a') := by
      dsimp only [U, V]; push_cast; rfl
    have hM_pos_nat : 0 < M_small := lt_of_lt_of_le (by decide) hM_ge2
    have hM_pos : (0 : ℝ) < (M_small : ℝ) := by exact_mod_cast hM_pos_nat
    have hΛ'_ge : 1 / (M_small : ℝ) ≤ |Λ'| := by
      have hmax_le : max (U : ℝ) (V : ℝ) ≤ (M_small : ℝ) :=
        max_le (by exact_mod_cast hU_le) (by exact_mod_cast hV_le)
      have hmax_pos : 0 < max (U : ℝ) (V : ℝ) := lt_of_lt_of_le (by exact_mod_cast hU_pos) (le_max_left _ _)
      calc 1 / (M_small : ℝ) ≤ 1 / max (U : ℝ) (V : ℝ) := one_div_le_one_div_of_le hmax_pos hmax_le
        _ ≤ |Real.log ((U : ℝ) / (V : ℝ))| := hinv
        _ = |Λ'| := by rw [hratio_UV, ← hΛ'_log]
    have hlogM_nn : 0 ≤ Real.log (M_small : ℝ) :=
      Real.log_nonneg (by exact_mod_cast le_trans (by decide : 1 ≤ 2) hM_ge2)
    have hcub : (1 / 8 : ℝ) ≤ (Real.log (b : ℝ)) ^ 3 := by
      have h := pow_le_pow_left₀ (by norm_num) hlogb_ge 3
      norm_num at h
      exact h
    have hexp_le : Real.exp (-C * (Real.log (b : ℝ)) ^ 3) ≤ 1 / (M_small : ℝ) := by
      have h1M : 1 / (M_small : ℝ) = Real.exp (-Real.log (M_small : ℝ)) := by
        rw [Real.exp_neg, Real.exp_log hM_pos, one_div]
      rw [h1M, Real.exp_le_exp]
      have hC_ge : C_small ≤ C := le_max_right _ _
      have h1 : Real.log (M_small : ℝ) ≤ C_small * (Real.log (b : ℝ)) ^ 3 := by
        calc Real.log (M_small : ℝ) = C_small * (1 / 8 : ℝ) := by dsimp only [C_small]; ring
          _ ≤ C_small * (Real.log (b : ℝ)) ^ 3 :=
              mul_le_mul_of_nonneg_left hcub (by dsimp only [C_small]; linarith)
      have h2 : C_small * (Real.log (b : ℝ)) ^ 3 ≤ C * (Real.log (b : ℝ)) ^ 3 :=
        mul_le_mul_of_nonneg_right hC_ge (pow_nonneg (by linarith) 3)
      linarith
    exact hexp_le.trans (hΛ'_ge.trans hΛ'_le_Λ)
  · have hb'_gt : largeB0 N < b' := not_le.mp hb'_small
    have hlarge := two_log_cubic_large_coprime hN hb'_gt hb'_lt ha'_le hcop hpow'_ne
    have hb'_ge2 : 2 ≤ b' := lt_of_le_of_lt hB0_ge2 hb'_gt |>.le
    have hb'_le_b : b' ≤ b := by
      calc b' = 1 * b' := (one_mul _).symm
        _ ≤ g * b' := Nat.mul_le_mul_right b' hg_pos
        _ = b := hb_eq
    have hlog_le : Real.log (b' : ℝ) ≤ Real.log (b : ℝ) :=
      Real.log_le_log (by exact_mod_cast hb'_pos) (by exact_mod_cast hb'_le_b)
    have hlog'_nn : 0 ≤ Real.log (b' : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b'))
    have hcub_le : (Real.log (b' : ℝ)) ^ 3 ≤ (Real.log (b : ℝ)) ^ 3 :=
      pow_le_pow_left₀ hlog'_nn hlog_le 3
    have hC_ge : C_large ≤ C := le_max_left _ _
    have hexp_le : Real.exp (-C * (Real.log (b : ℝ)) ^ 3) ≤
        Real.exp (-(C_large * (Real.log (b' : ℝ)) ^ 3)) := by
      rw [Real.exp_le_exp]
      have h1 : C_large * (Real.log (b' : ℝ)) ^ 3 ≤ C_large * (Real.log (b : ℝ)) ^ 3 :=
        mul_le_mul_of_nonneg_left hcub_le hClarge_pos.le
      have h2 : C_large * (Real.log (b : ℝ)) ^ 3 ≤ C * (Real.log (b : ℝ)) ^ 3 :=
        mul_le_mul_of_nonneg_right hC_ge (pow_nonneg (by linarith) 3)
      linarith
    exact hexp_le.trans (hlarge.trans hΛ'_le_Λ)

/-! ## Section 4: Unconditional Super-Liouville Exclusion & O3 Controls -/

/-- **UNCONDITIONAL Effective Super-Liouville Exclusion for Every Transcendental `superRoot2 N`:**
For any integer `N ≥ 2` not of the form `k^k` (`k ≥ 2`), there exists `C > 0` such that for all
integers `a, b` with `2 ≤ b`, `Real.exp (-C * (Real.log (b : ℝ)) ^ 3) ≤ |superRoot2 N - a / b|`. -/
theorem unconditional_superRoot2_super_liouville_exclusion {N : ℕ} (hN : 2 ≤ N)
    (hno : ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ k = N) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℕ, 2 ≤ b →
      Real.exp (-C * (Real.log (b : ℝ)) ^ 3) ≤ |superRoot2 N - (a : ℝ) / (b : ℝ)| := by
  obtain ⟨C₀, hC₀_pos, hLMN⟩ := exists_hasTwoLogCubicBound N hN
  have hexcl := super_liouville_exclusion_of_two_log_bound hN hno hLMN
  have hx_gt : (3 / 2 : ℝ) < superRoot2 N := three_halves_lt_superRoot2 hN
  set c₂ : ℝ := Real.log (superRoot2 N + 1) + 1
  have hlog_x1_nn : 0 ≤ Real.log (superRoot2 N + 1) := Real.log_nonneg (by linarith)
  have hc2_ge1 : 1 ≤ c₂ := by dsimp only [c₂]; linarith
  have hc2_pos : 0 < c₂ := by linarith
  have hlog_c2_nn : 0 ≤ Real.log c₂ := Real.log_nonneg hc2_ge1
  let C : ℝ := C₀ + 4 + 8 * Real.log c₂
  have hC_pos : 0 < C := by dsimp only [C]; linarith
  refine ⟨C, hC_pos, fun a b hb => ?_⟩
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hb_ge2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  set L : ℝ := Real.log (b : ℝ)
  have hL_ge : (1 / 2 : ℝ) ≤ L := by
    dsimp only [L]
    calc (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      _ ≤ Real.log (b : ℝ) := Real.log_le_log (by norm_num) hb_ge2
  have hL_pos : 0 < L := by linarith
  have hL_le_4L3 : L ≤ 4 * L ^ 3 := by
    have h1 : (1 / 4 : ℝ) ≤ L ^ 2 := by
      have h := pow_le_pow_left₀ (by norm_num) hL_ge 2
      norm_num at h
      exact h
    nlinarith
  have hc2_le : Real.log c₂ ≤ 8 * Real.log c₂ * L ^ 3 := by
    have h18 : (1 / 8 : ℝ) ≤ L ^ 3 := by
      have h := pow_le_pow_left₀ (by norm_num) hL_ge 3
      norm_num at h
      exact h
    nlinarith
  have hdiv_eq : Real.exp (-C₀ * L ^ 3) / ((b : ℝ) * c₂) =
      Real.exp (-C₀ * L ^ 3 - L - Real.log c₂) := by
    have hbc_eq : (b : ℝ) * c₂ = Real.exp L * Real.exp (Real.log c₂) := by
      dsimp only [L]
      rw [Real.exp_log hb_pos, Real.exp_log hc2_pos]
    rw [hbc_eq, ← Real.exp_add, ← Real.exp_sub]
    congr 1; ring
  have hexp_le : Real.exp (-C * L ^ 3) ≤ Real.exp (-C₀ * L ^ 3) / ((b : ℝ) * c₂) := by
    rw [hdiv_eq, Real.exp_le_exp]
    dsimp only [C]
    nlinarith
  exact hexp_le.trans (hexcl a b hb)

/-- **UNCONDITIONAL Effective Super-Liouville Exclusion for `s_2` (`x^x = 2`):**
There exists `C > 0` such that for all `a, b : ℕ` with `2 ≤ b`,
`Real.exp (-C * (Real.log (b : ℝ)) ^ 3) ≤ |superRoot2 2 - a / b|`. -/
theorem unconditional_s2_super_liouville_exclusion :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℕ, 2 ≤ b →
      Real.exp (-C * (Real.log (b : ℝ)) ^ 3) ≤ |superRoot2 2 - (a : ℝ) / (b : ℝ)| :=
  unconditional_superRoot2_super_liouville_exclusion (N := 2) (by decide)
    (fun ⟨k, hk2, hkk⟩ => by
      have hk4 : 4 ≤ k ^ k :=
        calc 4 = 2 ^ 2 := by decide
          _ ≤ k ^ 2 := Nat.pow_le_pow_left hk2 2
          _ ≤ k ^ k := Nat.pow_le_pow_right (by omega) hk2
      omega)

/-- **`s_2` (`x^x = 2`) is NOT a Super-Liouville Number (for every exponent `α > 3`):**
For every `α > 3`, there exists `B₀ ≥ 2` such that for all integers `a, b` with `B₀ ≤ b`,
`Real.exp (-(Real.log (b : ℝ)) ^ α) < |superRoot2 2 - a / b|`. -/
theorem unconditional_s2_not_super_liouville {α : ℝ} (hα : 3 < α) :
    ∃ B₀ : ℕ, 2 ≤ B₀ ∧ ∀ a b : ℕ, B₀ ≤ b →
      Real.exp (-(Real.log (b : ℝ)) ^ α) < |superRoot2 2 - (a : ℝ) / (b : ℝ)| := by
  obtain ⟨C, hC_pos, hbd⟩ := unconditional_s2_super_liouville_exclusion
  let δ : ℝ := α - 3
  have hδ_pos : 0 < δ := sub_pos.mpr hα
  let L₀ : ℝ := max 2 ((C + 1) ^ (1 / δ))
  have hL₀_ge2 : 2 ≤ L₀ := le_max_left _ _
  let B₀ : ℕ := max 2 (Nat.ceil (Real.exp L₀))
  refine ⟨B₀, le_max_left _ _, fun a b hb => ?_⟩
  have hb_ge2 : 2 ≤ b := (le_max_left _ _).trans hb
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hceil_le : (Nat.ceil (Real.exp L₀) : ℝ) ≤ (b : ℝ) := by
    exact_mod_cast (le_max_right 2 _).trans hb
  have hexp_le_b : Real.exp L₀ ≤ (b : ℝ) := (Nat.le_ceil _).trans hceil_le
  have hL₀_le_logb : L₀ ≤ Real.log (b : ℝ) := by
    rw [← Real.log_exp L₀]
    exact Real.log_le_log (Real.exp_pos L₀) hexp_le_b
  set L : ℝ := Real.log (b : ℝ)
  have hL_pos : 0 < L := lt_of_lt_of_le (by linarith) hL₀_le_logb
  have hC1_nn : 0 ≤ C + 1 := by linarith
  have hpow_C1 : ((C + 1) ^ (1 / δ)) ^ δ = C + 1 := by
    rw [← Real.rpow_mul hC1_nn, one_div_mul_cancel hδ_pos.ne', Real.rpow_one]
  have hpow_le : (C + 1) ≤ L ^ δ := by
    calc C + 1 = ((C + 1) ^ (1 / δ)) ^ δ := hpow_C1.symm
      _ ≤ L₀ ^ δ := Real.rpow_le_rpow (Real.rpow_nonneg hC1_nn _) (le_max_right _ _) hδ_pos.le
      _ ≤ L ^ δ := Real.rpow_le_rpow (by linarith) hL₀_le_logb hδ_pos.le
  have hC_lt_Lδ : C < L ^ δ := by linarith
  have hL3_pos : 0 < L ^ 3 := pow_pos hL_pos 3
  have harg_lt : C * L ^ 3 < L ^ α := by
    calc C * L ^ 3 < L ^ δ * L ^ 3 := mul_lt_mul_of_pos_right hC_lt_Lδ hL3_pos
      _ = L ^ δ * L ^ ((3 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
      _ = L ^ (δ + (3 : ℕ)) := (Real.rpow_add hL_pos _ _).symm
      _ = L ^ α := by congr 1; push_cast; dsimp only [δ]; ring
  have hexp_lt : Real.exp (-(L ^ α)) < Real.exp (-C * L ^ 3) := by
    rw [Real.exp_lt_exp]
    linarith
  exact hexp_lt.trans_le (hbd a b hb_ge2)

/-- **O3 Control 1 (`N = 4` rational exception):**
`superRoot2 4 = 2`, showing the hypothesis `¬ ∃ k ≥ 2, k^k = N` cannot be dropped. -/
theorem o3_superRoot2_four_eq_two : superRoot2 4 = 2 :=
  PiTower.Round8Height2SuperRootTranscendence.o3_superRoot2_four_eq_two.1

/-- **O3 Control 2 (Complex exponential sum counterexample to Section 1's Rolle bound):**
Unlike real exponential sums (`≤ M - 1` real zeros), `exp(I * x) - exp(-I * x)` (`M = 2`)
vanishes at arbitrarily many distinct real points `k * π` (`k ∈ Finset.range m`). -/
theorem o3_rolle_complex_counterexample (m : ℕ) :
    ∃ Z : Finset ℝ, Z.card = m ∧
      ∀ x ∈ Z, Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (-(Complex.I * (x : ℂ))) = 0 := by
  let f : ℕ → ℝ := fun k => (k : ℝ) * Real.pi
  have hf_inj : Function.Injective f := by
    intro i j hij
    dsimp only [f] at hij
    exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero hij
  refine ⟨(Finset.range m).image f, ?_, fun x hx => ?_⟩
  · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range]
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    dsimp only [f]
    have hmul : Complex.I * (((k : ℝ) * Real.pi : ℝ) : ℂ) = (k : ℕ) * (Real.pi * Complex.I) := by
      push_cast; ring
    have hneg : -(Complex.I * (((k : ℝ) * Real.pi : ℝ) : ℂ)) =
        (k : ℕ) * (-(Real.pi * Complex.I)) := by
      push_cast; ring
    have hexp_pos : Complex.exp (Complex.I * (((k : ℝ) * Real.pi : ℝ) : ℂ)) = (-1 : ℂ) ^ k := by
      rw [hmul, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    have hexp_neg : Complex.exp (-(Complex.I * (((k : ℝ) * Real.pi : ℝ) : ℂ))) = (-1 : ℂ) ^ k := by
      rw [hneg, Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    rw [hexp_pos, hexp_neg, sub_self]

/-- **O3 Control 3 (Exact-power vanishing of the two-log linear form):**
At `(N, a, b) = (4, 4, 2)`, `4^4 = 4^2 * 2^4` and `4 * log(4/2) - 2 * log 4 = 0`, showing
`(a : ℤ)^a ≠ (N : ℤ)^b * (b : ℤ)^a` is necessary for `HasTwoLogCubicBound`. -/
theorem o3_two_log_vanishes_when_power_eq :
    (4 : ℤ) ^ 4 = (4 : ℤ) ^ 2 * (2 : ℤ) ^ 4 ∧
      (4 : ℝ) * Real.log ((4 : ℝ) / (2 : ℝ)) - (2 : ℝ) * Real.log (4 : ℝ) = 0 := by
  refine ⟨by decide, ?_⟩
  have hdiv : (4 : ℝ) / (2 : ℝ) = 2 := by norm_num
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [hdiv, h4, Real.log_pow]
  push_cast
  ring

end PiTower.Round8EffectiveTwoLogAndS2SuperLiouville
