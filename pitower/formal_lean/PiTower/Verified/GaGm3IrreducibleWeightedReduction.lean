import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Data.Nat.Choose.Basic
import PiTower.Verified.ZeroEstimateGaGm3TwoVar
import PiTower.Verified.GaGm3TorusAndSubgroupZeroEstimate

/-!
# Five Exponentials, Stage 2B-A: UFD Weighted Irreducible Reduction and Complete `deg₀ = 0`
Torus-Stripping Closure on `𝔾_a × 𝔾_m³`
(`PiTower.Verified.GaGm3IrreducibleWeightedReduction`)

## Scope (read first)

**Neither `GaGm3ZeroEstimateOnScaleStatement` nor `FrozenRound5.T_R5_five_exponentials` is proved
unconditionally here.** This module reduces `GaGm3ZeroEstimateAt`, `GaGm3ZeroEstimateOnScale`,
`GaGm3ZeroEstimateOnScaleStatement`, and therefore Waldschmidt's Five Exponentials Theorem
(`FrozenRound5.T_R5_five_exponentials`) and its pure-`π` three-value consequence to a single
weighted multiplicity estimate for **irreducible polynomials `Q ∈ ℂ[X₀, X₁, X₂, X₃]` with
`1 ≤ Q.degreeOf 0`** (which are automatically relatively prime to `D_W Q`).

All `Q.degreeOf 0 = 0` factors — including univariate `ℂ[X₃]` torsion factors such as `X₃ - 1`
at `e^{i π} = -1` and arbitrary `X₀`-free polynomials in `ℂ[X₁, X₂, X₃]` — are eliminated
unconditionally via UFD factorization, Vandermonde `X₃`-decoupling, and 2D Tijdeman zero counts.

## Architecture

1. **Section 1 (`S1_JetOrderLeibniz`):** Truncated `D_W`-jet order `jetOrder γ x T P ≤ T`, exact
   binomial Leibniz iterate identity
   `(⇑(dW γ))^[t] (A * B) = ∑_{j ≤ t} C(t, j) • (((⇑(dW γ))^[j] A) * ((⇑(dW γ))^[t - j] B))`,
   exact product law `jetOrder γ x T (A * B) = min T (jetOrder γ x T A + jetOrder γ x T B)`,
   unit/associate invariance, and list/multiset subadditivity.
2. **Section 2 (`S2_WeightedIrreducibleReduction`):** Grid multiplicity sum `gridJetSum`,
   integer degree weight `polyDegWeight D₀ D₁ Q = (D₁ + 1) deg₀ Q + (D₀ + 1) (deg₁ Q + deg₂ Q + deg₃ Q)`,
   `UniqueFactorizationMonoid (MvPolynomial (Fin 4) ℂ)` factorization degree additivity, and the
   weighted UFD pigeonhole reduction to irreducible factors (`exists_irreducible_factor_weighted_jet_gt`,
   `eq_zero_of_irreducible_weighted`, `gaGm3ZeroEstimateAt_of_irreducible_weighted`).
3. **Section 3 (`S3_TorusIrreducibleWeightedClosure`):**
   - **3a (`ℂ[X₃]` irreducibles):** Over `ℂ`, every irreducible `Q ∈ ℂ[X₃]` is linear
     `C c * (X 3 - C α)` (`c ≠ 0`), satisfies `Q.degreeOf 3 = 1` and `jetOrder γ x T Q ≤ 1` at
     every point with `x 3 ≠ 0` (`γ ≠ 0`), hence `gridJetSum ≤ S²`, unconditionally beating
     torsion polynomials `X₃ⁿ - 1` as soon as `4 (D₁ + 1) < T`.
   - **3b (General `X₀`-free `gridJetSum` bound):** For ANY nonzero `Q` with `Q.degreeOf 0 = 0`,
     picking `coeffX3 j₀ Q ≠ 0` splits `range S × range S` into bad points (bounded by 2D Tijdeman)
     and good points (bounded by `Q.degreeOf 3` via `eval_coeffX3_eq_zero_of_iterate_dW`), yielding
     `gridJetSum ≤ T · ((5/2)(D₁+1)² + 9 S (1+‖τ‖) D₁ (‖a‖+‖b‖)) + D₃ S²` and
     `2 · gridJetSum < T S²` under `C (D₁ + 1) ≤ S`, `4 (D₁ + 1) ≤ T` (in particular on the
     engine scale `(N¹⁸, N⁷, N¹⁸, N¹¹)` for all large `N`, where `O(N³⁶) ≪ (1/2) N⁴⁰`).
   - **3c (Torus stripping `P = u · P_torus · P_posX0`):** Splitting UFD factors of `P` into
     `deg₀ = 0` (`P_torus`) and `1 ≤ deg₀` (`P_posX0`) strips `P_torus` FIRST (`gridJetSum P_posX0 >
     (1/2) T S²`) and applies weighted pigeonhole exclusively to `P_posX0`, isolating a single
     irreducible `Q ∣ P` with `1 ≤ Q.degreeOf 0 ≤ D₀`, `Q.degreeOf 1, 2, 3 ≤ D₁`,
     `IsRelPrime Q (dW γ Q)`, and `polyDegWeight D₀ D₁ Q · T S² < 8 (D₀ + 1)(D₁ + 1) · gridJetSum Q`.
     Explicit predicate-free twins are provided alongside the `GaGm3ZeroEstimate*` and
     `FrozenRound5.T_R5_five_exponentials` reductions (respecting Gate 5 Rule C4).
4. **Section 4 (O3 Witnesses):** Sharpness of Leibniz subadditivity and truncation
   (`o3_leibniz_subadditivity_sharp`, `o3_leibniz_truncation_active`), torsion-factor jet-order
   bound on the `π`-data (`o3_torsion_factor_jetOrder_le_one`), and necessity of `γ ≠ 0` and
   `LinearIndependent ℚ ![a, b]` for the torus `gridJetSum` closure
   (`o3_gamma_ne_zero_necessary_for_X3_jetOrder`, `o3_ab_independence_necessary_for_torus_gridJetSum`).

## O5 Claims Ledger

* `first formalization` (unconditional, within this repository and pinned Mathlib): truncated
  `D_W` jet-order calculus and exact min-additivity, UFD weighted irreducible reduction on
  `𝔾_a × 𝔾_m³`, complete `deg₀ = 0` torus-stripping closure and reduction to single irreducible
  `1 ≤ deg₀ Q` polynomials with `IsRelPrime Q (dW γ Q)`.
* `restatement (conditional)`: `five_exponentials_of_posX0_irreducible_weighted` and
  `pi_three_value_of_posX0_irreducible_weighted_at` (explicitly conditional on the single
  irreducible `1 ≤ deg₀ Q` weighted multiplicity estimate).
* `routine`: helper degree/multiset lemmas, scale parameter inequalities, and O3 witnesses.
* Evidence class: Lean kernel. External / Human Gate: no.
-/

namespace PiTower.GaGm3IrreducibleWeightedReduction

open Complex Finset
open PiTower.ZeroEstimateGaGm3TwoVar PiTower.GaGm3TorusAndSubgroupZeroEstimate
open PiTower.TijdemanZeroEstimate

/-! ## Section 1: Truncated `D_W` jet order and exact Leibniz subadditivity (`S1_JetOrderLeibniz`) -/

section S1_JetOrderLeibniz

open MvPolynomial

/-- Truncated vanishing order of `P` along `D_W = ∂/∂X₀ - γ X₃ ∂/∂X₃` at the point `x`,
capped at `T`: the unique `m ≤ T` such that `(D_W^t P)(x) = 0` for all `t < m` and
`(D_W^m P)(x) ≠ 0` whenever `m < T`. -/
noncomputable def jetOrder (γ : ℂ) (x : Fin 4 → ℂ) (T : ℕ) (P : MvPolynomial (Fin 4) ℂ) : ℕ :=
  @dite _ (∃ t < T, eval x ((⇑(dW γ))^[t] P) ≠ 0) (Classical.propDecidable _)
    (fun h => @Nat.find _ (fun _ => Classical.propDecidable _) h)
    (fun _ => T)

theorem jetOrder_le (γ : ℂ) (x : Fin 4 → ℂ) (T : ℕ) (P : MvPolynomial (Fin 4) ℂ) :
    jetOrder γ x T P ≤ T := by
  unfold jetOrder
  split_ifs with h
  · exact (@Nat.find_spec _ (fun _ => Classical.propDecidable _) h).1.le
  · exact le_rfl

theorem eval_iterate_dW_eq_zero_of_lt_jetOrder {γ : ℂ} {x : Fin 4 → ℂ} {T : ℕ}
    {P : MvPolynomial (Fin 4) ℂ} {t : ℕ} (ht : t < jetOrder γ x T P) :
    eval x ((⇑(dW γ))^[t] P) = 0 := by
  unfold jetOrder at ht
  split_ifs at ht with h
  · have hmin := @Nat.find_min _ (fun _ => Classical.propDecidable _) h t ht
    have htT : t < T := lt_trans ht (@Nat.find_spec _ (fun _ => Classical.propDecidable _) h).1
    by_contra hne
    exact hmin ⟨htT, hne⟩
  · push Not at h
    exact h t ht

theorem eval_iterate_dW_jetOrder_ne_zero {γ : ℂ} {x : Fin 4 → ℂ} {T : ℕ}
    {P : MvPolynomial (Fin 4) ℂ} (h : jetOrder γ x T P < T) :
    eval x ((⇑(dW γ))^[jetOrder γ x T P] P) ≠ 0 := by
  unfold jetOrder at h ⊢
  split_ifs at h ⊢ with hex
  · exact (@Nat.find_spec _ (fun _ => Classical.propDecidable _) hex).2
  · exact absurd h (lt_irrefl T)

theorem jetOrder_le_of_eval_ne_zero {γ : ℂ} {x : Fin 4 → ℂ} {T : ℕ}
    {P : MvPolynomial (Fin 4) ℂ} {t : ℕ} (ht : eval x ((⇑(dW γ))^[t] P) ≠ 0) :
    jetOrder γ x T P ≤ t := by
  by_contra hlt
  push Not at hlt
  exact ht (eval_iterate_dW_eq_zero_of_lt_jetOrder hlt)

theorem le_jetOrder_iff {γ : ℂ} {x : Fin 4 → ℂ} {T : ℕ} {P : MvPolynomial (Fin 4) ℂ}
    {m : ℕ} (hm : m ≤ T) :
    m ≤ jetOrder γ x T P ↔ ∀ t < m, eval x ((⇑(dW γ))^[t] P) = 0 := by
  constructor
  · intro hle t ht
    exact eval_iterate_dW_eq_zero_of_lt_jetOrder (lt_of_lt_of_le ht hle)
  · intro hvan
    by_contra hlt
    push Not at hlt
    have hltT : jetOrder γ x T P < T := lt_of_lt_of_le hlt hm
    exact eval_iterate_dW_jetOrder_ne_zero hltT (hvan _ hlt)

/-- Characterization of `jetOrder γ x T P` as the unique `m ≤ T` satisfying the truncated
vanishing specification. -/
theorem jetOrder_eq_iff {γ : ℂ} {x : Fin 4 → ℂ} {T : ℕ} {P : MvPolynomial (Fin 4) ℂ} {m : ℕ} :
    jetOrder γ x T P = m ↔
      m ≤ T ∧ (∀ t < m, eval x ((⇑(dW γ))^[t] P) = 0) ∧
        (m < T → eval x ((⇑(dW γ))^[m] P) ≠ 0) := by
  constructor
  · rintro rfl
    exact ⟨jetOrder_le γ x T P,
      fun _ ht => eval_iterate_dW_eq_zero_of_lt_jetOrder ht,
      fun h => eval_iterate_dW_jetOrder_ne_zero h⟩
  · rintro ⟨hmT, hvan, hne⟩
    have hle : m ≤ jetOrder γ x T P := (le_jetOrder_iff hmT).mpr hvan
    have hge : jetOrder γ x T P ≤ m := by
      by_cases hlt : m < T
      · exact jetOrder_le_of_eval_ne_zero (hne hlt)
      · have hm_eq : m = T := by omega
        rw [hm_eq]
        exact jetOrder_le γ x T P
    omega

theorem jetOrder_eq_T_iff (γ : ℂ) (x : Fin 4 → ℂ) (T : ℕ) (P : MvPolynomial (Fin 4) ℂ) :
    jetOrder γ x T P = T ↔ ∀ t < T, eval x ((⇑(dW γ))^[t] P) = 0 := by
  rw [jetOrder_eq_iff]
  simp

theorem jetOrder_eq_zero_of_eval_ne_zero {γ : ℂ} {x : Fin 4 → ℂ} {T : ℕ}
    {P : MvPolynomial (Fin 4) ℂ} (h : eval x P ≠ 0) :
    jetOrder γ x T P = 0 :=
  Nat.eq_zero_of_le_zero (jetOrder_le_of_eval_ne_zero (t := 0) (by simpa using h))

theorem iterate_dW_zero (γ : ℂ) (t : ℕ) :
    (⇑(dW γ))^[t] (0 : MvPolynomial (Fin 4) ℂ) = 0 := by
  rw [← dWpow_apply, map_zero]

@[simp] theorem jetOrder_zero (γ : ℂ) (x : Fin 4 → ℂ) (T : ℕ) :
    jetOrder γ x T 0 = T := by
  rw [jetOrder_eq_T_iff]
  intro t _
  rw [iterate_dW_zero, map_zero]

theorem jetOrder_of_isUnit_eq_zero (γ : ℂ) (x : Fin 4 → ℂ) (T : ℕ)
    {u : MvPolynomial (Fin 4) ℂ} (hu : IsUnit u) :
    jetOrder γ x T u = 0 :=
  jetOrder_eq_zero_of_eval_ne_zero (hu.map (eval x)).ne_zero

@[simp] theorem jetOrder_one (γ : ℂ) (x : Fin 4 → ℂ) (T : ℕ) :
    jetOrder γ x T 1 = 0 :=
  jetOrder_of_isUnit_eq_zero γ x T isUnit_one

theorem dW_smul_C (γ c : ℂ) (P : MvPolynomial (Fin 4) ℂ) :
    dW γ (c • P) = c • dW γ P :=
  (dW γ).map_smul c P

/-- **Exact binomial Leibniz iterate identity** for `D_W = ∂/∂X₀ - γ X₃ ∂/∂X₃`:
`D_W^t (A * B) = ∑_{j = 0}^t C(t, j) • (D_W^j A * D_W^{t - j} B)`. -/
theorem iterate_dW_mul (γ : ℂ) (A B : MvPolynomial (Fin 4) ℂ) : ∀ t : ℕ,
    (⇑(dW γ))^[t] (A * B) =
      ∑ j ∈ Finset.range (t + 1),
        (Nat.choose t j : ℂ) • (((⇑(dW γ))^[j] A) * ((⇑(dW γ))^[t - j] B))
  | 0 => by
    simp
  | t + 1 => by
    rw [Function.iterate_succ_apply', iterate_dW_mul γ A B t, map_sum]
    have hterm : ∀ j ∈ Finset.range (t + 1),
        dW γ ((Nat.choose t j : ℂ) • (((⇑(dW γ))^[j] A) * ((⇑(dW γ))^[t - j] B))) =
          (Nat.choose t j : ℂ) • (((⇑(dW γ))^[j + 1] A) * ((⇑(dW γ))^[t - j] B)) +
          (Nat.choose t j : ℂ) • (((⇑(dW γ))^[j] A) * ((⇑(dW γ))^[t + 1 - j] B)) := by
      intro j hj
      have hjt : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [dW_smul_C, Derivation.leibniz, smul_add]
      have h1 : (⇑(dW γ))^[j + 1] A = dW γ ((⇑(dW γ))^[j] A) := Function.iterate_succ_apply' _ _ _
      have h2 : (⇑(dW γ))^[t + 1 - j] B = dW γ ((⇑(dW γ))^[t - j] B) := by
        rw [show t + 1 - j = (t - j) + 1 by omega, Function.iterate_succ_apply']
      rw [h1, h2]
      simp only [smul_eq_mul]
      rw [add_comm, mul_comm ((⇑(dW γ))^[t - j] B), mul_comm ((⇑(dW γ))^[j] A)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    set f : ℕ → MvPolynomial (Fin 4) ℂ := fun j =>
      ((⇑(dW γ))^[j] A) * ((⇑(dW γ))^[t + 1 - j] B)
    have hsum1 :
        ∑ j ∈ Finset.range (t + 1),
            (Nat.choose t j : ℂ) • (((⇑(dW γ))^[j + 1] A) * ((⇑(dW γ))^[t - j] B)) =
          (∑ k ∈ Finset.range t, (Nat.choose t k : ℂ) • f (k + 1)) +
            (Nat.choose t t : ℂ) • f (t + 1) := by
      rw [Finset.sum_range_succ]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hkt : k ≤ t := (Finset.mem_range.mp hk).le
        have hsub : t + 1 - (k + 1) = t - k := by omega
        simp only [f, hsub]
      · simp only [f, Nat.sub_self]
    have hsum2 :
        ∑ j ∈ Finset.range (t + 1),
            (Nat.choose t j : ℂ) • (((⇑(dW γ))^[j] A) * ((⇑(dW γ))^[t + 1 - j] B)) =
          (Nat.choose t 0 : ℂ) • f 0 +
            ∑ k ∈ Finset.range t, (Nat.choose t (k + 1) : ℂ) • f (k + 1) := by
      rw [Finset.sum_range_succ', add_comm]
    have hrhs :
        ∑ j ∈ Finset.range (t + 1 + 1), (Nat.choose (t + 1) j : ℂ) • f j =
          ((Nat.choose (t + 1) 0 : ℂ) • f 0 +
            ∑ k ∈ Finset.range t, (Nat.choose (t + 1) (k + 1) : ℂ) • f (k + 1)) +
            (Nat.choose (t + 1) (t + 1) : ℂ) • f (t + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      rw [add_comm (∑ k ∈ Finset.range t, _)]
    have hmid :
        (∑ k ∈ Finset.range t, (Nat.choose t k : ℂ) • f (k + 1)) +
          (∑ k ∈ Finset.range t, (Nat.choose t (k + 1) : ℂ) • f (k + 1)) =
        ∑ k ∈ Finset.range t, (Nat.choose (t + 1) (k + 1) : ℂ) • f (k + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← add_smul, Nat.choose_succ_succ]
      push_cast
      rfl
    have h0 : (Nat.choose (t + 1) 0 : ℂ) = (Nat.choose t 0 : ℂ) := by simp
    have hlast : (Nat.choose (t + 1) (t + 1) : ℂ) = (Nat.choose t t : ℂ) := by simp
    rw [hsum1, hsum2]
    calc ((∑ k ∈ Finset.range t, (Nat.choose t k : ℂ) • f (k + 1)) +
            (Nat.choose t t : ℂ) • f (t + 1)) +
          ((Nat.choose t 0 : ℂ) • f 0 +
            ∑ k ∈ Finset.range t, (Nat.choose t (k + 1) : ℂ) • f (k + 1))
        = ((Nat.choose t 0 : ℂ) • f 0 +
            ((∑ k ∈ Finset.range t, (Nat.choose t k : ℂ) • f (k + 1)) +
              (∑ k ∈ Finset.range t, (Nat.choose t (k + 1) : ℂ) • f (k + 1)))) +
            (Nat.choose t t : ℂ) • f (t + 1) := by ac_rfl
      _ = ((Nat.choose (t + 1) 0 : ℂ) • f 0 +
            ∑ k ∈ Finset.range t, (Nat.choose (t + 1) (k + 1) : ℂ) • f (k + 1)) +
            (Nat.choose (t + 1) (t + 1) : ℂ) • f (t + 1) := by rw [hmid, h0, hlast]
      _ = ∑ j ∈ Finset.range (t + 1 + 1), (Nat.choose (t + 1) j : ℂ) • f j := hrhs.symm

/-- **Exact truncated product law for `D_W` jet order** (characteristic zero):
`jetOrder γ x T (A * B) = min T (jetOrder γ x T A + jetOrder γ x T B)`. -/
theorem jetOrder_mul_eq_min (γ : ℂ) (x : Fin 4 → ℂ) (T : ℕ) (A B : MvPolynomial (Fin 4) ℂ) :
    jetOrder γ x T (A * B) = min T (jetOrder γ x T A + jetOrder γ x T B) := by
  set mA := jetOrder γ x T A
  set mB := jetOrder γ x T B
  rw [jetOrder_eq_iff]
  refine ⟨min_le_left _ _, ?_, ?_⟩
  · intro t ht
    rw [iterate_dW_mul, map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjt : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have ht_lt : t < mA + mB := lt_of_lt_of_le ht (min_le_right _ _)
    rw [smul_eval, map_mul]
    by_cases hjm : j < mA
    · rw [eval_iterate_dW_eq_zero_of_lt_jetOrder hjm, zero_mul, mul_zero]
    · have htj : t - j < mB := by omega
      rw [eval_iterate_dW_eq_zero_of_lt_jetOrder htj, mul_zero, mul_zero]
  · intro hmin
    have hsum_lt : mA + mB < T := by omega
    have hmin_eq : min T (mA + mB) = mA + mB := Nat.min_eq_right hsum_lt.le
    rw [hmin_eq, iterate_dW_mul, map_sum]
    have hmem : mA ∈ Finset.range (mA + mB + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single mA]
    · rw [smul_eval, map_mul, Nat.add_sub_cancel_left]
      have hc : ((Nat.choose (mA + mB) mA : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (Nat.le_add_right mA mB)).ne'
      have hA : eval x ((⇑(dW γ))^[mA] A) ≠ 0 :=
        eval_iterate_dW_jetOrder_ne_zero (by omega)
      have hB : eval x ((⇑(dW γ))^[mB] B) ≠ 0 :=
        eval_iterate_dW_jetOrder_ne_zero (by omega)
      exact mul_ne_zero hc (mul_ne_zero hA hB)
    · intro j hj hne
      have hjt : j ≤ mA + mB := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [smul_eval, map_mul]
      by_cases hlt : j < mA
      · rw [eval_iterate_dW_eq_zero_of_lt_jetOrder hlt, zero_mul, mul_zero]
      · have htj : mA + mB - j < mB := by omega
        rw [eval_iterate_dW_eq_zero_of_lt_jetOrder htj, mul_zero, mul_zero]
    · intro hnot
      exact absurd hmem hnot

/-- **Truncated Leibniz subadditivity:** `jetOrder γ x T (A * B) ≤ jetOrder γ x T A + jetOrder γ x T B`. -/
theorem jetOrder_mul_le (γ : ℂ) (x : Fin 4 → ℂ) (T : ℕ) (A B : MvPolynomial (Fin 4) ℂ) :
    jetOrder γ x T (A * B) ≤ jetOrder γ x T A + jetOrder γ x T B := by
  rw [jetOrder_mul_eq_min]
  exact min_le_right _ _

theorem jetOrder_of_associated (γ : ℂ) (x : Fin 4 → ℂ) (T : ℕ)
    {P Q : MvPolynomial (Fin 4) ℂ} (h : Associated P Q) :
    jetOrder γ x T P = jetOrder γ x T Q := by
  obtain ⟨u, rfl⟩ := h
  have h1 : jetOrder γ x T (P * (u : MvPolynomial (Fin 4) ℂ)) ≤ jetOrder γ x T P := by
    have := jetOrder_mul_le γ x T P (u : MvPolynomial (Fin 4) ℂ)
    rwa [jetOrder_of_isUnit_eq_zero γ x T u.isUnit, add_zero] at this
  have h2 : jetOrder γ x T P ≤ jetOrder γ x T (P * (u : MvPolynomial (Fin 4) ℂ)) := by
    have hmul : P = (P * (u : MvPolynomial (Fin 4) ℂ)) * ((u⁻¹ : (MvPolynomial (Fin 4) ℂ)ˣ) : MvPolynomial (Fin 4) ℂ) := by
      simp [mul_assoc]
    conv_lhs => rw [hmul]
    have := jetOrder_mul_le γ x T (P * (u : MvPolynomial (Fin 4) ℂ)) (u⁻¹ : (MvPolynomial (Fin 4) ℂ)ˣ)
    rwa [jetOrder_of_isUnit_eq_zero γ x T u⁻¹.isUnit, add_zero] at this
  omega

/-- List-product subadditivity for `jetOrder`. -/
theorem jetOrder_listProd_le (γ : ℂ) (x : Fin 4 → ℂ) (T : ℕ) :
    ∀ l : List (MvPolynomial (Fin 4) ℂ),
      jetOrder γ x T l.prod ≤ (l.map (jetOrder γ x T)).sum
  | [] => by simp
  | a :: l => by
    simp only [List.prod_cons, List.map_cons, List.sum_cons]
    exact (jetOrder_mul_le γ x T a l.prod).trans
      (Nat.add_le_add_left (jetOrder_listProd_le γ x T l) _)

/-- Multiset-product subadditivity for `jetOrder`. -/
theorem jetOrder_multisetProd_le (γ : ℂ) (x : Fin 4 → ℂ) (T : ℕ)
    (s : Multiset (MvPolynomial (Fin 4) ℂ)) :
    jetOrder γ x T s.prod ≤ (s.map (jetOrder γ x T)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
    exact (jetOrder_mul_le γ x T a s.prod).trans (Nat.add_le_add_left ih _)

theorem jetOrder_pow_eq_min (γ : ℂ) (x : Fin 4 → ℂ) (T : ℕ) (P : MvPolynomial (Fin 4) ℂ) :
    ∀ k : ℕ, jetOrder γ x T (P ^ k) = min T (k * jetOrder γ x T P)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, jetOrder_mul_eq_min, jetOrder_pow_eq_min γ x T P k]
    have hmul : (k + 1) * jetOrder γ x T P = k * jetOrder γ x T P + jetOrder γ x T P := by ring
    rw [hmul]
    omega

theorem jetOrder_pow_le (γ : ℂ) (x : Fin 4 → ℂ) (T : ℕ) (P : MvPolynomial (Fin 4) ℂ) (k : ℕ) :
    jetOrder γ x T (P ^ k) ≤ k * jetOrder γ x T P := by
  rw [jetOrder_pow_eq_min]
  exact min_le_right _ _

end S1_JetOrderLeibniz

/-! ## Section 2: UFD factorization and weighted irreducible reduction (`S2_WeightedIrreducibleReduction`) -/

section S2_WeightedIrreducibleReduction

open MvPolynomial

/-- Total truncated `D_W`-multiplicity sum of `Q` over the `S × S` lattice grid
`φ(k₁, k₂ τ)`, `0 ≤ k₁, k₂ < S`. -/
noncomputable def gridJetSum (a b γ τ : ℂ) (T S : ℕ) (Q : MvPolynomial (Fin 4) ℂ) : ℕ :=
  ∑ k₁ ∈ Finset.range S, ∑ k₂ ∈ Finset.range S,
    jetOrder γ (gridPoint a b γ τ k₁ k₂) T Q

/-- Integer degree weight of `Q` relative to the degree box `(D₀, D₁, D₁, D₁)`:
`(D₁ + 1) deg₀ Q + (D₀ + 1) (deg₁ Q + deg₂ Q + deg₃ Q)`. -/
noncomputable def polyDegWeight (D₀ D₁ : ℕ) (Q : MvPolynomial (Fin 4) ℂ) : ℕ :=
  (D₁ + 1) * Q.degreeOf 0 + (D₀ + 1) * (Q.degreeOf 1 + Q.degreeOf 2 + Q.degreeOf 3)

theorem gridJetSum_le (a b γ τ : ℂ) (T S : ℕ) (Q : MvPolynomial (Fin 4) ℂ) :
    gridJetSum a b γ τ T S Q ≤ T * S ^ 2 := by
  unfold gridJetSum
  calc ∑ k₁ ∈ Finset.range S, ∑ k₂ ∈ Finset.range S,
          jetOrder γ (gridPoint a b γ τ k₁ k₂) T Q
      ≤ ∑ _k₁ ∈ Finset.range S, ∑ _k₂ ∈ Finset.range S, T :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => jetOrder_le _ _ _ _
    _ = T * S ^ 2 := by
        simp [sq]
        ring

theorem gridJetSum_eq_mul_sq_iff (a b γ τ : ℂ) (T S : ℕ) (P : MvPolynomial (Fin 4) ℂ) :
    gridJetSum a b γ τ T S P = T * S ^ 2 ↔
      ∀ t < T, ∀ k₁ < S, ∀ k₂ < S,
        eval (gridPoint a b γ τ k₁ k₂) ((⇑(dW γ))^[t] P) = 0 := by
  unfold gridJetSum
  constructor
  · intro heq
    have hconst : ∑ _k₁ ∈ Finset.range S, ∑ _k₂ ∈ Finset.range S, T = T * S ^ 2 := by
      simp [sq]; ring
    have hall : ∀ k₁ ∈ Finset.range S,
        (∑ k₂ ∈ Finset.range S, jetOrder γ (gridPoint a b γ τ k₁ k₂) T P) =
          ∑ _k₂ ∈ Finset.range S, T := by
      refine (Finset.sum_eq_sum_iff_of_le (fun k₁ _ => Finset.sum_le_sum fun k₂ _ =>
        jetOrder_le _ _ _ _)).mp ?_
      rw [heq, hconst]
    intro t ht k₁ hk₁ k₂ hk₂
    have hk1_eq := hall k₁ (Finset.mem_range.mpr hk₁)
    have hall2 : ∀ k₂ ∈ Finset.range S,
        jetOrder γ (gridPoint a b γ τ k₁ k₂) T P = T :=
      (Finset.sum_eq_sum_iff_of_le (fun _ _ => jetOrder_le _ _ _ _)).mp hk1_eq
    have hord := hall2 k₂ (Finset.mem_range.mpr hk₂)
    exact (jetOrder_eq_T_iff _ _ _ _).mp hord t ht
  · intro hvan
    have h1 : ∀ k₁ ∈ Finset.range S, ∀ k₂ ∈ Finset.range S,
        jetOrder γ (gridPoint a b γ τ k₁ k₂) T P = T := by
      intro k₁ hk₁ k₂ hk₂
      rw [jetOrder_eq_T_iff]
      intro t ht
      exact hvan t ht k₁ (Finset.mem_range.mp hk₁) k₂ (Finset.mem_range.mp hk₂)
    calc ∑ k₁ ∈ Finset.range S, ∑ k₂ ∈ Finset.range S,
            jetOrder γ (gridPoint a b γ τ k₁ k₂) T P
        = ∑ _k₁ ∈ Finset.range S, ∑ _k₂ ∈ Finset.range S, T :=
          Finset.sum_congr rfl fun k₁ hk₁ => Finset.sum_congr rfl fun k₂ hk₂ => h1 k₁ hk₁ k₂ hk₂
      _ = T * S ^ 2 := by simp [sq]; ring

theorem gridJetSum_of_isUnit_eq_zero (a b γ τ : ℂ) (T S : ℕ)
    {u : MvPolynomial (Fin 4) ℂ} (hu : IsUnit u) :
    gridJetSum a b γ τ T S u = 0 := by
  unfold gridJetSum
  simp [jetOrder_of_isUnit_eq_zero _ _ _ hu]

@[simp] theorem gridJetSum_one (a b γ τ : ℂ) (T S : ℕ) :
    gridJetSum a b γ τ T S 1 = 0 :=
  gridJetSum_of_isUnit_eq_zero a b γ τ T S isUnit_one

theorem gridJetSum_mul_le (a b γ τ : ℂ) (T S : ℕ) (A B : MvPolynomial (Fin 4) ℂ) :
    gridJetSum a b γ τ T S (A * B) ≤ gridJetSum a b γ τ T S A + gridJetSum a b γ τ T S B := by
  unfold gridJetSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k₁ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k₂ _ => ?_
  exact jetOrder_mul_le _ _ _ _ _

theorem gridJetSum_of_associated (a b γ τ : ℂ) (T S : ℕ)
    {P Q : MvPolynomial (Fin 4) ℂ} (h : Associated P Q) :
    gridJetSum a b γ τ T S P = gridJetSum a b γ τ T S Q := by
  unfold gridJetSum
  refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
  exact jetOrder_of_associated _ _ _ h

theorem gridJetSum_multisetProd_le (a b γ τ : ℂ) (T S : ℕ)
    (s : Multiset (MvPolynomial (Fin 4) ℂ)) :
    gridJetSum a b γ τ T S s.prod ≤ (s.map (gridJetSum a b γ τ T S)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons Q s ih =>
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
    exact (gridJetSum_mul_le a b γ τ T S Q s.prod).trans (Nat.add_le_add_left ih _)

/-- **Markov superlevel bound for `gridJetSum`:** for any threshold `m : ℕ`,
`gridJetSum Q ≤ T * #{(k₁, k₂) | m ≤ jetOrder Q} + (m - 1) * S²`. -/
theorem gridJetSum_le_mul_card_ge_add (a b γ τ : ℂ) (T S m : ℕ) (Q : MvPolynomial (Fin 4) ℂ) :
    gridJetSum a b γ τ T S Q ≤
      T * ((Finset.range S ×ˢ Finset.range S).filter fun k =>
          m ≤ jetOrder γ (gridPoint a b γ τ k.1 k.2) T Q).card +
        (m - 1) * S ^ 2 := by
  classical
  let G : Finset (ℕ × ℕ) := Finset.range S ×ˢ Finset.range S
  let Hi : Finset (ℕ × ℕ) := G.filter fun k => m ≤ jetOrder γ (gridPoint a b γ τ k.1 k.2) T Q
  let Lo : Finset (ℕ × ℕ) := G.filter fun k => ¬ m ≤ jetOrder γ (gridPoint a b γ τ k.1 k.2) T Q
  have hsplit : gridJetSum a b γ τ T S Q =
      (∑ k ∈ Hi, jetOrder γ (gridPoint a b γ τ k.1 k.2) T Q) +
        (∑ k ∈ Lo, jetOrder γ (gridPoint a b γ τ k.1 k.2) T Q) := by
    unfold gridJetSum
    rw [← Finset.sum_product']
    exact (Finset.sum_filter_add_sum_filter_not G
      (fun k => m ≤ jetOrder γ (gridPoint a b γ τ k.1 k.2) T Q)
      (fun k => jetOrder γ (gridPoint a b γ τ k.1 k.2) T Q)).symm
  have hHi : ∑ k ∈ Hi, jetOrder γ (gridPoint a b γ τ k.1 k.2) T Q ≤ T * Hi.card := by
    calc ∑ k ∈ Hi, jetOrder γ (gridPoint a b γ τ k.1 k.2) T Q
        ≤ ∑ _k ∈ Hi, T := Finset.sum_le_sum fun _ _ => jetOrder_le _ _ _ _
      _ = Hi.card * T := by simp
      _ = T * Hi.card := Nat.mul_comm _ _
  have hLo : ∑ k ∈ Lo, jetOrder γ (gridPoint a b γ τ k.1 k.2) T Q ≤ (m - 1) * S ^ 2 := by
    have hcard : Lo.card ≤ S ^ 2 := by
      calc Lo.card ≤ G.card := Finset.card_filter_le _ _
        _ = S ^ 2 := by simp [G, sq]
    calc ∑ k ∈ Lo, jetOrder γ (gridPoint a b γ τ k.1 k.2) T Q
        ≤ ∑ _k ∈ Lo, (m - 1) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hlt := (Finset.mem_filter.mp hk).2
          omega
      _ = Lo.card * (m - 1) := by simp
      _ ≤ S ^ 2 * (m - 1) := Nat.mul_le_mul_right _ hcard
      _ = (m - 1) * S ^ 2 := Nat.mul_comm _ _
  rw [hsplit]
  exact Nat.add_le_add hHi hLo

/-- **Zero-locus cardinality bound (`m = 1` specialization):** whenever `1 ≤ T`,
`gridJetSum a b γ τ T S Q ≤ T * #{(k₁, k₂) ∈ range S × range S | eval (gridPoint ...) Q = 0}`. -/
theorem gridJetSum_le_T_mul_card_zeros (a b γ τ : ℂ) {T : ℕ} (hT : 1 ≤ T) (S : ℕ)
    (Q : MvPolynomial (Fin 4) ℂ) :
    gridJetSum a b γ τ T S Q ≤
      T * ((Finset.range S ×ˢ Finset.range S).filter fun k =>
          eval (gridPoint a b γ τ k.1 k.2) Q = 0).card := by
  classical
  have h := gridJetSum_le_mul_card_ge_add a b γ τ T S 1 Q
  simp only [Nat.sub_self, zero_mul, add_zero] at h
  refine h.trans (Nat.mul_le_mul_left T (le_of_eq (congrArg Finset.card ?_)))
  ext k
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ => ?_
  rw [le_jetOrder_iff hT]
  constructor
  · intro h1
    simpa using h1 0 Nat.zero_lt_one
  · intro h0 t ht
    obtain rfl : t = 0 := by omega
    simpa using h0

theorem degreeOf_eq_zero_of_isUnit {u : MvPolynomial (Fin 4) ℂ} (hu : IsUnit u) (i : Fin 4) :
    u.degreeOf i = 0 := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have hu0 : u ≠ 0 := hu.ne_zero
  have hv0 : v ≠ 0 := by
    intro h
    rw [h, mul_zero] at hv
    exact zero_ne_one hv
  have hdeg := congrArg (fun P : MvPolynomial (Fin 4) ℂ => P.degreeOf i) hv
  rw [degreeOf_mul_eq hu0 hv0, degreeOf_one] at hdeg
  omega

theorem degreeOf_eq_of_associated {P Q : MvPolynomial (Fin 4) ℂ} (h : Associated P Q) (i : Fin 4) :
    P.degreeOf i = Q.degreeOf i := by
  obtain ⟨u, rfl⟩ := h
  by_cases hP : P = 0
  · simp [hP]
  · rw [degreeOf_mul_eq hP u.ne_zero, degreeOf_eq_zero_of_isUnit u.isUnit i, add_zero]

theorem multisetProd_ne_zero {s : Multiset (MvPolynomial (Fin 4) ℂ)}
    (hs : ∀ Q ∈ s, Q ≠ 0) : s.prod ≠ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons]
    exact mul_ne_zero (hs a (Multiset.mem_cons_self a s))
      (ih fun Q hQ => hs Q (Multiset.mem_cons_of_mem hQ))

theorem degreeOf_multisetProd {s : Multiset (MvPolynomial (Fin 4) ℂ)}
    (hs : ∀ Q ∈ s, Q ≠ 0) (i : Fin 4) :
    s.prod.degreeOf i = (s.map (fun Q => Q.degreeOf i)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ Q ∈ s, Q ≠ 0 := fun Q hQ => hs Q (Multiset.mem_cons_of_mem hQ)
    rw [Multiset.prod_cons, degreeOf_mul_eq ha (multisetProd_ne_zero hs'),
      Multiset.map_cons, Multiset.sum_cons, ih hs']

/-- **UFD degree additivity:** for every nonzero `P ∈ ℂ[X₀, X₁, X₂, X₃]` and every coordinate
`i : Fin 4`, the sum of `Q.degreeOf i` over `Q ∈ UniqueFactorizationMonoid.factors P` equals
`P.degreeOf i`. -/
theorem sum_degreeOf_factors {P : MvPolynomial (Fin 4) ℂ} (hP : P ≠ 0) (i : Fin 4) :
    ((UniqueFactorizationMonoid.factors P).map (fun Q => Q.degreeOf i)).sum = P.degreeOf i := by
  have hne : ∀ Q ∈ UniqueFactorizationMonoid.factors P, Q ≠ 0 :=
    fun Q hQ => (UniqueFactorizationMonoid.irreducible_of_factor Q hQ).ne_zero
  rw [← degreeOf_multisetProd hne i]
  exact degreeOf_eq_of_associated (UniqueFactorizationMonoid.factors_prod hP) i

theorem degreeOf_le_of_mem_factors {P Q : MvPolynomial (Fin 4) ℂ} (hP : P ≠ 0)
    (hQ : Q ∈ UniqueFactorizationMonoid.factors P) (i : Fin 4) :
    Q.degreeOf i ≤ P.degreeOf i := by
  rw [← sum_degreeOf_factors hP i]
  exact Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ hQ)

theorem dvd_of_mem_factors {P Q : MvPolynomial (Fin 4) ℂ} (hP : P ≠ 0)
    (hQ : Q ∈ UniqueFactorizationMonoid.factors P) : Q ∣ P :=
  (Multiset.dvd_prod hQ).trans (UniqueFactorizationMonoid.factors_prod hP).dvd

theorem polyDegWeight_mul {A B : MvPolynomial (Fin 4) ℂ} (hA : A ≠ 0) (hB : B ≠ 0) (D₀ D₁ : ℕ) :
    polyDegWeight D₀ D₁ (A * B) = polyDegWeight D₀ D₁ A + polyDegWeight D₀ D₁ B := by
  unfold polyDegWeight
  rw [degreeOf_mul_eq hA hB, degreeOf_mul_eq hA hB, degreeOf_mul_eq hA hB, degreeOf_mul_eq hA hB]
  ring

theorem polyDegWeight_multisetProd {s : Multiset (MvPolynomial (Fin 4) ℂ)}
    (hs : ∀ Q ∈ s, Q ≠ 0) (D₀ D₁ : ℕ) :
    polyDegWeight D₀ D₁ s.prod = (s.map (polyDegWeight D₀ D₁)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [polyDegWeight]
  | cons a s ih =>
    have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ Q ∈ s, Q ≠ 0 := fun Q hQ => hs Q (Multiset.mem_cons_of_mem hQ)
    rw [Multiset.prod_cons, polyDegWeight_mul ha (multisetProd_ne_zero hs'),
      Multiset.map_cons, Multiset.sum_cons, ih hs']

theorem polyDegWeight_eq_of_associated {P Q : MvPolynomial (Fin 4) ℂ} (h : Associated P Q)
    (D₀ D₁ : ℕ) : polyDegWeight D₀ D₁ P = polyDegWeight D₀ D₁ Q := by
  unfold polyDegWeight
  rw [degreeOf_eq_of_associated h 0, degreeOf_eq_of_associated h 1,
    degreeOf_eq_of_associated h 2, degreeOf_eq_of_associated h 3]

theorem sum_polyDegWeight_factors {P : MvPolynomial (Fin 4) ℂ} (hP : P ≠ 0) (D₀ D₁ : ℕ) :
    ((UniqueFactorizationMonoid.factors P).map (polyDegWeight D₀ D₁)).sum =
      polyDegWeight D₀ D₁ P := by
  have hne : ∀ Q ∈ UniqueFactorizationMonoid.factors P, Q ≠ 0 :=
    fun Q hQ => (UniqueFactorizationMonoid.irreducible_of_factor Q hQ).ne_zero
  rw [← polyDegWeight_multisetProd hne D₀ D₁]
  exact polyDegWeight_eq_of_associated (UniqueFactorizationMonoid.factors_prod hP) D₀ D₁

theorem polyDegWeight_lt_four_mul {P : MvPolynomial (Fin 4) ℂ} {D₀ D₁ : ℕ}
    (h0 : P.degreeOf 0 ≤ D₀) (h1 : P.degreeOf 1 ≤ D₁) (h2 : P.degreeOf 2 ≤ D₁)
    (h3 : P.degreeOf 3 ≤ D₁) :
    polyDegWeight D₀ D₁ P < 4 * (D₀ + 1) * (D₁ + 1) := by
  unfold polyDegWeight
  have hA : (D₁ + 1) * P.degreeOf 0 ≤ (D₁ + 1) * D₀ := Nat.mul_le_mul_left _ h0
  have hB : (D₀ + 1) * (P.degreeOf 1 + P.degreeOf 2 + P.degreeOf 3) ≤ (D₀ + 1) * (3 * D₁) :=
    Nat.mul_le_mul_left _ (by omega)
  nlinarith

theorem polyDegWeight_pos_of_irreducible {Q : MvPolynomial (Fin 4) ℂ} (hQ : Irreducible Q)
    (D₀ D₁ : ℕ) : 0 < polyDegWeight D₀ D₁ Q := by
  by_contra h0
  have hzero : polyDegWeight D₀ D₁ Q = 0 := by omega
  unfold polyDegWeight at hzero
  have hd0 : Q.degreeOf 0 = 0 := by nlinarith
  have hd1 : Q.degreeOf 1 = 0 := by nlinarith
  have hd2 : Q.degreeOf 2 = 0 := by nlinarith
  have hd3 : Q.degreeOf 3 = 0 := by nlinarith
  have hd : ∀ i : Fin 4, Q.degreeOf i = 0 := by
    intro i
    fin_cases i
    · exact hd0
    · exact hd1
    · exact hd2
    · exact hd3
  have hC : Q = C (Q.coeff 0) := eq_C_of_degreeOf_eq_zero hd
  have hc0 : Q.coeff 0 ≠ 0 := by
    intro h
    apply hQ.ne_zero
    rw [hC, h, map_zero]
  apply hQ.not_isUnit
  rw [hC]
  exact (isUnit_iff_ne_zero.mpr hc0).map C

theorem multiset_sum_map_le_sum_map {α : Type*} (s : Multiset α) {f g : α → ℕ}
    (h : ∀ x ∈ s, g x ≤ f x) : (s.map g).sum ≤ (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons]
    exact Nat.add_le_add (h a (Multiset.mem_cons_self a s))
      (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

/-- Multiset pigeonhole: if `(s.map f).sum < (s.map g).sum`, some element `Q ∈ s` satisfies
`f Q < g Q`. -/
theorem exists_lt_of_multiset_sum_lt {α : Type*} {s : Multiset α} {f g : α → ℕ}
    (h : (s.map f).sum < (s.map g).sum) : ∃ x ∈ s, f x < g x := by
  by_contra hall
  push Not at hall
  have hle : (s.map g).sum ≤ (s.map f).sum := multiset_sum_map_le_sum_map s hall
  omega

/-- **Main UFD Pigeonhole Reduction (explicit predicate-free contrapositive).** If `P ≠ 0` lies in
the box `(D₀, D₁, D₁, D₁)` and vanishes to order `T > 0` along `D_W` on `range S × range S`
(`S > 0`), then some irreducible factor `Q ∣ P` in the same box violates the weighted multiplicity
bound: `polyDegWeight D₀ D₁ Q * (T * S ^ 2) < 4 * (D₀ + 1) * (D₁ + 1) * gridJetSum a b γ τ T S Q`. -/
theorem exists_irreducible_factor_weighted_jet_gt {a b γ τ : ℂ} {D₀ D₁ T S : ℕ}
    (hT : 0 < T) (hS : 0 < S) {P : MvPolynomial (Fin 4) ℂ} (hP : P ≠ 0)
    (h0 : P.degreeOf 0 ≤ D₀) (h1 : P.degreeOf 1 ≤ D₁) (h2 : P.degreeOf 2 ≤ D₁)
    (h3 : P.degreeOf 3 ≤ D₁)
    (hvan : ∀ t < T, ∀ k₁ < S, ∀ k₂ < S,
      eval (gridPoint a b γ τ k₁ k₂) ((⇑(dW γ))^[t] P) = 0) :
    ∃ Q : MvPolynomial (Fin 4) ℂ, Irreducible Q ∧ Q ∣ P ∧
      Q.degreeOf 0 ≤ D₀ ∧ Q.degreeOf 1 ≤ D₁ ∧ Q.degreeOf 2 ≤ D₁ ∧ Q.degreeOf 3 ≤ D₁ ∧
      polyDegWeight D₀ D₁ Q * (T * S ^ 2) <
        4 * (D₀ + 1) * (D₁ + 1) * gridJetSum a b γ τ T S Q := by
  set F := UniqueFactorizationMonoid.factors P
  have hprod_assoc : Associated F.prod P := UniqueFactorizationMonoid.factors_prod hP
  have hgridP : gridJetSum a b γ τ T S P = T * S ^ 2 :=
    (gridJetSum_eq_mul_sq_iff a b γ τ T S P).mpr hvan
  have hgrid_le : T * S ^ 2 ≤ (F.map (gridJetSum a b γ τ T S)).sum := by
    rw [← hgridP, ← gridJetSum_of_associated a b γ τ T S hprod_assoc]
    exact gridJetSum_multisetProd_le a b γ τ T S F
  have hw_lt : (F.map (polyDegWeight D₀ D₁)).sum < 4 * (D₀ + 1) * (D₁ + 1) := by
    rw [sum_polyDegWeight_factors hP D₀ D₁]
    exact polyDegWeight_lt_four_mul h0 h1 h2 h3
  have hTS_pos : 0 < T * S ^ 2 := Nat.mul_pos hT (by positivity)
  have hsum_lt :
      (F.map (fun Q => polyDegWeight D₀ D₁ Q * (T * S ^ 2))).sum <
        (F.map (fun Q => 4 * (D₀ + 1) * (D₁ + 1) * gridJetSum a b γ τ T S Q)).sum := by
    have hL : (F.map (fun Q => polyDegWeight D₀ D₁ Q * (T * S ^ 2))).sum =
        (F.map (polyDegWeight D₀ D₁)).sum * (T * S ^ 2) := by
      rw [Multiset.sum_map_mul_right]
    have hR : (F.map (fun Q => 4 * (D₀ + 1) * (D₁ + 1) * gridJetSum a b γ τ T S Q)).sum =
        4 * (D₀ + 1) * (D₁ + 1) * (F.map (gridJetSum a b γ τ T S)).sum := by
      rw [Multiset.sum_map_mul_left]
    rw [hL, hR]
    calc (F.map (polyDegWeight D₀ D₁)).sum * (T * S ^ 2)
        < 4 * (D₀ + 1) * (D₁ + 1) * (T * S ^ 2) := Nat.mul_lt_mul_of_pos_right hw_lt hTS_pos
      _ ≤ 4 * (D₀ + 1) * (D₁ + 1) * (F.map (gridJetSum a b γ τ T S)).sum :=
          Nat.mul_le_mul_left _ hgrid_le
  obtain ⟨Q, hQF, hQlt⟩ := exists_lt_of_multiset_sum_lt hsum_lt
  exact ⟨Q, UniqueFactorizationMonoid.irreducible_of_factor Q hQF, dvd_of_mem_factors hP hQF,
    (degreeOf_le_of_mem_factors hP hQF 0).trans h0,
    (degreeOf_le_of_mem_factors hP hQF 1).trans h1,
    (degreeOf_le_of_mem_factors hP hQF 2).trans h2,
    (degreeOf_le_of_mem_factors hP hQF 3).trans h3,
    hQlt⟩

/-- **Main UFD Pigeonhole Reduction (explicit predicate-free form, non-strict hypothesis).** -/
theorem eq_zero_of_irreducible_weighted_le {a b γ τ : ℂ} {D₀ D₁ T S : ℕ}
    (hT : 0 < T) (hS : 0 < S)
    (hirr : ∀ Q : MvPolynomial (Fin 4) ℂ, Irreducible Q →
      Q.degreeOf 0 ≤ D₀ → Q.degreeOf 1 ≤ D₁ → Q.degreeOf 2 ≤ D₁ → Q.degreeOf 3 ≤ D₁ →
      4 * (D₀ + 1) * (D₁ + 1) * gridJetSum a b γ τ T S Q ≤
        polyDegWeight D₀ D₁ Q * (T * S ^ 2))
    {P : MvPolynomial (Fin 4) ℂ}
    (h0 : P.degreeOf 0 ≤ D₀) (h1 : P.degreeOf 1 ≤ D₁) (h2 : P.degreeOf 2 ≤ D₁)
    (h3 : P.degreeOf 3 ≤ D₁)
    (hvan : ∀ t < T, ∀ k₁ < S, ∀ k₂ < S,
      eval (gridPoint a b γ τ k₁ k₂) ((⇑(dW γ))^[t] P) = 0) :
    P = 0 := by
  by_contra hP
  obtain ⟨Q, hQirr, -, hQ0, hQ1, hQ2, hQ3, hQgt⟩ :=
    exists_irreducible_factor_weighted_jet_gt hT hS hP h0 h1 h2 h3 hvan
  have hle := hirr Q hQirr hQ0 hQ1 hQ2 hQ3
  omega

/-- **Main UFD Pigeonhole Reduction (explicit predicate-free form, strict hypothesis).** -/
theorem eq_zero_of_irreducible_weighted {a b γ τ : ℂ} {D₀ D₁ T S : ℕ}
    (hT : 0 < T) (hS : 0 < S)
    (hirr : ∀ Q : MvPolynomial (Fin 4) ℂ, Irreducible Q →
      Q.degreeOf 0 ≤ D₀ → Q.degreeOf 1 ≤ D₁ → Q.degreeOf 2 ≤ D₁ → Q.degreeOf 3 ≤ D₁ →
      4 * (D₀ + 1) * (D₁ + 1) * gridJetSum a b γ τ T S Q <
        polyDegWeight D₀ D₁ Q * (T * S ^ 2))
    {P : MvPolynomial (Fin 4) ℂ}
    (h0 : P.degreeOf 0 ≤ D₀) (h1 : P.degreeOf 1 ≤ D₁) (h2 : P.degreeOf 2 ≤ D₁)
    (h3 : P.degreeOf 3 ≤ D₁)
    (hvan : ∀ t < T, ∀ k₁ < S, ∀ k₂ < S,
      eval (gridPoint a b γ τ k₁ k₂) ((⇑(dW γ))^[t] P) = 0) :
    P = 0 :=
  eq_zero_of_irreducible_weighted_le hT hS
    (fun Q hQ h0' h1' h2' h3' => (hirr Q hQ h0' h1' h2' h3').le) h0 h1 h2 h3 hvan

/-- **Main UFD Pigeonhole Reduction (predicate form, non-strict hypothesis).** -/
theorem gaGm3ZeroEstimateAt_of_irreducible_weighted_le {a b γ τ : ℂ} {D₀ D₁ T S : ℕ}
    (hT : 0 < T) (hS : 0 < S)
    (hirr : ∀ Q : MvPolynomial (Fin 4) ℂ, Irreducible Q →
      Q.degreeOf 0 ≤ D₀ → Q.degreeOf 1 ≤ D₁ → Q.degreeOf 2 ≤ D₁ → Q.degreeOf 3 ≤ D₁ →
      4 * (D₀ + 1) * (D₁ + 1) * gridJetSum a b γ τ T S Q ≤
        polyDegWeight D₀ D₁ Q * (T * S ^ 2)) :
    GaGm3ZeroEstimateAt a b γ τ D₀ D₁ T S :=
  fun _ h0 h1 h2 h3 hvan => eq_zero_of_irreducible_weighted_le hT hS hirr h0 h1 h2 h3 hvan

/-- **Main UFD Pigeonhole Reduction (`GaGm3ZeroEstimateAt` form).** -/
theorem gaGm3ZeroEstimateAt_of_irreducible_weighted {a b γ τ : ℂ} {D₀ D₁ T S : ℕ}
    (hT : 0 < T) (hS : 0 < S)
    (hirr : ∀ Q : MvPolynomial (Fin 4) ℂ, Irreducible Q →
      Q.degreeOf 0 ≤ D₀ → Q.degreeOf 1 ≤ D₁ → Q.degreeOf 2 ≤ D₁ → Q.degreeOf 3 ≤ D₁ →
      4 * (D₀ + 1) * (D₁ + 1) * gridJetSum a b γ τ T S Q <
        polyDegWeight D₀ D₁ Q * (T * S ^ 2)) :
    GaGm3ZeroEstimateAt a b γ τ D₀ D₁ T S :=
  fun _ h0 h1 h2 h3 hvan => eq_zero_of_irreducible_weighted hT hS hirr h0 h1 h2 h3 hvan

end S2_WeightedIrreducibleReduction

/-! ## Section 3: Complete closure of `deg₀ Q = 0` and torus-stripping reduction to `1 ≤ deg₀ Q`
(`S3_TorusIrreducibleWeightedClosure`) -/

section S3_TorusIrreducibleWeightedClosure

open MvPolynomial

/-! ### 3a. Complete closure of univariate `ℂ[X₃]` irreducibles (beating torsion `X₃ⁿ - 1`) -/

/-- Embedding `ℂ[X] →+* ℂ[X₀, X₁, X₂, X₃]` sending `X ↦ X₃`. -/
noncomputable def fromPolyX3 : Polynomial ℂ →+* MvPolynomial (Fin 4) ℂ :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 3)

/-- Projection `ℂ[X₀, X₁, X₂, X₃] →+* ℂ[X]` sending `X₃ ↦ X` and `X₀, X₁, X₂ ↦ 0`. -/
noncomputable def toPolyX3 : MvPolynomial (Fin 4) ℂ →+* Polynomial ℂ :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin 4 => if i = 3 then Polynomial.X else 0)

@[simp] theorem fromPolyX3_C (c : ℂ) : fromPolyX3 (Polynomial.C c) = MvPolynomial.C c := by
  simp [fromPolyX3]

@[simp] theorem fromPolyX3_X : fromPolyX3 Polynomial.X = MvPolynomial.X 3 := by
  simp [fromPolyX3]

@[simp] theorem toPolyX3_C (c : ℂ) : toPolyX3 (MvPolynomial.C c) = Polynomial.C c := by
  simp [toPolyX3]

@[simp] theorem toPolyX3_X3 : toPolyX3 (MvPolynomial.X 3) = Polynomial.X := by
  simp [toPolyX3]

theorem toPolyX3_fromPolyX3 (p : Polynomial ℂ) : toPolyX3 (fromPolyX3 p) = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n c =>
    have h1 : fromPolyX3 (Polynomial.monomial n c) = MvPolynomial.C c * MvPolynomial.X 3 ^ n := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, fromPolyX3_C, fromPolyX3_X]
    rw [h1, map_mul, map_pow, toPolyX3_C, toPolyX3_X3, Polynomial.C_mul_X_pow_eq_monomial]

theorem fromPolyX3_toPolyX3_of_degreeOf_zero {Q : MvPolynomial (Fin 4) ℂ}
    (h0 : Q.degreeOf 0 = 0) (h1 : Q.degreeOf 1 = 0) (h2 : Q.degreeOf 2 = 0) :
    fromPolyX3 (toPolyX3 Q) = Q := by
  conv_rhs => rw [eq_sum_coeffX3_mul_X_pow (D := Q.degreeOf 3) le_rfl]
  conv_lhs => rw [eq_sum_coeffX3_mul_X_pow (D := Q.degreeOf 3) le_rfl]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hdeg : ∀ i : Fin 4, (coeffX3 j Q).degreeOf i = 0 := by
    intro i
    fin_cases i
    · exact Nat.le_zero.mp (h0 ▸ degreeOf_coeffX3_le j Q 0)
    · exact Nat.le_zero.mp (h1 ▸ degreeOf_coeffX3_le j Q 1)
    · exact Nat.le_zero.mp (h2 ▸ degreeOf_coeffX3_le j Q 2)
    · exact degreeOf_three_coeffX3 j Q
  have hC : coeffX3 j Q = MvPolynomial.C ((coeffX3 j Q).coeff 0) := eq_C_of_degreeOf_eq_zero hdeg
  rw [hC, map_mul, map_pow, toPolyX3_C, toPolyX3_X3, map_mul, map_pow, fromPolyX3_C, fromPolyX3_X]

theorem irreducible_toPolyX3_of_irreducible {Q : MvPolynomial (Fin 4) ℂ} (hQ : Irreducible Q)
    (h0 : Q.degreeOf 0 = 0) (h1 : Q.degreeOf 1 = 0) (h2 : Q.degreeOf 2 = 0) :
    Irreducible (toPolyX3 Q) := by
  have hrt : fromPolyX3 (toPolyX3 Q) = Q := fromPolyX3_toPolyX3_of_degreeOf_zero h0 h1 h2
  refine ⟨?_, ?_⟩
  · intro hu
    apply hQ.not_isUnit
    rw [← hrt]
    exact hu.map fromPolyX3
  · intro a b hab
    have hmul : Q = fromPolyX3 a * fromPolyX3 b := by
      rw [← hrt, hab, map_mul]
    rcases hQ.isUnit_or_isUnit hmul with ha | hb
    · left
      simpa [toPolyX3_fromPolyX3] using ha.map toPolyX3
    · right
      simpa [toPolyX3_fromPolyX3] using hb.map toPolyX3

/-- Over `ℂ`, every irreducible polynomial depending only on `X₃` is linear:
`Q = C c * (X 3 - C α)` with `c ≠ 0`. -/
theorem exists_C_mul_X3_sub_C_of_irreducible {Q : MvPolynomial (Fin 4) ℂ} (hQ : Irreducible Q)
    (h0 : Q.degreeOf 0 = 0) (h1 : Q.degreeOf 1 = 0) (h2 : Q.degreeOf 2 = 0) :
    ∃ c α : ℂ, c ≠ 0 ∧ Q = C c * (X 3 - C α) := by
  have hp_irr : Irreducible (toPolyX3 Q) := irreducible_toPolyX3_of_irreducible hQ h0 h1 h2
  have hdeg : (toPolyX3 Q).degree = 1 := IsAlgClosed.degree_eq_one_of_irreducible ℂ hp_irr
  have hnatDeg : (toPolyX3 Q).natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some hdeg
  set c : ℂ := (toPolyX3 Q).coeff 1
  set d : ℂ := (toPolyX3 Q).coeff 0
  have hlin : toPolyX3 Q = Polynomial.C c * Polynomial.X + Polynomial.C d :=
    Polynomial.eq_X_add_C_of_natDegree_le_one hnatDeg.le
  have hc : c ≠ 0 := by
    have hlc : (toPolyX3 Q).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp_irr.ne_zero
    rwa [Polynomial.leadingCoeff, hnatDeg] at hlc
  refine ⟨c, -d / c, hc, ?_⟩
  have hp_eq : toPolyX3 Q = Polynomial.C c * (Polynomial.X - Polynomial.C (-d / c)) := by
    rw [hlin, mul_sub, ← map_mul]
    have hmul : c * (-d / c) = -d := by field_simp [hc]
    rw [hmul, map_neg, sub_neg_eq_add]
  have hrt : fromPolyX3 (toPolyX3 Q) = Q := fromPolyX3_toPolyX3_of_degreeOf_zero h0 h1 h2
  rw [← hrt, hp_eq, map_mul, map_sub, fromPolyX3_C, fromPolyX3_X, fromPolyX3_C]

theorem degreeOf_X_sub_C_same (i : Fin 4) (α : ℂ) :
    (X i - C α : MvPolynomial (Fin 4) ℂ).degreeOf i = 1 := by
  classical
  have hle : (X i - C α : MvPolynomial (Fin 4) ℂ).degreeOf i ≤ 1 := by
    rw [sub_eq_add_neg, ← map_neg]
    exact (degreeOf_add_le _ _ _).trans (by simp)
  have hge : 1 ≤ (X i - C α : MvPolynomial (Fin 4) ℂ).degreeOf i := by
    have hcoeff : (X i - C α : MvPolynomial (Fin 4) ℂ).coeff (Finsupp.single i 1) = 1 := by
      rw [coeff_sub, coeff_X, coeff_C]
      have hne : (0 : Fin 4 →₀ ℕ) ≠ Finsupp.single i 1 := by
        intro h
        have := DFunLike.congr_fun h i
        simp at this
      simp [hne]
    have hmem : Finsupp.single i 1 ∈ (X i - C α : MvPolynomial (Fin 4) ℂ).support :=
      mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero)
    have := monomial_le_degreeOf i hmem
    simpa using this
  omega

theorem degreeOf_X_sub_C_ne {i j : Fin 4} (hji : j ≠ i) (α : ℂ) :
    (X i - C α : MvPolynomial (Fin 4) ℂ).degreeOf j = 0 := by
  classical
  apply Nat.le_zero.mp
  rw [sub_eq_add_neg, ← map_neg]
  exact (degreeOf_add_le _ _ _).trans (by simp [degreeOf_X, hji])

/-- Every linear polynomial `X i - C α` is irreducible in `ℂ[X₀, X₁, X₂, X₃]`. -/
theorem irreducible_X_sub_C (i : Fin 4) (α : ℂ) :
    Irreducible (X i - C α : MvPolynomial (Fin 4) ℂ) := by
  have hne : (X i - C α : MvPolynomial (Fin 4) ℂ) ≠ 0 := by
    intro h
    have hd := degreeOf_X_sub_C_same i α
    rw [h, degreeOf_zero] at hd
    omega
  refine ⟨?_, ?_⟩
  · intro hu
    have hd1 := degreeOf_X_sub_C_same i α
    have hd0 := degreeOf_eq_zero_of_isUnit hu i
    omega
  · intro A B hAB
    have hA0 : A ≠ 0 := fun h => hne (by rw [hAB, h, zero_mul])
    have hB0 : B ≠ 0 := fun h => hne (by rw [hAB, h, mul_zero])
    have hdi : A.degreeOf i + B.degreeOf i = 1 := by
      rw [← degreeOf_mul_eq hA0 hB0, ← hAB, degreeOf_X_sub_C_same]
    have hdne : ∀ j ≠ i, A.degreeOf j = 0 ∧ B.degreeOf j = 0 := by
      intro j hji
      have hsum : A.degreeOf j + B.degreeOf j = 0 := by
        rw [← degreeOf_mul_eq hA0 hB0, ← hAB, degreeOf_X_sub_C_ne hji]
      omega
    by_cases hAi : A.degreeOf i = 0
    · left
      have hAdeg : ∀ j : Fin 4, A.degreeOf j = 0 := fun j =>
        if hji : j = i then hji ▸ hAi else (hdne j hji).1
      have hAC : A = C (A.coeff 0) := eq_C_of_degreeOf_eq_zero hAdeg
      have hc0 : A.coeff 0 ≠ 0 := fun h => hA0 (by rw [hAC, h, map_zero])
      rw [hAC]
      exact (isUnit_iff_ne_zero.mpr hc0).map C
    · right
      have hBi : B.degreeOf i = 0 := by omega
      have hBdeg : ∀ j : Fin 4, B.degreeOf j = 0 := fun j =>
        if hji : j = i then hji ▸ hBi else (hdne j hji).2
      have hBC : B = C (B.coeff 0) := eq_C_of_degreeOf_eq_zero hBdeg
      have hc0 : B.coeff 0 ≠ 0 := fun h => hB0 (by rw [hBC, h, map_zero])
      rw [hBC]
      exact (isUnit_iff_ne_zero.mpr hc0).map C

theorem degreeOf_three_eq_one_of_irreducible_X3 {Q : MvPolynomial (Fin 4) ℂ} (hQ : Irreducible Q)
    (h0 : Q.degreeOf 0 = 0) (h1 : Q.degreeOf 1 = 0) (h2 : Q.degreeOf 2 = 0) :
    Q.degreeOf 3 = 1 := by
  obtain ⟨c, α, hc, rfl⟩ := exists_C_mul_X3_sub_C_of_irreducible hQ h0 h1 h2
  have hne : (X 3 - C α : MvPolynomial (Fin 4) ℂ) ≠ 0 := (irreducible_X_sub_C 3 α).ne_zero
  rw [degreeOf_mul_eq (C_ne_zero.mpr hc) hne, degreeOf_C, zero_add, degreeOf_X_sub_C_same]

theorem dW_X3_sub_C (γ α : ℂ) :
    dW γ (X 3 - C α : MvPolynomial (Fin 4) ℂ) = -(C γ * X 3) := by
  have hC : dW γ (C α : MvPolynomial (Fin 4) ℂ) = 0 := by
    rw [← MvPolynomial.algebraMap_eq]
    exact Derivation.map_algebraMap _ _
  rw [map_sub, dW_X3, hC, sub_zero]

/-- **Sharp jet-order bound for linear `X₃`-factors:** for `γ ≠ 0` and any point `x` with
`x 3 ≠ 0`, `jetOrder γ x T (X 3 - C α) ≤ 1`. -/
theorem jetOrder_X3_sub_C_le_one {γ : ℂ} (hγ : γ ≠ 0) {x : Fin 4 → ℂ} (hx : x 3 ≠ 0)
    (T : ℕ) (α : ℂ) :
    jetOrder γ x T (X 3 - C α) ≤ 1 := by
  refine jetOrder_le_of_eval_ne_zero (t := 1) ?_
  rw [Function.iterate_one, dW_X3_sub_C]
  simp only [map_neg, map_mul, eval_C, eval_X, neg_ne_zero]
  exact mul_ne_zero hγ hx

/-- **Case A (`ℂ[X₃]` irreducibles):** for `γ ≠ 0` and any point `x` with `x 3 ≠ 0`, every
irreducible `Q ∈ ℂ[X₃]` satisfies `jetOrder γ x T Q ≤ 1`. -/
theorem jetOrder_le_one_of_irreducible_X3 {γ : ℂ} (hγ : γ ≠ 0) {x : Fin 4 → ℂ} (hx : x 3 ≠ 0)
    (T : ℕ) {Q : MvPolynomial (Fin 4) ℂ} (hQ : Irreducible Q)
    (h0 : Q.degreeOf 0 = 0) (h1 : Q.degreeOf 1 = 0) (h2 : Q.degreeOf 2 = 0) :
    jetOrder γ x T Q ≤ 1 := by
  obtain ⟨c, α, hc, rfl⟩ := exists_C_mul_X3_sub_C_of_irreducible hQ h0 h1 h2
  have hmul := jetOrder_mul_le γ x T (C c) (X 3 - C α)
  rw [jetOrder_of_isUnit_eq_zero γ x T ((isUnit_iff_ne_zero.mpr hc).map C), zero_add] at hmul
  exact hmul.trans (jetOrder_X3_sub_C_le_one hγ hx T α)

theorem gridJetSum_le_sq_of_irreducible_X3 {a b γ τ : ℂ} (hγ : γ ≠ 0) (T S : ℕ)
    {Q : MvPolynomial (Fin 4) ℂ} (hQ : Irreducible Q)
    (h0 : Q.degreeOf 0 = 0) (h1 : Q.degreeOf 1 = 0) (h2 : Q.degreeOf 2 = 0) :
    gridJetSum a b γ τ T S Q ≤ S ^ 2 := by
  unfold gridJetSum
  calc ∑ k₁ ∈ Finset.range S, ∑ k₂ ∈ Finset.range S,
          jetOrder γ (gridPoint a b γ τ k₁ k₂) T Q
      ≤ ∑ _k₁ ∈ Finset.range S, ∑ _k₂ ∈ Finset.range S, 1 :=
        Finset.sum_le_sum fun k₁ _ => Finset.sum_le_sum fun k₂ _ =>
          jetOrder_le_one_of_irreducible_X3 hγ (by simp [gridPoint, Complex.exp_ne_zero]) T hQ h0 h1 h2
    _ = S ^ 2 := by simp [sq]

/-- Any associate of `X₃` never vanishes on the torus `𝔾_a × 𝔾_m³`, hence has `gridJetSum = 0`. -/
theorem gridJetSum_eq_zero_of_associated_X3 (a b γ τ : ℂ) (T S : ℕ)
    {Q : MvPolynomial (Fin 4) ℂ} (h : Associated (X 3 : MvPolynomial (Fin 4) ℂ) Q) :
    gridJetSum a b γ τ T S Q = 0 := by
  rw [← gridJetSum_of_associated a b γ τ T S h]
  unfold gridJetSum
  refine Finset.sum_eq_zero fun k₁ _ => Finset.sum_eq_zero fun k₂ _ => ?_
  exact jetOrder_eq_zero_of_eval_ne_zero (by simp [gridPoint, Complex.exp_ne_zero])

/-- **Case A weighted closure:** every irreducible `Q ∈ ℂ[X₃]` unconditionally satisfies the
strict weighted multiplicity inequality as soon as `4 * (D₁ + 1) < T` and `0 < S`. -/
theorem weighted_gridJetSum_lt_of_irreducible_X3 {a b γ τ : ℂ} (hγ : γ ≠ 0) {D₀ D₁ T S : ℕ}
    (hT : 4 * (D₁ + 1) < T) (hS : 0 < S) {Q : MvPolynomial (Fin 4) ℂ} (hQ : Irreducible Q)
    (h0 : Q.degreeOf 0 = 0) (h1 : Q.degreeOf 1 = 0) (h2 : Q.degreeOf 2 = 0) :
    4 * (D₀ + 1) * (D₁ + 1) * gridJetSum a b γ τ T S Q <
      polyDegWeight D₀ D₁ Q * (T * S ^ 2) := by
  have h3 : Q.degreeOf 3 = 1 := degreeOf_three_eq_one_of_irreducible_X3 hQ h0 h1 h2
  have hw : polyDegWeight D₀ D₁ Q = D₀ + 1 := by
    simp [polyDegWeight, h0, h1, h2, h3]
  have hgrid : gridJetSum a b γ τ T S Q ≤ S ^ 2 :=
    gridJetSum_le_sq_of_irreducible_X3 hγ T S hQ h0 h1 h2
  have hS2 : 0 < S ^ 2 := by positivity
  rw [hw]
  calc 4 * (D₀ + 1) * (D₁ + 1) * gridJetSum a b γ τ T S Q
      ≤ 4 * (D₀ + 1) * (D₁ + 1) * S ^ 2 := Nat.mul_le_mul_left _ hgrid
    _ = (D₀ + 1) * ((4 * (D₁ + 1)) * S ^ 2) := by ring
    _ < (D₀ + 1) * (T * S ^ 2) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hT hS2) (Nat.succ_pos D₀)

/-! ### 3b. General `X₀`-free `gridJetSum` bound via Vandermonde decoupling and 2D Tijdeman -/

/-- **Pointwise Vandermonde jet-order bound for `X₀`-free polynomials.** If `Q.degreeOf 0 = 0`,
`γ ≠ 0`, `x 3 ≠ 0`, and some `X₃`-coefficient `coeffX3 j Q` does not vanish at `x`, then
`jetOrder γ x T Q ≤ Q.degreeOf 3`. -/
theorem jetOrder_le_degreeOf_three_of_eval_coeffX3_ne_zero {γ : ℂ} (hγ : γ ≠ 0)
    {x : Fin 4 → ℂ} (hx : x 3 ≠ 0) (T : ℕ) {Q : MvPolynomial (Fin 4) ℂ}
    (h0 : Q.degreeOf 0 = 0) {j : ℕ} (hj : eval x (coeffX3 j Q) ≠ 0) :
    jetOrder γ x T Q ≤ Q.degreeOf 3 := by
  by_contra hlt
  push Not at hlt
  apply hj
  exact eval_coeffX3_eq_zero_of_iterate_dW hγ h0 le_rfl (T := Q.degreeOf 3 + 1) le_rfl hx
    (fun t ht => eval_iterate_dW_eq_zero_of_lt_jetOrder (lt_of_lt_of_le ht hlt)) j

/-- Every nonzero polynomial has a nonzero `X₃`-coefficient `coeffX3 j Q` with `j ≤ Q.degreeOf 3`. -/
theorem exists_coeffX3_ne_zero {Q : MvPolynomial (Fin 4) ℂ} (hQ : Q ≠ 0) :
    ∃ j ≤ Q.degreeOf 3, coeffX3 j Q ≠ 0 := by
  by_contra hall
  push Not at hall
  apply hQ
  rw [eq_sum_coeffX3_mul_X_pow (D := Q.degreeOf 3) le_rfl]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [hall j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), zero_mul]

/-- Evaluation of a polynomial depending only on `(X₁, X₂)` at `gridPoint a b γ τ k₁ k₂` as a
2D exponential sum in `ζ = k₁ + k₂ τ`. -/
theorem eval_gridPoint_eq_expSum {a b γ τ : ℂ} {D₁ D₂ : ℕ} {R : MvPolynomial (Fin 4) ℂ}
    (h0 : R.degreeOf 0 = 0) (h1 : R.degreeOf 1 ≤ D₁) (h2 : R.degreeOf 2 ≤ D₂)
    (h3 : R.degreeOf 3 = 0) (k₁ k₂ : ℕ) :
    eval (gridPoint a b γ τ k₁ k₂) R =
      ∑ x : Fin (D₁ + 1) × Fin (D₂ + 1),
        R.coeff (expo 0 (x.1 : ℕ) (x.2 : ℕ) 0) *
          Complex.exp ((a * ((x.1 : ℕ) : ℂ) + b * ((x.2 : ℕ) : ℂ)) *
            ((k₁ : ℂ) + (k₂ : ℂ) * τ)) := by
  rw [eval_eq_sum_box (D₀ := 0) (D₁ := D₁) (D₂ := D₂) (D₃ := 0) h0.le h1 h2 h3.le]
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one]
  rw [Fintype.sum_prod_type, Finset.sum_range]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [gridPoint, Matrix.cons_val_one, Matrix.cons_val]
  congr 1
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  ring

/-- **Anisotropic 2D Tijdeman zero-count bound on `range S × range S`.** Any nonzero polynomial
`R ∈ ℂ[X₁, X₂]` of degrees `≤ (D₁, D₂)` vanishes on at most
`(5/2)(D₁+1)(D₂+1) + 9 S (1+‖τ‖) (D₁ ‖a‖ + D₂ ‖b‖)` lattice points in `range S × range S`. -/
theorem card_grid_zeros_le_tijdeman_aniso {a b γ τ : ℂ}
    (hab : LinearIndependent ℚ ![a, b]) (hτ : ¬ ∃ q : ℚ, τ = (q : ℂ))
    {D₁ D₂ S : ℕ} {R : MvPolynomial (Fin 4) ℂ} (hR : R ≠ 0)
    (h0 : R.degreeOf 0 = 0) (h1 : R.degreeOf 1 ≤ D₁) (h2 : R.degreeOf 2 ≤ D₂)
    (h3 : R.degreeOf 3 = 0) :
    ((((Finset.range S ×ˢ Finset.range S).filter fun k =>
        eval (gridPoint a b γ τ k.1 k.2) R = 0).card : ℕ) : ℝ) ≤
      (5 / 2 : ℝ) * ((D₁ : ℝ) + 1) * ((D₂ : ℝ) + 1) +
        9 * (S : ℝ) * (1 + ‖τ‖) * ((D₁ : ℝ) * ‖a‖ + (D₂ : ℝ) * ‖b‖) := by
  classical
  let ω : Fin (D₁ + 1) × Fin (D₂ + 1) → ℂ :=
    fun x => a * ((x.1 : ℕ) : ℂ) + b * ((x.2 : ℕ) : ℂ)
  let Qp : Fin (D₁ + 1) × Fin (D₂ + 1) → Polynomial ℂ :=
    fun x => Polynomial.C (R.coeff (expo 0 (x.1 : ℕ) (x.2 : ℕ) 0))
  have hωinj : ∀ x ∈ (Finset.univ : Finset (Fin (D₁ + 1) × Fin (D₂ + 1))),
      ∀ y ∈ (Finset.univ : Finset (Fin (D₁ + 1) × Fin (D₂ + 1))), ω x = ω y → x = y := by
    intro x _ y _ h
    obtain ⟨hl, hm⟩ := freq_injective hab h
    exact Prod.ext (Fin.ext hl) (Fin.ext hm)
  have hne : ∃ z : ℂ, (∑ x, (Qp x).eval z * Complex.exp (ω x * z)) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hR
    refine eq_zero_of_box_coeff_eq_zero h0.le h1 h2 h3.le ?_
    intro i hi l hl m hm j hj
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    have hcoeff := expPoly_eq_zero_forall_imp Finset.univ Qp ω hωinj hall
      (⟨l, by omega⟩, ⟨m, by omega⟩) (Finset.mem_univ _)
    simpa [Qp] using hcoeff
  let Bad : Finset (ℕ × ℕ) :=
    (Finset.range S ×ˢ Finset.range S).filter fun k => eval (gridPoint a b γ τ k.1 k.2) R = 0
  let Z : Finset ℂ := Bad.image fun k => (k.1 : ℂ) + (k.2 : ℂ) * τ
  have hZcard : Z.card = Bad.card := by
    refine Finset.card_image_of_injOn fun k _ k' _ h => ?_
    obtain ⟨h1', h2'⟩ := latticePoint_injective hτ h
    exact Prod.ext h1' h2'
  have hZnorm : ∀ z ∈ Z, ‖z‖ ≤ (S : ℝ) * (1 + ‖τ‖) := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
    have hk' := (Finset.mem_filter.mp hk).1
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hk'
    exact norm_latticePoint_le hk'.1 hk'.2
  have hZzero : ∀ z ∈ Z, (∑ x, (Qp x).eval z * Complex.exp (ω x * z)) = 0 := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
    have hvan := (Finset.mem_filter.mp hk).2
    rw [eval_gridPoint_eq_expSum h0 h1 h2 h3] at hvan
    simpa [Qp, ω] using hvan
  have hω : ∀ x, ‖ω x‖ ≤ (D₁ : ℝ) * ‖a‖ + (D₂ : ℝ) * ‖b‖ := by
    intro x
    have hx1 : ((x.1 : ℕ) : ℝ) ≤ D₁ := by exact_mod_cast Nat.lt_succ_iff.mp x.1.2
    have hx2 : ((x.2 : ℕ) : ℝ) ≤ D₂ := by exact_mod_cast Nat.lt_succ_iff.mp x.2.2
    calc ‖ω x‖ ≤ ‖a * ((x.1 : ℕ) : ℂ)‖ + ‖b * ((x.2 : ℕ) : ℂ)‖ := norm_add_le _ _
      _ = ‖a‖ * ((x.1 : ℕ) : ℝ) + ‖b‖ * ((x.2 : ℕ) : ℝ) := by
          rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      _ ≤ ‖a‖ * (D₁ : ℝ) + ‖b‖ * (D₂ : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left hx1 (norm_nonneg a))
            (mul_le_mul_of_nonneg_left hx2 (norm_nonneg b))
      _ = (D₁ : ℝ) * ‖a‖ + (D₂ : ℝ) * ‖b‖ := by ring
  have hr : (0 : ℝ) ≤ (S : ℝ) * (1 + ‖τ‖) := by positivity
  have hΩ : (0 : ℝ) ≤ (D₁ : ℝ) * ‖a‖ + (D₂ : ℝ) * ‖b‖ := by positivity
  have h1' := tijdeman_fintype_simple_zero_count_bound Qp ω (fun _ => 0)
    (fun x => by simp [Qp]) hne hr hω Z hZnorm hZzero
  have h2' := rat_bound_of_log_bound hr hΩ h1'
  have hsum : ((∑ _i : Fin (D₁ + 1) × Fin (D₂ + 1), (0 + 1) : ℕ) : ℝ) =
      ((D₁ : ℝ) + 1) * ((D₂ : ℝ) + 1) := by
    simp
  rw [hsum, hZcard] at h2'
  linarith

/-- **Symmetric 2D Tijdeman zero-count bound on `range S × range S`.** -/
theorem card_grid_zeros_le_tijdeman {a b γ τ : ℂ}
    (hab : LinearIndependent ℚ ![a, b]) (hτ : ¬ ∃ q : ℚ, τ = (q : ℂ))
    {D₁ S : ℕ} {R : MvPolynomial (Fin 4) ℂ} (hR : R ≠ 0)
    (h0 : R.degreeOf 0 = 0) (h1 : R.degreeOf 1 ≤ D₁) (h2 : R.degreeOf 2 ≤ D₁)
    (h3 : R.degreeOf 3 = 0) :
    ((((Finset.range S ×ˢ Finset.range S).filter fun k =>
        eval (gridPoint a b γ τ k.1 k.2) R = 0).card : ℕ) : ℝ) ≤
      (5 / 2 : ℝ) * ((D₁ : ℝ) + 1) ^ 2 +
        9 * (S : ℝ) * (1 + ‖τ‖) * (D₁ : ℝ) * (‖a‖ + ‖b‖) := by
  have h := card_grid_zeros_le_tijdeman_aniso (γ := γ) (S := S) hab hτ hR h0 h1 h2 h3
  nlinarith

/-- **General `X₀`-free `gridJetSum` bound** (holds for EVERY nonzero `Q` with `Q.degreeOf 0 = 0`,
irreducible or reducible):
`gridJetSum a b γ τ T S Q ≤ T * ((5/2)(D₁+1)² + 9 S (1+‖τ‖) D₁ (‖a‖+‖b‖)) + D₃ S²`. -/
theorem gridJetSum_torus_le {a b γ τ : ℂ}
    (hab : LinearIndependent ℚ ![a, b]) (hγ : γ ≠ 0) (hτ : ¬ ∃ q : ℚ, τ = (q : ℂ))
    {D₁ D₃ T S : ℕ} {Q : MvPolynomial (Fin 4) ℂ} (hQ : Q ≠ 0)
    (h0 : Q.degreeOf 0 = 0) (h1 : Q.degreeOf 1 ≤ D₁) (h2 : Q.degreeOf 2 ≤ D₁)
    (h3 : Q.degreeOf 3 ≤ D₃) :
    (gridJetSum a b γ τ T S Q : ℝ) ≤
      (T : ℝ) * ((5 / 2 : ℝ) * ((D₁ : ℝ) + 1) ^ 2 +
        9 * (S : ℝ) * (1 + ‖τ‖) * (D₁ : ℝ) * (‖a‖ + ‖b‖)) +
        (D₃ : ℝ) * (S : ℝ) ^ 2 := by
  classical
  obtain ⟨j₀, -, hj₀⟩ := exists_coeffX3_ne_zero hQ
  let R : MvPolynomial (Fin 4) ℂ := coeffX3 j₀ Q
  let G : Finset (ℕ × ℕ) := Finset.range S ×ˢ Finset.range S
  let Bad : Finset (ℕ × ℕ) := G.filter fun k => eval (gridPoint a b γ τ k.1 k.2) R = 0
  let Good : Finset (ℕ × ℕ) := G.filter fun k => eval (gridPoint a b γ τ k.1 k.2) R ≠ 0
  have hsplit : gridJetSum a b γ τ T S Q =
      (∑ k ∈ Bad, jetOrder γ (gridPoint a b γ τ k.1 k.2) T Q) +
        (∑ k ∈ Good, jetOrder γ (gridPoint a b γ τ k.1 k.2) T Q) := by
    unfold gridJetSum
    rw [← Finset.sum_product']
    exact (Finset.sum_filter_add_sum_filter_not G
      (fun k => eval (gridPoint a b γ τ k.1 k.2) R = 0)
      (fun k => jetOrder γ (gridPoint a b γ τ k.1 k.2) T Q)).symm
  have hBad_sum : ∑ k ∈ Bad, jetOrder γ (gridPoint a b γ τ k.1 k.2) T Q ≤ T * Bad.card := by
    calc ∑ k ∈ Bad, jetOrder γ (gridPoint a b γ τ k.1 k.2) T Q
        ≤ ∑ _k ∈ Bad, T := Finset.sum_le_sum fun _ _ => jetOrder_le _ _ _ _
      _ = Bad.card * T := by simp
      _ = T * Bad.card := Nat.mul_comm _ _
  have hGood_sum : ∑ k ∈ Good, jetOrder γ (gridPoint a b γ τ k.1 k.2) T Q ≤ D₃ * S ^ 2 := by
    have hcard : Good.card ≤ S ^ 2 := by
      calc Good.card ≤ G.card := Finset.card_filter_le _ _
        _ = S ^ 2 := by simp [G, sq]
    calc ∑ k ∈ Good, jetOrder γ (gridPoint a b γ τ k.1 k.2) T Q
        ≤ ∑ _k ∈ Good, D₃ := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hne : eval (gridPoint a b γ τ k.1 k.2) (coeffX3 j₀ Q) ≠ 0 :=
            (Finset.mem_filter.mp hk).2
          exact (jetOrder_le_degreeOf_three_of_eval_coeffX3_ne_zero hγ
            (by simp [gridPoint, Complex.exp_ne_zero]) T h0 hne).trans h3
      _ = Good.card * D₃ := by simp
      _ ≤ S ^ 2 * D₃ := Nat.mul_le_mul_right _ hcard
      _ = D₃ * S ^ 2 := Nat.mul_comm _ _
  have hBad_card : (Bad.card : ℝ) ≤
      (5 / 2 : ℝ) * ((D₁ : ℝ) + 1) ^ 2 +
        9 * (S : ℝ) * (1 + ‖τ‖) * (D₁ : ℝ) * (‖a‖ + ‖b‖) :=
    card_grid_zeros_le_tijdeman hab hτ hj₀
      (Nat.le_zero.mp (h0 ▸ degreeOf_coeffX3_le j₀ Q 0))
      ((degreeOf_coeffX3_le j₀ Q 1).trans h1)
      ((degreeOf_coeffX3_le j₀ Q 2).trans h2)
      (degreeOf_three_coeffX3 j₀ Q)
  have hnat : gridJetSum a b γ τ T S Q ≤ T * Bad.card + D₃ * S ^ 2 := by
    rw [hsplit]
    exact Nat.add_le_add hBad_sum hGood_sum
  have hreal : (gridJetSum a b γ τ T S Q : ℝ) ≤ (T : ℝ) * (Bad.card : ℝ) + (D₃ : ℝ) * (S : ℝ) ^ 2 := by
    exact_mod_cast hnat
  have hT0 : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  nlinarith

/-- **Half-budget torus closure (`2 * gridJetSum < T * S²`).** Under the quarter-grid Tijdeman
condition and `4 * D₃ < T`, EVERY nonzero `X₀`-free polynomial uses strictly less than half of
the total grid multiplicity budget `T * S²`. -/
theorem two_mul_gridJetSum_torus_lt {a b γ τ : ℂ}
    (hab : LinearIndependent ℚ ![a, b]) (hγ : γ ≠ 0) (hτ : ¬ ∃ q : ℚ, τ = (q : ℂ))
    {D₁ D₃ T S : ℕ} (hSpos : 0 < S) (hT : 4 * D₃ < T)
    (hS : 4 * ((5 / 2 : ℝ) * ((D₁ : ℝ) + 1) ^ 2 +
      9 * (S : ℝ) * (1 + ‖τ‖) * (D₁ : ℝ) * (‖a‖ + ‖b‖)) < (S : ℝ) ^ 2)
    {Q : MvPolynomial (Fin 4) ℂ} (hQ : Q ≠ 0)
    (h0 : Q.degreeOf 0 = 0) (h1 : Q.degreeOf 1 ≤ D₁) (h2 : Q.degreeOf 2 ≤ D₁)
    (h3 : Q.degreeOf 3 ≤ D₃) :
    2 * gridJetSum a b γ τ T S Q < T * S ^ 2 := by
  have hle := gridJetSum_torus_le (T := T) (S := S) hab hγ hτ hQ h0 h1 h2 h3
  have hT_real : 4 * (D₃ : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hS_pos_real : (0 : ℝ) < (S : ℝ) ^ 2 := by
    have : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hSpos
    positivity
  have hT_pos_real : (0 : ℝ) < (T : ℝ) := by
    have : (0 : ℝ) ≤ 4 * (D₃ : ℝ) := by positivity
    linarith
  have h4 : 4 * (gridJetSum a b γ τ T S Q : ℝ) < 2 * ((T : ℝ) * (S : ℝ) ^ 2) := by
    nlinarith
  have h2 : (2 * gridJetSum a b γ τ T S Q : ℝ) < ((T * S ^ 2 : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast h2

/-- The quarter-grid Tijdeman condition holds as soon as `C * (D₁ + 1) ≤ S`, with a constant
`C ≥ 1` depending only on `a, b, τ`. -/
theorem exists_quarter_grid_constant (a b τ : ℂ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ D₁ S : ℕ, C * (D₁ + 1) ≤ S →
      4 * ((5 / 2 : ℝ) * ((D₁ : ℝ) + 1) ^ 2 +
        9 * (S : ℝ) * (1 + ‖τ‖) * (D₁ : ℝ) * (‖a‖ + ‖b‖)) < (S : ℝ) ^ 2 := by
  obtain ⟨K, hK⟩ := exists_nat_ge (9 * (1 + ‖τ‖) * (‖a‖ + ‖b‖))
  refine ⟨4 * K + 12, by omega, fun D₁ S hS => ?_⟩
  have hS' : ((4 * (K : ℝ) + 12)) * ((D₁ : ℝ) + 1) ≤ (S : ℝ) := by exact_mod_cast hS
  have hD : (0 : ℝ) ≤ (D₁ : ℝ) := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg _
  have h1 : 9 * (S : ℝ) * (1 + ‖τ‖) * (D₁ : ℝ) * (‖a‖ + ‖b‖) ≤ (K : ℝ) * ((S : ℝ) * (D₁ : ℝ)) := by
    have h : 9 * (S : ℝ) * (1 + ‖τ‖) * (D₁ : ℝ) * (‖a‖ + ‖b‖) =
        (9 * (1 + ‖τ‖) * (‖a‖ + ‖b‖)) * ((S : ℝ) * (D₁ : ℝ)) := by ring
    rw [h]
    exact mul_le_mul_of_nonneg_right hK (mul_nonneg hS0 hD)
  have h2 : (S : ℝ) * ((4 * (K : ℝ) + 12) * ((D₁ : ℝ) + 1)) ≤ (S : ℝ) * (S : ℝ) :=
    mul_le_mul_of_nonneg_left hS' hS0
  have h3 : (D₁ : ℝ) + 1 ≤ (S : ℝ) := by nlinarith
  have h4 : ((D₁ : ℝ) + 1) * ((D₁ : ℝ) + 1) ≤ (S : ℝ) * ((D₁ : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right h3 (by linarith)
  have h5 : (0 : ℝ) ≤ (K : ℝ) * (S : ℝ) := mul_nonneg hK0 hS0
  nlinarith

theorem scale_T_quarter_bound {N : ℕ} (hN : 2 ≤ N) : 4 * (N ^ 7 + 1) ≤ N ^ 18 := by
  have h1 : 1 ≤ N ^ 7 := Nat.one_le_pow 7 N (by omega)
  have h2 : 8 ≤ N ^ 3 := by
    have : 2 ^ 3 ≤ N ^ 3 := Nat.pow_le_pow_left hN 3
    norm_num at this
    exact this
  calc 4 * (N ^ 7 + 1) ≤ 4 * (2 * N ^ 7) := Nat.mul_le_mul_left _ (by omega)
    _ = 8 * N ^ 7 := by ring
    _ ≤ N ^ 3 * N ^ 7 := Nat.mul_le_mul_right _ h2
    _ = N ^ 10 := by ring
    _ ≤ N ^ 18 := Nat.pow_le_pow_right (by omega) (by norm_num)

/-- **On-scale half-budget torus closure:** on `(N^7, N^18, N^11)` for all large `N`, EVERY
nonzero `X₀`-free polynomial uses strictly less than half of `N^18 * (N^11)^2`. -/
theorem two_mul_gridJetSum_torus_lt_onScale {a b γ τ : ℂ}
    (hab : LinearIndependent ℚ ![a, b]) (hγ : γ ≠ 0) (hτ : ¬ ∃ q : ℚ, τ = (q : ℂ)) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ Q : MvPolynomial (Fin 4) ℂ,
      Q ≠ 0 → Q.degreeOf 0 = 0 → Q.degreeOf 1 ≤ N ^ 7 → Q.degreeOf 2 ≤ N ^ 7 →
      Q.degreeOf 3 ≤ N ^ 7 →
      2 * gridJetSum a b γ τ (N ^ 18) (N ^ 11) Q < N ^ 18 * (N ^ 11) ^ 2 := by
  obtain ⟨C, hC1, hC⟩ := exists_quarter_grid_constant a b τ
  refine ⟨2 * C, fun N hN Q hQ h0 h1 h2 h3 => ?_⟩
  have hN2 : 2 ≤ N := by omega
  have hSpos : 0 < N ^ 11 := Nat.pow_pos (by omega)
  have hT4 : 4 * (N ^ 7) < N ^ 18 := by
    have := scale_T_quarter_bound hN2
    omega
  exact two_mul_gridJetSum_torus_lt hab hγ hτ hSpos hT4
    (hC _ _ (scale_S_bound hN)) hQ h0 h1 h2 h3

/-! ### 3c. Torus stripping (`P = u · P_torus · P_posX0`) and reduction to single irreducible
`1 ≤ Q.degreeOf 0` polynomials -/

/-- **Torus-Stripped Irreducible Reduction (explicit predicate-free contrapositive).**
Under `LinearIndependent ℚ ![a, b]`, `γ ≠ 0`, `τ ∉ ℚ`, the quarter-grid Tijdeman bound on `S > 0`,
and `4 * D₁ < T`: if `P ≠ 0` lies in the `(D₀, D₁, D₁, D₁)` box and vanishes to order `T` on
`range S × range S`, then stripping all `deg₀ = 0` factors leaves `P_posX0` carrying strictly more
than half of `T * S²`, and weighted pigeonhole isolates a SINGLE irreducible factor `Q ∣ P` with
`1 ≤ Q.degreeOf 0 ≤ D₀`, `Q.degreeOf 1, 2, 3 ≤ D₁`, `IsRelPrime Q (dW γ Q)`, and
`polyDegWeight D₀ D₁ Q * (T * S ^ 2) < 8 * (D₀ + 1) * (D₁ + 1) * gridJetSum a b γ τ T S Q`. -/
theorem exists_posX0_irreducible_factor_weighted_jet_gt {a b γ τ : ℂ}
    (hab : LinearIndependent ℚ ![a, b]) (hγ : γ ≠ 0) (hτ : ¬ ∃ q : ℚ, τ = (q : ℂ))
    {D₀ D₁ T S : ℕ} (hSpos : 0 < S) (hT : 4 * D₁ < T)
    (hS : 4 * ((5 / 2 : ℝ) * ((D₁ : ℝ) + 1) ^ 2 +
      9 * (S : ℝ) * (1 + ‖τ‖) * (D₁ : ℝ) * (‖a‖ + ‖b‖)) < (S : ℝ) ^ 2)
    {P : MvPolynomial (Fin 4) ℂ} (hP : P ≠ 0)
    (h0 : P.degreeOf 0 ≤ D₀) (h1 : P.degreeOf 1 ≤ D₁) (h2 : P.degreeOf 2 ≤ D₁)
    (h3 : P.degreeOf 3 ≤ D₁)
    (hvan : ∀ t < T, ∀ k₁ < S, ∀ k₂ < S,
      eval (gridPoint a b γ τ k₁ k₂) ((⇑(dW γ))^[t] P) = 0) :
    ∃ Q : MvPolynomial (Fin 4) ℂ, Irreducible Q ∧ Q ∣ P ∧
      1 ≤ Q.degreeOf 0 ∧ Q.degreeOf 0 ≤ D₀ ∧
      Q.degreeOf 1 ≤ D₁ ∧ Q.degreeOf 2 ≤ D₁ ∧ Q.degreeOf 3 ≤ D₁ ∧
      IsRelPrime Q (dW γ Q) ∧
      polyDegWeight D₀ D₁ Q * (T * S ^ 2) <
        8 * (D₀ + 1) * (D₁ + 1) * gridJetSum a b γ τ T S Q := by
  classical
  set F := UniqueFactorizationMonoid.factors P
  let F_torus : Multiset (MvPolynomial (Fin 4) ℂ) := F.filter fun Q => Q.degreeOf 0 = 0
  let F_pos : Multiset (MvPolynomial (Fin 4) ℂ) := F.filter fun Q => ¬ Q.degreeOf 0 = 0
  have hF_split : F_torus + F_pos = F := Multiset.filter_add_not (fun Q => Q.degreeOf 0 = 0) F
  have hF_ne : ∀ Q ∈ F, Q ≠ 0 :=
    fun Q hQ => (UniqueFactorizationMonoid.irreducible_of_factor Q hQ).ne_zero
  have hFt_ne : ∀ Q ∈ F_torus, Q ≠ 0 := fun Q hQ => hF_ne Q (Multiset.mem_of_mem_filter hQ)
  have hFp_ne : ∀ Q ∈ F_pos, Q ≠ 0 := fun Q hQ => hF_ne Q (Multiset.mem_of_mem_filter hQ)
  let P_torus : MvPolynomial (Fin 4) ℂ := F_torus.prod
  let P_pos : MvPolynomial (Fin 4) ℂ := F_pos.prod
  have hPt_ne : P_torus ≠ 0 := multisetProd_ne_zero hFt_ne
  have hPp_ne : P_pos ≠ 0 := multisetProd_ne_zero hFp_ne
  have hprod_eq : P_torus * P_pos = F.prod := by
    dsimp only [P_torus, P_pos]
    rw [← Multiset.prod_add, hF_split]
  have hAssoc : Associated (P_torus * P_pos) P := by
    rw [hprod_eq]
    exact UniqueFactorizationMonoid.factors_prod hP
  have hPt_deg0 : P_torus.degreeOf 0 = 0 := by
    rw [degreeOf_multisetProd hFt_ne 0]
    refine Multiset.sum_eq_zero fun d hd => ?_
    obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.mp hd
    exact (Multiset.mem_filter.mp hQ).2
  have hdeg_le : ∀ i : Fin 4, P_torus.degreeOf i + P_pos.degreeOf i = P.degreeOf i := by
    intro i
    rw [← degreeOf_mul_eq hPt_ne hPp_ne]
    exact degreeOf_eq_of_associated hAssoc i
  have hPt_deg1 : P_torus.degreeOf 1 ≤ D₁ := by have := hdeg_le 1; omega
  have hPt_deg2 : P_torus.degreeOf 2 ≤ D₁ := by have := hdeg_le 2; omega
  have hPt_deg3 : P_torus.degreeOf 3 ≤ D₁ := by have := hdeg_le 3; omega
  have htorus_lt : 2 * gridJetSum a b γ τ T S P_torus < T * S ^ 2 :=
    two_mul_gridJetSum_torus_lt hab hγ hτ hSpos hT hS hPt_ne hPt_deg0 hPt_deg1 hPt_deg2 hPt_deg3
  have hgridP : gridJetSum a b γ τ T S P = T * S ^ 2 :=
    (gridJetSum_eq_mul_sq_iff a b γ τ T S P).mpr hvan
  have hgrid_split : T * S ^ 2 ≤ gridJetSum a b γ τ T S P_torus + gridJetSum a b γ τ T S P_pos := by
    rw [← hgridP, ← gridJetSum_of_associated a b γ τ T S hAssoc]
    exact gridJetSum_mul_le a b γ τ T S P_torus P_pos
  have hpos_gt : T * S ^ 2 < 2 * gridJetSum a b γ τ T S P_pos := by omega
  have hpos_sum_gt : T * S ^ 2 < 2 * (F_pos.map (gridJetSum a b γ τ T S)).sum :=
    lt_of_lt_of_le hpos_gt (Nat.mul_le_mul_left 2 (gridJetSum_multisetProd_le a b γ τ T S F_pos))
  have hw_pos_lt : (F_pos.map (polyDegWeight D₀ D₁)).sum < 4 * (D₀ + 1) * (D₁ + 1) := by
    rw [← polyDegWeight_multisetProd hFp_ne D₀ D₁]
    have hPp_le : polyDegWeight D₀ D₁ P_pos ≤ polyDegWeight D₀ D₁ P := by
      rw [← polyDegWeight_eq_of_associated hAssoc D₀ D₁, polyDegWeight_mul hPt_ne hPp_ne]
      exact Nat.le_add_left _ _
    exact lt_of_le_of_lt hPp_le (polyDegWeight_lt_four_mul h0 h1 h2 h3)
  have hTpos : 0 < T := by omega
  have hTS_pos : 0 < T * S ^ 2 := Nat.mul_pos hTpos (by positivity)
  have hsum_lt :
      (F_pos.map (fun Q => polyDegWeight D₀ D₁ Q * (T * S ^ 2))).sum <
        (F_pos.map (fun Q => 8 * (D₀ + 1) * (D₁ + 1) * gridJetSum a b γ τ T S Q)).sum := by
    have hL : (F_pos.map (fun Q => polyDegWeight D₀ D₁ Q * (T * S ^ 2))).sum =
        (F_pos.map (polyDegWeight D₀ D₁)).sum * (T * S ^ 2) := by
      rw [Multiset.sum_map_mul_right]
    have hR : (F_pos.map (fun Q => 8 * (D₀ + 1) * (D₁ + 1) * gridJetSum a b γ τ T S Q)).sum =
        4 * (D₀ + 1) * (D₁ + 1) * (2 * (F_pos.map (gridJetSum a b γ τ T S)).sum) := by
      rw [Multiset.sum_map_mul_left]
      ring
    rw [hL, hR]
    calc (F_pos.map (polyDegWeight D₀ D₁)).sum * (T * S ^ 2)
        < 4 * (D₀ + 1) * (D₁ + 1) * (T * S ^ 2) := Nat.mul_lt_mul_of_pos_right hw_pos_lt hTS_pos
      _ < 4 * (D₀ + 1) * (D₁ + 1) * (2 * (F_pos.map (gridJetSum a b γ τ T S)).sum) :=
          Nat.mul_lt_mul_of_pos_left hpos_sum_gt (by positivity)
  obtain ⟨Q, hQmem, hQlt⟩ := exists_lt_of_multiset_sum_lt hsum_lt
  have hQF : Q ∈ F := Multiset.mem_of_mem_filter hQmem
  have hQne0 : Q.degreeOf 0 ≠ 0 := (Multiset.mem_filter.mp hQmem).2
  have hQirr : Irreducible Q := UniqueFactorizationMonoid.irreducible_of_factor Q hQF
  have hQpos : 1 ≤ Q.degreeOf 0 := by omega
  exact ⟨Q, hQirr, dvd_of_mem_factors hP hQF, hQpos,
    (degreeOf_le_of_mem_factors hP hQF 0).trans h0,
    (degreeOf_le_of_mem_factors hP hQF 1).trans h1,
    (degreeOf_le_of_mem_factors hP hQF 2).trans h2,
    (degreeOf_le_of_mem_factors hP hQF 3).trans h3,
    isRelPrime_dW_of_irreducible γ hQirr (by omega),
    hQlt⟩

/-- **Corollary (pure `deg₀`-weighted form):** the isolated irreducible `Q ∣ P` with `1 ≤ deg₀ Q`
satisfies `Q.degreeOf 0 * (T * S ^ 2) < 8 * (D₀ + 1) * gridJetSum a b γ τ T S Q`. -/
theorem exists_posX0_irreducible_factor_deg0_jet_gt {a b γ τ : ℂ}
    (hab : LinearIndependent ℚ ![a, b]) (hγ : γ ≠ 0) (hτ : ¬ ∃ q : ℚ, τ = (q : ℂ))
    {D₀ D₁ T S : ℕ} (hSpos : 0 < S) (hT : 4 * D₁ < T)
    (hS : 4 * ((5 / 2 : ℝ) * ((D₁ : ℝ) + 1) ^ 2 +
      9 * (S : ℝ) * (1 + ‖τ‖) * (D₁ : ℝ) * (‖a‖ + ‖b‖)) < (S : ℝ) ^ 2)
    {P : MvPolynomial (Fin 4) ℂ} (hP : P ≠ 0)
    (h0 : P.degreeOf 0 ≤ D₀) (h1 : P.degreeOf 1 ≤ D₁) (h2 : P.degreeOf 2 ≤ D₁)
    (h3 : P.degreeOf 3 ≤ D₁)
    (hvan : ∀ t < T, ∀ k₁ < S, ∀ k₂ < S,
      eval (gridPoint a b γ τ k₁ k₂) ((⇑(dW γ))^[t] P) = 0) :
    ∃ Q : MvPolynomial (Fin 4) ℂ, Irreducible Q ∧ Q ∣ P ∧
      1 ≤ Q.degreeOf 0 ∧ Q.degreeOf 0 ≤ D₀ ∧
      Q.degreeOf 1 ≤ D₁ ∧ Q.degreeOf 2 ≤ D₁ ∧ Q.degreeOf 3 ≤ D₁ ∧
      IsRelPrime Q (dW γ Q) ∧
      Q.degreeOf 0 * (T * S ^ 2) < 8 * (D₀ + 1) * gridJetSum a b γ τ T S Q := by
  obtain ⟨Q, hQirr, hQdvd, hQpos, hQ0, hQ1, hQ2, hQ3, hQrp, hQlt⟩ :=
    exists_posX0_irreducible_factor_weighted_jet_gt hab hγ hτ hSpos hT hS hP h0 h1 h2 h3 hvan
  have h1 : (D₁ + 1) * (Q.degreeOf 0 * (T * S ^ 2)) <
      (D₁ + 1) * (8 * (D₀ + 1) * gridJetSum a b γ τ T S Q) := by
    have hle : (D₁ + 1) * Q.degreeOf 0 ≤ polyDegWeight D₀ D₁ Q := Nat.le_add_right _ _
    calc (D₁ + 1) * (Q.degreeOf 0 * (T * S ^ 2))
        = ((D₁ + 1) * Q.degreeOf 0) * (T * S ^ 2) := by ring
      _ ≤ polyDegWeight D₀ D₁ Q * (T * S ^ 2) := Nat.mul_le_mul_right _ hle
      _ < 8 * (D₀ + 1) * (D₁ + 1) * gridJetSum a b γ τ T S Q := hQlt
      _ = (D₁ + 1) * (8 * (D₀ + 1) * gridJetSum a b γ τ T S Q) := by ring
  exact ⟨Q, hQirr, hQdvd, hQpos, hQ0, hQ1, hQ2, hQ3, hQrp,
    Nat.lt_of_mul_lt_mul_left h1⟩

/-- **Torus-Stripped Irreducible Reduction (explicit predicate-free sufficiency form).**
To prove every polynomial in the `(D₀, D₁, D₁, D₁)` box vanishing to order `T` on
`range S × range S` is zero, it suffices to bound `gridJetSum` ONLY for irreducible polynomials
`Q` with `1 ≤ Q.degreeOf 0` and `IsRelPrime Q (dW γ Q)`. -/
theorem eq_zero_of_posX0_irreducible_weighted {a b γ τ : ℂ}
    (hab : LinearIndependent ℚ ![a, b]) (hγ : γ ≠ 0) (hτ : ¬ ∃ q : ℚ, τ = (q : ℂ))
    {D₀ D₁ T S : ℕ} (hSpos : 0 < S) (hT : 4 * D₁ < T)
    (hS : 4 * ((5 / 2 : ℝ) * ((D₁ : ℝ) + 1) ^ 2 +
      9 * (S : ℝ) * (1 + ‖τ‖) * (D₁ : ℝ) * (‖a‖ + ‖b‖)) < (S : ℝ) ^ 2)
    (hirr : ∀ Q : MvPolynomial (Fin 4) ℂ, Irreducible Q →
      1 ≤ Q.degreeOf 0 → Q.degreeOf 0 ≤ D₀ →
      Q.degreeOf 1 ≤ D₁ → Q.degreeOf 2 ≤ D₁ → Q.degreeOf 3 ≤ D₁ →
      IsRelPrime Q (dW γ Q) →
      8 * (D₀ + 1) * (D₁ + 1) * gridJetSum a b γ τ T S Q ≤
        polyDegWeight D₀ D₁ Q * (T * S ^ 2))
    {P : MvPolynomial (Fin 4) ℂ}
    (h0 : P.degreeOf 0 ≤ D₀) (h1 : P.degreeOf 1 ≤ D₁) (h2 : P.degreeOf 2 ≤ D₁)
    (h3 : P.degreeOf 3 ≤ D₁)
    (hvan : ∀ t < T, ∀ k₁ < S, ∀ k₂ < S,
      eval (gridPoint a b γ τ k₁ k₂) ((⇑(dW γ))^[t] P) = 0) :
    P = 0 := by
  by_contra hP
  obtain ⟨Q, hQirr, -, hQpos, hQ0, hQ1, hQ2, hQ3, hQrp, hQlt⟩ :=
    exists_posX0_irreducible_factor_weighted_jet_gt hab hγ hτ hSpos hT hS hP h0 h1 h2 h3 hvan
  have hle := hirr Q hQirr hQpos hQ0 hQ1 hQ2 hQ3 hQrp
  omega

/-- **Torus-Stripped Irreducible Reduction (`GaGm3ZeroEstimateAt` form).** -/
theorem gaGm3ZeroEstimateAt_of_posX0_irreducible_weighted {a b γ τ : ℂ}
    (hab : LinearIndependent ℚ ![a, b]) (hγ : γ ≠ 0) (hτ : ¬ ∃ q : ℚ, τ = (q : ℂ))
    {D₀ D₁ T S : ℕ} (hSpos : 0 < S) (hT : 4 * D₁ < T)
    (hS : 4 * ((5 / 2 : ℝ) * ((D₁ : ℝ) + 1) ^ 2 +
      9 * (S : ℝ) * (1 + ‖τ‖) * (D₁ : ℝ) * (‖a‖ + ‖b‖)) < (S : ℝ) ^ 2)
    (hirr : ∀ Q : MvPolynomial (Fin 4) ℂ, Irreducible Q →
      1 ≤ Q.degreeOf 0 → Q.degreeOf 0 ≤ D₀ →
      Q.degreeOf 1 ≤ D₁ → Q.degreeOf 2 ≤ D₁ → Q.degreeOf 3 ≤ D₁ →
      IsRelPrime Q (dW γ Q) →
      8 * (D₀ + 1) * (D₁ + 1) * gridJetSum a b γ τ T S Q ≤
        polyDegWeight D₀ D₁ Q * (T * S ^ 2)) :
    GaGm3ZeroEstimateAt a b γ τ D₀ D₁ T S :=
  fun _ h0 h1 h2 h3 hvan =>
    eq_zero_of_posX0_irreducible_weighted hab hγ hτ hSpos hT hS hirr h0 h1 h2 h3 hvan

/-- **Regime-form torus-stripped reduction (explicit predicate-free form):** there is one constant
`C ≥ 1` depending only on `(a, b, τ)` such that for all `(D₀, D₁, T, S)` with `C (D₁ + 1) ≤ S`
and `4 (D₁ + 1) ≤ T`, bounding `gridJetSum` on irreducible `1 ≤ deg₀ Q` polynomials with
`IsRelPrime Q (dW γ Q)` kills every vanishing polynomial in the box `(D₀, D₁, D₁, D₁)`. -/
theorem exists_const_eq_zero_of_posX0_irreducible_weighted {a b γ τ : ℂ}
    (hab : LinearIndependent ℚ ![a, b]) (hγ : γ ≠ 0) (hτ : ¬ ∃ q : ℚ, τ = (q : ℂ)) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ D₀ D₁ T S : ℕ, C * (D₁ + 1) ≤ S → 4 * (D₁ + 1) ≤ T →
      (∀ Q : MvPolynomial (Fin 4) ℂ, Irreducible Q →
        1 ≤ Q.degreeOf 0 → Q.degreeOf 0 ≤ D₀ →
        Q.degreeOf 1 ≤ D₁ → Q.degreeOf 2 ≤ D₁ → Q.degreeOf 3 ≤ D₁ →
        IsRelPrime Q (dW γ Q) →
        8 * (D₀ + 1) * (D₁ + 1) * gridJetSum a b γ τ T S Q ≤
          polyDegWeight D₀ D₁ Q * (T * S ^ 2)) →
      ∀ P : MvPolynomial (Fin 4) ℂ,
        P.degreeOf 0 ≤ D₀ → P.degreeOf 1 ≤ D₁ → P.degreeOf 2 ≤ D₁ → P.degreeOf 3 ≤ D₁ →
        (∀ t < T, ∀ k₁ < S, ∀ k₂ < S,
          eval (gridPoint a b γ τ k₁ k₂) ((⇑(dW γ))^[t] P) = 0) → P = 0 := by
  obtain ⟨C, hC1, hC⟩ := exists_quarter_grid_constant a b τ
  refine ⟨C, hC1, fun D₀ D₁ T S hS hT hirr P h0 h1 h2 h3 hvan => ?_⟩
  have hSpos : 0 < S := by
    have : 1 ≤ C * (D₁ + 1) := Nat.mul_pos hC1 (Nat.succ_pos D₁)
    omega
  exact eq_zero_of_posX0_irreducible_weighted hab hγ hτ hSpos (by omega) (hC D₁ S hS)
    hirr h0 h1 h2 h3 hvan

/-- **On-scale torus-stripped reduction (explicit predicate-free form).**
On the Five-Exponentials scale `(D₀, D₁, T, S) = (N¹⁸, N⁷, N¹⁸, N¹¹)`, the vanishing theorem
for all polynomials `P` follows unconditionally from the weighted multiplicity bound for
irreducible polynomials `Q` with `1 ≤ Q.degreeOf 0` and `IsRelPrime Q (dW γ Q)`. -/
theorem eq_zero_onScale_of_posX0_irreducible_weighted {a b γ τ : ℂ}
    (hab : LinearIndependent ℚ ![a, b]) (hγ : γ ≠ 0) (hτ : ¬ ∃ q : ℚ, τ = (q : ℂ))
    (hirr : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ Q : MvPolynomial (Fin 4) ℂ,
      Irreducible Q → 1 ≤ Q.degreeOf 0 → Q.degreeOf 0 ≤ N ^ 18 →
      Q.degreeOf 1 ≤ N ^ 7 → Q.degreeOf 2 ≤ N ^ 7 → Q.degreeOf 3 ≤ N ^ 7 →
      IsRelPrime Q (dW γ Q) →
      8 * (N ^ 18 + 1) * (N ^ 7 + 1) * gridJetSum a b γ τ (N ^ 18) (N ^ 11) Q ≤
        polyDegWeight (N ^ 18) (N ^ 7) Q * (N ^ 18 * (N ^ 11) ^ 2)) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ P : MvPolynomial (Fin 4) ℂ,
      P.degreeOf 0 ≤ N ^ 18 → P.degreeOf 1 ≤ N ^ 7 →
      P.degreeOf 2 ≤ N ^ 7 → P.degreeOf 3 ≤ N ^ 7 →
      (∀ t < N ^ 18, ∀ k₁ < N ^ 11, ∀ k₂ < N ^ 11,
        eval (gridPoint a b γ τ k₁ k₂) ((⇑(dW γ))^[t] P) = 0) → P = 0 := by
  obtain ⟨C, hC1, hC⟩ := exists_quarter_grid_constant a b τ
  obtain ⟨N₁, hN₁⟩ := hirr
  refine ⟨max (2 * C) N₁, fun N hN P h0 h1 h2 h3 hvan => ?_⟩
  have hNC : 2 * C ≤ N := le_trans (le_max_left _ _) hN
  have hNN₁ : N₁ ≤ N := le_trans (le_max_right _ _) hN
  have hN2 : 2 ≤ N := by omega
  have hSpos : 0 < N ^ 11 := Nat.pow_pos (by omega)
  have hT4 : 4 * (N ^ 7) < N ^ 18 := by
    have := scale_T_quarter_bound hN2
    omega
  exact eq_zero_of_posX0_irreducible_weighted hab hγ hτ hSpos hT4
    (hC _ _ (scale_S_bound hNC)) (hN₁ N hNN₁) h0 h1 h2 h3 hvan

/-- **On-scale torus-stripped reduction (`GaGm3ZeroEstimateOnScale` form).** -/
theorem gaGm3ZeroEstimateOnScale_of_posX0_irreducible_weighted {a b γ τ : ℂ}
    (hab : LinearIndependent ℚ ![a, b]) (hγ : γ ≠ 0) (hτ : ¬ ∃ q : ℚ, τ = (q : ℂ))
    (hirr : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ Q : MvPolynomial (Fin 4) ℂ,
      Irreducible Q → 1 ≤ Q.degreeOf 0 → Q.degreeOf 0 ≤ N ^ 18 →
      Q.degreeOf 1 ≤ N ^ 7 → Q.degreeOf 2 ≤ N ^ 7 → Q.degreeOf 3 ≤ N ^ 7 →
      IsRelPrime Q (dW γ Q) →
      8 * (N ^ 18 + 1) * (N ^ 7 + 1) * gridJetSum a b γ τ (N ^ 18) (N ^ 11) Q ≤
        polyDegWeight (N ^ 18) (N ^ 7) Q * (N ^ 18 * (N ^ 11) ^ 2)) :
    GaGm3ZeroEstimateOnScale a b γ τ := by
  obtain ⟨N₀, hN₀⟩ := eq_zero_onScale_of_posX0_irreducible_weighted hab hγ hτ hirr
  exact ⟨N₀, fun N hN P h0 h1 h2 h3 hvan => hN₀ N hN P h0 h1 h2 h3 hvan⟩

/-- **Global reduction of `GaGm3ZeroEstimateOnScaleStatement`** to irreducible `1 ≤ deg₀ Q`
polynomials with `IsRelPrime Q (dW γ Q)`. -/
theorem gaGm3ZeroEstimateOnScaleStatement_of_posX0_irreducible_weighted
    (hIrr : ∀ a b γ τ : ℂ, LinearIndependent ℚ ![a, b, γ] → (¬ ∃ q : ℚ, τ = (q : ℂ)) →
      ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ Q : MvPolynomial (Fin 4) ℂ,
        Irreducible Q → 1 ≤ Q.degreeOf 0 → Q.degreeOf 0 ≤ N ^ 18 →
        Q.degreeOf 1 ≤ N ^ 7 → Q.degreeOf 2 ≤ N ^ 7 → Q.degreeOf 3 ≤ N ^ 7 →
        IsRelPrime Q (dW γ Q) →
        8 * (N ^ 18 + 1) * (N ^ 7 + 1) * gridJetSum a b γ τ (N ^ 18) (N ^ 11) Q ≤
          polyDegWeight (N ^ 18) (N ^ 7) Q * (N ^ 18 * (N ^ 11) ^ 2)) :
    GaGm3ZeroEstimateOnScaleStatement :=
  fun a b γ τ h3 hτ =>
    gaGm3ZeroEstimateOnScale_of_posX0_irreducible_weighted
      (linearIndependent_pair_of_triple h3) (by simpa using h3.ne_zero 2) hτ (hIrr a b γ τ h3 hτ)

/-- **Conditional reduction of Waldschmidt's Five Exponentials Theorem (`restatement (conditional)`):**
the weighted multiplicity estimate for irreducible `1 ≤ deg₀ Q` polynomials on `(N¹⁸, N⁷, N¹⁸, N¹¹)`
implies `FrozenRound5.T_R5_five_exponentials`. -/
theorem five_exponentials_of_posX0_irreducible_weighted
    (hIrr : ∀ a b γ τ : ℂ, LinearIndependent ℚ ![a, b, γ] → (¬ ∃ q : ℚ, τ = (q : ℂ)) →
      ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ Q : MvPolynomial (Fin 4) ℂ,
        Irreducible Q → 1 ≤ Q.degreeOf 0 → Q.degreeOf 0 ≤ N ^ 18 →
        Q.degreeOf 1 ≤ N ^ 7 → Q.degreeOf 2 ≤ N ^ 7 → Q.degreeOf 3 ≤ N ^ 7 →
        IsRelPrime Q (dW γ Q) →
        8 * (N ^ 18 + 1) * (N ^ 7 + 1) * gridJetSum a b γ τ (N ^ 18) (N ^ 11) Q ≤
          polyDegWeight (N ^ 18) (N ^ 7) Q * (N ^ 18 * (N ^ 11) ^ 2)) :
    PiTower.FrozenRound5.T_R5_five_exponentials :=
  five_exponentials_of_zeroEstimateOnScale
    (gaGm3ZeroEstimateOnScaleStatement_of_posX0_irreducible_weighted hIrr)

/-- **Pinpoint pure-`π` reduction (`restatement (conditional)`):** the weighted multiplicity
estimate for irreducible `1 ≤ deg₀ Q` polynomials at the single quadruple
`(π log π, π² log π, i, π)` implies that one of `π^π`, `π^{π²}`, `π^{π³}` is transcendental. -/
theorem pi_three_value_of_posX0_irreducible_weighted_at
    (hIrr : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ Q : MvPolynomial (Fin 4) ℂ,
      Irreducible Q → 1 ≤ Q.degreeOf 0 → Q.degreeOf 0 ≤ N ^ 18 →
      Q.degreeOf 1 ≤ N ^ 7 → Q.degreeOf 2 ≤ N ^ 7 → Q.degreeOf 3 ≤ N ^ 7 →
      IsRelPrime Q (dW Complex.I Q) →
      8 * (N ^ 18 + 1) * (N ^ 7 + 1) *
          gridJetSum ((Real.pi * Real.log Real.pi : ℝ) : ℂ)
            ((Real.pi ^ 2 * Real.log Real.pi : ℝ) : ℂ) Complex.I (Real.pi : ℂ)
            (N ^ 18) (N ^ 11) Q ≤
        polyDegWeight (N ^ 18) (N ^ 7) Q * (N ^ 18 * (N ^ 11) ^ 2)) :
    Transcendental ℚ (Real.pi ^ Real.pi) ∨ Transcendental ℚ (Real.pi ^ (Real.pi ^ 2)) ∨
      Transcendental ℚ (Real.pi ^ (Real.pi ^ 3)) :=
  pi_three_value_of_zeroEstimateOnScale_at
    (gaGm3ZeroEstimateOnScale_of_posX0_irreducible_weighted
      (linearIndependent_pair_of_triple pi_data_nondegenerate.1)
      Complex.I_ne_zero pi_data_nondegenerate.2 hIrr)

end S3_TorusIrreducibleWeightedClosure

/-! ## Section 4: Mandatory O3 sharpness and hypothesis-necessity witnesses -/

section S4_O3Witnesses

open MvPolynomial

theorem dW_X0_sub_C (γ α : ℂ) :
    dW γ (X 0 - C α : MvPolynomial (Fin 4) ℂ) = 1 := by
  have hC : dW γ (C α : MvPolynomial (Fin 4) ℂ) = 0 := by
    rw [← MvPolynomial.algebraMap_eq]
    exact Derivation.map_algebraMap _ _
  rw [map_sub, dW_X0, hC, sub_zero]

theorem jetOrder_X0_sub_C_eq_one (γ : ℂ) (x : Fin 4 → ℂ) {T : ℕ} (hT : 1 ≤ T) :
    jetOrder γ x T (X 0 - C (x 0)) = 1 := by
  rw [jetOrder_eq_iff]
  refine ⟨hT, ?_, ?_⟩
  · intro t ht
    obtain rfl : t = 0 := by omega
    simp
  · intro _
    rw [Function.iterate_one, dW_X0_sub_C, map_one]
    exact one_ne_zero

theorem jetOrder_X0_sub_C_pow (γ : ℂ) (x : Fin 4 → ℂ) (T m : ℕ) :
    jetOrder γ x T ((X 0 - C (x 0)) ^ m) = min T m := by
  rcases Nat.eq_zero_or_pos T with rfl | hTpos
  · simp only [Nat.zero_min]
    exact Nat.eq_zero_of_le_zero (jetOrder_le _ _ _ _)
  · rw [jetOrder_pow_eq_min, jetOrder_X0_sub_C_eq_one γ x hTpos, mul_one]

/-- **O3 (sharpness of Leibniz subadditivity):** for every `γ`, every point `x`, and all
`m₁, m₂, T` with `m₁ + m₂ ≤ T`, the polynomials `A = (X₀ - x₀)^{m₁}` and `B = (X₀ - x₀)^{m₂}`
achieve exact equality `jetOrder (A * B) = jetOrder A + jetOrder B = m₁ + m₂`. -/
theorem o3_leibniz_subadditivity_sharp (γ : ℂ) (x : Fin 4 → ℂ) {m₁ m₂ T : ℕ}
    (h : m₁ + m₂ ≤ T) :
    jetOrder γ x T ((X 0 - C (x 0)) ^ m₁) = m₁ ∧
      jetOrder γ x T ((X 0 - C (x 0)) ^ m₂) = m₂ ∧
      jetOrder γ x T (((X 0 - C (x 0)) ^ m₁) * ((X 0 - C (x 0)) ^ m₂)) =
        jetOrder γ x T ((X 0 - C (x 0)) ^ m₁) + jetOrder γ x T ((X 0 - C (x 0)) ^ m₂) := by
  have h1 : jetOrder γ x T ((X 0 - C (x 0)) ^ m₁) = m₁ := by
    rw [jetOrder_X0_sub_C_pow, Nat.min_eq_right (by omega)]
  have h2 : jetOrder γ x T ((X 0 - C (x 0)) ^ m₂) = m₂ := by
    rw [jetOrder_X0_sub_C_pow, Nat.min_eq_right (by omega)]
  have h12 : jetOrder γ x T (((X 0 - C (x 0)) ^ m₁) * ((X 0 - C (x 0)) ^ m₂)) = m₁ + m₂ := by
    rw [← pow_add, jetOrder_X0_sub_C_pow, Nat.min_eq_right h]
  exact ⟨h1, h2, by omega⟩

/-- **O3 (strictness when truncation is active):** for `0 < T` and `A = B = (X₀ - x₀)^T`,
`jetOrder (A * B) = T < T + T = jetOrder A + jetOrder B`. -/
theorem o3_leibniz_truncation_active (γ : ℂ) (x : Fin 4 → ℂ) {T : ℕ} (hT : 0 < T) :
    jetOrder γ x T (((X 0 - C (x 0)) ^ T) * ((X 0 - C (x 0)) ^ T)) <
      jetOrder γ x T ((X 0 - C (x 0)) ^ T) + jetOrder γ x T ((X 0 - C (x 0)) ^ T) := by
  rw [← pow_add, jetOrder_X0_sub_C_pow, jetOrder_X0_sub_C_pow]
  omega

/-- **O3 (torsion factor jet order on the `π`-data):** for `γ = i`, `τ = π` (`e^{i π} = -1`),
the irreducible factor `X₃ - 1` of the 2-torsion polynomial `X₃² - 1` vanishes at every even `k₂`,
yet satisfies `jetOrder ≤ 1` at EVERY lattice point (and `= 1` at even `k₂` for `1 ≤ T`), whereas
`(X₃ - 1)^T` reaches `jetOrder = T` at every even `k₂` only by spending degree `T`. -/
theorem o3_torsion_factor_jetOrder_le_one (a b : ℂ) (T : ℕ) :
    Irreducible (X 3 - C 1 : MvPolynomial (Fin 4) ℂ) ∧
      (X 3 - C 1 : MvPolynomial (Fin 4) ℂ).degreeOf 0 = 0 ∧
      (X 3 - C 1 : MvPolynomial (Fin 4) ℂ).degreeOf 3 = 1 ∧
      (∀ k₁ m : ℕ, eval (gridPoint a b Complex.I (Real.pi : ℂ) k₁ (2 * m)) (X 3 - C 1) = 0) ∧
      (∀ k₁ k₂ : ℕ,
        jetOrder Complex.I (gridPoint a b Complex.I (Real.pi : ℂ) k₁ k₂) T (X 3 - C 1) ≤ 1) ∧
      (1 ≤ T → ∀ k₁ m : ℕ,
        jetOrder Complex.I (gridPoint a b Complex.I (Real.pi : ℂ) k₁ (2 * m)) T (X 3 - C 1) = 1 ∧
        jetOrder Complex.I (gridPoint a b Complex.I (Real.pi : ℂ) k₁ (2 * m)) T ((X 3 - C 1) ^ T) = T) := by
  have heven : ∀ k₁ m : ℕ,
      eval (gridPoint a b Complex.I (Real.pi : ℂ) k₁ (2 * m)) (X 3 - C 1) = 0 := by
    intro k₁ m
    simp only [map_sub, eval_X, eval_C, gridPoint, Matrix.cons_val]
    have hexp : Complex.exp (Complex.I * (((2 * m : ℕ) : ℂ) * (Real.pi : ℂ))) = 1 := by
      have harg : Complex.I * (((2 * m : ℕ) : ℂ) * (Real.pi : ℂ)) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    rw [hexp, sub_self]
  have hle1 : ∀ k₁ k₂ : ℕ,
      jetOrder Complex.I (gridPoint a b Complex.I (Real.pi : ℂ) k₁ k₂) T (X 3 - C 1) ≤ 1 :=
    fun k₁ k₂ => jetOrder_X3_sub_C_le_one Complex.I_ne_zero
      (by simp [gridPoint, Complex.exp_ne_zero]) T 1
  refine ⟨irreducible_X_sub_C 3 1, degreeOf_X_sub_C_ne (by decide) 1,
    degreeOf_X_sub_C_same 3 1, heven, hle1, fun hT k₁ m => ?_⟩
  have h1 : jetOrder Complex.I (gridPoint a b Complex.I (Real.pi : ℂ) k₁ (2 * m)) T (X 3 - C 1) = 1 := by
    have hge : 1 ≤ jetOrder Complex.I (gridPoint a b Complex.I (Real.pi : ℂ) k₁ (2 * m)) T (X 3 - C 1) := by
      rw [le_jetOrder_iff hT]
      intro t ht
      obtain rfl : t = 0 := by omega
      simpa using heven k₁ m
    have := hle1 k₁ (2 * m)
    omega
  refine ⟨h1, ?_⟩
  rw [jetOrder_pow_eq_min, h1, mul_one, min_self]

/-- **O3 (`γ ≠ 0` is necessary for the `X₃`-irreducible jet-order bound):** at `γ = 0`, the
irreducible polynomial `X₃ - 1` has `jetOrder = T` at every grid point and
`gridJetSum = T * S ^ 2`, violating `jetOrder ≤ 1` for every `T ≥ 2` and `2 * gridJetSum < T * S²`
for all `T, S ≥ 1`. -/
theorem o3_gamma_ne_zero_necessary_for_X3_jetOrder (a b τ : ℂ) (T S : ℕ) :
    Irreducible (X 3 - C 1 : MvPolynomial (Fin 4) ℂ) ∧
      (X 3 - C 1 : MvPolynomial (Fin 4) ℂ).degreeOf 0 = 0 ∧
      (X 3 - C 1 : MvPolynomial (Fin 4) ℂ).degreeOf 3 = 1 ∧
      gridJetSum a b 0 τ T S (X 3 - C 1) = T * S ^ 2 := by
  refine ⟨irreducible_X_sub_C 3 1, degreeOf_X_sub_C_ne (by decide) 1,
    degreeOf_X_sub_C_same 3 1, ?_⟩
  rw [gridJetSum_eq_mul_sq_iff]
  intro t _ k₁ _ k₂ _
  rcases t with _ | t
  · simp [gridPoint]
  · rw [Function.iterate_succ_apply, dW_X3_sub_C]
    simp only [map_zero, zero_mul, neg_zero, iterate_dW_zero]

/-- **O3 (`LinearIndependent ℚ ![a, b]` is necessary for the torus `gridJetSum` closure):** at
`a = b = 0`, the irreducible polynomial `X₁ - 1` (`deg₀ = 0, deg₁ = 1`) is killed by `D_W` and
vanishes on the entire grid, giving `gridJetSum = T * S ^ 2` for ALL `γ, τ, T, S`. -/
theorem o3_ab_independence_necessary_for_torus_gridJetSum (γ τ : ℂ) (T S : ℕ) :
    Irreducible (X 1 - C 1 : MvPolynomial (Fin 4) ℂ) ∧
      (X 1 - C 1 : MvPolynomial (Fin 4) ℂ).degreeOf 0 = 0 ∧
      (X 1 - C 1 : MvPolynomial (Fin 4) ℂ).degreeOf 1 = 1 ∧
      gridJetSum 0 0 γ τ T S (X 1 - C 1) = T * S ^ 2 := by
  refine ⟨irreducible_X_sub_C 1 1, degreeOf_X_sub_C_ne (by decide) 1,
    degreeOf_X_sub_C_same 1 1, ?_⟩
  rw [gridJetSum_eq_mul_sq_iff]
  intro t _ k₁ _ k₂ _
  rcases t with _ | t
  · simp [gridPoint]
  · have hC : dW γ (C 1 : MvPolynomial (Fin 4) ℂ) = 0 := by
      rw [← MvPolynomial.algebraMap_eq]
      exact Derivation.map_algebraMap _ _
    have hd : dW γ (X 1 - C 1 : MvPolynomial (Fin 4) ℂ) = 0 := by
      rw [map_sub, dW_X1, hC, sub_zero]
    rw [Function.iterate_succ_apply, hd, iterate_dW_zero, map_zero]

end S4_O3Witnesses

end PiTower.GaGm3IrreducibleWeightedReduction
