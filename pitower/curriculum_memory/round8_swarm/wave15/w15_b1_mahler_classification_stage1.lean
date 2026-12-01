import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.NumberTheory.Transcendental.Liouville.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.PrincipalIdealDomain
import PiTower.Verified.HermiteLindemann
import PiTower.Verified.Round8BivariateGelfondResultant
import PiTower.Verified.Round8PopkenMahlerExpOne
import PiTower.Verified.SylvesterResultantAndGelfond

/-
# Mahler A-S-T-U Classification and Four-Class Partition of the Reals

Formalization of the guarded Mahler classification definitions (`MahlerExponentLE`,
`IsMahlerA`, `IsMahlerS`, `IsMahlerT`, `IsMahlerU`) with the mandatory nonzero
evaluation guard `Polynomial.aeval xi R ≠ 0`, Dirichlet pigeonhole lower bound
`w_n(xi) ≥ n` for transcendental numbers, the four-class partition of `ℝ`,
membership `e ∈ S` with `w_n(e) = n`, `Liouville → U`, characterization of `A`
as algebraic reals, and control results for `Real.sqrt 2`.
-/

namespace PiTower.Staging.W15B1MahlerClassificationStage1

open Polynomial
open PiTower.Round8BivariateGelfondResultant
open PiTower.SylvesterResultantAndGelfond

/- ## Section 1: Guarded Mahler Definitions and Basic Monotonicity -/

/-- Guarded Mahler exponent upper bound `w_n(ξ) ≤ w`: for every `ε > 0`, there is `c > 0`
such that `c * (polyNorm R) ^ (-(w + ε)) ≤ |Polynomial.aeval ξ R|` for every integer
polynomial `R` of degree at most `n` with `Polynomial.aeval ξ R ≠ 0`. -/
def MahlerExponentLE (n : ℕ) (ξ w : ℝ) : Prop :=
  ∀ ε > 0, ∃ c > 0, ∀ R : Polynomial ℤ, R.natDegree ≤ n → Polynomial.aeval ξ R ≠ 0 →
    c * (PiTower.Round8BivariateGelfondResultant.polyNorm R : ℝ) ^ (-(w + ε)) ≤
      |Polynomial.aeval ξ R|

/-- Mahler class `A`: `w_n(ξ) / n → 0` as `n → ∞`. -/
def IsMahlerA (ξ : ℝ) : Prop :=
  ∀ δ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, MahlerExponentLE n ξ (δ * (n : ℝ))

/-- Mahler class `S`: not in `A`, and `w_n(ξ) ≤ C * n` uniformly for `n ≥ 1`. -/
def IsMahlerS (ξ : ℝ) : Prop :=
  ¬ IsMahlerA ξ ∧ ∃ C : ℝ, ∀ n ≥ 1, MahlerExponentLE n ξ (C * (n : ℝ))

/-- Mahler class `T`: `w_n(ξ) < ∞` for all `n ≥ 1`, and `sup_{n ≥ 1} w_n(ξ) / n = ∞`. -/
def IsMahlerT (ξ : ℝ) : Prop :=
  (∀ n ≥ 1, ∃ w : ℝ, MahlerExponentLE n ξ w) ∧
    ¬ ∃ C : ℝ, ∀ n ≥ 1, MahlerExponentLE n ξ (C * (n : ℝ))

/-- Mahler class `U`: `w_n(ξ) = ∞` for some `n ≥ 1`. -/
def IsMahlerU (ξ : ℝ) : Prop :=
  ∃ n ≥ 1, ∀ w : ℝ, ¬ MahlerExponentLE n ξ w

lemma mahlerExponentLE_mono_w {n : ℕ} {ξ w₁ w₂ : ℝ} (hw : w₁ ≤ w₂)
    (h : MahlerExponentLE n ξ w₁) : MahlerExponentLE n ξ w₂ := by
  intro ε hε
  obtain ⟨c, hc_pos, hc⟩ := h ε hε
  refine ⟨c, hc_pos, fun R hdeg hne => ?_⟩
  have hR_ne : R ≠ 0 := by
    intro h0
    apply hne
    simp [h0]
  have hnorm_ge1 : (1 : ℝ) ≤ (polyNorm R : ℝ) := by
    exact_mod_cast one_le_polyNorm_of_ne_zero hR_ne
  have hrpow_le : (polyNorm R : ℝ) ^ (-(w₂ + ε)) ≤ (polyNorm R : ℝ) ^ (-(w₁ + ε)) :=
    Real.rpow_le_rpow_of_exponent_le hnorm_ge1 (by linarith)
  exact (mul_le_mul_of_nonneg_left hrpow_le hc_pos.le).trans (hc R hdeg hne)

lemma mahlerExponentLE_mono_n {n₁ n₂ : ℕ} {ξ w : ℝ} (hn : n₁ ≤ n₂)
    (h : MahlerExponentLE n₂ ξ w) : MahlerExponentLE n₁ ξ w := by
  intro ε hε
  obtain ⟨c, hc_pos, hc⟩ := h ε hε
  exact ⟨c, hc_pos, fun R hdeg hne => hc R (hdeg.trans hn) hne⟩

private lemma aeval_map_intCast_rat (ξ : ℝ) (R : Polynomial ℤ) :
    Polynomial.aeval ξ (R.map (Int.castRingHom ℚ)) = Polynomial.aeval ξ R := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]
  rfl

lemma aeval_ne_zero_of_transcendental {ξ : ℝ} (hξ : Transcendental ℚ ξ)
    {R : Polynomial ℤ} (hR : R ≠ 0) : Polynomial.aeval ξ R ≠ 0 := by
  intro hzero
  apply hξ
  refine ⟨R.map (Int.castRingHom ℚ), ?_, ?_⟩
  · intro hmap0
    exact hR ((Polynomial.map_eq_zero_iff Int.cast_injective).mp hmap0)
  · rw [aeval_map_intCast_rat, hzero]

/- ## Section 2: Dirichlet Pigeonhole Lower Bound -/

private noncomputable def polyOfBox {n H : ℕ} (f : Fin (n + 1) → Fin (H + 1)) : Polynomial ℤ :=
  ∑ i : Fin (n + 1), Polynomial.C ((f i).1 : ℤ) * Polynomial.X ^ i.1

private lemma coeff_polyOfBox {n H : ℕ} (f : Fin (n + 1) → Fin (H + 1)) (k : ℕ) :
    (polyOfBox f).coeff k = if hk : k < n + 1 then ((f ⟨k, hk⟩).1 : ℤ) else 0 := by
  dsimp [polyOfBox]
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro i _ hi
      have hne : k ≠ i.1 := fun h => hi (Fin.ext h.symm)
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun i _ => ?_
    have hne : k ≠ i.1 := fun h => hk (h ▸ i.2)
    simp [hne]

private lemma natDegree_polyOfBox_le {n H : ℕ} (f : Fin (n + 1) → Fin (H + 1)) :
    (polyOfBox f).natDegree ≤ n := by
  dsimp [polyOfBox]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp i.2)

private lemma abs_aeval_polyOfBox_le {n H : ℕ} (ξ : ℝ) (f : Fin (n + 1) → Fin (H + 1)) :
    |Polynomial.aeval ξ (polyOfBox f)| ≤ ((n : ℝ) + 1) * (max 1 |ξ|) ^ n * (H : ℝ) := by
  dsimp [polyOfBox]
  rw [map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i : Fin (n + 1), |Polynomial.aeval ξ (Polynomial.C ((f i).1 : ℤ) * Polynomial.X ^ i.1)|
      ≤ ∑ _i : Fin (n + 1), (H : ℝ) * (max 1 |ξ|) ^ n := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, eq_intCast,
          Int.cast_natCast, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _)]
        have hfi : ((f i).1 : ℝ) ≤ (H : ℝ) := by
          exact_mod_cast Nat.lt_succ_iff.mp (f i).2
        have hxi : |ξ| ^ i.1 ≤ (max 1 |ξ|) ^ n :=
          (pow_le_pow_left₀ (abs_nonneg _) (le_max_right 1 |ξ|) _).trans
            (pow_le_pow_right₀ (le_max_left 1 |ξ|) (Nat.lt_succ_iff.mp i.2))
        exact mul_le_mul hfi hxi (pow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _)
    _ = ((n : ℝ) + 1) * ((H : ℝ) * (max 1 |ξ|) ^ n) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add]
    _ = ((n : ℝ) + 1) * (max 1 |ξ|) ^ n * (H : ℝ) := by ring

private lemma bin_interval_bounds {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx0 : 0 ≤ x) (hxN : x ≤ (N : ℝ)) :
    let b : ℕ := min (Nat.floor x) (N - 1)
    (b : ℝ) ≤ x ∧ x ≤ (b : ℝ) + 1 := by
  intro b
  constructor
  · have hb_le : (b : ℝ) ≤ (Nat.floor x : ℝ) := by
      exact_mod_cast min_le_left (Nat.floor x) (N - 1)
    exact hb_le.trans (Nat.floor_le hx0)
  · by_cases hfl : Nat.floor x ≤ N - 1
    · have hb_eq : b = Nat.floor x := min_eq_left hfl
      rw [hb_eq]
      exact (Nat.lt_floor_add_one x).le
    · have hb_eq : b = N - 1 := min_eq_right (Nat.le_of_not_ge hfl)
      rw [hb_eq]
      have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hN
      rw [hcast]
      exact hxN

private lemma succ_pow_ge_pow_add_one (H k : ℕ) (hH : 1 ≤ H) :
    H ^ (k + 1) + 1 ≤ (H + 1) ^ (k + 1) := by
  have hpow : H ^ k ≤ (H + 1) ^ k := Nat.pow_le_pow_left (by omega) k
  have hmul : (H + 1) * H ^ k ≤ (H + 1) * (H + 1) ^ k := Nat.mul_le_mul_left (H + 1) hpow
  have hk1 : 1 ≤ H ^ k := Nat.one_le_pow k H hH
  calc H ^ (k + 1) + 1 = H * H ^ k + 1 := by rw [pow_succ']
    _ ≤ H * H ^ k + H ^ k := by omega
    _ = (H + 1) * H ^ k := by ring
    _ ≤ (H + 1) * (H + 1) ^ k := hmul
    _ = (H + 1) ^ (k + 1) := (pow_succ' (H + 1) k).symm

/-- Dirichlet pigeonhole lower bound: for any transcendental real `ξ`, `n ≥ 1`, and `w < n`,
`MahlerExponentLE n ξ w` is false. -/
theorem not_mahlerExponentLE_lt_of_transcendental :
    ∀ ξ : ℝ, Transcendental ℚ ξ → ∀ n : ℕ, 1 ≤ n → ∀ w : ℝ, w < (n : ℝ) →
      ¬ MahlerExponentLE n ξ w := by
  intro ξ hξ n hn w hw hM
  let w' : ℝ := max 0 w
  have hw'_nn : 0 ≤ w' := le_max_left 0 w
  have hw'_lt : w' < (n : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    exact max_lt hn_pos hw
  have hM' : MahlerExponentLE n ξ w' := mahlerExponentLE_mono_w (le_max_right 0 w) hM
  let ε : ℝ := ((n : ℝ) - w') / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hw_eps_nn : 0 ≤ w' + ε := by linarith
  obtain ⟨c, hc_pos, hc⟩ := hM' ε hε
  let M : ℝ := ((n : ℝ) + 1) * (max 1 |ξ|) ^ n
  have hM_ge1 : (1 : ℝ) ≤ M := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
    have hxi1 : (1 : ℝ) ≤ (max 1 |ξ|) ^ n := one_le_pow₀ (le_max_left 1 |ξ|)
    exact one_le_mul_of_one_le_of_one_le hn1 hxi1
  have hM_pos : 0 < M := by linarith
  let B : ℝ := max 1 (2 * M / c + 1)
  have hB_ge1 : (1 : ℝ) ≤ B := le_max_left _ _
  have hB_gt : 2 * M / c < B := by
    linarith [le_max_right (1 : ℝ) (2 * M / c + 1)]
  let H : ℕ := max 1 (Nat.ceil (B ^ (1 / ε)) + 1)
  have hH_ge1 : 1 ≤ H := le_max_left _ _
  have hH_ge1R : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH_ge1
  have hH_pos : (0 : ℝ) < (H : ℝ) := by linarith
  have hB_lt_H : B ^ (1 / ε) < (H : ℝ) := by
    have hceil : B ^ (1 / ε) ≤ (Nat.ceil (B ^ (1 / ε)) : ℝ) := Nat.le_ceil _
    have hH_ge : (Nat.ceil (B ^ (1 / ε)) : ℝ) + 1 ≤ (H : ℝ) := by
      exact_mod_cast le_max_right 1 (Nat.ceil (B ^ (1 / ε)) + 1)
    linarith
  have hB_lt_Heps : B < (H : ℝ) ^ ε := by
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (by linarith) _) hB_lt_H hε
    rwa [← Real.rpow_mul (by linarith), one_div_mul_cancel hε.ne', Real.rpow_one] at hpow
  have hMc_lt_Heps : 2 * M < c * (H : ℝ) ^ ε := by
    have h1 : 2 * M / c < (H : ℝ) ^ ε := hB_gt.trans hB_lt_Heps
    have h2 := (div_lt_iff₀ hc_pos).mp h1
    linarith
  let N : ℕ := (H + 1) ^ (n + 1) - 1
  have hpow_ge : H ^ (n + 1) + 1 ≤ (H + 1) ^ (n + 1) :=
    succ_pow_ge_pow_add_one H n hH_ge1
  have hHpow_le_N : H ^ (n + 1) ≤ N := by
    dsimp [N]
    omega
  have hN_ge1 : 1 ≤ N := (Nat.one_le_pow (n + 1) H hH_ge1).trans hHpow_le_N
  have hN_posR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_ge1
  have hN_lt_card : N < (H + 1) ^ (n + 1) := by
    have hpos : 1 ≤ (H + 1) ^ (n + 1) := Nat.one_le_pow (n + 1) (H + 1) (by omega)
    dsimp [N]
    omega
  let W : ℝ := (2 * M * (H : ℝ)) / (N : ℝ)
  have hW_pos : 0 < W := by positivity
  let bin : (Fin (n + 1) → Fin (H + 1)) → Fin N := fun f =>
    ⟨min (Nat.floor ((Polynomial.aeval ξ (polyOfBox f) + M * (H : ℝ)) / W)) (N - 1),
      Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hN_ge1 Nat.one_pos)⟩
  have hcard_lt : Fintype.card (Fin N) < Fintype.card (Fin (n + 1) → Fin (H + 1)) := by
    simpa [Fintype.card_fun] using hN_lt_card
  obtain ⟨f₁, f₂, hf_ne, hbin_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt bin hcard_lt
  let R : Polynomial ℤ := polyOfBox f₁ - polyOfBox f₂
  have hR_ne : R ≠ 0 := by
    intro hR0
    apply hf_ne
    ext i
    have hc0 : R.coeff i.1 = 0 := by rw [hR0, Polynomial.coeff_zero]
    rw [Polynomial.coeff_sub, coeff_polyOfBox, coeff_polyOfBox] at hc0
    simp only [i.2, ↓reduceDIte] at hc0
    have hfin : (⟨i.1, i.2⟩ : Fin (n + 1)) = i := Fin.ext rfl
    rw [hfin] at hc0
    omega
  have hR_deg : R.natDegree ≤ n :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le (natDegree_polyOfBox_le f₁) (natDegree_polyOfBox_le f₂))
  have hR_norm : polyNorm R ≤ H := by
    refine polyNorm_le_iff.mpr fun k => ?_
    rw [Polynomial.coeff_sub, coeff_polyOfBox, coeff_polyOfBox]
    split_ifs with hk
    · have h1 : (f₁ ⟨k, hk⟩).1 ≤ H := Nat.lt_succ_iff.mp (f₁ ⟨k, hk⟩).2
      have h2 : (f₂ ⟨k, hk⟩).1 ≤ H := Nat.lt_succ_iff.mp (f₂ ⟨k, hk⟩).2
      omega
    · simp
  have hR_norm_pos : (0 : ℝ) < (polyNorm R : ℝ) := by
    exact_mod_cast one_le_polyNorm_of_ne_zero hR_ne
  have hR_norm_leH : (polyNorm R : ℝ) ≤ (H : ℝ) := by exact_mod_cast hR_norm
  have hR_aeval_ne : Polynomial.aeval ξ R ≠ 0 := aeval_ne_zero_of_transcendental hξ hR_ne
  let x₁ : ℝ := (Polynomial.aeval ξ (polyOfBox f₁) + M * (H : ℝ)) / W
  let x₂ : ℝ := (Polynomial.aeval ξ (polyOfBox f₂) + M * (H : ℝ)) / W
  have hx_bounds : ∀ f : Fin (n + 1) → Fin (H + 1),
      0 ≤ (Polynomial.aeval ξ (polyOfBox f) + M * (H : ℝ)) / W ∧
      (Polynomial.aeval ξ (polyOfBox f) + M * (H : ℝ)) / W ≤ (N : ℝ) := fun f => by
    have habs : |Polynomial.aeval ξ (polyOfBox f)| ≤ M * (H : ℝ) := abs_aeval_polyOfBox_le ξ f
    have hmem := abs_le.mp habs
    constructor
    · exact div_nonneg (by linarith) hW_pos.le
    · rw [div_le_iff₀ hW_pos]
      have hNW : (N : ℝ) * W = 2 * M * (H : ℝ) := by
        dsimp [W]
        field_simp [hN_posR.ne']
      linarith
  have hx1_bd := bin_interval_bounds hN_ge1 (hx_bounds f₁).1 (hx_bounds f₁).2
  have hx2_bd := bin_interval_bounds hN_ge1 (hx_bounds f₂).1 (hx_bounds f₂).2
  have hb_eq : min (Nat.floor x₁) (N - 1) = min (Nat.floor x₂) (N - 1) :=
    congrArg Fin.val hbin_eq
  dsimp at hx1_bd hx2_bd
  rw [hb_eq] at hx1_bd
  have hdiff_x : |x₁ - x₂| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hR_eval_eq : Polynomial.aeval ξ R = (x₁ - x₂) * W := by
    dsimp [R, x₁, x₂]
    rw [map_sub]
    field_simp [hW_pos.ne']
    ring
  have hR_eval_le_W : |Polynomial.aeval ξ R| ≤ W := by
    rw [hR_eval_eq, abs_mul, abs_of_pos hW_pos]
    calc |x₁ - x₂| * W ≤ 1 * W := mul_le_mul_of_nonneg_right hdiff_x hW_pos.le
      _ = W := one_mul W
  have hW_le : W ≤ (2 * M) * (H : ℝ) ^ (-(n : ℝ)) := by
    have hHpowR : (H : ℝ) ^ (n + 1) ≤ (N : ℝ) := by exact_mod_cast hHpow_le_N
    have hHpow_pos : (0 : ℝ) < (H : ℝ) ^ (n + 1) := pow_pos hH_pos (n + 1)
    have h1 : W ≤ (2 * M * (H : ℝ)) / (H : ℝ) ^ (n + 1) := by
      dsimp [W]
      exact div_le_div_of_nonneg_left (by positivity) hHpow_pos hHpowR
    have h2 : (2 * M * (H : ℝ)) / (H : ℝ) ^ (n + 1) = (2 * M) * (H : ℝ) ^ (-(n : ℝ)) := by
      rw [Real.rpow_neg hH_pos.le, Real.rpow_natCast, pow_succ', ← div_eq_mul_inv]
      field_simp [hH_pos.ne']
    exact h1.trans_eq h2
  have hlower := hc R hR_deg hR_aeval_ne
  have hHrpow_le : (H : ℝ) ^ (-(w' + ε)) ≤ (polyNorm R : ℝ) ^ (-(w' + ε)) :=
    Real.rpow_le_rpow_of_nonpos hR_norm_pos hR_norm_leH (by linarith)
  have hcomb : c * (H : ℝ) ^ (-(w' + ε)) ≤ (2 * M) * (H : ℝ) ^ (-(n : ℝ)) :=
    (mul_le_mul_of_nonneg_left hHrpow_le hc_pos.le).trans (hlower.trans (hR_eval_le_W.trans hW_le))
  have hHn_pos : (0 : ℝ) < (H : ℝ) ^ (n : ℝ) := Real.rpow_pos_of_pos hH_pos (n : ℝ)
  have hmul_Hn := mul_le_mul_of_nonneg_right hcomb hHn_pos.le
  have hLHS : c * (H : ℝ) ^ (-(w' + ε)) * (H : ℝ) ^ (n : ℝ) = c * (H : ℝ) ^ ε := by
    rw [mul_assoc, ← Real.rpow_add hH_pos]
    congr 2
    dsimp [ε]
    ring
  have hRHS : (2 * M) * (H : ℝ) ^ (-(n : ℝ)) * (H : ℝ) ^ (n : ℝ) = 2 * M := by
    rw [mul_assoc, ← Real.rpow_add hH_pos, neg_add_cancel, Real.rpow_zero, mul_one]
  rw [hLHS, hRHS] at hmul_Hn
  linarith

/- ## Section 3: Four-Class Partition of the Reals, `e ∈ S`, and `Liouville → U` -/

lemma exists_linear_bound_of_isMahlerA {ξ : ℝ} (hA : IsMahlerA ξ) :
    ∃ C : ℝ, ∀ n ≥ 1, MahlerExponentLE n ξ (C * (n : ℝ)) := by
  obtain ⟨n₀, hn₀⟩ := hA 1 zero_lt_one
  let m₀ : ℕ := max 1 n₀
  refine ⟨(m₀ : ℝ), fun n hn => ?_⟩
  by_cases hnm : n ≤ m₀
  · have hMm₀ : MahlerExponentLE m₀ ξ (1 * (m₀ : ℝ)) := hn₀ m₀ (le_max_right 1 n₀)
    have hMn : MahlerExponentLE n ξ (m₀ : ℝ) :=
      mahlerExponentLE_mono_n hnm (by simpa only [one_mul] using hMm₀)
    have hn_ge1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hle : (m₀ : ℝ) ≤ (m₀ : ℝ) * (n : ℝ) :=
      le_mul_of_one_le_right (Nat.cast_nonneg m₀) hn_ge1R
    exact mahlerExponentLE_mono_w hle hMn
  · have hmn : m₀ ≤ n := Nat.le_of_not_ge hnm
    have hMn : MahlerExponentLE n ξ (1 * (n : ℝ)) := hn₀ n ((le_max_right 1 n₀).trans hmn)
    have hm₀_ge1 : (1 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast le_max_left 1 n₀
    have hle : (1 : ℝ) * (n : ℝ) ≤ (m₀ : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hm₀_ge1 (Nat.cast_nonneg n)
    exact mahlerExponentLE_mono_w hle hMn

/-- Exhaustive and pairwise disjoint four-class Mahler partition of `ℝ` into `A`, `S`, `T`, `U`. -/
theorem mahler_classes_partition_real :
    ∀ ξ : ℝ,
      (IsMahlerA ξ ∨ IsMahlerS ξ ∨ IsMahlerT ξ ∨ IsMahlerU ξ) ∧
      ¬ (IsMahlerA ξ ∧ IsMahlerS ξ) ∧
      ¬ (IsMahlerA ξ ∧ IsMahlerT ξ) ∧
      ¬ (IsMahlerA ξ ∧ IsMahlerU ξ) ∧
      ¬ (IsMahlerS ξ ∧ IsMahlerT ξ) ∧
      ¬ (IsMahlerS ξ ∧ IsMahlerU ξ) ∧
      ¬ (IsMahlerT ξ ∧ IsMahlerU ξ) := by
  intro ξ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hA : IsMahlerA ξ
    · exact Or.inl hA
    · by_cases hC : ∃ C : ℝ, ∀ n ≥ 1, MahlerExponentLE n ξ (C * (n : ℝ))
      · exact Or.inr (Or.inl ⟨hA, hC⟩)
      · by_cases hW : ∀ n ≥ 1, ∃ w : ℝ, MahlerExponentLE n ξ w
        · exact Or.inr (Or.inr (Or.inl ⟨hW, hC⟩))
        · refine Or.inr (Or.inr (Or.inr ?_))
          by_contra hnot
          apply hW
          intro n hn
          by_contra hw
          exact hnot ⟨n, hn, fun w h => hw ⟨w, h⟩⟩
  · rintro ⟨hA, hS⟩
    exact hS.1 hA
  · rintro ⟨hA, hT⟩
    exact hT.2 (exists_linear_bound_of_isMahlerA hA)
  · rintro ⟨hA, n, hn, hU⟩
    obtain ⟨C, hC⟩ := exists_linear_bound_of_isMahlerA hA
    exact hU (C * (n : ℝ)) (hC n hn)
  · rintro ⟨hS, hT⟩
    exact hT.2 hS.2
  · rintro ⟨⟨_, C, hC⟩, n, hn, hU⟩
    exact hU (C * (n : ℝ)) (hC n hn)
  · rintro ⟨⟨hW, _⟩, n, hn, hU⟩
    obtain ⟨w, hw⟩ := hW n hn
    exact hU w hw

lemma not_isMahlerA_of_transcendental {ξ : ℝ} (hξ : Transcendental ℚ ξ) : ¬ IsMahlerA ξ := by
  intro hA
  obtain ⟨n₀, hn₀⟩ := hA (1 / 2) (by norm_num)
  let n : ℕ := max 1 n₀
  have hn1 : 1 ≤ n := le_max_left 1 n₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  exact not_mahlerExponentLE_lt_of_transcendental ξ hξ n hn1 ((1 / 2 : ℝ) * (n : ℝ))
    (by linarith) (hn₀ n (le_max_right 1 n₀))

/-- Guarded Mahler exponent upper bound `w_n(e) ≤ n` for all `n ≥ 1`. -/
theorem mahlerExponentLE_exp_one :
    ∀ n ≥ 1, MahlerExponentLE n (Real.exp 1) (n : ℝ) := by
  intro n hn ε hε
  obtain ⟨c, hc_pos, hc⟩ :=
    PiTower.Round8PopkenMahlerExpOne.popken_mahler_exp_one n hn ε hε
  refine ⟨c, hc_pos, fun R hdeg hne => ?_⟩
  have hR_ne : R ≠ 0 := by
    intro h0
    apply hne
    simp [h0]
  exact hc R hR_ne hdeg

/-- Two-sided Mahler exponent characterization `w_n(e) = n` for all `n ≥ 1`. -/
theorem mahler_exponent_exp_one_eq :
    ∀ n ≥ 1, MahlerExponentLE n (Real.exp 1) (n : ℝ) ∧
      ∀ w : ℝ, w < (n : ℝ) → ¬ MahlerExponentLE n (Real.exp 1) w :=
  fun n hn =>
    ⟨mahlerExponentLE_exp_one n hn,
      fun w hw => not_mahlerExponentLE_lt_of_transcendental (Real.exp 1)
        PiTower.transcendental_exp_one n hn w hw⟩

/-- Mahler classification membership `e ∈ S`. -/
theorem isMahlerS_exp_one : IsMahlerS (Real.exp 1) := by
  refine ⟨not_isMahlerA_of_transcendental PiTower.transcendental_exp_one, 1, fun n hn => ?_⟩
  simpa only [one_mul] using mahlerExponentLE_exp_one n hn

/-- Every Mathlib `Liouville` real number lies in Mahler class `U` (witnessed at degree `n = 1`). -/
theorem isMahlerU_of_liouville : ∀ x : ℝ, Liouville x → IsMahlerU x := by
  intro x hx
  refine ⟨1, le_rfl, fun w hM => ?_⟩
  let w' : ℝ := max 0 w
  have hw'_nn : 0 ≤ w' := le_max_left 0 w
  have hM' : MahlerExponentLE 1 x w' := mahlerExponentLE_mono_w (le_max_right 0 w) hM
  obtain ⟨c, hc_pos, hc⟩ := hM' 1 zero_lt_one
  let K : ℝ := max 1 (|x| + 1)
  have hK_ge1 : (1 : ℝ) ≤ K := le_max_left _ _
  let W : ℕ := Nat.ceil (w' + 1) + 1
  have hW_ge : w' + 1 ≤ (W : ℝ) := by
    have hceil : w' + 1 ≤ (Nat.ceil (w' + 1) : ℝ) := Nat.le_ceil _
    have hW_cast : (Nat.ceil (w' + 1) : ℝ) + 1 = (W : ℝ) := by
      dsimp [W]
      push_cast
      rfl
    linarith
  obtain ⟨N₀, hN₀⟩ := pow_unbounded_of_one_lt (K ^ W / c) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨a, b, hb1, hne, hlt⟩ := hx (N₀ + W + 1)
  have hb_ge2R : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : (2 : ℤ) ≤ b)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
  have hb_ge1R : (1 : ℝ) ≤ (b : ℝ) := by linarith
  let R : Polynomial ℤ := Polynomial.C b * Polynomial.X - Polynomial.C a
  have hR_deg : R.natDegree ≤ 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le b Polynomial.X).trans (by simp)
    · simp
  have hR_eval : Polynomial.aeval x R = (b : ℝ) * (x - (a : ℝ) / (b : ℝ)) := by
    dsimp [R]
    rw [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C]
    simp only [eq_intCast]
    field_simp [hb_pos.ne']
  have hR_aeval_ne : Polynomial.aeval x R ≠ 0 := by
    rw [hR_eval]
    exact mul_ne_zero hb_pos.ne' (sub_ne_zero.mpr hne)
  have hR_ne : R ≠ 0 := fun h0 => hR_aeval_ne (by simp [h0])
  have hnorm_pos : (0 : ℝ) < (polyNorm R : ℝ) := by
    exact_mod_cast one_le_polyNorm_of_ne_zero hR_ne
  have hdiff_lt1 : |x - (a : ℝ) / (b : ℝ)| < 1 := by
    have hb_pow1 : (1 : ℝ) ≤ (b : ℝ) ^ (N₀ + W + 1) := one_le_pow₀ hb_ge1R
    exact hlt.trans_le (div_le_one_of_le₀ hb_pow1 (by positivity))
  have ha_le : |(a : ℝ)| ≤ K * (b : ℝ) := by
    have hab_le : |(a : ℝ) / (b : ℝ)| ≤ |x| + 1 := by
      have h1 : |(a : ℝ) / (b : ℝ)| = |x - (x - (a : ℝ) / (b : ℝ))| := by ring_nf
      have h2 : |x - (x - (a : ℝ) / (b : ℝ))| ≤ |x| + |x - (a : ℝ) / (b : ℝ)| := abs_sub _ _
      linarith
    rw [abs_div, abs_of_pos hb_pos, div_le_iff₀ hb_pos] at hab_le
    exact hab_le.trans (mul_le_mul_of_nonneg_right (le_max_right 1 (|x| + 1)) hb_pos.le)
  have hb_le : |(b : ℝ)| ≤ K * (b : ℝ) := by
    rw [abs_of_pos hb_pos]
    exact le_mul_of_one_le_left hb_pos.le hK_ge1
  have hR_norm_le : (polyNorm R : ℝ) ≤ K * (b : ℝ) := by
    have hnat_le : ∀ i : ℕ, ((R.coeff i).natAbs : ℝ) ≤ K * (b : ℝ) := by
      intro i
      rw [show ((R.coeff i).natAbs : ℝ) = |(R.coeff i : ℝ)| by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]]
      rcases i with _ | _ | k
      · have hc1 : (Polynomial.C b * Polynomial.X).coeff 0 = 0 := by simp
        have hc2 : (Polynomial.C a).coeff 0 = a := by rw [Polynomial.coeff_C]; simp
        have h0 : R.coeff 0 = -a := by
          change (Polynomial.C b * Polynomial.X).coeff 0 - (Polynomial.C a).coeff 0 = -a
          rw [hc1, hc2, zero_sub]
        simpa [h0, abs_neg] using ha_le
      · have hc1 : (Polynomial.C b * Polynomial.X).coeff 1 = b := by simp
        have hc2 : (Polynomial.C a).coeff 1 = 0 := by rw [Polynomial.coeff_C]; simp
        have h1 : R.coeff 1 = b := by
          change (Polynomial.C b * Polynomial.X).coeff 1 - (Polynomial.C a).coeff 1 = b
          rw [hc1, hc2, sub_zero]
        simpa [h1] using hb_le
      · have hk : R.coeff (k + 2) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [hk]
        positivity
    have hsup : polyNorm R ≤ Nat.floor (K * (b : ℝ)) :=
      polyNorm_le_iff.mpr fun i => Nat.le_floor (hnat_le i)
    exact (Nat.cast_le.mpr hsup).trans (Nat.floor_le (by positivity))
  have hlower := hc R hR_deg hR_aeval_ne
  have hKb_ge1 : (1 : ℝ) ≤ K * (b : ℝ) := one_le_mul_of_one_le_of_one_le hK_ge1 hb_ge1R
  have hrpow_norm : (K * (b : ℝ)) ^ (-(W : ℝ)) ≤ (polyNorm R : ℝ) ^ (-(w' + 1)) := by
    have h1 : (K * (b : ℝ)) ^ (-(W : ℝ)) ≤ (K * (b : ℝ)) ^ (-(w' + 1)) :=
      Real.rpow_le_rpow_of_exponent_le hKb_ge1 (by linarith)
    have h2 : (K * (b : ℝ)) ^ (-(w' + 1)) ≤ (polyNorm R : ℝ) ^ (-(w' + 1)) :=
      Real.rpow_le_rpow_of_nonpos hnorm_pos hR_norm_le (by linarith)
    exact h1.trans h2
  have hleft : c * (K * (b : ℝ)) ^ (-(W : ℝ)) ≤ |Polynomial.aeval x R| :=
    (mul_le_mul_of_nonneg_left hrpow_norm hc_pos.le).trans hlower
  have hright : |Polynomial.aeval x R| < (b : ℝ) / (b : ℝ) ^ (N₀ + W + 1) := by
    rw [hR_eval, abs_mul, abs_of_pos hb_pos]
    rw [div_eq_mul_inv, one_div] at hlt
    rw [div_eq_mul_inv]
    exact mul_lt_mul_of_pos_left hlt hb_pos
  have hlt_comb : c * (K * (b : ℝ)) ^ (-(W : ℝ)) < (b : ℝ) / (b : ℝ) ^ (N₀ + W + 1) :=
    hleft.trans_lt hright
  have hpow_lhs : (K * (b : ℝ)) ^ (-(W : ℝ)) = (K ^ W * (b : ℝ) ^ W)⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, mul_pow]
  have hpow_rhs : (b : ℝ) / (b : ℝ) ^ (N₀ + W + 1) = ((b : ℝ) ^ N₀ * (b : ℝ) ^ W)⁻¹ := by
    have hsplit : (b : ℝ) ^ (N₀ + W + 1) = (b : ℝ) * ((b : ℝ) ^ N₀ * (b : ℝ) ^ W) := by
      rw [pow_add, pow_add, pow_one]; ring
    rw [hsplit]
    field_simp [hb_pos.ne']
  rw [hpow_lhs, hpow_rhs] at hlt_comb
  have hbN0_lt : (b : ℝ) ^ N₀ < K ^ W / c := by
    have h1 : c / (K ^ W * (b : ℝ) ^ W) < 1 / ((b : ℝ) ^ N₀ * (b : ℝ) ^ W) := by
      simpa [div_eq_mul_inv] using hlt_comb
    have h2 : c * ((b : ℝ) ^ N₀ * (b : ℝ) ^ W) < K ^ W * (b : ℝ) ^ W := by
      have hd1 : 0 < K ^ W * (b : ℝ) ^ W := by positivity
      have hd2 : 0 < (b : ℝ) ^ N₀ * (b : ℝ) ^ W := by positivity
      have := (div_lt_div_iff₀ hd1 hd2).mp h1
      linarith
    have h3 : c * (b : ℝ) ^ N₀ < K ^ W := by
      have hbW_pos : 0 < (b : ℝ) ^ W := by positivity
      have h2' : (c * (b : ℝ) ^ N₀) * (b : ℝ) ^ W < K ^ W * (b : ℝ) ^ W := by linarith
      exact lt_of_mul_lt_mul_right h2' hbW_pos.le
    exact (lt_div_iff₀ hc_pos).mpr (by linarith)
  have hbN0_ge : (2 : ℝ) ^ N₀ ≤ (b : ℝ) ^ N₀ := pow_le_pow_left₀ zero_le_two hb_ge2R N₀
  linarith

/- ## Section 4: Characterization of Mahler Class `A` as Algebraic Reals -/

private lemma aeval_complex_ofReal (ξ : ℝ) (Q : Polynomial ℤ) :
    Polynomial.aeval (ξ : ℂ) Q = ((Polynomial.aeval ξ Q : ℝ) : ℂ) := by
  change Polynomial.eval₂ (Int.castRingHom ℂ) (Complex.ofRealHom ξ) Q =
    Complex.ofRealHom (Polynomial.eval₂ (Int.castRingHom ℝ) ξ Q)
  rw [Polynomial.hom_eval₂]
  congr 1

/-- Mahler class `A` coincides with the algebraic real numbers `IsAlgebraic ℚ ξ`. -/
theorem isMahlerA_iff_isAlgebraic : ∀ ξ : ℝ, IsMahlerA ξ ↔ IsAlgebraic ℚ ξ := by
  intro ξ
  constructor
  · intro hA
    by_contra htr
    exact not_isMahlerA_of_transcendental htr hA
  · intro hξ
    have hx_int : IsIntegral ℚ ξ := isAlgebraic_iff_isIntegral.mp hξ
    let μ : Polynomial ℚ := minpoly ℚ ξ
    have hμ_irred : Irreducible μ := minpoly.irreducible hx_int
    have hμ_aeval : Polynomial.aeval ξ μ = 0 := minpoly.aeval ℚ ξ
    have hμ_pos : 0 < μ.natDegree := minpoly.natDegree_pos hx_int
    let D : ℕ := ∏ i ∈ μ.support, (μ.coeff i).den
    have hD_pos : 0 < D := Finset.prod_pos fun i _ => (μ.coeff i).pos
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    let P : Polynomial ℤ :=
      ∑ i ∈ μ.support, Polynomial.C ((μ.coeff i).num * ((D / (μ.coeff i).den : ℕ) : ℤ)) *
        Polynomial.X ^ i
    have hP_map : P.map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * μ := by
      ext k
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
      have hP_coeff : P.coeff k =
          ∑ i ∈ μ.support,
            if k = i then (μ.coeff i).num * ((D / (μ.coeff i).den : ℕ) : ℤ) else 0 := by
        dsimp [P]
        rw [Polynomial.finsetSum_coeff]
        exact Finset.sum_congr rfl fun i _ => Polynomial.coeff_C_mul_X_pow _ _ _
      rw [hP_coeff, map_sum]
      simp only [Int.coe_castRingHom]
      by_cases hk : k ∈ μ.support
      · rw [Finset.sum_eq_single k]
        · simp only [↓reduceIte, Int.cast_mul, Int.cast_natCast]
          have hdvd : (μ.coeff k).den ∣ D := Finset.dvd_prod_of_mem _ hk
          have hden_ne : ((μ.coeff k).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (μ.coeff k).pos.ne'
          have hmul_den : ((D / (μ.coeff k).den : ℕ) : ℚ) * ((μ.coeff k).den : ℚ) = (D : ℚ) := by
            exact_mod_cast Nat.div_mul_cancel hdvd
          have hrat : μ.coeff k = ((μ.coeff k).num : ℚ) / ((μ.coeff k).den : ℚ) :=
            (Rat.num_div_den (μ.coeff k)).symm
          conv_rhs => rw [hrat]
          rw [← hmul_den]
          field_simp [hden_ne]
        · intro i _ hik
          simp [Ne.symm hik]
        · exact fun hnot => absurd hk hnot
      · have hzero : ∀ i ∈ μ.support,
            ((if k = i then (μ.coeff i).num * ((D / (μ.coeff i).den : ℕ) : ℤ) else 0 : ℤ) : ℚ) = 0 := by
          intro i hi
          have hik : k ≠ i := fun h => hk (h ▸ hi)
          simp [hik]
        rw [Finset.sum_eq_zero hzero, Polynomial.notMem_support_iff.mp hk, mul_zero]
    have hP_irred : Irreducible (P.map (Int.castRingHom ℚ)) := by
      have hCD_unit : IsUnit (Polynomial.C (D : ℚ)) :=
        Polynomial.isUnit_C.mpr (IsUnit.mk0 (D : ℚ) hD_ne)
      rw [hP_map]
      exact (associated_unit_mul_right μ (Polynomial.C (D : ℚ)) hCD_unit).irreducible hμ_irred
    let d : ℕ := P.natDegree
    have hd_eq : d = μ.natDegree := by
      have hmap_deg : (P.map (Int.castRingHom ℚ)).natDegree = P.natDegree :=
        Polynomial.natDegree_map_eq_of_injective Int.cast_injective P
      have hrhs_deg : (Polynomial.C (D : ℚ) * μ).natDegree = μ.natDegree :=
        Polynomial.natDegree_C_mul hD_ne
      dsimp [d]
      rw [← hmap_deg, hP_map, hrhs_deg]
    have hd_pos : 1 ≤ d := by omega
    have hP_aevalR : Polynomial.aeval ξ P = 0 := by
      rw [← aeval_map_intCast_rat, hP_map, map_mul, hμ_aeval, mul_zero]
    have hP_aevalC : Polynomial.aeval (ξ : ℂ) P = 0 := by
      rw [aeval_complex_ofReal, hP_aevalR, Complex.ofReal_zero]
    have hconst_exp : ∀ n : ℕ, MahlerExponentLE n ξ (((d - 1 : ℕ) : ℝ)) := by
      intro n ε hε
      let Pℂ : Polynomial ℂ := P.map (Int.castRingHom ℂ)
      let K : ℝ := (d : ℝ) * (max 1 |ξ|) ^ (d - 1) *
        (max 1 (polyL2 Pℂ d)) ^ n * (Real.sqrt ((n : ℝ) + 1)) ^ (d - 1)
      have hK_pos : 0 < K := by
        have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
        have hsqrt : 0 < Real.sqrt ((n : ℝ) + 1) := by positivity
        positivity
      refine ⟨K⁻¹, inv_pos.mpr hK_pos, fun R hdeg hne => ?_⟩
      have hR_ne : R ≠ 0 := fun h0 => hne (by simp [h0])
      have hnot_dvd : ¬ (P.map (Int.castRingHom ℚ)) ∣ (R.map (Int.castRingHom ℚ)) := by
        rintro ⟨Q, hQ⟩
        apply hne
        rw [← aeval_map_intCast_rat, hQ, map_mul, aeval_map_intCast_rat, hP_aevalR, zero_mul]
      have hcop : IsCoprime (P.map (Int.castRingHom ℚ)) (R.map (Int.castRingHom ℚ)) :=
        hP_irred.coprime_iff_not_dvd.mpr hnot_dvd
      have hres_ge1 : (1 : ℝ) ≤ ‖((P.resultant R : ℤ) : ℂ)‖ :=
        one_le_norm_resultant_int_of_isCoprime hcop
      have hres_le := norm_resultant_int_le_eval P R le_rfl le_rfl
        (by dsimp [d] at hd_pos; omega : 0 < P.natDegree + R.natDegree) (ξ : ℂ)
      have hxi_norm : ‖(ξ : ℂ)‖ = |ξ| := by rw [Complex.norm_real, Real.norm_eq_abs]
      have hR_normC : ‖Polynomial.aeval (ξ : ℂ) R‖ = |Polynomial.aeval ξ R| := by
        rw [aeval_complex_ofReal, Complex.norm_real, Real.norm_eq_abs]
      rw [hP_aevalC, norm_zero, mul_zero, zero_add, hxi_norm, hR_normC] at hres_le
      have hP_l2 : (polyL2 Pℂ P.natDegree) ^ R.natDegree ≤ (max 1 (polyL2 Pℂ d)) ^ n := by
        have h1 : polyL2 Pℂ P.natDegree ≤ max 1 (polyL2 Pℂ d) := le_max_right 1 _
        exact (pow_le_pow_left₀ (polyL2_nonneg Pℂ _) h1 _).trans
          (pow_le_pow_right₀ (le_max_left 1 _) hdeg)
      have hR_l2 : polyL2 (R.map (Int.castRingHom ℂ)) R.natDegree ≤
          Real.sqrt ((n : ℝ) + 1) * (polyNorm R : ℝ) := by
        have h1 := polyL2_le_sqrt_mul_supNorm (R.map (Int.castRingHom ℂ)) R.natDegree
        have hsup_eq : (R.map (Int.castRingHom ℂ)).supNorm = (polyNorm R : ℝ) := by
          simpa [polySupNormInt] using polySupNormInt_eq_polyNorm R
        have hsqrt_le : Real.sqrt ((R.natDegree : ℝ) + 1) ≤ Real.sqrt ((n : ℝ) + 1) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right hdeg 1)
        rw [hsup_eq] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right hsqrt_le (Nat.cast_nonneg _))
      have hR_l2_pow : (polyL2 (R.map (Int.castRingHom ℂ)) R.natDegree) ^ (d - 1) ≤
          (Real.sqrt ((n : ℝ) + 1)) ^ (d - 1) * (polyNorm R : ℝ) ^ (d - 1) := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (polyL2_nonneg _ _) hR_l2 _
      have hnorm_pos : (0 : ℝ) < (polyNorm R : ℝ) := by
        exact_mod_cast one_le_polyNorm_of_ne_zero hR_ne
      have hnorm_ge1 : (1 : ℝ) ≤ (polyNorm R : ℝ) := by
        exact_mod_cast one_le_polyNorm_of_ne_zero hR_ne
      have hbound1 : (1 : ℝ) ≤ K * (polyNorm R : ℝ) ^ (d - 1) * |Polynomial.aeval ξ R| := by
        refine hres_ge1.trans (hres_le.trans ?_)
        change (d : ℝ) * (max 1 |ξ|) ^ (d - 1) * (polyL2 Pℂ P.natDegree) ^ R.natDegree *
            (polyL2 (R.map (Int.castRingHom ℂ)) R.natDegree) ^ (d - 1) * |Polynomial.aeval ξ R| ≤
          K * (polyNorm R : ℝ) ^ (d - 1) * |Polynomial.aeval ξ R|
        have hcoeff_le :
            (d : ℝ) * (max 1 |ξ|) ^ (d - 1) * (polyL2 Pℂ P.natDegree) ^ R.natDegree *
              (polyL2 (R.map (Int.castRingHom ℂ)) R.natDegree) ^ (d - 1) ≤
            K * (polyNorm R : ℝ) ^ (d - 1) := by
          dsimp [K]
          have hstep1 :
              (d : ℝ) * (max 1 |ξ|) ^ (d - 1) * (polyL2 Pℂ P.natDegree) ^ R.natDegree ≤
                (d : ℝ) * (max 1 |ξ|) ^ (d - 1) * (max 1 (polyL2 Pℂ d)) ^ n :=
            mul_le_mul_of_nonneg_left hP_l2 (by positivity)
          have hstep2 :
              (d : ℝ) * (max 1 |ξ|) ^ (d - 1) * (polyL2 Pℂ P.natDegree) ^ R.natDegree *
                  (polyL2 (R.map (Int.castRingHom ℂ)) R.natDegree) ^ (d - 1) ≤
                (d : ℝ) * (max 1 |ξ|) ^ (d - 1) * (max 1 (polyL2 Pℂ d)) ^ n *
                  ((Real.sqrt ((n : ℝ) + 1)) ^ (d - 1) * (polyNorm R : ℝ) ^ (d - 1)) :=
            mul_le_mul hstep1 hR_l2_pow (pow_nonneg (polyL2_nonneg _ _) _) (by positivity)
          exact hstep2.trans_eq (by ring)
        exact mul_le_mul_of_nonneg_right hcoeff_le (abs_nonneg _)
      have hden_pos : 0 < K * (polyNorm R : ℝ) ^ (d - 1) := by positivity
      have hinv_le_abs : (K * (polyNorm R : ℝ) ^ (d - 1))⁻¹ ≤ |Polynomial.aeval ξ R| := by
        rw [← one_div, div_le_iff₀ hden_pos]
        linarith
      have hrpow_le : (polyNorm R : ℝ) ^ (-(((d - 1 : ℕ) : ℝ) + ε)) ≤
          ((polyNorm R : ℝ) ^ (d - 1))⁻¹ := by
        rw [← Real.rpow_natCast (polyNorm R : ℝ) (d - 1), ← Real.rpow_neg hnorm_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le hnorm_ge1 (by linarith)
      have hinv_eq : K⁻¹ * ((polyNorm R : ℝ) ^ (d - 1))⁻¹ = (K * (polyNorm R : ℝ) ^ (d - 1))⁻¹ := by
        rw [← mul_inv_rev, mul_comm _ K]
      calc K⁻¹ * (polyNorm R : ℝ) ^ (-(((d - 1 : ℕ) : ℝ) + ε))
          ≤ K⁻¹ * ((polyNorm R : ℝ) ^ (d - 1))⁻¹ :=
            mul_le_mul_of_nonneg_left hrpow_le (inv_nonneg.mpr hK_pos.le)
        _ = (K * (polyNorm R : ℝ) ^ (d - 1))⁻¹ := hinv_eq
        _ ≤ |Polynomial.aeval ξ R| := hinv_le_abs
    intro δ hδ
    let n₀ : ℕ := Nat.ceil (((d - 1 : ℕ) : ℝ) / δ) + 1
    refine ⟨n₀, fun n hn => ?_⟩
    have hn_ge : ((d - 1 : ℕ) : ℝ) / δ ≤ (n : ℝ) := by
      have h1 : ((d - 1 : ℕ) : ℝ) / δ ≤ (Nat.ceil (((d - 1 : ℕ) : ℝ) / δ) : ℝ) := Nat.le_ceil _
      have h2 : (n₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h3 : (Nat.ceil (((d - 1 : ℕ) : ℝ) / δ) : ℝ) ≤ (n₀ : ℝ) := by
        exact_mod_cast (by dsimp [n₀]; omega : Nat.ceil (((d - 1 : ℕ) : ℝ) / δ) ≤ n₀)
      linarith
    have hw_le : ((d - 1 : ℕ) : ℝ) ≤ δ * (n : ℝ) := by
      linarith [(div_le_iff₀ hδ).mp hn_ge]
    exact mahlerExponentLE_mono_w hw_le (hconst_exp n)

/- ## Section 5: Controls for `Real.sqrt 2` and the Evaluation Guard -/

/-- Positive control: `Real.sqrt 2` belongs to Mahler class `A`. -/
theorem o3_isMahlerA_sqrt_two : IsMahlerA (Real.sqrt 2) := by
  rw [isMahlerA_iff_isAlgebraic]
  refine ⟨Polynomial.X ^ 2 - Polynomial.C (2 : ℚ), ?_, ?_⟩
  · intro h0
    have hc2 : (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)).coeff 2 = 1 := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      simp
    rw [h0, Polynomial.coeff_zero] at hc2
    norm_num at hc2
  · rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    norm_num [Real.sq_sqrt]

/-- Positive control: `Real.sqrt 2` is not in Mahler class `U`. -/
theorem o3_not_isMahlerU_sqrt_two : ¬ IsMahlerU (Real.sqrt 2) := by
  intro hU
  exact (mahler_classes_partition_real (Real.sqrt 2)).2.2.2.1 ⟨o3_isMahlerA_sqrt_two, hU⟩

/-- Unguarded Mahler exponent predicate omitting the `Polynomial.aeval ξ R ≠ 0` hypothesis. -/
def UnguardedMahlerExponentLE (n : ℕ) (ξ w : ℝ) : Prop :=
  ∀ ε > 0, ∃ c > 0, ∀ R : Polynomial ℤ, R ≠ 0 → R.natDegree ≤ n →
    c * (PiTower.Round8BivariateGelfondResultant.polyNorm R : ℝ) ^ (-(w + ε)) ≤
      |Polynomial.aeval ξ R|

/-- Negative control: without the `Polynomial.aeval ξ R ≠ 0` guard, `Real.sqrt 2` fails the
Mahler exponent inequality at degree `2` for every `w : ℝ` via `R = X ^ 2 - C 2`. -/
theorem o3_unguarded_fails_at_sqrt_two_deg_two (w : ℝ) :
    ¬ UnguardedMahlerExponentLE 2 (Real.sqrt 2) w := by
  intro hU
  obtain ⟨c, hc_pos, hc⟩ := hU 1 zero_lt_one
  let R : Polynomial ℤ := Polynomial.X ^ 2 - Polynomial.C 2
  have hR_ne : R ≠ 0 := by
    intro h0
    have hc1 : (Polynomial.X ^ 2 : Polynomial ℤ).coeff 2 = 1 := by simp
    have hc2 : (Polynomial.C (2 : ℤ)).coeff 2 = 0 := by rw [Polynomial.coeff_C]; simp
    have hcR : R.coeff 2 = 1 := by
      change (Polynomial.X ^ 2 : Polynomial ℤ).coeff 2 - (Polynomial.C (2 : ℤ)).coeff 2 = 1
      rw [hc1, hc2, sub_zero]
    rw [h0, Polynomial.coeff_zero] at hcR
    omega
  have hR_deg : R.natDegree ≤ 2 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact Polynomial.natDegree_X_pow_le 2
    · simp
  have hbound := hc R hR_ne hR_deg
  have haev : Polynomial.aeval (Real.sqrt 2) R = 0 := by
    dsimp [R]
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    norm_num [Real.sq_sqrt]
  have hnorm_pos : (0 : ℝ) < (polyNorm R : ℝ) := by
    exact_mod_cast one_le_polyNorm_of_ne_zero hR_ne
  have hrpow_pos : (0 : ℝ) < (polyNorm R : ℝ) ^ (-(w + 1)) := Real.rpow_pos_of_pos hnorm_pos _
  rw [haev, abs_zero] at hbound
  linarith [mul_pos hc_pos hrpow_pos]

/-- Negative control: omitting the `Polynomial.aeval ξ R ≠ 0` guard misclassifies
`Real.sqrt 2` as a `U`-number at degree `n = 2`. -/
theorem o3_unguarded_classifies_sqrt_two_as_U :
    ∃ n ≥ 1, ∀ w : ℝ, ¬ UnguardedMahlerExponentLE n (Real.sqrt 2) w :=
  ⟨2, by decide, o3_unguarded_fails_at_sqrt_two_deg_two⟩

end PiTower.Staging.W15B1MahlerClassificationStage1
