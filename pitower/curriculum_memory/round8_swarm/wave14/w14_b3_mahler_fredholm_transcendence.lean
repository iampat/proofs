import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.NumberTheory.NumberField.House
import PiTower.Verified.SchneiderEngine

/-!
# Round 8 Wave 14 (`w14_b3_mahler_fredholm_transcendence`): Mahler Transcendence of Fredholm Series

Unconditional formalization via Mahler's functional-equation method of the transcendence of the
Fredholm series `∑' k : ℕ, α ^ (d ^ k)` for `2 ≤ d` and nonzero algebraic `α : ℂ` with `‖α‖ < 1`.

## Reused Lemmas from `PiTower.Verified.SchneiderEngine` and `Mathlib.NumberTheory.NumberField.House`
- `PiTower.SchneiderEngine.exists_pos_nat_mul_isIntegral`
- `PiTower.SchneiderEngine.one_le_norm_algebraNorm_of_ne_zero`
- `NumberField.house`, `NumberField.house_nonneg`, `NumberField.house_add_le`,
  `NumberField.house_mul_le`, `NumberField.house_pow`, `NumberField.house_intCast`,
  `NumberField.house_sum_le_sum_house`, `NumberField.norm_norm_le_norm_mul_house_pow`

## Headline Statements
- Stage Gate 1: `fredholmPS_expand`, `fredholmPS_transcendental_over_poly`
- Stage Gate 2: `exists_auxiliary_int_poly_vanishing`
- General theorem: `transcendental_fredholm_mahler_series`
- Rational milestones: `transcendental_kempner_mahler`, `transcendental_kempner_mahler_two`
- O3 controls: `o3_fredholm_fails_at_zero`, `o3_linear_exponent_series_rational`,
  `o3_fredholm_needs_algebraic_alpha`
-/

namespace PiTower.Staging.W14B3MahlerFredholm

open scoped Polynomial NumberField
open Polynomial Complex Filter

/-! ## Section 1 (Stage Gate 1): Formal Fredholm Series and Function-Field Transcendence -/

/-- Formal Fredholm power series `∑_{k ≥ 0} X ^ (d ^ k)` over a commutative ring `R`. -/
noncomputable def fredholmPS (R : Type*) [CommRing R] (d : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n => by classical exact if ∃ k : ℕ, d ^ k = n then (1 : R) else 0

private theorem coeff_fredholmPS {R : Type*} [CommRing R] (d n : ℕ) :
    PowerSeries.coeff n (fredholmPS R d) =
      by classical exact if ∃ k : ℕ, d ^ k = n then (1 : R) else 0 := by
  classical
  simp [fredholmPS]

private theorem map_fredholmPS {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (d : ℕ) :
    PowerSeries.map φ (fredholmPS R d) = fredholmPS S d := by
  classical
  ext n; rw [PowerSeries.coeff_map, coeff_fredholmPS, coeff_fredholmPS]; split_ifs <;> simp

private theorem coe_polynomial_expand {R : Type*} [CommRing R] (d : ℕ) (hd : d ≠ 0) (A : R[X]) :
    ((Polynomial.expand R d A : R[X]) : PowerSeries R) = (A : PowerSeries R).expand d hd := by
  ext n; rw [Polynomial.coeff_coe, Polynomial.coeff_expand (Nat.pos_of_ne_zero hd),
    PowerSeries.coeff_expand, Polynomial.coeff_coe]

/-- The formal Fredholm series satisfies `f(X^d) = f(X) - X` for every `d ≥ 2`. -/
theorem fredholmPS_expand (R : Type*) [CommRing R] {d : ℕ} (hd : 2 ≤ d) :
    (fredholmPS R d).expand d (by omega) = fredholmPS R d - PowerSeries.X := by
  classical
  ext n
  rw [PowerSeries.coeff_expand, map_sub, coeff_fredholmPS, coeff_fredholmPS, PowerSeries.coeff_X]
  rcases n with _ | _ | m
  · simp [show d ≠ 0 by omega]
  · have hndvd : ¬ d ∣ 1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have h1 : ∃ k : ℕ, d ^ k = 1 := ⟨0, pow_zero d⟩
    simp [hndvd]
  · set n := m + 2
    have hX0 : (if n = 1 then (1 : R) else 0) = 0 := by split_ifs <;> first | omega | rfl
    rw [hX0, sub_zero]
    have hiff : (d ∣ n ∧ ∃ k : ℕ, d ^ k = n / d) ↔ (∃ k : ℕ, d ^ k = n) :=
      ⟨fun ⟨hdvd, k, hk⟩ => ⟨k + 1, by rw [pow_succ', hk, Nat.mul_div_cancel' hdvd]⟩,
       fun ⟨k, hk⟩ => by
         rcases k with _ | k
         · simp at hk; omega
         · have hmul : n = d * d ^ k := by rw [← hk, pow_succ']
           exact ⟨⟨d ^ k, hmul⟩, k, by rw [hmul, Nat.mul_div_cancel_left _ (by omega)]⟩⟩
    by_cases hdvd : d ∣ n
    · simp only [hdvd, ↓reduceIte]
      by_cases hex : ∃ k : ℕ, d ^ k = n / d
      · simp [hex, hiff.mp ⟨hdvd, hex⟩]
      · simp [hex, show ¬ ∃ k : ℕ, d ^ k = n from fun h => hex (hiff.mpr h).2]
    · simp [hdvd, show ¬ ∃ k : ℕ, d ^ k = n from fun h => hdvd (hiff.mpr h).1]

private theorem pow_X_sub_C_coeff_eq_zero {R : Type*} [CommRing R] (a : R) {j k : ℕ}
    (hjk : j < k) : ((Polynomial.X - Polynomial.C a) ^ j).coeff k = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt <|
    (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left j (Polynomial.natDegree_X_sub_C_le a))).trans_lt
      (by simpa using hjk)

private theorem pow_X_sub_C_coeff_self {R : Type*} [CommRing R] (a : R) (j : ℕ) :
    ((Polynomial.X - Polynomial.C a) ^ j).coeff j = 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X,
      Polynomial.coeff_mul_C, pow_X_sub_C_coeff_eq_zero a (Nat.lt_succ_self j), ih]
    simp

private theorem pow_X_sub_C_coeff_pred {R : Type*} [CommRing R] (a : R) :
    ∀ m : ℕ, 1 ≤ m → ((Polynomial.X - Polynomial.C a) ^ m).coeff (m - 1) = -((m : R) * a) := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simp
    · have hih := ih (by omega)
      rw [show (m + 1 + 1 - 1 : ℕ) = m + 1 from rfl, pow_succ, mul_sub, Polynomial.coeff_sub,
        Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
      change ((Polynomial.X - Polynomial.C a) ^ (m + 1)).coeff ((m + 1) - 1) -
          ((Polynomial.X - Polynomial.C a) ^ (m + 1)).coeff (m + 1) * a = -(((m + 2 : ℕ) : R) * a)
      rw [hih, pow_X_sub_C_coeff_self]; push_cast; ring

/-- Stage Gate 1: for `2 ≤ d` and any field `F` of characteristic `0`, the formal Fredholm
power series `fredholmPS F d` is transcendental over `F[X]`. -/
theorem fredholmPS_transcendental_over_poly {F : Type*} [Field F] [CharZero F]
    {d : ℕ} (hd : 2 ≤ d) (P : (F[X])[X]) (hP : P ≠ 0) :
    P.eval₂ Polynomial.coeToPowerSeries.ringHom (fredholmPS F d) ≠ 0 := by
  classical
  let φ : F[X] →+* PowerSeries F := Polynomial.coeToPowerSeries.ringHom
  let f : PowerSeries F := fredholmPS F d
  have hd0 : d ≠ 0 := by omega
  intro hrel
  have hex : ∃ m : ℕ, ∃ Q : (F[X])[X], Q ≠ 0 ∧ Q.natDegree = m ∧ Q.eval₂ φ f = 0 :=
    ⟨P.natDegree, P, hP, rfl, hrel⟩
  let m : ℕ := Nat.find hex
  obtain ⟨P₀, hP₀_ne, hP₀_deg, hP₀_eval⟩ := Nat.find_spec hex
  change P₀.natDegree = m at hP₀_deg
  have hm_min : ∀ Q : (F[X])[X], Q ≠ 0 → Q.eval₂ φ f = 0 → m ≤ Q.natDegree := by
    intro Q hQ_ne hQ_eval
    exact Nat.find_min' hex ⟨Q, hQ_ne, rfl, hQ_eval⟩
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hP₀_c : P₀ = Polynomial.C (P₀.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (hP₀_deg.trans (by omega))
    have hcoeff_ne : P₀.coeff 0 ≠ 0 := fun hc => hP₀_ne (by rw [hP₀_c, hc, map_zero])
    have hev : P₀.eval₂ φ f = (P₀.coeff 0 : PowerSeries F) := by
      conv_lhs => rw [hP₀_c]
      simp [φ]
    rw [hev, Polynomial.coe_eq_zero_iff] at hP₀_eval
    exact hcoeff_ne hP₀_eval
  let A_m : F[X] := P₀.coeff m
  have hAm_ne : A_m ≠ 0 := by
    dsimp only [A_m]; rw [← hP₀_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr hP₀_ne
  let A_prev : F[X] := P₀.coeff (m - 1)
  let expHom : F[X] →+* F[X] := (Polynomial.expand F d).toRingHom
  let P_exp : (F[X])[X] := P₀.map expHom
  let Q₀ : (F[X])[X] := P_exp.comp (Polynomial.X - Polynomial.C (Polynomial.X : F[X]))
  have hQ₀_eval : Q₀.eval₂ φ f = 0 := by
    have hcomp : Q₀.eval₂ φ f = P_exp.eval₂ φ (f - PowerSeries.X) := by
      dsimp only [Q₀]; rw [Polynomial.eval₂_comp]; simp [φ]
    have hmap : P_exp.eval₂ φ (f.expand d hd0) = (P₀.eval₂ φ f).expand d hd0 := by
      dsimp only [P_exp]
      rw [Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow]; congr 1
      simpa [φ, expHom] using coe_polynomial_expand d hd0 (P₀.coeff j)
    rw [hcomp, (fredholmPS_expand F hd).symm, hmap, hP₀_eval, map_zero]
  have hPexp_deg : P_exp.natDegree < m + 1 :=
    lt_of_le_of_lt Polynomial.natDegree_map_le (by omega)
  have hQ₀_sum : Q₀ = ∑ j ∈ Finset.range (m + 1),
      Polynomial.C (Polynomial.expand F d (P₀.coeff j)) *
        (Polynomial.X - Polynomial.C (Polynomial.X : F[X])) ^ j := by
    dsimp only [Q₀]
    rw [Polynomial.comp, Polynomial.eval₂_eq_sum_range' (f := Polynomial.C) hPexp_deg]
    exact Finset.sum_congr rfl fun j _ => by simp [P_exp, expHom, Polynomial.coeff_map]
  have hQ₀_coeff_gt : ∀ k : ℕ, m < k → Q₀.coeff k = 0 := fun k hk => by
    rw [hQ₀_sum, Polynomial.finsetSum_coeff]
    exact Finset.sum_eq_zero fun j hj => by
      rw [Polynomial.coeff_C_mul,
        pow_X_sub_C_coeff_eq_zero _ (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hk),
        mul_zero]
  have hQ₀_coeff_m : Q₀.coeff m = Polynomial.expand F d A_m := by
    rw [hQ₀_sum, Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
    · rw [Polynomial.coeff_C_mul, pow_X_sub_C_coeff_self, mul_one]
    · intro j hj hjm
      have hj_lt : j < m := by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega
      rw [Polynomial.coeff_C_mul, pow_X_sub_C_coeff_eq_zero _ hj_lt, mul_zero]
    · exact fun h => False.elim (h (Finset.mem_range.mpr (Nat.lt_succ_self m)))
  have hQ₀_coeff_pred : Q₀.coeff (m - 1) = Polynomial.expand F d A_prev - ((m : F[X]) * Polynomial.X) * Polynomial.expand F d A_m := by
    rw [hQ₀_sum, Polynomial.finsetSum_coeff]
    have hpred_mem : m - 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_range_succ, add_comm, ← Finset.add_sum_erase _ _ hpred_mem]
    have hrest : ∑ j ∈ (Finset.range m).erase (m - 1),
        (Polynomial.C (Polynomial.expand F d (P₀.coeff j)) * (Polynomial.X - Polynomial.C (Polynomial.X : F[X])) ^ j).coeff (m - 1) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have := (Finset.mem_erase.mp hj).1; have := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
        rw [Polynomial.coeff_C_mul, pow_X_sub_C_coeff_eq_zero _ (by omega), mul_zero]
    rw [hrest, add_zero, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, pow_X_sub_C_coeff_pred _ m hm_pos, pow_X_sub_C_coeff_self]
    change Polynomial.expand F d A_m * -((m : F[X]) * Polynomial.X) + Polynomial.expand F d A_prev * 1 =
      Polynomial.expand F d A_prev - ((m : F[X]) * Polynomial.X) * Polynomial.expand F d A_m; ring
  let R : (F[X])[X] := Polynomial.C (Polynomial.expand F d A_m) * P₀ - Polynomial.C A_m * Q₀
  have hR_eval : R.eval₂ φ f = 0 := by dsimp only [R]; simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, hP₀_eval, hQ₀_eval, mul_zero, sub_zero]
  have hR_zero_ge : ∀ k : ℕ, m ≤ k → R.coeff k = 0 := fun k hk => by
    dsimp only [R]; rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    rcases eq_or_lt_of_le hk with rfl | hk_gt
    · rw [hQ₀_coeff_m]; change Polynomial.expand F d A_m * A_m - A_m * Polynomial.expand F d A_m = 0; ring
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hP₀_deg.symm ▸ hk_gt), hQ₀_coeff_gt k hk_gt, mul_zero, mul_zero, sub_zero]
  have hR_zero : R = 0 := by
    by_contra hR_ne
    have hR_deg_lt : R.natDegree < m := by by_contra hge; push Not at hge; exact (Polynomial.leadingCoeff_ne_zero.mpr hR_ne) (hR_zero_ge R.natDegree hge)
    have := hm_min R hR_ne hR_eval; omega
  have hR_pred : R.coeff (m - 1) = 0 := by rw [hR_zero, Polynomial.coeff_zero]
  dsimp only [R] at hR_pred
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, hQ₀_coeff_pred] at hR_pred
  change Polynomial.expand F d A_m * A_prev - A_m * (Polynomial.expand F d A_prev - ((m : F[X]) * Polynomial.X) * Polynomial.expand F d A_m) = 0 at hR_pred
  have hid' : A_m * Polynomial.expand F d A_prev - Polynomial.expand F d A_m * A_prev = (m : F[X]) * Polynomial.X * A_m * Polynomial.expand F d A_m := by linear_combination -hR_pred
  have hm_poly_ne : (m : F[X]) ≠ 0 := by
    rw [← Polynomial.C_eq_natCast]; exact Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
  have hexpAm_ne : Polynomial.expand F d A_m ≠ 0 :=
    (Polynomial.expand_ne_zero (Nat.pos_of_ne_zero hd0)).mpr hAm_ne
  have hRHS_ne : (m : F[X]) * Polynomial.X * A_m * Polynomial.expand F d A_m ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hm_poly_ne Polynomial.X_ne_zero) hAm_ne) hexpAm_ne
  let a := A_m.natDegree
  have hRHS_deg : ((m : F[X]) * Polynomial.X * A_m * Polynomial.expand F d A_m).natDegree =
      1 + a + a * d := by
    have hm_deg : ((m : F[X])).natDegree = 0 := by
      rw [← Polynomial.C_eq_natCast]; exact Polynomial.natDegree_C ((m : ℕ) : F)
    rw [Polynomial.natDegree_mul (mul_ne_zero (mul_ne_zero hm_poly_ne Polynomial.X_ne_zero) hAm_ne)
        hexpAm_ne, Polynomial.natDegree_mul (mul_ne_zero hm_poly_ne Polynomial.X_ne_zero) hAm_ne,
      Polynomial.natDegree_mul hm_poly_ne Polynomial.X_ne_zero, hm_deg, Polynomial.natDegree_X,
      Polynomial.natDegree_expand, zero_add]
  have hAprev_ne : A_prev ≠ 0 := fun h0 =>
    hRHS_ne (by rw [h0, map_zero, mul_zero, mul_zero, sub_zero] at hid'; exact hid'.symm)
  have hexpAprev_ne : Polynomial.expand F d A_prev ≠ 0 :=
    (Polynomial.expand_ne_zero (Nat.pos_of_ne_zero hd0)).mpr hAprev_ne
  let b := A_prev.natDegree
  have hT1_deg : (A_m * Polynomial.expand F d A_prev).natDegree = a + b * d := by
    rw [Polynomial.natDegree_mul hAm_ne hexpAprev_ne, Polynomial.natDegree_expand]
  have hT2_deg : (Polynomial.expand F d A_m * A_prev).natDegree = a * d + b := by
    rw [Polynomial.natDegree_mul hexpAm_ne hAprev_ne, Polynomial.natDegree_expand]
  rcases le_or_gt b a with hba | hab
  · have hLHS_le : (A_m * Polynomial.expand F d A_prev - Polynomial.expand F d A_m * A_prev).natDegree ≤
        a + a * d := (Polynomial.natDegree_sub_le _ _).trans <| max_le
      (by rw [hT1_deg]; exact Nat.add_le_add_left (Nat.mul_le_mul_right d hba) a)
      (by rw [hT2_deg]; exact (Nat.add_le_add_left hba (a * d)).trans_eq (add_comm _ _))
    rw [hid', hRHS_deg] at hLHS_le; omega
  · have hT2_lt : (Polynomial.expand F d A_m * A_prev).natDegree <
        (A_m * Polynomial.expand F d A_prev).natDegree := by rw [hT1_deg, hT2_deg]; nlinarith
    have hLHS_eq : (A_m * Polynomial.expand F d A_prev - Polynomial.expand F d A_m * A_prev).natDegree =
        a + b * d := by rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hT2_lt, hT1_deg]
    rw [hid', hRHS_deg] at hLHS_eq; nlinarith

/-! ## Section 2 (Stage Gate 2): Fixed-`L` Integer Auxiliary Polynomial and Vanishing Order -/

/-- Formal bivariate polynomial evaluated at `(X, fredholmPS R d)`. -/
noncomputable def auxPS {R : Type*} [CommRing R] (d L : ℕ)
    (c : Fin (L + 1) × Fin (L + 1) → R) : PowerSeries R :=
  ∑ i : Fin (L + 1), ∑ j : Fin (L + 1),
    PowerSeries.C (c (i, j)) * PowerSeries.X ^ i.1 * (fredholmPS R d) ^ j.1

private theorem map_auxPS {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (d L : ℕ)
    (c : Fin (L + 1) × Fin (L + 1) → R) :
    PowerSeries.map φ (auxPS d L c) = auxPS d L (fun p => φ (c p)) := by
  simp only [auxPS, map_sum, map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_X,
    map_fredholmPS]

/-- Stage Gate 2: for every `d ≥ 2` and `L : ℕ`, there exist a nonzero integer coefficient
matrix `c` and a vanishing order `V ≥ (L + 1) * (L + 1) - 1` such that `auxPS d L c` over `ℂ`
vanishes strictly before degree `V` and has nonzero `V`-th Taylor coefficient. -/
theorem exists_auxiliary_int_poly_vanishing {d : ℕ} (hd : 2 ≤ d) (L : ℕ) :
    ∃ (c : Fin (L + 1) × Fin (L + 1) → ℤ) (V : ℕ),
      c ≠ 0 ∧
      (L + 1) * (L + 1) - 1 ≤ V ∧
      PowerSeries.coeff V (auxPS d L (fun p => (c p : ℂ))) ≠ 0 ∧
      ∀ n < V, PowerSeries.coeff n (auxPS d L (fun p => (c p : ℂ))) = 0 := by
  classical
  let N : ℕ := (L + 1) * (L + 1) - 1
  let T : (Fin (L + 1) × Fin (L + 1) → ℚ) →ₗ[ℚ] (Fin N → ℚ) :=
    { toFun := fun c m => PowerSeries.coeff m.1 (auxPS d L c)
      map_add' := fun c₁ c₂ => by
        ext m
        simp only [auxPS, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        ext m
        simp only [auxPS, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum,
          PowerSeries.coeff_C_mul, RingHom.id_apply] }
  have hdim_lt : Module.finrank ℚ (Fin N → ℚ) <
      Module.finrank ℚ (Fin (L + 1) × Fin (L + 1) → ℚ) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin]
    dsimp only [N]
    have hpos : 1 ≤ (L + 1) * (L + 1) := by nlinarith
    omega
  obtain ⟨c_Q, hc_Q_mem, hc_Q_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt hdim_lt)
  have hTc_Q : T c_Q = 0 := LinearMap.mem_ker.mp hc_Q_mem
  let M : ℕ := ∏ p : Fin (L + 1) × Fin (L + 1), (c_Q p).den
  have hM_pos : 0 < M := Finset.prod_pos fun p _ => (c_Q p).pos
  let c_Z : Fin (L + 1) × Fin (L + 1) → ℤ := fun p => (c_Q p).num * ((M / (c_Q p).den : ℕ) : ℤ)
  have hcZ_eq : ∀ p, ((c_Z p : ℤ) : ℚ) = (M : ℚ) * c_Q p := fun p => by
    have hdvd : (c_Q p).den ∣ M := Finset.dvd_prod_of_mem _ (Finset.mem_univ p)
    have hden_ne : ((c_Q p).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c_Q p).pos.ne'
    have hrat : ((c_Q p).num : ℚ) / ((c_Q p).den : ℚ) = c_Q p := Rat.num_div_den (c_Q p)
    dsimp only [c_Z]
    rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd hden_ne]
    calc ((c_Q p).num : ℚ) * ((M : ℚ) / ((c_Q p).den : ℚ))
        = (M : ℚ) * (((c_Q p).num : ℚ) / ((c_Q p).den : ℚ)) := by ring
      _ = (M : ℚ) * c_Q p := by rw [hrat]
  have hcZ_ne : c_Z ≠ 0 := fun h0 => hc_Q_ne <| by
    ext p
    have hp0 : ((c_Z p : ℤ) : ℚ) = 0 := by rw [h0]; simp
    rw [hcZ_eq p, mul_eq_zero] at hp0
    exact hp0.resolve_left (Nat.cast_ne_zero.mpr hM_pos.ne')
  have haux_Z_Q : auxPS d L (fun p => (c_Z p : ℚ)) = PowerSeries.C (M : ℚ) * auxPS d L c_Q := by
    simp only [auxPS, hcZ_eq, map_mul, Finset.mul_sum, mul_assoc]
  let E_C : PowerSeries ℂ := auxPS d L (fun p => (c_Z p : ℂ))
  have hE_map : PowerSeries.map (Rat.castHom ℂ) (auxPS d L (fun p => (c_Z p : ℚ))) = E_C := by
    rw [map_auxPS]; rfl
  have hE_lt : ∀ n < N, PowerSeries.coeff n E_C = 0 := fun n hn => by
    have hQn : PowerSeries.coeff n (auxPS d L c_Q) = 0 := by simpa [T] using congrFun hTc_Q ⟨n, hn⟩
    rw [← hE_map, PowerSeries.coeff_map, haux_Z_Q, PowerSeries.coeff_C_mul, hQn, mul_zero, map_zero]
  let P_poly : (ℂ[X])[X] := ∑ j : Fin (L + 1),
    Polynomial.C (∑ i : Fin (L + 1), Polynomial.C (c_Z (i, j) : ℂ) * Polynomial.X ^ i.1) *
      Polynomial.X ^ j.1
  have hP_ne : P_poly ≠ 0 := by
    obtain ⟨⟨i₀, j₀⟩, hp₀⟩ : ∃ p, c_Z p ≠ 0 := by
      by_contra h; push Not at h; exact hcZ_ne (funext h)
    intro hP0
    have hj0 : P_poly.coeff j₀.1 = 0 := by rw [hP0, Polynomial.coeff_zero]
    have hcoeff_j : P_poly.coeff j₀.1 =
        ∑ i : Fin (L + 1), Polynomial.C (c_Z (i, j₀) : ℂ) * Polynomial.X ^ i.1 := by
      dsimp only [P_poly]
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j₀]
      · rw [Polynomial.coeff_C_mul_X_pow]; simp
      · intro j _ hjne; rw [Polynomial.coeff_C_mul_X_pow]
        split_ifs with h <;> [exact absurd (Fin.ext h.symm) hjne; rfl]
      · exact fun h => False.elim (h (Finset.mem_univ j₀))
    have hcoeff_ij : (P_poly.coeff j₀.1).coeff i₀.1 = (c_Z (i₀, j₀) : ℂ) := by
      rw [hcoeff_j, Polynomial.finsetSum_coeff, Finset.sum_eq_single i₀]
      · rw [Polynomial.coeff_C_mul_X_pow]; simp
      · intro i _ hine; rw [Polynomial.coeff_C_mul_X_pow]
        split_ifs with h <;> [exact absurd (Fin.ext h.symm) hine; rfl]
      · exact fun h => False.elim (h (Finset.mem_univ i₀))
    exact hp₀ (Int.cast_eq_zero.mp (by rw [← hcoeff_ij, hj0, Polynomial.coeff_zero]))
  have hP_eval : P_poly.eval₂ Polynomial.coeToPowerSeries.ringHom (fredholmPS ℂ d) = E_C := by
    let ev := Polynomial.eval₂RingHom Polynomial.coeToPowerSeries.ringHom (fredholmPS ℂ d)
    change ev P_poly = E_C
    dsimp only [P_poly, E_C, auxPS]; rw [map_sum]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow]
    simp only [ev, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]
    rw [map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul,
        Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
  have hE_ne : E_C ≠ 0 := hP_eval ▸ fredholmPS_transcendental_over_poly hd P_poly hP_ne
  have hex_n : ∃ n : ℕ, PowerSeries.coeff n E_C ≠ 0 := by
    by_contra h; push Not at h; exact hE_ne (by ext n; exact h n)
  let V : ℕ := Nat.find hex_n
  have hV_zero : ∀ n < V, PowerSeries.coeff n (auxPS d L (fun p => (c_Z p : ℂ))) = 0 := by
    intro n hn; by_contra hne; exact Nat.find_min hex_n hn hne
  refine ⟨c_Z, V, hcZ_ne, ?_, Nat.find_spec hex_n, hV_zero⟩
  by_contra hlt; push Not at hlt; exact Nat.find_spec hex_n (hE_lt V hlt)

/-! ## Section 3: Series Evaluation, Functional Equation, and Taylor Asymptotic -/

private theorem lt_pow_self_of_two_le {d : ℕ} (hd : 2 ≤ d) (k : ℕ) : k < d ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := Nat.one_le_pow k d (by omega)
    have : 2 * d ^ k ≤ d ^ (k + 1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ hd
    omega

private theorem summable_norm_fredholm {d : ℕ} (hd : 2 ≤ d) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun k : ℕ => ‖z ^ (d ^ k)‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun k => by
      rw [norm_pow]
      exact pow_le_pow_of_le_one (norm_nonneg z) hz.le (lt_pow_self_of_two_le hd k).le)
    (summable_geometric_of_lt_one (norm_nonneg z) hz)

private theorem fredholm_tsum_pow_eq {d : ℕ} (hd : 2 ≤ d) {α : ℂ} (hα : ‖α‖ < 1) (k : ℕ) :
    (∑' n : ℕ, (α ^ (d ^ k)) ^ (d ^ n)) =
      (∑' n : ℕ, α ^ (d ^ n)) - ∑ r ∈ Finset.range k, α ^ (d ^ r) := by
  have hsplit := (summable_norm_fredholm hd hα).of_norm.sum_add_tsum_nat_add k
  have heq : (fun n : ℕ => (α ^ (d ^ k)) ^ (d ^ n)) = fun n : ℕ => α ^ (d ^ (n + k)) := by
    funext n; rw [← pow_mul, mul_comm (d ^ k) (d ^ n), ← pow_add]
  rw [heq]; exact eq_sub_of_add_eq' hsplit

private def EvalPS (S : PowerSeries ℂ) (z val : ℂ) : Prop :=
  Summable (fun n : ℕ => ‖PowerSeries.coeff n S * z ^ n‖) ∧ (∑' n : ℕ, PowerSeries.coeff n S * z ^ n) = val

private theorem evalPS_C (a z : ℂ) : EvalPS (PowerSeries.C a) z a := by
  have h0 : ∀ n ∉ ({0} : Finset ℕ), PowerSeries.coeff n (PowerSeries.C a) * z ^ n = 0 := fun n hn => by
    simp [PowerSeries.coeff_C_of_ne_zero (by simpa using hn)]
  exact ⟨summable_of_ne_finset_zero (s := {0}) fun n hn => by simp [h0 n hn],
    by rw [tsum_eq_sum h0]; simp⟩

private theorem evalPS_X (z : ℂ) : EvalPS PowerSeries.X z z := by
  have h0 : ∀ n ∉ ({1} : Finset ℕ), PowerSeries.coeff n (PowerSeries.X : PowerSeries ℂ) * z ^ n = 0 :=
    fun n hn => by simp [PowerSeries.coeff_X, show n ≠ 1 by simpa using hn]
  exact ⟨summable_of_ne_finset_zero (s := {1}) fun n hn => by simp [h0 n hn],
    by rw [tsum_eq_sum h0]; simp⟩

private theorem evalPS_add {S₁ S₂ : PowerSeries ℂ} {z v₁ v₂ : ℂ}
    (h₁ : EvalPS S₁ z v₁) (h₂ : EvalPS S₂ z v₂) : EvalPS (S₁ + S₂) z (v₁ + v₂) :=
  ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => by rw [map_add, add_mul]; exact norm_add_le _ _) (h₁.1.add h₂.1),
   by have heq : (fun n : ℕ => PowerSeries.coeff n (S₁ + S₂) * z ^ n) =
        fun n => PowerSeries.coeff n S₁ * z ^ n + PowerSeries.coeff n S₂ * z ^ n :=
        funext fun n => by rw [map_add, add_mul]
      rw [heq, h₁.1.of_norm.tsum_add h₂.1.of_norm, h₁.2, h₂.2]⟩

private theorem evalPS_mul {S₁ S₂ : PowerSeries ℂ} {z v₁ v₂ : ℂ}
    (h₁ : EvalPS S₁ z v₁) (h₂ : EvalPS S₂ z v₂) : EvalPS (S₁ * S₂) z (v₁ * v₂) := by
  have hcoeff : ∀ n : ℕ, PowerSeries.coeff n (S₁ * S₂) * z ^ n =
      ∑ kl ∈ Finset.antidiagonal n,
        (PowerSeries.coeff kl.1 S₁ * z ^ kl.1) * (PowerSeries.coeff kl.2 S₂ * z ^ kl.2) := fun n => by
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun kl hkl => by
      rw [← Finset.mem_antidiagonal.mp hkl, pow_add]; ring
  exact ⟨(summable_norm_sum_mul_antidiagonal_of_summable_norm h₁.1 h₂.1).congr
      fun n => by rw [← hcoeff n],
    by rw [tsum_congr hcoeff, ← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h₁.1 h₂.1,
      h₁.2, h₂.2]⟩

private theorem evalPS_pow {S : PowerSeries ℂ} {z v : ℂ} (h : EvalPS S z v) (k : ℕ) :
    EvalPS (S ^ k) z (v ^ k) := by
  induction k with
  | zero => simpa using evalPS_C 1 z
  | succ k ih => rw [pow_succ, pow_succ]; exact evalPS_mul ih h

private theorem evalPS_sum {ι : Type*} (s : Finset ι) (S : ι → PowerSeries ℂ) (z : ℂ) (v : ι → ℂ)
    (h : ∀ i ∈ s, EvalPS (S i) z (v i)) : EvalPS (∑ i ∈ s, S i) z (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using evalPS_C 0 z
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact evalPS_add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem evalPS_fredholmPS {d : ℕ} (hd : 2 ≤ d) {z : ℂ} (hz : ‖z‖ < 1) :
    EvalPS (fredholmPS ℂ d) z (∑' k : ℕ, z ^ (d ^ k)) := by
  classical
  have hinj : Function.Injective (fun k : ℕ => d ^ k) := Nat.pow_right_injective (by omega : 2 ≤ d)
  let f : ℕ → ℂ := fun n => PowerSeries.coeff n (fredholmPS ℂ d) * z ^ n
  have hcomp : (fun k : ℕ => f (d ^ k)) = fun k : ℕ => z ^ (d ^ k) := by
    funext k; simp [f, coeff_fredholmPS]
  have hsupp : Function.support f ⊆ Set.range (fun k : ℕ => d ^ k) := fun n hn => by
    simp only [Function.mem_support, ne_eq, f, coeff_fredholmPS] at hn
    by_contra hnot; exact hn (by split_ifs with h <;> [exact absurd h hnot; simp])
  have hnorm_supp : ∀ n ∉ Set.range (fun k : ℕ => d ^ k), ‖f n‖ = 0 := fun n hn => by
    have : f n = 0 := by by_contra hne; exact hn (hsupp (Function.mem_support.mpr hne))
    simp [this]
  have hcomp_norm : (fun k : ℕ => ‖f (d ^ k)‖) = fun k : ℕ => ‖z ^ (d ^ k)‖ := by
    funext k; rw [congrFun hcomp k]
  exact ⟨(hinj.summable_iff hnorm_supp).mp
      (by rw [Function.comp_def, hcomp_norm]; exact summable_norm_fredholm hd hz),
    by rw [← hinj.tsum_eq hsupp, hcomp]⟩

private theorem evalPS_auxPS {d L : ℕ} (hd : 2 ≤ d) {z : ℂ} (hz : ‖z‖ < 1)
    (c : Fin (L + 1) × Fin (L + 1) → ℤ) :
    EvalPS (auxPS d L (fun p => (c p : ℂ))) z
      (∑ i : Fin (L + 1), ∑ j : Fin (L + 1),
        (c (i, j) : ℂ) * z ^ i.1 * (∑' k : ℕ, z ^ (d ^ k)) ^ j.1) :=
  evalPS_sum _ _ z _ fun _ _ => evalPS_sum _ _ z _ fun j _ =>
    evalPS_mul (evalPS_mul (evalPS_C _ z) (evalPS_pow (evalPS_X z) _))
      (evalPS_pow (evalPS_fredholmPS hd hz) j.1)

private theorem auxPS_taylor_asymptotic {d L V : ℕ} (hd : 2 ≤ d)
    (c : Fin (L + 1) × Fin (L + 1) → ℤ)
    (hV_ne : PowerSeries.coeff V (auxPS d L (fun p => (c p : ℂ))) ≠ 0)
    (hV_zero : ∀ n < V, PowerSeries.coeff n (auxPS d L (fun p => (c p : ℂ))) = 0)
    {α : ℂ} (hα_pos : 0 < ‖α‖) (hα_lt1 : ‖α‖ < 1) :
    let E_C := auxPS d L (fun p => (c p : ℂ))
    let e_V := PowerSeries.coeff V E_C
    let evalE : ℂ → ℂ := fun z =>
      ∑ i : Fin (L + 1), ∑ j : Fin (L + 1),
        (c (i, j) : ℂ) * z ^ i.1 * (∑' k : ℕ, z ^ (d ^ k)) ^ j.1
    ∀ᶠ k : ℕ in atTop,
      evalE (α ^ (d ^ k)) ≠ 0 ∧ ‖evalE (α ^ (d ^ k))‖ ≤ 2 * ‖e_V‖ * ‖α‖ ^ (V * d ^ k) := by
  intro E_C e_V evalE
  let r₀ : ℝ := (‖α‖ + 1) / 2
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; linarith
  have hr₀_lt1 : r₀ < 1 := by dsimp only [r₀]; linarith
  have hnorm_r₀ : ‖(r₀ : ℂ)‖ = r₀ := Complex.norm_of_nonneg hr₀_pos.le
  have hsum_r_raw := (evalPS_auxPS (z := (r₀ : ℂ)) hd (by rw [hnorm_r₀]; exact hr₀_lt1) c).1
  have hsum_r : Summable (fun n : ℕ => ‖PowerSeries.coeff n E_C‖ * r₀ ^ n) := by
    convert hsum_r_raw using 1; funext n; rw [norm_mul, norm_pow, hnorm_r₀]
  let M_r : ℝ := ∑' n : ℕ, ‖PowerSeries.coeff n E_C‖ * r₀ ^ n
  have hcoeff_bd : ∀ n : ℕ, ‖PowerSeries.coeff n E_C‖ * r₀ ^ n ≤ M_r :=
    fun n => hsum_r.le_tsum n (fun m _ => by positivity)
  let C_tail : ℝ := 2 * M_r / r₀ ^ (V + 1)
  have htend_zk : Tendsto (fun k : ℕ => ‖α ^ (d ^ k)‖) atTop (nhds 0) :=
    squeeze_zero (fun _ => norm_nonneg _)
      (fun k => by
        rw [norm_pow]
        exact pow_le_pow_of_le_one (norm_nonneg α) hα_lt1.le (lt_pow_self_of_two_le hd k).le)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg α) hα_lt1)
  have he_pos : 0 < ‖e_V‖ := norm_pos_iff.mpr hV_ne
  have htend_tail : Tendsto (fun k : ℕ => C_tail * ‖α ^ (d ^ k)‖) atTop (nhds 0) := by
    simpa using htend_zk.const_mul C_tail
  filter_upwards [htend_zk.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < r₀ / 2)),
    htend_tail.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ‖e_V‖ / 2))] with k hk_r₀ hk_tail
  set z : ℂ := α ^ (d ^ k)
  have hz_pos : 0 < ‖z‖ := by dsimp only [z]; rw [norm_pow]; exact pow_pos hα_pos _
  have hev_z := evalPS_auxPS hd (by linarith : ‖z‖ < 1) c
  have hsplit := hev_z.1.of_norm.sum_add_tsum_nat_add (V + 1)
  have hfin_eq : ∑ n ∈ Finset.range (V + 1), PowerSeries.coeff n E_C * z ^ n = e_V * z ^ V := by
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun n hn => by
      rw [hV_zero n (Finset.mem_range.mp hn), zero_mul], zero_add]
  let T : ℂ := ∑' m : ℕ, PowerSeries.coeff (m + (V + 1)) E_C * z ^ (m + (V + 1))
  have heval_eq : evalE z = e_V * z ^ V + T := by
    have hev_z' : (∑' n : ℕ, PowerSeries.coeff n E_C * z ^ n) = evalE z := hev_z.2
    rw [← hev_z', ← hsplit, hfin_eq]
  have hsum_tail_norm :
      Summable (fun m : ℕ => ‖PowerSeries.coeff (m + (V + 1)) E_C * z ^ (m + (V + 1))‖) :=
    (summable_nat_add_iff (V + 1)).2 hev_z.1
  have hgeom_half : Summable (fun m : ℕ => (M_r * (‖z‖ / r₀) ^ (V + 1)) * ((1 : ℝ) / 2) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hT_bd : ‖T‖ ≤ (‖e_V‖ / 2) * ‖z‖ ^ V := by
    have hM_r_nonneg : 0 ≤ M_r := tsum_nonneg fun n => by positivity
    have hterm_le : ∀ m : ℕ, ‖PowerSeries.coeff (m + (V + 1)) E_C * z ^ (m + (V + 1))‖ ≤
        (M_r * (‖z‖ / r₀) ^ (V + 1)) * ((1 : ℝ) / 2) ^ m := fun m => by
      have hdiv_le : ‖z‖ / r₀ ≤ 1 / 2 := by rw [div_le_iff₀ hr₀_pos]; linarith
      have hmul_div : ‖z‖ ^ (m + (V + 1)) = r₀ ^ (m + (V + 1)) * (‖z‖ / r₀) ^ (m + (V + 1)) := by
        rw [← mul_pow, mul_div_cancel₀ _ hr₀_pos.ne']
      calc ‖PowerSeries.coeff (m + (V + 1)) E_C * z ^ (m + (V + 1))‖
          = (‖PowerSeries.coeff (m + (V + 1)) E_C‖ * r₀ ^ (m + (V + 1))) *
              (‖z‖ / r₀) ^ (m + (V + 1)) := by rw [norm_mul, norm_pow, hmul_div, mul_assoc]
        _ ≤ M_r * (‖z‖ / r₀) ^ (m + (V + 1)) :=
            mul_le_mul_of_nonneg_right (hcoeff_bd (m + (V + 1))) (by positivity)
        _ = (M_r * (‖z‖ / r₀) ^ (V + 1)) * (‖z‖ / r₀) ^ m := by rw [add_comm, pow_add]; ring
        _ ≤ (M_r * (‖z‖ / r₀) ^ (V + 1)) * ((1 : ℝ) / 2) ^ m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdiv_le m) (by positivity)
    have htsum_geom : (∑' m : ℕ, (M_r * (‖z‖ / r₀) ^ (V + 1)) * ((1 : ℝ) / 2) ^ m) =
        C_tail * ‖z‖ * ‖z‖ ^ V := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      dsimp only [C_tail]; rw [div_pow, pow_succ]
      have hhalf : (1 - (1 : ℝ) / 2)⁻¹ = 2 := by norm_num
      rw [hhalf]; ring
    exact ((norm_tsum_le_tsum_norm hsum_tail_norm).trans
      (hsum_tail_norm.tsum_le_tsum hterm_le hgeom_half)).trans_eq htsum_geom |>.trans
      (mul_le_mul_of_nonneg_right hk_tail.le (by positivity))
  have hlead_norm : ‖e_V * z ^ V‖ = ‖e_V‖ * ‖z‖ ^ V := by rw [norm_mul, norm_pow]
  have hsub_tri : ‖e_V * z ^ V‖ - ‖T‖ ≤ ‖evalE z‖ := by
    have h1 := norm_add_le (evalE z) (-T)
    have h2 : evalE z + -T = e_V * z ^ V := by rw [heval_eq]; ring
    rw [h2, norm_neg] at h1; linarith
  have heval_pos : 0 < ‖evalE z‖ := by
    have : 0 < (‖e_V‖ / 2) * ‖z‖ ^ V := mul_pos (by positivity) (pow_pos hz_pos V)
    linarith
  have hupper : ‖evalE z‖ ≤ 2 * ‖e_V‖ * ‖α‖ ^ (V * d ^ k) := by
    have hadd_tri : ‖evalE z‖ ≤ ‖e_V * z ^ V‖ + ‖T‖ := heval_eq ▸ norm_add_le _ _
    have hpow_z : ‖z‖ ^ V = ‖α‖ ^ (V * d ^ k) := by
      dsimp only [z]; rw [norm_pow, ← pow_mul, mul_comm (d ^ k) V]
    have h2e : ‖e_V‖ * ‖z‖ ^ V + (‖e_V‖ / 2) * ‖z‖ ^ V ≤ 2 * ‖e_V‖ * ‖z‖ ^ V := by
      nlinarith [pow_nonneg (norm_nonneg z) V, norm_nonneg e_V]
    rw [hlead_norm] at hadd_tri; rw [← hpow_z]; linarith
  exact ⟨norm_pos_iff.mp heval_pos, hupper⟩

/-! ## Section 4: Liouville Norm Lower Bound and Headline Theorems -/

private theorem add_one_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ']; omega

private theorem house_natCast {K : Type*} [Field K] [NumberField K] (n : ℕ) :
    NumberField.house (n : K) = n := by
  simpa using NumberField.house_intCast (K := K) (n : ℤ)

private theorem house_sub_le {K : Type*} [Field K] [NumberField K] (x y : K) :
    NumberField.house (x - y) ≤ NumberField.house x + NumberField.house y := by
  calc NumberField.house (x - y) = NumberField.house (x + -y) := by rw [sub_eq_add_neg]
    _ ≤ NumberField.house x + NumberField.house (-y) := NumberField.house_add_le x (-y)
    _ = NumberField.house x + NumberField.house y := by simp [NumberField.house, map_neg]

private theorem house_nat_pow_mul_le {K : Type*} [Field K] [NumberField K]
    {D m : ℕ} {x : K} {A B : ℝ} (hD : (D : ℝ) ≤ A) (hx : NumberField.house x ≤ B) :
    NumberField.house ((D : K) ^ m * x) ≤ A ^ m * B :=
  (NumberField.house_mul_le _ _).trans <| by
    rw [NumberField.house_pow, house_natCast]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hD m) hx
      (NumberField.house_nonneg _) (pow_nonneg ((Nat.cast_nonneg D).trans hD) _)

private theorem house_nat_pow_mul_pow_le {K : Type*} [Field K] [NumberField K]
    {D m n : ℕ} {x : K} {A B : ℝ} (hD : (D : ℝ) ≤ A) (hx : NumberField.house x ≤ B) :
    NumberField.house ((D : K) ^ m * x ^ n) ≤ A ^ m * B ^ n :=
  house_nat_pow_mul_le hD <| by
    rw [NumberField.house_pow]
    exact pow_le_pow_left₀ (NumberField.house_nonneg _) hx n

/-- Mahler transcendence of Fredholm lacunary series `∑' k : ℕ, α ^ (d ^ k)` for `2 ≤ d`
and nonzero algebraic `α : ℂ` inside the open unit disk. -/
theorem transcendental_fredholm_mahler_series :
    ∀ d : ℕ, 2 ≤ d → ∀ α : ℂ, IsAlgebraic ℚ α → 0 < ‖α‖ → ‖α‖ < 1 →
      Transcendental ℚ (∑' k : ℕ, α ^ (d ^ k)) := by
  intro d hd α hα hα_pos hα_lt1 hβ
  let β : ℂ := ∑' k : ℕ, α ^ (d ^ k)
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({α, β} : Set ℂ)
  have hfin_K : FiniteDimensional ℚ K := by
    refine IntermediateField.finiteDimensional_adjoin (S := ({α, β} : Set ℂ)) ?_
    rintro x (rfl | rfl) <;> [exact hα.isIntegral; exact hβ.isIntegral]
  have : NumberField K := NumberField.mk
  let ι_C : K →+* ℂ := K.val.toRingHom
  let jK : 𝓞 K →+* K := algebraMap (𝓞 K) K
  let ιO : 𝓞 K →+* ℂ := ι_C.comp jK
  let δ : ℕ := Module.finrank ℚ K
  let αK : K := ⟨α, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let βK : K := ⟨β, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  obtain ⟨q_α, hqα_ge1, hα_int⟩ := PiTower.SchneiderEngine.exists_pos_nat_mul_isIntegral αK hα
  obtain ⟨q_β, hqβ_ge1, hβ_int⟩ := PiTower.SchneiderEngine.exists_pos_nat_mul_isIntegral βK hβ
  let D₀ : ℕ := q_α * q_β
  let a₀ : 𝓞 K := (q_β : 𝓞 K) * ⟨(q_α : K) * αK, hα_int⟩
  let b₀ : 𝓞 K := (q_α : 𝓞 K) * ⟨(q_β : K) * βK, hβ_int⟩
  have ha₀_K : jK a₀ = (D₀ : K) * αK := by
    change ((q_β : 𝓞 K) : K) * ((q_α : K) * αK) = (D₀ : K) * αK
    simp only [map_natCast, D₀, Nat.cast_mul]; ring
  have hb₀_K : jK b₀ = (D₀ : K) * βK := by
    change ((q_α : 𝓞 K) : K) * ((q_β : K) * βK) = (D₀ : K) * βK
    simp only [map_natCast, D₀, Nat.cast_mul]; ring
  let H : ℝ := max (D₀ : ℝ)
    (max (NumberField.house (a₀ : K)) (max (NumberField.house (b₀ : K)) 1))
  have hH_ge1 : 1 ≤ H := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hD₀_le_H : (D₀ : ℝ) ≤ H := le_max_left _ _
  have ha₀_le_H : NumberField.house (a₀ : K) ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have hb₀_le_H : NumberField.house (b₀ : K) ≤ H :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  let B : ℝ := (2 * H) ^ 2
  let C₁ : ℝ := H ^ 2 * B ^ (δ - 1)
  have htend_L : Tendsto (fun L : ℕ => C₁ * ‖α‖ ^ L) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg α) hα_lt1).const_mul C₁
  obtain ⟨L, hL_ge1, hL_small⟩ := ((eventually_ge_atTop 1).and
    (htend_L.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).exists
  obtain ⟨c, V, -, hN_le_V, hV_ne, hV_zero⟩ := exists_auxiliary_int_poly_vanishing hd L
  let e_V := PowerSeries.coeff V (auxPS d L (fun p => (c p : ℂ)))
  let evalE : ℂ → ℂ := fun z => ∑ i : Fin (L + 1), ∑ j : Fin (L + 1),
    (c (i, j) : ℂ) * z ^ i.1 * (∑' m : ℕ, z ^ (d ^ m)) ^ j.1
  have hLL_le_V : L * L ≤ V := by
    have : L * L + 1 ≤ (L + 1) * (L + 1) := by nlinarith
    omega
  have hstep_lt1 : C₁ ^ L * ‖α‖ ^ V ≤ 1 / 2 := calc
    C₁ ^ L * ‖α‖ ^ V ≤ C₁ ^ L * ‖α‖ ^ (L * L) := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (norm_nonneg α) hα_lt1.le hLL_le_V) (by positivity)
    _ = (C₁ * ‖α‖ ^ L) ^ L := by rw [pow_mul, ← mul_pow]
    _ ≤ ((1 : ℝ) / 2) ^ L := pow_le_pow_left₀ (by positivity) hL_small.le L
    _ ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  let C_P : ℝ := ∑ i : Fin (L + 1), ∑ j : Fin (L + 1), (|(c (i, j) : ℤ)| : ℝ)
  have hCP_nonneg : 0 ≤ C_P :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  let K_const : ℝ := 2 * ‖e_V‖ * C_P ^ (δ - 1)
  have hK_nonneg : 0 ≤ K_const := by positivity
  have htend_k : Tendsto (fun k : ℕ => K_const * ((1 : ℝ) / 2) ^ k) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul K_const
  obtain ⟨k, _, ⟨heval_ne, heval_ub⟩, hk_small⟩ := ((eventually_ge_atTop 1).and
    ((auxPS_taylor_asymptotic hd c hV_ne hV_zero hα_pos hα_lt1).and
      (htend_k.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))))).exists
  have hdk_ge1 : 1 ≤ d ^ k := Nat.one_le_pow k d (by omega)
  have hdr_le_dk : ∀ r ∈ Finset.range k, d ^ r ≤ d ^ k := fun r hr =>
    Nat.pow_le_pow_right (by omega) (Finset.mem_range.mp hr).le
  let W_k : 𝓞 K := (D₀ : 𝓞 K) ^ (d ^ k - 1) * b₀ -
    ∑ r ∈ Finset.range k, (D₀ : 𝓞 K) ^ (d ^ k - d ^ r) * a₀ ^ (d ^ r)
  let η_k : 𝓞 K := ∑ i : Fin (L + 1), ∑ j : Fin (L + 1), (c (i, j) : 𝓞 K) *
    ((D₀ : 𝓞 K) ^ ((L - i.1) * d ^ k) * a₀ ^ (i.1 * d ^ k)) *
    ((D₀ : 𝓞 K) ^ ((L - j.1) * d ^ k) * W_k ^ j.1)
  have hWK : jK W_k = (D₀ : K) ^ (d ^ k) * (βK - ∑ r ∈ Finset.range k, αK ^ (d ^ r)) := by
    have h1 : jK ((D₀ : 𝓞 K) ^ (d ^ k - 1) * b₀) = (D₀ : K) ^ (d ^ k) * βK := by
      simp only [map_mul, map_pow, map_natCast, hb₀_K, ← mul_assoc, ← pow_succ,
        Nat.sub_add_cancel hdk_ge1]
    have h2 : jK (∑ r ∈ Finset.range k, (D₀ : 𝓞 K) ^ (d ^ k - d ^ r) * a₀ ^ (d ^ r)) =
        ∑ r ∈ Finset.range k, (D₀ : K) ^ (d ^ k) * αK ^ (d ^ r) := by
      simp only [map_sum, map_mul, map_pow, map_natCast, ha₀_K]
      exact Finset.sum_congr rfl fun r hr => by
        rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (hdr_le_dk r hr)]
    dsimp only [W_k]; rw [map_sub, h1, h2, ← Finset.mul_sum, mul_sub]
  have hιW : ιO W_k = (D₀ : ℂ) ^ (d ^ k) * (∑' m : ℕ, (α ^ (d ^ k)) ^ (d ^ m)) := by
    have hα_ι : ι_C αK = α := rfl
    have hβ_ι : ι_C βK = ∑' m : ℕ, α ^ (d ^ m) := rfl
    change ι_C (jK W_k) = _; rw [hWK, map_mul, map_pow, map_natCast, map_sub, map_sum]
    simp only [map_pow, hα_ι, hβ_ι, ← fredholm_tsum_pow_eq hd hα_lt1 k]
  have hιη : ιO η_k = (D₀ : ℂ) ^ (2 * L * d ^ k) * evalE (α ^ (d ^ k)) := by
    dsimp only [η_k, evalE]; rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_; rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpart1 : ιO ((D₀ : 𝓞 K) ^ ((L - i.1) * d ^ k) * a₀ ^ (i.1 * d ^ k)) =
        (D₀ : ℂ) ^ (L * d ^ k) * (α ^ (d ^ k)) ^ i.1 := by
      change ι_C (jK ((D₀ : 𝓞 K) ^ ((L - i.1) * d ^ k) * a₀ ^ (i.1 * d ^ k))) = _
      simp only [map_mul, map_pow, map_natCast, ha₀_K]
      have hα_ι : ι_C αK = α := rfl
      rw [hα_ι, mul_pow, ← mul_assoc, ← pow_add, ← add_mul,
        Nat.sub_add_cancel (Nat.lt_succ_iff.mp i.2), ← pow_mul, mul_comm (d ^ k) i.1]
    have hpart2 : ιO ((D₀ : 𝓞 K) ^ ((L - j.1) * d ^ k) * W_k ^ j.1) =
        (D₀ : ℂ) ^ (L * d ^ k) * (∑' m : ℕ, (α ^ (d ^ k)) ^ (d ^ m)) ^ j.1 := by
      change ι_C (jK ((D₀ : 𝓞 K) ^ ((L - j.1) * d ^ k) * W_k ^ j.1)) = _
      simp only [map_mul, map_pow, map_natCast, show ι_C (jK W_k) = ιO W_k from rfl, hιW]
      rw [mul_pow, ← mul_assoc, ← pow_mul, ← pow_add, mul_comm (d ^ k) j.1, ← add_mul,
        Nat.sub_add_cancel (Nat.lt_succ_iff.mp j.2)]
    have hexp2 : (D₀ : ℂ) ^ (2 * L * d ^ k) = (D₀ : ℂ) ^ (L * d ^ k) * (D₀ : ℂ) ^ (L * d ^ k) := by
      rw [← pow_add]; congr 1; ring
    rw [map_mul, map_mul, map_intCast, hpart1, hpart2, hexp2]; ring
  have hη_ne : (η_k : K) ≠ 0 := fun h0 => by
    have hι0 : ιO η_k = 0 := by change ι_C (η_k : K) = 0; rw [h0, map_zero]
    have hD₀_ge1 : 1 ≤ D₀ := Nat.mul_pos hqα_ge1 hqβ_ge1
    rw [hιη, mul_eq_zero, pow_eq_zero_iff (by positivity)] at hι0
    rcases hι0 with hD0 | hE0
    · exact (Nat.cast_ne_zero.mpr (by omega) : (D₀ : ℂ) ≠ 0) hD0
    · exact heval_ne hE0
  have hW_house : NumberField.house (W_k : K) ≤ (2 * H) ^ (d ^ k) := by
    have hfirst : NumberField.house (jK ((D₀ : 𝓞 K) ^ (d ^ k - 1) * b₀)) ≤ H ^ (d ^ k) := by
      simp only [map_mul, map_pow, map_natCast]
      exact (house_nat_pow_mul_le hD₀_le_H hb₀_le_H).trans_eq
        (by rw [← pow_succ, Nat.sub_add_cancel hdk_ge1])
    have hterm : ∀ r ∈ Finset.range k,
        NumberField.house (jK ((D₀ : 𝓞 K) ^ (d ^ k - d ^ r) * a₀ ^ (d ^ r))) ≤ H ^ (d ^ k) :=
      fun r hr => by
        simp only [map_mul, map_pow, map_natCast]
        exact (house_nat_pow_mul_pow_le hD₀_le_H ha₀_le_H).trans_eq
          (by rw [← pow_add, Nat.sub_add_cancel (hdr_le_dk r hr)])
    have hsum_le : NumberField.house
        (jK (∑ r ∈ Finset.range k, (D₀ : 𝓞 K) ^ (d ^ k - d ^ r) * a₀ ^ (d ^ r))) ≤
        (k : ℝ) * H ^ (d ^ k) := by
      rw [map_sum]
      exact (NumberField.house_sum_le_sum_house _ _).trans <|
        (Finset.sum_le_card_nsmul (Finset.range k) _ (H ^ (d ^ k)) fun r hr => hterm r hr).trans_eq
          (by rw [Finset.card_range, nsmul_eq_mul])
    have hk_pow : (k + 1 : ℝ) ≤ (2 : ℝ) ^ (d ^ k) := by
      have := lt_pow_self_of_two_le hd k; have := add_one_le_two_pow (d ^ k)
      exact_mod_cast (show k + 1 ≤ 2 ^ (d ^ k) by omega)
    change NumberField.house (jK W_k) ≤ (2 * H) ^ (d ^ k); dsimp only [W_k]; rw [map_sub]
    calc NumberField.house (jK ((D₀ : 𝓞 K) ^ (d ^ k - 1) * b₀) -
          jK (∑ r ∈ Finset.range k, (D₀ : 𝓞 K) ^ (d ^ k - d ^ r) * a₀ ^ (d ^ r)))
        ≤ H ^ (d ^ k) + (k : ℝ) * H ^ (d ^ k) := (house_sub_le _ _).trans (add_le_add hfirst hsum_le)
      _ = (k + 1 : ℝ) * H ^ (d ^ k) := by ring
      _ ≤ (2 : ℝ) ^ (d ^ k) * H ^ (d ^ k) := mul_le_mul_of_nonneg_right hk_pow (by positivity)
      _ = (2 * H) ^ (d ^ k) := by rw [← mul_pow]
  have hη_house : NumberField.house (η_k : K) ≤ C_P * B ^ (L * d ^ k) := by
    change NumberField.house (jK η_k) ≤ C_P * B ^ (L * d ^ k); dsimp only [η_k]; rw [map_sum]
    refine (NumberField.house_sum_le_sum_house _ _).trans ?_
    calc ∑ i : Fin (L + 1), NumberField.house (jK (∑ j : Fin (L + 1), (c (i, j) : 𝓞 K) *
            ((D₀ : 𝓞 K) ^ ((L - i.1) * d ^ k) * a₀ ^ (i.1 * d ^ k)) *
            ((D₀ : 𝓞 K) ^ ((L - j.1) * d ^ k) * W_k ^ j.1)))
        ≤ ∑ i : Fin (L + 1), (∑ j : Fin (L + 1), (|(c (i, j) : ℤ)| : ℝ)) * B ^ (L * d ^ k) := by
          refine Finset.sum_le_sum fun i _ => ?_; rw [map_sum, Finset.sum_mul]
          refine (NumberField.house_sum_le_sum_house _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          have hb1 : NumberField.house
              (jK ((D₀ : 𝓞 K) ^ ((L - i.1) * d ^ k) * a₀ ^ (i.1 * d ^ k))) ≤
              (2 * H) ^ (L * d ^ k) := by
            simp only [map_mul, map_pow, map_natCast]
            exact (house_nat_pow_mul_pow_le (A := 2 * H) (B := 2 * H)
              (by linarith) (by linarith)).trans_eq
              (by rw [← pow_add, ← add_mul, Nat.sub_add_cancel (Nat.lt_succ_iff.mp i.2)])
          have hb2 : NumberField.house
              (jK ((D₀ : 𝓞 K) ^ ((L - j.1) * d ^ k) * W_k ^ j.1)) ≤ (2 * H) ^ (L * d ^ k) := by
            simp only [map_mul, map_pow, map_natCast]
            exact (house_nat_pow_mul_pow_le (A := 2 * H) (B := (2 * H) ^ (d ^ k))
              (by linarith) hW_house).trans_eq (by rw [← pow_mul, mul_comm (d ^ k) j.1,
                ← pow_add, ← add_mul, Nat.sub_add_cancel (Nat.lt_succ_iff.mp j.2)])
          have hc_h : NumberField.house (jK (c (i, j) : 𝓞 K)) = (|(c (i, j) : ℤ)| : ℝ) := by
            simp [map_intCast]
          rw [map_mul, map_mul]
          calc NumberField.house (jK (c (i, j) : 𝓞 K) * _ * _)
              ≤ (NumberField.house (jK (c (i, j) : 𝓞 K)) * NumberField.house _) *
                  NumberField.house _ := mul_le_mul_of_nonneg_right
                  (NumberField.house_mul_le _ _) (NumberField.house_nonneg _)
                |>.trans' (NumberField.house_mul_le _ _)
            _ ≤ ((|(c (i, j) : ℤ)| : ℝ) * (2 * H) ^ (L * d ^ k)) * (2 * H) ^ (L * d ^ k) := by
                rw [hc_h]
                exact mul_le_mul (mul_le_mul_of_nonneg_left hb1 (by positivity)) hb2
                  (NumberField.house_nonneg _) (by positivity)
            _ = (|(c (i, j) : ℤ)| : ℝ) * B ^ (L * d ^ k) := by
                dsimp only [B]; rw [mul_assoc, ← pow_add, ← two_mul, pow_mul]
      _ = C_P * B ^ (L * d ^ k) := by rw [← Finset.sum_mul]
  have hnorm_ge1 : (1 : ℝ) ≤ ‖Algebra.norm ℚ (η_k : K)‖ :=
    PiTower.SchneiderEngine.one_le_norm_algebraNorm_of_ne_zero η_k hη_ne
  have hliouv : ‖Algebra.norm ℚ (η_k : K)‖ ≤
      ‖ι_C (η_k : K)‖ * NumberField.house (η_k : K) ^ (δ - 1) :=
    NumberField.norm_norm_le_norm_mul_house_pow (η_k : K) ι_C
  have hnorm_ιη : ‖ι_C (η_k : K)‖ ≤ 2 * ‖e_V‖ * H ^ (2 * L * d ^ k) * ‖α‖ ^ (V * d ^ k) := by
    change ‖ιO η_k‖ ≤ _; rw [hιη, norm_mul, norm_pow, Complex.norm_natCast]
    calc (D₀ : ℝ) ^ (2 * L * d ^ k) * ‖evalE (α ^ (d ^ k))‖
        ≤ H ^ (2 * L * d ^ k) * (2 * ‖e_V‖ * ‖α‖ ^ (V * d ^ k)) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hD₀_le_H _) heval_ub
            (norm_nonneg _) (by positivity)
      _ = 2 * ‖e_V‖ * H ^ (2 * L * d ^ k) * ‖α‖ ^ (V * d ^ k) := by ring
  have hhouse_pow : NumberField.house (η_k : K) ^ (δ - 1) ≤
      C_P ^ (δ - 1) * B ^ ((δ - 1) * (L * d ^ k)) :=
    (pow_le_pow_left₀ (NumberField.house_nonneg _) hη_house _).trans_eq
      (by rw [mul_pow, ← pow_mul, mul_comm (L * d ^ k) (δ - 1)])
  have hprod_lt : ‖ι_C (η_k : K)‖ * NumberField.house (η_k : K) ^ (δ - 1) < 1 := by
    have hH_eq : H ^ (2 * L * d ^ k) = ((H ^ 2) ^ L) ^ (d ^ k) := by
      rw [← pow_mul H, ← pow_mul H]
    have hB_eq : B ^ ((δ - 1) * (L * d ^ k)) = ((B ^ (δ - 1)) ^ L) ^ (d ^ k) := by
      rw [← pow_mul B, ← pow_mul B]; congr 1; ring
    have hα_eq : ‖α‖ ^ (V * d ^ k) = (‖α‖ ^ V) ^ (d ^ k) := by rw [← pow_mul]
    have hRHS_nn : 0 ≤ 2 * ‖e_V‖ * H ^ (2 * L * d ^ k) * ‖α‖ ^ (V * d ^ k) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))
        (pow_nonneg (by linarith) _)) (pow_nonneg (norm_nonneg _) _)
    calc ‖ι_C (η_k : K)‖ * NumberField.house (η_k : K) ^ (δ - 1)
        ≤ (2 * ‖e_V‖ * H ^ (2 * L * d ^ k) * ‖α‖ ^ (V * d ^ k)) *
            (C_P ^ (δ - 1) * B ^ ((δ - 1) * (L * d ^ k))) :=
          mul_le_mul hnorm_ιη hhouse_pow (pow_nonneg (NumberField.house_nonneg _) _) hRHS_nn
      _ = K_const * (C₁ ^ L * ‖α‖ ^ V) ^ (d ^ k) := by
          dsimp only [K_const, C₁]; rw [hH_eq, hB_eq, hα_eq, mul_pow, mul_pow, mul_pow]; ring
      _ ≤ K_const * ((1 : ℝ) / 2) ^ (d ^ k) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hstep_lt1 _) hK_nonneg
      _ ≤ K_const * ((1 : ℝ) / 2) ^ k := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (lt_pow_self_of_two_le hd k).le) hK_nonneg
      _ < 1 := hk_small
  linarith

/-- Transcendence of the Kempner–Mahler series `∑' k : ℕ, (1 / b) ^ (d ^ k)` for `d, b ≥ 2`. -/
theorem transcendental_kempner_mahler :
    ∀ d : ℕ, 2 ≤ d → ∀ b : ℕ, 2 ≤ b →
      Transcendental ℚ (∑' k : ℕ, ((1 : ℝ) / (b : ℝ)) ^ (d ^ k)) := by
  intro d hd b hb
  rw [← transcendental_algebraMap_iff Complex.ofReal_injective]
  let α : ℂ := ((1 / (b : ℝ) : ℝ) : ℂ)
  have hcast : ((∑' k : ℕ, ((1 : ℝ) / (b : ℝ)) ^ (d ^ k) : ℝ) : ℂ) = ∑' k : ℕ, α ^ (d ^ k) := by
    rw [Complex.ofReal_tsum]; exact tsum_congr fun k => by simp [α]
  change Transcendental ℚ ((∑' k : ℕ, ((1 : ℝ) / (b : ℝ)) ^ (d ^ k) : ℝ) : ℂ)
  rw [hcast]
  have halg : IsAlgebraic ℚ α := by
    rw [show α = algebraMap ℚ ℂ (1 / (b : ℚ)) by simp [α]]; exact isAlgebraic_algebraMap _
  have hnorm_pos : 0 < ‖α‖ := by rw [Complex.norm_of_nonneg (by positivity)]; positivity
  have hnorm_lt1 : ‖α‖ < 1 := by
    rw [Complex.norm_of_nonneg (by positivity), div_lt_one (by positivity)]
    exact_mod_cast (show 1 < b by omega)
  exact transcendental_fredholm_mahler_series d hd α halg hnorm_pos hnorm_lt1

/-- Transcendence of the classical Kempner–Fredholm constant `∑' k : ℕ, (1 / 2) ^ (2 ^ k)`. -/
theorem transcendental_kempner_mahler_two :
    Transcendental ℚ (∑' k : ℕ, ((1 : ℝ) / 2) ^ (2 ^ k)) := by
  simpa using transcendental_kempner_mahler 2 (by omega) 2 (by omega)

/-! ## Section 5: O3 True-Negative Controls -/

/-- O3 Control 1: at `α = 0`, the series vanishes and is algebraic. -/
theorem o3_fredholm_fails_at_zero :
    (∑' k : ℕ, (0 : ℂ) ^ (2 ^ k)) = 0 ∧ ¬ Transcendental ℚ (∑' k : ℕ, (0 : ℂ) ^ (2 ^ k)) := by
  have h0 : (∑' k : ℕ, (0 : ℂ) ^ (2 ^ k)) = 0 := by
    rw [show (fun k : ℕ => (0 : ℂ) ^ (2 ^ k)) = fun _ => 0 from
      funext fun k => zero_pow (pow_ne_zero k (by norm_num)), tsum_zero]
  exact ⟨h0, by rw [h0]; exact fun h => h isAlgebraic_zero⟩

/-- O3 Control 2: linear exponent `k` at `α = 1 / 2` yields rational sum `2`. -/
theorem o3_linear_exponent_series_rational :
    (∑' k : ℕ, ((1 : ℝ) / 2) ^ k) = 2 ∧ ¬ Transcendental ℚ (∑' k : ℕ, ((1 : ℝ) / 2) ^ k) := by
  have h2 : (∑' k : ℕ, ((1 : ℝ) / 2) ^ k) = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have halg : IsAlgebraic ℚ (2 : ℝ) := by
    simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ)
  exact ⟨h2, by rw [h2]; exact fun h => h halg⟩

/-- O3 Control 3: by the intermediate value theorem on `[0, 1 / 2]`, there exists `α ∈ (0, 1)`
with Fredholm sum `1 / 2`, showing algebraicity of `α` is necessary. -/
theorem o3_fredholm_needs_algebraic_alpha :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ (∑' k : ℕ, α ^ (2 ^ k)) = 1 / 2 ∧
      ¬ Transcendental ℚ (∑' k : ℕ, α ^ (2 ^ k)) := by
  let g : ℝ → ℝ := fun x => ∑' k : ℕ, x ^ (2 ^ k)
  have hgeom : Summable (fun k : ℕ => ((1 : ℝ) / 2) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) (1 / 2)) := by
    refine continuousOn_tsum (fun k => (continuous_pow (2 ^ k)).continuousOn) hgeom fun k x hx => ?_
    rw [Real.norm_of_nonneg (pow_nonneg hx.1 _)]
    exact (pow_le_pow_left₀ hx.1 hx.2 _).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (lt_pow_self_of_two_le (by omega) k).le)
  have hg0 : g 0 = 0 := by simp [g]
  have hg_half : (1 : ℝ) / 2 ≤ g (1 / 2) := by
    have hsum_half : Summable (fun k : ℕ => ((1 : ℝ) / 2) ^ (2 ^ k)) :=
      Summable.of_nonneg_of_le (fun _ => by positivity)
        (fun k => pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (lt_pow_self_of_two_le (by omega) k).le) hgeom
    have h2 : ∑ k ∈ Finset.range 2, ((1 : ℝ) / 2) ^ (2 ^ k) ≤ g (1 / 2) :=
      hsum_half.sum_le_tsum (Finset.range 2) (fun _ _ => by positivity)
    have hval : ∑ k ∈ Finset.range 2, ((1 : ℝ) / 2) ^ (2 ^ k) = 3 / 4 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num
    linarith
  obtain ⟨α, hα_mem, hα_eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) hg_cont
    ⟨by linarith, hg_half⟩
  have hα_pos : 0 < α := by
    rcases eq_or_lt_of_le hα_mem.1 with rfl | hlt
    · rw [hg0] at hα_eq; norm_num at hα_eq
    · exact hlt
  have halg : IsAlgebraic ℚ ((1 : ℝ) / 2) := by
    rw [show ((1 : ℝ) / 2) = algebraMap ℚ ℝ (1 / 2) by norm_num]; exact isAlgebraic_algebraMap _
  have hα_eq' : (∑' k : ℕ, α ^ (2 ^ k)) = 1 / 2 := hα_eq
  exact ⟨α, hα_pos, lt_of_le_of_lt hα_mem.2 (by norm_num), hα_eq',
    by rw [hα_eq']; exact fun h => h halg⟩

end PiTower.Staging.W14B3MahlerFredholm
