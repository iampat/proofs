import Mathlib.Data.Nat.Digits.Defs
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.NumberTheory.NumberField.House
import PiTower.Verified.SchneiderEngine

/-
Mahler transcendence of the Prouhet-Thue-Morse power series and constant
via the multiplicative Mahler equation F(X) = (1 - X) * F(X^2).
-/

namespace PiTower.Staging.W15B3ThueMorseMahler

open scoped Polynomial NumberField
open Polynomial Complex Filter

/- Section 1 (Step 1): Thue-Morse Sequence and Function-Field Transcendence -/

/-- Binary digit sum parity (0 or 1) of a natural number. -/
def thueMorseBit (n : ℕ) : ℕ := (Nat.digits 2 n).sum % 2

/-- Signed Thue-Morse sequence in {1, -1}. -/
def thueMorseSign (n : ℕ) : ℤ := if thueMorseBit n = 0 then 1 else -1

/-- Formal Thue-Morse signed power series over a commutative ring. -/
noncomputable def thueMorseSignPS (R : Type*) [CommRing R] : PowerSeries R :=
  PowerSeries.mk fun n => (thueMorseSign n : R)

private theorem coeff_thueMorseSignPS {R : Type*} [CommRing R] (n : ℕ) :
    PowerSeries.coeff n (thueMorseSignPS R) = (thueMorseSign n : R) := by
  simp [thueMorseSignPS]

private theorem map_thueMorseSignPS {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (thueMorseSignPS R) = thueMorseSignPS S := by
  ext n; rw [PowerSeries.coeff_map, coeff_thueMorseSignPS, coeff_thueMorseSignPS, map_intCast]

private theorem thueMorseBit_two_mul (n : ℕ) : thueMorseBit (2 * n) = thueMorseBit n := by
  rcases n with _ | n
  · simp [thueMorseBit, Nat.digits_zero]
  · simp [thueMorseBit, show (2 * (n + 1)) % 2 = 0 by omega, show (2 * (n + 1)) / 2 = n + 1 by omega]

private theorem thueMorseBit_two_mul_add_one (n : ℕ) :
    thueMorseBit (2 * n + 1) = (1 + thueMorseBit n) % 2 := by
  simp [thueMorseBit, show (2 * n + 1) % 2 = 1 by omega, show (2 * n + 1) / 2 = n by omega, Nat.add_mod_mod]

private theorem thueMorseSign_zero : thueMorseSign 0 = 1 := by
  simp [thueMorseSign, thueMorseBit, Nat.digits_zero]

private theorem thueMorseSign_two_mul (n : ℕ) : thueMorseSign (2 * n) = thueMorseSign n := by
  simp [thueMorseSign, thueMorseBit_two_mul]

private theorem thueMorseSign_two_mul_add_one (n : ℕ) :
    thueMorseSign (2 * n + 1) = -thueMorseSign n := by
  simp only [thueMorseSign, thueMorseBit_two_mul_add_one]
  rcases Nat.mod_two_eq_zero_or_one (Nat.digits 2 n).sum with h | h <;> simp [thueMorseBit, h]

private theorem two_mul_thueMorseBit_eq (n : ℕ) :
    2 * ((thueMorseBit n : ℕ) : ℂ) = 1 - (thueMorseSign n : ℂ) := by
  simp only [thueMorseSign]
  rcases Nat.mod_two_eq_zero_or_one (Nat.digits 2 n).sum with h | h <;> norm_num [thueMorseBit, h]

private theorem norm_thueMorseSign_cast (n : ℕ) : ‖(thueMorseSign n : ℂ)‖ = 1 := by
  simp only [thueMorseSign]; split_ifs <;> norm_num

/-- Multiplicative Mahler equation for the formal Thue-Morse series. -/
theorem thueMorseSignPS_eq_one_sub_X_mul_expand (R : Type*) [CommRing R] :
    thueMorseSignPS R = (1 - PowerSeries.X) * (thueMorseSignPS R).expand 2 (by decide) := by
  ext n
  have hsub : (1 - PowerSeries.X) * (thueMorseSignPS R).expand 2 (by decide) =
      (thueMorseSignPS R).expand 2 (by decide) - PowerSeries.X * (thueMorseSignPS R).expand 2 (by decide) := by ring
  rw [hsub, map_sub, coeff_thueMorseSignPS]
  rcases n with _ | m
  · rw [PowerSeries.coeff_expand]
    simp only [dvd_zero, ↓reduceIte, Nat.zero_div, coeff_thueMorseSignPS, thueMorseSign_zero, Int.cast_one]
    rw [PowerSeries.coeff_zero_eq_constantCoeff]; simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_expand, PowerSeries.coeff_expand]
    rcases Nat.even_or_odd (m + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk_eq : m + 1 = 2 * k := by omega
      have hd2 : ¬ 2 ∣ m := by omega
      simp [hd2, hk_eq, thueMorseSign_two_mul, coeff_thueMorseSignPS]
    · have hm_eq : m = 2 * k := by omega
      simp [hm_eq, thueMorseSign_two_mul_add_one, coeff_thueMorseSignPS]

private theorem coe_poly_expand_two {R : Type*} [CommRing R] (A : R[X]) :
    ((Polynomial.expand R 2 A : R[X]) : PowerSeries R) = (A : PowerSeries R).expand 2 (by decide) := by
  ext k
  rw [Polynomial.coeff_coe, Polynomial.coeff_expand (by decide : 0 < 2), PowerSeries.coeff_expand, Polynomial.coeff_coe]

private theorem rootMultiplicity_one_X_sub_one_pow {F : Type*} [Field F] (n : ℕ) :
    Polynomial.rootMultiplicity 1 ((Polynomial.X - Polynomial.C (1 : F)) ^ n) = n := by
  classical
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero k (Polynomial.X_sub_C_ne_zero 1))
      (Polynomial.X_sub_C_ne_zero 1)), ih, Polynomial.rootMultiplicity_X_sub_C]; simp

private theorem rootMultiplicity_one_one_sub_X_pow {F : Type*} [Field F] (n : ℕ) :
    Polynomial.rootMultiplicity 1 ((1 - Polynomial.X : F[X]) ^ n) = n := by
  classical
  have hfac : (1 - Polynomial.X : F[X]) ^ n = Polynomial.C ((-1 : F) ^ n) * (Polynomial.X - Polynomial.C (1 : F)) ^ n := by
    rw [map_pow, ← mul_pow]; congr 1; simp [sub_eq_neg_add, add_comm]
  have hc_eval : (Polynomial.C ((-1 : F) ^ n)).eval 1 ≠ 0 := by rw [Polynomial.eval_C]; exact pow_ne_zero n (by norm_num)
  rw [hfac, Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr (pow_ne_zero n (by norm_num)))
      (pow_ne_zero n (Polynomial.X_sub_C_ne_zero 1))),
    Polynomial.rootMultiplicity_eq_zero hc_eval, rootMultiplicity_one_X_sub_one_pow, zero_add]

private theorem rootMultiplicity_one_expand_two {F : Type*} [Field F] [CharZero F] (P : F[X]) :
    Polynomial.rootMultiplicity 1 (Polynomial.expand F 2 P) = Polynomial.rootMultiplicity 1 P := by
  classical
  by_cases hP : P = 0; · simp [hP]
  obtain ⟨Q, hPQ, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP 1
  set u := Polynomial.rootMultiplicity 1 P
  have hQ1 : Q.eval 1 ≠ 0 := by rwa [Polynomial.dvd_iff_isRoot] at hndvd
  have hexp_sub : Polynomial.expand F 2 (Polynomial.X - Polynomial.C (1 : F)) =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X + Polynomial.C 1) := by
    simp only [map_sub, Polynomial.expand_X, map_one]; ring
  have hexpP : Polynomial.expand F 2 P =
      (Polynomial.X - Polynomial.C (1 : F)) ^ u * ((Polynomial.X + Polynomial.C (1 : F)) ^ u * Polynomial.expand F 2 Q) := by
    conv_lhs => rw [hPQ]
    rw [map_mul, map_pow, hexp_sub, mul_pow, mul_assoc]
  have hR_eval : ((Polynomial.X + Polynomial.C (1 : F)) ^ u * Polynomial.expand F 2 Q).eval 1 ≠ 0 := by
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.expand_eval, one_pow]
    exact mul_ne_zero (pow_ne_zero u (by norm_num)) hQ1
  rw [hexpP, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero u (Polynomial.X_sub_C_ne_zero 1))
      (fun h0 => hR_eval (by rw [h0, Polynomial.eval_zero]))),
    rootMultiplicity_one_X_sub_one_pow, Polynomial.rootMultiplicity_eq_zero hR_eval, add_zero]

/-- Step 1: over any field of characteristic zero, the Thue-Morse series is
transcendental over the polynomial ring. -/
theorem thueMorseSignPS_transcendental_over_poly {F : Type*} [Field F] [CharZero F]
    (P : (F[X])[X]) (hP : P ≠ 0) :
    P.eval₂ Polynomial.coeToPowerSeries.ringHom (thueMorseSignPS F) ≠ 0 := by
  classical
  let φ : F[X] →+* PowerSeries F := Polynomial.coeToPowerSeries.ringHom
  let f : PowerSeries F := thueMorseSignPS F
  have hf_cancel : ∀ a : PowerSeries F, a * f = 0 → a = 0 := fun a haf => by
    ext n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hc0 : PowerSeries.coeff n (a * f) = 0 := by rw [haf, map_zero]
      rw [PowerSeries.coeff_mul, Finset.sum_eq_single (n, 0)] at hc0
      · have hf0 : PowerSeries.coeff 0 f = 1 := by rw [coeff_thueMorseSignPS, thueMorseSign_zero]; simp
        simpa [hf0] using hc0
      · intro kl hkl hne
        have hsum : kl.1 + kl.2 = n := Finset.mem_antidiagonal.mp hkl
        have hlt : kl.1 < n := by by_contra hge; exact hne (Prod.ext (by omega) (by omega))
        rw [ih kl.1 hlt, map_zero, zero_mul]
      · exact fun hnot => False.elim (hnot (Finset.mem_antidiagonal.mpr (add_zero n)))
  intro hrel
  have hex : ∃ d : ℕ, ∃ Q : (F[X])[X], Q ≠ 0 ∧ Q.natDegree = d ∧ Q.eval₂ φ f = 0 := ⟨P.natDegree, P, hP, rfl, hrel⟩
  let degMin : ℕ := Nat.find hex
  obtain ⟨Qmin, hQ_ne, hQ_deg, hQ_eval⟩ := Nat.find_spec hex
  change Qmin.natDegree = degMin at hQ_deg
  have hmin : ∀ Q : (F[X])[X], Q ≠ 0 → Q.eval₂ φ f = 0 → degMin ≤ Q.natDegree :=
    fun Q hQn hQe => Nat.find_min' hex ⟨Q, hQn, rfl, hQe⟩
  have hdeg_pos : 1 ≤ degMin := by
    by_contra h0
    have hc : Qmin = Polynomial.C (Qmin.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (hQ_deg.trans (by omega))
    have hc0 : Qmin.coeff 0 ≠ 0 := fun h => hQ_ne (by rw [hc, h, map_zero])
    have hev : Qmin.eval₂ φ f = (Qmin.coeff 0 : PowerSeries F) := by conv_lhs => rw [hc]; simp [φ]
    rw [hev, Polynomial.coe_eq_zero_iff] at hQ_eval; exact hc0 hQ_eval
  let leadA : F[X] := Qmin.coeff degMin
  have hlead_ne : leadA ≠ 0 := by dsimp only [leadA]; rw [← hQ_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
  let constA : F[X] := Qmin.coeff 0
  have hconst_ne : constA ≠ 0 := fun h0 => by
    let Qdiv : (F[X])[X] := Qmin.divX
    have hsplit : Qmin = Qdiv * Polynomial.X := by
      have h := Polynomial.divX_mul_X_add Qmin
      have hc0 : Qmin.coeff 0 = 0 := h0
      rw [hc0, map_zero, add_zero] at h; exact h.symm
    have hdiv_ne : Qdiv ≠ 0 := fun hd0 => hQ_ne (by rw [hsplit, hd0, zero_mul])
    have hdeg_lt : Qdiv.natDegree < degMin := by
      have hde : Qmin.natDegree = Qdiv.natDegree + 1 := by
        conv_lhs => rw [hsplit]; rw [Polynomial.natDegree_mul hdiv_ne Polynomial.X_ne_zero, Polynomial.natDegree_X]
      omega
    have hev_div : Qdiv.eval₂ φ f = 0 := hf_cancel _ <| by
      have := congrArg (Polynomial.eval₂ φ f) hsplit
      simpa [Polynomial.eval₂_mul, Polynomial.eval₂_X, hQ_eval] using this.symm
    have := hmin Qdiv hdiv_ne hev_div; omega
  let shifted : (F[X])[X] := ∑ j ∈ Finset.range (degMin + 1),
    Polynomial.C ((1 - Polynomial.X : F[X]) ^ (degMin - j) * Polynomial.expand F 2 (Qmin.coeff j)) * Polynomial.X ^ j
  have hsh_eval : shifted.eval₂ φ f = 0 := by
    have hfeq : f = (1 - PowerSeries.X) * f.expand 2 (by decide) := thueMorseSignPS_eq_one_sub_X_mul_expand F
    let ev := Polynomial.eval₂RingHom φ f
    change ev shifted = 0; dsimp only [shifted]; rw [map_sum]
    have hsum_congr : ∑ j ∈ Finset.range (degMin + 1),
        ev (Polynomial.C ((1 - Polynomial.X : F[X]) ^ (degMin - j) *
          Polynomial.expand F 2 (Qmin.coeff j)) * Polynomial.X ^ j) =
        ∑ j ∈ Finset.range (degMin + 1), (1 - PowerSeries.X) ^ degMin *
          ((Qmin.coeff j : PowerSeries F).expand 2 (by decide) * (f.expand 2 (by decide)) ^ j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : j ≤ degMin := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [ev, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X, map_mul]
      have hc1 : φ ((1 - Polynomial.X : F[X]) ^ (degMin - j)) = (1 - PowerSeries.X) ^ (degMin - j) := by simp [φ]
      have hc2 : φ (Polynomial.expand F 2 (Qmin.coeff j)) = (Qmin.coeff j : PowerSeries F).expand 2 (by decide) := by
        simpa [φ] using coe_poly_expand_two (Qmin.coeff j)
      rw [hc1, hc2]; conv_lhs => rw [hfeq, mul_pow]
      have hp : (1 - PowerSeries.X : PowerSeries F) ^ (degMin - j) * (1 - PowerSeries.X) ^ j =
          (1 - PowerSeries.X) ^ degMin := by rw [← pow_add, Nat.sub_add_cancel hjm]
      calc (1 - PowerSeries.X) ^ (degMin - j) * (Qmin.coeff j : PowerSeries F).expand 2 (by decide) *
            ((1 - PowerSeries.X) ^ j * (f.expand 2 (by decide)) ^ j)
          = ((1 - PowerSeries.X) ^ (degMin - j) * (1 - PowerSeries.X) ^ j) *
              ((Qmin.coeff j : PowerSeries F).expand 2 (by decide) * (f.expand 2 (by decide)) ^ j) := by ring
        _ = (1 - PowerSeries.X) ^ degMin *
              ((Qmin.coeff j : PowerSeries F).expand 2 (by decide) * (f.expand 2 (by decide)) ^ j) := by rw [hp]
    rw [hsum_congr, ← Finset.mul_sum]
    have hexp_eval : (∑ j ∈ Finset.range (degMin + 1),
        (Qmin.coeff j : PowerSeries F).expand 2 (by decide) * (f.expand 2 (by decide)) ^ j) =
        (Qmin.eval₂ φ f).expand 2 (by decide) := by
      rw [Polynomial.eval₂_eq_sum_range, ← hQ_deg, map_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [map_mul, map_pow]; rfl
    rw [hexp_eval, hQ_eval, map_zero, mul_zero]
  have hsh_gt : ∀ k : ℕ, degMin < k → shifted.coeff k = 0 := fun k hk => by
    rw [Polynomial.finsetSum_coeff]
    exact Finset.sum_eq_zero fun j hj => by
      have hjk : j < k := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hk
      rw [Polynomial.coeff_C_mul_X_pow]; simp [hjk.ne']
  have hsh_m : shifted.coeff degMin = Polynomial.expand F 2 leadA := by
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single degMin]
    · rw [Polynomial.coeff_C_mul_X_pow]; simp [leadA]
    · intro j _ hjm; rw [Polynomial.coeff_C_mul_X_pow]; simp [hjm.symm]
    · exact fun h => False.elim (h (Finset.mem_range.mpr (Nat.lt_succ_self degMin)))
  have hsh_0 : shifted.coeff 0 = (1 - Polynomial.X : F[X]) ^ degMin * Polynomial.expand F 2 constA := by
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single 0]
    · rw [Polynomial.coeff_C_mul_X_pow]; simp [constA]
    · intro j _ hj0; rw [Polynomial.coeff_C_mul_X_pow]; simp [hj0.symm]
    · exact fun h => False.elim (h (Finset.mem_range.mpr (by omega)))
  let elim : (F[X])[X] := Polynomial.C (Polynomial.expand F 2 leadA) * Qmin - Polynomial.C leadA * shifted
  have helim_eval : elim.eval₂ φ f = 0 := by
    simp only [elim, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, hQ_eval, hsh_eval, mul_zero, sub_zero]
  have helim_zero : elim = 0 := by
    by_contra hne
    have hdeg_lt : elim.natDegree < degMin := by
      by_contra hge; push Not at hge
      have hc0 : elim.coeff elim.natDegree = 0 := by
        simp only [elim, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        rcases eq_or_lt_of_le hge with heq | hgt
        · rw [← heq, hsh_m]; change Polynomial.expand F 2 leadA * leadA - leadA * Polynomial.expand F 2 leadA = 0; ring
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hQ_deg.symm ▸ hgt), hsh_gt _ hgt, mul_zero, mul_zero, sub_zero]
      exact Polynomial.leadingCoeff_ne_zero.mpr hne hc0
    have := hmin elim hne helim_eval; omega
  have helim_0 : elim.coeff 0 = 0 := by rw [helim_zero, Polynomial.coeff_zero]
  simp only [elim, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hsh_0] at helim_0
  have hid : Polynomial.expand F 2 leadA * constA =
      leadA * ((1 - Polynomial.X : F[X]) ^ degMin * Polynomial.expand F 2 constA) := sub_eq_zero.mp helim_0
  have hexp1 : Polynomial.expand F 2 leadA ≠ 0 := (Polynomial.expand_ne_zero (by decide)).mpr hlead_ne
  have hexp0 : Polynomial.expand F 2 constA ≠ 0 := (Polynomial.expand_ne_zero (by decide)).mpr hconst_ne
  have hsub_ne : (1 - Polynomial.X : F[X]) ^ degMin ≠ 0 := pow_ne_zero _ fun h0 => by
    have h1 := congrArg (Polynomial.eval 0) h0; simp at h1
  have hrm := congrArg (Polynomial.rootMultiplicity 1) hid
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hexp1 hconst_ne),
    Polynomial.rootMultiplicity_mul (mul_ne_zero hlead_ne (mul_ne_zero hsub_ne hexp0)),
    Polynomial.rootMultiplicity_mul (mul_ne_zero hsub_ne hexp0),
    rootMultiplicity_one_expand_two, rootMultiplicity_one_expand_two, rootMultiplicity_one_one_sub_X_pow] at hrm
  omega

/- Section 2 (Step 2): Fixed-L Integer Auxiliary Polynomial and Vanishing Order -/

/-- Bivariate polynomial of bidegree at most (L, L) evaluated at (X, thueMorseSignPS R). -/
noncomputable def thueMorseAuxPS {R : Type*} [CommRing R] (L : ℕ)
    (c : Fin (L + 1) × Fin (L + 1) → R) : PowerSeries R :=
  ∑ i : Fin (L + 1), ∑ j : Fin (L + 1),
    PowerSeries.C (c (i, j)) * PowerSeries.X ^ i.1 * (thueMorseSignPS R) ^ j.1

private theorem map_thueMorseAuxPS {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (L : ℕ)
    (c : Fin (L + 1) × Fin (L + 1) → R) :
    PowerSeries.map φ (thueMorseAuxPS L c) = thueMorseAuxPS L (fun p => φ (c p)) := by
  simp only [thueMorseAuxPS, map_sum, map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_X,
    map_thueMorseSignPS]

/-- Step 2: for every L, there exist a nonzero integer coefficient matrix c and a
vanishing order V >= (L + 1)^2 - 1 such that thueMorseAuxPS L c vanishes below V
and has nonzero V-th Taylor coefficient over C. -/
theorem exists_thueMorse_aux_poly_vanishing (L : ℕ) :
    ∃ (c : Fin (L + 1) × Fin (L + 1) → ℤ) (V : ℕ),
      c ≠ 0 ∧
      (L + 1) * (L + 1) - 1 ≤ V ∧
      PowerSeries.coeff V (thueMorseAuxPS L (fun p => (c p : ℂ))) ≠ 0 ∧
      ∀ n < V, PowerSeries.coeff n (thueMorseAuxPS L (fun p => (c p : ℂ))) = 0 := by
  classical
  let numRows : ℕ := (L + 1) * (L + 1) - 1
  let linMap : (Fin (L + 1) × Fin (L + 1) → ℚ) →ₗ[ℚ] (Fin numRows → ℚ) :=
    { toFun := fun c k => PowerSeries.coeff k.1 (thueMorseAuxPS L c)
      map_add' := fun a b => by ext k; simp only [thueMorseAuxPS, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r a => by
        ext k; simp only [thueMorseAuxPS, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc,
          ← Finset.mul_sum, PowerSeries.coeff_C_mul, RingHom.id_apply] }
  have hrank : Module.finrank ℚ (Fin numRows → ℚ) < Module.finrank ℚ (Fin (L + 1) × Fin (L + 1) → ℚ) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Module.finrank_fintype_fun_eq_card,
      Fintype.card_prod, Fintype.card_fin]
    have : 1 ≤ (L + 1) * (L + 1) := by nlinarith
    omega
  obtain ⟨ratC, hker, hratC_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt hrank)
  have hlin0 : linMap ratC = 0 := LinearMap.mem_ker.mp hker
  let denom : ℕ := ∏ p : Fin (L + 1) × Fin (L + 1), (ratC p).den
  have hden_pos : 0 < denom := Finset.prod_pos fun p _ => (ratC p).pos
  let intC : Fin (L + 1) × Fin (L + 1) → ℤ := fun p => (ratC p).num * ((denom / (ratC p).den : ℕ) : ℤ)
  have hint_eq : ∀ p, ((intC p : ℤ) : ℚ) = (denom : ℚ) * ratC p := fun p => by
    have hdvd : (ratC p).den ∣ denom := Finset.dvd_prod_of_mem _ (Finset.mem_univ p)
    have hne : ((ratC p).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ratC p).pos.ne'
    dsimp only [intC]; rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd hne]
    calc ((ratC p).num : ℚ) * ((denom : ℚ) / ((ratC p).den : ℚ))
        = (denom : ℚ) * (((ratC p).num : ℚ) / ((ratC p).den : ℚ)) := by ring
      _ = (denom : ℚ) * ratC p := by rw [Rat.num_div_den]
  have hint_ne : intC ≠ 0 := fun h0 => hratC_ne <| by
    ext p; have hp : ((intC p : ℤ) : ℚ) = 0 := by rw [h0]; simp
    rw [hint_eq p, mul_eq_zero] at hp; exact hp.resolve_left (Nat.cast_ne_zero.mpr hden_pos.ne')
  let psC : PowerSeries ℂ := thueMorseAuxPS L (fun p => (intC p : ℂ))
  have hps_lt : ∀ n < numRows, PowerSeries.coeff n psC = 0 := fun n hn => by
    have hq : PowerSeries.coeff n (thueMorseAuxPS L ratC) = 0 := by simpa [linMap] using congrFun hlin0 ⟨n, hn⟩
    have hmulQ : thueMorseAuxPS L (fun p => (intC p : ℚ)) = PowerSeries.C (denom : ℚ) * thueMorseAuxPS L ratC := by
      simp only [thueMorseAuxPS, hint_eq, map_mul, Finset.mul_sum, mul_assoc]
    have hmap : PowerSeries.map (Rat.castHom ℂ) (thueMorseAuxPS L (fun p => (intC p : ℚ))) = psC := by
      rw [map_thueMorseAuxPS]; rfl
    rw [← hmap, PowerSeries.coeff_map, hmulQ, PowerSeries.coeff_C_mul, hq, mul_zero, map_zero]
  let bivPoly : (ℂ[X])[X] := ∑ j : Fin (L + 1),
    Polynomial.C (∑ i : Fin (L + 1), Polynomial.C (intC (i, j) : ℂ) * Polynomial.X ^ i.1) * Polynomial.X ^ j.1
  have hbiv_ne : bivPoly ≠ 0 := by
    obtain ⟨⟨i₀, j₀⟩, hp₀⟩ : ∃ p, intC p ≠ 0 := by by_contra h; push Not at h; exact hint_ne (funext h)
    intro hP0
    have hj : bivPoly.coeff j₀.1 = ∑ i : Fin (L + 1), Polynomial.C (intC (i, j₀) : ℂ) * Polynomial.X ^ i.1 := by
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j₀]
      · rw [Polynomial.coeff_C_mul_X_pow]; simp
      · intro j _ hjne; rw [Polynomial.coeff_C_mul_X_pow]; split_ifs with h <;> [exact absurd (Fin.ext h.symm) hjne; rfl]
      · exact fun h => False.elim (h (Finset.mem_univ j₀))
    have hij : (bivPoly.coeff j₀.1).coeff i₀.1 = (intC (i₀, j₀) : ℂ) := by
      rw [hj, Polynomial.finsetSum_coeff, Finset.sum_eq_single i₀]
      · rw [Polynomial.coeff_C_mul_X_pow]; simp
      · intro i _ hine; rw [Polynomial.coeff_C_mul_X_pow]; split_ifs with h <;> [exact absurd (Fin.ext h.symm) hine; rfl]
      · exact fun h => False.elim (h (Finset.mem_univ i₀))
    rw [hP0, Polynomial.coeff_zero, Polynomial.coeff_zero] at hij; exact hp₀ (Int.cast_eq_zero.mp hij.symm)
  have hbiv_eval : bivPoly.eval₂ Polynomial.coeToPowerSeries.ringHom (thueMorseSignPS ℂ) = psC := by
    let ev := Polynomial.eval₂RingHom Polynomial.coeToPowerSeries.ringHom (thueMorseSignPS ℂ)
    change ev bivPoly = psC; dsimp only [bivPoly, psC, thueMorseAuxPS]
    rw [map_sum]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow]; simp only [ev, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
  have hps_ne : psC ≠ 0 := hbiv_eval ▸ thueMorseSignPS_transcendental_over_poly bivPoly hbiv_ne
  have hex_v : ∃ n : ℕ, PowerSeries.coeff n psC ≠ 0 := by by_contra h; push Not at h; exact hps_ne (by ext n; exact h n)
  let V : ℕ := Nat.find hex_v
  refine ⟨intC, V, hint_ne, ?_, Nat.find_spec hex_v, fun n hn => by by_contra hne; exact Nat.find_min hex_v hn hne⟩
  by_contra hlt; push Not at hlt; exact Nat.find_spec hex_v (hps_lt V hlt)

/- Section 3: Analytic Functional Equation and Taylor Asymptotic -/

/-- Analytic Thue-Morse signed power series evaluated at z in C. -/
noncomputable def thueMorseSignSeries (z : ℂ) : ℂ := ∑' n : ℕ, (thueMorseSign n : ℂ) * z ^ n

private theorem summable_norm_thueMorseSignSeries {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => ‖(thueMorseSign n : ℂ) * z ^ n‖) := by
  simp only [norm_mul, norm_thueMorseSign_cast, one_mul, norm_pow]; exact summable_geometric_of_lt_one (norm_nonneg z) hz

private theorem thueMorseSignSeries_eq_one_sub_mul {z : ℂ} (hz : ‖z‖ < 1) :
    thueMorseSignSeries z = (1 - z) * thueMorseSignSeries (z ^ 2) := by
  let g : ℕ → ℂ := fun n => (thueMorseSign n : ℂ) * z ^ n
  have hg : Summable g := (summable_norm_thueMorseSignSeries hz).of_norm
  have he := hg.comp_injective (fun a b (h : 2 * a = 2 * b) => by omega)
  have ho := hg.comp_injective (fun a b (h : 2 * a + 1 = 2 * b + 1) => by omega)
  have he_eq : (fun k : ℕ => g (2 * k)) = fun k => (thueMorseSign k : ℂ) * (z ^ 2) ^ k :=
    funext fun k => by simp [g, thueMorseSign_two_mul, pow_mul]
  have ho_eq : (fun k : ℕ => g (2 * k + 1)) = fun k => (-z) * ((thueMorseSign k : ℂ) * (z ^ 2) ^ k) :=
    funext fun k => by simp [g, thueMorseSign_two_mul_add_one, pow_succ, pow_mul]; ring
  change (∑' n : ℕ, g n) = (1 - z) * thueMorseSignSeries (z ^ 2)
  rw [← tsum_even_add_odd he ho, he_eq, ho_eq, tsum_mul_left]
  change thueMorseSignSeries (z ^ 2) + (-z) * thueMorseSignSeries (z ^ 2) = (1 - z) * thueMorseSignSeries (z ^ 2); ring

private theorem thueMorseSignSeries_iter {α : ℂ} (hα : ‖α‖ < 1) (k : ℕ) :
    thueMorseSignSeries α = (∏ r ∈ Finset.range k, (1 - α ^ (2 ^ r))) * thueMorseSignSeries (α ^ (2 ^ k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hzk : ‖α ^ (2 ^ k)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg α) hα (pow_ne_zero k (by decide))
    rw [ih, thueMorseSignSeries_eq_one_sub_mul hzk, Finset.prod_range_succ,
      show (α ^ (2 ^ k)) ^ 2 = α ^ (2 ^ (k + 1)) by rw [← pow_mul, pow_succ]]; ring

private def SeriesAt (S : PowerSeries ℂ) (z v : ℂ) : Prop :=
  Summable (fun n : ℕ => ‖PowerSeries.coeff n S * z ^ n‖) ∧ HasSum (fun n : ℕ => PowerSeries.coeff n S * z ^ n) v

private theorem seriesAt_const (a z : ℂ) : SeriesAt (PowerSeries.C a) z a := by
  have h0 : ∀ n ≠ 0, PowerSeries.coeff n (PowerSeries.C a) * z ^ n = 0 := fun n hn => by simp [PowerSeries.coeff_C_of_ne_zero hn]
  exact ⟨summable_of_ne_finset_zero (s := {0}) (fun n hn => by simp [h0 n (by simpa using hn)]), by simpa using hasSum_single 0 h0⟩

private theorem seriesAt_X (z : ℂ) : SeriesAt PowerSeries.X z z := by
  have h0 : ∀ n ≠ 1, PowerSeries.coeff n (PowerSeries.X : PowerSeries ℂ) * z ^ n = 0 := fun n hn => by simp [PowerSeries.coeff_X, hn]
  exact ⟨summable_of_ne_finset_zero (s := {1}) (fun n hn => by simp [h0 n (by simpa using hn)]), by simpa using hasSum_single 1 h0⟩

private theorem seriesAt_mul {S₁ S₂ : PowerSeries ℂ} {z v₁ v₂ : ℂ}
    (h₁ : SeriesAt S₁ z v₁) (h₂ : SeriesAt S₂ z v₂) : SeriesAt (S₁ * S₂) z (v₁ * v₂) := by
  have hc : ∀ n : ℕ, PowerSeries.coeff n (S₁ * S₂) * z ^ n =
      ∑ p ∈ Finset.antidiagonal n, (PowerSeries.coeff p.1 S₁ * z ^ p.1) * (PowerSeries.coeff p.2 S₂ * z ^ p.2) := fun n => by
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p hp => by rw [← Finset.mem_antidiagonal.mp hp, pow_add]; ring
  have hs : Summable (fun n : ℕ => ‖PowerSeries.coeff n (S₁ * S₂) * z ^ n‖) :=
    (summable_norm_sum_mul_antidiagonal_of_summable_norm h₁.1 h₂.1).congr fun n => by rw [← hc n]
  exact ⟨hs, hs.of_norm.hasSum_iff.mpr <| by
    rw [tsum_congr hc, ← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h₁.1 h₂.1, h₁.2.tsum_eq, h₂.2.tsum_eq]⟩

private theorem seriesAt_pow {S : PowerSeries ℂ} {z v : ℂ} (h : SeriesAt S z v) (k : ℕ) : SeriesAt (S ^ k) z (v ^ k) := by
  induction k with
  | zero => simpa using seriesAt_const 1 z
  | succ k ih => rw [pow_succ, pow_succ]; exact seriesAt_mul ih h

private theorem seriesAt_sum {ι : Type*} (s : Finset ι) (S : ι → PowerSeries ℂ) (z : ℂ) (v : ι → ℂ)
    (h : ∀ i ∈ s, SeriesAt (S i) z (v i)) : SeriesAt (∑ i ∈ s, S i) z (∑ i ∈ s, v i) := by
  have hs : Summable (fun n : ℕ => ‖PowerSeries.coeff n (∑ i ∈ s, S i) * z ^ n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => by rw [map_sum, Finset.sum_mul]; exact norm_sum_le _ _) (summable_sum fun i hi => (h i hi).1)
  exact ⟨hs, (hasSum_sum fun i hi => (h i hi).2).congr_fun fun n => by rw [map_sum, Finset.sum_mul]⟩

private theorem seriesAt_thueMorseAuxPS {L : ℕ} {z : ℂ} (hz : ‖z‖ < 1) (c : Fin (L + 1) × Fin (L + 1) → ℤ) :
    SeriesAt (thueMorseAuxPS L (fun p => (c p : ℂ))) z
      (∑ i : Fin (L + 1), ∑ j : Fin (L + 1), (c (i, j) : ℂ) * z ^ i.1 * (thueMorseSignSeries z) ^ j.1) := by
  have hs0 : Summable (fun n : ℕ => ‖PowerSeries.coeff n (thueMorseSignPS ℂ) * z ^ n‖) :=
    (summable_norm_thueMorseSignSeries hz).congr fun n => by rw [coeff_thueMorseSignPS]
  have hf : SeriesAt (thueMorseSignPS ℂ) z (thueMorseSignSeries z) :=
    ⟨hs0, hs0.of_norm.hasSum_iff.mpr (tsum_congr fun n => by rw [coeff_thueMorseSignPS])⟩
  dsimp only [thueMorseAuxPS]
  refine seriesAt_sum Finset.univ
    (fun i : Fin (L + 1) => ∑ j : Fin (L + 1), PowerSeries.C (c (i, j) : ℂ) * PowerSeries.X ^ i.1 * (thueMorseSignPS ℂ) ^ j.1)
    z (fun i : Fin (L + 1) => ∑ j : Fin (L + 1), (c (i, j) : ℂ) * z ^ i.1 * (thueMorseSignSeries z) ^ j.1)
    fun i _ => seriesAt_sum Finset.univ
      (fun j : Fin (L + 1) => PowerSeries.C (c (i, j) : ℂ) * PowerSeries.X ^ i.1 * (thueMorseSignPS ℂ) ^ j.1)
      z (fun j : Fin (L + 1) => (c (i, j) : ℂ) * z ^ i.1 * (thueMorseSignSeries z) ^ j.1)
      fun j _ => seriesAt_mul (seriesAt_mul (seriesAt_const (c (i, j) : ℂ) z) (seriesAt_pow (seriesAt_X z) i.1))
        (seriesAt_pow hf j.1)

private theorem powerSeries_tail_bound (S : PowerSeries ℂ) (V : ℕ) {rad : ℝ} (hrad : 0 < rad)
    (hs : Summable (fun n : ℕ => ‖PowerSeries.coeff n S * (rad : ℂ) ^ n‖)) {z : ℂ} (hz : ‖z‖ ≤ rad / 2)
    (hzs : Summable (fun m : ℕ => ‖PowerSeries.coeff (m + (V + 1)) S * z ^ (m + (V + 1))‖)) :
    ‖∑' m : ℕ, PowerSeries.coeff (m + (V + 1)) S * z ^ (m + (V + 1))‖ ≤
      (2 * (∑' n : ℕ, ‖PowerSeries.coeff n S * (rad : ℂ) ^ n‖) / rad ^ (V + 1)) * ‖z‖ ^ (V + 1) := by
  let supM : ℝ := ∑' n : ℕ, ‖PowerSeries.coeff n S * (rad : ℂ) ^ n‖
  have hM_nn : 0 ≤ supM := tsum_nonneg fun _ => norm_nonneg _
  have hnorm_rad : ‖(rad : ℂ)‖ = rad := Complex.norm_of_nonneg hrad.le
  have hterm : ∀ m : ℕ, ‖PowerSeries.coeff (m + (V + 1)) S * z ^ (m + (V + 1))‖ ≤
      (supM * (‖z‖ / rad) ^ (V + 1)) * ((1 : ℝ) / 2) ^ m := fun m => by
    have hbd : ‖PowerSeries.coeff (m + (V + 1)) S‖ * rad ^ (m + (V + 1)) ≤ supM := by
      simpa [supM, norm_mul, norm_pow, hnorm_rad, abs_of_pos hrad] using hs.le_tsum (m + (V + 1)) (fun _ _ => norm_nonneg _)
    have hdiv : ‖z‖ / rad ≤ 1 / 2 := by rw [div_le_iff₀ hrad]; linarith
    have hz_eq : ‖z‖ ^ (m + (V + 1)) = rad ^ (m + (V + 1)) * (‖z‖ / rad) ^ (m + (V + 1)) := by
      rw [← mul_pow, mul_div_cancel₀ _ hrad.ne']
    calc ‖PowerSeries.coeff (m + (V + 1)) S * z ^ (m + (V + 1))‖
        = (‖PowerSeries.coeff (m + (V + 1)) S‖ * rad ^ (m + (V + 1))) * (‖z‖ / rad) ^ (m + (V + 1)) := by
          rw [norm_mul, norm_pow, hz_eq, mul_assoc]
      _ ≤ supM * (‖z‖ / rad) ^ (m + (V + 1)) := mul_le_mul_of_nonneg_right hbd (by positivity)
      _ = (supM * (‖z‖ / rad) ^ (V + 1)) * (‖z‖ / rad) ^ m := by rw [add_comm, pow_add]; ring
      _ ≤ (supM * (‖z‖ / rad) ^ (V + 1)) * ((1 : ℝ) / 2) ^ m :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdiv m) (by positivity)
  have hgeom : Summable (fun m : ℕ => (supM * (‖z‖ / rad) ^ (V + 1)) * ((1 : ℝ) / 2) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsum_eq : (∑' m : ℕ, (supM * (‖z‖ / rad) ^ (V + 1)) * ((1 : ℝ) / 2) ^ m) =
      (2 * supM / rad ^ (V + 1)) * ‖z‖ ^ (V + 1) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num),
      show (1 - (1 : ℝ) / 2)⁻¹ = 2 by norm_num, div_pow]; ring
  exact (norm_tsum_le_tsum_norm hzs).trans ((hzs.tsum_le_tsum hterm hgeom).trans_eq hsum_eq)

private theorem thueMorseAuxPS_taylor_asymptotic {L V : ℕ}
    (c : Fin (L + 1) × Fin (L + 1) → ℤ)
    (hV_ne : PowerSeries.coeff V (thueMorseAuxPS L (fun p => (c p : ℂ))) ≠ 0)
    (hV_zero : ∀ n < V, PowerSeries.coeff n (thueMorseAuxPS L (fun p => (c p : ℂ))) = 0)
    {α : ℂ} (hα_pos : 0 < ‖α‖) (hα_lt1 : ‖α‖ < 1) :
    let psE := thueMorseAuxPS L (fun p => (c p : ℂ))
    let leadE := PowerSeries.coeff V psE
    let evalFun : ℂ → ℂ := fun z => ∑ i : Fin (L + 1), ∑ j : Fin (L + 1),
      (c (i, j) : ℂ) * z ^ i.1 * (thueMorseSignSeries z) ^ j.1
    ∀ᶠ k : ℕ in atTop,
      evalFun (α ^ (2 ^ k)) ≠ 0 ∧ ‖evalFun (α ^ (2 ^ k))‖ ≤ 2 * ‖leadE‖ * ‖α‖ ^ (V * 2 ^ k) := by
  intro psE leadE evalFun
  let rad : ℝ := (‖α‖ + 1) / 2
  have hrad_pos : 0 < rad := by dsimp only [rad]; linarith
  have hrad_lt1 : rad < 1 := by dsimp only [rad]; linarith
  have hs_rad := (seriesAt_thueMorseAuxPS (z := (rad : ℂ)) (by rw [Complex.norm_of_nonneg hrad_pos.le]; exact hrad_lt1) c).1
  let tailConst : ℝ := 2 * (∑' n : ℕ, ‖PowerSeries.coeff n psE * (rad : ℂ) ^ n‖) / rad ^ (V + 1)
  have htend_z : Tendsto (fun k : ℕ => ‖α ^ (2 ^ k)‖) atTop (nhds 0) :=
    squeeze_zero (fun _ => norm_nonneg _)
      (fun k => by rw [norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg α) hα_lt1.le (Nat.lt_pow_self (by decide : 1 < 2)).le)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg α) hα_lt1)
  have hlead_pos : 0 < ‖leadE‖ := norm_pos_iff.mpr hV_ne
  have htend_tail : Tendsto (fun k : ℕ => tailConst * ‖α ^ (2 ^ k)‖) atTop (nhds 0) := by
    simpa using htend_z.const_mul tailConst
  filter_upwards [htend_z.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < rad / 2)),
    htend_tail.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ‖leadE‖ / 2))] with k hk_rad hk_tail
  set z : ℂ := α ^ (2 ^ k)
  have hz_pos : 0 < ‖z‖ := by dsimp only [z]; rw [norm_pow]; exact pow_pos hα_pos _
  have hev_z := seriesAt_thueMorseAuxPS (by linarith : ‖z‖ < 1) c
  have hfin : ∑ n ∈ Finset.range (V + 1), PowerSeries.coeff n psE * z ^ n = leadE * z ^ V := by
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun n hn => by rw [hV_zero n (Finset.mem_range.mp hn), zero_mul], zero_add]
  let rem : ℂ := ∑' m : ℕ, PowerSeries.coeff (m + (V + 1)) psE * z ^ (m + (V + 1))
  have heval_eq : evalFun z = leadE * z ^ V + rem := by
    dsimp only [evalFun]; rw [← hev_z.2.tsum_eq, ← hev_z.1.of_norm.sum_add_tsum_nat_add (V + 1), hfin]
  have hrem_bd : ‖rem‖ ≤ (‖leadE‖ / 2) * ‖z‖ ^ V := by
    have h1 := powerSeries_tail_bound psE V hrad_pos hs_rad hk_rad.le ((summable_nat_add_iff (V + 1)).2 hev_z.1)
    have h2 : tailConst * ‖z‖ ^ (V + 1) ≤ (‖leadE‖ / 2) * ‖z‖ ^ V := by
      rw [pow_succ', ← mul_assoc]; exact mul_le_mul_of_nonneg_right hk_tail.le (by positivity)
    exact h1.trans h2
  have hlead_norm : ‖leadE * z ^ V‖ = ‖leadE‖ * ‖z‖ ^ V := by rw [norm_mul, norm_pow]
  have hlow : ‖leadE * z ^ V‖ - ‖rem‖ ≤ ‖evalFun z‖ := by
    have h1 := norm_add_le (evalFun z) (-rem); have h2 : evalFun z + -rem = leadE * z ^ V := by rw [heval_eq]; ring
    rw [h2, norm_neg] at h1; linarith
  have heval_pos : 0 < ‖evalFun z‖ := by have : 0 < (‖leadE‖ / 2) * ‖z‖ ^ V := mul_pos (by positivity) (pow_pos hz_pos V); linarith
  have hupp : ‖evalFun z‖ ≤ 2 * ‖leadE‖ * ‖α‖ ^ (V * 2 ^ k) := by
    have hadd_tri : ‖evalFun z‖ ≤ ‖leadE * z ^ V‖ + ‖rem‖ := heval_eq ▸ norm_add_le _ _
    have hpow_z : ‖z‖ ^ V = ‖α‖ ^ (V * 2 ^ k) := by dsimp only [z]; rw [norm_pow, ← pow_mul, mul_comm (2 ^ k) V]
    rw [hlead_norm] at hadd_tri; rw [← hpow_z]; linarith
  exact ⟨norm_pos_iff.mp heval_pos, hupp⟩

/- Section 4: Multiplicative Denominator Clearing and Signed Series Transcendence -/

private theorem sum_range_two_pow (k : ℕ) : (∑ r ∈ Finset.range k, 2 ^ r) + 1 = 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ']; omega

private theorem house_prod_le {K ι : Type*} [Field K] [NumberField K] (s : Finset ι) (f : ι → K) :
    NumberField.house (∏ x ∈ s, f x) ≤ ∏ x ∈ s, NumberField.house (f x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (NumberField.house_intCast (K := K) 1).le
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (NumberField.house_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left ih (NumberField.house_nonneg _))

private theorem house_sub_le' {K : Type*} [Field K] [NumberField K] (x y : K) :
    NumberField.house (x - y) ≤ NumberField.house x + NumberField.house y := by
  simpa [sub_eq_add_neg, NumberField.house, map_neg] using NumberField.house_add_le x (-y)

private theorem house_nat_pow_mul_pow_le' {K : Type*} [Field K] [NumberField K]
    {D m n : ℕ} {x : K} {A B : ℝ} (hD : (D : ℝ) ≤ A) (hx : NumberField.house x ≤ B) :
    NumberField.house ((D : K) ^ m * x ^ n) ≤ A ^ m * B ^ n := by
  refine (NumberField.house_mul_le _ _).trans ?_
  rw [NumberField.house_pow, NumberField.house_pow, show NumberField.house (D : K) = D from by
    simpa using NumberField.house_intCast (K := K) (D : ℤ)]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hD m)
    (pow_le_pow_left₀ (NumberField.house_nonneg _) hx n)
    (pow_nonneg (NumberField.house_nonneg _) _) (pow_nonneg ((Nat.cast_nonneg D).trans hD) _)

private theorem house_biv_mahler_le {K : Type*} [Field K] [NumberField K]
    {comDen L k : ℕ} {intAlpha denPow numPow : 𝓞 K} {H : ℝ} (hH1 : 1 ≤ H) (hDH : (comDen : ℝ) ≤ H)
    (haH : NumberField.house (intAlpha : K) ≤ H) (hU : NumberField.house (denPow : K) ≤ (2 * H) ^ (2 ^ k))
    (hV : NumberField.house (numPow : K) ≤ (2 * H) ^ (2 ^ k)) (c : Fin (L + 1) × Fin (L + 1) → ℤ) :
    let lint : 𝓞 K := ∑ i : Fin (L + 1), ∑ j : Fin (L + 1), (c (i, j) : 𝓞 K) *
      ((comDen : 𝓞 K) ^ ((L - i.1) * 2 ^ k) * intAlpha ^ (i.1 * 2 ^ k)) * (numPow ^ j.1 * denPow ^ (L - j.1))
    NumberField.house (lint : K) ≤
      (∑ i : Fin (L + 1), ∑ j : Fin (L + 1), (|(c (i, j) : ℤ)| : ℝ)) * ((2 * H) ^ 2) ^ (L * 2 ^ k) := by
  intro lint; let toField : 𝓞 K →+* K := algebraMap (𝓞 K) K
  change NumberField.house (toField lint) ≤ _; dsimp only [lint]; rw [map_sum]
  refine (NumberField.house_sum_le_sum_house _ _).trans ?_; rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_; rw [map_sum, Finset.sum_mul]
  refine (NumberField.house_sum_le_sum_house _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hH_nn : 0 ≤ 2 * H := by linarith
  have hb1 : NumberField.house (toField ((comDen : 𝓞 K) ^ ((L - i.1) * 2 ^ k) * intAlpha ^ (i.1 * 2 ^ k))) ≤ (2 * H) ^ (L * 2 ^ k) := by
    simp only [map_mul, map_pow, map_natCast]
    exact (house_nat_pow_mul_pow_le' (A := 2 * H) (B := 2 * H) (by linarith) (by linarith)).trans_eq
      (by rw [← pow_add, ← add_mul, Nat.sub_add_cancel (Nat.lt_succ_iff.mp i.2)])
  have hb2 : NumberField.house (toField (numPow ^ j.1 * denPow ^ (L - j.1))) ≤ (2 * H) ^ (L * 2 ^ k) := by
    rw [map_mul, map_pow, map_pow]; refine (NumberField.house_mul_le _ _).trans ?_; rw [NumberField.house_pow, NumberField.house_pow]
    calc NumberField.house (toField numPow) ^ j.1 * NumberField.house (toField denPow) ^ (L - j.1)
        ≤ ((2 * H) ^ (2 ^ k)) ^ j.1 * ((2 * H) ^ (2 ^ k)) ^ (L - j.1) :=
          mul_le_mul (pow_le_pow_left₀ (NumberField.house_nonneg _) hV _) (pow_le_pow_left₀ (NumberField.house_nonneg _) hU _)
            (pow_nonneg (NumberField.house_nonneg _) _) (pow_nonneg (pow_nonneg hH_nn _) _)
      _ = (2 * H) ^ (L * 2 ^ k) := by rw [← pow_mul, ← pow_mul, ← pow_add, ← mul_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp j.2), mul_comm (2 ^ k) L]
  have hcm : NumberField.house (toField (c (i, j) : 𝓞 K)) = (|(c (i, j) : ℤ)| : ℝ) := by simp [map_intCast]
  rw [map_mul, map_mul]
  calc NumberField.house (toField (c (i, j) : 𝓞 K) * toField ((comDen : 𝓞 K) ^ ((L - i.1) * 2 ^ k) * intAlpha ^ (i.1 * 2 ^ k)) *
          toField (numPow ^ j.1 * denPow ^ (L - j.1)))
      ≤ (NumberField.house (toField (c (i, j) : 𝓞 K)) * NumberField.house (toField ((comDen : 𝓞 K) ^ ((L - i.1) * 2 ^ k) * intAlpha ^ (i.1 * 2 ^ k)))) *
          NumberField.house (toField (numPow ^ j.1 * denPow ^ (L - j.1))) :=
        (NumberField.house_mul_le _ _).trans (mul_le_mul_of_nonneg_right (NumberField.house_mul_le _ _) (NumberField.house_nonneg _))
    _ ≤ ((|(c (i, j) : ℤ)| : ℝ) * (2 * H) ^ (L * 2 ^ k)) * (2 * H) ^ (L * 2 ^ k) := by
        rw [hcm]; exact mul_le_mul (mul_le_mul_of_nonneg_left hb1 (by positivity)) hb2 (NumberField.house_nonneg _) (by positivity)
    _ = (|(c (i, j) : ℤ)| : ℝ) * ((2 * H) ^ 2) ^ (L * 2 ^ k) := by rw [mul_assoc, ← pow_add, ← two_mul, pow_mul]

/-- Transcendence of the signed Thue-Morse series at any nonzero algebraic point
in the open unit disk. -/
theorem transcendental_thue_morse_sign_mahler :
    ∀ α : ℂ, IsAlgebraic ℚ α → 0 < ‖α‖ → ‖α‖ < 1 →
      Transcendental ℚ (thueMorseSignSeries α) := by
  intro α hα hα_pos hα_lt1 hβ
  let β : ℂ := thueMorseSignSeries α
  let nf : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({α, β} : Set ℂ)
  have hfin : FiniteDimensional ℚ nf := IntermediateField.finiteDimensional_adjoin fun x hx => by
    rcases hx with rfl | rfl <;> [exact hα.isIntegral; exact hβ.isIntegral]
  have : NumberField nf := NumberField.mk
  let embC : nf →+* ℂ := nf.val.toRingHom
  let toField : 𝓞 nf →+* nf := algebraMap (𝓞 nf) nf
  let embO : 𝓞 nf →+* ℂ := embC.comp toField
  let degK : ℕ := Module.finrank ℚ nf
  let αK : nf := ⟨α, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let βK : nf := ⟨β, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  obtain ⟨q_α, hqα, hα_int⟩ := PiTower.SchneiderEngine.exists_pos_nat_mul_isIntegral αK hα
  obtain ⟨q_β, hqβ, hβ_int⟩ := PiTower.SchneiderEngine.exists_pos_nat_mul_isIntegral βK hβ
  let comDen : ℕ := q_α * q_β
  let intAlpha : 𝓞 nf := (q_β : 𝓞 nf) * ⟨(q_α : nf) * αK, hα_int⟩
  let intBeta : 𝓞 nf := (q_α : 𝓞 nf) * ⟨(q_β : nf) * βK, hβ_int⟩
  have haK : toField intAlpha = (comDen : nf) * αK := by
    change ((q_β : 𝓞 nf) : nf) * ((q_α : nf) * αK) = (comDen : nf) * αK; simp only [map_natCast, comDen, Nat.cast_mul]; ring
  have hbK : toField intBeta = (comDen : nf) * βK := by
    change ((q_α : 𝓞 nf) : nf) * ((q_β : nf) * βK) = (comDen : nf) * βK; simp only [map_natCast, comDen, Nat.cast_mul]; ring
  let H : ℝ := max (comDen : ℝ) (max (NumberField.house (intAlpha : nf)) (max (NumberField.house (intBeta : nf)) 1))
  have hH1 : 1 ≤ H := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hDH : (comDen : ℝ) ≤ H := le_max_left _ _
  have haH : NumberField.house (intAlpha : nf) ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have hbH : NumberField.house (intBeta : nf) ≤ H := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  let B : ℝ := (2 * H) ^ 2
  let C₁ : ℝ := 2 * H ^ 2 * B ^ (degK - 1)
  have htendL : Tendsto (fun L : ℕ => C₁ * ‖α‖ ^ L) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg α) hα_lt1).const_mul C₁
  obtain ⟨L, hL1, hL_sm⟩ := ((eventually_ge_atTop 1).and (htendL.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).exists
  obtain ⟨c, V, -, hNV, hV_ne, hV_zero⟩ := exists_thueMorse_aux_poly_vanishing L
  let leadE := PowerSeries.coeff V (thueMorseAuxPS L (fun p => (c p : ℂ)))
  let evalFun : ℂ → ℂ := fun z => ∑ i : Fin (L + 1), ∑ j : Fin (L + 1), (c (i, j) : ℂ) * z ^ i.1 * (thueMorseSignSeries z) ^ j.1
  have hLLV : L * L ≤ V := by
    have : L * L + 1 ≤ (L + 1) * (L + 1) := by nlinarith
    omega
  have hstep : C₁ ^ L * ‖α‖ ^ V ≤ 1 / 2 := calc
    C₁ ^ L * ‖α‖ ^ V ≤ C₁ ^ L * ‖α‖ ^ (L * L) := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg α) hα_lt1.le hLLV) (by positivity)
    _ = (C₁ * ‖α‖ ^ L) ^ L := by rw [pow_mul, ← mul_pow]
    _ ≤ ((1 : ℝ) / 2) ^ L := pow_le_pow_left₀ (by positivity) hL_sm.le L
    _ ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  let coeffSum : ℝ := ∑ i : Fin (L + 1), ∑ j : Fin (L + 1), (|(c (i, j) : ℤ)| : ℝ)
  have hCP_nn : 0 ≤ coeffSum := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  let Kconst : ℝ := 2 * ‖leadE‖ * coeffSum ^ (degK - 1)
  have hKc_nn : 0 ≤ Kconst := by positivity
  have htendK : Tendsto (fun k : ℕ => Kconst * ((1 : ℝ) / 2) ^ k) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul Kconst
  obtain ⟨k, hk1, ⟨heval_ne, heval_ub⟩, hk_sm⟩ := ((eventually_ge_atTop 1).and
    ((thueMorseAuxPS_taylor_asymptotic c hV_ne hV_zero hα_pos hα_lt1).and (htendK.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))))).exists
  have h2k_ge1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  let prodFac : ℂ := ∏ r ∈ Finset.range k, (1 - α ^ (2 ^ r))
  have hBk_ne : prodFac ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ h0 => by
    have h1 : ‖α ^ (2 ^ r)‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
    have hlt1 : ‖α ^ (2 ^ r)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg α) hα_lt1 (pow_ne_zero r (by decide))
    linarith
  let denPow : 𝓞 nf := (comDen : 𝓞 nf) * ∏ r ∈ Finset.range k, ((comDen : 𝓞 nf) ^ (2 ^ r) - intAlpha ^ (2 ^ r))
  let numPow : 𝓞 nf := (comDen : 𝓞 nf) ^ (2 ^ k - 1) * intBeta
  let lint : 𝓞 nf := ∑ i : Fin (L + 1), ∑ j : Fin (L + 1), (c (i, j) : 𝓞 nf) *
    ((comDen : 𝓞 nf) ^ ((L - i.1) * 2 ^ k) * intAlpha ^ (i.1 * 2 ^ k)) * (numPow ^ j.1 * denPow ^ (L - j.1))
  have hιU : embO denPow = (comDen : ℂ) ^ (2 ^ k) * prodFac := by
    have hprod_eq : ∏ r ∈ Finset.range k, embO ((comDen : 𝓞 nf) ^ (2 ^ r) - intAlpha ^ (2 ^ r)) = (comDen : ℂ) ^ (∑ r ∈ Finset.range k, 2 ^ r) * prodFac := by
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun r _ => ?_
      change embC (toField ((comDen : 𝓞 nf) ^ (2 ^ r) - intAlpha ^ (2 ^ r))) = _; simp only [map_sub, map_pow, map_natCast, haK]
      rw [map_mul, map_natCast, show embC αK = α from rfl, mul_pow]; ring
    dsimp only [denPow]; rw [map_mul, map_natCast, map_prod, hprod_eq, ← mul_assoc, ← pow_succ', sum_range_two_pow]
  have hιV : embO numPow = (comDen : ℂ) ^ (2 ^ k) * prodFac * thueMorseSignSeries (α ^ (2 ^ k)) := by
    change embC (toField numPow) = _; dsimp only [numPow]; simp only [map_mul, map_pow, map_natCast, hbK]
    rw [show embC βK = thueMorseSignSeries α from rfl, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel h2k_ge1, thueMorseSignSeries_iter hα_lt1 k, mul_assoc]
  have hιη : embO lint = (comDen : ℂ) ^ (2 * L * 2 ^ k) * prodFac ^ L * evalFun (α ^ (2 ^ k)) := by
    dsimp only [lint, evalFun]; rw [map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : embO ((comDen : 𝓞 nf) ^ ((L - i.1) * 2 ^ k) * intAlpha ^ (i.1 * 2 ^ k)) = (comDen : ℂ) ^ (L * 2 ^ k) * (α ^ (2 ^ k)) ^ i.1 := by
      change embC (toField _) = _; simp only [map_mul, map_pow, map_natCast, haK]
      rw [show embC αK = α from rfl, mul_pow, ← mul_assoc, ← pow_add, ← add_mul, Nat.sub_add_cancel (Nat.lt_succ_iff.mp i.2), ← pow_mul, mul_comm (2 ^ k) i.1]
    have h2 : embO (numPow ^ j.1 * denPow ^ (L - j.1)) = (comDen : ℂ) ^ (L * 2 ^ k) * prodFac ^ L * (thueMorseSignSeries (α ^ (2 ^ k))) ^ j.1 := by
      change embC (toField _) = _
      simp only [map_mul, map_pow, show embC (toField numPow) = embO numPow from rfl, show embC (toField denPow) = embO denPow from rfl, hιV, hιU, mul_pow, ← pow_mul]
      have hjL : j.1 + (L - j.1) = L := Nat.add_sub_of_le (Nat.lt_succ_iff.mp j.2)
      calc ((comDen : ℂ) ^ (2 ^ k * j.1) * prodFac ^ j.1 * thueMorseSignSeries (α ^ (2 ^ k)) ^ j.1) *
            ((comDen : ℂ) ^ (2 ^ k * (L - j.1)) * prodFac ^ (L - j.1))
          = (comDen : ℂ) ^ (2 ^ k * j.1 + 2 ^ k * (L - j.1)) * prodFac ^ (j.1 + (L - j.1)) * thueMorseSignSeries (α ^ (2 ^ k)) ^ j.1 := by rw [pow_add, pow_add]; ring
        _ = (comDen : ℂ) ^ (L * 2 ^ k) * prodFac ^ L * thueMorseSignSeries (α ^ (2 ^ k)) ^ j.1 := by rw [← mul_add, hjL, mul_comm (2 ^ k) L]
    have hD2 : (comDen : ℂ) ^ (2 * L * 2 ^ k) = (comDen : ℂ) ^ (L * 2 ^ k) * (comDen : ℂ) ^ (L * 2 ^ k) := by rw [← pow_add]; congr 1; ring
    rw [map_mul, map_mul, map_intCast, h1, h2, hD2]; ring
  have hη_ne : (lint : nf) ≠ 0 := fun h0 => by
    have hι0 : embO lint = 0 := by change embC (lint : nf) = 0; rw [h0, map_zero]
    have hD_pos : 1 ≤ comDen := Nat.mul_pos hqα hqβ
    rw [hιη, mul_eq_zero, mul_eq_zero, pow_eq_zero_iff (by positivity), pow_eq_zero_iff (by positivity)] at hι0
    rcases hι0 with (hD | hB) | hE
    · exact (Nat.cast_ne_zero.mpr (by omega) : (comDen : ℂ) ≠ 0) hD
    · exact hBk_ne hB
    · exact heval_ne hE
  have hk_pow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (2 ^ k) := pow_le_pow_right₀ (by norm_num) (Nat.lt_pow_self (by decide : 1 < 2)).le
  have hU_house : NumberField.house (denPow : nf) ≤ (2 * H) ^ (2 ^ k) := by
    have hfac : ∀ r ∈ Finset.range k, NumberField.house (toField ((comDen : 𝓞 nf) ^ (2 ^ r) - intAlpha ^ (2 ^ r))) ≤ 2 * H ^ (2 ^ r) := fun r _ => by
      rw [map_sub, map_pow, map_pow, map_natCast]
      have h1 : NumberField.house ((comDen : nf) ^ (2 ^ r)) ≤ H ^ (2 ^ r) := by
        simpa using house_nat_pow_mul_pow_le' (m := 2 ^ r) (n := 0) (x := (1 : nf)) hDH (by simpa using (NumberField.house_intCast (K := nf) 1).le)
      have h2 : NumberField.house ((intAlpha : nf) ^ (2 ^ r)) ≤ H ^ (2 ^ r) := by rw [NumberField.house_pow]; exact pow_le_pow_left₀ (NumberField.house_nonneg _) haH _
      exact (house_sub_le' _ _).trans (by linarith)
    have hprod_bd : NumberField.house (toField (∏ r ∈ Finset.range k, ((comDen : 𝓞 nf) ^ (2 ^ r) - intAlpha ^ (2 ^ r)))) ≤ (2 : ℝ) ^ k * H ^ (2 ^ k - 1) := by
      rw [map_prod]; refine (house_prod_le _ _).trans ?_
      calc ∏ r ∈ Finset.range k, NumberField.house (toField ((comDen : 𝓞 nf) ^ (2 ^ r) - intAlpha ^ (2 ^ r)))
          ≤ ∏ r ∈ Finset.range k, (2 * H ^ (2 ^ r)) := by
            gcongr with r hr
            · intro _ _; exact NumberField.house_nonneg _
            · exact hfac r hr
        _ = (2 : ℝ) ^ k * H ^ (∑ r ∈ Finset.range k, 2 ^ r) := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Finset.prod_pow_eq_pow_sum]
        _ = (2 : ℝ) ^ k * H ^ (2 ^ k - 1) := by congr 2; have := sum_range_two_pow k; omega
    have hD_bd : NumberField.house (toField (comDen : 𝓞 nf)) ≤ H := by
      rw [map_natCast, show NumberField.house (comDen : nf) = (comDen : ℝ) from by simpa using NumberField.house_intCast (K := nf) (comDen : ℤ)]; exact hDH
    change NumberField.house (toField denPow) ≤ (2 * H) ^ (2 ^ k); dsimp only [denPow]; rw [map_mul]
    calc NumberField.house (toField (comDen : 𝓞 nf) * toField _)
        ≤ NumberField.house (toField (comDen : 𝓞 nf)) * NumberField.house (toField _) := NumberField.house_mul_le _ _
      _ ≤ H * ((2 : ℝ) ^ k * H ^ (2 ^ k - 1)) := mul_le_mul hD_bd hprod_bd (NumberField.house_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ k * (H ^ (2 ^ k - 1) * H) := by ring
      _ = (2 : ℝ) ^ k * H ^ (2 ^ k) := by rw [← pow_succ, Nat.sub_add_cancel h2k_ge1]
      _ ≤ (2 : ℝ) ^ (2 ^ k) * H ^ (2 ^ k) := mul_le_mul_of_nonneg_right hk_pow (by positivity)
      _ = (2 * H) ^ (2 ^ k) := by rw [← mul_pow]
  have hV_house : NumberField.house (numPow : nf) ≤ (2 * H) ^ (2 ^ k) := by
    change NumberField.house (toField numPow) ≤ _; dsimp only [numPow]; rw [map_mul, map_pow, map_natCast]
    calc NumberField.house ((comDen : nf) ^ (2 ^ k - 1) * (intBeta : nf))
        ≤ H ^ (2 ^ k - 1) * H ^ 1 := by simpa using house_nat_pow_mul_pow_le' (m := 2 ^ k - 1) (n := 1) (x := (intBeta : nf)) hDH hbH
      _ = H ^ (2 ^ k) := by rw [pow_one, ← pow_succ, Nat.sub_add_cancel h2k_ge1]
      _ ≤ (2 * H) ^ (2 ^ k) := pow_le_pow_left₀ (by positivity) (by linarith) _
  have hη_house : NumberField.house (lint : nf) ≤ coeffSum * B ^ (L * 2 ^ k) := house_biv_mahler_le hH1 hDH haH hU_house hV_house c
  have hBk_bd : ‖prodFac‖ ≤ (2 : ℝ) ^ (2 ^ k) := by
    have hfac : ∀ r ∈ Finset.range k, ‖1 - α ^ (2 ^ r)‖ ≤ (2 : ℝ) := fun r _ => by
      have hr : ‖α ^ (2 ^ r)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg α) hα_lt1.le
      exact (norm_sub_le 1 _).trans (by rw [norm_one]; linarith)
    calc ‖prodFac‖ = ∏ r ∈ Finset.range k, ‖1 - α ^ (2 ^ r)‖ := norm_prod _ _
      _ ≤ ∏ _r ∈ Finset.range k, (2 : ℝ) := by gcongr with r hr; exact hfac r hr
      _ = (2 : ℝ) ^ k := by rw [Finset.prod_const, Finset.card_range]
      _ ≤ (2 : ℝ) ^ (2 ^ k) := hk_pow
  have hnorm_ιη : ‖embC (lint : nf)‖ ≤ 2 * ‖leadE‖ * (2 * H ^ 2) ^ (L * 2 ^ k) * ‖α‖ ^ (V * 2 ^ k) := by
    change ‖embO lint‖ ≤ _; rw [hιη, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
    have hpow2 : (2 : ℝ) ^ (2 ^ k * L) * H ^ (2 * L * 2 ^ k) = (2 * H ^ 2) ^ (L * 2 ^ k) := by
      rw [mul_pow, ← pow_mul H 2 (L * 2 ^ k), mul_comm L (2 ^ k)]; congr 1; ring
    calc (comDen : ℝ) ^ (2 * L * 2 ^ k) * ‖prodFac‖ ^ L * ‖evalFun (α ^ (2 ^ k))‖
        ≤ H ^ (2 * L * 2 ^ k) * ((2 : ℝ) ^ (2 ^ k)) ^ L * (2 * ‖leadE‖ * ‖α‖ ^ (V * 2 ^ k)) :=
          mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) hDH _) (pow_le_pow_left₀ (norm_nonneg _) hBk_bd _)
            (by positivity) (by positivity)) heval_ub (norm_nonneg _) (by positivity)
      _ = 2 * ‖leadE‖ * ((2 : ℝ) ^ (2 ^ k * L) * H ^ (2 * L * 2 ^ k)) * ‖α‖ ^ (V * 2 ^ k) := by rw [← pow_mul]; ring
      _ = 2 * ‖leadE‖ * (2 * H ^ 2) ^ (L * 2 ^ k) * ‖α‖ ^ (V * 2 ^ k) := by rw [hpow2]
  have hnorm_ge1 : (1 : ℝ) ≤ ‖Algebra.norm ℚ (lint : nf)‖ := PiTower.SchneiderEngine.one_le_norm_algebraNorm_of_ne_zero lint hη_ne
  have hliouv : ‖Algebra.norm ℚ (lint : nf)‖ ≤ ‖embC (lint : nf)‖ * NumberField.house (lint : nf) ^ (degK - 1) :=
    NumberField.norm_norm_le_norm_mul_house_pow (lint : nf) embC
  have hhouse_pow : NumberField.house (lint : nf) ^ (degK - 1) ≤ coeffSum ^ (degK - 1) * B ^ ((degK - 1) * (L * 2 ^ k)) :=
    (pow_le_pow_left₀ (NumberField.house_nonneg _) hη_house _).trans_eq (by rw [mul_pow, ← pow_mul, mul_comm (L * 2 ^ k) (degK - 1)])
  have hprod_lt : ‖embC (lint : nf)‖ * NumberField.house (lint : nf) ^ (degK - 1) < 1 := by
    have hA_eq : (2 * H ^ 2) ^ (L * 2 ^ k) = ((2 * H ^ 2) ^ L) ^ (2 ^ k) := by rw [← pow_mul]
    have hB_eq : B ^ ((degK - 1) * (L * 2 ^ k)) = ((B ^ (degK - 1)) ^ L) ^ (2 ^ k) := by rw [← pow_mul B, ← pow_mul B]; congr 1; ring
    have hα_eq : ‖α‖ ^ (V * 2 ^ k) = (‖α‖ ^ V) ^ (2 ^ k) := by rw [← pow_mul]
    calc ‖embC (lint : nf)‖ * NumberField.house (lint : nf) ^ (degK - 1)
        ≤ (2 * ‖leadE‖ * (2 * H ^ 2) ^ (L * 2 ^ k) * ‖α‖ ^ (V * 2 ^ k)) * (coeffSum ^ (degK - 1) * B ^ ((degK - 1) * (L * 2 ^ k))) :=
          mul_le_mul hnorm_ιη hhouse_pow (pow_nonneg (NumberField.house_nonneg _) _) (by positivity)
      _ = Kconst * (C₁ ^ L * ‖α‖ ^ V) ^ (2 ^ k) := by dsimp only [Kconst, C₁]; rw [hA_eq, hB_eq, hα_eq, mul_pow, mul_pow, mul_pow]; ring
      _ ≤ Kconst * ((1 : ℝ) / 2) ^ (2 ^ k) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hstep _) hKc_nn
      _ ≤ Kconst * ((1 : ℝ) / 2) ^ k := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.lt_pow_self (by decide : 1 < 2)).le) hKc_nn
      _ < 1 := hk_sm
  linarith

/- Section 5: Bridge to {0, 1} Thue-Morse Series, Constants, and O3 Controls -/

private theorem thueMorse_zero_one_bridge {α : ℂ} (hα : ‖α‖ < 1) :
    thueMorseSignSeries α = (1 - α)⁻¹ -
      2 * (∑' n : ℕ, (((Nat.digits 2 n).sum % 2 : ℕ) : ℂ) * α ^ n) := by
  have hgeom : Summable (fun n : ℕ => α ^ n) := summable_geometric_of_norm_lt_one hα
  have hbit_sum : Summable (fun n : ℕ => ((thueMorseBit n : ℕ) : ℂ) * α ^ n) := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg α) hα) fun n => ?_
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    have hcast : ((thueMorseBit n : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
    simpa using mul_le_mul_of_nonneg_right hcast (pow_nonneg (norm_nonneg α) n)
  have hsign_sum : Summable (fun n : ℕ => (thueMorseSign n : ℂ) * α ^ n) := (summable_norm_thueMorseSignSeries hα).of_norm
  have hlin : (∑' n : ℕ, (2 : ℂ) * (((thueMorseBit n : ℕ) : ℂ) * α ^ n)) = (∑' n : ℕ, α ^ n) - thueMorseSignSeries α := by
    have hpt : (fun n : ℕ => (2 : ℂ) * (((thueMorseBit n : ℕ) : ℂ) * α ^ n)) =
        fun n : ℕ => α ^ n - (thueMorseSign n : ℂ) * α ^ n := funext fun n => by
      have h2 := two_mul_thueMorseBit_eq n
      calc (2 : ℂ) * (((thueMorseBit n : ℕ) : ℂ) * α ^ n) = (2 * ((thueMorseBit n : ℕ) : ℂ)) * α ^ n := by ring
        _ = (1 - (thueMorseSign n : ℂ)) * α ^ n := by rw [h2]
        _ = α ^ n - (thueMorseSign n : ℂ) * α ^ n := by ring
    rw [hpt, hgeom.tsum_sub hsign_sum]; rfl
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hα] at hlin
  change thueMorseSignSeries α = _
  have hlin' : (2 : ℂ) * (∑' n : ℕ, (((Nat.digits 2 n).sum % 2 : ℕ) : ℂ) * α ^ n) = (1 - α)⁻¹ - thueMorseSignSeries α := hlin
  linear_combination hlin'

/-- Transcendence of the {0, 1} Thue-Morse series at any nonzero algebraic point
in the open unit disk. -/
theorem transcendental_thue_morse_mahler :
    ∀ α : ℂ, IsAlgebraic ℚ α → 0 < ‖α‖ → ‖α‖ < 1 →
      Transcendental ℚ (∑' n : ℕ, (((Nat.digits 2 n).sum % 2 : ℕ) : ℂ) * α ^ n) := by
  intro α hα hα_pos hα_lt1 hS
  have h1m : IsAlgebraic ℚ (1 - α) := isAlgebraic_one.sub hα
  have h2 : IsAlgebraic ℚ (2 : ℂ) := by simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) 2
  have hsign : IsAlgebraic ℚ (thueMorseSignSeries α) := by rw [thueMorse_zero_one_bridge hα_lt1]; exact h1m.inv.sub (h2.mul hS)
  exact transcendental_thue_morse_sign_mahler α hα hα_pos hα_lt1 hsign

/-- Transcendence of the classical Prouhet-Thue-Morse constant. -/
theorem transcendental_prouhet_thue_morse_const :
    Transcendental ℚ (∑' n : ℕ, (((Nat.digits 2 n).sum % 2 : ℕ) : ℝ) / 2 ^ (n + 1)) := by
  intro hc
  let S : ℝ := ∑' n : ℕ, (((Nat.digits 2 n).sum % 2 : ℕ) : ℝ) * ((1 : ℝ) / 2) ^ n
  have hpt : (fun n : ℕ => (((Nat.digits 2 n).sum % 2 : ℕ) : ℝ) / 2 ^ (n + 1)) =
      fun n : ℕ => ((1 : ℝ) / 2) * ((((Nat.digits 2 n).sum % 2 : ℕ) : ℝ) * ((1 : ℝ) / 2) ^ n) :=
    funext fun n => by rw [pow_succ, one_div, inv_pow]; ring
  have hS_eq : (∑' n : ℕ, (((Nat.digits 2 n).sum % 2 : ℕ) : ℝ) / 2 ^ (n + 1)) = (1 / 2 : ℝ) * S := by rw [hpt, tsum_mul_left]
  have h2 : IsAlgebraic ℚ (2 : ℝ) := by simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℝ) 2
  have hS_alg : IsAlgebraic ℚ S := by rw [show S = 2 * ((1 / 2 : ℝ) * S) by ring, ← hS_eq]; exact h2.mul hc
  have hS_tr : Transcendental ℚ S := by
    rw [← transcendental_algebraMap_iff Complex.ofReal_injective]
    have hcast : (S : ℂ) = ∑' n : ℕ, (((Nat.digits 2 n).sum % 2 : ℕ) : ℂ) * ((1 / 2 : ℝ) : ℂ) ^ n := by
      dsimp only [S]; rw [Complex.ofReal_tsum]; exact tsum_congr fun n => by simp
    change Transcendental ℚ (S : ℂ); rw [hcast]
    have hhalf_alg : IsAlgebraic ℚ ((1 / 2 : ℝ) : ℂ) := by
      rw [show ((1 / 2 : ℝ) : ℂ) = algebraMap ℚ ℂ (1 / 2) by norm_num]; exact isAlgebraic_algebraMap _
    exact transcendental_thue_morse_mahler _ hhalf_alg (by norm_num) (by norm_num)
  exact hS_tr hS_alg

/-- O3 control 1: at alpha = 0, the Thue-Morse series vanishes and is algebraic. -/
theorem o3_thue_morse_fails_at_zero :
    (∑' n : ℕ, (((Nat.digits 2 n).sum % 2 : ℕ) : ℂ) * (0 : ℂ) ^ n) = 0 ∧
      ¬ Transcendental ℚ (∑' n : ℕ, (((Nat.digits 2 n).sum % 2 : ℕ) : ℂ) * (0 : ℂ) ^ n) := by
  have h0 : (∑' n : ℕ, (((Nat.digits 2 n).sum % 2 : ℕ) : ℂ) * (0 : ℂ) ^ n) = 0 := by
    rw [show (fun n : ℕ => (((Nat.digits 2 n).sum % 2 : ℕ) : ℂ) * (0 : ℂ) ^ n) = fun _ => 0 from
      funext fun n => by rcases n with _ | n <;> simp [Nat.digits_zero], tsum_zero]
  exact ⟨h0, by rw [h0]; exact fun h => h isAlgebraic_zero⟩

/-- O3 control 2: replacing the Thue-Morse bit with constant 1 at alpha = 1 / 2 gives 2. -/
theorem o3_constant_seq_series_rational :
    (∑' n : ℕ, ((1 : ℝ) / 2) ^ n) = 2 ∧ ¬ Transcendental ℚ (∑' n : ℕ, ((1 : ℝ) / 2) ^ n) := by
  have h2 : (∑' n : ℕ, ((1 : ℝ) / 2) ^ n) = 2 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have halg : IsAlgebraic ℚ (2 : ℝ) := by simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ)
  exact ⟨h2, by rw [h2]; exact fun h => h halg⟩

end PiTower.Staging.W15B3ThueMorseMahler
