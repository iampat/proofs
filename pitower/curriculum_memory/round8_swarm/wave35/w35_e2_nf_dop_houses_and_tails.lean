import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.NumberTheory.NumberField.House
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PiTower.Verified.Round8ShidlovskiiLemma

/-
# Wave 35 Leaf E2: Number-Field Differential Operator Houses, Tails, and Integral Systems

This staging module provides the number-field analogues of
`PiTower.Round8DopHeightsAndTails` for Strike 7 (number-field Siegel-Shidlovskii):
* `exists_integral_multiple_system`: clears denominators of `(T, A)` over `K` using a single
  positive natural number `d` to produce polynomials over `𝓞 K`.
* `iterate_Dop_house`: degree and `NumberField.house` bounds for `k` iterates of `Dop`
  over `𝓞 K`.
* `coeff_iterate_T_derivative_le_complex`: factorial-normalized coefficient bounds for `k`
  applications of `T * d/dX` on `ℂ⟦X⟧`.
-/

namespace PiTower.Staging.W35E2NfDopHousesAndTails

open scoped Polynomial PowerSeries NumberField

noncomputable section

/- ### Private Helpers for Denominator Clearing -/

private theorem exists_pos_nat_mul_poly_integral {K : Type*} [Field K] [NumberField K]
    (p : K[X]) :
    ∃ (d : ℕ) (p' : (𝓞 K)[X]), 0 < d ∧
      p'.map (algebraMap (𝓞 K) K) = Polynomial.C (d : K) * p := by
  let M : Submonoid (𝓞 K) := Algebra.algebraMapSubmonoid (𝓞 K) (nonZeroDivisors ℤ)
  obtain ⟨b, hb, hp⟩ := IsLocalization.integerNormalization_spec M p
  rcases hb with ⟨z, hz, rfl⟩
  have hz0 : z ≠ 0 := nonZeroDivisors.ne_zero hz
  have hp' :
      (IsLocalization.integerNormalization M p).map (algebraMap (𝓞 K) K) =
        Polynomial.C (z : K) * p := by
    rw [hp]
    ext n
    simp [Algebra.smul_def]
  let d : ℕ := z.natAbs
  have hd : 0 < d := Int.natAbs_pos.mpr hz0
  rcases le_or_gt 0 z with hz_nonneg | hz_neg
  · have hdK : (d : K) = (z : K) := by
      have hdz : (d : ℤ) = z := Int.natAbs_of_nonneg hz_nonneg
      rw [← Int.cast_natCast, hdz]
    exact ⟨d, IsLocalization.integerNormalization M p, hd, by simpa [hdK] using hp'⟩
  · have hdK : (d : K) = -(z : K) := by
      have hdz : (d : ℤ) = -z := Int.ofNat_natAbs_of_nonpos hz_neg.le
      rw [← Int.cast_natCast, hdz, Int.cast_neg]
    refine ⟨d, -IsLocalization.integerNormalization M p, hd, ?_⟩
    rw [Polynomial.map_neg, hp', hdK, map_neg, neg_mul]

/- ### Public Theorem 1: Clearing Denominators (`exists_integral_multiple_system`) -/

/-- Clearing denominators of a polynomial differential system `(T, A)` over a number field `K`
by a single positive natural number `d` to obtain polynomials over `𝓞 K`. -/
theorem exists_integral_multiple_system {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (T : K[X]) (A : Matrix (Fin m) (Fin m) K[X]) :
    ∃ (d : ℕ) (T' : (𝓞 K)[X]) (A' : Matrix (Fin m) (Fin m) (𝓞 K)[X]), 0 < d ∧
      T'.map (algebraMap (𝓞 K) K) = Polynomial.C (d : K) * T ∧
      ∀ i j, (A' i j).map (algebraMap (𝓞 K) K) = Polynomial.C (d : K) * A i j := by
  obtain ⟨dT, T₀, hdT, hT₀⟩ := exists_pos_nat_mul_poly_integral T
  choose dA A₀ hdA hA₀ using fun i j => exists_pos_nat_mul_poly_integral (A i j)
  let dProd : ℕ := ∏ p : Fin m × Fin m, dA p.1 p.2
  have hdProd : 0 < dProd := Finset.prod_pos fun p _ => hdA p.1 p.2
  let d : ℕ := dT * dProd
  let T' : (𝓞 K)[X] := Polynomial.C (dProd : 𝓞 K) * T₀
  let qA : Fin m → Fin m → ℕ := fun i j => dT * ∏ p ∈ Finset.univ.erase (i, j), dA p.1 p.2
  let A' : Matrix (Fin m) (Fin m) (𝓞 K)[X] :=
    Matrix.of fun i j => Polynomial.C (qA i j : 𝓞 K) * A₀ i j
  refine ⟨d, T', A', Nat.mul_pos hdT hdProd, ?_, ?_⟩
  · rw [Polynomial.map_mul, Polynomial.map_C, map_natCast, hT₀, ← mul_assoc, ← Polynomial.C_mul]
    congr 2
    dsimp [d]
    push_cast
    ring
  · intro i j
    have hmul : qA i j * dA i j = d := by
      dsimp [qA, d, dProd]
      rw [mul_assoc, Finset.prod_erase_mul Finset.univ (fun p : Fin m × Fin m => dA p.1 p.2)
        (Finset.mem_univ (i, j))]
    dsimp only [A']
    rw [Matrix.of_apply, Polynomial.map_mul, Polynomial.map_C, map_natCast, hA₀ i j,
      ← mul_assoc, ← Polynomial.C_mul]
    congr 2
    exact_mod_cast hmul

/- ### Private Helpers for Antidiagonal Counts, Polynomial Houses, and `Dop` Iterates -/

private theorem card_filter_antidiagonal_fst_le (l q : ℕ) :
    ((Finset.antidiagonal l).filter (fun p => p.1 ≤ q)).card ≤ q + 1 := by
  calc
    ((Finset.antidiagonal l).filter (fun p => p.1 ≤ q)).card
        ≤ (Finset.range (q + 1)).card := by
          refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
          · intro p hp
            simp only [Finset.mem_coe, Finset.mem_filter] at hp
            rw [Finset.mem_coe, Finset.mem_range]
            omega
          · intro p₁ hp₁ p₂ hp₂ hfst
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_antidiagonal] at hp₁ hp₂
            ext
            · exact hfst
            · omega
    _ = q + 1 := Finset.card_range (q + 1)

private def DopRing {R : Type*} [CommRing R] {m : ℕ} (T : R[X])
    (A : Matrix (Fin m) (Fin m) R[X]) (P : Fin m → R[X]) : Fin m → R[X] :=
  fun j => T * Polynomial.derivative (P j) + ∑ i, P i * A i j

private theorem map_DopRing {R K : Type*} [CommRing R] [Field K] (f : R →+* K) {m : ℕ}
    (T : R[X]) (A : Matrix (Fin m) (Fin m) R[X]) (P : Fin m → R[X]) :
    (fun j => (DopRing T A P j).map f) =
      PiTower.Round8ShidlovskiiLemma.Dop (T.map f) (A.map (Polynomial.map f))
        (fun j => (P j).map f) := by
  ext1 j
  simp only [DopRing, PiTower.Round8ShidlovskiiLemma.Dop, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_sum, Polynomial.derivative_map, Matrix.map_apply]

private theorem map_iterate_DopRing {R K : Type*} [CommRing R] [Field K] (f : R →+* K) {m : ℕ}
    (T : R[X]) (A : Matrix (Fin m) (Fin m) R[X]) (P : Fin m → R[X]) (k : ℕ) :
    (fun j => ((DopRing T A)^[k] P j).map f) =
      (PiTower.Round8ShidlovskiiLemma.Dop (T.map f) (A.map (Polynomial.map f)))^[k]
        (fun j => (P j).map f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', map_DopRing, ih]

private theorem natDegree_sum_le_of_forall_le {R ι : Type*} [Semiring R]
    (s : Finset ι) (g : ι → R[X]) (d : ℕ) (hd : ∀ i ∈ s, (g i).natDegree ≤ d) :
    (∑ i ∈ s, g i).natDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact hd a (Finset.mem_insert_self a s)
    · exact ih fun i hi => hd i (Finset.mem_insert_of_mem hi)

private theorem natDegree_DopRing_le {R : Type*} [CommRing R] {m : ℕ}
    (T : R[X]) (A : Matrix (Fin m) (Fin m) R[X]) (q : ℕ) (hTq : T.natDegree ≤ q)
    (hAq : ∀ i j, (A i j).natDegree ≤ q) (P : Fin m → R[X]) (d : ℕ)
    (hd : ∀ j, (P j).natDegree ≤ d) :
    ∀ j, (DopRing T A P j).natDegree ≤ d + q := by
  intro j
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine Polynomial.natDegree_mul_le.trans ?_
    have hder : (Polynomial.derivative (P j)).natDegree ≤ d :=
      (Polynomial.natDegree_derivative_le (P j)).trans ((Nat.sub_le _ 1).trans (hd j))
    exact Nat.add_le_add hTq hder |>.trans (Nat.add_comm q d).le
  · refine natDegree_sum_le_of_forall_le Finset.univ (fun i => P i * A i j) (d + q) ?_
    intro i _
    exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hd i) (hAq i j))

private theorem natDegree_iterate_DopRing_le {R : Type*} [CommRing R] {m : ℕ}
    (T : R[X]) (A : Matrix (Fin m) (Fin m) R[X]) (q : ℕ) (hTq : T.natDegree ≤ q)
    (hAq : ∀ i j, (A i j).natDegree ≤ q) (P : Fin m → R[X]) (n : ℕ)
    (hdeg : ∀ j, (P j).natDegree ≤ n) (k : ℕ) :
    ∀ j, ((DopRing T A)^[k] P j).natDegree ≤ n + k * q := by
  induction k with
  | zero => simpa using hdeg
  | succ k ih =>
    intro j
    rw [Function.iterate_succ_apply']
    have hstep := natDegree_DopRing_le T A q hTq hAq ((DopRing T A)^[k] P) (n + k * q) ih j
    have hmul : n + k * q + q = n + (k + 1) * q := by ring
    exact hstep.trans hmul.le

private theorem house_zero {K : Type*} [Field K] [NumberField K] :
    NumberField.house (0 : K) = 0 := by
  simpa using NumberField.house_intCast (K := K) 0

private theorem house_coeff_mul_le_of_natDegree_le {K : Type*} [Field K] [NumberField K]
    (f g : (𝓞 K)[X]) (q : ℕ) (B₁ B₂ : ℝ) (hfq : f.natDegree ≤ q) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hf : ∀ a, NumberField.house (algebraMap (𝓞 K) K (f.coeff a)) ≤ B₁)
    (hg : ∀ b, NumberField.house (algebraMap (𝓞 K) K (g.coeff b)) ≤ B₂) (l : ℕ) :
    NumberField.house (algebraMap (𝓞 K) K ((f * g).coeff l)) ≤ ((q + 1 : ℕ) : ℝ) * B₁ * B₂ := by
  rw [Polynomial.coeff_mul]
  let s := (Finset.antidiagonal l).filter (fun p => p.1 ≤ q)
  have hsub :
      ∑ p ∈ Finset.antidiagonal l, f.coeff p.1 * g.coeff p.2 =
        ∑ p ∈ s, f.coeff p.1 * g.coeff p.2 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro p hp hps
    have hlt : f.natDegree < p.1 := by
      by_contra hle
      have hp1 : p.1 ≤ q := le_trans (not_lt.mp hle) hfq
      exact hps (Finset.mem_filter.mpr ⟨hp, hp1⟩)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_mul]
  rw [hsub, map_sum]
  refine (NumberField.house_sum_le_sum_house _ _).trans ?_
  calc
    ∑ p ∈ s, NumberField.house (algebraMap (𝓞 K) K (f.coeff p.1 * g.coeff p.2))
        ≤ ∑ _ ∈ s, (B₁ * B₂) := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [map_mul]
          exact (NumberField.house_mul_le _ _).trans
            (mul_le_mul (hf p.1) (hg p.2) (NumberField.house_nonneg _) hB₁)
    _ = (s.card : ℝ) * (B₁ * B₂) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((q + 1 : ℕ) : ℝ) * (B₁ * B₂) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hB₁ hB₂)
          exact Nat.cast_le.mpr (card_filter_antidiagonal_fst_le l q)
    _ = ((q + 1 : ℕ) : ℝ) * B₁ * B₂ := by ring

private theorem house_coeff_derivative_le {K : Type*} [Field K] [NumberField K]
    (p : (𝓞 K)[X]) (d : ℕ) (H' : ℝ) (hdeg : p.natDegree ≤ d) (hH0 : 0 ≤ H')
    (hH : ∀ l, NumberField.house (algebraMap (𝓞 K) K (p.coeff l)) ≤ H') (b : ℕ) :
    NumberField.house (algebraMap (𝓞 K) K ((Polynomial.derivative p).coeff b)) ≤ (d : ℝ) * H' := by
  rw [Polynomial.coeff_derivative]
  by_cases hb : b + 1 ≤ d
  · have hsucc : ((b : 𝓞 K) + 1) = ((b + 1 : ℕ) : 𝓞 K) := by push_cast; rfl
    have hcast :
        algebraMap (𝓞 K) K (p.coeff (b + 1) * ((b : 𝓞 K) + 1)) =
          ((b + 1 : ℕ) : K) * algebraMap (𝓞 K) K (p.coeff (b + 1)) := by
      rw [hsucc, map_mul, map_natCast, mul_comm]
    rw [hcast, NumberField.house_nat_mul]
    have hle : ((b + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hb
    exact mul_le_mul hle (hH (b + 1)) (NumberField.house_nonneg _) (Nat.cast_nonneg d)
  · have hlt : p.natDegree < b + 1 := lt_of_le_of_lt hdeg (not_le.mp hb)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_mul, map_zero, house_zero]
    positivity

private theorem house_coeff_DopRing_le {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (T : (𝓞 K)[X]) (A : Matrix (Fin m) (Fin m) (𝓞 K)[X]) (q L : ℕ) (hTq : T.natDegree ≤ q)
    (hTL : ∀ l, NumberField.house (algebraMap (𝓞 K) K (T.coeff l)) ≤ (L : ℝ))
    (hAq : ∀ i j, (A i j).natDegree ≤ q)
    (hAL : ∀ i j l, NumberField.house (algebraMap (𝓞 K) K ((A i j).coeff l)) ≤ (L : ℝ))
    (P : Fin m → (𝓞 K)[X]) (d : ℕ) (H' : ℝ) (hdeg : ∀ j, (P j).natDegree ≤ d)
    (hH0 : 0 ≤ H')
    (hH : ∀ j l, NumberField.house (algebraMap (𝓞 K) K ((P j).coeff l)) ≤ H')
    (j : Fin m) (l : ℕ) :
    NumberField.house (algebraMap (𝓞 K) K ((DopRing T A P j).coeff l)) ≤
      H' * (((q + 1) * L * (d + m) : ℕ) : ℝ) := by
  rw [DopRing, Polynomial.coeff_add, Polynomial.finsetSum_coeff, map_add]
  refine (NumberField.house_add_le _ _).trans ?_
  have h1 :
      NumberField.house (algebraMap (𝓞 K) K ((T * Polynomial.derivative (P j)).coeff l)) ≤
        ((q + 1 : ℕ) : ℝ) * (L : ℝ) * ((d : ℝ) * H') :=
    house_coeff_mul_le_of_natDegree_le T (Polynomial.derivative (P j)) q (L : ℝ)
      ((d : ℝ) * H') hTq (Nat.cast_nonneg L) (mul_nonneg (Nat.cast_nonneg d) hH0) hTL
      (house_coeff_derivative_le (P j) d H' (hdeg j) hH0 (hH j)) l
  have h2 :
      NumberField.house (algebraMap (𝓞 K) K (∑ i, (P i * A i j).coeff l)) ≤
        (m : ℝ) * (((q + 1 : ℕ) : ℝ) * (L : ℝ) * H') := by
    rw [map_sum]
    refine (NumberField.house_sum_le_sum_house _ _).trans ?_
    calc
      ∑ i : Fin m, NumberField.house (algebraMap (𝓞 K) K ((P i * A i j).coeff l))
          ≤ ∑ _i : Fin m, (((q + 1 : ℕ) : ℝ) * (L : ℝ) * H') := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [mul_comm]
            exact house_coeff_mul_le_of_natDegree_le (A i j) (P i) q (L : ℝ) H' (hAq i j)
              (Nat.cast_nonneg L) hH0 (hAL i j) (hH i) l
      _ = (m : ℝ) * (((q + 1 : ℕ) : ℝ) * (L : ℝ) * H') := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  calc
    NumberField.house (algebraMap (𝓞 K) K ((T * Polynomial.derivative (P j)).coeff l)) +
        NumberField.house (algebraMap (𝓞 K) K (∑ i, (P i * A i j).coeff l))
        ≤ ((q + 1 : ℕ) : ℝ) * (L : ℝ) * ((d : ℝ) * H') +
            (m : ℝ) * (((q + 1 : ℕ) : ℝ) * (L : ℝ) * H') := add_le_add h1 h2
    _ = H' * (((q + 1) * L * (d + m) : ℕ) : ℝ) := by
          push_cast
          ring

private theorem house_coeff_iterate_DopRing_le {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (T : (𝓞 K)[X]) (A : Matrix (Fin m) (Fin m) (𝓞 K)[X]) (q L : ℕ) (hTq : T.natDegree ≤ q)
    (hTL : ∀ l, NumberField.house (algebraMap (𝓞 K) K (T.coeff l)) ≤ (L : ℝ))
    (hAq : ∀ i j, (A i j).natDegree ≤ q)
    (hAL : ∀ i j l, NumberField.house (algebraMap (𝓞 K) K ((A i j).coeff l)) ≤ (L : ℝ))
    (P : Fin m → (𝓞 K)[X]) (n : ℕ) (H : ℝ) (hH0 : 0 ≤ H) (hdeg : ∀ j, (P j).natDegree ≤ n)
    (hH : ∀ j l, NumberField.house (algebraMap (𝓞 K) K ((P j).coeff l)) ≤ H) (k : ℕ) :
    ∀ j l,
      NumberField.house (algebraMap (𝓞 K) K (((DopRing T A)^[k] P j).coeff l)) ≤
        H * (((q + 1) * L * (n + k * q + m) : ℕ) : ℝ) ^ k := by
  induction k with
  | zero =>
    intro j l
    simpa using hH j l
  | succ k ih =>
    intro j l
    rw [Function.iterate_succ_apply']
    have hdegk := natDegree_iterate_DopRing_le T A q hTq hAq P n hdeg k
    let basek : ℝ := (((q + 1) * L * (n + k * q + m) : ℕ) : ℝ)
    let basek1 : ℝ := (((q + 1) * L * (n + (k + 1) * q + m) : ℕ) : ℝ)
    have hHk0 : 0 ≤ H * basek ^ k := by positivity
    have hstep :=
      house_coeff_DopRing_le T A q L hTq hTL hAq hAL ((DopRing T A)^[k] P) (n + k * q)
        (H * basek ^ k) hdegk hHk0 ih j l
    have hpow : H * basek ^ k * basek = H * basek ^ (k + 1) := by
      rw [pow_succ, mul_assoc]
    have hmono : basek ≤ basek1 := by
      dsimp [basek, basek1]
      have hkq : k * q ≤ (k + 1) * q := Nat.mul_le_mul_right q (Nat.le_succ k)
      exact Nat.cast_le.mpr
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_left hkq n) m))
    have hpow_le : basek ^ (k + 1) ≤ basek1 ^ (k + 1) := by gcongr
    exact hstep.trans (hpow.le.trans (mul_le_mul_of_nonneg_left hpow_le hH0))

/- ### Public Theorem 2: Number-Field `Dop` Degree and House Bounds (`iterate_Dop_house`) -/

/-- Number-field version of `iterate_Dop_int_height`: degree and house bounds for `k` iterates
of the differential operator `Dop` over `𝓞 K` under a polynomial system `(T, A)` with degree
bound `q` and coefficient house bound `L`. -/
theorem iterate_Dop_house {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (T : (𝓞 K)[X]) (A : Matrix (Fin m) (Fin m) (𝓞 K)[X])
    (q L : ℕ) (hTq : T.natDegree ≤ q)
    (hTL : ∀ l, NumberField.house (algebraMap (𝓞 K) K (T.coeff l)) ≤ (L : ℝ))
    (hAq : ∀ i j, (A i j).natDegree ≤ q)
    (hAL : ∀ i j l, NumberField.house (algebraMap (𝓞 K) K ((A i j).coeff l)) ≤ (L : ℝ))
    (P : Fin m → (𝓞 K)[X]) (n : ℕ) (H : ℝ) (hdeg : ∀ j, (P j).natDegree ≤ n)
    (hH : ∀ j l, NumberField.house (algebraMap (𝓞 K) K ((P j).coeff l)) ≤ H) (k : ℕ) :
    ∃ Pk : Fin m → (𝓞 K)[X],
      (fun j => (Pk j).map (algebraMap (𝓞 K) K)) =
        (PiTower.Round8ShidlovskiiLemma.Dop (T.map (algebraMap (𝓞 K) K))
          (A.map (Polynomial.map (algebraMap (𝓞 K) K))))^[k]
            (fun j => (P j).map (algebraMap (𝓞 K) K)) ∧
      (∀ j, (Pk j).natDegree ≤ n + k * q) ∧
      ∀ j l, NumberField.house (algebraMap (𝓞 K) K ((Pk j).coeff l)) ≤
        H * (((q + 1) * L * (n + k * q + m) : ℕ) : ℝ) ^ k := by
  refine ⟨(DopRing T A)^[k] P, map_iterate_DopRing (algebraMap (𝓞 K) K) T A P k,
    natDegree_iterate_DopRing_le T A q hTq hAq P n hdeg k, ?_⟩
  intro j l
  have hH0 : 0 ≤ H := (NumberField.house_nonneg _).trans (hH j 0)
  exact house_coeff_iterate_DopRing_le T A q L hTq hTL hAq hAL P n H hH0 hdeg hH k j l

/- ### Private Helpers for Factorials and Complex Tail Bounds -/

private theorem factorial_le_pow_mul_factorial (a b : ℕ) :
    (a + b).factorial ≤ (a + b) ^ a * b.factorial := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hrew : a + 1 + b = (a + b) + 1 := by ring
    rw [hrew, Nat.factorial_succ]
    have hpow : (a + b) ^ a ≤ (a + b + 1) ^ a :=
      Nat.pow_le_pow_left (Nat.le_succ (a + b)) a
    calc
      (a + b + 1) * (a + b).factorial
          ≤ (a + b + 1) * ((a + b) ^ a * b.factorial) :=
            Nat.mul_le_mul_left _ ih
      _ ≤ (a + b + 1) * ((a + b + 1) ^ a * b.factorial) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow)
      _ = (a + b + 1) ^ (a + 1) * b.factorial := by
            rw [pow_succ', mul_assoc]

private theorem div_factorial_le_pow_div_factorial_real {a b ν q s : ℕ}
    (hab : a + b = ν) (ha : a ≤ q) (hs : 1 ≤ s) :
    ((b + 1 : ℕ) : ℝ) / ((b + 1).factorial : ℝ) ≤
      ((ν + s : ℕ) : ℝ) ^ q / (ν.factorial : ℝ) := by
  have hcancel :
      ((b + 1 : ℕ) : ℝ) / ((b + 1).factorial : ℝ) = 1 / (b.factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    simpa using mul_div_mul_left (1 : ℝ) (b.factorial : ℝ) (show ((b : ℝ) + 1) ≠ 0 by positivity)
  rw [hcancel]
  have hnat : ν.factorial ≤ b.factorial * (ν + s) ^ q := by
    have h1 : ν.factorial ≤ ν ^ a * b.factorial := by
      rw [← hab]
      exact factorial_le_pow_mul_factorial a b
    have h2 : ν ^ a ≤ (ν + s) ^ a :=
      Nat.pow_le_pow_left (Nat.le_add_right ν s) a
    have h3 : (ν + s) ^ a ≤ (ν + s) ^ q :=
      Nat.pow_le_pow_right (by omega) ha
    calc
      ν.factorial ≤ ν ^ a * b.factorial := h1
      _ ≤ (ν + s) ^ q * b.factorial := Nat.mul_le_mul_right _ (h2.trans h3)
      _ = b.factorial * (ν + s) ^ q := Nat.mul_comm _ _
  have hr : (ν.factorial : ℝ) ≤ (b.factorial : ℝ) * ((ν + s : ℕ) : ℝ) ^ q := by
    exact_mod_cast hnat
  have hbf_pos : (0 : ℝ) < (b.factorial : ℝ) := by positivity
  have hvf_pos : (0 : ℝ) < (ν.factorial : ℝ) := by positivity
  rw [div_le_div_iff₀ hbf_pos hvf_pos, one_mul, mul_comm]
  exact hr

/- ### Public Theorem 3: Complex Tails (`coeff_iterate_T_derivative_le_complex`) -/

/-- Complex version of `coeff_iterate_T_derivative_le`: factorial-normalized coefficient bounds
for `k` applications of `T * d/dX` to a complex formal power series `ψ`. -/
theorem coeff_iterate_T_derivative_le_complex (T : ℂ[X]) (q L : ℕ) (hTq : T.natDegree ≤ q)
    (hTL : ∀ l, ‖T.coeff l‖ ≤ (L : ℝ)) (ψ : ℂ⟦X⟧) (B : ℝ) (hB : 0 ≤ B) (C : ℕ) (hC : 1 ≤ C)
    (hψ : ∀ ν : ℕ, ‖PowerSeries.coeff ν ψ‖ ≤ B * (C : ℝ) ^ ν / (ν.factorial : ℝ)) (k ν : ℕ) :
    ‖PowerSeries.coeff ν ((fun χ : ℂ⟦X⟧ => (T : ℂ⟦X⟧) * PowerSeries.derivative χ)^[k] ψ)‖ ≤
      B * ((L * (q + 1) * C : ℕ) : ℝ) ^ k * ((ν + k : ℕ) : ℝ) ^ (q * k) * (C : ℝ) ^ ν /
        (ν.factorial : ℝ) := by
  induction k generalizing ν with
  | zero => simpa using hψ ν
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    let ξ : ℂ⟦X⟧ := (fun χ : ℂ⟦X⟧ => (T : ℂ⟦X⟧) * PowerSeries.derivative χ)^[k] ψ
    change ‖PowerSeries.coeff ν ((T : ℂ⟦X⟧) * PowerSeries.derivative ξ)‖ ≤ _
    rw [PowerSeries.coeff_mul]
    let s := (Finset.antidiagonal ν).filter (fun p => p.1 ≤ q)
    have hsub :
        ∑ p ∈ Finset.antidiagonal ν,
            PowerSeries.coeff p.1 (T : ℂ⟦X⟧) * PowerSeries.coeff p.2 (PowerSeries.derivative ξ) =
          ∑ p ∈ s,
            PowerSeries.coeff p.1 (T : ℂ⟦X⟧) * PowerSeries.coeff p.2 (PowerSeries.derivative ξ) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro p hp hps
      have hlt : T.natDegree < p.1 := by
        by_contra hle
        have hp1 : p.1 ≤ q := le_trans (not_lt.mp hle) hTq
        exact hps (Finset.mem_filter.mpr ⟨hp, hp1⟩)
      rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_mul]
    rw [hsub]
    let M : ℝ :=
      B * ((L * (q + 1) * C : ℕ) : ℝ) ^ k * (L : ℝ) * (C : ℝ) *
        ((ν + (k + 1) : ℕ) : ℝ) ^ (q * (k + 1)) * (C : ℝ) ^ ν / (ν.factorial : ℝ)
    have hM0 : 0 ≤ M := by positivity
    have hterm :
        ∀ p ∈ s,
          ‖PowerSeries.coeff p.1 (T : ℂ⟦X⟧) * PowerSeries.coeff p.2 (PowerSeries.derivative ξ)‖ ≤
            M := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at hp
      rcases hp with ⟨hab, hpq⟩
      rw [Polynomial.coeff_coe, PowerSeries.coeff_derivative, norm_mul, norm_mul,
        ← Nat.cast_succ, Complex.norm_natCast, Nat.succ_eq_add_one]
      have hT_le : ‖T.coeff p.1‖ ≤ (L : ℝ) := hTL p.1
      have hξ_le :
          ‖PowerSeries.coeff (p.2 + 1) ξ‖ ≤
            B * ((L * (q + 1) * C : ℕ) : ℝ) ^ k * ((p.2 + 1 + k : ℕ) : ℝ) ^ (q * k) *
              (C : ℝ) ^ (p.2 + 1) / ((p.2 + 1).factorial : ℝ) := ih (p.2 + 1)
      have hp2_le : p.2 ≤ ν := by omega
      have hC_pos : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
      have hC_pow : (C : ℝ) ^ (p.2 + 1) ≤ (C : ℝ) * (C : ℝ) ^ ν := by
        have h1 : (C : ℝ) ^ (p.2 + 1) ≤ (C : ℝ) ^ (ν + 1) :=
          pow_le_pow_right₀ hC_pos (Nat.succ_le_succ hp2_le)
        simpa [pow_succ'] using h1
      have hbase_le :
          ((p.2 + 1 + k : ℕ) : ℝ) ^ (q * k) ≤ ((ν + (k + 1) : ℕ) : ℝ) ^ (q * k) :=
        pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (by omega)) _
      have hfac_le :
          ((p.2 + 1 : ℕ) : ℝ) / ((p.2 + 1).factorial : ℝ) ≤
            ((ν + (k + 1) : ℕ) : ℝ) ^ q / (ν.factorial : ℝ) :=
        div_factorial_le_pow_div_factorial_real hab hpq (Nat.succ_pos k)
      have hcore_le :
          ‖PowerSeries.coeff (p.2 + 1) ξ‖ * ((p.2 + 1 : ℕ) : ℝ) ≤
            B * ((L * (q + 1) * C : ℕ) : ℝ) ^ k * ((ν + (k + 1) : ℕ) : ℝ) ^ (q * k) *
              ((C : ℝ) * (C : ℝ) ^ ν) * (((ν + (k + 1) : ℕ) : ℝ) ^ q / (ν.factorial : ℝ)) := by
        have hnum_le :
            B * ((L * (q + 1) * C : ℕ) : ℝ) ^ k * ((p.2 + 1 + k : ℕ) : ℝ) ^ (q * k) *
                (C : ℝ) ^ (p.2 + 1) ≤
              B * ((L * (q + 1) * C : ℕ) : ℝ) ^ k * ((ν + (k + 1) : ℕ) : ℝ) ^ (q * k) *
                ((C : ℝ) * (C : ℝ) ^ ν) := by
          gcongr
        have hdiv_nonneg : 0 ≤ ((p.2 + 1 : ℕ) : ℝ) / ((p.2 + 1).factorial : ℝ) := by positivity
        have hnum_nonneg :
            0 ≤ B * ((L * (q + 1) * C : ℕ) : ℝ) ^ k * ((ν + (k + 1) : ℕ) : ℝ) ^ (q * k) *
              ((C : ℝ) * (C : ℝ) ^ ν) := by positivity
        calc
          ‖PowerSeries.coeff (p.2 + 1) ξ‖ * ((p.2 + 1 : ℕ) : ℝ)
              ≤ (B * ((L * (q + 1) * C : ℕ) : ℝ) ^ k * ((p.2 + 1 + k : ℕ) : ℝ) ^ (q * k) *
                  (C : ℝ) ^ (p.2 + 1) / ((p.2 + 1).factorial : ℝ)) * ((p.2 + 1 : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_right hξ_le (Nat.cast_nonneg _)
          _ = (B * ((L * (q + 1) * C : ℕ) : ℝ) ^ k * ((p.2 + 1 + k : ℕ) : ℝ) ^ (q * k) *
                  (C : ℝ) ^ (p.2 + 1)) * (((p.2 + 1 : ℕ) : ℝ) / ((p.2 + 1).factorial : ℝ)) := by
                ring
          _ ≤ (B * ((L * (q + 1) * C : ℕ) : ℝ) ^ k * ((ν + (k + 1) : ℕ) : ℝ) ^ (q * k) *
                  ((C : ℝ) * (C : ℝ) ^ ν)) * (((ν + (k + 1) : ℕ) : ℝ) ^ q / (ν.factorial : ℝ)) :=
                mul_le_mul hnum_le hfac_le hdiv_nonneg hnum_nonneg
      have hmul_le :
          ‖T.coeff p.1‖ * (‖PowerSeries.coeff (p.2 + 1) ξ‖ * ((p.2 + 1 : ℕ) : ℝ)) ≤
            (L : ℝ) * (B * ((L * (q + 1) * C : ℕ) : ℝ) ^ k * ((ν + (k + 1) : ℕ) : ℝ) ^ (q * k) *
              ((C : ℝ) * (C : ℝ) ^ ν) * (((ν + (k + 1) : ℕ) : ℝ) ^ q / (ν.factorial : ℝ))) :=
        mul_le_mul hT_le hcore_le (by positivity) (Nat.cast_nonneg L)
      have heq :
          (L : ℝ) * (B * ((L * (q + 1) * C : ℕ) : ℝ) ^ k * ((ν + (k + 1) : ℕ) : ℝ) ^ (q * k) *
            ((C : ℝ) * (C : ℝ) ^ ν) * (((ν + (k + 1) : ℕ) : ℝ) ^ q / (ν.factorial : ℝ))) = M := by
        dsimp [M]
        have hqpow :
            ((ν + (k + 1) : ℕ) : ℝ) ^ (q * (k + 1)) =
              ((ν + (k + 1) : ℕ) : ℝ) ^ (q * k) * ((ν + (k + 1) : ℕ) : ℝ) ^ q := by
          rw [mul_add, mul_one, pow_add]
        rw [hqpow]
        ring
      exact hmul_le.trans_eq heq
    calc
      ‖∑ p ∈ s,
          PowerSeries.coeff p.1 (T : ℂ⟦X⟧) * PowerSeries.coeff p.2 (PowerSeries.derivative ξ)‖
          ≤ ∑ p ∈ s,
              ‖PowerSeries.coeff p.1 (T : ℂ⟦X⟧) * PowerSeries.coeff p.2 (PowerSeries.derivative ξ)‖ :=
            norm_sum_le _ _
      _ ≤ ∑ _ ∈ s, M := Finset.sum_le_sum hterm
      _ = (s.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((q + 1 : ℕ) : ℝ) * M := by
            refine mul_le_mul_of_nonneg_right ?_ hM0
            exact Nat.cast_le.mpr (card_filter_antidiagonal_fst_le ν q)
      _ = B * ((L * (q + 1) * C : ℕ) : ℝ) ^ (k + 1) *
            ((ν + (k + 1) : ℕ) : ℝ) ^ (q * (k + 1)) * (C : ℝ) ^ ν / (ν.factorial : ℝ) := by
            dsimp [M]
            rw [pow_succ]
            push_cast
            ring

end

end PiTower.Staging.W35E2NfDopHousesAndTails
