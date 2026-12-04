import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
# Wave 27 Node S3b and S3c: Differential Operator Heights and Factorial-Normalized Tails

This staging module formalizes:
* `Dop` and `Rform`: the differential operator `D(P) = T P' + P A` and linear form
  `R(P) = ∑ P_j f_j` attached to a first-order polynomial ODE system `T y' = A y`.
* `iterate_Dop_int_height` (Node S3b): degree and coefficient-height bounds for iterates
  `D^k(P)` over `ℤ[X]` under an integer system `(T, A)`.
* `coeff_iterate_T_derivative_le` (Node S3c): factorial-normalized tail bounds surviving `k`
  applications of `T * d/dX` on `ℚ⟦X⟧`.
* `Rform_iterate_Dop`: the bridge identity `R(D^k(P)) = (T * d/dX)^k (R(P))`.
* `o3_iterate_Dop_degree_growth_sharp`: O3 witness showing degree growth when `q ≥ 2`.
-/

namespace PiTower.Staging.W27S3BCDopHeightsAndTails

open scoped Polynomial PowerSeries

noncomputable section

/-- The row-vector operator `D(P) = T P' + P A` attached to the system `T y' = A y`. -/
def Dop {K : Type*} [Field K] {m : ℕ} (T : K[X]) (A : Matrix (Fin m) (Fin m) K[X])
    (P : Fin m → K[X]) : Fin m → K[X] :=
  fun j => T * Polynomial.derivative (P j) + ∑ i, P i * A i j

/-- The linear form `R(P) = ∑ P_j f_j`, a power series at `0`. -/
def Rform {K : Type*} [Field K] {m : ℕ} (f : Fin m → K⟦X⟧) (P : Fin m → K[X]) : K⟦X⟧ :=
  ∑ j, (P j : K⟦X⟧) * f j

/- ### Private Helpers for Antidiagonal Counts, Polynomial Heights, and Factorials -/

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

private def DopInt {m : ℕ} (T : ℤ[X]) (A : Matrix (Fin m) (Fin m) ℤ[X])
    (P : Fin m → ℤ[X]) : Fin m → ℤ[X] :=
  fun j => T * Polynomial.derivative (P j) + ∑ i, P i * A i j

private theorem map_DopInt {m : ℕ} (T : ℤ[X]) (A : Matrix (Fin m) (Fin m) ℤ[X])
    (P : Fin m → ℤ[X]) :
    (fun j => (DopInt T A P j).map (Int.castRingHom ℚ)) =
      Dop (T.map (Int.castRingHom ℚ)) (A.map (Polynomial.map (Int.castRingHom ℚ)))
        (fun j => (P j).map (Int.castRingHom ℚ)) := by
  ext1 j
  simp only [DopInt, Dop, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sum,
    Polynomial.derivative_map, Matrix.map_apply]

private theorem map_iterate_DopInt {m : ℕ} (T : ℤ[X]) (A : Matrix (Fin m) (Fin m) ℤ[X])
    (P : Fin m → ℤ[X]) (k : ℕ) :
    (fun j => ((DopInt T A)^[k] P j).map (Int.castRingHom ℚ)) =
      (Dop (T.map (Int.castRingHom ℚ)) (A.map (Polynomial.map (Int.castRingHom ℚ))))^[k]
        (fun j => (P j).map (Int.castRingHom ℚ)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', map_DopInt, ih]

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

private theorem natDegree_DopInt_le {m : ℕ} (T : ℤ[X]) (A : Matrix (Fin m) (Fin m) ℤ[X])
    (q : ℕ) (hTq : T.natDegree ≤ q) (hAq : ∀ i j, (A i j).natDegree ≤ q)
    (P : Fin m → ℤ[X]) (d : ℕ) (hd : ∀ j, (P j).natDegree ≤ d) :
    ∀ j, (DopInt T A P j).natDegree ≤ d + q := by
  intro j
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine Polynomial.natDegree_mul_le.trans ?_
    have hder : (Polynomial.derivative (P j)).natDegree ≤ d :=
      (Polynomial.natDegree_derivative_le (P j)).trans ((Nat.sub_le _ 1).trans (hd j))
    omega
  · refine natDegree_sum_le_of_forall_le Finset.univ (fun i => P i * A i j) (d + q) ?_
    intro i _
    refine Polynomial.natDegree_mul_le.trans ?_
    have hPi := hd i
    have hAij := hAq i j
    omega

private theorem natDegree_iterate_DopInt_le {m : ℕ} (T : ℤ[X]) (A : Matrix (Fin m) (Fin m) ℤ[X])
    (q : ℕ) (hTq : T.natDegree ≤ q) (hAq : ∀ i j, (A i j).natDegree ≤ q)
    (P : Fin m → ℤ[X]) (n : ℕ) (hdeg : ∀ j, (P j).natDegree ≤ n) (k : ℕ) :
    ∀ j, ((DopInt T A)^[k] P j).natDegree ≤ n + k * q := by
  induction k with
  | zero => simpa using hdeg
  | succ k ih =>
    intro j
    rw [Function.iterate_succ_apply']
    have hstep := natDegree_DopInt_le T A q hTq hAq ((DopInt T A)^[k] P) (n + k * q) ih j
    have hmul : n + k * q + q = n + (k + 1) * q := by ring
    omega

private theorem abs_coeff_mul_le_of_natDegree_le (f g : ℤ[X]) (q : ℕ) (B₁ B₂ : ℤ)
    (hfq : f.natDegree ≤ q) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hf : ∀ a, |f.coeff a| ≤ B₁) (hg : ∀ b, |g.coeff b| ≤ B₂) (l : ℕ) :
    |(f * g).coeff l| ≤ ((q + 1 : ℕ) : ℤ) * B₁ * B₂ := by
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
  rw [hsub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ p ∈ s, |f.coeff p.1 * g.coeff p.2|
        ≤ ∑ _ ∈ s, (B₁ * B₂) := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hf p.1) (hg p.2) (abs_nonneg _) hB₁
    _ = (s.card : ℤ) * (B₁ * B₂) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((q + 1 : ℕ) : ℤ) * (B₁ * B₂) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hB₁ hB₂)
          exact Nat.cast_le.mpr (card_filter_antidiagonal_fst_le l q)
    _ = ((q + 1 : ℕ) : ℤ) * B₁ * B₂ := by ring

private theorem abs_coeff_derivative_le (p : ℤ[X]) (d : ℕ) (H' : ℤ)
    (hdeg : p.natDegree ≤ d) (hH0 : 0 ≤ H') (hH : ∀ l, |p.coeff l| ≤ H') (b : ℕ) :
    |(Polynomial.derivative p).coeff b| ≤ (d : ℤ) * H' := by
  rw [Polynomial.coeff_derivative]
  by_cases hb : b + 1 ≤ d
  · rw [abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ (b : ℤ) + 1 by positivity)]
    have hle : ((b : ℤ) + 1) ≤ (d : ℤ) := by exact_mod_cast hb
    calc
      |p.coeff (b + 1)| * ((b : ℤ) + 1)
          ≤ H' * (d : ℤ) := mul_le_mul (hH (b + 1)) hle (by positivity) hH0
      _ = (d : ℤ) * H' := mul_comm H' (d : ℤ)
  · have hlt : p.natDegree < b + 1 := lt_of_le_of_lt hdeg (not_le.mp hb)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_mul, abs_zero]
    positivity

private theorem abs_coeff_DopInt_le {m : ℕ} (T : ℤ[X]) (A : Matrix (Fin m) (Fin m) ℤ[X])
    (q L : ℕ) (hTq : T.natDegree ≤ q) (hTL : ∀ l, |T.coeff l| ≤ (L : ℤ))
    (hAq : ∀ i j, (A i j).natDegree ≤ q) (hAL : ∀ i j l, |(A i j).coeff l| ≤ (L : ℤ))
    (P : Fin m → ℤ[X]) (d : ℕ) (H' : ℤ) (hdeg : ∀ j, (P j).natDegree ≤ d)
    (hH0 : 0 ≤ H') (hH : ∀ j l, |(P j).coeff l| ≤ H') (j : Fin m) (l : ℕ) :
    |(DopInt T A P j).coeff l| ≤ H' * (((q + 1) * L * (d + m) : ℕ) : ℤ) := by
  rw [DopInt, Polynomial.coeff_add, Polynomial.finsetSum_coeff]
  refine (abs_add_le _ _).trans ?_
  have h1 :
      |(T * Polynomial.derivative (P j)).coeff l| ≤
        ((q + 1 : ℕ) : ℤ) * (L : ℤ) * ((d : ℤ) * H') :=
    abs_coeff_mul_le_of_natDegree_le T (Polynomial.derivative (P j)) q (L : ℤ)
      ((d : ℤ) * H') hTq (Int.natCast_nonneg L) (mul_nonneg (Int.natCast_nonneg d) hH0) hTL
      (abs_coeff_derivative_le (P j) d H' (hdeg j) hH0 (hH j)) l
  have h2 :
      |∑ i, (P i * A i j).coeff l| ≤ (m : ℤ) * (((q + 1 : ℕ) : ℤ) * (L : ℤ) * H') := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ i : Fin m, |(P i * A i j).coeff l|
          ≤ ∑ _i : Fin m, (((q + 1 : ℕ) : ℤ) * (L : ℤ) * H') := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [mul_comm]
            exact abs_coeff_mul_le_of_natDegree_le (A i j) (P i) q (L : ℤ) H' (hAq i j)
              (Int.natCast_nonneg L) hH0 (hAL i j) (hH i) l
      _ = (m : ℤ) * (((q + 1 : ℕ) : ℤ) * (L : ℤ) * H') := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  calc
    |(T * Polynomial.derivative (P j)).coeff l| + |∑ i, (P i * A i j).coeff l|
        ≤ ((q + 1 : ℕ) : ℤ) * (L : ℤ) * ((d : ℤ) * H') +
            (m : ℤ) * (((q + 1 : ℕ) : ℤ) * (L : ℤ) * H') := add_le_add h1 h2
    _ = H' * (((q + 1) * L * (d + m) : ℕ) : ℤ) := by
          push_cast
          ring

private theorem abs_coeff_iterate_DopInt_le {m : ℕ} (T : ℤ[X]) (A : Matrix (Fin m) (Fin m) ℤ[X])
    (q L : ℕ) (hTq : T.natDegree ≤ q) (hTL : ∀ l, |T.coeff l| ≤ (L : ℤ))
    (hAq : ∀ i j, (A i j).natDegree ≤ q) (hAL : ∀ i j l, |(A i j).coeff l| ≤ (L : ℤ))
    (P : Fin m → ℤ[X]) (n H : ℕ) (hdeg : ∀ j, (P j).natDegree ≤ n)
    (hH : ∀ j l, |(P j).coeff l| ≤ (H : ℤ)) (k : ℕ) :
    ∀ j l,
      |((DopInt T A)^[k] P j).coeff l| ≤
        (H : ℤ) * (((q + 1) * L * (n + k * q + m) : ℕ) : ℤ) ^ k := by
  induction k with
  | zero =>
    intro j l
    simpa using hH j l
  | succ k ih =>
    intro j l
    rw [Function.iterate_succ_apply']
    have hdegk := natDegree_iterate_DopInt_le T A q hTq hAq P n hdeg k
    let basek : ℤ := (((q + 1) * L * (n + k * q + m) : ℕ) : ℤ)
    let basek1 : ℤ := (((q + 1) * L * (n + (k + 1) * q + m) : ℕ) : ℤ)
    have hH0 : 0 ≤ (H : ℤ) * basek ^ k := by positivity
    have hstep :=
      abs_coeff_DopInt_le T A q L hTq hTL hAq hAL ((DopInt T A)^[k] P) (n + k * q)
        ((H : ℤ) * basek ^ k) hdegk hH0 ih j l
    have hpow :
        (H : ℤ) * basek ^ k * basek = (H : ℤ) * basek ^ (k + 1) := by
      rw [pow_succ, mul_assoc]
    have hmono : basek ≤ basek1 := by
      dsimp [basek, basek1]
      have hkq : k * q ≤ (k + 1) * q := Nat.mul_le_mul_right q (Nat.le_succ k)
      exact Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_left hkq n) m))
    have hpow_le : basek ^ (k + 1) ≤ basek1 ^ (k + 1) := by gcongr
    exact hstep.trans (hpow.le.trans (mul_le_mul_of_nonneg_left hpow_le (Int.natCast_nonneg H)))

/- ### Public Theorem 1: Node S3b (`iterate_Dop_int_height`) -/

/-- Node S3b: degree and coefficient-height bounds for `k` iterates of the integer operator
`Dop` under a polynomial ODE system `(T, A)` with degree bound `q` and coefficient bound `L`. -/
theorem iterate_Dop_int_height {m : ℕ} (T : ℤ[X]) (A : Matrix (Fin m) (Fin m) ℤ[X]) (q L : ℕ)
    (hTq : T.natDegree ≤ q) (hTL : ∀ l, |T.coeff l| ≤ (L : ℤ))
    (hAq : ∀ i j, (A i j).natDegree ≤ q) (hAL : ∀ i j l, |(A i j).coeff l| ≤ (L : ℤ))
    (P : Fin m → ℤ[X]) (n H : ℕ) (hdeg : ∀ j, (P j).natDegree ≤ n)
    (hH : ∀ j l, |(P j).coeff l| ≤ (H : ℤ)) (k : ℕ) :
    ∃ Pk : Fin m → ℤ[X],
      (fun j => (Pk j).map (Int.castRingHom ℚ)) =
        (Dop (T.map (Int.castRingHom ℚ)) (A.map (Polynomial.map (Int.castRingHom ℚ))))^[k]
          (fun j => (P j).map (Int.castRingHom ℚ)) ∧
      (∀ j, (Pk j).natDegree ≤ n + k * q) ∧
      ∀ j l, |(Pk j).coeff l| ≤ (H : ℤ) * (((q + 1) * L * (n + k * q + m) : ℕ) : ℤ) ^ k :=
  ⟨(DopInt T A)^[k] P,
    map_iterate_DopInt T A P k,
    natDegree_iterate_DopInt_le T A q hTq hAq P n hdeg k,
    abs_coeff_iterate_DopInt_le T A q L hTq hTL hAq hAL P n H hdeg hH k⟩

/- ### Public Theorem 2: Node S3c (`coeff_iterate_T_derivative_le`) -/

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

private theorem div_factorial_le_pow_div_factorial {a b ν q s : ℕ}
    (hab : a + b = ν) (ha : a ≤ q) (hs : 1 ≤ s) :
    ((b + 1 : ℕ) : ℚ) / ((b + 1).factorial : ℚ) ≤
      ((ν + s : ℕ) : ℚ) ^ q / (ν.factorial : ℚ) := by
  have hcancel :
      ((b + 1 : ℕ) : ℚ) / ((b + 1).factorial : ℚ) = 1 / (b.factorial : ℚ) := by
    rw [Nat.factorial_succ]
    push_cast
    simpa using mul_div_mul_left (1 : ℚ) (b.factorial : ℚ) (show ((b : ℚ) + 1) ≠ 0 by positivity)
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
  have hq : (ν.factorial : ℚ) ≤ (b.factorial : ℚ) * ((ν + s : ℕ) : ℚ) ^ q := by
    exact_mod_cast hnat
  have hbf_pos : (0 : ℚ) < (b.factorial : ℚ) := by positivity
  have hvf_pos : (0 : ℚ) < (ν.factorial : ℚ) := by positivity
  rw [div_le_div_iff₀ hbf_pos hvf_pos]
  linarith

/-- Node S3c: factorial-normalized coefficient bounds for `k` applications of `T * d/dX`
to a rational formal power series `φ`. -/
theorem coeff_iterate_T_derivative_le (T : ℚ[X]) (q L : ℕ) (hTq : T.natDegree ≤ q)
    (hTL : ∀ l, |T.coeff l| ≤ (L : ℚ)) (φ : ℚ⟦X⟧) (B : ℚ) (hB : 0 ≤ B) (C : ℕ) (hC : 1 ≤ C)
    (hφ : ∀ ν : ℕ, |PowerSeries.coeff ν φ| ≤ B * (C : ℚ) ^ ν / (ν.factorial : ℚ)) (k ν : ℕ) :
    |PowerSeries.coeff ν ((fun ψ : ℚ⟦X⟧ => (T : ℚ⟦X⟧) * PowerSeries.derivative ψ)^[k] φ)| ≤
      B * ((L * (q + 1) * C : ℕ) : ℚ) ^ k * ((ν + k : ℕ) : ℚ) ^ (q * k) * (C : ℚ) ^ ν /
        (ν.factorial : ℚ) := by
  induction k generalizing ν with
  | zero => simpa using hφ ν
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    let ψ : ℚ⟦X⟧ := (fun ξ : ℚ⟦X⟧ => (T : ℚ⟦X⟧) * PowerSeries.derivative ξ)^[k] φ
    change |PowerSeries.coeff ν ((T : ℚ⟦X⟧) * PowerSeries.derivative ψ)| ≤ _
    rw [PowerSeries.coeff_mul]
    let s := (Finset.antidiagonal ν).filter (fun p => p.1 ≤ q)
    have hsub :
        ∑ p ∈ Finset.antidiagonal ν,
            PowerSeries.coeff p.1 (T : ℚ⟦X⟧) * PowerSeries.coeff p.2 (PowerSeries.derivative ψ) =
          ∑ p ∈ s,
            PowerSeries.coeff p.1 (T : ℚ⟦X⟧) * PowerSeries.coeff p.2 (PowerSeries.derivative ψ) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro p hp hps
      have hlt : T.natDegree < p.1 := by
        by_contra hle
        have hp1 : p.1 ≤ q := le_trans (not_lt.mp hle) hTq
        exact hps (Finset.mem_filter.mpr ⟨hp, hp1⟩)
      rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_mul]
    rw [hsub]
    let M : ℚ :=
      B * ((L * (q + 1) * C : ℕ) : ℚ) ^ k * (L : ℚ) * (C : ℚ) *
        ((ν + (k + 1) : ℕ) : ℚ) ^ (q * (k + 1)) * (C : ℚ) ^ ν / (ν.factorial : ℚ)
    have hM0 : 0 ≤ M := by positivity
    have hterm :
        ∀ p ∈ s,
          |PowerSeries.coeff p.1 (T : ℚ⟦X⟧) * PowerSeries.coeff p.2 (PowerSeries.derivative ψ)| ≤
            M := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at hp
      rcases hp with ⟨hab, hpq⟩
      rw [Polynomial.coeff_coe, PowerSeries.coeff_derivative, abs_mul, abs_mul,
        abs_of_nonneg (show (0 : ℚ) ≤ (p.2 : ℚ) + 1 by positivity), ← Nat.cast_succ]
      have hT_le : |T.coeff p.1| ≤ (L : ℚ) := hTL p.1
      have hψ_le :
          |PowerSeries.coeff (p.2 + 1) ψ| ≤
            B * ((L * (q + 1) * C : ℕ) : ℚ) ^ k * ((p.2 + 1 + k : ℕ) : ℚ) ^ (q * k) *
              (C : ℚ) ^ (p.2 + 1) / ((p.2 + 1).factorial : ℚ) := ih (p.2 + 1)
      have hp2_le : p.2 ≤ ν := by omega
      have hC_pos : (1 : ℚ) ≤ (C : ℚ) := by exact_mod_cast hC
      have hC_pow : (C : ℚ) ^ (p.2 + 1) ≤ (C : ℚ) * (C : ℚ) ^ ν := by
        have h1 : (C : ℚ) ^ (p.2 + 1) ≤ (C : ℚ) ^ (ν + 1) :=
          pow_le_pow_right₀ hC_pos (Nat.succ_le_succ hp2_le)
        simpa [pow_succ'] using h1
      have hbase_le :
          ((p.2 + 1 + k : ℕ) : ℚ) ^ (q * k) ≤ ((ν + (k + 1) : ℕ) : ℚ) ^ (q * k) :=
        pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (by omega)) _
      have hfac_le :
          ((p.2 + 1 : ℕ) : ℚ) / ((p.2 + 1).factorial : ℚ) ≤
            ((ν + (k + 1) : ℕ) : ℚ) ^ q / (ν.factorial : ℚ) :=
        div_factorial_le_pow_div_factorial hab hpq (Nat.succ_pos k)
      have hcore_le :
          |PowerSeries.coeff (p.2 + 1) ψ| * ((p.2 + 1 : ℕ) : ℚ) ≤
            B * ((L * (q + 1) * C : ℕ) : ℚ) ^ k * ((ν + (k + 1) : ℕ) : ℚ) ^ (q * k) *
              ((C : ℚ) * (C : ℚ) ^ ν) * (((ν + (k + 1) : ℕ) : ℚ) ^ q / (ν.factorial : ℚ)) := by
        have hnum_le :
            B * ((L * (q + 1) * C : ℕ) : ℚ) ^ k * ((p.2 + 1 + k : ℕ) : ℚ) ^ (q * k) *
                (C : ℚ) ^ (p.2 + 1) ≤
              B * ((L * (q + 1) * C : ℕ) : ℚ) ^ k * ((ν + (k + 1) : ℕ) : ℚ) ^ (q * k) *
                ((C : ℚ) * (C : ℚ) ^ ν) := by
          gcongr
        have hdiv_nonneg : 0 ≤ ((p.2 + 1 : ℕ) : ℚ) / ((p.2 + 1).factorial : ℚ) := by positivity
        have hnum_nonneg :
            0 ≤ B * ((L * (q + 1) * C : ℕ) : ℚ) ^ k * ((ν + (k + 1) : ℕ) : ℚ) ^ (q * k) *
              ((C : ℚ) * (C : ℚ) ^ ν) := by positivity
        calc
          |PowerSeries.coeff (p.2 + 1) ψ| * ((p.2 + 1 : ℕ) : ℚ)
              ≤ (B * ((L * (q + 1) * C : ℕ) : ℚ) ^ k * ((p.2 + 1 + k : ℕ) : ℚ) ^ (q * k) *
                  (C : ℚ) ^ (p.2 + 1) / ((p.2 + 1).factorial : ℚ)) * ((p.2 + 1 : ℕ) : ℚ) :=
                mul_le_mul_of_nonneg_right hψ_le (Nat.cast_nonneg _)
          _ = (B * ((L * (q + 1) * C : ℕ) : ℚ) ^ k * ((p.2 + 1 + k : ℕ) : ℚ) ^ (q * k) *
                  (C : ℚ) ^ (p.2 + 1)) * (((p.2 + 1 : ℕ) : ℚ) / ((p.2 + 1).factorial : ℚ)) := by
                ring
          _ ≤ (B * ((L * (q + 1) * C : ℕ) : ℚ) ^ k * ((ν + (k + 1) : ℕ) : ℚ) ^ (q * k) *
                  ((C : ℚ) * (C : ℚ) ^ ν)) * (((ν + (k + 1) : ℕ) : ℚ) ^ q / (ν.factorial : ℚ)) :=
                mul_le_mul hnum_le hfac_le hdiv_nonneg hnum_nonneg
      have hmul_le :
          |T.coeff p.1| * (|PowerSeries.coeff (p.2 + 1) ψ| * ((p.2 + 1 : ℕ) : ℚ)) ≤
            (L : ℚ) * (B * ((L * (q + 1) * C : ℕ) : ℚ) ^ k * ((ν + (k + 1) : ℕ) : ℚ) ^ (q * k) *
              ((C : ℚ) * (C : ℚ) ^ ν) * (((ν + (k + 1) : ℕ) : ℚ) ^ q / (ν.factorial : ℚ))) :=
        mul_le_mul hT_le hcore_le (by positivity) (Nat.cast_nonneg L)
      have heq :
          (L : ℚ) * (B * ((L * (q + 1) * C : ℕ) : ℚ) ^ k * ((ν + (k + 1) : ℕ) : ℚ) ^ (q * k) *
            ((C : ℚ) * (C : ℚ) ^ ν) * (((ν + (k + 1) : ℕ) : ℚ) ^ q / (ν.factorial : ℚ))) = M := by
        dsimp [M]
        have hqpow :
            ((ν + (k + 1) : ℕ) : ℚ) ^ (q * (k + 1)) =
              ((ν + (k + 1) : ℕ) : ℚ) ^ (q * k) * ((ν + (k + 1) : ℕ) : ℚ) ^ q := by
          rw [mul_add, mul_one, pow_add]
        rw [hqpow]
        ring
      linarith
    calc
      |∑ p ∈ s,
          PowerSeries.coeff p.1 (T : ℚ⟦X⟧) * PowerSeries.coeff p.2 (PowerSeries.derivative ψ)|
          ≤ ∑ p ∈ s,
              |PowerSeries.coeff p.1 (T : ℚ⟦X⟧) * PowerSeries.coeff p.2 (PowerSeries.derivative ψ)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ s, M := Finset.sum_le_sum hterm
      _ = (s.card : ℚ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((q + 1 : ℕ) : ℚ) * M := by
            refine mul_le_mul_of_nonneg_right ?_ hM0
            exact Nat.cast_le.mpr (card_filter_antidiagonal_fst_le ν q)
      _ = B * ((L * (q + 1) * C : ℕ) : ℚ) ^ (k + 1) *
            ((ν + (k + 1) : ℕ) : ℚ) ^ (q * (k + 1)) * (C : ℚ) ^ ν / (ν.factorial : ℚ) := by
            dsimp [M]
            rw [pow_succ]
            push_cast
            ring

/- ### Public Theorem 3: Bridge Lemma (`Rform_iterate_Dop`) -/

private theorem coe_finset_sum {K : Type*} [CommSemiring K] {ι : Type*}
    (s : Finset ι) (g : ι → K[X]) :
    ((∑ i ∈ s, g i : K[X]) : K⟦X⟧) = ∑ i ∈ s, (g i : K⟦X⟧) :=
  map_sum (Polynomial.coeToPowerSeries.ringHom (R := K)) g s

private theorem Rform_Dop {K : Type*} [Field K] {m : ℕ} (T : K[X])
    (A : Matrix (Fin m) (Fin m) K[X]) (f : Fin m → K⟦X⟧)
    (hode : ∀ i, (T : K⟦X⟧) * PowerSeries.derivative (f i) = ∑ j, (A i j : K⟦X⟧) * f j)
    (P : Fin m → K[X]) :
    Rform f (Dop T A P) = (T : K⟦X⟧) * PowerSeries.derivative (Rform f P) := by
  have h1 :
      (T : K⟦X⟧) * PowerSeries.derivative (Rform f P) =
        ∑ i, ((P i : K⟦X⟧) * (∑ j, (A i j : K⟦X⟧) * f j) +
          (T : K⟦X⟧) * (Polynomial.derivative (P i) : K⟦X⟧) * f i) := by
    rw [Rform, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PowerSeries.derivative.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_coe]
    calc
      (T : K⟦X⟧) * ((P i : K⟦X⟧) * PowerSeries.derivative (f i) +
          f i * (Polynomial.derivative (P i) : K⟦X⟧))
          = (P i : K⟦X⟧) * ((T : K⟦X⟧) * PowerSeries.derivative (f i)) +
              (T : K⟦X⟧) * (Polynomial.derivative (P i) : K⟦X⟧) * f i := by ring
      _ = (P i : K⟦X⟧) * (∑ j, (A i j : K⟦X⟧) * f j) +
            (T : K⟦X⟧) * (Polynomial.derivative (P i) : K⟦X⟧) * f i := by rw [hode i]
  rw [h1, Finset.sum_add_distrib]
  have hswap :
      ∑ i, (P i : K⟦X⟧) * (∑ j, (A i j : K⟦X⟧) * f j) =
        ∑ j, ∑ i, ((P i : K⟦X⟧) * (A i j : K⟦X⟧)) * f j := by
    calc
      ∑ i, (P i : K⟦X⟧) * (∑ j, (A i j : K⟦X⟧) * f j)
          = ∑ i, ∑ j, ((P i : K⟦X⟧) * (A i j : K⟦X⟧)) * f j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
      _ = ∑ j, ∑ i, ((P i : K⟦X⟧) * (A i j : K⟦X⟧)) * f j := Finset.sum_comm
  rw [hswap, ← Finset.sum_add_distrib]
  rw [Rform]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Dop, Polynomial.coe_add, Polynomial.coe_mul, coe_finset_sum, add_mul, Finset.sum_mul]
  simp only [Polynomial.coe_mul]
  exact add_comm _ _

/-- Bridge lemma: evaluating the linear form `Rform f` on `k` iterates of `Dop T A` equals
`k` applications of `T * d/dX` to `Rform f P` whenever `f` solves `T y' = A y`. -/
theorem Rform_iterate_Dop {K : Type*} [Field K] {m : ℕ} (T : K[X])
    (A : Matrix (Fin m) (Fin m) K[X]) (f : Fin m → K⟦X⟧)
    (hode : ∀ i, (T : K⟦X⟧) * PowerSeries.derivative (f i) = ∑ j, (A i j : K⟦X⟧) * f j)
    (P : Fin m → K[X]) (k : ℕ) :
    Rform f ((Dop T A)^[k] P) =
      (fun ψ : K⟦X⟧ => (T : K⟦X⟧) * PowerSeries.derivative ψ)^[k] (Rform f P) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Rform_Dop T A f hode, ih]

/- ### Public Theorem 4: O3 Control (`o3_iterate_Dop_degree_growth_sharp`) -/

/-- O3 control: at `m = 1`, `T = X ^ 2`, `A = 0`, and `P 0 = X`, one application of `Dop T A`
yields `X ^ 2`, witnessing genuine degree growth from `1` to `2` when `q ≥ 2`. -/
theorem o3_iterate_Dop_degree_growth_sharp :
    let T : ℚ[X] := Polynomial.X ^ 2
    let A : Matrix (Fin 1) (Fin 1) ℚ[X] := 0
    let P : Fin 1 → ℚ[X] := fun _ => Polynomial.X
    (Dop T A)^[1] P 0 = Polynomial.X ^ 2 ∧
      ((Dop T A)^[1] P 0).natDegree = 2 ∧ (P 0).natDegree = 1 := by
  dsimp only
  have h1 : (Dop (Polynomial.X ^ 2 : ℚ[X]) (0 : Matrix (Fin 1) (Fin 1) ℚ[X]))^[1]
      (fun _ => Polynomial.X) 0 = Polynomial.X ^ 2 := by
    simp [Dop]
  refine ⟨h1, ?_, Polynomial.natDegree_X⟩
  rw [h1]
  exact Polynomial.natDegree_X_pow 2

end

end PiTower.Staging.W27S3BCDopHeightsAndTails
