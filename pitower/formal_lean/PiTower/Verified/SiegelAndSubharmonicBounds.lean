import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.Polynomial.Degree.Operations
import PiTower.Verified.HolonomyPullbackEngine

/-!
# Siegel's Integer Auxiliary Lemma & Jensen Circle-Average Jet Bounds
(`PiTower.Verified.SiegelAndSubharmonicBounds`, Round 5 Track `R5.3d`)

Clean-room Lean 4 module with two independent parts feeding the CDT `S5` evaluation-determinant
step (`HolonomyCauchyAndVandermonde`, `HadamardDeterminantBound`).

## O5 Novelty & Prior-Art Accounting (Mathlib `v4.36.0`, checked 2026-11-28)
* Siegel's lemma is already in Mathlib as `Int.Matrix.exists_ne_zero_int_vec_norm_le`
  (`Mathlib/NumberTheory/SiegelsLemma.lean`, Barroero–Capuano–Turchet 2024), with the real
  exponent `m / (n - m)`. Part 1 re-proves the box-pigeonhole core independently in pure `ℕ`/`ℤ`
  form (integer heights `(N B)^M` and `(N B)^⌈M / (N - M)⌉`), and adds the Gaussian-integer
  variant and the auxiliary-polynomial jet-vanishing construction on top of it.
* Jensen's formula is already in Mathlib (`MeromorphicOn.circleAverage_log_norm`,
  `AnalyticOnNhd.circleAverage_log_norm`, `Mathlib/Analysis/Complex/JensenFormula.lean`,
  Kebekus 2025). Part 2 derives the sub-mean-value inequality at the centre, the jet-deflated
  Taylor-coefficient bound and the simple-zero circle-average identity as corollaries.
* O5 tag for the module: `routine`. Evidence class: `Lean kernel`.

## Main Results
1. **Siegel's lemma (Part 1).**
   - `siegel_pigeonhole_int`: for any finite index types `ι` (rows) and `κ` (columns), integer
     entries `|A i j| ≤ B`, and `(#κ * B * H + 1) ^ #ι < (H + 1) ^ #κ`, there is a nonzero
     `x : κ → ℤ` with `|x j| ≤ H` and `A x = 0`. Each row is shifted by its negative part, so
     every row value lies in an interval with `#κ * B * H + 1` integer points.
   - `siegel_lemma_int` (the `Fin M × Fin N` form), `siegel_height_criterion`
     (`K ^ M < (H + 1) ^ (N - M)` implies `(K H + 1) ^ M < (H + 1) ^ N` for `K ≥ 1`),
     `siegel_lemma_explicit_height` (`H = (N B) ^ M`) and `siegel_lemma_explicit_height_sharp`
     (`H = (N B) ^ ((M + (N - M) - 1) / (N - M))`, the natural-number ceiling of
     `M / (N - M)`). Both explicit forms need `M < N` and `1 ≤ B`.
   - `siegel_lemma_complex_int` and `siegel_lemma_complex_int_explicit_height`: Gaussian-integer
     coefficients `a + b i` with `|a|, |b| ≤ B`; `2 M` real equations in `N > 2 M` unknowns.
   - `siegel_auxiliary_poly_int_coeffs` and `siegel_auxiliary_poly_int_coeffs_explicit`: for
     integer Taylor numerators `f j n` (`|f j n| ≤ B` for `n < K₀`) and `K₀ < m (L + 1)`, there
     are integer polynomials `P j` of degree `≤ L`, not all zero, with coefficients bounded by
     `H` (explicitly `H = (m (L + 1) B) ^ K₀`), such that every Cauchy-product coefficient
     `∑ j, ∑ l ≤ n, (P j).coeff l * f j (n - l)` vanishes for `n < K₀`.
     `siegel_auxiliary_poly_antidiagonal` restates this sum over `Finset.antidiagonal n`.
2. **Jensen sub-mean-value bounds (Part 2).** All statements assume `G` analytic on a
   neighbourhood of `closedBall 0 R` with `0 < R`.
   - `log_norm_le_circleAverage_log_norm` (`G 0 ≠ 0`) and `norm_le_exp_circleAverage_log_norm`
     (no hypothesis on `G 0`): `‖G 0‖ ≤ exp (circleAverage (log ‖G ·‖) 0 R)`.
   - `norm_le_exp_circleAverage_of_diffContOnCl`: the same bound at every radius `r < R` when
     `G` is only `DiffContOnCl` on `ball 0 R`.
   - `analyticOnNhd_pow_factor`: global factorization `G z = z ^ K * H z` with `H` analytic on
     the closed ball and `iteratedDeriv K G 0 = K! * H 0`.
   - `subharmonic_jet_vanishing_bound`: if `iteratedDeriv n G 0 = 0` for `n < K₀`, then
     `‖iteratedDeriv K₀ G 0 / K₀!‖ ≤ R ^ (-K₀) * exp (circleAverage (log ‖G ·‖) 0 R)`.
     This replaces the sphere supremum `log sup ‖G‖` of the Cauchy bound by the circle average
     of `log ‖G‖`.
   - `circleAverage_log_norm_simple_zero` and `circleAverage_log_norm_univalent_zero_free`:
     if `ψ 0 = 0`, `deriv ψ 0 ≠ 0` (resp. `= 1`) and `ψ` has no other zero in `closedBall 0 R`,
     then `circleAverage (log ‖ψ ·‖) 0 R = log R + log ‖deriv ψ 0‖` (resp. `= log R`). Only
     zero-freeness off `0` is used, not injectivity.
3. **O3 hypothesis-necessity witnesses (Part 3).**
   - `o3_siegel_m_lt_n_necessary`: at `M = N` the identity system has only the zero solution.
   - `o3_jensen_zero_free_needed`: `ψ z = z * (1 - 2 z / R)` has `ψ 0 = 0`, `ψ' 0 = 1`, an extra
     zero at `R / 2 ∈ ball 0 R`, and circle average `log R + log 2 > log R`.

## Scope notes
* The bound is stated for the Taylor coefficient at the centre only. A version at an interior
  point `z₀ ≠ 0` with the same centred circle average is false: for `G z = exp (c z)` the
  average is `0` while `log ‖G r‖ = c r`.
* No discrete roots-of-unity (orbit) analogue of the circle average is proved here.
-/

namespace PiTower.SiegelAndSubharmonicBounds

open Finset Metric

/-! ## Part 1: Siegel's integer auxiliary lemma -/

/-- Box-pigeonhole core of Siegel's lemma over arbitrary finite row and column types: if `|A i j| ≤ B` and `(#κ * B * H + 1) ^ #ι < (H + 1) ^ #κ`, then `A x = 0` has a nonzero integer solution with `|x j| ≤ H`. -/
theorem siegel_pigeonhole_int {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → κ → ℤ) (B H : ℕ) (hA : ∀ i j, |A i j| ≤ (B : ℤ))
    (hcard : (Fintype.card κ * B * H + 1) ^ Fintype.card ι < (H + 1) ^ Fintype.card κ) :
    ∃ x : κ → ℤ, (∃ j, x j ≠ 0) ∧ (∀ j, |x j| ≤ (H : ℤ)) ∧
      ∀ i, ∑ j, A i j * x j = 0 := by
  classical
  have hB0 : (0 : ℤ) ≤ B := Int.natCast_nonneg B
  have hH0 : (0 : ℤ) ≤ H := Int.natCast_nonneg H
  -- shifted row values
  let t : (κ → Fin (H + 1)) → ι → κ → ℤ := fun x i j =>
    A i j * ((x j).val : ℤ) - min (A i j) 0 * H
  have hterm : ∀ x i j, 0 ≤ t x i j ∧ t x i j ≤ (B : ℤ) * H := by
    intro x i j
    have hx0 : (0 : ℤ) ≤ ((x j).val : ℤ) := Int.natCast_nonneg _
    have hxH : ((x j).val : ℤ) ≤ H := by
      have := (x j).isLt
      omega
    have hab := abs_le.mp (hA i j)
    simp only [t]
    rcases le_total 0 (A i j) with h | h
    · rw [min_eq_right h]
      constructor
      · nlinarith
      · nlinarith [mul_nonneg (sub_nonneg.mpr hab.2) hx0, mul_nonneg hB0 (sub_nonneg.mpr hxH)]
    · rw [min_eq_left h]
      constructor
      · nlinarith [mul_nonneg (neg_nonneg.mpr h) (sub_nonneg.mpr hxH)]
      · nlinarith [mul_nonneg (neg_nonneg.mpr h) (sub_nonneg.mpr hxH),
          mul_nonneg (neg_nonneg.mpr h) hx0, mul_nonneg (by linarith : (0 : ℤ) ≤ B + A i j) hH0]
  let s : (κ → Fin (H + 1)) → ι → ℤ := fun x i => ∑ j, t x i j
  have hs0 : ∀ x i, 0 ≤ s x i := fun x i => Finset.sum_nonneg fun j _ => (hterm x i j).1
  have hsle : ∀ x i, s x i ≤ ((Fintype.card κ * B * H : ℕ) : ℤ) := by
    intro x i
    calc s x i ≤ ∑ _j : κ, (B : ℤ) * H := Finset.sum_le_sum fun j _ => (hterm x i j).2
      _ = ((Fintype.card κ * B * H : ℕ) : ℤ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; push_cast; ring
  let f : (κ → Fin (H + 1)) → (ι → Fin (Fintype.card κ * B * H + 1)) := fun x i =>
    ⟨(s x i).toNat, Nat.lt_succ_of_le (Int.toNat_le.mpr (hsle x i))⟩
  have hc : Fintype.card (ι → Fin (Fintype.card κ * B * H + 1)) <
      Fintype.card (κ → Fin (H + 1)) := by
    simpa [Fintype.card_fun, Fintype.card_fin] using hcard
  obtain ⟨x, y, hne, hxy⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  refine ⟨fun j => ((x j).val : ℤ) - ((y j).val : ℤ), ?_, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    refine ⟨j, ?_⟩
    have : (x j).val ≠ (y j).val := Fin.val_ne_of_ne hj
    dsimp only
    omega
  · intro j
    have h1 := (x j).isLt
    have h2 := (y j).isLt
    dsimp only
    rw [abs_le]
    constructor <;> omega
  · intro i
    have hi := congrArg Fin.val (congrFun hxy i)
    simp only [f] at hi
    have hseq : s x i = s y i := by
      rw [← Int.toNat_of_nonneg (hs0 x i), ← Int.toNat_of_nonneg (hs0 y i), hi]
    simp only [s, t, Finset.sum_sub_distrib] at hseq
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith

/-- Siegel's lemma for an `M × N` integer matrix under the counting condition `(N * B * H + 1) ^ M < (H + 1) ^ N`. -/
theorem siegel_lemma_int {M N : ℕ} (A : Fin M → Fin N → ℤ) (B H : ℕ)
    (hA : ∀ i j, |A i j| ≤ (B : ℤ)) (hcard : (N * B * H + 1) ^ M < (H + 1) ^ N) :
    ∃ x : Fin N → ℤ, (∃ j, x j ≠ 0) ∧ (∀ j, |x j| ≤ (H : ℤ)) ∧
      ∀ i, ∑ j : Fin N, A i j * x j = 0 :=
  siegel_pigeonhole_int A B H hA (by simpa using hcard)

/-- Elementary height criterion: for `K ≥ 1` and `M ≤ N`, `K ^ M < (H + 1) ^ (N - M)` implies `(K * H + 1) ^ M < (H + 1) ^ N`. -/
theorem siegel_height_criterion {K H M N : ℕ} (hK : 1 ≤ K) (hMN : M ≤ N)
    (h : K ^ M < (H + 1) ^ (N - M)) : (K * H + 1) ^ M < (H + 1) ^ N := by
  calc (K * H + 1) ^ M ≤ (K * (H + 1)) ^ M := Nat.pow_le_pow_left (by nlinarith) M
    _ = K ^ M * (H + 1) ^ M := mul_pow _ _ _
    _ < (H + 1) ^ (N - M) * (H + 1) ^ M := Nat.mul_lt_mul_of_pos_right h (by positivity)
    _ = (H + 1) ^ N := by rw [← pow_add, Nat.sub_add_cancel hMN]

/-- The natural-number ceiling `(M + d - 1) / d` of `M / d` satisfies `M ≤ ((M + d - 1) / d) * d`. -/
theorem ceilDiv_mul_ge (M d : ℕ) (hd : 0 < d) : M ≤ (M + d - 1) / d * d := by
  have h1 := Nat.div_add_mod (M + d - 1) d
  have h2 := Nat.mod_lt (M + d - 1) hd
  rw [Nat.mul_comm]
  omega

/-- The height `H = (N * B) ^ M` satisfies the Siegel counting condition when `M < N` and `1 ≤ B`. -/
theorem siegel_simple_height_ok {M N B : ℕ} (hMN : M < N) (hB : 1 ≤ B) :
    (N * B * (N * B) ^ M + 1) ^ M < ((N * B) ^ M + 1) ^ N := by
  have hK : 1 ≤ N * B := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  refine siegel_height_criterion hK hMN.le ?_
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_self_pow (by omega) _)

/-- The sharp height `H = (N * B) ^ ⌈M / (N - M)⌉` satisfies the Siegel counting condition when `M < N` and `1 ≤ B`. -/
theorem siegel_sharp_height_ok {M N B : ℕ} (hMN : M < N) (hB : 1 ≤ B) :
    (N * B * (N * B) ^ ((M + (N - M) - 1) / (N - M)) + 1) ^ M <
      ((N * B) ^ ((M + (N - M) - 1) / (N - M)) + 1) ^ N := by
  have hK : 1 ≤ N * B := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  refine siegel_height_criterion hK hMN.le ?_
  set d := N - M with hd
  set e := (M + d - 1) / d
  have hd0 : 0 < d := by omega
  calc (N * B) ^ M ≤ (N * B) ^ (e * d) := Nat.pow_le_pow_right hK (ceilDiv_mul_ge M d hd0)
    _ = ((N * B) ^ e) ^ d := pow_mul _ _ _
    _ < ((N * B) ^ e + 1) ^ d := Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega)

/-- Siegel's lemma with the closed-form height `(N * B) ^ M` (no side inequality on `H`). -/
theorem siegel_lemma_explicit_height {M N : ℕ} (A : Fin M → Fin N → ℤ) {B : ℕ}
    (hMN : M < N) (hB : 1 ≤ B) (hA : ∀ i j, |A i j| ≤ (B : ℤ)) :
    ∃ x : Fin N → ℤ, (∃ j, x j ≠ 0) ∧ (∀ j, |x j| ≤ (((N * B) ^ M : ℕ) : ℤ)) ∧
      ∀ i, ∑ j : Fin N, A i j * x j = 0 :=
  siegel_lemma_int A B _ hA (siegel_simple_height_ok hMN hB)

/-- Siegel's lemma with the sharp closed-form height `(N * B) ^ ⌈M / (N - M)⌉`. -/
theorem siegel_lemma_explicit_height_sharp {M N : ℕ} (A : Fin M → Fin N → ℤ) {B : ℕ}
    (hMN : M < N) (hB : 1 ≤ B) (hA : ∀ i j, |A i j| ≤ (B : ℤ)) :
    ∃ x : Fin N → ℤ, (∃ j, x j ≠ 0) ∧
      (∀ j, |x j| ≤ (((N * B) ^ ((M + (N - M) - 1) / (N - M)) : ℕ) : ℤ)) ∧
      ∀ i, ∑ j : Fin N, A i j * x j = 0 :=
  siegel_lemma_int A B _ hA (siegel_sharp_height_ok hMN hB)

/-- O3 witness: at `M = N` the identity matrix (entries bounded by `1`) admits only the zero solution, so `M < N` cannot be weakened to `M ≤ N`. -/
theorem o3_siegel_m_lt_n_necessary (N : ℕ) :
    (∀ i j : Fin N, |(if i = j then (1 : ℤ) else 0)| ≤ ((1 : ℕ) : ℤ)) ∧
    ∀ x : Fin N → ℤ, (∀ i, ∑ j, (if i = j then (1 : ℤ) else 0) * x j = 0) → x = 0 := by
  refine ⟨fun i j => by split_ifs <;> simp, fun x hx => funext fun i => ?_⟩
  have := hx i
  simpa using this

/-- Gaussian-integer Siegel lemma: `M` equations with coefficients `a + b i` (`|a|, |b| ≤ B`) are `2 M` integer equations; under `(N * B * H + 1) ^ (2 * M) < (H + 1) ^ N` there is a nonzero integer solution with `|x j| ≤ H`, solving both the real and the complex systems. -/
theorem siegel_lemma_complex_int {M N : ℕ} (A : Fin M → Fin N → ℤ × ℤ) (B H : ℕ)
    (hA : ∀ i j, |(A i j).1| ≤ (B : ℤ) ∧ |(A i j).2| ≤ (B : ℤ))
    (hcard : (N * B * H + 1) ^ (2 * M) < (H + 1) ^ N) :
    ∃ x : Fin N → ℤ, (∃ j, x j ≠ 0) ∧ (∀ j, |x j| ≤ (H : ℤ)) ∧
      (∀ i, ∑ j, (A i j).1 * x j = 0 ∧ ∑ j, (A i j).2 * x j = 0) ∧
      ∀ i, ∑ j, (((A i j).1 : ℂ) + ((A i j).2 : ℂ) * Complex.I) * (x j : ℂ) = 0 := by
  let A' : Fin M × Bool → Fin N → ℤ := fun p j => if p.2 then (A p.1 j).2 else (A p.1 j).1
  have hA' : ∀ p j, |A' p j| ≤ (B : ℤ) := by
    rintro ⟨i, b⟩ j
    cases b
    · exact (hA i j).1
    · exact (hA i j).2
  have hc : (Fintype.card (Fin N) * B * H + 1) ^ Fintype.card (Fin M × Bool) <
      (H + 1) ^ Fintype.card (Fin N) := by
    simpa [Fintype.card_prod, Fintype.card_bool, Nat.mul_comm M 2] using hcard
  obtain ⟨x, hx0, hxH, hx⟩ := siegel_pigeonhole_int A' B H hA' hc
  have hre : ∀ i, ∑ j, (A i j).1 * x j = 0 := fun i => by simpa [A'] using hx (i, false)
  have him : ∀ i, ∑ j, (A i j).2 * x j = 0 := fun i => by simpa [A'] using hx (i, true)
  refine ⟨x, hx0, hxH, fun i => ⟨hre i, him i⟩, fun i => ?_⟩
  have h1 : (∑ j, ((A i j).1 : ℂ) * (x j : ℂ)) = 0 := by
    have := congrArg (fun t : ℤ => (t : ℂ)) (hre i); push_cast at this; exact this
  have h2 : (∑ j, ((A i j).2 : ℂ) * (x j : ℂ)) = 0 := by
    have := congrArg (fun t : ℤ => (t : ℂ)) (him i); push_cast at this; exact this
  calc ∑ j, (((A i j).1 : ℂ) + ((A i j).2 : ℂ) * Complex.I) * (x j : ℂ)
      = (∑ j, ((A i j).1 : ℂ) * (x j : ℂ)) +
          (∑ j, ((A i j).2 : ℂ) * (x j : ℂ)) * Complex.I := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = 0 := by rw [h1, h2]; ring

/-- Gaussian-integer Siegel lemma with the closed-form height `(N * B) ^ (2 * M)` for `2 * M < N` and `1 ≤ B`. -/
theorem siegel_lemma_complex_int_explicit_height {M N : ℕ} (A : Fin M → Fin N → ℤ × ℤ) {B : ℕ}
    (hMN : 2 * M < N) (hB : 1 ≤ B)
    (hA : ∀ i j, |(A i j).1| ≤ (B : ℤ) ∧ |(A i j).2| ≤ (B : ℤ)) :
    ∃ x : Fin N → ℤ, (∃ j, x j ≠ 0) ∧ (∀ j, |x j| ≤ (((N * B) ^ (2 * M) : ℕ) : ℤ)) ∧
      ∀ i, ∑ j, (((A i j).1 : ℂ) + ((A i j).2 : ℂ) * Complex.I) * (x j : ℂ) = 0 := by
  obtain ⟨x, h1, h2, -, h4⟩ :=
    siegel_lemma_complex_int A B _ hA (siegel_simple_height_ok hMN hB)
  exact ⟨x, h1, h2, h4⟩

open Polynomial in
/-- Auxiliary polynomial construction: given integer Taylor numerators `f j n` bounded by `B` for `n < K₀`, under the counting condition there are integer polynomials `P j` of degree `≤ L`, not all zero, with coefficients bounded by `H`, whose Cauchy product `∑ j, P j * f j` vanishes to order `K₀`. -/
theorem siegel_auxiliary_poly_int_coeffs {m L K₀ : ℕ} (f : Fin m → ℕ → ℤ) (B H : ℕ)
    (hf : ∀ j n, n < K₀ → |f j n| ≤ (B : ℤ))
    (hcard : (m * (L + 1) * B * H + 1) ^ K₀ < (H + 1) ^ (m * (L + 1))) :
    ∃ P : Fin m → ℤ[X], (∀ j, (P j).natDegree ≤ L) ∧ (∃ j, P j ≠ 0) ∧
      (∀ j l, |(P j).coeff l| ≤ (H : ℤ)) ∧
      ∀ n, n < K₀ → ∑ j, ∑ l ∈ Finset.range (n + 1), (P j).coeff l * f j (n - l) = 0 := by
  classical
  let A : Fin K₀ → Fin m × Fin (L + 1) → ℤ := fun n p =>
    if (p.2 : ℕ) ≤ (n : ℕ) then f p.1 (n - p.2) else 0
  have hA : ∀ n p, |A n p| ≤ (B : ℤ) := by
    rintro n ⟨j, l⟩
    simp only [A]
    split_ifs with h
    · exact hf j _ (lt_of_le_of_lt (Nat.sub_le _ _) n.isLt)
    · simp
  have hc : (Fintype.card (Fin m × Fin (L + 1)) * B * H + 1) ^ Fintype.card (Fin K₀) <
      (H + 1) ^ Fintype.card (Fin m × Fin (L + 1)) := by
    simpa [Fintype.card_prod] using hcard
  obtain ⟨x, hx0, hxH, hx⟩ := siegel_pigeonhole_int A B H hA hc
  let c : Fin m → ℕ → ℤ := fun j a => if h : a < L + 1 then x (j, ⟨a, h⟩) else 0
  let P : Fin m → ℤ[X] := fun j => ∑ a ∈ Finset.range (L + 1), C (c j a) * X ^ a
  have hc_zero : ∀ j a, L + 1 ≤ a → c j a = 0 := by
    intro j a ha
    have : ¬ a < L + 1 := by omega
    simp only [c, this, dite_false]
  have hcoeff : ∀ j n, (P j).coeff n = c j n := by
    intro j n
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · simp only [Finset.mem_range] at h
      exact (hc_zero j n (by omega)).symm
  have hcl : ∀ j (l : Fin (L + 1)), c j l = x (j, l) := by
    intro j l
    have : (l : ℕ) < L + 1 := l.isLt
    simp only [c, this, dite_true]
  refine ⟨P, fun j => ?_, ?_, fun j l => ?_, fun n hn => ?_⟩
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [hcoeff]
    exact hc_zero j N (by exact_mod_cast hN)
  · obtain ⟨⟨j, l⟩, hjl⟩ := hx0
    refine ⟨j, fun hP => hjl ?_⟩
    have := hcoeff j l
    rw [hP, Polynomial.coeff_zero, hcl] at this
    exact this.symm
  · rw [hcoeff]
    simp only [c]
    split_ifs
    · exact hxH _
    · simp
  · have hrow := hx ⟨n, hn⟩
    rw [Fintype.sum_prod_type] at hrow
    rw [← hrow]
    refine Finset.sum_congr rfl fun j _ => ?_
    let g : ℕ → ℤ := fun a => (if a ≤ n then f j (n - a) else 0) * c j a
    have hL : ∑ l : Fin (L + 1), A ⟨n, hn⟩ (j, l) * x (j, l) = ∑ a ∈ Finset.range (L + 1), g a := by
      rw [← Fin.sum_univ_eq_sum_range g (L + 1)]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [A, g, hcl]
    have hR : ∑ a ∈ Finset.range (n + 1), (P j).coeff a * f j (n - a) =
        ∑ a ∈ Finset.range (n + 1), g a := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      simp [g, hcoeff, this, mul_comm]
    have hbig : ∀ S, n + 1 ≤ S → L + 1 ≤ S →
        (∑ a ∈ Finset.range (L + 1), g a = ∑ a ∈ Finset.range S, g a) ∧
        (∑ a ∈ Finset.range (n + 1), g a = ∑ a ∈ Finset.range S, g a) := by
      intro S h1 h2
      constructor
      · refine Finset.sum_subset (Finset.range_subset_range.mpr h2) fun a _ ha => ?_
        simp only [Finset.mem_range, not_lt] at ha
        simp [g, hc_zero j a ha]
      · refine Finset.sum_subset (Finset.range_subset_range.mpr h1) fun a _ ha => ?_
        simp only [Finset.mem_range, not_lt] at ha
        simp [g, show ¬ a ≤ n by omega]
    obtain ⟨hb1, hb2⟩ := hbig (n + L + 2) (by omega) (by omega)
    rw [hR, hL, hb1, hb2]

open Polynomial in
/-- Auxiliary polynomial construction with the closed-form height `(m * (L + 1) * B) ^ K₀` for `K₀ < m * (L + 1)` and `1 ≤ B`. -/
theorem siegel_auxiliary_poly_int_coeffs_explicit {m L K₀ : ℕ} (f : Fin m → ℕ → ℤ) {B : ℕ}
    (hK : K₀ < m * (L + 1)) (hB : 1 ≤ B) (hf : ∀ j n, n < K₀ → |f j n| ≤ (B : ℤ)) :
    ∃ P : Fin m → ℤ[X], (∀ j, (P j).natDegree ≤ L) ∧ (∃ j, P j ≠ 0) ∧
      (∀ j l, |(P j).coeff l| ≤ (((m * (L + 1) * B) ^ K₀ : ℕ) : ℤ)) ∧
      ∀ n, n < K₀ → ∑ j, ∑ l ∈ Finset.range (n + 1), (P j).coeff l * f j (n - l) = 0 :=
  siegel_auxiliary_poly_int_coeffs f B _ hf (siegel_simple_height_ok hK hB)

/-- The jet-vanishing sum is the Cauchy-product coefficient over `Finset.antidiagonal n`. -/
theorem siegel_auxiliary_poly_antidiagonal {m : ℕ} (P : Fin m → Polynomial ℤ)
    (f : Fin m → ℕ → ℤ) (n : ℕ) :
    ∑ j, ∑ p ∈ Finset.antidiagonal n, (P j).coeff p.1 * f j p.2 =
      ∑ j, ∑ l ∈ Finset.range (n + 1), (P j).coeff l * f j (n - l) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (P j).coeff a * f j b) n


/-! ## Part 2: Jensen sub-mean-value and jet-deflated circle-average bounds -/

/-- Jensen sub-mean-value inequality at the centre: `log ‖G 0‖ ≤ circleAverage (log ‖G ·‖) 0 R` for `G` analytic on a neighbourhood of `closedBall 0 R` with `G 0 ≠ 0`. -/
theorem log_norm_le_circleAverage_log_norm {G : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hG : AnalyticOnNhd ℂ G (closedBall (0 : ℂ) R)) (h0 : G 0 ≠ 0) :
    Real.log ‖G 0‖ ≤ Real.circleAverage (fun z => Real.log ‖G z‖) 0 R := by
  have hG' : AnalyticOnNhd ℂ G (closedBall (0 : ℂ) |R|) := by rwa [abs_of_pos hR]
  rw [hG'.circleAverage_log_norm h0]
  refine le_add_of_nonneg_left (finsum_nonneg fun u => ?_)
  by_cases hu : u ∈ closedBall (0 : ℂ) |R|
  · by_cases hu0 : u = 0
    · subst hu0; simp
    · refine mul_nonneg (by exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hG' u) (Real.log_nonneg ?_)
      have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have hle : ‖u‖ ≤ R := by simpa [abs_of_pos hR] using hu
      rw [zero_sub, norm_neg, ← div_eq_mul_inv, one_le_div hn]
      exact hle
  · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
    simp

/-- Exponential form `‖G 0‖ ≤ exp (circleAverage (log ‖G ·‖) 0 R)`, with no hypothesis on `G 0`. -/
theorem norm_le_exp_circleAverage_log_norm {G : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hG : AnalyticOnNhd ℂ G (closedBall (0 : ℂ) R)) :
    ‖G 0‖ ≤ Real.exp (Real.circleAverage (fun z => Real.log ‖G z‖) 0 R) := by
  by_cases h0 : G 0 = 0
  · rw [h0, norm_zero]; exact (Real.exp_pos _).le
  · calc ‖G 0‖ = Real.exp (Real.log ‖G 0‖) := (Real.exp_log (norm_pos_iff.mpr h0)).symm
      _ ≤ _ := Real.exp_le_exp.mpr (log_norm_le_circleAverage_log_norm hR hG h0)

/-- For `G` only `DiffContOnCl` on `ball 0 R`, the sub-mean-value bound holds on every circle of radius `0 < r < R`. -/
theorem norm_le_exp_circleAverage_of_diffContOnCl {G : ℂ → ℂ} {R r : ℝ}
    (hG : DiffContOnCl ℂ G (ball (0 : ℂ) R)) (hr : 0 < r) (hrR : r < R) :
    ‖G 0‖ ≤ Real.exp (Real.circleAverage (fun z => Real.log ‖G z‖) 0 r) := by
  refine norm_le_exp_circleAverage_log_norm hr fun z hz => ?_
  have hzR : z ∈ ball (0 : ℂ) R := by
    rw [mem_closedBall] at hz; rw [mem_ball]; linarith
  exact hG.differentiableOn.analyticAt (isOpen_ball.mem_nhds hzR)

/-- Global jet factorization on a closed disc: if `iteratedDeriv n G 0 = 0` for `n < K`, then `G z = z ^ K * H z` with `H` analytic on a neighbourhood of `closedBall 0 R` and `iteratedDeriv K G 0 = K! * H 0`. -/
theorem analyticOnNhd_pow_factor {G : ℂ → ℂ} {R : ℝ} {K : ℕ} (hR : 0 ≤ R)
    (hG : AnalyticOnNhd ℂ G (closedBall (0 : ℂ) R))
    (hvan : ∀ n : ℕ, n < K → iteratedDeriv n G 0 = 0) :
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H (closedBall (0 : ℂ) R) ∧ (∀ z, G z = z ^ K * H z) ∧
      iteratedDeriv K G 0 = (K.factorial : ℂ) * H 0 := by
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) R := mem_closedBall_self hR
  obtain ⟨H, hH0, hGH, hder⟩ :=
    PiTower.HolonomyPullbackEngine.analyticAt_eq_pow_mul_of_iteratedDeriv_eq_zero (hG 0 h0) hvan
  refine ⟨H, fun w hw => ?_, hGH, hder⟩
  by_cases hw0 : w = 0
  · subst hw0; exact hH0
  · have hloc : (fun u => G u / u ^ K) =ᶠ[nhds w] H := by
      filter_upwards [eventually_ne_nhds hw0] with u hu
      rw [hGH u, mul_div_cancel_left₀ _ (pow_ne_zero K hu)]
    exact ((hG w hw).div (analyticAt_id.pow K) (pow_ne_zero K hw0)).congr hloc

/-- Jet-deflated circle-average bound: if `G` vanishes to order `K₀` at `0`, then `‖iteratedDeriv K₀ G 0 / K₀!‖ ≤ R ^ (-K₀) * exp (circleAverage (log ‖G ·‖) 0 R)`. -/
theorem subharmonic_jet_vanishing_bound {G : ℂ → ℂ} {R : ℝ} {K₀ : ℕ} (hR : 0 < R)
    (hG : AnalyticOnNhd ℂ G (closedBall (0 : ℂ) R))
    (hvan : ∀ n : ℕ, n < K₀ → iteratedDeriv n G 0 = 0) :
    ‖iteratedDeriv K₀ G 0 / (K₀.factorial : ℂ)‖ ≤
      R ^ (-(K₀ : ℤ)) * Real.exp (Real.circleAverage (fun z => Real.log ‖G z‖) 0 R) := by
  obtain ⟨H, hH, hGH, hder⟩ := analyticOnNhd_pow_factor hR.le hG hvan
  have hfac : (K₀.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K₀)
  have hcoef : iteratedDeriv K₀ G 0 / (K₀.factorial : ℂ) = H 0 := by
    rw [hder, mul_div_cancel_left₀ _ hfac]
  let H₁ : ℂ → ℂ := fun z => (R : ℂ) ^ K₀ * H z
  have hH₁ : AnalyticOnNhd ℂ H₁ (closedBall (0 : ℂ) R) := fun z hz =>
    analyticAt_const.mul (hH z hz)
  have hsph : Set.EqOn (fun z => Real.log ‖G z‖) (fun z => Real.log ‖H₁ z‖)
      (sphere (0 : ℂ) |R|) := by
    intro z hz
    have hzR : ‖z‖ = R := by simpa [abs_of_pos hR] using hz
    simp only [H₁, hGH z, norm_mul, norm_pow, hzR, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hR]
  rw [Real.circleAverage_congr_sphere hsph, hcoef]
  have hb := norm_le_exp_circleAverage_log_norm hR hH₁
  have hRK : (0 : ℝ) < R ^ K₀ := pow_pos hR K₀
  have hH₁0 : ‖H₁ 0‖ = R ^ K₀ * ‖H 0‖ := by
    simp only [H₁, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  rw [hH₁0] at hb
  rw [zpow_neg, zpow_natCast, inv_mul_eq_div, le_div_iff₀ hRK, mul_comm]
  exact hb

/-- Circle average of `log ‖ψ‖` for a map with a simple zero at `0` and no other zero in `closedBall 0 R`: it equals `log R + log ‖deriv ψ 0‖`. -/
theorem circleAverage_log_norm_simple_zero {ψ : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hψ : AnalyticOnNhd ℂ ψ (closedBall (0 : ℂ) R)) (h0 : ψ 0 = 0) (h1 : deriv ψ 0 ≠ 0)
    (hzero : ∀ z ∈ closedBall (0 : ℂ) R, ψ z = 0 → z = 0) :
    Real.circleAverage (fun z => Real.log ‖ψ z‖) 0 R = Real.log R + Real.log ‖deriv ψ 0‖ := by
  have hvan : ∀ n : ℕ, n < 1 → iteratedDeriv n ψ 0 = 0 := by
    intro n hn
    obtain rfl : n = 0 := by omega
    simpa using h0
  obtain ⟨H, hH, hGH, hder⟩ := analyticOnNhd_pow_factor hR.le hψ hvan
  simp only [pow_one, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, one_mul] at hGH hder
  have hHne : ∀ u ∈ closedBall (0 : ℂ) |R|, (R : ℂ) * H u ≠ 0 := by
    intro u hu
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') fun hHu => ?_
    rw [abs_of_pos hR] at hu
    by_cases hu0 : u = 0
    · subst hu0; exact h1 (hder.trans hHu)
    · exact hu0 (hzero u hu (by rw [hGH u, hHu, mul_zero]))
  have hH₁ : AnalyticOnNhd ℂ (fun z => (R : ℂ) * H z) (closedBall (0 : ℂ) |R|) := by
    rw [abs_of_pos hR]; exact fun z hz => analyticAt_const.mul (hH z hz)
  have hsph : Set.EqOn (fun z => Real.log ‖ψ z‖) (fun z => Real.log ‖(R : ℂ) * H z‖)
      (sphere (0 : ℂ) |R|) := by
    intro z hz
    have hzR : ‖z‖ = R := by simpa [abs_of_pos hR] using hz
    simp only [hGH z, norm_mul, hzR, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  rw [Real.circleAverage_congr_sphere hsph, hH₁.circleAverage_log_norm_of_ne_zero hHne,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, ← hder,
    Real.log_mul hR.ne' (norm_ne_zero_iff.mpr h1)]

/-- Normalized case `ψ 0 = 0`, `deriv ψ 0 = 1`, no other zero in `closedBall 0 R`: `circleAverage (log ‖ψ ·‖) 0 R = log R`. -/
theorem circleAverage_log_norm_univalent_zero_free {ψ : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hψ : AnalyticOnNhd ℂ ψ (closedBall (0 : ℂ) R)) (h0 : ψ 0 = 0) (h1 : deriv ψ 0 = 1)
    (hzero : ∀ z ∈ closedBall (0 : ℂ) R, ψ z = 0 → z = 0) :
    Real.circleAverage (fun z => Real.log ‖ψ z‖) 0 R = Real.log R := by
  rw [circleAverage_log_norm_simple_zero hR hψ h0 (by rw [h1]; exact one_ne_zero) hzero, h1,
    norm_one, Real.log_one, add_zero]

/-- The O3 witness map `ψ(z) = z * (1 - 2 z / R)`. -/
noncomputable def o3JensenWitness (R : ℝ) : ℂ → ℂ := fun z => z * (1 - 2 * z / (R : ℂ))

/-- O3 witness: `ψ z = z * (1 - 2 z / R)` is normalized at `0` but has an extra zero `R / 2` in the disc, and its circle average is `log R + log 2 > log R`, so the zero-freeness hypothesis cannot be dropped. -/
theorem o3_jensen_zero_free_needed {R : ℝ} (hR : 0 < R) :
    AnalyticOnNhd ℂ (o3JensenWitness R) (closedBall (0 : ℂ) R) ∧
    o3JensenWitness R 0 = 0 ∧ deriv (o3JensenWitness R) 0 = 1 ∧
    ((R : ℂ) / 2) ∈ ball (0 : ℂ) R ∧ ((R : ℂ) / 2) ≠ 0 ∧ o3JensenWitness R ((R : ℂ) / 2) = 0 ∧
    Real.circleAverage (fun z => Real.log ‖o3JensenWitness R z‖) 0 R =
      Real.log R + Real.log 2 ∧
    Real.log R < Real.circleAverage (fun z => Real.log ‖o3JensenWitness R z‖) 0 R := by
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have havg : Real.circleAverage (fun z => Real.log ‖o3JensenWitness R z‖) 0 R =
      Real.log R + Real.log 2 := by
    have hsph : Set.EqOn (fun z => Real.log ‖o3JensenWitness R z‖)
        (fun z => Real.log 2 + Real.log ‖z - ((R : ℂ) / 2)‖) (sphere (0 : ℂ) |R|) := by
      intro z hz
      have hzR : ‖z‖ = R := by simpa [abs_of_pos hR] using hz
      have hfac : o3JensenWitness R z = (-2 * (z / (R : ℂ))) * (z - (R : ℂ) / 2) := by
        simp only [o3JensenWitness]; field_simp; ring
      have hne : z - (R : ℂ) / 2 ≠ 0 := by
        intro h
        have : z = (R : ℂ) / 2 := sub_eq_zero.mp h
        rw [this, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR] at hzR
        simp at hzR
        linarith
      have hn2 : ‖-2 * (z / (R : ℂ))‖ = 2 := by
        rw [norm_mul, norm_neg, norm_div, hzR, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hR, div_self hR.ne']
        simp
      simp only [hfac, norm_mul, hn2]
      exact Real.log_mul two_ne_zero (norm_ne_zero_iff.mpr hne)
    rw [Real.circleAverage_congr_sphere hsph,
      Real.circleAverage_fun_add (circleIntegrable_const _ _ _)
        (circleIntegrable_log_norm_sub_const _),
      Real.circleAverage_const, circleAverage_log_norm_sub_const_of_mem_closedBall]
    · ring
    · rw [mem_closedBall, dist_zero_right, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hR]
      simp; linarith
  refine ⟨fun z _ => ?_, by simp [o3JensenWitness], ?_, ?_, ?_, ?_, havg, ?_⟩
  · show AnalyticAt ℂ (fun z => z * (1 - 2 * z / (R : ℂ))) z
    fun_prop
  · have hd : HasDerivAt (o3JensenWitness R) (1 * (1 - 2 * 0 / (R : ℂ)) + 0 * (0 - 2 * 1 / R)) 0 :=
      (hasDerivAt_id (0 : ℂ)).mul ((hasDerivAt_const _ _).sub
        (((hasDerivAt_id (0 : ℂ)).const_mul 2).div_const _))
    simpa using hd.deriv
  · rw [mem_ball, dist_zero_right, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    simp; linarith
  · exact div_ne_zero hRc two_ne_zero
  · simp only [o3JensenWitness]; field_simp; ring
  · rw [havg]; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

end PiTower.SiegelAndSubharmonicBounds
