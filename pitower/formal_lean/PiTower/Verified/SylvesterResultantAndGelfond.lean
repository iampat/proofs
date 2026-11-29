import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.NumberTheory.MahlerMeasure
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import PiTower.Verified.HadamardDeterminantBound

/-!
# Sylvester Resultant Bounds, Adjugate Elimination, & Gel'fond's Algebraic-Approximation Criterion
(`PiTower.Verified.SylvesterResultantAndGelfond`)

Unconditional Lean 4 formalization of quantitative Sylvester resultant inequalities, adjugate
Bézout evaluation-transfer elimination, Gel'fond's primary-factor extraction inequality, and
Gel'fond's classical algebraic-approximation criterion (`IsAlgebraic ℚ ω`) for both irreducible
and arbitrary nonzero integer polynomial sequences, together with O3 hypothesis-necessity
witnesses.

## O5 Novelty & Prior-Art Accounting (Dated Check: `2026-11-29`)
- **Mathlib `v4.36.0` already provides:**
  - `Mathlib.RingTheory.Polynomial.Resultant.Basic` (`Polynomial.sylvester`, `Polynomial.resultant`,
    `Polynomial.adjSylvester`, `Polynomial.exists_mul_add_mul_eq_C_resultant`,
    `Polynomial.resultant_eq_zero_iff`, `Polynomial.discr_of_degree_eq_two`);
  - `Mathlib.Analysis.Polynomial.MahlerMeasure` and `Mathlib.NumberTheory.MahlerMeasure`
    (`Polynomial.mahlerMeasure`, `Polynomial.mahlerMeasure_mul`, Landau's inequality
    `Polynomial.mahlerMeasure_le_sqrt_sum_sq_norm_coeff`, Mignotte's coefficient bound
    `Polynomial.norm_coeff_le_choose_mul_mahlerMeasure`, and `Polynomial.one_le_mahlerMeasure_of_ne_zero`);
  - `Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber` (`liouvilleNumber`,
    `transcendental_liouvilleNumber`).
- **What is new in `PiTower/Verified/` (O5 tag: `first formalization` in Lean 4 / Mathlib for
  Gel'fond's criterion & Hadamard resultant evaluation transfer; `routine` for the auxiliary
  algebraic bridges):**
  1. Explicit adjugate Bézout polynomials (`sylvesterBezoutA`, `sylvesterBezoutB`) with exact
     coefficient extraction and integer/rational coprime non-vanishing bridges built directly on
     Mathlib's canonical `Polynomial.sylvester` and `Polynomial.resultant`.
  2. Sharp `ℓ₂` and `ℓ_∞` Hadamard resultant upper bounds (`norm_resultant_le_l2`,
     `norm_resultant_le_supNorm`) and column-replacement Hadamard cofactor bounds on the adjugate
     entries (`norm_sylvester_adjugate_left_le`, `norm_sylvester_adjugate_right_le`), yielding the
     explicit evaluation-transfer inequality (`norm_resultant_le_eval`) and Two-Polynomial
     Elimination Theorem (`two_poly_elimination_not_isCoprime`).
  3. Mahler-size `polySizeInt P = deg P + log M(P)` (`polyL2Int_le_exp_polySizeInt`), the
     coprime evaluation lower bound (`coprime_max_eval_ge_exp_neg_polySize`), and Gel'fond's
     unconditional Primary-Factor Extraction Inequality (`gelfond_primary_factor_extraction`).
  4. **Gel'fond's Criterion (1949)** proving `IsAlgebraic ℚ ω` for:
     - irreducible sequences (`gelfond_criterion_irreducible`),
     - **arbitrary nonzero integer polynomial sequences** in Mahler-size form
       (`gelfond_criterion_mahler`) and naive coefficient-height form (`gelfond_criterion` and
       `gelfond_criterion_eventually`).
  5. Concrete quadratic resultant/discriminant checks and O3 necessity witnesses proving that
     neither the quadratic exponent `σ_N ^ 2` (linear `c * σ_N` fails for every `c > 0` via
     pigeonhole, and for irreducible degree-1 polynomials via Dirichlet) nor the bounded step-growth
     hypothesis `σ (N + 1) ≤ C * σ N` (super-Liouville `∑ 2^(-2^(3^i))` beats `exp(-K * σ_N^2)`
     for every `K > 0`) nor coprimality can be dropped.
-/

namespace PiTower.SylvesterResultantAndGelfond

open scoped Polynomial Matrix
open Polynomial Complex Filter Finset
open PiTower.HadamardDeterminantBound

/-! ## Section 1: Explicit Adjugate Bézout Elimination & Integer/Rational Resultant Bridges -/

section BezoutElimination

variable {R : Type*} [CommRing R]

/-- Explicit Bézout multiplier `A` (of degree `< n`) for `f` in `A * f + B * g = C (Res(f, g))`,
whose `j`-th coefficient is entry `(m + j, 0)` of `(f.sylvester g m n).adjugate`. -/
noncomputable def sylvesterBezoutA (f g : R[X]) (m n : ℕ) (hmn : 0 < m + n) : R[X] :=
  ∑ j : Fin n,
    C ((f.sylvester g m n).adjugate (Fin.natAdd m j) ⟨0, hmn⟩) * X ^ (j : ℕ)

/-- Explicit Bézout multiplier `B` (of degree `< m`) for `g` in `A * f + B * g = C (Res(f, g))`,
whose `j`-th coefficient is entry `(j, 0)` of `(f.sylvester g m n).adjugate`. -/
noncomputable def sylvesterBezoutB (f g : R[X]) (m n : ℕ) (hmn : 0 < m + n) : R[X] :=
  ∑ j : Fin m,
    C ((f.sylvester g m n).adjugate (Fin.castAdd n j) ⟨0, hmn⟩) * X ^ (j : ℕ)

theorem coeff_sylvesterBezoutA (f g : R[X]) (m n : ℕ) (hmn : 0 < m + n) (k : ℕ) :
    (sylvesterBezoutA f g m n hmn).coeff k =
      if hk : k < n then (f.sylvester g m n).adjugate (Fin.natAdd m ⟨k, hk⟩) ⟨0, hmn⟩ else 0 := by
  classical
  have hsum : (sylvesterBezoutA f g m n hmn).coeff k =
      ∑ j : Fin n, (C ((f.sylvester g m n).adjugate (Fin.natAdd m j) ⟨0, hmn⟩) * X ^ (j : ℕ)).coeff k :=
    map_sum (Polynomial.lcoeff R k) _ _
  rw [hsum]
  simp_rw [coeff_C_mul_X_pow]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro b _ hb
      have hne : k ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun b _ => ?_
    have hne : k ≠ (b : ℕ) := fun h => hk (h ▸ b.isLt)
    simp [hne]

theorem coeff_sylvesterBezoutB (f g : R[X]) (m n : ℕ) (hmn : 0 < m + n) (k : ℕ) :
    (sylvesterBezoutB f g m n hmn).coeff k =
      if hk : k < m then (f.sylvester g m n).adjugate (Fin.castAdd n ⟨k, hk⟩) ⟨0, hmn⟩ else 0 := by
  classical
  have hsum : (sylvesterBezoutB f g m n hmn).coeff k =
      ∑ j : Fin m, (C ((f.sylvester g m n).adjugate (Fin.castAdd n j) ⟨0, hmn⟩) * X ^ (j : ℕ)).coeff k :=
    map_sum (Polynomial.lcoeff R k) _ _
  rw [hsum]
  simp_rw [coeff_C_mul_X_pow]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro b _ hb
      have hne : k ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun b _ => ?_
    have hne : k ≠ (b : ℕ) := fun h => hk (h ▸ b.isLt)
    simp [hne]

theorem degree_sylvesterBezoutA_lt (f g : R[X]) (m n : ℕ) (hmn : 0 < m + n) :
    (sylvesterBezoutA f g m n hmn).degree < (n : WithBot ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro k hk
  rw [coeff_sylvesterBezoutA, dite_eq_right (not_lt.mpr hk)]

theorem degree_sylvesterBezoutB_lt (f g : R[X]) (m n : ℕ) (hmn : 0 < m + n) :
    (sylvesterBezoutB f g m n hmn).degree < (m : WithBot ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro k hk
  rw [coeff_sylvesterBezoutB, dite_eq_right (not_lt.mpr hk)]

theorem natDegree_sylvesterBezoutA_lt (f g : R[X]) (m n : ℕ) (hn : 0 < n) :
    (sylvesterBezoutA f g m n (by omega)).natDegree < n := by
  by_cases h0 : sylvesterBezoutA f g m n (by omega) = 0
  · simp [h0, hn]
  · exact Polynomial.natDegree_lt_iff_degree_lt h0 |>.mpr (degree_sylvesterBezoutA_lt f g m n _)

theorem natDegree_sylvesterBezoutB_lt (f g : R[X]) (m n : ℕ) (hm : 0 < m) :
    (sylvesterBezoutB f g m n (by omega)).natDegree < m := by
  by_cases h0 : sylvesterBezoutB f g m n (by omega) = 0
  · simp [h0, hm]
  · exact Polynomial.natDegree_lt_iff_degree_lt h0 |>.mpr (degree_sylvesterBezoutB_lt f g m n _)

/-- **Explicit Sylvester Bézout / Cramer Elimination Identity over any `[CommRing R]`:**
for `f.natDegree ≤ m`, `g.natDegree ≤ n`, and `0 < m + n`,
`sylvesterBezoutA f g m n hmn * f + sylvesterBezoutB f g m n hmn * g = C (f.resultant g m n)`. -/
theorem sylvester_bezout (f g : R[X]) {m n : ℕ} (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n)
    (hmn : 0 < m + n) :
    sylvesterBezoutA f g m n hmn * f + sylvesterBezoutB f g m n hmn * g =
      C (f.resultant g m n) := by
  ext k
  by_cases hk : k < m + n
  · let i : Fin (m + n) := ⟨k, hk⟩
    let z0 : Fin (m + n) := ⟨0, hmn⟩
    have hmul_A : (sylvesterBezoutA f g m n hmn * f).coeff k =
        ∑ j : Fin n, (f.sylvester g m n) i (Fin.natAdd m j) *
          (f.sylvester g m n).adjugate (Fin.natAdd m j) z0 := by
      rw [sylvesterBezoutA, Finset.sum_mul]
      trans ∑ j : Fin n,
          (C ((f.sylvester g m n).adjugate (Fin.natAdd m j) ⟨0, hmn⟩) * X ^ (j : ℕ) * f).coeff k
      · exact map_sum (Polynomial.lcoeff R k) _ _
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, coeff_C_mul, mul_comm (X ^ (j : ℕ)), coeff_mul_X_pow', mul_comm]
      congr 1
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc, i]
      split_ifs with h1 h2 h3
      · rfl
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      · exfalso; exact h1 h3.1
      · rfl
    have hmul_B : (sylvesterBezoutB f g m n hmn * g).coeff k =
        ∑ j : Fin m, (f.sylvester g m n) i (Fin.castAdd n j) *
          (f.sylvester g m n).adjugate (Fin.castAdd n j) z0 := by
      rw [sylvesterBezoutB, Finset.sum_mul]
      trans ∑ j : Fin m,
          (C ((f.sylvester g m n).adjugate (Fin.castAdd n j) ⟨0, hmn⟩) * X ^ (j : ℕ) * g).coeff k
      · exact map_sum (Polynomial.lcoeff R k) _ _
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, coeff_C_mul, mul_comm (X ^ (j : ℕ)), coeff_mul_X_pow', mul_comm]
      congr 1
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc, i]
      split_ifs with h1 h2 h3
      · rfl
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      · exfalso; exact h1 h3.1
      · rfl
    have hsum : (sylvesterBezoutA f g m n hmn * f + sylvesterBezoutB f g m n hmn * g).coeff k =
        ((f.sylvester g m n) * (f.sylvester g m n).adjugate) i z0 := by
      rw [coeff_add, hmul_A, hmul_B, add_comm, Matrix.mul_apply, Fin.sum_univ_add]
    rw [hsum, Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, coeff_C]
    by_cases hk0 : k = 0
    · subst hk0
      have hi0 : i = z0 := Fin.ext rfl
      simp [hi0, Polynomial.resultant]
    · have hi0 : i ≠ z0 := fun h => hk0 (congrArg Fin.val h)
      simp [hi0, hk0]
  · have hdegA : (sylvesterBezoutA f g m n hmn * f).degree < ((m + n : ℕ) : WithBot ℕ) := by
      by_cases hf0 : f = 0
      · simp [hf0]
      · refine (Polynomial.degree_mul_le _ _).trans_lt ?_
        have h1 := degree_sylvesterBezoutA_lt f g m n hmn
        have h2 : f.degree ≤ (m : WithBot ℕ) := Polynomial.degree_le_of_natDegree_le hf
        have h3 := WithBot.add_lt_add_of_lt_of_le (by simp [hf0]) h1 h2
        simpa [add_comm] using h3
    have hdegB : (sylvesterBezoutB f g m n hmn * g).degree < ((m + n : ℕ) : WithBot ℕ) := by
      by_cases hg0 : g = 0
      · simp [hg0]
      · refine (Polynomial.degree_mul_le _ _).trans_lt ?_
        have h1 := degree_sylvesterBezoutB_lt f g m n hmn
        have h2 : g.degree ≤ (n : WithBot ℕ) := Polynomial.degree_le_of_natDegree_le hg
        have h3 := WithBot.add_lt_add_of_lt_of_le (by simp [hg0]) h1 h2
        simpa using h3
    have hk_ge : m + n ≤ k := not_lt.mp hk
    have hcA : (sylvesterBezoutA f g m n hmn * f).coeff k = 0 :=
      (Polynomial.degree_lt_iff_coeff_zero _ _).mp hdegA k hk_ge
    have hcB : (sylvesterBezoutB f g m n hmn * g).coeff k = 0 :=
      (Polynomial.degree_lt_iff_coeff_zero _ _).mp hdegB k hk_ge
    rw [coeff_add, hcA, hcB, add_zero, coeff_C, ite_eq_right (by omega)]

theorem sylvesterBezoutA_map {S : Type*} [CommRing S] (φ : R →+* S) (f g : R[X])
    (m n : ℕ) (hmn : 0 < m + n) :
    (sylvesterBezoutA f g m n hmn).map φ = sylvesterBezoutA (f.map φ) (g.map φ) m n hmn := by
  simp only [sylvesterBezoutA, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.sylvester_map_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← RingHom.map_adjugate φ]
  rfl

theorem sylvesterBezoutB_map {S : Type*} [CommRing S] (φ : R →+* S) (f g : R[X])
    (m n : ℕ) (hmn : 0 < m + n) :
    (sylvesterBezoutB f g m n hmn).map φ = sylvesterBezoutB (f.map φ) (g.map φ) m n hmn := by
  simp only [sylvesterBezoutB, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.sylvester_map_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← RingHom.map_adjugate φ]
  rfl

end BezoutElimination

/-- Over `ℤ`, `f.resultant g = 0` iff at least one of `f, g` is nonzero and their images in `ℚ[X]`
are not coprime. -/
theorem resultant_int_eq_zero_iff (f g : ℤ[X]) :
    f.resultant g = 0 ↔
      (f ≠ 0 ∨ g ≠ 0) ∧ ¬ IsCoprime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ)) := by
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have hmap : ((f.resultant g : ℤ) : ℚ) =
      (f.map (Int.castRingHom ℚ)).resultant (g.map (Int.castRingHom ℚ)) := by
    have hdegf : (f.map (Int.castRingHom ℚ)).natDegree = f.natDegree :=
      Polynomial.natDegree_map_eq_of_injective hinj f
    have hdegg : (g.map (Int.castRingHom ℚ)).natDegree = g.natDegree :=
      Polynomial.natDegree_map_eq_of_injective hinj g
    rw [hdegf, hdegg]
    simp
  rw [← Int.cast_eq_zero (α := ℚ), hmap, Polynomial.resultant_eq_zero_iff]
  simp only [ne_eq, Polynomial.map_eq_zero_iff hinj]

/-- Coprime integer polynomials (over `ℚ[X]`) have nonzero integer resultant. -/
theorem resultant_int_ne_zero_of_isCoprime {f g : ℤ[X]}
    (hcop : IsCoprime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ))) :
    f.resultant g ≠ 0 := by
  intro h0
  exact ((resultant_int_eq_zero_iff f g).mp h0).2 hcop

/-- Coprime integer polynomials (over `ℚ[X]`) satisfy `1 ≤ ‖((f.resultant g : ℤ) : ℂ)‖`. -/
theorem one_le_norm_resultant_int_of_isCoprime {f g : ℤ[X]}
    (hcop : IsCoprime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ))) :
    (1 : ℝ) ≤ ‖((f.resultant g : ℤ) : ℂ)‖ := by
  have hne := resultant_int_ne_zero_of_isCoprime hcop
  have h1 : (1 : ℤ) ≤ |f.resultant g| := Int.one_le_abs hne
  rw [Complex.norm_intCast]
  exact_mod_cast h1

/-- If `f.resultant g` for `f, g : ℤ[X]` has complex norm `< 1`, then `f.resultant g = 0` and
`f, g` are not coprime in `ℚ[X]`. -/
theorem not_isCoprime_of_norm_resultant_int_lt_one {f g : ℤ[X]}
    (hlt : ‖((f.resultant g : ℤ) : ℂ)‖ < 1) :
    f.resultant g = 0 ∧ ¬ IsCoprime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ)) := by
  have h0 : f.resultant g = 0 := by
    by_contra hz
    have h1 : (1 : ℝ) ≤ ‖((f.resultant g : ℤ) : ℂ)‖ := by
      rw [Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs hz
    linarith
  exact ⟨h0, ((resultant_int_eq_zero_iff f g).mp h0).2⟩

/-! ## Section 2: Hadamard Resultant Bound & Cofactor Evaluation Transfer Inequality -/

/-- Squared `ℓ₂` coefficient norm of a complex polynomial up to degree `d`. -/
noncomputable def polyL2Sq (p : ℂ[X]) (d : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (d + 1), ‖p.coeff k‖ ^ 2

/-- `ℓ₂` coefficient norm of a complex polynomial up to degree `d`. -/
noncomputable def polyL2 (p : ℂ[X]) (d : ℕ) : ℝ :=
  Real.sqrt (polyL2Sq p d)

theorem polyL2Sq_nonneg (p : ℂ[X]) (d : ℕ) : 0 ≤ polyL2Sq p d :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem polyL2_nonneg (p : ℂ[X]) (d : ℕ) : 0 ≤ polyL2 p d :=
  Real.sqrt_nonneg _

theorem polyL2_sq (p : ℂ[X]) (d : ℕ) : polyL2 p d ^ 2 = polyL2Sq p d :=
  Real.sq_sqrt (polyL2Sq_nonneg p d)

theorem polyL2Sq_le_natDegree_add_one_mul_supNorm_sq (p : ℂ[X]) (d : ℕ) :
    polyL2Sq p d ≤ ((d : ℝ) + 1) * p.supNorm ^ 2 := by
  calc polyL2Sq p d = ∑ k ∈ Finset.range (d + 1), ‖p.coeff k‖ ^ 2 := rfl
    _ ≤ ∑ _k ∈ Finset.range (d + 1), p.supNorm ^ 2 :=
        Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (p.le_supNorm k) 2
    _ = ((d : ℝ) + 1) * p.supNorm ^ 2 := by simp [Nat.cast_add]

theorem polyL2_le_sqrt_mul_supNorm (p : ℂ[X]) (d : ℕ) :
    polyL2 p d ≤ Real.sqrt ((d : ℝ) + 1) * p.supNorm := by
  have h := polyL2Sq_le_natDegree_add_one_mul_supNorm_sq p d
  have hsq : (Real.sqrt ((d : ℝ) + 1) * p.supNorm) ^ 2 = ((d : ℝ) + 1) * p.supNorm ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [← polyL2_sq p d, ← hsq] at h
  exact le_of_sq_le_sq h (mul_nonneg (Real.sqrt_nonneg _) p.supNorm_nonneg)

/-- Exact squared `ℓ₂` norm of any left (`g`-block) column of `Polynomial.sylvester f g m n`. -/
theorem sylvester_col_left_sum_sq (f g : ℂ[X]) (m n : ℕ) (j₁ : Fin m) :
    ∑ i : Fin (m + n), ‖(f.sylvester g m n) i (Fin.castAdd n j₁)‖ ^ 2 = polyL2Sq g n := by
  have hsub : ∀ i : Fin (m + n),
      ‖(f.sylvester g m n) i (Fin.castAdd n j₁)‖ ^ 2 =
        if (i : ℕ) ∈ Set.Icc (j₁ : ℕ) ((j₁ : ℕ) + n) then ‖g.coeff ((i : ℕ) - (j₁ : ℕ))‖ ^ 2
        else 0 := by
    intro i
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs <;> simp
  simp_rw [hsub]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ => (i : ℕ) - (j₁ : ℕ)) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Icc] at hi
    rw [Finset.mem_range]
    omega
  · intro i₁ hi₁ i₂ hi₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Icc] at hi₁ hi₂
    ext
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    refine ⟨⟨(j₁ : ℕ) + k, by omega⟩, ?_, by dsimp; omega⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Icc]
    omega
  · intro i _
    rfl

/-- Exact squared `ℓ₂` norm of any right (`f`-block) column of `Polynomial.sylvester f g m n`. -/
theorem sylvester_col_right_sum_sq (f g : ℂ[X]) (m n : ℕ) (j₂ : Fin n) :
    ∑ i : Fin (m + n), ‖(f.sylvester g m n) i (Fin.natAdd m j₂)‖ ^ 2 = polyL2Sq f m := by
  have hsub : ∀ i : Fin (m + n),
      ‖(f.sylvester g m n) i (Fin.natAdd m j₂)‖ ^ 2 =
        if (i : ℕ) ∈ Set.Icc (j₂ : ℕ) ((j₂ : ℕ) + m) then ‖f.coeff ((i : ℕ) - (j₂ : ℕ))‖ ^ 2
        else 0 := by
    intro i
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs <;> simp
  simp_rw [hsub]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ => (i : ℕ) - (j₂ : ℕ)) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Icc] at hi
    rw [Finset.mem_range]
    omega
  · intro i₁ hi₁ i₂ hi₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Icc] at hi₁ hi₂
    ext
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    refine ⟨⟨(j₂ : ℕ) + k, by omega⟩, ?_, by dsimp; omega⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Icc]
    omega
  · intro i _
    rfl

/-- **Hadamard Resultant Inequality (squared `ℓ₂` form):**
`‖f.resultant g m n‖ ^ 2 ≤ (polyL2Sq f m) ^ n * (polyL2Sq g n) ^ m`. -/
theorem norm_resultant_sq_le_l2 (f g : ℂ[X]) (m n : ℕ) :
    ‖f.resultant g m n‖ ^ 2 ≤ (polyL2Sq f m) ^ n * (polyL2Sq g n) ^ m := by
  have h := hadamard_det_norm_sq_le_prod_col_sum_sq (f.sylvester g m n)
  rw [Fin.prod_univ_add] at h
  simp only [sylvester_col_left_sum_sq, sylvester_col_right_sum_sq,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  simpa [Polynomial.resultant, mul_comm] using h

/-- **Hadamard Resultant Inequality (`ℓ₂` form):**
`‖f.resultant g m n‖ ≤ (polyL2 f m) ^ n * (polyL2 g n) ^ m`. -/
theorem norm_resultant_le_l2 (f g : ℂ[X]) (m n : ℕ) :
    ‖f.resultant g m n‖ ≤ (polyL2 f m) ^ n * (polyL2 g n) ^ m := by
  have h := norm_resultant_sq_le_l2 f g m n
  have hrhs : ((polyL2 f m) ^ n * (polyL2 g n) ^ m) ^ 2 =
      (polyL2Sq f m) ^ n * (polyL2Sq g n) ^ m := by
    rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, polyL2_sq,
      ← pow_mul, mul_comm m 2, pow_mul, polyL2_sq]
  rw [← hrhs] at h
  exact le_of_sq_le_sq h (mul_nonneg (pow_nonneg (polyL2_nonneg f m) _)
    (pow_nonneg (polyL2_nonneg g n) _))

/-- **Hadamard Resultant Inequality (`supNorm` / naive height form):**
`‖f.resultant g m n‖ ≤ (√(m + 1) * f.supNorm) ^ n * (√(n + 1) * g.supNorm) ^ m`. -/
theorem norm_resultant_le_supNorm (f g : ℂ[X]) (m n : ℕ) :
    ‖f.resultant g m n‖ ≤
      (Real.sqrt ((m : ℝ) + 1) * f.supNorm) ^ n * (Real.sqrt ((n : ℝ) + 1) * g.supNorm) ^ m := by
  refine (norm_resultant_le_l2 f g m n).trans ?_
  exact mul_le_mul
    (pow_le_pow_left₀ (polyL2_nonneg f m) (polyL2_le_sqrt_mul_supNorm f m) n)
    (pow_le_pow_left₀ (polyL2_nonneg g n) (polyL2_le_sqrt_mul_supNorm g n) m)
    (pow_nonneg (polyL2_nonneg g n) _)
    (pow_nonneg (mul_nonneg (Real.sqrt_nonneg _) f.supNorm_nonneg) _)

/-- Squared rational/polynomial-friendly Hadamard resultant bound in terms of `supNorm`. -/
theorem norm_resultant_sq_le_supNorm (f g : ℂ[X]) (m n : ℕ) :
    ‖f.resultant g m n‖ ^ 2 ≤
      (((m : ℝ) + 1) * f.supNorm ^ 2) ^ n * (((n : ℝ) + 1) * g.supNorm ^ 2) ^ m := by
  refine (norm_resultant_sq_le_l2 f g m n).trans ?_
  exact mul_le_mul
    (pow_le_pow_left₀ (polyL2Sq_nonneg f m) (polyL2Sq_le_natDegree_add_one_mul_supNorm_sq f m) n)
    (pow_le_pow_left₀ (polyL2Sq_nonneg g n) (polyL2Sq_le_natDegree_add_one_mul_supNorm_sq g n) m)
    (pow_nonneg (polyL2Sq_nonneg g n) _)
    (pow_nonneg (by positivity) _)

/-- Column-replacement characterization of adjugate entries:
`A.adjugate i j = (A.updateCol i (Pi.single j 1)).det`. -/
theorem adjugate_apply_eq_det_updateCol {α : Type*} [CommRing α] {k : ℕ}
    (A : Matrix (Fin k) (Fin k) α) (i j : Fin k) :
    A.adjugate i j = (A.updateCol i (Pi.single j 1)).det := by
  have h1 : A.adjugate i j = (A.adjugate)ᵀ j i := rfl
  rw [h1, Matrix.adjugate_transpose, Matrix.adjugate_apply, Matrix.updateRow_transpose,
    Matrix.det_transpose]

private theorem sum_sq_norm_single {k : ℕ} (r : Fin k) :
    ∑ i : Fin k, ‖(Pi.single r (1 : ℂ) : Fin k → ℂ) i‖ ^ 2 = 1 := by
  rw [Finset.sum_eq_single r]
  · simp
  · intro i _ hir
    simp [Pi.single_eq_of_ne hir]
  · intro h
    exact absurd (Finset.mem_univ r) h

/-- **Hadamard Cofactor Bound (left `g`-block of Sylvester adjugate):**
for every `j₁ : Fin m` and `r : Fin (m + n)`,
`‖(f.sylvester g m n).adjugate (Fin.castAdd n j₁) r‖ ≤ (polyL2 f m) ^ n * (polyL2 g n) ^ (m - 1)`. -/
theorem norm_sylvester_adjugate_left_le (f g : ℂ[X]) (m n : ℕ) (j₁ : Fin m) (r : Fin (m + n)) :
    ‖(f.sylvester g m n).adjugate (Fin.castAdd n j₁) r‖ ≤
      (polyL2 f m) ^ n * (polyL2 g n) ^ (m - 1) := by
  let k0 : Fin (m + n) := Fin.castAdd n j₁
  let B : Matrix (Fin (m + n)) (Fin (m + n)) ℂ := (f.sylvester g m n).updateCol k0 (Pi.single r 1)
  have hdet : (f.sylvester g m n).adjugate k0 r = B.det :=
    adjugate_apply_eq_det_updateCol (f.sylvester g m n) k0 r
  have hsq : ‖B.det‖ ^ 2 ≤ (polyL2Sq f m) ^ n * (polyL2Sq g n) ^ (m - 1) := by
    have hh := hadamard_det_norm_sq_le_prod_col_sum_sq B
    rw [Fin.prod_univ_add] at hh
    have hright : ∏ j₂ : Fin n, ∑ i : Fin (m + n), ‖B i (Fin.natAdd m j₂)‖ ^ 2 =
        (polyL2Sq f m) ^ n := by
      calc ∏ j₂ : Fin n, ∑ i : Fin (m + n), ‖B i (Fin.natAdd m j₂)‖ ^ 2
          = ∏ j₂ : Fin n, ∑ i : Fin (m + n), ‖(f.sylvester g m n) i (Fin.natAdd m j₂)‖ ^ 2 := by
            refine Finset.prod_congr rfl fun j₂ _ => Finset.sum_congr rfl fun i _ => ?_
            have hne : Fin.natAdd m j₂ ≠ k0 := by
              intro heq
              have := congrArg Fin.val heq
              simp only [Fin.val_natAdd, Fin.val_castAdd, k0] at this
              omega
            simp [B, Matrix.updateCol_ne hne]
        _ = (polyL2Sq f m) ^ n := by
            simp [sylvester_col_right_sum_sq]
    have hleft : ∏ j : Fin m, ∑ i : Fin (m + n), ‖B i (Fin.castAdd n j)‖ ^ 2 =
        (polyL2Sq g n) ^ (m - 1) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₁)]
      have hself : ∑ i : Fin (m + n), ‖B i (Fin.castAdd n j₁)‖ ^ 2 = 1 := by
        simpa [B, k0, Matrix.updateCol_self] using sum_sq_norm_single r
      have herase : ∏ j ∈ Finset.univ.erase j₁,
            ∑ i : Fin (m + n), ‖B i (Fin.castAdd n j)‖ ^ 2 = (polyL2Sq g n) ^ (m - 1) := by
        calc ∏ j ∈ Finset.univ.erase j₁, ∑ i : Fin (m + n), ‖B i (Fin.castAdd n j)‖ ^ 2
            = ∏ j ∈ Finset.univ.erase j₁,
                ∑ i : Fin (m + n), ‖(f.sylvester g m n) i (Fin.castAdd n j)‖ ^ 2 := by
              refine Finset.prod_congr rfl fun j hj => Finset.sum_congr rfl fun i _ => ?_
              have hne : Fin.castAdd n j ≠ k0 := by
                intro heq
                have hjj : j = j₁ := Fin.ext (by
                  have := congrArg Fin.val heq
                  simpa [k0] using this)
                exact (Finset.mem_erase.mp hj).1 hjj
              simp [B, Matrix.updateCol_ne hne]
          _ = ∏ _j ∈ Finset.univ.erase j₁, polyL2Sq g n := by
              refine Finset.prod_congr rfl fun j _ => sylvester_col_left_sum_sq f g m n j
          _ = (polyL2Sq g n) ^ (m - 1) := by
              rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j₁),
                Finset.card_univ, Fintype.card_fin]
      rw [hself, one_mul, herase]
    rw [hleft, hright, mul_comm] at hh
    exact hh
  rw [hdet]
  have hrhs : ((polyL2 f m) ^ n * (polyL2 g n) ^ (m - 1)) ^ 2 =
      (polyL2Sq f m) ^ n * (polyL2Sq g n) ^ (m - 1) := by
    rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, polyL2_sq,
      ← pow_mul, mul_comm (m - 1) 2, pow_mul, polyL2_sq]
  rw [← hrhs] at hsq
  exact le_of_sq_le_sq hsq (mul_nonneg (pow_nonneg (polyL2_nonneg f m) _)
    (pow_nonneg (polyL2_nonneg g n) _))

/-- **Hadamard Cofactor Bound (right `f`-block of Sylvester adjugate):**
for every `j₂ : Fin n` and `r : Fin (m + n)`,
`‖(f.sylvester g m n).adjugate (Fin.natAdd m j₂) r‖ ≤ (polyL2 f m) ^ (n - 1) * (polyL2 g n) ^ m`. -/
theorem norm_sylvester_adjugate_right_le (f g : ℂ[X]) (m n : ℕ) (j₂ : Fin n) (r : Fin (m + n)) :
    ‖(f.sylvester g m n).adjugate (Fin.natAdd m j₂) r‖ ≤
      (polyL2 f m) ^ (n - 1) * (polyL2 g n) ^ m := by
  let k0 : Fin (m + n) := Fin.natAdd m j₂
  let B : Matrix (Fin (m + n)) (Fin (m + n)) ℂ := (f.sylvester g m n).updateCol k0 (Pi.single r 1)
  have hdet : (f.sylvester g m n).adjugate k0 r = B.det :=
    adjugate_apply_eq_det_updateCol (f.sylvester g m n) k0 r
  have hsq : ‖B.det‖ ^ 2 ≤ (polyL2Sq f m) ^ (n - 1) * (polyL2Sq g n) ^ m := by
    have hh := hadamard_det_norm_sq_le_prod_col_sum_sq B
    rw [Fin.prod_univ_add] at hh
    have hleft : ∏ j₁ : Fin m, ∑ i : Fin (m + n), ‖B i (Fin.castAdd n j₁)‖ ^ 2 =
        (polyL2Sq g n) ^ m := by
      calc ∏ j₁ : Fin m, ∑ i : Fin (m + n), ‖B i (Fin.castAdd n j₁)‖ ^ 2
          = ∏ j₁ : Fin m, ∑ i : Fin (m + n), ‖(f.sylvester g m n) i (Fin.castAdd n j₁)‖ ^ 2 := by
            refine Finset.prod_congr rfl fun j₁ _ => Finset.sum_congr rfl fun i _ => ?_
            have hne : Fin.castAdd n j₁ ≠ k0 := by
              intro heq
              have := congrArg Fin.val heq
              simp only [Fin.val_castAdd, Fin.val_natAdd, k0] at this
              omega
            simp [B, Matrix.updateCol_ne hne]
        _ = (polyL2Sq g n) ^ m := by
            simp [sylvester_col_left_sum_sq]
    have hright : ∏ j : Fin n, ∑ i : Fin (m + n), ‖B i (Fin.natAdd m j)‖ ^ 2 =
        (polyL2Sq f m) ^ (n - 1) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₂)]
      have hself : ∑ i : Fin (m + n), ‖B i (Fin.natAdd m j₂)‖ ^ 2 = 1 := by
        simpa [B, k0, Matrix.updateCol_self] using sum_sq_norm_single r
      have herase : ∏ j ∈ Finset.univ.erase j₂,
            ∑ i : Fin (m + n), ‖B i (Fin.natAdd m j)‖ ^ 2 = (polyL2Sq f m) ^ (n - 1) := by
        calc ∏ j ∈ Finset.univ.erase j₂, ∑ i : Fin (m + n), ‖B i (Fin.natAdd m j)‖ ^ 2
            = ∏ j ∈ Finset.univ.erase j₂,
                ∑ i : Fin (m + n), ‖(f.sylvester g m n) i (Fin.natAdd m j)‖ ^ 2 := by
              refine Finset.prod_congr rfl fun j hj => Finset.sum_congr rfl fun i _ => ?_
              have hne : Fin.natAdd m j ≠ k0 := by
                intro heq
                have hjj : j = j₂ := Fin.ext (by
                  have := congrArg Fin.val heq
                  simp only [Fin.val_natAdd, k0] at this
                  omega)
                exact (Finset.mem_erase.mp hj).1 hjj
              simp [B, Matrix.updateCol_ne hne]
          _ = ∏ _j ∈ Finset.univ.erase j₂, polyL2Sq f m := by
              refine Finset.prod_congr rfl fun j _ => sylvester_col_right_sum_sq f g m n j
          _ = (polyL2Sq f m) ^ (n - 1) := by
              rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j₂),
                Finset.card_univ, Fintype.card_fin]
      rw [hself, one_mul, herase]
    rw [hleft, hright, mul_comm] at hh
    exact hh
  rw [hdet]
  have hrhs : ((polyL2 f m) ^ (n - 1) * (polyL2 g n) ^ m) ^ 2 =
      (polyL2Sq f m) ^ (n - 1) * (polyL2Sq g n) ^ m := by
    rw [mul_pow, ← pow_mul, mul_comm (n - 1) 2, pow_mul, polyL2_sq,
      ← pow_mul, mul_comm m 2, pow_mul, polyL2_sq]
  rw [← hrhs] at hsq
  exact le_of_sq_le_sq hsq (mul_nonneg (pow_nonneg (polyL2_nonneg f m) _)
    (pow_nonneg (polyL2_nonneg g n) _))

/-- Evaluation bound for the Bézout multiplier `sylvesterBezoutA` at any `ω : ℂ`. -/
theorem norm_eval_sylvesterBezoutA_le (f g : ℂ[X]) (m n : ℕ) (hmn : 0 < m + n) (ω : ℂ) :
    ‖(sylvesterBezoutA f g m n hmn).eval ω‖ ≤
      (n : ℝ) * (max 1 ‖ω‖) ^ (n - 1) * (polyL2 f m) ^ (n - 1) * (polyL2 g n) ^ m := by
  have heval : (sylvesterBezoutA f g m n hmn).eval ω =
      ∑ j : Fin n, (f.sylvester g m n).adjugate (Fin.natAdd m j) ⟨0, hmn⟩ * ω ^ (j : ℕ) := by
    rw [sylvesterBezoutA, ← Polynomial.coe_evalRingHom, map_sum]
    simp
  rw [heval]
  calc ‖∑ j : Fin n, (f.sylvester g m n).adjugate (Fin.natAdd m j) ⟨0, hmn⟩ * ω ^ (j : ℕ)‖
      ≤ ∑ j : Fin n, ‖(f.sylvester g m n).adjugate (Fin.natAdd m j) ⟨0, hmn⟩ * ω ^ (j : ℕ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _j : Fin n,
          ((polyL2 f m) ^ (n - 1) * (polyL2 g n) ^ m) * (max 1 ‖ω‖) ^ (n - 1) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul, norm_pow]
        have hc := norm_sylvester_adjugate_right_le f g m n j ⟨0, hmn⟩
        have hw : ‖ω‖ ^ (j : ℕ) ≤ (max 1 ‖ω‖) ^ (n - 1) := by
          calc ‖ω‖ ^ (j : ℕ) ≤ (max 1 ‖ω‖) ^ (j : ℕ) :=
                pow_le_pow_left₀ (norm_nonneg ω) (le_max_right 1 ‖ω‖) _
            _ ≤ (max 1 ‖ω‖) ^ (n - 1) :=
                pow_le_pow_right₀ (le_max_left 1 ‖ω‖) (by omega)
        exact mul_le_mul hc hw (pow_nonneg (norm_nonneg _) _)
          (mul_nonneg (pow_nonneg (polyL2_nonneg f m) _) (pow_nonneg (polyL2_nonneg g n) _))
    _ = (n : ℝ) * (max 1 ‖ω‖) ^ (n - 1) * (polyL2 f m) ^ (n - 1) * (polyL2 g n) ^ m := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring

/-- Evaluation bound for the Bézout multiplier `sylvesterBezoutB` at any `ω : ℂ`. -/
theorem norm_eval_sylvesterBezoutB_le (f g : ℂ[X]) (m n : ℕ) (hmn : 0 < m + n) (ω : ℂ) :
    ‖(sylvesterBezoutB f g m n hmn).eval ω‖ ≤
      (m : ℝ) * (max 1 ‖ω‖) ^ (m - 1) * (polyL2 f m) ^ n * (polyL2 g n) ^ (m - 1) := by
  have heval : (sylvesterBezoutB f g m n hmn).eval ω =
      ∑ j : Fin m, (f.sylvester g m n).adjugate (Fin.castAdd n j) ⟨0, hmn⟩ * ω ^ (j : ℕ) := by
    rw [sylvesterBezoutB, ← Polynomial.coe_evalRingHom, map_sum]
    simp
  rw [heval]
  calc ‖∑ j : Fin m, (f.sylvester g m n).adjugate (Fin.castAdd n j) ⟨0, hmn⟩ * ω ^ (j : ℕ)‖
      ≤ ∑ j : Fin m, ‖(f.sylvester g m n).adjugate (Fin.castAdd n j) ⟨0, hmn⟩ * ω ^ (j : ℕ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _j : Fin m,
          ((polyL2 f m) ^ n * (polyL2 g n) ^ (m - 1)) * (max 1 ‖ω‖) ^ (m - 1) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul, norm_pow]
        have hc := norm_sylvester_adjugate_left_le f g m n j ⟨0, hmn⟩
        have hw : ‖ω‖ ^ (j : ℕ) ≤ (max 1 ‖ω‖) ^ (m - 1) := by
          calc ‖ω‖ ^ (j : ℕ) ≤ (max 1 ‖ω‖) ^ (j : ℕ) :=
                pow_le_pow_left₀ (norm_nonneg ω) (le_max_right 1 ‖ω‖) _
            _ ≤ (max 1 ‖ω‖) ^ (m - 1) :=
                pow_le_pow_right₀ (le_max_left 1 ‖ω‖) (by omega)
        exact mul_le_mul hc hw (pow_nonneg (norm_nonneg _) _)
          (mul_nonneg (pow_nonneg (polyL2_nonneg f m) _) (pow_nonneg (polyL2_nonneg g n) _))
    _ = (m : ℝ) * (max 1 ‖ω‖) ^ (m - 1) * (polyL2 f m) ^ n * (polyL2 g n) ^ (m - 1) := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring

/-- **Evaluation Resultant Transfer Inequality over `ℂ`:**
if `f.natDegree ≤ m`, `g.natDegree ≤ n`, and `0 < m + n`, then at any `ω : ℂ`,
`‖f.resultant g m n‖ ≤ n W^(n-1) ‖f‖₂^(n-1) ‖g‖₂^m ‖f(ω)‖ + m W^(m-1) ‖f‖₂^n ‖g‖₂^(m-1) ‖g(ω)‖`
where `W = max 1 ‖ω‖`. -/
theorem norm_resultant_le_eval (f g : ℂ[X]) {m n : ℕ} (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n)
    (hmn : 0 < m + n) (ω : ℂ) :
    ‖f.resultant g m n‖ ≤
      (n : ℝ) * (max 1 ‖ω‖) ^ (n - 1) * (polyL2 f m) ^ (n - 1) * (polyL2 g n) ^ m * ‖f.eval ω‖ +
      (m : ℝ) * (max 1 ‖ω‖) ^ (m - 1) * (polyL2 f m) ^ n * (polyL2 g n) ^ (m - 1) * ‖g.eval ω‖ := by
  have hbez := congrArg (Polynomial.eval ω) (sylvester_bezout f g hf hg hmn)
  simp only [eval_add, eval_mul, eval_C] at hbez
  rw [← hbez]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (norm_eval_sylvesterBezoutA_le f g m n hmn ω) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (norm_eval_sylvesterBezoutB_le f g m n hmn ω) (norm_nonneg _))

/-- Evaluation resultant transfer inequality for integer polynomials `f, g : ℤ[X]`. -/
theorem norm_resultant_int_le_eval (f g : ℤ[X]) {m n : ℕ} (hf : f.natDegree ≤ m)
    (hg : g.natDegree ≤ n) (hmn : 0 < m + n) (ω : ℂ) :
    ‖((f.resultant g m n : ℤ) : ℂ)‖ ≤
      (n : ℝ) * (max 1 ‖ω‖) ^ (n - 1) * (polyL2 (f.map (Int.castRingHom ℂ)) m) ^ (n - 1) *
          (polyL2 (g.map (Int.castRingHom ℂ)) n) ^ m * ‖aeval ω f‖ +
      (m : ℝ) * (max 1 ‖ω‖) ^ (m - 1) * (polyL2 (f.map (Int.castRingHom ℂ)) m) ^ n *
          (polyL2 (g.map (Int.castRingHom ℂ)) n) ^ (m - 1) * ‖aeval ω g‖ := by
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have hf' : (f.map (Int.castRingHom ℂ)).natDegree ≤ m := by
    rwa [Polynomial.natDegree_map_eq_of_injective hinj]
  have hg' : (g.map (Int.castRingHom ℂ)).natDegree ≤ n := by
    rwa [Polynomial.natDegree_map_eq_of_injective hinj]
  have hres : ((f.resultant g m n : ℤ) : ℂ) =
      (f.map (Int.castRingHom ℂ)).resultant (g.map (Int.castRingHom ℂ)) m n := by
    simp
  have hevf : (f.map (Int.castRingHom ℂ)).eval ω = aeval ω f := by
    simp [Polynomial.aeval_def, Polynomial.eval_map]
  have hevg : (g.map (Int.castRingHom ℂ)).eval ω = aeval ω g := by
    simp [Polynomial.aeval_def, Polynomial.eval_map]
  rw [hres, ← hevf, ← hevg]
  exact norm_resultant_le_eval (f.map (Int.castRingHom ℂ)) (g.map (Int.castRingHom ℂ)) hf' hg' hmn ω

/-- **Two-Polynomial Resultant Elimination Theorem:** if `f, g : ℤ[X]` evaluate small enough at `ω`
to beat the Hadamard cofactor bound, then `f.resultant g m n = 0`. -/
theorem two_poly_elimination_resultant_eq_zero (f g : ℤ[X]) {m n : ℕ} (hf : f.natDegree ≤ m)
    (hg : g.natDegree ≤ n) (hmn : 0 < m + n) (ω : ℂ)
    (hsmall :
      (n : ℝ) * (max 1 ‖ω‖) ^ (n - 1) * (polyL2 (f.map (Int.castRingHom ℂ)) m) ^ (n - 1) *
          (polyL2 (g.map (Int.castRingHom ℂ)) n) ^ m * ‖aeval ω f‖ +
      (m : ℝ) * (max 1 ‖ω‖) ^ (m - 1) * (polyL2 (f.map (Int.castRingHom ℂ)) m) ^ n *
          (polyL2 (g.map (Int.castRingHom ℂ)) n) ^ (m - 1) * ‖aeval ω g‖ < 1) :
    f.resultant g m n = 0 := by
  have hlt : ‖((f.resultant g m n : ℤ) : ℂ)‖ < 1 :=
    (norm_resultant_int_le_eval f g hf hg hmn ω).trans_lt hsmall
  by_contra hz
  have h1 : (1 : ℝ) ≤ ‖((f.resultant g m n : ℤ) : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hz
  linarith

/-- **Two-Polynomial Coprime Elimination Theorem:** if `f, g : ℤ[X]`
(`0 < f.natDegree + g.natDegree`) beat the Hadamard cofactor bound at `ω`, then `f` and `g` share a
nontrivial common factor over `ℚ` (`¬ IsCoprime (f.map ℚ) (g.map ℚ)`). -/
theorem two_poly_elimination_not_isCoprime {f g : ℤ[X]}
    (hdeg : 0 < f.natDegree + g.natDegree) (ω : ℂ)
    (hsmall :
      (g.natDegree : ℝ) * (max 1 ‖ω‖) ^ (g.natDegree - 1) *
          (polyL2 (f.map (Int.castRingHom ℂ)) f.natDegree) ^ (g.natDegree - 1) *
          (polyL2 (g.map (Int.castRingHom ℂ)) g.natDegree) ^ f.natDegree * ‖aeval ω f‖ +
      (f.natDegree : ℝ) * (max 1 ‖ω‖) ^ (f.natDegree - 1) *
          (polyL2 (f.map (Int.castRingHom ℂ)) f.natDegree) ^ g.natDegree *
          (polyL2 (g.map (Int.castRingHom ℂ)) g.natDegree) ^ (f.natDegree - 1) * ‖aeval ω g‖ < 1) :
    ¬ IsCoprime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ)) := by
  have hres0 : f.resultant g = 0 :=
    two_poly_elimination_resultant_eq_zero f g le_rfl le_rfl hdeg ω hsmall
  exact ((resultant_int_eq_zero_iff f g).mp hres0).2

/-! ## Section 3: Mahler Size, Mignotte `ℓ₂` Bound, & Coprime Exponential Lower Bound -/

/-- Naive coefficient height (sup norm) of an integer polynomial `p : ℤ[X]`. -/
noncomputable def polySupNormInt (p : ℤ[X]) : ℝ :=
  (p.map (Int.castRingHom ℂ)).supNorm

/-- Hadamard upper bound on the integer resultant `|(f.resultant g m n : ℝ)|` in terms of naive
coefficient heights `polySupNormInt`. -/
theorem abs_resultant_int_le_supNorm (f g : ℤ[X]) (m n : ℕ) :
    |(f.resultant g m n : ℝ)| ≤
      (Real.sqrt ((m : ℝ) + 1) * polySupNormInt f) ^ n *
        (Real.sqrt ((n : ℝ) + 1) * polySupNormInt g) ^ m := by
  have hres : ((f.resultant g m n : ℤ) : ℂ) =
      (f.map (Int.castRingHom ℂ)).resultant (g.map (Int.castRingHom ℂ)) m n := by
    simp
  have hnorm : |(f.resultant g m n : ℝ)| =
      ‖(f.map (Int.castRingHom ℂ)).resultant (g.map (Int.castRingHom ℂ)) m n‖ := by
    rw [← hres, Complex.norm_intCast]
  rw [hnorm]
  exact norm_resultant_le_supNorm (f.map (Int.castRingHom ℂ)) (g.map (Int.castRingHom ℂ)) m n

/-- `max ‖aeval ω f‖ ‖aeval ω g‖` form of the integer evaluation resultant transfer inequality. -/
theorem norm_resultant_int_le_max_eval (f g : ℤ[X]) {m n : ℕ} (hf : f.natDegree ≤ m)
    (hg : g.natDegree ≤ n) (hmn : 0 < m + n) (ω : ℂ) :
    ‖((f.resultant g m n : ℤ) : ℂ)‖ ≤
      ((n : ℝ) * (max 1 ‖ω‖) ^ (n - 1) * (polyL2 (f.map (Int.castRingHom ℂ)) m) ^ (n - 1) *
          (polyL2 (g.map (Int.castRingHom ℂ)) n) ^ m +
       (m : ℝ) * (max 1 ‖ω‖) ^ (m - 1) * (polyL2 (f.map (Int.castRingHom ℂ)) m) ^ n *
          (polyL2 (g.map (Int.castRingHom ℂ)) n) ^ (m - 1)) *
        max ‖aeval ω f‖ ‖aeval ω g‖ := by
  refine (norm_resultant_int_le_eval f g hf hg hmn ω).trans ?_
  have h1 :
      (n : ℝ) * (max 1 ‖ω‖) ^ (n - 1) * (polyL2 (f.map (Int.castRingHom ℂ)) m) ^ (n - 1) *
          (polyL2 (g.map (Int.castRingHom ℂ)) n) ^ m * ‖aeval ω f‖ ≤
      (n : ℝ) * (max 1 ‖ω‖) ^ (n - 1) * (polyL2 (f.map (Int.castRingHom ℂ)) m) ^ (n - 1) *
          (polyL2 (g.map (Int.castRingHom ℂ)) n) ^ m * max ‖aeval ω f‖ ‖aeval ω g‖ :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (by
      have := polyL2_nonneg (f.map (Int.castRingHom ℂ)) m
      have := polyL2_nonneg (g.map (Int.castRingHom ℂ)) n
      have : (0 : ℝ) ≤ max 1 ‖ω‖ := le_trans zero_le_one (le_max_left 1 ‖ω‖)
      positivity)
  have h2 :
      (m : ℝ) * (max 1 ‖ω‖) ^ (m - 1) * (polyL2 (f.map (Int.castRingHom ℂ)) m) ^ n *
          (polyL2 (g.map (Int.castRingHom ℂ)) n) ^ (m - 1) * ‖aeval ω g‖ ≤
      (m : ℝ) * (max 1 ‖ω‖) ^ (m - 1) * (polyL2 (f.map (Int.castRingHom ℂ)) m) ^ n *
          (polyL2 (g.map (Int.castRingHom ℂ)) n) ^ (m - 1) * max ‖aeval ω f‖ ‖aeval ω g‖ :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) (by
      have := polyL2_nonneg (f.map (Int.castRingHom ℂ)) m
      have := polyL2_nonneg (g.map (Int.castRingHom ℂ)) n
      have : (0 : ℝ) ≤ max 1 ‖ω‖ := le_trans zero_le_one (le_max_left 1 ‖ω‖)
      positivity)
  linarith

/-- `ℓ₂` coefficient norm of an integer polynomial `p : ℤ[X]`. -/
noncomputable def polyL2Int (p : ℤ[X]) : ℝ :=
  polyL2 (p.map (Int.castRingHom ℂ)) p.natDegree

/-- Mahler measure of an integer polynomial `p : ℤ[X]`. -/
noncomputable def polyMahlerInt (p : ℤ[X]) : ℝ :=
  (p.map (Int.castRingHom ℂ)).mahlerMeasure

/-- Additive Mahler size `t(p) := deg(p) + log M(p)` of an integer polynomial `p : ℤ[X]`. -/
noncomputable def polySizeInt (p : ℤ[X]) : ℝ :=
  (p.natDegree : ℝ) + Real.log (polyMahlerInt p)

/-- Naive height size `hSize(p) := deg(p) + log H(p)` of an integer polynomial `p : ℤ[X]`. -/
noncomputable def polyNaiveSizeInt (p : ℤ[X]) : ℝ :=
  (p.natDegree : ℝ) + Real.log (polySupNormInt p)

/-- Explicit archimedean constant `α(ω) := 3 + log(max 1 ‖ω‖)` in Gel'fond's resultant lower bound. -/
noncomputable def gelfondConst (ω : ℂ) : ℝ :=
  3 + Real.log (max 1 ‖ω‖)

theorem three_le_gelfondConst (ω : ℂ) : (3 : ℝ) ≤ gelfondConst ω := by
  unfold gelfondConst
  have hlog : 0 ≤ Real.log (max 1 ‖ω‖) := Real.log_nonneg (le_max_left 1 ‖ω‖)
  linarith

theorem gelfondConst_pos (ω : ℂ) : 0 < gelfondConst ω :=
  lt_of_lt_of_le (by norm_num) (three_le_gelfondConst ω)

theorem one_le_polyMahlerInt_of_ne_zero {p : ℤ[X]} (hp : p ≠ 0) :
    (1 : ℝ) ≤ polyMahlerInt p :=
  Polynomial.one_le_mahlerMeasure_of_ne_zero hp

theorem polyMahlerInt_pos_of_ne_zero {p : ℤ[X]} (hp : p ≠ 0) :
    0 < polyMahlerInt p :=
  lt_of_lt_of_le one_pos (one_le_polyMahlerInt_of_ne_zero hp)

theorem one_le_polySupNormInt_of_ne_zero {p : ℤ[X]} (hp : p ≠ 0) :
    (1 : ℝ) ≤ polySupNormInt p := by
  have hlc : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have h1 : (1 : ℝ) ≤ ‖((p.map (Int.castRingHom ℂ)).coeff p.natDegree)‖ := by
    rw [Polynomial.coeff_map, Int.coe_castRingHom, Complex.norm_intCast]
    have hge : (1 : ℤ) ≤ |p.coeff p.natDegree| := Int.one_le_abs hlc
    exact_mod_cast hge
  exact h1.trans ((p.map (Int.castRingHom ℂ)).le_supNorm p.natDegree)

theorem one_le_polyL2Int_of_ne_zero {p : ℤ[X]} (hp : p ≠ 0) :
    (1 : ℝ) ≤ polyL2Int p := by
  have hlc : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have h1 : (1 : ℝ) ≤ ‖((p.map (Int.castRingHom ℂ)).coeff p.natDegree)‖ ^ 2 := by
    rw [Polynomial.coeff_map, Int.coe_castRingHom, Complex.norm_intCast]
    have hge : (1 : ℝ) ≤ |(p.coeff p.natDegree : ℝ)| := by
      exact_mod_cast Int.one_le_abs hlc
    nlinarith
  have hsq : (1 : ℝ) ≤ polyL2Sq (p.map (Int.castRingHom ℂ)) p.natDegree := by
    unfold polyL2Sq
    refine h1.trans ?_
    exact Finset.single_le_sum (f := fun k => ‖(p.map (Int.castRingHom ℂ)).coeff k‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self _))
  rw [polyL2Int, polyL2]
  exact Real.one_le_sqrt.mpr hsq

theorem natDegree_le_polySizeInt_of_ne_zero {p : ℤ[X]} (hp : p ≠ 0) :
    (p.natDegree : ℝ) ≤ polySizeInt p := by
  unfold polySizeInt
  have hlog : 0 ≤ Real.log (polyMahlerInt p) := Real.log_nonneg (one_le_polyMahlerInt_of_ne_zero hp)
  linarith

theorem polySizeInt_nonneg_of_ne_zero {p : ℤ[X]} (hp : p ≠ 0) :
    0 ≤ polySizeInt p :=
  (Nat.cast_nonneg p.natDegree).trans (natDegree_le_polySizeInt_of_ne_zero hp)

theorem one_le_polySizeInt_of_pos_deg {p : ℤ[X]} (hp : 1 ≤ p.natDegree) :
    (1 : ℝ) ≤ polySizeInt p := by
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp
  have hd : (1 : ℝ) ≤ (p.natDegree : ℝ) := by exact_mod_cast hp
  exact hd.trans (natDegree_le_polySizeInt_of_ne_zero hp0)

theorem natDegree_le_polyNaiveSizeInt_of_ne_zero {p : ℤ[X]} (hp : p ≠ 0) :
    (p.natDegree : ℝ) ≤ polyNaiveSizeInt p := by
  unfold polyNaiveSizeInt
  have hlog : 0 ≤ Real.log (polySupNormInt p) := Real.log_nonneg (one_le_polySupNormInt_of_ne_zero hp)
  linarith

/-- Exact additivity of Mahler size `polySizeInt` under multiplication of nonzero integer
polynomials: `polySizeInt (f * g) = polySizeInt f + polySizeInt g`. -/
theorem polySizeInt_mul {f g : ℤ[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    polySizeInt (f * g) = polySizeInt f + polySizeInt g := by
  have hmf : 0 < (f.map (Int.castRingHom ℂ)).mahlerMeasure := polyMahlerInt_pos_of_ne_zero hf
  have hmg : 0 < (g.map (Int.castRingHom ℂ)).mahlerMeasure := polyMahlerInt_pos_of_ne_zero hg
  unfold polySizeInt polyMahlerInt
  rw [Polynomial.natDegree_mul hf hg, Nat.cast_add, Polynomial.map_mul, Polynomial.mahlerMeasure_mul,
    Real.log_mul hmf.ne' hmg.ne']
  ring

theorem polySizeInt_pow {f : ℤ[X]} (hf : f ≠ 0) (e : ℕ) :
    polySizeInt (f ^ e) = (e : ℝ) * polySizeInt f := by
  induction e with
  | zero =>
    unfold polySizeInt polyMahlerInt
    simp
  | succ e ih =>
    rw [pow_succ, polySizeInt_mul (pow_ne_zero e hf) hf, ih]
    push_cast
    ring

theorem polySizeInt_le_of_dvd {f g : ℤ[X]} (hg : g ≠ 0) (hdvd : f ∣ g) :
    polySizeInt f ≤ polySizeInt g := by
  rcases hdvd with ⟨h, rfl⟩
  have hf : f ≠ 0 := left_ne_zero_of_mul hg
  have hh : h ≠ 0 := right_ne_zero_of_mul hg
  rw [polySizeInt_mul hf hh]
  linarith [polySizeInt_nonneg_of_ne_zero hh]

theorem polySizeInt_primPart_le {p : ℤ[X]} (hp : p ≠ 0) :
    polySizeInt p.primPart ≤ polySizeInt p :=
  polySizeInt_le_of_dvd hp (Polynomial.primPart_dvd p)

private theorem sum_sq_le_sq_sum_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have ih' := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- Mignotte-based `ℓ₂` bound: `polyL2Int p ≤ 2 ^ p.natDegree * polyMahlerInt p`. -/
theorem polyL2Int_le_two_pow_mul_mahler (p : ℤ[X]) :
    polyL2Int p ≤ (2 : ℝ) ^ p.natDegree * polyMahlerInt p := by
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  let pC : ℂ[X] := p.map (Int.castRingHom ℂ)
  have hdeg : pC.natDegree = p.natDegree := Polynomial.natDegree_map_eq_of_injective hinj p
  have hsq : polyL2Sq pC p.natDegree ≤ ((2 : ℝ) ^ p.natDegree * polyMahlerInt p) ^ 2 := by
    calc polyL2Sq pC p.natDegree
        = ∑ k ∈ Finset.range (p.natDegree + 1), ‖pC.coeff k‖ ^ 2 := rfl
      _ ≤ ∑ k ∈ Finset.range (p.natDegree + 1),
            (((p.natDegree.choose k : ℕ) : ℝ) * polyMahlerInt p) ^ 2 := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hm := pC.norm_coeff_le_choose_mul_mahlerMeasure k
          rw [hdeg] at hm
          exact pow_le_pow_left₀ (norm_nonneg _) hm 2
      _ = (polyMahlerInt p) ^ 2 *
            ∑ k ∈ Finset.range (p.natDegree + 1), ((p.natDegree.choose k : ℕ) : ℝ) ^ 2 := by
          simp_rw [mul_pow, ← Finset.sum_mul, mul_comm]
      _ ≤ (polyMahlerInt p) ^ 2 *
            (∑ k ∈ Finset.range (p.natDegree + 1), ((p.natDegree.choose k : ℕ) : ℝ)) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          exact sum_sq_le_sq_sum_nonneg _ _ fun _ _ => Nat.cast_nonneg _
      _ = ((2 : ℝ) ^ p.natDegree * polyMahlerInt p) ^ 2 := by
          have hsum : (∑ k ∈ Finset.range (p.natDegree + 1), ((p.natDegree.choose k : ℕ) : ℝ)) =
              (2 : ℝ) ^ p.natDegree := by
            exact_mod_cast Nat.sum_range_choose p.natDegree
          rw [hsum]
          ring
  rw [← polyL2_sq pC p.natDegree] at hsq
  exact le_of_sq_le_sq hsq (mul_nonneg (by positivity) (Polynomial.mahlerMeasure_nonneg _))

/-- Exponential Mahler-size bound on `ℓ₂` norm: for nonzero `p : ℤ[X]`,
`polyL2Int p ≤ Real.exp (polySizeInt p)`. -/
theorem polyL2Int_le_exp_polySizeInt {p : ℤ[X]} (hp : p ≠ 0) :
    polyL2Int p ≤ Real.exp (polySizeInt p) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  calc polyL2Int p ≤ (2 : ℝ) ^ p.natDegree * polyMahlerInt p := polyL2Int_le_two_pow_mul_mahler p
    _ ≤ (Real.exp 1) ^ p.natDegree * polyMahlerInt p :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2 _)
          (Polynomial.mahlerMeasure_nonneg _)
    _ = Real.exp (p.natDegree : ℝ) * Real.exp (Real.log (polyMahlerInt p)) := by
        rw [← Real.exp_nat_mul, mul_one, Real.exp_log (polyMahlerInt_pos_of_ne_zero hp)]
    _ = Real.exp (polySizeInt p) := by
        rw [← Real.exp_add, polySizeInt]

/-- Exponential naive-size bound on `ℓ₂` norm: for nonzero `p : ℤ[X]`,
`polyL2Int p ≤ Real.exp (polyNaiveSizeInt p)`. -/
theorem polyL2Int_le_exp_polyNaiveSizeInt {p : ℤ[X]} (hp : p ≠ 0) :
    polyL2Int p ≤ Real.exp (polyNaiveSizeInt p) := by
  have hsqrt : Real.sqrt ((p.natDegree : ℝ) + 1) ≤ Real.exp (p.natDegree : ℝ) := by
    have hle : (p.natDegree : ℝ) + 1 ≤ Real.exp (p.natDegree : ℝ) := Real.add_one_le_exp _
    have hsq : Real.sqrt ((p.natDegree : ℝ) + 1) ≤ (p.natDegree : ℝ) + 1 := by
      have h1 : (1 : ℝ) ≤ (p.natDegree : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) p.natDegree]
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    exact hsq.trans hle
  have hsup_pos : 0 < polySupNormInt p :=
    lt_of_lt_of_le one_pos (one_le_polySupNormInt_of_ne_zero hp)
  calc polyL2Int p ≤ Real.sqrt ((p.natDegree : ℝ) + 1) * polySupNormInt p :=
        polyL2_le_sqrt_mul_supNorm (p.map (Int.castRingHom ℂ)) p.natDegree
    _ ≤ Real.exp (p.natDegree : ℝ) * polySupNormInt p :=
        mul_le_mul_of_nonneg_right hsqrt hsup_pos.le
    _ = Real.exp (p.natDegree : ℝ) * Real.exp (Real.log (polySupNormInt p)) := by
        rw [Real.exp_log hsup_pos]
    _ = Real.exp (polyNaiveSizeInt p) := by
        rw [← Real.exp_add, polyNaiveSizeInt]

/-- Comparison between Mahler size and naive height size: for every nonzero `p : ℤ[X]`,
`polySizeInt p ≤ (3 / 2 : ℝ) * polyNaiveSizeInt p`. -/
theorem polySizeInt_le_three_halves_polyNaiveSizeInt {p : ℤ[X]} (hp : p ≠ 0) :
    polySizeInt p ≤ (3 / 2 : ℝ) * polyNaiveSizeInt p := by
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have hdeg : (p.map (Int.castRingHom ℂ)).natDegree = p.natDegree :=
    Polynomial.natDegree_map_eq_of_injective hinj p
  have hM : polyMahlerInt p ≤ Real.sqrt ((p.natDegree : ℝ) + 1) * polySupNormInt p := by
    have h := (p.map (Int.castRingHom ℂ)).mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm
    rwa [hdeg] at h
  have hsup_pos : 0 < polySupNormInt p :=
    lt_of_lt_of_le one_pos (one_le_polySupNormInt_of_ne_zero hp)
  have hlogM : Real.log (polyMahlerInt p) ≤
      ((p.natDegree : ℝ) / 2) + Real.log (polySupNormInt p) := by
    have h1 : Real.log (polyMahlerInt p) ≤
        Real.log (Real.sqrt ((p.natDegree : ℝ) + 1) * polySupNormInt p) :=
      Real.log_le_log (polyMahlerInt_pos_of_ne_zero hp) hM
    rw [Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne' hsup_pos.ne', Real.log_sqrt (by positivity)] at h1
    have h2 : Real.log ((p.natDegree : ℝ) + 1) ≤ (p.natDegree : ℝ) := by
      have he : (p.natDegree : ℝ) + 1 ≤ Real.exp (p.natDegree : ℝ) := Real.add_one_le_exp _
      calc Real.log ((p.natDegree : ℝ) + 1) ≤ Real.log (Real.exp (p.natDegree : ℝ)) :=
            Real.log_le_log (by positivity) he
        _ = (p.natDegree : ℝ) := Real.log_exp _
    linarith
  have hlogH_nonneg : 0 ≤ Real.log (polySupNormInt p) :=
    Real.log_nonneg (one_le_polySupNormInt_of_ne_zero hp)
  unfold polySizeInt polyNaiveSizeInt
  linarith

private theorem coprime_max_eval_ge_exp_neg_of_l2_exp {A B : ℤ[X]} {tA tB : ℝ}
    (hA : 1 ≤ A.natDegree) (hB : 1 ≤ B.natDegree)
    (hcop : IsCoprime (A.map (Int.castRingHom ℚ)) (B.map (Int.castRingHom ℚ)))
    (htA_deg : (A.natDegree : ℝ) ≤ tA) (htB_deg : (B.natDegree : ℝ) ≤ tB)
    (hl2A : polyL2Int A ≤ Real.exp tA) (hl2B : polyL2Int B ≤ Real.exp tB) (ω : ℂ) :
    Real.exp (-(gelfondConst ω * tA * tB)) ≤ max ‖aeval ω A‖ ‖aeval ω B‖ := by
  have hA0 : A ≠ 0 := fun h => by simp [h] at hA
  have hB0 : B ≠ 0 := fun h => by simp [h] at hB
  set m : ℕ := A.natDegree
  set n : ℕ := B.natDegree
  set W : ℝ := max 1 ‖ω‖
  have hW1 : 1 ≤ W := le_max_left 1 ‖ω‖
  have hWpos : 0 < W := lt_of_lt_of_le one_pos hW1
  have hl2A1 : 1 ≤ polyL2Int A := one_le_polyL2Int_of_ne_zero hA0
  have hl2B1 : 1 ≤ polyL2Int B := one_le_polyL2Int_of_ne_zero hB0
  have hres1 : (1 : ℝ) ≤ ‖((A.resultant B : ℤ) : ℂ)‖ :=
    one_le_norm_resultant_int_of_isCoprime hcop
  have hev := norm_resultant_int_le_eval A B le_rfl le_rfl (by omega) ω
  have hmn_prod : (m : ℝ) + (n : ℝ) ≤ Real.exp ((m : ℝ) * (n : ℝ)) := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hA
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hB
    have h1 : (m : ℝ) + (n : ℝ) ≤ (m : ℝ) * (n : ℝ) + 1 := by nlinarith
    exact h1.trans (Real.add_one_le_exp _)
  have hWn : W ^ (n - 1) ≤ W ^ (m * n) :=
    pow_le_pow_right₀ hW1 (calc n - 1 ≤ n := Nat.sub_le n 1
      _ = 1 * n := (one_mul n).symm
      _ ≤ m * n := Nat.mul_le_mul_right n hA)
  have hWm : W ^ (m - 1) ≤ W ^ (m * n) :=
    pow_le_pow_right₀ hW1 (calc m - 1 ≤ m := Nat.sub_le m 1
      _ = m * 1 := (mul_one m).symm
      _ ≤ m * n := Nat.mul_le_mul_left m hB)
  have hLA_pow : polyL2Int A ^ (n - 1) ≤ polyL2Int A ^ n :=
    pow_le_pow_right₀ hl2A1 (Nat.sub_le n 1)
  have hLB_pow : polyL2Int B ^ (m - 1) ≤ polyL2Int B ^ m :=
    pow_le_pow_right₀ hl2B1 (Nat.sub_le m 1)
  have hterm1 :
      (n : ℝ) * W ^ (n - 1) * polyL2Int A ^ (n - 1) * polyL2Int B ^ m * ‖aeval ω A‖ ≤
      (n : ℝ) * (W ^ (m * n) * polyL2Int A ^ n * polyL2Int B ^ m) *
        max ‖aeval ω A‖ ‖aeval ω B‖ := by
    have h1 : W ^ (n - 1) * polyL2Int A ^ (n - 1) * polyL2Int B ^ m ≤
        W ^ (m * n) * polyL2Int A ^ n * polyL2Int B ^ m := by
      have h0 : W ^ (n - 1) * polyL2Int A ^ (n - 1) ≤ W ^ (m * n) * polyL2Int A ^ n :=
        mul_le_mul hWn hLA_pow (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right h0 (by positivity)
    calc (n : ℝ) * W ^ (n - 1) * polyL2Int A ^ (n - 1) * polyL2Int B ^ m * ‖aeval ω A‖
        = (n : ℝ) * (W ^ (n - 1) * polyL2Int A ^ (n - 1) * polyL2Int B ^ m) * ‖aeval ω A‖ := by ring
      _ ≤ (n : ℝ) * (W ^ (m * n) * polyL2Int A ^ n * polyL2Int B ^ m) *
            max ‖aeval ω A‖ ‖aeval ω B‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)) (le_max_left _ _)
            (norm_nonneg _) (by positivity)
  have hterm2 :
      (m : ℝ) * W ^ (m - 1) * polyL2Int A ^ n * polyL2Int B ^ (m - 1) * ‖aeval ω B‖ ≤
      (m : ℝ) * (W ^ (m * n) * polyL2Int A ^ n * polyL2Int B ^ m) *
        max ‖aeval ω A‖ ‖aeval ω B‖ := by
    have h1 : W ^ (m - 1) * polyL2Int A ^ n * polyL2Int B ^ (m - 1) ≤
        W ^ (m * n) * polyL2Int A ^ n * polyL2Int B ^ m := by
      have h0 : W ^ (m - 1) * polyL2Int A ^ n ≤ W ^ (m * n) * polyL2Int A ^ n :=
        mul_le_mul_of_nonneg_right hWm (by positivity)
      exact mul_le_mul h0 hLB_pow (by positivity) (by positivity)
    calc (m : ℝ) * W ^ (m - 1) * polyL2Int A ^ n * polyL2Int B ^ (m - 1) * ‖aeval ω B‖
        = (m : ℝ) * (W ^ (m - 1) * polyL2Int A ^ n * polyL2Int B ^ (m - 1)) * ‖aeval ω B‖ := by ring
      _ ≤ (m : ℝ) * (W ^ (m * n) * polyL2Int A ^ n * polyL2Int B ^ m) *
            max ‖aeval ω A‖ ‖aeval ω B‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m)) (le_max_right _ _)
            (norm_nonneg _) (by positivity)
  have hcombined :
      (1 : ℝ) ≤ ((m : ℝ) + (n : ℝ)) * (W ^ (m * n) * polyL2Int A ^ n * polyL2Int B ^ m) *
        max ‖aeval ω A‖ ‖aeval ω B‖ := by
    calc (1 : ℝ) ≤ ‖((A.resultant B : ℤ) : ℂ)‖ := hres1
      _ ≤ (n : ℝ) * W ^ (n - 1) * polyL2Int A ^ (n - 1) * polyL2Int B ^ m * ‖aeval ω A‖ +
          (m : ℝ) * W ^ (m - 1) * polyL2Int A ^ n * polyL2Int B ^ (m - 1) * ‖aeval ω B‖ := hev
      _ ≤ (n : ℝ) * (W ^ (m * n) * polyL2Int A ^ n * polyL2Int B ^ m) *
            max ‖aeval ω A‖ ‖aeval ω B‖ +
          (m : ℝ) * (W ^ (m * n) * polyL2Int A ^ n * polyL2Int B ^ m) *
            max ‖aeval ω A‖ ‖aeval ω B‖ := add_le_add hterm1 hterm2
      _ = ((m : ℝ) + (n : ℝ)) * (W ^ (m * n) * polyL2Int A ^ n * polyL2Int B ^ m) *
            max ‖aeval ω A‖ ‖aeval ω B‖ := by ring
  have hpref :
      ((m : ℝ) + (n : ℝ)) * (W ^ (m * n) * polyL2Int A ^ n * polyL2Int B ^ m) ≤
        Real.exp (gelfondConst ω * tA * tB) := by
    have hWexp : W ^ (m * n) = Real.exp ((m : ℝ) * (n : ℝ) * Real.log W) := by
      conv_lhs => rw [← Real.exp_log hWpos]
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hAexp : polyL2Int A ^ n ≤ Real.exp ((n : ℝ) * tA) := by
      calc polyL2Int A ^ n ≤ (Real.exp tA) ^ n := pow_le_pow_left₀ (polyL2_nonneg _ _) hl2A n
        _ = Real.exp ((n : ℝ) * tA) := (Real.exp_nat_mul tA n).symm
    have hBexp : polyL2Int B ^ m ≤ Real.exp ((m : ℝ) * tB) := by
      calc polyL2Int B ^ m ≤ (Real.exp tB) ^ m := pow_le_pow_left₀ (polyL2_nonneg _ _) hl2B m
        _ = Real.exp ((m : ℝ) * tB) := (Real.exp_nat_mul tB m).symm
    have hprod_le :
        ((m : ℝ) + (n : ℝ)) * (W ^ (m * n) * polyL2Int A ^ n * polyL2Int B ^ m) ≤
        Real.exp ((m : ℝ) * (n : ℝ)) *
          (Real.exp ((m : ℝ) * (n : ℝ) * Real.log W) * Real.exp ((n : ℝ) * tA) *
            Real.exp ((m : ℝ) * tB)) := by
      refine mul_le_mul hmn_prod ?_ (by positivity) (by positivity)
      rw [hWexp]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hAexp (by positivity)) hBexp
        (by positivity) (by positivity)
    refine hprod_le.trans ?_
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have htA0 : 0 ≤ tA := hm0.trans htA_deg
    have htB0 : 0 ≤ tB := hn0.trans htB_deg
    have hlogW : 0 ≤ Real.log W := Real.log_nonneg hW1
    have hmn_t : (m : ℝ) * (n : ℝ) ≤ tA * tB := mul_le_mul htA_deg htB_deg hn0 htA0
    have hntA : (n : ℝ) * tA ≤ tB * tA := mul_le_mul_of_nonneg_right htB_deg htA0
    have hmtB : (m : ℝ) * tB ≤ tA * tB := mul_le_mul_of_nonneg_right htA_deg htB0
    have hmnW : (m : ℝ) * (n : ℝ) * Real.log W ≤ tA * tB * Real.log W :=
      mul_le_mul_of_nonneg_right hmn_t hlogW
    unfold gelfondConst
    nlinarith
  have h1_le : (1 : ℝ) ≤ Real.exp (gelfondConst ω * tA * tB) * max ‖aeval ω A‖ ‖aeval ω B‖ :=
    hcombined.trans (mul_le_mul_of_nonneg_right hpref (le_trans (norm_nonneg _) (le_max_left _ _)))
  have hmul := mul_le_mul_of_nonneg_left h1_le (Real.exp_pos (-(gelfondConst ω * tA * tB))).le
  rw [mul_one, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
  exact hmul

/-- **Gel'fond Coprime Evaluation Lower Bound (Mahler-size form):**
for any coprime `A, B : ℤ[X]` of positive degree,
`exp(-(gelfondConst ω * polySizeInt A * polySizeInt B)) ≤ max ‖aeval ω A‖ ‖aeval ω B‖`. -/
theorem coprime_max_eval_ge_exp_neg_polySize {A B : ℤ[X]} (hA : 1 ≤ A.natDegree)
    (hB : 1 ≤ B.natDegree)
    (hcop : IsCoprime (A.map (Int.castRingHom ℚ)) (B.map (Int.castRingHom ℚ))) (ω : ℂ) :
    Real.exp (-(gelfondConst ω * polySizeInt A * polySizeInt B)) ≤
      max ‖aeval ω A‖ ‖aeval ω B‖ := by
  have hA0 : A ≠ 0 := fun h => by simp [h] at hA
  have hB0 : B ≠ 0 := fun h => by simp [h] at hB
  exact coprime_max_eval_ge_exp_neg_of_l2_exp hA hB hcop
    (natDegree_le_polySizeInt_of_ne_zero hA0) (natDegree_le_polySizeInt_of_ne_zero hB0)
    (polyL2Int_le_exp_polySizeInt hA0) (polyL2Int_le_exp_polySizeInt hB0) ω

/-- **Gel'fond Coprime Evaluation Lower Bound (naive coefficient-height form):**
for any coprime `A, B : ℤ[X]` of positive degree,
`exp(-(gelfondConst ω * polyNaiveSizeInt A * polyNaiveSizeInt B)) ≤ max ‖aeval ω A‖ ‖aeval ω B‖`. -/
theorem coprime_max_eval_ge_exp_neg_polyNaiveSize {A B : ℤ[X]} (hA : 1 ≤ A.natDegree)
    (hB : 1 ≤ B.natDegree)
    (hcop : IsCoprime (A.map (Int.castRingHom ℚ)) (B.map (Int.castRingHom ℚ))) (ω : ℂ) :
    Real.exp (-(gelfondConst ω * polyNaiveSizeInt A * polyNaiveSizeInt B)) ≤
      max ‖aeval ω A‖ ‖aeval ω B‖ := by
  have hA0 : A ≠ 0 := fun h => by simp [h] at hA
  have hB0 : B ≠ 0 := fun h => by simp [h] at hB
  exact coprime_max_eval_ge_exp_neg_of_l2_exp hA hB hcop
    (natDegree_le_polyNaiveSizeInt_of_ne_zero hA0) (natDegree_le_polyNaiveSizeInt_of_ne_zero hB0)
    (polyL2Int_le_exp_polyNaiveSizeInt hA0) (polyL2Int_le_exp_polyNaiveSizeInt hB0) ω

/-! ## Section 4: Primary-Factor Extraction & Gel'fond's Algebraic-Approximation Criterion -/

private theorem natDegree_pos_of_isPrimitive_not_isUnit {p : ℤ[X]} (hp : p.IsPrimitive)
    (hnu : ¬ IsUnit p) : 1 ≤ p.natDegree := by
  by_contra h
  have h0 : p.natDegree = 0 := by omega
  have hC : p = C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
  have hu : IsUnit (p.coeff 0) := hp (p.coeff 0) (by rw [← hC])
  exact hnu (by rw [hC]; exact Polynomial.isUnit_C.mpr hu)

private theorem exists_primitive_irreducible_dvd {P : ℤ[X]} (hP : P.IsPrimitive)
    (hdeg : 1 ≤ P.natDegree) :
    ∃ Q : ℤ[X], Q.IsPrimitive ∧ Irreducible (Q.map (Int.castRingHom ℚ)) ∧
      1 ≤ Q.natDegree ∧ Q ∣ P := by
  classical
  suffices ∀ n : ℕ, ∀ P : ℤ[X], P.natDegree = n → P.IsPrimitive → 1 ≤ P.natDegree →
      ∃ Q : ℤ[X], Q.IsPrimitive ∧ Irreducible (Q.map (Int.castRingHom ℚ)) ∧
        1 ≤ Q.natDegree ∧ Q ∣ P from
    this P.natDegree P rfl hP hdeg
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P hn hP hdeg
    by_cases hirr : Irreducible (P.map (Int.castRingHom ℚ))
    · exact ⟨P, hP, hirr, hdeg, dvd_rfl⟩
    · have hirrZ : ¬ Irreducible P := by
        rwa [Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hP]
      have hnu : ¬ IsUnit P := by
        intro hu
        have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      rw [irreducible_iff] at hirrZ
      push Not at hirrZ
      obtain ⟨a, b, hab, hna, hnb⟩ := hirrZ hnu
      have ha_prim : a.IsPrimitive := Polynomial.isPrimitive_of_dvd hP ⟨b, hab⟩
      have hb_prim : b.IsPrimitive := Polynomial.isPrimitive_of_dvd hP ⟨a, mul_comm a b ▸ hab⟩
      have ha_deg : 1 ≤ a.natDegree := natDegree_pos_of_isPrimitive_not_isUnit ha_prim hna
      have hb_deg : 1 ≤ b.natDegree := natDegree_pos_of_isPrimitive_not_isUnit hb_prim hnb
      have hsum : P.natDegree = a.natDegree + b.natDegree := by
        rw [hab, Polynomial.natDegree_mul ha_prim.ne_zero hb_prim.ne_zero]
      obtain ⟨Q, hQ_prim, hQ_irr, hQ_deg, hQ_dvd⟩ :=
        ih a.natDegree (by omega) a rfl ha_prim ha_deg
      exact ⟨Q, hQ_prim, hQ_irr, hQ_deg, dvd_trans hQ_dvd ⟨b, hab⟩⟩

/-- Every primitive integer polynomial `P` of positive degree splits as `P = Q ^ e * B` where `Q`
is primitive and irreducible over `ℚ`, `1 ≤ e`, `B` is primitive, and `Q ^ e` is coprime to `B`
in `ℚ[X]`. -/
theorem exists_primitive_irreducible_primary_split {P : ℤ[X]} (hP : P.IsPrimitive)
    (hdeg : 1 ≤ P.natDegree) :
    ∃ (Q B : ℤ[X]) (e : ℕ),
      Q.IsPrimitive ∧ Irreducible (Q.map (Int.castRingHom ℚ)) ∧ 1 ≤ Q.natDegree ∧
      1 ≤ e ∧ B.IsPrimitive ∧ P = Q ^ e * B ∧
      IsCoprime ((Q ^ e).map (Int.castRingHom ℚ)) (B.map (Int.castRingHom ℚ)) := by
  classical
  obtain ⟨Q, hQ_prim, hQ_irr, hQ_deg, hQ_dvd⟩ := exists_primitive_irreducible_dvd hP hdeg
  let e : ℕ := Nat.findGreatest (fun k => Q ^ k ∣ P) P.natDegree
  have he1 : 1 ≤ e := Nat.le_findGreatest hdeg (by simpa using hQ_dvd)
  have he_dvd : Q ^ e ∣ P := Nat.findGreatest_spec (P := fun k => Q ^ k ∣ P) (Nat.zero_le _)
    (by simp)
  rcases he_dvd with ⟨B, hPB⟩
  have hB_prim : B.IsPrimitive := Polynomial.isPrimitive_of_dvd hP ⟨Q ^ e, mul_comm (Q ^ e) B ▸ hPB⟩
  have hnot_dvdZ : ¬ (Q ∣ B) := by
    intro hQB
    rcases hQB with ⟨C₀, hBC⟩
    have hdvd_succ : Q ^ (e + 1) ∣ P := ⟨C₀, by rw [hPB, hBC, pow_succ]; ring⟩
    have hle_deg : e + 1 ≤ P.natDegree := by
      have hQpow_ne : Q ^ (e + 1) ≠ 0 := pow_ne_zero _ hQ_prim.ne_zero
      have hdeg_le : (Q ^ (e + 1)).natDegree ≤ P.natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd_succ hP.ne_zero
      rw [Polynomial.natDegree_pow] at hdeg_le
      nlinarith
    have hle_e : e + 1 ≤ e := Nat.le_findGreatest hle_deg hdvd_succ
    omega
  have hnot_dvdQ : ¬ (Q.map (Int.castRingHom ℚ) ∣ B.map (Int.castRingHom ℚ)) := by
    rwa [← Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast Q B hQ_prim]
  have hcopQ : IsCoprime (Q.map (Int.castRingHom ℚ)) (B.map (Int.castRingHom ℚ)) :=
    hQ_irr.coprime_iff_not_dvd.mpr hnot_dvdQ
  have hcop_pow : IsCoprime ((Q ^ e).map (Int.castRingHom ℚ)) (B.map (Int.castRingHom ℚ)) := by
    rw [Polynomial.map_pow]
    exact hcopQ.pow_left
  exact ⟨Q, B, e, hQ_prim, hQ_irr, hQ_deg, he1, hB_prim, hPB, hcop_pow⟩

/-- **Gel'fond's Primary-Factor Extraction Inequality:**
for every `ω : ℂ` and every nonzero `P : ℤ[X]` with `1 ≤ P.natDegree`, there exist a primitive
irreducible `Q : ℤ[X]` (`1 ≤ Q.natDegree`) and `e ≥ 1` with `Q ^ e ∣ P` such that
`‖aeval ω (Q ^ e)‖ ≤ ‖aeval ω P‖ * exp((gelfondConst ω / 2) * (t(P)^2 - t(Q^e)^2))`. -/
theorem gelfond_primary_factor_extraction (ω : ℂ) {P : ℤ[X]} (hdeg : 1 ≤ P.natDegree) :
    ∃ (Q : ℤ[X]) (e : ℕ),
      Q.IsPrimitive ∧ Irreducible (Q.map (Int.castRingHom ℚ)) ∧ 1 ≤ Q.natDegree ∧
      1 ≤ e ∧ Q ^ e ∣ P ∧
      ‖aeval ω (Q ^ e)‖ ≤
        ‖aeval ω P‖ * Real.exp ((gelfondConst ω / 2) * (polySizeInt P ^ 2 - polySizeInt (Q ^ e) ^ 2)) := by
  -- First reduce to primitive polynomials by strong induction on `natDegree`.
  suffices hprim : ∀ n : ℕ, ∀ F : ℤ[X], F.natDegree = n → F.IsPrimitive → 1 ≤ F.natDegree →
      ∃ (Q : ℤ[X]) (e : ℕ),
        Q.IsPrimitive ∧ Irreducible (Q.map (Int.castRingHom ℚ)) ∧ 1 ≤ Q.natDegree ∧
        1 ≤ e ∧ Q ^ e ∣ F ∧
        ‖aeval ω (Q ^ e)‖ ≤
          ‖aeval ω F‖ * Real.exp ((gelfondConst ω / 2) * (polySizeInt F ^ 2 - polySizeInt (Q ^ e) ^ 2)) by
    have hP0 : P ≠ 0 := fun h => by simp [h] at hdeg
    have hP1_prim : P.primPart.IsPrimitive := P.isPrimitive_primPart
    have hP1_deg : P.primPart.natDegree = P.natDegree := P.natDegree_primPart
    obtain ⟨Q, e, hQp, hQi, hQd, he1, hdvd1, hbd1⟩ :=
      hprim P.natDegree P.primPart hP1_deg hP1_prim (by omega)
    have hP_eq : C P.content * P.primPart = P := P.eq_C_content_mul_primPart.symm
    have hcont_ne : P.content ≠ 0 := (Polynomial.content_eq_zero_iff.not).mpr hP0
    have hcont_ge1 : (1 : ℝ) ≤ ‖((P.content : ℤ) : ℂ)‖ := by
      rw [Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs hcont_ne
    have hnorm_le : ‖aeval ω P.primPart‖ ≤ ‖aeval ω P‖ := by
      have hev : aeval ω P = ((P.content : ℤ) : ℂ) * aeval ω P.primPart := by
        conv_lhs => rw [← hP_eq]
        rw [map_mul, aeval_C]
        rfl
      rw [hev, norm_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) hcont_ge1
    have ht_le : polySizeInt P.primPart ≤ polySizeInt P := polySizeInt_primPart_le hP0
    have ht0 : 0 ≤ polySizeInt P.primPart := polySizeInt_nonneg_of_ne_zero hP1_prim.ne_zero
    have hexp_le :
        Real.exp ((gelfondConst ω / 2) * (polySizeInt P.primPart ^ 2 - polySizeInt (Q ^ e) ^ 2)) ≤
        Real.exp ((gelfondConst ω / 2) * (polySizeInt P ^ 2 - polySizeInt (Q ^ e) ^ 2)) := by
      refine Real.exp_le_exp.mpr ?_
      have hα : 0 ≤ gelfondConst ω / 2 := by linarith [gelfondConst_pos ω]
      have hsq : polySizeInt P.primPart ^ 2 ≤ polySizeInt P ^ 2 := by nlinarith
      nlinarith
    refine ⟨Q, e, hQp, hQi, hQd, he1, dvd_trans hdvd1 (Polynomial.primPart_dvd P), ?_⟩
    exact hbd1.trans (mul_le_mul hnorm_le hexp_le (by positivity) (norm_nonneg _))
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro F hn hF_prim hF_deg
    obtain ⟨Q, B, e, hQ_prim, hQ_irr, hQ_deg, he1, hB_prim, hFB, hcop⟩ :=
      exists_primitive_irreducible_primary_split hF_prim hF_deg
    set A : ℤ[X] := Q ^ e
    have hA0 : A ≠ 0 := pow_ne_zero e hQ_prim.ne_zero
    have hB0 : B ≠ 0 := hB_prim.ne_zero
    have hA_deg : 1 ≤ A.natDegree := by
      rw [Polynomial.natDegree_pow]
      nlinarith
    have hF_size : polySizeInt F = polySizeInt A + polySizeInt B := by
      rw [hFB, polySizeInt_mul hA0 hB0]
    have hF_eval : ‖aeval ω F‖ = ‖aeval ω A‖ * ‖aeval ω B‖ := by
      rw [hFB, map_mul, norm_mul]
    by_cases hB_deg0 : B.natDegree = 0
    · have hBC : B = C (B.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hB_deg0
      have hBu : IsUnit (B.coeff 0) := hB_prim (B.coeff 0) (by rw [← hBC])
      have hBabs : ‖((B.coeff 0 : ℤ) : ℂ)‖ = 1 := by
        rcases Int.isUnit_iff.mp hBu with h1 | hm1
        · simp [h1]
        · simp [hm1]
      have hB_eval1 : ‖aeval ω B‖ = 1 := by
        rw [hBC, aeval_C]
        simpa using hBabs
      have hB_mahler1 : polyMahlerInt B = 1 := by
        unfold polyMahlerInt
        rw [hBC, Polynomial.map_C, Polynomial.mahlerMeasure_const]
        simpa using hBabs
      have hB_size0 : polySizeInt B = 0 := by
        unfold polySizeInt
        rw [hB_deg0, hB_mahler1]
        simp
      refine ⟨Q, e, hQ_prim, hQ_irr, hQ_deg, he1, ⟨B, hFB⟩, ?_⟩
      rw [hF_eval, hB_eval1, mul_one, hF_size, hB_size0, add_zero, sub_self, mul_zero,
        Real.exp_zero, mul_one]
    · have hB_deg : 1 ≤ B.natDegree := by omega
      have hlow := coprime_max_eval_ge_exp_neg_polySize hA_deg hB_deg hcop ω
      have htA0 : 0 ≤ polySizeInt A := polySizeInt_nonneg_of_ne_zero hA0
      have htB0 : 0 ≤ polySizeInt B := polySizeInt_nonneg_of_ne_zero hB0
      have hα0 : 0 < gelfondConst ω := gelfondConst_pos ω
      by_cases hAB : ‖aeval ω A‖ ≤ ‖aeval ω B‖
      · have hB_low : Real.exp (-(gelfondConst ω * polySizeInt A * polySizeInt B)) ≤ ‖aeval ω B‖ := by
          simpa [max_eq_right hAB] using hlow
        have hA_le : ‖aeval ω A‖ ≤
            ‖aeval ω F‖ * Real.exp (gelfondConst ω * polySizeInt A * polySizeInt B) := by
          have h1 : ‖aeval ω A‖ * Real.exp (-(gelfondConst ω * polySizeInt A * polySizeInt B)) ≤
              ‖aeval ω F‖ := by
            rw [hF_eval]
            exact mul_le_mul_of_nonneg_left hB_low (norm_nonneg _)
          have h2 := mul_le_mul_of_nonneg_right h1
            (Real.exp_pos (gelfondConst ω * polySizeInt A * polySizeInt B)).le
          rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h2
        have hexp_le :
            Real.exp (gelfondConst ω * polySizeInt A * polySizeInt B) ≤
            Real.exp ((gelfondConst ω / 2) * (polySizeInt F ^ 2 - polySizeInt A ^ 2)) := by
          refine Real.exp_le_exp.mpr ?_
          rw [hF_size]
          nlinarith [sq_nonneg (polySizeInt B)]
        exact ⟨Q, e, hQ_prim, hQ_irr, hQ_deg, he1, ⟨B, hFB⟩,
          hA_le.trans (mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _))⟩
      · have hBA : ‖aeval ω B‖ ≤ ‖aeval ω A‖ := le_of_not_ge hAB
        have hA_low : Real.exp (-(gelfondConst ω * polySizeInt A * polySizeInt B)) ≤ ‖aeval ω A‖ := by
          simpa [max_eq_left hBA] using hlow
        have hB_le : ‖aeval ω B‖ ≤
            ‖aeval ω F‖ * Real.exp (gelfondConst ω * polySizeInt A * polySizeInt B) := by
          have h1 : ‖aeval ω B‖ * Real.exp (-(gelfondConst ω * polySizeInt A * polySizeInt B)) ≤
              ‖aeval ω F‖ := by
            rw [hF_eval, mul_comm (‖aeval ω B‖)]
            exact mul_le_mul_of_nonneg_right hA_low (norm_nonneg _)
          have h2 := mul_le_mul_of_nonneg_right h1
            (Real.exp_pos (gelfondConst ω * polySizeInt A * polySizeInt B)).le
          rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h2
        have hB_lt : B.natDegree < n := by
          have hsum : F.natDegree = A.natDegree + B.natDegree := by
            rw [hFB, Polynomial.natDegree_mul hA0 hB0]
          omega
        obtain ⟨Q', e', hQ'p, hQ'i, hQ'd, he'1, hQ'dvd, hQ'bd⟩ :=
          ih B.natDegree hB_lt B rfl hB_prim hB_deg
        refine ⟨Q', e', hQ'p, hQ'i, hQ'd, he'1, dvd_trans hQ'dvd ⟨A, mul_comm A B ▸ hFB⟩, ?_⟩
        calc ‖aeval ω (Q' ^ e')‖
            ≤ ‖aeval ω B‖ *
                Real.exp ((gelfondConst ω / 2) * (polySizeInt B ^ 2 - polySizeInt (Q' ^ e') ^ 2)) :=
              hQ'bd
          _ ≤ (‖aeval ω F‖ * Real.exp (gelfondConst ω * polySizeInt A * polySizeInt B)) *
                Real.exp ((gelfondConst ω / 2) * (polySizeInt B ^ 2 - polySizeInt (Q' ^ e') ^ 2)) :=
              mul_le_mul_of_nonneg_right hB_le (by positivity)
          _ = ‖aeval ω F‖ *
                Real.exp (gelfondConst ω * polySizeInt A * polySizeInt B +
                  (gelfondConst ω / 2) * (polySizeInt B ^ 2 - polySizeInt (Q' ^ e') ^ 2)) := by
              rw [mul_assoc, ← Real.exp_add]
          _ ≤ ‖aeval ω F‖ *
                Real.exp ((gelfondConst ω / 2) * (polySizeInt F ^ 2 - polySizeInt (Q' ^ e') ^ 2)) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
              rw [hF_size]
              nlinarith [sq_nonneg (polySizeInt A)]

private theorem isAlgebraic_rat_of_int_root {ω : ℂ} {Q : ℤ[X]} (hQ : Q ≠ 0)
    (heval : aeval ω Q = 0) : IsAlgebraic ℚ ω := by
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  refine ⟨Q.map (Int.castRingHom ℚ), (Polynomial.map_eq_zero_iff hinj).not.mpr hQ, ?_⟩
  rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, Polynomial.aeval_map_algebraMap]
  exact heval

private theorem norm_aeval_eq_of_primitive_irreducible_not_isCoprime {Q₁ Q₂ : ℤ[X]} {e₁ e₂ : ℕ}
    (hQ₁p : Q₁.IsPrimitive) (hQ₂p : Q₂.IsPrimitive)
    (hQ₁i : Irreducible (Q₁.map (Int.castRingHom ℚ)))
    (hQ₂i : Irreducible (Q₂.map (Int.castRingHom ℚ)))
    (hnotcop : ¬ IsCoprime ((Q₁ ^ e₁).map (Int.castRingHom ℚ)) ((Q₂ ^ e₂).map (Int.castRingHom ℚ)))
    (ω : ℂ) :
    ‖aeval ω Q₁‖ = ‖aeval ω Q₂‖ ∧ Q₁.natDegree = Q₂.natDegree := by
  have hnotcop1 : ¬ IsCoprime (Q₁.map (Int.castRingHom ℚ)) (Q₂.map (Int.castRingHom ℚ)) := by
    intro hcop
    apply hnotcop
    rw [Polynomial.map_pow, Polynomial.map_pow]
    exact hcop.pow_left.pow_right
  have hdvd12Q : Q₁.map (Int.castRingHom ℚ) ∣ Q₂.map (Int.castRingHom ℚ) := by
    by_contra hndvd
    exact hnotcop1 (hQ₁i.coprime_iff_not_dvd.mpr hndvd)
  have hassocQ : Associated (Q₁.map (Int.castRingHom ℚ)) (Q₂.map (Int.castRingHom ℚ)) :=
    hQ₁i.associated_of_dvd hQ₂i hdvd12Q
  have hdvd21Q : Q₂.map (Int.castRingHom ℚ) ∣ Q₁.map (Int.castRingHom ℚ) := hassocQ.symm.dvd
  have hdvd12Z : Q₁ ∣ Q₂ :=
    (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast Q₁ Q₂ hQ₁p).mpr hdvd12Q
  have hdvd21Z : Q₂ ∣ Q₁ :=
    (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast Q₂ Q₁ hQ₂p).mpr hdvd21Q
  have hassocZ : Associated Q₁ Q₂ := associated_of_dvd_dvd hdvd12Z hdvd21Z
  rcases hassocZ with ⟨u, hu⟩
  have huC : ∃ c : ℤ, IsUnit c ∧ (u : ℤ[X]) = C c := by
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
    refine ⟨(u : ℤ[X]).coeff 0, ?_, Polynomial.eq_C_of_natDegree_eq_zero h0⟩
    have h1 : IsUnit (C ((u : ℤ[X]).coeff 0)) := by
      rw [← Polynomial.eq_C_of_natDegree_eq_zero h0]
      exact u.isUnit
    exact Polynomial.isUnit_C.mp h1
  rcases huC with ⟨c, hc_unit, huc⟩
  have hc_norm : ‖((c : ℤ) : ℂ)‖ = 1 := by
    rcases Int.isUnit_iff.mp hc_unit with rfl | rfl <;> simp
  have hQ₂_eq : Q₂ = Q₁ * C c := by rw [← hu, huc]
  constructor
  · rw [hQ₂_eq, map_mul, norm_mul, aeval_C]
    have hcc : ‖algebraMap ℤ ℂ c‖ = 1 := by simpa using hc_norm
    rw [hcc, mul_one]
  · rw [hQ₂_eq, Polynomial.natDegree_mul_C]
    exact hc_unit.ne_zero

/-- **Gel'fond's Criterion (Irreducible-Sequence Form, Naive Height):**
if `Q : ℕ → ℤ[X]` is a sequence of nonzero polynomials irreducible over `ℚ` with
`deg(Q_N) + log H(Q_N) ≤ σ_N`, where `σ` is monotone with `σ(N+1) ≤ C * σ(N)` (`1 ≤ C`) and
`σ_N → ∞`, and `‖aeval ω (Q_N)‖ ≤ exp(-K * σ_N^2)` for `K > gelfondConst ω * C`, then
eventually `Q_N(ω) = 0` and **`IsAlgebraic ℚ ω`**. -/
theorem gelfond_criterion_irreducible {ω : ℂ} {Q : ℕ → ℤ[X]} {σ : ℕ → ℝ} {C K : ℝ}
    (hC : 1 ≤ C) (hK : gelfondConst ω * C < K)
    (hσ_mono : Monotone σ) (hσ_step : ∀ N, σ (N + 1) ≤ C * σ N)
    (hσ_top : Tendsto σ atTop atTop)
    (hQ_ne : ∀ N, Q N ≠ 0)
    (hQ_irr : ∀ N, Irreducible ((Q N).map (Int.castRingHom ℚ)))
    (hQ_size : ∀ N, polyNaiveSizeInt (Q N) ≤ σ N)
    (hQ_eval : ∀ N, ‖aeval ω (Q N)‖ ≤ Real.exp (-K * σ N ^ 2)) :
    (∃ N₀, aeval ω (Q N₀) = 0 ∧ Q N₀ ≠ 0) ∧ IsAlgebraic ℚ ω := by
  have hα : 0 < gelfondConst ω := gelfondConst_pos ω
  have hK_pos : 0 < K := lt_of_le_of_lt (by positivity) hK
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hσ_top.eventually (Filter.eventually_ge_atTop (1 : ℝ)))
  have hdeg_pos : ∀ N, 1 ≤ (Q N).natDegree := by
    intro N
    have hQ_nu : ¬ IsUnit ((Q N).map (Int.castRingHom ℚ)) := (hQ_irr N).not_isUnit
    by_contra h0
    have hd0 : (Q N).natDegree = 0 := by omega
    have hCeq : Q N = Polynomial.C ((Q N).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hc0 : (Q N).coeff 0 ≠ 0 := by
      intro hz
      exact hQ_ne N (by rw [hCeq, hz, C_0])
    apply hQ_nu
    rw [hCeq, Polynomial.map_C]
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by simpa using hc0))
  -- Every consecutive pair `N, N + 1` (for `N ≥ N₀`) cannot be coprime over `ℚ`.
  have hnotcop : ∀ N ≥ N₀,
      ¬ IsCoprime ((Q N).map (Int.castRingHom ℚ)) ((Q (N + 1)).map (Int.castRingHom ℚ)) := by
    intro N hN hcop
    have hσ1 : 1 ≤ σ N := hN₀ N hN
    have hlow := coprime_max_eval_ge_exp_neg_polyNaiveSize (hdeg_pos N) (hdeg_pos (N + 1)) hcop ω
    have hσN_le : σ N ≤ σ (N + 1) := hσ_mono (Nat.le_succ N)
    have hmax_le : max ‖aeval ω (Q N)‖ ‖aeval ω (Q (N + 1))‖ ≤ Real.exp (-K * σ N ^ 2) := by
      refine max_le (hQ_eval N) ((hQ_eval (N + 1)).trans (Real.exp_le_exp.mpr ?_))
      have hsq : σ N ^ 2 ≤ σ (N + 1) ^ 2 := by nlinarith
      nlinarith
    have h1 := hlow.trans hmax_le
    have h2 : -(gelfondConst ω * polyNaiveSizeInt (Q N) * polyNaiveSizeInt (Q (N + 1))) ≤
        -K * σ N ^ 2 := Real.exp_le_exp.mp h1
    have ht1 : 0 ≤ polyNaiveSizeInt (Q N) :=
      (Nat.cast_nonneg _).trans (natDegree_le_polyNaiveSizeInt_of_ne_zero (hQ_ne N))
    have ht2 : 0 ≤ polyNaiveSizeInt (Q (N + 1)) :=
      (Nat.cast_nonneg _).trans (natDegree_le_polyNaiveSizeInt_of_ne_zero (hQ_ne (N + 1)))
    have hprod_le : polyNaiveSizeInt (Q N) * polyNaiveSizeInt (Q (N + 1)) ≤ C * σ N ^ 2 := by
      calc polyNaiveSizeInt (Q N) * polyNaiveSizeInt (Q (N + 1))
          ≤ σ N * σ (N + 1) := mul_le_mul (hQ_size N) (hQ_size (N + 1)) ht2 (by linarith)
        _ ≤ σ N * (C * σ N) := mul_le_mul_of_nonneg_left (hσ_step N) (by linarith)
        _ = C * σ N ^ 2 := by ring
    have hmul_le : gelfondConst ω * polyNaiveSizeInt (Q N) * polyNaiveSizeInt (Q (N + 1)) ≤
        gelfondConst ω * C * σ N ^ 2 := by
      have := mul_le_mul_of_nonneg_left hprod_le hα.le
      linarith
    have hstrict : gelfondConst ω * C * σ N ^ 2 < K * σ N ^ 2 :=
      mul_lt_mul_of_pos_right hK (by nlinarith)
    linarith
  -- Hence all `(Q (N₀ + k)).primPart` have the same evaluation norm at `ω`.
  have hnorm_eq : ∀ k : ℕ, ‖aeval ω (Q N₀).primPart‖ = ‖aeval ω (Q (N₀ + k)).primPart‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ih]
      have hnc := hnotcop (N₀ + k) (by omega)
      have hQ1_prim := (Q (N₀ + k)).isPrimitive_primPart
      have hQ2_prim := (Q (N₀ + k + 1)).isPrimitive_primPart
      have hmap_assoc : ∀ R : ℤ[X], R ≠ 0 →
          Associated (R.primPart.map (Int.castRingHom ℚ)) (R.map (Int.castRingHom ℚ)) := by
        intro R hR0
        have hc0 : R.content ≠ 0 := (Polynomial.content_eq_zero_iff.not).mpr hR0
        have hcQ : (R.content : ℚ) ≠ 0 := by exact_mod_cast hc0
        have heq : R.map (Int.castRingHom ℚ) =
            Polynomial.C (R.content : ℚ) * R.primPart.map (Int.castRingHom ℚ) := by
          conv_lhs => rw [R.eq_C_content_mul_primPart]
          simp
        refine ⟨(Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hcQ)).unit, ?_⟩
        simp [heq, mul_comm]
      have hQ1_irr : Irreducible ((Q (N₀ + k)).primPart.map (Int.castRingHom ℚ)) :=
        (hmap_assoc _ (hQ_ne _)).irreducible_iff.mpr (hQ_irr _)
      have hQ2_irr : Irreducible ((Q (N₀ + k + 1)).primPart.map (Int.castRingHom ℚ)) :=
        (hmap_assoc _ (hQ_ne _)).irreducible_iff.mpr (hQ_irr _)
      have hnc_prim : ¬ IsCoprime (((Q (N₀ + k)).primPart ^ 1).map (Int.castRingHom ℚ))
          (((Q (N₀ + k + 1)).primPart ^ 1).map (Int.castRingHom ℚ)) := by
        simp only [pow_one]
        intro hcop
        apply hnc
        rcases hcop with ⟨a, b, hab⟩
        rcases hmap_assoc _ (hQ_ne (N₀ + k)) with ⟨u₁, hu₁⟩
        rcases hmap_assoc _ (hQ_ne (N₀ + k + 1)) with ⟨u₂, hu₂⟩
        refine ⟨a * (u₁⁻¹ : ℚ[X]ˣ), b * (u₂⁻¹ : ℚ[X]ˣ), ?_⟩
        rw [← hu₁, ← hu₂]
        have h1 : a * (u₁⁻¹ : ℚ[X]ˣ) * ((Q (N₀ + k)).primPart.map (Int.castRingHom ℚ) * (u₁ : ℚ[X]ˣ)) =
            a * (Q (N₀ + k)).primPart.map (Int.castRingHom ℚ) := by
          calc a * (u₁⁻¹ : ℚ[X]ˣ) * ((Q (N₀ + k)).primPart.map (Int.castRingHom ℚ) * (u₁ : ℚ[X]ˣ))
              = a * (Q (N₀ + k)).primPart.map (Int.castRingHom ℚ) * ((u₁⁻¹ : ℚ[X]ˣ) * (u₁ : ℚ[X]ˣ)) := by ring
            _ = a * (Q (N₀ + k)).primPart.map (Int.castRingHom ℚ) := by simp
        have h2 : b * (u₂⁻¹ : ℚ[X]ˣ) * ((Q (N₀ + k + 1)).primPart.map (Int.castRingHom ℚ) * (u₂ : ℚ[X]ˣ)) =
            b * (Q (N₀ + k + 1)).primPart.map (Int.castRingHom ℚ) := by
          calc b * (u₂⁻¹ : ℚ[X]ˣ) * ((Q (N₀ + k + 1)).primPart.map (Int.castRingHom ℚ) * (u₂ : ℚ[X]ˣ))
              = b * (Q (N₀ + k + 1)).primPart.map (Int.castRingHom ℚ) * ((u₂⁻¹ : ℚ[X]ˣ) * (u₂ : ℚ[X]ˣ)) := by ring
            _ = b * (Q (N₀ + k + 1)).primPart.map (Int.castRingHom ℚ) := by simp
        rw [h1, h2, hab]
      exact (norm_aeval_eq_of_primitive_irreducible_not_isCoprime
        hQ1_prim hQ2_prim hQ1_irr hQ2_irr hnc_prim ω).1
  have hprim_zero : aeval ω (Q N₀).primPart = 0 := by
    by_contra hne0
    have hr_pos : 0 < ‖aeval ω (Q N₀).primPart‖ := norm_pos_iff.mpr hne0
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
      (hσ_top.eventually (Filter.eventually_gt_atTop (max 1 (Real.sqrt ((-Real.log ‖aeval ω (Q N₀).primPart‖) / K) + 1))))
    let k : ℕ := M
    have hσM : max 1 (Real.sqrt ((-Real.log ‖aeval ω (Q N₀).primPart‖) / K) + 1) < σ (N₀ + k) :=
      hM (N₀ + k) (by omega)
    have hcont_ne : (Q (N₀ + k)).content ≠ 0 := (Polynomial.content_eq_zero_iff.not).mpr (hQ_ne _)
    have hcont_ge1 : (1 : ℝ) ≤ ‖(((Q (N₀ + k)).content : ℤ) : ℂ)‖ := by
      rw [Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs hcont_ne
    have hprim_le : ‖aeval ω (Q N₀).primPart‖ ≤ Real.exp (-K * σ (N₀ + k) ^ 2) := by
      rw [hnorm_eq k]
      have hev : aeval ω (Q (N₀ + k)) =
          (((Q (N₀ + k)).content : ℤ) : ℂ) * aeval ω (Q (N₀ + k)).primPart := by
        conv_lhs => rw [(Q (N₀ + k)).eq_C_content_mul_primPart]
        rw [map_mul, aeval_C]
        rfl
      have hle : ‖aeval ω (Q (N₀ + k)).primPart‖ ≤ ‖aeval ω (Q (N₀ + k))‖ := by
        rw [hev, norm_mul]
        exact le_mul_of_one_le_left (norm_nonneg _) hcont_ge1
      exact hle.trans (hQ_eval (N₀ + k))
    have hlog_le : Real.log ‖aeval ω (Q N₀).primPart‖ ≤ -K * σ (N₀ + k) ^ 2 := by
      have := Real.log_le_log hr_pos hprim_le
      rwa [Real.log_exp] at this
    have hσ_gt : Real.sqrt ((-Real.log ‖aeval ω (Q N₀).primPart‖) / K) < σ (N₀ + k) := by
      have := lt_of_le_of_lt (le_max_right _ _) hσM
      linarith
    have hσ_pos : 0 < σ (N₀ + k) := lt_of_lt_of_le one_pos (lt_of_le_of_lt (le_max_left _ _) hσM).le
    have hsq_lt : (-Real.log ‖aeval ω (Q N₀).primPart‖) / K < σ (N₀ + k) ^ 2 := by
      by_cases hneg : (-Real.log ‖aeval ω (Q N₀).primPart‖) / K ≤ 0
      · exact lt_of_le_of_lt hneg (sq_pos_of_pos hσ_pos)
      · push Not at hneg
        have := Real.sq_sqrt hneg.le
        nlinarith [Real.sqrt_nonneg ((-Real.log ‖aeval ω (Q N₀).primPart‖) / K)]
    have hmul_lt := (div_lt_iff₀ hK_pos).mp hsq_lt
    linarith
  have hQN0_zero : aeval ω (Q N₀) = 0 := by
    conv_lhs => rw [(Q N₀).eq_C_content_mul_primPart]
    rw [map_mul, hprim_zero, mul_zero]
  exact ⟨⟨N₀, hQN0_zero, hQ_ne N₀⟩, isAlgebraic_rat_of_int_root (hQ_ne N₀) hQN0_zero⟩

/-- **Gel'fond's Full Algebraic-Approximation Criterion (1949) for Arbitrary Nonzero Polynomials
(Mahler-size form):**
if `P : ℕ → ℤ[X]` is ANY sequence of nonzero integer polynomials (no irreducibility or
squarefreeness required!) with `polySizeInt (P N) ≤ σ N` (`σ` monotone, `σ(N+1) ≤ C * σ(N)` for
`1 ≤ C`, `σ → ∞`) and `‖aeval ω (P N)‖ ≤ exp(-K * σ N ^ 2)` for `K > gelfondConst ω * (C + 1/2)`,
then there exists a primitive irreducible `Q : ℤ[X]` with `aeval ω Q = 0`, and in particular
**`IsAlgebraic ℚ ω`**. -/
theorem gelfond_criterion_mahler {ω : ℂ} {P : ℕ → ℤ[X]} {σ : ℕ → ℝ} {C K : ℝ}
    (hC : 1 ≤ C) (hK : gelfondConst ω * (C + 1 / 2) < K)
    (hσ_mono : Monotone σ) (hσ_step : ∀ N, σ (N + 1) ≤ C * σ N)
    (hσ_top : Tendsto σ atTop atTop)
    (hP_ne : ∀ N, P N ≠ 0)
    (hP_size : ∀ N, polySizeInt (P N) ≤ σ N)
    (hP_eval : ∀ N, ‖aeval ω (P N)‖ ≤ Real.exp (-K * σ N ^ 2)) :
    (∃ Q : ℤ[X], Q.IsPrimitive ∧ Irreducible (Q.map (Int.castRingHom ℚ)) ∧ aeval ω Q = 0) ∧
      IsAlgebraic ℚ ω := by
  have hα : 0 < gelfondConst ω := gelfondConst_pos ω
  have hK_half : gelfondConst ω * C < K - gelfondConst ω / 2 := by linarith
  have hK_sub_pos : 0 < K - gelfondConst ω / 2 := lt_of_le_of_lt (by positivity) hK_half
  have hK_pos : 0 < K := by linarith
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hσ_top.eventually (Filter.eventually_ge_atTop (1 : ℝ)))
  -- For `N ≥ N₀`, `‖aeval ω (P N)‖ < 1`, which forces `1 ≤ (P N).natDegree`.
  have hdeg_pos : ∀ N ≥ N₀, 1 ≤ (P N).natDegree := by
    intro N hN
    have hσ1 : 1 ≤ σ N := hN₀ N hN
    have hσ_sq : 1 ≤ σ N ^ 2 := by nlinarith
    have hlt1 : ‖aeval ω (P N)‖ < 1 := by
      refine (hP_eval N).trans_lt ?_
      rw [Real.exp_lt_one_iff]
      nlinarith
    by_contra h0
    have hd0 : (P N).natDegree = 0 := by omega
    have hCeq : P N = Polynomial.C ((P N).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hc0 : (P N).coeff 0 ≠ 0 := by
      intro hz
      exact hP_ne N (by rw [hCeq, hz, C_0])
    have hge1 : (1 : ℝ) ≤ ‖aeval ω (P N)‖ := by
      rw [hCeq, aeval_C]
      change (1 : ℝ) ≤ ‖(((P N).coeff 0 : ℤ) : ℂ)‖
      rw [Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs hc0
    linarith
  -- Extract a primary factor `Q_k ^ e_k ∣ P (N₀ + k)` for every `k : ℕ`.
  have hex : ∀ k : ℕ,
      ∃ (Q : ℤ[X]) (e : ℕ),
        Q.IsPrimitive ∧ Irreducible (Q.map (Int.castRingHom ℚ)) ∧ 1 ≤ Q.natDegree ∧
        1 ≤ e ∧ Q ^ e ∣ P (N₀ + k) ∧
        ‖aeval ω (Q ^ e)‖ ≤ Real.exp (-(K - gelfondConst ω / 2) * σ (N₀ + k) ^ 2) := by
    intro k
    obtain ⟨Q, e, hQp, hQi, hQd, he1, hdvd, hbd⟩ :=
      gelfond_primary_factor_extraction ω (hdeg_pos (N₀ + k) (by omega))
    refine ⟨Q, e, hQp, hQi, hQd, he1, hdvd, ?_⟩
    have hP0 := hP_ne (N₀ + k)
    have hP_sz0 : 0 ≤ polySizeInt (P (N₀ + k)) := polySizeInt_nonneg_of_ne_zero hP0
    have hP_sz : polySizeInt (P (N₀ + k)) ≤ σ (N₀ + k) := hP_size (N₀ + k)
    have hQe_sz0 : 0 ≤ polySizeInt (Q ^ e) :=
      polySizeInt_nonneg_of_ne_zero (pow_ne_zero e hQp.ne_zero)
    calc ‖aeval ω (Q ^ e)‖
        ≤ ‖aeval ω (P (N₀ + k))‖ *
            Real.exp ((gelfondConst ω / 2) *
              (polySizeInt (P (N₀ + k)) ^ 2 - polySizeInt (Q ^ e) ^ 2)) := hbd
      _ ≤ Real.exp (-K * σ (N₀ + k) ^ 2) *
            Real.exp ((gelfondConst ω / 2) * σ (N₀ + k) ^ 2) := by
          refine mul_le_mul (hP_eval (N₀ + k)) (Real.exp_le_exp.mpr ?_) (by positivity) (by positivity)
          have hsq : polySizeInt (P (N₀ + k)) ^ 2 ≤ σ (N₀ + k) ^ 2 := by nlinarith
          nlinarith [sq_nonneg (polySizeInt (Q ^ e))]
      _ = Real.exp (-(K - gelfondConst ω / 2) * σ (N₀ + k) ^ 2) := by
          rw [← Real.exp_add]
          congr 1
          ring
  choose Q e hQp hQi hQd he1 hdvd hQeval using hex
  -- Consecutive primary factors `Q k ^ e k` and `Q (k + 1) ^ e (k + 1)` cannot be coprime over `ℚ`.
  have hnotcop : ∀ k : ℕ,
      ¬ IsCoprime (((Q k) ^ (e k)).map (Int.castRingHom ℚ))
          (((Q (k + 1)) ^ (e (k + 1))).map (Int.castRingHom ℚ)) := by
    intro k hcop
    have hσ1 : 1 ≤ σ (N₀ + k) := hN₀ (N₀ + k) (by omega)
    have hσ_le : σ (N₀ + k) ≤ σ (N₀ + k + 1) := hσ_mono (by omega)
    have hd1 : 1 ≤ ((Q k) ^ (e k)).natDegree := by
      rw [Polynomial.natDegree_pow]
      nlinarith [he1 k, hQd k]
    have hd2 : 1 ≤ ((Q (k + 1)) ^ (e (k + 1))).natDegree := by
      rw [Polynomial.natDegree_pow]
      nlinarith [he1 (k + 1), hQd (k + 1)]
    have hlow := coprime_max_eval_ge_exp_neg_polySize hd1 hd2 hcop ω
    have hmax_le :
        max ‖aeval ω ((Q k) ^ (e k))‖ ‖aeval ω ((Q (k + 1)) ^ (e (k + 1)))‖ ≤
        Real.exp (-(K - gelfondConst ω / 2) * σ (N₀ + k) ^ 2) := by
      refine max_le (hQeval k) ?_
      refine (hQeval (k + 1)).trans (Real.exp_le_exp.mpr ?_)
      have hsq : σ (N₀ + k) ^ 2 ≤ σ (N₀ + (k + 1)) ^ 2 := by
        have hstep' : σ (N₀ + k) ≤ σ (N₀ + (k + 1)) := hσ_mono (by omega)
        nlinarith
      nlinarith
    have h1 := Real.exp_le_exp.mp (hlow.trans hmax_le)
    have ht1_le : polySizeInt ((Q k) ^ (e k)) ≤ σ (N₀ + k) :=
      (polySizeInt_le_of_dvd (hP_ne (N₀ + k)) (hdvd k)).trans (hP_size (N₀ + k))
    have ht2_le : polySizeInt ((Q (k + 1)) ^ (e (k + 1))) ≤ σ (N₀ + (k + 1)) :=
      (polySizeInt_le_of_dvd (hP_ne (N₀ + (k + 1))) (hdvd (k + 1))).trans (hP_size (N₀ + (k + 1)))
    have ht1_0 : 0 ≤ polySizeInt ((Q k) ^ (e k)) :=
      polySizeInt_nonneg_of_ne_zero (pow_ne_zero _ (hQp k).ne_zero)
    have ht2_0 : 0 ≤ polySizeInt ((Q (k + 1)) ^ (e (k + 1))) :=
      polySizeInt_nonneg_of_ne_zero (pow_ne_zero _ (hQp (k + 1)).ne_zero)
    have hstep_k : σ (N₀ + (k + 1)) ≤ C * σ (N₀ + k) := by
      have : N₀ + (k + 1) = (N₀ + k) + 1 := by omega
      rw [this]
      exact hσ_step (N₀ + k)
    have hprod : polySizeInt ((Q k) ^ (e k)) * polySizeInt ((Q (k + 1)) ^ (e (k + 1))) ≤
        C * σ (N₀ + k) ^ 2 := by
      calc polySizeInt ((Q k) ^ (e k)) * polySizeInt ((Q (k + 1)) ^ (e (k + 1)))
          ≤ σ (N₀ + k) * σ (N₀ + (k + 1)) := mul_le_mul ht1_le ht2_le ht2_0 (by linarith)
        _ ≤ σ (N₀ + k) * (C * σ (N₀ + k)) := mul_le_mul_of_nonneg_left hstep_k (by linarith)
        _ = C * σ (N₀ + k) ^ 2 := by ring
    have hmul_le : gelfondConst ω * polySizeInt ((Q k) ^ (e k)) *
        polySizeInt ((Q (k + 1)) ^ (e (k + 1))) ≤ gelfondConst ω * C * σ (N₀ + k) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hprod hα.le
      linarith
    have hstrict : gelfondConst ω * C * σ (N₀ + k) ^ 2 <
        (K - gelfondConst ω / 2) * σ (N₀ + k) ^ 2 :=
      mul_lt_mul_of_pos_right hK_half (by nlinarith)
    linarith
  -- By induction, `‖aeval ω (Q 0)‖ = ‖aeval ω (Q k)‖` for all `k`.
  have hnorm_eq : ∀ k : ℕ, ‖aeval ω (Q 0)‖ = ‖aeval ω (Q k)‖ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [ih]
      exact (norm_aeval_eq_of_primitive_irreducible_not_isCoprime
        (hQp k) (hQp (k + 1)) (hQi k) (hQi (k + 1)) (hnotcop k) ω).1
  -- Conclude `aeval ω (Q 0) = 0` since `‖Q 0 (ω)‖ ^ (e k) ≤ exp(-(K - α/2) * σ(N₀+k)^2)` with `e k ≤ σ(N₀+k)`.
  have hQ0_zero : aeval ω (Q 0) = 0 := by
    by_contra hne0
    have hr_pos : 0 < ‖aeval ω (Q 0)‖ := norm_pos_iff.mpr hne0
    have hpow_le : ∀ k : ℕ,
        ‖aeval ω (Q 0)‖ ^ (e k) ≤ Real.exp (-(K - gelfondConst ω / 2) * σ (N₀ + k) ^ 2) := by
      intro k
      have h1 : ‖aeval ω ((Q k) ^ (e k))‖ = ‖aeval ω (Q 0)‖ ^ (e k) := by
        rw [map_pow, norm_pow, hnorm_eq k]
      rw [← h1]
      exact hQeval k
    have he_le_σ : ∀ k : ℕ, (e k : ℝ) ≤ σ (N₀ + k) := by
      intro k
      have hdeg_le : ((Q k) ^ (e k)).natDegree ≤ (P (N₀ + k)).natDegree :=
        Polynomial.natDegree_le_of_dvd (hdvd k) (hP_ne (N₀ + k))
      rw [Polynomial.natDegree_pow] at hdeg_le
      have he_le_nat : e k ≤ (P (N₀ + k)).natDegree := by nlinarith [hQd k]
      have h1 : (e k : ℝ) ≤ ((P (N₀ + k)).natDegree : ℝ) := by exact_mod_cast he_le_nat
      exact h1.trans ((natDegree_le_polySizeInt_of_ne_zero (hP_ne (N₀ + k))).trans (hP_size (N₀ + k)))
    by_cases hr1 : 1 ≤ ‖aeval ω (Q 0)‖
    · have h1 := hpow_le 0
      have hge1 : (1 : ℝ) ≤ ‖aeval ω (Q 0)‖ ^ (e 0) := one_le_pow₀ hr1
      have hσ1 : 1 ≤ σ (N₀ + 0) := hN₀ _ (by omega)
      have hσ_sq : 1 ≤ σ (N₀ + 0) ^ 2 := by nlinarith
      have hlt1 : Real.exp (-(K - gelfondConst ω / 2) * σ (N₀ + 0) ^ 2) < 1 := by
        rw [Real.exp_lt_one_iff]
        nlinarith
      linarith
    · push Not at hr1
      have hlog_neg : Real.log ‖aeval ω (Q 0)‖ < 0 := Real.log_neg hr_pos hr1
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
        (hσ_top.eventually (Filter.eventually_gt_atTop (max 1 ((-Real.log ‖aeval ω (Q 0)‖) / (K - gelfondConst ω / 2) + 1))))
      have hσM := hM (N₀ + M) (by omega)
      have hσ_pos : 0 < σ (N₀ + M) := lt_of_lt_of_le one_pos (lt_of_le_of_lt (le_max_left _ _) hσM).le
      have hlog_pow : (e M : ℝ) * Real.log ‖aeval ω (Q 0)‖ ≤
          -(K - gelfondConst ω / 2) * σ (N₀ + M) ^ 2 := by
        have := Real.log_le_log (pow_pos hr_pos (e M)) (hpow_le M)
        rwa [Real.log_pow, Real.log_exp] at this
      have hσ_log : σ (N₀ + M) * Real.log ‖aeval ω (Q 0)‖ ≤
          (e M : ℝ) * Real.log ‖aeval ω (Q 0)‖ :=
        mul_le_mul_of_nonpos_right (he_le_σ M) hlog_neg.le
      have hdiv_le : Real.log ‖aeval ω (Q 0)‖ ≤ -(K - gelfondConst ω / 2) * σ (N₀ + M) := by
        nlinarith
      have hgt : (-Real.log ‖aeval ω (Q 0)‖) / (K - gelfondConst ω / 2) < σ (N₀ + M) := by
        have := lt_of_le_of_lt (le_max_right _ _) hσM
        linarith
      have hmul_lt := (div_lt_iff₀ hK_sub_pos).mp hgt
      linarith
  exact ⟨⟨Q 0, hQp 0, hQi 0, hQ0_zero⟩, isAlgebraic_rat_of_int_root (hQp 0).ne_zero hQ0_zero⟩

/-- **Gel'fond's Full Algebraic-Approximation Criterion (1949) for Arbitrary Nonzero Polynomials
(Naive Coefficient-Height Form):**
if `P : ℕ → ℤ[X]` is ANY sequence of nonzero integer polynomials with
`deg(P N) + log H(P N) ≤ σ N` (`σ` monotone, `σ(N+1) ≤ C * σ(N)` for `1 ≤ C`, `σ → ∞`) and
`‖aeval ω (P N)‖ ≤ exp(-K * σ N ^ 2)` for `K > (9 / 4) * gelfondConst ω * (C + 1 / 2)`, then
there exists a primitive irreducible `Q : ℤ[X]` with `aeval ω Q = 0`, and **`IsAlgebraic ℚ ω`**. -/
theorem gelfond_criterion {ω : ℂ} {P : ℕ → ℤ[X]} {σ : ℕ → ℝ} {C K : ℝ}
    (hC : 1 ≤ C) (hK : (9 / 4 : ℝ) * gelfondConst ω * (C + 1 / 2) < K)
    (hσ_mono : Monotone σ) (hσ_step : ∀ N, σ (N + 1) ≤ C * σ N)
    (hσ_top : Tendsto σ atTop atTop)
    (hP_ne : ∀ N, P N ≠ 0)
    (hP_size : ∀ N, polyNaiveSizeInt (P N) ≤ σ N)
    (hP_eval : ∀ N, ‖aeval ω (P N)‖ ≤ Real.exp (-K * σ N ^ 2)) :
    (∃ Q : ℤ[X], Q.IsPrimitive ∧ Irreducible (Q.map (Int.castRingHom ℚ)) ∧ aeval ω Q = 0) ∧
      IsAlgebraic ℚ ω := by
  let σ' : ℕ → ℝ := fun N => (3 / 2 : ℝ) * σ N
  let K' : ℝ := (4 / 9 : ℝ) * K
  refine gelfond_criterion_mahler (ω := ω) (P := P) (σ := σ') (C := C) (K := K') hC ?_ ?_ ?_ ?_
    hP_ne ?_ ?_
  · dsimp only [K']; linarith
  · intro a b hab
    exact mul_le_mul_of_nonneg_left (hσ_mono hab) (by norm_num)
  · intro N
    dsimp only [σ']
    have := mul_le_mul_of_nonneg_left (hσ_step N) (by norm_num : (0 : ℝ) ≤ 3 / 2)
    linarith
  · exact Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3 / 2) hσ_top
  · intro N
    exact (polySizeInt_le_three_halves_polyNaiveSizeInt (hP_ne N)).trans
      (mul_le_mul_of_nonneg_left (hP_size N) (by norm_num))
  · intro N
    have heq : -K' * σ' N ^ 2 = -K * σ N ^ 2 := by
      dsimp only [K', σ']
      ring
    rw [heq]
    exact hP_eval N

/-- Eventually-valid form of Gel'fond's Criterion (`gelfond_criterion_eventually`):
all size, growth, and approximation hypotheses need only hold for `N ≥ N₀`. -/
theorem gelfond_criterion_eventually {ω : ℂ} {P : ℕ → ℤ[X]} {σ : ℕ → ℝ} {C K : ℝ} {N₀ : ℕ}
    (hC : 1 ≤ C) (hK : (9 / 4 : ℝ) * gelfondConst ω * (C + 1 / 2) < K)
    (hσ_mono : ∀ N ≥ N₀, σ N ≤ σ (N + 1))
    (hσ_step : ∀ N ≥ N₀, σ (N + 1) ≤ C * σ N)
    (hσ_top : Tendsto σ atTop atTop)
    (hP_ne : ∀ N ≥ N₀, P N ≠ 0)
    (hP_size : ∀ N ≥ N₀, polyNaiveSizeInt (P N) ≤ σ N)
    (hP_eval : ∀ N ≥ N₀, ‖aeval ω (P N)‖ ≤ Real.exp (-K * σ N ^ 2)) :
    (∃ Q : ℤ[X], Q.IsPrimitive ∧ Irreducible (Q.map (Int.castRingHom ℚ)) ∧ aeval ω Q = 0) ∧
      IsAlgebraic ℚ ω := by
  let P' : ℕ → ℤ[X] := fun k => P (N₀ + k)
  let σ' : ℕ → ℝ := fun k => σ (N₀ + k)
  refine gelfond_criterion (ω := ω) (P := P') (σ := σ') (C := C) (K := K) hC hK ?_ ?_ ?_ ?_ ?_ ?_
  · refine monotone_nat_of_le_succ fun k => ?_
    simpa [σ', Nat.add_assoc] using hσ_mono (N₀ + k) (by omega)
  · intro k
    simpa [σ', Nat.add_assoc] using hσ_step (N₀ + k) (by omega)
  · exact hσ_top.comp (by simpa [add_comm] using Filter.tendsto_add_atTop_nat N₀)
  · intro k; exact hP_ne (N₀ + k) (by omega)
  · intro k; exact hP_size (N₀ + k) (by omega)
  · intro k; exact hP_eval (N₀ + k) (by omega)

/-! ## Section 5: Concrete Resultant Checks & O3 Hypothesis-Necessity Witnesses -/

/-- Concrete coprime quadratic resultant: `Res(X^2 - 1, X^2 - 2) = 1` over `ℤ`, hence
`X^2 - 1` and `X^2 - 2` are coprime in `ℚ[X]`. -/
theorem concrete_resultant_quad_coprime :
    ((X ^ 2 - 1 : ℤ[X]).resultant (X ^ 2 - 2)) = 1 ∧
      IsCoprime ((X ^ 2 - 1 : ℤ[X]).map (Int.castRingHom ℚ))
        ((X ^ 2 - 2 : ℤ[X]).map (Int.castRingHom ℚ)) := by
  have h1 : (X ^ 2 - 1 : ℤ[X]) = (X - 1) * (X + 1) := by ring
  have hdeg1 : (X ^ 2 - 1 : ℤ[X]).natDegree = 2 := by compute_degree!
  have hdeg2 : (X ^ 2 - 2 : ℤ[X]).natDegree = 2 := by compute_degree!
  have hres : ((X ^ 2 - 1 : ℤ[X]).resultant (X ^ 2 - 2)) = 1 := by
    rw [hdeg1, hdeg2, h1]
    have hd1 : (X - 1 : ℤ[X]).natDegree = 1 := by compute_degree!
    have hd2 : (X + 1 : ℤ[X]).natDegree = 1 := by compute_degree!
    have hmul := Polynomial.resultant_mul_left (X - 1 : ℤ[X]) (X + 1) (X ^ 2 - 2) 2 (by omega)
    rw [hd1, hd2] at hmul
    rw [hmul]
    have hl : (X - 1 : ℤ[X]).resultant (X ^ 2 - 2) 1 2 = (X ^ 2 - 2 : ℤ[X]).eval 1 := by
      simpa only [Polynomial.C_1] using Polynomial.resultant_X_sub_C_left (X ^ 2 - 2 : ℤ[X]) 2 (1 : ℤ) (by omega)
    have hr : (X + 1 : ℤ[X]).resultant (X ^ 2 - 2) 1 2 = (X ^ 2 - 2 : ℤ[X]).eval (-1) := by
      simpa only [Polynomial.C_1] using Polynomial.resultant_X_add_C_left (X ^ 2 - 2 : ℤ[X]) 2 (1 : ℤ) (by omega)
    rw [hl, hr]
    norm_num
  refine ⟨hres, ?_⟩
  by_contra hnc
  have hne : (X ^ 2 - 1 : ℤ[X]) ≠ 0 ∨ (X ^ 2 - 2 : ℤ[X]) ≠ 0 := by
    left
    intro h0
    rw [h0] at hdeg1
    simp at hdeg1
  have h0 := (resultant_int_eq_zero_iff (X ^ 2 - 1) (X ^ 2 - 2)).mpr ⟨hne, hnc⟩
  omega

/-- Concrete non-coprime quadratic resultant: `Res(X^2 - 1, X^2 - 3 X + 2) = 0` (common root `1`). -/
theorem concrete_resultant_quad_common_root :
    ((X ^ 2 - 1 : ℤ[X]).resultant (X ^ 2 - 3 * X + 2)) = 0 := by
  have h1 : (X ^ 2 - 1 : ℤ[X]) = (X - 1) * (X + 1) := by ring
  have hdeg1 : (X ^ 2 - 1 : ℤ[X]).natDegree = 2 := by compute_degree!
  have hdeg2 : (X ^ 2 - 3 * X + 2 : ℤ[X]).natDegree = 2 := by compute_degree!
  rw [hdeg1, hdeg2, h1]
  have hd1 : (X - 1 : ℤ[X]).natDegree = 1 := by compute_degree!
  have hd2 : (X + 1 : ℤ[X]).natDegree = 1 := by compute_degree!
  have hmul := Polynomial.resultant_mul_left (X - 1 : ℤ[X]) (X + 1) (X ^ 2 - 3 * X + 2) 2 (by omega)
  rw [hd1, hd2] at hmul
  rw [hmul]
  have hl : (X - 1 : ℤ[X]).resultant (X ^ 2 - 3 * X + 2) 1 2 =
      (X ^ 2 - 3 * X + 2 : ℤ[X]).eval 1 := by
    simpa only [Polynomial.C_1] using Polynomial.resultant_X_sub_C_left (X ^ 2 - 3 * X + 2 : ℤ[X]) 2 (1 : ℤ) (by omega)
  rw [hl]
  norm_num

/-- Concrete quadratic resultant-discriminant identity over `ℤ`:
for `p = C a * X^2 + C b * X + C c` (`a ≠ 0`),
`p.resultant p.derivative 2 1 = -a * (b^2 - 4 * a * c)`. -/
theorem concrete_resultant_quadratic_disc {a b c : ℤ} (ha : a ≠ 0) :
    let p : ℤ[X] := C a * X ^ 2 + C b * X + C c
    p.resultant p.derivative 2 1 = -a * (b ^ 2 - 4 * a * c) := by
  intro p
  have hdeg : p.degree = 2 := by
    dsimp only [p]
    compute_degree!
  have hnat : p.natDegree = 2 := Polynomial.natDegree_eq_of_degree_eq_some hdeg
  have hpos : 0 < p.degree := by rw [hdeg]; decide
  have hres := Polynomial.resultant_deriv hpos
  rw [hnat] at hres
  have hdisc := Polynomial.discr_of_degree_eq_two hdeg
  have hc0 : p.coeff 0 = c := by
    simp only [p, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; simp
  have hc1 : p.coeff 1 = b := by
    simp only [p, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; simp
  have hc2 : p.coeff 2 = a := by
    simp only [p, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; simp
  have hlead : p.leadingCoeff = a := by rw [Polynomial.leadingCoeff, hnat, hc2]
  rw [hdisc, hc0, hc1, hc2, hlead] at hres
  simpa [mul_comm, mul_left_comm, mul_assoc] using hres

/-- O3 necessity witness: coprimality cannot be dropped in `resultant_int_ne_zero_of_isCoprime`
(even for two nonzero positive-degree integer polynomials). -/
theorem o3_coprime_needed_for_resultant_ne_zero :
    ∃ f g : ℤ[X], 1 ≤ f.natDegree ∧ 1 ≤ g.natDegree ∧ f.resultant g = 0 := by
  refine ⟨X ^ 2 - 1, X ^ 2 - 3 * X + 2, ?_, ?_, concrete_resultant_quad_common_root⟩
  · have h : (X ^ 2 - 1 : ℤ[X]).natDegree = 2 := by compute_degree!
    omega
  · have h : (X ^ 2 - 3 * X + 2 : ℤ[X]).natDegree = 2 := by compute_degree!
    omega

/-- Transcendence bridge: any real number transcendental over `ℤ` is not algebraic over `ℚ`
when embedded in `ℂ`. -/
theorem not_isAlgebraic_rat_complex_of_transcendental_int {x : ℝ}
    (ht : Transcendental ℤ x) : ¬ IsAlgebraic ℚ (x : ℂ) := by
  intro halg
  rcases halg with ⟨p, hp_ne, hp_evalC⟩
  have hp_evalR : aeval x p = 0 := by
    apply Complex.ofReal_injective
    have hmap : ((aeval x p : ℝ) : ℂ) = aeval (x : ℂ) p := by
      have h := Polynomial.aeval_algHom_apply
        (Algebra.ofId ℝ ℂ |>.restrictScalars ℚ) x p
      simpa using h.symm
    rw [hmap, hp_evalC, Complex.ofReal_zero]
  let D : ℕ := ∏ i ∈ p.support, (p.coeff i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => (p.coeff i).pos
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let q : ℤ[X] :=
    ∑ i ∈ p.support, C ((p.coeff i).num * ((D / (p.coeff i).den : ℕ) : ℤ)) * X ^ i
  have hq_map : q.map (Int.castRingHom ℚ) = C (D : ℚ) * p := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    have hq_coeff : q.coeff k =
        if k ∈ p.support then (p.coeff k).num * ((D / (p.coeff k).den : ℕ) : ℤ) else 0 := by
      have hsum : q.coeff k =
          ∑ i ∈ p.support, (C ((p.coeff i).num * ((D / (p.coeff i).den : ℕ) : ℤ)) * X ^ i).coeff k :=
        map_sum (Polynomial.lcoeff ℤ k) _ _
      rw [hsum]
      simp_rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs with hk
      · rw [Finset.sum_eq_single k]
        · simp
        · intro b _ hbk; simp [Ne.symm hbk]
        · intro h; exact absurd hk h
      · refine Finset.sum_eq_zero fun b hb => ?_
        have hne : k ≠ b := fun h => hk (h ▸ hb)
        simp [hne]
    rw [hq_coeff]
    split_ifs with hk
    · have hdvd : (p.coeff k).den ∣ D := Finset.dvd_prod_of_mem _ hk
      have hden_ne : ((p.coeff k).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (p.coeff k).pos.ne'
      have hmulD : ((D / (p.coeff k).den : ℕ) : ℚ) * ((p.coeff k).den : ℚ) = (D : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hrat : (p.coeff k) = ((p.coeff k).num : ℚ) / ((p.coeff k).den : ℚ) :=
        (Rat.num_div_den (p.coeff k)).symm
      change (((p.coeff k).num * ((D / (p.coeff k).den : ℕ) : ℤ) : ℤ) : ℚ) = (D : ℚ) * p.coeff k
      rw [Int.cast_mul, Int.cast_natCast]
      conv_rhs => rw [hrat]
      field_simp [hden_ne]
      rw [mul_assoc, hmulD]
    · have hp0 : p.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
      simp [hp0]
  have hq_ne : q ≠ 0 := by
    intro h0
    have hCp : C (D : ℚ) * p = 0 := by rw [← hq_map, h0, Polynomial.map_zero]
    have hC_ne : C (D : ℚ) ≠ 0 := Polynomial.C_ne_zero.mpr hD_ne
    exact hp_ne ((mul_eq_zero.mp hCp).resolve_left hC_ne)
  have hq_eval : aeval x q = 0 := by
    have h1 : aeval x (q.map (Int.castRingHom ℚ)) = aeval x q := by
      rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, Polynomial.aeval_map_algebraMap]
    rw [← h1, hq_map, map_mul, hp_evalR, mul_zero]
  exact ht ⟨q, hq_ne, hq_eval⟩

/-- Finite pigeonhole lemma for small real-polynomial values:
for any `ω ∈ [0, 2]` and `d, H ≥ 1`, there exists a nonzero `P : ℤ[X]` with `P.natDegree ≤ d`,
`polySupNormInt P ≤ H`, and `‖aeval (ω : ℂ) P‖ ≤ ((d + 1) * 2 ^ d) / H ^ d`. -/
theorem exists_nonzero_int_poly_pigeonhole {ω : ℝ} (hω0 : 0 ≤ ω) (hω2 : ω ≤ 2)
    {d H : ℕ} (hd : 1 ≤ d) (hH : 1 ≤ H) :
    ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ d ∧ polySupNormInt P ≤ (H : ℝ) ∧
      ‖aeval (ω : ℂ) P‖ ≤ ((d : ℝ) + 1) * (2 : ℝ) ^ d / (H : ℝ) ^ d := by
  classical
  let L : ℝ := ((d : ℝ) + 1) * (H : ℝ) * (2 : ℝ) ^ d
  have hL_pos : 0 < L := by positivity
  let M : ℕ := (H + 1) ^ (d + 1) - 1
  have hpow_ge : 2 ≤ (H + 1) ^ (d + 1) := by
    calc 2 ≤ 2 ^ (d + 1) := by
          have : 2 ^ 1 ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          simpa using this
      _ ≤ (H + 1) ^ (d + 1) := Nat.pow_le_pow_left (by omega) _
  have hM_pos : 0 < M := by omega
  let val : (Fin (d + 1) → Fin (H + 1)) → ℝ :=
    fun a => ∑ i : Fin (d + 1), ((a i : ℕ) : ℝ) * ω ^ (i : ℕ)
  have hval_nonneg : ∀ a, 0 ≤ val a := fun a =>
    Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hω0 _)
  have hval_le : ∀ a, val a ≤ L := by
    intro a
    calc val a = ∑ i : Fin (d + 1), ((a i : ℕ) : ℝ) * ω ^ (i : ℕ) := rfl
      _ ≤ ∑ _i : Fin (d + 1), (H : ℝ) * (2 : ℝ) ^ d := by
          refine Finset.sum_le_sum fun i _ => ?_
          have ha_le : ((a i : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (a i).isLt
          have hw_le : ω ^ (i : ℕ) ≤ (2 : ℝ) ^ d := by
            calc ω ^ (i : ℕ) ≤ (2 : ℝ) ^ (i : ℕ) := pow_le_pow_left₀ hω0 hω2 _
              _ ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) (Nat.lt_succ_iff.mp i.isLt)
          exact mul_le_mul ha_le hw_le (pow_nonneg hω0 _) (Nat.cast_nonneg H)
      _ = L := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, L]
          push_cast
          ring
  let bin : (Fin (d + 1) → Fin (H + 1)) → Fin M :=
    fun a => ⟨min (M - 1) ⌊(val a / L) * (M : ℝ)⌋₊, by omega⟩
  have hcard : Fintype.card (Fin M) < Fintype.card (Fin (d + 1) → Fin (H + 1)) := by
    simp only [Fintype.card_fin, Fintype.card_fun, M]
    omega
  obtain ⟨a₁, a₂, hne, hbin⟩ := Fintype.exists_ne_map_eq_of_card_lt bin hcard
  have hdiff_le : |val a₁ - val a₂| ≤ L / (M : ℝ) := by
    set x₁ : ℝ := (val a₁ / L) * (M : ℝ)
    set x₂ : ℝ := (val a₂ / L) * (M : ℝ)
    have hx₁0 : 0 ≤ x₁ := mul_nonneg (div_nonneg (hval_nonneg a₁) hL_pos.le) (Nat.cast_nonneg M)
    have hx₂0 : 0 ≤ x₂ := mul_nonneg (div_nonneg (hval_nonneg a₂) hL_pos.le) (Nat.cast_nonneg M)
    have hx₁M : x₁ ≤ (M : ℝ) := by
      have : val a₁ / L ≤ 1 := (div_le_one hL_pos).mpr (hval_le a₁)
      nlinarith
    have hx₂M : x₂ ≤ (M : ℝ) := by
      have : val a₂ / L ≤ 1 := (div_le_one hL_pos).mpr (hval_le a₂)
      nlinarith
    have hmin_eq : min (M - 1) ⌊x₁⌋₊ = min (M - 1) ⌊x₂⌋₊ := congrArg Fin.val hbin
    have hx_dist : |x₁ - x₂| ≤ 1 := by
      by_cases hlt : min (M - 1) ⌊x₁⌋₊ < M - 1
      · have h1 : ⌊x₁⌋₊ < M - 1 := by omega
        have h2 : ⌊x₂⌋₊ < M - 1 := by omega
        have hfl : ⌊x₁⌋₊ = ⌊x₂⌋₊ := by omega
        have h1_lo : (⌊x₁⌋₊ : ℝ) ≤ x₁ := Nat.floor_le hx₁0
        have h1_hi : x₁ < (⌊x₁⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x₁
        have h2_lo : (⌊x₁⌋₊ : ℝ) ≤ x₂ := by rw [hfl]; exact Nat.floor_le hx₂0
        have h2_hi : x₂ < (⌊x₁⌋₊ : ℝ) + 1 := by rw [hfl]; exact Nat.lt_floor_add_one x₂
        rw [abs_le]
        constructor <;> linarith
      · have h1 : M - 1 ≤ ⌊x₁⌋₊ := by omega
        have h2 : M - 1 ≤ ⌊x₂⌋₊ := by omega
        have hM1 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
          rw [Nat.cast_sub hM_pos, Nat.cast_one]
        have h1_lo : (M : ℝ) - 1 ≤ x₁ := by
          rw [← hM1]
          exact (Nat.cast_le.mpr h1).trans (Nat.floor_le hx₁0)
        have h2_lo : (M : ℝ) - 1 ≤ x₂ := by
          rw [← hM1]
          exact (Nat.cast_le.mpr h2).trans (Nat.floor_le hx₂0)
        rw [abs_le]
        constructor <;> linarith
    have hM_real_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hscale : |x₁ - x₂| = |val a₁ - val a₂| * ((M : ℝ) / L) := by
      dsimp only [x₁, x₂]
      rw [show val a₁ / L * (M : ℝ) - val a₂ / L * (M : ℝ) = (val a₁ - val a₂) * ((M : ℝ) / L) by ring,
        abs_mul, abs_of_pos (div_pos hM_real_pos hL_pos)]
    rw [hscale] at hx_dist
    have hmul := mul_le_mul_of_nonneg_right hx_dist (div_pos hL_pos hM_real_pos).le
    have hcancel : (M : ℝ) / L * (L / (M : ℝ)) = 1 := by field_simp [hL_pos.ne', hM_real_pos.ne']
    rw [mul_assoc, hcancel, mul_one, one_mul] at hmul
    exact hmul
  let P : ℤ[X] := ∑ i : Fin (d + 1), C (((a₁ i : ℕ) : ℤ) - ((a₂ i : ℕ) : ℤ)) * X ^ (i : ℕ)
  have hP_coeff : ∀ k : ℕ, P.coeff k =
      if hk : k < d + 1 then ((a₁ ⟨k, hk⟩ : ℕ) : ℤ) - ((a₂ ⟨k, hk⟩ : ℕ) : ℤ) else 0 := by
    intro k
    have hsum : P.coeff k =
        ∑ i : Fin (d + 1), (C (((a₁ i : ℕ) : ℤ) - ((a₂ i : ℕ) : ℤ)) * X ^ (i : ℕ)).coeff k :=
      map_sum (Polynomial.lcoeff ℤ k) _ _
    rw [hsum]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro b _ hb
        have hne' : k ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine Finset.sum_eq_zero fun b _ => ?_
      have hne' : k ≠ (b : ℕ) := fun h => hk (h ▸ b.isLt)
      simp [hne']
  have hP_ne : P ≠ 0 := by
    intro h0
    apply hne
    funext i
    have hc : P.coeff (i : ℕ) = 0 := by rw [h0, Polynomial.coeff_zero]
    rw [hP_coeff, dite_eq_left i.isLt] at hc
    have heq : ((a₁ i : ℕ) : ℤ) = ((a₂ i : ℕ) : ℤ) := sub_eq_zero.mp hc
    exact Fin.ext (Int.ofNat.inj heq)
  have hP_deg : P.natDegree ≤ d := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [hP_coeff, dite_eq_right (by omega)]
  have hP_sup : polySupNormInt P ≤ (H : ℝ) := by
    unfold polySupNormInt
    obtain ⟨k, hk⟩ := (P.map (Int.castRingHom ℂ)).exists_eq_supNorm
    rw [hk, Polynomial.coeff_map, Int.coe_castRingHom, Complex.norm_intCast, hP_coeff]
    split_ifs with hkd
    · have h1 : (0 : ℝ) ≤ ((a₁ ⟨k, hkd⟩ : ℕ) : ℝ) := Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ ((a₂ ⟨k, hkd⟩ : ℕ) : ℝ) := Nat.cast_nonneg _
      have h1H : ((a₁ ⟨k, hkd⟩ : ℕ) : ℝ) ≤ (H : ℝ) := by
        exact_mod_cast Nat.lt_succ_iff.mp (a₁ ⟨k, hkd⟩).isLt
      have h2H : ((a₂ ⟨k, hkd⟩ : ℕ) : ℝ) ≤ (H : ℝ) := by
        exact_mod_cast Nat.lt_succ_iff.mp (a₂ ⟨k, hkd⟩).isLt
      push_cast
      rw [abs_le]
      constructor <;> linarith
    · simp
  have hP_eval : ‖aeval (ω : ℂ) P‖ = |val a₁ - val a₂| := by
    have h1 : aeval (ω : ℂ) P = ((val a₁ - val a₂ : ℝ) : ℂ) := by
      simp only [P, map_sum, map_mul, aeval_C, map_pow, aeval_X, val]
      push_cast
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [h1, Complex.norm_real, Real.norm_eq_abs]
  have hHM_le : H * H ^ d ≤ M := by
    have hpow_succ : H ^ (d + 1) + 1 ≤ (H + 1) ^ (d + 1) := by
      calc H ^ (d + 1) + 1 = H * H ^ d + 1 := by rw [pow_succ']
        _ ≤ H * H ^ d + H ^ d := Nat.add_le_add_left (Nat.one_le_pow d H hH) _
        _ = (H + 1) * H ^ d := by ring
        _ ≤ (H + 1) * (H + 1) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ H) d)
        _ = (H + 1) ^ (d + 1) := (pow_succ' (H + 1) d).symm
    have : H * H ^ d = H ^ (d + 1) := (pow_succ' H d).symm
    omega
  have hL_div : L / (M : ℝ) ≤ ((d : ℝ) + 1) * (2 : ℝ) ^ d / (H : ℝ) ^ d := by
    have hM_real_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hHd_pos : (0 : ℝ) < (H : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr hH) d
    rw [div_le_div_iff₀ hM_real_pos hHd_pos]
    have hHM_real : (H : ℝ) * (H : ℝ) ^ d ≤ (M : ℝ) := by exact_mod_cast hHM_le
    have hfact_pos : 0 ≤ ((d : ℝ) + 1) * (2 : ℝ) ^ d := by positivity
    have hmul := mul_le_mul_of_nonneg_left hHM_real hfact_pos
    dsimp only [L]
    linarith
  exact ⟨P, hP_ne, hP_deg, hP_sup, by rw [hP_eval]; exact hdiff_le.trans hL_div⟩

private theorem liouville2_bounds : 0 ≤ liouvilleNumber 2 ∧ liouvilleNumber 2 ≤ 2 := by
  have hm : (1 : ℝ) < 2 := by norm_num
  have hsplit := LiouvilleNumber.partialSum_add_remainder hm 0
  have hps : LiouvilleNumber.partialSum 2 0 = 1 / 2 := by
    simp [LiouvilleNumber.partialSum]
  have hrem_pos : 0 < LiouvilleNumber.remainder 2 0 := LiouvilleNumber.remainder_pos hm 0
  have hrem_lt : LiouvilleNumber.remainder 2 0 < 1 := by
    have h := LiouvilleNumber.remainder_lt' 0 hm
    norm_num [Nat.factorial] at h
    exact h
  constructor <;> linarith

/-- **O3 Hypothesis-Necessity Witness 1 (Quadratic Exponent `σ_N ^ 2` Is Necessary):**
for EVERY `c > 0`, replacing `σ N ^ 2` by linear `c * σ N` in Gel'fond's Criterion fails:
for the transcendental number `ω = liouvilleNumber 2`, there exist nonzero `P : ℕ → ℤ[X]` and
monotone `σ : ℕ → ℝ` with `σ (N + 1) ≤ 2 * σ N`, `σ → ∞`, BOTH `polyNaiveSizeInt (P N) ≤ σ N`
and `polySizeInt (P N) ≤ σ N`, and `‖aeval ω (P N)‖ ≤ exp(-c * σ N)` for all `N`, yet
`¬ IsAlgebraic ℚ ω`. -/
theorem o3_linear_exponent_fails_for_all_c {c : ℝ} (hc : 0 < c) :
    ∃ (ω : ℂ) (P : ℕ → ℤ[X]) (σ : ℕ → ℝ),
      Monotone σ ∧ (∀ N, σ (N + 1) ≤ 2 * σ N) ∧ Tendsto σ atTop atTop ∧
      (∀ N, P N ≠ 0) ∧
      (∀ N, polyNaiveSizeInt (P N) ≤ σ N) ∧
      (∀ N, polySizeInt (P N) ≤ σ N) ∧
      (∀ N, ‖aeval ω (P N)‖ ≤ Real.exp (-c * σ N)) ∧
      ¬ IsAlgebraic ℚ ω := by
  let x : ℝ := liouvilleNumber 2
  have hx_trans : Transcendental ℤ x := transcendental_liouvilleNumber (by norm_num)
  have hx_not_alg : ¬ IsAlgebraic ℚ (x : ℂ) :=
    not_isAlgebraic_rat_complex_of_transcendental_int hx_trans
  have hx_bounds : 0 ≤ x ∧ x ≤ 2 := liouville2_bounds
  let d : ℕ := max 1 (Nat.ceil (2 * c) + 1)
  have hd1 : 1 ≤ d := le_max_left _ _
  have hd_gt : 2 * c < (d : ℝ) := by
    have h1 : Nat.ceil (2 * c) + 1 ≤ d := le_max_right _ _
    have h2 : 2 * c ≤ (Nat.ceil (2 * c) : ℝ) := Nat.le_ceil _
    have h3 : ((Nat.ceil (2 * c) : ℝ) + 1) ≤ (d : ℝ) := by exact_mod_cast h1
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith
    calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2e
      _ = 1 := Real.log_exp 1
  let B₀ : ℝ := Real.log (((d : ℝ) + 1) * (2 : ℝ) ^ d) + (3 / 2 : ℝ) * c * (d : ℝ)
  let N₀ : ℕ := max 1 (Nat.ceil (max 0 B₀ / ((c / 2) * Real.log 2)) + 1)
  have hex : ∀ N : ℕ, ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ d ∧
      polySupNormInt P ≤ ((2 ^ (N + N₀) : ℕ) : ℝ) ∧
      ‖aeval (x : ℂ) P‖ ≤ ((d : ℝ) + 1) * (2 : ℝ) ^ d / ((2 ^ (N + N₀) : ℕ) : ℝ) ^ d := by
    intro N
    exact exists_nonzero_int_poly_pigeonhole hx_bounds.1 hx_bounds.2 hd1
      (Nat.one_le_pow _ 2 (by omega))
  choose P hP_ne hP_deg hP_sup hP_eval using hex
  let σ : ℕ → ℝ := fun N => (3 / 2 : ℝ) * ((d : ℝ) + ((N + N₀ : ℕ) : ℝ) * Real.log 2)
  refine ⟨(x : ℂ), P, σ, ?_, ?_, ?_, hP_ne, ?_, ?_, ?_, hx_not_alg⟩
  · intro a b hab
    dsimp only [σ]
    have hab' : ((a + N₀ : ℕ) : ℝ) ≤ ((b + N₀ : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hab N₀
    nlinarith
  · intro N
    dsimp only [σ]
    have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have hN_nonneg : (0 : ℝ) ≤ ((N + N₀ : ℕ) : ℝ) := Nat.cast_nonneg _
    have hsucc : (((N + 1) + N₀ : ℕ) : ℝ) = ((N + N₀ : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hsucc]
    nlinarith
  · have hlin : Tendsto (fun N : ℕ => ((N + N₀ : ℕ) : ℝ) * Real.log 2) atTop atTop := by
      have h1 : Tendsto (fun N : ℕ => ((N + N₀ : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat N₀)
      exact h1.atTop_mul_const hlog2_pos
    exact Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3 / 2)
      (Filter.tendsto_atTop_add_const_left atTop (d : ℝ) hlin)
  · intro N
    have hsup_pos : 0 < polySupNormInt (P N) :=
      lt_of_lt_of_le one_pos (one_le_polySupNormInt_of_ne_zero (hP_ne N))
    have hlog_le : Real.log (polySupNormInt (P N)) ≤ ((N + N₀ : ℕ) : ℝ) * Real.log 2 := by
      calc Real.log (polySupNormInt (P N))
          ≤ Real.log (((2 ^ (N + N₀) : ℕ) : ℝ)) := Real.log_le_log hsup_pos (hP_sup N)
        _ = Real.log ((2 : ℝ) ^ (N + N₀)) := by push_cast; rfl
        _ = ((N + N₀ : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (N + N₀)
    have hdeg_real : ((P N).natDegree : ℝ) ≤ (d : ℝ) := by exact_mod_cast hP_deg N
    have hns_le : polyNaiveSizeInt (P N) ≤ (d : ℝ) + ((N + N₀ : ℕ) : ℝ) * Real.log 2 := by
      unfold polyNaiveSizeInt
      linarith
    have hnn : 0 ≤ (d : ℝ) + ((N + N₀ : ℕ) : ℝ) * Real.log 2 := by positivity
    dsimp only [σ]
    linarith
  · intro N
    have hsup_pos : 0 < polySupNormInt (P N) :=
      lt_of_lt_of_le one_pos (one_le_polySupNormInt_of_ne_zero (hP_ne N))
    have hlog_le : Real.log (polySupNormInt (P N)) ≤ ((N + N₀ : ℕ) : ℝ) * Real.log 2 := by
      calc Real.log (polySupNormInt (P N))
          ≤ Real.log (((2 ^ (N + N₀) : ℕ) : ℝ)) := Real.log_le_log hsup_pos (hP_sup N)
        _ = Real.log ((2 : ℝ) ^ (N + N₀)) := by push_cast; rfl
        _ = ((N + N₀ : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (N + N₀)
    have hdeg_real : ((P N).natDegree : ℝ) ≤ (d : ℝ) := by exact_mod_cast hP_deg N
    have hns_le : polyNaiveSizeInt (P N) ≤ (d : ℝ) + ((N + N₀ : ℕ) : ℝ) * Real.log 2 := by
      unfold polyNaiveSizeInt
      linarith
    exact (polySizeInt_le_three_halves_polyNaiveSizeInt (hP_ne N)).trans
      (mul_le_mul_of_nonneg_left hns_le (by norm_num))
  · intro N
    have hCpos : 0 < ((d : ℝ) + 1) * (2 : ℝ) ^ d := by positivity
    have hpow_eq : (((2 ^ (N + N₀) : ℕ) : ℝ) ^ d) =
        Real.exp ((d : ℝ) * ((N + N₀ : ℕ) : ℝ) * Real.log 2) := by
      push_cast
      rw [← pow_mul]
      conv_lhs => rw [show (2 : ℝ) = Real.exp (Real.log 2) from (Real.exp_log (by norm_num)).symm]
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hrew : ((d : ℝ) + 1) * (2 : ℝ) ^ d / ((2 ^ (N + N₀) : ℕ) : ℝ) ^ d =
        Real.exp (Real.log (((d : ℝ) + 1) * (2 : ℝ) ^ d) -
          (d : ℝ) * ((N + N₀ : ℕ) : ℝ) * Real.log 2) := by
      rw [hpow_eq, Real.exp_sub, Real.exp_log hCpos]
    refine (hP_eval N).trans ?_
    rw [hrew]
    refine Real.exp_le_exp.mpr ?_
    have hN0_ge : max 0 B₀ / ((c / 2) * Real.log 2) ≤ ((N + N₀ : ℕ) : ℝ) := by
      have h1 : Nat.ceil (max 0 B₀ / ((c / 2) * Real.log 2)) ≤ N + N₀ := by
        have : Nat.ceil (max 0 B₀ / ((c / 2) * Real.log 2)) + 1 ≤ N₀ := le_max_right _ _
        omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hdenom_pos : 0 < (c / 2) * Real.log 2 := by positivity
    have hB0_le : B₀ ≤ ((c / 2) * Real.log 2) * ((N + N₀ : ℕ) : ℝ) := by
      have h1 := (div_le_iff₀ hdenom_pos).mp hN0_ge
      have h2 : B₀ ≤ max 0 B₀ := le_max_right 0 B₀
      linarith
    have hdiff_d : c / 2 ≤ (d : ℝ) - (3 / 2 : ℝ) * c := by linarith
    have hmul_N : (c / 2) * (((N + N₀ : ℕ) : ℝ) * Real.log 2) ≤
        ((d : ℝ) - (3 / 2 : ℝ) * c) * (((N + N₀ : ℕ) : ℝ) * Real.log 2) :=
      mul_le_mul_of_nonneg_right hdiff_d (by positivity)
    dsimp only [σ, B₀] at hB0_le ⊢
    linarith

/-- **O3 Hypothesis-Necessity Witness 2 (Linear Exponent Fails Even for Primitive Irreducible
Linear Polynomials):**
for `ω = liouvilleNumber 2` (transcendental), there exist primitive irreducible linear polynomials
`Q : ℕ → ℤ[X]` (`deg = 1`) and monotone `σ : ℕ → ℝ` with `σ (N + 1) ≤ 2 * σ N`, `σ → ∞`,
`polyNaiveSizeInt (Q N) ≤ σ N`, and `‖aeval ω (Q N)‖ ≤ exp(-(1 / 2) * σ N)`, yet
`¬ IsAlgebraic ℚ ω`. -/
theorem o3_linear_exponent_fails_irreducible_linear :
    ∃ (ω : ℂ) (Q : ℕ → ℤ[X]) (σ : ℕ → ℝ),
      Monotone σ ∧ (∀ N, σ (N + 1) ≤ 2 * σ N) ∧ Tendsto σ atTop atTop ∧
      (∀ N, (Q N).IsPrimitive ∧ Irreducible ((Q N).map (Int.castRingHom ℚ)) ∧ (Q N).natDegree = 1) ∧
      (∀ N, polyNaiveSizeInt (Q N) ≤ σ N) ∧
      (∀ N, ‖aeval ω (Q N)‖ ≤ Real.exp (-(1 / 2 : ℝ) * σ N)) ∧
      ¬ IsAlgebraic ℚ ω := by
  let x : ℝ := liouvilleNumber 2
  have hx_not_alg : ¬ IsAlgebraic ℚ (x : ℂ) :=
    not_isAlgebraic_rat_complex_of_transcendental_int (transcendental_liouvilleNumber (by norm_num))
  have hx_bounds : 0 ≤ x ∧ x ≤ 2 := liouville2_bounds
  have hex : ∀ N : ℕ, ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ 1 ∧
      polySupNormInt P ≤ ((2 ^ (N + 10) : ℕ) : ℝ) ∧
      ‖aeval (x : ℂ) P‖ ≤ ((1 : ℝ) + 1) * (2 : ℝ) ^ 1 / ((2 ^ (N + 10) : ℕ) : ℝ) ^ 1 :=
    fun N => exists_nonzero_int_poly_pigeonhole hx_bounds.1 hx_bounds.2 le_rfl
      (Nat.one_le_pow _ 2 (by omega))
  choose P hP_ne hP_deg hP_sup hP_eval using hex
  let Q : ℕ → ℤ[X] := fun N => (P N).primPart
  let σ : ℕ → ℝ := fun N => 1 + ((N + 10 : ℕ) : ℝ) * Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2e
      _ = 1 := Real.log_exp 1
  have hlog2_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hP_deg1 : ∀ N, (P N).natDegree = 1 := by
    intro N
    have hlt1 : ‖aeval (x : ℂ) (P N)‖ < 1 := by
      refine (hP_eval N).trans_lt ?_
      have hpow : (1024 : ℝ) ≤ ((2 ^ (N + 10) : ℕ) : ℝ) := by
        have : 2 ^ 10 ≤ 2 ^ (N + 10) := Nat.pow_le_pow_right (by omega) (by omega)
        exact_mod_cast this
      rw [pow_one, div_lt_one (by linarith)]
      linarith
    have hpos : 1 ≤ (P N).natDegree := by
      by_contra h0
      have hd0 : (P N).natDegree = 0 := by omega
      have hCeq : P N = C ((P N).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
      have hc0 : (P N).coeff 0 ≠ 0 := fun hz => hP_ne N (by rw [hCeq, hz, C_0])
      have hge1 : (1 : ℝ) ≤ ‖aeval (x : ℂ) (P N)‖ := by
        rw [hCeq, aeval_C]
        change (1 : ℝ) ≤ ‖(((P N).coeff 0 : ℤ) : ℂ)‖
        rw [Complex.norm_intCast]
        exact_mod_cast Int.one_le_abs hc0
      linarith
    have := hP_deg N
    omega
  have hQ_sup_le : ∀ N, polySupNormInt (Q N) ≤ polySupNormInt (P N) := by
    intro N
    unfold polySupNormInt
    obtain ⟨k, hk⟩ := ((Q N).map (Int.castRingHom ℂ)).exists_eq_supNorm
    rw [hk, Polynomial.coeff_map, Int.coe_castRingHom, Complex.norm_intCast]
    have hcont_ne : (P N).content ≠ 0 := (Polynomial.content_eq_zero_iff.not).mpr (hP_ne N)
    have hcont_ge1 : (1 : ℝ) ≤ |((P N).content : ℝ)| := by exact_mod_cast Int.one_le_abs hcont_ne
    have hcoeff_eq : (P N).coeff k = (P N).content * (Q N).coeff k := by
      conv_lhs => rw [(P N).eq_C_content_mul_primPart]
      rw [Polynomial.coeff_C_mul]
    have h1 : |((Q N).coeff k : ℝ)| ≤ |((P N).coeff k : ℝ)| := by
      rw [hcoeff_eq, Int.cast_mul, abs_mul]
      exact le_mul_of_one_le_left (abs_nonneg _) hcont_ge1
    have h2 : |((P N).coeff k : ℝ)| = ‖((P N).map (Int.castRingHom ℂ)).coeff k‖ := by
      rw [Polynomial.coeff_map, Int.coe_castRingHom, Complex.norm_intCast]
    exact h1.trans (h2.le.trans ((P N).map (Int.castRingHom ℂ) |>.le_supNorm k))
  refine ⟨(x : ℂ), Q, σ, ?_, ?_, ?_, ?_, ?_, ?_, hx_not_alg⟩
  · intro a b hab
    dsimp only [σ]
    have hab' : ((a + 10 : ℕ) : ℝ) ≤ ((b + 10 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hab 10
    nlinarith
  · intro N
    dsimp only [σ]
    have hsucc : (((N + 1) + 10 : ℕ) : ℝ) = ((N + 10 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hsucc]
    nlinarith [Nat.cast_nonneg (α := ℝ) (N + 10)]
  · have h1 : Tendsto (fun N : ℕ => ((N + 10 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 10)
    exact Filter.tendsto_atTop_add_const_left atTop (1 : ℝ) (h1.atTop_mul_const hlog2_pos)
  · intro N
    have hQd : (Q N).natDegree = 1 := by rw [(P N).natDegree_primPart, hP_deg1 N]
    have hQdegQ : ((Q N).map (Int.castRingHom ℚ)).degree = 1 := by
      rw [Polynomial.degree_map_eq_of_injective Int.cast_injective,
        Polynomial.degree_eq_natDegree (P N).isPrimitive_primPart.ne_zero, hQd]
      rfl
    exact ⟨(P N).isPrimitive_primPart, Polynomial.irreducible_of_degree_eq_one hQdegQ, hQd⟩
  · intro N
    have hQd : (Q N).natDegree = 1 := by rw [(P N).natDegree_primPart, hP_deg1 N]
    have hsup_pos : 0 < polySupNormInt (Q N) :=
      lt_of_lt_of_le one_pos (one_le_polySupNormInt_of_ne_zero (P N).isPrimitive_primPart.ne_zero)
    have hlog : Real.log (polySupNormInt (Q N)) ≤ ((N + 10 : ℕ) : ℝ) * Real.log 2 := by
      calc Real.log (polySupNormInt (Q N))
          ≤ Real.log (((2 ^ (N + 10) : ℕ) : ℝ)) :=
            Real.log_le_log hsup_pos ((hQ_sup_le N).trans (hP_sup N))
        _ = Real.log ((2 : ℝ) ^ (N + 10)) := by push_cast; rfl
        _ = ((N + 10 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (N + 10)
    unfold polyNaiveSizeInt
    rw [hQd, Nat.cast_one]
    dsimp only [σ]
    linarith
  · intro N
    have hcont_ne : (P N).content ≠ 0 := (Polynomial.content_eq_zero_iff.not).mpr (hP_ne N)
    have hcont_ge1 : (1 : ℝ) ≤ ‖(((P N).content : ℤ) : ℂ)‖ := by
      rw [Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs hcont_ne
    have hQ_eval : ‖aeval (x : ℂ) (Q N)‖ ≤ ‖aeval (x : ℂ) (P N)‖ := by
      have hev : aeval (x : ℂ) (P N) = (((P N).content : ℤ) : ℂ) * aeval (x : ℂ) (Q N) := by
        conv_lhs => rw [(P N).eq_C_content_mul_primPart]
        rw [map_mul, aeval_C]
        rfl
      rw [hev, norm_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) hcont_ge1
    refine (hQ_eval.trans (hP_eval N)).trans ?_
    have hnum : ((1 : ℝ) + 1) * (2 : ℝ) ^ 1 = (2 : ℝ) ^ 2 := by norm_num
    have hrew : ((1 : ℝ) + 1) * (2 : ℝ) ^ 1 / ((2 ^ (N + 10) : ℕ) : ℝ) ^ 1 =
        Real.exp ((2 - ((N + 10 : ℕ) : ℝ)) * Real.log 2) := by
      rw [hnum, pow_one]
      push_cast
      have h2e : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      conv_lhs => rw [h2e]
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_sub]
      congr 1
      push_cast
      ring
    rw [hrew]
    refine Real.exp_le_exp.mpr ?_
    have hN10 : (10 : ℝ) ≤ ((N + 10 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 10 N
    dsimp only [σ]
    nlinarith

/-! ### Super-Liouville Witness for Necessity of Bounded Step Growth (`σ (N + 1) ≤ C * σ N`) -/

/-- Triply-exponential exponents `a_i := 2 ^ (3 ^ i)` satisfying `a_{i+1} = a_i ^ 3`. -/
def superExp (i : ℕ) : ℕ := 2 ^ (3 ^ i)

/-- Super-Liouville real constant `∑' i, 1 / 2 ^ (2 ^ (3 ^ i))`. -/
noncomputable def superLiouville : ℝ :=
  ∑' i : ℕ, (1 : ℝ) / (2 : ℝ) ^ (superExp i)

theorem superExp_succ (i : ℕ) : superExp (i + 1) = (superExp i) ^ 3 := by
  unfold superExp
  rw [pow_succ, pow_mul]

theorem two_le_superExp (i : ℕ) : 2 ≤ superExp i := by
  unfold superExp
  have h1 : 1 ≤ 3 ^ i := Nat.one_le_pow i 3 (by omega)
  have h2 : 2 ^ 1 ≤ 2 ^ (3 ^ i) := Nat.pow_le_pow_right (by omega) h1
  simpa using h2

theorem add_two_le_superExp (i : ℕ) : i + 2 ≤ superExp i := by
  induction i with
  | zero => simp [superExp]
  | succ i ih =>
    rw [superExp_succ]
    have h2 := two_le_superExp i
    have hcub : superExp i ^ 3 = superExp i * superExp i * superExp i := by ring
    nlinarith

theorem superExp_strictMono : StrictMono superExp := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  rw [superExp_succ]
  have h2 := two_le_superExp i
  have hcub : superExp i ^ 3 = superExp i * superExp i * superExp i := by ring
  nlinarith

theorem superExp_add_le (k j : ℕ) : superExp k + j ≤ superExp (j + k) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hlt : superExp (j + k) < superExp (j + 1 + k) :=
      superExp_strictMono (by omega)
    omega

theorem summable_superLiouville :
    Summable (fun i : ℕ => (1 : ℝ) / (2 : ℝ) ^ (superExp i)) :=
  summable_one_div_pow_of_le (by norm_num : (1 : ℝ) < 2)
    (fun i => (Nat.le_add_right i 2).trans (add_two_le_superExp i))

/-- Exact numerator `p_k` of the `k`-th partial sum `p_k / 2^(superExp k)` of `superLiouville`. -/
def superPartialNum (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (k + 1), 2 ^ (superExp k - superExp i)

theorem superPartialNum_div_eq (k : ℕ) :
    (superPartialNum k : ℝ) / (2 : ℝ) ^ (superExp k) =
      ∑ i ∈ Finset.range (k + 1), (1 : ℝ) / (2 : ℝ) ^ (superExp i) := by
  unfold superPartialNum
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hle : superExp i ≤ superExp k := superExp_strictMono.monotone hik
  have hpow : (2 : ℝ) ^ (superExp k) = (2 : ℝ) ^ (superExp k - superExp i) * (2 : ℝ) ^ (superExp i) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hpow]
  field_simp

theorem superLiouville_sub_partial_pos (k : ℕ) :
    0 < superLiouville - (superPartialNum k : ℝ) / (2 : ℝ) ^ (superExp k) := by
  have hsplit := summable_superLiouville.sum_add_tsum_nat_add (k + 1)
  rw [← superPartialNum_div_eq k] at hsplit
  change (superPartialNum k : ℝ) / (2 : ℝ) ^ (superExp k) +
      ∑' j : ℕ, (1 : ℝ) / (2 : ℝ) ^ (superExp (j + (k + 1))) = superLiouville at hsplit
  have hrem_eq : superLiouville - (superPartialNum k : ℝ) / (2 : ℝ) ^ (superExp k) =
      ∑' j : ℕ, (1 : ℝ) / (2 : ℝ) ^ (superExp (j + (k + 1))) :=
    (eq_sub_of_add_eq' hsplit).symm
  rw [hrem_eq]
  have hrem_sum : Summable (fun j : ℕ => (1 : ℝ) / (2 : ℝ) ^ (superExp (j + (k + 1)))) :=
    (summable_nat_add_iff (f := fun i : ℕ => (1 : ℝ) / (2 : ℝ) ^ (superExp i)) (k + 1)).mpr
      summable_superLiouville
  exact hrem_sum.tsum_pos (fun _ => by positivity) 0 (by positivity)

theorem superLiouville_sub_partial_le (k : ℕ) :
    superLiouville - (superPartialNum k : ℝ) / (2 : ℝ) ^ (superExp k) ≤
      (2 : ℝ) / (2 : ℝ) ^ (superExp (k + 1)) := by
  have hsplit := summable_superLiouville.sum_add_tsum_nat_add (k + 1)
  rw [← superPartialNum_div_eq k] at hsplit
  change (superPartialNum k : ℝ) / (2 : ℝ) ^ (superExp k) +
      ∑' j : ℕ, (1 : ℝ) / (2 : ℝ) ^ (superExp (j + (k + 1))) = superLiouville at hsplit
  have hrem_eq : superLiouville - (superPartialNum k : ℝ) / (2 : ℝ) ^ (superExp k) =
      ∑' j : ℕ, (1 : ℝ) / (2 : ℝ) ^ (superExp (j + (k + 1))) :=
    (eq_sub_of_add_eq' hsplit).symm
  rw [hrem_eq]
  have hrem_sum : Summable (fun j : ℕ => (1 : ℝ) / (2 : ℝ) ^ (superExp (j + (k + 1)))) :=
    (summable_nat_add_iff (f := fun i : ℕ => (1 : ℝ) / (2 : ℝ) ^ (superExp i)) (k + 1)).mpr
      summable_superLiouville
  have hdom_sum : Summable (fun j : ℕ => ((1 / 2 : ℝ) ^ j) * ((1 : ℝ) / (2 : ℝ) ^ (superExp (k + 1)))) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_right _
  have hle : ∑' j : ℕ, (1 : ℝ) / (2 : ℝ) ^ (superExp (j + (k + 1))) ≤
      ∑' j : ℕ, ((1 / 2 : ℝ) ^ j) * ((1 : ℝ) / (2 : ℝ) ^ (superExp (k + 1))) := by
    refine hrem_sum.tsum_le_tsum (fun j => ?_) hdom_sum
    have hexp : superExp (k + 1) + j ≤ superExp (j + (k + 1)) := superExp_add_le (k + 1) j
    have hpow : (2 : ℝ) ^ (superExp (k + 1) + j) ≤ (2 : ℝ) ^ (superExp (j + (k + 1))) :=
      pow_le_pow_right₀ (by norm_num) hexp
    have heq : ((1 / 2 : ℝ) ^ j) * ((1 : ℝ) / (2 : ℝ) ^ (superExp (k + 1))) =
        (1 : ℝ) / (2 : ℝ) ^ (superExp (k + 1) + j) := by
      rw [pow_add, one_div_pow]
      ring
    rw [heq]
    exact one_div_le_one_div_of_le (by positivity) hpow
  refine hle.trans_eq ?_
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
  ring

theorem superPartialNum_lt_pow (k : ℕ) : superPartialNum k < 2 ^ (superExp k) := by
  have hsum_le : ∑ i ∈ Finset.range (k + 1), (1 : ℝ) / (2 : ℝ) ^ (superExp i) < 1 := by
    have hdom : ∑ i ∈ Finset.range (k + 1), (1 : ℝ) / (2 : ℝ) ^ (superExp i) ≤
        ∑ i ∈ Finset.range (k + 1), ((1 / 2 : ℝ) ^ i) * (1 / 4 : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hge := add_two_le_superExp i
      have hpow : (2 : ℝ) ^ (i + 2) ≤ (2 : ℝ) ^ (superExp i) :=
        pow_le_pow_right₀ (by norm_num) hge
      have heq : ((1 / 2 : ℝ) ^ i) * (1 / 4 : ℝ) = (1 : ℝ) / (2 : ℝ) ^ (i + 2) := by
        rw [pow_add, one_div_pow]
        norm_num
        ring
      rw [heq]
      exact one_div_le_one_div_of_le (by positivity) hpow
    have hgeom : ∑ i ∈ Finset.range (k + 1), ((1 / 2 : ℝ) ^ i) * (1 / 4 : ℝ) < 1 / 2 := by
      rw [← Finset.sum_mul]
      have hg : ∑ i ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ i = 2 * (1 - (1 / 2 : ℝ) ^ (k + 1)) := by
        rw [geom_sum_eq (by norm_num)]
        ring
      rw [hg]
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
      linarith
    linarith
  rw [← superPartialNum_div_eq k] at hsum_le
  have hlt_real : (superPartialNum k : ℝ) < (2 : ℝ) ^ (superExp k) :=
    (div_lt_one (by positivity)).mp hsum_le
  exact_mod_cast hlt_real

theorem liouville_superLiouville : Liouville superLiouville := by
  intro n
  let k : ℕ := n + 1
  refine ⟨(superPartialNum k : ℤ), ((2 ^ (superExp k) : ℕ) : ℤ), ?_, ?_, ?_⟩
  · have h2 := two_le_superExp k
    have : 1 < 2 ^ (superExp k) := by
      calc 1 < 2 ^ 1 := by omega
        _ ≤ 2 ^ (superExp k) := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast this
  · push_cast
    have hpos := superLiouville_sub_partial_pos k
    exact ne_of_gt (by simpa [abs_of_pos hpos] using hpos)
  · push_cast
    have hpos := superLiouville_sub_partial_pos k
    rw [abs_of_pos hpos]
    refine (superLiouville_sub_partial_le k).trans_lt ?_
    rw [← pow_mul]
    have ha : superExp k ≥ n + 3 := by
      have h1 := add_two_le_superExp k
      omega
    have hexp_lt : superExp k * n + 1 < superExp (k + 1) := by
      conv_rhs => rw [superExp_succ]
      have h2 := two_le_superExp k
      have hcub : superExp k ^ 3 = superExp k * superExp k * superExp k := by ring
      nlinarith
    have hpow_lt : (2 : ℝ) ^ (superExp k * n + 1) < (2 : ℝ) ^ (superExp (k + 1)) :=
      pow_lt_pow_right₀ (by norm_num) hexp_lt
    rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
    calc (2 : ℝ) * (2 : ℝ) ^ (superExp k * n) = (2 : ℝ) ^ (superExp k * n + 1) := by
          rw [pow_succ']
      _ < (2 : ℝ) ^ (superExp (k + 1)) := hpow_lt

theorem not_isAlgebraic_superLiouville : ¬ IsAlgebraic ℚ (superLiouville : ℂ) :=
  not_isAlgebraic_rat_complex_of_transcendental_int liouville_superLiouville.transcendental

/-- **O3 Hypothesis-Necessity Witness 3 (Bounded Step-Growth `σ (N + 1) ≤ C * σ N` Is Strictly
Necessary):**
for EVERY `K > 0`, dropping `σ (N + 1) ≤ C * σ N` breaks Gel'fond's Criterion EVEN for primitive
irreducible linear polynomials (`deg = 1`) and BOTH naive height AND Mahler size:
for the transcendental constant `ω = superLiouville`, there exist primitive irreducible linear
polynomials `Q : ℕ → ℤ[X]` and monotone `σ : ℕ → ℝ` with `σ → ∞`,
`polyNaiveSizeInt (Q N) ≤ σ N`, `polySizeInt (Q N) ≤ σ N`, and
`‖aeval ω (Q N)‖ ≤ exp(-K * σ N ^ 2)` for ALL `N`, yet `¬ IsAlgebraic ℚ ω`. -/
theorem o3_step_growth_needed_for_quadratic {K : ℝ} (hK : 0 < K) :
    ∃ (ω : ℂ) (Q : ℕ → ℤ[X]) (σ : ℕ → ℝ),
      Monotone σ ∧ Tendsto σ atTop atTop ∧
      (∀ N, (Q N).IsPrimitive ∧ Irreducible ((Q N).map (Int.castRingHom ℚ)) ∧ (Q N).natDegree = 1) ∧
      (∀ N, polyNaiveSizeInt (Q N) ≤ σ N) ∧
      (∀ N, polySizeInt (Q N) ≤ σ N) ∧
      (∀ N, ‖aeval ω (Q N)‖ ≤ Real.exp (-K * σ N ^ 2)) ∧
      ¬ IsAlgebraic ℚ ω := by
  let k₀ : ℕ := Nat.ceil (16 * K) + 2
  let P : ℕ → ℤ[X] := fun N =>
    C ((2 ^ (superExp (N + k₀)) : ℕ) : ℤ) * X - C (superPartialNum (N + k₀) : ℤ)
  let Q : ℕ → ℤ[X] := fun N => (P N).primPart
  let σ : ℕ → ℝ := fun N => 1 + (superExp (N + k₀) : ℝ) * Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2e
      _ = 1 := Real.log_exp 1
  have hlog2_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hP_deg : ∀ N, (P N).natDegree = 1 := by
    intro N
    have hne : ((2 ^ (superExp (N + k₀)) : ℕ) : ℤ) ≠ 0 := by positivity
    dsimp only [P]
    compute_degree!
  have hP_ne : ∀ N, P N ≠ 0 := by
    intro N h0
    have := hP_deg N
    rw [h0] at this
    simp at this
  have hP_sup : ∀ N, polySupNormInt (P N) ≤ ((2 ^ (superExp (N + k₀)) : ℕ) : ℝ) := by
    intro N
    unfold polySupNormInt
    obtain ⟨m, hm⟩ := ((P N).map (Int.castRingHom ℂ)).exists_eq_supNorm
    rw [hm, Polynomial.coeff_map, Int.coe_castRingHom, Complex.norm_intCast]
    have hplt : (superPartialNum (N + k₀) : ℝ) < ((2 ^ (superExp (N + k₀)) : ℕ) : ℝ) := by
      exact_mod_cast superPartialNum_lt_pow (N + k₀)
    match m with
    | 0 =>
      have hc0 : (P N).coeff 0 = -(superPartialNum (N + k₀) : ℤ) := by
        simp only [P, coeff_sub, coeff_C_mul, coeff_X, coeff_C]; simp
      rw [hc0]
      simp only [Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast]
      exact hplt.le
    | 1 =>
      have hc1 : (P N).coeff 1 = ((2 ^ (superExp (N + k₀)) : ℕ) : ℤ) := by
        simp only [P, coeff_sub, coeff_C_mul, coeff_X, coeff_C]; simp
      rw [hc1]
      simp
    | m + 2 =>
      have hcm : (P N).coeff (m + 2) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hP_deg N]; omega)
      rw [hcm]
      simp
  have hQ_sup_le : ∀ N, polySupNormInt (Q N) ≤ ((2 ^ (superExp (N + k₀)) : ℕ) : ℝ) := by
    intro N
    refine le_trans ?_ (hP_sup N)
    unfold polySupNormInt
    obtain ⟨m, hm⟩ := ((Q N).map (Int.castRingHom ℂ)).exists_eq_supNorm
    rw [hm, Polynomial.coeff_map, Int.coe_castRingHom, Complex.norm_intCast]
    have hcont_ne : (P N).content ≠ 0 := (Polynomial.content_eq_zero_iff.not).mpr (hP_ne N)
    have hcont_ge1 : (1 : ℝ) ≤ |((P N).content : ℝ)| := by exact_mod_cast Int.one_le_abs hcont_ne
    have hcoeff_eq : (P N).coeff m = (P N).content * (Q N).coeff m := by
      conv_lhs => rw [(P N).eq_C_content_mul_primPart]
      rw [Polynomial.coeff_C_mul]
    have h1 : |((Q N).coeff m : ℝ)| ≤ |((P N).coeff m : ℝ)| := by
      rw [hcoeff_eq, Int.cast_mul, abs_mul]
      exact le_mul_of_one_le_left (abs_nonneg _) hcont_ge1
    have h2 : |((P N).coeff m : ℝ)| = ‖((P N).map (Int.castRingHom ℂ)).coeff m‖ := by
      rw [Polynomial.coeff_map, Int.coe_castRingHom, Complex.norm_intCast]
    exact h1.trans (h2.le.trans ((P N).map (Int.castRingHom ℂ) |>.le_supNorm m))
  have hQ_mahler_le : ∀ N, polyMahlerInt (Q N) ≤ ((2 ^ (superExp (N + k₀)) : ℕ) : ℝ) := by
    intro N
    have hQ_deg : (Q N).natDegree = 1 := by rw [(P N).natDegree_primPart, hP_deg N]
    have hQ_degC : ((Q N).map (Int.castRingHom ℂ)).degree = 1 := by
      rw [Polynomial.degree_map_eq_of_injective Int.cast_injective,
        Polynomial.degree_eq_natDegree (P N).isPrimitive_primPart.ne_zero, hQ_deg]
      rfl
    unfold polyMahlerInt
    rw [Polynomial.mahlerMeasure_of_degree_eq_one hQ_degC]
    exact max_le
      (((Q N).map (Int.castRingHom ℂ) |>.le_supNorm 1).trans (hQ_sup_le N))
      (((Q N).map (Int.castRingHom ℂ) |>.le_supNorm 0).trans (hQ_sup_le N))
  refine ⟨(superLiouville : ℂ), Q, σ, ?_, ?_, ?_, ?_, ?_, ?_, not_isAlgebraic_superLiouville⟩
  · intro a b hab
    dsimp only [σ]
    have hle : (superExp (a + k₀) : ℝ) ≤ (superExp (b + k₀) : ℝ) := by
      exact_mod_cast superExp_strictMono.monotone (Nat.add_le_add_right hab k₀)
    nlinarith
  · have h1 : Tendsto (fun N : ℕ => (superExp (N + k₀) : ℝ)) atTop atTop := by
      refine Filter.tendsto_atTop_mono (fun N => ?_)
        (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat k₀))
      change ((N + k₀ : ℕ) : ℝ) ≤ (superExp (N + k₀) : ℝ)
      exact_mod_cast (Nat.le_add_right (N + k₀) 2).trans (add_two_le_superExp (N + k₀))
    exact Filter.tendsto_atTop_add_const_left atTop (1 : ℝ) (h1.atTop_mul_const hlog2_pos)
  · intro N
    have hQd : (Q N).natDegree = 1 := by rw [(P N).natDegree_primPart, hP_deg N]
    have hQdegQ : ((Q N).map (Int.castRingHom ℚ)).degree = 1 := by
      rw [Polynomial.degree_map_eq_of_injective Int.cast_injective,
        Polynomial.degree_eq_natDegree (P N).isPrimitive_primPart.ne_zero, hQd]
      rfl
    exact ⟨(P N).isPrimitive_primPart, Polynomial.irreducible_of_degree_eq_one hQdegQ, hQd⟩
  · intro N
    have hQd : (Q N).natDegree = 1 := by rw [(P N).natDegree_primPart, hP_deg N]
    have hsup_pos : 0 < polySupNormInt (Q N) :=
      lt_of_lt_of_le one_pos (one_le_polySupNormInt_of_ne_zero (P N).isPrimitive_primPart.ne_zero)
    have hlog : Real.log (polySupNormInt (Q N)) ≤ (superExp (N + k₀) : ℝ) * Real.log 2 := by
      calc Real.log (polySupNormInt (Q N))
          ≤ Real.log (((2 ^ (superExp (N + k₀)) : ℕ) : ℝ)) := Real.log_le_log hsup_pos (hQ_sup_le N)
        _ = Real.log ((2 : ℝ) ^ (superExp (N + k₀))) := by push_cast; rfl
        _ = (superExp (N + k₀) : ℝ) * Real.log 2 := Real.log_pow 2 (superExp (N + k₀))
    unfold polyNaiveSizeInt
    rw [hQd, Nat.cast_one]
    dsimp only [σ]
    linarith
  · intro N
    have hQd : (Q N).natDegree = 1 := by rw [(P N).natDegree_primPart, hP_deg N]
    have hm_pos : 0 < polyMahlerInt (Q N) :=
      polyMahlerInt_pos_of_ne_zero (P N).isPrimitive_primPart.ne_zero
    have hlog : Real.log (polyMahlerInt (Q N)) ≤ (superExp (N + k₀) : ℝ) * Real.log 2 := by
      calc Real.log (polyMahlerInt (Q N))
          ≤ Real.log (((2 ^ (superExp (N + k₀)) : ℕ) : ℝ)) := Real.log_le_log hm_pos (hQ_mahler_le N)
        _ = Real.log ((2 : ℝ) ^ (superExp (N + k₀))) := by push_cast; rfl
        _ = (superExp (N + k₀) : ℝ) * Real.log 2 := Real.log_pow 2 (superExp (N + k₀))
    unfold polySizeInt
    rw [hQd, Nat.cast_one]
    dsimp only [σ]
    linarith
  · intro N
    set k : ℕ := N + k₀
    set a : ℕ := superExp k
    have ha2 : 2 ≤ a := two_le_superExp k
    have ha_real2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha2
    have hcont_ne : (P N).content ≠ 0 := (Polynomial.content_eq_zero_iff.not).mpr (hP_ne N)
    have hcont_ge1 : (1 : ℝ) ≤ ‖(((P N).content : ℤ) : ℂ)‖ := by
      rw [Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs hcont_ne
    have hQ_le_P : ‖aeval (superLiouville : ℂ) (Q N)‖ ≤ ‖aeval (superLiouville : ℂ) (P N)‖ := by
      have hev : aeval (superLiouville : ℂ) (P N) =
          (((P N).content : ℤ) : ℂ) * aeval (superLiouville : ℂ) (Q N) := by
        conv_lhs => rw [(P N).eq_C_content_mul_primPart]
        rw [map_mul, aeval_C]
        rfl
      rw [hev, norm_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) hcont_ge1
    have hP_eval_le : ‖aeval (superLiouville : ℂ) (P N)‖ ≤
        (2 : ℝ) * (2 : ℝ) ^ a / (2 : ℝ) ^ (a ^ 3) := by
      have hev : aeval (superLiouville : ℂ) (P N) =
          (((2 : ℝ) ^ a * (superLiouville - (superPartialNum k : ℝ) / (2 : ℝ) ^ a) : ℝ) : ℂ) := by
        have hR : (2 : ℝ) ^ a * (superLiouville - (superPartialNum k : ℝ) / (2 : ℝ) ^ a) =
            (2 : ℝ) ^ a * superLiouville - (superPartialNum k : ℝ) := by
          have hneR : (2 : ℝ) ^ a ≠ 0 := by positivity
          field_simp [hneR]
        rw [hR]
        simp only [P, map_sub, map_mul, aeval_C, aeval_X, k, a]
        push_cast
        simp [mul_comm]
      rw [hev, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (mul_pos (by positivity) (superLiouville_sub_partial_pos k))]
      have hrem := superLiouville_sub_partial_le k
      rw [superExp_succ] at hrem
      calc (2 : ℝ) ^ a * (superLiouville - (superPartialNum k : ℝ) / (2 : ℝ) ^ a)
          ≤ (2 : ℝ) ^ a * ((2 : ℝ) / (2 : ℝ) ^ (a ^ 3)) :=
            mul_le_mul_of_nonneg_left hrem (by positivity)
        _ = (2 : ℝ) * (2 : ℝ) ^ a / (2 : ℝ) ^ (a ^ 3) := by ring
    refine (hQ_le_P.trans hP_eval_le).trans ?_
    have hrew : (2 : ℝ) * (2 : ℝ) ^ a / (2 : ℝ) ^ (a ^ 3) =
        Real.exp (((1 : ℝ) + (a : ℝ) - (a : ℝ) ^ 3) * Real.log 2) := by
      have h2e : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      conv_lhs => rw [h2e]
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_sub]
      congr 1
      push_cast
      ring
    rw [hrew]
    refine Real.exp_le_exp.mpr ?_
    have ha_ge_16K : 16 * K ≤ (a : ℝ) := by
      have h1 : Nat.ceil (16 * K) ≤ k := by omega
      have h2 : k ≤ a := (Nat.le_add_right k 2).trans (add_two_le_superExp k)
      exact (Nat.le_ceil (16 * K)).trans (by exact_mod_cast h1.trans h2)
    have hσ_le : σ N ≤ 2 * (a : ℝ) := by
      dsimp only [σ]
      nlinarith
    have hσ_sq : σ N ^ 2 ≤ 4 * (a : ℝ) ^ 2 := by
      have hσ0 : 0 ≤ σ N := by dsimp only [σ]; positivity
      nlinarith
    have ha3_half : (a : ℝ) ^ 3 / 2 ≤ (a : ℝ) ^ 3 - (a : ℝ) - 1 := by
      nlinarith [sq_nonneg ((a : ℝ) - 2)]
    have hmul_log : (a : ℝ) ^ 3 / 4 ≤ ((a : ℝ) ^ 3 - (a : ℝ) - 1) * Real.log 2 := by
      nlinarith
    have hK_le : K * σ N ^ 2 ≤ (a : ℝ) ^ 3 / 4 := by
      have h1 : K * σ N ^ 2 ≤ 4 * K * (a : ℝ) ^ 2 := by nlinarith
      have h2 : 4 * K * (a : ℝ) ^ 2 ≤ (a : ℝ) ^ 3 / 4 := by nlinarith
      linarith
    linarith

end PiTower.SylvesterResultantAndGelfond
