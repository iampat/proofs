import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import PiTower.Verified.CdtKoebeRankTwoHankel
import PiTower.Verified.HolonomyTaylorAndHankelBridge

/-!
# Koebe `a = i` Chebyshev–Arcsine Exact Hankel Closed Form, `∀ L` Schur Positivity & Exact `2d + 1` Padé Normality
(`PiTower.Verified.CdtKoebeArcsineAndPadeNormality`)

Clean-room, 100% Prime-Number-Theorem-free (`C1`+`C2`+`C3`+`C3b`+`C4`-clean) Lean 4 formalization
upgrading `CdtKoebeRankTwoHankel`'s `frequently ≠ 0` to **ALL `L : ℕ` (`∀ L`)** and proving
**exact `2d + 1` Padé normality** (`ord₀(P₀ + P₁ · koebeQuadLogSeries) ≤ 2 d + 1`) for the
Calegari–Dimitrov–Tang (`arXiv:2510.04156` §3.2, §3.3, §4) rank-2 (`m = 2`) Koebe `a = i`
quadratic-pullback series:

1. **Part 1 — Monic Chebyshev Orthogonal Polynomials `koebeOrthPoly` in `ℚ[X]` & Exact Closed Form
   `(hankelMat koebeQuadCoeff 0 L).det = (1 / 2 : ℚ) ^ ((L - 1) * (L - 2) / 2)` for ALL `L : ℕ`:**
   - Monic Chebyshev polynomials of the second kind `koebeSecondPoly : ℕ → Polynomial ℚ`
     (`q_0 = 1`, `q_1 = X + 1`, `q_{n+2} = (X + 1) q_{n+1} - (1/2) q_n`) and of the first kind
     `koebeOrthPoly : ℕ → Polynomial ℚ` (`p_0 = 1`, `p_1 = X + 1`, `p_2 = (X + 1)^2 - 1`,
     `p_{n+3} = (X + 1) p_{n+2} - (1/2) p_{n+1}`, with `p_{n+2} = q_{n+2} - (1/2) q_n`).
   - Exact degree `(koebeOrthPoly n).natDegree = n` and monicity `(koebeOrthPoly n).Monic`.
   - Algebraic differential operator `koebeDiffOp f = (X^2 + 2X - 1) f' + (X + 1) f` on `ℚ[X]`
     whose moment functional `koebeMoment` (`Λ(X^k) = koebeQuadCoeff k`) vanishes identically
     (`koebeMoment (koebeDiffOp f) = 0` for all `f ∈ ℚ[X]`) by the 3-term binomial recurrence of
     `koebeQuadCoeff`, combined with the operator identity
     `koebeDiffOp (koebeSecondPoly n) = C (n + 1 : ℚ) * koebeOrthPoly (n + 1)` to prove
     `koebeMoment (koebeOrthPoly (n + 1)) = 0` for all `n : ℕ`.
   - Exact orthogonality `koebeMoment (koebeOrthPoly i * koebeOrthPoly j) = 0` for `i ≠ j` and
     squared norms `koebeMoment (koebeOrthPoly k ^ 2) = if k = 0 then 1 else (1 / 2) ^ (k - 1)`.
   - Lower-unitriangular change-of-basis congruence
     `koebeOrthBasisMat L * hankelMat koebeQuadCoeff 0 L * (koebeOrthBasisMat L)ᵀ = Matrix.diagonal (koebeOrthDiag L)`,
     yielding for ALL `L : ℕ`:
     * `hankel_koebeQuadCoeff_zero_det : (hankelMat koebeQuadCoeff 0 L).det = (1 / 2 : ℚ) ^ ((L - 1) * (L - 2) / 2)`,
     * `hankel_koebeQuadCoeff_zero_posDef : (hankelMat koebeQuadCoeff 0 L).PosDef` (and over `ℝ`).
2. **Part 2 — Universal Schur–Hilbert Positivity `0 < (hankelMat koebeQuadLogCoeff 1 L).det` &
   `∀ L` Split-Taylor Non-Vanishing (`0` `haux`!):**
   - Exact Gram inverse decomposition
     `hankelMat koebeQuadCoeff 0 L = (koebeOrthBasisMat L)⁻¹ * Matrix.diagonal (koebeOrthDiag L) * ((koebeOrthBasisMat L)⁻¹)ᵀ`.
   - Entrywise (Hadamard/Schur) factorization of `hankelMat koebeQuadLogCoeff 1 (m + 1)` as the
     Hadamard product of `hankelMat koebeQuadCoeff 0 (m + 1)` and the Hilbert Hankel moment matrix
     `hankelMoment (fun _ => 1) 0 1 m` (`(i, j) ↦ ∫_0^1 t^(i+j) dt = 1 / (i + j + 1)`).
   - Universal strict positive definiteness and determinant positivity for ALL `L : ℕ`:
     * `hankel_koebeQuadLogCoeff_posDef : ∀ L : ℕ, (hankelMat koebeQuadLogCoeff 1 L).PosDef`,
     * `hankel_koebeQuadLogCoeff_real_posDef : ∀ L : ℕ, ((hankelMat koebeQuadLogCoeff 1 L).map (Rat.cast : ℚ → ℝ)).PosDef`,
     * `hankel_koebeQuadLogCoeff_det_pos : ∀ L : ℕ, 0 < (hankelMat koebeQuadLogCoeff 1 L).det`,
     * `splitTaylorMat_koebe_det_ne_zero : ∀ (φ : PowerSeries ℚ), PowerSeries.constantCoeff φ = 0 → PowerSeries.coeff 1 φ ≠ 0 → ∀ L : ℕ, (splitTaylorMat φ koebeQuadLogSeries L).det ≠ 0`.
3. **Part 3 — Exact `2d + 1` Padé Normality (`ord₀(P₀ + P₁ · koebeQuadLogSeries) ≤ 2 d + 1`) &
   `O3` Period-4 Shift-1 Vanishing Witness:**
   - **Exact Padé Normality (`koebe_pade_vanishing_order_le`):** For any `P₀, P₁ : Polynomial ℚ`
     with `P₀ ≠ 0 ∨ P₁ ≠ 0` and `d = max P₀.natDegree P₁.natDegree`, there exists `k ≤ 2 * d + 1`
     such that `PowerSeries.coeff k ((P₀ : PowerSeries ℚ) + (P₁ : PowerSeries ℚ) * koebeQuadLogSeries) ≠ 0`.
   - **Exact Shift-1 Quotient Congruence & `O3` Period-4 Vanishing Witness
     (`o3_hankel_koebeQuadCoeff_shift_one_eq_zero_iff`):**
     * `(hankelMat koebeQuadCoeff 1 L).det = (-1 : ℚ) ^ L * (koebeOrthPoly L).eval 0 * (hankelMat koebeQuadCoeff 0 L).det`,
     * `(koebeOrthPoly L).eval 0 = 0 ↔ L % 4 = 2` (and `(koebeSecondPoly L).eval 0 = 0 ↔ L % 4 = 3`),
     * `o3_hankel_koebeQuadCoeff_shift_one_eq_zero_iff : ∀ L : ℕ, (hankelMat koebeQuadCoeff 1 L).det = 0 ↔ L % 4 = 2`,
       demonstrating sharply why the un-integrated series `koebeQuadCoeff` at shift `1` has
       periodic Hankel zeros at `L = 2, 6, 10, ...` (`L % 4 = 2`) whereas integrating to
       `koebeQuadLogCoeff` (`c_n / (n + 1)`) makes ALL `L : ℕ` strictly positive!
-/

namespace PiTower.CdtKoebeArcsineAndPadeNormality

open Finset Matrix PowerSeries Polynomial
open PiTower.CdtKoebeRankTwoPi
open PiTower.CdtKoebeRankTwoHankel
open PiTower.HolonomyTaylorAndHankelBridge

/-! ## Part 1: Monic Chebyshev Orthogonal Polynomials `koebeOrthPoly` in `ℚ[X]` & Exact Closed Form
    `(hankelMat koebeQuadCoeff 0 L).det = (1 / 2 : ℚ) ^ ((L - 1) * (L - 2) / 2)` for ALL `L : ℕ` -/

/-- Monic Chebyshev-type polynomials of the second kind `q_n(X) ∈ ℚ[X]` associated to the
Koebe `a = i` quadratic-pullback interval `[-1 - √2, -1 + √2]`:
- `koebeSecondPoly 0 = 1`,
- `koebeSecondPoly 1 = X + 1`,
- `koebeSecondPoly (n + 2) = (X + 1) * koebeSecondPoly (n + 1) - C (1 / 2 : ℚ) * koebeSecondPoly n`. -/
noncomputable def koebeSecondPoly : ℕ → Polynomial ℚ
  | 0 => 1
  | 1 => Polynomial.X + 1
  | n + 2 =>
      (Polynomial.X + 1) * koebeSecondPoly (n + 1) -
        Polynomial.C (1 / 2 : ℚ) * koebeSecondPoly n

@[simp]
theorem koebeSecondPoly_zero : koebeSecondPoly 0 = 1 := rfl

@[simp]
theorem koebeSecondPoly_one : koebeSecondPoly 1 = Polynomial.X + 1 := rfl

theorem koebeSecondPoly_add_two (n : ℕ) :
    koebeSecondPoly (n + 2) =
      (Polynomial.X + 1) * koebeSecondPoly (n + 1) -
        Polynomial.C (1 / 2 : ℚ) * koebeSecondPoly n := rfl

/-- Monic Chebyshev-type orthogonal polynomials of the first kind `p_n(X) ∈ ℚ[X]` associated to the
Koebe `a = i` arcsine moment sequence `koebeQuadCoeff`:
- `koebeOrthPoly 0 = 1`,
- `koebeOrthPoly 1 = X + 1`,
- `koebeOrthPoly 2 = (X + 1) * (X + 1) - 1`,
- `koebeOrthPoly (n + 3) = (X + 1) * koebeOrthPoly (n + 2) - C (1 / 2 : ℚ) * koebeOrthPoly (n + 1)`. -/
noncomputable def koebeOrthPoly : ℕ → Polynomial ℚ
  | 0 => 1
  | 1 => Polynomial.X + 1
  | 2 => (Polynomial.X + 1) * (Polynomial.X + 1) - 1
  | n + 3 =>
      (Polynomial.X + 1) * koebeOrthPoly (n + 2) -
        Polynomial.C (1 / 2 : ℚ) * koebeOrthPoly (n + 1)

@[simp]
theorem koebeOrthPoly_zero : koebeOrthPoly 0 = 1 := rfl

@[simp]
theorem koebeOrthPoly_one : koebeOrthPoly 1 = Polynomial.X + 1 := rfl

@[simp]
theorem koebeOrthPoly_two :
    koebeOrthPoly 2 = (Polynomial.X + 1) * (Polynomial.X + 1) - 1 := rfl

theorem koebeOrthPoly_add_three (n : ℕ) :
    koebeOrthPoly (n + 3) =
      (Polynomial.X + 1) * koebeOrthPoly (n + 2) -
        Polynomial.C (1 / 2 : ℚ) * koebeOrthPoly (n + 1) := rfl

/-- Three-term recurrence for `koebeOrthPoly (m + 2)` when `m ≥ 1`:
`koebeOrthPoly (m + 2) = (X + 1) * koebeOrthPoly (m + 1) - C (1 / 2 : ℚ) * koebeOrthPoly m`. -/
theorem koebeOrthPoly_add_two_of_pos {m : ℕ} (hm : 1 ≤ m) :
    koebeOrthPoly (m + 2) =
      (Polynomial.X + 1) * koebeOrthPoly (m + 1) -
        Polynomial.C (1 / 2 : ℚ) * koebeOrthPoly m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact koebeOrthPoly_add_three n

/-- Classical Chebyshev `T–U` bridge in `ℚ[X]`:
for every `n : ℕ`, `koebeOrthPoly (n + 2) = koebeSecondPoly (n + 2) - C (1 / 2 : ℚ) * koebeSecondPoly n`. -/
theorem koebeOrthPoly_add_two_eq_koebeSecondPoly (n : ℕ) :
    koebeOrthPoly (n + 2) =
      koebeSecondPoly (n + 2) - Polynomial.C (1 / 2 : ℚ) * koebeSecondPoly n := by
  have h1 : Polynomial.C (1 / 2 : ℚ) * 2 = 1 := by
    rw [show (2 : Polynomial ℚ) = Polynomial.C 2 from rfl, ← map_mul]; norm_num
  suffices h : ∀ m : ℕ,
      koebeOrthPoly (m + 2) =
        koebeSecondPoly (m + 2) - Polynomial.C (1 / 2 : ℚ) * koebeSecondPoly m ∧
      koebeOrthPoly (m + 3) =
        koebeSecondPoly (m + 3) - Polynomial.C (1 / 2 : ℚ) * koebeSecondPoly (m + 1) from (h n).1
  intro m
  induction m with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp only [Nat.zero_add, koebeOrthPoly_two, koebeSecondPoly_add_two, koebeSecondPoly_one,
        koebeSecondPoly_zero]
      linear_combination h1
    · simp only [Nat.zero_add, koebeOrthPoly_add_three, koebeOrthPoly_two, koebeOrthPoly_one,
        koebeSecondPoly_add_two, koebeSecondPoly_one, koebeSecondPoly_zero]
      linear_combination (Polynomial.X + 1) * h1
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    rw [koebeOrthPoly_add_three (m + 1), ih.2, ih.1, koebeSecondPoly_add_two (m + 2),
      koebeSecondPoly_add_two m]
    ring

/-- Equivalent first-order representation of `koebeOrthPoly (n + 2)`:
`koebeOrthPoly (n + 2) = (X + 1) * koebeSecondPoly (n + 1) - koebeSecondPoly n`. -/
theorem koebeOrthPoly_add_two_eq_mul_sub (n : ℕ) :
    koebeOrthPoly (n + 2) =
      (Polynomial.X + 1) * koebeSecondPoly (n + 1) - koebeSecondPoly n := by
  rw [koebeOrthPoly_add_two_eq_koebeSecondPoly n, koebeSecondPoly_add_two n]
  have h1 : Polynomial.C (1 / 2 : ℚ) * 2 = 1 := by
    rw [show (2 : Polynomial ℚ) = Polynomial.C 2 from rfl, ← map_mul]; norm_num
  linear_combination -koebeSecondPoly n * h1

/-- Universal representation of `koebeOrthPoly (n + 1)` for all `n : ℕ`:
`koebeOrthPoly (n + 1) = C 2 * koebeSecondPoly (n + 1) - (X + 1) * koebeSecondPoly n`. -/
theorem koebeOrthPoly_add_one_eq_two_mul_sub (n : ℕ) :
    koebeOrthPoly (n + 1) =
      Polynomial.C (2 : ℚ) * koebeSecondPoly (n + 1) -
        (Polynomial.X + 1) * koebeSecondPoly n := by
  have h2 : Polynomial.C (2 : ℚ) = 1 + 1 := by
    rw [show (2 : ℚ) = 1 + 1 by norm_num, map_add, map_one]
  cases n with
  | zero =>
    simp only [Nat.zero_add, koebeOrthPoly_one, koebeSecondPoly_one, koebeSecondPoly_zero]
    rw [h2]
    ring
  | succ m =>
    rw [koebeOrthPoly_add_two_eq_mul_sub m, koebeSecondPoly_add_two m, h2]
    have h1 : Polynomial.C (1 / 2 : ℚ) * 2 = 1 := by
      rw [show (2 : Polynomial ℚ) = Polynomial.C 2 from rfl, ← map_mul]; norm_num
    linear_combination koebeSecondPoly m * h1

/-- Key polynomial identity connecting `(X^2 + 2X - 1) * koebeSecondPoly (n + 1)` to `koebeOrthPoly`:
`(X^2 + 2X - 1) * koebeSecondPoly (n + 1) = (X + 1) * koebeOrthPoly (n + 2) - koebeOrthPoly (n + 1)`. -/
theorem quad_mul_koebeSecondPoly_succ (n : ℕ) :
    (Polynomial.X ^ 2 + Polynomial.C (2 : ℚ) * Polynomial.X - 1) * koebeSecondPoly (n + 1) =
      (Polynomial.X + 1) * koebeOrthPoly (n + 2) - koebeOrthPoly (n + 1) := by
  rw [koebeOrthPoly_add_two_eq_mul_sub n, koebeOrthPoly_add_one_eq_two_mul_sub n]
  have h2 : Polynomial.C (2 : ℚ) = 1 + 1 := by
    rw [show (2 : ℚ) = 1 + 1 by norm_num, map_add, map_one]
  rw [h2]
  ring

/-- Coefficient shift helper for `(X + 1) * p`:
`((X + 1) * p).coeff (k + 1) = p.coeff k + p.coeff (k + 1)`. -/
theorem coeff_X_add_one_mul_succ (p : Polynomial ℚ) (k : ℕ) :
    ((Polynomial.X + 1) * p).coeff (k + 1) = p.coeff k + p.coeff (k + 1) := by
  rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul]

/-- For every `n : ℕ`, `(koebeOrthPoly n).coeff n = 1` and `(koebeOrthPoly n).coeff m = 0` for all `m > n`. -/
theorem koebeOrthPoly_coeff_self_and_gt :
    ∀ n : ℕ, (koebeOrthPoly n).coeff n = 1 ∧
      ∀ m : ℕ, n < m → (koebeOrthPoly n).coeff m = 0
  | 0 => by
    refine ⟨by simp, fun m hm => ?_⟩
    have h0 : m ≠ 0 := by omega
    simp [Polynomial.coeff_one, h0]
  | 1 => by
    refine ⟨by simp [Polynomial.coeff_one], fun m hm => ?_⟩
    have h0 : m ≠ 0 := by omega
    have h1 : 1 ≠ m := by omega
    rw [koebeOrthPoly_one, Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_one]
    simp [h0, h1]
  | 2 => by
    have hexp : koebeOrthPoly 2 = Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X := by
      rw [koebeOrthPoly_two, show Polynomial.C (2 : ℚ) = 1 + 1 by
        rw [show (2 : ℚ) = 1 + 1 by norm_num, map_add, map_one]]
      ring
    refine ⟨?_, fun m hm => ?_⟩
    · rw [hexp, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
        Polynomial.coeff_X]
      norm_num
    · rw [hexp, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
        Polynomial.coeff_X]
      have h2 : m ≠ 2 := by omega
      have h1 : 1 ≠ m := by omega
      simp [h2, h1]
  | n + 3 => by
    obtain ⟨hself2, hgt2⟩ := koebeOrthPoly_coeff_self_and_gt (n + 2)
    obtain ⟨_, hgt1⟩ := koebeOrthPoly_coeff_self_and_gt (n + 1)
    refine ⟨?_, fun m hm => ?_⟩
    · rw [koebeOrthPoly_add_three n, Polynomial.coeff_sub,
        coeff_X_add_one_mul_succ (koebeOrthPoly (n + 2)) (n + 2),
        Polynomial.coeff_C_mul, hself2, hgt2 (n + 3) (by omega), hgt1 (n + 3) (by omega)]
      ring
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [koebeOrthPoly_add_three n, Polynomial.coeff_sub,
        coeff_X_add_one_mul_succ (koebeOrthPoly (n + 2)) k,
        Polynomial.coeff_C_mul, hgt2 k (by omega), hgt2 (k + 1) (by omega),
        hgt1 (k + 1) (by omega)]
      ring

theorem koebeOrthPoly_coeff_self (n : ℕ) :
    (koebeOrthPoly n).coeff n = 1 :=
  (koebeOrthPoly_coeff_self_and_gt n).1

theorem koebeOrthPoly_coeff_gt {n m : ℕ} (hnm : n < m) :
    (koebeOrthPoly n).coeff m = 0 :=
  (koebeOrthPoly_coeff_self_and_gt n).2 m hnm

/-- `koebeOrthPoly n` has exact degree `n`. -/
theorem koebeOrthPoly_natDegree (n : ℕ) :
    (koebeOrthPoly n).natDegree = n :=
  Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => koebeOrthPoly_coeff_gt hm)
    (by rw [koebeOrthPoly_coeff_self n]; exact one_ne_zero)

/-- `koebeOrthPoly n` is monic of degree `n` for every `n : ℕ`. -/
theorem koebeOrthPoly_monic (n : ℕ) :
    (koebeOrthPoly n).Monic := by
  rw [Polynomial.Monic.def, Polynomial.leadingCoeff, koebeOrthPoly_natDegree n,
    koebeOrthPoly_coeff_self n]

/-! ### The Algebraic Moment Functional `koebeMoment` and Differential Operator `koebeDiffOp` -/

/-- The Koebe `a = i` linear moment functional `Λ : ℚ[X] → ℚ` defined by
`Λ(∑ a_k X^k) = ∑ a_k * koebeQuadCoeff k`. -/
def koebeMoment (p : Polynomial ℚ) : ℚ :=
  p.sum fun k a => a * koebeQuadCoeff k

@[simp]
theorem koebeMoment_zero : koebeMoment 0 = 0 := by
  simp [koebeMoment]

theorem koebeMoment_add (p q : Polynomial ℚ) :
    koebeMoment (p + q) = koebeMoment p + koebeMoment q :=
  Polynomial.sum_add_index p q (fun k a => a * koebeQuadCoeff k)
    (fun k => zero_mul (koebeQuadCoeff k))
    (fun k a b => add_mul a b (koebeQuadCoeff k))

@[simp]
theorem koebeMoment_monomial (k : ℕ) (a : ℚ) :
    koebeMoment (Polynomial.monomial k a) = a * koebeQuadCoeff k := by
  simp [koebeMoment]

theorem koebeMoment_C_mul (c : ℚ) (p : Polynomial ℚ) :
    koebeMoment (Polynomial.C c * p) = c * koebeMoment p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add, koebeMoment_add, koebeMoment_add, hp, hq, mul_add]
  | monomial k a =>
    have h1 : Polynomial.C c * Polynomial.monomial k a = Polynomial.monomial k (c * a) := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, ← Polynomial.C_mul,
        Polynomial.C_mul_X_pow_eq_monomial]
    rw [h1, koebeMoment_monomial, koebeMoment_monomial, mul_assoc]

theorem koebeMoment_neg (p : Polynomial ℚ) :
    koebeMoment (-p) = -koebeMoment p := by
  have h : -p = Polynomial.C (-1 : ℚ) * p := by simp
  rw [h, koebeMoment_C_mul, neg_one_mul]

theorem koebeMoment_sub (p q : Polynomial ℚ) :
    koebeMoment (p - q) = koebeMoment p - koebeMoment q := by
  rw [sub_eq_add_neg, koebeMoment_add, koebeMoment_neg, sub_eq_add_neg]

theorem koebeMoment_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) :
    koebeMoment (∑ i ∈ s, f i) = ∑ i ∈ s, koebeMoment (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, koebeMoment_add, ih, Finset.sum_insert has]

@[simp]
theorem koebeMoment_X_pow (k : ℕ) :
    koebeMoment (Polynomial.X ^ k) = koebeQuadCoeff k := by
  have h : (Polynomial.X : Polynomial ℚ) ^ k = Polynomial.monomial k 1 := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul]
  rw [h, koebeMoment_monomial, one_mul]

@[simp]
theorem koebeMoment_one :
    koebeMoment 1 = 1 := by
  have h := koebeMoment_X_pow 0
  rw [pow_zero, koebeQuadCoeff_zero] at h
  exact h

@[simp]
theorem koebeMoment_X :
    koebeMoment Polynomial.X = -1 := by
  have h := koebeMoment_X_pow 1
  rw [pow_one, koebeQuadCoeff_one] at h
  exact h

/-- The algebraic first-order differential operator on `ℚ[X]` associated to `(1 + 2X - X^2)^(-1/2)`:
`koebeDiffOp f = (X^2 + 2X - 1) * f.derivative + (X + 1) * f`. -/
noncomputable def koebeDiffOp (f : Polynomial ℚ) : Polynomial ℚ :=
  (Polynomial.X ^ 2 + Polynomial.C (2 : ℚ) * Polynomial.X - 1) * Polynomial.derivative f +
    (Polynomial.X + 1) * f

theorem koebeDiffOp_add (f g : Polynomial ℚ) :
    koebeDiffOp (f + g) = koebeDiffOp f + koebeDiffOp g := by
  unfold koebeDiffOp
  rw [map_add]
  ring

theorem koebeDiffOp_C_mul (c : ℚ) (f : Polynomial ℚ) :
    koebeDiffOp (Polynomial.C c * f) = Polynomial.C c * koebeDiffOp f := by
  unfold koebeDiffOp
  rw [Polynomial.derivative_C_mul]
  ring

theorem koebeDiffOp_sub (f g : Polynomial ℚ) :
    koebeDiffOp (f - g) = koebeDiffOp f - koebeDiffOp g := by
  unfold koebeDiffOp
  rw [map_sub]
  ring

/-- Action of `koebeDiffOp` on `(X + 1) * f`:
`koebeDiffOp ((X + 1) * f) = (X^2 + 2X - 1) * f + (X + 1) * koebeDiffOp f`. -/
theorem koebeDiffOp_X_add_one_mul (f : Polynomial ℚ) :
    koebeDiffOp ((Polynomial.X + 1) * f) =
      (Polynomial.X ^ 2 + Polynomial.C (2 : ℚ) * Polynomial.X - 1) * f +
        (Polynomial.X + 1) * koebeDiffOp f := by
  unfold koebeDiffOp
  rw [Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_X,
    Polynomial.derivative_one, add_zero, one_mul]
  ring

/-- **Fundamental Moment Vanishing Identity (`koebeMoment (koebeDiffOp f) = 0`):**
For every polynomial `f : Polynomial ℚ`, `koebeMoment (koebeDiffOp f) = 0`. -/
theorem koebeMoment_koebeDiffOp (f : Polynomial ℚ) :
    koebeMoment (koebeDiffOp f) = 0 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [koebeDiffOp_add, koebeMoment_add, hp, hq, add_zero]
  | monomial m a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, koebeDiffOp_C_mul, koebeMoment_C_mul]
    suffices hpow : koebeMoment (koebeDiffOp (Polynomial.X ^ m)) = 0 by
      rw [hpow, mul_zero]
    cases m with
    | zero =>
      unfold koebeDiffOp
      rw [pow_zero, Polynomial.derivative_one, mul_zero, zero_add, mul_one,
        koebeMoment_add, koebeMoment_X, koebeMoment_one]
      ring
    | succ r =>
      have hderiv : Polynomial.derivative ((Polynomial.X : Polynomial ℚ) ^ (r + 1)) =
          Polynomial.C ((r + 1 : ℕ) : ℚ) * Polynomial.X ^ r := by
        simp
      have hexp : koebeDiffOp (Polynomial.X ^ (r + 1)) =
          Polynomial.C ((r + 2 : ℕ) : ℚ) * Polynomial.X ^ (r + 2) +
            Polynomial.C ((2 * r + 3 : ℕ) : ℚ) * Polynomial.X ^ (r + 1) -
            Polynomial.C ((r + 1 : ℕ) : ℚ) * Polynomial.X ^ r := by
        unfold koebeDiffOp
        rw [hderiv]
        have hc1 : Polynomial.C ((r + 2 : ℕ) : ℚ) = Polynomial.C ((r + 1 : ℕ) : ℚ) + 1 := by
          have : ((r + 2 : ℕ) : ℚ) = ((r + 1 : ℕ) : ℚ) + 1 := by push_cast; ring
          rw [this, map_add, map_one]
        have hc2 : Polynomial.C ((2 * r + 3 : ℕ) : ℚ) =
            Polynomial.C (2 : ℚ) * Polynomial.C ((r + 1 : ℕ) : ℚ) + 1 := by
          have : ((2 * r + 3 : ℕ) : ℚ) = 2 * ((r + 1 : ℕ) : ℚ) + 1 := by push_cast; ring
          rw [this, map_add, map_mul, map_one]
        rw [hc1, hc2]
        ring
      rw [hexp, koebeMoment_sub, koebeMoment_add, koebeMoment_C_mul, koebeMoment_C_mul,
        koebeMoment_C_mul, koebeMoment_X_pow, koebeMoment_X_pow, koebeMoment_X_pow]
      have hrec := koebeQuadCoeff_recurrence_succ r
      linarith

/-- **Operator Eigenvector Bridge (`koebeDiffOp (koebeSecondPoly n) = (n + 1) * koebeOrthPoly (n + 1)`):**
For every `n : ℕ`, `koebeDiffOp (koebeSecondPoly n) = C ((n + 1 : ℕ) : ℚ) * koebeOrthPoly (n + 1)`. -/
theorem koebeDiffOp_koebeSecondPoly (n : ℕ) :
    koebeDiffOp (koebeSecondPoly n) =
      Polynomial.C ((n + 1 : ℕ) : ℚ) * koebeOrthPoly (n + 1) := by
  suffices h : ∀ m : ℕ,
      koebeDiffOp (koebeSecondPoly m) =
        Polynomial.C ((m + 1 : ℕ) : ℚ) * koebeOrthPoly (m + 1) ∧
      koebeDiffOp (koebeSecondPoly (m + 1)) =
        Polynomial.C ((m + 2 : ℕ) : ℚ) * koebeOrthPoly (m + 2) from (h n).1
  intro m
  induction m with
  | zero =>
    refine ⟨?_, ?_⟩
    · unfold koebeDiffOp
      simp [koebeSecondPoly_zero, koebeOrthPoly_one]
    · unfold koebeDiffOp
      simp only [Nat.zero_add, koebeSecondPoly_one, koebeOrthPoly_two,
        Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_one,
        add_zero, mul_one]
      have h2 : Polynomial.C ((2 : ℕ) : ℚ) = 1 + 1 := by
        push_cast; rw [show (2 : ℚ) = 1 + 1 by norm_num, map_add, map_one]
      have h2' : Polynomial.C (2 : ℚ) = 1 + 1 := by
        rw [show (2 : ℚ) = 1 + 1 by norm_num, map_add, map_one]
      rw [h2, h2']
      ring
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    change koebeDiffOp (koebeSecondPoly (m + 2)) =
      Polynomial.C ((m + 3 : ℕ) : ℚ) * koebeOrthPoly (m + 3)
    rw [koebeSecondPoly_add_two m, koebeDiffOp_sub, koebeDiffOp_X_add_one_mul,
      koebeDiffOp_C_mul, quad_mul_koebeSecondPoly_succ m, ih.2, ih.1,
      koebeOrthPoly_add_three m]
    have hc3 : Polynomial.C ((m + 3 : ℕ) : ℚ) =
        Polynomial.C ((m + 2 : ℕ) : ℚ) + 1 := by
      have : ((m + 3 : ℕ) : ℚ) = ((m + 2 : ℕ) : ℚ) + 1 := by push_cast; ring
      rw [this, map_add, map_one]
    have hc1 : Polynomial.C ((m + 3 : ℕ) : ℚ) * Polynomial.C (1 / 2 : ℚ) =
        1 + Polynomial.C (1 / 2 : ℚ) * Polynomial.C ((m + 1 : ℕ) : ℚ) := by
      have : ((m + 3 : ℕ) : ℚ) * (1 / 2 : ℚ) = 1 + (1 / 2 : ℚ) * ((m + 1 : ℕ) : ℚ) := by
        push_cast; ring
      rw [← map_mul, this, map_add, map_one, map_mul]
    calc (Polynomial.X + 1) * koebeOrthPoly (m + 2) - koebeOrthPoly (m + 1) +
          (Polynomial.X + 1) * (Polynomial.C ((m + 2 : ℕ) : ℚ) * koebeOrthPoly (m + 2)) -
          Polynomial.C (1 / 2 : ℚ) * (Polynomial.C ((m + 1 : ℕ) : ℚ) * koebeOrthPoly (m + 1))
        = (Polynomial.C ((m + 2 : ℕ) : ℚ) + 1) * ((Polynomial.X + 1) * koebeOrthPoly (m + 2)) -
          (1 + Polynomial.C (1 / 2 : ℚ) * Polynomial.C ((m + 1 : ℕ) : ℚ)) *
            koebeOrthPoly (m + 1) := by ring
      _ = Polynomial.C ((m + 3 : ℕ) : ℚ) * ((Polynomial.X + 1) * koebeOrthPoly (m + 2)) -
          (Polynomial.C ((m + 3 : ℕ) : ℚ) * Polynomial.C (1 / 2 : ℚ)) *
            koebeOrthPoly (m + 1) := by rw [← hc3, ← hc1]
      _ = Polynomial.C ((m + 3 : ℕ) : ℚ) *
          ((Polynomial.X + 1) * koebeOrthPoly (m + 2) -
            Polynomial.C (1 / 2 : ℚ) * koebeOrthPoly (m + 1)) := by ring

/-- **Zero Moment Theorem for `koebeOrthPoly (n + 1)`:**
For every `n : ℕ`, `koebeMoment (koebeOrthPoly (n + 1)) = 0`. -/
theorem koebeMoment_koebeOrthPoly_succ (n : ℕ) :
    koebeMoment (koebeOrthPoly (n + 1)) = 0 := by
  have h := koebeMoment_koebeDiffOp (koebeSecondPoly n)
  rw [koebeDiffOp_koebeSecondPoly n, koebeMoment_C_mul] at h
  have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  exact (mul_eq_zero.mp h).resolve_left hne

/-- Reversed three-term relation `(X + 1) * koebeOrthPoly j = koebeOrthPoly (j + 1) + C (1 / 2) * koebeOrthPoly (j - 1)`
for all `j ≥ 2`. -/
theorem X_add_one_mul_koebeOrthPoly {j : ℕ} (hj : 2 ≤ j) :
    (Polynomial.X + 1) * koebeOrthPoly j =
      koebeOrthPoly (j + 1) + Polynomial.C (1 / 2 : ℚ) * koebeOrthPoly (j - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 2 := ⟨j - 2, by omega⟩
  have h := koebeOrthPoly_add_three n
  have hsub : n + 2 - 1 = n + 1 := rfl
  rw [hsub]
  linear_combination -h

/-- **Exact Orthogonality and Squared Norms of `koebeOrthPoly` Under `koebeMoment`:**
For every `i : ℕ`:
1. `koebeMoment (koebeOrthPoly i * koebeOrthPoly i) = if i = 0 then 1 else (1 / 2 : ℚ) ^ (i - 1)`, and
2. for all `j > i`, `koebeMoment (koebeOrthPoly i * koebeOrthPoly j) = 0`. -/
theorem koebeMoment_koebeOrthPoly_orth_and_sq :
    ∀ i : ℕ,
      (koebeMoment (koebeOrthPoly i * koebeOrthPoly i) =
        if i = 0 then (1 : ℚ) else (1 / 2 : ℚ) ^ (i - 1)) ∧
      (∀ j : ℕ, i < j → koebeMoment (koebeOrthPoly i * koebeOrthPoly j) = 0)
  | 0 => by
    refine ⟨by simp, fun j hj => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    rw [koebeOrthPoly_zero, one_mul]
    exact koebeMoment_koebeOrthPoly_succ n
  | 1 => by
    refine ⟨?_, fun j hj => ?_⟩
    · have hsq : koebeOrthPoly 1 * koebeOrthPoly 1 = koebeOrthPoly 2 + koebeOrthPoly 0 := by
        simp [koebeOrthPoly_one, koebeOrthPoly_two, koebeOrthPoly_zero]
      rw [hsq, koebeMoment_add, koebeMoment_koebeOrthPoly_succ 1, koebeOrthPoly_zero,
        koebeMoment_one, zero_add]
      norm_num
    · rw [koebeOrthPoly_one, X_add_one_mul_koebeOrthPoly hj, koebeMoment_add, koebeMoment_C_mul]
      obtain ⟨n, rfl⟩ : ∃ n, j = n + 2 := ⟨j - 2, by omega⟩
      change koebeMoment (koebeOrthPoly (n + 3)) + 1 / 2 * koebeMoment (koebeOrthPoly (n + 1)) = 0
      rw [koebeMoment_koebeOrthPoly_succ (n + 2), koebeMoment_koebeOrthPoly_succ n]
      ring
  | i + 2 => by
    obtain ⟨hsq1, horth1⟩ := koebeMoment_koebeOrthPoly_orth_and_sq (i + 1)
    obtain ⟨_, horth0⟩ := koebeMoment_koebeOrthPoly_orth_and_sq i
    let α : ℚ := if i = 0 then 1 else 1 / 2
    have hrec_i : koebeOrthPoly (i + 2) =
        (Polynomial.X + 1) * koebeOrthPoly (i + 1) - Polynomial.C α * koebeOrthPoly i := by
      cases i with
      | zero =>
        simp [α, koebeOrthPoly_two, koebeOrthPoly_one, koebeOrthPoly_zero]
      | succ m =>
        simp [α, koebeOrthPoly_add_three m]
    have hprod : ∀ j : ℕ, 2 ≤ j →
        koebeOrthPoly (i + 2) * koebeOrthPoly j =
          koebeOrthPoly (i + 1) * koebeOrthPoly (j + 1) +
            Polynomial.C (1 / 2 : ℚ) * (koebeOrthPoly (i + 1) * koebeOrthPoly (j - 1)) -
            Polynomial.C α * (koebeOrthPoly i * koebeOrthPoly j) := by
      intro j hj
      calc koebeOrthPoly (i + 2) * koebeOrthPoly j
          = ((Polynomial.X + 1) * koebeOrthPoly (i + 1) - Polynomial.C α * koebeOrthPoly i) *
              koebeOrthPoly j := by rw [hrec_i]
        _ = koebeOrthPoly (i + 1) * ((Polynomial.X + 1) * koebeOrthPoly j) -
              Polynomial.C α * (koebeOrthPoly i * koebeOrthPoly j) := by ring
        _ = koebeOrthPoly (i + 1) *
              (koebeOrthPoly (j + 1) + Polynomial.C (1 / 2 : ℚ) * koebeOrthPoly (j - 1)) -
              Polynomial.C α * (koebeOrthPoly i * koebeOrthPoly j) := by
            rw [X_add_one_mul_koebeOrthPoly hj]
        _ = koebeOrthPoly (i + 1) * koebeOrthPoly (j + 1) +
              Polynomial.C (1 / 2 : ℚ) * (koebeOrthPoly (i + 1) * koebeOrthPoly (j - 1)) -
              Polynomial.C α * (koebeOrthPoly i * koebeOrthPoly j) := by ring
    refine ⟨?_, fun j hj => ?_⟩
    · rw [hprod (i + 2) (by omega), koebeMoment_sub, koebeMoment_add, koebeMoment_C_mul,
        koebeMoment_C_mul]
      have h1 : koebeMoment (koebeOrthPoly (i + 1) * koebeOrthPoly (i + 2 + 1)) = 0 :=
        horth1 (i + 2 + 1) (by omega)
      have h2 : koebeMoment (koebeOrthPoly i * koebeOrthPoly (i + 2)) = 0 :=
        horth0 (i + 2) (by omega)
      have hsub : i + 2 - 1 = i + 1 := rfl
      rw [hsub, h1, h2, hsq1]
      change 0 + 1 / 2 * (1 / 2 : ℚ) ^ i - α * 0 = (1 / 2 : ℚ) ^ (i + 1)
      rw [pow_succ']
      ring
    · rw [hprod j (by omega), koebeMoment_sub, koebeMoment_add, koebeMoment_C_mul,
        koebeMoment_C_mul, horth1 (j + 1) (by omega), horth1 (j - 1) (by omega),
        horth0 j (by omega)]
      ring

/-- Squared norm of `koebeOrthPoly k` under `koebeMoment`:
`koebeMoment (koebeOrthPoly k * koebeOrthPoly k) = if k = 0 then 1 else (1 / 2 : ℚ) ^ (k - 1)`. -/
theorem koebeMoment_koebeOrthPoly_sq (k : ℕ) :
    koebeMoment (koebeOrthPoly k * koebeOrthPoly k) =
      if k = 0 then (1 : ℚ) else (1 / 2 : ℚ) ^ (k - 1) :=
  (koebeMoment_koebeOrthPoly_orth_and_sq k).1

/-- Orthogonality of `koebeOrthPoly i` and `koebeOrthPoly j` for `i ≠ j`. -/
theorem koebeMoment_mul_koebeOrthPoly_of_ne {i j : ℕ} (hij : i ≠ j) :
    koebeMoment (koebeOrthPoly i * koebeOrthPoly j) = 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (koebeMoment_koebeOrthPoly_orth_and_sq i).2 j hlt
  · rw [mul_comm]
    exact (koebeMoment_koebeOrthPoly_orth_and_sq j).2 i hgt

/-- Unified inner-product table for `koebeOrthPoly` under `koebeMoment`. -/
theorem koebeMoment_mul_koebeOrthPoly (i j : ℕ) :
    koebeMoment (koebeOrthPoly i * koebeOrthPoly j) =
      if i = j then (if i = 0 then (1 : ℚ) else (1 / 2 : ℚ) ^ (i - 1)) else 0 := by
  by_cases hij : i = j
  · subst hij
    simpa using koebeMoment_koebeOrthPoly_sq i
  · simp [hij, koebeMoment_mul_koebeOrthPoly_of_ne hij]

/-! ### Change-of-Basis Congruence `U * H₀ * Uᵀ = D` and Exact `(1 / 2)^((L - 1)(L - 2) / 2)` Determinant -/

/-- Any polynomial `p : Polynomial ℚ` whose coefficients vanish for indices `m ≥ L` equals
`∑ m : Fin L, C (p.coeff m.val) * X ^ m.val`. -/
theorem poly_eq_sum_fin {L : ℕ} (p : Polynomial ℚ) (hp : ∀ m ≥ L, p.coeff m = 0) :
    p = ∑ m : Fin L, Polynomial.C (p.coeff m.val) * Polynomial.X ^ m.val := by
  ext k
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k < L
  · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin L)]
    · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro m _ hm
      have hne : k ≠ m.val := fun h => hm (Fin.ext h.symm)
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
    · intro hnot
      exact absurd (Finset.mem_univ (⟨k, hk⟩ : Fin L)) hnot
  · rw [hp k (not_lt.mp hk)]
    symm
    refine Finset.sum_eq_zero fun m _ => ?_
    have hne : k ≠ m.val := ne_of_gt (lt_of_lt_of_le m.2 (not_lt.mp hk))
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]

/-- Bilinear expansion of `koebeMoment (p * X ^ t * q)` for polynomials `p, q` of degree `< L`:
`koebeMoment (p * X ^ t * q) = ∑ m : Fin L, ∑ n : Fin L, p.coeff m * koebeQuadCoeff (t + m + n) * q.coeff n`. -/
theorem koebeMoment_mul_X_pow_mul_eq_sum {L : ℕ} (t : ℕ) (p q : Polynomial ℚ)
    (hp : ∀ m ≥ L, p.coeff m = 0) (hq : ∀ n ≥ L, q.coeff n = 0) :
    koebeMoment (p * Polynomial.X ^ t * q) =
      ∑ m : Fin L, ∑ n : Fin L,
        p.coeff m.val * koebeQuadCoeff (t + m.val + n.val) * q.coeff n.val := by
  have hp_eq := poly_eq_sum_fin p hp
  have hq_eq := poly_eq_sum_fin q hq
  conv_lhs => rw [hp_eq, hq_eq]
  rw [Finset.sum_mul, Finset.sum_mul, koebeMoment_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum, koebeMoment_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hterm : Polynomial.C (p.coeff m.val) * Polynomial.X ^ m.val * Polynomial.X ^ t *
      (Polynomial.C (q.coeff n.val) * Polynomial.X ^ n.val) =
      Polynomial.C (p.coeff m.val * q.coeff n.val) * Polynomial.X ^ (t + m.val + n.val) := by
    rw [map_mul]
    ring
  rw [hterm, koebeMoment_C_mul, koebeMoment_X_pow]
  ring

/-- The `L × L` lower-unitriangular Chebyshev change-of-basis matrix
`U_{i, m} = (koebeOrthPoly i).coeff m` (`0 ≤ i, m < L`). -/
noncomputable def koebeOrthBasisMat (L : ℕ) : Matrix (Fin L) (Fin L) ℚ :=
  Matrix.of fun i m => (koebeOrthPoly i.val).coeff m.val

@[simp]
theorem koebeOrthBasisMat_apply (L : ℕ) (i m : Fin L) :
    koebeOrthBasisMat L i m = (koebeOrthPoly i.val).coeff m.val := rfl

/-- `koebeOrthBasisMat L` is lower-triangular. -/
theorem koebeOrthBasisMat_isLowerTriangular (L : ℕ) :
    (koebeOrthBasisMat L).IsLowerTriangular := by
  intro i m him
  exact koebeOrthPoly_coeff_gt him

/-- `koebeOrthBasisMat L` has unit diagonal (`U i i = 1`). -/
theorem koebeOrthBasisMat_diag (L : ℕ) (i : Fin L) :
    koebeOrthBasisMat L i i = 1 :=
  koebeOrthPoly_coeff_self i.val

/-- `(koebeOrthBasisMat L).det = 1` for every `L : ℕ`. -/
theorem koebeOrthBasisMat_det (L : ℕ) :
    (koebeOrthBasisMat L).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (koebeOrthBasisMat_isLowerTriangular L)]
  exact Finset.prod_eq_one fun i _ => koebeOrthBasisMat_diag L i

/-- `koebeOrthBasisMat L` is nonsingular (`IsUnit (koebeOrthBasisMat L).det`). -/
theorem koebeOrthBasisMat_isUnit_det (L : ℕ) :
    IsUnit (koebeOrthBasisMat L).det := by
  rw [koebeOrthBasisMat_det L]
  exact isUnit_one

/-- The diagonal weight vector `koebeOrthDiag L k = if k.val = 0 then 1 else (1 / 2 : ℚ) ^ (k.val - 1)`. -/
def koebeOrthDiag (L : ℕ) (k : Fin L) : ℚ :=
  if k.val = 0 then 1 else (1 / 2 : ℚ) ^ (k.val - 1)

/-- Every diagonal entry `koebeOrthDiag L k` is strictly positive (`0 < koebeOrthDiag L k`). -/
theorem koebeOrthDiag_pos (L : ℕ) (k : Fin L) :
    0 < koebeOrthDiag L k := by
  unfold koebeOrthDiag
  split_ifs
  · norm_num
  · positivity

/-- **Exact Diagonalization of `hankelMat koebeQuadCoeff 0 L` (`U * H₀ * Uᵀ = D`):**
For every `L : ℕ`,
`koebeOrthBasisMat L * hankelMat koebeQuadCoeff 0 L * (koebeOrthBasisMat L)ᵀ = Matrix.diagonal (koebeOrthDiag L)`. -/
theorem koebeOrthBasisMat_mul_hankel_zero_mul_transpose (L : ℕ) :
    koebeOrthBasisMat L * hankelMat koebeQuadCoeff 0 L * (koebeOrthBasisMat L).transpose =
      Matrix.diagonal (koebeOrthDiag L) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, koebeOrthBasisMat_apply, hankelMat_apply,
    Finset.sum_mul, Matrix.diagonal_apply, koebeOrthDiag]
  have hi : ∀ m ≥ L, (koebeOrthPoly i.val).coeff m = 0 :=
    fun m hm => koebeOrthPoly_coeff_gt (lt_of_lt_of_le i.2 hm)
  have hj : ∀ n ≥ L, (koebeOrthPoly j.val).coeff n = 0 :=
    fun n hn => koebeOrthPoly_coeff_gt (lt_of_lt_of_le j.2 hn)
  have hmom := koebeMoment_mul_X_pow_mul_eq_sum 0 (koebeOrthPoly i.val) (koebeOrthPoly j.val) hi hj
  rw [pow_zero, mul_one] at hmom
  have hsum : (∑ x : Fin L, ∑ x_1 : Fin L,
        (koebeOrthPoly i.val).coeff x_1.val * koebeQuadCoeff (0 + x_1.val + x.val) *
          (koebeOrthPoly j.val).coeff x.val) =
      ∑ m : Fin L, ∑ n : Fin L,
        (koebeOrthPoly i.val).coeff m.val * koebeQuadCoeff (0 + m.val + n.val) *
          (koebeOrthPoly j.val).coeff n.val := by
    rw [Finset.sum_comm]
  rw [hsum, ← hmom, koebeMoment_mul_koebeOrthPoly i.val j.val]
  simp [Fin.ext_iff]

/-- Product of `koebeOrthDiag L` equals `(1 / 2 : ℚ) ^ ((L - 1) * (L - 2) / 2)` for all `L : ℕ`. -/
theorem prod_koebeOrthDiag (L : ℕ) :
    (∏ k : Fin L, koebeOrthDiag L k) = (1 / 2 : ℚ) ^ ((L - 1) * (L - 2) / 2) := by
  induction L with
  | zero =>
    simp
  | succ L ih =>
    rw [Fin.prod_univ_castSucc]
    have hcast : (∏ i : Fin L, koebeOrthDiag (L + 1) i.castSucc) =
        ∏ i : Fin L, koebeOrthDiag L i := rfl
    rw [hcast, ih]
    cases L with
    | zero =>
      simp [koebeOrthDiag]
    | succ m =>
      have hlast : koebeOrthDiag (m + 1 + 1) (Fin.last (m + 1)) = (1 / 2 : ℚ) ^ m := by
        simp [koebeOrthDiag, Fin.val_last]
      rw [hlast, ← pow_add]
      congr 1
      change m * (m - 1) / 2 + m = (m + 1) * m / 2
      rw [add_comm]
      exact add_triangle_div_two m

/-- **Exact Closed Form for `(hankelMat koebeQuadCoeff 0 L).det` for ALL `L : ℕ`:**
For every `L : ℕ`,
`(hankelMat koebeQuadCoeff 0 L).det = (1 / 2 : ℚ) ^ ((L - 1) * (L - 2) / 2)`
(`= 1, 1, 1/2, 1/8, 1/64, ...` for `L = 1, 2, 3, 4, 5`). -/
theorem hankel_koebeQuadCoeff_zero_det (L : ℕ) :
    (hankelMat koebeQuadCoeff 0 L).det = (1 / 2 : ℚ) ^ ((L - 1) * (L - 2) / 2) := by
  have hcong := congrArg Matrix.det (koebeOrthBasisMat_mul_hankel_zero_mul_transpose L)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, koebeOrthBasisMat_det L,
    one_mul, mul_one, Matrix.det_diagonal, prod_koebeOrthDiag L] at hcong
  exact hcong

/-- Strict determinant positivity `0 < (hankelMat koebeQuadCoeff 0 L).det` for ALL `L : ℕ`. -/
theorem hankel_koebeQuadCoeff_zero_det_pos (L : ℕ) :
    0 < (hankelMat koebeQuadCoeff 0 L).det := by
  rw [hankel_koebeQuadCoeff_zero_det L]
  positivity

/-- Concrete evaluations of `(hankelMat koebeQuadCoeff 0 L).det` for `L = 1, 2, 3, 4, 5`:
`1, 1, 1/2, 1/8, 1/64`. -/
theorem hankel_koebeQuadCoeff_zero_det_first_five :
    (hankelMat koebeQuadCoeff 0 1).det = 1 ∧
    (hankelMat koebeQuadCoeff 0 2).det = 1 ∧
    (hankelMat koebeQuadCoeff 0 3).det = 1 / 2 ∧
    (hankelMat koebeQuadCoeff 0 4).det = 1 / 8 ∧
    (hankelMat koebeQuadCoeff 0 5).det = 1 / 64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [hankel_koebeQuadCoeff_zero_det]; norm_num)

/-! ## Part 2: Universal Schur–Hilbert Positivity `0 < (hankelMat koebeQuadLogCoeff 1 L).det` &
    `∀ L` Split-Taylor Non-Vanishing (`0` `haux`!) -/

/-- Inverse Gram decomposition of `hankelMat koebeQuadCoeff 0 L`:
`hankelMat koebeQuadCoeff 0 L = (koebeOrthBasisMat L)⁻¹ * Matrix.diagonal (koebeOrthDiag L) * ((koebeOrthBasisMat L)⁻¹)ᵀ`. -/
theorem hankel_koebeQuadCoeff_zero_eq_inv_mul_diagonal (L : ℕ) :
    hankelMat koebeQuadCoeff 0 L =
      (koebeOrthBasisMat L)⁻¹ * Matrix.diagonal (koebeOrthDiag L) *
        ((koebeOrthBasisMat L)⁻¹).transpose := by
  let U := koebeOrthBasisMat L
  have hU : IsUnit U.det := koebeOrthBasisMat_isUnit_det L
  have hUT : IsUnit U.transpose.det := by
    rw [Matrix.det_transpose]; exact hU
  have hdiag := koebeOrthBasisMat_mul_hankel_zero_mul_transpose L
  calc hankelMat koebeQuadCoeff 0 L
      = (U⁻¹ * U) * hankelMat koebeQuadCoeff 0 L * (U.transpose * (U.transpose)⁻¹) := by
        rw [Matrix.nonsing_inv_mul U hU, Matrix.mul_nonsing_inv U.transpose hUT,
          Matrix.one_mul, Matrix.mul_one]
    _ = U⁻¹ * (U * hankelMat koebeQuadCoeff 0 L * U.transpose) * (U⁻¹).transpose := by
        rw [Matrix.transpose_nonsing_inv]
        simp only [Matrix.mul_assoc]
    _ = U⁻¹ * Matrix.diagonal (koebeOrthDiag L) * (U⁻¹).transpose := by
        rw [hdiag]

/-- Entrywise positive-weight Gram decomposition of `koebeQuadCoeff (i.val + j.val)` for `i, j : Fin L`:
`koebeQuadCoeff (i.val + j.val) = ∑ k : Fin L, koebeOrthDiag L k * (koebeOrthBasisMat L)⁻¹ i k * (koebeOrthBasisMat L)⁻¹ j k`. -/
theorem koebeQuadCoeff_add_eq_sum_gram (L : ℕ) (i j : Fin L) :
    koebeQuadCoeff (i.val + j.val) =
      ∑ k : Fin L,
        koebeOrthDiag L k * (koebeOrthBasisMat L)⁻¹ i k * (koebeOrthBasisMat L)⁻¹ j k := by
  have h := congrFun (congrFun (hankel_koebeQuadCoeff_zero_eq_inv_mul_diagonal L) i) j
  simp only [hankelMat_apply, zero_add, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.transpose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- Every shifted Hankel matrix `hankelMat a t L` over a commutative ring with trivial star is Hermitian. -/
theorem hankelMat_isHermitian {R : Type*} [CommRing R] [StarRing R] [TrivialStar R]
    (a : ℕ → R) (t L : ℕ) :
    (hankelMat a t L).IsHermitian := by
  ext i j
  simp [hankelMat, Matrix.conjTranspose_apply, add_assoc, add_comm i.val j.val]

/-- Bilinear Gram identity over any commutative ring `R`:
if `M i j = ∑ k : Fin L, d k * V i k * V j k`, then
`v ⬝ᵥ (M *ᵥ v) = ∑ k : Fin L, d k * (∑ i : Fin L, V i k * v i) ^ 2`. -/
theorem dotProduct_mulVec_eq_sum_sq_of_gram {R : Type*} [CommRing R] {L : ℕ}
    (M : Matrix (Fin L) (Fin L) R) (V : Fin L → Fin L → R) (d : Fin L → R)
    (hM : ∀ i j : Fin L, M i j = ∑ k : Fin L, d k * V i k * V j k) (v : Fin L → R) :
    v ⬝ᵥ (M *ᵥ v) = ∑ k : Fin L, d k * (∑ i : Fin L, V i k * v i) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec]
  have hrew : (∑ i : Fin L, v i * ∑ j : Fin L, M i j * v j) =
      ∑ i : Fin L, ∑ j : Fin L, ∑ k : Fin L,
        d k * (V i k * v i) * (V j k * v j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hM i j, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hrew, Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext j
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Quadratic form of `hankelMat koebeQuadCoeff 0 L` as a positive-weight sum of squares:
`v ⬝ᵥ (hankelMat koebeQuadCoeff 0 L *ᵥ v) = ∑ k : Fin L, koebeOrthDiag L k * (((koebeOrthBasisMat L)⁻¹)ᵀ *ᵥ v) k ^ 2`. -/
theorem hankel_koebeQuadCoeff_zero_quadratic_form (L : ℕ) (v : Fin L → ℚ) :
    v ⬝ᵥ (hankelMat koebeQuadCoeff 0 L *ᵥ v) =
      ∑ k : Fin L, koebeOrthDiag L k * (((koebeOrthBasisMat L)⁻¹).transpose *ᵥ v) k ^ 2 := by
  rw [dotProduct_mulVec_eq_sum_sq_of_gram (hankelMat koebeQuadCoeff 0 L)
    (fun i k => (koebeOrthBasisMat L)⁻¹ i k) (koebeOrthDiag L)
    (fun i j => by simpa [hankelMat_apply] using koebeQuadCoeff_add_eq_sum_gram L i j) v]
  rfl

/-- Strict positive definiteness of `hankelMat koebeQuadCoeff 0 L` over `ℚ` for ALL `L : ℕ`. -/
theorem hankel_koebeQuadCoeff_zero_posDef (L : ℕ) :
    (hankelMat koebeQuadCoeff 0 L).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hankelMat_isHermitian koebeQuadCoeff 0 L, fun v hv => ?_⟩
  simp only [star_trivial]
  rw [hankel_koebeQuadCoeff_zero_quadratic_form L v]
  let U := koebeOrthBasisMat L
  have hU : IsUnit U.det := koebeOrthBasisMat_isUnit_det L
  have hw_ne : ((U⁻¹).transpose *ᵥ v) ≠ 0 := by
    intro h0
    apply hv
    calc v = (1 : Matrix (Fin L) (Fin L) ℚ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = (U.transpose * (U⁻¹).transpose) *ᵥ v := by
        rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul U hU, Matrix.transpose_one]
      _ = U.transpose *ᵥ ((U⁻¹).transpose *ᵥ v) := (Matrix.mulVec_mulVec v _ _).symm
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin L, ((U⁻¹).transpose *ᵥ v) k₀ ≠ 0 :=
    Function.ne_iff.mp hw_ne
  refine Finset.sum_pos'
    (fun k _ => mul_nonneg (koebeOrthDiag_pos L k).le (sq_nonneg _))
    ⟨k₀, Finset.mem_univ k₀, mul_pos (koebeOrthDiag_pos L k₀) (sq_pos_of_ne_zero hk₀)⟩

/-- Exact evaluation of the Hilbert moment matrix `hankelMoment (fun _ => 1) 0 1 m`:
`hankelMoment (fun _ => (1 : ℝ)) 0 1 m i j = 1 / (i.val + j.val + 1 : ℝ)`. -/
theorem hankelMoment_one_apply (m : ℕ) (i j : Fin (m + 1)) :
    hankelMoment (fun _ => (1 : ℝ)) 0 1 m i j = 1 / ((i.val + j.val : ℕ) + 1 : ℝ) := by
  simp only [hankelMoment, Matrix.of_apply, one_mul]
  rw [integral_pow]
  have hpos : i.val + j.val + 1 ≠ 0 := Nat.succ_ne_zero _
  rw [one_pow, zero_pow hpos, sub_zero]

/-- The Hilbert moment matrix `hankelMoment (fun _ => (1 : ℝ)) 0 1 m` is positive definite for every `m : ℕ`. -/
theorem hilbertMoment_posDef (m : ℕ) :
    (hankelMoment (fun _ => (1 : ℝ)) 0 1 m).PosDef :=
  hankelMoment_posDef (by norm_num : (0 : ℝ) < 1) continuousOn_const
    (fun _ _ => by norm_num) m

/-- For any vector `u : Fin (m + 1) → ℝ`, `0 ≤ u ⬝ᵥ (hankelMoment (fun _ => 1) 0 1 m *ᵥ u)`. -/
theorem hilbertMoment_quadratic_nonneg (m : ℕ) (u : Fin (m + 1) → ℝ) :
    0 ≤ u ⬝ᵥ (hankelMoment (fun _ => (1 : ℝ)) 0 1 m *ᵥ u) := by
  by_cases hu : u = 0
  · subst hu; simp
  · exact (hankel_quadratic_form_pos (by norm_num : (0 : ℝ) < 1) continuousOn_const
      (fun _ _ => by norm_num) m hu).le

/-- Entrywise Schur–Hilbert factorization of `hankelMat koebeQuadLogCoeff 1 (m + 1)` over `ℝ`:
`((hankelMat koebeQuadLogCoeff 1 (m + 1)).map Rat.cast) i j =
 (koebeQuadCoeff (i.val + j.val) : ℝ) * hankelMoment (fun _ => 1) 0 1 m i j`. -/
theorem hankel_koebeQuadLogCoeff_real_apply (m : ℕ) (i j : Fin (m + 1)) :
    (hankelMat koebeQuadLogCoeff 1 (m + 1)).map (Rat.cast : ℚ → ℝ) i j =
      (koebeQuadCoeff (i.val + j.val) : ℝ) * hankelMoment (fun _ => (1 : ℝ)) 0 1 m i j := by
  rw [Matrix.map_apply, hankelMat_apply, hankelMoment_one_apply]
  have hpos : 1 + i.val + j.val ≠ 0 := by omega
  have hsub : 1 + i.val + j.val - 1 = i.val + j.val := by omega
  simp only [koebeQuadLogCoeff, hpos, ↓reduceIte, hsub]
  push_cast
  ring

/-- General Hadamard–Gram quadratic-form decomposition over any commutative ring `R`:
if `M i j = (∑ k : Fin L, d k * V i k * V j k) * B i j`, then
`v ⬝ᵥ (M *ᵥ v) = ∑ k : Fin L, d k * ((fun i => V i k * v i) ⬝ᵥ (B *ᵥ (fun j => V j k * v j)))`. -/
theorem dotProduct_mulVec_hadamard_gram {R : Type*} [CommRing R] {L : ℕ}
    (M B : Matrix (Fin L) (Fin L) R) (V : Fin L → Fin L → R) (d : Fin L → R)
    (hM : ∀ i j : Fin L, M i j = (∑ k : Fin L, d k * V i k * V j k) * B i j)
    (v : Fin L → R) :
    v ⬝ᵥ (M *ᵥ v) =
      ∑ k : Fin L,
        d k * ((fun i : Fin L => V i k * v i) ⬝ᵥ (B *ᵥ (fun j : Fin L => V j k * v j))) := by
  simp only [dotProduct, Matrix.mulVec]
  have hrew : (∑ i : Fin L, v i * ∑ j : Fin L, M i j * v j) =
      ∑ i : Fin L, ∑ j : Fin L, ∑ k : Fin L,
        d k * (V i k * v i) * (B i j * (V j k * v j)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hM i j, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hrew, Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext j
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- **Schur–Hilbert Quadratic-Form Decomposition of `hankelMat koebeQuadLogCoeff 1 (m + 1)`:**
For every `v : Fin (m + 1) → ℝ`, writing `w k i := ((koebeOrthBasisMat (m + 1))⁻¹ i k : ℝ) * v i`,
`v ⬝ᵥ ((hankelMat koebeQuadLogCoeff 1 (m + 1)).map Rat.cast *ᵥ v) =
 ∑ k : Fin (m + 1), (koebeOrthDiag (m + 1) k : ℝ) * (w k ⬝ᵥ (hankelMoment (fun _ => 1) 0 1 m *ᵥ w k))`. -/
theorem hankel_koebeQuadLogCoeff_real_quadratic_form (m : ℕ) (v : Fin (m + 1) → ℝ) :
    v ⬝ᵥ ((hankelMat koebeQuadLogCoeff 1 (m + 1)).map (Rat.cast : ℚ → ℝ) *ᵥ v) =
      ∑ k : Fin (m + 1),
        (koebeOrthDiag (m + 1) k : ℝ) *
          ((fun i : Fin (m + 1) => ((koebeOrthBasisMat (m + 1))⁻¹ i k : ℝ) * v i) ⬝ᵥ
            (hankelMoment (fun _ => (1 : ℝ)) 0 1 m *ᵥ
              (fun j : Fin (m + 1) => ((koebeOrthBasisMat (m + 1))⁻¹ j k : ℝ) * v j))) := by
  refine dotProduct_mulVec_hadamard_gram
    ((hankelMat koebeQuadLogCoeff 1 (m + 1)).map (Rat.cast : ℚ → ℝ))
    (hankelMoment (fun _ => (1 : ℝ)) 0 1 m)
    (fun i k => ((koebeOrthBasisMat (m + 1))⁻¹ i k : ℝ))
    (fun k => (koebeOrthDiag (m + 1) k : ℝ))
    (fun i j => ?_) v
  rw [hankel_koebeQuadLogCoeff_real_apply m i j, koebeQuadCoeff_add_eq_sum_gram (m + 1) i j]
  push_cast
  rfl

/-- **Universal Strict Positive Definiteness of `hankelMat koebeQuadLogCoeff 1 L` Over `ℝ` for ALL `L : ℕ`:**
For every `L : ℕ`, `((hankelMat koebeQuadLogCoeff 1 L).map (Rat.cast : ℚ → ℝ)).PosDef`. -/
theorem hankel_koebeQuadLogCoeff_real_posDef (L : ℕ) :
    ((hankelMat koebeQuadLogCoeff 1 L).map (Rat.cast : ℚ → ℝ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv => ?_⟩
  · ext i j
    simp [hankelMat, Matrix.conjTranspose_apply, add_assoc, add_comm i.val j.val]
  · simp only [star_trivial]
    cases L with
    | zero =>
      exfalso
      apply hv
      ext i
      exact Fin.elim0 i
    | succ m =>
      rw [hankel_koebeQuadLogCoeff_real_quadratic_form m v]
      let U := koebeOrthBasisMat (m + 1)
      let V := U⁻¹
      have hU : IsUnit U.det := koebeOrthBasisMat_isUnit_det (m + 1)
      have hVU : V * U = 1 := Matrix.nonsing_inv_mul U hU
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (m + 1), v i₀ ≠ 0 := Function.ne_iff.mp hv
      have hrow_ne : ∃ k₀ : Fin (m + 1), V i₀ k₀ ≠ 0 := by
        by_contra hnot
        push Not at hnot
        have h1 : (V * U) i₀ i₀ = 1 := by
          rw [hVU]
          simp
        have h0 : (V * U) i₀ i₀ = 0 := by
          simp only [Matrix.mul_apply]
          exact Finset.sum_eq_zero fun k _ => by rw [hnot k, zero_mul]
        exact one_ne_zero (h1.symm.trans h0)
      obtain ⟨k₀, hk₀⟩ := hrow_ne
      let w : Fin (m + 1) → Fin (m + 1) → ℝ := fun k i => (V i k : ℝ) * v i
      have hwk₀_ne : w k₀ ≠ 0 := by
        intro h0
        have h := congrFun h0 i₀
        simp only [w, Pi.zero_apply] at h
        exact mul_ne_zero (Rat.cast_ne_zero.mpr hk₀) hi₀ h
      have hpos_k₀ : 0 < w k₀ ⬝ᵥ (hankelMoment (fun _ => (1 : ℝ)) 0 1 m *ᵥ w k₀) :=
        hankel_quadratic_form_pos (by norm_num : (0 : ℝ) < 1) continuousOn_const
          (fun _ _ => by norm_num) m hwk₀_ne
      have hdiag_pos : ∀ k : Fin (m + 1), 0 < (koebeOrthDiag (m + 1) k : ℝ) :=
        fun k => Rat.cast_pos.mpr (koebeOrthDiag_pos (m + 1) k)
      refine Finset.sum_pos'
        (fun k _ => mul_nonneg (hdiag_pos k).le (hilbertMoment_quadratic_nonneg m (w k)))
        ⟨k₀, Finset.mem_univ k₀, mul_pos (hdiag_pos k₀) hpos_k₀⟩

/-- **Universal Strict Positive Definiteness of `hankelMat koebeQuadLogCoeff 1 L` Over `ℚ` for ALL `L : ℕ`:**
For every `L : ℕ`, `(hankelMat koebeQuadLogCoeff 1 L).PosDef`. -/
theorem hankel_koebeQuadLogCoeff_posDef (L : ℕ) :
    (hankelMat koebeQuadLogCoeff 1 L).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hankelMat_isHermitian koebeQuadLogCoeff 1 L, fun v hv => ?_⟩
  simp only [star_trivial]
  have hvR : (fun i : Fin L => (v i : ℝ)) ≠ 0 := by
    intro h0
    apply hv
    ext i
    have hi : ((v i : ℚ) : ℝ) = ((0 : ℚ) : ℝ) := by
      simpa using congrFun h0 i
    exact Rat.cast_injective hi
  have hposR := (Matrix.posDef_iff_dotProduct_mulVec.mp
    (hankel_koebeQuadLogCoeff_real_posDef L)).2 hvR
  simp only [star_trivial] at hposR
  have hcast : ((v ⬝ᵥ (hankelMat koebeQuadLogCoeff 1 L *ᵥ v) : ℚ) : ℝ) =
      (fun i : Fin L => (v i : ℝ)) ⬝ᵥ
        ((hankelMat koebeQuadLogCoeff 1 L).map (Rat.cast : ℚ → ℝ) *ᵥ
          (fun i : Fin L => (v i : ℝ))) := by
    simp [dotProduct, Matrix.mulVec]
  rw [← hcast] at hposR
  exact Rat.cast_pos.mp hposR

/-- **Universal Hankel Determinant Positivity for `koebeQuadLogCoeff` (`∀ L : ℕ`):**
For every `L : ℕ`, `0 < (hankelMat koebeQuadLogCoeff 1 L).det`. -/
theorem hankel_koebeQuadLogCoeff_det_pos (L : ℕ) :
    0 < (hankelMat koebeQuadLogCoeff 1 L).det := by
  have hposR : 0 < ((hankelMat koebeQuadLogCoeff 1 L).map (Rat.cast : ℚ → ℝ)).det :=
    (hankel_koebeQuadLogCoeff_real_posDef L).det_pos
  have hmap : (hankelMat koebeQuadLogCoeff 1 L).map (Rat.cast : ℚ → ℝ) =
      (algebraMap ℚ ℝ).mapMatrix (hankelMat koebeQuadLogCoeff 1 L) := by
    ext i j; rfl
  rw [hmap, ← RingHom.map_det] at hposR
  exact Rat.cast_pos.mp hposR

/-- Non-vanishing of `(hankelMat koebeQuadLogCoeff 1 L).det` for ALL `L : ℕ`. -/
theorem hankel_koebeQuadLogCoeff_det_ne_zero (L : ℕ) :
    (hankelMat koebeQuadLogCoeff 1 L).det ≠ 0 :=
  (hankel_koebeQuadLogCoeff_det_pos L).ne'

/-- **Universal Rank-2 Split-Taylor Determinant Non-Vanishing for `koebeQuadLogSeries` (`∀ L : ℕ`, `0` `haux`!):**
For every formal pullback map `φ : PowerSeries ℚ` with `PowerSeries.constantCoeff φ = 0` and
`PowerSeries.coeff 1 φ ≠ 0`, and **every** truncation order `L : ℕ`,
`(splitTaylorMat φ koebeQuadLogSeries L).det ≠ 0`. -/
theorem splitTaylorMat_koebe_det_ne_zero
    (φ : PowerSeries ℚ) (hφ0 : PowerSeries.constantCoeff φ = 0)
    (hφ1 : PowerSeries.coeff 1 φ ≠ 0) (L : ℕ) :
    (splitTaylorMat φ koebeQuadLogSeries L).det ≠ 0 := by
  rw [splitTaylorMat_det φ koebeQuadLogSeries hφ0 L]
  simp only [coeff_koebeQuadLogSeries]
  have hsign : (-1 : ℚ) ^ (L * (L - 1) / 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hpow : (PowerSeries.coeff 1 φ) ^ (L * (2 * L - 1)) ≠ 0 := pow_ne_zero _ hφ1
  exact mul_ne_zero (mul_ne_zero hsign hpow) (hankel_koebeQuadLogCoeff_det_ne_zero L)

/-! ## Part 3: Exact `2d + 1` Padé Normality (`ord₀(P₀ + P₁ · koebeQuadLogSeries) ≤ 2 d + 1`) &
    `O3` Period-4 Shift-1 Vanishing Witness -/

/-- Exact Hankel linear-system representation of the `(d + 1 + i)`-th Taylor coefficient of
`(P₁ : PowerSeries ℚ) * koebeQuadLogSeries` when `P₁.natDegree ≤ d`:
`PowerSeries.coeff (d + 1 + i.val) ((P₁ : PowerSeries ℚ) * koebeQuadLogSeries) =
 (hankelMat koebeQuadLogCoeff 1 (d + 1) *ᵥ (fun j : Fin (d + 1) => P₁.coeff (d - j.val))) i`. -/
theorem coeff_poly_mul_koebeQuadLogSeries_eq_hankel_mulVec
    (P₁ : Polynomial ℚ) (d : ℕ) (hP₁ : P₁.natDegree ≤ d) (i : Fin (d + 1)) :
    PowerSeries.coeff (d + 1 + i.val) ((P₁ : PowerSeries ℚ) * koebeQuadLogSeries) =
      (hankelMat koebeQuadLogCoeff 1 (d + 1) *ᵥ
        (fun j : Fin (d + 1) => P₁.coeff (d - j.val))) i := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have htrunc :
      (∑ m ∈ Finset.range (d + 1 + i.val + 1),
        PowerSeries.coeff m (P₁ : PowerSeries ℚ) *
          PowerSeries.coeff (d + 1 + i.val - m) koebeQuadLogSeries) =
      ∑ m ∈ Finset.range (d + 1),
        P₁.coeff m * koebeQuadLogCoeff (d + 1 + i.val - m) := by
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr (by omega : d + 1 ≤ d + 1 + i.val + 1))]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [Polynomial.coeff_coe, coeff_koebeQuadLogSeries]
    · intro m _ hnot
      rw [Finset.mem_range, not_lt] at hnot
      rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  rw [htrunc, ← Fin.sum_univ_eq_sum_range
    (fun m => P₁.coeff m * koebeQuadLogCoeff (d + 1 + i.val - m)) (d + 1)]
  rw [← Equiv.sum_comp Fin.revPerm]
  simp only [Matrix.mulVec, dotProduct, hankelMat_apply, Fin.revPerm_apply, Fin.val_rev]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : j.val ≤ d := Nat.lt_succ_iff.mp j.2
  have hsub1 : d + 1 - (j.val + 1) = d - j.val := by omega
  have hsub2 : d + 1 + i.val - (d - j.val) = 1 + i.val + j.val := by omega
  rw [hsub1, hsub2, mul_comm]

/-- **Padé Uniqueness Theorem for `koebeQuadLogSeries`:**
If `P₀, P₁ : Polynomial ℚ` satisfy `P₀.natDegree ≤ d`, `P₁.natDegree ≤ d`, and
`PowerSeries.coeff k ((P₀ : PowerSeries ℚ) + (P₁ : PowerSeries ℚ) * koebeQuadLogSeries) = 0`
for all `k ≤ 2 * d + 1`, then `P₀ = 0 ∧ P₁ = 0`. -/
theorem koebe_pade_eq_zero_of_coeff_vanish
    (P₀ P₁ : Polynomial ℚ) (d : ℕ)
    (hP₀ : P₀.natDegree ≤ d) (hP₁ : P₁.natDegree ≤ d)
    (hvanish : ∀ k ≤ 2 * d + 1,
      PowerSeries.coeff k ((P₀ : PowerSeries ℚ) + (P₁ : PowerSeries ℚ) * koebeQuadLogSeries) = 0) :
    P₀ = 0 ∧ P₁ = 0 := by
  let H := hankelMat koebeQuadLogCoeff 1 (d + 1)
  let v : Fin (d + 1) → ℚ := fun j => P₁.coeff (d - j.val)
  have hHv : H *ᵥ v = 0 := by
    ext i
    rw [Pi.zero_apply, ← coeff_poly_mul_koebeQuadLogSeries_eq_hankel_mulVec P₁ d hP₁ i]
    have hk : d + 1 + i.val ≤ 2 * d + 1 := by have := i.2; omega
    have h0 := hvanish (d + 1 + i.val) hk
    rw [map_add, Polynomial.coeff_coe,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P₀.natDegree < d + 1 + i.val),
      zero_add] at h0
    exact h0
  have hH_unit : IsUnit H.det :=
    isUnit_iff_ne_zero.mpr (hankel_koebeQuadLogCoeff_det_ne_zero (d + 1))
  have hv0 : v = 0 := by
    calc v = (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = (H⁻¹ * H) *ᵥ v := by rw [Matrix.nonsing_inv_mul H hH_unit]
      _ = H⁻¹ *ᵥ (H *ᵥ v) := (Matrix.mulVec_mulVec v H⁻¹ H).symm
      _ = 0 := by rw [hHv, Matrix.mulVec_zero]
  have hP₁_zero : P₁ = 0 := by
    ext m
    rw [Polynomial.coeff_zero]
    by_cases hm : m ≤ d
    · have hj := congrFun hv0 ⟨d - m, by omega⟩
      simp only [v, Pi.zero_apply] at hj
      have hsub : d - (d - m) = m := by omega
      rwa [hsub] at hj
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hP₀_zero : P₀ = 0 := by
    ext k
    rw [Polynomial.coeff_zero]
    by_cases hk : k ≤ d
    · have h0 := hvanish k (by omega)
      rw [hP₁_zero, Polynomial.coe_zero, zero_mul, add_zero, Polynomial.coeff_coe] at h0
      exact h0
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  exact ⟨hP₀_zero, hP₁_zero⟩

/-- **Exact `2d + 1` Padé Normality for `koebeQuadLogSeries` (`koebe_pade_vanishing_order_le`):**
For ANY `P₀, P₁ : Polynomial ℚ` with `P₀ ≠ 0 ∨ P₁ ≠ 0` and `d = max P₀.natDegree P₁.natDegree`,
there exists `k ≤ 2 * d + 1` such that
`PowerSeries.coeff k ((P₀ : PowerSeries ℚ) + (P₁ : PowerSeries ℚ) * koebeQuadLogSeries) ≠ 0`. -/
theorem koebe_pade_vanishing_order_le
    (P₀ P₁ : Polynomial ℚ) (hne : P₀ ≠ 0 ∨ P₁ ≠ 0) :
    ∃ k ≤ 2 * max P₀.natDegree P₁.natDegree + 1,
      PowerSeries.coeff k
        ((P₀ : PowerSeries ℚ) + (P₁ : PowerSeries ℚ) * koebeQuadLogSeries) ≠ 0 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨h0, h1⟩ := koebe_pade_eq_zero_of_coeff_vanish P₀ P₁
    (max P₀.natDegree P₁.natDegree) (le_max_left _ _) (le_max_right _ _) hnot
  rcases hne with hP₀ | hP₁
  · exact hP₀ h0
  · exact hP₁ h1

/-- Degree-bounded formulation of `koebe_pade_vanishing_order_le` for any upper bound `d` with
`P₀.natDegree ≤ d` and `P₁.natDegree ≤ d`. -/
theorem koebe_pade_vanishing_order_le_of_natDegree_le
    (P₀ P₁ : Polynomial ℚ) (d : ℕ)
    (hP₀ : P₀.natDegree ≤ d) (hP₁ : P₁.natDegree ≤ d) (hne : P₀ ≠ 0 ∨ P₁ ≠ 0) :
    ∃ k ≤ 2 * d + 1,
      PowerSeries.coeff k
        ((P₀ : PowerSeries ℚ) + (P₁ : PowerSeries ℚ) * koebeQuadLogSeries) ≠ 0 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨h0, h1⟩ := koebe_pade_eq_zero_of_coeff_vanish P₀ P₁ d hP₀ hP₁ hnot
  rcases hne with h0' | h1'
  · exact h0' h0
  · exact h1' h1

/-! ### Exact Shift-1 Quotient Congruence & `O3` Period-4 Vanishing Witness (`L % 4 = 2`) -/

/-- The quotient polynomial `koebeQuotPoly j = ∑ n ∈ Finset.range (j + 1), C ((koebeOrthPoly (j + 1)).coeff (n + 1)) * X ^ n`
satisfying `koebeOrthPoly (j + 1) = C ((koebeOrthPoly (j + 1)).coeff 0) + X * koebeQuotPoly j`. -/
noncomputable def koebeQuotPoly (j : ℕ) : Polynomial ℚ :=
  ∑ n ∈ Finset.range (j + 1),
    Polynomial.C ((koebeOrthPoly (j + 1)).coeff (n + 1)) * Polynomial.X ^ n

/-- Coefficient table of `koebeQuotPoly j`:
`(koebeQuotPoly j).coeff n = (koebeOrthPoly (j + 1)).coeff (n + 1)`. -/
theorem koebeQuotPoly_coeff (j n : ℕ) :
    (koebeQuotPoly j).coeff n = (koebeOrthPoly (j + 1)).coeff (n + 1) := by
  unfold koebeQuotPoly
  rw [Polynomial.finsetSum_coeff]
  by_cases hn : n < j + 1
  · rw [Finset.sum_eq_single n]
    · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro m _ hmn
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hmn]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hn) hnot
  · rw [koebeOrthPoly_coeff_gt (by omega : j + 1 < n + 1)]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hmn : n ≠ m := ne_of_gt (lt_of_lt_of_le (Finset.mem_range.mp hm) (not_lt.mp hn))
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hmn]

/-- Polynomial decomposition `X * koebeQuotPoly j = koebeOrthPoly (j + 1) - C ((koebeOrthPoly (j + 1)).coeff 0)`. -/
theorem X_mul_koebeQuotPoly (j : ℕ) :
    Polynomial.X * koebeQuotPoly j =
      koebeOrthPoly (j + 1) - Polynomial.C ((koebeOrthPoly (j + 1)).coeff 0) := by
  ext k
  rw [Polynomial.coeff_sub, Polynomial.coeff_C]
  cases k with
  | zero =>
    simp
  | succ n =>
    simp [Polynomial.coeff_X_mul, koebeQuotPoly_coeff]

/-- The `L × L` lower-unitriangular quotient change-of-basis matrix
`V_{j, n} = (koebeOrthPoly (j + 1)).coeff (n + 1)` (`0 ≤ j, n < L`). -/
noncomputable def koebeQuotBasisMat (L : ℕ) : Matrix (Fin L) (Fin L) ℚ :=
  Matrix.of fun j n => (koebeOrthPoly (j.val + 1)).coeff (n.val + 1)

@[simp]
theorem koebeQuotBasisMat_apply (L : ℕ) (j n : Fin L) :
    koebeQuotBasisMat L j n = (koebeOrthPoly (j.val + 1)).coeff (n.val + 1) := rfl

/-- `koebeQuotBasisMat L` is lower-triangular. -/
theorem koebeQuotBasisMat_isLowerTriangular (L : ℕ) :
    (koebeQuotBasisMat L).IsLowerTriangular := by
  intro j n hjn
  exact koebeOrthPoly_coeff_gt (Nat.succ_lt_succ hjn)

/-- `(koebeQuotBasisMat L).det = 1` for every `L : ℕ`. -/
theorem koebeQuotBasisMat_det (L : ℕ) :
    (koebeQuotBasisMat L).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (koebeQuotBasisMat_isLowerTriangular L)]
  exact Finset.prod_eq_one fun j _ => koebeOrthPoly_coeff_self (j.val + 1)

/-- Entry formula for `koebeOrthBasisMat L * hankelMat koebeQuadCoeff 1 L * (koebeQuotBasisMat L)ᵀ`:
- at row `i = 0`, entry `(0, j)` is `-(koebeOrthPoly (j.val + 1)).coeff 0`,
- at row `i > 0`, entry `(i, j)` is `(1 / 2) ^ (i.val - 1)` when `i.val = j.val + 1` and `0` otherwise. -/
theorem koebeOrthBasisMat_mul_hankel_one_mul_koebeQuotBasisMat_apply (L : ℕ) (i j : Fin L) :
    (koebeOrthBasisMat L * hankelMat koebeQuadCoeff 1 L * (koebeQuotBasisMat L).transpose) i j =
      if i.val = 0 then
        -(koebeOrthPoly (j.val + 1)).coeff 0
      else if i.val = j.val + 1 then
        (1 / 2 : ℚ) ^ (i.val - 1)
      else 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, koebeOrthBasisMat_apply, hankelMat_apply,
    koebeQuotBasisMat_apply, Finset.sum_mul]
  have hi : ∀ m ≥ L, (koebeOrthPoly i.val).coeff m = 0 :=
    fun m hm => koebeOrthPoly_coeff_gt (lt_of_lt_of_le i.2 hm)
  have hj : ∀ n ≥ L, (koebeQuotPoly j.val).coeff n = 0 := by
    intro n hn
    rw [koebeQuotPoly_coeff]
    exact koebeOrthPoly_coeff_gt (Nat.succ_lt_succ (lt_of_lt_of_le j.2 hn))
  have hmom := koebeMoment_mul_X_pow_mul_eq_sum 1 (koebeOrthPoly i.val) (koebeQuotPoly j.val) hi hj
  rw [pow_one] at hmom
  have hsum : (∑ x : Fin L, ∑ x_1 : Fin L,
        (koebeOrthPoly i.val).coeff x_1.val * koebeQuadCoeff (1 + x_1.val + x.val) *
          (koebeOrthPoly (j.val + 1)).coeff (x.val + 1)) =
      ∑ m : Fin L, ∑ n : Fin L,
        (koebeOrthPoly i.val).coeff m.val * koebeQuadCoeff (1 + m.val + n.val) *
          (koebeQuotPoly j.val).coeff n.val := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [koebeQuotPoly_coeff]
  have hi_mom : koebeMoment (koebeOrthPoly i.val) = if i.val = 0 then 1 else 0 := by
    have h0 := koebeMoment_mul_koebeOrthPoly i.val 0
    rw [koebeOrthPoly_zero, mul_one] at h0
    by_cases hi0 : i.val = 0
    · simp [hi0]
    · simp [hi0] at h0 ⊢; exact h0
  rw [hsum, ← hmom, mul_assoc, X_mul_koebeQuotPoly j.val, mul_sub, koebeMoment_sub,
    mul_comm (koebeOrthPoly i.val) (Polynomial.C _), koebeMoment_C_mul,
    koebeMoment_mul_koebeOrthPoly i.val (j.val + 1), hi_mom]
  by_cases hi0 : i.val = 0
  · simp [hi0]
  · by_cases hij : i.val = j.val + 1 <;> simp [hi0, hij]

/-- **Exact Shift-1 to Shift-0 Hankel Determinant Ratio Formula:**
For every `L : ℕ`,
`(hankelMat koebeQuadCoeff 1 L).det =
 (-1 : ℚ) ^ L * (koebeOrthPoly L).eval 0 * (hankelMat koebeQuadCoeff 0 L).det`. -/
theorem hankel_koebeQuadCoeff_one_det_eq (L : ℕ) :
    (hankelMat koebeQuadCoeff 1 L).det =
      (-1 : ℚ) ^ L * (koebeOrthPoly L).eval 0 * (hankelMat koebeQuadCoeff 0 L).det := by
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  cases L with
  | zero =>
    simp [hankelMat]
  | succ m =>
    let M := koebeOrthBasisMat (m + 1) * hankelMat koebeQuadCoeff 1 (m + 1) *
      (koebeQuotBasisMat (m + 1)).transpose
    have hM_det : M.det = (hankelMat koebeQuadCoeff 1 (m + 1)).det := by
      dsimp only [M]
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
        koebeOrthBasisMat_det (m + 1), koebeQuotBasisMat_det (m + 1), one_mul, mul_one]
    rw [← hM_det, Matrix.det_succ_column M (Fin.last m)]
    rw [Finset.sum_eq_single (0 : Fin (m + 1))]
    · have h0_entry : M 0 (Fin.last m) = -(koebeOrthPoly (m + 1)).coeff 0 := by
        dsimp only [M]
        rw [koebeOrthBasisMat_mul_hankel_one_mul_koebeQuotBasisMat_apply (m + 1) 0 (Fin.last m)]
        simp [Fin.val_last]
      have hsub : M.submatrix (0 : Fin (m + 1)).succAbove (Fin.last m).succAbove =
          Matrix.diagonal (fun i : Fin m => (1 / 2 : ℚ) ^ i.val) := by
        ext i j
        simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succAbove_last,
          Matrix.diagonal_apply, M]
        rw [koebeOrthBasisMat_mul_hankel_one_mul_koebeQuotBasisMat_apply (m + 1) i.succ j.castSucc]
        simp [Fin.ext_iff]
      have hprod : (∏ i : Fin m, (1 / 2 : ℚ) ^ i.val) =
          (hankelMat koebeQuadCoeff 0 (m + 1)).det := by
        rw [hankel_koebeQuadCoeff_zero_det (m + 1), Finset.prod_pow_eq_pow_sum]
        congr 1
        rw [Fin.sum_univ_eq_sum_range (fun i => i) m, Finset.sum_range_id]
        rfl
      rw [h0_entry, hsub, Matrix.det_diagonal, hprod, Fin.val_zero, Fin.val_last, zero_add,
        pow_succ]
      ring
    · intro i _ hi0
      have h0 : M i (Fin.last m) = 0 := by
        dsimp only [M]
        rw [koebeOrthBasisMat_mul_hankel_one_mul_koebeQuotBasisMat_apply (m + 1) i (Fin.last m)]
        have hival : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
        have hne : i.val ≠ m + 1 := ne_of_lt i.2
        simp [hival, Fin.val_last, hne]
      rw [h0, mul_zero, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_univ (0 : Fin (m + 1))) hnot

/-- Recurrence at `X = 0` for `koebeSecondPoly`:
`(koebeSecondPoly (n + 2)).eval 0 = (koebeSecondPoly (n + 1)).eval 0 - (1 / 2 : ℚ) * (koebeSecondPoly n).eval 0`. -/
theorem koebeSecondPoly_eval_zero_add_two (n : ℕ) :
    (koebeSecondPoly (n + 2)).eval 0 =
      (koebeSecondPoly (n + 1)).eval 0 - (1 / 2 : ℚ) * (koebeSecondPoly n).eval 0 := by
  rw [koebeSecondPoly_add_two n]
  simp

/-- Period-4 anti-periodicity of `(koebeSecondPoly n).eval 0`:
for all `n : ℕ`, `(koebeSecondPoly (n + 4)).eval 0 = -(1 / 4 : ℚ) * (koebeSecondPoly n).eval 0`. -/
theorem koebeSecondPoly_eval_zero_add_four (n : ℕ) :
    (koebeSecondPoly (n + 4)).eval 0 = -(1 / 4 : ℚ) * (koebeSecondPoly n).eval 0 := by
  have h1 := koebeSecondPoly_eval_zero_add_two n
  have h2 := koebeSecondPoly_eval_zero_add_two (n + 1)
  have h3 := koebeSecondPoly_eval_zero_add_two (n + 2)
  linarith

/-- First four evaluations of `(koebeSecondPoly n).eval 0` (`1, 1, 1/2, 0`). -/
theorem koebeSecondPoly_eval_zero_first_four :
    (koebeSecondPoly 0).eval 0 = 1 ∧
    (koebeSecondPoly 1).eval 0 = 1 ∧
    (koebeSecondPoly 2).eval 0 = 1 / 2 ∧
    (koebeSecondPoly 3).eval 0 = 0 := by
  have h0 : (koebeSecondPoly 0).eval 0 = 1 := by simp
  have h1 : (koebeSecondPoly 1).eval 0 = 1 := by simp
  have h2 : (koebeSecondPoly 2).eval 0 = 1 / 2 := by
    rw [koebeSecondPoly_eval_zero_add_two 0, h1, h0]; norm_num
  have h3 : (koebeSecondPoly 3).eval 0 = 0 := by
    rw [koebeSecondPoly_eval_zero_add_two 1, h2, h1]; norm_num
  exact ⟨h0, h1, h2, h3⟩

/-- `(koebeSecondPoly L).eval 0 = 0 ↔ L % 4 = 3` for all `L : ℕ`. -/
theorem koebeSecondPoly_eval_zero_eq_zero_iff (L : ℕ) :
    (koebeSecondPoly L).eval 0 = 0 ↔ L % 4 = 3 := by
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    obtain ⟨h0, h1, h2, h3⟩ := koebeSecondPoly_eval_zero_first_four
    rcases L with _ | _ | _ | _ | m
    · rw [h0]; decide
    · rw [h1]; decide
    · rw [h2]; norm_num
    · rw [h3]; decide
    · have hstep := koebeSecondPoly_eval_zero_add_four m
      have heq : m + 4 = m + 1 + 1 + 1 + 1 := rfl
      rw [← heq, hstep, mul_eq_zero]
      simp only [show (-(1 / 4 : ℚ)) ≠ 0 by norm_num, false_or, ih m (by omega),
        show (m + 4) % 4 = m % 4 by omega]

/-- Recurrence at `X = 0` for `koebeOrthPoly (m + 2)` when `m ≥ 1`:
`(koebeOrthPoly (m + 2)).eval 0 = (koebeOrthPoly (m + 1)).eval 0 - (1 / 2 : ℚ) * (koebeOrthPoly m).eval 0`. -/
theorem koebeOrthPoly_eval_zero_add_two_of_pos {m : ℕ} (hm : 1 ≤ m) :
    (koebeOrthPoly (m + 2)).eval 0 =
      (koebeOrthPoly (m + 1)).eval 0 - (1 / 2 : ℚ) * (koebeOrthPoly m).eval 0 := by
  rw [koebeOrthPoly_add_two_of_pos hm]
  simp

/-- Period-4 anti-periodicity of `(koebeOrthPoly m).eval 0` for `m ≥ 1`:
`(koebeOrthPoly (m + 4)).eval 0 = -(1 / 4 : ℚ) * (koebeOrthPoly m).eval 0`. -/
theorem koebeOrthPoly_eval_zero_add_four_of_pos {m : ℕ} (hm : 1 ≤ m) :
    (koebeOrthPoly (m + 4)).eval 0 = -(1 / 4 : ℚ) * (koebeOrthPoly m).eval 0 := by
  have h1 := koebeOrthPoly_eval_zero_add_two_of_pos hm
  have h2 := koebeOrthPoly_eval_zero_add_two_of_pos (by omega : 1 ≤ m + 1)
  have h3 := koebeOrthPoly_eval_zero_add_two_of_pos (by omega : 1 ≤ m + 2)
  linarith

/-- First five evaluations of `(koebeOrthPoly n).eval 0` (`1, 1, 0, -1/2, -1/2`). -/
theorem koebeOrthPoly_eval_zero_first_five :
    (koebeOrthPoly 0).eval 0 = 1 ∧
    (koebeOrthPoly 1).eval 0 = 1 ∧
    (koebeOrthPoly 2).eval 0 = 0 ∧
    (koebeOrthPoly 3).eval 0 = -1 / 2 ∧
    (koebeOrthPoly 4).eval 0 = -1 / 2 := by
  have h0 : (koebeOrthPoly 0).eval 0 = 1 := by simp
  have h1 : (koebeOrthPoly 1).eval 0 = 1 := by simp
  have h2 : (koebeOrthPoly 2).eval 0 = 0 := by simp
  have h3 : (koebeOrthPoly 3).eval 0 = -1 / 2 := by
    rw [koebeOrthPoly_eval_zero_add_two_of_pos (by omega : 1 ≤ 1), h2, h1]; norm_num
  have h4 : (koebeOrthPoly 4).eval 0 = -1 / 2 := by
    rw [koebeOrthPoly_eval_zero_add_two_of_pos (by omega : 1 ≤ 2), h3, h2]; norm_num
  exact ⟨h0, h1, h2, h3, h4⟩

/-- `(koebeOrthPoly L).eval 0 = 0 ↔ L % 4 = 2` for ALL `L : ℕ`. -/
theorem koebeOrthPoly_eval_zero_eq_zero_iff (L : ℕ) :
    (koebeOrthPoly L).eval 0 = 0 ↔ L % 4 = 2 := by
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := koebeOrthPoly_eval_zero_first_five
    rcases L with _ | _ | _ | _ | _ | m
    · rw [h0]; decide
    · rw [h1]; decide
    · rw [h2]; decide
    · rw [h3]; norm_num
    · rw [h4]; norm_num
    · have hstep := koebeOrthPoly_eval_zero_add_four_of_pos (by omega : 1 ≤ m + 1)
      have heq : m + 1 + 4 = m + 5 := by omega
      rw [heq] at hstep
      rw [hstep, mul_eq_zero]
      simp only [show (-(1 / 4 : ℚ)) ≠ 0 by norm_num, false_or,
        ih (m + 1) (by omega), show (m + 5) % 4 = (m + 1) % 4 by omega]

/-- **`O3` Period-4 Shift-1 Vanishing Witness (`o3_hankel_koebeQuadCoeff_shift_one_eq_zero_iff`):**
For every `L : ℕ`, the shift-`1` Hankel determinant `(hankelMat koebeQuadCoeff 1 L).det` vanishes
**if and only if `L % 4 = 2`** (`L = 2, 6, 10, ...`), whereas the integrated series
`koebeQuadLogCoeff` satisfies `0 < (hankelMat koebeQuadLogCoeff 1 L).det` for ALL `L : ℕ`! -/
theorem o3_hankel_koebeQuadCoeff_shift_one_eq_zero_iff (L : ℕ) :
    (hankelMat koebeQuadCoeff 1 L).det = 0 ↔ L % 4 = 2 := by
  rw [hankel_koebeQuadCoeff_one_det_eq L, mul_eq_zero, mul_eq_zero]
  have hsign : (-1 : ℚ) ^ L ≠ 0 := pow_ne_zero L (by norm_num)
  have hdet0 : (hankelMat koebeQuadCoeff 0 L).det ≠ 0 :=
    (hankel_koebeQuadCoeff_zero_det_pos L).ne'
  simp [hsign, hdet0, koebeOrthPoly_eval_zero_eq_zero_iff L]

/-- Concrete `O3` contrast at `L = 2` and `L = 6`:
`(hankelMat koebeQuadCoeff 1 2).det = 0` and `(hankelMat koebeQuadCoeff 1 6).det = 0`, whereas
`0 < (hankelMat koebeQuadLogCoeff 1 2).det` and `0 < (hankelMat koebeQuadLogCoeff 1 6).det`. -/
theorem o3_hankel_koebeQuadCoeff_shift_one_two_and_six :
    (hankelMat koebeQuadCoeff 1 2).det = 0 ∧
    (hankelMat koebeQuadCoeff 1 6).det = 0 ∧
    0 < (hankelMat koebeQuadLogCoeff 1 2).det ∧
    0 < (hankelMat koebeQuadLogCoeff 1 6).det :=
  ⟨(o3_hankel_koebeQuadCoeff_shift_one_eq_zero_iff 2).mpr rfl,
   (o3_hankel_koebeQuadCoeff_shift_one_eq_zero_iff 6).mpr rfl,
   hankel_koebeQuadLogCoeff_det_pos 2,
   hankel_koebeQuadLogCoeff_det_pos 6⟩

/-- **Master Wave-13 `R5.17b` Koebe `a = i` Chebyshev–Arcsine Hankel Closed Form, `∀ L` Schur
Positivity & Exact `2d + 1` Padé Normality Package:**
Bundles in one kernel-verified theorem:
1. Exact closed form `(hankelMat koebeQuadCoeff 0 L).det = (1 / 2 : ℚ) ^ ((L - 1) * (L - 2) / 2)`
   and positive definiteness `(hankelMat koebeQuadCoeff 0 L).PosDef` for all `L : ℕ`,
2. Universal Schur–Hilbert positive definiteness `(hankelMat koebeQuadLogCoeff 1 L).PosDef` and
   determinant positivity `0 < (hankelMat koebeQuadLogCoeff 1 L).det` for all `L : ℕ`,
3. Universal rank-2 split-Taylor determinant non-vanishing
   `(splitTaylorMat φ koebeQuadLogSeries L).det ≠ 0` for all `L : ℕ` (`0` `haux`!),
4. Exact `2d + 1` Padé normality `koebe_pade_vanishing_order_le` for all nonzero `(P₀, P₁) ∈ ℚ[X]²`, and
5. Exact `O3` period-4 shift-`1` vanishing classification
   `(hankelMat koebeQuadCoeff 1 L).det = 0 ↔ L % 4 = 2` for all `L : ℕ`. -/
theorem cdt_koebe_arcsine_and_pade_normality_master_package :
    (∀ L : ℕ, (hankelMat koebeQuadCoeff 0 L).det = (1 / 2 : ℚ) ^ ((L - 1) * (L - 2) / 2)) ∧
    (∀ L : ℕ, (hankelMat koebeQuadCoeff 0 L).PosDef) ∧
    (∀ L : ℕ, (hankelMat koebeQuadLogCoeff 1 L).PosDef) ∧
    (∀ L : ℕ, 0 < (hankelMat koebeQuadLogCoeff 1 L).det) ∧
    (∀ (φ : PowerSeries ℚ), PowerSeries.constantCoeff φ = 0 →
      PowerSeries.coeff 1 φ ≠ 0 → ∀ L : ℕ,
        (splitTaylorMat φ koebeQuadLogSeries L).det ≠ 0) ∧
    (∀ P₀ P₁ : Polynomial ℚ, P₀ ≠ 0 ∨ P₁ ≠ 0 →
      ∃ k ≤ 2 * max P₀.natDegree P₁.natDegree + 1,
        PowerSeries.coeff k
          ((P₀ : PowerSeries ℚ) + (P₁ : PowerSeries ℚ) * koebeQuadLogSeries) ≠ 0) ∧
    (∀ L : ℕ, (hankelMat koebeQuadCoeff 1 L).det = 0 ↔ L % 4 = 2) :=
  ⟨hankel_koebeQuadCoeff_zero_det,
   hankel_koebeQuadCoeff_zero_posDef,
   hankel_koebeQuadLogCoeff_posDef,
   hankel_koebeQuadLogCoeff_det_pos,
   splitTaylorMat_koebe_det_ne_zero,
   koebe_pade_vanishing_order_le,
   o3_hankel_koebeQuadCoeff_shift_one_eq_zero_iff⟩

end PiTower.CdtKoebeArcsineAndPadeNormality
