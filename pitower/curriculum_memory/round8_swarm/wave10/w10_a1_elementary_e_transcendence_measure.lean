import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.Polynomial.GaussLemma
import PiTower.Verified.Round8BivariateGelfondResultant
import PiTower.Verified.SylvesterResultantAndGelfond
import PiTower.Verified.SiegelAndSubharmonicBounds
import PiTower.Verified.TijdemanZeroEstimate
import PiTower.Verified.HermiteLindemann
import PiTower.Verified.BorelDworkRationality
import PiTower.Verified.PiTowerTrdegTwo

/-!
# Unconditional Zero-Threshold Effective Transcendence Measure for `e`
(`PiTower.Staging.W10A1ElementaryEMeasure`)

Proves unconditionally in Lean 4 (zero `sorry`, standard axioms only) a zero-threshold
all-degree effective polynomial transcendence measure for `e = Complex.exp 1` valid for EVERY
nonzero integer polynomial `R : Polynomial ℤ` with `1 ≤ R.natDegree` (and `1 ≤ polyNorm R`):

  `-C * d ^ 5 * (Real.log (d * Real.log (H + 2) + 100)) ^ 4 * (Real.log (H + 2) + d) ≤ Real.log ‖Polynomial.aeval (Complex.exp 1) R‖`

(as well as the sharper `(5, 3)` bound with exponent `3` on the outer `log` factor).

## Architecture
1. **Pure `ℤ[X]` Pseudodivision Table & Auxiliary Derivative Polynomials (`Section 1`):**
   - `divQuot`, `divRem`: recursive pseudodivision of `X ^ m` modulo `Q : ℤ[X]`, clearing
     powers of `Q.leadingCoeff` purely in `ℤ[X]`.
   - `derivCoeffInt` and `derivEvalPoly`: exact integer Taylor-derivative representation
     `iteratedDeriv t F s = Polynomial.aeval (Complex.exp 1) (derivEvalPoly c t s)`, plus
     `fullQuot` / `fullRem` splitting `a_d ^ (L * s) * U_{t, s} = fullQuot * Q + fullRem`.
2. **Polynomial Hermite Interpolation & Approximate Multiplicity Schwarz (`Section 2`):**
   - `geomInvPoly`, `truncPoly`: truncated power-series inverses mod `X ^ T` with dyadic
     coefficient bound `≤ 2 ^ (S * T)`.
   - `approx_schwarz_interpolation_bound_mult`: bounds `‖F z₀‖` on `‖z₀‖ ≤ r` when
     `‖iteratedDeriv t F s‖ ≤ ε` for all `s < S, t < T`.
3. **Closed-Form Monomial Parameter Package & Irreducible Measure (`Section 3`):**
   - Exact monomial parameters `K = 2 * T`, `L = d * S`, `S₁ = 8 * L` (`K * L = 2 * d * S * T`,
     `S₁ * T = 4 * K * L`), Siegel's lemma, differential annihilator `diffList` non-vanishing
     at `0`, and `turan_tijdeman_growth_bound` vs `norm_resultant_int_le_max_eval`.
4. **Additive Mahler-Size Reduction & O3 Controls (`Section 4`):**
   - Strong induction on `R.natDegree` splitting `R.primPart` via `polySizeInt_mul` and
     Mignotte's bound, preserving the exact `(3, 4)` and `(5, 4)` exponents.
   - O3 controls: `o3_e_measure_concrete_linear` (`7 * X - 19`) and
     `o3_e_measure_deg_zero_trivial`.
-/

namespace PiTower.Staging.W10A1ElementaryEMeasure

open scoped Polynomial BigOperators Real Nat
open Polynomial Complex Finset Metric
open PiTower.Round8BivariateGelfondResultant
open PiTower.SylvesterResultantAndGelfond
open PiTower.SiegelAndSubharmonicBounds
open PiTower.TijdemanZeroEstimate
open PiTower.BorelDworkRationality

noncomputable section

/-! ## Section 1: Pure `ℤ[X]` Pseudodivision Table & Auxiliary Derivative Polynomials -/

section PseudoDivAndDerivs

/-- Recursive pseudodivision pair `(q_m, r_m)` satisfying `a_d^m X^m = q_m Q + r_m` in `ℤ[X]`. -/
def divPair (Q : Polynomial ℤ) : ℕ → Polynomial ℤ × Polynomial ℤ
  | 0 => (0, 1)
  | m + 1 =>
    let qr := divPair Q m
    let cm : ℤ := qr.2.coeff (Q.natDegree - 1)
    (C Q.leadingCoeff * X * qr.1 + C cm, C Q.leadingCoeff * X * qr.2 - C cm * Q)

/-- Pseudodivision quotient `q_m : ℤ[X]` for `X ^ m` modulo `Q`. -/
def divQuot (Q : Polynomial ℤ) (m : ℕ) : Polynomial ℤ :=
  (divPair Q m).1

/-- Pseudodivision remainder `r_m : ℤ[X]` for `X ^ m` modulo `Q`. -/
def divRem (Q : Polynomial ℤ) (m : ℕ) : Polynomial ℤ :=
  (divPair Q m).2

theorem divQuot_mul_add_divRem (Q : Polynomial ℤ) (m : ℕ) :
    C (Q.leadingCoeff ^ m) * X ^ m = divQuot Q m * Q + divRem Q m := by
  induction m with
  | zero =>
    simp [divQuot, divRem, divPair]
  | succ m ih =>
    change C (Q.leadingCoeff ^ (m + 1)) * X ^ (m + 1) =
      (C Q.leadingCoeff * X * divQuot Q m + C ((divRem Q m).coeff (Q.natDegree - 1))) * Q +
        (C Q.leadingCoeff * X * divRem Q m - C ((divRem Q m).coeff (Q.natDegree - 1)) * Q)
    have hpow : C (Q.leadingCoeff ^ (m + 1)) * X ^ (m + 1) =
        C Q.leadingCoeff * X * (C (Q.leadingCoeff ^ m) * X ^ m) := by
      rw [pow_succ', pow_succ', map_mul]
      ring
    rw [hpow, ih]
    ring

theorem coeff_divRem_eq_zero_of_le (Q : Polynomial ℤ) (hdeg : 1 ≤ Q.natDegree) :
    ∀ m k : ℕ, Q.natDegree ≤ k → (divRem Q m).coeff k = 0 := by
  intro m
  induction m with
  | zero =>
    intro k hk
    change (1 : Polynomial ℤ).coeff k = 0
    rw [Polynomial.coeff_one]
    split_ifs with h
    · omega
    · rfl
  | succ m ih =>
    intro k hk
    change (C Q.leadingCoeff * X * divRem Q m -
      C ((divRem Q m).coeff (Q.natDegree - 1)) * Q).coeff k = 0
    have hk_pos : 0 < k := lt_of_lt_of_le hdeg hk
    obtain ⟨k', hk'_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
    subst hk'_eq
    have h1 : (C Q.leadingCoeff * X * divRem Q m).coeff (k' + 1) =
        Q.leadingCoeff * (divRem Q m).coeff k' := by
      rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
    have h2 : (C ((divRem Q m).coeff (Q.natDegree - 1)) * Q).coeff (k' + 1) =
        (divRem Q m).coeff (Q.natDegree - 1) * Q.coeff (k' + 1) := by
      rw [Polynomial.coeff_C_mul]
    rw [Polynomial.coeff_sub, h1, h2]
    rcases eq_or_lt_of_le hk with heq | hk_gt
    · have hk'_deg : k' = Q.natDegree - 1 := by omega
      have hadd : Q.natDegree - 1 + 1 = Q.natDegree := by omega
      rw [hk'_deg, hadd, Polynomial.coeff_natDegree]
      ring
    · have hkm1 : Q.natDegree ≤ k' := by omega
      have hQ0 : Q.coeff (k' + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hk_gt
      rw [ih k' hkm1, hQ0]
      ring

theorem natDegree_divRem_lt (Q : Polynomial ℤ) (hdeg : 1 ≤ Q.natDegree) (m : ℕ)
    (hne : divRem Q m ≠ 0) : (divRem Q m).natDegree < Q.natDegree := by
  rw [Polynomial.natDegree_lt_iff_degree_lt hne, Polynomial.degree_lt_iff_coeff_zero]
  exact coeff_divRem_eq_zero_of_le Q hdeg m

theorem natAbs_coeff_divRem_le (Q : Polynomial ℤ) (hQ : Q ≠ 0) :
    ∀ m k : ℕ, ((divRem Q m).coeff k).natAbs ≤ (2 * polyNorm Q) ^ m := by
  have hH1 : 1 ≤ polyNorm Q := one_le_polyNorm_of_ne_zero hQ
  intro m
  induction m with
  | zero =>
    intro k
    change ((1 : Polynomial ℤ).coeff k).natAbs ≤ 1
    rw [Polynomial.coeff_one]
    split_ifs <;> simp
  | succ m ih =>
    intro k
    change ((C Q.leadingCoeff * X * divRem Q m -
      C ((divRem Q m).coeff (Q.natDegree - 1)) * Q).coeff k).natAbs ≤ (2 * polyNorm Q) ^ (m + 1)
    have hlead : Q.leadingCoeff.natAbs ≤ polyNorm Q :=
      natAbs_coeff_le_polyNorm Q Q.natDegree
    have hcm : ((divRem Q m).coeff (Q.natDegree - 1)).natAbs ≤ (2 * polyNorm Q) ^ m :=
      ih (Q.natDegree - 1)
    have hQk : (Q.coeff k).natAbs ≤ polyNorm Q := natAbs_coeff_le_polyNorm Q k
    cases k with
    | zero =>
      have h0 : (C Q.leadingCoeff * X * divRem Q m).coeff 0 = 0 := by
        rw [mul_assoc, Polynomial.coeff_C_mul]
        simp
      rw [Polynomial.coeff_sub, h0, zero_sub, Polynomial.coeff_C_mul, Int.natAbs_neg,
        Int.natAbs_mul, pow_succ]
      calc ((divRem Q m).coeff (Q.natDegree - 1)).natAbs * (Q.coeff 0).natAbs
          ≤ (2 * polyNorm Q) ^ m * polyNorm Q := Nat.mul_le_mul hcm (natAbs_coeff_le_polyNorm Q 0)
        _ ≤ (2 * polyNorm Q) ^ m * (2 * polyNorm Q) := Nat.mul_le_mul_left _ (by omega)
    | succ j =>
      have hj : (C Q.leadingCoeff * X * divRem Q m).coeff (j + 1) =
          Q.leadingCoeff * (divRem Q m).coeff j := by
        rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
      rw [Polynomial.coeff_sub, hj, Polynomial.coeff_C_mul, pow_succ]
      calc (Q.leadingCoeff * (divRem Q m).coeff j -
            (divRem Q m).coeff (Q.natDegree - 1) * Q.coeff (j + 1)).natAbs
          ≤ (Q.leadingCoeff * (divRem Q m).coeff j).natAbs +
            ((divRem Q m).coeff (Q.natDegree - 1) * Q.coeff (j + 1)).natAbs := Int.natAbs_sub_le _ _
        _ = Q.leadingCoeff.natAbs * ((divRem Q m).coeff j).natAbs +
            ((divRem Q m).coeff (Q.natDegree - 1)).natAbs * (Q.coeff (j + 1)).natAbs := by
            rw [Int.natAbs_mul, Int.natAbs_mul]
        _ ≤ polyNorm Q * (2 * polyNorm Q) ^ m + (2 * polyNorm Q) ^ m * polyNorm Q :=
            Nat.add_le_add (Nat.mul_le_mul hlead (ih j)) (Nat.mul_le_mul hcm hQk)
        _ = (2 * polyNorm Q) ^ m * (2 * polyNorm Q) := by ring

theorem natDegree_divQuot_le (Q : Polynomial ℤ) :
    ∀ m : ℕ, (divQuot Q m).natDegree ≤ m := by
  intro m
  induction m with
  | zero => simp [divQuot, divPair]
  | succ m ih =>
    change (C Q.leadingCoeff * X * divQuot Q m + C ((divRem Q m).coeff (Q.natDegree - 1))).natDegree ≤
      m + 1
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine Polynomial.natDegree_mul_le.trans ?_
      have h1 : (C Q.leadingCoeff * X : Polynomial ℤ).natDegree ≤ 1 := by
        calc (C Q.leadingCoeff * X : Polynomial ℤ).natDegree
            ≤ (C Q.leadingCoeff : Polynomial ℤ).natDegree + (X : Polynomial ℤ).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 0 + 1 := Nat.add_le_add (Polynomial.natDegree_C _).le Polynomial.natDegree_X_le
          _ = 1 := zero_add 1
      omega
    · exact (Polynomial.natDegree_C _).le.trans (Nat.zero_le _)

theorem natAbs_coeff_divQuot_le (Q : Polynomial ℤ) (hQ : Q ≠ 0) :
    ∀ m k : ℕ, ((divQuot Q m).coeff k).natAbs ≤ m * (2 * polyNorm Q) ^ m := by
  have hH1 : 1 ≤ polyNorm Q := one_le_polyNorm_of_ne_zero hQ
  intro m
  induction m with
  | zero =>
    intro k
    simp [divQuot, divPair]
  | succ m ih =>
    intro k
    change ((C Q.leadingCoeff * X * divQuot Q m +
      C ((divRem Q m).coeff (Q.natDegree - 1))).coeff k).natAbs ≤ (m + 1) * (2 * polyNorm Q) ^ (m + 1)
    have hlead : Q.leadingCoeff.natAbs ≤ polyNorm Q :=
      natAbs_coeff_le_polyNorm Q Q.natDegree
    have hcm : ((divRem Q m).coeff (Q.natDegree - 1)).natAbs ≤ (2 * polyNorm Q) ^ m :=
      natAbs_coeff_divRem_le Q hQ m (Q.natDegree - 1)
    cases k with
    | zero =>
      have h0 : (C Q.leadingCoeff * X * divQuot Q m).coeff 0 = 0 := by
        rw [mul_assoc, Polynomial.coeff_C_mul]
        simp
      rw [Polynomial.coeff_add, h0, zero_add, Polynomial.coeff_C_zero, pow_succ]
      calc ((divRem Q m).coeff (Q.natDegree - 1)).natAbs
          ≤ (2 * polyNorm Q) ^ m := hcm
        _ ≤ (2 * polyNorm Q) ^ m * (2 * polyNorm Q) :=
            Nat.le_mul_of_pos_right _ (by omega)
        _ ≤ (m + 1) * ((2 * polyNorm Q) ^ m * (2 * polyNorm Q)) :=
            Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
        _ = (m + 1) * ((2 * polyNorm Q) ^ m * (2 * polyNorm Q)) := rfl
    | succ j =>
      have hj : (C Q.leadingCoeff * X * divQuot Q m).coeff (j + 1) =
          Q.leadingCoeff * (divQuot Q m).coeff j := by
        rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
      have hC0 : (C ((divRem Q m).coeff (Q.natDegree - 1))).coeff (j + 1) = 0 := by
        rw [Polynomial.coeff_C_succ]
      rw [Polynomial.coeff_add, hj, hC0, add_zero, Int.natAbs_mul, pow_succ]
      calc Q.leadingCoeff.natAbs * ((divQuot Q m).coeff j).natAbs
          ≤ polyNorm Q * (m * (2 * polyNorm Q) ^ m) := Nat.mul_le_mul hlead (ih j)
        _ ≤ (2 * polyNorm Q) * ((m + 1) * (2 * polyNorm Q) ^ m) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (Nat.le_succ m))
        _ = (m + 1) * ((2 * polyNorm Q) ^ m * (2 * polyNorm Q)) := by ring

/-- Exact integer derivative coefficient for `(d/dz)^t (z^k * exp(l * z))` at `z = s`:
`derivCoeffInt t k s l = ∑ r ≤ t, (t choose r) * k^{\underline{r}} * s^{k - r} * l^{t - r}`. -/
def derivCoeffInt (t k s l : ℕ) : ℤ :=
  ∑ r ∈ Finset.range (t + 1),
    (t.choose r : ℤ) * (k.descFactorial r : ℤ) * (s : ℤ) ^ (k - r) * (l : ℤ) ^ (t - r)

theorem iteratedDeriv_monomExp_nat (t k s l : ℕ) :
    iteratedDeriv t (fun z : ℂ => z ^ k * Complex.exp ((l : ℂ) * z)) (s : ℂ) =
      (derivCoeffInt t k s l : ℂ) * (Complex.exp 1) ^ (l * s) := by
  have hf : ContDiffAt ℂ t (fun z : ℂ => z ^ k) (s : ℂ) :=
    ((analyticAt_id (𝕜 := ℂ)).pow k).contDiffAt.of_le le_top
  have hg : ContDiffAt ℂ t (fun z : ℂ => Complex.exp ((l : ℂ) * z)) (s : ℂ) :=
    (((analyticAt_const (v := (l : ℂ))).mul analyticAt_id).cexp).contDiffAt.of_le le_top
  change iteratedDeriv t ((fun z : ℂ => z ^ k) * fun z : ℂ => Complex.exp ((l : ℂ) * z)) (s : ℂ) = _
  rw [iteratedDeriv_mul (n := t) (x := (s : ℂ)) hf hg]
  have hpoly_eq : (fun z : ℂ => z ^ k) = fun z : ℂ => (Polynomial.X ^ k : ℂ[X]).eval z := by
    funext z; simp
  have hderiv_pow : ∀ r : ℕ,
      iteratedDeriv r (fun z : ℂ => z ^ k) (s : ℂ) =
        (k.descFactorial r : ℂ) * (s : ℂ) ^ (k - r) := by
    intro r
    rw [hpoly_eq, PiTower.BorelDworkRationality.iteratedDeriv_polynomial_eval,
      Polynomial.iterate_derivative_X_pow_eq_C_mul]
    simp
  have hexp_mul : Complex.exp ((l : ℂ) * (s : ℂ)) = (Complex.exp 1) ^ (l * s) := by
    have h1 : (l : ℂ) * (s : ℂ) = ((l * s : ℕ) : ℂ) * 1 := by push_cast; ring
    rw [h1, Complex.exp_nat_mul]
  have hderiv_exp : ∀ m : ℕ,
      iteratedDeriv m (fun z : ℂ => Complex.exp ((l : ℂ) * z)) (s : ℂ) =
        (l : ℂ) ^ m * (Complex.exp 1) ^ (l * s) := by
    intro m
    rw [iteratedDeriv_cexp_const_mul]
    dsimp only
    rw [hexp_mul]
  simp_rw [hderiv_pow, hderiv_exp, derivCoeffInt, Int.cast_sum, Int.cast_mul, Int.cast_pow,
    Int.cast_natCast, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

theorem iteratedDeriv_monomExp_zero (t k l : ℕ) :
    iteratedDeriv t (fun z : ℂ => z ^ k * Complex.exp ((l : ℂ) * z)) 0 =
      (derivCoeffInt t k 0 l : ℂ) := by
  have h := iteratedDeriv_monomExp_nat t k 0 l
  simpa using h

theorem natAbs_derivCoeffInt_le {t k s l T K S L : ℕ}
    (ht : t < T) (hk : k < K) (hs : s ≤ S) (hS : 1 ≤ S) (hl : l < L)
    (hK : 1 ≤ K) (hL : 1 ≤ L) (_hT : 1 ≤ T) :
    (derivCoeffInt t k s l).natAbs ≤ (4 * K * L) ^ T * S ^ K := by
  unfold derivCoeffInt
  have hcast : ∀ r : ℕ,
      ((t.choose r : ℤ) * (k.descFactorial r : ℤ) * (s : ℤ) ^ (k - r) * (l : ℤ) ^ (t - r)).natAbs =
        t.choose r * k.descFactorial r * s ^ (k - r) * l ^ (t - r) := by
    intro r
    have hnn : (0 : ℤ) ≤
        (t.choose r : ℤ) * (k.descFactorial r : ℤ) * (s : ℤ) ^ (k - r) * (l : ℤ) ^ (t - r) := by
      positivity
    have := Int.ofNat_natAbs_of_nonneg hnn
    exact_mod_cast this
  have hterm : ∀ r ∈ Finset.range (t + 1),
      ((t.choose r : ℤ) * (k.descFactorial r : ℤ) * (s : ℤ) ^ (k - r) * (l : ℤ) ^ (t - r)).natAbs ≤
        2 ^ T * K ^ T * S ^ K * L ^ T := by
    intro r hr
    have hr_le : r ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [hcast r]
    have h1 : t.choose r ≤ 2 ^ T := by
      calc t.choose r ≤ ∑ j ∈ Finset.range (t + 1), t.choose j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr_le))
        _ = 2 ^ t := Nat.sum_range_choose t
        _ ≤ 2 ^ T := Nat.pow_le_pow_right (by omega) ht.le
    have h2 : k.descFactorial r ≤ K ^ T := by
      calc k.descFactorial r ≤ k ^ r := Nat.descFactorial_le_pow k r
        _ ≤ K ^ r := Nat.pow_le_pow_left hk.le r
        _ ≤ K ^ T := Nat.pow_le_pow_right hK (hr_le.trans ht.le)
    have h3 : s ^ (k - r) ≤ S ^ K := by
      calc s ^ (k - r) ≤ S ^ (k - r) := Nat.pow_le_pow_left hs _
        _ ≤ S ^ K := Nat.pow_le_pow_right hS ((Nat.sub_le k r).trans hk.le)
    have h4 : l ^ (t - r) ≤ L ^ T := by
      calc l ^ (t - r) ≤ L ^ (t - r) := Nat.pow_le_pow_left hl.le _
        _ ≤ L ^ T := Nat.pow_le_pow_right hL ((Nat.sub_le t r).trans ht.le)
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
  have hT_le_pow : t + 1 ≤ 2 ^ T := by
    calc t + 1 ≤ T := ht
      _ ≤ 2 ^ T := (Nat.lt_pow_self (by norm_num : 1 < 2)).le
  calc (∑ r ∈ Finset.range (t + 1),
          (t.choose r : ℤ) * (k.descFactorial r : ℤ) * (s : ℤ) ^ (k - r) * (l : ℤ) ^ (t - r)).natAbs
      ≤ ∑ r ∈ Finset.range (t + 1),
          ((t.choose r : ℤ) * (k.descFactorial r : ℤ) * (s : ℤ) ^ (k - r) * (l : ℤ) ^ (t - r)).natAbs :=
        Int.natAbs_sum_le _ _
    _ ≤ ∑ _r ∈ Finset.range (t + 1), (2 ^ T * K ^ T * S ^ K * L ^ T) :=
        Finset.sum_le_sum hterm
    _ = (t + 1) * (2 ^ T * K ^ T * S ^ K * L ^ T) := by simp
    _ ≤ 2 ^ T * (2 ^ T * K ^ T * S ^ K * L ^ T) := Nat.mul_le_mul_right _ hT_le_pow
    _ = (4 * K * L) ^ T * S ^ K := by
        rw [mul_pow, mul_pow, show (4 : ℕ) ^ T = (2 * 2) ^ T from rfl, mul_pow]
        ring

/-- Coefficient polynomial `P_l(z) = ∑ k, c_{k, l} z^k` in `ℂ[X]` for the auxiliary function. -/
noncomputable def auxCoeffPoly {K L : ℕ} (c : Fin K × Fin L → ℤ) (l : Fin L) : Polynomial ℂ :=
  ∑ k : Fin K, C ((c (k, l) : ℤ) : ℂ) * X ^ k.1

theorem natDegree_auxCoeffPoly_le {K L : ℕ} (hK : 1 ≤ K) (c : Fin K × Fin L → ℤ) (l : Fin L) :
    (auxCoeffPoly c l).natDegree ≤ K - 1 := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem coeff_auxCoeffPoly {K L : ℕ} (c : Fin K × Fin L → ℤ) (k : Fin K) (l : Fin L) :
    (auxCoeffPoly c l).coeff k.1 = ((c (k, l) : ℤ) : ℂ) := by
  simp only [auxCoeffPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro k' _ hk'
    have hne : k.1 ≠ k'.1 := fun h => hk' (Fin.ext h.symm)
    simp [hne]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Auxiliary exponential polynomial `F(z) = ∑ l, (P_l z) * exp (l * z)`. -/
noncomputable def auxExpFun {K L : ℕ} (c : Fin K × Fin L → ℤ) : ℂ → ℂ :=
  expPoly (auxCoeffPoly c) (fun l : Fin L => (l.1 : ℂ))

theorem differentiable_auxExpFun {K L : ℕ} (c : Fin K × Fin L → ℤ) :
    Differentiable ℂ (auxExpFun c) :=
  differentiable_expPoly _ _

theorem auxExpFun_eq_double_sum {K L : ℕ} (c : Fin K × Fin L → ℤ) (z : ℂ) :
    auxExpFun c z = ∑ l : Fin L, ∑ k : Fin K, (c (k, l) : ℂ) * (z ^ k.1 * Complex.exp ((l.1 : ℂ) * z)) := by
  unfold auxExpFun expPoly auxCoeffPoly
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Polynomial.eval_finsetSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

/-- Unreduced integer polynomial `U_{t, s}(X) ∈ ℤ[X]` satisfying `U_{t, s}(e) = F^{(t)}(s)`. -/
def derivEvalPoly {K L : ℕ} (c : Fin K × Fin L → ℤ) (t s : ℕ) : Polynomial ℤ :=
  ∑ l : Fin L, C (∑ k : Fin K, c (k, l) * derivCoeffInt t k.1 s l.1) * X ^ (l.1 * s)

theorem natDegree_derivEvalPoly_le {K L : ℕ} (c : Fin K × Fin L → ℤ) (t s : ℕ) :
    (derivEvalPoly c t s).natDegree ≤ L * s := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  exact Nat.mul_le_mul_right s l.2.le

theorem polyNorm_derivEvalPoly_le {K L T S₁ : ℕ} (c : Fin K × Fin L → ℤ)
    {Hc : ℕ} (hc : ∀ p, (c p).natAbs ≤ Hc)
    {t s : ℕ} (ht : t < T) (hs : s ≤ S₁) (hS₁ : 1 ≤ S₁)
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T) :
    polyNorm (derivEvalPoly c t s) ≤ K * L * Hc * (4 * K * L) ^ T * S₁ ^ K := by
  refine (polyNorm_sum_le _ _).trans ?_
  have hterm : ∀ l : Fin L,
      polyNorm (C (∑ k : Fin K, c (k, l) * derivCoeffInt t k.1 s l.1) * X ^ (l.1 * s)) ≤
        K * Hc * (4 * K * L) ^ T * S₁ ^ K := by
    intro l
    have hnorm_C : polyNorm (C (∑ k : Fin K, c (k, l) * derivCoeffInt t k.1 s l.1) * X ^ (l.1 * s)) =
        (∑ k : Fin K, c (k, l) * derivCoeffInt t k.1 s l.1).natAbs := by
      rw [Polynomial.C_mul_X_pow_eq_monomial]
      apply le_antisymm
      · refine polyNorm_le_iff.mpr fun i => ?_
        rw [Polynomial.coeff_monomial]
        by_cases hi : l.1 * s = i <;> simp [hi]
      · have := natAbs_coeff_le_polyNorm
          (Polynomial.monomial (l.1 * s) (∑ k : Fin K, c (k, l) * derivCoeffInt t k.1 s l.1)) (l.1 * s)
        simpa [Polynomial.coeff_monomial] using this
    rw [hnorm_C]
    calc (∑ k : Fin K, c (k, l) * derivCoeffInt t k.1 s l.1).natAbs
        ≤ ∑ k : Fin K, (c (k, l) * derivCoeffInt t k.1 s l.1).natAbs := Int.natAbs_sum_le _ _
      _ ≤ ∑ _k : Fin K, Hc * ((4 * K * L) ^ T * S₁ ^ K) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [Int.natAbs_mul]
          exact Nat.mul_le_mul (hc (k, l))
            (natAbs_derivCoeffInt_le ht k.2 hs hS₁ l.2 hK hL hT)
      _ = K * (Hc * ((4 * K * L) ^ T * S₁ ^ K)) := by simp
      _ = K * Hc * (4 * K * L) ^ T * S₁ ^ K := by ring
  calc ∑ l : Fin L,
        polyNorm (C (∑ k : Fin K, c (k, l) * derivCoeffInt t k.1 s l.1) * X ^ (l.1 * s))
      ≤ ∑ _l : Fin L, K * Hc * (4 * K * L) ^ T * S₁ ^ K := Finset.sum_le_sum fun l _ => hterm l
    _ = L * (K * Hc * (4 * K * L) ^ T * S₁ ^ K) := by simp
    _ = K * L * Hc * (4 * K * L) ^ T * S₁ ^ K := by ring

theorem iteratedDeriv_auxExpFun_nat {K L : ℕ} (c : Fin K × Fin L → ℤ) (t s : ℕ) :
    iteratedDeriv t (auxExpFun c) (s : ℂ) = Polynomial.aeval (Complex.exp 1) (derivEvalPoly c t s) := by
  have hfun : auxExpFun c = fun z : ℂ =>
      ∑ l : Fin L, ∑ k : Fin K, (c (k, l) : ℂ) * (z ^ k.1 * Complex.exp ((l.1 : ℂ) * z)) :=
    funext (auxExpFun_eq_double_sum c)
  have hsmooth_inner : ∀ (l : Fin L) (k : Fin K),
      ContDiffAt ℂ t (fun z : ℂ => (c (k, l) : ℂ) * (z ^ k.1 * Complex.exp ((l.1 : ℂ) * z))) (s : ℂ) := by
    intro l k
    have h1 : ContDiffAt ℂ t (fun z : ℂ => z ^ k.1 * Complex.exp ((l.1 : ℂ) * z)) (s : ℂ) :=
      (((analyticAt_id.pow k.1).mul ((analyticAt_const.mul analyticAt_id).cexp)).contDiffAt).of_le le_top
    exact h1.const_smul (c (k, l) : ℂ)
  have hsmooth_outer : ∀ l : Fin L,
      ContDiffAt ℂ t (fun z : ℂ => ∑ k : Fin K, (c (k, l) : ℂ) * (z ^ k.1 * Complex.exp ((l.1 : ℂ) * z))) (s : ℂ) := by
    intro l
    exact ContDiffAt.sum fun k _ => hsmooth_inner l k
  rw [hfun, iteratedDeriv_fun_sum (fun l _ => hsmooth_outer l)]
  unfold derivEvalPoly
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [iteratedDeriv_fun_sum (fun k _ => hsmooth_inner l k)]
  have hinner : ∑ k : Fin K,
      iteratedDeriv t (fun z : ℂ => (c (k, l) : ℂ) * (z ^ k.1 * Complex.exp ((l.1 : ℂ) * z))) (s : ℂ) =
      (∑ k : Fin K, (c (k, l) : ℂ) * (derivCoeffInt t k.1 s l.1 : ℂ)) * (Complex.exp 1) ^ (l.1 * s) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsm : ContDiffAt ℂ t (fun z : ℂ => z ^ k.1 * Complex.exp ((l.1 : ℂ) * z)) (s : ℂ) :=
      (((analyticAt_id.pow k.1).mul ((analyticAt_const.mul analyticAt_id).cexp)).contDiffAt).of_le le_top
    rw [iteratedDeriv_const_mul _ hsm, iteratedDeriv_monomExp_nat]
    ring
  rw [hinner]
  simp [map_sum, map_mul, map_pow, Polynomial.aeval_X]

theorem iteratedDeriv_auxExpFun_zero_int {K L : ℕ} (c : Fin K × Fin L → ℤ) (m : ℕ) :
    iteratedDeriv m (auxExpFun c) 0 =
      ((∑ l : Fin L, ∑ k : Fin K, c (k, l) * derivCoeffInt m k.1 0 l.1 : ℤ) : ℂ) := by
  have h := iteratedDeriv_auxExpFun_nat c m 0
  simp only [Nat.cast_zero] at h
  rw [h]
  simp [derivEvalPoly, map_sum]

/-- Integer remainder linear form `(fullRem Q L c t s).coeff j` for `j < Q.natDegree`. -/
def fullRemCoeff (Q : Polynomial ℤ) {K L : ℕ} (c : Fin K × Fin L → ℤ) (t s j : ℕ) : ℤ :=
  ∑ l : Fin L, ∑ k : Fin K,
    c (k, l) * (derivCoeffInt t k.1 s l.1 * Q.leadingCoeff ^ (L * s - l.1 * s) * (divRem Q (l.1 * s)).coeff j)

/-- Full quotient polynomial `fullQuot` in `a_d^(L*s) * derivEvalPoly = fullQuot * Q + fullRem`. -/
def fullQuot (Q : Polynomial ℤ) {K L : ℕ} (c : Fin K × Fin L → ℤ) (t s : ℕ) : Polynomial ℤ :=
  ∑ l : Fin L,
    C (∑ k : Fin K, c (k, l) * derivCoeffInt t k.1 s l.1) *
      C (Q.leadingCoeff ^ (L * s - l.1 * s)) * divQuot Q (l.1 * s)

/-- Full remainder polynomial `fullRem` in `a_d^(L*s) * derivEvalPoly = fullQuot * Q + fullRem`. -/
def fullRem (Q : Polynomial ℤ) {K L : ℕ} (c : Fin K × Fin L → ℤ) (t s : ℕ) : Polynomial ℤ :=
  ∑ l : Fin L,
    C (∑ k : Fin K, c (k, l) * derivCoeffInt t k.1 s l.1) *
      C (Q.leadingCoeff ^ (L * s - l.1 * s)) * divRem Q (l.1 * s)

theorem C_pow_mul_derivEvalPoly_eq (Q : Polynomial ℤ) {K L : ℕ} (c : Fin K × Fin L → ℤ)
    (t s : ℕ) :
    C (Q.leadingCoeff ^ (L * s)) * derivEvalPoly c t s =
      fullQuot Q c t s * Q + fullRem Q c t s := by
  unfold derivEvalPoly fullQuot fullRem
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hle : l.1 * s ≤ L * s := Nat.mul_le_mul_right s l.2.le
  have hexp : (L * s - l.1 * s) + l.1 * s = L * s := Nat.sub_add_cancel hle
  have hmul_pow : Q.leadingCoeff ^ (L * s) =
      Q.leadingCoeff ^ (L * s - l.1 * s) * Q.leadingCoeff ^ (l.1 * s) := by
    rw [← pow_add, hexp]
  calc C (Q.leadingCoeff ^ (L * s)) *
        (C (∑ k : Fin K, c (k, l) * derivCoeffInt t k.1 s l.1) * X ^ (l.1 * s))
      = C (∑ k : Fin K, c (k, l) * derivCoeffInt t k.1 s l.1) *
          C (Q.leadingCoeff ^ (L * s - l.1 * s)) * (C (Q.leadingCoeff ^ (l.1 * s)) * X ^ (l.1 * s)) := by
        rw [hmul_pow, map_mul]; ring
    _ = C (∑ k : Fin K, c (k, l) * derivCoeffInt t k.1 s l.1) *
          C (Q.leadingCoeff ^ (L * s - l.1 * s)) * (divQuot Q (l.1 * s) * Q + divRem Q (l.1 * s)) := by
        rw [divQuot_mul_add_divRem]
    _ = C (∑ k : Fin K, c (k, l) * derivCoeffInt t k.1 s l.1) *
          C (Q.leadingCoeff ^ (L * s - l.1 * s)) * divQuot Q (l.1 * s) * Q +
        C (∑ k : Fin K, c (k, l) * derivCoeffInt t k.1 s l.1) *
          C (Q.leadingCoeff ^ (L * s - l.1 * s)) * divRem Q (l.1 * s) := by ring

theorem coeff_fullRem_eq_fullRemCoeff (Q : Polynomial ℤ) {K L : ℕ} (c : Fin K × Fin L → ℤ)
    (t s j : ℕ) :
    (fullRem Q c t s).coeff j = fullRemCoeff Q c t s j := by
  unfold fullRem fullRemCoeff
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem coeff_fullRem_eq_zero_of_le (Q : Polynomial ℤ) (hdeg : 1 ≤ Q.natDegree)
    {K L : ℕ} (c : Fin K × Fin L → ℤ) (t s j : ℕ) (hj : Q.natDegree ≤ j) :
    (fullRem Q c t s).coeff j = 0 := by
  unfold fullRem
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    coeff_divRem_eq_zero_of_le Q hdeg (l.1 * s) j hj, mul_zero, mul_zero]

theorem fullRem_eq_zero_of_forall_fullRemCoeff_zero (Q : Polynomial ℤ) (hdeg : 1 ≤ Q.natDegree)
    {K L : ℕ} (c : Fin K × Fin L → ℤ) (t s : ℕ)
    (hvan : ∀ j : Fin Q.natDegree, fullRemCoeff Q c t s j.1 = 0) :
    fullRem Q c t s = 0 := by
  ext j
  rw [Polynomial.coeff_zero]
  by_cases hj : j < Q.natDegree
  · rw [coeff_fullRem_eq_fullRemCoeff]
    exact hvan ⟨j, hj⟩
  · exact coeff_fullRem_eq_zero_of_le Q hdeg c t s j (not_lt.mp hj)

theorem isCoprime_of_fullRem_ne_zero {Q : Polynomial ℤ} (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ)))
    (hdeg : 1 ≤ Q.natDegree) {K L : ℕ} (c : Fin K × Fin L → ℤ) {t s : ℕ}
    (hne : fullRem Q c t s ≠ 0) :
    IsCoprime (Q.map (Int.castRingHom ℚ)) ((derivEvalPoly c t s).map (Int.castRingHom ℚ)) := by
  by_contra hnc
  have hdvd_u : Q.map (Int.castRingHom ℚ) ∣ (derivEvalPoly c t s).map (Int.castRingHom ℚ) :=
    hQ_irr.coprime_iff_not_dvd.not_left.mp hnc
  have heq_Q := congrArg (Polynomial.map (Int.castRingHom ℚ)) (C_pow_mul_derivEvalPoly_eq Q c t s)
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_C] at heq_Q
  have hdvd_rem : Q.map (Int.castRingHom ℚ) ∣ (fullRem Q c t s).map (Int.castRingHom ℚ) := by
    have hdvd_lhs : Q.map (Int.castRingHom ℚ) ∣
        C ((Int.castRingHom ℚ) (Q.leadingCoeff ^ (L * s))) * (derivEvalPoly c t s).map (Int.castRingHom ℚ) :=
      dvd_mul_of_dvd_right hdvd_u _
    rw [heq_Q] at hdvd_lhs
    exact (dvd_add_right (dvd_mul_left _ _)).mp hdvd_lhs
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have hr_ne : (fullRem Q c t s).map (Int.castRingHom ℚ) ≠ 0 :=
    (Polynomial.map_eq_zero_iff hinj).not.mpr hne
  have hdeg_le : (Q.map (Int.castRingHom ℚ)).natDegree ≤
      ((fullRem Q c t s).map (Int.castRingHom ℚ)).natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd_rem hr_ne
  rw [Polynomial.natDegree_map_eq_of_injective hinj, Polynomial.natDegree_map_eq_of_injective hinj] at hdeg_le
  have hr_lt : (fullRem Q c t s).natDegree < Q.natDegree := by
    rw [Polynomial.natDegree_lt_iff_degree_lt hne, Polynomial.degree_lt_iff_coeff_zero]
    exact coeff_fullRem_eq_zero_of_le Q hdeg c t s
  omega

theorem norm_iteratedDeriv_auxExpFun_le_of_fullRem_zero {Q : Polynomial ℤ} (hQ : Q ≠ 0)
    {K L : ℕ} (c : Fin K × Fin L → ℤ) {t s : ℕ}
    (hrem0 : fullRem Q c t s = 0) :
    ‖iteratedDeriv t (auxExpFun c) (s : ℂ)‖ ≤
      ‖Polynomial.aeval (Complex.exp 1) (fullQuot Q c t s)‖ * ‖Polynomial.aeval (Complex.exp 1) Q‖ := by
  have heq := congrArg (Polynomial.aeval (Complex.exp 1)) (C_pow_mul_derivEvalPoly_eq Q c t s)
  rw [hrem0, add_zero] at heq
  simp only [map_mul, Polynomial.aeval_C] at heq
  have hnorm_eq : ‖((Q.leadingCoeff ^ (L * s) : ℤ) : ℂ)‖ * ‖Polynomial.aeval (Complex.exp 1) (derivEvalPoly c t s)‖ =
      ‖Polynomial.aeval (Complex.exp 1) (fullQuot Q c t s)‖ * ‖Polynomial.aeval (Complex.exp 1) Q‖ := by
    rw [← norm_mul, ← norm_mul]
    exact congrArg norm heq
  have ha_ne : Q.leadingCoeff ^ (L * s) ≠ 0 :=
    pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hQ)
  have ha_ge1 : (1 : ℝ) ≤ ‖((Q.leadingCoeff ^ (L * s) : ℤ) : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs ha_ne
  rw [iteratedDeriv_auxExpFun_nat]
  calc ‖Polynomial.aeval (Complex.exp 1) (derivEvalPoly c t s)‖
      ≤ ‖((Q.leadingCoeff ^ (L * s) : ℤ) : ℂ)‖ * ‖Polynomial.aeval (Complex.exp 1) (derivEvalPoly c t s)‖ :=
        le_mul_of_one_le_left (norm_nonneg _) ha_ge1
    _ = ‖Polynomial.aeval (Complex.exp 1) (fullQuot Q c t s)‖ * ‖Polynomial.aeval (Complex.exp 1) Q‖ := hnorm_eq

theorem norm_aeval_exp1_fullQuot_le {Q : Polynomial ℤ} (hQ : Q ≠ 0)
    {K L T S₁ : ℕ} (c : Fin K × Fin L → ℤ) {Hc : ℕ} (hc : ∀ p, (c p).natAbs ≤ Hc)
    {t s : ℕ} (ht : t < T) (hs : s ≤ S₁) (hS₁ : 1 ≤ S₁)
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T) :
    ‖Polynomial.aeval (Complex.exp 1) (fullQuot Q c t s)‖ ≤
      ((K * L * Hc : ℕ) : ℝ) * ((4 * K * L : ℕ) : ℝ) ^ T * (S₁ : ℝ) ^ K *
        (((L * S₁ + 1) ^ 2 : ℕ) : ℝ) * (6 * (polyNorm Q : ℝ)) ^ (L * S₁) := by
  have he_le3 : ‖Complex.exp 1‖ ≤ (3 : ℝ) := by
    have h1 : Complex.exp 1 = ((Real.exp 1 : ℝ) : ℂ) := by simp
    rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos 1)]
    linarith [Real.exp_one_lt_d9]
  have hH1 : 1 ≤ polyNorm Q := one_le_polyNorm_of_ne_zero hQ
  have hlead : Q.leadingCoeff.natAbs ≤ polyNorm Q := natAbs_coeff_le_polyNorm Q Q.natDegree
  unfold fullQuot
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ l : Fin L,
      ‖Polynomial.aeval (Complex.exp 1)
          (C (∑ k : Fin K, c (k, l) * derivCoeffInt t k.1 s l.1) *
            C (Q.leadingCoeff ^ (L * s - l.1 * s)) * divQuot Q (l.1 * s))‖ ≤
        ((K * Hc : ℕ) : ℝ) * ((4 * K * L : ℕ) : ℝ) ^ T * (S₁ : ℝ) ^ K *
          (((L * S₁ + 1) ^ 2 : ℕ) : ℝ) * (6 * (polyNorm Q : ℝ)) ^ (L * S₁) := by
    intro l
    rw [map_mul, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, norm_mul, norm_mul]
    have h1 : ‖((∑ k : Fin K, c (k, l) * derivCoeffInt t k.1 s l.1 : ℤ) : ℂ)‖ ≤
        ((K * Hc : ℕ) : ℝ) * ((4 * K * L : ℕ) : ℝ) ^ T * (S₁ : ℝ) ^ K := by
      rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have hnat : (∑ k : Fin K, c (k, l) * derivCoeffInt t k.1 s l.1).natAbs ≤
          K * Hc * (4 * K * L) ^ T * S₁ ^ K := by
        calc (∑ k : Fin K, c (k, l) * derivCoeffInt t k.1 s l.1).natAbs
            ≤ ∑ k : Fin K, (c (k, l) * derivCoeffInt t k.1 s l.1).natAbs := Int.natAbs_sum_le _ _
          _ ≤ ∑ _k : Fin K, Hc * ((4 * K * L) ^ T * S₁ ^ K) := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [Int.natAbs_mul]
              exact Nat.mul_le_mul (hc (k, l))
                (natAbs_derivCoeffInt_le ht k.2 hs hS₁ l.2 hK hL hT)
          _ = K * Hc * (4 * K * L) ^ T * S₁ ^ K := by simp; ring
      exact_mod_cast hnat
    have h2 : ‖((Q.leadingCoeff ^ (L * s - l.1 * s) : ℤ) : ℂ)‖ ≤
        (polyNorm Q : ℝ) ^ (L * s - l.1 * s) := by
      rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, Int.natAbs_pow]
      exact_mod_cast Nat.pow_le_pow_left hlead (L * s - l.1 * s)
    have h3 : ‖Polynomial.aeval (Complex.exp 1) (divQuot Q (l.1 * s))‖ ≤
        (((l.1 * s + 1) ^ 2 : ℕ) : ℝ) * (6 * (polyNorm Q : ℝ)) ^ (l.1 * s) := by
      let q := divQuot Q (l.1 * s)
      have hdeg : q.natDegree ≤ l.1 * s := natDegree_divQuot_le Q (l.1 * s)
      have hsum_q : Polynomial.aeval (Complex.exp 1) q =
          ∑ j ∈ Finset.range (l.1 * s + 1), ((q.coeff j : ℤ) : ℂ) * (Complex.exp 1) ^ j := by
        rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
        simp
      rw [hsum_q]
      refine (norm_sum_le _ _).trans ?_
      have hj_bd : ∀ j ∈ Finset.range (l.1 * s + 1),
          ‖((q.coeff j : ℤ) : ℂ) * (Complex.exp 1) ^ j‖ ≤
            ((l.1 * s : ℕ) : ℝ) * (2 * (polyNorm Q : ℝ)) ^ (l.1 * s) * (3 : ℝ) ^ (l.1 * s) := by
        intro j hj
        have hj_le : j ≤ l.1 * s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [norm_mul, norm_pow, Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        have hc_q : ((q.coeff j).natAbs : ℝ) ≤ ((l.1 * s : ℕ) : ℝ) * (2 * (polyNorm Q : ℝ)) ^ (l.1 * s) := by
          exact_mod_cast natAbs_coeff_divQuot_le Q hQ (l.1 * s) j
        have he_pow : ‖Complex.exp 1‖ ^ j ≤ (3 : ℝ) ^ (l.1 * s) :=
          (pow_le_pow_left₀ (norm_nonneg _) he_le3 j).trans
            (pow_le_pow_right₀ (by norm_num) hj_le)
        exact mul_le_mul hc_q he_pow (by positivity) (by positivity)
      calc ∑ j ∈ Finset.range (l.1 * s + 1), ‖((q.coeff j : ℤ) : ℂ) * (Complex.exp 1) ^ j‖
          ≤ ∑ _j ∈ Finset.range (l.1 * s + 1),
              ((l.1 * s : ℕ) : ℝ) * (2 * (polyNorm Q : ℝ)) ^ (l.1 * s) * (3 : ℝ) ^ (l.1 * s) :=
            Finset.sum_le_sum hj_bd
        _ = ((l.1 * s + 1 : ℕ) : ℝ) *
              (((l.1 * s : ℕ) : ℝ) * (2 * (polyNorm Q : ℝ)) ^ (l.1 * s) * (3 : ℝ) ^ (l.1 * s)) := by
            simp [Finset.sum_const]
        _ ≤ (((l.1 * s + 1) ^ 2 : ℕ) : ℝ) * (6 * (polyNorm Q : ℝ)) ^ (l.1 * s) := by
            have hsq : ((l.1 * s + 1 : ℕ) : ℝ) * ((l.1 * s : ℕ) : ℝ) ≤ (((l.1 * s + 1) ^ 2 : ℕ) : ℝ) := by
              push_cast; nlinarith
            have h6 : (2 * (polyNorm Q : ℝ)) ^ (l.1 * s) * (3 : ℝ) ^ (l.1 * s) =
                (6 * (polyNorm Q : ℝ)) ^ (l.1 * s) := by
              rw [← mul_pow]; ring_nf
            calc ((l.1 * s + 1 : ℕ) : ℝ) * (((l.1 * s : ℕ) : ℝ) *
                  (2 * (polyNorm Q : ℝ)) ^ (l.1 * s) * (3 : ℝ) ^ (l.1 * s))
                = ((l.1 * s + 1 : ℕ) : ℝ) * ((l.1 * s : ℕ) : ℝ) *
                    ((2 * (polyNorm Q : ℝ)) ^ (l.1 * s) * (3 : ℝ) ^ (l.1 * s)) := by ring
              _ = ((l.1 * s + 1 : ℕ) : ℝ) * ((l.1 * s : ℕ) : ℝ) *
                    (6 * (polyNorm Q : ℝ)) ^ (l.1 * s) := by rw [h6]
              _ ≤ (((l.1 * s + 1) ^ 2 : ℕ) : ℝ) * (6 * (polyNorm Q : ℝ)) ^ (l.1 * s) :=
                  mul_le_mul_of_nonneg_right hsq (by positivity)
    have hls_le : l.1 * s ≤ L * s := Nat.mul_le_mul_right s l.2.le
    have hexp_s : (L * s - l.1 * s) + l.1 * s = L * s := Nat.sub_add_cancel hls_le
    have hLs_le : L * s ≤ L * S₁ := Nat.mul_le_mul_left L hs
    have h6_ge1 : (1 : ℝ) ≤ 6 * (polyNorm Q : ℝ) := by
      have : (1 : ℝ) ≤ (polyNorm Q : ℝ) := by exact_mod_cast hH1
      linarith
    have h23_le : (polyNorm Q : ℝ) ^ (L * s - l.1 * s) *
        ((((l.1 * s + 1) ^ 2 : ℕ) : ℝ) * (6 * (polyNorm Q : ℝ)) ^ (l.1 * s)) ≤
        (((L * S₁ + 1) ^ 2 : ℕ) : ℝ) * (6 * (polyNorm Q : ℝ)) ^ (L * S₁) := by
      have hsq_le : (((l.1 * s + 1) ^ 2 : ℕ) : ℝ) ≤ (((L * S₁ + 1) ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_left (Nat.succ_le_succ (hls_le.trans hLs_le)) 2
      have hpow1 : (polyNorm Q : ℝ) ^ (L * s - l.1 * s) ≤ (6 * (polyNorm Q : ℝ)) ^ (L * s - l.1 * s) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [show (0 : ℝ) ≤ polyNorm Q from Nat.cast_nonneg _]) _
      have hpow2 : (6 * (polyNorm Q : ℝ)) ^ (L * s) ≤ (6 * (polyNorm Q : ℝ)) ^ (L * S₁) :=
        pow_le_pow_right₀ h6_ge1 hLs_le
      calc (polyNorm Q : ℝ) ^ (L * s - l.1 * s) *
            ((((l.1 * s + 1) ^ 2 : ℕ) : ℝ) * (6 * (polyNorm Q : ℝ)) ^ (l.1 * s))
          ≤ (6 * (polyNorm Q : ℝ)) ^ (L * s - l.1 * s) *
              ((((L * S₁ + 1) ^ 2 : ℕ) : ℝ) * (6 * (polyNorm Q : ℝ)) ^ (l.1 * s)) := by gcongr
        _ = (((L * S₁ + 1) ^ 2 : ℕ) : ℝ) *
              ((6 * (polyNorm Q : ℝ)) ^ (L * s - l.1 * s) * (6 * (polyNorm Q : ℝ)) ^ (l.1 * s)) := by ring
        _ = (((L * S₁ + 1) ^ 2 : ℕ) : ℝ) * (6 * (polyNorm Q : ℝ)) ^ (L * s) := by
            rw [← pow_add, hexp_s]
        _ ≤ (((L * S₁ + 1) ^ 2 : ℕ) : ℝ) * (6 * (polyNorm Q : ℝ)) ^ (L * S₁) := by gcongr
    calc ‖((∑ k : Fin K, c (k, l) * derivCoeffInt t k.1 s l.1 : ℤ) : ℂ)‖ *
          ‖((Q.leadingCoeff ^ (L * s - l.1 * s) : ℤ) : ℂ)‖ *
          ‖Polynomial.aeval (Complex.exp 1) (divQuot Q (l.1 * s))‖
        ≤ (((K * Hc : ℕ) : ℝ) * ((4 * K * L : ℕ) : ℝ) ^ T * (S₁ : ℝ) ^ K) *
            ((polyNorm Q : ℝ) ^ (L * s - l.1 * s) *
              ((((l.1 * s + 1) ^ 2 : ℕ) : ℝ) * (6 * (polyNorm Q : ℝ)) ^ (l.1 * s))) := by
          rw [mul_assoc]
          exact mul_le_mul h1 (mul_le_mul h2 h3 (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
      _ ≤ (((K * Hc : ℕ) : ℝ) * ((4 * K * L : ℕ) : ℝ) ^ T * (S₁ : ℝ) ^ K) *
            ((((L * S₁ + 1) ^ 2 : ℕ) : ℝ) * (6 * (polyNorm Q : ℝ)) ^ (L * S₁)) :=
          mul_le_mul_of_nonneg_left h23_le (by positivity)
      _ = ((K * Hc : ℕ) : ℝ) * ((4 * K * L : ℕ) : ℝ) ^ T * (S₁ : ℝ) ^ K *
            (((L * S₁ + 1) ^ 2 : ℕ) : ℝ) * (6 * (polyNorm Q : ℝ)) ^ (L * S₁) := by ring
  calc ∑ l : Fin L,
        ‖Polynomial.aeval (Complex.exp 1)
            (C (∑ k : Fin K, c (k, l) * derivCoeffInt t k.1 s l.1) *
              C (Q.leadingCoeff ^ (L * s - l.1 * s)) * divQuot Q (l.1 * s))‖
      ≤ ∑ _l : Fin L,
          ((K * Hc : ℕ) : ℝ) * ((4 * K * L : ℕ) : ℝ) ^ T * (S₁ : ℝ) ^ K *
            (((L * S₁ + 1) ^ 2 : ℕ) : ℝ) * (6 * (polyNorm Q : ℝ)) ^ (L * S₁) :=
        Finset.sum_le_sum fun l _ => hterm l
    _ = ((K * L * Hc : ℕ) : ℝ) * ((4 * K * L : ℕ) : ℝ) ^ T * (S₁ : ℝ) ^ K *
          (((L * S₁ + 1) ^ 2 : ℕ) : ℝ) * (6 * (polyNorm Q : ℝ)) ^ (L * S₁) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

end PseudoDivAndDerivs

/-! ## Section 2: Hermite Truncation & Approximate Multiplicity Schwarz Lemma -/

section ApproxSchwarz

/-- Truncate a complex polynomial `P` to degree `< T`. -/
noncomputable def truncPoly (T : ℕ) (P : Polynomial ℂ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range T, C (P.coeff j) * X ^ j

/-- Tail polynomial of `P` from index `T` upward. -/
noncomputable def tailPoly (T : ℕ) (P : Polynomial ℂ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (P.natDegree + 1), C (P.coeff (T + j)) * X ^ j

theorem coeff_truncPoly (T : ℕ) (P : Polynomial ℂ) (j : ℕ) :
    (truncPoly T P).coeff j = if j < T then P.coeff j else 0 := by
  unfold truncPoly
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hj
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      have hne : j ≠ b := hb.symm
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hj) hnot
  · refine Finset.sum_eq_zero fun b hb => ?_
    have hne : j ≠ b := by
      have hb' := Finset.mem_range.mp hb
      omega
    simp [hne]

theorem truncPoly_add_X_pow_mul_tailPoly (T : ℕ) (P : Polynomial ℂ) :
    truncPoly T P + X ^ T * tailPoly T P = P := by
  ext j
  rw [Polynomial.coeff_add, coeff_truncPoly, Polynomial.coeff_X_pow_mul']
  by_cases hj : j < T
  · have hnot : ¬ T ≤ j := not_le.mpr hj
    simp [hj, hnot]
  · have hge : T ≤ j := not_lt.mp hj
    have hsum : (tailPoly T P).coeff (j - T) = P.coeff j := by
      unfold tailPoly
      rw [Polynomial.finsetSum_coeff]
      simp_rw [Polynomial.coeff_C_mul_X_pow]
      by_cases hjdeg : j ≤ P.natDegree
      · rw [Finset.sum_eq_single (j - T)]
        · have heq : T + (j - T) = j := Nat.add_sub_cancel' hge
          simp [heq]
        · intro b _ hb
          have hne : j - T ≠ b := hb.symm
          simp [hne]
        · intro hnot
          exfalso
          apply hnot
          rw [Finset.mem_range]
          omega
      · have hjgt : P.natDegree < j := not_le.mp hjdeg
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hjgt]
        refine Finset.sum_eq_zero fun b _ => ?_
        split_ifs with hbeq
        · have heq : T + b = j := by rw [← hbeq]; exact Nat.add_sub_cancel' hge
          rw [heq]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt hjgt
        · rfl
    simp [hj, hge, hsum]

theorem X_pow_dvd_sub_truncPoly (T : ℕ) (P : Polynomial ℂ) :
    (X : Polynomial ℂ) ^ T ∣ P - truncPoly T P := by
  refine ⟨tailPoly T P, ?_⟩
  have h := truncPoly_add_X_pow_mul_tailPoly T P
  calc P - truncPoly T P = (truncPoly T P + X ^ T * tailPoly T P) - truncPoly T P := by rw [h]
    _ = X ^ T * tailPoly T P := by ring

/-- Truncated power-series inverse of `(C δ + X)` modulo `X ^ T`. -/
noncomputable def geomInvPoly (T : ℕ) (δ : ℂ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range T, C ((-1 : ℂ) ^ j * δ⁻¹ ^ (j + 1)) * X ^ j

theorem coeff_geomInvPoly (T : ℕ) (δ : ℂ) (j : ℕ) :
    (geomInvPoly T δ).coeff j = if j < T then (-1 : ℂ) ^ j * δ⁻¹ ^ (j + 1) else 0 := by
  unfold geomInvPoly
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hj
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      have hne : j ≠ b := hb.symm
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hj) hnot
  · refine Finset.sum_eq_zero fun b hb => ?_
    have hne : j ≠ b := by
      have hb' := Finset.mem_range.mp hb
      omega
    simp [hne]

theorem norm_coeff_geomInvPoly_le (T : ℕ) {δ : ℂ} (hδ : 1 ≤ ‖δ‖) (j : ℕ) :
    ‖(geomInvPoly T δ).coeff j‖ ≤ 1 := by
  rw [coeff_geomInvPoly]
  split_ifs with hj
  · rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_inv]
    have hinv : ‖δ‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hδ
    exact pow_le_one₀ (by positivity) hinv
  · simp

theorem mul_geomInvPoly_eq (T : ℕ) {δ : ℂ} (hδ : δ ≠ 0) :
    (C δ + X) * geomInvPoly T δ = 1 - C ((-1 : ℂ) ^ T * δ⁻¹ ^ T) * X ^ T := by
  induction T with
  | zero =>
    simp [geomInvPoly]
  | succ T ih =>
    have hstep : geomInvPoly (T + 1) δ = geomInvPoly T δ + C ((-1 : ℂ) ^ T * δ⁻¹ ^ (T + 1)) * X ^ T := by
      unfold geomInvPoly
      rw [Finset.sum_range_succ]
    rw [hstep, mul_add, ih]
    have hcancel : δ * ((-1 : ℂ) ^ T * δ⁻¹ ^ (T + 1)) = (-1 : ℂ) ^ T * δ⁻¹ ^ T := by
      rw [pow_succ']
      field_simp [hδ]
    calc 1 - C ((-1 : ℂ) ^ T * δ⁻¹ ^ T) * X ^ T +
          (C δ + X) * (C ((-1 : ℂ) ^ T * δ⁻¹ ^ (T + 1)) * X ^ T)
        = 1 - C ((-1 : ℂ) ^ T * δ⁻¹ ^ T) * X ^ T +
            C (δ * ((-1 : ℂ) ^ T * δ⁻¹ ^ (T + 1))) * X ^ T +
            C ((-1 : ℂ) ^ T * δ⁻¹ ^ (T + 1)) * X ^ (T + 1) := by
          simp only [map_mul, pow_succ']; ring
      _ = 1 - C ((-1 : ℂ) ^ (T + 1) * δ⁻¹ ^ (T + 1)) * X ^ (T + 1) := by
          rw [hcancel, pow_succ' (-1 : ℂ) T]
          simp only [map_mul, map_neg, map_one]
          ring

theorem X_pow_dvd_mul_geomInvPoly_sub_one (T : ℕ) {δ : ℂ} (hδ : δ ≠ 0) :
    (X : Polynomial ℂ) ^ T ∣ (C δ + X) * geomInvPoly T δ - 1 := by
  rw [mul_geomInvPoly_eq T hδ]
  refine ⟨-C ((-1 : ℂ) ^ T * δ⁻¹ ^ T), ?_⟩
  ring

theorem X_pow_dvd_mul_sub_one_of_dvd {T : ℕ} {A B : Polynomial ℂ}
    (hA : (X : Polynomial ℂ) ^ T ∣ A - 1) (hB : (X : Polynomial ℂ) ^ T ∣ B - 1) :
    (X : Polynomial ℂ) ^ T ∣ A * B - 1 := by
  have heq : A * B - 1 = (A - 1) * B + (B - 1) := by ring
  rw [heq]
  exact dvd_add (dvd_mul_of_dvd_left hA B) hB

theorem X_pow_dvd_pow_sub_one_of_dvd {T : ℕ} {A : Polynomial ℂ} (hA : (X : Polynomial ℂ) ^ T ∣ A - 1) :
    ∀ m : ℕ, (X : Polynomial ℂ) ^ T ∣ A ^ m - 1 := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ']
    exact X_pow_dvd_mul_sub_one_of_dvd hA ih

/-- Dyadic coefficient bound: multiplying a polynomial with `‖p.coeff j‖ ≤ 1` increments the
dyadic exponent `m ↦ m + 1` in `‖P.coeff k‖ ≤ 2 ^ (m + k)`. -/
theorem norm_coeff_mul_dyadic {p P : Polynomial ℂ} {m : ℕ}
    (hp : ∀ j : ℕ, ‖p.coeff j‖ ≤ 1) (hP : ∀ k : ℕ, ‖P.coeff k‖ ≤ (2 : ℝ) ^ (m + k)) :
    ∀ k : ℕ, ‖(p * P).coeff k‖ ≤ (2 : ℝ) ^ (m + 1 + k) := by
  intro k
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => p.coeff a * P.coeff b)]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j ∈ Finset.range (k + 1), ‖p.coeff j * P.coeff (k - j)‖
      ≤ ∑ j ∈ Finset.range (k + 1), (2 : ℝ) ^ (m + (k - j)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul]
        calc ‖p.coeff j‖ * ‖P.coeff (k - j)‖
            ≤ 1 * (2 : ℝ) ^ (m + (k - j)) := mul_le_mul (hp j) (hP (k - j)) (norm_nonneg _) zero_le_one
          _ = (2 : ℝ) ^ (m + (k - j)) := one_mul _
    _ = ∑ i ∈ Finset.range (k + 1), (2 : ℝ) ^ (m + i) := by
        have hr := Finset.sum_range_reflect (fun i => (2 : ℝ) ^ (m + i)) (k + 1)
        simpa [Nat.add_sub_cancel] using hr
    _ = (2 : ℝ) ^ m * ∑ i ∈ Finset.range (k + 1), (2 : ℝ) ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_add]
    _ ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ (k + 1) := by
        gcongr
        exact sum_range_pow_le_pow le_rfl (k + 1)
    _ = (2 : ℝ) ^ (m + 1 + k) := by
        rw [← pow_add]
        congr 1
        omega

theorem norm_coeff_prod_dyadic {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ)
    (hf : ∀ i ∈ s, ∀ j : ℕ, ‖(f i).coeff j‖ ≤ 1) :
    ∀ k : ℕ, ‖(∏ i ∈ s, f i).coeff k‖ ≤ (2 : ℝ) ^ (s.card + k) := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro k
    simp only [Finset.prod_empty, Finset.card_empty, zero_add, Polynomial.coeff_one]
    split_ifs <;> simp [one_le_pow₀]
  | insert a t hat ih =>
    intro k
    rw [Finset.prod_insert hat, Finset.card_insert_of_notMem hat]
    exact norm_coeff_mul_dyadic (hf a (Finset.mem_insert_self a t))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)) k

theorem norm_coeff_pow_dyadic {p : Polynomial ℂ} (hp : ∀ j : ℕ, ‖p.coeff j‖ ≤ 1) :
    ∀ (m k : ℕ), ‖(p ^ m).coeff k‖ ≤ (2 : ℝ) ^ (m + k) := by
  intro m
  induction m with
  | zero =>
    intro k
    simp only [pow_zero, zero_add, Polynomial.coeff_one]
    split_ifs <;> simp [one_le_pow₀]
  | succ m ih =>
    intro k
    rw [pow_succ']
    exact norm_coeff_mul_dyadic hp ih k

theorem norm_coeff_prod_pow_dyadic {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (T : ℕ)
    (hf : ∀ i ∈ s, ∀ j : ℕ, ‖(f i).coeff j‖ ≤ 1) :
    ∀ k : ℕ, ‖(∏ i ∈ s, (f i) ^ T).coeff k‖ ≤ (2 : ℝ) ^ (s.card * T + k) := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro k
    simp only [Finset.prod_empty, Finset.card_empty, zero_mul, zero_add, Polynomial.coeff_one]
    split_ifs <;> simp [one_le_pow₀]
  | insert a t hat ih =>
    intro k
    rw [Finset.prod_insert hat, Finset.card_insert_of_notMem hat, Nat.add_mul, one_mul]
    have ha : ∀ j : ℕ, ‖((f a) ^ T).coeff j‖ ≤ (2 : ℝ) ^ (T + j) :=
      norm_coeff_pow_dyadic (hf a (Finset.mem_insert_self a t)) T
    have ht := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    -- Induction on T via `prod_insert` directly: apply `norm_coeff_mul_dyadic` T times on `(f a)^T`
    have hmul_T : ∀ m : ℕ, ∀ P : Polynomial ℂ, (∀ j, ‖P.coeff j‖ ≤ (2 : ℝ) ^ (t.card * T + j)) →
        ∀ j : ℕ, ‖((f a) ^ m * P).coeff j‖ ≤ (2 : ℝ) ^ (t.card * T + m + j) := by
      intro m
      induction m with
      | zero =>
        intro P hP j
        simpa using hP j
      | succ m ihm =>
        intro P hP j
        rw [pow_succ', mul_assoc]
        have hstep := norm_coeff_mul_dyadic (hf a (Finset.mem_insert_self a t)) (ihm P hP) j
        simpa [Nat.add_assoc] using hstep
    have hfin := hmul_T T (∏ i ∈ t, (f i) ^ T) ht k
    simpa [Nat.add_assoc, Nat.add_comm t.card] using hfin

/-- **Approximate Multiplicity Schwarz Interpolation Bound:**
If an entire function `F : ℂ → ℂ` satisfies `‖iteratedDeriv t F (s : ℂ)‖ ≤ ε` for all `s < S, t < T`,
and `‖F w‖ ≤ M_R` on `‖w‖ = 5 * r` (with `(S : ℝ) ≤ r`, `1 ≤ S`, `1 ≤ T`), then for every `‖z₀‖ ≤ r`:
`‖F z₀‖ ≤ M_R * (1 / 2 : ℝ) ^ (S * T) + 2 * ε * (S : ℝ) * (2 : ℝ) ^ ((S + 2) * T) * (6 * r) ^ ((S + 2) * T)`. -/
theorem approx_schwarz_interpolation_bound_mult {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {S T : ℕ} (hS1 : 1 ≤ S) (hT1 : 1 ≤ T)
    {r M_R ε : ℝ} (hSr : (S : ℝ) ≤ r) (hMR : 0 ≤ M_R) (hε : 0 ≤ ε)
    (hderiv : ∀ s : ℕ, s < S → ∀ t : ℕ, t < T → ‖iteratedDeriv t F (s : ℂ)‖ ≤ ε)
    (hcircle : ∀ w : ℂ, ‖w‖ = 5 * r → ‖F w‖ ≤ M_R)
    {z₀ : ℂ} (hz₀ : ‖z₀‖ ≤ r) :
    ‖F z₀‖ ≤
      M_R * (1 / 2 : ℝ) ^ (S * T) +
        2 * ε * (S : ℝ) * (2 : ℝ) ^ ((S + 2) * T) * (6 * r) ^ ((S + 2) * T) := by
  classical
  have hr1 : (1 : ℝ) ≤ r := le_trans (by exact_mod_cast hS1) hSr
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  let prodLinear : ℕ → Polynomial ℂ := fun s =>
    ∏ u ∈ (Finset.range S).erase s, (C ((s : ℂ) - (u : ℂ)) + X) ^ T
  let Qinv : ℕ → Polynomial ℂ := fun s =>
    ∏ u ∈ (Finset.range S).erase s, (geomInvPoly T ((s : ℂ) - (u : ℂ))) ^ T
  let Pjet : ℕ → Polynomial ℂ := fun s =>
    ∑ t ∈ Finset.range T, C (((t.factorial : ℂ)⁻¹) * iteratedDeriv t F (s : ℂ)) * X ^ t
  let H : ℂ → ℂ := fun z =>
    ∑ s ∈ Finset.range S, (Pjet s * truncPoly T (Qinv s) * prodLinear s).eval (z - (s : ℂ))
  have hH_diff : Differentiable ℂ H := by
    unfold H
    refine Differentiable.fun_sum fun s _ => ?_
    exact (Pjet s * truncPoly T (Qinv s) * prodLinear s).differentiable.comp
      (differentiable_id.sub (differentiable_const (s : ℂ)))
  -- Step 1: `X ^ T ∣ prodLinear s * truncPoly T (Qinv s) - 1`.
  have hdiv_one : ∀ s ∈ Finset.range S,
      (X : Polynomial ℂ) ^ T ∣ prodLinear s * truncPoly T (Qinv s) - 1 := by
    intro s _
    have hprod_div : (X : Polynomial ℂ) ^ T ∣ prodLinear s * Qinv s - 1 := by
      have hmul : prodLinear s * Qinv s =
          ∏ u ∈ (Finset.range S).erase s,
            ((C ((s : ℂ) - (u : ℂ)) + X) * geomInvPoly T ((s : ℂ) - (u : ℂ))) ^ T := by
        unfold prodLinear Qinv
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun u _ => ?_
        rw [mul_pow]
      rw [hmul]
      have hgen : ∀ A : Finset ℕ, (∀ u ∈ A, u ≠ s) →
          (X : Polynomial ℂ) ^ T ∣
            (∏ u ∈ A, ((C ((s : ℂ) - (u : ℂ)) + X) * geomInvPoly T ((s : ℂ) - (u : ℂ))) ^ T) - 1 := by
        intro A hA
        induction A using Finset.induction with
        | empty => simp
        | insert a t hat ih =>
          rw [Finset.prod_insert hat]
          have hne_as : (s : ℂ) - (a : ℂ) ≠ 0 := by
            intro h0
            apply hA a (Finset.mem_insert_self a t)
            exact Nat.cast_injective (sub_eq_zero.mp h0).symm
          have ha_dvd : (X : Polynomial ℂ) ^ T ∣
              ((C ((s : ℂ) - (a : ℂ)) + X) * geomInvPoly T ((s : ℂ) - (a : ℂ))) ^ T - 1 :=
            X_pow_dvd_pow_sub_one_of_dvd (X_pow_dvd_mul_geomInvPoly_sub_one T hne_as) T
          exact X_pow_dvd_mul_sub_one_of_dvd ha_dvd (ih fun u hu => hA u (Finset.mem_insert_of_mem hu))
      exact hgen ((Finset.range S).erase s) fun u hu => (Finset.mem_erase.mp hu).1
    have htrunc_div : (X : Polynomial ℂ) ^ T ∣ Qinv s - truncPoly T (Qinv s) :=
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
      have hProd_eq : prodLinear s = (C ((s : ℂ) - (s₀ : ℂ)) + X) ^ T *
          ∏ u ∈ ((Finset.range S).erase s).erase s₀, (C ((s : ℂ) - (u : ℂ)) + X) ^ T := by
        unfold prodLinear
        rw [← Finset.mul_prod_erase ((Finset.range S).erase s)
          (fun u => (C ((s : ℂ) - (u : ℂ)) + X) ^ T) hs₀_mem]
      let P_base : Polynomial ℂ :=
        Pjet s * truncPoly T (Qinv s) *
          ∏ u ∈ ((Finset.range S).erase s).erase s₀, (C ((s : ℂ) - (u : ℂ)) + X) ^ T
      refine ⟨P_base.comp (X + C ((s₀ : ℂ) - (s : ℂ))), fun w => ?_⟩
      have hX_val : (C ((s : ℂ) - (s₀ : ℂ)) + X).eval (w + (s₀ : ℂ) - (s : ℂ)) = w := by
        simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]; ring
      have hP_eval : (prodLinear s).eval (w + (s₀ : ℂ) - (s : ℂ)) =
          w ^ T * (∏ u ∈ ((Finset.range S).erase s).erase s₀,
            (C ((s : ℂ) - (u : ℂ)) + X) ^ T).eval (w + (s₀ : ℂ) - (s : ℂ)) := by
        rw [hProd_eq, Polynomial.eval_mul, Polynomial.eval_pow, hX_val]
      have hcomp_eval : (P_base.comp (X + C ((s₀ : ℂ) - (s : ℂ)))).eval w =
          (Pjet s).eval (w + (s₀ : ℂ) - (s : ℂ)) *
            (truncPoly T (Qinv s)).eval (w + (s₀ : ℂ) - (s : ℂ)) *
            (∏ u ∈ ((Finset.range S).erase s).erase s₀,
              (C ((s : ℂ) - (u : ℂ)) + X) ^ T).eval (w + (s₀ : ℂ) - (s : ℂ)) := by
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
    have hpoly_pow : (fun w : ℂ => w ^ T) = fun w : ℂ => (X ^ T : Polynomial ℂ).eval w := by
      funext w; simp
    rw [hpoly_pow, PiTower.BorelDworkRationality.iteratedDeriv_polynomial_eval_zero,
      Polynomial.coeff_X_pow]
    simp [hjT.ne]
  -- Step 3: Bound `‖H w‖` for all `‖w‖ ≤ 5 * r`.
  let B_H : ℝ := ε * (S : ℝ) * (2 : ℝ) ^ ((S + 2) * T) * (6 * r) ^ ((S + 2) * T)
  have hBH_nonneg : 0 ≤ B_H := by dsimp only [B_H]; positivity
  have hH_bound : ∀ w : ℂ, ‖w‖ ≤ 5 * r → ‖H w‖ ≤ B_H := by
    intro w hw
    have h6r1 : (1 : ℝ) ≤ 6 * r := by linarith
    have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS1
    unfold H
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ s ∈ Finset.range S,
        ‖(Pjet s * truncPoly T (Qinv s) * prodLinear s).eval (w - (s : ℂ))‖ ≤
          ε * (T : ℝ) ^ 2 * (2 : ℝ) ^ (S * T) * (6 * r) ^ ((S + 2) * T) := by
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
              ‖(C (((t.factorial : ℂ)⁻¹) * iteratedDeriv t F (s : ℂ)) * X ^ t).eval (w - (s : ℂ))‖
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
      have hQ_bd : ‖(truncPoly T (Qinv s)).eval (w - (s : ℂ))‖ ≤
          (T : ℝ) * (2 : ℝ) ^ (S * T) * (6 * r) ^ T := by
        have hcoeff_bd : ∀ k : ℕ, k < T → ‖(Qinv s).coeff k‖ ≤ (2 : ℝ) ^ (S * T) := by
          intro k hk
          have hdy := norm_coeff_prod_pow_dyadic ((Finset.range S).erase s)
            (fun u => geomInvPoly T ((s : ℂ) - (u : ℂ))) T
            (fun u hu j => by
              have hus : u ≠ s := (Finset.mem_erase.mp hu).1
              have hge1 : (1 : ℝ) ≤ ‖(s : ℂ) - (u : ℂ)‖ := by
                have hdiff_Z : (s : ℤ) - (u : ℤ) ≠ 0 := by omega
                have hcast : ((s : ℂ) - (u : ℂ)) = (((s : ℤ) - (u : ℤ) : ℤ) : ℂ) := by push_cast; ring
                rw [hcast, Complex.norm_intCast]
                exact_mod_cast Int.one_le_abs hdiff_Z
              exact norm_coeff_geomInvPoly_le T hge1 j) k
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
              ‖(C ((Qinv s).coeff k) * X ^ k).eval (w - (s : ℂ))‖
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
      have hProd_bd : ‖(prodLinear s).eval (w - (s : ℂ))‖ ≤ (6 * r) ^ (S * T) := by
        unfold prodLinear
        rw [Polynomial.eval_prod, norm_prod]
        have hfac : ∀ u ∈ (Finset.range S).erase s,
            ‖((C ((s : ℂ) - (u : ℂ)) + X) ^ T).eval (w - (s : ℂ))‖ ≤ (6 * r) ^ T := by
          intro u hu
          have hu_lt : u < S := Finset.mem_range.mp (Finset.mem_of_mem_erase hu)
          have hu_le : (u : ℝ) ≤ r := le_trans (by exact_mod_cast hu_lt.le) hSr
          rw [Polynomial.eval_pow, norm_pow]
          have harg : (C ((s : ℂ) - (u : ℂ)) + X).eval (w - (s : ℂ)) = w - (u : ℂ) := by
            simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]; ring
          rw [harg]
          have hwu : ‖w - (u : ℂ)‖ ≤ 6 * r := by
            calc ‖w - (u : ℂ)‖ ≤ ‖w‖ + ‖(u : ℂ)‖ := norm_sub_le _ _
              _ = ‖w‖ + (u : ℝ) := by simp
              _ ≤ 5 * r + r := add_le_add hw hu_le
              _ = 6 * r := by ring
          exact pow_le_pow_left₀ (norm_nonneg _) hwu T
        calc ∏ u ∈ (Finset.range S).erase s, ‖((C ((s : ℂ) - (u : ℂ)) + X) ^ T).eval (w - (s : ℂ))‖
            ≤ ∏ _u ∈ (Finset.range S).erase s, (6 * r) ^ T :=
              Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hfac
          _ = ((6 * r) ^ T) ^ ((Finset.range S).erase s).card := by simp
          _ ≤ ((6 * r) ^ T) ^ S := by
              refine pow_le_pow_right₀ (one_le_pow₀ h6r1) ?_
              exact Finset.card_erase_le.trans (by simp)
          _ = (6 * r) ^ (S * T) := by rw [← pow_mul, mul_comm T S]
      rw [Polynomial.eval_mul, Polynomial.eval_mul, norm_mul, norm_mul]
      calc ‖(Pjet s).eval (w - (s : ℂ))‖ * ‖(truncPoly T (Qinv s)).eval (w - (s : ℂ))‖ *
            ‖(prodLinear s).eval (w - (s : ℂ))‖
          ≤ ((T : ℝ) * ε * (6 * r) ^ T) * ((T : ℝ) * (2 : ℝ) ^ (S * T) * (6 * r) ^ T) *
              (6 * r) ^ (S * T) := by gcongr
        _ = ε * (T : ℝ) ^ 2 * (2 : ℝ) ^ (S * T) * (6 * r) ^ ((S + 2) * T) := by
            rw [show (S + 2) * T = T + T + S * T by ring, pow_add, pow_add]
            ring
    calc ∑ s ∈ Finset.range S,
          ‖(Pjet s * truncPoly T (Qinv s) * prodLinear s).eval (w - (s : ℂ))‖
        ≤ ∑ _s ∈ Finset.range S, ε * (T : ℝ) ^ 2 * (2 : ℝ) ^ (S * T) * (6 * r) ^ ((S + 2) * T) :=
          Finset.sum_le_sum hterm
      _ = (S : ℝ) * (ε * (T : ℝ) ^ 2 * (2 : ℝ) ^ (S * T) * (6 * r) ^ ((S + 2) * T)) := by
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
          calc (S : ℝ) * (ε * (T : ℝ) ^ 2 * (2 : ℝ) ^ (S * T) * (6 * r) ^ ((S + 2) * T))
              ≤ (S : ℝ) * (ε * (2 : ℝ) ^ (2 * T) * (2 : ℝ) ^ (S * T) * (6 * r) ^ ((S + 2) * T)) := by
                gcongr
            _ = ε * (S : ℝ) * ((2 : ℝ) ^ (2 * T) * (2 : ℝ) ^ (S * T)) * (6 * r) ^ ((S + 2) * T) := by ring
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
  have hsum_mult : ∑ _c ∈ Z, T = S * T := by
    simp [hZ_card]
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
          2 * ε * (S : ℝ) * (2 : ℝ) ^ ((S + 2) * T) * (6 * r) ^ ((S + 2) * T) := by
        dsimp only [B_H]; ring

end ApproxSchwarz

/-! ## Section 3A: Differential Annihilator Non-Vanishing Lower Bound -/

section DiffAnnihilator

/-- Integer polynomial shift `(D - b)` in the variable `P(z) * exp(a * z)` with `μ = a - b`. -/
def polyDiffShiftZ (μ : ℤ) (P : Polynomial ℤ) : Polynomial ℤ :=
  Polynomial.derivative P + C μ * P

theorem map_polyDiffShiftZ (μ : ℤ) (P : Polynomial ℤ) :
    (polyDiffShiftZ μ P).map (Int.castRingHom ℂ) =
      polyDiffShift (μ : ℂ) (P.map (Int.castRingHom ℂ)) := by
  simp [polyDiffShiftZ, polyDiffShift, Polynomial.derivative_map]

theorem natDegree_polyDiffShiftZ {μ : ℤ} (hμ : μ ≠ 0) {P : Polynomial ℤ} (hP : P ≠ 0) :
    polyDiffShiftZ μ P ≠ 0 ∧ (polyDiffShiftZ μ P).natDegree = P.natDegree := by
  have hle : (polyDiffShiftZ μ P).natDegree ≤ P.natDegree := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_derivative_le P).trans (Nat.sub_le _ _)
    · exact Polynomial.natDegree_C_mul_le μ P
  have hcoeff : (polyDiffShiftZ μ P).coeff P.natDegree = μ * P.leadingCoeff := by
    unfold polyDiffShiftZ
    rw [Polynomial.coeff_add, Polynomial.coeff_derivative, Polynomial.coeff_C_mul]
    have htop : P.coeff (P.natDegree + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self P.natDegree)
    rw [htop, zero_mul, zero_add]
    rfl
  have hc_ne : (polyDiffShiftZ μ P).coeff P.natDegree ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero hμ (Polynomial.leadingCoeff_ne_zero.mpr hP)
  have hne : polyDiffShiftZ μ P ≠ 0 := fun h0 => hc_ne (by simp [h0])
  have hge : P.natDegree ≤ (polyDiffShiftZ μ P).natDegree := Polynomial.le_natDegree_of_ne_zero hc_ne
  exact ⟨hne, le_antisymm hle hge⟩

/-- Iterated integer differential shift along a list of integer frequencies `bs` acting on
`P(z) * exp(a * z)`. -/
def polyDiffListZ (a : ℤ) : List ℤ → Polynomial ℤ → Polynomial ℤ
  | [], P => P
  | b :: bs, P => polyDiffListZ a bs (polyDiffShiftZ (a - b) P)

theorem diffList_map_poly_mul_exp (a : ℤ) :
    ∀ (bs : List ℤ) (P : Polynomial ℤ),
      diffList (bs.map (fun b : ℤ => (b : ℂ)))
        (fun z => (P.map (Int.castRingHom ℂ)).eval z * Complex.exp ((a : ℂ) * z)) =
      fun z => ((polyDiffListZ a bs P).map (Int.castRingHom ℂ)).eval z * Complex.exp ((a : ℂ) * z) := by
  intro bs
  induction bs with
  | nil => intro P; rfl
  | cons b bs ih =>
    intro P
    simp only [List.map_cons, diffList, polyDiffListZ, diffShift_poly_mul_exp_general]
    have hdiff : (a : ℂ) - (b : ℂ) = (((a - b : ℤ) : ℂ)) := by push_cast; ring
    rw [hdiff, ← map_polyDiffShiftZ]
    exact ih (polyDiffShiftZ (a - b) P)

theorem natDegree_polyDiffListZ (a : ℤ) :
    ∀ (bs : List ℤ), (∀ b ∈ bs, b ≠ a) → ∀ {P : Polynomial ℤ}, P ≠ 0 →
      polyDiffListZ a bs P ≠ 0 ∧ (polyDiffListZ a bs P).natDegree = P.natDegree := by
  intro bs
  induction bs with
  | nil => intro _ P hP; exact ⟨hP, rfl⟩
  | cons b bs ih =>
    intro hne P hP
    have hba : a - b ≠ 0 := sub_ne_zero.mpr (hne b (List.mem_cons_self ..)).symm
    have hstep := natDegree_polyDiffShiftZ hba hP
    have ihstep := ih (fun x hx => hne x (List.mem_cons_of_mem b hx)) hstep.1
    exact ⟨ihstep.1, ihstep.2.trans hstep.2⟩

theorem diffList_comm_list (a b : List ℂ) {g : ℂ → ℂ} (hg : Differentiable ℂ g) :
    diffList b (diffList a g) = diffList a (diffList b g) := by
  induction a generalizing g with
  | nil => rfl
  | cons x xs ih =>
    simp only [diffList]
    rw [ih (diffShift_differentiable x hg), ← diffList_comm_shift b x hg]

/-- Integer-polynomial version of `auxCoeffPoly c l` in `ℤ[X]`. -/
def auxCoeffPolyZ {K L : ℕ} (c : Fin K × Fin L → ℤ) (l : Fin L) : Polynomial ℤ :=
  ∑ k : Fin K, C (c (k, l)) * X ^ k.1

theorem map_auxCoeffPolyZ {K L : ℕ} (c : Fin K × Fin L → ℤ) (l : Fin L) :
    (auxCoeffPolyZ c l).map (Int.castRingHom ℂ) = auxCoeffPoly c l := by
  unfold auxCoeffPolyZ auxCoeffPoly
  simp [Polynomial.map_sum]

theorem iterate_derivative_map_intCast (m : ℕ) (P : Polynomial ℤ) :
    Polynomial.derivative^[m] (P.map (Int.castRingHom ℂ)) =
      (Polynomial.derivative^[m] P).map (Int.castRingHom ℂ) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply', ih, Polynomial.derivative_map]

theorem diffOp_auxExpFun_eq_zero {K L : ℕ} (hK : 1 ≤ K) (c : Fin K × Fin L → ℤ) :
    diffOp (fun i => (expPolyOpList (fun l : Fin L => (l.1 : ℂ)) (fun _ => K - 1)).getD i 0)
      (L * K) (auxExpFun c) = 0 := by
  let ω_op : Fin L → ℂ := fun l => (l.1 : ℂ)
  let d_op : Fin L → ℕ := fun _ => K - 1
  have hsum_deg : ∑ _j : Fin L, (d_op _j + 1) = L * K := by
    simp [d_op, Nat.sub_add_cancel hK]
  change diffOp (fun i => (expPolyOpList ω_op d_op).getD i 0) (L * K)
    (expPoly (auxCoeffPoly c) ω_op) = 0
  rw [← hsum_deg]
  exact diffOp_expPoly_eq_zero _ ω_op d_op fun l => natDegree_auxCoeffPoly_le hK c l

theorem diffList_annihilator_lower_bound {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L)
    {r₀ : ℝ} (hr₀ : 1 ≤ r₀) (c : Fin K × Fin L → ℤ) (hc_ne : ∃ p, c p ≠ 0) :
    ∃ zStar ∈ Metric.closedBall (0 : ℂ) r₀,
      (∀ z ∈ Metric.closedBall (0 : ℂ) r₀, ‖auxExpFun c z‖ ≤ ‖auxExpFun c zStar‖) ∧
      1 ≤ (2 * (L : ℝ)) ^ (K * L) * ((K * L).factorial : ℝ) * ‖auxExpFun c zStar‖ := by
  obtain ⟨⟨k₀', l₀⟩, hck⟩ := hc_ne
  let P₀ : Polynomial ℤ := auxCoeffPolyZ c l₀
  have hP₀_map : P₀.map (Int.castRingHom ℂ) = auxCoeffPoly c l₀ := map_auxCoeffPolyZ c l₀
  have hP₀_ne : P₀ ≠ 0 := by
    intro h0
    have hmap0 : auxCoeffPoly c l₀ = 0 := by rw [← hP₀_map, h0, Polynomial.map_zero]
    have hcoeff0 : (auxCoeffPoly c l₀).coeff k₀'.1 = 0 := by simp [hmap0]
    rw [coeff_auxCoeffPoly] at hcoeff0
    exact hck (Int.cast_eq_zero.mp hcoeff0)
  let k₀ : ℕ := P₀.natDegree
  have hk₀_lt : k₀ < K := by
    have hdeg_map : k₀ = (auxCoeffPoly c l₀).natDegree := by
      dsimp only [k₀]
      rw [← hP₀_map, Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
    have hle := natDegree_auxCoeffPoly_le hK c l₀
    omega
  let rest : List (Fin L) := (Finset.univ.erase l₀).toList
  have hrest_len : rest.length = L - 1 := by
    dsimp only [rest]
    rw [Finset.length_toList, Finset.card_erase_of_mem (Finset.mem_univ l₀), Finset.card_fin]
  let otherZ : List ℤ := rest.flatMap (fun u => List.replicate K (u.1 : ℤ))
  let otherC : List ℂ := otherZ.map (fun m : ℤ => (m : ℂ))
  have hotherC_eq : otherC = rest.flatMap (fun u => List.replicate K (u.1 : ℂ)) := by
    dsimp only [otherC, otherZ]
    rw [List.map_flatMap]
    congr 1
    funext u
    simp [List.map_replicate]
  let ls : List ℂ := otherC ++ List.replicate k₀ (l₀.1 : ℂ)
  have hls_len : ls.length ≤ K * L := by
    have hotherZ_len : otherZ.length = (L - 1) * K := by
      dsimp only [otherZ]
      rw [List.length_flatMap]
      calc (rest.map (fun u => (List.replicate K (u.1 : ℤ)).length)).sum
          = (rest.map (fun _ => K)).sum := by simp [List.length_replicate]
        _ = rest.length * K := by simp
        _ = (L - 1) * K := by rw [hrest_len]
    dsimp only [ls, otherC]
    rw [List.length_append, List.length_map, List.length_replicate, hotherZ_len]
    calc (L - 1) * K + k₀ ≤ (L - 1) * K + K := Nat.add_le_add_left hk₀_lt.le _
      _ = (L - 1 + 1) * K := by rw [add_mul, one_mul]
      _ = L * K := by rw [Nat.sub_add_cancel hL]
      _ = K * L := Nat.mul_comm L K
  have hls_norm : ∀ α ∈ ls, ‖α‖ ≤ (L : ℝ) := by
    intro α hα
    dsimp only [ls] at hα
    rcases List.mem_append.mp hα with h1 | h2
    · rw [hotherC_eq, List.mem_flatMap] at h1
      rcases h1 with ⟨u, _, hu⟩
      rw [(List.mem_replicate.mp hu).2, Complex.norm_natCast]
      exact_mod_cast u.2.le
    · rw [(List.mem_replicate.mp h2).2, Complex.norm_natCast]
      exact_mod_cast l₀.2.le
  have hterm_diff : ∀ l : Fin L,
      Differentiable ℂ (fun z => (auxCoeffPoly c l).eval z * Complex.exp ((l.1 : ℂ) * z)) :=
    fun l => (auxCoeffPoly c l).differentiable.mul ((differentiable_id.const_mul (l.1 : ℂ)).cexp)
  have hother_zero : ∀ l ∈ Finset.univ.erase l₀,
      diffList ls (fun z => (auxCoeffPoly c l).eval z * Complex.exp ((l.1 : ℂ) * z)) = 0 := by
    intro l hl
    have hl_rest : l ∈ rest := Finset.mem_toList.mpr hl
    obtain ⟨r₁, r₂, hr⟩ := List.mem_iff_append.mp hl_rest
    let pre : List ℂ := r₁.flatMap (fun u => List.replicate K (u.1 : ℂ))
    let post : List ℂ := (r₂.flatMap (fun u => List.replicate K (u.1 : ℂ))) ++
      List.replicate k₀ (l₀.1 : ℂ)
    have hls_split : ls = pre ++ List.replicate K (l.1 : ℂ) ++ post := by
      dsimp only [ls, pre, post]
      rw [hotherC_eq, hr, List.flatMap_append, List.flatMap_cons]
      simp only [List.append_assoc]
    have hdeg_l : (auxCoeffPoly c l).natDegree ≤ K - 1 := natDegree_auxCoeffPoly_le hK c l
    have hK_eq : K = (K - 1) + 1 := (Nat.sub_add_cancel hK).symm
    have hrep0 : diffList (List.replicate K (l.1 : ℂ))
        (fun z => (auxCoeffPoly c l).eval z * Complex.exp ((l.1 : ℂ) * z)) = 0 := by
      have h0 := diffList_replicate_poly_mul_exp_eq_zero hdeg_l (l.1 : ℂ)
      rwa [← hK_eq] at h0
    rw [hls_split, diffList_append, diffList_append, diffList_append,
      diffList_comm_list pre (List.replicate K (l.1 : ℂ)) (hterm_diff l),
      hrep0, diffList_zero, diffList_zero, diffList_zero]
  have hotherZ_ne : ∀ b ∈ otherZ, b ≠ (l₀.1 : ℤ) := by
    intro b hb hbeq
    dsimp only [otherZ] at hb
    rw [List.mem_flatMap] at hb
    rcases hb with ⟨u, hu_rest, hu_rep⟩
    have hu_erase : u ∈ Finset.univ.erase l₀ := Finset.mem_toList.mp hu_rest
    have hu_ne : u ≠ l₀ := (Finset.mem_erase.mp hu_erase).1
    have hb_eq : b = (u.1 : ℤ) := (List.mem_replicate.mp hu_rep).2
    have hval_eq : u.1 = l₀.1 := Int.ofNat.inj (hb_eq.symm.trans hbeq)
    exact hu_ne (Fin.ext hval_eq)
  let P₁ : Polynomial ℤ := polyDiffListZ (l₀.1 : ℤ) otherZ P₀
  have hP₁ := natDegree_polyDiffListZ (l₀.1 : ℤ) otherZ hotherZ_ne hP₀_ne
  have hP₁_ne : P₁ ≠ 0 := hP₁.1
  have hP₁_deg : P₁.natDegree = k₀ := hP₁.2
  have hl₀_eq : diffList ls (fun z => (auxCoeffPoly c l₀).eval z * Complex.exp ((l₀.1 : ℂ) * z)) =
      fun z => ((Polynomial.derivative^[k₀] P₁).map (Int.castRingHom ℂ)).eval z *
        Complex.exp ((l₀.1 : ℂ) * z) := by
    have hcast : (l₀.1 : ℂ) = (((l₀.1 : ℤ) : ℂ)) := by simp
    rw [← hP₀_map]
    dsimp only [ls, otherC]
    rw [diffList_append, hcast, diffList_map_poly_mul_exp, diffList_replicate_poly_mul_exp,
      iterate_derivative_map_intCast]
  let n₀ : ℤ := (Polynomial.derivative^[k₀] P₁).coeff 0
  have hn₀_ne : n₀ ≠ 0 := by
    dsimp only [n₀]
    rw [Polynomial.coeff_iterate_derivative P₁ 0, zero_add, Nat.descFactorial_self,
      nsmul_eq_mul]
    have hlead : P₁.coeff k₀ ≠ 0 := by
      rw [← hP₁_deg]
      exact Polynomial.leadingCoeff_ne_zero.mpr hP₁_ne
    exact mul_ne_zero (Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero k₀)) hlead
  have hls_at_zero : diffList ls (auxExpFun c) 0 = (n₀ : ℂ) := by
    have hsum_fn : auxExpFun c = fun z => ∑ l : Fin L,
        (auxCoeffPoly c l).eval z * Complex.exp ((l.1 : ℂ) * z) := rfl
    rw [hsum_fn, diffList_finset_sum Finset.univ ls _ (fun l _ => hterm_diff l)]
    dsimp only
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l₀)]
    have hsum0 : ∑ x ∈ Finset.univ.erase l₀,
        diffList ls (fun z => (auxCoeffPoly c x).eval z *
          Complex.exp ((x.1 : ℂ) * z)) 0 = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [hother_zero x hx]
      rfl
    rw [hsum0, add_zero, hl₀_eq]
    simp [n₀, Polynomial.eval_map, Polynomial.eval₂_at_zero]
  have hF_ne_zero : ∃ z : ℂ, auxExpFun c z ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hfun0 : auxExpFun c = 0 := funext hcon
    have h0 : diffList ls (auxExpFun c) 0 = 0 := by rw [hfun0, diffList_zero]; rfl
    rw [hls_at_zero] at h0
    exact hn₀_ne (Int.cast_eq_zero.mp h0)
  have h1_le_diff : (1 : ℝ) ≤ ‖diffList ls (auxExpFun c) 0‖ := by
    rw [hls_at_zero, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hn₀_ne
  have hode := diffOp_auxExpFun_eq_zero hK c
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans_le hr₀
  obtain ⟨zStar, hzStar_mem, hzStar_max, _⟩ :=
    exists_pos_max_on_closedBall_of_diffOp_eq_zero (differentiable_auxExpFun c) hode hF_ne_zero
      hr₀_pos
  refine ⟨zStar, hzStar_mem, hzStar_max, ?_⟩
  -- Bound `‖diffList ls (auxExpFun c) 0‖` via `diffOp_eq_sum_iteratedDeriv` and Cauchy on `sphere 0 r₀`.
  let lam : ℕ → ℂ := fun i => ls.getD i 0
  let M : ℕ := ls.length
  have hlam_norm : ∀ i < M, ‖lam i‖ ≤ (L : ℝ) := by
    intro i hi
    have hmem : ls.getD i 0 ∈ ls := by
      simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem hi
    exact hls_norm _ hmem
  have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) r₀, ‖auxExpFun c z‖ ≤ ‖auxExpFun c zStar‖ :=
    fun z hz => hzStar_max z (Metric.sphere_subset_closedBall hz)
  have hcauchy : ∀ s : ℕ, ‖iteratedDeriv s (auxExpFun c) 0‖ ≤
      (s.factorial : ℝ) * ‖auxExpFun c zStar‖ := by
    intro s
    have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le s hr₀_pos
      (differentiable_auxExpFun c).differentiableOn.diffContOnCl hsphere
    exact hc.trans (div_le_self (by positivity) (one_le_pow₀ hr₀))
  have hdiff_upper : ‖diffList ls (auxExpFun c) 0‖ ≤
      (2 * (L : ℝ)) ^ (K * L) * ((K * L).factorial : ℝ) * ‖auxExpFun c zStar‖ := by
    rw [diffList_eq_diffOp, diffOp_eq_sum_iteratedDeriv lam (differentiable_auxExpFun c)]
    refine (norm_sum_le _ _).trans ?_
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hsum_bd : ∑ s ∈ Finset.range (M + 1), ‖diffOpCoeff lam M s * iteratedDeriv s (auxExpFun c) 0‖ ≤
        ∑ s ∈ Finset.range (M + 1),
          (M.choose s : ℝ) * (L : ℝ) ^ M * ((M.factorial : ℝ) * ‖auxExpFun c zStar‖) := by
      refine Finset.sum_le_sum fun s hs => ?_
      have hsM : s ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      rw [norm_mul]
      have h1 : ‖diffOpCoeff lam M s‖ ≤ (M.choose s : ℝ) * (L : ℝ) ^ M := by
        calc ‖diffOpCoeff lam M s‖ ≤ (M.choose s : ℝ) * (L : ℝ) ^ (M - s) :=
              norm_diffOpCoeff_le lam (Nat.cast_nonneg L) M hlam_norm s
          _ ≤ (M.choose s : ℝ) * (L : ℝ) ^ M := by
              gcongr
              exact Nat.sub_le M s
      have h2 : ‖iteratedDeriv s (auxExpFun c) 0‖ ≤ (M.factorial : ℝ) * ‖auxExpFun c zStar‖ := by
        calc ‖iteratedDeriv s (auxExpFun c) 0‖
            ≤ (s.factorial : ℝ) * ‖auxExpFun c zStar‖ := hcauchy s
          _ ≤ (M.factorial : ℝ) * ‖auxExpFun c zStar‖ := by gcongr
      exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    refine hsum_bd.trans ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    have hchoose : ∑ s ∈ Finset.range (M + 1), (M.choose s : ℝ) = (2 : ℝ) ^ M := by
      exact_mod_cast Nat.sum_range_choose M
    rw [hchoose]
    have h2L1 : (1 : ℝ) ≤ 2 * (L : ℝ) := by linarith
    calc (2 : ℝ) ^ M * (L : ℝ) ^ M * ((M.factorial : ℝ) * ‖auxExpFun c zStar‖)
        = (2 * (L : ℝ)) ^ M * (M.factorial : ℝ) * ‖auxExpFun c zStar‖ := by
            rw [mul_pow]; ring
      _ ≤ (2 * (L : ℝ)) ^ (K * L) * ((K * L).factorial : ℝ) * ‖auxExpFun c zStar‖ := by gcongr
  exact h1_le_diff.trans hdiff_upper

end DiffAnnihilator

/-! ## Section 3B: Closed-Form Parameter Package & Irreducible `e` Measure -/

section IrreducibleMeasure

theorem two_pow_mul_half_pow_le {A B k : ℕ} (hAB : A + k ≤ B) :
    (2 : ℝ) ^ A * (1 / 2 : ℝ) ^ B ≤ (1 / 2 : ℝ) ^ k := by
  have hle : A ≤ B := by omega
  have hpow : (1 / 2 : ℝ) ^ B = (1 / 2 : ℝ) ^ A * (1 / 2 : ℝ) ^ (B - A) := by
    rw [← pow_add, Nat.add_sub_cancel' hle]
  rw [hpow, ← mul_assoc, ← mul_pow]
  have h21 : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
  rw [h21, one_pow, one_mul]
  exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)

theorem exp_nat_le_two_pow (n : ℕ) : Real.exp (n : ℝ) ≤ (2 : ℝ) ^ (2 * n) := by
  have h1 : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
    rw [← Real.exp_nat_mul, mul_one]
  have he4 : Real.exp 1 ≤ (2 : ℝ) ^ 2 := by
    have := Real.exp_one_lt_d9
    norm_num at this ⊢
    linarith
  rw [h1, pow_mul]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le he4 n

theorem exp_real_le_two_pow {x : ℝ} {n : ℕ} (hx : x ≤ (n : ℝ)) :
    Real.exp x ≤ (2 : ℝ) ^ (2 * n) :=
  (Real.exp_le_exp.mpr hx).trans (exp_nat_le_two_pow n)

theorem factorial_le_pow_self (n : ℕ) : n.factorial ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left (n + 1) (ih.trans (Nat.pow_le_pow_left (Nat.le_succ n) n))

theorem norm_auxExpFun_le_of_norm_le {K L Hc : ℕ} (_hK : 1 ≤ K) (_hL : 1 ≤ L)
    (c : Fin K × Fin L → ℤ) (hc : ∀ p, (c p).natAbs ≤ Hc)
    {R : ℝ} (hR : 1 ≤ R) {w : ℂ} (hw : ‖w‖ ≤ R) :
    ‖auxExpFun c w‖ ≤ ((K * L * Hc : ℕ) : ℝ) * R ^ K * Real.exp ((L : ℝ) * R) := by
  rw [auxExpFun_eq_double_sum]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ l : Fin L,
      ‖∑ k : Fin K, (c (k, l) : ℂ) * (w ^ k.1 * Complex.exp ((l.1 : ℂ) * w))‖ ≤
        ((K * Hc : ℕ) : ℝ) * R ^ K * Real.exp ((L : ℝ) * R) := by
    intro l
    refine (norm_sum_le _ _).trans ?_
    have hk_term : ∀ k : Fin K,
        ‖(c (k, l) : ℂ) * (w ^ k.1 * Complex.exp ((l.1 : ℂ) * w))‖ ≤
          (Hc : ℝ) * R ^ K * Real.exp ((L : ℝ) * R) := by
      intro k
      rw [norm_mul, norm_mul, norm_pow]
      have h1 : ‖(c (k, l) : ℂ)‖ ≤ (Hc : ℝ) := by
        rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        exact_mod_cast hc (k, l)
      have h2 : ‖w‖ ^ k.1 ≤ R ^ K :=
        (pow_le_pow_left₀ (norm_nonneg w) hw k.1).trans (pow_le_pow_right₀ hR k.2.le)
      have h3 : ‖Complex.exp ((l.1 : ℂ) * w)‖ ≤ Real.exp ((L : ℝ) * R) := by
        rw [Complex.norm_exp]
        refine Real.exp_le_exp.mpr ?_
        calc ((l.1 : ℂ) * w).re ≤ |((l.1 : ℂ) * w).re| := le_abs_self _
          _ ≤ ‖(l.1 : ℂ) * w‖ := Complex.abs_re_le_norm _
          _ = (l.1 : ℝ) * ‖w‖ := by rw [norm_mul, Complex.norm_natCast]
          _ ≤ (L : ℝ) * R := mul_le_mul (by exact_mod_cast l.2.le) hw (norm_nonneg w)
              (Nat.cast_nonneg L)
      calc ‖(c (k, l) : ℂ)‖ * (‖w‖ ^ k.1 * ‖Complex.exp ((l.1 : ℂ) * w)‖)
          ≤ (Hc : ℝ) * (R ^ K * Real.exp ((L : ℝ) * R)) :=
            mul_le_mul h1 (mul_le_mul h2 h3 (by positivity) (by positivity))
              (by positivity) (Nat.cast_nonneg Hc)
        _ = (Hc : ℝ) * R ^ K * Real.exp ((L : ℝ) * R) := by ring
    calc ∑ k : Fin K, ‖(c (k, l) : ℂ) * (w ^ k.1 * Complex.exp ((l.1 : ℂ) * w))‖
        ≤ ∑ _k : Fin K, (Hc : ℝ) * R ^ K * Real.exp ((L : ℝ) * R) :=
          Finset.sum_le_sum fun k _ => hk_term k
      _ = ((K * Hc : ℕ) : ℝ) * R ^ K * Real.exp ((L : ℝ) * R) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  calc ∑ l : Fin L, ‖∑ k : Fin K, (c (k, l) : ℂ) * (w ^ k.1 * Complex.exp ((l.1 : ℂ) * w))‖
      ≤ ∑ _l : Fin L, ((K * Hc : ℕ) : ℝ) * R ^ K * Real.exp ((L : ℝ) * R) :=
        Finset.sum_le_sum fun l _ => hterm l
    _ = ((K * L * Hc : ℕ) : ℝ) * R ^ K * Real.exp ((L : ℝ) * R) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

private theorem irreducible_e_transcendence_measure_case1 {Q : Polynomial ℤ}
    (hQ_deg : 1 ≤ Q.natDegree) (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ)))
    {d H b h_eff S L S₁ T K Hc₀ : ℕ}
    (hd_eq : d = Q.natDegree) (hH_eq : H = polyNorm Q)
    (hS : S = 1000 * d * b) (hL : L = d * S) (hS₁ : S₁ = 10 * L)
    (hT : T = 200 * d * L * h_eff) (hK : K = 2 * T)
    (hb15 : 15 ≤ b) (h_eff_ge5 : 5 ≤ h_eff) (hH2_le : H + 2 ≤ 2 ^ (2 * h_eff))
    (hd_le_heff : d ≤ h_eff)
    (hQ_ne : Q ≠ 0) (hd1 : 1 ≤ d) (hb1 : 1 ≤ b) (hh_eff1 : 1 ≤ h_eff)
    (hS1_pos : 1 ≤ S) (hL1 : 1 ≤ L) (hS₁1 : 1 ≤ S₁) (hT1 : 1 ≤ T) (hK1 : 1 ≤ K)
    (hS₁T_eq : S₁ * T = 5 * (K * L)) (hS_le_S₁ : S ≤ S₁)
    (h4KL_le : 4 * K * L ≤ 2 ^ (25 * b)) (hS_le : S ≤ 2 ^ (25 * b))
    (h16S₁_le : 16 * (S₁ + 1) ≤ 2 ^ (25 * b)) (hS₁_le : S₁ ≤ 2 ^ (25 * b))
    (hLS₁_le : L * S₁ + 1 ≤ 2 ^ (25 * b)) (hT_le : T ≤ 2 ^ (25 * b))
    (c : Fin K × Fin L → ℤ) (hc_bound : ∀ p : Fin K × Fin L, (c p).natAbs ≤ Hc₀)
    (hrem_S : ∀ t < T, ∀ s < S, fullRem Q c t s = 0)
    (hKLHc_2pow : ((K * L * Hc₀ : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (50 * b + 25 * T * b + 25 * K * b + 6 * L * S * h_eff))
    (hMquot_bound : ∀ {S_bd : ℕ}, S_bd ≤ 2 ^ (25 * b) → L * S_bd + 1 ≤ 2 ^ (25 * b) →
      1 ≤ S_bd →
      ((K * L * Hc₀ : ℕ) : ℝ) * ((4 * K * L : ℕ) : ℝ) ^ T * (S_bd : ℝ) ^ K *
          (((L * S_bd + 1) ^ 2 : ℕ) : ℝ) * (6 * (H : ℝ)) ^ (L * S_bd) ≤
        (2 : ℝ) ^ (100 * b + 50 * T * b + 50 * K * b + 6 * L * S * h_eff + 5 * L * S_bd * h_eff))
    (hQ_le : ‖Polynomial.aeval (Complex.exp 1) Q‖ ≤ (1 / 2 : ℝ) ^ (300 * S₁ * T * b))
    (hCase2 : ¬ ∀ t < T, ∀ s < S₁, fullRem Q c t s = 0) : False := by
  push Not at hCase2
  obtain ⟨t₀, ht₀, s₀, hs₀, hrem_ne⟩ := hCase2
  let U : Polynomial ℤ := derivEvalPoly c t₀ s₀
  have hcop : IsCoprime (Q.map (Int.castRingHom ℚ)) (U.map (Int.castRingHom ℚ)) :=
    isCoprime_of_fullRem_ne_zero hQ_irr hQ_deg c hrem_ne
  have hdeg_QU : 0 < Q.natDegree + U.natDegree := Nat.add_pos_left hQ_deg _
  have hU_deg : U.natDegree ≤ L * S₁ :=
    (natDegree_derivEvalPoly_le c t₀ s₀).trans (Nat.mul_le_mul_left L hs₀.le)
  have hS₁_ge1 : (1 : ℝ) ≤ (S₁ : ℝ) := by exact_mod_cast hS₁1
  have hS_le_S₁R : (S : ℝ) ≤ (S₁ : ℝ) := by exact_mod_cast hS_le_S₁
  -- Bound `‖aeval (exp 1) U‖` via Cauchy on `sphere s₀ 1` + `approx_schwarz` on `S × T`.
  let M_RS : ℝ := ((K * L * Hc₀ : ℕ) : ℝ) * (5 * (S₁ : ℝ)) ^ K *
    Real.exp ((L : ℝ) * (5 * (S₁ : ℝ)))
  have hMRS_nonneg : 0 ≤ M_RS := by dsimp only [M_RS]; positivity
  have hMRS_circle : ∀ w : ℂ, ‖w‖ = 5 * (S₁ : ℝ) → ‖auxExpFun c w‖ ≤ M_RS := by
    intro w hw
    exact norm_auxExpFun_le_of_norm_le hK1 hL1 c hc_bound (by linarith : 1 ≤ 5 * (S₁ : ℝ)) hw.le
  let M_quotS : ℝ := ((K * L * Hc₀ : ℕ) : ℝ) * ((4 * K * L : ℕ) : ℝ) ^ T * (S : ℝ) ^ K *
    (((L * S + 1) ^ 2 : ℕ) : ℝ) * (6 * (H : ℝ)) ^ (L * S)
  have hMquotS_nonneg : 0 ≤ M_quotS := by dsimp only [M_quotS]; positivity
  let ε_S : ℝ := M_quotS * ‖Polynomial.aeval (Complex.exp 1) Q‖
  have hεS_nonneg : 0 ≤ ε_S := by dsimp only [ε_S]; positivity
  have hderiv_S : ∀ s < S, ∀ t < T, ‖iteratedDeriv t (auxExpFun c) (s : ℂ)‖ ≤ ε_S := by
    intro s hs t ht
    have h1 := norm_iteratedDeriv_auxExpFun_le_of_fullRem_zero hQ_ne c (hrem_S t ht s hs)
    have h2 := norm_aeval_exp1_fullQuot_le hQ_ne c hc_bound ht hs.le hS1_pos hK1 hL1 hT1
    rw [← hH_eq] at h2
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  let B_HS : ℝ := 2 * ε_S * (S : ℝ) * (2 : ℝ) ^ ((S + 2) * T) *
    (6 * (S₁ : ℝ)) ^ ((S + 2) * T)
  have hBHS_nonneg : 0 ≤ B_HS := by dsimp only [B_HS]; positivity
  have hsphere_bd : ∀ z ∈ Metric.sphere (s₀ : ℂ) 1,
      ‖auxExpFun c z‖ ≤ M_RS * (1 / 2 : ℝ) ^ (S * T) + B_HS := by
    intro z hz
    have hz_dist : dist z (s₀ : ℂ) = 1 := Metric.mem_sphere.mp hz
    have hz_norm : ‖z‖ ≤ (S₁ : ℝ) := by
      calc ‖z‖ = ‖(z - (s₀ : ℂ)) + (s₀ : ℂ)‖ := by ring_nf
        _ ≤ ‖z - (s₀ : ℂ)‖ + ‖(s₀ : ℂ)‖ := norm_add_le _ _
        _ = dist z (s₀ : ℂ) + (s₀ : ℝ) := by rw [← dist_eq_norm, Complex.norm_natCast]
        _ = 1 + (s₀ : ℝ) := by rw [hz_dist]
        _ ≤ (S₁ : ℝ) := by exact_mod_cast (by omega : 1 + s₀ ≤ S₁)
    exact approx_schwarz_interpolation_bound_mult (differentiable_auxExpFun c) hS1_pos hT1
      hS_le_S₁R hMRS_nonneg hεS_nonneg hderiv_S hMRS_circle hz_norm
  have hU_eval_le : ‖Polynomial.aeval (Complex.exp 1) U‖ ≤
      (T.factorial : ℝ) * (M_RS * (1 / 2 : ℝ) ^ (S * T) + B_HS) := by
    rw [← iteratedDeriv_auxExpFun_nat c t₀ s₀]
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le t₀ zero_lt_one
      (differentiable_auxExpFun c).differentiableOn.diffContOnCl hsphere_bd
    simp only [one_pow, div_one] at hcauchy
    exact hcauchy.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le ht₀.le)
      (by positivity))
  -- Power-of-2 bounds for resultant cofactors at `Complex.exp 1`.
  let W : ℝ := max 1 ‖Complex.exp 1‖
  have hW1 : (1 : ℝ) ≤ W := le_max_left _ _
  have hW4 : W ≤ (2 : ℝ) ^ 2 := by
    have he3 : ‖Complex.exp 1‖ ≤ 4 := by
      have h1 : Complex.exp 1 = ((Real.exp 1 : ℝ) : ℂ) := by simp
      rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos 1)]
      linarith [Real.exp_one_lt_d9]
    exact max_le (by norm_num) (by norm_num at he3 ⊢; exact he3)
  have hpolyL2_Q_2pow : polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree ≤ (2 : ℝ) ^ (3 * h_eff) := by
    have h1 := polyL2_le_sqrt_mul_supNorm (Q.map (Int.castRingHom ℂ)) Q.natDegree
    have hsup : (Q.map (Int.castRingHom ℂ)).supNorm = (H : ℝ) := by
      rw [hH_eq]; exact polySupNormInt_eq_polyNorm Q
    have hsqrt_le : Real.sqrt ((d : ℝ) + 1) ≤ (2 : ℝ) ^ d := by
      have hd2 : d + 1 ≤ 2 ^ d := by
        clear h1
        refine Nat.le_induction (by norm_num) (fun k hk ih => ?_) d hd1
        calc (k + 1) + 1 ≤ 2 ^ k + 1 := by omega
          _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add_left (Nat.one_le_pow _ 2 (by norm_num)) _
          _ = 2 ^ (k + 1) := by ring
      have hd_real : (d : ℝ) + 1 ≤ (2 : ℝ) ^ d := by exact_mod_cast hd2
      have hsq : Real.sqrt ((d : ℝ) + 1) ≤ (d : ℝ) + 1 := by
        have h0 : 0 ≤ (d : ℝ) + 1 := by positivity
        have h1' : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) ^ 2 :=
          le_self_pow₀ (by linarith : (1 : ℝ) ≤ (d : ℝ) + 1) (by norm_num)
        exact Real.sqrt_le_iff.mpr ⟨h0, h1'⟩
      exact hsq.trans hd_real
    calc polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree
        ≤ Real.sqrt ((d : ℝ) + 1) * (H : ℝ) := by simpa [← hd_eq, hsup] using h1
      _ ≤ (2 : ℝ) ^ d * (2 : ℝ) ^ (2 * h_eff) := by
          gcongr
          exact_mod_cast (by omega : H ≤ H + 2).trans hH2_le
      _ ≤ (2 : ℝ) ^ h_eff * (2 : ℝ) ^ (2 * h_eff) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hd_le_heff) (by positivity)
      _ = (2 : ℝ) ^ (3 * h_eff) := by rw [← pow_add]; congr 1; ring
  have hpolyNorm_U_le : (polyNorm U : ℝ) ≤
      ((K * L * Hc₀ : ℕ) : ℝ) * ((4 * K * L : ℕ) : ℝ) ^ T * (S₁ : ℝ) ^ K := by
    exact_mod_cast polyNorm_derivEvalPoly_le c hc_bound ht₀ hs₀.le hS₁1 hK1 hL1 hT1
  have hpolyL2_U_2pow : polyL2 (U.map (Int.castRingHom ℂ)) U.natDegree ≤
      (2 : ℝ) ^ (151 * T * b + 6 * L * S * h_eff) := by
    have h1 := polyL2_le_sqrt_mul_supNorm (U.map (Int.castRingHom ℂ)) U.natDegree
    have hsup : (U.map (Int.castRingHom ℂ)).supNorm = (polyNorm U : ℝ) :=
      polySupNormInt_eq_polyNorm U
    have hsqrt_le : Real.sqrt ((U.natDegree : ℝ) + 1) ≤ (2 : ℝ) ^ (25 * b) := by
      have hle1 : (1 : ℝ) ≤ (U.natDegree : ℝ) + 1 := by
        have h0 : (0 : ℝ) ≤ (U.natDegree : ℝ) := Nat.cast_nonneg U.natDegree
        linarith only [h0]
      have hsq : Real.sqrt ((U.natDegree : ℝ) + 1) ≤ (U.natDegree : ℝ) + 1 :=
        Real.sqrt_le_iff.mpr ⟨by positivity, le_self_pow₀ hle1 (by norm_num)⟩
      have hnat : U.natDegree + 1 ≤ 2 ^ (25 * b) := (Nat.add_le_add_right hU_deg 1).trans hLS₁_le
      exact hsq.trans (by exact_mod_cast hnat)
    have h4KL_R : ((4 * K * L : ℕ) : ℝ) ^ T ≤ (2 : ℝ) ^ (25 * T * b) := by
      exact_mod_cast (Nat.pow_le_pow_left h4KL_le T).trans_eq (by rw [← pow_mul]; congr 1; ring)
    have hS₁_R : (S₁ : ℝ) ^ K ≤ (2 : ℝ) ^ (25 * K * b) := by
      exact_mod_cast (Nat.pow_le_pow_left hS₁_le K).trans_eq (by rw [← pow_mul]; congr 1; ring)
    calc polyL2 (U.map (Int.castRingHom ℂ)) U.natDegree
        ≤ Real.sqrt ((U.natDegree : ℝ) + 1) * (polyNorm U : ℝ) := by simpa [hsup] using h1
      _ ≤ (2 : ℝ) ^ (25 * b) *
            ((2 : ℝ) ^ (50 * b + 25 * T * b + 25 * K * b + 6 * L * S * h_eff) *
              (2 : ℝ) ^ (25 * T * b) * (2 : ℝ) ^ (25 * K * b)) := by
          refine mul_le_mul hsqrt_le ?_ (by positivity) (by positivity)
          exact hpolyNorm_U_le.trans (by gcongr)
      _ = (2 : ℝ) ^ (75 * b + 50 * T * b + 50 * K * b + 6 * L * S * h_eff) := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
      _ ≤ (2 : ℝ) ^ (151 * T * b + 6 * L * S * h_eff) := by
          refine pow_le_pow_right₀ (by norm_num) ?_
          have h50K : 50 * K * b = 100 * T * b := by rw [hK]; ring
          have hT75 : 75 ≤ T := by
            calc 75 ≤ 200 * 1 * 1 * 5 := by norm_num
              _ ≤ 200 * d * L * h_eff := by gcongr
              _ = T := hT.symm
          have h75b : 75 * b ≤ T * b := Nat.mul_le_mul_right b hT75
          have hTb0 : 0 ≤ T * b := Nat.zero_le _
          have hLS0 : 0 ≤ 6 * L * S * h_eff := Nat.zero_le _
          linarith only [h50K, h75b, hTb0, hLS0]
  -- Bound `cofQ` and `cofU` in `two_poly_elimination_not_isCoprime`.
  let cofQ : ℝ := (U.natDegree : ℝ) * W ^ (U.natDegree - 1) *
    (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ (U.natDegree - 1) *
    (polyL2 (U.map (Int.castRingHom ℂ)) U.natDegree) ^ Q.natDegree
  let cofU : ℝ := (Q.natDegree : ℝ) * W ^ (Q.natDegree - 1) *
    (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ U.natDegree *
    (polyL2 (U.map (Int.castRingHom ℂ)) U.natDegree) ^ (Q.natDegree - 1)
  have hcofQ_2pow : cofQ ≤ (2 : ℝ) ^ (25 * S₁ * T * b) := by
    have hUdeg_R : (U.natDegree : ℝ) ≤ (2 : ℝ) ^ (25 * b) := by
      exact_mod_cast hU_deg.trans (le_trans (by omega) hLS₁_le)
    have hW_pow : W ^ (U.natDegree - 1) ≤ (2 : ℝ) ^ (2 * L * S₁) := by
      calc W ^ (U.natDegree - 1) ≤ ((2 : ℝ) ^ 2) ^ (U.natDegree - 1) :=
            pow_le_pow_left₀ (by linarith) hW4 _
        _ ≤ ((2 : ℝ) ^ 2) ^ (L * S₁) :=
            pow_le_pow_right₀ (by norm_num) ((Nat.sub_le _ _).trans hU_deg)
        _ = (2 : ℝ) ^ (2 * L * S₁) := by rw [← pow_mul]; congr 1; ring
    have hQ_pow : (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ (U.natDegree - 1) ≤
        (2 : ℝ) ^ (3 * L * S₁ * h_eff) := by
      calc (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ (U.natDegree - 1)
          ≤ ((2 : ℝ) ^ (3 * h_eff)) ^ (U.natDegree - 1) :=
            pow_le_pow_left₀ (polyL2_nonneg _ _) hpolyL2_Q_2pow _
        _ ≤ ((2 : ℝ) ^ (3 * h_eff)) ^ (L * S₁) :=
            pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) ((Nat.sub_le _ _).trans hU_deg)
        _ = (2 : ℝ) ^ (3 * L * S₁ * h_eff) := by rw [← pow_mul]; congr 1; ring
    have hU_pow : (polyL2 (U.map (Int.castRingHom ℂ)) U.natDegree) ^ Q.natDegree ≤
        (2 : ℝ) ^ (151 * d * T * b + 6 * d * L * S * h_eff) := by
      rw [← hd_eq]
      calc (polyL2 (U.map (Int.castRingHom ℂ)) U.natDegree) ^ d
          ≤ ((2 : ℝ) ^ (151 * T * b + 6 * L * S * h_eff)) ^ d :=
            pow_le_pow_left₀ (polyL2_nonneg _ _) hpolyL2_U_2pow _
        _ = (2 : ℝ) ^ (151 * d * T * b + 6 * d * L * S * h_eff) := by
            rw [← pow_mul]; congr 1; ring
    have h_exp : 25 * b + 2 * L * S₁ + 3 * L * S₁ * h_eff +
        (151 * d * T * b + 6 * d * L * S * h_eff) ≤ 25 * S₁ * T * b := by
      have hS₁_151 : 151 * d ≤ 16 * S₁ := by
        have h1000 : 10 * d ≤ S₁ := by
          calc 10 * d = 10 * (d * 1) := by ring
            _ ≤ 10 * (d * (1000 * d * b)) := by
                gcongr; exact Nat.mul_pos (Nat.mul_pos (by decide) hd1) hb1
            _ = S₁ := by rw [hS₁, hL, hS]
        linarith only [h1000]
      have h1 : 25 * b + 2 * L * S₁ ≤ S₁ * T * b := by
        have hST_big : 50 ≤ S₁ * T := by
          calc 50 ≤ 10 * 1 * (200 * 1 * 1 * 5) := by norm_num
            _ ≤ 10 * L * (200 * d * L * h_eff) := by gcongr
            _ = S₁ * T := by rw [hS₁, hT]
        have h4L_Tb : 4 * L ≤ T * b := by
          calc 4 * L = 4 * 1 * 1 * L * 1 := by ring
            _ ≤ 200 * d * h_eff * L * b := by gcongr; norm_num
            _ = T * b := by rw [hT]; ring
        have h50b : 50 * b ≤ S₁ * T * b := Nat.mul_le_mul_right b hST_big
        have h4LS : 4 * L * S₁ ≤ S₁ * T * b := by
          calc 4 * L * S₁ ≤ (T * b) * S₁ := Nat.mul_le_mul_right S₁ h4L_Tb
            _ = S₁ * T * b := by ring
        linarith only [h50b, h4LS]
      have h3L_T : 3 * L * h_eff ≤ T := by
        calc 3 * L * h_eff ≤ 200 * 1 * L * h_eff := by gcongr; norm_num
          _ ≤ 200 * d * L * h_eff := by gcongr
          _ = T := hT.symm
      have h2 : 3 * L * S₁ * h_eff ≤ S₁ * T * b := by
        calc 3 * L * S₁ * h_eff = S₁ * (3 * L * h_eff) * 1 := by ring
          _ ≤ S₁ * T * b := by gcongr
      have h3 : 151 * d * T * b ≤ 16 * S₁ * T * b := by
        calc 151 * d * T * b = (151 * d) * (T * b) := by ring
          _ ≤ (16 * S₁) * (T * b) := Nat.mul_le_mul_right _ hS₁_151
          _ = 16 * S₁ * T * b := by ring
      have h6dS_S₁ : 6 * d * S ≤ S₁ := by
        calc 6 * d * S ≤ 10 * (d * S) := by linarith
          _ = S₁ := by rw [hS₁, hL]
      have hLh_T : L * h_eff ≤ T := by
        calc L * h_eff = 1 * 1 * L * h_eff := by ring
          _ ≤ 200 * d * L * h_eff := by gcongr; norm_num
          _ = T := hT.symm
      have h4 : 6 * d * L * S * h_eff ≤ S₁ * T * b := by
        calc 6 * d * L * S * h_eff = (6 * d * S) * (L * h_eff) * 1 := by ring
          _ ≤ S₁ * T * b := by gcongr
      have hSTb0 : 0 ≤ S₁ * T * b := Nat.zero_le _
      linarith only [h1, h2, h3, h4, hSTb0]
    calc cofQ ≤ (2 : ℝ) ^ (25 * b) * (2 : ℝ) ^ (2 * L * S₁) *
            (2 : ℝ) ^ (3 * L * S₁ * h_eff) *
            (2 : ℝ) ^ (151 * d * T * b + 6 * d * L * S * h_eff) := by
          dsimp only [cofQ]
          refine mul_le_mul (mul_le_mul (mul_le_mul hUdeg_R hW_pow (by positivity) (by positivity))
            hQ_pow (pow_nonneg (polyL2_nonneg _ _) _) (by positivity))
            hU_pow (pow_nonneg (polyL2_nonneg _ _) _) (by positivity)
      _ = (2 : ℝ) ^ (25 * b + 2 * L * S₁ + 3 * L * S₁ * h_eff +
            (151 * d * T * b + 6 * d * L * S * h_eff)) := by
          rw [← pow_add, ← pow_add, ← pow_add]
      _ ≤ (2 : ℝ) ^ (25 * S₁ * T * b) := pow_le_pow_right₀ (by norm_num) h_exp
  let E_U : ℕ := 3 * d + 3 * L * S₁ * h_eff + 151 * d * T * b + 6 * d * L * S * h_eff
  have hcofU_2pow : cofU ≤ (2 : ℝ) ^ E_U := by
    have hd_R : (Q.natDegree : ℝ) ≤ (2 : ℝ) ^ d := by
      rw [← hd_eq]
      exact_mod_cast (by omega : d ≤ d + 1).trans (by
        clear hU_eval_le
        refine Nat.le_induction (by norm_num) (fun k hk ih => ?_) d hd1
        calc (k + 1) + 1 ≤ 2 ^ k + 1 := by omega
          _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add_left (Nat.one_le_pow _ 2 (by norm_num)) _
          _ = 2 ^ (k + 1) := by ring)
    have hW_pow : W ^ (Q.natDegree - 1) ≤ (2 : ℝ) ^ (2 * d) := by
      rw [← hd_eq]
      calc W ^ (d - 1) ≤ ((2 : ℝ) ^ 2) ^ (d - 1) := pow_le_pow_left₀ (by linarith) hW4 _
        _ ≤ ((2 : ℝ) ^ 2) ^ d := pow_le_pow_right₀ (by norm_num) (Nat.sub_le d 1)
        _ = (2 : ℝ) ^ (2 * d) := by rw [← pow_mul]
    have hQ_pow : (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ U.natDegree ≤
        (2 : ℝ) ^ (3 * L * S₁ * h_eff) := by
      calc (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ U.natDegree
          ≤ ((2 : ℝ) ^ (3 * h_eff)) ^ U.natDegree :=
            pow_le_pow_left₀ (polyL2_nonneg _ _) hpolyL2_Q_2pow _
        _ ≤ ((2 : ℝ) ^ (3 * h_eff)) ^ (L * S₁) :=
            pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hU_deg
        _ = (2 : ℝ) ^ (3 * L * S₁ * h_eff) := by rw [← pow_mul]; congr 1; ring
    have hU_pow : (polyL2 (U.map (Int.castRingHom ℂ)) U.natDegree) ^ (Q.natDegree - 1) ≤
        (2 : ℝ) ^ (151 * d * T * b + 6 * d * L * S * h_eff) := by
      rw [← hd_eq]
      calc (polyL2 (U.map (Int.castRingHom ℂ)) U.natDegree) ^ (d - 1)
          ≤ ((2 : ℝ) ^ (151 * T * b + 6 * L * S * h_eff)) ^ (d - 1) :=
            pow_le_pow_left₀ (polyL2_nonneg _ _) hpolyL2_U_2pow _
        _ ≤ ((2 : ℝ) ^ (151 * T * b + 6 * L * S * h_eff)) ^ d :=
            pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (Nat.sub_le d 1)
        _ = (2 : ℝ) ^ (151 * d * T * b + 6 * d * L * S * h_eff) := by
            rw [← pow_mul]; congr 1; ring
    calc cofU ≤ (2 : ℝ) ^ d * (2 : ℝ) ^ (2 * d) * (2 : ℝ) ^ (3 * L * S₁ * h_eff) *
            (2 : ℝ) ^ (151 * d * T * b + 6 * d * L * S * h_eff) := by
          dsimp only [cofU]
          refine mul_le_mul (mul_le_mul (mul_le_mul hd_R hW_pow (by positivity) (by positivity))
            hQ_pow (pow_nonneg (polyL2_nonneg _ _) _) (by positivity))
            hU_pow (pow_nonneg (polyL2_nonneg _ _) _) (by positivity)
      _ = (2 : ℝ) ^ E_U := by
          dsimp only [E_U]
          rw [← pow_add, ← pow_add, ← pow_add]
          congr 1; ring
  -- Bound `(T!) * M_RS` by `2 ^ (25 * T * b + 76 * T * b + 6 * L * S * h_eff + 50 * T * b + 10 * S₁ * L)`.
  have hTfact_le : (T.factorial : ℝ) ≤ (2 : ℝ) ^ (25 * T * b) := by
    have h1 : T.factorial ≤ T ^ T := factorial_le_pow_self T
    have h2 : T ^ T ≤ (2 ^ (25 * b)) ^ T := Nat.pow_le_pow_left hT_le T
    exact_mod_cast (h1.trans h2).trans_eq (by rw [← pow_mul]; congr 1; ring)
  have hMRS_2pow : M_RS ≤
      (2 : ℝ) ^ (50 * b + 75 * T * b + 6 * L * S * h_eff + 50 * T * b + 10 * S₁ * L) := by
    have h5S₁_R : (5 * (S₁ : ℝ)) ^ K ≤ (2 : ℝ) ^ (50 * T * b) := by
      have hnat : (5 * S₁) ^ K ≤ 2 ^ (25 * K * b) :=
        (Nat.pow_le_pow_left (le_trans (by linarith only [hS₁1]) h16S₁_le) K).trans_eq
          (by rw [← pow_mul]; congr 1; ring)
      have hK_eq : 25 * K * b = 50 * T * b := by rw [hK]; ring
      rw [hK_eq] at hnat
      exact_mod_cast hnat
    have hexp5 : Real.exp ((L : ℝ) * (5 * (S₁ : ℝ))) ≤ (2 : ℝ) ^ (10 * S₁ * L) := by
      have hx : (L : ℝ) * (5 * (S₁ : ℝ)) = ((5 * S₁ * L : ℕ) : ℝ) := by push_cast; ring
      rw [hx]
      exact (exp_nat_le_two_pow _).trans_eq (by congr 1; ring)
    have hKLHc' : ((K * L * Hc₀ : ℕ) : ℝ) ≤ (2 : ℝ) ^ (50 * b + 75 * T * b + 6 * L * S * h_eff) := by
      refine hKLHc_2pow.trans_eq ?_
      rw [hK]; congr 1; ring
    calc M_RS = ((K * L * Hc₀ : ℕ) : ℝ) * (5 * (S₁ : ℝ)) ^ K * Real.exp ((L : ℝ) * (5 * (S₁ : ℝ))) := rfl
      _ ≤ (2 : ℝ) ^ (50 * b + 75 * T * b + 6 * L * S * h_eff) * (2 : ℝ) ^ (50 * T * b) *
            (2 : ℝ) ^ (10 * S₁ * L) := by gcongr
      _ = (2 : ℝ) ^ (50 * b + 75 * T * b + 6 * L * S * h_eff + 50 * T * b + 10 * S₁ * L) := by
          rw [← pow_add, ← pow_add]
  -- Show `cofU * (T!) * M_RS * (1/2)^(S*T) ≤ 1/2`.
  have hterm_nonQ : cofU * ((T.factorial : ℝ) * (M_RS * (1 / 2 : ℝ) ^ (S * T))) ≤ 1 / 2 := by
    have hexp_ST : E_U + 25 * T * b +
        (50 * b + 75 * T * b + 6 * L * S * h_eff + 50 * T * b + 10 * S₁ * L) + 1 ≤ S * T := by
      dsimp only [E_U]
      have hST_eq : S * T = 1000 * d * T * b := by rw [hS]; ring
      have hST_eq2 : S * T = 200 * d * L * S * h_eff := by rw [hT]; ring
      have hT54 : 54 ≤ T := by
        calc 54 ≤ 200 * 1 * 1 * 5 := by norm_num
          _ ≤ 200 * d * L * h_eff := by gcongr
          _ = T := hT.symm
      have h_b : 50 * b + 3 * d + 1 ≤ d * T * b := by
        calc 50 * b + 3 * d + 1 ≤ 50 * b + 3 * (d * b) + (d * b) := by
              have hd_b : d ≤ d * b := Nat.le_mul_of_pos_right d hb1
              have h1_db : 1 ≤ d * b := Nat.mul_pos hd1 hb1
              linarith only [hd_b, h1_db]
          _ ≤ 54 * d * b := by
              have hb_db : 50 * b ≤ 50 * d * b := by
                rw [show 50 * d * b = d * (50 * b) by ring]
                exact Nat.le_mul_of_pos_left (50 * b) hd1
              linarith only [hb_db]
          _ ≤ T * d * b := Nat.mul_le_mul_right b (Nat.mul_le_mul_right d hT54)
          _ = d * T * b := by ring
      have h_Tb : 151 * d * T * b + 150 * T * b ≤ 301 * d * T * b := by
        have hd301 : 151 * d + 150 ≤ 301 * d := by linarith only [hd1]
        calc 151 * d * T * b + 150 * T * b = (151 * d + 150) * T * b := by ring
          _ ≤ 301 * d * T * b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd301)
      have h_LS : 3 * L * S₁ * h_eff = 30 * d * L * S * h_eff := by
        rw [hS₁, hL]; ring
      have h_S₁L : 10 * S₁ * L ≤ 20 * d * L * S * h_eff := by
        have h20h : 100 ≤ 20 * h_eff := by linarith only [h_eff_ge5]
        have h1 : 10 * S₁ * L = 100 * (d * L * S) := by rw [hS₁, hL]; ring
        rw [h1]
        calc 100 * (d * L * S) ≤ (20 * h_eff) * (d * L * S) := Nat.mul_le_mul_right _ h20h
          _ = 20 * d * L * S * h_eff := by ring
      have h6L : 6 * L * S * h_eff ≤ 6 * d * L * S * h_eff := by
        rw [show 6 * d * L * S * h_eff = d * (6 * L * S * h_eff) by ring]
        exact Nat.le_mul_of_pos_left (6 * L * S * h_eff) hd1
      have hST0 : 0 ≤ S * T := Nat.zero_le _
      linarith only [hST_eq, hST_eq2, h_b, h_Tb, h_LS, h_S₁L, h6L, hST0]
    calc cofU * ((T.factorial : ℝ) * (M_RS * (1 / 2 : ℝ) ^ (S * T)))
        = cofU * (T.factorial : ℝ) * M_RS * (1 / 2 : ℝ) ^ (S * T) := by ring
      _ ≤ (2 : ℝ) ^ E_U * (2 : ℝ) ^ (25 * T * b) *
            (2 : ℝ) ^ (50 * b + 75 * T * b + 6 * L * S * h_eff + 50 * T * b + 10 * S₁ * L) *
            (1 / 2 : ℝ) ^ (S * T) := by
          have hcofU0 : 0 ≤ cofU := by
            dsimp only [cofU]
            have := polyL2_nonneg (Q.map (Int.castRingHom ℂ)) Q.natDegree
            have := polyL2_nonneg (U.map (Int.castRingHom ℂ)) U.natDegree
            positivity
          gcongr
      _ = (2 : ℝ) ^ (E_U + 25 * T * b +
            (50 * b + 75 * T * b + 6 * L * S * h_eff + 50 * T * b + 10 * S₁ * L)) *
            (1 / 2 : ℝ) ^ (S * T) := by rw [← pow_add, ← pow_add]
      _ ≤ (1 / 2 : ℝ) ^ 1 := two_pow_mul_half_pow_le hexp_ST
      _ = 1 / 2 := pow_one _
  -- Show `cofU * (T!) * B_HS ≤ 1 / 4` and `cofQ * ‖Q(e)‖ ≤ 1 / 4`.
  have hMquotS_2pow : M_quotS ≤
      (2 : ℝ) ^ (100 * b + 50 * T * b + 50 * K * b + 6 * L * S * h_eff + 5 * L * S * h_eff) :=
    hMquot_bound hS_le (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left L hS_le_S₁) 1) hLS₁_le)
      hS1_pos
  have hBHS_overQ_2pow : 2 * (S : ℝ) * (2 : ℝ) ^ ((S + 2) * T) *
      (6 * (S₁ : ℝ)) ^ ((S + 2) * T) ≤ (2 : ℝ) ^ (80 * S₁ * T * b) := by
    have hnat : 2 * S * 2 ^ ((S + 2) * T) * (6 * S₁) ^ ((S + 2) * T) ≤
        2 ^ (80 * S₁ * T * b) := by
      have h2S_aux : 2 * S ≤ 12 * S₁ := by
        rw [hS₁, hL]
        calc 2 * S ≤ 120 * 1 * S := by gcongr; norm_num
          _ ≤ 120 * d * S := by gcongr
          _ = 12 * (10 * (d * S)) := by ring
      have h2S : 2 * S ≤ 2 ^ (25 * b) :=
        le_trans h2S_aux (le_trans (by linarith only [hS₁1]) h16S₁_le)
      have h12S₁ : 12 * S₁ ≤ 2 ^ (25 * b) := le_trans (by linarith only [hS₁1]) h16S₁_le
      have hS2 : (S + 2) * T ≤ 3 * S₁ * T := by
        calc (S + 2) * T ≤ (S₁ + 2 * S₁) * T := by gcongr; linarith only [hS_le_S₁, hS₁1]
          _ = 3 * S₁ * T := by ring
      have hST_5 : 5 ≤ S₁ * T := by
        calc 5 = 5 * (1 * 1) := by ring
          _ ≤ 5 * (K * L) := by gcongr
          _ = S₁ * T := hS₁T_eq.symm
      calc 2 * S * 2 ^ ((S + 2) * T) * (6 * S₁) ^ ((S + 2) * T)
          = 2 * S * (2 ^ ((S + 2) * T) * (6 * S₁) ^ ((S + 2) * T)) := by ring
        _ = 2 * S * (2 * (6 * S₁)) ^ ((S + 2) * T) := by rw [← mul_pow]
        _ = 2 * S * (12 * S₁) ^ ((S + 2) * T) := by congr 2; ring
        _ ≤ 2 ^ (25 * b) * (2 ^ (25 * b)) ^ (3 * S₁ * T) := by
            refine Nat.mul_le_mul h2S ?_
            exact (Nat.pow_le_pow_left h12S₁ _).trans
              (Nat.pow_le_pow_right (by norm_num) hS2)
        _ = 2 ^ (25 * b + 75 * S₁ * T * b) := by
            rw [← pow_mul, ← pow_add]; congr 1; ring
        _ ≤ 2 ^ (80 * S₁ * T * b) := by
            refine Nat.pow_le_pow_right (by norm_num) ?_
            have h25 : 25 * b ≤ 5 * (S₁ * T) * b := by
              calc 25 * b = 5 * 5 * b := by ring
                _ ≤ 5 * (S₁ * T) * b := by gcongr
            calc 25 * b + 75 * S₁ * T * b ≤ 5 * (S₁ * T) * b + 75 * S₁ * T * b := by gcongr
              _ = 80 * S₁ * T * b := by ring
    exact_mod_cast hnat
  have hterm_Q1 : cofQ * ‖Polynomial.aeval (Complex.exp 1) Q‖ ≤ 1 / 8 := by
    calc cofQ * ‖Polynomial.aeval (Complex.exp 1) Q‖
        ≤ (2 : ℝ) ^ (25 * S₁ * T * b) * (1 / 2 : ℝ) ^ (300 * S₁ * T * b) := by
          refine mul_le_mul hcofQ_2pow hQ_le (norm_nonneg _) (by positivity)
      _ ≤ (1 / 2 : ℝ) ^ 3 := by
          refine two_pow_mul_half_pow_le ?_
          have h1 : 1 ≤ S₁ * T * b := Nat.mul_pos (Nat.mul_pos hS₁1 hT1) hb1
          linarith only [h1]
      _ = 1 / 8 := by norm_num
  have hterm_Q2 : cofU * ((T.factorial : ℝ) * B_HS) ≤ 1 / 4 := by
    have hcofU0 : 0 ≤ cofU := by
      dsimp only [cofU]
      have := polyL2_nonneg (Q.map (Int.castRingHom ℂ)) Q.natDegree
      have := polyL2_nonneg (U.map (Int.castRingHom ℂ)) U.natDegree
      positivity
    have hEU_bd : E_U + 25 * T * b ≤ 10 * S₁ * T * b := by
      dsimp only [E_U]
      have h180 : 180 * d ≤ 5 * S₁ := by
        calc 180 * d ≤ 5 * (10 * (1000 * 15)) * d := Nat.mul_le_mul_right d (by norm_num)
          _ = 5 * (10 * (d * (1000 * 1 * 15))) := by ring
          _ ≤ 5 * (10 * (d * (1000 * d * b))) := by gcongr
          _ = 5 * S₁ := by rw [hS₁, hL, hS]
      have hT1000 : 1000 ≤ T := by
        calc 1000 = 200 * 1 * 1 * 5 := by norm_num
          _ ≤ 200 * d * L * h_eff := by gcongr
          _ = T := hT.symm
      have h3d_Tb : 3 * d ≤ d * T * b := by
        calc 3 * d = d * 3 * 1 := by ring
          _ ≤ d * T * b := Nat.mul_le_mul (Nat.mul_le_mul_left d (by linarith only [hT1000])) hb1
      have h151_25 : 151 * d * T * b + 25 * T * b ≤ 176 * d * T * b := by
        have : 25 * T * b ≤ 25 * d * T * b := by
          calc 25 * T * b = 25 * 1 * T * b := by ring
            _ ≤ 25 * d * T * b := by gcongr
        linarith only [this]
      have h177_dTb : 177 * d * T * b ≤ 5 * S₁ * T * b := by
        calc 177 * d * T * b ≤ 180 * d * (T * b) := by linarith only [Nat.zero_le (d * T * b)]
          _ ≤ 5 * S₁ * (T * b) := Nat.mul_le_mul_right _ h180
          _ = 5 * S₁ * T * b := by ring
      have h3L_T : 3 * L * h_eff ≤ T := by
        calc 3 * L * h_eff ≤ 200 * 1 * L * h_eff := by gcongr; norm_num
          _ ≤ 200 * d * L * h_eff := by gcongr
          _ = T := hT.symm
      have h2 : 3 * L * S₁ * h_eff ≤ S₁ * T * b := by
        calc 3 * L * S₁ * h_eff = S₁ * (3 * L * h_eff) * 1 := by ring
          _ ≤ S₁ * T * b := by gcongr
      have h6dS_S₁ : 6 * d * S ≤ S₁ := by
        calc 6 * d * S ≤ 10 * (d * S) := by linarith only [Nat.zero_le (d * S)]
          _ = S₁ := by rw [hS₁, hL]
      have hLh_T : L * h_eff ≤ T := by
        calc L * h_eff = 1 * 1 * L * h_eff := by ring
          _ ≤ 200 * d * L * h_eff := by gcongr; norm_num
          _ = T := hT.symm
      have h3 : 6 * d * L * S * h_eff ≤ S₁ * T * b := by
        calc 6 * d * L * S * h_eff = (6 * d * S) * (L * h_eff) * 1 := by ring
          _ ≤ S₁ * T * b := by gcongr
      have hSTb0 : 0 ≤ S₁ * T * b := Nat.zero_le _
      linarith only [h3d_Tb, h151_25, h177_dTb, h2, h3, hSTb0]
    have hM_bd : 100 * b + 50 * T * b + 50 * K * b + 6 * L * S * h_eff + 5 * L * S * h_eff ≤
        10 * S₁ * T * b := by
      have hK_eq : K = 2 * T := hK
      have h250 : 250 ≤ S₁ := by
        calc 250 ≤ 10 * (1 * (1000 * 1 * 15)) := by norm_num
          _ ≤ 10 * (d * (1000 * d * b)) := by gcongr
          _ = S₁ := by rw [hS₁, hL, hS]
      have h100b : 100 * b + 150 * T * b ≤ S₁ * T * b := by
        have h100 : 100 * b ≤ 100 * T * b := by
          calc 100 * b = 100 * 1 * b := by ring
            _ ≤ 100 * T * b := by gcongr
        calc 100 * b + 150 * T * b ≤ 100 * T * b + 150 * T * b := by linarith only [h100]
          _ = 250 * (T * b) := by ring
          _ ≤ S₁ * (T * b) := Nat.mul_le_mul_right _ h250
          _ = S₁ * T * b := by ring
      have h11L_T : 11 * L * h_eff ≤ T := by
        calc 11 * L * h_eff ≤ 200 * 1 * L * h_eff := by gcongr; norm_num
          _ ≤ 200 * d * L * h_eff := by gcongr
          _ = T := hT.symm
      have h2 : 11 * L * S * h_eff ≤ S₁ * T * b := by
        calc 11 * L * S * h_eff = S * (11 * L * h_eff) * 1 := by ring
          _ ≤ S₁ * T * b := by gcongr
      have hKb : 50 * K * b = 100 * T * b := by rw [hK_eq]; ring
      have hSTb0 : 0 ≤ S₁ * T * b := Nat.zero_le _
      linarith only [hKb, h100b, h2, hSTb0]
    have h_tot : E_U + 25 * T * b +
        (100 * b + 50 * T * b + 50 * K * b + 6 * L * S * h_eff + 5 * L * S * h_eff) +
        80 * S₁ * T * b + 2 ≤ 300 * S₁ * T * b := by
      have h1 : 1 ≤ S₁ * T * b := Nat.mul_pos (Nat.mul_pos hS₁1 hT1) hb1
      linarith only [hEU_bd, hM_bd, h1]
    calc cofU * ((T.factorial : ℝ) * B_HS)
        = (cofU * (T.factorial : ℝ)) * M_quotS *
            (2 * (S : ℝ) * (2 : ℝ) ^ ((S + 2) * T) * (6 * (S₁ : ℝ)) ^ ((S + 2) * T)) *
            ‖Polynomial.aeval (Complex.exp 1) Q‖ := by dsimp only [B_HS, ε_S]; ring
      _ ≤ ((2 : ℝ) ^ E_U * (2 : ℝ) ^ (25 * T * b)) *
            (2 : ℝ) ^ (100 * b + 50 * T * b + 50 * K * b + 6 * L * S * h_eff + 5 * L * S * h_eff) *
            (2 : ℝ) ^ (80 * S₁ * T * b) * (1 / 2 : ℝ) ^ (300 * S₁ * T * b) := by
          gcongr
      _ = (2 : ℝ) ^ (E_U + 25 * T * b +
            (100 * b + 50 * T * b + 50 * K * b + 6 * L * S * h_eff + 5 * L * S * h_eff) +
            80 * S₁ * T * b) * (1 / 2 : ℝ) ^ (300 * S₁ * T * b) := by
          rw [← pow_add, ← pow_add, ← pow_add]
      _ ≤ (1 / 2 : ℝ) ^ 2 := two_pow_mul_half_pow_le h_tot
      _ = 1 / 4 := by norm_num
  have hcofU_nonneg : 0 ≤ cofU := by
    dsimp only [cofU]
    have := polyL2_nonneg (Q.map (Int.castRingHom ℂ)) Q.natDegree
    have := polyL2_nonneg (U.map (Int.castRingHom ℂ)) U.natDegree
    positivity
  have hsmall : cofQ * ‖Polynomial.aeval (Complex.exp 1) Q‖ +
      cofU * ‖Polynomial.aeval (Complex.exp 1) U‖ < 1 := by
    have hU_prod : cofU * ‖Polynomial.aeval (Complex.exp 1) U‖ ≤ 3 / 4 := by
      calc cofU * ‖Polynomial.aeval (Complex.exp 1) U‖
          ≤ cofU * ((T.factorial : ℝ) * (M_RS * (1 / 2 : ℝ) ^ (S * T) + B_HS)) :=
            mul_le_mul_of_nonneg_left hU_eval_le hcofU_nonneg
        _ = cofU * ((T.factorial : ℝ) * (M_RS * (1 / 2 : ℝ) ^ (S * T))) +
              cofU * ((T.factorial : ℝ) * B_HS) := by ring
        _ ≤ 1 / 2 + 1 / 4 := add_le_add hterm_nonQ hterm_Q2
        _ = 3 / 4 := by norm_num
    linarith only [hterm_Q1, hU_prod]
  exact two_poly_elimination_not_isCoprime hdeg_QU (Complex.exp 1) (by
    dsimp only [cofQ, cofU, W] at hsmall; exact hsmall) hcop

/-- Core algebraic contradiction engine for `irreducible_e_transcendence_measure`, taking opaque
`ℕ` parameters `d, H, b, h_eff` satisfying the power-of-2 domination inequalities. -/
theorem irreducible_e_transcendence_measure_core {Q : Polynomial ℤ}
    (hQ_deg : 1 ≤ Q.natDegree) (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ)))
    {d H b h_eff S L S₁ T K : ℕ}
    (hd_eq : d = Q.natDegree) (hH_eq : H = polyNorm Q)
    (hS : S = 1000 * d * b) (hL : L = d * S) (hS₁ : S₁ = 10 * L)
    (hT : T = 200 * d * L * h_eff) (hK : K = 2 * T)
    (hb15 : 15 ≤ b) (h_eff_ge5 : 5 ≤ h_eff)
    (hd_le_2b : d ≤ 2 ^ (2 * b)) (hh_le_2_3b : h_eff ≤ 2 ^ (3 * b))
    (hH2_le : H + 2 ≤ 2 ^ (2 * h_eff)) (hd_le_heff : d ≤ h_eff) :
    ((1 / 2 : ℝ) ^ (300 * S₁ * T * b)) ≤ ‖Polynomial.aeval (Complex.exp 1) Q‖ := by
  have hQ_ne : Q ≠ 0 := by intro h0; simp [h0] at hQ_deg
  have hd1 : 1 ≤ d := by omega
  have hH1 : 1 ≤ H := by rw [hH_eq]; exact one_le_polyNorm_of_ne_zero hQ_ne
  have hb1 : 1 ≤ b := by omega
  have hh_eff1 : 1 ≤ h_eff := by omega
  have hS1_pos : 1 ≤ S := Nat.succ_le_of_lt (by rw [hS]; positivity)
  have hL1 : 1 ≤ L := Nat.succ_le_of_lt (by rw [hL]; exact Nat.mul_pos hd1 hS1_pos)
  have hS₁1 : 1 ≤ S₁ := Nat.succ_le_of_lt (by rw [hS₁]; exact Nat.mul_pos (by decide) hL1)
  have hT1 : 1 ≤ T := Nat.succ_le_of_lt (by
    rw [hT]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hd1) hL1) hh_eff1)
  have hK1 : 1 ≤ K := Nat.succ_le_of_lt (by rw [hK]; exact Nat.mul_pos (by decide) hT1)
  have hKL_eq : K * L = 2 * d * S * T := by rw [hK, hL]; ring
  have hS₁T_eq : S₁ * T = 5 * (K * L) := by rw [hS₁, hK]; ring
  have hS_le_S₁ : S ≤ S₁ := by
    calc S = 1 * (1 * S) := by ring
      _ ≤ 10 * (d * S) := by gcongr; norm_num
      _ = S₁ := by rw [hS₁, hL]
  have h2H_le : 2 * H ≤ 2 ^ (3 * h_eff) := by
    calc 2 * H ≤ 2 * (H + 2) := by omega
      _ ≤ 2 * 2 ^ (2 * h_eff) := Nat.mul_le_mul_left 2 hH2_le
      _ = 2 ^ (2 * h_eff + 1) := (pow_succ' 2 (2 * h_eff)).symm
      _ ≤ 2 ^ (3 * h_eff) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h6H_le : 6 * H ≤ 2 ^ (5 * h_eff) := by
    calc 6 * H ≤ 8 * (H + 2) := by omega
      _ = 2 ^ 3 * (H + 2) := by norm_num
      _ ≤ 2 ^ 3 * 2 ^ (2 * h_eff) := Nat.mul_le_mul_left _ hH2_le
      _ = 2 ^ (2 * h_eff + 3) := (pow_add 2 3 (2 * h_eff)).symm.trans (by ring_nf)
      _ ≤ 2 ^ (5 * h_eff) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4KL2_le : 4 * K * L ^ 2 ≤ 2 ^ (25 * b) := by
    have hb_pow : b ≤ 2 ^ b := (Nat.lt_pow_self (by norm_num : 1 < 2)).le
    have hL_eq : L = 1000 * d ^ 2 * b := by rw [hL, hS]; ring
    have hK_eq : K = 400000 * d ^ 3 * b * h_eff := by
      rw [hK, hT, hL, hS]; ring
    have hprod_eq : 4 * K * L ^ 2 = 1600000000000 * d ^ 7 * b ^ 3 * h_eff := by
      rw [hK_eq, hL_eq]; ring
    have hconst : 1600000000000 ≤ 2 ^ 41 := by norm_num
    have hd7 : d ^ 7 ≤ 2 ^ (14 * b) := by
      calc d ^ 7 ≤ (2 ^ (2 * b)) ^ 7 := Nat.pow_le_pow_left hd_le_2b 7
        _ = 2 ^ (14 * b) := by rw [← pow_mul]; ring_nf
    have hb3 : b ^ 3 ≤ 2 ^ (3 * b) := by
      calc b ^ 3 ≤ (2 ^ b) ^ 3 := Nat.pow_le_pow_left hb_pow 3
        _ = 2 ^ (3 * b) := by rw [← pow_mul]; ring_nf
    rw [hprod_eq]
    calc 1600000000000 * d ^ 7 * b ^ 3 * h_eff
        ≤ 2 ^ 41 * 2 ^ (14 * b) * 2 ^ (3 * b) * 2 ^ (3 * b) := by
          gcongr
      _ = 2 ^ (41 + 14 * b + 3 * b + 3 * b) := by
          rw [← pow_add, ← pow_add, ← pow_add]
      _ ≤ 2 ^ (25 * b) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hKL_le : K * L ≤ 2 ^ (25 * b) := by
    have h1 : K * L ≤ 4 * K * L ^ 2 := by
      calc K * L = 1 * K * L * 1 := by ring
        _ ≤ 4 * K * L * L := by gcongr; norm_num
        _ = 4 * K * L ^ 2 := by ring
    exact h1.trans h4KL2_le
  have h4KL_le : 4 * K * L ≤ 2 ^ (25 * b) := by
    have h1 : 4 * K * L ≤ 4 * K * L ^ 2 := by
      calc 4 * K * L = 4 * K * L * 1 := by ring
        _ ≤ 4 * K * L * L := by gcongr
        _ = 4 * K * L ^ 2 := by ring
    exact h1.trans h4KL2_le
  have hS_le : S ≤ 2 ^ (25 * b) := by
    have h1 : S ≤ 4 * K * L ^ 2 := by
      calc S = 1 * 1 * (1 * S) * 1 := by ring
        _ ≤ 4 * K * (d * S) * L := by gcongr; norm_num
        _ = 4 * K * L ^ 2 := by rw [hL]; ring
    exact h1.trans h4KL2_le
  have hL_le : L ≤ 2 ^ (25 * b) := by
    have h1 : L ≤ 4 * K * L ^ 2 := by
      calc L = 1 * 1 * L * 1 := by ring
        _ ≤ 4 * K * L * L := by gcongr; norm_num
        _ = 4 * K * L ^ 2 := by ring
    exact h1.trans h4KL2_le
  have h16S₁_le : 16 * (S₁ + 1) ≤ 2 ^ (25 * b) := by
    have hK_ge : 2000 ≤ K := by
      calc 2000 = 2 * (200 * 1 * 1 * 5) := by norm_num
        _ ≤ 2 * (200 * d * L * h_eff) := by gcongr
        _ = K := by rw [hK, hT]
    have h1 : 16 * (S₁ + 1) ≤ 32 * S₁ := by omega
    have h2 : 32 * S₁ ≤ 4 * K * L ^ 2 := by
      calc 32 * S₁ = 320 * 1 * L := by rw [hS₁]; ring
        _ ≤ 4 * K * L * L := by gcongr; omega
        _ = 4 * K * L ^ 2 := by ring
    exact (h1.trans h2).trans h4KL2_le
  have hS₁_le : S₁ ≤ 2 ^ (25 * b) := le_trans (by omega) h16S₁_le
  have hLS₁_le : L * S₁ + 1 ≤ 2 ^ (25 * b) := by
    have hK_ge : 20 ≤ K := by
      calc 20 ≤ 2 * (200 * 1 * 1 * 5) := by norm_num
        _ ≤ 2 * (200 * d * L * h_eff) := by gcongr
        _ = K := by rw [hK, hT]
    have h1 : L * S₁ + 1 ≤ 2 * (L * S₁) := by
      have : 1 ≤ L * S₁ := Nat.succ_le_of_lt (Nat.mul_pos hL1 hS₁1)
      omega
    have h2 : 2 * (L * S₁) ≤ 4 * K * L ^ 2 := by
      calc 2 * (L * S₁) = 20 * 1 * L ^ 2 := by rw [hS₁]; ring
        _ ≤ 4 * K * L ^ 2 := by
          have h20 : 20 * 1 ≤ 4 * K := by omega
          exact Nat.mul_le_mul_right (L ^ 2) h20
    exact (h1.trans h2).trans h4KL2_le
  have hT_le : T ≤ 2 ^ (25 * b) := by
    have h1 : T ≤ 4 * K * L ^ 2 := by
      calc T = 1 * 1 * 1 ^ 2 * T := by ring
        _ ≤ 4 * 2 * L ^ 2 * T := by
          gcongr <;> norm_num
        _ = 4 * K * L ^ 2 := by rw [hK]; ring
    exact h1.trans h4KL2_le
  -- Construct nonzero integer coefficients `c` via `siegel_pigeonhole_int`.
  let B_mat : ℕ := (4 * K * L) ^ T * S ^ K * (2 * H) ^ (2 * L * S)
  have hBmat1 : 1 ≤ B_mat := Nat.succ_le_of_lt (by
    dsimp only [B_mat]
    exact Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by positivity)) (Nat.pow_pos hS1_pos))
      (Nat.pow_pos (by omega)))
  let Hc : ℕ := K * L * B_mat
  have hHc1 : 1 ≤ Hc := Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos hK1 hL1) hBmat1)
  let A_siegel : Fin T × Fin S × Fin d → Fin K × Fin L → ℤ :=
    fun ⟨t, s, j⟩ ⟨k, l⟩ =>
      derivCoeffInt t.1 k.1 s.1 l.1 * Q.leadingCoeff ^ (L * s.1 - l.1 * s.1) *
        (divRem Q (l.1 * s.1)).coeff j.1
  have hA_bound : ∀ i p, |A_siegel i p| ≤ (B_mat : ℤ) := by
    rintro ⟨t, s, j⟩ ⟨k, l⟩
    dsimp only [A_siegel]
    rw [Int.abs_eq_natAbs, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow]
    have h1 : (derivCoeffInt t.1 k.1 s.1 l.1).natAbs ≤ (4 * K * L) ^ T * S ^ K :=
      natAbs_derivCoeffInt_le t.2 k.2 s.2.le hS1_pos l.2 hK1 hL1 hT1
    have hlead : Q.leadingCoeff.natAbs ≤ H := by
      rw [hH_eq]; exact natAbs_coeff_le_polyNorm Q Q.natDegree
    have h2 : Q.leadingCoeff.natAbs ^ (L * s.1 - l.1 * s.1) ≤ H ^ (L * S) := by
      calc Q.leadingCoeff.natAbs ^ (L * s.1 - l.1 * s.1)
          ≤ H ^ (L * s.1 - l.1 * s.1) := Nat.pow_le_pow_left hlead _
        _ ≤ H ^ (L * S) := Nat.pow_le_pow_right hH1 ((Nat.sub_le _ _).trans
            (Nat.mul_le_mul_left L s.2.le))
    have h3 : ((divRem Q (l.1 * s.1)).coeff j.1).natAbs ≤ (2 * H) ^ (L * S) := by
      rw [hH_eq]
      calc ((divRem Q (l.1 * s.1)).coeff j.1).natAbs
          ≤ (2 * polyNorm Q) ^ (l.1 * s.1) := natAbs_coeff_divRem_le Q hQ_ne (l.1 * s.1) j.1
        _ ≤ (2 * polyNorm Q) ^ (L * S) := Nat.pow_le_pow_right (by rw [← hH_eq]; omega)
            (Nat.mul_le_mul l.2.le s.2.le)
    have hnat : (derivCoeffInt t.1 k.1 s.1 l.1).natAbs *
        Q.leadingCoeff.natAbs ^ (L * s.1 - l.1 * s.1) *
        ((divRem Q (l.1 * s.1)).coeff j.1).natAbs ≤ B_mat := by
      calc (derivCoeffInt t.1 k.1 s.1 l.1).natAbs *
            Q.leadingCoeff.natAbs ^ (L * s.1 - l.1 * s.1) *
            ((divRem Q (l.1 * s.1)).coeff j.1).natAbs
          ≤ ((4 * K * L) ^ T * S ^ K) * H ^ (L * S) * (2 * H) ^ (L * S) := by gcongr
        _ ≤ ((4 * K * L) ^ T * S ^ K) * (2 * H) ^ (L * S) * (2 * H) ^ (L * S) := by
            gcongr; omega
        _ = B_mat := by
            dsimp only [B_mat]
            rw [mul_assoc, ← pow_add, show L * S + L * S = 2 * L * S by ring]
    exact_mod_cast hnat
  have hcard :
      (Fintype.card (Fin K × Fin L) * B_mat * Hc + 1) ^ Fintype.card (Fin T × Fin S × Fin d) <
        (Hc + 1) ^ Fintype.card (Fin K × Fin L) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    have hM_pos : 0 < T * (S * d) := Nat.mul_pos hT1 (Nat.mul_pos hS1_pos hd1)
    have h2M : 2 * (T * (S * d)) = K * L := by rw [hKL_eq]; ring
    have hbase : K * L * B_mat * Hc + 1 < (Hc + 1) ^ 2 := by
      calc K * L * B_mat * Hc + 1 = Hc * Hc + 1 := rfl
        _ < Hc * Hc + 2 * Hc + 1 := by omega
        _ = (Hc + 1) ^ 2 := by ring
    calc (K * L * B_mat * Hc + 1) ^ (T * (S * d))
        < ((Hc + 1) ^ 2) ^ (T * (S * d)) := Nat.pow_lt_pow_left hbase hM_pos.ne'
      _ = (Hc + 1) ^ (K * L) := by rw [← pow_mul, h2M]
  obtain ⟨c, hc_ne_exists, hc_abs_le, hA_zero⟩ := siegel_pigeonhole_int A_siegel B_mat Hc hA_bound hcard
  have hc_ne : ∃ p, c p ≠ 0 := hc_ne_exists
  have hc_bound : ∀ p, (c p).natAbs ≤ Hc := fun p => by
    have := hc_abs_le p
    rw [Int.abs_eq_natAbs] at this
    exact_mod_cast this
  have hrem_S : ∀ t < T, ∀ s < S, fullRem Q c t s = 0 := by
    intro t ht s hs
    refine fullRem_eq_zero_of_forall_fullRemCoeff_zero Q hQ_deg c t s fun j => ?_
    have hz := hA_zero (⟨t, ht⟩, ⟨s, hs⟩, ⟨j.1, by rw [hd_eq]; exact j.2⟩)
    have heq : ∑ p : Fin K × Fin L,
          A_siegel (⟨t, ht⟩, ⟨s, hs⟩, ⟨j.1, by rw [hd_eq]; exact j.2⟩) p * c p =
        fullRemCoeff Q c t s j.1 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      unfold fullRemCoeff
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
      dsimp only [A_siegel]
      ring
    rwa [heq] at hz
  -- Power-of-2 upper bound on `K * L * Hc`.
  have hKLHc_2pow : ((K * L * Hc : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (50 * b + 25 * T * b + 25 * K * b + 6 * L * S * h_eff) := by
    have hnat : K * L * Hc ≤ 2 ^ (50 * b + 25 * T * b + 25 * K * b + 6 * L * S * h_eff) := by
      calc K * L * Hc = (K * L) ^ 2 * (4 * K * L) ^ T * S ^ K * (2 * H) ^ (2 * L * S) := by
            dsimp only [Hc, B_mat]; ring
        _ ≤ (2 ^ (25 * b)) ^ 2 * (2 ^ (25 * b)) ^ T * (2 ^ (25 * b)) ^ K *
              (2 ^ (3 * h_eff)) ^ (2 * L * S) := by gcongr
        _ = 2 ^ (50 * b + 25 * T * b + 25 * K * b + 6 * L * S * h_eff) := by
            rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
            congr 1; ring
    exact_mod_cast hnat
  -- Helper bound for `M_quot` at a general radius `S_bd ≥ 1`.
  have hMquot_bound : ∀ {S_bd : ℕ}, S_bd ≤ 2 ^ (25 * b) → L * S_bd + 1 ≤ 2 ^ (25 * b) →
      1 ≤ S_bd →
      ((K * L * Hc : ℕ) : ℝ) * ((4 * K * L : ℕ) : ℝ) ^ T * (S_bd : ℝ) ^ K *
          (((L * S_bd + 1) ^ 2 : ℕ) : ℝ) * (6 * (H : ℝ)) ^ (L * S_bd) ≤
        (2 : ℝ) ^ (100 * b + 50 * T * b + 50 * K * b + 6 * L * S * h_eff + 5 * L * S_bd * h_eff) := by
    intro S_bd hSbd hLSbd _
    have h4KL_R : ((4 * K * L : ℕ) : ℝ) ^ T ≤ (2 : ℝ) ^ (25 * T * b) := by
      exact_mod_cast (Nat.pow_le_pow_left h4KL_le T).trans_eq (by rw [← pow_mul]; ring_nf)
    have hSbd_R : (S_bd : ℝ) ^ K ≤ (2 : ℝ) ^ (25 * K * b) := by
      exact_mod_cast (Nat.pow_le_pow_left hSbd K).trans_eq (by rw [← pow_mul]; ring_nf)
    have hLSbd_R : (((L * S_bd + 1) ^ 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (50 * b) := by
      exact_mod_cast (Nat.pow_le_pow_left hLSbd 2).trans_eq (by rw [← pow_mul]; ring_nf)
    have h6H_R : (6 * (H : ℝ)) ^ (L * S_bd) ≤ (2 : ℝ) ^ (5 * L * S_bd * h_eff) := by
      exact_mod_cast (Nat.pow_le_pow_left h6H_le (L * S_bd)).trans_eq (by rw [← pow_mul]; ring_nf)
    calc ((K * L * Hc : ℕ) : ℝ) * ((4 * K * L : ℕ) : ℝ) ^ T * (S_bd : ℝ) ^ K *
            (((L * S_bd + 1) ^ 2 : ℕ) : ℝ) * (6 * (H : ℝ)) ^ (L * S_bd)
        ≤ (2 : ℝ) ^ (50 * b + 25 * T * b + 25 * K * b + 6 * L * S * h_eff) *
            (2 : ℝ) ^ (25 * T * b) * (2 : ℝ) ^ (25 * K * b) * (2 : ℝ) ^ (50 * b) *
            (2 : ℝ) ^ (5 * L * S_bd * h_eff) := by gcongr
      _ = (2 : ℝ) ^ (100 * b + 50 * T * b + 50 * K * b + 6 * L * S * h_eff +
            5 * L * S_bd * h_eff) := by
          rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
          congr 1; ring
  generalize hHc_def : Hc = Hc₀ at hc_bound hKLHc_2pow hMquot_bound
  clear hHc_def hA_zero hc_abs_le hc_ne_exists hcard hA_bound A_siegel hHc1 Hc hBmat1 B_mat
  -- Main proof by contradiction.
  by_contra hQ_small
  push Not at hQ_small
  have hQ_le : ‖Polynomial.aeval (Complex.exp 1) Q‖ ≤ (1 / 2 : ℝ) ^ (300 * S₁ * T * b) :=
    hQ_small.le
  by_cases hCase2 : ∀ t < T, ∀ s < S₁, fullRem Q c t s = 0
  · -- **CASE 2:** All `fullRem` vanish on `S₁ × T`.
    have hS₁_ge1 : (1 : ℝ) ≤ (S₁ : ℝ) := by exact_mod_cast hS₁1
    obtain ⟨zStar, hzStar_mem, hzStar_max, hannih⟩ :=
      diffList_annihilator_lower_bound hK1 hL1 hS₁_ge1 c hc_ne
    let U_max : ℝ := ‖auxExpFun c zStar‖
    let annih : ℝ := (2 * (L : ℝ)) ^ (K * L) * ((K * L).factorial : ℝ)
    have hU_nonneg : 0 ≤ U_max := norm_nonneg _
    have hannih_nonneg : 0 ≤ annih := by positivity
    -- Turán–Tijdeman growth bound from `closedBall 0 S₁` to `sphere 0 (5 * S₁)`.
    let M_R1 : ℝ := U_max * (5 : ℝ) ^ (K * L) * Real.exp (6 * (S₁ : ℝ) * (L : ℝ))
    have hMR1_nonneg : 0 ≤ M_R1 := by dsimp only [M_R1]; positivity
    have hMR1_circle : ∀ w : ℂ, ‖w‖ = 5 * (S₁ : ℝ) → ‖auxExpFun c w‖ ≤ M_R1 := by
      intro w hw
      let ω_op : Fin L → ℂ := fun l => (l.1 : ℂ)
      let d_op : Fin L → ℕ := fun _ => K - 1
      let lam_op : ℕ → ℂ := fun i => (expPolyOpList ω_op d_op).getD i 0
      have hode : diffOp lam_op (K * L) (auxExpFun c) = 0 := by
        rw [mul_comm K L]
        exact diffOp_auxExpFun_eq_zero hK1 c
      have hlam_norm : ∀ i < K * L, ‖lam_op i‖ ≤ (L : ℝ) := by
        intro i _
        exact norm_getD_expPolyOpList_le ω_op d_op (Nat.cast_nonneg L)
          (fun j => by rw [Complex.norm_natCast]; exact_mod_cast j.2.le) i
      have hsphereS₁ : ∀ z ∈ Metric.sphere (0 : ℂ) (S₁ : ℝ), ‖auxExpFun c z‖ ≤ U_max :=
        fun z hz => hzStar_max z (Metric.sphere_subset_closedBall hz)
      exact turan_tijdeman_growth_bound (differentiable_auxExpFun c) hode
        (Nat.cast_nonneg L) (zero_lt_one.trans_le hS₁_ge1) hU_nonneg hlam_norm hsphereS₁
        hw.le
    -- Derivative bound on `S₁ × T`.
    let M_quot2 : ℝ := ((K * L * Hc₀ : ℕ) : ℝ) * ((4 * K * L : ℕ) : ℝ) ^ T * (S₁ : ℝ) ^ K *
      (((L * S₁ + 1) ^ 2 : ℕ) : ℝ) * (6 * (H : ℝ)) ^ (L * S₁)
    have hMquot2_nonneg : 0 ≤ M_quot2 := by dsimp only [M_quot2]; positivity
    let ε₂ : ℝ := M_quot2 * ‖Polynomial.aeval (Complex.exp 1) Q‖
    have hε₂_nonneg : 0 ≤ ε₂ := by dsimp only [ε₂]; positivity
    have hderiv2 : ∀ s < S₁, ∀ t < T, ‖iteratedDeriv t (auxExpFun c) (s : ℂ)‖ ≤ ε₂ := by
      intro s hs t ht
      have h1 := norm_iteratedDeriv_auxExpFun_le_of_fullRem_zero hQ_ne c (hCase2 t ht s hs)
      have h2 := norm_aeval_exp1_fullQuot_le hQ_ne c hc_bound ht hs.le hS₁1 hK1 hL1 hT1
      rw [← hH_eq] at h2
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    have hzStar_norm : ‖zStar‖ ≤ (S₁ : ℝ) := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hzStar_mem
    have hsch2 := approx_schwarz_interpolation_bound_mult (differentiable_auxExpFun c) hS₁1 hT1
      le_rfl hMR1_nonneg hε₂_nonneg hderiv2 hMR1_circle hzStar_norm
    -- Show `M_R1 * (1 / 2) ^ (S₁ * T) ≤ (1 / 2) * U_max`.
    have hdelta : M_R1 * (1 / 2 : ℝ) ^ (S₁ * T) ≤ (1 / 2 : ℝ) * U_max := by
      have h5pow : (5 : ℝ) ^ (K * L) ≤ (2 : ℝ) ^ (3 * (K * L)) := by
        calc (5 : ℝ) ^ (K * L) ≤ ((2 : ℝ) ^ 3) ^ (K * L) :=
              pow_le_pow_left₀ (by norm_num) (by norm_num) _
          _ = (2 : ℝ) ^ (3 * (K * L)) := by rw [← pow_mul]
      have hexp6 : Real.exp (6 * (S₁ : ℝ) * (L : ℝ)) ≤ (2 : ℝ) ^ (K * L) := by
        have hnat_exp : 12 * S₁ * L ≤ K * L := by
          have hT_ge : 1000 * L ≤ T := by
            calc 1000 * L = 200 * 1 * L * 5 := by ring
              _ ≤ 200 * d * L * h_eff := by gcongr
              _ = T := hT.symm
          calc 12 * S₁ * L = 120 * L * L := by rw [hS₁]; ring
            _ ≤ 2000 * L * L := by gcongr; norm_num
            _ = 2 * (1000 * L) * L := by ring
            _ ≤ 2 * T * L := by gcongr
            _ = K * L := by rw [hK]
        have hx : 6 * (S₁ : ℝ) * (L : ℝ) = ((6 * S₁ * L : ℕ) : ℝ) := by push_cast; ring
        rw [hx]
        calc Real.exp ((6 * S₁ * L : ℕ) : ℝ)
            ≤ (2 : ℝ) ^ (2 * (6 * S₁ * L)) := exp_nat_le_two_pow _
          _ = (2 : ℝ) ^ (12 * S₁ * L) := by ring_nf
          _ ≤ (2 : ℝ) ^ (K * L) := pow_le_pow_right₀ (by norm_num) hnat_exp
      have h21 : (5 : ℝ) ^ (K * L) * Real.exp (6 * (S₁ : ℝ) * (L : ℝ)) *
          (1 / 2 : ℝ) ^ (S₁ * T) ≤ 1 / 2 := by
        calc (5 : ℝ) ^ (K * L) * Real.exp (6 * (S₁ : ℝ) * (L : ℝ)) * (1 / 2 : ℝ) ^ (S₁ * T)
            ≤ (2 : ℝ) ^ (3 * (K * L)) * (2 : ℝ) ^ (K * L) * (1 / 2 : ℝ) ^ (S₁ * T) := by gcongr
          _ = (2 : ℝ) ^ (4 * (K * L)) * (1 / 2 : ℝ) ^ (S₁ * T) := by
              rw [← pow_add]; congr 1; ring
          _ ≤ (1 / 2 : ℝ) ^ 1 := by
              refine two_pow_mul_half_pow_le ?_
              have h1 : 1 ≤ K * L := Nat.mul_pos hK1 hL1
              omega
          _ = 1 / 2 := pow_one _
      calc M_R1 * (1 / 2 : ℝ) ^ (S₁ * T)
          = U_max * ((5 : ℝ) ^ (K * L) * Real.exp (6 * (S₁ : ℝ) * (L : ℝ)) *
              (1 / 2 : ℝ) ^ (S₁ * T)) := by dsimp only [M_R1]; ring
        _ ≤ U_max * (1 / 2) := mul_le_mul_of_nonneg_left h21 hU_nonneg
        _ = (1 / 2 : ℝ) * U_max := by ring
    let B_H2 : ℝ := 2 * ε₂ * (S₁ : ℝ) * (2 : ℝ) ^ ((S₁ + 2) * T) *
      (6 * (S₁ : ℝ)) ^ ((S₁ + 2) * T)
    have hU_le : U_max ≤ 2 * B_H2 := by
      have h1 : U_max ≤ (1 / 2 : ℝ) * U_max + B_H2 := by linarith only [hsch2, hdelta]
      linarith only [h1]
    have hannih_2pow : 2 * annih ≤ (2 : ℝ) ^ (25 * b * K * L + 1) := by
      have hfact : (K * L).factorial ≤ (K * L) ^ (K * L) := factorial_le_pow_self (K * L)
      have hnat : 2 * (2 * L) ^ (K * L) * (K * L).factorial ≤ 2 ^ (25 * b * K * L + 1) := by
        have hmul_le : 2 * L * (K * L) ≤ 4 * K * L ^ 2 := by
          calc 2 * L * (K * L) = 2 * K * L ^ 2 := by ring
            _ ≤ 4 * K * L ^ 2 := by gcongr; norm_num
        calc 2 * (2 * L) ^ (K * L) * (K * L).factorial
            ≤ 2 * (2 * L) ^ (K * L) * (K * L) ^ (K * L) := by gcongr
          _ = 2 * (2 * L * (K * L)) ^ (K * L) := by rw [mul_assoc, ← mul_pow]
          _ ≤ 2 * (4 * K * L ^ 2) ^ (K * L) := by gcongr
          _ ≤ 2 * (2 ^ (25 * b)) ^ (K * L) := by gcongr
          _ = 2 ^ (25 * b * K * L + 1) := by
              rw [← pow_mul, ← pow_succ', ← mul_assoc]
      calc 2 * annih = ((2 * (2 * L) ^ (K * L) * (K * L).factorial : ℕ) : ℝ) := by
            dsimp only [annih]; push_cast; ring
        _ ≤ (2 : ℝ) ^ (25 * b * K * L + 1) := by exact_mod_cast hnat
    have hMquot2_2pow : M_quot2 ≤
        (2 : ℝ) ^ (100 * b + 50 * T * b + 50 * K * b + 6 * L * S * h_eff + 5 * L * S₁ * h_eff) :=
      hMquot_bound hS₁_le hLS₁_le hS₁1
    have hBH2_overQ_2pow : 2 * (S₁ : ℝ) * (2 : ℝ) ^ ((S₁ + 2) * T) *
        (6 * (S₁ : ℝ)) ^ ((S₁ + 2) * T) ≤ (2 : ℝ) ^ (80 * S₁ * T * b) := by
      have hnat : 2 * S₁ * 2 ^ ((S₁ + 2) * T) * (6 * S₁) ^ ((S₁ + 2) * T) ≤
          2 ^ (80 * S₁ * T * b) := by
        have h12S₁ : 12 * S₁ ≤ 2 ^ (25 * b) := le_trans (by omega) h16S₁_le
        have h2S₁ : 2 * S₁ ≤ 2 ^ (25 * b) := le_trans (by omega) h16S₁_le
        have hS₁2 : (S₁ + 2) * T ≤ 3 * S₁ * T := by
          calc (S₁ + 2) * T ≤ (S₁ + 2 * S₁) * T := by gcongr; omega
            _ = 3 * S₁ * T := by ring
        have hST_5 : 5 ≤ S₁ * T := by
          calc 5 = 5 * (1 * 1) := by ring
            _ ≤ 5 * (K * L) := by gcongr
            _ = S₁ * T := hS₁T_eq.symm
        calc 2 * S₁ * 2 ^ ((S₁ + 2) * T) * (6 * S₁) ^ ((S₁ + 2) * T)
            = 2 * S₁ * (2 ^ ((S₁ + 2) * T) * (6 * S₁) ^ ((S₁ + 2) * T)) := by ring
          _ = 2 * S₁ * (2 * (6 * S₁)) ^ ((S₁ + 2) * T) := by rw [← mul_pow]
          _ = 2 * S₁ * (12 * S₁) ^ ((S₁ + 2) * T) := by congr 2; ring
          _ ≤ 2 ^ (25 * b) * (2 ^ (25 * b)) ^ (3 * S₁ * T) := by
              refine Nat.mul_le_mul h2S₁ ?_
              exact (Nat.pow_le_pow_left h12S₁ _).trans
                (Nat.pow_le_pow_right (by norm_num) hS₁2)
          _ = 2 ^ (25 * b + 75 * S₁ * T * b) := by
              rw [← pow_mul, ← pow_add]; congr 1; ring
          _ ≤ 2 ^ (80 * S₁ * T * b) := by
              refine Nat.pow_le_pow_right (by norm_num) ?_
              have h25 : 25 * b ≤ 5 * (S₁ * T) * b := by
                calc 25 * b = 5 * 5 * b := by ring
                  _ ≤ 5 * (S₁ * T) * b := by gcongr
              calc 25 * b + 75 * S₁ * T * b ≤ 5 * (S₁ * T) * b + 75 * S₁ * T * b := by gcongr
                _ = 80 * S₁ * T * b := by ring
      exact_mod_cast hnat
    have h2annihBH2_le : 2 * annih * B_H2 < 1 := by
      have hB_eq : 2 * annih * B_H2 =
          (2 * annih) * M_quot2 * (2 * (S₁ : ℝ) * (2 : ℝ) ^ ((S₁ + 2) * T) *
            (6 * (S₁ : ℝ)) ^ ((S₁ + 2) * T)) * ‖Polynomial.aeval (Complex.exp 1) Q‖ := by
        dsimp only [B_H2, ε₂]; ring
      have hexp_sum : 25 * b * K * L + 1 +
          (100 * b + 50 * T * b + 50 * K * b + 6 * L * S * h_eff + 5 * L * S₁ * h_eff) +
          80 * S₁ * T * b + 2 ≤ 300 * S₁ * T * b := by
        have h1 : 25 * b * K * L = 5 * S₁ * T * b := by
          rw [show 5 * S₁ * T * b = 5 * (S₁ * T) * b by ring, hS₁T_eq]; ring
        have h2 : 50 * T * b + 50 * K * b = 150 * T * b := by rw [hK]; ring
        have hS₁_150 : 150 ≤ S₁ := by
          calc 150 ≤ 10 * (1 * (1000 * 1 * 15)) := by norm_num
            _ ≤ 10 * (d * (1000 * d * b)) := by gcongr
            _ = S₁ := by rw [hS₁, hL, hS]
        have h3 : 150 * T * b ≤ S₁ * T * b :=
          Nat.mul_le_mul_right b (Nat.mul_le_mul_right T hS₁_150)
        have h6L_T : 6 * L * h_eff ≤ T := by
          calc 6 * L * h_eff ≤ 200 * 1 * L * h_eff := by gcongr; norm_num
            _ ≤ 200 * d * L * h_eff := by gcongr
            _ = T := hT.symm
        have h4 : 6 * L * S * h_eff ≤ S₁ * T * b := by
          calc 6 * L * S * h_eff = S * (6 * L * h_eff) * 1 := by ring
            _ ≤ S₁ * T * b := Nat.mul_le_mul (Nat.mul_le_mul hS_le_S₁ h6L_T) hb1
        have h5 : 5 * L * S₁ * h_eff ≤ S₁ * T * b := by
          calc 5 * L * S₁ * h_eff ≤ 6 * L * S₁ * h_eff := by gcongr; norm_num
            _ = S₁ * (6 * L * h_eff) * 1 := by ring
            _ ≤ S₁ * T * b := Nat.mul_le_mul (Nat.mul_le_mul le_rfl h6L_T) hb1
        have hS₁T_103 : 103 ≤ S₁ * T :=
          (by norm_num : 103 ≤ 150).trans (hS₁_150.trans (Nat.le_mul_of_pos_right S₁ hT1))
        have h6 : 1 + 100 * b + 2 ≤ S₁ * T * b := by
          have h3b : 3 ≤ 3 * b := Nat.le_mul_of_pos_right 3 hb1
          calc 1 + 100 * b + 2 = 3 + 100 * b := by ring
            _ ≤ 3 * b + 100 * b := Nat.add_le_add_right h3b _
            _ = 103 * b := by ring
            _ ≤ S₁ * T * b := Nat.mul_le_mul_right b hS₁T_103
        have hS₁Tb_nn : 0 ≤ S₁ * T * b := Nat.zero_le _
        linarith only [h1, h2, h3, h4, h5, h6, hS₁Tb_nn]
      calc 2 * annih * B_H2
          = (2 * annih) * M_quot2 * (2 * (S₁ : ℝ) * (2 : ℝ) ^ ((S₁ + 2) * T) *
              (6 * (S₁ : ℝ)) ^ ((S₁ + 2) * T)) * ‖Polynomial.aeval (Complex.exp 1) Q‖ := hB_eq
        _ ≤ (2 : ℝ) ^ (25 * b * K * L + 1) *
              (2 : ℝ) ^ (100 * b + 50 * T * b + 50 * K * b + 6 * L * S * h_eff + 5 * L * S₁ * h_eff) *
              (2 : ℝ) ^ (80 * S₁ * T * b) * (1 / 2 : ℝ) ^ (300 * S₁ * T * b) := by
            gcongr
        _ = (2 : ℝ) ^ (25 * b * K * L + 1 +
              (100 * b + 50 * T * b + 50 * K * b + 6 * L * S * h_eff + 5 * L * S₁ * h_eff) +
              80 * S₁ * T * b) * (1 / 2 : ℝ) ^ (300 * S₁ * T * b) := by
            simp only [← pow_add]
        _ ≤ (1 / 2 : ℝ) ^ 2 := two_pow_mul_half_pow_le hexp_sum
        _ < 1 := by norm_num
    have hcontra : 1 ≤ 2 * annih * B_H2 := by
      calc (1 : ℝ) ≤ annih * U_max := hannih
        _ ≤ annih * (2 * B_H2) := mul_le_mul_of_nonneg_left hU_le hannih_nonneg
        _ = 2 * annih * B_H2 := by ring
    linarith only [hcontra, h2annihBH2_le]
  · -- **CASE 1:** `∃ t₀ < T, s₀ < S₁` with `fullRem Q c t₀ s₀ ≠ 0`.
    exact irreducible_e_transcendence_measure_case1 hQ_deg hQ_irr hd_eq hH_eq hS hL hS₁ hT hK
      hb15 h_eff_ge5 hH2_le hd_le_heff hQ_ne hd1 hb1 hh_eff1 hS1_pos hL1 hS₁1 hT1 hK1
      hS₁T_eq hS_le_S₁ h4KL_le hS_le h16S₁_le hS₁_le hLS₁_le hT_le c hc_bound hrem_S
      hKLHc_2pow hMquot_bound hQ_le hCase2
/-- Irreducible zero-threshold effective transcendence measure for `e = Complex.exp 1` in binary
power form `(1 / 2) ^ (300 * S₁ * T * b) ≤ ‖Q(e)‖`, proved purely over `ℤ[X]` via Siegel's
lemma, `approx_schwarz_interpolation_bound_mult`, `turan_tijdeman_growth_bound`, and resultant
elimination. -/
theorem irreducible_e_transcendence_measure_two_pow {Q : Polynomial ℤ}
    (hQ_deg : 1 ≤ Q.natDegree) (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ))) :
    let d : ℕ := Q.natDegree
    let H : ℕ := polyNorm Q
    let B : ℝ := Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)
    let b : ℕ := Nat.ceil B + 10
    let h_eff : ℕ := Nat.ceil (Real.log ((H : ℝ) + 2) + (d : ℝ)) + 2
    let S : ℕ := 1000 * d * b
    let L : ℕ := d * S
    let S₁ : ℕ := 10 * L
    let T : ℕ := 200 * d * L * h_eff
    ((1 / 2 : ℝ) ^ (300 * S₁ * T * b)) ≤ ‖Polynomial.aeval (Complex.exp 1) Q‖ := by
  intro d H B b h_eff
  have hQ_ne : Q ≠ 0 := by intro h0; simp [h0] at hQ_deg
  have hH1 : 1 ≤ H := one_le_polyNorm_of_ne_zero hQ_ne
  have hd1 : 1 ≤ d := hQ_deg
  have hlogH2_gt1 : 1 < Real.log ((H : ℝ) + 2) := by
    have he3 : Real.exp 1 < (H : ℝ) + 2 := by
      have hH_real : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
      linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) he3
  have hB_gt4 : 4 < B := by
    have hexp4 : Real.exp 4 < (d : ℝ) * Real.log ((H : ℝ) + 2) + 100 := by
      have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have hpow : (Real.exp 1) ^ 4 < (3 : ℝ) ^ 4 :=
        pow_lt_pow_left₀ he3 (Real.exp_pos 1).le (by norm_num)
      have hprod : 0 ≤ (d : ℝ) * Real.log ((H : ℝ) + 2) := by positivity
      linarith [show (3 : ℝ) ^ 4 = 81 by norm_num]
    rw [← Real.log_exp 4]
    exact Real.log_lt_log (Real.exp_pos 4) hexp4
  have hceilB_ge5 : 5 ≤ Nat.ceil B := by
    by_contra hlt
    have h4 : (Nat.ceil B : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ (not_le.mp hlt)
    linarith [Nat.le_ceil B]
  have hb15 : 15 ≤ b := by dsimp only [b]; omega
  have h_eff_ge5 : 5 ≤ h_eff := by
    have hsum_gt2 : (2 : ℝ) < Real.log ((H : ℝ) + 2) + (d : ℝ) := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      linarith
    have hceil3 : 3 ≤ Nat.ceil (Real.log ((H : ℝ) + 2) + (d : ℝ)) := by
      by_contra hlt
      have h2 : (Nat.ceil (Real.log ((H : ℝ) + 2) + (d : ℝ)) : ℝ) ≤ 2 := by
        exact_mod_cast Nat.le_of_lt_succ (not_le.mp hlt)
      linarith [Nat.le_ceil (Real.log ((H : ℝ) + 2) + (d : ℝ))]
    dsimp only [h_eff]; omega
  have hb_ge_B : B ≤ (b : ℝ) :=
    (Nat.le_ceil B).trans (by exact_mod_cast (by dsimp only [b]; omega : Nat.ceil B ≤ b))
  have hd_le_2b : d ≤ 2 ^ (2 * b) := by
    have h1 : (d : ℝ) ≤ Real.exp B := by
      rw [Real.exp_log (by positivity)]
      have : (d : ℝ) ≤ (d : ℝ) * Real.log ((H : ℝ) + 2) :=
        le_mul_of_one_le_right (Nat.cast_nonneg d) hlogH2_gt1.le
      linarith
    exact_mod_cast h1.trans ((Real.exp_le_exp.mpr hb_ge_B).trans (exp_nat_le_two_pow b))
  have hh_le_2_3b : h_eff ≤ 2 ^ (3 * b) := by
    have hsum_le : Real.log ((H : ℝ) + 2) + (d : ℝ) ≤ 2 * ((d : ℝ) * Real.log ((H : ℝ) + 2)) := by
      have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have h1 : Real.log ((H : ℝ) + 2) ≤ (d : ℝ) * Real.log ((H : ℝ) + 2) :=
        le_mul_of_one_le_left (by linarith) hd_r
      have h2 : (d : ℝ) ≤ (d : ℝ) * Real.log ((H : ℝ) + 2) :=
        le_mul_of_one_le_right (Nat.cast_nonneg d) hlogH2_gt1.le
      linarith
    have h_eff_real : (h_eff : ℝ) < Real.log ((H : ℝ) + 2) + (d : ℝ) + 3 := by
      have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.log ((H : ℝ) + 2) + (d : ℝ))
      dsimp only [h_eff]; push_cast; linarith
    have h1 : (h_eff : ℝ) ≤ 2 * Real.exp B := by
      rw [Real.exp_log (by positivity)]
      linarith
    have h3 : (h_eff : ℝ) ≤ (2 : ℝ) * (2 : ℝ) ^ (2 * b) := by
      calc (h_eff : ℝ) ≤ 2 * Real.exp B := h1
        _ ≤ 2 * Real.exp (b : ℝ) := by gcongr
        _ ≤ 2 * (2 : ℝ) ^ (2 * b) := by gcongr; exact exp_nat_le_two_pow b
    have h4 : (2 : ℝ) * (2 : ℝ) ^ (2 * b) ≤ (2 : ℝ) ^ (3 * b) := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    exact_mod_cast h3.trans h4
  have hH2_le : H + 2 ≤ 2 ^ (2 * h_eff) := by
    have hlog_le : Real.log ((H : ℝ) + 2) ≤ (h_eff : ℝ) := by
      have hle_sum : Real.log ((H : ℝ) + 2) ≤ Real.log ((H : ℝ) + 2) + (d : ℝ) :=
        le_add_of_nonneg_right (Nat.cast_nonneg d)
      have hceil := Nat.le_ceil (Real.log ((H : ℝ) + 2) + (d : ℝ))
      have hceil_le : Nat.ceil (Real.log ((H : ℝ) + 2) + (d : ℝ)) ≤ h_eff := Nat.le_add_right _ 2
      have hhe : (Nat.ceil (Real.log ((H : ℝ) + 2) + (d : ℝ)) : ℝ) ≤ (h_eff : ℝ) :=
        Nat.cast_le.mpr hceil_le
      linarith
    have h1 : (H : ℝ) + 2 ≤ (2 : ℝ) ^ (2 * h_eff) := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < (H : ℝ) + 2)]
      exact exp_real_le_two_pow hlog_le
    exact_mod_cast h1
  have hd_le_heff : d ≤ h_eff := by
    have hle_sum : (d : ℝ) ≤ Real.log ((H : ℝ) + 2) + (d : ℝ) := by linarith
    have hceil := Nat.le_ceil (Real.log ((H : ℝ) + 2) + (d : ℝ))
    have hceil_le : Nat.ceil (Real.log ((H : ℝ) + 2) + (d : ℝ)) ≤ h_eff := Nat.le_add_right _ 2
    have hhe : (Nat.ceil (Real.log ((H : ℝ) + 2) + (d : ℝ)) : ℝ) ≤ (h_eff : ℝ) :=
      Nat.cast_le.mpr hceil_le
    exact_mod_cast hle_sum.trans (hceil.trans hhe)
  exact irreducible_e_transcendence_measure_core (K := 2 * (200 * d * (d * (1000 * d * b)) * h_eff))
    hQ_deg hQ_irr rfl rfl rfl rfl rfl rfl rfl hb15 h_eff_ge5
    hd_le_2b hh_le_2_3b hH2_le hd_le_heff

theorem irreducible_e_transcendence_measure {Q : Polynomial ℤ}
    (hQ_deg : 1 ≤ Q.natDegree) (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ))) :
    let d : ℕ := Q.natDegree
    let H : ℕ := polyNorm Q
    let B : ℝ := Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)
    let b : ℕ := Nat.ceil B + 10
    let h_eff : ℕ := Nat.ceil (Real.log ((H : ℝ) + 2) + (d : ℝ)) + 2
    Real.exp (-6 * 10 ^ 11 * (d : ℝ) ^ 5 * (b : ℝ) ^ 3 * (h_eff : ℝ)) ≤
      ‖Polynomial.aeval (Complex.exp 1) Q‖ := by
  intro d H B b h_eff
  let S : ℕ := 1000 * d * b
  let L : ℕ := d * S
  let S₁ : ℕ := 10 * L
  let T : ℕ := 200 * d * L * h_eff
  have htwo := irreducible_e_transcendence_measure_two_pow hQ_deg hQ_irr
  dsimp only at htwo
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rw [← Real.log_exp 1]
    exact Real.log_le_log (by norm_num) h2e
  have hpow_eq : (1 / 2 : ℝ) ^ (300 * S₁ * T * b) =
      Real.exp (-((300 * S₁ * T * b : ℕ) : ℝ) * Real.log 2) := by
    rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num]
    rw [← Real.exp_nat_mul]
    congr 1; ring
  have hexp_eq : ((300 * S₁ * T * b : ℕ) : ℝ) =
      6 * 10 ^ 11 * (d : ℝ) ^ 5 * (b : ℝ) ^ 3 * (h_eff : ℝ) := by
    dsimp only [S₁, T, L, S]
    push_cast
    ring
  have hexp_le : Real.exp (-6 * 10 ^ 11 * (d : ℝ) ^ 5 * (b : ℝ) ^ 3 * (h_eff : ℝ)) ≤
      (1 / 2 : ℝ) ^ (300 * S₁ * T * b) := by
    rw [hpow_eq]
    refine Real.exp_le_exp.mpr ?_
    rw [show (-6 * 10 ^ 11 * (d : ℝ) ^ 5 * (b : ℝ) ^ 3 * (h_eff : ℝ)) =
        -(6 * 10 ^ 11 * (d : ℝ) ^ 5 * (b : ℝ) ^ 3 * (h_eff : ℝ)) by ring, ← hexp_eq]
    have hnn : 0 ≤ ((300 * S₁ * T * b : ℕ) : ℝ) := by positivity
    nlinarith
  exact hexp_le.trans htwo

end IrreducibleMeasure

section MahlerReductionAndMainTheorem

open PiTower.Round8BivariateGelfondResultant

private theorem cast_sup_nat_le {α : Type*} (s : Finset α) (f : α → ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ a ∈ s, (f a : ℝ) ≤ M) : ((s.sup f : ℕ) : ℝ) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert a s _ ih =>
    rw [Finset.sup_insert]
    change ((max (f a) (s.sup f) : ℕ) : ℝ) ≤ M
    rw [Nat.cast_max]
    exact max_le (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- Mignotte bound in terms of `polyNorm` and `polySizeInt`: for every nonzero integer
polynomial `Q`, `(polyNorm Q : ℝ) ≤ Real.exp (polySizeInt Q)`. -/
theorem polyNorm_le_exp_polySizeInt {Q : Polynomial ℤ} (hQ : Q ≠ 0) :
    (polyNorm Q : ℝ) ≤ Real.exp (polySizeInt Q) := by
  unfold polyNorm
  refine cast_sup_nat_le Q.support (fun i => (Q.coeff i).natAbs) (Real.exp_pos _).le fun k hk => ?_
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  let QC : Polynomial ℂ := Q.map (Int.castRingHom ℂ)
  have hdeg : QC.natDegree = Q.natDegree := Polynomial.natDegree_map_eq_of_injective hinj Q
  have hk_le : k ≤ Q.natDegree := Polynomial.le_natDegree_of_mem_supp k hk
  have hnorm : ((Q.coeff k).natAbs : ℝ) = ‖QC.coeff k‖ := by
    rw [show QC.coeff k = ((Q.coeff k : ℤ) : ℂ) by simp [QC],
      Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hm : ‖QC.coeff k‖ ≤ (Q.natDegree.choose k : ℝ) * polyMahlerInt Q := by
    have h := QC.norm_coeff_le_choose_mul_mahlerMeasure k
    rwa [hdeg] at h
  have hch_nat : Q.natDegree.choose k ≤ 2 ^ Q.natDegree := by
    rw [← Nat.sum_range_choose Q.natDegree]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le))
  have hch : (Q.natDegree.choose k : ℝ) ≤ (2 : ℝ) ^ Q.natDegree := by exact_mod_cast hch_nat
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc ((Q.coeff k).natAbs : ℝ)
      = ‖QC.coeff k‖ := hnorm
    _ ≤ (Q.natDegree.choose k : ℝ) * polyMahlerInt Q := hm
    _ ≤ (2 : ℝ) ^ Q.natDegree * polyMahlerInt Q :=
        mul_le_mul_of_nonneg_right hch (Polynomial.mahlerMeasure_nonneg _)
    _ ≤ (Real.exp 1) ^ Q.natDegree * polyMahlerInt Q :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2e _)
          (Polynomial.mahlerMeasure_nonneg _)
    _ = Real.exp (Q.natDegree : ℝ) * Real.exp (Real.log (polyMahlerInt Q)) := by
        rw [← Real.exp_nat_mul, mul_one, Real.exp_log (polyMahlerInt_pos_of_ne_zero hQ)]
    _ = Real.exp (polySizeInt Q) := by
        rw [← Real.exp_add, polySizeInt]

/-- Pure `polySizeInt` version of `irreducible_e_transcendence_measure`. -/
theorem irreducible_e_measure_polySizeInt {Q : Polynomial ℤ}
    (hQ_deg : 1 ≤ Q.natDegree) (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ))) :
    Real.exp (-(6 * 10 ^ 11 * 125 * 7) * (Q.natDegree : ℝ) ^ 5 *
        (Real.log ((Q.natDegree : ℝ) * polySizeInt Q + 100)) ^ 3 * polySizeInt Q) ≤
      ‖Polynomial.aeval (Complex.exp 1) Q‖ := by
  have hQ_ne : Q ≠ 0 := by intro h0; simp [h0] at hQ_deg
  let d : ℕ := Q.natDegree
  let H : ℕ := polyNorm Q
  let B : ℝ := Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)
  let b : ℕ := Nat.ceil B + 10
  let h_eff : ℕ := Nat.ceil (Real.log ((H : ℝ) + 2) + (d : ℝ)) + 2
  have hmeas := irreducible_e_transcendence_measure hQ_deg hQ_irr
  change Real.exp (-6 * 10 ^ 11 * (d : ℝ) ^ 5 * (b : ℝ) ^ 3 * (h_eff : ℝ)) ≤
    ‖Polynomial.aeval (Complex.exp 1) Q‖ at hmeas
  let t : ℝ := polySizeInt Q
  have ht1 : (1 : ℝ) ≤ t := one_le_polySizeInt_of_pos_deg hQ_deg
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hQ_deg
  have hd_le_t : (d : ℝ) ≤ t := natDegree_le_polySizeInt_of_ne_zero hQ_ne
  have hH_exp : (H : ℝ) ≤ Real.exp t := polyNorm_le_exp_polySizeInt hQ_ne
  have hH_nn : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
  have hlogH2_nn : 0 ≤ Real.log ((H : ℝ) + 2) := Real.log_nonneg (by linarith only [hH_nn])
  have h3_exp2 : (3 : ℝ) ≤ Real.exp 2 := by
    have h25 : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have h4 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [sq_nonneg (Real.exp 1 - 5 / 2)]
  have hlogH2_le : Real.log ((H : ℝ) + 2) ≤ 3 * t := by
    have h1_expt : (1 : ℝ) ≤ Real.exp t := Real.one_le_exp (by linarith only [ht1])
    have hH2_le_3exp : (H : ℝ) + 2 ≤ 3 * Real.exp t := by linarith only [hH_exp, h1_expt]
    have h3exp_le : 3 * Real.exp t ≤ Real.exp (3 * t) := by
      calc 3 * Real.exp t ≤ Real.exp 2 * Real.exp t :=
            mul_le_mul_of_nonneg_right h3_exp2 (Real.exp_pos t).le
        _ = Real.exp (2 + t) := (Real.exp_add 2 t).symm
        _ ≤ Real.exp (3 * t) := Real.exp_le_exp.mpr (by linarith only [ht1])
    rw [← Real.log_exp (3 * t)]
    exact Real.log_le_log (by linarith only [hH_nn]) (hH2_le_3exp.trans h3exp_le)
  have h_eff_le : (h_eff : ℝ) ≤ 7 * t := by
    have h0 : 0 ≤ Real.log ((H : ℝ) + 2) + (d : ℝ) := add_nonneg hlogH2_nn (Nat.cast_nonneg d)
    have hc := Nat.ceil_lt_add_one h0
    have heff_lt : (h_eff : ℝ) < Real.log ((H : ℝ) + 2) + (d : ℝ) + 3 := by
      dsimp only [h_eff]; push_cast; linarith only [hc]
    linarith only [heff_lt, hlogH2_le, hd_le_t, ht1]
  let X : ℝ := (d : ℝ) * t + 100
  have hX_ge : (101 : ℝ) ≤ X := by
    have hdt : 1 ≤ (d : ℝ) * t := by
      calc (1 : ℝ) = 1 * 1 := by norm_num
        _ ≤ (d : ℝ) * t := mul_le_mul hd1 ht1 zero_le_one (by linarith only [hd1])
    dsimp only [X]; linarith only [hdt]
  have hlogX_gt4 : 4 < Real.log X := by
    have hexp4 : Real.exp 4 < X := by
      have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      have he3 : Real.exp 1 < 3 := by linarith only [Real.exp_one_lt_d9]
      have hpow : (Real.exp 1) ^ 4 < (3 : ℝ) ^ 4 :=
        pow_lt_pow_left₀ he3 (Real.exp_pos 1).le (by norm_num)
      linarith only [h4, hpow, hX_ge, show (3 : ℝ) ^ 4 = 81 by norm_num]
    rw [← Real.log_exp 4]
    exact Real.log_lt_log (Real.exp_pos 4) hexp4
  have hb_le : (b : ℝ) ≤ 5 * Real.log X := by
    have hd_log : 0 ≤ (d : ℝ) * Real.log ((H : ℝ) + 2) :=
      mul_nonneg (Nat.cast_nonneg d) hlogH2_nn
    have hB_pos_arg : 0 < (d : ℝ) * Real.log ((H : ℝ) + 2) + 100 := by linarith only [hd_log]
    have hB_nonneg : 0 ≤ B := Real.log_nonneg (by linarith only [hd_log])
    have hc := Nat.ceil_lt_add_one hB_nonneg
    have hb_lt : (b : ℝ) < B + 11 := by dsimp only [b]; push_cast; linarith only [hc]
    have hlog3_le2 : Real.log 3 ≤ 2 := by
      rw [← Real.log_exp 2]
      exact Real.log_le_log (by norm_num) h3_exp2
    have hB_le : B ≤ Real.log 3 + Real.log X := by
      have harg : (d : ℝ) * Real.log ((H : ℝ) + 2) + 100 ≤ 3 * X := by
        have hdm : (d : ℝ) * Real.log ((H : ℝ) + 2) ≤ (d : ℝ) * (3 * t) :=
          mul_le_mul_of_nonneg_left hlogH2_le (Nat.cast_nonneg d)
        dsimp only [X]; linarith only [hdm]
      calc B ≤ Real.log (3 * X) := Real.log_le_log hB_pos_arg harg
        _ = Real.log 3 + Real.log X := Real.log_mul (by norm_num) (by linarith only [hX_ge])
    linarith only [hb_lt, hB_le, hlog3_le2, hlogX_gt4]
  have hprod_le : (b : ℝ) ^ 3 * (h_eff : ℝ) ≤ (125 * 7) * (Real.log X) ^ 3 * t := by
    have hlogX_nn : 0 ≤ Real.log X := by linarith only [hlogX_gt4]
    have hb3_le : (b : ℝ) ^ 3 ≤ (5 * Real.log X) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg b) hb_le 3
    have hmul := mul_le_mul hb3_le h_eff_le (Nat.cast_nonneg h_eff) (by positivity)
    linarith only [hmul]
  have hexp_cmp : -(6 * 10 ^ 11 * 125 * 7) * (d : ℝ) ^ 5 * (Real.log X) ^ 3 * t ≤
      -6 * 10 ^ 11 * (d : ℝ) ^ 5 * (b : ℝ) ^ 3 * (h_eff : ℝ) := by
    have hdn : 0 ≤ 6 * (10 : ℝ) ^ 11 * (d : ℝ) ^ 5 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hprod_le hdn
    linarith only [h1]
  exact (Real.exp_le_exp.mpr hexp_cmp).trans hmeas

/-- Strong induction extension of `irreducible_e_measure_polySizeInt` to all primitive
nonconstant integer polynomials. -/
private theorem primitive_e_measure_polySizeInt (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (h_irr : ∀ (Q : Polynomial ℤ), 1 ≤ Q.natDegree →
      Irreducible (Q.map (Int.castRingHom ℚ)) →
      Real.exp (-C₀ * (Q.natDegree : ℝ) ^ 5 *
          (Real.log ((Q.natDegree : ℝ) * polySizeInt Q + 100)) ^ 3 * polySizeInt Q) ≤
        ‖Polynomial.aeval (Complex.exp 1) Q‖) :
    ∀ (n : ℕ) (F : Polynomial ℤ), F.natDegree = n → F.IsPrimitive → 1 ≤ F.natDegree →
      Real.exp (-C₀ * (F.natDegree : ℝ) ^ 5 *
          (Real.log ((F.natDegree : ℝ) * polySizeInt F + 100)) ^ 3 * polySizeInt F) ≤
        ‖Polynomial.aeval (Complex.exp 1) F‖ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro F hn hF_prim hF_deg
    obtain ⟨Q, B, e, hQ_prim, hQ_irr, hQ_deg, he1, hB_prim, hFB, _⟩ :=
      exists_primitive_irreducible_primary_split hF_prim hF_deg
    let A : Polynomial ℤ := Q ^ e
    have hA0 : A ≠ 0 := pow_ne_zero e hQ_prim.ne_zero
    have hB0 : B ≠ 0 := hB_prim.ne_zero
    have hA_deg : 1 ≤ A.natDegree := by
      dsimp only [A]
      rw [Polynomial.natDegree_pow]; nlinarith
    have hF_deg_eq : F.natDegree = A.natDegree + B.natDegree := by
      rw [hFB, Polynomial.natDegree_mul hA0 hB0]
    have hQ_le_F : (Q.natDegree : ℝ) ≤ (F.natDegree : ℝ) := by
      have h1 : Q.natDegree ≤ A.natDegree := by
        dsimp only [A]
        rw [Polynomial.natDegree_pow]
        exact Nat.le_mul_of_pos_left Q.natDegree he1
      exact_mod_cast h1.trans (hF_deg_eq ▸ Nat.le_add_right _ _)
    have hB_le_F : (B.natDegree : ℝ) ≤ (F.natDegree : ℝ) := by
      exact_mod_cast (hF_deg_eq ▸ Nat.le_add_left B.natDegree A.natDegree)
    have hQ_sz_nn : 0 ≤ polySizeInt Q := polySizeInt_nonneg_of_ne_zero hQ_prim.ne_zero
    have hB_sz_nn : 0 ≤ polySizeInt B := polySizeInt_nonneg_of_ne_zero hB0
    have hA_sz : polySizeInt A = (e : ℝ) * polySizeInt Q := by
      dsimp only [A]; exact polySizeInt_pow hQ_prim.ne_zero e
    have hF_sz : polySizeInt F = polySizeInt A + polySizeInt B := by
      rw [hFB, polySizeInt_mul hA0 hB0]
    have hA_sz_nn : 0 ≤ polySizeInt A := polySizeInt_nonneg_of_ne_zero hA0
    have hQ_sz_le_A : polySizeInt Q ≤ polySizeInt A := by
      rw [hA_sz]
      exact le_mul_of_one_le_left hQ_sz_nn (by exact_mod_cast he1)
    have hA_sz_le_F : polySizeInt A ≤ polySizeInt F := by linarith only [hF_sz, hB_sz_nn]
    have hB_sz_le_F : polySizeInt B ≤ polySizeInt F := by linarith only [hF_sz, hA_sz_nn]
    have hQ_sz_le_F : polySizeInt Q ≤ polySizeInt F := hQ_sz_le_A.trans hA_sz_le_F
    have hmono : ∀ (G : Polynomial ℤ), (G.natDegree : ℝ) ≤ (F.natDegree : ℝ) →
        polySizeInt G ≤ polySizeInt F → 0 ≤ polySizeInt G →
        (G.natDegree : ℝ) ^ 5 * (Real.log ((G.natDegree : ℝ) * polySizeInt G + 100)) ^ 3 ≤
          (F.natDegree : ℝ) ^ 5 * (Real.log ((F.natDegree : ℝ) * polySizeInt F + 100)) ^ 3 := by
      intro G hGd hGs hGs0
      have harg_le : (G.natDegree : ℝ) * polySizeInt G + 100 ≤
          (F.natDegree : ℝ) * polySizeInt F + 100 := by
        have hmul := mul_le_mul hGd hGs hGs0 (Nat.cast_nonneg F.natDegree)
        linarith only [hmul]
      have hprod_nn : 0 ≤ (G.natDegree : ℝ) * polySizeInt G :=
        mul_nonneg (Nat.cast_nonneg _) hGs0
      have hlogG_pos : 0 ≤ Real.log ((G.natDegree : ℝ) * polySizeInt G + 100) :=
        Real.log_nonneg (by linarith only [hprod_nn])
      have hlog_le : Real.log ((G.natDegree : ℝ) * polySizeInt G + 100) ≤
          Real.log ((F.natDegree : ℝ) * polySizeInt F + 100) :=
        Real.log_le_log (by linarith only [hprod_nn]) harg_le
      exact mul_le_mul
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hGd 5)
        (pow_le_pow_left₀ hlogG_pos hlog_le 3)
        (pow_nonneg hlogG_pos 3)
        (pow_nonneg (Nat.cast_nonneg _) 5)
    have hA_low : Real.exp (-C₀ * (F.natDegree : ℝ) ^ 5 *
          (Real.log ((F.natDegree : ℝ) * polySizeInt F + 100)) ^ 3 * polySizeInt A) ≤
        ‖Polynomial.aeval (Complex.exp 1) A‖ := by
      have hQ_low := h_irr Q hQ_deg hQ_irr
      have hpow : (Real.exp (-C₀ * (Q.natDegree : ℝ) ^ 5 *
            (Real.log ((Q.natDegree : ℝ) * polySizeInt Q + 100)) ^ 3 * polySizeInt Q)) ^ e ≤
          ‖Polynomial.aeval (Complex.exp 1) Q‖ ^ e :=
        pow_le_pow_left₀ (Real.exp_pos _).le hQ_low e
      rw [← Real.exp_nat_mul] at hpow
      have hpow_eq : (e : ℝ) * (-C₀ * (Q.natDegree : ℝ) ^ 5 *
            (Real.log ((Q.natDegree : ℝ) * polySizeInt Q + 100)) ^ 3 * polySizeInt Q) =
          -C₀ * (Q.natDegree : ℝ) ^ 5 *
            (Real.log ((Q.natDegree : ℝ) * polySizeInt Q + 100)) ^ 3 * polySizeInt A := by
        rw [hA_sz]; ring
      rw [hpow_eq, ← norm_pow, ← map_pow] at hpow
      have hpowA : (Real.exp (-C₀ * (Q.natDegree : ℝ) ^ 5 *
            (Real.log ((Q.natDegree : ℝ) * polySizeInt Q + 100)) ^ 3 * polySizeInt A)) ≤
          ‖Polynomial.aeval (Complex.exp 1) A‖ := hpow
      have hcoef := hmono Q hQ_le_F hQ_sz_le_F hQ_sz_nn
      have hexp_le : -C₀ * (F.natDegree : ℝ) ^ 5 *
            (Real.log ((F.natDegree : ℝ) * polySizeInt F + 100)) ^ 3 * polySizeInt A ≤
          -C₀ * (Q.natDegree : ℝ) ^ 5 *
            (Real.log ((Q.natDegree : ℝ) * polySizeInt Q + 100)) ^ 3 * polySizeInt A := by
        have h1 : C₀ * ((Q.natDegree : ℝ) ^ 5 *
              (Real.log ((Q.natDegree : ℝ) * polySizeInt Q + 100)) ^ 3) ≤
            C₀ * ((F.natDegree : ℝ) ^ 5 *
              (Real.log ((F.natDegree : ℝ) * polySizeInt F + 100)) ^ 3) :=
          mul_le_mul_of_nonneg_left hcoef hC₀
        have h2 := mul_le_mul_of_nonneg_right h1 hA_sz_nn
        linarith only [h2]
      exact (Real.exp_le_exp.mpr hexp_le).trans hpowA
    by_cases hB_deg0 : B.natDegree = 0
    · have hBC : B = Polynomial.C (B.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hB_deg0
      have hBu : IsUnit (B.coeff 0) := hB_prim (B.coeff 0) (by rw [← hBC])
      have hBabs : ‖((B.coeff 0 : ℤ) : ℂ)‖ = 1 := by
        rcases Int.isUnit_iff.mp hBu with h1 | hm1
        · simp [h1]
        · simp [hm1]
      have hB_eval1 : ‖Polynomial.aeval (Complex.exp 1) B‖ = 1 := by
        rw [hBC, Polynomial.aeval_C]
        simpa using hBabs
      have hB_mahler1 : polyMahlerInt B = 1 := by
        unfold polyMahlerInt
        rw [hBC, Polynomial.map_C, Polynomial.mahlerMeasure_const]
        simpa using hBabs
      have hB_size0 : polySizeInt B = 0 := by
        unfold polySizeInt
        rw [hB_deg0, hB_mahler1]
        simp
      have hFA_sz : polySizeInt F = polySizeInt A := by rw [hF_sz, hB_size0, add_zero]
      have hFA_eval : ‖Polynomial.aeval (Complex.exp 1) F‖ = ‖Polynomial.aeval (Complex.exp 1) A‖ := by
        rw [hFB, map_mul, norm_mul, hB_eval1, mul_one]
      have hgoal_eq : ∀ u : ℝ, u * polySizeInt F = u * polySizeInt A := fun u => by rw [hFA_sz]
      rw [hgoal_eq, hFA_eval]
      exact hA_low
    · have hB_deg1 : 1 ≤ B.natDegree := Nat.pos_of_ne_zero hB_deg0
      have hB_lt : B.natDegree < n := by omega
      have hB_ih := ih B.natDegree hB_lt B rfl hB_prim hB_deg1
      have hB_low : Real.exp (-C₀ * (F.natDegree : ℝ) ^ 5 *
            (Real.log ((F.natDegree : ℝ) * polySizeInt F + 100)) ^ 3 * polySizeInt B) ≤
          ‖Polynomial.aeval (Complex.exp 1) B‖ := by
        have hcoef := hmono B hB_le_F hB_sz_le_F hB_sz_nn
        have hexp_le : -C₀ * (F.natDegree : ℝ) ^ 5 *
              (Real.log ((F.natDegree : ℝ) * polySizeInt F + 100)) ^ 3 * polySizeInt B ≤
            -C₀ * (B.natDegree : ℝ) ^ 5 *
              (Real.log ((B.natDegree : ℝ) * polySizeInt B + 100)) ^ 3 * polySizeInt B := by
          have h1 : C₀ * ((B.natDegree : ℝ) ^ 5 *
                (Real.log ((B.natDegree : ℝ) * polySizeInt B + 100)) ^ 3) ≤
              C₀ * ((F.natDegree : ℝ) ^ 5 *
                (Real.log ((F.natDegree : ℝ) * polySizeInt F + 100)) ^ 3) :=
            mul_le_mul_of_nonneg_left hcoef hC₀
          have h2 := mul_le_mul_of_nonneg_right h1 hB_sz_nn
          linarith only [h2]
        exact (Real.exp_le_exp.mpr hexp_le).trans hB_ih
      have hmul := mul_le_mul hA_low hB_low (Real.exp_pos _).le (norm_nonneg _)
      rw [← Real.exp_add] at hmul
      have hadd_eq : -C₀ * (F.natDegree : ℝ) ^ 5 *
            (Real.log ((F.natDegree : ℝ) * polySizeInt F + 100)) ^ 3 * polySizeInt A +
          -C₀ * (F.natDegree : ℝ) ^ 5 *
            (Real.log ((F.natDegree : ℝ) * polySizeInt F + 100)) ^ 3 * polySizeInt B =
          -C₀ * (F.natDegree : ℝ) ^ 5 *
            (Real.log ((F.natDegree : ℝ) * polySizeInt F + 100)) ^ 3 * polySizeInt F := by
        rw [hF_sz]; ring
      rw [hadd_eq, ← norm_mul, ← map_mul, ← hFB] at hmul
      exact hmul

/-- General `polySizeInt` lower bound on `‖aeval (exp 1) R‖` for every nonzero nonconstant
integer polynomial `R`. -/
theorem general_e_measure_polySizeInt {R : Polynomial ℤ} (hR_deg : 1 ≤ R.natDegree) :
    Real.exp (-(6 * 10 ^ 11 * 125 * 7) * (R.natDegree : ℝ) ^ 5 *
        (Real.log ((R.natDegree : ℝ) * polySizeInt R + 100)) ^ 3 * polySizeInt R) ≤
      ‖Polynomial.aeval (Complex.exp 1) R‖ := by
  have hR0 : R ≠ 0 := fun h => by simp [h] at hR_deg
  have hprim : R.primPart.IsPrimitive := R.isPrimitive_primPart
  have hdeg_prim : R.primPart.natDegree = R.natDegree := R.natDegree_primPart
  have hprim_low :=
    primitive_e_measure_polySizeInt (6 * 10 ^ 11 * 125 * 7) (by positivity)
      (fun Q hQd hQi => irreducible_e_measure_polySizeInt hQd hQi)
      R.natDegree R.primPart hdeg_prim hprim (by omega)
  have hR_eq : Polynomial.C R.content * R.primPart = R := R.eq_C_content_mul_primPart.symm
  have hcont_ne : R.content ≠ 0 := (Polynomial.content_eq_zero_iff.not).mpr hR0
  have hcont_ge1 : (1 : ℝ) ≤ ‖((R.content : ℤ) : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hcont_ne
  have hnorm_le : ‖Polynomial.aeval (Complex.exp 1) R.primPart‖ ≤
      ‖Polynomial.aeval (Complex.exp 1) R‖ := by
    have hev : Polynomial.aeval (Complex.exp 1) R =
        ((R.content : ℤ) : ℂ) * Polynomial.aeval (Complex.exp 1) R.primPart := by
      conv_lhs => rw [← hR_eq]
      rw [map_mul, Polynomial.aeval_C]
      rfl
    rw [hev, norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) hcont_ge1
  have hsz_le : polySizeInt R.primPart ≤ polySizeInt R := polySizeInt_primPart_le hR0
  have hsz_nn : 0 ≤ polySizeInt R.primPart := polySizeInt_nonneg_of_ne_zero hprim.ne_zero
  have hexp_le : -(6 * 10 ^ 11 * 125 * 7) * (R.natDegree : ℝ) ^ 5 *
        (Real.log ((R.natDegree : ℝ) * polySizeInt R + 100)) ^ 3 * polySizeInt R ≤
      -(6 * 10 ^ 11 * 125 * 7) * (R.primPart.natDegree : ℝ) ^ 5 *
        (Real.log ((R.primPart.natDegree : ℝ) * polySizeInt R.primPart + 100)) ^ 3 *
        polySizeInt R.primPart := by
    rw [hdeg_prim]
    have hprod_nn : 0 ≤ (R.natDegree : ℝ) * polySizeInt R.primPart :=
      mul_nonneg (Nat.cast_nonneg _) hsz_nn
    have hlog_le : Real.log ((R.natDegree : ℝ) * polySizeInt R.primPart + 100) ≤
        Real.log ((R.natDegree : ℝ) * polySizeInt R + 100) := by
      refine Real.log_le_log (by linarith only [hprod_nn]) ?_
      have := mul_le_mul_of_nonneg_left hsz_le (Nat.cast_nonneg R.natDegree)
      linarith only [this]
    have hlog_nn : 0 ≤ Real.log ((R.natDegree : ℝ) * polySizeInt R.primPart + 100) :=
      Real.log_nonneg (by linarith only [hprod_nn])
    have hpow_le : (Real.log ((R.natDegree : ℝ) * polySizeInt R.primPart + 100)) ^ 3 ≤
        (Real.log ((R.natDegree : ℝ) * polySizeInt R + 100)) ^ 3 :=
      pow_le_pow_left₀ hlog_nn hlog_le 3
    have hmul_le : (Real.log ((R.natDegree : ℝ) * polySizeInt R.primPart + 100)) ^ 3 *
          polySizeInt R.primPart ≤
        (Real.log ((R.natDegree : ℝ) * polySizeInt R + 100)) ^ 3 * polySizeInt R :=
      mul_le_mul hpow_le hsz_le hsz_nn (pow_nonneg (hlog_nn.trans hlog_le) 3)
    have hpref_nn : 0 ≤ 6 * (10 : ℝ) ^ 11 * 125 * 7 * (R.natDegree : ℝ) ^ 5 := by positivity
    have hprod := mul_le_mul_of_nonneg_left hmul_le hpref_nn
    linarith only [hprod]
  exact ((Real.exp_le_exp.mpr hexp_le).trans hprim_low).trans hnorm_le

private theorem e_measure_sharp_exp_aux {R : Polynomial ℤ} (hR_ne : R ≠ 0)
    (hR_deg : 1 ≤ R.natDegree) :
    let d : ℝ := (R.natDegree : ℝ)
    let H : ℝ := (polyNorm R : ℝ)
    Real.exp (-(54 * (6 * 10 ^ 11 * 125 * 7)) * d ^ 5 *
        (Real.log (d * Real.log (H + 2) + 100)) ^ 3 * (Real.log (H + 2) + d)) ≤
      ‖Polynomial.aeval (Complex.exp 1) R‖ := by
  intro d H
  let t : ℝ := polySizeInt R
  let X_hd : ℝ := d * Real.log (H + 2) + 100
  have hd1 : (1 : ℝ) ≤ d := by dsimp only [d]; exact_mod_cast hR_deg
  have hH1 : (1 : ℝ) ≤ H := by dsimp only [H]; exact_mod_cast one_le_polyNorm_of_ne_zero hR_ne
  have hlogH2_gt1 : 1 < Real.log (H + 2) := by
    have he3 : Real.exp 1 < H + 2 := by linarith only [Real.exp_one_lt_d9, hH1]
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) he3
  have ht_le : t ≤ 2 * (Real.log (H + 2) + d) := by
    have h1 := polySizeInt_le_three_halves_polyNaiveSizeInt hR_ne
    have hnaive : polyNaiveSizeInt R ≤ Real.log (H + 2) + d := by
      unfold polyNaiveSizeInt
      rw [polySupNormInt_eq_polyNorm]
      change d + Real.log H ≤ Real.log (H + 2) + d
      have hlog : Real.log H ≤ Real.log (H + 2) :=
        Real.log_le_log (by linarith only [hH1]) (by linarith only [hH1])
      linarith only [hlog]
    have hpos : 0 ≤ Real.log (H + 2) + d := by linarith only [hlogH2_gt1, hd1]
    calc t ≤ (3 / 2 : ℝ) * polyNaiveSizeInt R := h1
      _ ≤ (3 / 2 : ℝ) * (Real.log (H + 2) + d) := by gcongr
      _ ≤ 2 * (Real.log (H + 2) + d) := by linarith only [hpos]
  have ht_nn : 0 ≤ t := polySizeInt_nonneg_of_ne_zero hR_ne
  have hX_ge : (100 : ℝ) ≤ X_hd := by
    have hd_log : 0 ≤ d * Real.log (H + 2) := mul_nonneg (by linarith only [hd1]) (by linarith only [hlogH2_gt1])
    dsimp only [X_hd]; linarith only [hd_log]
  have hlog_t_le : Real.log (d * t + 100) ≤ 3 * Real.log X_hd := by
    have hd_le_prod : d ≤ d * Real.log (H + 2) :=
      le_mul_of_one_le_right (by linarith only [hd1]) hlogH2_gt1.le
    have hd_le_X : d ≤ X_hd := by dsimp only [X_hd]; linarith only [hd_le_prod]
    have hmul_le : d * t + 100 ≤ X_hd ^ 3 := by
      have h1 : d * t ≤ 2 * d * Real.log (H + 2) + 2 * d ^ 2 := by
        have := mul_le_mul_of_nonneg_left ht_le (by linarith only [hd1] : 0 ≤ d)
        linarith only [this]
      have h2 : 2 * d * Real.log (H + 2) ≤ 2 * X_hd := by dsimp only [X_hd]; linarith only
      have h3 : 2 * d ^ 2 ≤ 2 * X_hd ^ 2 := by
        have := pow_le_pow_left₀ (by linarith only [hd1] : 0 ≤ d) hd_le_X 2
        linarith only [this]
      have h4 : 2 * X_hd + 100 ≤ 2 * X_hd ^ 2 := by nlinarith only [hX_ge]
      have h5 : 4 * X_hd ^ 2 ≤ X_hd ^ 3 := by nlinarith only [hX_ge]
      linarith only [h1, h2, h3, h4, h5]
    have hpos : 0 < d * t + 100 := by
      have hdt : 0 ≤ d * t := mul_nonneg (by linarith only [hd1]) ht_nn
      linarith only [hdt]
    calc Real.log (d * t + 100) ≤ Real.log (X_hd ^ 3) := Real.log_le_log hpos hmul_le
      _ = 3 * Real.log X_hd := by rw [Real.log_pow]; norm_num
  have hlogX_pos : 0 ≤ Real.log X_hd := Real.log_nonneg (by linarith only [hX_ge])
  have hlogdt_pos : 0 ≤ Real.log (d * t + 100) := by
    refine Real.log_nonneg ?_
    have hdt : 0 ≤ d * t := mul_nonneg (by linarith only [hd1]) ht_nn
    linarith only [hdt]
  have hpow3 : (Real.log (d * t + 100)) ^ 3 ≤ (3 * Real.log X_hd) ^ 3 :=
    pow_le_pow_left₀ hlogdt_pos hlog_t_le 3
  have hmul_lt : (Real.log (d * t + 100)) ^ 3 * t ≤
      54 * (Real.log X_hd) ^ 3 * (Real.log (H + 2) + d) := by
    have h1 := mul_le_mul hpow3 ht_le ht_nn (by positivity)
    linarith only [h1]
  have hgen := general_e_measure_polySizeInt hR_deg
  have hexp_le : -(54 * (6 * 10 ^ 11 * 125 * 7)) * d ^ 5 *
        (Real.log X_hd) ^ 3 * (Real.log (H + 2) + d) ≤
      -(6 * 10 ^ 11 * 125 * 7) * d ^ 5 * (Real.log (d * t + 100)) ^ 3 * t := by
    have hpref_nn : 0 ≤ 6 * (10 : ℝ) ^ 11 * 125 * 7 * d ^ 5 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hmul_lt hpref_nn
    linarith only [h1]
  exact (Real.exp_le_exp.mpr hexp_le).trans hgen

/-- Sharp `(5, 3)` unconditional all-degree effective transcendence measure for `e = Complex.exp 1`. -/
theorem elementary_e_transcendence_measure_sharp :
    ∃ C : ℝ, 0 < C ∧
      ∀ (R : Polynomial ℤ), R ≠ 0 → 1 ≤ R.natDegree →
        let d : ℝ := (R.natDegree : ℝ)
        let H : ℝ := (polyNorm R : ℝ);
        -C * d ^ 5 * (Real.log (d * Real.log (H + 2) + 100)) ^ 3 * (Real.log (H + 2) + d)
          ≤ Real.log ‖Polynomial.aeval (Complex.exp 1) R‖ := by
  refine ⟨54 * (6 * 10 ^ 11 * 125 * 7), by positivity, fun R hR_ne hR_deg => ?_⟩
  intro d H
  have h := e_measure_sharp_exp_aux hR_ne hR_deg
  change Real.exp (-(54 * (6 * 10 ^ 11 * 125 * 7)) * d ^ 5 *
      (Real.log (d * Real.log (H + 2) + 100)) ^ 3 * (Real.log (H + 2) + d)) ≤
    ‖Polynomial.aeval (Complex.exp 1) R‖ at h
  rw [← Real.log_exp (-(54 * (6 * 10 ^ 11 * 125 * 7)) * d ^ 5 *
      (Real.log (d * Real.log (H + 2) + 100)) ^ 3 * (Real.log (H + 2) + d))]
  exact Real.log_le_log (Real.exp_pos _) h

/-- Unconditional zero-threshold all-degree effective transcendence measure for `e = Complex.exp 1`
in the `(5, 4)` form required downstream. -/
theorem elementary_e_transcendence_measure :
    ∃ C : ℝ, 0 < C ∧
      ∀ (R : Polynomial ℤ), R ≠ 0 → 1 ≤ R.natDegree →
        let d : ℝ := (R.natDegree : ℝ)
        let H : ℝ := (PiTower.Round8BivariateGelfondResultant.polyNorm R : ℝ);
        -C * d ^ 5 * (Real.log (d * Real.log (H + 2) + 100)) ^ 4 * (Real.log (H + 2) + d)
          ≤ Real.log ‖Polynomial.aeval (Complex.exp 1) R‖ := by
  obtain ⟨C, hC, hsharp⟩ := elementary_e_transcendence_measure_sharp
  refine ⟨C, hC, fun R hR_ne hR_deg => ?_⟩
  intro d H
  have hs := hsharp R hR_ne hR_deg
  have hd_nn : 0 ≤ d := Nat.cast_nonneg _
  have hlogH2_gt1 : 1 < Real.log (H + 2) := by
    have hH1 : (1 : ℝ) ≤ H := by dsimp only [H]; exact_mod_cast one_le_polyNorm_of_ne_zero hR_ne
    have he3 : Real.exp 1 < H + 2 := by linarith only [Real.exp_one_lt_d9, hH1]
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) he3
  have hB_ge1 : 1 ≤ Real.log (d * Real.log (H + 2) + 100) := by
    have hexp1 : Real.exp 1 ≤ d * Real.log (H + 2) + 100 := by
      have hdlog : 0 ≤ d * Real.log (H + 2) := mul_nonneg hd_nn (by linarith only [hlogH2_gt1])
      linarith only [Real.exp_one_lt_d9, hdlog]
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hexp1
  have hpow34 : (Real.log (d * Real.log (H + 2) + 100)) ^ 3 ≤
      (Real.log (d * Real.log (H + 2) + 100)) ^ 4 :=
    pow_le_pow_right₀ hB_ge1 (by norm_num)
  have hLH_nn : 0 ≤ Real.log (H + 2) + d := by linarith only [hlogH2_gt1, hd_nn]
  have hmain : -C * d ^ 5 * (Real.log (d * Real.log (H + 2) + 100)) ^ 4 * (Real.log (H + 2) + d) ≤
      -C * d ^ 5 * (Real.log (d * Real.log (H + 2) + 100)) ^ 3 * (Real.log (H + 2) + d) := by
    have h1 := mul_le_mul_of_nonneg_left hpow34 (by positivity : 0 ≤ C * d ^ 5)
    have h2 := mul_le_mul_of_nonneg_right h1 hLH_nn
    linarith only [h2]
  exact hmain.trans hs

/-- Exponential form of `elementary_e_transcendence_measure`. -/
theorem elementary_e_transcendence_measure_exp :
    ∃ C : ℝ, 0 < C ∧
      ∀ (R : Polynomial ℤ), R ≠ 0 → 1 ≤ R.natDegree →
        let d : ℝ := (R.natDegree : ℝ)
        let H : ℝ := (PiTower.Round8BivariateGelfondResultant.polyNorm R : ℝ);
        Real.exp (-C * d ^ 5 * (Real.log (d * Real.log (H + 2) + 100)) ^ 4 * (Real.log (H + 2) + d))
          ≤ ‖Polynomial.aeval (Complex.exp 1) R‖ := by
  obtain ⟨C, hC, hlog⟩ := elementary_e_transcendence_measure
  refine ⟨C, hC, fun R hR_ne hR_deg => ?_⟩
  intro d H
  have h0 : 0 < ‖Polynomial.aeval (Complex.exp 1) R‖ :=
    lt_of_lt_of_le (Real.exp_pos _) (e_measure_sharp_exp_aux hR_ne hR_deg)
  have h := hlog R hR_ne hR_deg
  rw [← Real.exp_log h0]
  exact Real.exp_le_exp.mpr h

/-- Real evaluation form of `elementary_e_transcendence_measure` at `Real.exp 1`. -/
theorem elementary_e_transcendence_measure_real :
    ∃ C : ℝ, 0 < C ∧
      ∀ (R : Polynomial ℤ), R ≠ 0 → 1 ≤ R.natDegree →
        let d : ℝ := (R.natDegree : ℝ)
        let H : ℝ := (PiTower.Round8BivariateGelfondResultant.polyNorm R : ℝ);
        -C * d ^ 5 * (Real.log (d * Real.log (H + 2) + 100)) ^ 4 * (Real.log (H + 2) + d)
          ≤ Real.log |Polynomial.aeval (Real.exp 1) R| := by
  obtain ⟨C, hC, hlog⟩ := elementary_e_transcendence_measure
  refine ⟨C, hC, fun R hR_ne hR_deg => ?_⟩
  intro d H
  have hcast : ((Polynomial.aeval (Real.exp 1) R : ℝ) : ℂ) =
      Polynomial.aeval (Complex.exp 1) R := by
    change Complex.ofRealHom (R.eval₂ (algebraMap ℤ ℝ) (Real.exp 1)) =
      R.eval₂ (algebraMap ℤ ℂ) (Complex.exp 1)
    rw [Polynomial.hom_eval₂]
    have hcomp : Complex.ofRealHom.comp (algebraMap ℤ ℝ) = algebraMap ℤ ℂ := by
      ext; simp
    have hexp : Complex.ofRealHom (Real.exp 1) = Complex.exp 1 := by
      simp [Complex.ofReal_exp]
    rw [hcomp, hexp]
  have hnorm : |Polynomial.aeval (Real.exp 1) R| = ‖Polynomial.aeval (Complex.exp 1) R‖ := by
    rw [← hcast, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  exact hlog R hR_ne hR_deg

/-- O3 sanity check: concrete linear polynomial `7 * X - 19` evaluated at `Complex.exp 1` is nonzero
and quantitatively lower-bounded. -/
theorem o3_e_measure_concrete_linear :
    0 < ‖Polynomial.aeval (Complex.exp 1) (7 * Polynomial.X - 19 : Polynomial ℤ)‖ := by
  let P : Polynomial ℤ := 7 * Polynomial.X - 19
  have hc1 : P.coeff 1 = 7 := by simp [P]
  have hP_ne : P ≠ 0 := fun h0 => by simp [h0] at hc1
  have hP_deg : 1 ≤ P.natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hc1]; decide)
  exact lt_of_lt_of_le (Real.exp_pos _) (e_measure_sharp_exp_aux hP_ne hP_deg)

/-- O3 sanity check: nonzero degree-0 integer polynomials trivially satisfy `1 ≤ ‖aeval (exp 1) (C k)‖`. -/
theorem o3_e_measure_deg_zero_trivial (k : ℤ) (hk : k ≠ 0) :
    (1 : ℝ) ≤ ‖Polynomial.aeval (Complex.exp 1) (Polynomial.C k)‖ := by
  rw [Polynomial.aeval_C]
  change (1 : ℝ) ≤ ‖((k : ℤ) : ℂ)‖
  rw [Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs hk

end MahlerReductionAndMainTheorem

end

end PiTower.Staging.W10A1ElementaryEMeasure
