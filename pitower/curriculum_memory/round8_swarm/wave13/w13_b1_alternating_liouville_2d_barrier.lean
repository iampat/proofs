import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PiTower.Verified.Round8BivariateGelfondResultant
import PiTower.Verified.SylvesterResultantAndGelfond
import PiTower.Verified.Round8ScaleSteppingTrdegThree
import PiTower.Verified.Round8BivarSiegelGmGeneral
import PiTower.Verified.PiTowerTrdegTwo

/-!
# Alternating Liouville Barrier (`PiTower.Staging.W13B1AlternatingLiouvilleBarrier`)
Unconditional `(alphaAlt, betaAlt)` with 4-step Taylor independence, `∀ σ ≥ 1, ∀ E` Gel'fond barrier,
`resY` coprime-pair refutation, and O3 controls.
-/
namespace PiTower.Staging.W13B1AlternatingLiouvilleBarrier
open scoped Polynomial BigOperators Real
open Polynomial Complex Filter Finset
open PiTower.Round8BivariateGelfondResultant PiTower.SylvesterResultantAndGelfond
open PiTower.Round8ScaleSteppingTrdegThree PiTower.Round8BivarSiegelGmGeneral PiTower.PiTowerTrdegTwo
noncomputable section
/-! ## Section 1: Alternating Super-Exponential Exponents & Dyadic Liouville Series -/

/-- Master super-exponential exponent sequence with `altExp (n + 1) = 2 ^ (altExp n + 2)`. -/
def altExp : ℕ → ℕ | 0 => 2 | n + 1 => 2 ^ (altExp n + 2)
/-- Even-indexed exponent sequence for `alphaAlt`. -/
def seqA (k : ℕ) : ℕ := altExp (2 * k)
/-- Odd-indexed exponent sequence for `betaAlt`. -/
def seqB (k : ℕ) : ℕ := altExp (2 * k + 1)
@[simp] theorem altExp_zero : altExp 0 = 2 := rfl
@[simp] theorem altExp_succ (n : ℕ) : altExp (n + 1) = 2 ^ (altExp n + 2) := rfl

theorem two_mul_add_two_le_two_pow (m : ℕ) : 2 * m + 2 ≤ 2 ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpow : 2 ≤ 2 ^ (m + 1) := by simpa using Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ m + 1)
    rw [pow_succ']; omega

theorem sq_add_self_lt_two_pow_add_two (m : ℕ) : m * m + m < 2 ^ (m + 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hlin := two_mul_add_two_le_two_pow m; have hlt : 2 ^ (m + 1) < 2 ^ (m + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
    have hpow : 2 ^ (m + 1 + 2) = 2 ^ (m + 2) + 2 ^ (m + 2) := by rw [show m + 1 + 2 = (m + 2) + 1 by omega, pow_succ']; omega
    calc (m + 1) * (m + 1) + (m + 1) = (m * m + m) + (2 * m + 2) := by ring
      _ < 2 ^ (m + 2) + 2 ^ (m + 2) := by omega
      _ = 2 ^ (m + 1 + 2) := hpow.symm

theorem altExp_lt_succ (n : ℕ) : altExp n < altExp (n + 1) := by
  have hsq := sq_add_self_lt_two_pow_add_two (altExp n); have h1 : altExp n ≤ altExp n * altExp n + altExp n := by nlinarith
  rw [altExp_succ]; omega

theorem altExp_strictMono : StrictMono altExp := strictMono_nat_of_lt_succ altExp_lt_succ
theorem add_two_le_altExp (n : ℕ) : n + 2 ≤ altExp n := by
  induction n with | zero => simp | succ n ih => have := altExp_lt_succ n; omega
theorem seqA_strictMono : StrictMono seqA := fun _ _ h => altExp_strictMono (by omega)
theorem seqB_strictMono : StrictMono seqB := fun _ _ h => altExp_strictMono (by omega)
theorem add_two_le_seqA (k : ℕ) : k + 2 ≤ seqA k := by have := add_two_le_altExp (2 * k); unfold seqA; omega
theorem add_two_le_seqB (k : ℕ) : k + 2 ≤ seqB k := by have := add_two_le_altExp (2 * k + 1); unfold seqB; omega

theorem mul_altExp_add_lt_succ {D L n : ℕ} (hD : D ≤ n) (hL : L ≤ n) : D * altExp n + L < altExp (n + 1) := by
  have hn : n ≤ altExp n := by have := add_two_le_altExp n; omega
  have hmul : D * altExp n ≤ altExp n * altExp n := Nat.mul_le_mul_right _ (hD.trans hn)
  have hsq := sq_add_self_lt_two_pow_add_two (altExp n); rw [altExp_succ]; omega

/-- Dyadic Liouville series `∑' k, 1 / 2 ^ (f k)`. -/
def dyadicSeries (f : ℕ → ℕ) : ℝ := ∑' k : ℕ, (1 : ℝ) / (2 : ℝ) ^ (f k)
/-- Exact integer numerator of the `k`-th partial sum of `dyadicSeries f`. -/
def dyadicPartialNum (f : ℕ → ℕ) (k : ℕ) : ℕ := ∑ i ∈ Finset.range (k + 1), 2 ^ (f k - f i)
/-- Rational `k`-th partial sum `dyadicPartialNum f k / 2 ^ (f k)`. -/
def dyadicPartialSum (f : ℕ → ℕ) (k : ℕ) : ℝ := (dyadicPartialNum f k : ℝ) / (2 : ℝ) ^ (f k)

theorem summable_dyadicSeries {f : ℕ → ℕ} (hf_ge : ∀ k, k + 2 ≤ f k) :
    Summable (fun k : ℕ => (1 : ℝ) / (2 : ℝ) ^ (f k)) :=
  summable_one_div_pow_of_le (by norm_num : (1 : ℝ) < 2) (fun k => (Nat.le_add_right k 2).trans (hf_ge k))

theorem dyadicPartialSum_eq_sum {f : ℕ → ℕ} (hf_mono : StrictMono f) (k : ℕ) :
    dyadicPartialSum f k = ∑ i ∈ Finset.range (k + 1), (1 : ℝ) / (2 : ℝ) ^ (f i) := by
  unfold dyadicPartialSum dyadicPartialNum; push_cast; rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hpow : (2 : ℝ) ^ (f k) = (2 : ℝ) ^ (f k - f i) * (2 : ℝ) ^ (f i) := by
    rw [← pow_add, Nat.sub_add_cancel (hf_mono.monotone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))]
  rw [hpow]; field_simp

theorem dyadicPartialSum_succ {f : ℕ → ℕ} (hf_mono : StrictMono f) (k : ℕ) :
    dyadicPartialSum f (k + 1) = dyadicPartialSum f k + (1 : ℝ) / (2 : ℝ) ^ (f (k + 1)) := by
  rw [dyadicPartialSum_eq_sum hf_mono (k + 1), dyadicPartialSum_eq_sum hf_mono k, Finset.sum_range_succ]

theorem dyadicPartialSum_strictMono {f : ℕ → ℕ} (hf_mono : StrictMono f) : StrictMono (dyadicPartialSum f) :=
  strictMono_nat_of_lt_succ fun k => by rw [dyadicPartialSum_succ hf_mono k]; linarith [show (0 : ℝ) < 1 / 2 ^ f (k + 1) by positivity]

private theorem strictMono_add_le {f : ℕ → ℕ} (hf_mono : StrictMono f) (k j : ℕ) : f k + j ≤ f (j + k) := by
  induction j with | zero => simp | succ j ih => have := hf_mono (by omega : j + k < j + 1 + k); omega

private theorem dyadicSeries_sub_eq_tsum {f : ℕ → ℕ} (hf_mono : StrictMono f) (hf_ge : ∀ k, k + 2 ≤ f k) (k : ℕ) :
    dyadicSeries f - dyadicPartialSum f k = ∑' j : ℕ, (1 : ℝ) / (2 : ℝ) ^ (f (j + (k + 1))) := by
  have hsplit := (summable_dyadicSeries hf_ge).sum_add_tsum_nat_add (k + 1)
  rw [← dyadicPartialSum_eq_sum hf_mono k] at hsplit
  change dyadicPartialSum f k + ∑' j : ℕ, (1 : ℝ) / (2 : ℝ) ^ (f (j + (k + 1))) = dyadicSeries f at hsplit
  exact (eq_sub_of_add_eq' hsplit).symm

theorem dyadicSeries_sub_partial_pos {f : ℕ → ℕ} (hf_mono : StrictMono f) (hf_ge : ∀ k, k + 2 ≤ f k) (k : ℕ) :
    0 < dyadicSeries f - dyadicPartialSum f k := by
  rw [dyadicSeries_sub_eq_tsum hf_mono hf_ge k]
  exact ((summable_nat_add_iff (f := fun i : ℕ => (1 : ℝ) / (2 : ℝ) ^ (f i)) (k + 1)).mpr
    (summable_dyadicSeries hf_ge)).tsum_pos (fun _ => by positivity) 0 (by positivity)

theorem dyadicSeries_sub_partial_le {f : ℕ → ℕ} (hf_mono : StrictMono f) (hf_ge : ∀ k, k + 2 ≤ f k) (k : ℕ) :
    dyadicSeries f - dyadicPartialSum f k ≤ (2 : ℝ) / (2 : ℝ) ^ (f (k + 1)) := by
  rw [dyadicSeries_sub_eq_tsum hf_mono hf_ge k]
  have hrem := (summable_nat_add_iff (f := fun i : ℕ => (1 : ℝ) / (2 : ℝ) ^ (f i)) (k + 1)).mpr (summable_dyadicSeries hf_ge)
  have hdom : Summable (fun j : ℕ => ((1 / 2 : ℝ) ^ j) * ((1 : ℝ) / (2 : ℝ) ^ (f (k + 1)))) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_right _
  refine (hrem.tsum_le_tsum (fun j => ?_) hdom).trans_eq (by rw [tsum_mul_right, tsum_geometric_of_lt_one (by positivity) (by norm_num)]; ring)
  rw [show ((1 / 2 : ℝ) ^ j) * ((1 : ℝ) / (2 : ℝ) ^ (f (k + 1))) = (1 : ℝ) / (2 : ℝ) ^ (f (k + 1) + j) by rw [pow_add, one_div_pow]; ring]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (strictMono_add_le hf_mono (k + 1) j))

theorem dyadicPartialSum_lt_half {f : ℕ → ℕ} (hf_mono : StrictMono f) (hf_ge : ∀ k, k + 2 ≤ f k) (k : ℕ) :
    dyadicPartialSum f k < 1 / 2 := by
  rw [dyadicPartialSum_eq_sum hf_mono k]
  have hdom : ∑ i ∈ Finset.range (k + 1), (1 : ℝ) / (2 : ℝ) ^ (f i) ≤ ∑ i ∈ Finset.range (k + 1), ((1 / 2 : ℝ) ^ i) * (1 / 4 : ℝ) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [show ((1 / 2 : ℝ) ^ i) * (1 / 4 : ℝ) = (1 : ℝ) / (2 : ℝ) ^ (i + 2) by rw [pow_add, one_div_pow]; norm_num; ring]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (hf_ge i))
  have hg : ∑ i ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ i = 2 * (1 - (1 / 2 : ℝ) ^ (k + 1)) := by rw [geom_sum_eq (by norm_num)]; ring
  have hgeom : ∑ i ∈ Finset.range (k + 1), ((1 / 2 : ℝ) ^ i) * (1 / 4 : ℝ) < 1 / 2 := by
    rw [← Finset.sum_mul, hg]; linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) by positivity]
  linarith

theorem dyadicPartialNum_lt_pow {f : ℕ → ℕ} (hf_mono : StrictMono f) (hf_ge : ∀ k, k + 2 ≤ f k) (k : ℕ) :
    dyadicPartialNum f k < 2 ^ (f k) := by
  have hlt : dyadicPartialSum f k < 1 := (dyadicPartialSum_lt_half hf_mono hf_ge k).trans (by norm_num)
  unfold dyadicPartialSum at hlt; exact_mod_cast (div_lt_one (by positivity)).mp hlt

theorem dyadicPartialSum_bounds {f : ℕ → ℕ} (hf_mono : StrictMono f) (hf_ge : ∀ k, k + 2 ≤ f k) (k : ℕ) :
    0 ≤ dyadicPartialSum f k ∧ dyadicPartialSum f k ≤ 1 :=
  ⟨by unfold dyadicPartialSum; positivity, (dyadicPartialSum_lt_half hf_mono hf_ge k).le.trans (by norm_num)⟩

theorem dyadicSeries_bounds {f : ℕ → ℕ} (hf_mono : StrictMono f) (hf_ge : ∀ k, k + 2 ≤ f k) :
    0 ≤ dyadicSeries f ∧ dyadicSeries f ≤ 1 := by
  have h0 := dyadicPartialSum_bounds hf_mono hf_ge 0; have hpos := dyadicSeries_sub_partial_pos hf_mono hf_ge 0
  have hle := dyadicSeries_sub_partial_le hf_mono hf_ge 0
  have hpow : (8 : ℝ) ≤ (2 : ℝ) ^ (f 1) := by have : (2 : ℝ) ^ 3 ≤ (2 : ℝ) ^ (f 1) := pow_le_pow_right₀ (by norm_num) (hf_ge 1); linarith
  have hsub : (2 : ℝ) / (2 : ℝ) ^ (f 1) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hhalf := dyadicPartialSum_lt_half hf_mono hf_ge 0; constructor <;> linarith

/-- First universal constant `alphaAlt = ∑' k, 2 ^ (-(seqA k))`. -/
def alphaAlt : ℝ := dyadicSeries seqA
/-- Second universal constant `betaAlt = ∑' k, 2 ^ (-(seqB k))`. -/
def betaAlt : ℝ := dyadicSeries seqB

/-! ## Section 2: Real Bivariate Evaluation, Dyadic Integrality, Lipschitz & Taylor Shift -/
/-- Ring homomorphism `ℤ[X] →+* ℝ` evaluating at `x : ℝ`. -/
def evalIntRealHom (x : ℝ) : Polynomial ℤ →+* ℝ := (Polynomial.evalRingHom x).comp (Polynomial.mapRingHom (Int.castRingHom ℝ))
/-- Ring homomorphism `ℤ[X][Y] →+* ℝ` evaluating at `(x, y) : ℝ × ℝ`. -/
def bivarEvalRealHom (x y : ℝ) : Polynomial (Polynomial ℤ) →+* ℝ := (Polynomial.evalRingHom y).comp (Polynomial.mapRingHom (evalIntRealHom x))
/-- Real bivariate evaluation `P(x, y) : ℝ` for `P : Polynomial (Polynomial ℤ)`. -/
def bivarEvalReal (x y : ℝ) (P : Polynomial (Polynomial ℤ)) : ℝ := bivarEvalRealHom x y P
@[simp] theorem evalIntRealHom_C (x : ℝ) (c : ℤ) : evalIntRealHom x (Polynomial.C c) = (c : ℝ) := by simp [evalIntRealHom]
@[simp] theorem evalIntRealHom_X (x : ℝ) : evalIntRealHom x Polynomial.X = x := by simp [evalIntRealHom]
@[simp] theorem bivarEvalReal_C (x y : ℝ) (p : Polynomial ℤ) : bivarEvalReal x y (Polynomial.C p) = evalIntRealHom x p := by simp [bivarEvalReal, bivarEvalRealHom]
@[simp] theorem bivarEvalReal_X (x y : ℝ) : bivarEvalReal x y Polynomial.X = y := by simp [bivarEvalReal, bivarEvalRealHom]
@[simp] theorem bivarEvalReal_sub (x y : ℝ) (P Q : Polynomial (Polynomial ℤ)) : bivarEvalReal x y (P - Q) = bivarEvalReal x y P - bivarEvalReal x y Q := map_sub _ _ _
@[simp] theorem bivarEvalReal_mul (x y : ℝ) (P Q : Polynomial (Polynomial ℤ)) : bivarEvalReal x y (P * Q) = bivarEvalReal x y P * bivarEvalReal x y Q := map_mul _ _ _
@[simp] theorem bivarEvalReal_pow (x y : ℝ) (P : Polynomial (Polynomial ℤ)) (n : ℕ) : bivarEvalReal x y (P ^ n) = bivarEvalReal x y P ^ n := map_pow _ _ _
theorem bivarEvalReal_sum {ι : Type*} (x y : ℝ) (s : Finset ι) (f : ι → Polynomial (Polynomial ℤ)) : bivarEvalReal x y (∑ i ∈ s, f i) = ∑ i ∈ s, bivarEvalReal x y (f i) := map_sum _ _ _

theorem ofReal_bivarEvalReal (x y : ℝ) (P : Polynomial (Polynomial ℤ)) :
    ((bivarEvalReal x y P : ℝ) : ℂ) = bivarEval (x : ℂ) (y : ℂ) P := by
  have hhom : (algebraMap ℝ ℂ).comp (bivarEvalRealHom x y) = bivarEvalHom (x : ℂ) (y : ℂ) := by
    refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext' ?_ ?_) ?_
    · ext n; simp [bivarEvalRealHom, evalIntRealHom, bivarEvalHom, evalIntHom]
    · simp [bivarEvalRealHom, evalIntRealHom, bivarEvalHom, evalIntHom]
    · simp [bivarEvalRealHom, bivarEvalHom]
  exact RingHom.congr_fun hhom P

private theorem poly_eq_sum_range_le {R : Type*} [CommRing R] (p : Polynomial R) {d : ℕ} (hd : p.natDegree ≤ d) :
    p = ∑ i ∈ Finset.range (d + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ i := by
  have hzero : ∑ i ∈ Finset.Ico (p.natDegree + 1) (d + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ i = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := (Finset.mem_Ico.mp hi).1; omega), Polynomial.C_0, zero_mul]
  calc p = ∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ i := p.as_sum_range_C_mul_X_pow
    _ = _ + 0 := (add_zero _).symm
    _ = _ := by rw [← hzero, Finset.sum_range_add_sum_Ico _ (Nat.add_le_add_right hd 1)]

theorem evalIntRealHom_eq_sum (x : ℝ) (p : Polynomial ℤ) {dX : ℕ} (hdX : p.natDegree ≤ dX) :
    evalIntRealHom x p = ∑ i ∈ Finset.range (dX + 1), ((p.coeff i : ℤ) : ℝ) * x ^ i := by
  conv_lhs => rw [poly_eq_sum_range_le p hdX, map_sum]
  exact Finset.sum_congr rfl fun i _ => by simp

theorem bivarEvalReal_eq_sum (x y : ℝ) (Q : Polynomial (Polynomial ℤ)) {dX dY : ℕ} (hdX : degX Q ≤ dX) (hdY : degY Q ≤ dY) :
    bivarEvalReal x y Q = ∑ j ∈ Finset.range (dY + 1), ∑ i ∈ Finset.range (dX + 1), (((Q.coeff j).coeff i : ℤ) : ℝ) * x ^ i * y ^ j := by
  conv_lhs => rw [poly_eq_sum_range_le Q hdY, bivarEvalReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [bivarEvalReal_mul, bivarEvalReal_C, bivarEvalReal_pow, bivarEvalReal_X,
    evalIntRealHom_eq_sum x (Q.coeff j) ((natDegree_coeff_le_degX Q j).trans hdX), Finset.sum_mul]

private theorem clear_dyadic_pow (p A d k : ℕ) (hk : k ≤ d) :
    (2 : ℝ) ^ (d * A) * ((p : ℝ) / (2 : ℝ) ^ A) ^ k = (2 : ℝ) ^ ((d - k) * A) * (p : ℝ) ^ k := by
  have hexp : d * A = (d - k) * A + k * A := by rw [← Nat.add_mul, Nat.sub_add_cancel hk]
  have hne : ((2 : ℝ) ^ A) ^ k ≠ 0 := by positivity
  rw [hexp, pow_add, pow_mul, div_pow]; field_simp [hne]; rw [pow_mul]; ring

theorem bivarEvalReal_eq_zero_of_dyadic_lt (Q : Polynomial (Polynomial ℤ)) {dX dY p q A B : ℕ}
    (hdX : degX Q ≤ dX) (hdY : degY Q ≤ dY)
    (hlt : (2 : ℝ) ^ (dX * A + dY * B) * |bivarEvalReal ((p : ℝ) / (2 : ℝ) ^ A) ((q : ℝ) / (2 : ℝ) ^ B) Q| < 1) :
    bivarEvalReal ((p : ℝ) / (2 : ℝ) ^ A) ((q : ℝ) / (2 : ℝ) ^ B) Q = 0 := by
  let x : ℝ := (p : ℝ) / (2 : ℝ) ^ A; let y : ℝ := (q : ℝ) / (2 : ℝ) ^ B
  let N : ℤ := ∑ j ∈ Finset.range (dY + 1), ∑ i ∈ Finset.range (dX + 1),
    ((Q.coeff j).coeff i) * ((2 ^ ((dX - i) * A) * p ^ i : ℕ) : ℤ) * ((2 ^ ((dY - j) * B) * q ^ j : ℕ) : ℤ)
  have hmul_eq : (2 : ℝ) ^ (dX * A + dY * B) * bivarEvalReal x y Q = (N : ℝ) := by
    rw [bivarEvalReal_eq_sum x y Q hdX hdY, Finset.mul_sum]; dsimp only [N]; push_cast
    refine Finset.sum_congr rfl fun j hj => ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hpowA := clear_dyadic_pow p A dX i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    have hpowB := clear_dyadic_pow q B dY j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    calc (2 : ℝ) ^ (dX * A + dY * B) * ((((Q.coeff j).coeff i : ℤ) : ℝ) * x ^ i * y ^ j)
        = (((Q.coeff j).coeff i : ℤ) : ℝ) * (((2 : ℝ) ^ (dX * A) * x ^ i) * ((2 : ℝ) ^ (dY * B) * y ^ j)) := by rw [pow_add]; ring
      _ = _ := by dsimp only [x, y]; rw [hpowA, hpowB]; ring
  have hN_abs : |(N : ℝ)| < 1 := by rw [← hmul_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (dX * A + dY * B))]; exact hlt
  have hN_zero : N = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hN_abs)
  rw [hN_zero, Int.cast_zero] at hmul_eq; exact (mul_eq_zero.mp hmul_eq).resolve_left (by positivity)

private theorem abs_pow_sub_pow_le_on_unit {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (n : ℕ) :
    |u ^ n - v ^ n| ≤ (n : ℝ) * |u - v| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : u ^ (n + 1) - v ^ (n + 1) = (u ^ n - v ^ n) * u + v ^ n * (u - v) := by rw [pow_succ, pow_succ]; ring
    have hu_abs : |u| ≤ 1 := by rwa [abs_of_nonneg hu0]
    have hv_pow : |v ^ n| ≤ 1 := by rw [abs_of_nonneg (pow_nonneg hv0 n)]; exact pow_le_one₀ hv0 hv1
    calc |u ^ (n + 1) - v ^ (n + 1)| ≤ |(u ^ n - v ^ n) * u| + |v ^ n * (u - v)| := by rw [hsplit]; exact abs_add_le _ _
      _ = |u ^ n - v ^ n| * |u| + |v ^ n| * |u - v| := by rw [abs_mul, abs_mul]
      _ ≤ ((n : ℝ) * |u - v|) * 1 + 1 * |u - v| := add_le_add (mul_le_mul ih hu_abs (abs_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_right hv_pow (abs_nonneg _))
      _ = ((n + 1 : ℕ) : ℝ) * |u - v| := by push_cast; ring

theorem abs_bivarEvalReal_sub_le_on_unit (Q : Polynomial (Polynomial ℤ))
    {x₁ y₁ x₂ y₂ : ℝ} (hx₁0 : 0 ≤ x₁) (hx₁1 : x₁ ≤ 1) (hy₁0 : 0 ≤ y₁) (hy₁1 : y₁ ≤ 1)
    (hx₂0 : 0 ≤ x₂) (hx₂1 : x₂ ≤ 1) (hy₂0 : 0 ≤ y₂) (hy₂1 : y₂ ≤ 1) :
    |bivarEvalReal x₁ y₁ Q - bivarEvalReal x₂ y₂ Q| ≤
      ((degX Q + 1 : ℕ) : ℝ) * ((degY Q + 1 : ℕ) : ℝ) * ((degX Q + degY Q : ℕ) : ℝ) * (bivarNorm Q : ℝ) * (|x₁ - x₂| + |y₁ - y₂|) := by
  rw [bivarEvalReal_eq_sum x₁ y₁ Q le_rfl le_rfl, bivarEvalReal_eq_sum x₂ y₂ Q le_rfl le_rfl, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j ∈ Finset.range (degY Q + 1),
        |∑ i ∈ Finset.range (degX Q + 1), (((Q.coeff j).coeff i : ℤ) : ℝ) * x₁ ^ i * y₁ ^ j -
          ∑ i ∈ Finset.range (degX Q + 1), (((Q.coeff j).coeff i : ℤ) : ℝ) * x₂ ^ i * y₂ ^ j|
      ≤ ∑ j ∈ Finset.range (degY Q + 1), ∑ i ∈ Finset.range (degX Q + 1),
          |(((Q.coeff j).coeff i : ℤ) : ℝ) * (x₁ ^ i * y₁ ^ j - x₂ ^ i * y₂ ^ j)| := by
        refine Finset.sum_le_sum fun j _ => ?_; rw [← Finset.sum_sub_distrib]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by ring_nf; rfl)
    _ ≤ ∑ _j ∈ Finset.range (degY Q + 1), ∑ _i ∈ Finset.range (degX Q + 1),
          ((degX Q + degY Q : ℕ) : ℝ) * (bivarNorm Q : ℝ) * (|x₁ - x₂| + |y₁ - y₂|) := by
        refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun i hi => ?_
        have hi_le : i ≤ degX Q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hj_le : j ≤ degY Q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hc : |(((Q.coeff j).coeff i : ℤ) : ℝ)| ≤ (bivarNorm Q : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]; exact_mod_cast natAbs_coeff_coeff_le_bivarNorm Q j i
        have hxy : |x₁ ^ i * y₁ ^ j - x₂ ^ i * y₂ ^ j| ≤ ((degX Q + degY Q : ℕ) : ℝ) * (|x₁ - x₂| + |y₁ - y₂|) := by
          have hsplit : x₁ ^ i * y₁ ^ j - x₂ ^ i * y₂ ^ j = (x₁ ^ i - x₂ ^ i) * y₁ ^ j + x₂ ^ i * (y₁ ^ j - y₂ ^ j) := by ring
          have hy₁p : |y₁ ^ j| ≤ 1 := by rw [abs_of_nonneg (pow_nonneg hy₁0 j)]; exact pow_le_one₀ hy₁0 hy₁1
          have hx₂p : |x₂ ^ i| ≤ 1 := by rw [abs_of_nonneg (pow_nonneg hx₂0 i)]; exact pow_le_one₀ hx₂0 hx₂1
          have hiR : (i : ℝ) ≤ ((degX Q + degY Q : ℕ) : ℝ) := by exact_mod_cast (by omega : i ≤ degX Q + degY Q)
          have hjR : (j : ℝ) ≤ ((degX Q + degY Q : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ degX Q + degY Q)
          calc |x₁ ^ i * y₁ ^ j - x₂ ^ i * y₂ ^ j| ≤ |(x₁ ^ i - x₂ ^ i) * y₁ ^ j| + |x₂ ^ i * (y₁ ^ j - y₂ ^ j)| := by rw [hsplit]; exact abs_add_le _ _
            _ = |x₁ ^ i - x₂ ^ i| * |y₁ ^ j| + |x₂ ^ i| * |y₁ ^ j - y₂ ^ j| := by rw [abs_mul, abs_mul]
            _ ≤ ((i : ℝ) * |x₁ - x₂|) * 1 + 1 * ((j : ℝ) * |y₁ - y₂|) :=
                add_le_add (mul_le_mul (abs_pow_sub_pow_le_on_unit hx₁0 hx₁1 hx₂0 hx₂1 i) hy₁p (abs_nonneg _) (by positivity))
                  (mul_le_mul hx₂p (abs_pow_sub_pow_le_on_unit hy₁0 hy₁1 hy₂0 hy₂1 j) (abs_nonneg _) zero_le_one)
            _ ≤ ((degX Q + degY Q : ℕ) : ℝ) * |x₁ - x₂| + ((degX Q + degY Q : ℕ) : ℝ) * |y₁ - y₂| :=
                add_le_add (by rw [mul_one]; exact mul_le_mul_of_nonneg_right hiR (abs_nonneg _))
                  (by rw [one_mul]; exact mul_le_mul_of_nonneg_right hjR (abs_nonneg _))
            _ = _ := by ring
        rw [abs_mul]; exact (mul_le_mul hc hxy (abs_nonneg _) (Nat.cast_nonneg _)).trans_eq (by ring)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- `Y`-Taylor shift polynomial `∑_{m=0}^{degY P} C(m, j) * P_m(X) * Y^(m - j)`. -/
def taylorCoeffY (P : Polynomial (Polynomial ℤ)) (j : ℕ) : Polynomial (Polynomial ℤ) :=
  ∑ m ∈ Finset.range (degY P + 1), Polynomial.C (Polynomial.C ((m.choose j : ℕ) : ℤ) * P.coeff m) * Polynomial.X ^ (m - j)

theorem degX_taylorCoeffY_le (P : Polynomial (Polynomial ℤ)) (j : ℕ) : degX (taylorCoeffY P j) ≤ degX P := by
  refine degX_sum_le_of_forall_le _ _ _ fun m _ => degX_le_iff.mpr fun l => ?_
  rw [Polynomial.coeff_C_mul_X_pow]; split_ifs
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_coeff_le_degX P m)
  · simp

theorem degY_taylorCoeffY_le (P : Polynomial (Polynomial ℤ)) (j : ℕ) : degY (taylorCoeffY P j) ≤ degY P := by
  refine degY_sum_le_of_forall_le _ _ _ fun m hm => ?_
  have hm_le : m ≤ degY P := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  unfold degY; refine (Polynomial.natDegree_mul_le).trans ?_
  rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]; change m ≤ P.natDegree at hm_le; omega

theorem abs_bivarEvalReal_taylorCoeffY_le_on_unit (P : Polynomial (Polynomial ℤ)) (j : ℕ)
    {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |bivarEvalReal x y (taylorCoeffY P j)| ≤ ((degY P + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (degY P) * ((degX P + 1 : ℕ) : ℝ) * (bivarNorm P : ℝ) := by
  have hev : bivarEvalReal x y (taylorCoeffY P j) =
      ∑ m ∈ Finset.range (degY P + 1), ((m.choose j : ℕ) : ℝ) * evalIntRealHom x (P.coeff m) * y ^ (m - j) := by
    rw [taylorCoeffY, bivarEvalReal_sum]; refine Finset.sum_congr rfl fun m _ => ?_
    rw [bivarEvalReal_mul, bivarEvalReal_C, bivarEvalReal_pow, bivarEvalReal_X, map_mul, evalIntRealHom_C]; norm_cast
  rw [hev]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ m ∈ Finset.range (degY P + 1), |((m.choose j : ℕ) : ℝ) * evalIntRealHom x (P.coeff m) * y ^ (m - j)|
      ≤ ∑ _m ∈ Finset.range (degY P + 1), (2 : ℝ) ^ (degY P) * (((degX P + 1 : ℕ) : ℝ) * (bivarNorm P : ℝ)) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hm_le : m ≤ degY P := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hch : |((m.choose j : ℕ) : ℝ)| ≤ (2 : ℝ) ^ (degY P) := by
          rw [abs_of_nonneg (Nat.cast_nonneg _)]
          have hle2m : m.choose j ≤ 2 ^ m := by
            by_cases hjm : j ≤ m
            · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))).trans (Nat.sum_range_choose m).le
            · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
          exact_mod_cast hle2m.trans (Nat.pow_le_pow_right (by omega) hm_le)
        have hev_m : |evalIntRealHom x (P.coeff m)| ≤ ((degX P + 1 : ℕ) : ℝ) * (bivarNorm P : ℝ) := by
          rw [evalIntRealHom_eq_sum x (P.coeff m) (natDegree_coeff_le_degX P m)]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ i ∈ Finset.range (degX P + 1), |(((P.coeff m).coeff i : ℤ) : ℝ) * x ^ i|
              ≤ ∑ _i ∈ Finset.range (degX P + 1), (bivarNorm P : ℝ) := Finset.sum_le_sum fun i _ => by
                have hc : |(((P.coeff m).coeff i : ℤ) : ℝ)| ≤ (bivarNorm P : ℝ) := by
                  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]; exact_mod_cast natAbs_coeff_coeff_le_bivarNorm P m i
                have hx : |x ^ i| ≤ 1 := by rw [abs_of_nonneg (pow_nonneg hx0 i)]; exact pow_le_one₀ hx0 hx1
                rw [abs_mul]; exact (mul_le_mul hc hx (abs_nonneg _) (Nat.cast_nonneg _)).trans_eq (mul_one _)
            _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
        have hyp : |y ^ (m - j)| ≤ 1 := by rw [abs_of_nonneg (pow_nonneg hy0 (m - j))]; exact pow_le_one₀ hy0 hy1
        rw [abs_mul, abs_mul]; exact (mul_le_mul (mul_le_mul hch hev_m (abs_nonneg _) (by positivity)) hyp (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

theorem bivarEvalReal_add_right (P : Polynomial (Polynomial ℤ)) (x y h : ℝ) :
    bivarEvalReal x (y + h) P = ∑ j ∈ Finset.range (degY P + 1), bivarEvalReal x y (taylorCoeffY P j) * h ^ j := by
  have hP : P = ∑ m ∈ Finset.range (degY P + 1), Polynomial.C (P.coeff m) * Polynomial.X ^ m := P.as_sum_range_C_mul_X_pow
  conv_lhs => rw [hP, bivarEvalReal_sum]
  have hrhs_term : ∀ j, bivarEvalReal x y (taylorCoeffY P j) * h ^ j =
      ∑ m ∈ Finset.range (degY P + 1), evalIntRealHom x (P.coeff m) * (h ^ j * y ^ (m - j) * (m.choose j : ℝ)) := fun j => by
    rw [taylorCoeffY, bivarEvalReal_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => ?_
    rw [bivarEvalReal_mul, bivarEvalReal_C, bivarEvalReal_pow, bivarEvalReal_X, map_mul, evalIntRealHom_C]; push_cast; ring
  simp_rw [hrhs_term]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m hm => ?_
  have hm_le : m ≤ degY P := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [bivarEvalReal_mul, bivarEvalReal_C, bivarEvalReal_pow, bivarEvalReal_X, add_comm y h, add_pow h y m, Finset.mul_sum]
  exact Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ degY P + 1)) fun j _ hj => by
    rw [Finset.mem_range, not_lt] at hj; rw [Nat.choose_eq_zero_of_lt hj, Nat.cast_zero, mul_zero, mul_zero]

/-! ## Section 3: Four-Step Taylor Algebraic Independence Proof -/

theorem poly_real_eq_zero_of_eval_zero_at_strictMono (p : Polynomial ℝ) {u : ℕ → ℝ}
    (hu : StrictMono u) (heval : ∀ k : ℕ, p.eval (u k) = 0) : p = 0 :=
  Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p
    (fun (a b : Fin (p.natDegree + 1)) hab => Fin.ext (hu.injective hab)) (fun m => heval (m : ℕ)) (by simp)

private theorem taylor_step2_vanish (P : Polynomial (Polynomial ℤ))
    (heval : bivarEvalReal alphaAlt betaAlt P = 0) {L_pow k : ℕ}
    (hC_lip_lt : 4 * (((degX P + 1 : ℕ) : ℝ) * ((degY P + 1 : ℕ) : ℝ) * ((degX P + degY P : ℕ) : ℝ) * (bivarNorm P : ℝ)) < (2 : ℝ) ^ L_pow)
    (hexp : degX P * seqA (k + 1) + degY P * seqB (k + 1) + L_pow < seqA (k + 2)) :
    bivarEvalReal (dyadicPartialSum seqA (k + 1)) (dyadicPartialSum seqB (k + 1)) P = 0 := by
  let x := dyadicPartialSum seqA (k + 1); let y1 := dyadicPartialSum seqB (k + 1)
  have hα_bds := dyadicSeries_bounds seqA_strictMono add_two_le_seqA; have hβ_bds := dyadicSeries_bounds seqB_strictMono add_two_le_seqB
  have hx_bds := dyadicPartialSum_bounds seqA_strictMono add_two_le_seqA (k + 1); have hy1_bds := dyadicPartialSum_bounds seqB_strictMono add_two_le_seqB (k + 1)
  have hsub := abs_bivarEvalReal_sub_le_on_unit P hx_bds.1 hx_bds.2 hy1_bds.1 hy1_bds.2 hα_bds.1 hα_bds.2 hβ_bds.1 hβ_bds.2
  rw [show bivarEvalReal (dyadicSeries seqA) (dyadicSeries seqB) P = 0 from heval, sub_zero] at hsub
  have hx_err : |x - dyadicSeries seqA| ≤ (2 : ℝ) / (2 : ℝ) ^ (seqA (k + 2)) := by
    rw [abs_sub_comm, abs_of_pos (dyadicSeries_sub_partial_pos seqA_strictMono add_two_le_seqA (k + 1))]
    exact dyadicSeries_sub_partial_le seqA_strictMono add_two_le_seqA (k + 1)
  have hy_err : |y1 - dyadicSeries seqB| ≤ (2 : ℝ) / (2 : ℝ) ^ (seqA (k + 2)) := by
    rw [abs_sub_comm, abs_of_pos (dyadicSeries_sub_partial_pos seqB_strictMono add_two_le_seqB (k + 1))]
    exact (dyadicSeries_sub_partial_le seqB_strictMono add_two_le_seqB (k + 1)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) (altExp_strictMono.monotone (by omega : 2 * (k + 2) ≤ 2 * (k + 2) + 1))))
  have htot : |bivarEvalReal x y1 P| ≤ (4 * (((degX P + 1 : ℕ) : ℝ) * ((degY P + 1 : ℕ) : ℝ) * ((degX P + degY P : ℕ) : ℝ) * (bivarNorm P : ℝ))) / (2 : ℝ) ^ (seqA (k + 2)) :=
    (hsub.trans (mul_le_mul_of_nonneg_left (add_le_add hx_err hy_err) (by positivity))).trans_eq (by ring)
  refine bivarEvalReal_eq_zero_of_dyadic_lt P le_rfl le_rfl ?_
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (degX P * seqA (k + 1) + degY P * seqB (k + 1)) := by positivity
  have hlt_num : (2 : ℝ) ^ (degX P * seqA (k + 1) + degY P * seqB (k + 1)) *
      (4 * (((degX P + 1 : ℕ) : ℝ) * ((degY P + 1 : ℕ) : ℝ) * ((degX P + degY P : ℕ) : ℝ) * (bivarNorm P : ℝ))) < (2 : ℝ) ^ (seqA (k + 2)) := by
    refine lt_trans ?_ (pow_lt_pow_right₀ (by norm_num) hexp)
    rw [pow_add (2 : ℝ) (degX P * seqA (k + 1) + degY P * seqB (k + 1)) L_pow]; exact mul_lt_mul_of_pos_left hC_lip_lt h2pos
  calc _ ≤ (2 : ℝ) ^ (degX P * seqA (k + 1) + degY P * seqB (k + 1)) *
          ((4 * (((degX P + 1 : ℕ) : ℝ) * ((degY P + 1 : ℕ) : ℝ) * ((degX P + degY P : ℕ) : ℝ) * (bivarNorm P : ℝ))) / (2 : ℝ) ^ (seqA (k + 2))) :=
        mul_le_mul_of_nonneg_left htot h2pos.le
    _ < 1 := by rw [mul_div_assoc', div_lt_one (by positivity)]; exact hlt_num

private theorem taylor_step3_vanish (P : Polynomial (Polynomial ℤ)) {L_pow k : ℕ}
    (hstep2 : bivarEvalReal (dyadicPartialSum seqA (k + 1)) (dyadicPartialSum seqB k + (1 : ℝ) / (2 : ℝ) ^ (seqB (k + 1))) P = 0)
    (hMP_lt : ((degY P + 1 : ℕ) : ℝ) * (((degY P + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (degY P) * ((degX P + 1 : ℕ) : ℝ) * (bivarNorm P : ℝ)) < (2 : ℝ) ^ L_pow)
    (hexp : degX P * seqA (k + 1) + degY P * seqB k + L_pow < seqB (k + 1)) :
    ∀ j ≤ degY P, bivarEvalReal (dyadicPartialSum seqA (k + 1)) (dyadicPartialSum seqB k) (taylorCoeffY P j) = 0 := by
  let x := dyadicPartialSum seqA (k + 1); let y := dyadicPartialSum seqB k; let h : ℝ := (1 : ℝ) / (2 : ℝ) ^ (seqB (k + 1))
  have hx_bds := dyadicPartialSum_bounds seqA_strictMono add_two_le_seqA (k + 1)
  have hy_bds := dyadicPartialSum_bounds seqB_strictMono add_two_le_seqB k
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hh_le1 : h ≤ 1 := by dsimp [h]; rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  intro j hj; induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hsum_zero : ∑ r ∈ Finset.range (degY P + 1), bivarEvalReal x y (taylorCoeffY P r) * h ^ r = 0 := by
      rw [← bivarEvalReal_add_right P x y h]; exact hstep2
    have hsplit_j : ∑ r ∈ Finset.range (degY P + 1), bivarEvalReal x y (taylorCoeffY P r) * h ^ r =
        (∑ r ∈ Finset.range j, bivarEvalReal x y (taylorCoeffY P r) * h ^ r) + bivarEvalReal x y (taylorCoeffY P j) * h ^ j +
          ∑ r ∈ Finset.Ico (j + 1) (degY P + 1), bivarEvalReal x y (taylorCoeffY P r) * h ^ r := by
      have h1 := Finset.sum_range_add_sum_Ico (fun r => bivarEvalReal x y (taylorCoeffY P r) * h ^ r) (by omega : j ≤ degY P + 1)
      have h2 := Finset.sum_eq_sum_Ico_succ_bot (by omega : j < degY P + 1) (fun r => bivarEvalReal x y (taylorCoeffY P r) * h ^ r)
      linarith
    have hprefix_zero : ∑ r ∈ Finset.range j, bivarEvalReal x y (taylorCoeffY P r) * h ^ r = 0 :=
      Finset.sum_eq_zero fun r hr => by have hrt : r < j := Finset.mem_range.mp hr; rw [ih r hrt (by omega), zero_mul]
    rw [hsplit_j, hprefix_zero, zero_add] at hsum_zero
    have hterm_eq := eq_neg_of_add_eq_zero_left hsum_zero
    have hhj_pos : 0 < h ^ j := pow_pos hh_pos j
    have htail_bd : |bivarEvalReal x y (taylorCoeffY P j)| * h ^ j ≤
        ((degY P + 1 : ℕ) : ℝ) * (((degY P + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (degY P) * ((degX P + 1 : ℕ) : ℝ) * (bivarNorm P : ℝ)) * h * h ^ j := by
      conv_lhs => rw [← abs_of_pos hhj_pos, ← abs_mul, hterm_eq, abs_neg]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ r ∈ Finset.Ico (j + 1) (degY P + 1), |bivarEvalReal x y (taylorCoeffY P r) * h ^ r|
          ≤ ∑ _r ∈ Finset.Ico (j + 1) (degY P + 1), (((degY P + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (degY P) * ((degX P + 1 : ℕ) : ℝ) * (bivarNorm P : ℝ)) * h * h ^ j := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hpow_le : |h ^ r| ≤ h * h ^ j := by
              rw [abs_of_pos (pow_pos hh_pos r), show r = (j + 1) + (r - (j + 1)) from (Nat.add_sub_cancel' (Finset.mem_Ico.mp hr).1).symm, pow_add, pow_succ']
              exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hh_pos.le hh_le1) (by positivity)).trans_eq (mul_one _)
            rw [abs_mul]; exact (mul_le_mul (abs_bivarEvalReal_taylorCoeffY_le_on_unit P r hx_bds.1 hx_bds.2 hy_bds.1 hy_bds.2) hpow_le (abs_nonneg _) (by positivity)).trans_eq (by ring)
        _ ≤ ((degY P + 1 : ℕ) : ℝ) * ((((degY P + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (degY P) * ((degX P + 1 : ℕ) : ℝ) * (bivarNorm P : ℝ)) * h * h ^ j) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : degY P + 1 - (j + 1) ≤ degY P + 1)) (by positivity)
        _ = _ := by ring
    have hcj_bd : |bivarEvalReal x y (taylorCoeffY P j)| ≤
        ((degY P + 1 : ℕ) : ℝ) * (((degY P + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (degY P) * ((degX P + 1 : ℕ) : ℝ) * (bivarNorm P : ℝ)) / (2 : ℝ) ^ (seqB (k + 1)) :=
      (le_of_mul_le_mul_right htail_bd hhj_pos).trans_eq (by dsimp [h]; ring)
    refine bivarEvalReal_eq_zero_of_dyadic_lt (taylorCoeffY P j) (degX_taylorCoeffY_le P j) (degY_taylorCoeffY_le P j) ?_
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (degX P * seqA (k + 1) + degY P * seqB k) := by positivity
    have hlt_num : (2 : ℝ) ^ (degX P * seqA (k + 1) + degY P * seqB k) *
        (((degY P + 1 : ℕ) : ℝ) * (((degY P + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (degY P) * ((degX P + 1 : ℕ) : ℝ) * (bivarNorm P : ℝ))) < (2 : ℝ) ^ (seqB (k + 1)) := by
      refine lt_trans ?_ (pow_lt_pow_right₀ (by norm_num) hexp)
      rw [pow_add (2 : ℝ) (degX P * seqA (k + 1) + degY P * seqB k) L_pow]; exact mul_lt_mul_of_pos_left hMP_lt h2pos
    calc _ ≤ (2 : ℝ) ^ (degX P * seqA (k + 1) + degY P * seqB k) *
            ((((degY P + 1 : ℕ) : ℝ) * (((degY P + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (degY P) * ((degX P + 1 : ℕ) : ℝ) * (bivarNorm P : ℝ))) / (2 : ℝ) ^ (seqB (k + 1))) :=
          mul_le_mul_of_nonneg_left hcj_bd h2pos.le
      _ < 1 := by rw [mul_div_assoc', div_lt_one (by positivity)]; exact hlt_num

theorem eq_zero_of_bivarEvalReal_alphaAlt_betaAlt_eq_zero
    {P : Polynomial (Polynomial ℤ)} (heval : bivarEvalReal alphaAlt betaAlt P = 0) : P = 0 := by
  let D : ℕ := degX P + degY P
  let C_lip : ℝ := ((degX P + 1 : ℕ) : ℝ) * ((degY P + 1 : ℕ) : ℝ) * (D : ℝ) * (bivarNorm P : ℝ)
  let M_P : ℝ := ((degY P + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (degY P) * ((degX P + 1 : ℕ) : ℝ) * (bivarNorm P : ℝ)
  let L_pow : ℕ := Nat.ceil (4 * C_lip) + Nat.ceil (((degY P + 1 : ℕ) : ℝ) * M_P) + 1
  have hceil_lt : ∀ z : ℝ, Nat.ceil z < L_pow → z < (2 : ℝ) ^ L_pow := fun z hlt => by
    have h1 : z ≤ (Nat.ceil z : ℝ) := Nat.le_ceil z
    have h2 : (Nat.ceil z : ℝ) < (2 : ℝ) ^ L_pow := by exact_mod_cast hlt.trans Nat.lt_two_pow_self
    linarith
  have hC_lip_lt := hceil_lt (4 * C_lip) (by dsimp [L_pow]; omega)
  have hMP_lt := hceil_lt (((degY P + 1 : ℕ) : ℝ) * M_P) (by dsimp [L_pow]; omega)
  let K₀ : ℕ := max D L_pow + 1
  have hvanish_taylor : ∀ k ≥ K₀, ∀ j ≤ degY P,
      bivarEvalReal (dyadicPartialSum seqA (k + 1)) (dyadicPartialSum seqB k) (taylorCoeffY P j) = 0 := by
    intro k hk
    have hD_n2 : D ≤ 2 * k + 2 := by dsimp [K₀] at hk; omega
    have hL_n2 : L_pow ≤ 2 * k + 2 := by dsimp [K₀] at hk; omega
    have hexp2 : degX P * seqA (k + 1) + degY P * seqB (k + 1) + L_pow < seqA (k + 2) := by
      have hAB : seqA (k + 1) ≤ seqB (k + 1) := altExp_strictMono.monotone (by omega : 2 * (k + 1) ≤ 2 * (k + 1) + 1)
      have h1 : degX P * seqA (k + 1) + degY P * seqB (k + 1) ≤ D * altExp (2 * k + 3) := by
        rw [← show seqB (k + 1) = altExp (2 * k + 3) from congrArg altExp (by omega)]
        exact (Nat.add_le_add (Nat.mul_le_mul_left _ hAB) le_rfl).trans_eq (by dsimp [D]; ring)
      have h2 := mul_altExp_add_lt_succ (by omega : D ≤ 2 * k + 3) (by omega : L_pow ≤ 2 * k + 3)
      rw [show seqA (k + 2) = altExp (2 * k + 3 + 1) from congrArg altExp (by omega)]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_right h1 L_pow) h2
    have hexp3 : degX P * seqA (k + 1) + degY P * seqB k + L_pow < seqB (k + 1) := by
      have hBle : seqB k ≤ altExp (2 * k + 2) := altExp_strictMono.monotone (by omega)
      have h1 : degX P * altExp (2 * k + 2) + degY P * seqB k ≤ D * altExp (2 * k + 2) := by
        calc _ ≤ degX P * altExp (2 * k + 2) + degY P * altExp (2 * k + 2) := Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ hBle)
          _ = D * altExp (2 * k + 2) := by dsimp [D]; ring
      have h2 := mul_altExp_add_lt_succ hD_n2 hL_n2
      change degX P * altExp (2 * k + 2) + degY P * seqB k + L_pow < altExp (2 * k + 2 + 1)
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_right h1 L_pow) h2
    have hstep2 := taylor_step2_vanish P heval hC_lip_lt hexp2
    rw [dyadicPartialSum_succ seqB_strictMono k] at hstep2
    exact taylor_step3_vanish P hstep2 hMP_lt hexp3
  have hpolyY_zero : ∀ k ≥ K₀, P.map (evalIntRealHom (dyadicPartialSum seqA (k + 1))) = 0 := fun k hk =>
    poly_real_eq_zero_of_eval_zero_at_strictMono _ (fun _ _ hab => Nat.cast_lt.mpr hab) fun n => by
      have hev_eq : (P.map (evalIntRealHom (dyadicPartialSum seqA (k + 1)))).eval (n : ℝ) =
          bivarEvalReal (dyadicPartialSum seqA (k + 1)) (n : ℝ) P := by simp [bivarEvalReal, bivarEvalRealHom, Polynomial.eval_map]
      rw [hev_eq, show (n : ℝ) = dyadicPartialSum seqB k + ((n : ℝ) - dyadicPartialSum seqB k) by ring, bivarEvalReal_add_right]
      exact Finset.sum_eq_zero fun j hj => by rw [hvanish_taylor k hk j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), zero_mul]
  ext j i
  have hcoeff_poly : (P.coeff j).map (Int.castRingHom ℝ) = 0 :=
    poly_real_eq_zero_of_eval_zero_at_strictMono _ (fun a b hab => dyadicPartialSum_strictMono seqA_strictMono (by omega : K₀ + a + 1 < K₀ + b + 1)) fun n => by
      have h0 := congrArg (fun q : Polynomial ℝ => q.coeff j) (hpolyY_zero (K₀ + n) (by omega))
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at h0; simpa [evalIntRealHom] using h0
  have hc0 := congrArg (fun q : Polynomial ℝ => q.coeff i) hcoeff_poly
  rw [Polynomial.coeff_map, Polynomial.coeff_zero, Int.coe_castRingHom] at hc0; simpa using Int.cast_injective (α := ℝ) hc0

theorem algebraicIndependent_of_bivarEval_ne_zero {α β : ℝ}
    (h : ∀ P : Polynomial (Polynomial ℤ), P ≠ 0 → bivarEval (α : ℂ) (β : ℂ) P ≠ 0) :
    AlgebraicIndependent ℚ ![α, β] := by
  have hα_int : Transcendental ℤ α := by
    intro ⟨p, hp_ne, hp_eval⟩; apply h (Polynomial.C p) (Polynomial.C_ne_zero.mpr hp_ne)
    rw [bivarEval_C, evalIntHom_apply]
    have hmap := Polynomial.aeval_algHom_apply ((Algebra.ofId ℝ ℂ).restrictScalars ℤ) α p
    have hcoe : Polynomial.aeval (α : ℂ) p = ((Polynomial.aeval α p : ℝ) : ℂ) := by simpa using hmap
    rw [hcoe, hp_eval, Complex.ofReal_zero]
  have hαC : Transcendental ℚ (α : ℂ) := not_isAlgebraic_rat_complex_of_transcendental_int hα_int
  have hβ_tr : Transcendental (IntermediateField.adjoin ℚ {(α : ℂ)}) (β : ℂ) := by
    intro ⟨q, hq_ne, hq_eval⟩
    have hfrac : ∀ j : Fin (q.natDegree + 1), ∃ Pn Qd : ℤ[X], Polynomial.aeval (α : ℂ) Qd ≠ 0 ∧
        ((q.coeff (j : ℕ) : IntermediateField.adjoin ℚ {(α : ℂ)}) : ℂ) * Polynomial.aeval (α : ℂ) Qd = Polynomial.aeval (α : ℂ) Pn :=
      fun j => exists_int_poly_frac (α : ℂ) (q.coeff (j : ℕ)).2
    choose Pn Qd hQd hPQ using hfrac
    let B : ℤ[X] := ∏ j : Fin (q.natDegree + 1), Qd j
    let Num : Fin (q.natDegree + 1) → ℤ[X] := fun j => Pn j * ∏ k ∈ Finset.univ.erase j, Qd k
    have hB_ne : Polynomial.aeval (α : ℂ) B ≠ 0 := by dsimp only [B]; rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun j _ => hQd j
    have hNum_eq : ∀ j : Fin (q.natDegree + 1), ((q.coeff (j : ℕ) : IntermediateField.adjoin ℚ {(α : ℂ)}) : ℂ) * Polynomial.aeval (α : ℂ) B = Polynomial.aeval (α : ℂ) (Num j) := fun j => by
      have hsplit := (Finset.mul_prod_erase Finset.univ Qd (Finset.mem_univ j)).symm
      dsimp only [Num]; rw [show B = ∏ j : Fin (q.natDegree + 1), Qd j from rfl, hsplit, map_mul, map_mul, ← mul_assoc, hPQ j]
    let P : Polynomial (Polynomial ℤ) := ∑ j : Fin (q.natDegree + 1), Polynomial.C (Num j) * Polynomial.X ^ (j : ℕ)
    have hP_coeff : ∀ k : ℕ, P.coeff k = if hk : k < q.natDegree + 1 then Num ⟨k, hk⟩ else 0 := fun k => by
      have hsum : P.coeff k = ∑ j : Fin (q.natDegree + 1), (Polynomial.C (Num j) * Polynomial.X ^ (j : ℕ)).coeff k :=
        map_sum (Polynomial.lcoeff (Polynomial ℤ) k) _ _
      rw [hsum]; simp_rw [Polynomial.coeff_C_mul_X_pow]; split_ifs with hk
      · rw [Finset.sum_eq_single ⟨k, hk⟩]
        · simp
        · intro b _ hb; simp [show k ≠ (b : ℕ) from fun heq => hb (Fin.ext heq.symm)]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · exact Finset.sum_eq_zero fun b _ => by simp [show k ≠ (b : ℕ) from fun heq => hk (heq ▸ b.isLt)]
    have hP_ne : P ≠ 0 := fun h0 => by
      apply hq_ne; ext k; by_cases hk : k < q.natDegree + 1
      · have hPk := congrArg (fun r : Polynomial (Polynomial ℤ) => r.coeff k) h0
        rw [hP_coeff, dite_eq_left hk, Polynomial.coeff_zero] at hPk
        have hNum0 : Polynomial.aeval (α : ℂ) (Num ⟨k, hk⟩) = 0 := by rw [hPk, map_zero]
        rw [← hNum_eq ⟨k, hk⟩] at hNum0; simpa using Subtype.ext ((mul_eq_zero.mp hNum0).resolve_right hB_ne)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.coeff_zero]
    have hP_eval : bivarEval (α : ℂ) (β : ℂ) P = 0 := by
      have hev_P : bivarEval (α : ℂ) (β : ℂ) P = ∑ j : Fin (q.natDegree + 1), Polynomial.aeval (α : ℂ) (Num j) * (β : ℂ) ^ (j : ℕ) := by
        simp only [P, bivarEval_sum, bivarEval_mul, bivarEval_pow, bivarEval_C, evalIntHom_apply, bivarEval_X]
      have hev_q : Polynomial.aeval (β : ℂ) q = ∑ j : Fin (q.natDegree + 1), ((q.coeff (j : ℕ) : IntermediateField.adjoin ℚ {(α : ℂ)}) : ℂ) * (β : ℂ) ^ (j : ℕ) := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
        have hsum_eq : q.sum (fun e a => algebraMap (IntermediateField.adjoin ℚ {(α : ℂ)}) ℂ a * (β : ℂ) ^ e) =
            ∑ e ∈ Finset.range (q.natDegree + 1), ((q.coeff e : IntermediateField.adjoin ℚ {(α : ℂ)}) : ℂ) * (β : ℂ) ^ e := by
          unfold Polynomial.sum; exact Finset.sum_subset (fun e he => Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp e he)))
            fun e _ he => by dsimp only; rw [Polynomial.notMem_support_iff.mp he, map_zero, zero_mul]
        rw [hsum_eq, ← Fin.sum_univ_eq_sum_range]
      rw [hev_P]; calc _ = ∑ j : Fin (q.natDegree + 1), ((q.coeff (j : ℕ) : IntermediateField.adjoin ℚ {(α : ℂ)}) : ℂ) * Polynomial.aeval (α : ℂ) B * (β : ℂ) ^ (j : ℕ) :=
            Finset.sum_congr rfl fun j _ => by rw [hNum_eq j]
        _ = Polynomial.aeval (α : ℂ) B * ∑ j : Fin (q.natDegree + 1), ((q.coeff (j : ℕ) : IntermediateField.adjoin ℚ {(α : ℂ)}) : ℂ) * (β : ℂ) ^ (j : ℕ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ = Polynomial.aeval (α : ℂ) B * Polynomial.aeval (β : ℂ) q := by rw [← hev_q]
        _ = 0 := by rw [hq_eval, mul_zero]
    exact h P hP_ne hP_eval
  have hC := algebraicIndependent_pair_of_transcendental hαC hβ_tr
  rw [← AlgHom.algebraicIndependent_iff (IsScalarTower.toAlgHom ℚ ℝ ℂ) (algebraMap ℝ ℂ).injective]
  convert hC using 1; funext i; fin_cases i <;> rfl

/-- **Stage Gate 1:** The explicit alternating dyadic Liouville pair `(alphaAlt, betaAlt)` is algebraically independent over `ℚ`. -/
theorem algIndep_alternating_liouville_pair : AlgebraicIndependent ℚ ![alphaAlt, betaAlt] := by
  refine algebraicIndependent_of_bivarEval_ne_zero fun P hP h0 => hP ?_
  apply eq_zero_of_bivarEvalReal_alphaAlt_betaAlt_eq_zero
  apply Complex.ofReal_injective; rw [ofReal_bivarEvalReal, h0, Complex.ofReal_zero]

/-! ## Section 4: Universal Alternating Polynomial Sequence & Main Barrier (`∀ σ ≥ 1, ∀ E`) -/
/-- Linear polynomial in `X` vanishing rapidly at `alphaAlt`. -/
def polyX (k : ℕ) : Polynomial (Polynomial ℤ) :=
  Polynomial.C (Polynomial.C ((2 ^ (seqA k) : ℕ) : ℤ) * Polynomial.X - Polynomial.C (dyadicPartialNum seqA k : ℤ))
/-- Linear polynomial in `Y` vanishing rapidly at `betaAlt`. -/
def polyY (k : ℕ) : Polynomial (Polynomial ℤ) :=
  Polynomial.C (Polynomial.C ((2 ^ (seqB k) : ℕ) : ℤ)) * Polynomial.X - Polynomial.C (Polynomial.C (dyadicPartialNum seqB k : ℤ))
/-- Alternating sequence of bivariate integer polynomials indexed by `n : ℕ`. -/
def altPoly (n : ℕ) : Polynomial (Polynomial ℤ) := if n % 2 = 0 then polyX (n / 2) else polyY (n / 2)

theorem altPoly_ne_zero (n : ℕ) : altPoly n ≠ 0 := by
  unfold altPoly; split_ifs
  · intro h0; have hc := congrArg (fun P : Polynomial (Polynomial ℤ) => (P.coeff 0).coeff 1) h0
    rw [polyX, Polynomial.coeff_C_zero, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, ite_eq_left rfl, Polynomial.coeff_C] at hc; simp at hc
  · intro h0; have hc := congrArg (fun P : Polynomial (Polynomial ℤ) => (P.coeff 1).coeff 0) h0
    rw [polyY, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, ite_eq_left rfl, Polynomial.coeff_C, ite_eq_right (by omega), sub_zero, Polynomial.coeff_C_zero] at hc; simp at hc

theorem degX_altPoly_le (n : ℕ) : degX (altPoly n) ≤ 1 := by
  unfold altPoly; split_ifs
  · rw [polyX, degX_C]; exact (Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  · refine degX_le_iff.mpr fun j => ?_; rw [polyY, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]; rcases j with _ | _ | j <;> simp

theorem degY_altPoly_le (n : ℕ) : degY (altPoly n) ≤ 1 := by
  unfold altPoly; split_ifs
  · rw [polyX, degY_C]; omega
  · unfold degY; rw [polyY]; exact (Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))

theorem bivarNorm_altPoly_le (n : ℕ) : bivarNorm (altPoly n) ≤ 2 ^ (altExp n) := by
  unfold altPoly; split_ifs with hpar
  · have heven : 2 * (n / 2) = n := by omega
    rw [polyX, bivarNorm_C, show seqA (n / 2) = altExp n from by rw [seqA, heven]]
    refine polyNorm_le_iff.mpr fun i => ?_
    have hlt := dyadicPartialNum_lt_pow seqA_strictMono add_two_le_seqA (n / 2)
    rw [show seqA (n / 2) = altExp n from by rw [seqA, heven]] at hlt
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    rcases i with _ | _ | i <;> simp
    omega
  · have hodd : 2 * (n / 2) + 1 = n := by omega
    rw [← show seqB (n / 2) = altExp n from by rw [seqB, hodd]]
    refine bivarNorm_le_iff.mpr fun j => polyNorm_le_iff.mpr fun i => ?_
    have hlt := dyadicPartialNum_lt_pow seqB_strictMono add_two_le_seqB (n / 2)
    rw [polyY]; rcases j with _ | _ | j
    · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, ite_eq_right (by omega), zero_sub, Polynomial.coeff_C_zero, Polynomial.coeff_neg, Polynomial.coeff_C, Int.natAbs_neg]; split_ifs <;> simp; omega
    · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, ite_eq_left rfl, Polynomial.coeff_C, ite_eq_right (by omega), sub_zero, Polynomial.coeff_C]; split_ifs <;> simp
    · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, ite_eq_right (by omega), Polynomial.coeff_C, ite_eq_right (by omega), sub_zero, Polynomial.coeff_zero, Int.natAbs_zero]; exact Nat.zero_le _

private theorem dyadic_linear_error_le {f : ℕ → ℕ} (hf_mono : StrictMono f) (hf_ge : ∀ k, k + 2 ≤ f k) (k : ℕ) :
    |(2 : ℝ) ^ (f k) * dyadicSeries f - (dyadicPartialNum f k : ℝ)| ≤ (2 : ℝ) / (2 : ℝ) ^ (f (k + 1) - f k) := by
  have hne : (2 : ℝ) ^ (f k) ≠ 0 := by positivity
  have heq : (2 : ℝ) ^ (f k) * dyadicSeries f - (dyadicPartialNum f k : ℝ) = (2 : ℝ) ^ (f k) * (dyadicSeries f - dyadicPartialSum f k) := by unfold dyadicPartialSum; field_simp [hne]
  have hpow : (2 : ℝ) ^ (f (k + 1)) = (2 : ℝ) ^ (f k) * (2 : ℝ) ^ (f (k + 1) - f k) := by rw [← pow_add, Nat.add_sub_cancel' (hf_mono.monotone (Nat.le_succ k))]
  rw [heq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (f k)), abs_of_pos (dyadicSeries_sub_partial_pos hf_mono hf_ge k)]
  calc (2 : ℝ) ^ (f k) * (dyadicSeries f - dyadicPartialSum f k) ≤ (2 : ℝ) ^ (f k) * ((2 : ℝ) / (2 : ℝ) ^ (f (k + 1))) :=
        mul_le_mul_of_nonneg_left (dyadicSeries_sub_partial_le hf_mono hf_ge k) (by positivity)
    _ = _ := by rw [hpow]; field_simp [hne]

theorem norm_bivarEval_altPoly_le (n : ℕ) :
    ‖bivarEval (alphaAlt : ℂ) (betaAlt : ℂ) (altPoly n)‖ ≤ (2 : ℝ) / (2 : ℝ) ^ (altExp (n + 2) - altExp n) := by
  rw [← ofReal_bivarEvalReal, Complex.norm_real, Real.norm_eq_abs]; unfold altPoly; split_ifs with hpar
  · have hev : bivarEvalReal alphaAlt betaAlt (polyX (n / 2)) = (2 : ℝ) ^ (seqA (n / 2)) * dyadicSeries seqA - (dyadicPartialNum seqA (n / 2) : ℝ) := by
      rw [polyX, bivarEvalReal_C, map_sub, map_mul, evalIntRealHom_C, evalIntRealHom_X, evalIntRealHom_C, alphaAlt]; push_cast; ring
    rw [hev, show seqA (n / 2) = altExp n from by rw [seqA, show 2 * (n / 2) = n by omega]]
    have h := dyadic_linear_error_le seqA_strictMono add_two_le_seqA (n / 2)
    rwa [show seqA (n / 2) = altExp n from by rw [seqA, show 2 * (n / 2) = n by omega],
      show seqA (n / 2 + 1) = altExp (n + 2) from by rw [seqA, show 2 * (n / 2 + 1) = n + 2 by omega]] at h
  · have hev : bivarEvalReal alphaAlt betaAlt (polyY (n / 2)) = (2 : ℝ) ^ (seqB (n / 2)) * dyadicSeries seqB - (dyadicPartialNum seqB (n / 2) : ℝ) := by
      rw [polyY, bivarEvalReal_sub, bivarEvalReal_mul, bivarEvalReal_C, evalIntRealHom_C, bivarEvalReal_X, bivarEvalReal_C, evalIntRealHom_C, betaAlt]; push_cast; ring
    rw [hev, show seqB (n / 2) = altExp n from by rw [seqB, show 2 * (n / 2) + 1 = n by omega]]
    have h := dyadic_linear_error_le seqB_strictMono add_two_le_seqB (n / 2)
    rwa [show seqB (n / 2) = altExp n from by rw [seqB, show 2 * (n / 2) + 1 = n by omega],
      show seqB (n / 2 + 1) = altExp (n + 2) from by rw [seqB, show 2 * (n / 2 + 1) + 1 = n + 2 by omega]] at h

private theorem exists_pos_const_pow_le_two_pow_mul_log2 (E : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m → c * (m : ℝ) ^ E ≤ Real.log 2 * (2 : ℝ) ^ (m + 1) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B : ℝ := (2 * ((E + 1 : ℕ) : ℝ)) ^ E; let M₀ : ℕ := Nat.ceil (B ^ 2) + 1
  let C_dom : ℝ := max (1 / (Real.log 2) ^ E) ((M₀ : ℝ) ^ E)
  have hC_pos : 0 < C_dom := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨(2 * Real.log 2) / C_dom, by positivity, fun m _ => ?_⟩
  have hm_dom : (m : ℝ) ^ E ≤ C_dom * (2 : ℝ) ^ m := by
    by_cases hm_lt : m < M₀
    · exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hm_lt.le) E).trans ((le_max_right _ _).trans (le_mul_of_one_le_right hC_pos.le (one_le_pow₀ (by norm_num))))
    · have hm_ge : M₀ ≤ m := not_lt.mp hm_lt; have hx1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      have hxsq : B ^ 2 ≤ (2 : ℝ) ^ m := by
        have h1 : B ^ 2 ≤ (Nat.ceil (B ^ 2) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (B ^ 2) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : Nat.ceil (B ^ 2) ≤ m)
        have h3 : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self.le
        linarith
      have hdom := log_pow_mul_le_self E zero_le_one hx1 hx1 (by simpa [B] using hxsq); rw [one_mul, Real.log_pow, mul_pow] at hdom
      have hdiv : (m : ℝ) ^ E ≤ (1 / (Real.log 2) ^ E) * (2 : ℝ) ^ m := by
        calc (m : ℝ) ^ E = (m : ℝ) ^ E * (Real.log 2) ^ E * (1 / (Real.log 2) ^ E) := by field_simp [(pow_pos hlog2_pos E).ne']
          _ ≤ (2 : ℝ) ^ m * (1 / (Real.log 2) ^ E) := mul_le_mul_of_nonneg_right hdom (by positivity)
          _ = _ := by ring
      exact hdiv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  calc _ ≤ ((2 * Real.log 2) / C_dom) * (C_dom * (2 : ℝ) ^ m) := mul_le_mul_of_nonneg_left hm_dom (by positivity)
    _ = _ := by rw [pow_succ']; field_simp [hC_pos.ne']

/-- **Main Barrier (Split Degree/Log-Norm Form):** simultaneous `∀ σ ≥ 1, ∀ E` refutation with separate `degX`, `degY`, and `log bivarNorm` bounds. -/
theorem alternating_liouville_two_var_gelfond_barrier_split :
    ∃ (α β : ℝ), AlgebraicIndependent ℚ ![α, β] ∧
      ∀ (σ E : ℕ), 1 ≤ σ →
        ∃ (C₁ C₂ c : ℝ), 0 < C₁ ∧ 0 < C₂ ∧ 0 < c ∧
          ∀ m : ℕ, 1 ≤ m →
            ∃ P : Polynomial (Polynomial ℤ), P ≠ 0 ∧
              (degX P : ℝ) ≤ C₁ * (m : ℝ) ^ σ ∧ (degY P : ℝ) ≤ C₁ * (m : ℝ) ^ σ ∧
              Real.log (bivarNorm P : ℝ) ≤ C₂ * (m : ℝ) ^ σ ∧ ‖bivarEval (α : ℂ) (β : ℂ) P‖ ≤ Real.exp (-c * (m : ℝ) ^ E) := by
  refine ⟨alphaAlt, betaAlt, algIndep_alternating_liouville_pair, fun σ E hσ => ?_⟩
  obtain ⟨c, hc_pos, hc_bd⟩ := exists_pos_const_pow_le_two_pow_mul_log2 E
  refine ⟨1, 2, c, one_pos, by norm_num, hc_pos, fun m hm => ?_⟩
  let B : ℕ := 2 * m ^ σ
  have hB2 : 2 ≤ B := by have : 1 ≤ m ^ σ := Nat.one_le_pow σ m (by omega); dsimp [B]; omega
  let S : Finset ℕ := (Finset.range (B + 1)).filter (fun n => altExp n ≤ B)
  have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp [hB2]⟩
  let n : ℕ := S.max' ⟨0, h0S⟩
  have hn_le : altExp n ≤ B := (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0S⟩)).2
  have hn1_gt : B < altExp (n + 1) := by
    by_contra hle; have hle_max := Finset.le_max' S (n + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := add_two_le_altExp (n + 1); omega), not_lt.mp hle⟩); omega
  refine ⟨altPoly n, altPoly_ne_zero n, ?_, ?_, ?_, ?_⟩
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ σ := one_le_pow₀ (by exact_mod_cast hm); linarith [show (degX (altPoly n) : ℝ) ≤ 1 by exact_mod_cast degX_altPoly_le n]
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ σ := one_le_pow₀ (by exact_mod_cast hm); linarith [show (degY (altPoly n) : ℝ) ≤ 1 by exact_mod_cast degY_altPoly_le n]
  · have hb_pos : (0 : ℝ) < (bivarNorm (altPoly n) : ℝ) := by have := one_le_bivarNorm_of_ne_zero (altPoly_ne_zero n); positivity
    have hlog2_le1 : Real.log 2 ≤ 1 :=
      (Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1)).trans_eq (Real.log_exp 1)
    calc Real.log (bivarNorm (altPoly n) : ℝ) ≤ Real.log ((2 : ℝ) ^ (altExp n)) := Real.log_le_log hb_pos (by exact_mod_cast bivarNorm_altPoly_le n)
      _ = (altExp n : ℝ) * Real.log 2 := Real.log_pow 2 (altExp n)
      _ ≤ (altExp n : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2_le1 (Nat.cast_nonneg _)
      _ ≤ 2 * (m : ℝ) ^ σ := by rw [mul_one]; exact_mod_cast hn_le
  · have hm_le_pow : m ≤ m ^ σ := Nat.le_self_pow (by omega) m
    have h2m1 : 2 * m + 1 ≤ altExp (n + 1) :=
      Nat.succ_le_of_lt (lt_of_le_of_lt (by dsimp [B]; omega : 2 * m ≤ B) hn1_gt)
    have hgap : 2 ^ (m + 1) + 1 ≤ altExp (n + 2) - altExp n := by
      have hpow_exp := Nat.pow_le_pow_right (by omega : 1 ≤ 2) h2m1
      have hpow_m := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : m + 2 ≤ 2 * m + 1)
      have h2_ge : 4 ≤ 2 ^ (m + 1) := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 2 ≤ m + 1)
      have h4_exp : altExp (n + 2) = 4 * 2 ^ (altExp (n + 1)) := by rw [altExp_succ, pow_add]; norm_num; ring
      have hlt_exp : altExp n ≤ 2 ^ (altExp (n + 1)) := (altExp_lt_succ n).le.trans Nat.lt_two_pow_self.le
      have hm2 : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by rw [pow_succ]; omega
      omega
    have hev_le : ‖bivarEval (alphaAlt : ℂ) (betaAlt : ℂ) (altPoly n)‖ ≤ (1 : ℝ) / (2 : ℝ) ^ (2 ^ (m + 1)) := by
      refine (norm_bivarEval_altPoly_le n).trans ?_
      calc (2 : ℝ) / (2 : ℝ) ^ (altExp (n + 2) - altExp n) ≤ (2 : ℝ) / (2 : ℝ) ^ (2 ^ (m + 1) + 1) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) hgap)
        _ = (1 : ℝ) / (2 : ℝ) ^ (2 ^ (m + 1)) := by rw [pow_succ]; field_simp [(by positivity : (2 : ℝ) ^ (2 ^ (m + 1)) ≠ 0)]
    have hpow_exp : (1 : ℝ) / (2 : ℝ) ^ (2 ^ (m + 1)) = Real.exp (-Real.log 2 * (2 : ℝ) ^ (m + 1)) := by
      have h2e : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      conv_lhs => rw [h2e, ← Real.exp_nat_mul]
      rw [one_div, ← Real.exp_neg]
      congr 1; push_cast; ring
    refine hev_le.trans (hpow_exp ▸ Real.exp_le_exp.mpr ?_)
    linarith [hc_bd m hm]

/-- **Headline Theorem (`alternating_liouville_two_var_gelfond_barrier`):**
there exists a single explicit pair `(α, β)` with `AlgebraicIndependent ℚ ![α, β]` such that for
EVERY `σ ≥ 1` and EVERY `E : ℕ`, there exists an infinite sequence of nonzero bivariate integer
polynomials `P_m` at all scales `m ≥ 1` with `bivarSize P_m ≤ C * m ^ σ` and
`‖bivarEval (α : ℂ) (β : ℂ) P_m‖ ≤ exp(-c * m ^ E)`. -/
theorem alternating_liouville_two_var_gelfond_barrier :
    ∃ (α β : ℝ), AlgebraicIndependent ℚ ![α, β] ∧
      ∀ (σ E : ℕ), 1 ≤ σ →
        ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
          ∀ m : ℕ, 1 ≤ m →
            ∃ P : Polynomial (Polynomial ℤ), P ≠ 0 ∧
              (PiTower.Round8BivariateGelfondResultant.bivarSize P : ℝ) ≤ C * (m : ℝ) ^ σ ∧
              ‖PiTower.Round8BivariateGelfondResultant.bivarEval (α : ℂ) (β : ℂ) P‖
                ≤ Real.exp (-c * (m : ℝ) ^ E) := by
  obtain ⟨α, β, hind, hsplit⟩ := alternating_liouville_two_var_gelfond_barrier_split
  refine ⟨α, β, hind, fun σ E hσ => ?_⟩; obtain ⟨C₁, C₂, c, hC₁, hC₂, hc, hseq⟩ := hsplit σ E hσ
  refine ⟨2 * C₁ + C₂, c, by positivity, hc, fun m hm => ?_⟩
  obtain ⟨P, hPne, hdx, hdy, hlog, heval⟩ := hseq m hm
  exact ⟨P, hPne, by unfold bivarSize; linarith, heval⟩

/-! ## Section 5: Coprime-Pair Refutation Corollary & O3 Controls -/

private theorem factorial_le_pow_add_one (n : ℕ) : (n.factorial : ℝ) ≤ ((n : ℝ) + 1) ^ n := by
  have hnat : n.factorial ≤ (n + 1) ^ n := by
    induction n with | zero => simp | succ n ih =>
      rw [Nat.factorial_succ, pow_succ']; exact (Nat.mul_le_mul_left (n + 1) (ih.trans (Nat.pow_le_pow_left (by omega) n))).trans (Nat.mul_le_mul_right ((n + 2) ^ n) (by omega))
  exact_mod_cast hnat

private theorem degX_add_one_mul_bivarNorm_pow_le_exp {P : Polynomial (Polynomial ℤ)}
    (hP : P ≠ 0) {S : ℝ} (hPS : bivarSize P ≤ S) (k : ℕ) (hk : (k : ℝ) ≤ S) :
    (((degX P : ℝ) + 1) * (bivarNorm P : ℝ)) ^ k ≤ Real.exp (S ^ 2) := by
  have hb_pos : 0 < (bivarNorm P : ℝ) := by have := one_le_bivarNorm_of_ne_zero hP; positivity
  have hbase : ((degX P : ℝ) + 1) * (bivarNorm P : ℝ) ≤ Real.exp S := by
    calc _ ≤ Real.exp (degX P : ℝ) * Real.exp (Real.log (bivarNorm P : ℝ)) := by rw [Real.exp_log hb_pos]; exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hb_pos.le
      _ = Real.exp ((degX P : ℝ) + Real.log (bivarNorm P : ℝ)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (bivarSize P) := Real.exp_le_exp.mpr (by unfold bivarSize; linarith [Nat.cast_nonneg (α := ℝ) (degY P)])
      _ ≤ Real.exp S := Real.exp_le_exp.mpr hPS
  calc _ ≤ (Real.exp S) ^ k := pow_le_pow_left₀ (by positivity) hbase k
    _ = Real.exp ((k : ℝ) * S) := (Real.exp_nat_mul S k).symm
    _ ≤ Real.exp (S ^ 2) := Real.exp_le_exp.mpr (by have hS0 : 0 ≤ S := (Nat.cast_nonneg k).trans hk; nlinarith)

private theorem resY_prod_height_le_exp {F G : Polynomial (Polynomial ℤ)}
    (hF : F ≠ 0) (hG : G ≠ 0) {S : ℝ} (hFS : bivarSize F ≤ S) (hGS : bivarSize G ≤ S)
    (a b : ℕ) (ha : a ≤ degY G) (hb : b ≤ degY F) :
    ((degY F + degY G).factorial : ℝ) * (((degX F : ℝ) + 1) * (bivarNorm F : ℝ)) ^ a *
      (((degX G : ℝ) + 1) * (bivarNorm G : ℝ)) ^ b ≤ Real.exp (6 * S ^ 2) := by
  have hlogF : 0 ≤ Real.log (bivarNorm F : ℝ) := Real.log_nonneg (by exact_mod_cast one_le_bivarNorm_of_ne_zero hF)
  have hlogG : 0 ≤ Real.log (bivarNorm G : ℝ) := Real.log_nonneg (by exact_mod_cast one_le_bivarNorm_of_ne_zero hG)
  have hFy : (degY F : ℝ) ≤ S := by unfold bivarSize at hFS; linarith [Nat.cast_nonneg (α := ℝ) (degX F)]
  have hGy : (degY G : ℝ) ≤ S := by unfold bivarSize at hGS; linarith [Nat.cast_nonneg (α := ℝ) (degX G)]
  have hfac : ((degY F + degY G).factorial : ℝ) ≤ Real.exp (4 * S ^ 2) := by
    have hsum_deg : ((degY F + degY G : ℕ) : ℝ) ≤ 2 * S := by push_cast; linarith
    have hpow1 : (((degY F + degY G : ℕ) : ℝ) + 1) ^ (degY F + degY G) ≤ Real.exp (((degY F + degY G : ℕ) : ℝ) ^ 2) := by
      calc _ ≤ (Real.exp ((degY F + degY G : ℕ) : ℝ)) ^ (degY F + degY G) := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
        _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
    exact (factorial_le_pow_add_one _).trans (hpow1.trans (Real.exp_le_exp.mpr (by nlinarith)))
  calc _ ≤ Real.exp (4 * S ^ 2) * Real.exp (S ^ 2) * Real.exp (S ^ 2) :=
        mul_le_mul (mul_le_mul hfac (degX_add_one_mul_bivarNorm_pow_le_exp hF hFS a (le_trans (by exact_mod_cast ha) hGy)) (by positivity) (by positivity))
          (degX_add_one_mul_bivarNorm_pow_le_exp hG hGS b (le_trans (by exact_mod_cast hb) hFy)) (by positivity) (by positivity)
    _ = Real.exp (6 * S ^ 2) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

private theorem sylv_half_bound (A B : Polynomial (Polynomial ℤ)) (hA : A ≠ 0) (hB : B ≠ 0)
    {S : ℝ} (hS1 : 1 ≤ S) (hAS : bivarSize A ≤ S) (hBS : bivarSize B ≤ S) (α β : ℂ) :
    (((degX A * (degY B - 1) + degX B * degY A : ℕ) : ℝ) + 1) * (degY B : ℝ) *
      ((degY A + degY B).factorial : ℝ) * (((degX A : ℝ) + 1) * (bivarNorm A : ℝ)) ^ (degY B - 1) *
      (((degX B : ℝ) + 1) * (bivarNorm B : ℝ)) ^ degY A *
      max 1 ‖α‖ ^ (degX A * (degY B - 1) + degX B * degY A) * max 1 ‖β‖ ^ (degY B - 1) ≤
      Real.exp ((9 + 2 * Real.log (max 1 ‖α‖) + Real.log (max 1 ‖β‖)) * S ^ 2) := by
  have hlogA : 0 ≤ Real.log (bivarNorm A : ℝ) := Real.log_nonneg (by exact_mod_cast one_le_bivarNorm_of_ne_zero hA)
  have hlogB : 0 ≤ Real.log (bivarNorm B : ℝ) := Real.log_nonneg (by exact_mod_cast one_le_bivarNorm_of_ne_zero hB)
  have hAx : (degX A : ℝ) ≤ S := by unfold bivarSize at hAS; linarith [Nat.cast_nonneg (α := ℝ) (degY A)]
  have hAy : (degY A : ℝ) ≤ S := by unfold bivarSize at hAS; linarith [Nat.cast_nonneg (α := ℝ) (degX A)]
  have hBx : (degX B : ℝ) ≤ S := by unfold bivarSize at hBS; linarith [Nat.cast_nonneg (α := ℝ) (degY B)]
  have hBy : (degY B : ℝ) ≤ S := by unfold bivarSize at hBS; linarith [Nat.cast_nonneg (α := ℝ) (degX B)]
  have hbH := resY_prod_height_le_exp hA hB hAS hBS (degY B - 1) (degY A) (Nat.sub_le _ 1) le_rfl
  have hmax_pow : ∀ (z : ℂ) {d : ℕ} {K : ℝ}, (d : ℝ) ≤ K * S ^ 2 → max 1 ‖z‖ ^ d ≤ Real.exp (K * Real.log (max 1 ‖z‖) * S ^ 2) := fun z d K hd => by
    have hlog0 : 0 ≤ Real.log (max 1 ‖z‖) := Real.log_nonneg (le_max_left 1 _)
    conv_lhs => rw [← Real.exp_log (by linarith [le_max_left 1 ‖z‖] : (0 : ℝ) < max 1 ‖z‖)]
    rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by nlinarith)
  have hdX : ((degX A * (degY B - 1) + degX B * degY A : ℕ) : ℝ) ≤ 2 * S ^ 2 := by
    have h1 : ((degX A * (degY B - 1) + degX B * degY A : ℕ) : ℝ) ≤ (degX A : ℝ) * (degY B : ℝ) + (degX B : ℝ) * (degY A : ℝ) := by
      exact_mod_cast (by gcongr; exact Nat.sub_le _ 1)
    nlinarith
  have hpre : (((degX A * (degY B - 1) + degX B * degY A : ℕ) : ℝ) + 1) * (degY B : ℝ) ≤ Real.exp (3 * S ^ 2) := by
    have h1 : ((degX A * (degY B - 1) + degX B * degY A : ℕ) : ℝ) + 1 ≤ Real.exp (2 * S ^ 2) := by linarith [hdX, Real.add_one_le_exp (2 * S ^ 2)]
    have h2 : (degY B : ℝ) ≤ Real.exp (S ^ 2) := by
      have : (degY B : ℝ) ≤ S ^ 2 := by nlinarith
      linarith [Real.add_one_le_exp (S ^ 2)]
    exact (mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)).trans_eq (by rw [← Real.exp_add]; congr 1; ring)
  have hY1 : ((degY B - 1 : ℕ) : ℝ) ≤ 1 * S ^ 2 := by
    have hle : ((degY B - 1 : ℕ) : ℝ) ≤ S := le_trans (by exact_mod_cast Nat.sub_le (degY B) 1) hBy
    nlinarith
  calc _ = ((((degX A * (degY B - 1) + degX B * degY A : ℕ) : ℝ) + 1) * (degY B : ℝ)) *
          (((degY A + degY B).factorial : ℝ) * (((degX A : ℝ) + 1) * (bivarNorm A : ℝ)) ^ (degY B - 1) * (((degX B : ℝ) + 1) * (bivarNorm B : ℝ)) ^ degY A) *
          max 1 ‖α‖ ^ (degX A * (degY B - 1) + degX B * degY A) * max 1 ‖β‖ ^ (degY B - 1) := by ring
    _ ≤ Real.exp (3 * S ^ 2) * Real.exp (6 * S ^ 2) * Real.exp (2 * Real.log (max 1 ‖α‖) * S ^ 2) * Real.exp (1 * Real.log (max 1 ‖β‖) * S ^ 2) :=
        mul_le_mul (mul_le_mul (mul_le_mul hpre hbH (by positivity) (by positivity)) (hmax_pow α hdX) (by positivity) (by positivity)) (hmax_pow β hY1) (by positivity) (by positivity)
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring

private theorem sylvEvalConst_sq_bound (F G : Polynomial (Polynomial ℤ)) (hF : F ≠ 0) (hG : G ≠ 0)
    {S : ℝ} (hS1 : 1 ≤ S) (hFS : bivarSize F ≤ S) (hGS : bivarSize G ≤ S) (α β : ℂ) :
    sylvEvalConst F G α β ≤ Real.exp ((10 + 2 * Real.log (max 1 ‖α‖) + Real.log (max 1 ‖β‖)) * S ^ 2) := by
  have h1 := sylv_half_bound F G hF hG hS1 hFS hGS α β
  have h2 := sylv_half_bound G F hG hF hS1 hGS hFS α β; rw [Nat.add_comm (degY G) (degY F)] at h2
  have h2_le : (2 : ℝ) ≤ Real.exp (S ^ 2) := (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans (Real.exp_le_exp.mpr (by nlinarith))
  unfold sylvEvalConst; dsimp only
  have hsum : (((degX F * (degY G - 1) + degX G * degY F : ℕ) : ℝ) + 1) * (degY G : ℝ) *
        (((degY F + degY G).factorial : ℝ) * (((degX F : ℝ) + 1) * (bivarNorm F : ℝ)) ^ (degY G - 1) * (((degX G : ℝ) + 1) * (bivarNorm G : ℝ)) ^ degY F) *
        max 1 ‖α‖ ^ (degX F * (degY G - 1) + degX G * degY F) * max 1 ‖β‖ ^ (degY G - 1) +
        (((degX F * degY G + degX G * (degY F - 1) : ℕ) : ℝ) + 1) * (degY F : ℝ) *
        (((degY F + degY G).factorial : ℝ) * (((degX F : ℝ) + 1) * (bivarNorm F : ℝ)) ^ degY G * (((degX G : ℝ) + 1) * (bivarNorm G : ℝ)) ^ (degY F - 1)) *
        max 1 ‖α‖ ^ (degX F * degY G + degX G * (degY F - 1)) * max 1 ‖β‖ ^ (degY F - 1) ≤
      2 * Real.exp ((9 + 2 * Real.log (max 1 ‖α‖) + Real.log (max 1 ‖β‖)) * S ^ 2) := by
    calc _ = ((((degX F * (degY G - 1) + degX G * degY F : ℕ) : ℝ) + 1) * (degY G : ℝ) *
            ((degY F + degY G).factorial : ℝ) * (((degX F : ℝ) + 1) * (bivarNorm F : ℝ)) ^ (degY G - 1) * (((degX G : ℝ) + 1) * (bivarNorm G : ℝ)) ^ degY F *
            max 1 ‖α‖ ^ (degX F * (degY G - 1) + degX G * degY F) * max 1 ‖β‖ ^ (degY G - 1)) +
          ((((degX G * (degY F - 1) + degX F * degY G : ℕ) : ℝ) + 1) * (degY F : ℝ) *
            ((degY F + degY G).factorial : ℝ) * (((degX G : ℝ) + 1) * (bivarNorm G : ℝ)) ^ (degY F - 1) * (((degX F : ℝ) + 1) * (bivarNorm F : ℝ)) ^ degY G *
            max 1 ‖α‖ ^ (degX G * (degY F - 1) + degX F * degY G) * max 1 ‖β‖ ^ (degY F - 1)) := by
          rw [Nat.add_comm (degX F * degY G) (degX G * (degY F - 1))]; ring
      _ ≤ _ := add_le_add h1 h2
      _ = _ := by ring
  calc _ ≤ _ := hsum
    _ ≤ Real.exp (S ^ 2) * Real.exp ((9 + 2 * Real.log (max 1 ‖α‖) + Real.log (max 1 ‖β‖)) * S ^ 2) := mul_le_mul_of_nonneg_right h2_le (by positivity)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem isAlgebraic_of_univariate_power_scale
    {α : ℂ} {τ E M₀ : ℕ} (hτ : 1 ≤ τ) (hE : 2 * τ < E) {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (R : ℕ → Polynomial ℤ) (hR_ne : ∀ m ≥ M₀, R m ≠ 0)
    (hR_size : ∀ m ≥ M₀, polyNaiveSizeInt (R m) ≤ C * (m : ℝ) ^ τ)
    (hR_eval : ∀ m ≥ M₀, ‖Polynomial.aeval α (R m)‖ ≤ Real.exp (-c * (m : ℝ) ^ E)) : IsAlgebraic ℚ α := by
  let C_step : ℝ := (2 : ℝ) ^ τ; let K : ℝ := (9 / 4 : ℝ) * gelfondConst α * (C_step + 1 / 2) + 1
  let N₀ : ℕ := max M₀ (max 1 (Nat.ceil ((K * C ^ 2) / c) + 1)); let σ_seq : ℕ → ℝ := fun m => C * (m : ℝ) ^ τ
  refine (gelfond_criterion_eventually (ω := α) (P := R) (σ := σ_seq) (C := C_step) (K := K) (N₀ := N₀)
    (one_le_pow₀ (by norm_num)) (by dsimp [K]; linarith) ?_ ?_ ?_ ?_ ?_ ?_).2
  · intro m _; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_succ m) τ) hC.le
  · intro m hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm : 1 ≤ m)
    have hm_succ : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by push_cast; linarith
    calc σ_seq (m + 1) ≤ C * (2 * (m : ℝ)) ^ τ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hm_succ τ) hC.le
      _ = C_step * σ_seq m := by rw [mul_pow]; dsimp [C_step, σ_seq]; ring
  · exact Filter.Tendsto.const_mul_atTop hC ((tendsto_pow_atTop (by omega : τ ≠ 0)).comp tendsto_natCast_atTop_atTop)
  · intro m hm; exact hR_ne m (le_trans (le_max_left _ _) hm)
  · intro m hm; exact hR_size m (le_trans (le_max_left _ _) hm)
  · intro m hm
    have hm_ge_M₀ : M₀ ≤ m := le_trans (le_max_left _ _) hm
    have hm1 : 1 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
    have hm_ceil : (K * C ^ 2) / c ≤ (m : ℝ) := (Nat.le_ceil _).trans (by
      exact_mod_cast le_trans (by omega : Nat.ceil ((K * C ^ 2) / c) ≤ Nat.ceil ((K * C ^ 2) / c) + 1) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm)))
    have hKC_le_cm : K * C ^ 2 ≤ c * (m : ℝ) := by linarith [(div_le_iff₀ hc).mp hm_ceil]
    have h1 : K * (σ_seq m) ^ 2 ≤ c * (m : ℝ) ^ (2 * τ + 1) := by
      calc K * (σ_seq m) ^ 2 = (K * C ^ 2) * (m : ℝ) ^ (2 * τ) := by dsimp [σ_seq]; rw [mul_pow, ← pow_mul]; ring_nf
        _ ≤ (c * (m : ℝ)) * (m : ℝ) ^ (2 * τ) := mul_le_mul_of_nonneg_right hKC_le_cm (by positivity)
        _ = c * (m : ℝ) ^ (2 * τ + 1) := by rw [pow_succ']; ring
    have h2 : K * (σ_seq m) ^ 2 ≤ c * (m : ℝ) ^ E :=
      h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hm1) (by omega : 2 * τ + 1 ≤ E)) hc.le)
    exact (hR_eval m hm_ge_M₀).trans (Real.exp_le_exp.mpr (by linarith))

private theorem poly_eq_C_coeff_zero {P : Polynomial (Polynomial ℤ)} (hY0 : degY P = 0) : P = Polynomial.C (P.coeff 0) := by
  obtain ⟨q, hq⟩ := Polynomial.natDegree_eq_zero.mp hY0
  rw [← hq, Polynomial.coeff_C_zero]

private theorem polyNaiveSizeInt_coeff_zero_le_of_degY_zero {P : Polynomial (Polynomial ℤ)} (hY0 : degY P = 0) :
    polyNaiveSizeInt (P.coeff 0) ≤ bivarSize P := by
  have hPC := poly_eq_C_coeff_zero hY0
  have hdeg : (P.coeff 0).natDegree = degX P := by conv_rhs => rw [hPC, degX_C]
  have hnorm : polySupNormInt (P.coeff 0) = (bivarNorm P : ℝ) := by rw [polySupNormInt_eq_polyNorm]; conv_rhs => rw [hPC, bivarNorm_C]
  unfold polyNaiveSizeInt bivarSize; rw [hdeg, hnorm]; linarith [Nat.cast_nonneg (α := ℝ) (degY P)]

private theorem aeval_coeff_zero_eq_bivarEval_of_degY_zero (α β : ℂ) {P : Polynomial (Polynomial ℤ)} (hY0 : degY P = 0) :
    Polynomial.aeval α (P.coeff 0) = bivarEval α β P := by
  conv_rhs => rw [poly_eq_C_coeff_zero hY0, bivarEval_C, evalIntHom_apply]

private theorem not_algIndep_of_isAlgebraic_fst {α β : ℝ} (halg : IsAlgebraic ℚ (α : ℂ)) : ¬ AlgebraicIndependent ℚ ![α, β] := fun hind =>
  ((transcendental_algebraMap_iff (R := ℚ) (S := ℝ) (A := ℂ) (algebraMap ℝ ℂ).injective).mpr (hind.transcendental 0)) halg

/-- **Named Corollary (`coprime_pair_bivar_gelfond_refutation`):**
if at every scale `m ≥ M₀` there exists a relatively prime pair `(F m, G m)` with `bivarSize ≤ C * m^σ`
and `‖bivarEval (α : ℂ) (β : ℂ) _‖ ≤ exp(-c * m^E)` where `1 ≤ σ` and `4 * σ < E`, then `α` is
algebraic over `ℚ` and `¬ AlgebraicIndependent ℚ ![α, β]`. -/
theorem coprime_pair_bivar_gelfond_refutation
    (α β : ℝ) {σ E M₀ : ℕ} (hσ : 1 ≤ σ) (hE : 4 * σ < E) {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (F G : ℕ → Polynomial (Polynomial ℤ))
    (hF_ne : ∀ m ≥ M₀, F m ≠ 0) (hG_ne : ∀ m ≥ M₀, G m ≠ 0) (hcop : ∀ m ≥ M₀, IsRelPrime (F m) (G m))
    (hF_size : ∀ m ≥ M₀, bivarSize (F m) ≤ C * (m : ℝ) ^ σ) (hG_size : ∀ m ≥ M₀, bivarSize (G m) ≤ C * (m : ℝ) ^ σ)
    (hF_eval : ∀ m ≥ M₀, ‖bivarEval (α : ℂ) (β : ℂ) (F m)‖ ≤ Real.exp (-c * (m : ℝ) ^ E))
    (hG_eval : ∀ m ≥ M₀, ‖bivarEval (α : ℂ) (β : ℂ) (G m)‖ ≤ Real.exp (-c * (m : ℝ) ^ E)) :
    IsAlgebraic ℚ (α : ℂ) ∧ ¬ AlgebraicIndependent ℚ ![α, β] := by
  let R : ℕ → Polynomial ℤ := fun m => if 0 < degY (F m) + degY (G m) then resY (F m) (G m) else (F m).coeff 0
  let C₁ : ℝ := max 1 C; have hC₁ : 1 ≤ C₁ := le_max_left 1 C; have _ := hC
  let C_eval : ℝ := 10 + 2 * Real.log (max 1 ‖(α : ℂ)‖) + Real.log (max 1 ‖(β : ℂ)‖)
  let M₁ : ℕ := max M₀ (max 1 (Nat.ceil ((2 * C_eval * C₁ ^ 2) / c) + 1))
  have hR_ne : ∀ m ≥ M₁, R m ≠ 0 := fun m hm => by
    have hm₀ : M₀ ≤ m := le_trans (le_max_left _ _) hm
    dsimp only [R]; split_ifs
    · exact resY_ne_zero_of_isRelPrime (hcop m hm₀)
    · intro hc0; apply hF_ne m hm₀; rw [poly_eq_C_coeff_zero (by omega : degY (F m) = 0), hc0, Polynomial.C_0]
  have hR_size : ∀ m ≥ M₁, polyNaiveSizeInt (R m) ≤ (8 * C₁ ^ 2) * (m : ℝ) ^ (2 * σ) := fun m hm => by
    have hm₀ : M₀ ≤ m := le_trans (le_max_left _ _) hm
    have hm1 : 1 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
    let S : ℝ := C₁ * (m : ℝ) ^ σ; have hS1 : 1 ≤ S := one_le_mul_of_one_le_of_one_le hC₁ (one_le_pow₀ (by exact_mod_cast hm1))
    have hFS : bivarSize (F m) ≤ S := (hF_size m hm₀).trans (mul_le_mul_of_nonneg_right (le_max_right 1 C) (by positivity))
    have hGS : bivarSize (G m) ≤ S := (hG_size m hm₀).trans (mul_le_mul_of_nonneg_right (le_max_right 1 C) (by positivity))
    have hS_sq : 8 * C₁ ^ 2 * (m : ℝ) ^ (2 * σ) = 8 * S ^ 2 := by dsimp [S]; rw [mul_pow, ← pow_mul]; ring_nf
    dsimp only [R]; split_ifs with hdeg
    · have hRm_ne := resY_ne_zero_of_isRelPrime (hcop m hm₀)
      have hlogF : 0 ≤ Real.log (bivarNorm (F m) : ℝ) := Real.log_nonneg (by exact_mod_cast one_le_bivarNorm_of_ne_zero (hF_ne m hm₀))
      have hlogG : 0 ≤ Real.log (bivarNorm (G m) : ℝ) := Real.log_nonneg (by exact_mod_cast one_le_bivarNorm_of_ne_zero (hG_ne m hm₀))
      have hFx : (degX (F m) : ℝ) ≤ S := by unfold bivarSize at hFS; linarith [Nat.cast_nonneg (α := ℝ) (degY (F m))]
      have hFy : (degY (F m) : ℝ) ≤ S := by unfold bivarSize at hFS; linarith [Nat.cast_nonneg (α := ℝ) (degX (F m))]
      have hGx : (degX (G m) : ℝ) ≤ S := by unfold bivarSize at hGS; linarith [Nat.cast_nonneg (α := ℝ) (degY (G m))]
      have hGy : (degY (G m) : ℝ) ≤ S := by unfold bivarSize at hGS; linarith [Nat.cast_nonneg (α := ℝ) (degX (G m))]
      have hdeg_R : ((resY (F m) (G m)).natDegree : ℝ) ≤ 2 * S ^ 2 := by
        have h1 : ((resY (F m) (G m)).natDegree : ℝ) ≤ (degX (F m) : ℝ) * (degY (G m) : ℝ) + (degX (G m) : ℝ) * (degY (F m) : ℝ) := by exact_mod_cast natDegree_resY_le (F m) (G m)
        nlinarith
      have hnorm_R : (polyNorm (resY (F m) (G m)) : ℝ) ≤ Real.exp (6 * S ^ 2) :=
        le_trans (by exact_mod_cast polyNorm_resY_le (F m) (G m)) (resY_prod_height_le_exp (hF_ne m hm₀) (hG_ne m hm₀) hFS hGS _ _ le_rfl le_rfl)
      have hlog_R : Real.log (polySupNormInt (resY (F m) (G m))) ≤ 6 * S ^ 2 := by
        rw [polySupNormInt_eq_polyNorm]; have hpos : 0 < (polyNorm (resY (F m) (G m)) : ℝ) := by have := one_le_polyNorm_of_ne_zero hRm_ne; positivity
        simpa [Real.log_exp] using Real.log_le_log hpos hnorm_R
      unfold polyNaiveSizeInt; rw [hS_sq]; linarith
    · rw [hS_sq]; exact (polyNaiveSizeInt_coeff_zero_le_of_degY_zero (by omega)).trans (hFS.trans (by nlinarith))
  have hR_eval : ∀ m ≥ M₁, ‖Polynomial.aeval (α : ℂ) (R m)‖ ≤ Real.exp (-(c / 2) * (m : ℝ) ^ E) := fun m hm => by
    have hm₀ : M₀ ≤ m := le_trans (le_max_left _ _) hm
    have hm1 : 1 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
    let S : ℝ := C₁ * (m : ℝ) ^ σ; have hS1 : 1 ≤ S := one_le_mul_of_one_le_of_one_le hC₁ (one_le_pow₀ (by exact_mod_cast hm1))
    have hFS : bivarSize (F m) ≤ S := (hF_size m hm₀).trans (mul_le_mul_of_nonneg_right (le_max_right 1 C) (by positivity))
    have hGS : bivarSize (G m) ≤ S := (hG_size m hm₀).trans (mul_le_mul_of_nonneg_right (le_max_right 1 C) (by positivity))
    have hm_ceil : (2 * C_eval * C₁ ^ 2) / c ≤ (m : ℝ) := (Nat.le_ceil _).trans (by
      exact_mod_cast le_trans (by omega : Nat.ceil ((2 * C_eval * C₁ ^ 2) / c) ≤ Nat.ceil ((2 * C_eval * C₁ ^ 2) / c) + 1) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm)))
    have hCE_le_cm : C_eval * C₁ ^ 2 ≤ (c / 2) * (m : ℝ) := by linarith [(div_le_iff₀ hc).mp hm_ceil]
    have hCE_S : C_eval * S ^ 2 ≤ (c / 2) * (m : ℝ) ^ E := by
      have hS_sq_eq : S ^ 2 = C₁ ^ 2 * (m : ℝ) ^ (2 * σ) := by dsimp [S]; rw [mul_pow, ← pow_mul]; ring_nf
      calc C_eval * S ^ 2 = (C_eval * C₁ ^ 2) * (m : ℝ) ^ (2 * σ) := by rw [hS_sq_eq]; ring
        _ ≤ ((c / 2) * (m : ℝ)) * (m : ℝ) ^ (2 * σ) := mul_le_mul_of_nonneg_right hCE_le_cm (by positivity)
        _ = (c / 2) * (m : ℝ) ^ (2 * σ + 1) := by rw [pow_succ']; ring
        _ ≤ (c / 2) * (m : ℝ) ^ E := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hm1) (by omega)) (by positivity)
    dsimp only [R]; split_ifs with hdeg
    · calc ‖Polynomial.aeval (α : ℂ) (resY (F m) (G m))‖
          ≤ sylvEvalConst (F m) (G m) (α : ℂ) (β : ℂ) * max ‖bivarEval (α : ℂ) (β : ℂ) (F m)‖ ‖bivarEval (α : ℂ) (β : ℂ) (G m)‖ :=
            abs_eval_resY_le (F m) (G m) hdeg (α : ℂ) (β : ℂ)
        _ ≤ Real.exp (C_eval * S ^ 2) * Real.exp (-c * (m : ℝ) ^ E) :=
            mul_le_mul (sylvEvalConst_sq_bound (F m) (G m) (hF_ne m hm₀) (hG_ne m hm₀) hS1 hFS hGS (α : ℂ) (β : ℂ))
              (max_le (hF_eval m hm₀) (hG_eval m hm₀)) (le_trans (norm_nonneg _) (le_max_left _ _)) (by positivity)
        _ = Real.exp (C_eval * S ^ 2 - c * (m : ℝ) ^ E) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-(c / 2) * (m : ℝ) ^ E) := Real.exp_le_exp.mpr (by linarith)
    · rw [aeval_coeff_zero_eq_bivarEval_of_degY_zero (α : ℂ) (β : ℂ) (by omega)]
      exact (hF_eval m hm₀).trans (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right (by linarith : c / 2 ≤ c) (by positivity : 0 ≤ (m : ℝ) ^ E)]))
  have halg := isAlgebraic_of_univariate_power_scale (τ := 2 * σ) (E := E) (M₀ := M₁) (by omega) (by omega) (by positivity) (by positivity) R hR_ne hR_size hR_eval
  exact ⟨halg, not_algIndep_of_isAlgebraic_fst halg⟩

/-- **O3 Control 1 (`o3_barrier_fails_at_beta_eq_alpha`):**
when `β = alphaAlt`, `¬ AlgebraicIndependent ℚ ![alphaAlt, alphaAlt]` (witnessed by `X - Y`), and
the Taylor Step 1 approximation `(x_k, y_k) = (α_{k+1}, α_k)` fails to vanish on `X - Y`. -/
theorem o3_barrier_fails_at_beta_eq_alpha :
    let P_diag : Polynomial (Polynomial ℤ) := Polynomial.C Polynomial.X - Polynomial.X
    P_diag ≠ 0 ∧ bivarEval (alphaAlt : ℂ) (alphaAlt : ℂ) P_diag = 0 ∧ ¬ AlgebraicIndependent ℚ ![alphaAlt, alphaAlt] ∧
    ∀ k : ℕ, bivarEvalReal (dyadicPartialSum seqA (k + 1)) (dyadicPartialSum seqA k) P_diag = (1 : ℝ) / (2 : ℝ) ^ (seqA (k + 1)) := by
  intro P_diag
  have hP0 : P_diag ≠ 0 := by intro h0; have hc := congrArg (fun P : Polynomial (Polynomial ℤ) => P.coeff 1) h0; simp [P_diag] at hc
  have hc : bivarEval (alphaAlt : ℂ) (alphaAlt : ℂ) P_diag = 0 := by simp [P_diag, bivarEval_sub, bivarEval_C, evalIntHom_apply, bivarEval_X]
  refine ⟨hP0, hc, ?_, ?_⟩
  · intro hind; rw [← AlgHom.algebraicIndependent_iff (IsScalarTower.toAlgHom ℚ ℝ ℂ) (algebraMap ℝ ℂ).injective] at hind
    have hindC : AlgebraicIndependent ℚ ![(alphaAlt : ℂ), (alphaAlt : ℂ)] := by convert hind using 1; funext i; fin_cases i <;> rfl
    exact PiTower.Round8ScaleSteppingTrdegThree.bivarEval_ne_zero_of_algIndep hindC hP0 hc
  · intro k; have hev : bivarEvalReal (dyadicPartialSum seqA (k + 1)) (dyadicPartialSum seqA k) P_diag = dyadicPartialSum seqA (k + 1) - dyadicPartialSum seqA k := by
      simp [P_diag, bivarEvalReal_sub, bivarEvalReal_C, bivarEvalReal_X]
    rw [hev, dyadicPartialSum_succ seqA_strictMono k]; ring

/-- **O3 Control 2 (`o3_univariate_alternation_necessary`):**
if every `P_m` depends only on `X` (`degY (P_m) = 0`) with `bivarSize (P_m) ≤ C * m^σ` and
`‖bivarEval (α : ℂ) (β : ℂ) (P_m)‖ ≤ exp(-c * m^E)` for `1 ≤ σ` and `2 * σ < E`, then `α` is
algebraic over `ℚ` and `¬ AlgebraicIndependent ℚ ![α, β]`. -/
theorem o3_univariate_alternation_necessary
    (α β : ℝ) {σ E M₀ : ℕ} (hσ : 1 ≤ σ) (hE : 2 * σ < E) {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (P : ℕ → Polynomial (Polynomial ℤ)) (hP_ne : ∀ m ≥ M₀, P m ≠ 0) (hP_degY : ∀ m ≥ M₀, degY (P m) = 0)
    (hP_size : ∀ m ≥ M₀, bivarSize (P m) ≤ C * (m : ℝ) ^ σ)
    (hP_eval : ∀ m ≥ M₀, ‖bivarEval (α : ℂ) (β : ℂ) (P m)‖ ≤ Real.exp (-c * (m : ℝ) ^ E)) :
    IsAlgebraic ℚ (α : ℂ) ∧ ¬ AlgebraicIndependent ℚ ![α, β] := by
  let R : ℕ → Polynomial ℤ := fun m => (P m).coeff 0
  have hR_ne : ∀ m ≥ M₀, R m ≠ 0 := fun m hm hc0 => by
    apply hP_ne m hm; dsimp only [R] at hc0; rw [poly_eq_C_coeff_zero (hP_degY m hm), hc0, Polynomial.C_0]
  have hR_size : ∀ m ≥ M₀, polyNaiveSizeInt (R m) ≤ C * (m : ℝ) ^ σ := fun m hm =>
    (polyNaiveSizeInt_coeff_zero_le_of_degY_zero (hP_degY m hm)).trans (hP_size m hm)
  have hR_eval : ∀ m ≥ M₀, ‖Polynomial.aeval (α : ℂ) (R m)‖ ≤ Real.exp (-c * (m : ℝ) ^ E) := fun m hm => by
    dsimp only [R]; rw [aeval_coeff_zero_eq_bivarEval_of_degY_zero (α : ℂ) (β : ℂ) (hP_degY m hm)]; exact hP_eval m hm
  have halg := isAlgebraic_of_univariate_power_scale hσ hE hC hc R hR_ne hR_size hR_eval
  exact ⟨halg, not_algIndep_of_isAlgebraic_fst halg⟩

end

end PiTower.Staging.W13B1AlternatingLiouvilleBarrier
