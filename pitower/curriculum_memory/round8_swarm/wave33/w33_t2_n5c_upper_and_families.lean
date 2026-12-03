import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import PiTower.Verified.Round8EFunAlgebra
import PiTower.Verified.Round8MahlerDiscEval
import PiTower.Verified.Round8MahlerGapSeriesNotRational
import PiTower.Verified.Round8MahlerSysAlgDep

/-
Wave 33 leaf W33-T2-N5c (Strike 6, power-diagonal affine Mahler systems).

T2  `orbitVal_upper`: if `Q(f(α)) = 0` and `∑ P_j F^j` vanishes to order `p` at `z = 0`, where
    `F = Q(s^{e_i} f_i(z) + w_i)`, then `|P_0(p_k)| ≤ C^{k+1} |α|^{p d^k}` at the orbit points
    `p_k = (α^{d^k}, c^k, B_k(α))`.  The series specialised at `p_k` takes the value `P_0(p_k)` at
    `α^{d^k}` because `F` takes the value `Q(f(α)) = 0` there; it is divisible by `z^p`, and its
    weighted `ℓ¹` norm at radius `|α|` grows at most geometrically in `k`.
N5c `eulerGap_algIndep`, `gapSeries_algIndep`: functional independence of the two families.
O3  two controls for `mahlerSys_algDep_imp_rational`.
-/

namespace PiTower.Staging.W33T2N5cUpperAndFamilies

open PiTower.Round8EFunAlgebra (evalC)
open PiTower.Round8MahlerDiscEval
open PiTower.Round8MahlerGapSeriesNotRational
open PiTower.Round8MahlerSysAlgDep (mahlerSys_algDep_imp_rational)

/- ## Weighted `ℓ¹` bounds for complex power series -/

/-- The series `∑ |T_n| ρ^n` converges and is at most `B`. -/
private def NB (ρ : ℝ) (T : PowerSeries ℂ) (B : ℝ) : Prop :=
  Summable (fun n => ‖PowerSeries.coeff n T‖ * ρ ^ n) ∧ ∑' n, ‖PowerSeries.coeff n T‖ * ρ ^ n ≤ B

private theorem nb_mono {ρ : ℝ} {T : PowerSeries ℂ} {B B' : ℝ} (h : NB ρ T B) (hB : B ≤ B') : NB ρ T B' :=
  ⟨h.1, h.2.trans hB⟩

private theorem nb_C (ρ : ℝ) (a : ℂ) : NB ρ (PowerSeries.C a) ‖a‖ := by
  have h0 : ∀ n : ℕ, n ≠ 0 → ‖PowerSeries.coeff n (PowerSeries.C a : PowerSeries ℂ)‖ * ρ ^ n = 0 := by
    intro n hn
    simp only [PowerSeries.coeff_C, hn, ↓reduceIte, norm_zero, zero_mul]
  refine ⟨summable_of_ne_finset_zero (s := {0}) fun n hn => h0 n (by simpa using hn), ?_⟩
  rw [tsum_eq_single 0 fun n hn => h0 n hn]
  simp

private theorem nb_X (ρ : ℝ) : NB ρ (PowerSeries.X : PowerSeries ℂ) ρ := by
  have h0 : ∀ n : ℕ, n ≠ 1 → ‖PowerSeries.coeff n (PowerSeries.X : PowerSeries ℂ)‖ * ρ ^ n = 0 := by
    intro n hn
    simp only [PowerSeries.coeff_X, hn, ↓reduceIte, norm_zero, zero_mul]
  refine ⟨summable_of_ne_finset_zero (s := {1}) fun n hn => h0 n (by simpa using hn), ?_⟩
  rw [tsum_eq_single 1 fun n hn => h0 n hn]
  simp

private theorem nb_add {ρ : ℝ} (hρ : 0 ≤ ρ) {T₁ T₂ : PowerSeries ℂ} {B₁ B₂ : ℝ} (h₁ : NB ρ T₁ B₁)
    (h₂ : NB ρ T₂ B₂) : NB ρ (T₁ + T₂) (B₁ + B₂) := by
  have hle : ∀ n : ℕ, ‖PowerSeries.coeff n (T₁ + T₂)‖ * ρ ^ n ≤
      ‖PowerSeries.coeff n T₁‖ * ρ ^ n + ‖PowerSeries.coeff n T₂‖ * ρ ^ n := by
    intro n
    rw [map_add, ← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hρ n)
  have hs : Summable fun n : ℕ => ‖PowerSeries.coeff n (T₁ + T₂)‖ * ρ ^ n :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hρ n)) hle (h₁.1.add h₂.1)
  refine ⟨hs, ?_⟩
  calc ∑' n, ‖PowerSeries.coeff n (T₁ + T₂)‖ * ρ ^ n
      ≤ ∑' n, (‖PowerSeries.coeff n T₁‖ * ρ ^ n + ‖PowerSeries.coeff n T₂‖ * ρ ^ n) :=
        hs.tsum_le_tsum hle (h₁.1.add h₂.1)
    _ = ∑' n, ‖PowerSeries.coeff n T₁‖ * ρ ^ n + ∑' n, ‖PowerSeries.coeff n T₂‖ * ρ ^ n :=
        h₁.1.tsum_add h₂.1
    _ ≤ B₁ + B₂ := add_le_add h₁.2 h₂.2

private theorem nb_mul {ρ : ℝ} (hρ : 0 ≤ ρ) {T₁ T₂ : PowerSeries ℂ} {B₁ B₂ : ℝ} (h₁ : NB ρ T₁ B₁)
    (h₂ : NB ρ T₂ B₂) : NB ρ (T₁ * T₂) (B₁ * B₂) := by
  have hnn : ∀ (T : PowerSeries ℂ) (n : ℕ), 0 ≤ ‖PowerSeries.coeff n T‖ * ρ ^ n :=
    fun T n => mul_nonneg (norm_nonneg _) (pow_nonneg hρ n)
  have hsn : ∀ n : ℕ, 0 ≤ ∑ kl ∈ Finset.antidiagonal n,
      (‖PowerSeries.coeff kl.1 T₁‖ * ρ ^ kl.1) * (‖PowerSeries.coeff kl.2 T₂‖ * ρ ^ kl.2) :=
    fun n => Finset.sum_nonneg fun kl _ => mul_nonneg (hnn T₁ kl.1) (hnn T₂ kl.2)
  have hs1 : Summable fun n : ℕ => ‖‖PowerSeries.coeff n T₁‖ * ρ ^ n‖ :=
    h₁.1.congr fun n => (Real.norm_of_nonneg (hnn T₁ n)).symm
  have hs2 : Summable fun n : ℕ => ‖‖PowerSeries.coeff n T₂‖ * ρ ^ n‖ :=
    h₂.1.congr fun n => (Real.norm_of_nonneg (hnn T₂ n)).symm
  have hprod := summable_norm_sum_mul_antidiagonal_of_summable_norm hs1 hs2
  have hle : ∀ n : ℕ, ‖PowerSeries.coeff n (T₁ * T₂)‖ * ρ ^ n ≤
      ‖∑ kl ∈ Finset.antidiagonal n,
        (‖PowerSeries.coeff kl.1 T₁‖ * ρ ^ kl.1) * (‖PowerSeries.coeff kl.2 T₂‖ * ρ ^ kl.2)‖ := by
    intro n
    rw [PowerSeries.coeff_mul, Real.norm_of_nonneg (hsn n)]
    calc ‖∑ kl ∈ Finset.antidiagonal n, PowerSeries.coeff kl.1 T₁ * PowerSeries.coeff kl.2 T₂‖ * ρ ^ n
        ≤ (∑ kl ∈ Finset.antidiagonal n, ‖PowerSeries.coeff kl.1 T₁‖ * ‖PowerSeries.coeff kl.2 T₂‖) *
            ρ ^ n :=
          mul_le_mul_of_nonneg_right
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun kl _ => (norm_mul _ _).le)) (pow_nonneg hρ n)
      _ = ∑ kl ∈ Finset.antidiagonal n,
            (‖PowerSeries.coeff kl.1 T₁‖ * ρ ^ kl.1) * (‖PowerSeries.coeff kl.2 T₂‖ * ρ ^ kl.2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun kl hkl => ?_
          rw [← Finset.mem_antidiagonal.mp hkl, pow_add]
          ring
  have hs : Summable fun n : ℕ => ‖PowerSeries.coeff n (T₁ * T₂)‖ * ρ ^ n :=
    Summable.of_nonneg_of_le (hnn _) hle hprod
  refine ⟨hs, ?_⟩
  calc ∑' n, ‖PowerSeries.coeff n (T₁ * T₂)‖ * ρ ^ n
      ≤ ∑' n, ‖∑ kl ∈ Finset.antidiagonal n,
          (‖PowerSeries.coeff kl.1 T₁‖ * ρ ^ kl.1) * (‖PowerSeries.coeff kl.2 T₂‖ * ρ ^ kl.2)‖ :=
        hs.tsum_le_tsum hle hprod
    _ = ∑' n, ∑ kl ∈ Finset.antidiagonal n,
          (‖PowerSeries.coeff kl.1 T₁‖ * ρ ^ kl.1) * (‖PowerSeries.coeff kl.2 T₂‖ * ρ ^ kl.2) :=
        tsum_congr fun n => Real.norm_of_nonneg (hsn n)
    _ = (∑' n, ‖PowerSeries.coeff n T₁‖ * ρ ^ n) * ∑' n, ‖PowerSeries.coeff n T₂‖ * ρ ^ n :=
        (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs1 hs2).symm
    _ ≤ B₁ * B₂ :=
        mul_le_mul h₁.2 h₂.2 (tsum_nonneg (hnn T₂)) ((tsum_nonneg (hnn T₁)).trans h₁.2)

private theorem pow_add_pow_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    a ^ (n + 1) + b ^ (n + 1) ≤ (a + b) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 0 ≤ a ^ (n + 1) * b := mul_nonneg (pow_nonneg ha _) hb
    have h2 : 0 ≤ b ^ (n + 1) * a := mul_nonneg (pow_nonneg hb _) ha
    calc a ^ (n + 1 + 1) + b ^ (n + 1 + 1) ≤ (a ^ (n + 1) + b ^ (n + 1)) * (a + b) := by
          rw [pow_succ a (n + 1), pow_succ b (n + 1)]
          linarith
      _ ≤ (a + b) ^ (n + 1) * (a + b) := mul_le_mul_of_nonneg_right ih (add_nonneg ha hb)
      _ = (a + b) ^ (n + 1 + 1) := (pow_succ _ _).symm

/- ## Series whose specialisations grow at most geometrically -/

section Good

variable {R : Type*} [CommRing R]

/-- The specialisations `ev k T` have weighted norm at most `A^{k+1}`. -/
private def Good (ρ : ℝ) (ev : ℕ → R →+* ℂ) (T : PowerSeries R) : Prop :=
  ∃ A : ℝ, 1 ≤ A ∧ ∀ k : ℕ, NB ρ (PowerSeries.map (ev k) T) (A ^ (k + 1))

private theorem good_C {ρ : ℝ} {ev : ℕ → R →+* ℂ} (m : R)
    (hm : ∃ A : ℝ, 1 ≤ A ∧ ∀ k : ℕ, ‖ev k m‖ ≤ A ^ (k + 1)) : Good ρ ev (PowerSeries.C m) := by
  obtain ⟨A, hA, hAk⟩ := hm
  refine ⟨A, hA, fun k => ?_⟩
  rw [PowerSeries.map_C]
  exact nb_mono (nb_C ρ _) (hAk k)

private theorem good_X {ρ : ℝ} (hρ1 : ρ ≤ 1) (ev : ℕ → R →+* ℂ) :
    Good ρ ev (PowerSeries.X : PowerSeries R) := by
  refine ⟨1, le_refl 1, fun k => ?_⟩
  rw [PowerSeries.map_X, one_pow]
  exact nb_mono (nb_X ρ) hρ1

private theorem good_add {ρ : ℝ} (hρ : 0 ≤ ρ) {ev : ℕ → R →+* ℂ} {T₁ T₂ : PowerSeries R}
    (h₁ : Good ρ ev T₁) (h₂ : Good ρ ev T₂) : Good ρ ev (T₁ + T₂) := by
  obtain ⟨A, hA, hAk⟩ := h₁
  obtain ⟨B, hB, hBk⟩ := h₂
  refine ⟨A + B, by linarith, fun k => ?_⟩
  rw [map_add]
  exact nb_mono (nb_add hρ (hAk k) (hBk k)) (pow_add_pow_le (by linarith) (by linarith) k)

private theorem good_mul {ρ : ℝ} (hρ : 0 ≤ ρ) {ev : ℕ → R →+* ℂ} {T₁ T₂ : PowerSeries R}
    (h₁ : Good ρ ev T₁) (h₂ : Good ρ ev T₂) : Good ρ ev (T₁ * T₂) := by
  obtain ⟨A, hA, hAk⟩ := h₁
  obtain ⟨B, hB, hBk⟩ := h₂
  refine ⟨A * B, one_le_mul_of_one_le_of_one_le hA hB, fun k => ?_⟩
  rw [map_mul, mul_pow]
  exact nb_mul hρ (hAk k) (hBk k)

private theorem good_pow {ρ : ℝ} (hρ : 0 ≤ ρ) {ev : ℕ → R →+* ℂ} {T : PowerSeries R}
    (h : Good ρ ev T) (j : ℕ) : Good ρ ev (T ^ j) := by
  induction j with
  | zero =>
    refine ⟨1, le_refl 1, fun k => ?_⟩
    rw [pow_zero, map_one, one_pow, ← map_one (PowerSeries.C (R := ℂ))]
    exact nb_mono (nb_C ρ 1) (by simp)
  | succ j ih =>
    rw [pow_succ]
    exact good_mul hρ ih h

private theorem good_sum {ρ : ℝ} (hρ : 0 ≤ ρ) {ev : ℕ → R →+* ℂ} {ι : Type*} (s : Finset ι)
    (T : ι → PowerSeries R) (h : ∀ j ∈ s, Good ρ ev (T j)) : Good ρ ev (∑ j ∈ s, T j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, le_refl 1, fun k => ?_⟩
    rw [Finset.sum_empty, map_zero, one_pow, ← map_zero (PowerSeries.C (R := ℂ))]
    exact nb_mono (nb_C ρ 0) (by simp)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact good_add hρ (h a (Finset.mem_insert_self a s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem good_coe_poly {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {ev : ℕ → R →+* ℂ}
    (hC : ∀ m : R, Good ρ ev (PowerSeries.C m)) (P : Polynomial R) :
    Good ρ ev ((P : Polynomial R) : PowerSeries R) := by
  induction P using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.coe_C]
    exact hC a
  | add p q hp hq =>
    rw [Polynomial.coe_add]
    exact good_add hρ hp hq
  | monomial n a _ =>
    rw [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
    exact good_mul hρ (hC a) (good_pow hρ (good_X hρ1 ev) (n + 1))

end Good

/- ## Growth of polynomial values at the orbit points -/

private theorem bdd_aeval {σ : Type*} (pt : ℕ → σ → ℂ)
    (hpt : ∀ o, ∃ A : ℝ, 1 ≤ A ∧ ∀ k : ℕ, ‖pt k o‖ ≤ A ^ (k + 1)) (m : MvPolynomial σ ℚ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ k : ℕ, ‖MvPolynomial.aeval (pt k) m‖ ≤ A ^ (k + 1) := by
  induction m using MvPolynomial.induction_on with
  | C q =>
    refine ⟨max 1 ‖algebraMap ℚ ℂ q‖, le_max_left _ _, fun k => ?_⟩
    rw [MvPolynomial.aeval_C]
    exact (le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) (Nat.succ_ne_zero k))
  | add p q hp hq =>
    obtain ⟨A, hA, hAk⟩ := hp
    obtain ⟨B, hB, hBk⟩ := hq
    refine ⟨A + B, by linarith, fun k => ?_⟩
    rw [map_add]
    exact (norm_add_le _ _).trans ((add_le_add (hAk k) (hBk k)).trans
      (pow_add_pow_le (by linarith) (by linarith) k))
  | mul_X p o hp =>
    obtain ⟨A, hA, hAk⟩ := hp
    obtain ⟨B, hB, hBk⟩ := hpt o
    refine ⟨A * B, one_le_mul_of_one_le_of_one_le hA hB, fun k => ?_⟩
    rw [map_mul, MvPolynomial.aeval_X, norm_mul, mul_pow]
    exact mul_le_mul (hAk k) (hBk k) (norm_nonneg _) (pow_nonneg (by linarith) _)

private theorem norm_aeval_le_of_norm_le_one (bi : Polynomial ℚ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖Polynomial.aeval z bi‖ ≤ ∑ n ∈ Finset.range (bi.natDegree + 1), ‖algebraMap ℚ ℂ (bi.coeff n)‖ := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [Algebra.smul_def, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hz)

private theorem orbitB_bound (d c ei : ℕ) (bi : Polynomial ℚ) (α : ℂ) (h1 : ‖α‖ ≤ 1) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ k : ℕ, ‖orbitB d c ei bi α k‖ ≤ A ^ (k + 1) := by
  have hL0 : 0 ≤ ∑ n ∈ Finset.range (bi.natDegree + 1), ‖algebraMap ℚ ℂ (bi.coeff n)‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  generalize hLdef : (∑ n ∈ Finset.range (bi.natDegree + 1), ‖algebraMap ℚ ℂ (bi.coeff n)‖) = L at hL0
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hce : (1 : ℝ) ≤ ((c : ℝ) + 1) ^ ei := one_le_pow₀ (by linarith)
  have hA1L : 1 + L ≤ 2 * ((c : ℝ) + 1) ^ ei * (L + 1) := by nlinarith
  have hA1 : (1 : ℝ) ≤ 2 * ((c : ℝ) + 1) ^ ei * (L + 1) := by linarith
  have hceA : ((c : ℝ) + 1) ^ ei ≤ 2 * ((c : ℝ) + 1) ^ ei * (L + 1) := by nlinarith
  refine ⟨2 * ((c : ℝ) + 1) ^ ei * (L + 1), hA1, fun k => ?_⟩
  have hk : ‖orbitB d c ei bi α k‖ ≤ (2 * ((c : ℝ) + 1) ^ ei * (L + 1)) ^ k := by
    induction k with
    | zero => simp [orbitB]
    | succ k ih =>
      have hstep : orbitB d c ei bi α (k + 1) =
          orbitB d c ei bi α k + (c : ℂ) ^ (ei * k) * Polynomial.aeval (α ^ d ^ k) bi := by
        unfold orbitB
        rw [Finset.sum_range_succ]
      have hterm : ‖(c : ℂ) ^ (ei * k) * Polynomial.aeval (α ^ d ^ k) bi‖ ≤
          (((c : ℝ) + 1) ^ ei) ^ k * L := by
        rw [norm_mul, norm_pow, Complex.norm_natCast, pow_mul]
        refine mul_le_mul
          (pow_le_pow_left₀ (pow_nonneg hc0 _) (pow_le_pow_left₀ hc0 (by linarith) ei) k) ?_
          (norm_nonneg _) (pow_nonneg (by linarith) _)
        rw [← hLdef]
        exact norm_aeval_le_of_norm_le_one bi _ (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg α) h1)
      have hAk0 : 0 ≤ (2 * ((c : ℝ) + 1) ^ ei * (L + 1)) ^ k := pow_nonneg (by linarith) k
      have hAk : (((c : ℝ) + 1) ^ ei) ^ k ≤ (2 * ((c : ℝ) + 1) ^ ei * (L + 1)) ^ k :=
        pow_le_pow_left₀ (by linarith) hceA k
      rw [hstep]
      calc ‖orbitB d c ei bi α k + (c : ℂ) ^ (ei * k) * Polynomial.aeval (α ^ d ^ k) bi‖
          ≤ (2 * ((c : ℝ) + 1) ^ ei * (L + 1)) ^ k + (((c : ℝ) + 1) ^ ei) ^ k * L :=
            (norm_add_le _ _).trans (add_le_add ih hterm)
        _ ≤ (2 * ((c : ℝ) + 1) ^ ei * (L + 1)) ^ k * (1 + L) := by
            have := mul_le_mul_of_nonneg_right hAk hL0
            linarith
        _ ≤ (2 * ((c : ℝ) + 1) ^ ei * (L + 1)) ^ k * (2 * ((c : ℝ) + 1) ^ ei * (L + 1)) :=
            mul_le_mul_of_nonneg_left hA1L hAk0
        _ = (2 * ((c : ℝ) + 1) ^ ei * (L + 1)) ^ (k + 1) := (pow_succ _ _).symm
  exact hk.trans (pow_le_pow_right₀ hA1 (Nat.le_succ k))

/- ## Specialisation at the orbit points -/

section Orbit

variable {r : ℕ}

/-- Evaluation of the coefficient ring `ℚ[s, w]` at the `k`-th orbit point. -/
private noncomputable def evk (d c : ℕ) (e : Fin r → ℕ) (b : Fin r → Polynomial ℚ) (α : ℂ) (k : ℕ) :
    MvPolynomial (Option (Fin r)) ℚ →+* ℂ :=
  (MvPolynomial.aeval (R := ℚ) (orbitPt d c e b α k)).toRingHom

private theorem evk_bdd (d c : ℕ) (e : Fin r → ℕ) (b : Fin r → Polynomial ℚ) (α : ℂ) (h1 : ‖α‖ ≤ 1)
    (m : MvPolynomial (Option (Fin r)) ℚ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ k : ℕ, ‖evk d c e b α k m‖ ≤ A ^ (k + 1) := by
  refine bdd_aeval (fun k => orbitPt d c e b α k) (fun o => ?_) m
  cases o with
  | none =>
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    refine ⟨(c : ℝ) + 1, by linarith, fun k => ?_⟩
    change ‖(c : ℂ) ^ k‖ ≤ ((c : ℝ) + 1) ^ (k + 1)
    rw [norm_pow, Complex.norm_natCast]
    exact (pow_le_pow_left₀ hc0 (by linarith) k).trans (pow_le_pow_right₀ (by linarith) (Nat.le_succ k))
  | some i => exact orbitB_bound d c (e i) (b i) α h1

/-- The generator `s^{e_i} f_i + w_i` of the auxiliary series. -/
private noncomputable def gen (e : Fin r → ℕ) (f : Fin r → PowerSeries ℚ) (i : Fin r) :
    PowerSeries (MvPolynomial (Option (Fin r)) ℚ) :=
  PowerSeries.C ((MvPolynomial.X none : MvPolynomial (Option (Fin r)) ℚ) ^ e i) *
      PowerSeries.map MvPolynomial.C (f i) +
    PowerSeries.C (MvPolynomial.X (some i) : MvPolynomial (Option (Fin r)) ℚ)

private theorem auxF_eq (e : Fin r → ℕ) (f : Fin r → PowerSeries ℚ) (Q : MvPolynomial (Fin r) ℚ) :
    auxF e f Q = MvPolynomial.aeval (gen e f) Q := rfl

private theorem map_evk_lift (d c : ℕ) (e : Fin r → ℕ) (b : Fin r → Polynomial ℚ) (α : ℂ) (k : ℕ)
    (g : PowerSeries ℚ) :
    PowerSeries.map (evk d c e b α k) (PowerSeries.map MvPolynomial.C g) =
      PowerSeries.map (algebraMap ℚ ℂ) g := by
  ext n
  simp [evk]

private theorem map_evk_gen (d c : ℕ) (e : Fin r → ℕ) (b : Fin r → Polynomial ℚ) (α : ℂ) (k : ℕ)
    (f : Fin r → PowerSeries ℚ) (i : Fin r) :
    PowerSeries.map (evk d c e b α k) (gen e f i) =
      PowerSeries.C (((c : ℂ) ^ k) ^ e i) * PowerSeries.map (algebraMap ℚ ℂ) (f i) +
        PowerSeries.C (orbitB d c (e i) (b i) α k) := by
  rw [gen, map_add, map_mul, PowerSeries.map_C, PowerSeries.map_C, map_evk_lift]
  simp [evk, orbitPt]

private theorem good_lift {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (d c : ℕ) (e : Fin r → ℕ)
    (b : Fin r → Polynomial ℚ) (α : ℂ) (g : PowerSeries ℚ) (hg : PolyGrowth g) :
    Good ρ (evk d c e b α) (PowerSeries.map MvPolynomial.C g) := by
  have hnorm : ‖(ρ : ℂ)‖ = ρ := by rw [Complex.norm_real, Real.norm_of_nonneg hρ]
  have hs : Summable fun n : ℕ => ‖PowerSeries.coeff n (PowerSeries.map (algebraMap ℚ ℂ) g)‖ * ρ ^ n := by
    have h := (evalPS_map_of_polyGrowth g hg (ρ : ℂ) (by rw [hnorm]; exact hρ1)).1
    refine h.congr fun n => ?_
    rw [norm_mul, norm_pow, hnorm]
  refine ⟨max 1 (∑' n, ‖PowerSeries.coeff n (PowerSeries.map (algebraMap ℚ ℂ) g)‖ * ρ ^ n),
    le_max_left _ _, fun k => ?_⟩
  rw [map_evk_lift]
  exact ⟨hs, (le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) (Nat.succ_ne_zero k))⟩

private theorem good_auxF {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (d c : ℕ) (e : Fin r → ℕ)
    (b : Fin r → Polynomial ℚ) (α : ℂ) (h1 : ‖α‖ ≤ 1) (f : Fin r → PowerSeries ℚ)
    (hf : ∀ i, PolyGrowth (f i)) (Q : MvPolynomial (Fin r) ℚ) :
    Good ρ (evk d c e b α) (auxF e f Q) := by
  have hC : ∀ m : MvPolynomial (Option (Fin r)) ℚ, Good ρ (evk d c e b α) (PowerSeries.C m) :=
    fun m => good_C m (evk_bdd d c e b α h1 m)
  rw [auxF_eq]
  induction Q using MvPolynomial.induction_on with
  | C q =>
    rw [MvPolynomial.aeval_C, PowerSeries.algebraMap_apply]
    exact hC _
  | add p q hp hq =>
    rw [map_add]
    exact good_add hρ hp hq
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.aeval_X]
    exact good_mul hρ hp (good_add hρ (good_mul hρ (hC _) (good_lift hρ hρ1 d c e b α (f i) (hf i))) (hC _))

private theorem map_coe_poly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (P : Polynomial R) :
    PowerSeries.map φ ((P : Polynomial R) : PowerSeries R) =
      ((P.map φ : Polynomial S) : PowerSeries S) := by
  ext n
  rw [PowerSeries.coeff_map, Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_map]

private theorem evalPS_coe_poly (q : Polynomial ℂ) (z : ℂ) :
    EvalPS ((q : Polynomial ℂ) : PowerSeries ℂ) z (q.eval z) := by
  induction q using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.coe_C, Polynomial.eval_C]
    exact evalPS_C a z
  | add p q hp hq =>
    rw [Polynomial.coe_add, Polynomial.eval_add]
    exact evalPS_add hp hq
  | monomial n a _ =>
    rw [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact evalPS_mul (evalPS_C a z) (evalPS_pow (evalPS_X z) (n + 1))

/-- At the orbit point the auxiliary series takes the value `Q(f(α))`. -/
private theorem evalPS_auxF (d : ℕ) (hd : 2 ≤ d) (c : ℕ) (e : Fin r → ℕ) (b : Fin r → Polynomial ℚ)
    (f : Fin r → PowerSeries ℚ) (hsys : MahlerSys d (by omega) c e b f) (α : ℂ) (h1 : ‖α‖ < 1)
    (Q : MvPolynomial (Fin r) ℚ) (k : ℕ) (hu : ‖α ^ d ^ k‖ < 1) :
    EvalPS (PowerSeries.map (evk d c e b α k) (auxF e f Q)) (α ^ d ^ k)
      (MvPolynomial.aeval (fun i => evalC (f i) α) Q) := by
  have hcomp : (PowerSeries.map (evk d c e b α k)).comp
      (MvPolynomial.aeval (R := ℚ) (gen e f)).toRingHom =
      (MvPolynomial.aeval (R := ℂ) (fun i => PowerSeries.C (((c : ℂ) ^ k) ^ e i) *
        PowerSeries.map (algebraMap ℚ ℂ) (f i) + PowerSeries.C (orbitB d c (e i) (b i) α k))).toRingHom.comp
        (MvPolynomial.map (algebraMap ℚ ℂ)) := by
    apply MvPolynomial.ringHom_ext
    · intro q
      simp [PowerSeries.algebraMap_apply, evk]
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
        MvPolynomial.map_X, map_evk_gen]
  have hmap := RingHom.congr_fun hcomp Q
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hmap
  rw [auxF_eq, hmap]
  have hev := evalPS_aeval (fun i => PowerSeries.C (((c : ℂ) ^ k) ^ e i) *
      PowerSeries.map (algebraMap ℚ ℂ) (f i) + PowerSeries.C (orbitB d c (e i) (b i) α k)) (α ^ d ^ k)
    (fun i => ((c : ℂ) ^ k) ^ e i * evalC (f i) (α ^ d ^ k) + orbitB d c (e i) (b i) α k)
    (fun i => evalPS_add (evalPS_mul (evalPS_C _ _)
      (evalPS_map_of_polyGrowth (f i) (polyGrowth_of_mahlerSys d hd c e b f hsys i) _ hu)) (evalPS_C _ _))
    (MvPolynomial.map (algebraMap ℚ ℂ) Q)
  have hv : (fun i => ((c : ℂ) ^ k) ^ e i * evalC (f i) (α ^ d ^ k) + orbitB d c (e i) (b i) α k) =
      fun i => evalC (f i) α := by
    funext i
    rw [evalC_iterate d hd c e b f hsys α h1 i k, ← pow_mul, mul_comm k (e i)]
  rw [hv, MvPolynomial.eval_map, ← MvPolynomial.aeval_def] at hev
  exact hev

end Orbit

/- ## T2 : the upper bound -/

/-- **Upper bound on the orbit.**  If `Q(f(α)) = 0` and `∑_{j ≤ n} P_j F^j` is divisible by `z^p`,
`F = Q(s^{e_i} f_i(z) + w_i)`, then `|P_0(α^{d^k}, c^k, B_k(α))| ≤ C^{k+1} |α|^{p d^k}` for a constant
`C ≥ 1` independent of `k`. -/
theorem orbitVal_upper {r : ℕ} (d : ℕ) (hd : 2 ≤ d) (c : ℕ) (e : Fin r → ℕ) (b : Fin r → Polynomial ℚ)
    (f : Fin r → PowerSeries ℚ) (hsys : MahlerSys d (by omega) c e b f)
    (α : ℂ) (h0 : 0 < ‖α‖) (h1 : ‖α‖ < 1)
    (Q : MvPolynomial (Fin r) ℚ) (hQ : MvPolynomial.aeval (fun i => evalC (f i) α) Q = 0)
    (n p : ℕ) (P : ℕ → Polynomial (MvPolynomial (Option (Fin r)) ℚ))
    (hdvd : PowerSeries.X ^ p ∣ ∑ j ∈ Finset.range (n + 1),
      ((P j : Polynomial (MvPolynomial (Option (Fin r)) ℚ)) :
        PowerSeries (MvPolynomial (Option (Fin r)) ℚ)) * auxF e f Q ^ j) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ, ‖orbitVal d c e b α (P 0) k‖ ≤ C ^ (k + 1) * ‖α‖ ^ (p * d ^ k) := by
  have hgoodF := good_auxF h0.le h1 d c e b α h1.le f (polyGrowth_of_mahlerSys d hd c e b f hsys) Q
  have hgoodE : Good ‖α‖ (evk d c e b α) (∑ j ∈ Finset.range (n + 1),
      ((P j : Polynomial (MvPolynomial (Option (Fin r)) ℚ)) :
        PowerSeries (MvPolynomial (Option (Fin r)) ℚ)) * auxF e f Q ^ j) :=
    good_sum h0.le _ _ fun j _ => good_mul h0.le
      (good_coe_poly h0.le h1.le (fun m => good_C m (evk_bdd d c e b α h1.le m)) (P j))
      (good_pow h0.le hgoodF j)
  obtain ⟨A, hA1, hA⟩ := hgoodE
  have hq0 : 0 < ‖α‖ ^ p := pow_pos h0 p
  have hq1 : ‖α‖ ^ p ≤ 1 := pow_le_one₀ h0.le h1.le
  refine ⟨A / ‖α‖ ^ p, (one_le_div hq0).mpr (hq1.trans hA1), fun k => ?_⟩
  have hdk : d ^ k ≠ 0 := pow_ne_zero k (by omega)
  have hunorm : ‖α ^ d ^ k‖ = ‖α‖ ^ d ^ k := norm_pow α (d ^ k)
  have hu : ‖α ^ d ^ k‖ ≤ ‖α‖ := by
    rw [hunorm]
    exact pow_le_of_le_one h0.le h1.le hdk
  have hF := evalPS_auxF d hd c e b f hsys α h1 Q k (lt_of_le_of_lt hu h1)
  rw [hQ] at hF
  have hPj : ∀ j : ℕ, EvalPS (PowerSeries.map (evk d c e b α k)
      ((P j : Polynomial (MvPolynomial (Option (Fin r)) ℚ)) :
        PowerSeries (MvPolynomial (Option (Fin r)) ℚ))) (α ^ d ^ k) (orbitVal d c e b α (P j) k) := by
    intro j
    rw [map_coe_poly]
    exact evalPS_coe_poly _ _
  have hE : EvalPS (PowerSeries.map (evk d c e b α k) (∑ j ∈ Finset.range (n + 1),
      ((P j : Polynomial (MvPolynomial (Option (Fin r)) ℚ)) :
        PowerSeries (MvPolynomial (Option (Fin r)) ℚ)) * auxF e f Q ^ j)) (α ^ d ^ k)
      (orbitVal d c e b α (P 0) k) := by
    rw [map_sum]
    have hsum := evalPS_sum (Finset.range (n + 1))
      (fun j => PowerSeries.map (evk d c e b α k)
        (((P j : Polynomial (MvPolynomial (Option (Fin r)) ℚ)) :
          PowerSeries (MvPolynomial (Option (Fin r)) ℚ)) * auxF e f Q ^ j)) (α ^ d ^ k)
      (fun j => orbitVal d c e b α (P j) k * (0 : ℂ) ^ j)
      (fun j _ => by
        rw [map_mul, map_pow]
        exact evalPS_mul (hPj j) (evalPS_pow hF j))
    have hval : ∑ j ∈ Finset.range (n + 1), orbitVal d c e b α (P j) k * (0 : ℂ) ^ j =
        orbitVal d c e b α (P 0) k := by
      rw [Finset.sum_eq_single 0]
      · rw [pow_zero, mul_one]
      · intro j _ hj
        rw [zero_pow hj, mul_zero]
      · intro h
        exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h
    rw [hval] at hsum
    exact hsum
  have hdvd' : PowerSeries.X ^ p ∣ PowerSeries.map (evk d c e b α k) (∑ j ∈ Finset.range (n + 1),
      ((P j : Polynomial (MvPolynomial (Option (Fin r)) ℚ)) :
        PowerSeries (MvPolynomial (Option (Fin r)) ℚ)) * auxF e f Q ^ j) := by
    obtain ⟨T, hT⟩ := hdvd
    exact ⟨PowerSeries.map (evk d c e b α k) T, by rw [hT, map_mul, map_pow, PowerSeries.map_X]⟩
  have hb := norm_tsum_le_of_X_pow_dvd _ p hdvd' ‖α‖ h0 (hA k).1 (α ^ d ^ k) hu
  rw [hE.2] at hb
  have hA0 : 0 ≤ A ^ (k + 1) := pow_nonneg (by linarith) _
  have hratio : (‖α ^ d ^ k‖ / ‖α‖) ^ p = ‖α‖ ^ (p * d ^ k) / ‖α‖ ^ p := by
    rw [hunorm, div_pow, ← pow_mul, mul_comm (d ^ k) p]
  have hqk : (‖α‖ ^ p) ^ (k + 1) ≤ ‖α‖ ^ p := pow_le_of_le_one hq0.le hq1 (Nat.succ_ne_zero k)
  calc ‖orbitVal d c e b α (P 0) k‖
      ≤ (∑' m, ‖PowerSeries.coeff m (PowerSeries.map (evk d c e b α k) (∑ j ∈ Finset.range (n + 1),
          ((P j : Polynomial (MvPolynomial (Option (Fin r)) ℚ)) :
            PowerSeries (MvPolynomial (Option (Fin r)) ℚ)) * auxF e f Q ^ j))‖ * ‖α‖ ^ m) *
          (‖α ^ d ^ k‖ / ‖α‖) ^ p := hb
    _ ≤ A ^ (k + 1) * (‖α ^ d ^ k‖ / ‖α‖) ^ p :=
        mul_le_mul_of_nonneg_right (hA k).2 (pow_nonneg (div_nonneg (norm_nonneg _) h0.le) p)
    _ = A ^ (k + 1) / ‖α‖ ^ p * ‖α‖ ^ (p * d ^ k) := by
        rw [hratio]
        ring
    _ ≤ (A / ‖α‖ ^ p) ^ (k + 1) * ‖α‖ ^ (p * d ^ k) := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg h0.le _)
        rw [div_pow]
        exact div_le_div_of_nonneg_left hA0 (pow_pos hq0 _) hqk

/- ## N5c : functional independence of the two families -/

/-- The series `g_k(z) = ∑_n d^{k n} z^{d^n}`, `k = 0, …, m`, are algebraically independent over
`ℚ[z]`. -/
theorem eulerGap_algIndep (d : ℕ) (hd : 2 ≤ d) (m : ℕ) :
    AlgebraicIndependent (Polynomial ℚ) (fun k : Fin (m + 1) => eulerGap d k) := by
  by_contra hdep
  obtain ⟨w, lam, a, p, ha, ⟨i0, hi0⟩, hw, heq⟩ :=
    mahlerSys_algDep_imp_rational d hd d hd _ _ _ (eulerGap_mahlerSys d hd m) hdep
  have heq' : ((a : Polynomial ℚ) : PowerSeries ℚ) *
      ∑ i : Fin (m + 1), PowerSeries.C (lam i) * eulerGap d (i : ℕ) = ((p : Polynomial ℚ) : PowerSeries ℚ) :=
    heq
  have hsum : ∑ i : Fin (m + 1), PowerSeries.C (lam i) * eulerGap d (i : ℕ) =
      PowerSeries.C (lam i0) * eulerGap d (i0 : ℕ) := by
    refine Finset.sum_eq_single i0 (fun i _ hi => ?_) (fun h => absurd (Finset.mem_univ i0) h)
    have hz : lam i = 0 := by
      by_contra hne
      exact hi (Fin.ext ((hw i hne).trans (hw i0 hi0).symm))
    rw [hz, map_zero, zero_mul]
  rw [hsum] at heq'
  refine eulerGap_not_rational d hd i0 (Polynomial.C (lam i0) * a) p
    (mul_ne_zero (Polynomial.C_ne_zero.mpr hi0) ha) ?_
  rw [Polynomial.coe_mul, Polynomial.coe_C]
  linear_combination heq'

/-- The series `∑_n z^{m_i d^n}`, for distinct `m_i` not divisible by `d`, are algebraically
independent over `ℚ[z]`. -/
theorem gapSeries_algIndep (d : ℕ) (hd : 2 ≤ d) {r : ℕ} (m : Fin r → ℕ) (hm : ∀ i, ¬ d ∣ m i)
    (hinj : Function.Injective m) :
    AlgebraicIndependent (Polynomial ℚ) (fun i => gapSeries d (m i)) := by
  by_contra hdep
  obtain ⟨_, lam, a, p, ha, hlam, -, heq⟩ :=
    mahlerSys_algDep_imp_rational d hd d hd _ _ _ (gapSeries_mahlerSys d hd m hm) hdep
  exact gapSeries_combination_not_rational d hd m hm hinj lam hlam a p ha heq

/- ## O3 controls for `mahlerSys_algDep_imp_rational` -/

private theorem gap_two_one_eq :
    gapSeries 2 1 = (gapSeries 2 1).expand 2 two_ne_zero +
      ((Polynomial.X : Polynomial ℚ) : PowerSeries ℚ) := by
  have h := gapSeries_mahlerSys 2 (le_refl 2) (fun _ : Fin 1 => 1) (fun _ => by decide) 0
  simpa using h

private theorem gap_two_one_not_rational (s : ℚ) (hs : s ≠ 0) (a p : Polynomial ℚ) (ha : a ≠ 0) :
    ((a : Polynomial ℚ) : PowerSeries ℚ) * (PowerSeries.C s * gapSeries 2 1) ≠
      ((p : Polynomial ℚ) : PowerSeries ℚ) := by
  have h := gapSeries_combination_not_rational 2 (le_refl 2) (fun _ : Fin 1 => 1) (fun _ => by decide)
    (Function.injective_of_subsingleton _) (fun _ => s) ⟨0, hs⟩ a p ha
  rwa [Fin.sum_univ_one] at h

/-- O3: the hypothesis `2 ≤ c` is needed.  With `c = 1` the weights are invisible: the pair
`(g, g)`, `g = ∑ z^{2^n}`, solves the system with `e = (0, 1)`, `b = (z, z)` and is algebraically
dependent, yet no non-trivial combination supported on one weight is rational. -/
theorem o3_mahlerSys_algDep_needs_c_ge_two :
    MahlerSys 2 two_ne_zero 1 (fun i : Fin 2 => (i : ℕ)) (fun _ => Polynomial.X)
        (fun _ => gapSeries 2 1) ∧
      ¬ AlgebraicIndependent (Polynomial ℚ) (fun _ : Fin 2 => gapSeries 2 1) ∧
      ¬ ∃ (w : ℕ) (lam : Fin 2 → ℚ) (a p : Polynomial ℚ), a ≠ 0 ∧ (∃ i, lam i ≠ 0) ∧
        (∀ i, lam i ≠ 0 → (i : ℕ) = w) ∧
        ((a : Polynomial ℚ) : PowerSeries ℚ) * ∑ i, PowerSeries.C (lam i) * gapSeries 2 1 =
          ((p : Polynomial ℚ) : PowerSeries ℚ) := by
  refine ⟨fun i => ?_, fun hAI => ?_, ?_⟩
  · change gapSeries 2 1 = PowerSeries.C (((1 : ℕ) : ℚ) ^ (i : ℕ)) * (gapSeries 2 1).expand 2 two_ne_zero +
      ((Polynomial.X : Polynomial ℚ) : PowerSeries ℚ)
    rw [Nat.cast_one, one_pow, map_one, one_mul]
    exact gap_two_one_eq
  · have h01 : (0 : Fin 2) = 1 := hAI.injective rfl
    exact absurd h01 (by decide)
  · rintro ⟨w, lam, a, p, ha, ⟨i0, hi0⟩, hw, heq⟩
    rw [Fin.sum_univ_two] at heq
    have hs : lam 0 + lam 1 ≠ 0 := by
      by_cases h0 : lam 0 = 0
      · have h1 : lam 1 ≠ 0 := by
          intro h1
          have hall : ∀ i : Fin 2, lam i = 0 := by
            intro i
            fin_cases i
            · exact h0
            · exact h1
          exact hi0 (hall i0)
        rw [h0, zero_add]
        exact h1
      · have h1 : lam 1 = 0 := by
          by_contra h1
          have e0 := hw 0 h0
          have e1 := hw 1 h1
          rw [← e0] at e1
          exact absurd e1 (by decide)
        rw [h1, add_zero]
        exact h0
    refine gap_two_one_not_rational (lam 0 + lam 1) hs a p ha ?_
    rw [map_add]
    linear_combination heq

/-- O3: the dependence hypothesis is needed.  The single series `g = ∑ z^{2^n}` solves the system
with `c = 2`, `e = 0`, `b = z`; it is algebraically independent over `ℚ[z]` and no non-zero
multiple of it is rational. -/
theorem o3_mahlerSys_algDep_needs_dep :
    MahlerSys 2 two_ne_zero 2 (fun _ : Fin 1 => 0) (fun _ => Polynomial.X) (fun _ => gapSeries 2 1) ∧
      AlgebraicIndependent (Polynomial ℚ) (fun _ : Fin 1 => gapSeries 2 1) ∧
      ¬ ∃ (w : ℕ) (lam : Fin 1 → ℚ) (a p : Polynomial ℚ), a ≠ 0 ∧ (∃ i, lam i ≠ 0) ∧
        (∀ i, lam i ≠ 0 → 0 = w) ∧
        ((a : Polynomial ℚ) : PowerSeries ℚ) * ∑ i, PowerSeries.C (lam i) * gapSeries 2 1 =
          ((p : Polynomial ℚ) : PowerSeries ℚ) := by
  refine ⟨fun _ => ?_, ?_, ?_⟩
  · change gapSeries 2 1 = PowerSeries.C (((2 : ℕ) : ℚ) ^ 0) * (gapSeries 2 1).expand 2 two_ne_zero +
      ((Polynomial.X : Polynomial ℚ) : PowerSeries ℚ)
    rw [pow_zero, map_one, one_mul]
    exact gap_two_one_eq
  · exact gapSeries_algIndep 2 (le_refl 2) (fun _ : Fin 1 => 1) (fun _ => by decide)
      (Function.injective_of_subsingleton _)
  · rintro ⟨_, lam, a, p, ha, hlam, -, heq⟩
    exact gapSeries_combination_not_rational 2 (le_refl 2) (fun _ : Fin 1 => 1) (fun _ => by decide)
      (Function.injective_of_subsingleton _) lam hlam a p ha heq

end PiTower.Staging.W33T2N5cUpperAndFamilies
