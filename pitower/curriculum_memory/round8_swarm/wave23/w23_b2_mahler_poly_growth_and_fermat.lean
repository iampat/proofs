import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.NumberTheory.NumberField.House
import Mathlib.Data.Nat.Factorization.Basic
import PiTower.Verified.SchneiderEngine
import PiTower.Verified.Round8ThueMorseMahler
import PiTower.Verified.Round8MahlerOrderOneAndPaperfolding

/-
# Order-One Mahler Theorem with Polynomially Growing Coefficients and the Fermat Series

Generalizes the order-one inhomogeneous Mahler transcendence theorem to integer power series with
polynomially bounded coefficients, proves the algebraic-implies-rational dichotomy for additive
Mahler equations, and proves transcendence of the Fermat generating series and reciprocal sum.
-/

namespace PiTower.Staging.W23B2MahlerPolyGrowthAndFermat

open scoped Polynomial NumberField
open Polynomial Complex Filter
open Finset hiding coe_add coe_mul coe_sub coe_pow coe_one coe_zero coe_neg
open PowerSeries (coeff_mk coeff_zero_eq_constantCoeff coeff_succ_X_mul constantCoeff_X)
open NumberField (house house_mul_le house_add_le house_pow house_intCast house_sum_le_sum_house house_nonneg
  norm_embedding_le_house norm_norm_le_norm_mul_house_pow)
open PiTower.Round8ThueMorseMahler (thueMorseSign thueMorseSignPS
  thueMorseSignPS_eq_one_sub_X_mul_expand thueMorseSignPS_transcendental_over_poly)
open PiTower.Round8MahlerOrderOneAndPaperfolding (genAuxPS evalF)

/- Section 1: Seed Definitions, Fermat Coefficients, and O3 Seed Controls -/

/-- The coefficient `1 - v₂ n` of the series `∑ X ^ 2 ^ k / (1 + X ^ 2 ^ k)` (`0` at `n = 0`). -/
def fermatCoeff (n : ℕ) : ℤ := if n = 0 then 0 else 1 - (n.factorization 2 : ℤ)

/-- Generating power series of `fermatCoeff` over a commutative ring. -/
noncomputable def fermatPS (R : Type*) [CommRing R] : PowerSeries R :=
  PowerSeries.mk fun n => ((fermatCoeff n : ℤ) : R)

/-- `fermatCoeff` at an even argument. -/
theorem fermatCoeff_two_mul : ∀ n : ℕ, n ≠ 0 → fermatCoeff (2 * n) = fermatCoeff n - 1 := by
  intro n hn
  have h2 : (2 * n).factorization 2 = n.factorization 2 + 1 := by
    rw [Nat.factorization_mul (by norm_num) hn, Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two]; ring
  simp only [fermatCoeff, hn, mul_eq_zero, OfNat.ofNat_ne_zero, false_or, ↓reduceIte, h2]; push_cast; ring

/-- `fermatCoeff` at an odd argument. -/
theorem fermatCoeff_two_mul_add_one : ∀ n : ℕ, fermatCoeff (2 * n + 1) = 1 := by
  intro n; have h : (2 * n + 1).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega); simp [fermatCoeff, h]

/-- First values of `fermatCoeff`. -/
theorem o3_fermatCoeff_values : fermatCoeff 1 = 1 ∧ fermatCoeff 2 = 0 ∧ fermatCoeff 3 = 1 ∧ fermatCoeff 4 = -1 ∧
    fermatCoeff 8 = -2 ∧ fermatCoeff 1024 = -9 := by
  have h1 := fermatCoeff_two_mul_add_one 0
  have h3 := fermatCoeff_two_mul_add_one 1
  have step : ∀ k : ℕ, fermatCoeff (2 ^ k) = 1 - (k : ℤ) := by
    intro k; induction k with
    | zero => simpa using h1
    | succ k ih => rw [pow_succ, mul_comm, fermatCoeff_two_mul _ (by positivity), ih]; push_cast; ring
  refine ⟨by simpa using h1, by simpa using step 1, by simpa using h3, by simpa using step 2, by simpa using step 3, by simpa using step 10⟩

/-- O3 control: the statement for polynomially bounded coefficients contains the bounded case. -/
theorem o3_poly_growth_statement_implies_bounded_statement :
    (∀ (d : ℕ) (hd : 2 ≤ d) (F : PowerSeries ℤ) (A B C : Polynomial ℤ) (M r : ℕ), (∀ n : ℕ, |PowerSeries.coeff n F| ≤ (M : ℤ) * ((n + 1 : ℕ) : ℤ) ^ r) → (A : PowerSeries ℤ) * PowerSeries.expand d (by omega) F = (B : PowerSeries ℤ) * F + (C : PowerSeries ℤ) → (∀ P : Polynomial (Polynomial ℚ), P ≠ 0 → P.eval₂ Polynomial.coeToPowerSeries.ringHom (PowerSeries.map (Int.castRingHom ℚ) F) ≠ 0) → ∀ α : ℂ, IsAlgebraic ℚ α → 0 < ‖α‖ → ‖α‖ < 1 → (∀ k : ℕ, Polynomial.aeval (α ^ d ^ k) A ≠ 0) → Transcendental ℚ (∑' n : ℕ, ((PowerSeries.coeff n F : ℤ) : ℂ) * α ^ n)) → (∀ (d : ℕ) (hd : 2 ≤ d) (F : PowerSeries ℤ) (A B C : Polynomial ℤ) (M : ℕ), (∀ n : ℕ, |PowerSeries.coeff n F| ≤ (M : ℤ)) → (A : PowerSeries ℤ) * PowerSeries.expand d (by omega) F = (B : PowerSeries ℤ) * F + (C : PowerSeries ℤ) → (∀ P : Polynomial (Polynomial ℚ), P ≠ 0 → P.eval₂ Polynomial.coeToPowerSeries.ringHom (PowerSeries.map (Int.castRingHom ℚ) F) ≠ 0) → ∀ α : ℂ, IsAlgebraic ℚ α → 0 < ‖α‖ → ‖α‖ < 1 → (∀ k : ℕ, Polynomial.aeval (α ^ d ^ k) A ≠ 0) → Transcendental ℚ (∑' n : ℕ, ((PowerSeries.coeff n F : ℤ) : ℂ) * α ^ n)) := by
  intro h d hd F A B C M hM; exact h d hd F A B C M 0 (fun n => by simpa using hM n)

private theorem fermatCoeff_two_pow (k : ℕ) : fermatCoeff (2 ^ k) = 1 - (k : ℤ) := by
  induction k with
  | zero => simpa using fermatCoeff_two_mul_add_one 0
  | succ k ih => rw [pow_succ', fermatCoeff_two_mul _ (by positivity), ih]; push_cast; ring

/- Section 2: Auxiliary Bivariate Power Series and Polynomial-Growth Analytic Bounds -/

private theorem map_intCast_ps {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (F : PowerSeries ℤ) :
    PowerSeries.map φ (PowerSeries.map (Int.castRingHom R) F) = PowerSeries.map (Int.castRingHom S) F := by
  ext n; simp [PowerSeries.coeff_map]

private theorem map_genAuxPS {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (F : PowerSeries ℤ) (L : ℕ) (c : Fin (L + 1) × Fin (L + 1) → R) :
    PowerSeries.map φ (genAuxPS F L c) = genAuxPS F L (fun p => φ (c p)) := by
  simp only [genAuxPS, map_sum, map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_X, map_intCast_ps]

private theorem biv_vanish (F : PowerSeries ℤ)
    (htr : ∀ P : (ℚ[X])[X], P ≠ 0 → P.eval₂ coeToPowerSeries.ringHom (PowerSeries.map (Int.castRingHom ℚ) F) ≠ 0) (L : ℕ) :
    ∃ (c : Fin (L + 1) × Fin (L + 1) → ℤ) (V : ℕ), c ≠ 0 ∧ (L + 1) * (L + 1) - 1 ≤ V ∧
      (genAuxPS F L (fun p => (c p : ℂ))).coeff V ≠ 0 ∧
      ∀ n < V, (genAuxPS F L (fun p => (c p : ℂ))).coeff n = 0 := by
  classical
  let m : ℕ := (L + 1) * (L + 1) - 1
  let linMap : (Fin (L + 1) × Fin (L + 1) → ℚ) →ₗ[ℚ] (Fin m → ℚ) :=
    { toFun := fun c k => (genAuxPS F L c).coeff k.1
      map_add' := fun a b => by ext k; simp only [genAuxPS, Pi.add_apply, map_add, add_mul, sum_add_distrib]
      map_smul' := fun r a => by ext k; simp only [genAuxPS, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← mul_sum, PowerSeries.coeff_C_mul, RingHom.id_apply] }
  have hrank : Module.finrank ℚ (Fin m → ℚ) < Module.finrank ℚ (Fin (L + 1) × Fin (L + 1) → ℚ) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin]
    have : 1 ≤ (L + 1) * (L + 1) := by nlinarith
    omega
  obtain ⟨ratC, hker, hratC_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt hrank)
  have hlin0 : linMap ratC = 0 := LinearMap.mem_ker.mp hker
  let denom : ℕ := ∏ p : Fin (L + 1) × Fin (L + 1), (ratC p).den
  have hden_pos : 0 < denom := prod_pos fun p _ => (ratC p).pos
  let intC : Fin (L + 1) × Fin (L + 1) → ℤ := fun p => (ratC p).num * ((denom / (ratC p).den : ℕ) : ℤ)
  have hint_eq : ∀ p, ((intC p : ℤ) : ℚ) = (denom : ℚ) * ratC p := fun p => by
    have hdvd : (ratC p).den ∣ denom := dvd_prod_of_mem _ (mem_univ p)
    have hne : ((ratC p).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ratC p).pos.ne'
    dsimp only [intC]; rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd hne]
    calc ((ratC p).num : ℚ) * ((denom : ℚ) / ((ratC p).den : ℚ)) = (denom : ℚ) * (((ratC p).num : ℚ) / ((ratC p).den : ℚ)) := by ring
      _ = (denom : ℚ) * ratC p := by rw [Rat.num_div_den]
  have hint_ne : intC ≠ 0 := fun h0 => hratC_ne <| by
    ext p; have hp : ((intC p : ℤ) : ℚ) = 0 := by rw [h0]; simp
    rw [hint_eq p, mul_eq_zero] at hp; exact hp.resolve_left (Nat.cast_ne_zero.mpr hden_pos.ne')
  let psQ := genAuxPS F L (fun p => (intC p : ℚ)); let psC := genAuxPS F L (fun p => (intC p : ℂ))
  have hmap : PowerSeries.map (Rat.castHom ℂ) psQ = psC := by dsimp [psQ, psC]; rw [map_genAuxPS]; rfl
  have hps_lt : ∀ n < m, psC.coeff n = 0 := fun n hn => by
    have hq : (genAuxPS F L ratC).coeff n = 0 := by simpa [linMap] using congrFun hlin0 ⟨n, hn⟩
    have hmulQ : psQ = PowerSeries.C (denom : ℚ) * genAuxPS F L ratC := by simp only [psQ, genAuxPS, hint_eq, map_mul, mul_sum, mul_assoc]
    rw [← hmap, PowerSeries.coeff_map, hmulQ, PowerSeries.coeff_C_mul, hq, mul_zero, map_zero]
  let bivP : (ℚ[X])[X] := ∑ j : Fin (L + 1), C (∑ i : Fin (L + 1), C (intC (i, j) : ℚ) * X ^ i.1) * X ^ j.1
  have hbiv_ne : bivP ≠ 0 := by
    obtain ⟨⟨i₀, j₀⟩, hp₀⟩ : ∃ p, intC p ≠ 0 := by by_contra h; push Not at h; exact hint_ne (funext h)
    intro hP0
    have hj : bivP.coeff j₀.1 = ∑ i : Fin (L + 1), C (intC (i, j₀) : ℚ) * X ^ i.1 := by
      rw [finsetSum_coeff, sum_eq_single j₀]
      · rw [coeff_C_mul_X_pow]; simp
      · intro j _ hjne; rw [coeff_C_mul_X_pow]; split_ifs with h <;> [exact absurd (Fin.ext h.symm) hjne; rfl]
      · exact fun h => False.elim (h (mem_univ j₀))
    have hij : (bivP.coeff j₀.1).coeff i₀.1 = (intC (i₀, j₀) : ℚ) := by
      rw [hj, finsetSum_coeff, sum_eq_single i₀]
      · rw [coeff_C_mul_X_pow]; simp
      · intro i _ hine; rw [coeff_C_mul_X_pow]; split_ifs with h <;> [exact absurd (Fin.ext h.symm) hine; rfl]
      · exact fun h => False.elim (h (mem_univ i₀))
    rw [hP0, coeff_zero, coeff_zero] at hij; exact hp₀ (Int.cast_eq_zero.mp hij.symm)
  have hbiv_eval : bivP.eval₂ coeToPowerSeries.ringHom (PowerSeries.map (Int.castRingHom ℚ) F) = psQ := by
    let ev := eval₂RingHom coeToPowerSeries.ringHom (PowerSeries.map (Int.castRingHom ℚ) F)
    change ev bivP = psQ; dsimp [bivP, psQ, genAuxPS]; rw [map_sum]; conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_; rw [map_mul, map_pow]; simp only [ev, coe_eval₂RingHom, eval₂_C, eval₂_X, map_sum, sum_mul]
    exact sum_congr rfl fun i _ => by simp only [coeToPowerSeries.ringHom_apply, coe_mul, coe_C, coe_pow, coe_X]
  have hpsQ_ne : psQ ≠ 0 := hbiv_eval ▸ htr bivP hbiv_ne
  have hpsC_ne : psC ≠ 0 := fun h0 => hpsQ_ne <| by ext n; have hn : psC.coeff n = 0 := by rw [h0, map_zero]
                                                    rw [← hmap, PowerSeries.coeff_map] at hn; exact Rat.cast_injective (hn.trans Rat.cast_zero.symm)
  have hex_v : ∃ n : ℕ, psC.coeff n ≠ 0 := by by_contra h; push Not at h; exact hpsC_ne (by ext n; exact h n)
  let V : ℕ := Nat.find hex_v
  refine ⟨intC, V, hint_ne, ?_, Nat.find_spec hex_v, fun n hn => by by_contra hne; exact Nat.find_min hex_v hn hne⟩
  by_contra hlt; push Not at hlt; exact Nat.find_spec hex_v (hps_lt V hlt)

private def EvalPS (S : PowerSeries ℂ) (z val : ℂ) : Prop :=
  Summable (fun n : ℕ => ‖S.coeff n * z ^ n‖) ∧ (∑' n : ℕ, S.coeff n * z ^ n) = val

private theorem evalPS_C (a z : ℂ) : EvalPS (PowerSeries.C a) z a := by
  have h0 : ∀ n ∉ ({0} : Finset ℕ), (PowerSeries.C a).coeff n * z ^ n = 0 := fun n hn => by simp [PowerSeries.coeff_C_of_ne_zero (by simpa using hn)]
  exact ⟨summable_of_ne_finset_zero (s := {0}) fun n hn => by simp [h0 n hn], by rw [tsum_eq_sum h0]; simp⟩

private theorem evalPS_X (z : ℂ) : EvalPS PowerSeries.X z z := by
  have h0 : ∀ n ∉ ({1} : Finset ℕ), (PowerSeries.X : PowerSeries ℂ).coeff n * z ^ n = 0 := fun n hn => by simp [PowerSeries.coeff_X, show n ≠ 1 by simpa using hn]
  exact ⟨summable_of_ne_finset_zero (s := {1}) fun n hn => by simp [h0 n hn], by rw [tsum_eq_sum h0]; simp⟩

private theorem evalPS_add {S₁ S₂ : PowerSeries ℂ} {z v₁ v₂ : ℂ} (h₁ : EvalPS S₁ z v₁) (h₂ : EvalPS S₂ z v₂) : EvalPS (S₁ + S₂) z (v₁ + v₂) :=
  ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by rw [map_add, add_mul]; exact norm_add_le _ _) (h₁.1.add h₂.1),
   by have heq : (fun n : ℕ => (S₁ + S₂).coeff n * z ^ n) = fun n => S₁.coeff n * z ^ n + S₂.coeff n * z ^ n := funext fun n => by rw [map_add, add_mul]
      rw [heq, h₁.1.of_norm.tsum_add h₂.1.of_norm, h₁.2, h₂.2]⟩

private theorem evalPS_mul {S₁ S₂ : PowerSeries ℂ} {z v₁ v₂ : ℂ} (h₁ : EvalPS S₁ z v₁) (h₂ : EvalPS S₂ z v₂) : EvalPS (S₁ * S₂) z (v₁ * v₂) := by
  have hcoeff : ∀ n : ℕ, (S₁ * S₂).coeff n * z ^ n = ∑ kl ∈ antidiagonal n, (S₁.coeff kl.1 * z ^ kl.1) * (S₂.coeff kl.2 * z ^ kl.2) :=
    fun n => by rw [PowerSeries.coeff_mul, sum_mul]; exact sum_congr rfl fun kl hkl => by rw [← mem_antidiagonal.mp hkl, pow_add]; ring
  exact ⟨(summable_norm_sum_mul_antidiagonal_of_summable_norm h₁.1 h₂.1).congr fun n => by rw [← hcoeff n],
    by rw [tsum_congr hcoeff, ← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h₁.1 h₂.1, h₁.2, h₂.2]⟩

private theorem evalPS_pow {S : PowerSeries ℂ} {z v : ℂ} (h : EvalPS S z v) (k : ℕ) : EvalPS (S ^ k) z (v ^ k) := by
  induction k with | zero => simpa using evalPS_C 1 z | succ k ih => rw [pow_succ, pow_succ]; exact evalPS_mul ih h

private theorem evalPS_sum {ι : Type*} (s : Finset ι) (S : ι → PowerSeries ℂ) (z : ℂ) (v : ι → ℂ)
    (h : ∀ i ∈ s, EvalPS (S i) z (v i)) : EvalPS (∑ i ∈ s, S i) z (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using evalPS_C 0 z
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha]; exact evalPS_add (h a (mem_insert_self a s)) (ih fun i hi => h i (mem_insert_of_mem hi))

private theorem summable_poly_mul_geom (M r : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun n : ℕ => (M : ℝ) * ((n + 1 : ℕ) : ℝ) ^ r * ρ ^ n) := by
  let ρ' : ℝ := (ρ + 1) / 2; have hρ'_pos : 0 < ρ' := by dsimp [ρ']; linarith
  have h1 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ r * ρ' ^ (n + 1)) :=
    (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ r * ρ' ^ n) 1).2
      (summable_pow_mul_geometric_of_norm_lt_one r (by rw [Real.norm_of_nonneg hρ'_pos.le]; dsimp [ρ']; linarith))
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (h1.mul_left ((M : ℝ) / ρ'))
  have hle : ρ ^ n ≤ ρ' ^ n := pow_le_pow_left₀ hρ0 (by dsimp [ρ']; linarith) n
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq
    (by rw [pow_succ, div_mul_eq_mul_div, ← mul_assoc, mul_div_assoc, mul_div_cancel_right₀ _ hρ'_pos.ne'])

private theorem evalPS_map_F {F : PowerSeries ℤ} {M r : ℕ}
    (hM : ∀ n : ℕ, |F.coeff n| ≤ (M : ℤ) * ((n + 1 : ℕ) : ℤ) ^ r) {z : ℂ} (hz : ‖z‖ < 1) :
    EvalPS (PowerSeries.map (Int.castRingHom ℂ) F) z (evalF F z) := by
  have hs : Summable (fun n : ℕ => ‖(PowerSeries.map (Int.castRingHom ℂ) F).coeff n * z ^ n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (summable_poly_mul_geom M r (norm_nonneg z) hz)
    rw [PowerSeries.coeff_map, Int.coe_castRingHom, norm_mul, norm_pow, Complex.norm_intCast]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hM n) (pow_nonneg (norm_nonneg z) n)
  exact ⟨hs, tsum_congr fun n => by rw [PowerSeries.coeff_map, Int.coe_castRingHom]⟩

private theorem evalPS_map_expand {d : ℕ} (hd : 2 ≤ d) {F : PowerSeries ℤ} {M r : ℕ}
    (hM : ∀ n : ℕ, |F.coeff n| ≤ (M : ℤ) * ((n + 1 : ℕ) : ℤ) ^ r) {z : ℂ} (hz : ‖z‖ < 1) :
    EvalPS (PowerSeries.map (Int.castRingHom ℂ) (F.expand d (by omega))) z (evalF F (z ^ d)) := by
  have hd0 : d ≠ 0 := by omega
  let FE := PowerSeries.map (Int.castRingHom ℂ) (F.expand d (by omega))
  have hev := evalPS_map_F hM (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz hd0 : ‖z ^ d‖ < 1)
  let g : ℕ → ℂ := fun n => FE.coeff n * z ^ n
  have hinj : Function.Injective (fun k : ℕ => d * k) := fun a b h => mul_left_cancel₀ hd0 h
  have hcomp : (fun k : ℕ => g (d * k)) = fun k : ℕ => ((F.coeff k : ℤ) : ℂ) * (z ^ d) ^ k := funext fun k => by
    simp [g, FE, PowerSeries.coeff_map, PowerSeries.coeff_expand, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd0), pow_mul]
  have hsupp : Function.support g ⊆ Set.range (fun k : ℕ => d * k) := fun n hn => by
    simp only [Function.mem_support, ne_eq, g, FE, PowerSeries.coeff_map, PowerSeries.coeff_expand] at hn
    by_cases hdvd : d ∣ n
    · obtain ⟨k, rfl⟩ := hdvd; exact ⟨k, rfl⟩
    · simp [hdvd] at hn
  have hnorm_supp : ∀ n ∉ Set.range (fun k : ℕ => d * k), ‖g n‖ = 0 := fun n hn => by
    have : g n = 0 := by by_contra hne; exact hn (hsupp (Function.mem_support.mpr hne))
    simp [this]
  have hcomp_norm : (fun k : ℕ => ‖g (d * k)‖) = fun k : ℕ => ‖(PowerSeries.map (Int.castRingHom ℂ) F).coeff k * (z ^ d) ^ k‖ :=
    funext fun k => by rw [congrFun hcomp k, PowerSeries.coeff_map, Int.coe_castRingHom]
  exact ⟨(hinj.summable_iff hnorm_supp).mp (by rw [Function.comp_def, hcomp_norm]; exact hev.1), by rw [← hinj.tsum_eq hsupp, hcomp]; exact hev.2⟩

private theorem evalPS_map_coe_poly (P : Polynomial ℤ) (z : ℂ) :
    EvalPS (PowerSeries.map (Int.castRingHom ℂ) (P : PowerSeries ℤ)) z (aeval z P) := by
  have h0 : ∀ n ∉ range (P.natDegree + 1), (PowerSeries.map (Int.castRingHom ℂ) (P : PowerSeries ℤ)).coeff n * z ^ n = 0 := fun n hn => by
    rw [mem_range, not_lt] at hn; rw [PowerSeries.coeff_map, coeff_coe, coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul]
  refine ⟨summable_of_ne_finset_zero (s := range (P.natDegree + 1)) fun n hn => by rw [norm_eq_zero]; exact h0 n hn, ?_⟩
  rw [tsum_eq_sum h0, aeval_def, eval₂_eq_sum_range' (algebraMap ℤ ℂ) (Nat.lt_succ_self P.natDegree)]
  exact sum_congr rfl fun n _ => by rw [PowerSeries.coeff_map, coeff_coe, Int.coe_castRingHom, eq_intCast]

private theorem evalF_func_eq {d : ℕ} (hd : 2 ≤ d) {F : PowerSeries ℤ} {A B C : Polynomial ℤ} {M r : ℕ}
    (hM : ∀ n : ℕ, |F.coeff n| ≤ (M : ℤ) * ((n + 1 : ℕ) : ℤ) ^ r)
    (hfeq : (A : PowerSeries ℤ) * F.expand d (by omega) = (B : PowerSeries ℤ) * F + (C : PowerSeries ℤ))
    {z : ℂ} (hz : ‖z‖ < 1) : aeval z A * evalF F (z ^ d) = aeval z B * evalF F z + aeval z C := by
  have h1 : EvalPS (PowerSeries.map (Int.castRingHom ℂ) ((A : PowerSeries ℤ) * F.expand d (by omega)))
      z (aeval z A * evalF F (z ^ d)) := by rw [map_mul]; exact evalPS_mul (evalPS_map_coe_poly A z) (evalPS_map_expand hd hM hz)
  have h2 : EvalPS (PowerSeries.map (Int.castRingHom ℂ) ((B : PowerSeries ℤ) * F + (C : PowerSeries ℤ)))
      z (aeval z B * evalF F z + aeval z C) := by
    rw [map_add, map_mul]; exact evalPS_add (evalPS_mul (evalPS_map_coe_poly B z) (evalPS_map_F hM hz)) (evalPS_map_coe_poly C z)
  rw [← h1.2, congrArg (PowerSeries.map (Int.castRingHom ℂ)) hfeq, h2.2]

private theorem evalPS_genAuxPS {F : PowerSeries ℤ} {M r : ℕ}
    (hM : ∀ n : ℕ, |F.coeff n| ≤ (M : ℤ) * ((n + 1 : ℕ) : ℤ) ^ r)
    (L : ℕ) {z : ℂ} (hz : ‖z‖ < 1) (c : Fin (L + 1) × Fin (L + 1) → ℤ) :
    EvalPS (genAuxPS F L (fun p => (c p : ℂ))) z (∑ i : Fin (L + 1), ∑ j : Fin (L + 1), (c (i, j) : ℂ) * z ^ i.1 * (evalF F z) ^ j.1) := by
  dsimp only [genAuxPS]; refine evalPS_sum _ _ z _ fun _ _ => evalPS_sum _ _ z _ fun j _ => ?_
  simpa [Int.coe_castRingHom] using evalPS_mul (evalPS_mul (evalPS_C (c (_, j) : ℂ) z) (evalPS_pow (evalPS_X z) _)) (evalPS_pow (evalPS_map_F hM hz) j.1)

private theorem lt_pow_self_of_two_le {d : ℕ} (hd : 2 ≤ d) (k : ℕ) : k < d ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := Nat.one_le_pow k d (by omega)
    have : 2 * d ^ k ≤ d ^ (k + 1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ hd
    omega

private theorem biv_asymptotic {d L V : ℕ} (hd : 2 ≤ d)
    {F : PowerSeries ℤ} {M r : ℕ} (hM : ∀ n : ℕ, |F.coeff n| ≤ (M : ℤ) * ((n + 1 : ℕ) : ℤ) ^ r)
    (c : Fin (L + 1) × Fin (L + 1) → ℤ)
    (hV_ne : (genAuxPS F L (fun p => (c p : ℂ))).coeff V ≠ 0)
    (hV_zero : ∀ n < V, (genAuxPS F L (fun p => (c p : ℂ))).coeff n = 0)
    {α : ℂ} (hα_pos : 0 < ‖α‖) (hα_lt1 : ‖α‖ < 1) :
    let E_C := genAuxPS F L (fun p => (c p : ℂ)); let e_V := E_C.coeff V
    let evalE : ℂ → ℂ := fun z => ∑ i : Fin (L + 1), ∑ j : Fin (L + 1), (c (i, j) : ℂ) * z ^ i.1 * (evalF F z) ^ j.1
    ∀ᶠ k : ℕ in atTop, evalE (α ^ (d ^ k)) ≠ 0 ∧ ‖evalE (α ^ (d ^ k))‖ ≤ 2 * ‖e_V‖ * ‖α‖ ^ (V * d ^ k) := by
  intro E_C e_V evalE
  let r₀ : ℝ := (‖α‖ + 1) / 2
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_lt1 : r₀ < 1 := by dsimp [r₀]; linarith
  have hnorm_r₀ : ‖(r₀ : ℂ)‖ = r₀ := Complex.norm_of_nonneg hr₀_pos.le
  have hsum_r : Summable (fun n : ℕ => ‖E_C.coeff n‖ * r₀ ^ n) := by
    convert (evalPS_genAuxPS hM L (z := (r₀ : ℂ)) (by rw [hnorm_r₀]; exact hr₀_lt1) c).1 using 1
    funext n; rw [norm_mul, norm_pow, hnorm_r₀]
  let M_r : ℝ := ∑' n : ℕ, ‖E_C.coeff n‖ * r₀ ^ n
  have hcoeff_bd : ∀ n : ℕ, ‖E_C.coeff n‖ * r₀ ^ n ≤ M_r := fun n => hsum_r.le_tsum n (fun _ _ => by positivity)
  let C_tail : ℝ := 2 * M_r / r₀ ^ (V + 1)
  have htend_zk : Tendsto (fun k : ℕ => ‖α ^ (d ^ k)‖) atTop (nhds 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun k => by rw [norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg α) hα_lt1.le (lt_pow_self_of_two_le hd k).le)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg α) hα_lt1)
  have he_pos : 0 < ‖e_V‖ := norm_pos_iff.mpr hV_ne
  filter_upwards [htend_zk.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < r₀ / 2)),
    (by simpa using htend_zk.const_mul C_tail : Tendsto (fun k : ℕ => C_tail * ‖α ^ (d ^ k)‖) atTop (nhds 0)).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < ‖e_V‖ / 2))] with k hk_r₀ hk_tail
  set z : ℂ := α ^ (d ^ k)
  have hz_pos : 0 < ‖z‖ := by rw [norm_pow]; exact pow_pos hα_pos _
  have hev_z := evalPS_genAuxPS hM L (by linarith : ‖z‖ < 1) c
  have hfin_eq : ∑ n ∈ range (V + 1), E_C.coeff n * z ^ n = e_V * z ^ V := by
    rw [sum_range_succ, sum_eq_zero fun n hn => by rw [hV_zero n (mem_range.mp hn), zero_mul], zero_add]
  let tm : ℕ → ℂ := fun m => E_C.coeff (m + (V + 1)) * z ^ (m + (V + 1))
  let T : ℂ := ∑' m : ℕ, tm m
  have heval_eq : evalE z = e_V * z ^ V + T := by
    have hev_z' : (∑' n : ℕ, E_C.coeff n * z ^ n) = evalE z := hev_z.2
    rw [← hev_z', ← hev_z.1.of_norm.sum_add_tsum_nat_add (V + 1), hfin_eq]
  have hsum_tail_norm : Summable (fun m : ℕ => ‖tm m‖) := (summable_nat_add_iff (V + 1)).2 hev_z.1
  have hgeom_half : Summable (fun m : ℕ => (M_r * (‖z‖ / r₀) ^ (V + 1)) * ((1 : ℝ) / 2) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hT_bd : ‖T‖ ≤ (‖e_V‖ / 2) * ‖z‖ ^ V := by
    have hM_r_nonneg : 0 ≤ M_r := tsum_nonneg fun _ => by positivity
    have hterm_le : ∀ m : ℕ, ‖tm m‖ ≤ (M_r * (‖z‖ / r₀) ^ (V + 1)) * ((1 : ℝ) / 2) ^ m := fun m => by
      have hdiv_le : ‖z‖ / r₀ ≤ 1 / 2 := by rw [div_le_iff₀ hr₀_pos]; linarith
      have hmul_div : ‖z‖ ^ (m + (V + 1)) = r₀ ^ (m + (V + 1)) * (‖z‖ / r₀) ^ (m + (V + 1)) := by rw [← mul_pow, mul_div_cancel₀ _ hr₀_pos.ne']
      calc ‖tm m‖ = (‖E_C.coeff (m + (V + 1))‖ * r₀ ^ (m + (V + 1))) * (‖z‖ / r₀) ^ (m + (V + 1)) := by rw [norm_mul, norm_pow, hmul_div, mul_assoc]
        _ ≤ M_r * (‖z‖ / r₀) ^ (m + (V + 1)) := mul_le_mul_of_nonneg_right (hcoeff_bd (m + (V + 1))) (by positivity)
        _ = (M_r * (‖z‖ / r₀) ^ (V + 1)) * (‖z‖ / r₀) ^ m := by rw [add_comm, pow_add]; ring
        _ ≤ (M_r * (‖z‖ / r₀) ^ (V + 1)) * ((1 : ℝ) / 2) ^ m := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdiv_le m) (by positivity)
    have htsum_geom : (∑' m : ℕ, (M_r * (‖z‖ / r₀) ^ (V + 1)) * ((1 : ℝ) / 2) ^ m) = C_tail * ‖z‖ * ‖z‖ ^ V := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; dsimp [C_tail]; rw [div_pow, pow_succ, show (1 - (1 : ℝ) / 2)⁻¹ = 2 by norm_num]; ring
    exact ((norm_tsum_le_tsum_norm hsum_tail_norm).trans (hsum_tail_norm.tsum_le_tsum hterm_le hgeom_half)).trans_eq htsum_geom |>.trans
      (mul_le_mul_of_nonneg_right hk_tail.le (by positivity))
  have hlead_norm : ‖e_V * z ^ V‖ = ‖e_V‖ * ‖z‖ ^ V := by rw [norm_mul, norm_pow]
  have hsub_tri : ‖e_V * z ^ V‖ - ‖T‖ ≤ ‖evalE z‖ := by
    have h1 := norm_add_le (evalE z) (-T); rw [show evalE z + -T = e_V * z ^ V by rw [heval_eq]; ring, norm_neg] at h1; linarith
  have heval_pos : 0 < ‖evalE z‖ := by have : 0 < (‖e_V‖ / 2) * ‖z‖ ^ V := mul_pos (by positivity) (pow_pos hz_pos V); linarith
  refine ⟨norm_pos_iff.mp heval_pos, ?_⟩
  have hadd_tri : ‖evalE z‖ ≤ ‖e_V * z ^ V‖ + ‖T‖ := heval_eq ▸ norm_add_le _ _
  have hpow_z : ‖z‖ ^ V = ‖α‖ ^ (V * d ^ k) := by rw [norm_pow, ← pow_mul, mul_comm (d ^ k) V]
  rw [hlead_norm] at hadd_tri; rw [← hpow_z]; linarith

/- Section 3: Homogenized Forward Orbit and the Polynomially Bounded Order-One Mahler Theorem -/

private theorem house_npow_mul {K : Type*} [Field K] [NumberField K]
    {D m n : ℕ} {x : K} {A B : ℝ} (hD : (D : ℝ) ≤ A) (hx : house x ≤ B) : house ((D : K) ^ m * x ^ n) ≤ A ^ m * B ^ n := by
  refine (house_mul_le _ _).trans ?_
  rw [house_pow, house_pow, show house (D : K) = D from by simpa using house_intCast (K := K) (D : ℤ)]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hD m) (pow_le_pow_left₀ (house_nonneg _) hx n)
    (pow_nonneg (house_nonneg _) _) (pow_nonneg ((Nat.cast_nonneg D).trans hD) _)

private theorem house_biv_le {K : Type*} [Field K] [NumberField K]
    {D L e : ℕ} {a u v : 𝓞 K} {H : ℝ} (hDH : (D : ℝ) ≤ H) (haH : house (a : K) ≤ H)
    (hu : house (u : K) ≤ H ^ e) (hv : house (v : K) ≤ H ^ e) (c : Fin (L + 1) × Fin (L + 1) → ℤ) :
    let lint : 𝓞 K := ∑ i : Fin (L + 1), ∑ j : Fin (L + 1), (c (i, j) : 𝓞 K) *
      ((D : 𝓞 K) ^ ((L - i.1) * e) * a ^ (i.1 * e)) * (v ^ j.1 * u ^ (L - j.1))
    house (lint : K) ≤ (∑ i : Fin (L + 1), ∑ j : Fin (L + 1), (|(c (i, j) : ℤ)| : ℝ)) * (H ^ 2) ^ (L * e) := by
  intro lint; let jK := algebraMap (𝓞 K) K; have hH_nn : 0 ≤ H := (Nat.cast_nonneg D).trans hDH
  change house (jK lint) ≤ _; dsimp [lint]; rw [map_sum]
  refine (house_sum_le_sum_house _ _).trans ?_; rw [sum_mul]; refine sum_le_sum fun i _ => ?_; rw [map_sum, sum_mul]
  refine (house_sum_le_sum_house _ _).trans (sum_le_sum fun j _ => ?_)
  let p1 := (D : 𝓞 K) ^ ((L - i.1) * e) * a ^ (i.1 * e); let p2 := v ^ j.1 * u ^ (L - j.1)
  have hb1 : house (jK p1) ≤ H ^ (L * e) := by
    simp only [p1, map_mul, map_pow, map_natCast]
    exact (house_npow_mul hDH haH).trans_eq (by rw [← pow_add, ← add_mul, Nat.sub_add_cancel (Nat.lt_succ_iff.mp i.2)])
  have hb2 : house (jK p2) ≤ H ^ (L * e) := by
    simp only [p2, map_mul, map_pow]; refine (house_mul_le _ _).trans ?_; rw [house_pow, house_pow]
    exact (mul_le_mul (pow_le_pow_left₀ (house_nonneg _) hv _) (pow_le_pow_left₀ (house_nonneg _) hu _)
      (pow_nonneg (house_nonneg _) _) (pow_nonneg (pow_nonneg hH_nn _) _)).trans_eq
      (by rw [← pow_mul, ← pow_mul, ← pow_add, ← mul_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp j.2), mul_comm e L])
  rw [map_mul, map_mul]
  refine ((house_mul_le _ _).trans (mul_le_mul_of_nonneg_right (house_mul_le _ _) (house_nonneg _))).trans ?_
  rw [show house (jK (c (i, j) : 𝓞 K)) = (|(c (i, j) : ℤ)| : ℝ) by simp [map_intCast]]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hb1 (by positivity)) hb2 (house_nonneg _) (by positivity)).trans_eq
    (by rw [mul_assoc, ← pow_add, ← two_mul, pow_mul])

private theorem sum_pow_add1_le {d : ℕ} (hd : 2 ≤ d) (k : ℕ) : (∑ r ∈ range k, d ^ r) + 1 ≤ d ^ k := by
  induction k with | zero => simp | succ k ih => rw [sum_range_succ, pow_succ']; have : 2 * d ^ k ≤ d * d ^ k := Nat.mul_le_mul_right _ hd; omega

private def homPoly {R : Type*} [CommRing R] (d dp D : ℕ) (a₀ : R) (P : ℤ[X]) (r : ℕ) : R :=
  ∑ m ∈ range (dp + 1), (P.coeff m : R) * ((D : R) ^ ((dp - m) * d ^ r) * a₀ ^ (m * d ^ r))

private def orbitU {R : Type*} [CommRing R] (d dp D : ℕ) (a₀ : R) (A : ℤ[X]) : ℕ → R
  | 0 => D | k + 1 => orbitU d dp D a₀ A k * homPoly d dp D a₀ A k

private def orbitV {R : Type*} [CommRing R] (d dp D : ℕ) (a₀ b₀ : R) (A B C : ℤ[X]) : ℕ → R
  | 0 => b₀ | k + 1 => orbitV d dp D a₀ b₀ A B C k * homPoly d dp D a₀ B k + orbitU d dp D a₀ A k * homPoly d dp D a₀ C k

private theorem homPoly_eval {K : Type*} [Field K] (embC : K →+* ℂ) (d dp D : ℕ)
    (a₀ : 𝓞 K) {α : ℂ} (ha : embC (algebraMap (𝓞 K) K a₀) = (D : ℂ) * α) (P : ℤ[X]) (hP : P.natDegree ≤ dp) (r : ℕ) :
    embC (algebraMap (𝓞 K) K (homPoly d dp D a₀ P r)) = (D : ℂ) ^ (dp * d ^ r) * aeval (α ^ (d ^ r)) P := by
  let embO := embC.comp (algebraMap (𝓞 K) K); change embO (homPoly d dp D a₀ P r) = _; dsimp only [homPoly]
  rw [map_sum, aeval_def, eval₂_eq_sum_range' (algebraMap ℤ ℂ) (lt_of_le_of_lt hP (Nat.lt_succ_self dp)), mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have hm_le : m ≤ dp := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have hpow : embO ((D : 𝓞 K) ^ ((dp - m) * d ^ r) * a₀ ^ (m * d ^ r)) = (D : ℂ) ^ (dp * d ^ r) * (α ^ (d ^ r)) ^ m := by
    change embC (algebraMap (𝓞 K) K _) = _; simp only [map_mul, map_pow, map_natCast, ha]
    rw [mul_pow, ← mul_assoc, ← pow_add, ← add_mul, Nat.sub_add_cancel hm_le, ← pow_mul, mul_comm (d ^ r) m]
  rw [map_mul, map_intCast, hpow, eq_intCast]; ring

private theorem homPoly_house {K : Type*} [Field K] [NumberField K] (d dp D : ℕ) (a₀ : 𝓞 K)
    {H Mp : ℝ} (hDH : (D : ℝ) ≤ H) (haH : house (a₀ : K) ≤ H)
    (P : ℤ[X]) (hl1 : ∑ m ∈ range (dp + 1), (|(P.coeff m : ℤ)| : ℝ) ≤ Mp) (r : ℕ) :
    house ((homPoly d dp D a₀ P r : 𝓞 K) : K) ≤ Mp * H ^ (dp * d ^ r) := by
  have hH_nn : 0 ≤ H := (Nat.cast_nonneg D).trans hDH; let jK := algebraMap (𝓞 K) K
  change house (jK (homPoly d dp D a₀ P r)) ≤ _; dsimp only [homPoly]; rw [map_sum]
  refine (house_sum_le_sum_house _ _).trans ?_
  calc ∑ m ∈ range (dp + 1), house (jK ((P.coeff m : 𝓞 K) * ((D : 𝓞 K) ^ ((dp - m) * d ^ r) * a₀ ^ (m * d ^ r))))
      ≤ ∑ m ∈ range (dp + 1), (|(P.coeff m : ℤ)| : ℝ) * H ^ (dp * d ^ r) := sum_le_sum fun m hm => by
        have hm_le : m ≤ dp := Nat.lt_succ_iff.mp (mem_range.mp hm)
        rw [map_mul, map_intCast]; refine (house_mul_le _ _).trans ?_
        rw [show house ((P.coeff m : ℤ) : K) = (|(P.coeff m : ℤ)| : ℝ) by simp [house_intCast]]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simp only [map_mul, map_pow, map_natCast]; exact (house_npow_mul hDH haH).trans_eq (by rw [← pow_add, ← add_mul, Nat.sub_add_cancel hm_le])
    _ = (∑ m ∈ range (dp + 1), (|(P.coeff m : ℤ)| : ℝ)) * H ^ (dp * d ^ r) := by rw [← sum_mul]
    _ ≤ Mp * H ^ (dp * d ^ r) := mul_le_mul_of_nonneg_right hl1 (pow_nonneg hH_nn _)

/-- Order-one inhomogeneous Mahler transcendence theorem for power series with polynomially bounded integer coefficients. -/
theorem mahler_order_one_poly_growth_transcendental :
    ∀ (d : ℕ) (hd : 2 ≤ d) (F : PowerSeries ℤ) (A B C : Polynomial ℤ) (M r : ℕ),
      (∀ n : ℕ, |PowerSeries.coeff n F| ≤ (M : ℤ) * ((n + 1 : ℕ) : ℤ) ^ r) →
      (A : PowerSeries ℤ) * PowerSeries.expand d (by omega) F = (B : PowerSeries ℤ) * F + (C : PowerSeries ℤ) →
      (∀ P : Polynomial (Polynomial ℚ), P ≠ 0 →
        P.eval₂ Polynomial.coeToPowerSeries.ringHom (PowerSeries.map (Int.castRingHom ℚ) F) ≠ 0) →
      ∀ α : ℂ, IsAlgebraic ℚ α → 0 < ‖α‖ → ‖α‖ < 1 →
        (∀ k : ℕ, Polynomial.aeval (α ^ d ^ k) A ≠ 0) →
        Transcendental ℚ (∑' n : ℕ, ((PowerSeries.coeff n F : ℤ) : ℂ) * α ^ n) := by
  intro d hd F A B C M r hM hfeq htr α hα h0 h1 hA hβ
  let β := evalF F α; change IsAlgebraic ℚ β at hβ
  let K := IntermediateField.adjoin ℚ ({α, β} : Set ℂ)
  have hfin : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin fun x hx => by rcases hx with rfl | rfl <;> [exact hα.isIntegral; exact hβ.isIntegral]
  have : NumberField K := NumberField.mk
  let embC := K.val.toRingHom; let jK := algebraMap (𝓞 K) K; let embO := embC.comp jK; let degK := Module.finrank ℚ K
  let αK : K := ⟨α, IntermediateField.subset_adjoin ℚ _ (by simp)⟩; let βK : K := ⟨β, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  obtain ⟨q_α, hqα, hα_int⟩ := PiTower.SchneiderEngine.exists_pos_nat_mul_isIntegral αK hα
  obtain ⟨q_β, hqβ, hβ_int⟩ := PiTower.SchneiderEngine.exists_pos_nat_mul_isIntegral βK hβ
  let D₀ := q_α * q_β; have hD_pos : 1 ≤ D₀ := Nat.mul_pos hqα hqβ
  let a₀ : 𝓞 K := (q_β : 𝓞 K) * ⟨(q_α : K) * αK, hα_int⟩; let b₀ : 𝓞 K := (q_α : 𝓞 K) * ⟨(q_β : K) * βK, hβ_int⟩
  have haK : jK a₀ = (D₀ : K) * αK := by change ((q_β : 𝓞 K) : K) * ((q_α : K) * αK) = _; simp only [map_natCast, D₀, Nat.cast_mul]; ring
  have hbK : jK b₀ = (D₀ : K) * βK := by change ((q_α : 𝓞 K) : K) * ((q_β : K) * βK) = _; simp only [map_natCast, D₀, Nat.cast_mul]; ring
  have ha_emb : embC (jK a₀) = (D₀ : ℂ) * α := by have : embC αK = α := rfl; rw [haK, map_mul, map_natCast, this]
  have hb_emb : embC (jK b₀) = (D₀ : ℂ) * β := by have : embC βK = β := rfl; rw [hbK, map_mul, map_natCast, this]
  let hs := fun x : 𝓞 K => house (jK x); let H := max (D₀ : ℝ) (max (hs a₀) (max (hs b₀) 1))
  have hH1 : 1 ≤ H := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hDH : (D₀ : ℝ) ≤ H := le_max_left _ _; have haH : hs a₀ ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have hbH : hs b₀ ≤ H := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  let dp := max A.natDegree (max B.natDegree C.natDegree)
  let l1 : ℤ[X] → ℝ := fun P => ∑ m ∈ range (dp + 1), (|(P.coeff m : ℤ)| : ℝ)
  let Mp := max 1 (max (l1 A) (max (l1 B) (l1 C)))
  have hM1 : 1 ≤ Mp := le_max_left _ _; have hMA : l1 A ≤ Mp := (le_max_left _ _).trans (le_max_right _ _)
  have hMB : l1 B ≤ Mp := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hMC : l1 C ≤ Mp := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  let hp := homPoly d dp D₀ a₀; let hpe := homPoly_eval embC d dp D₀ a₀ ha_emb; let hph := homPoly_house (Mp := Mp) d dp D₀ a₀ hDH haH
  let U := orbitU d dp D₀ a₀ A; let Vs := orbitV d dp D₀ a₀ b₀ A B C; let Sx : ℕ → ℕ := fun k => 1 + dp * ∑ r ∈ range k, d ^ r
  have hU_ne : ∀ k : ℕ, embO (U k) ≠ 0 := fun k => by
    induction k with
    | zero => change embC (jK (D₀ : 𝓞 K)) ≠ 0; simp only [map_natCast]; exact Nat.cast_ne_zero.mpr (by omega)
    | succ k ih =>
      change embO (U k * hp A k) ≠ 0; rw [map_mul]; change embO (U k) * embC (jK (hp A k)) ≠ 0; rw [hpe A (le_max_left _ _) k]
      exact mul_ne_zero ih (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))) (hA k))
  have hV_rel : ∀ k : ℕ, embO (Vs k) = embO (U k) * evalF F (α ^ (d ^ k)) := fun k => by
    induction k with
    | zero => change embC (jK b₀) = embC (jK (D₀ : 𝓞 K)) * evalF F (α ^ (d ^ 0)); rw [hb_emb, map_natCast, pow_zero, pow_one]; rfl
    | succ k ih =>
      have hzk : ‖α ^ (d ^ k)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg α) h1 (pow_ne_zero k (by omega))
      have hfeq_z := evalF_func_eq hd hM hfeq hzk
      change embO (Vs k * hp B k + U k * hp C k) = embO (U k * hp A k) * evalF F (α ^ d ^ (k + 1))
      rw [map_add, map_mul, map_mul, map_mul, ih]
      change (embO (U k) * evalF F (α ^ d ^ k)) * embC (jK (hp B k)) + embO (U k) * embC (jK (hp C k)) =
        (embO (U k) * embC (jK (hp A k))) * evalF F (α ^ d ^ (k + 1))
      rw [hpe A (le_max_left _ _) k, hpe B ((le_max_left _ _).trans (le_max_right _ _)) k,
        hpe C ((le_max_right _ _).trans (le_max_right _ _)) k, ← show (α ^ (d ^ k)) ^ d = α ^ (d ^ (k + 1)) by rw [← pow_mul, pow_succ]]
      calc (embO (U k) * evalF F (α ^ d ^ k)) * (↑D₀ ^ (dp * d ^ k) * aeval (α ^ d ^ k) B) + embO (U k) * (↑D₀ ^ (dp * d ^ k) * aeval (α ^ d ^ k) C)
          = embO (U k) * ↑D₀ ^ (dp * d ^ k) * (aeval (α ^ d ^ k) B * evalF F (α ^ d ^ k) + aeval (α ^ d ^ k) C) := by ring
        _ = (embO (U k) * (↑D₀ ^ (dp * d ^ k) * aeval (α ^ d ^ k) A)) * evalF F ((α ^ d ^ k) ^ d) := by rw [← hfeq_z]; ring
  have hUV_house : ∀ k : ℕ, hs (U k) ≤ (2 * Mp) ^ k * H ^ (Sx k) ∧ hs (Vs k) ≤ (2 * Mp) ^ k * H ^ (Sx k) := fun k => by
    induction k with
    | zero =>
      have hU0 : hs (D₀ : 𝓞 K) ≤ H := by change house (jK (D₀ : 𝓞 K)) ≤ H; rw [map_natCast, show house (D₀ : K) = (D₀ : ℝ) from by simpa using house_intCast (K := K) (D₀ : ℤ)]; exact hDH
      simpa [U, orbitU, Vs, orbitV, Sx] using And.intro hU0 hbH
    | succ k ih =>
      have hS : Sx (k + 1) = Sx k + dp * d ^ k := by dsimp [Sx]; rw [sum_range_succ]; ring
      have h2_le : (2 * Mp) ^ k * Mp ≤ (2 * Mp) ^ (k + 1) := by
        have h2k : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
        calc (2 * Mp) ^ k * Mp = (2 : ℝ) ^ k * Mp ^ (k + 1) := by rw [mul_pow, pow_succ]; ring
          _ ≤ (2 : ℝ) ^ (k + 1) * Mp ^ (k + 1) := mul_le_mul_of_nonneg_right h2k (pow_nonneg (by linarith) _)
          _ = (2 * Mp) ^ (k + 1) := by rw [← mul_pow]
      have hm_step : ∀ {X P}, hs X ≤ (2 * Mp) ^ k * H ^ Sx k → l1 P ≤ Mp → hs (X * hp P k) ≤ (2 * Mp) ^ k * Mp * H ^ (Sx k + dp * d ^ k) :=
        fun hX hl => (house_mul_le _ _).trans <| (mul_le_mul hX (hph _ hl k) (house_nonneg _) (by positivity)).trans_eq (by rw [pow_add]; ring)
      constructor
      · change hs (U k * hp A k) ≤ _; rw [hS]; exact (hm_step ih.1 hMA).trans (mul_le_mul_of_nonneg_right h2_le (pow_nonneg (by linarith) _))
      · change house (jK (Vs k * hp B k + U k * hp C k)) ≤ _; rw [map_add, hS]
        calc house (jK (Vs k * hp B k) + jK (U k * hp C k)) ≤ hs (Vs k * hp B k) + hs (U k * hp C k) := house_add_le _ _
          _ ≤ 2 * ((2 * Mp) ^ k * Mp * H ^ (Sx k + dp * d ^ k)) := by linarith [hm_step ih.2 hMB, hm_step ih.1 hMC]
          _ = (2 * Mp) ^ (k + 1) * H ^ (Sx k + dp * d ^ k) := by rw [pow_succ']; ring
  let Hs := 2 * Mp * H ^ (dp + 1)
  have hHs : H ≤ Hs := by
    calc H = 1 * H := (one_mul H).symm
      _ ≤ (2 * Mp) * H ^ (dp + 1) := mul_le_mul (by linarith) (by simpa using pow_le_pow_right₀ hH1 (Nat.le_add_left 1 dp)) (by linarith) (by linarith)
  have hstep_bd : ∀ k : ℕ, (2 * Mp) ^ k * H ^ (Sx k) ≤ Hs ^ (d ^ k) := fun k => by
    have hk_le : k ≤ d ^ k := (lt_pow_self_of_two_le hd k).le
    have hS_le : Sx k ≤ (dp + 1) * d ^ k := by have := sum_pow_add1_le hd k; have := Nat.one_le_pow k d (by omega); dsimp [Sx]; nlinarith
    calc (2 * Mp) ^ k * H ^ (Sx k) ≤ (2 * Mp) ^ (d ^ k) * H ^ ((dp + 1) * d ^ k) :=
          mul_le_mul (pow_le_pow_right₀ (by linarith) hk_le) (pow_le_pow_right₀ hH1 hS_le) (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
      _ = Hs ^ (d ^ k) := by dsimp [Hs]; conv_rhs => rw [mul_pow, ← pow_mul]
  let H2 := Hs ^ 2; let C₁ := H2 * H2 ^ (degK - 1)
  obtain ⟨L, hL1, hL_sm⟩ := ((eventually_ge_atTop 1).and ((by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg α) h1).const_mul C₁ :
    Tendsto (fun L : ℕ => C₁ * ‖α‖ ^ L) atTop (nhds 0)).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).exists
  obtain ⟨c, V, -, hNV, hV_ne, hV_zero⟩ := biv_vanish F htr L
  let leadE := (genAuxPS F L (fun p => (c p : ℂ))).coeff V
  let evalFun : ℂ → ℂ := fun z => ∑ i : Fin (L + 1), ∑ j : Fin (L + 1), (c (i, j) : ℂ) * z ^ i.1 * (evalF F z) ^ j.1
  have hLLV : L * L ≤ V := by
    have : L * L + 1 ≤ (L + 1) * (L + 1) := by nlinarith
    omega
  have hstep : C₁ ^ L * ‖α‖ ^ V ≤ 1 / 2 := calc
    C₁ ^ L * ‖α‖ ^ V ≤ C₁ ^ L * ‖α‖ ^ (L * L) := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg α) h1.le hLLV) (by positivity)
    _ = (C₁ * ‖α‖ ^ L) ^ L := by rw [pow_mul, ← mul_pow]
    _ ≤ ((1 : ℝ) / 2) ^ L := pow_le_pow_left₀ (by positivity) hL_sm.le L
    _ ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  let csum : ℝ := ∑ i : Fin (L + 1), ∑ j : Fin (L + 1), (|(c (i, j) : ℤ)| : ℝ)
  let Kc := 2 * ‖leadE‖ * csum ^ (degK - 1); have hKc_nn : 0 ≤ Kc := by positivity
  obtain ⟨k, _, ⟨heval_ne, heval_ub⟩, hk_small⟩ := ((eventually_ge_atTop 1).and ((biv_asymptotic hd hM c hV_ne hV_zero h0 h1).and
    ((by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul Kc :
      Tendsto (fun k : ℕ => Kc * ((1 : ℝ) / 2) ^ k) atTop (nhds 0)).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))))).exists
  let lint : 𝓞 K := ∑ i : Fin (L + 1), ∑ j : Fin (L + 1), (c (i, j) : 𝓞 K) * ((D₀ : 𝓞 K) ^ ((L - i.1) * d ^ k) * a₀ ^ (i.1 * d ^ k)) * (Vs k ^ j.1 * U k ^ (L - j.1))
  have hιη : embO lint = (D₀ : ℂ) ^ (L * d ^ k) * (embO (U k)) ^ L * evalFun (α ^ (d ^ k)) := by
    dsimp only [lint, evalFun]; rw [map_sum, mul_sum]; refine sum_congr rfl fun i _ => ?_; rw [map_sum, mul_sum]; refine sum_congr rfl fun j _ => ?_
    have hpart1 : embO ((D₀ : 𝓞 K) ^ ((L - i.1) * d ^ k) * a₀ ^ (i.1 * d ^ k)) = (D₀ : ℂ) ^ (L * d ^ k) * (α ^ (d ^ k)) ^ i.1 := by
      change embC (jK _) = _; simp only [map_mul, map_pow, map_natCast, haK]
      rw [show embC αK = α from rfl, mul_pow, ← mul_assoc, ← pow_add, ← add_mul, Nat.sub_add_cancel (Nat.lt_succ_iff.mp i.2), ← pow_mul, mul_comm (d ^ k) i.1]
    have hpart2 : embO (Vs k ^ j.1 * U k ^ (L - j.1)) = (embO (U k)) ^ L * (evalF F (α ^ (d ^ k))) ^ j.1 := by
      change embC (jK _) = _; simp only [map_mul, map_pow, show embC (jK (Vs k)) = embO (Vs k) from rfl, show embC (jK (U k)) = embO (U k) from rfl, hV_rel k, mul_pow]
      rw [mul_assoc, mul_comm ((evalF F (α ^ (d ^ k))) ^ j.1), ← mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp j.2)]
    rw [map_mul, map_mul, map_intCast, hpart1, hpart2]; ring
  have hη_ne : (lint : K) ≠ 0 := fun h0' => by
    have hι0 : embO lint = 0 := by change embC (lint : K) = 0; rw [h0', map_zero]
    rw [hιη, mul_eq_zero, mul_eq_zero, pow_eq_zero_iff (by positivity), pow_eq_zero_iff (by omega)] at hι0
    rcases hι0 with (hD | hU0) | hE; exacts [(Nat.cast_ne_zero.mpr (by omega) : (D₀ : ℂ) ≠ 0) hD, hU_ne k hU0, heval_ne hE]
  have hU_house : hs (U k) ≤ Hs ^ (d ^ k) := (hUV_house k).1.trans (hstep_bd k)
  have hη_house : hs lint ≤ csum * H2 ^ (L * d ^ k) := house_biv_le (hDH.trans hHs) (haH.trans hHs) hU_house ((hUV_house k).2.trans (hstep_bd k)) c
  have hnorm_ιη : ‖embC (lint : K)‖ ≤ 2 * ‖leadE‖ * H2 ^ (L * d ^ k) * ‖α‖ ^ (V * d ^ k) := by
    change ‖embO lint‖ ≤ _; rw [hιη, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
    have hpow2 : Hs ^ (L * d ^ k) * (Hs ^ (d ^ k)) ^ L = H2 ^ (L * d ^ k) := by dsimp [H2]; rw [← pow_mul, mul_comm (d ^ k) L, ← pow_add, ← two_mul, pow_mul]
    refine (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) (hDH.trans hHs) _)
      (pow_le_pow_left₀ (norm_nonneg _) ((norm_embedding_le_house (U k : K) embC).trans hU_house) _) (by positivity) (by positivity))
      heval_ub (norm_nonneg _) (by positivity)).trans_eq (by rw [← hpow2]; ring)
  have hnorm_ge1 : (1 : ℝ) ≤ ‖Algebra.norm ℚ (lint : K)‖ := PiTower.SchneiderEngine.one_le_norm_algebraNorm_of_ne_zero lint hη_ne
  have hliouv : ‖Algebra.norm ℚ (lint : K)‖ ≤ ‖embC (lint : K)‖ * hs lint ^ (degK - 1) := norm_norm_le_norm_mul_house_pow (lint : K) embC
  have hhouse_pow : hs lint ^ (degK - 1) ≤ csum ^ (degK - 1) * H2 ^ ((degK - 1) * (L * d ^ k)) :=
    (pow_le_pow_left₀ (house_nonneg _) hη_house _).trans_eq (by rw [mul_pow, ← pow_mul, mul_comm (L * d ^ k) (degK - 1)])
  have hprod_lt : ‖embC (lint : K)‖ * hs lint ^ (degK - 1) < 1 := by
    refine (mul_le_mul hnorm_ιη hhouse_pow (pow_nonneg (house_nonneg _) _) (by positivity)).trans_lt ?_
    have hA_eq : H2 ^ (L * d ^ k) = (H2 ^ L) ^ (d ^ k) := by rw [← pow_mul H2]
    have hB_eq : H2 ^ ((degK - 1) * (L * d ^ k)) = ((H2 ^ (degK - 1)) ^ L) ^ (d ^ k) := by
      rw [← pow_mul H2, ← pow_mul H2]; congr 1; ring
    have hα_eq : ‖α‖ ^ (V * d ^ k) = (‖α‖ ^ V) ^ (d ^ k) := by rw [← pow_mul]
    rw [show (2 * ‖leadE‖ * H2 ^ (L * d ^ k) * ‖α‖ ^ (V * d ^ k)) * (csum ^ (degK - 1) * H2 ^ ((degK - 1) * (L * d ^ k))) =
      Kc * (C₁ ^ L * ‖α‖ ^ V) ^ (d ^ k) by dsimp [Kc, C₁]; rw [hA_eq, hB_eq, hα_eq, mul_pow, mul_pow, mul_pow]; ring]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hstep _) hKc_nn).trans_lt <|
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (lt_pow_self_of_two_le hd k).le) hKc_nn).trans_lt hk_small
  linarith

/- Section 4: Additive Mahler Algebraic-Implies-Rational Dichotomy -/

private theorem coe_poly_expand {R : Type*} [CommRing R] (d : ℕ) (hd : 2 ≤ d) (A : R[X]) :
    ((expand R d A : R[X]) : PowerSeries R) = (A : PowerSeries R).expand d (by omega) := by
  ext k; rw [coeff_coe, coeff_expand (by omega : 0 < d), PowerSeries.coeff_expand, coeff_coe]

private theorem ps_expand_C {R : Type*} [CommRing R] (d : ℕ) (hd : 2 ≤ d) (c : R) :
    (PowerSeries.C c).expand d (by omega) = PowerSeries.C c := by
  ext n; rcases n with _ | n
  · simp [PowerSeries.coeff_expand]
  · rw [PowerSeries.coeff_expand]; split_ifs with h
    · obtain ⟨k, hk⟩ := h
      have hne : (n + 1) / d ≠ 0 := by rw [hk, Nat.mul_div_cancel_left _ (by omega : 0 < d)]; intro hk0; rw [hk0, mul_zero] at hk; omega
      exact (PowerSeries.coeff_C_of_ne_zero hne).trans (PowerSeries.coeff_C_of_ne_zero (Nat.succ_ne_zero n)).symm
    · exact (PowerSeries.coeff_C_of_ne_zero (Nat.succ_ne_zero n)).symm

private theorem pow_C_mul_X_add_C_coeff_eq_zero {R : Type*} [CommRing R] (e a : R) {j k : ℕ} (hjk : j < k) :
    ((C e * X + C a) ^ j).coeff k = 0 := by
  have hdeg : (C e * X + C a).natDegree ≤ 1 := (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by simp [natDegree_X_le])) (by simp))
  exact coeff_eq_zero_of_natDegree_lt <| (natDegree_pow_le.trans (Nat.mul_le_mul_left j hdeg)).trans_lt (by simpa using hjk)

private theorem pow_C_mul_X_add_C_coeff_self {R : Type*} [CommRing R] (e a : R) (j : ℕ) :
    ((C e * X + C a) ^ j).coeff j = e ^ j := by
  induction j with | zero => simp | succ j ih =>
    rw [pow_succ, mul_add, ← mul_assoc, coeff_add, coeff_mul_X, coeff_mul_C, coeff_mul_C,
      pow_C_mul_X_add_C_coeff_eq_zero e a (Nat.lt_succ_self j), ih, zero_mul, add_zero, pow_succ]

private theorem pow_C_mul_X_add_C_coeff_pred {R : Type*} [CommRing R] (e a : R) :
    ∀ m : ℕ, 1 ≤ m → ((C e * X + C a) ^ m).coeff (m - 1) = (m : R) * e ^ (m - 1) * a := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simp
    · rw [show (m + 1 + 1 - 1 : ℕ) = m + 1 from rfl, pow_succ, mul_add, ← mul_assoc, coeff_add, coeff_mul_X, coeff_mul_C, coeff_mul_C]
      change ((C e * X + C a) ^ (m + 1)).coeff ((m + 1) - 1) * e + ((C e * X + C a) ^ (m + 1)).coeff (m + 1) * a = ((m + 2 : ℕ) : R) * e ^ (m + 1) * a
      rw [ih (by omega), pow_C_mul_X_add_C_coeff_self]; push_cast; ring

private theorem coeff_mul_vanish_lt {R : Type*} [CommRing R] {S T : PowerSeries R} {a b : ℕ}
    (hS : ∀ i < a, S.coeff i = 0) (hT : ∀ j < b, T.coeff j = 0) :
    (∀ n < a + b, (S * T).coeff n = 0) ∧ (S * T).coeff (a + b) = S.coeff a * T.coeff b := by
  constructor
  · intro n hn; rw [PowerSeries.coeff_mul]; refine sum_eq_zero fun kl hkl => ?_
    have hsum : kl.1 + kl.2 = n := mem_antidiagonal.mp hkl
    by_cases h1 : kl.1 < a
    · rw [hS kl.1 h1, zero_mul]
    · rw [hT kl.2 (by omega), mul_zero]
  · rw [PowerSeries.coeff_mul, sum_eq_single (a, b)]
    · intro kl hkl hne; have hsum : kl.1 + kl.2 = a + b := mem_antidiagonal.mp hkl
      by_cases h1 : kl.1 < a
      · rw [hS kl.1 h1, zero_mul]
      · rw [hT kl.2 (by by_contra hge; exact hne (Prod.ext (by omega) (by omega))), mul_zero]
    · exact fun h => False.elim (h (mem_antidiagonal.mpr rfl))

private theorem exists_coeff_ne_zero {R : Type*} [Semiring R] {S : PowerSeries R} (hS : S ≠ 0) : ∃ n : ℕ, S.coeff n ≠ 0 := by
  by_contra h0; push Not at h0; exact hS (by ext n; exact h0 n)

private theorem ps_mul_left_cancel {a b c : PowerSeries ℚ} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  classical
  have hexA := exists_coeff_ne_zero ha; let v := Nat.find hexA
  have hv_ne : a.coeff v ≠ 0 := Nat.find_spec hexA
  have hv_lt : ∀ i < v, a.coeff i = 0 := fun i hi => by by_contra h0; exact Nat.find_min hexA hi h0
  apply sub_eq_zero.mp; by_contra hD
  have hexD := exists_coeff_ne_zero hD; let u := Nat.find hexD
  have hu_ne : (b - c).coeff u ≠ 0 := Nat.find_spec hexD
  have hu_lt : ∀ j < u, (b - c).coeff j = 0 := fun j hj => by by_contra h0; exact Nat.find_min hexD hj h0
  have h0 : a * (b - c) = 0 := by rw [mul_sub, h, sub_self]
  have hcu := (coeff_mul_vanish_lt hv_lt hu_lt).2; rw [h0, map_zero] at hcu; exact mul_ne_zero hv_ne hu_ne hcu.symm

private theorem coeff_expand_vanish_lt {R : Type*} [CommRing R] {d : ℕ} (hd : 2 ≤ d) {S : PowerSeries R} {a : ℕ}
    (hS : ∀ i < a, S.coeff i = 0) :
    (∀ n < d * a, (S.expand d (by omega)).coeff n = 0) ∧ (S.expand d (by omega)).coeff (d * a) = S.coeff a := by
  constructor
  · intro n hn; rw [PowerSeries.coeff_expand]; split_ifs with h
    · obtain ⟨k, rfl⟩ := h; rw [Nat.mul_div_cancel_left _ (by omega : 0 < d)]; exact hS k (by nlinarith)
    · rfl
  · have hdvd : d ∣ d * a := ⟨a, rfl⟩; simp [PowerSeries.coeff_expand, hdvd, Nat.mul_div_cancel_left _ (by omega : 0 < d)]

private theorem eq_C_mul_of_mul_expand_eq {d : ℕ} (hd : 2 ≤ d) {c : ℚ} (hc_ne : c ≠ 0) {A H : PowerSeries ℚ} (hA : A ≠ 0)
    (heq : PowerSeries.C c * H * A.expand d (by omega) = A * H.expand d (by omega)) :
    ∃ γ : ℚ, H = PowerSeries.C γ * A := by
  classical
  have hexA := exists_coeff_ne_zero hA; let v := Nat.find hexA
  have hv_ne : A.coeff v ≠ 0 := Nat.find_spec hexA
  have hv_lt : ∀ i < v, A.coeff i = 0 := fun i hi => by by_contra hne; exact Nat.find_min hexA hi hne
  let γ : ℚ := if c = 1 then H.coeff v / A.coeff v else 0; refine ⟨γ, sub_eq_zero.mp ?_⟩
  let D : PowerSeries ℚ := H - PowerSeries.C γ * A; change D = 0; by_contra hD
  have hexD := exists_coeff_ne_zero hD; let u := Nat.find hexD
  have hu_ne : D.coeff u ≠ 0 := Nat.find_spec hexD
  have hu_lt : ∀ i < u, D.coeff i = 0 := fun i hi => by by_contra hne; exact Nat.find_min hexD hi hne
  have hDeq : PowerSeries.C c * D * A.expand d (by omega) = A * D.expand d (by omega) := by
    by_cases hc1 : c = 1
    · have heq1 : H * A.expand d (by omega) = A * H.expand d (by omega) := by simpa [hc1] using heq
      dsimp only [D]; rw [hc1, map_one, one_mul, sub_mul, heq1, map_sub, map_mul, ps_expand_C d hd]; ring
    · have hγ : γ = 0 := by simp [γ, hc1]
      dsimp only [D]; rw [hγ, map_zero, zero_mul, sub_zero]; exact heq
  have hCu_lt : ∀ i < u, (PowerSeries.C c * D).coeff i = 0 := fun i hi => by rw [PowerSeries.coeff_C_mul, hu_lt i hi, mul_zero]
  have hCu_ne : (PowerSeries.C c * D).coeff u ≠ 0 := by rw [PowerSeries.coeff_C_mul]; exact mul_ne_zero hc_ne hu_ne
  have hLHS := coeff_mul_vanish_lt hCu_lt (coeff_expand_vanish_lt hd hv_lt).1
  have hRHS := coeff_mul_vanish_lt hv_lt (coeff_expand_vanish_lt hd hu_lt).1
  rcases lt_trichotomy u v with hlt | huv | hgt
  · exact absurd (hDeq ▸ hLHS.1 (v + d * u) (by nlinarith)) (by rw [hRHS.2, (coeff_expand_vanish_lt hd hu_lt).2]; exact mul_ne_zero hv_ne hu_ne)
  · by_cases hc1 : c = 1
    · have hγ : γ = H.coeff v / A.coeff v := by simp [γ, hc1]
      exact hu_ne (by dsimp [D]; rw [huv, hγ, map_sub, PowerSeries.coeff_C_mul, div_mul_cancel₀ _ hv_ne, sub_self])
    · have hval : (PowerSeries.C c * D * A.expand d (by omega)).coeff (u + d * v) = (A * D.expand d (by omega)).coeff (v + d * u) := by rw [hDeq, huv]
      rw [hLHS.2, hRHS.2, (coeff_expand_vanish_lt hd hv_lt).2, (coeff_expand_vanish_lt hd hu_lt).2, PowerSeries.coeff_C_mul, huv] at hval
      exact hc1 (mul_right_cancel₀ (mul_ne_zero (huv ▸ hu_ne) hv_ne) (by linear_combination hval))
  · exact absurd (hDeq.symm ▸ hRHS.1 (u + d * v) (by nlinarith)) (by rw [hLHS.2, (coeff_expand_vanish_lt hd hv_lt).2]; exact mul_ne_zero hCu_ne hv_ne)

/-- Algebraic-implies-rational dichotomy for order-one additive Mahler functional equations over `ℚ((X))`. -/
theorem mahler_additive_algebraic_imp_rational :
    ∀ (d : ℕ) (hd : 2 ≤ d) (E C : Polynomial ℚ) (c : ℚ) (f : PowerSeries ℚ),
      E ≠ 0 → c ≠ 0 →
      (E : PowerSeries ℚ) * PowerSeries.expand d (by omega) f = PowerSeries.C c * (E : PowerSeries ℚ) * f + (C : PowerSeries ℚ) →
      (∃ P : Polynomial (Polynomial ℚ), P ≠ 0 ∧ P.eval₂ Polynomial.coeToPowerSeries.ringHom f = 0) →
      ∃ q p : Polynomial ℚ, q ≠ 0 ∧ (d - 1) * q.natDegree ≤ E.natDegree ∧ (q : PowerSeries ℚ) * f = (p : PowerSeries ℚ) := by
  classical
  intro d hd E C_poly c f hE_ne hc_ne hfeq ⟨P, hP, hrel⟩
  let φ : ℚ[X] →+* PowerSeries ℚ := coeToPowerSeries.ringHom
  let exd : PowerSeries ℚ →+* PowerSeries ℚ := (PowerSeries.expand d (by omega) : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ).toRingHom
  let pxd := expand ℚ d; let pC : ℚ →+* PowerSeries ℚ := PowerSeries.C
  have hex : ∃ m : ℕ, ∃ Q : (ℚ[X])[X], Q ≠ 0 ∧ Q.natDegree = m ∧ Q.eval₂ φ f = 0 := ⟨P.natDegree, P, hP, rfl, hrel⟩
  let m : ℕ := Nat.find hex; obtain ⟨P₀, hP₀_ne, hP₀_deg, hP₀_eval⟩ := Nat.find_spec hex; change P₀.natDegree = m at hP₀_deg
  have hm_min : ∀ Q : (ℚ[X])[X], Q ≠ 0 → Q.eval₂ φ f = 0 → m ≤ Q.natDegree := fun Q hQn hQe => Nat.find_min' hex ⟨Q, hQn, rfl, hQe⟩
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hP₀_c : P₀ = C (P₀.coeff 0) := eq_C_of_natDegree_eq_zero (hP₀_deg.trans (by omega))
    have hc0 : P₀.coeff 0 ≠ 0 := fun hc => hP₀_ne (by rw [hP₀_c, hc, map_zero])
    have hev : P₀.eval₂ φ f = (P₀.coeff 0 : PowerSeries ℚ) := by conv_lhs => rw [hP₀_c]; simp [φ]
    rw [hev, coe_eq_zero_iff] at hP₀_eval; exact hc0 hP₀_eval
  let Am : ℚ[X] := P₀.coeff m; let Ap : ℚ[X] := P₀.coeff (m - 1); let Ec : ℚ[X] := Polynomial.C c * E
  have hAm_ne : Am ≠ 0 := by dsimp only [Am]; rw [← hP₀_deg]; exact leadingCoeff_ne_zero.mpr hP₀_ne
  have hEc_ne : Ec ≠ 0 := mul_ne_zero (C_ne_zero.mpr hc_ne) hE_ne
  have hφE_ne : φ E ≠ 0 := by change (E : PowerSeries ℚ) ≠ 0; rwa [ne_eq, coe_eq_zero_iff]
  have hfeq_Q : φ E * exd f = pC c * φ E * f + φ C_poly := by simpa [φ, exd, pC] using hfeq
  let lin : (ℚ[X])[X] := C Ec * X + C C_poly
  let Q₀ : (ℚ[X])[X] := ∑ j ∈ range (m + 1), C (E ^ (m - j) * pxd (P₀.coeff j)) * lin ^ j
  have hQ₀_eval : Q₀.eval₂ φ f = 0 := by
    let ev := eval₂RingHom φ f; change ev Q₀ = 0; dsimp [Q₀]; rw [map_sum]
    have hsum : ∑ j ∈ range (m + 1), ev (C (E ^ (m - j) * pxd (P₀.coeff j)) * lin ^ j) =
        ∑ j ∈ range (m + 1), (φ E) ^ m * (exd (P₀.coeff j : PowerSeries ℚ) * (exd f) ^ j) :=
      sum_congr rfl fun j hj => by
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
        simp only [ev, lin, coe_eval₂RingHom, eval₂_mul, eval₂_C, eval₂_pow, eval₂_add, eval₂_X]
        have hcd : φ (pxd (P₀.coeff j)) = exd (P₀.coeff j : PowerSeries ℚ) := coe_poly_expand d hd _
        rw [show φ Ec * f + φ C_poly = φ E * exd f by rw [show φ Ec = pC c * φ E by simp [Ec, φ, pC]]; exact hfeq_Q.symm,
          mul_pow, map_mul, map_pow, hcd]
        have hp : (φ E) ^ (m - j) * (φ E) ^ j = (φ E) ^ m := by rw [← pow_add, Nat.sub_add_cancel hjm]
        calc (φ E) ^ (m - j) * exd (P₀.coeff j : PowerSeries ℚ) * ((φ E) ^ j * (exd f) ^ j)
            = ((φ E) ^ (m - j) * (φ E) ^ j) * (exd (P₀.coeff j : PowerSeries ℚ) * (exd f) ^ j) := by ring
          _ = (φ E) ^ m * (exd (P₀.coeff j : PowerSeries ℚ) * (exd f) ^ j) := by rw [hp]
    rw [hsum, ← mul_sum, show (∑ j ∈ range (m + 1), exd (P₀.coeff j : PowerSeries ℚ) * (exd f) ^ j) = exd (P₀.eval₂ φ f) by
      rw [eval₂_eq_sum_range, ← hP₀_deg, map_sum]; exact sum_congr rfl fun j _ => by simp only [exd, map_mul, map_pow]; rfl,
      hP₀_eval, map_zero, mul_zero]
  have hQ₀_gt : ∀ k : ℕ, m < k → Q₀.coeff k = 0 := fun k hk => by
    dsimp [Q₀]; rw [finsetSum_coeff]
    exact sum_eq_zero fun j hj => by rw [coeff_C_mul, pow_C_mul_X_add_C_coeff_eq_zero _ _ (lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp hj)) hk), mul_zero]
  have hQ₀_m : Q₀.coeff m = pxd Am * Ec ^ m := by
    dsimp [Q₀]; rw [finsetSum_coeff, sum_eq_single m]
    · rw [coeff_C_mul, pow_C_mul_X_add_C_coeff_self, Nat.sub_self, pow_zero, one_mul]
    · intro j hj hjm; rw [coeff_C_mul, pow_C_mul_X_add_C_coeff_eq_zero _ _ (by have := mem_range.mp hj; omega), mul_zero]
    · exact fun h => False.elim (h (mem_range.mpr (Nat.lt_succ_self m)))
  have hQ₀_pred : Q₀.coeff (m - 1) = Ec ^ (m - 1) * (E * pxd Ap + (m : ℚ[X]) * C_poly * pxd Am) := by
    dsimp [Q₀]; rw [finsetSum_coeff, sum_range_succ, add_comm, ← add_sum_erase _ _ (mem_range.mpr (by omega) : m - 1 ∈ range m)]
    have hrest : ∑ j ∈ (range m).erase (m - 1), (C (E ^ (m - j) * pxd (P₀.coeff j)) * lin ^ j).coeff (m - 1) = 0 :=
      sum_eq_zero fun j hj => by have := (mem_erase.mp hj).1; have := mem_range.mp (mem_erase.mp hj).2; rw [coeff_C_mul, pow_C_mul_X_add_C_coeff_eq_zero _ _ (by omega), mul_zero]
    rw [hrest, add_zero, coeff_C_mul, coeff_C_mul, pow_C_mul_X_add_C_coeff_pred _ _ m hm_pos,
      pow_C_mul_X_add_C_coeff_self, Nat.sub_self, pow_zero, one_mul, show m - (m - 1) = 1 by omega, pow_one]
    change pxd Am * ((m : ℚ[X]) * Ec ^ (m - 1) * C_poly) + (E * pxd Ap) * Ec ^ (m - 1) = _; ring
  let R : (ℚ[X])[X] := C (pxd Am * Ec ^ m) * P₀ - C Am * Q₀
  have hR_eval : R.eval₂ φ f = 0 := by dsimp only [R]; simp only [eval₂_sub, eval₂_mul, eval₂_C, hP₀_eval, hQ₀_eval, mul_zero, sub_zero]
  have hR_zero_ge : ∀ k : ℕ, m ≤ k → R.coeff k = 0 := fun k hk => by
    dsimp only [R]; rw [coeff_sub, coeff_C_mul, coeff_C_mul]
    rcases eq_or_lt_of_le hk with rfl | hk_gt
    · rw [hQ₀_m]; change (pxd Am * Ec ^ m) * Am - Am * (pxd Am * Ec ^ m) = 0; ring
    · rw [coeff_eq_zero_of_natDegree_lt (hP₀_deg.symm ▸ hk_gt), hQ₀_gt k hk_gt, mul_zero, mul_zero, sub_zero]
  have hR_zero : R = 0 := by
    by_contra hR_ne
    have hR_deg_lt : R.natDegree < m := by by_contra hge; push Not at hge; exact (leadingCoeff_ne_zero.mpr hR_ne) (hR_zero_ge R.natDegree hge)
    have := hm_min R hR_ne hR_eval; omega
  have hR_pred : R.coeff (m - 1) = 0 := by rw [hR_zero, coeff_zero]
  dsimp only [R] at hR_pred; rw [coeff_sub, coeff_C_mul, coeff_C_mul, hQ₀_pred] at hR_pred
  have hEcm : Ec ^ m = Ec * Ec ^ (m - 1) := by conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  have hfac : Ec ^ (m - 1) * (Ec * pxd Am * Ap - Am * (E * pxd Ap + (m : ℚ[X]) * C_poly * pxd Am)) = 0 := by
    calc Ec ^ (m - 1) * (Ec * pxd Am * Ap - Am * (E * pxd Ap + (m : ℚ[X]) * C_poly * pxd Am))
        = (pxd Am * (Ec * Ec ^ (m - 1))) * Ap - Am * (Ec ^ (m - 1) * (E * pxd Ap + (m : ℚ[X]) * C_poly * pxd Am)) := by ring
      _ = 0 := by rw [← hEcm]; exact hR_pred
  have hid_poly : E * (Polynomial.C c * pxd Am * Ap - Am * pxd Ap) = (m : ℚ[X]) * C_poly * Am * pxd Am := by
    have h0 := (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero _ hEc_ne); dsimp [Ec] at h0; linear_combination h0
  have hid_ps : φ E * (pC c * exd (φ Am) * φ Ap - φ Am * exd (φ Ap)) =
      φ E * ((pC (m : ℚ) * φ Am * exd (φ Am)) * (exd f - pC c * f)) := by
    have h1 := congrArg φ hid_poly; simp only [map_mul, map_sub] at h1
    have hc1 : φ (pxd Ap) = exd (φ Ap) := coe_poly_expand d hd _
    have hc2 : φ (pxd Am) = exd (φ Am) := coe_poly_expand d hd _
    rw [hc1, hc2, show φ (Polynomial.C c) = pC c by simp [φ, pC],
      show φ (m : ℚ[X]) = pC (m : ℚ) by rw [← C_eq_natCast]; simp [φ, pC],
      show φ C_poly = φ E * (exd f - pC c * f) by linear_combination -hfeq_Q] at h1
    calc φ E * (pC c * exd (φ Am) * φ Ap - φ Am * exd (φ Ap)) = pC (m : ℚ) * (φ E * (exd f - pC c * f)) * φ Am * exd (φ Am) := h1
      _ = φ E * ((pC (m : ℚ) * φ Am * exd (φ Am)) * (exd f - pC c * f)) := by ring
  have hid_cancel := ps_mul_left_cancel hφE_ne hid_ps
  let H : PowerSeries ℚ := φ Ap + pC (m : ℚ) * φ Am * f
  have hC_m : exd (pC (m : ℚ)) = pC (m : ℚ) := ps_expand_C d hd _
  have hH_eq : pC c * H * exd (φ Am) = φ Am * exd H := by
    dsimp [H]; rw [map_add, map_mul, map_mul, hC_m]; linear_combination hid_cancel
  obtain ⟨γ, hγ⟩ := eq_C_mul_of_mul_expand_eq hd hc_ne (by change (Am : PowerSeries ℚ) ≠ 0; rwa [ne_eq, coe_eq_zero_iff]) hH_eq
  let p_new : ℚ[X] := C ((m : ℚ)⁻¹ * γ) * Am - C ((m : ℚ)⁻¹) * Ap
  have hm_q_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrat_rel : (Am : PowerSeries ℚ) * f = (p_new : PowerSeries ℚ) := by
    have hmul : pC (m : ℚ) * ((Am : PowerSeries ℚ) * f) = pC (m : ℚ) * (p_new : PowerSeries ℚ) := by
      rw [show pC (m : ℚ) * ((Am : PowerSeries ℚ) * f) = pC γ * φ Am - φ Ap by change pC (m : ℚ) * (φ Am * f) = _; linear_combination hγ,
        show (p_new : PowerSeries ℚ) = pC ((m : ℚ)⁻¹ * γ) * φ Am - pC ((m : ℚ)⁻¹) * φ Ap by simp [p_new, φ, pC]]
      simp only [mul_sub, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hm_q_ne, map_one, one_mul]
    exact ps_mul_left_cancel (fun h => hm_q_ne (by simpa [pC] using congrArg (fun S : PowerSeries ℚ => S.coeff 0) h)) hmul
  let g : ℚ[X] := EuclideanDomain.gcd Am p_new
  obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_left Am p_new; obtain ⟨p, hp⟩ := EuclideanDomain.gcd_dvd_right Am p_new
  change Am = g * q at hq; change p_new = g * p at hp
  have hg_ne : g ≠ 0 := fun h => hAm_ne (by rw [hq, h, zero_mul])
  have hq_ne : q ≠ 0 := fun h => hAm_ne (by rw [hq, h, mul_zero])
  have hcop : IsCoprime q p := by
    let ga := EuclideanDomain.gcdA Am p_new; let gb := EuclideanDomain.gcdB Am p_new
    refine ⟨ga, gb, mul_left_cancel₀ hg_ne ?_⟩
    have hbez : g = Am * ga + p_new * gb := EuclideanDomain.gcd_eq_gcd_ab Am p_new
    conv_rhs => rw [mul_one, hbez, hq, hp]
    ring
  have hqf : (q : PowerSeries ℚ) * f = (p : PowerSeries ℚ) := by
    have hg_ps_ne : (g : PowerSeries ℚ) ≠ 0 := by rwa [ne_eq, coe_eq_zero_iff]
    refine ps_mul_left_cancel hg_ps_ne ?_
    calc (g : PowerSeries ℚ) * ((q : PowerSeries ℚ) * f) = (Am : PowerSeries ℚ) * f := by rw [← mul_assoc, ← coe_mul, ← hq]
      _ = (p_new : PowerSeries ℚ) := hrat_rel
      _ = (g : PowerSeries ℚ) * (p : PowerSeries ℚ) := by rw [← coe_mul, ← hp]
  have hqf_exp : (pxd q : PowerSeries ℚ) * exd f = (pxd p : PowerSeries ℚ) := by
    rw [coe_poly_expand d hd, coe_poly_expand d hd]; exact (map_mul exd _ _).symm.trans (congrArg exd hqf)
  have hpoly_ps : ((E * q * pxd p : ℚ[X]) : PowerSeries ℚ) = (((Polynomial.C c * E * p + C_poly * q) * pxd q : ℚ[X]) : PowerSeries ℚ) := by
    simp only [coe_add, coe_mul, coe_C]
    calc (E : PowerSeries ℚ) * (q : PowerSeries ℚ) * (pxd p : PowerSeries ℚ)
        = (E : PowerSeries ℚ) * (q : PowerSeries ℚ) * ((pxd q : PowerSeries ℚ) * exd f) := by rw [hqf_exp]
      _ = (q : PowerSeries ℚ) * (pxd q : PowerSeries ℚ) * (φ E * exd f) := by change _ = (q : PowerSeries ℚ) * (pxd q : PowerSeries ℚ) * ((E : PowerSeries ℚ) * exd f); ring
      _ = (pC c * (E : PowerSeries ℚ) * (p : PowerSeries ℚ) + (C_poly : PowerSeries ℚ) * (q : PowerSeries ℚ)) * (pxd q : PowerSeries ℚ) := by
          rw [hfeq_Q]; change (q : PowerSeries ℚ) * (pxd q : PowerSeries ℚ) * (pC c * (E : PowerSeries ℚ) * f + (C_poly : PowerSeries ℚ)) = _; rw [← hqf]; ring
  have hpoly_eq : E * q * pxd p = (Polynomial.C c * E * p + C_poly * q) * pxd q := coe_inj.mp hpoly_ps
  have hcop_d : IsCoprime (pxd q) (pxd p) := hcop.map (expand ℚ d).toRingHom
  have hdvd : pxd q ∣ E * q := hcop_d.dvd_of_dvd_mul_right ⟨Polynomial.C c * E * p + C_poly * q, by linear_combination hpoly_eq⟩
  have hle := natDegree_le_of_dvd hdvd (mul_ne_zero hE_ne hq_ne); rw [natDegree_expand, natDegree_mul hE_ne hq_ne] at hle
  have hdeg_bd : (d - 1) * q.natDegree ≤ E.natDegree := by
    have : d = (d - 1) + 1 := by omega
    rw [this, mul_add, mul_one, mul_comm q.natDegree (d - 1)] at hle
    omega
  exact ⟨q, p, hq_ne, hdeg_bd, hqf⟩

private theorem map_expand_powerSeries {d : ℕ} (hd : 2 ≤ d) (F : PowerSeries ℤ) :
    PowerSeries.map (Int.castRingHom ℚ) (F.expand d (by omega)) =
      (PowerSeries.map (Int.castRingHom ℚ) F).expand d (by omega) := by
  ext n; rw [PowerSeries.coeff_map, PowerSeries.coeff_expand]
  split_ifs with h
  · simp [PowerSeries.coeff_expand, h, PowerSeries.coeff_map]
  · simp [PowerSeries.coeff_expand, h]

/-- If an additive Mahler power series with polynomially bounded integer coefficients takes an algebraic value at a nonzero algebraic point in the open unit disk, then the series is rational. -/
theorem mahler_additive_value_algebraic_imp_rational :
    ∀ (d : ℕ) (hd : 2 ≤ d) (F : PowerSeries ℤ) (C : Polynomial ℤ) (M r : ℕ),
      (∀ n : ℕ, |PowerSeries.coeff n F| ≤ (M : ℤ) * ((n + 1 : ℕ) : ℤ) ^ r) →
      PowerSeries.expand d (by omega) F = F + (C : PowerSeries ℤ) →
      ∀ α : ℂ, IsAlgebraic ℚ α → 0 < ‖α‖ → ‖α‖ < 1 →
        IsAlgebraic ℚ (∑' n : ℕ, ((PowerSeries.coeff n F : ℤ) : ℂ) * α ^ n) →
        ∃ p q : Polynomial ℚ, q ≠ 0 ∧ (q : PowerSeries ℚ) * PowerSeries.map (Int.castRingHom ℚ) F = (p : PowerSeries ℚ) := by
  intro d hd F C M r hM hfeq α hα h0 h1 halg
  have hnot_tr : ¬ ∀ P : Polynomial (Polynomial ℚ), P ≠ 0 →
      P.eval₂ Polynomial.coeToPowerSeries.ringHom (PowerSeries.map (Int.castRingHom ℚ) F) ≠ 0 := by
    intro htr
    have hfeq1 : ((1 : Polynomial ℤ) : PowerSeries ℤ) * PowerSeries.expand d (by omega) F =
        ((1 : Polynomial ℤ) : PowerSeries ℤ) * F + (C : PowerSeries ℤ) := by simpa using hfeq
    exact mahler_order_one_poly_growth_transcendental d hd F 1 1 C M r hM hfeq1 htr α hα h0 h1 (fun k => by simp) halg
  push Not at hnot_tr
  have hfeqQ : ((1 : Polynomial ℚ) : PowerSeries ℚ) * PowerSeries.expand d (by omega) (PowerSeries.map (Int.castRingHom ℚ) F) =
      PowerSeries.C (1 : ℚ) * ((1 : Polynomial ℚ) : PowerSeries ℚ) * PowerSeries.map (Int.castRingHom ℚ) F +
        ((C.map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ) := by
    have hmap := congrArg (PowerSeries.map (Int.castRingHom ℚ)) hfeq
    rw [map_add, map_expand_powerSeries hd F] at hmap
    have hCmap : PowerSeries.map (Int.castRingHom ℚ) (C : PowerSeries ℤ) =
        ((C.map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ) := by
      ext n; simp [PowerSeries.coeff_map, Polynomial.coeff_coe]
    rw [hCmap] at hmap; simpa using hmap
  obtain ⟨q, p, hq_ne, _, hqf⟩ := mahler_additive_algebraic_imp_rational d hd 1 (C.map (Int.castRingHom ℚ)) 1
    (PowerSeries.map (Int.castRingHom ℚ) F) one_ne_zero one_ne_zero hfeqQ hnot_tr
  exact ⟨p, q, hq_ne, hqf⟩

/- Section 5: Fermat Generating Series and Sum of Reciprocals of Fermat Numbers -/

private theorem coeff_sub_expand_fermatPS {R : Type*} [CommRing R] (n : ℕ) :
    (fermatPS R - (fermatPS R).expand 2 (by decide)).coeff n =
      if n = 0 then 0 else if n % 2 = 1 then (1 : R) else -1 := by
  rw [map_sub, fermatPS, coeff_mk, PowerSeries.coeff_expand, coeff_mk]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [fermatCoeff]
  · rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk_eq : n = 2 * k := by omega
      subst hk_eq; have hk0 : k ≠ 0 := by omega
      have hmod : (2 * k) % 2 ≠ 1 := by omega
      have hdvd : 2 ∣ 2 * k := ⟨k, rfl⟩
      simp only [hn0, ↓reduceIte, hmod, hdvd, Nat.mul_div_cancel_left _ (by decide : 0 < 2), fermatCoeff_two_mul k hk0, Int.cast_sub, Int.cast_one]; ring
    · subst hk; have hmod : (2 * k + 1) % 2 = 1 := by omega
      have hndvd : ¬ 2 ∣ 2 * k + 1 := by omega
      simp only [hn0, ↓reduceIte, hmod, hndvd, fermatCoeff_two_mul_add_one k, Int.cast_one, sub_zero]

/-- Formal Mahler functional equation for the Fermat generating series. -/
theorem fermatPS_func_eq :
    ∀ (R : Type) [CommRing R],
      (1 + PowerSeries.X : PowerSeries R) * PowerSeries.expand 2 (by decide) (fermatPS R) =
        (1 + PowerSeries.X : PowerSeries R) * fermatPS R - PowerSeries.X := by
  intro R _
  suffices hdiff : (1 + PowerSeries.X : PowerSeries R) * (fermatPS R - (fermatPS R).expand 2 (by decide)) = PowerSeries.X by
    linear_combination -hdiff
  ext n; let D : PowerSeries R := fermatPS R - (fermatPS R).expand 2 (by decide)
  change ((1 + PowerSeries.X : PowerSeries R) * D).coeff n = (PowerSeries.X : PowerSeries R).coeff n
  rw [add_mul, one_mul, map_add, PowerSeries.coeff_X]
  rcases n with _ | m
  · simp [D, coeff_zero_eq_constantCoeff, coeff_sub_expand_fermatPS 0]
  · rw [coeff_succ_X_mul]; change D.coeff (m + 1) + D.coeff m = if m + 1 = 1 then 1 else 0
    rw [coeff_sub_expand_fermatPS (m + 1), coeff_sub_expand_fermatPS m]
    rcases m with _ | m
    · simp
    · rcases Nat.mod_two_eq_zero_or_one m with hmod | hmod
      · have h1 : (m + 2) % 2 ≠ 1 := by omega
        have h2 : (m + 1) % 2 = 1 := by omega
        simp [h1, h2]
      · have h1 : (m + 2) % 2 = 1 := by omega
        have h2 : (m + 1) % 2 ≠ 1 := by omega
        simp [h1, h2]

private theorem coeff_mul_fermat_deg1 (q p : ℚ[X]) (hq : q.natDegree ≤ 1)
    (heq : (q : PowerSeries ℚ) * fermatPS ℚ = (p : PowerSeries ℚ)) (n : ℕ) (hn : p.natDegree < n + 1) :
    q.coeff 0 * (fermatCoeff (n + 1) : ℚ) + q.coeff 1 * (fermatCoeff n : ℚ) = 0 := by
  have hqk : ((q : PowerSeries ℚ) * fermatPS ℚ).coeff (n + 1) = 0 := by rw [heq, coeff_coe, coeff_eq_zero_of_natDegree_lt hn]
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (q : PowerSeries ℚ).coeff i * (fermatPS ℚ).coeff j) (n + 1)] at hqk
  have hsplit : range (n + 2) = range 2 ∪ Ico 2 (n + 2) := by ext x; simp only [mem_range, mem_union, mem_Ico]; omega
  rw [hsplit, sum_union (by rw [disjoint_left]; intro x h1 h2; simp only [mem_range, mem_Ico] at h1 h2; omega)] at hqk
  have hzero : ∑ i ∈ Ico 2 (n + 2), (q : PowerSeries ℚ).coeff i * (fermatPS ℚ).coeff (n + 1 - i) = 0 :=
    sum_eq_zero fun i hi => by rw [coeff_coe, coeff_eq_zero_of_natDegree_lt (by have := (mem_Ico.mp hi).1; omega), zero_mul]
  rw [hzero, add_zero, sum_range_succ, sum_range_one] at hqk
  simpa [fermatPS, coeff_mk, coeff_coe] using hqk

/-- The formal Fermat generating series is transcendental over `ℚ[X]`. -/
theorem fermatPS_transcendental_over_poly :
    ∀ P : Polynomial (Polynomial ℚ), P ≠ 0 → P.eval₂ Polynomial.coeToPowerSeries.ringHom (fermatPS ℚ) ≠ 0 := by
  intro P hP hrel
  have hfeq : ((1 + Polynomial.X : ℚ[X]) : PowerSeries ℚ) * PowerSeries.expand 2 (by decide) (fermatPS ℚ) =
      PowerSeries.C (1 : ℚ) * ((1 + Polynomial.X : ℚ[X]) : PowerSeries ℚ) * fermatPS ℚ + ((-Polynomial.X : ℚ[X]) : PowerSeries ℚ) := by
    have h := fermatPS_func_eq ℚ; simp only [coe_add, coe_one, coe_X, coe_neg, map_one, one_mul]; linear_combination h
  have hE_ne : (1 + Polynomial.X : ℚ[X]) ≠ 0 := fun h => by have h0 := congrArg (fun S : ℚ[X] => S.coeff 0) h; simp at h0
  obtain ⟨q, p, hq_ne, hq_deg, hqf⟩ := mahler_additive_algebraic_imp_rational 2 le_rfl (1 + X) (-X) 1 (fermatPS ℚ) hE_ne one_ne_zero hfeq ⟨P, hP, hrel⟩
  have hE_deg : (1 + Polynomial.X : ℚ[X]).natDegree ≤ 1 := (natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le)
  have hq1 : q.natDegree ≤ 1 := by omega
  let k : ℕ := p.natDegree + 1
  have hrel1 := coeff_mul_fermat_deg1 q p hq1 hqf (2 ^ k) (by have := lt_pow_self_of_two_le le_rfl k; omega)
  have hrel2 := coeff_mul_fermat_deg1 q p hq1 hqf (2 ^ (k + 1)) (by have := lt_pow_self_of_two_le le_rfl (k + 1); omega)
  obtain ⟨m1, hm1⟩ := dvd_pow_self (2 : ℕ) (by omega : k ≠ 0); obtain ⟨m2, hm2⟩ := dvd_pow_self (2 : ℕ) (by omega : k + 1 ≠ 0)
  rw [show fermatCoeff (2 ^ k + 1) = 1 by rw [hm1]; exact fermatCoeff_two_mul_add_one m1, fermatCoeff_two_pow k] at hrel1
  rw [show fermatCoeff (2 ^ (k + 1) + 1) = 1 by rw [hm2]; exact fermatCoeff_two_mul_add_one m2, fermatCoeff_two_pow (k + 1)] at hrel2
  push_cast at hrel1 hrel2
  have hq_c1 : q.coeff 1 = 0 := by linarith
  have hq_c0 : q.coeff 0 = 0 := by rw [hq_c1] at hrel1; simpa using hrel1
  apply hq_ne; ext n; rw [coeff_zero]; rcases n with _ | _ | n <;> [exact hq_c0; exact hq_c1; exact coeff_eq_zero_of_natDegree_lt (by omega)]

private theorem abs_fermatCoeff_le (n : ℕ) : |fermatCoeff n| ≤ (1 : ℤ) * ((n + 1 : ℕ) : ℤ) ^ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [fermatCoeff]
  · have hle : n.factorization 2 ≤ n := (Nat.lt_pow_self (by decide : 1 < 2)).le.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.ordProj_dvd n 2))
    simp only [fermatCoeff, hn, ↓reduceIte, pow_one, one_mul]; rw [abs_le]; constructor <;> omega

/-- Transcendence of the Fermat series at every nonzero algebraic point in the open unit disk. -/
theorem transcendental_fermat_series :
    ∀ α : ℂ, IsAlgebraic ℚ α → 0 < ‖α‖ → ‖α‖ < 1 →
      Transcendental ℚ (∑' n : ℕ, ((fermatCoeff n : ℤ) : ℂ) * α ^ n) := by
  intro α hα h0 h1
  have key := mahler_order_one_poly_growth_transcendental 2 le_rfl (fermatPS ℤ) (1 + X) (1 + X) (-X) 1 1 ?_ ?_ ?_ α hα h0 h1 ?_
  · have hfun : (fun n : ℕ => (((fermatPS ℤ).coeff n : ℤ) : ℂ) * α ^ n) = fun n => ((fermatCoeff n : ℤ) : ℂ) * α ^ n :=
      funext fun n => by simp [fermatPS, coeff_mk]
    rw [hfun] at key; exact key
  · intro n; rw [fermatPS, coeff_mk]; exact abs_fermatCoeff_le n
  · have hfeq := fermatPS_func_eq ℤ; simp only [coe_add, coe_one, coe_X, coe_neg]; linear_combination hfeq
  · intro P hP
    have hmap : PowerSeries.map (Int.castRingHom ℚ) (fermatPS ℤ) = fermatPS ℚ := by ext n; simp [fermatPS, PowerSeries.coeff_map, coeff_mk]
    rw [hmap]; exact fermatPS_transcendental_over_poly P hP
  · intro k hk; simp only [map_add, map_one, aeval_X] at hk
    have hneg : α ^ 2 ^ k = -1 := by linear_combination hk
    have hnorm1 : ‖α ^ 2 ^ k‖ = 1 := by rw [hneg, norm_neg, norm_one]
    have hlt1 : ‖α ^ 2 ^ k‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg α) h1 (pow_ne_zero k (by decide))
    linarith

private theorem summable_fermat_real {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable (fun n : ℕ => |(fermatCoeff n : ℝ)| * x ^ n) := by
  let ρ : ℝ := (x + 1) / 2; have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
  have hρ_lt1 : ‖ρ‖ < 1 := by rw [Real.norm_of_nonneg hρ_pos.le]; dsimp [ρ]; linarith
  have h1 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 1 * ρ ^ (n + 1)) :=
    (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ 1 * ρ ^ n) 1).2 (summable_pow_mul_geometric_of_norm_lt_one 1 hρ_lt1)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (h1.mul_left (1 / ρ))
  have hfc : |(fermatCoeff n : ℝ)| ≤ (n + 1 : ℝ) := by have := abs_fermatCoeff_le n; simp only [pow_one, one_mul] at this; exact_mod_cast this
  have hpow : x ^ n ≤ ρ ^ n := pow_le_pow_left₀ hx0 (by dsimp [ρ]; linarith) n
  calc |(fermatCoeff n : ℝ)| * x ^ n ≤ (n + 1 : ℝ) * ρ ^ n := mul_le_mul hfc hpow (by positivity) (by positivity)
    _ = (1 / ρ) * (((n + 1 : ℕ) : ℝ) ^ 1 * ρ ^ (n + 1)) := by push_cast; rw [pow_one, pow_succ, one_div_mul_eq_div, ← mul_assoc, mul_div_cancel_right₀ _ hρ_pos.ne']

private noncomputable def fermatReal (x : ℝ) : ℝ := ∑' n : ℕ, ((fermatCoeff n : ℤ) : ℝ) * x ^ n

private theorem fermatReal_func_eq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) : fermatReal x - fermatReal (x ^ 2) = x / (1 + x) := by
  have hz : ‖(x : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg hx0]; exact hx1
  have hfeq : ((1 + Polynomial.X : ℤ[X]) : PowerSeries ℤ) * (fermatPS ℤ).expand 2 (by decide) =
      ((1 + Polynomial.X : ℤ[X]) : PowerSeries ℤ) * fermatPS ℤ + ((-Polynomial.X : ℤ[X]) : PowerSeries ℤ) := by
    have h := fermatPS_func_eq ℤ; simp only [coe_add, coe_one, coe_X, coe_neg]; linear_combination h
  have hev := evalF_func_eq (d := 2) le_rfl (fun n => by rw [fermatPS, coeff_mk]; exact abs_fermatCoeff_le n) hfeq hz
  simp only [map_add, map_one, map_neg, aeval_X] at hev
  rw [show evalF (fermatPS ℤ) (x : ℂ) = (fermatReal x : ℂ) by rw [evalF, fermatReal, ofReal_tsum]; exact tsum_congr fun n => by simp [fermatPS, coeff_mk],
    show evalF (fermatPS ℤ) ((x : ℂ) ^ 2) = (fermatReal (x ^ 2) : ℂ) by rw [evalF, fermatReal, ofReal_tsum]; exact tsum_congr fun n => by simp [fermatPS, coeff_mk]] at hev
  have hreal : (1 + x) * fermatReal (x ^ 2) = (1 + x) * fermatReal x + -x := by apply ofReal_injective; simpa using hev
  have h1x : 1 + x ≠ 0 := by linarith
  field_simp [h1x]; linarith

private theorem fermatReal_abs_le {x : ℝ} (hx0 : 0 ≤ x) (hx_half : x ≤ 1 / 2) :
    |fermatReal x| ≤ (2 * x) * (∑' n : ℕ, |(fermatCoeff n : ℝ)| * ((1 : ℝ) / 2) ^ n) := by
  have hs_half := summable_fermat_real (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hs_x : Summable (fun n : ℕ => ((fermatCoeff n : ℤ) : ℝ) * x ^ n) :=
    (summable_fermat_real hx0 (by linarith)).of_norm_bounded fun n => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx0 n)]
  have hle : ∀ n : ℕ, ‖((fermatCoeff n : ℤ) : ℝ) * x ^ n‖ ≤ (2 * x) * (|(fermatCoeff n : ℝ)| * ((1 : ℝ) / 2) ^ n) := fun n => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx0 n)]
    rcases n with _ | m
    · simp [fermatCoeff]
    · have hpow : x ^ m ≤ ((1 : ℝ) / 2) ^ m := pow_le_pow_left₀ hx0 hx_half m
      have hmul : x ^ (m + 1) ≤ (2 * x) * ((1 : ℝ) / 2) ^ (m + 1) := by rw [pow_succ', pow_succ']; nlinarith [pow_nonneg hx0 m]
      exact (mul_le_mul_of_nonneg_left hmul (abs_nonneg _)).trans_eq (by ring)
  calc |fermatReal x| = ‖∑' n : ℕ, ((fermatCoeff n : ℤ) : ℝ) * x ^ n‖ := by rw [Real.norm_eq_abs, fermatReal]
    _ ≤ ∑' n : ℕ, ‖((fermatCoeff n : ℤ) : ℝ) * x ^ n‖ := norm_tsum_le_tsum_norm hs_x.norm
    _ ≤ ∑' n : ℕ, (2 * x) * (|(fermatCoeff n : ℝ)| * ((1 : ℝ) / 2) ^ n) := hs_x.norm.tsum_le_tsum hle (hs_half.mul_left _)
    _ = (2 * x) * (∑' n : ℕ, |(fermatCoeff n : ℝ)| * ((1 : ℝ) / 2) ^ n) := tsum_mul_left

private theorem summable_inv_fermat : Summable (fun k : ℕ => (1 : ℝ) / (2 ^ 2 ^ k + 1)) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  have hk : k ≤ 2 ^ k := (lt_pow_self_of_two_le le_rfl k).le
  have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ 2 ^ k + 1 := (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk).trans (by linarith)
  rw [one_div_pow]; exact one_div_le_one_div_of_le (by positivity) hpow

/-- Evaluation of the Fermat generating series at `1 / 2` as the sum of reciprocals of Fermat numbers. -/
theorem tsum_fermatCoeff_half_eq :
    (∑' n : ℕ, ((fermatCoeff n : ℤ) : ℝ) * ((1 : ℝ) / 2) ^ n) = ∑' k : ℕ, (1 : ℝ) / (2 ^ 2 ^ k + 1) := by
  have htel : ∀ K : ℕ, ∑ k ∈ range K, (1 : ℝ) / (2 ^ 2 ^ k + 1) = fermatReal (1 / 2) - fermatReal (((1 : ℝ) / 2) ^ (2 ^ K)) := by
    intro K; induction K with
    | zero => simp
    | succ K ih =>
      rw [sum_range_succ, ih]
      have hstep := fermatReal_func_eq (by positivity : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ (2 ^ K))
        (pow_lt_one₀ (by norm_num) (by norm_num) (pow_ne_zero K (by decide)))
      have hpow_sq : (((1 : ℝ) / 2) ^ (2 ^ K)) ^ 2 = ((1 : ℝ) / 2) ^ (2 ^ (K + 1)) := by rw [← pow_mul, pow_succ]
      have hfrac : (((1 : ℝ) / 2) ^ (2 ^ K)) / (1 + ((1 : ℝ) / 2) ^ (2 ^ K)) = (1 : ℝ) / (2 ^ 2 ^ K + 1) := by
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ K) := by positivity
        rw [one_div, inv_pow, ← one_div]; field_simp [hpos.ne']
      rw [hpow_sq, hfrac] at hstep; linarith
  let S : ℝ := ∑' n : ℕ, |(fermatCoeff n : ℝ)| * ((1 : ℝ) / 2) ^ n
  have htend_pow : Tendsto (fun K : ℕ => ((1 : ℝ) / 2) ^ (2 ^ K)) atTop (nhds 0) :=
    squeeze_zero (fun _ => by positivity) (fun K => pow_le_pow_of_le_one (by norm_num) (by norm_num) (lt_pow_self_of_two_le le_rfl K).le)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have htend_f : Tendsto (fun K : ℕ => fermatReal (((1 : ℝ) / 2) ^ (2 ^ K))) atTop (nhds 0) := by
    refine squeeze_zero_norm (fun K => ?_) (by simpa using htend_pow.const_mul (2 * S))
    have hx_le : ((1 : ℝ) / 2) ^ (2 ^ K) ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num) (pow_ne_zero K (by decide))
    rw [Real.norm_eq_abs, one_div]
    calc |fermatReal ((2 : ℝ)⁻¹ ^ (2 ^ K))|
        ≤ (2 * (2 : ℝ)⁻¹ ^ (2 ^ K)) * S := fermatReal_abs_le (by positivity) (by simpa [one_div] using hx_le)
      _ = 2 * S * (2 ^ 2 ^ K)⁻¹ := by rw [inv_pow]; ring
  have htend_sum : Tendsto (fun K : ℕ => ∑ k ∈ range K, (1 : ℝ) / (2 ^ 2 ^ k + 1)) atTop (nhds (fermatReal (1 / 2))) := by
    rw [show (fun K : ℕ => ∑ k ∈ range K, (1 : ℝ) / (2 ^ 2 ^ k + 1)) = fun K => fermatReal (1 / 2) - fermatReal (((1 : ℝ) / 2) ^ (2 ^ K)) from funext htel]
    simpa using tendsto_const_nhds.sub htend_f
  exact (tendsto_nhds_unique summable_inv_fermat.hasSum.tendsto_sum_nat htend_sum).symm

/-- Transcendence of the sum of the reciprocals of the Fermat numbers. -/
theorem transcendental_sum_inv_fermat :
    Transcendental ℚ (∑' k : ℕ, (1 : ℝ) / (2 ^ 2 ^ k + 1)) := by
  rw [← tsum_fermatCoeff_half_eq, ← transcendental_algebraMap_iff ofReal_injective]
  have hcast : ((∑' n : ℕ, ((fermatCoeff n : ℤ) : ℝ) * ((1 : ℝ) / 2) ^ n : ℝ) : ℂ) =
      ∑' n : ℕ, ((fermatCoeff n : ℤ) : ℂ) * ((1 / 2 : ℝ) : ℂ) ^ n := by rw [ofReal_tsum]; exact tsum_congr fun n => by simp
  change Transcendental ℚ ((∑' n : ℕ, ((fermatCoeff n : ℤ) : ℝ) * ((1 : ℝ) / 2) ^ n : ℝ) : ℂ); rw [hcast]
  have hhalf_alg : IsAlgebraic ℚ ((1 / 2 : ℝ) : ℂ) := by rw [show ((1 / 2 : ℝ) : ℂ) = algebraMap ℚ ℂ (1 / 2) by norm_num]; exact isAlgebraic_algebraMap _
  exact transcendental_fermat_series _ hhalf_alg (by norm_num) (by norm_num)

/- Section 6: O3 Specification-Integrity Controls -/

/-- O3 control: the additive Mahler equation can possess a rational solution when `E` has positive degree. -/
theorem o3_additive_mahler_has_rational_solution :
    ((1 - Polynomial.X ^ 2 : Polynomial ℚ) : PowerSeries ℚ) * PowerSeries.expand 2 (by decide) (PowerSeries.mk fun _ : ℕ => (1 : ℚ)) =
      PowerSeries.C (1 : ℚ) * ((1 - Polynomial.X ^ 2 : Polynomial ℚ) : PowerSeries ℚ) * (PowerSeries.mk fun _ : ℕ => (1 : ℚ)) + ((-Polynomial.X : Polynomial ℚ) : PowerSeries ℚ) := by
  let G : PowerSeries ℚ := PowerSeries.mk fun _ : ℕ => (1 : ℚ)
  have hG1 : (1 - PowerSeries.X : PowerSeries ℚ) * G = 1 := by
    ext n; rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one]; rcases n with _ | n <;> [simp [G]; (rw [coeff_succ_X_mul]; simp [G])]
  have hG2 : (1 - PowerSeries.X ^ 2 : PowerSeries ℚ) * G.expand 2 (by decide) = 1 := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) hG1
    have hpow : (PowerSeries.X : PowerSeries ℚ).expand 2 (by decide) = PowerSeries.X ^ 2 := by
      ext n; by_cases hn2 : n = 2
      · simp [hn2]
      · rw [PowerSeries.coeff_expand, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]; split_ifs with hd h1 <;> first | exact absurd (show n = 2 by omega) hn2 | rfl
    rw [map_mul, map_sub, map_one, hpow] at h; exact h
  simp only [coe_sub, coe_one, coe_pow, coe_X, coe_neg, map_one, one_mul]
  calc (1 - PowerSeries.X ^ 2) * G.expand 2 (by decide) = 1 := hG2
    _ = (1 + PowerSeries.X) * ((1 - PowerSeries.X) * G) + (-PowerSeries.X) := by rw [hG1]; ring
    _ = (1 - PowerSeries.X ^ 2) * G + (-PowerSeries.X) := by ring

private theorem add_32_le_two_pow_add_5 (m : ℕ) : 32 + m ≤ 2 ^ (m + 5) := by
  induction m with | zero => decide | succ m ih => rw [Nat.succ_add, pow_succ']; omega

/-- O3 control: numerical bracket confirming the Fermat reciprocal sum satisfies `0.59606 < ∑ 1 / (2 ^ 2 ^ k + 1) < 0.59607`. -/
theorem o3_sum_inv_fermat_bracket :
    (59606 : ℝ) / 100000 < ∑' k : ℕ, (1 : ℝ) / (2 ^ 2 ^ k + 1) ∧ ∑' k : ℕ, (1 : ℝ) / (2 ^ 2 ^ k + 1) < (59607 : ℝ) / 100000 := by
  have hsplit := summable_inv_fermat.sum_add_tsum_nat_add 5
  have htail_sum := (summable_nat_add_iff 5).2 summable_inv_fermat
  have h5 : ∑ k ∈ range 5, (1 : ℝ) / (2 ^ 2 ^ k + 1) = 1 / 3 + 1 / 5 + 1 / 17 + 1 / 257 + 1 / 65537 := by simp [sum_range_succ]; norm_num
  constructor
  · have hnn : 0 ≤ ∑' m : ℕ, (1 : ℝ) / (2 ^ 2 ^ (m + 5) + 1) := tsum_nonneg fun _ => by positivity
    rw [← hsplit, h5]; linarith [show (59606 : ℝ) / 100000 < 1 / 3 + 1 / 5 + 1 / 17 + 1 / 257 + 1 / 65537 by norm_num]
  · have hgeom : Summable (fun m : ℕ => ((1 : ℝ) / 2 ^ 32) * ((1 : ℝ) / 2) ^ m) := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hle : ∀ m : ℕ, (1 : ℝ) / (2 ^ 2 ^ (m + 5) + 1) ≤ ((1 : ℝ) / 2 ^ 32) * ((1 : ℝ) / 2) ^ m := fun m => by
      have hpow : (2 : ℝ) ^ (32 + m) ≤ (2 : ℝ) ^ 2 ^ (m + 5) + 1 := (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (add_32_le_two_pow_add_5 m)).trans (by linarith)
      calc (1 : ℝ) / (2 ^ 2 ^ (m + 5) + 1) ≤ (1 : ℝ) / (2 : ℝ) ^ (32 + m) := one_div_le_one_div_of_le (by positivity) hpow
        _ = ((1 : ℝ) / 2 ^ 32) * ((1 : ℝ) / 2) ^ m := by rw [pow_add, one_div_mul_eq_div, one_div_pow, div_div, mul_comm ((2 : ℝ) ^ 32) ((2 : ℝ) ^ m)]
    have htsum_le := htail_sum.tsum_le_tsum hle hgeom
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at htsum_le
    rw [← hsplit, h5]; linarith [show (1 : ℝ) / 3 + 1 / 5 + 1 / 17 + 1 / 257 + 1 / 65537 + (1 / 2 ^ 32) * (1 - 1 / 2)⁻¹ < 59607 / 100000 by norm_num]

private theorem mul_poly_transcendental_over_poly {E : ℚ[X]} (hE : E ≠ 0) {f : PowerSeries ℚ}
    (hf : ∀ P : (ℚ[X])[X], P ≠ 0 → P.eval₂ coeToPowerSeries.ringHom f ≠ 0) :
    ∀ P : (ℚ[X])[X], P ≠ 0 → P.eval₂ coeToPowerSeries.ringHom ((E : PowerSeries ℚ) * f) ≠ 0 := by
  intro P hP h0
  let φ : ℚ[X] →+* PowerSeries ℚ := coeToPowerSeries.ringHom; let m := P.natDegree
  let Q : (ℚ[X])[X] := ∑ j ∈ range (m + 1), C (P.coeff j * E ^ j) * X ^ j
  have hQ_ne : Q ≠ 0 := by
    intro hQ0; have hm : Q.coeff m = P.coeff m * E ^ m := by
      dsimp [Q]; rw [finsetSum_coeff, sum_eq_single m]
      · rw [coeff_C_mul_X_pow]; simp
      · intro j _ hjm; rw [coeff_C_mul_X_pow]; split_ifs with h <;> [exact absurd h.symm hjm; rfl]
      · exact fun h => False.elim (h (mem_range.mpr (Nat.lt_succ_self m)))
    rw [hQ0, coeff_zero] at hm; exact mul_ne_zero (leadingCoeff_ne_zero.mpr hP) (pow_ne_zero m hE) hm.symm
  apply hf Q hQ_ne
  let ev := eval₂RingHom φ f; change ev Q = 0; dsimp [Q]; rw [map_sum]
  have heq : ∑ j ∈ range (m + 1), ev (C (P.coeff j * E ^ j) * X ^ j) = P.eval₂ φ ((E : PowerSeries ℚ) * f) := by
    rw [eval₂_eq_sum_range]; refine sum_congr rfl fun j _ => ?_
    simp only [ev, coe_eval₂RingHom, eval₂_C, eval₂_X, map_mul, map_pow]
    change (φ (P.coeff j) * (E : PowerSeries ℚ) ^ j) * f ^ j = φ (P.coeff j) * ((E : PowerSeries ℚ) * f) ^ j; rw [mul_pow, mul_assoc]
  rw [heq, h0]

/-- O3 control: the orbit non-vanishing hypothesis `Polynomial.aeval (α ^ d ^ k) A ≠ 0` is necessary for the order-one Mahler transcendence theorem. -/
theorem o3_order_one_mahler_needs_orbit_condition :
    ¬ ∀ (d : ℕ) (hd : 2 ≤ d) (F : PowerSeries ℤ) (A B C : Polynomial ℤ) (M : ℕ),
      (∀ n : ℕ, |PowerSeries.coeff n F| ≤ (M : ℤ)) →
      (A : PowerSeries ℤ) * PowerSeries.expand d (by omega) F = (B : PowerSeries ℤ) * F + (C : PowerSeries ℤ) →
      (∀ P : Polynomial (Polynomial ℚ), P ≠ 0 →
        P.eval₂ Polynomial.coeToPowerSeries.ringHom (PowerSeries.map (Int.castRingHom ℚ) F) ≠ 0) →
      ∀ α : ℂ, IsAlgebraic ℚ α → 0 < ‖α‖ → ‖α‖ < 1 →
        Transcendental ℚ (∑' n : ℕ, ((PowerSeries.coeff n F : ℤ) : ℂ) * α ^ n) := by
  intro h
  let E : ℤ[X] := 1 - Polynomial.C 2 * X; let F : PowerSeries ℤ := (E : PowerSeries ℤ) * thueMorseSignPS ℤ
  let A : ℤ[X] := (1 - X) * (1 - Polynomial.C 2 * X); let B : ℤ[X] := 1 - Polynomial.C 2 * X ^ 2
  have hT_bd : ∀ n : ℕ, |thueMorseSign n| ≤ 1 := fun n => by simp only [thueMorseSign]; split_ifs <;> norm_num
  have hM : ∀ n : ℕ, |PowerSeries.coeff n F| ≤ (3 : ℤ) := by
    intro n
    have hF_eq : F = thueMorseSignPS ℤ - PowerSeries.C (2 : ℤ) * (PowerSeries.X * thueMorseSignPS ℤ) := by
      dsimp only [F, E]; simp only [coe_sub, coe_one, coe_mul, coe_C, coe_X]; ring
    rw [hF_eq, map_sub, PowerSeries.coeff_C_mul]
    rcases n with _ | m
    · rw [coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul, mul_zero, sub_zero]
      simpa [thueMorseSignPS, coeff_mk] using (hT_bd 0).trans (by norm_num)
    · rw [coeff_succ_X_mul]; simp only [thueMorseSignPS, coeff_mk, Int.cast_id]
      have h1 := hT_bd (m + 1); have h2 := hT_bd m; rw [abs_le] at h1 h2 ⊢; constructor <;> omega
  have hfeq : (A : PowerSeries ℤ) * PowerSeries.expand 2 (by decide) F = (B : PowerSeries ℤ) * F + ((0 : ℤ[X]) : PowerSeries ℤ) := by
    have hT := thueMorseSignPS_eq_one_sub_X_mul_expand ℤ
    have hexp_E : (E : PowerSeries ℤ).expand 2 (by decide) = (B : PowerSeries ℤ) := by
      have hp := coe_poly_expand 2 le_rfl E
      have hE2 : expand ℤ 2 E = B := by dsimp only [E, B]; simp only [map_sub, map_one, map_mul, expand_C, expand_X]
      rw [← hp, hE2]
    have hexp_F : PowerSeries.expand 2 (by decide) F = (B : PowerSeries ℤ) * (thueMorseSignPS ℤ).expand 2 (by decide) := by
      dsimp only [F]; rw [map_mul, hexp_E]
    rw [hexp_F]; dsimp only [A, F, E]; simp only [coe_zero, add_zero, coe_mul, coe_sub, coe_one, coe_C, coe_X]
    calc (1 - PowerSeries.X) * (1 - PowerSeries.C 2 * PowerSeries.X) * ((B : PowerSeries ℤ) * (thueMorseSignPS ℤ).expand 2 (by decide))
        = (B : PowerSeries ℤ) * (1 - PowerSeries.C 2 * PowerSeries.X) * ((1 - PowerSeries.X) * (thueMorseSignPS ℤ).expand 2 (by decide)) := by ring
      _ = (B : PowerSeries ℤ) * ((1 - PowerSeries.C 2 * PowerSeries.X) * thueMorseSignPS ℤ) := by rw [← hT, mul_assoc]
  have htr : ∀ P : (ℚ[X])[X], P ≠ 0 → P.eval₂ coeToPowerSeries.ringHom (PowerSeries.map (Int.castRingHom ℚ) F) ≠ 0 := by
    have hmapF : PowerSeries.map (Int.castRingHom ℚ) F = ((1 - Polynomial.C 2 * X : ℚ[X]) : PowerSeries ℚ) * thueMorseSignPS ℚ := by
      have hmapT : PowerSeries.map (Int.castRingHom ℚ) (thueMorseSignPS ℤ) = thueMorseSignPS ℚ := by ext n; simp [thueMorseSignPS, PowerSeries.coeff_map, coeff_mk]
      have hmapE : PowerSeries.map (Int.castRingHom ℚ) (E : ℤ[X]) = ((1 - Polynomial.C 2 * X : ℚ[X]) : PowerSeries ℚ) := by
        dsimp only [E]; simp only [coe_sub, coe_one, coe_mul, coe_C, coe_X, map_sub, map_one, map_mul, PowerSeries.map_C, PowerSeries.map_X, Int.coe_castRingHom, Int.cast_ofNat]
      dsimp only [F]; rw [map_mul, hmapE, hmapT]
    rw [hmapF]
    have hEQ_ne : (1 - Polynomial.C 2 * X : ℚ[X]) ≠ 0 := fun h0 => by have hc0 := congrArg (fun S : ℚ[X] => S.coeff 0) h0; simp at hc0
    exact mul_poly_transcendental_over_poly hEQ_ne thueMorseSignPS_transcendental_over_poly
  have halg : IsAlgebraic ℚ ((1 : ℂ) / 2) := by rw [show ((1 : ℂ) / 2) = algebraMap ℚ ℂ (1 / 2) by norm_num]; exact isAlgebraic_algebraMap _
  have key := h 2 le_rfl F A B 0 3 hM hfeq htr ((1 : ℂ) / 2) halg (by norm_num) (by norm_num)
  apply key
  have hz_lt : ‖(1 : ℂ) / 2‖ < 1 := by norm_num
  have hM' : ∀ n : ℕ, |F.coeff n| ≤ (3 : ℤ) * ((n + 1 : ℕ) : ℤ) ^ 0 := fun n => by rw [pow_zero, mul_one]; exact hM n
  have hT_bd' : ∀ n : ℕ, |(thueMorseSignPS ℤ).coeff n| ≤ (1 : ℤ) * ((n + 1 : ℕ) : ℤ) ^ 0 := fun n => by
    rw [pow_zero, mul_one, thueMorseSignPS, coeff_mk]; exact hT_bd n
  have hevF := evalPS_map_F hM' hz_lt
  have hevT := evalPS_map_F hT_bd' hz_lt
  have hevProd := evalPS_mul (evalPS_map_coe_poly E ((1 : ℂ) / 2)) hevT
  have hval0 : evalF F ((1 : ℂ) / 2) = 0 := by
    have h1 := hevF.2
    have hsum_eq : (∑' n : ℕ, (PowerSeries.map (Int.castRingHom ℂ) F).coeff n * ((1 : ℂ) / 2) ^ n) =
        ∑' n : ℕ, (PowerSeries.map (Int.castRingHom ℂ) (E : PowerSeries ℤ) * PowerSeries.map (Int.castRingHom ℂ) (thueMorseSignPS ℤ)).coeff n * ((1 : ℂ) / 2) ^ n := by
      dsimp only [F]; rw [map_mul]
    rw [← h1, hsum_eq, hevProd.2, show aeval ((1 : ℂ) / 2) E = 0 by simp [E, map_ofNat], zero_mul]
  change IsAlgebraic ℚ (evalF F ((1 : ℂ) / 2)); rw [hval0]; exact isAlgebraic_zero

end PiTower.Staging.W23B2MahlerPolyGrowthAndFermat
