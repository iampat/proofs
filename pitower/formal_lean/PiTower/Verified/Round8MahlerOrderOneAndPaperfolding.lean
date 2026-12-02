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
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.NumberTheory.NumberField.House
import PiTower.Verified.SchneiderEngine
import PiTower.Verified.Round8ThueMorseMahler

/-
# Order-One Inhomogeneous Mahler Transcendence Theorem and Regular Paperfolding

This module proves the general order-one inhomogeneous Mahler transcendence theorem
(`mahler_order_one_inhomogeneous_transcendental`) and the transcendence of the regular
paperfolding series and constant.
-/

namespace PiTower.Round8MahlerOrderOneAndPaperfolding

open scoped Polynomial NumberField
open Polynomial Complex Filter
open Finset hiding coe_add coe_mul coe_sub coe_pow coe_one coe_zero coe_neg
open NumberField (house house_mul_le house_add_le house_pow house_intCast house_sum_le_sum_house house_nonneg
  norm_embedding_le_house norm_norm_le_norm_mul_house_pow)
open PiTower.Round8ThueMorseMahler (thueMorseSign thueMorseSignPS thueMorseSignSeries
  thueMorseSignPS_eq_one_sub_X_mul_expand thueMorseSignPS_transcendental_over_poly)

/-- Fuel-bounded recursion for the regular paperfolding bit: an even index passes to its half,
an odd index `n` gives `1` exactly when `n % 4 = 1`. -/
def paperfoldAux : ℕ → ℕ → ℕ | 0, _ => 0 | _ + 1, 0 => 0 | k + 1, n + 1 => if (n + 1) % 2 = 0 then paperfoldAux k ((n + 1) / 2) else if (n + 1) % 4 = 1 then 1 else 0

/-- Regular paperfolding bit: write `n = 2 ^ k * m` with `m` odd; the bit is `1` exactly when `m % 4 = 1`
(and `paperfoldBit 0 = 0`). -/
def paperfoldBit (n : ℕ) : ℕ := paperfoldAux n n

/-- Generating power series of the regular paperfolding bits over a commutative ring. -/
noncomputable def paperfoldPS (R : Type*) [CommRing R] : PowerSeries R := PowerSeries.mk fun n => (paperfoldBit n : R)

/- Section 1: Auxiliary Bivariate Power Series and Vanishing Order -/

/-- Bivariate polynomial of bidegree at most (L, L) evaluated at (X, F(X)). -/
noncomputable def genAuxPS {R : Type*} [CommRing R] (F : PowerSeries ℤ) (L : ℕ)
    (c : Fin (L + 1) × Fin (L + 1) → R) : PowerSeries R :=
  ∑ i : Fin (L + 1), ∑ j : Fin (L + 1),
    PowerSeries.C (c (i, j)) * PowerSeries.X ^ i.1 * (PowerSeries.map (Int.castRingHom R) F) ^ j.1

private theorem map_intCast_ps {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (F : PowerSeries ℤ) :
    PowerSeries.map φ (PowerSeries.map (Int.castRingHom R) F) = PowerSeries.map (Int.castRingHom S) F := by
  ext n; simp [PowerSeries.coeff_map]

private theorem map_genAuxPS {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (F : PowerSeries ℤ) (L : ℕ) (c : Fin (L + 1) × Fin (L + 1) → R) :
    PowerSeries.map φ (genAuxPS F L c) = genAuxPS F L (fun p => φ (c p)) := by
  simp only [genAuxPS, map_sum, map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_X, map_intCast_ps]

private theorem biv_vanish (F : PowerSeries ℤ)
    (htr : ∀ P : Polynomial (Polynomial ℚ), P ≠ 0 →
      P.eval₂ coeToPowerSeries.ringHom (PowerSeries.map (Int.castRingHom ℚ) F) ≠ 0) (L : ℕ) :
    ∃ (c : Fin (L + 1) × Fin (L + 1) → ℤ) (V : ℕ), c ≠ 0 ∧ (L + 1) * (L + 1) - 1 ≤ V ∧
      (genAuxPS F L (fun p => (c p : ℂ))).coeff V ≠ 0 ∧
      ∀ n < V, (genAuxPS F L (fun p => (c p : ℂ))).coeff n = 0 := by
  classical
  let m : ℕ := (L + 1) * (L + 1) - 1
  let linMap : (Fin (L + 1) × Fin (L + 1) → ℚ) →ₗ[ℚ] (Fin m → ℚ) :=
    { toFun := fun c k => (genAuxPS F L c).coeff k.1
      map_add' := fun a b => by ext k; simp only [genAuxPS, Pi.add_apply, map_add, add_mul, sum_add_distrib]
      map_smul' := fun r a => by
        ext k; simp only [genAuxPS, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← mul_sum, PowerSeries.coeff_C_mul, RingHom.id_apply] }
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
    calc ((ratC p).num : ℚ) * ((denom : ℚ) / ((ratC p).den : ℚ))
        = (denom : ℚ) * (((ratC p).num : ℚ) / ((ratC p).den : ℚ)) := by ring
      _ = (denom : ℚ) * ratC p := by rw [Rat.num_div_den]
  have hint_ne : intC ≠ 0 := fun h0 => hratC_ne <| by
    ext p; have hp : ((intC p : ℤ) : ℚ) = 0 := by rw [h0]; simp
    rw [hint_eq p, mul_eq_zero] at hp; exact hp.resolve_left (Nat.cast_ne_zero.mpr hden_pos.ne')
  let psQ := genAuxPS F L (fun p => (intC p : ℚ))
  let psC := genAuxPS F L (fun p => (intC p : ℂ))
  have hmap : PowerSeries.map (Rat.castHom ℂ) psQ = psC := by dsimp only [psQ, psC]; rw [map_genAuxPS]; rfl
  have hpsQ_lt : ∀ n < m, psQ.coeff n = 0 := fun n hn => by
    have hq : (genAuxPS F L ratC).coeff n = 0 := by simpa [linMap] using congrFun hlin0 ⟨n, hn⟩
    have hmulQ : psQ = PowerSeries.C (denom : ℚ) * genAuxPS F L ratC := by simp only [psQ, genAuxPS, hint_eq, map_mul, mul_sum, mul_assoc]
    rw [hmulQ, PowerSeries.coeff_C_mul, hq, mul_zero]
  have hps_lt : ∀ n < m, psC.coeff n = 0 := fun n hn => by rw [← hmap, PowerSeries.coeff_map, hpsQ_lt n hn, map_zero]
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
    change ev bivP = psQ; dsimp only [bivP, psQ, genAuxPS]; rw [map_sum]; conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_; rw [map_mul, map_pow]
    simp only [ev, coe_eval₂RingHom, eval₂_C, eval₂_X, map_sum, sum_mul]
    exact sum_congr rfl fun i _ => by simp only [coeToPowerSeries.ringHom_apply, coe_mul, coe_C, coe_pow, coe_X]
  have hpsQ_ne : psQ ≠ 0 := hbiv_eval ▸ htr bivP hbiv_ne
  have hpsC_ne : psC ≠ 0 := fun h0 => hpsQ_ne <| by
    ext n; have hn : psC.coeff n = 0 := by rw [h0, map_zero]
    rw [← hmap, PowerSeries.coeff_map] at hn; exact Rat.cast_injective (hn.trans Rat.cast_zero.symm)
  have hex_v : ∃ n : ℕ, psC.coeff n ≠ 0 := by by_contra h; push Not at h; exact hpsC_ne (by ext n; exact h n)
  let V : ℕ := Nat.find hex_v
  refine ⟨intC, V, hint_ne, ?_, Nat.find_spec hex_v, fun n hn => by by_contra hne; exact Nat.find_min hex_v hn hne⟩
  by_contra hlt; push Not at hlt; exact Nat.find_spec hex_v (hps_lt V hlt)

/- Section 2: Analytic Functional Equation and Taylor Asymptotic -/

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

/-- Value at `z` of a power series with integer coefficients, as a `tsum` in `ℂ`. -/
noncomputable def evalF (F : PowerSeries ℤ) (z : ℂ) : ℂ := ∑' n : ℕ, ((F.coeff n : ℤ) : ℂ) * z ^ n

private theorem evalPS_map_F {F : PowerSeries ℤ} {M : ℕ} (hM : ∀ n : ℕ, |F.coeff n| ≤ (M : ℤ)) {z : ℂ} (hz : ‖z‖ < 1) :
    EvalPS (PowerSeries.map (Int.castRingHom ℂ) F) z (evalF F z) := by
  have hs : Summable (fun n : ℕ => ‖(PowerSeries.map (Int.castRingHom ℂ) F).coeff n * z ^ n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left (M : ℝ))
    rw [PowerSeries.coeff_map, Int.coe_castRingHom, norm_mul, norm_pow, norm_intCast]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hM n) (pow_nonneg (norm_nonneg z) n)
  exact ⟨hs, tsum_congr fun n => by rw [PowerSeries.coeff_map, Int.coe_castRingHom]⟩

private theorem evalPS_map_expand {d : ℕ} (hd : 2 ≤ d) {F : PowerSeries ℤ} {M : ℕ}
    (hM : ∀ n : ℕ, |F.coeff n| ≤ (M : ℤ)) {z : ℂ} (hz : ‖z‖ < 1) :
    EvalPS (PowerSeries.map (Int.castRingHom ℂ) (F.expand d (by omega))) z (evalF F (z ^ d)) := by
  have hd0 : d ≠ 0 := by omega
  let FE := PowerSeries.map (Int.castRingHom ℂ) (F.expand d (by omega))
  have hev := evalPS_map_F hM (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz hd0 : ‖z ^ d‖ < 1)
  let g : ℕ → ℂ := fun n => FE.coeff n * z ^ n
  have hinj : Function.Injective (fun k : ℕ => d * k) := fun a b h => mul_left_cancel₀ hd0 h
  have hcomp : (fun k : ℕ => g (d * k)) = fun k : ℕ => ((F.coeff k : ℤ) : ℂ) * (z ^ d) ^ k := by
    funext k; simp only [g, FE, PowerSeries.coeff_map, Int.coe_castRingHom, PowerSeries.coeff_expand]
    have hdvd : d ∣ d * k := ⟨k, rfl⟩; simp [hdvd, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd0), pow_mul]
  have hsupp : Function.support g ⊆ Set.range (fun k : ℕ => d * k) := fun n hn => by
    simp only [Function.mem_support, ne_eq, g, FE, PowerSeries.coeff_map, Int.coe_castRingHom, PowerSeries.coeff_expand] at hn
    by_cases hdvd : d ∣ n
    · obtain ⟨k, rfl⟩ := hdvd; exact ⟨k, rfl⟩
    · simp [hdvd] at hn
  have hnorm_supp : ∀ n ∉ Set.range (fun k : ℕ => d * k), ‖g n‖ = 0 := fun n hn => by
    have : g n = 0 := by by_contra hne; exact hn (hsupp (Function.mem_support.mpr hne))
    simp [this]
  have hcomp_norm : (fun k : ℕ => ‖g (d * k)‖) = fun k : ℕ => ‖(PowerSeries.map (Int.castRingHom ℂ) F).coeff k * (z ^ d) ^ k‖ := by
    funext k; rw [congrFun hcomp k, PowerSeries.coeff_map, Int.coe_castRingHom]
  exact ⟨(hinj.summable_iff hnorm_supp).mp (by rw [Function.comp_def, hcomp_norm]; exact hev.1), by rw [← hinj.tsum_eq hsupp, hcomp]; exact hev.2⟩

private theorem evalPS_map_coe_poly (P : Polynomial ℤ) (z : ℂ) :
    EvalPS (PowerSeries.map (Int.castRingHom ℂ) (P : PowerSeries ℤ)) z (aeval z P) := by
  have h0 : ∀ n ∉ range (P.natDegree + 1), (PowerSeries.map (Int.castRingHom ℂ) (P : PowerSeries ℤ)).coeff n * z ^ n = 0 := fun n hn => by
    rw [mem_range, not_lt] at hn; rw [PowerSeries.coeff_map, coeff_coe, coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul]
  refine ⟨summable_of_ne_finset_zero (s := range (P.natDegree + 1)) fun n hn => by rw [norm_eq_zero]; exact h0 n hn, ?_⟩
  rw [tsum_eq_sum h0, aeval_def, eval₂_eq_sum_range' (algebraMap ℤ ℂ) (Nat.lt_succ_self P.natDegree)]
  exact sum_congr rfl fun n _ => by rw [PowerSeries.coeff_map, coeff_coe, Int.coe_castRingHom, eq_intCast]

private theorem evalF_func_eq {d : ℕ} (hd : 2 ≤ d) {F : PowerSeries ℤ} {A B C : Polynomial ℤ} {M : ℕ}
    (hM : ∀ n : ℕ, |F.coeff n| ≤ (M : ℤ))
    (hfeq : (A : PowerSeries ℤ) * F.expand d (by omega) = (B : PowerSeries ℤ) * F + (C : PowerSeries ℤ))
    {z : ℂ} (hz : ‖z‖ < 1) : aeval z A * evalF F (z ^ d) = aeval z B * evalF F z + aeval z C := by
  have h1 : EvalPS (PowerSeries.map (Int.castRingHom ℂ) ((A : PowerSeries ℤ) * F.expand d (by omega)))
      z (aeval z A * evalF F (z ^ d)) := by rw [map_mul]; exact evalPS_mul (evalPS_map_coe_poly A z) (evalPS_map_expand hd hM hz)
  have h2 : EvalPS (PowerSeries.map (Int.castRingHom ℂ) ((B : PowerSeries ℤ) * F + (C : PowerSeries ℤ)))
      z (aeval z B * evalF F z + aeval z C) := by
    rw [map_add, map_mul]; exact evalPS_add (evalPS_mul (evalPS_map_coe_poly B z) (evalPS_map_F hM hz)) (evalPS_map_coe_poly C z)
  rw [← h1.2, congrArg (PowerSeries.map (Int.castRingHom ℂ)) hfeq, h2.2]

private theorem evalPS_genAuxPS {F : PowerSeries ℤ} {M : ℕ} (hM : ∀ n : ℕ, |F.coeff n| ≤ (M : ℤ))
    (L : ℕ) {z : ℂ} (hz : ‖z‖ < 1) (c : Fin (L + 1) × Fin (L + 1) → ℤ) :
    EvalPS (genAuxPS F L (fun p => (c p : ℂ))) z (∑ i : Fin (L + 1), ∑ j : Fin (L + 1), (c (i, j) : ℂ) * z ^ i.1 * (evalF F z) ^ j.1) := by
  dsimp only [genAuxPS]; refine evalPS_sum _ _ z _ fun _ _ => evalPS_sum _ _ z _ fun j _ => ?_
  simpa [Int.coe_castRingHom] using evalPS_mul (evalPS_mul (evalPS_C (c (_, j) : ℂ) z) (evalPS_pow (evalPS_X z) _)) (evalPS_pow (evalPS_map_F hM hz) j.1)

private theorem lt_pow_self_of_two_le {d : ℕ} (hd : 2 ≤ d) (k : ℕ) : k < d ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := Nat.one_le_pow k d (by omega)
    have h2 : 2 * d ^ k ≤ d ^ (k + 1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ hd
    omega

private theorem biv_asymptotic {d L V : ℕ} (hd : 2 ≤ d)
    {F : PowerSeries ℤ} {M : ℕ} (hM : ∀ n : ℕ, |F.coeff n| ≤ (M : ℤ)) (c : Fin (L + 1) × Fin (L + 1) → ℤ)
    (hV_ne : (genAuxPS F L (fun p => (c p : ℂ))).coeff V ≠ 0)
    (hV_zero : ∀ n < V, (genAuxPS F L (fun p => (c p : ℂ))).coeff n = 0)
    {α : ℂ} (hα_pos : 0 < ‖α‖) (hα_lt1 : ‖α‖ < 1) :
    let E_C := genAuxPS F L (fun p => (c p : ℂ)); let e_V := E_C.coeff V
    let evalE : ℂ → ℂ := fun z => ∑ i : Fin (L + 1), ∑ j : Fin (L + 1), (c (i, j) : ℂ) * z ^ i.1 * (evalF F z) ^ j.1
    ∀ᶠ k : ℕ in atTop, evalE (α ^ (d ^ k)) ≠ 0 ∧ ‖evalE (α ^ (d ^ k))‖ ≤ 2 * ‖e_V‖ * ‖α‖ ^ (V * d ^ k) := by
  intro E_C e_V evalE
  let r₀ : ℝ := (‖α‖ + 1) / 2
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; linarith
  have hr₀_lt1 : r₀ < 1 := by dsimp only [r₀]; linarith
  have hnorm_r₀ : ‖(r₀ : ℂ)‖ = r₀ := Complex.norm_of_nonneg hr₀_pos.le
  have hsum_r_raw := (evalPS_genAuxPS hM L (z := (r₀ : ℂ)) (by rw [hnorm_r₀]; exact hr₀_lt1) c).1
  have hsum_r : Summable (fun n : ℕ => ‖E_C.coeff n‖ * r₀ ^ n) := by convert hsum_r_raw using 1; funext n; rw [norm_mul, norm_pow, hnorm_r₀]
  let M_r : ℝ := ∑' n : ℕ, ‖E_C.coeff n‖ * r₀ ^ n
  have hcoeff_bd : ∀ n : ℕ, ‖E_C.coeff n‖ * r₀ ^ n ≤ M_r := fun n => hsum_r.le_tsum n (fun _ _ => by positivity)
  let C_tail : ℝ := 2 * M_r / r₀ ^ (V + 1)
  have htend_zk : Tendsto (fun k : ℕ => ‖α ^ (d ^ k)‖) atTop (nhds 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun k => by rw [norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg α) hα_lt1.le (lt_pow_self_of_two_le hd k).le)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg α) hα_lt1)
  have he_pos : 0 < ‖e_V‖ := norm_pos_iff.mpr hV_ne
  have htend_tail : Tendsto (fun k : ℕ => C_tail * ‖α ^ (d ^ k)‖) atTop (nhds 0) := by simpa using htend_zk.const_mul C_tail
  filter_upwards [htend_zk.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < r₀ / 2)),
    htend_tail.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ‖e_V‖ / 2))] with k hk_r₀ hk_tail
  set z : ℂ := α ^ (d ^ k)
  have hz_pos : 0 < ‖z‖ := by dsimp only [z]; rw [norm_pow]; exact pow_pos hα_pos _
  have hev_z := evalPS_genAuxPS hM L (by linarith : ‖z‖ < 1) c
  have hsplit := hev_z.1.of_norm.sum_add_tsum_nat_add (V + 1)
  have hfin_eq : ∑ n ∈ range (V + 1), E_C.coeff n * z ^ n = e_V * z ^ V := by
    rw [sum_range_succ, sum_eq_zero fun n hn => by rw [hV_zero n (mem_range.mp hn), zero_mul], zero_add]
  let tm : ℕ → ℂ := fun m => E_C.coeff (m + (V + 1)) * z ^ (m + (V + 1))
  let T : ℂ := ∑' m : ℕ, tm m
  have heval_eq : evalE z = e_V * z ^ V + T := by have hev_z' : (∑' n : ℕ, E_C.coeff n * z ^ n) = evalE z := hev_z.2; rw [← hev_z', ← hsplit, hfin_eq]
  have hsum_tail_norm : Summable (fun m : ℕ => ‖tm m‖) := (summable_nat_add_iff (V + 1)).2 hev_z.1
  have hgeom_half : Summable (fun m : ℕ => (M_r * (‖z‖ / r₀) ^ (V + 1)) * ((1 : ℝ) / 2) ^ m) := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hT_bd : ‖T‖ ≤ (‖e_V‖ / 2) * ‖z‖ ^ V := by
    have hM_r_nonneg : 0 ≤ M_r := tsum_nonneg fun _ => by positivity
    have hterm_le : ∀ m : ℕ, ‖tm m‖ ≤ (M_r * (‖z‖ / r₀) ^ (V + 1)) * ((1 : ℝ) / 2) ^ m := fun m => by
      have hdiv_le : ‖z‖ / r₀ ≤ 1 / 2 := by rw [div_le_iff₀ hr₀_pos]; linarith
      have hmul_div : ‖z‖ ^ (m + (V + 1)) = r₀ ^ (m + (V + 1)) * (‖z‖ / r₀) ^ (m + (V + 1)) := by rw [← mul_pow, mul_div_cancel₀ _ hr₀_pos.ne']
      calc ‖tm m‖ = (‖E_C.coeff (m + (V + 1))‖ * r₀ ^ (m + (V + 1))) * (‖z‖ / r₀) ^ (m + (V + 1)) := by dsimp only [tm]; rw [norm_mul, norm_pow, hmul_div, mul_assoc]
        _ ≤ M_r * (‖z‖ / r₀) ^ (m + (V + 1)) := mul_le_mul_of_nonneg_right (hcoeff_bd (m + (V + 1))) (by positivity)
        _ = (M_r * (‖z‖ / r₀) ^ (V + 1)) * (‖z‖ / r₀) ^ m := by rw [add_comm, pow_add]; ring
        _ ≤ (M_r * (‖z‖ / r₀) ^ (V + 1)) * ((1 : ℝ) / 2) ^ m := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdiv_le m) (by positivity)
    have htsum_geom : (∑' m : ℕ, (M_r * (‖z‖ / r₀) ^ (V + 1)) * ((1 : ℝ) / 2) ^ m) = C_tail * ‖z‖ * ‖z‖ ^ V := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; dsimp only [C_tail]; rw [div_pow, pow_succ, show (1 - (1 : ℝ) / 2)⁻¹ = 2 by norm_num]; ring
    exact ((norm_tsum_le_tsum_norm hsum_tail_norm).trans (hsum_tail_norm.tsum_le_tsum hterm_le hgeom_half)).trans_eq htsum_geom |>.trans
      (mul_le_mul_of_nonneg_right hk_tail.le (by positivity))
  have hlead_norm : ‖e_V * z ^ V‖ = ‖e_V‖ * ‖z‖ ^ V := by rw [norm_mul, norm_pow]
  have hsub_tri : ‖e_V * z ^ V‖ - ‖T‖ ≤ ‖evalE z‖ := by
    have h1 := norm_add_le (evalE z) (-T); have h2 : evalE z + -T = e_V * z ^ V := by rw [heval_eq]; ring
    rw [h2, norm_neg] at h1; linarith
  have heval_pos : 0 < ‖evalE z‖ := by have : 0 < (‖e_V‖ / 2) * ‖z‖ ^ V := mul_pos (by positivity) (pow_pos hz_pos V); linarith
  have hupper : ‖evalE z‖ ≤ 2 * ‖e_V‖ * ‖α‖ ^ (V * d ^ k) := by
    have hadd_tri : ‖evalE z‖ ≤ ‖e_V * z ^ V‖ + ‖T‖ := heval_eq ▸ norm_add_le _ _
    have hpow_z : ‖z‖ ^ V = ‖α‖ ^ (V * d ^ k) := by dsimp only [z]; rw [norm_pow, ← pow_mul, mul_comm (d ^ k) V]
    rw [hlead_norm] at hadd_tri; rw [← hpow_z]; linarith
  exact ⟨norm_pos_iff.mp heval_pos, hupper⟩

/- Section 3: Homogenized Forward Orbit and the Order-One Theorem -/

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
  intro lint; let jK := algebraMap (𝓞 K) K
  have hH_nn : 0 ≤ H := (Nat.cast_nonneg D).trans hDH
  change house (jK lint) ≤ _; dsimp only [lint]; rw [map_sum]
  refine (house_sum_le_sum_house _ _).trans ?_; rw [sum_mul]
  refine sum_le_sum fun i _ => ?_; rw [map_sum, sum_mul]
  refine (house_sum_le_sum_house _ _).trans (sum_le_sum fun j _ => ?_)
  let p1 := (D : 𝓞 K) ^ ((L - i.1) * e) * a ^ (i.1 * e)
  let p2 := v ^ j.1 * u ^ (L - j.1)
  have hb1 : house (jK p1) ≤ H ^ (L * e) := by
    simp only [p1, map_mul, map_pow, map_natCast]
    exact (house_npow_mul hDH haH).trans_eq (by rw [← pow_add, ← add_mul, Nat.sub_add_cancel (Nat.lt_succ_iff.mp i.2)])
  have hb2 : house (jK p2) ≤ H ^ (L * e) := by
    simp only [p2, map_mul, map_pow]; refine (house_mul_le _ _).trans ?_; rw [house_pow, house_pow]
    calc house (jK v) ^ j.1 * house (jK u) ^ (L - j.1)
        ≤ (H ^ e) ^ j.1 * (H ^ e) ^ (L - j.1) :=
          mul_le_mul (pow_le_pow_left₀ (house_nonneg _) hv _) (pow_le_pow_left₀ (house_nonneg _) hu _)
            (pow_nonneg (house_nonneg _) _) (pow_nonneg (pow_nonneg hH_nn _) _)
      _ = H ^ (L * e) := by rw [← pow_mul, ← pow_mul, ← pow_add, ← mul_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp j.2), mul_comm e L]
  have hcm : house (jK (c (i, j) : 𝓞 K)) = (|(c (i, j) : ℤ)| : ℝ) := by simp [map_intCast]
  rw [map_mul, map_mul]
  calc house (jK (c (i, j) : 𝓞 K) * jK p1 * jK p2)
      ≤ (house (jK (c (i, j) : 𝓞 K)) * house (jK p1)) * house (jK p2) :=
        (house_mul_le _ _).trans (mul_le_mul_of_nonneg_right (house_mul_le _ _) (house_nonneg _))
    _ ≤ ((|(c (i, j) : ℤ)| : ℝ) * H ^ (L * e)) * H ^ (L * e) := by
        rw [hcm]; exact mul_le_mul (mul_le_mul_of_nonneg_left hb1 (by positivity)) hb2 (house_nonneg _) (by positivity)
    _ = (|(c (i, j) : ℤ)| : ℝ) * (H ^ 2) ^ (L * e) := by rw [mul_assoc, ← pow_add, ← two_mul, pow_mul]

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
  let embO := embC.comp (algebraMap (𝓞 K) K)
  change embO (homPoly d dp D a₀ P r) = _; dsimp only [homPoly]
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
  have hH_nn : 0 ≤ H := (Nat.cast_nonneg D).trans hDH
  let jK := algebraMap (𝓞 K) K
  change house (jK (homPoly d dp D a₀ P r)) ≤ _; dsimp only [homPoly]; rw [map_sum]
  refine (house_sum_le_sum_house _ _).trans ?_
  calc ∑ m ∈ range (dp + 1), house (jK ((P.coeff m : 𝓞 K) * ((D : 𝓞 K) ^ ((dp - m) * d ^ r) * a₀ ^ (m * d ^ r))))
      ≤ ∑ m ∈ range (dp + 1), (|(P.coeff m : ℤ)| : ℝ) * H ^ (dp * d ^ r) := by
        refine sum_le_sum fun m hm => ?_
        have hm_le : m ≤ dp := Nat.lt_succ_iff.mp (mem_range.mp hm)
        rw [map_mul, map_intCast]; refine (house_mul_le _ _).trans ?_
        have hcm : house ((P.coeff m : ℤ) : K) = (|(P.coeff m : ℤ)| : ℝ) := by simp [house_intCast]
        have hbd : house (jK ((D : 𝓞 K) ^ ((dp - m) * d ^ r) * a₀ ^ (m * d ^ r))) ≤ H ^ (dp * d ^ r) := by
          simp only [map_mul, map_pow, map_natCast]; exact (house_npow_mul hDH haH).trans_eq (by rw [← pow_add, ← add_mul, Nat.sub_add_cancel hm_le])
        rw [hcm]; exact mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = (∑ m ∈ range (dp + 1), (|(P.coeff m : ℤ)| : ℝ)) * H ^ (dp * d ^ r) := by rw [← sum_mul]
    _ ≤ Mp * H ^ (dp * d ^ r) := mul_le_mul_of_nonneg_right hl1 (pow_nonneg hH_nn _)

/-- General order-one inhomogeneous Mahler transcendence theorem. -/
theorem mahler_order_one_inhomogeneous_transcendental
    (d : ℕ) (hd : 2 ≤ d) (F : PowerSeries ℤ) (A B C : Polynomial ℤ) (M : ℕ)
    (hM : ∀ n : ℕ, |PowerSeries.coeff n F| ≤ (M : ℤ))
    (hfeq : (A : PowerSeries ℤ) * PowerSeries.expand d (by omega) F = (B : PowerSeries ℤ) * F + (C : PowerSeries ℤ))
    (htr : ∀ P : Polynomial (Polynomial ℚ), P ≠ 0 →
      P.eval₂ Polynomial.coeToPowerSeries.ringHom (PowerSeries.map (Int.castRingHom ℚ) F) ≠ 0)
    (α : ℂ) (hα : IsAlgebraic ℚ α) (h0 : 0 < ‖α‖) (h1 : ‖α‖ < 1)
    (hA : ∀ k : ℕ, Polynomial.aeval (α ^ d ^ k) A ≠ 0) :
    Transcendental ℚ (∑' n : ℕ, ((PowerSeries.coeff n F : ℤ) : ℂ) * α ^ n) := by
  intro hβ
  let β := evalF F α; change IsAlgebraic ℚ β at hβ
  let K := IntermediateField.adjoin ℚ ({α, β} : Set ℂ)
  have hfin : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin fun x hx => by
    rcases hx with rfl | rfl <;> [exact hα.isIntegral; exact hβ.isIntegral]
  have : NumberField K := NumberField.mk
  let embC := K.val.toRingHom; let jK := algebraMap (𝓞 K) K
  let embO := embC.comp jK; let degK := Module.finrank ℚ K
  let αK : K := ⟨α, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let βK : K := ⟨β, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  obtain ⟨q_α, hqα, hα_int⟩ := PiTower.SchneiderEngine.exists_pos_nat_mul_isIntegral αK hα
  obtain ⟨q_β, hqβ, hβ_int⟩ := PiTower.SchneiderEngine.exists_pos_nat_mul_isIntegral βK hβ
  let D₀ := q_α * q_β
  have hD_pos : 1 ≤ D₀ := Nat.mul_pos hqα hqβ
  let a₀ : 𝓞 K := (q_β : 𝓞 K) * ⟨(q_α : K) * αK, hα_int⟩; let b₀ : 𝓞 K := (q_α : 𝓞 K) * ⟨(q_β : K) * βK, hβ_int⟩
  have haK : jK a₀ = (D₀ : K) * αK := by change ((q_β : 𝓞 K) : K) * ((q_α : K) * αK) = _; simp only [map_natCast, D₀, Nat.cast_mul]; ring
  have hbK : jK b₀ = (D₀ : K) * βK := by change ((q_α : 𝓞 K) : K) * ((q_β : K) * βK) = _; simp only [map_natCast, D₀, Nat.cast_mul]; ring
  have ha_emb : embC (jK a₀) = (D₀ : ℂ) * α := by have : embC αK = α := rfl; rw [haK, map_mul, map_natCast, this]
  have hb_emb : embC (jK b₀) = (D₀ : ℂ) * β := by have : embC βK = β := rfl; rw [hbK, map_mul, map_natCast, this]
  let hs := fun x : 𝓞 K => house (jK x)
  let H := max (D₀ : ℝ) (max (hs a₀) (max (hs b₀) 1))
  have hH1 : 1 ≤ H := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hDH : (D₀ : ℝ) ≤ H := le_max_left _ _
  have haH : hs a₀ ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have hbH : hs b₀ ≤ H := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  let dp := max A.natDegree (max B.natDegree C.natDegree)
  let l1 : ℤ[X] → ℝ := fun P => ∑ m ∈ range (dp + 1), (|(P.coeff m : ℤ)| : ℝ)
  let Mp := max 1 (max (l1 A) (max (l1 B) (l1 C)))
  have hM1 : 1 ≤ Mp := le_max_left _ _
  have hMA : l1 A ≤ Mp := (le_max_left _ _).trans (le_max_right _ _)
  have hMB : l1 B ≤ Mp := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hMC : l1 C ≤ Mp := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  let hp := homPoly d dp D₀ a₀
  let hpe := homPoly_eval embC d dp D₀ a₀ ha_emb
  let hph := homPoly_house (Mp := Mp) d dp D₀ a₀ hDH haH
  let U := orbitU d dp D₀ a₀ A; let Vs := orbitV d dp D₀ a₀ b₀ A B C
  let Sx : ℕ → ℕ := fun k => 1 + dp * ∑ r ∈ range k, d ^ r
  have hU_ne : ∀ k : ℕ, embO (U k) ≠ 0 := fun k => by
    induction k with
    | zero => change embC (jK (D₀ : 𝓞 K)) ≠ 0; simp only [map_natCast]; exact Nat.cast_ne_zero.mpr (by omega)
    | succ k ih =>
      change embO (U k * hp A k) ≠ 0; rw [map_mul]; change embO (U k) * embC (jK (hp A k)) ≠ 0
      rw [hpe A (le_max_left _ _) k]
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
      calc (embO (U k) * evalF F (α ^ d ^ k)) * (↑D₀ ^ (dp * d ^ k) * aeval (α ^ d ^ k) B) +
            embO (U k) * (↑D₀ ^ (dp * d ^ k) * aeval (α ^ d ^ k) C)
          = embO (U k) * ↑D₀ ^ (dp * d ^ k) * (aeval (α ^ d ^ k) B * evalF F (α ^ d ^ k) + aeval (α ^ d ^ k) C) := by ring
        _ = (embO (U k) * (↑D₀ ^ (dp * d ^ k) * aeval (α ^ d ^ k) A)) * evalF F ((α ^ d ^ k) ^ d) := by rw [← hfeq_z]; ring
  have hUV_house : ∀ k : ℕ, hs (U k) ≤ (2 * Mp) ^ k * H ^ (Sx k) ∧ hs (Vs k) ≤ (2 * Mp) ^ k * H ^ (Sx k) := fun k => by
    induction k with
    | zero =>
      have hU0 : hs (D₀ : 𝓞 K) ≤ H := by
        change house (jK (D₀ : 𝓞 K)) ≤ H; rw [map_natCast, show house (D₀ : K) = (D₀ : ℝ) from by simpa using house_intCast (K := K) (D₀ : ℤ)]; exact hDH
      simpa [U, orbitU, Vs, orbitV, Sx] using And.intro hU0 hbH
    | succ k ih =>
      have hS : Sx (k + 1) = Sx k + dp * d ^ k := by dsimp only [Sx]; rw [sum_range_succ]; ring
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
    have hHD : H ≤ H ^ (dp + 1) := by simpa using pow_le_pow_right₀ hH1 (Nat.le_add_left 1 dp)
    calc H = 1 * H := (one_mul H).symm
      _ ≤ (2 * Mp) * H ^ (dp + 1) := mul_le_mul (by linarith) hHD (by linarith) (by linarith)
  have hstep_bd : ∀ k : ℕ, (2 * Mp) ^ k * H ^ (Sx k) ≤ Hs ^ (d ^ k) := fun k => by
    have hk_le : k ≤ d ^ k := (lt_pow_self_of_two_le hd k).le
    have hS_le : Sx k ≤ (dp + 1) * d ^ k := by
      have hsum := sum_pow_add1_le hd k; have h1dk : 1 ≤ d ^ k := Nat.one_le_pow k d (by omega); dsimp only [Sx]; nlinarith
    calc (2 * Mp) ^ k * H ^ (Sx k) ≤ (2 * Mp) ^ (d ^ k) * H ^ ((dp + 1) * d ^ k) :=
          mul_le_mul (pow_le_pow_right₀ (by linarith) hk_le) (pow_le_pow_right₀ hH1 hS_le) (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
      _ = Hs ^ (d ^ k) := by dsimp only [Hs]; conv_rhs => rw [mul_pow, ← pow_mul]
  let H2 := Hs ^ 2; let C₁ := H2 * H2 ^ (degK - 1)
  have htendL : Tendsto (fun L : ℕ => C₁ * ‖α‖ ^ L) atTop (nhds 0) := by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg α) h1).const_mul C₁
  obtain ⟨L, hL1, hL_sm⟩ := ((eventually_ge_atTop 1).and (htendL.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).exists
  obtain ⟨c, V, -, hNV, hV_ne, hV_zero⟩ := biv_vanish F htr L
  let leadE := (genAuxPS F L (fun p => (c p : ℂ))).coeff V
  let evalFun : ℂ → ℂ := fun z => ∑ i : Fin (L + 1), ∑ j : Fin (L + 1), (c (i, j) : ℂ) * z ^ i.1 * (evalF F z) ^ j.1
  have hLLV : L * L ≤ V := by
    have hsq : L * L + 1 ≤ (L + 1) * (L + 1) := by nlinarith
    omega
  have hstep : C₁ ^ L * ‖α‖ ^ V ≤ 1 / 2 := calc
    C₁ ^ L * ‖α‖ ^ V ≤ C₁ ^ L * ‖α‖ ^ (L * L) := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg α) h1.le hLLV) (by positivity)
    _ = (C₁ * ‖α‖ ^ L) ^ L := by rw [pow_mul, ← mul_pow]
    _ ≤ ((1 : ℝ) / 2) ^ L := pow_le_pow_left₀ (by positivity) hL_sm.le L
    _ ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  let csum : ℝ := ∑ i : Fin (L + 1), ∑ j : Fin (L + 1), (|(c (i, j) : ℤ)| : ℝ)
  let Kc := 2 * ‖leadE‖ * csum ^ (degK - 1); have hKc_nn : 0 ≤ Kc := by positivity
  have htendK : Tendsto (fun k : ℕ => Kc * ((1 : ℝ) / 2) ^ k) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul Kc
  obtain ⟨k, _, ⟨heval_ne, heval_ub⟩, hk_small⟩ := ((eventually_ge_atTop 1).and
    ((biv_asymptotic hd hM c hV_ne hV_zero h0 h1).and (htendK.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))))).exists
  let lint : 𝓞 K := ∑ i : Fin (L + 1), ∑ j : Fin (L + 1), (c (i, j) : 𝓞 K) *
    ((D₀ : 𝓞 K) ^ ((L - i.1) * d ^ k) * a₀ ^ (i.1 * d ^ k)) * (Vs k ^ j.1 * U k ^ (L - j.1))
  have hιη : embO lint = (D₀ : ℂ) ^ (L * d ^ k) * (embO (U k)) ^ L * evalFun (α ^ (d ^ k)) := by
    dsimp only [lint, evalFun]; rw [map_sum, mul_sum]; refine sum_congr rfl fun i _ => ?_
    rw [map_sum, mul_sum]; refine sum_congr rfl fun j _ => ?_
    have hpart1 : embO ((D₀ : 𝓞 K) ^ ((L - i.1) * d ^ k) * a₀ ^ (i.1 * d ^ k)) = (D₀ : ℂ) ^ (L * d ^ k) * (α ^ (d ^ k)) ^ i.1 := by
      change embC (jK _) = _; simp only [map_mul, map_pow, map_natCast, haK]
      rw [show embC αK = α from rfl, mul_pow, ← mul_assoc, ← pow_add, ← add_mul, Nat.sub_add_cancel (Nat.lt_succ_iff.mp i.2), ← pow_mul, mul_comm (d ^ k) i.1]
    have hpart2 : embO (Vs k ^ j.1 * U k ^ (L - j.1)) = (embO (U k)) ^ L * (evalF F (α ^ (d ^ k))) ^ j.1 := by
      change embC (jK _) = _
      simp only [map_mul, map_pow, show embC (jK (Vs k)) = embO (Vs k) from rfl, show embC (jK (U k)) = embO (U k) from rfl, hV_rel k, mul_pow]
      rw [mul_assoc, mul_comm ((evalF F (α ^ (d ^ k))) ^ j.1), ← mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp j.2)]
    rw [map_mul, map_mul, map_intCast, hpart1, hpart2]; ring
  have hη_ne : (lint : K) ≠ 0 := fun h0' => by
    have hι0 : embO lint = 0 := by change embC (lint : K) = 0; rw [h0', map_zero]
    rw [hιη, mul_eq_zero, mul_eq_zero, pow_eq_zero_iff (by positivity), pow_eq_zero_iff (by omega)] at hι0
    rcases hι0 with (hD | hU0) | hE; exacts [(Nat.cast_ne_zero.mpr (by omega) : (D₀ : ℂ) ≠ 0) hD, hU_ne k hU0, heval_ne hE]
  have hU_house : hs (U k) ≤ Hs ^ (d ^ k) := (hUV_house k).1.trans (hstep_bd k)
  have hV_house : hs (Vs k) ≤ Hs ^ (d ^ k) := (hUV_house k).2.trans (hstep_bd k)
  have hη_house : hs lint ≤ csum * H2 ^ (L * d ^ k) :=
    house_biv_le (hDH.trans hHs) (haH.trans hHs) hU_house hV_house c
  have hUk_norm : ‖embO (U k)‖ ≤ Hs ^ (d ^ k) := (norm_embedding_le_house (U k : K) embC).trans hU_house
  have hnorm_ιη : ‖embC (lint : K)‖ ≤ 2 * ‖leadE‖ * H2 ^ (L * d ^ k) * ‖α‖ ^ (V * d ^ k) := by
    change ‖embO lint‖ ≤ _; rw [hιη, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
    have hpow2 : Hs ^ (L * d ^ k) * (Hs ^ (d ^ k)) ^ L = H2 ^ (L * d ^ k) := by dsimp only [H2]; rw [← pow_mul, mul_comm (d ^ k) L, ← pow_add, ← two_mul, pow_mul]
    calc (D₀ : ℝ) ^ (L * d ^ k) * ‖embO (U k)‖ ^ L * ‖evalFun (α ^ (d ^ k))‖
        ≤ Hs ^ (L * d ^ k) * (Hs ^ (d ^ k)) ^ L * (2 * ‖leadE‖ * ‖α‖ ^ (V * d ^ k)) :=
          mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) (hDH.trans hHs) _) (pow_le_pow_left₀ (norm_nonneg _) hUk_norm _) (by positivity) (by positivity))
            heval_ub (norm_nonneg _) (by positivity)
      _ = 2 * ‖leadE‖ * H2 ^ (L * d ^ k) * ‖α‖ ^ (V * d ^ k) := by rw [← hpow2]; ring
  have hnorm_ge1 : (1 : ℝ) ≤ ‖Algebra.norm ℚ (lint : K)‖ := PiTower.SchneiderEngine.one_le_norm_algebraNorm_of_ne_zero lint hη_ne
  have hliouv : ‖Algebra.norm ℚ (lint : K)‖ ≤ ‖embC (lint : K)‖ * hs lint ^ (degK - 1) := norm_norm_le_norm_mul_house_pow (lint : K) embC
  have hhouse_pow : hs lint ^ (degK - 1) ≤ csum ^ (degK - 1) * H2 ^ ((degK - 1) * (L * d ^ k)) :=
    (pow_le_pow_left₀ (house_nonneg _) hη_house _).trans_eq (by rw [mul_pow, ← pow_mul, mul_comm (L * d ^ k) (degK - 1)])
  have hprod_lt : ‖embC (lint : K)‖ * hs lint ^ (degK - 1) < 1 := by
    have hA_eq : H2 ^ (L * d ^ k) = (H2 ^ L) ^ (d ^ k) := by rw [← pow_mul H2]
    have hB_eq : H2 ^ ((degK - 1) * (L * d ^ k)) = ((H2 ^ (degK - 1)) ^ L) ^ (d ^ k) := by rw [← pow_mul H2, ← pow_mul H2]; congr 1; ring
    have hα_eq : ‖α‖ ^ (V * d ^ k) = (‖α‖ ^ V) ^ (d ^ k) := by rw [← pow_mul]
    calc ‖embC (lint : K)‖ * hs lint ^ (degK - 1)
        ≤ (2 * ‖leadE‖ * H2 ^ (L * d ^ k) * ‖α‖ ^ (V * d ^ k)) * (csum ^ (degK - 1) * H2 ^ ((degK - 1) * (L * d ^ k))) :=
          mul_le_mul hnorm_ιη hhouse_pow (pow_nonneg (house_nonneg _) _) (by positivity)
      _ = Kc * (C₁ ^ L * ‖α‖ ^ V) ^ (d ^ k) := by dsimp only [Kc, C₁]; rw [hA_eq, hB_eq, hα_eq, mul_pow, mul_pow, mul_pow]; ring
      _ ≤ Kc * ((1 : ℝ) / 2) ^ (d ^ k) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hstep _) hKc_nn
      _ ≤ Kc * ((1 : ℝ) / 2) ^ k := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (lt_pow_self_of_two_le hd k).le) hKc_nn
      _ < 1 := hk_small
  linarith

/- Section 4: Regular Paperfolding Sequence and Mahler Functional Equation -/

private theorem paperfoldAux_eq_of_le (k n : ℕ) (h : n ≤ k) : paperfoldAux k n = paperfoldBit n := by
  induction k using Nat.strong_induction_on generalizing n with
  | ind k ih =>
    rcases k with _ | k
    · have : n = 0 := by omega
      subst this; rfl
    · rcases n with _ | n
      · simp [paperfoldAux, paperfoldBit]
      · have hL : paperfoldAux (k + 1) (n + 1) = if (n + 1) % 2 = 0 then paperfoldAux k ((n + 1) / 2) else if (n + 1) % 4 = 1 then 1 else 0 := rfl
        have hR : paperfoldAux (n + 1) (n + 1) = if (n + 1) % 2 = 0 then paperfoldAux n ((n + 1) / 2) else if (n + 1) % 4 = 1 then 1 else 0 := rfl
        change paperfoldAux (k + 1) (n + 1) = paperfoldAux (n + 1) (n + 1); rw [hL, hR]
        split_ifs with hev <;> [skip; rfl; rfl]
        rw [ih k (Nat.lt_succ_self k) ((n + 1) / 2) (by omega), ih n (by omega) ((n + 1) / 2) (by omega)]

private theorem paperfoldBit_zero : paperfoldBit 0 = 0 := rfl

private theorem paperfoldBit_two_mul (n : ℕ) : paperfoldBit (2 * n) = paperfoldBit n := by
  rcases n with _ | n
  · rfl
  · have h1 : paperfoldAux (2 * (n + 1)) (2 * (n + 1)) =
        if (2 * (n + 1)) % 2 = 0 then paperfoldAux (2 * n + 1) ((2 * (n + 1)) / 2) else if (2 * (n + 1)) % 4 = 1 then 1 else 0 := rfl
    change paperfoldAux (2 * (n + 1)) (2 * (n + 1)) = paperfoldBit (n + 1); rw [h1]
    have hev : (2 * (n + 1)) % 2 = 0 := by omega
    simp only [hev, ↓reduceIte, show (2 * (n + 1)) / 2 = n + 1 by omega]
    exact paperfoldAux_eq_of_le (2 * n + 1) (n + 1) (by omega)

private theorem paperfoldBit_odd (k : ℕ) : paperfoldBit (2 * k + 1) = if (2 * k + 1) % 4 = 1 then 1 else 0 := by
  have h1 : paperfoldAux (2 * k + 1) (2 * k + 1) =
      if (2 * k + 1) % 2 = 0 then paperfoldAux (2 * k) ((2 * k + 1) / 2) else if (2 * k + 1) % 4 = 1 then 1 else 0 := rfl
  change paperfoldAux (2 * k + 1) (2 * k + 1) = _; rw [h1]
  have hodd : (2 * k + 1) % 2 ≠ 0 := by omega
  simp only [hodd, ↓reduceIte]

private theorem paperfoldAux_le_one (k n : ℕ) : paperfoldAux k n ≤ 1 := by
  induction k generalizing n with
  | zero => simp [paperfoldAux]
  | succ k ih =>
    rcases n with _ | n
    · simp [paperfoldAux]
    · simp only [paperfoldAux]; split_ifs <;> [exact ih _; exact le_rfl; exact Nat.zero_le 1]

private theorem paperfoldBit_le_one (n : ℕ) : paperfoldBit n ≤ 1 := paperfoldAux_le_one n n

private theorem coeff_sub_expand_paperfoldPS {R : Type*} [CommRing R] (n : ℕ) :
    (paperfoldPS R - (paperfoldPS R).expand 2 (by decide)).coeff n = if n % 4 = 1 then (1 : R) else 0 := by
  rw [map_sub, paperfoldPS, PowerSeries.coeff_mk, PowerSeries.coeff_expand, PowerSeries.coeff_mk]
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hk_eq : n = 2 * k := by omega
    have hmod : (2 * k) % 4 ≠ 1 := by omega
    simp [hk_eq, hmod, paperfoldBit_two_mul]
  · have hk_eq : n = 2 * k + 1 := by omega
    have hnd2 : ¬ 2 ∣ 2 * k + 1 := by omega
    simp [hk_eq, hnd2, paperfoldBit_odd]

/-- Formal Mahler functional equation for the regular paperfolding series. -/
theorem paperfoldPS_func_eq :
    ∀ (R : Type) [CommRing R],
      (1 - PowerSeries.X ^ 4 : PowerSeries R) * PowerSeries.expand 2 (by decide) (paperfoldPS R) =
        (1 - PowerSeries.X ^ 4 : PowerSeries R) * paperfoldPS R - PowerSeries.X := by
  intro R _
  suffices hdiff : (1 - PowerSeries.X ^ 4 : PowerSeries R) *
      (paperfoldPS R - (paperfoldPS R).expand 2 (by decide)) = PowerSeries.X by linear_combination -hdiff
  ext n
  let D : PowerSeries R := paperfoldPS R - (paperfoldPS R).expand 2 (by decide)
  change ((1 - PowerSeries.X ^ 4 : PowerSeries R) * D).coeff n = (PowerSeries.X : PowerSeries R).coeff n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X]
  change D.coeff n - (if 4 ≤ n then D.coeff (n - 4) else 0) = if n = 1 then 1 else 0
  rw [coeff_sub_expand_paperfoldPS n]
  rcases lt_or_ge n 4 with hn4 | hn4
  · split_ifs <;> first | exfalso; omega | simp
  · rw [coeff_sub_expand_paperfoldPS (n - 4)]; have hmod : (n - 4) % 4 = n % 4 := by omega
    split_ifs <;> first | exfalso; omega | simp

/- Section 5: Function-Field Transcendence of paperfoldPS -/

private theorem coe_poly_expand_two {R : Type*} [CommRing R] (A : R[X]) :
    ((expand R 2 A : R[X]) : PowerSeries R) = (A : PowerSeries R).expand 2 (by decide) := by
  ext k; rw [coeff_coe, coeff_expand (by decide : 0 < 2), PowerSeries.coeff_expand, coeff_coe]

private theorem expand_two_C {R : Type*} [CommRing R] (c : R) : (PowerSeries.C c).expand 2 (by decide) = PowerSeries.C c := by
  ext n; rcases n with _ | n
  · simp [PowerSeries.coeff_expand]
  · rw [PowerSeries.coeff_expand]; split_ifs with hd
    · obtain ⟨k, hk⟩ := hd
      have hne : (n + 1) / 2 ≠ 0 := by rw [hk, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]; omega
      exact (PowerSeries.coeff_C_of_ne_zero hne).trans (PowerSeries.coeff_C_of_ne_zero (Nat.succ_ne_zero n)).symm
    · exact (PowerSeries.coeff_C_of_ne_zero (Nat.succ_ne_zero n)).symm

private theorem pow_C_mul_X_sub_C_coeff_eq_zero {R : Type*} [CommRing R] (e a : R) {j k : ℕ}
    (hjk : j < k) : ((C e * X - C a) ^ j).coeff k = 0 := by
  have hdeg : (C e * X - C a).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (by simp [natDegree_X_le])) (by simp))
  exact coeff_eq_zero_of_natDegree_lt <| (natDegree_pow_le.trans (Nat.mul_le_mul_left j hdeg)).trans_lt (by simpa using hjk)

private theorem pow_C_mul_X_sub_C_coeff_self {R : Type*} [CommRing R] (e a : R) (j : ℕ) :
    ((C e * X - C a) ^ j).coeff j = e ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, mul_sub, ← mul_assoc, coeff_sub, coeff_mul_X, coeff_mul_C, coeff_mul_C,
      pow_C_mul_X_sub_C_coeff_eq_zero e a (Nat.lt_succ_self j), ih, zero_mul, sub_zero, pow_succ]

private theorem pow_C_mul_X_sub_C_coeff_pred {R : Type*} [CommRing R] (e a : R) :
    ∀ m : ℕ, 1 ≤ m → ((C e * X - C a) ^ m).coeff (m - 1) = -((m : R) * e ^ (m - 1) * a) := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simp
    · rw [show (m + 1 + 1 - 1 : ℕ) = m + 1 from rfl, pow_succ, mul_sub, ← mul_assoc, coeff_sub, coeff_mul_X, coeff_mul_C, coeff_mul_C]
      change ((C e * X - C a) ^ (m + 1)).coeff ((m + 1) - 1) * e - ((C e * X - C a) ^ (m + 1)).coeff (m + 1) * a = -(((m + 2 : ℕ) : R) * e ^ (m + 1) * a)
      rw [ih (by omega), pow_C_mul_X_sub_C_coeff_self]; push_cast; ring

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
  have hexA := exists_coeff_ne_zero ha
  let v := Nat.find hexA
  have hv_ne : a.coeff v ≠ 0 := Nat.find_spec hexA
  have hv_lt : ∀ i < v, a.coeff i = 0 := fun i hi => by by_contra h0; exact Nat.find_min hexA hi h0
  apply sub_eq_zero.mp; by_contra hD
  have hexD := exists_coeff_ne_zero hD
  let u := Nat.find hexD
  have hu_ne : (b - c).coeff u ≠ 0 := Nat.find_spec hexD
  have hu_lt : ∀ j < u, (b - c).coeff j = 0 := fun j hj => by by_contra h0; exact Nat.find_min hexD hj h0
  have h0 : a * (b - c) = 0 := by rw [mul_sub, h, sub_self]
  have hcu := (coeff_mul_vanish_lt hv_lt hu_lt).2; rw [h0, map_zero] at hcu; exact mul_ne_zero hv_ne hu_ne hcu.symm

private theorem coeff_expand_two_vanish_lt {R : Type*} [CommRing R] {S : PowerSeries R} {a : ℕ}
    (hS : ∀ i < a, S.coeff i = 0) :
    (∀ n < 2 * a, (S.expand 2 (by decide)).coeff n = 0) ∧ (S.expand 2 (by decide)).coeff (2 * a) = S.coeff a :=
  ⟨fun n hn => by rw [PowerSeries.coeff_expand]; split_ifs with hd; exact hS (n / 2) (by omega); rfl, by rw [PowerSeries.coeff_expand]; simp⟩

private theorem eq_C_mul_of_mul_expand_two_eq {A H : PowerSeries ℚ} (hA : A ≠ 0)
    (heq : H * A.expand 2 (by decide) = A * H.expand 2 (by decide)) : ∃ c : ℚ, H = PowerSeries.C c * A := by
  classical
  have hexA := exists_coeff_ne_zero hA
  let v := Nat.find hexA
  have hv_ne : A.coeff v ≠ 0 := Nat.find_spec hexA
  have hv_lt : ∀ i < v, A.coeff i = 0 := fun i hi => by by_contra hne; exact Nat.find_min hexA hi hne
  let c : ℚ := H.coeff v / A.coeff v; refine ⟨c, sub_eq_zero.mp ?_⟩
  let D : PowerSeries ℚ := H - PowerSeries.C c * A; change D = 0; by_contra hD
  have hexD := exists_coeff_ne_zero hD
  let u := Nat.find hexD
  have hu_ne : D.coeff u ≠ 0 := Nat.find_spec hexD
  have hu_lt : ∀ i < u, D.coeff i = 0 := fun i hi => by by_contra hne; exact Nat.find_min hexD hi hne
  have huv : u ≠ v := fun h => hu_ne (h ▸ (by simp [D, c, div_mul_cancel₀ _ hv_ne]))
  have hDeq : D * A.expand 2 (by decide) = A * D.expand 2 (by decide) := by dsimp only [D]; rw [sub_mul, heq, map_sub, map_mul, expand_two_C]; ring
  have hLHS := coeff_mul_vanish_lt hu_lt (coeff_expand_two_vanish_lt hv_lt).1
  have hRHS := coeff_mul_vanish_lt hv_lt (coeff_expand_two_vanish_lt hu_lt).1
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · exact absurd (hDeq ▸ hLHS.1 (v + 2 * u) (by omega)) (by rw [hRHS.2, (coeff_expand_two_vanish_lt hu_lt).2]; exact mul_ne_zero hv_ne hu_ne)
  · exact absurd (hDeq.symm ▸ hRHS.1 (u + 2 * v) (by omega)) (by rw [hLHS.2, (coeff_expand_two_vanish_lt hv_lt).2]; exact mul_ne_zero hu_ne hv_ne)

private theorem deg4_of_coprime_paperfold_eq (q p : ℚ[X]) (hq_ne : q ≠ 0) (hcop : IsCoprime q p)
    (heq : (1 - X ^ 4) * p * expand ℚ 2 q = (1 - X ^ 4) * q * expand ℚ 2 p + X * q * expand ℚ 2 q) :
    q.natDegree ≤ 4 ∧ p.natDegree ≤ 4 := by
  have hE_ne : (1 - X ^ 4 : ℚ[X]) ≠ 0 := fun h => by have h0 := congrArg (fun P : ℚ[X] => P.coeff 0) h; simp at h0
  have hE_deg : (1 - X ^ 4 : ℚ[X]).natDegree = 4 := by rw [sub_eq_add_neg, natDegree_add_eq_right_of_natDegree_lt] <;> simp
  have hcop2 : IsCoprime (expand ℚ 2 q) (expand ℚ 2 p) := hcop.map (expand ℚ 2).toRingHom
  have hdvd : expand ℚ 2 q ∣ (1 - X ^ 4) * q :=
    hcop2.dvd_of_dvd_mul_right ⟨(1 - X ^ 4) * p - X * q, by linear_combination -heq⟩
  have hq_deg : q.natDegree ≤ 4 := by
    have hle := natDegree_le_of_dvd hdvd (mul_ne_zero hE_ne hq_ne)
    rw [natDegree_expand, natDegree_mul hE_ne hq_ne, hE_deg] at hle; omega
  refine ⟨hq_deg, ?_⟩
  by_cases hp_ne : p = 0
  · simp [hp_ne]
  · have hexp_p_ne : expand ℚ 2 p ≠ 0 := (expand_ne_zero (by decide)).mpr hp_ne
    have hLHS_deg : ((1 - X ^ 4) * q * expand ℚ 2 p).natDegree = 4 + q.natDegree + p.natDegree * 2 := by
      rw [natDegree_mul (mul_ne_zero hE_ne hq_ne) hexp_p_ne, natDegree_mul hE_ne hq_ne, hE_deg, natDegree_expand]
    have hId : (1 - X ^ 4) * q * expand ℚ 2 p = ((1 - X ^ 4) * p - X * q) * expand ℚ 2 q := by linear_combination -heq
    have hRHS_le : (((1 - X ^ 4) * p - X * q) * expand ℚ 2 q).natDegree ≤ max (4 + p.natDegree) (q.natDegree + 1) + q.natDegree * 2 := by
      refine natDegree_mul_le.trans ?_; rw [natDegree_expand]
      refine Nat.add_le_add_right ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) _
      · exact (natDegree_mul_le.trans (by rw [hE_deg])).trans (le_max_left _ _)
      · exact (natDegree_mul_le.trans (by rw [natDegree_X]; omega)).trans (le_max_right _ _)
    rw [← hId, hLHS_deg] at hRHS_le; omega

private theorem coeff_mul_deg4 (q p : ℚ[X]) (hq : q.natDegree ≤ 4) (hp : p.natDegree ≤ 4)
    (heq : (q : PowerSeries ℚ) * paperfoldPS ℚ = (p : PowerSeries ℚ)) (k : ℕ) (hk : 5 ≤ k) :
    q.coeff 0 * (paperfoldBit k : ℚ) + q.coeff 1 * (paperfoldBit (k - 1) : ℚ) +
    q.coeff 2 * (paperfoldBit (k - 2) : ℚ) + q.coeff 3 * (paperfoldBit (k - 3) : ℚ) +
    q.coeff 4 * (paperfoldBit (k - 4) : ℚ) = 0 := by
  have hqk : ((q : PowerSeries ℚ) * paperfoldPS ℚ).coeff k = 0 := by rw [heq, coeff_coe, coeff_eq_zero_of_natDegree_lt (by omega)]
  rw [PowerSeries.coeff_mul] at hqk
  have hsub : ∑ kl ∈ antidiagonal k, (q : PowerSeries ℚ).coeff kl.1 * (paperfoldPS ℚ).coeff kl.2 =
      ∑ i ∈ range 5, q.coeff i * (paperfoldBit (k - i) : ℚ) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (q : PowerSeries ℚ).coeff i * (paperfoldPS ℚ).coeff j) k]
    have hsplit : range (k + 1) = range 5 ∪ Ico 5 (k + 1) := by ext x; simp only [mem_range, mem_union, mem_Ico]; omega
    rw [hsplit, sum_union (by rw [disjoint_left]; intro x h1 h2; simp only [mem_range, mem_Ico] at h1 h2; omega)]
    have hzero : ∑ i ∈ Ico 5 (k + 1), (q : PowerSeries ℚ).coeff i * (paperfoldPS ℚ).coeff (k - i) = 0 :=
      sum_eq_zero fun i hi => by rw [coeff_coe, coeff_eq_zero_of_natDegree_lt (by have := (mem_Ico.mp hi).1; omega), zero_mul]
    rw [hzero, add_zero]; exact sum_congr rfl fun i _ => by simp [paperfoldPS]
  rw [hsub] at hqk; simpa [sum_range_succ, add_assoc] using hqk

private theorem no_deg4_rational_paperfold (q p : ℚ[X]) (hq_ne : q ≠ 0) (hq : q.natDegree ≤ 4) (hp : p.natDegree ≤ 4)
    (heq : (q : PowerSeries ℚ) * paperfoldPS ℚ = (p : PowerSeries ℚ)) : False := by
  have hbits : paperfoldBit 1 = 1 ∧ paperfoldBit 2 = 1 ∧ paperfoldBit 3 = 0 ∧ paperfoldBit 4 = 1 ∧
      paperfoldBit 5 = 1 ∧ paperfoldBit 6 = 0 ∧ paperfoldBit 7 = 0 ∧ paperfoldBit 8 = 1 ∧ paperfoldBit 9 = 1 := by decide
  have h5 := coeff_mul_deg4 q p hq hp heq 5 (by decide); have h6 := coeff_mul_deg4 q p hq hp heq 6 (by decide)
  have h7 := coeff_mul_deg4 q p hq hp heq 7 (by decide); have h8 := coeff_mul_deg4 q p hq hp heq 8 (by decide)
  have h9 := coeff_mul_deg4 q p hq hp heq 9 (by decide)
  norm_num [hbits.1, hbits.2.1, hbits.2.2.1, hbits.2.2.2.1, hbits.2.2.2.2.1,
    hbits.2.2.2.2.2.1, hbits.2.2.2.2.2.2.1, hbits.2.2.2.2.2.2.2.1, hbits.2.2.2.2.2.2.2.2] at h5 h6 h7 h8 h9
  have hq0 : q.coeff 0 = 0 := by linarith
  have hq1 : q.coeff 1 = 0 := by linarith
  have hq2 : q.coeff 2 = 0 := by linarith
  have hq3 : q.coeff 3 = 0 := by linarith
  have hq4 : q.coeff 4 = 0 := by linarith
  apply hq_ne; ext n; rw [coeff_zero]
  by_cases hn : n ≤ 4
  · interval_cases n <;> assumption
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

private theorem paperfoldPS_transcendental_core (f : PowerSeries ℚ)
    (hfeq : (1 - PowerSeries.X ^ 4 : PowerSeries ℚ) * f.expand 2 (by decide) = (1 - PowerSeries.X ^ 4 : PowerSeries ℚ) * f - PowerSeries.X)
    (hno_deg4 : ∀ q p : ℚ[X], q ≠ 0 → q.natDegree ≤ 4 → p.natDegree ≤ 4 → (q : PowerSeries ℚ) * f ≠ (p : PowerSeries ℚ)) :
    ∀ P : Polynomial (Polynomial ℚ), P ≠ 0 → P.eval₂ coeToPowerSeries.ringHom f ≠ 0 := by
  classical
  intro P hP hrel
  let φ : ℚ[X] →+* PowerSeries ℚ := coeToPowerSeries.ringHom
  let ex2 : PowerSeries ℚ →+* PowerSeries ℚ := (PowerSeries.expand 2 (by decide) : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ).toRingHom
  let px2 := expand ℚ 2
  let pC : ℚ →+* PowerSeries ℚ := PowerSeries.C
  have hex : ∃ m : ℕ, ∃ Q : (ℚ[X])[X], Q ≠ 0 ∧ Q.natDegree = m ∧ Q.eval₂ φ f = 0 := ⟨P.natDegree, P, hP, rfl, hrel⟩
  let m : ℕ := Nat.find hex
  obtain ⟨P₀, hP₀_ne, hP₀_deg, hP₀_eval⟩ := Nat.find_spec hex
  change P₀.natDegree = m at hP₀_deg
  have hm_min : ∀ Q : (ℚ[X])[X], Q ≠ 0 → Q.eval₂ φ f = 0 → m ≤ Q.natDegree := fun Q hQn hQe => Nat.find_min' hex ⟨Q, hQn, rfl, hQe⟩
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hP₀_c : P₀ = C (P₀.coeff 0) := eq_C_of_natDegree_eq_zero (hP₀_deg.trans (by omega))
    have hc0 : P₀.coeff 0 ≠ 0 := fun hc => hP₀_ne (by rw [hP₀_c, hc, map_zero])
    have hev : P₀.eval₂ φ f = (P₀.coeff 0 : PowerSeries ℚ) := by conv_lhs => rw [hP₀_c]; simp [φ]
    rw [hev, coe_eq_zero_iff] at hP₀_eval; exact hc0 hP₀_eval
  let Am : ℚ[X] := P₀.coeff m; let Ap : ℚ[X] := P₀.coeff (m - 1); let E : ℚ[X] := 1 - X ^ 4
  have hAm_ne : Am ≠ 0 := by dsimp only [Am]; rw [← hP₀_deg]; exact leadingCoeff_ne_zero.mpr hP₀_ne
  have hE_ne : E ≠ 0 := fun h => by have h0 := congrArg (fun S : ℚ[X] => S.coeff 0) h; simp [E] at h0
  have hφE_ne : φ E ≠ 0 := by change (E : PowerSeries ℚ) ≠ 0; rwa [ne_eq, coe_eq_zero_iff]
  have hfeq_Q : φ E * ex2 f = φ E * f - PowerSeries.X := by simpa [φ, E, ex2] using hfeq
  let lin : (ℚ[X])[X] := C E * X - C (X : ℚ[X])
  let Q₀ : (ℚ[X])[X] := ∑ j ∈ range (m + 1), C (E ^ (m - j) * px2 (P₀.coeff j)) * lin ^ j
  have hQ₀_eval : Q₀.eval₂ φ f = 0 := by
    let ev := eval₂RingHom φ f; change ev Q₀ = 0; dsimp only [Q₀]; rw [map_sum]
    have hsum_congr : ∑ j ∈ range (m + 1), ev (C (E ^ (m - j) * px2 (P₀.coeff j)) * lin ^ j) =
        ∑ j ∈ range (m + 1), (φ E) ^ m * (ex2 (P₀.coeff j : PowerSeries ℚ) * (ex2 f) ^ j) := by
      refine sum_congr rfl fun j hj => ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
      simp only [ev, lin, coe_eval₂RingHom, eval₂_mul, eval₂_C, eval₂_pow, eval₂_sub, eval₂_X]
      have hsub_eq : φ E * f - φ X = φ E * ex2 f := by
        have hX : φ X = PowerSeries.X := by simp [φ]
        rw [hX]; exact hfeq_Q.symm
      have hc2 : φ (px2 (P₀.coeff j)) = ex2 (P₀.coeff j : PowerSeries ℚ) := coe_poly_expand_two _
      rw [hsub_eq, mul_pow, map_mul, map_pow, hc2]
      have hp : (φ E) ^ (m - j) * (φ E) ^ j = (φ E) ^ m := by rw [← pow_add, Nat.sub_add_cancel hjm]
      calc (φ E) ^ (m - j) * ex2 (P₀.coeff j : PowerSeries ℚ) * ((φ E) ^ j * (ex2 f) ^ j)
          = ((φ E) ^ (m - j) * (φ E) ^ j) * (ex2 (P₀.coeff j : PowerSeries ℚ) * (ex2 f) ^ j) := by ring
        _ = (φ E) ^ m * (ex2 (P₀.coeff j : PowerSeries ℚ) * (ex2 f) ^ j) := by rw [hp]
    rw [hsum_congr, ← mul_sum]
    have hexp_eval : (∑ j ∈ range (m + 1), ex2 (P₀.coeff j : PowerSeries ℚ) * (ex2 f) ^ j) = ex2 (P₀.eval₂ φ f) := by
      rw [eval₂_eq_sum_range, ← hP₀_deg, map_sum]; exact sum_congr rfl fun j _ => by simp only [ex2, map_mul, map_pow]; rfl
    rw [hexp_eval, hP₀_eval, map_zero, mul_zero]
  have hQ₀_gt : ∀ k : ℕ, m < k → Q₀.coeff k = 0 := fun k hk => by
    dsimp only [Q₀]; rw [finsetSum_coeff]
    exact sum_eq_zero fun j hj => by rw [coeff_C_mul, pow_C_mul_X_sub_C_coeff_eq_zero _ _ (lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp hj)) hk), mul_zero]
  have hQ₀_m : Q₀.coeff m = E ^ m * px2 Am := by
    dsimp only [Q₀]; rw [finsetSum_coeff, sum_eq_single m]
    · rw [coeff_C_mul, pow_C_mul_X_sub_C_coeff_self, Nat.sub_self, pow_zero, one_mul, mul_comm]
    · intro j hj hjm; rw [coeff_C_mul, pow_C_mul_X_sub_C_coeff_eq_zero _ _ (by have := mem_range.mp hj; omega), mul_zero]
    · exact fun h => False.elim (h (mem_range.mpr (Nat.lt_succ_self m)))
  have hQ₀_pred : Q₀.coeff (m - 1) = E ^ (m - 1) * (E * px2 Ap - (m : ℚ[X]) * X * px2 Am) := by
    dsimp only [Q₀]; rw [finsetSum_coeff]
    have hpred_mem : m - 1 ∈ range m := mem_range.mpr (by omega)
    rw [sum_range_succ, add_comm, ← add_sum_erase _ _ hpred_mem]
    have hrest : ∑ j ∈ (range m).erase (m - 1), (C (E ^ (m - j) * px2 (P₀.coeff j)) * lin ^ j).coeff (m - 1) = 0 :=
      sum_eq_zero fun j hj => by
        have := (mem_erase.mp hj).1; have := mem_range.mp (mem_erase.mp hj).2
        rw [coeff_C_mul, pow_C_mul_X_sub_C_coeff_eq_zero _ _ (by omega), mul_zero]
    rw [hrest, add_zero, coeff_C_mul, coeff_C_mul, pow_C_mul_X_sub_C_coeff_pred _ _ m hm_pos,
      pow_C_mul_X_sub_C_coeff_self, Nat.sub_self, pow_zero, one_mul, show m - (m - 1) = 1 by omega, pow_one]
    change px2 Am * -((m : ℚ[X]) * E ^ (m - 1) * X) + (E * px2 Ap) * E ^ (m - 1) = _; ring
  let R : (ℚ[X])[X] := C (E ^ m * px2 Am) * P₀ - C Am * Q₀
  have hR_eval : R.eval₂ φ f = 0 := by dsimp only [R]; simp only [eval₂_sub, eval₂_mul, eval₂_C, hP₀_eval, hQ₀_eval, mul_zero, sub_zero]
  have hR_zero_ge : ∀ k : ℕ, m ≤ k → R.coeff k = 0 := fun k hk => by
    dsimp only [R]; rw [coeff_sub, coeff_C_mul, coeff_C_mul]
    rcases eq_or_lt_of_le hk with rfl | hk_gt
    · rw [hQ₀_m]; change (E ^ m * px2 Am) * Am - Am * (E ^ m * px2 Am) = 0; ring
    · rw [coeff_eq_zero_of_natDegree_lt (hP₀_deg.symm ▸ hk_gt), hQ₀_gt k hk_gt, mul_zero, mul_zero, sub_zero]
  have hR_zero : R = 0 := by
    by_contra hR_ne
    have hR_deg_lt : R.natDegree < m := by by_contra hge; push Not at hge; exact (leadingCoeff_ne_zero.mpr hR_ne) (hR_zero_ge R.natDegree hge)
    have := hm_min R hR_ne hR_eval; omega
  have hR_pred : R.coeff (m - 1) = 0 := by rw [hR_zero, coeff_zero]
  dsimp only [R] at hR_pred
  rw [coeff_sub, coeff_C_mul, coeff_C_mul, hQ₀_pred] at hR_pred
  have hEm : E ^ m = E * E ^ (m - 1) := by conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  have hfac : E ^ (m - 1) * (E * (px2 Am * Ap - Am * px2 Ap) + (m : ℚ[X]) * X * Am * px2 Am) = 0 := by
    calc E ^ (m - 1) * (E * (px2 Am * Ap - Am * px2 Ap) + (m : ℚ[X]) * X * Am * px2 Am)
        = (E * E ^ (m - 1) * px2 Am) * Ap - Am * (E ^ (m - 1) * (E * px2 Ap - (m : ℚ[X]) * X * px2 Am)) := by ring
      _ = 0 := by rw [← hEm]; exact hR_pred
  have hid_poly : E * (Am * px2 Ap - px2 Am * Ap) = (m : ℚ[X]) * X * Am * px2 Am := by
    have h0 := (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero _ hE_ne); linear_combination -h0
  have hid_ps : φ E * (φ Am * ex2 (φ Ap) - ex2 (φ Am) * φ Ap) = φ E * ((pC (m : ℚ) * φ Am * ex2 (φ Am)) * (f - ex2 f)) := by
    have h1 := congrArg φ hid_poly; simp only [map_mul, map_sub] at h1
    have hc1 : φ (px2 Ap) = ex2 (φ Ap) := coe_poly_expand_two _
    have hc2 : φ (px2 Am) = ex2 (φ Am) := coe_poly_expand_two _
    have hm_coe : φ (m : ℚ[X]) = pC (m : ℚ) := by rw [← C_eq_natCast]; simp [φ, pC]
    have hX_eq : φ X = φ E * (f - ex2 f) := by
      have hX : φ X = PowerSeries.X := by simp [φ]
      rw [hX, mul_sub, hfeq_Q]; ring
    rw [hc1, hc2, hm_coe, hX_eq] at h1
    calc φ E * (φ Am * ex2 (φ Ap) - ex2 (φ Am) * φ Ap) = pC (m : ℚ) * (φ E * (f - ex2 f)) * φ Am * ex2 (φ Am) := h1
      _ = φ E * ((pC (m : ℚ) * φ Am * ex2 (φ Am)) * (f - ex2 f)) := by ring
  have hid_cancel := ps_mul_left_cancel hφE_ne hid_ps
  let H : PowerSeries ℚ := φ Ap + pC (m : ℚ) * φ Am * f
  have hC_m : ex2 (pC (m : ℚ)) = pC (m : ℚ) := expand_two_C _
  have hH_eq : H * ex2 (φ Am) = φ Am * ex2 H := by dsimp only [H]; rw [map_add, map_mul, map_mul, hC_m]; linear_combination -hid_cancel
  have hφAm_ne : φ Am ≠ 0 := by change (Am : PowerSeries ℚ) ≠ 0; rwa [ne_eq, coe_eq_zero_iff]
  obtain ⟨c, hc⟩ := eq_C_mul_of_mul_expand_two_eq hφAm_ne hH_eq
  let p_new : ℚ[X] := C ((m : ℚ)⁻¹ * c) * Am - C ((m : ℚ)⁻¹) * Ap
  have hm_q_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrat_rel : (Am : PowerSeries ℚ) * f = (p_new : PowerSeries ℚ) := by
    have hmul : pC (m : ℚ) * ((Am : PowerSeries ℚ) * f) = pC (m : ℚ) * (p_new : PowerSeries ℚ) := by
      have h1 : pC (m : ℚ) * ((Am : PowerSeries ℚ) * f) = pC c * φ Am - φ Ap := by
        have hc' : φ Ap + pC (m : ℚ) * φ Am * f = pC c * φ Am := hc
        change pC (m : ℚ) * (φ Am * f) = _; linear_combination hc'
      have hp_coe : (p_new : PowerSeries ℚ) = pC ((m : ℚ)⁻¹ * c) * φ Am - pC ((m : ℚ)⁻¹) * φ Ap := by simp [p_new, φ, pC]
      rw [h1, hp_coe]; simp only [mul_sub, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hm_q_ne, map_one, one_mul]
    have hCm_ne : pC (m : ℚ) ≠ 0 := fun h => hm_q_ne (by simpa [pC] using congrArg (fun S : PowerSeries ℚ => S.coeff 0) h)
    exact ps_mul_left_cancel hCm_ne hmul
  let g : ℚ[X] := EuclideanDomain.gcd Am p_new
  obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_left Am p_new; obtain ⟨p, hp⟩ := EuclideanDomain.gcd_dvd_right Am p_new
  change Am = g * q at hq; change p_new = g * p at hp
  have hg_ne : g ≠ 0 := fun h => hAm_ne (by rw [hq, h, zero_mul])
  have hq_ne : q ≠ 0 := fun h => hAm_ne (by rw [hq, h, mul_zero])
  let ga : ℚ[X] := EuclideanDomain.gcdA Am p_new; let gb : ℚ[X] := EuclideanDomain.gcdB Am p_new
  have hcop : IsCoprime q p := by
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
  have hqf_exp : (px2 q : PowerSeries ℚ) * ex2 f = (px2 p : PowerSeries ℚ) := by rw [coe_poly_expand_two, coe_poly_expand_two]; exact (map_mul ex2 _ _).symm.trans (congrArg ex2 hqf)
  have hpoly_ps : (((1 - X ^ 4) * p * px2 q : ℚ[X]) : PowerSeries ℚ) = (((1 - X ^ 4) * q * px2 p + X * q * px2 q : ℚ[X]) : PowerSeries ℚ) := by
    simp only [coe_add, coe_mul, coe_sub, coe_one, coe_pow, coe_X]
    have hfeq' : (1 - PowerSeries.X ^ 4 : PowerSeries ℚ) * f = (1 - PowerSeries.X ^ 4 : PowerSeries ℚ) * ex2 f + PowerSeries.X := by linear_combination -hfeq
    calc (1 - PowerSeries.X ^ 4) * (p : PowerSeries ℚ) * (px2 q : PowerSeries ℚ)
        = (q : PowerSeries ℚ) * ((1 - PowerSeries.X ^ 4) * f) * (px2 q : PowerSeries ℚ) := by rw [← hqf]; ring
      _ = (1 - PowerSeries.X ^ 4) * (q : PowerSeries ℚ) * ((px2 q : PowerSeries ℚ) * ex2 f) + PowerSeries.X * (q : PowerSeries ℚ) * (px2 q : PowerSeries ℚ) := by
          rw [hfeq']; ring
      _ = (1 - PowerSeries.X ^ 4) * (q : PowerSeries ℚ) * (px2 p : PowerSeries ℚ) + PowerSeries.X * (q : PowerSeries ℚ) * (px2 q : PowerSeries ℚ) := by rw [hqf_exp]
  obtain ⟨hq_deg, hp_deg⟩ := deg4_of_coprime_paperfold_eq q p hq_ne hcop (coe_inj.mp hpoly_ps)
  exact hno_deg4 q p hq_ne hq_deg hp_deg hqf

/-- Formal regular paperfolding series is transcendental over `ℚ[X]`. -/
theorem paperfoldPS_transcendental_over_poly :
    ∀ P : Polynomial (Polynomial ℚ), P ≠ 0 → P.eval₂ Polynomial.coeToPowerSeries.ringHom (paperfoldPS ℚ) ≠ 0 :=
  paperfoldPS_transcendental_core (paperfoldPS ℚ) (paperfoldPS_func_eq ℚ) no_deg4_rational_paperfold

/- Section 6: Paperfolding Series and Constant -/

/-- Transcendence of the regular paperfolding series at nonzero algebraic points
in the open unit disk. -/
theorem transcendental_paperfold_series :
    ∀ α : ℂ, IsAlgebraic ℚ α → 0 < ‖α‖ → ‖α‖ < 1 → Transcendental ℚ (∑' n : ℕ, (paperfoldBit n : ℂ) * α ^ n) := by
  intro α hα h0 h1
  have key := mahler_order_one_inhomogeneous_transcendental 2 le_rfl (paperfoldPS ℤ) (1 - X ^ 4) (1 - X ^ 4) (-X) 1 ?_ ?_ ?_ α hα h0 h1 ?_
  · have hfun : (fun n : ℕ => (((paperfoldPS ℤ).coeff n : ℤ) : ℂ) * α ^ n) = fun n => (paperfoldBit n : ℂ) * α ^ n :=
      funext fun n => by simp [paperfoldPS, PowerSeries.coeff_mk]
    rw [hfun] at key; exact key
  · intro n; rw [paperfoldPS, PowerSeries.coeff_mk, abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast paperfoldBit_le_one n
  · have hfeq := paperfoldPS_func_eq ℤ
    simp only [coe_sub, coe_one, coe_pow, coe_X, coe_neg]; linear_combination hfeq
  · intro P hP
    have hmap : PowerSeries.map (Int.castRingHom ℚ) (paperfoldPS ℤ) = paperfoldPS ℚ := by ext n; simp [paperfoldPS, PowerSeries.coeff_map, PowerSeries.coeff_mk]
    rw [hmap]; exact paperfoldPS_transcendental_over_poly P hP
  · intro k hk
    simp only [map_sub, map_one, map_pow, aeval_X] at hk
    have hpow4 : (α ^ 2 ^ k) ^ 4 = 1 := by linear_combination -hk
    have hnorm1 : ‖(α ^ 2 ^ k) ^ 4‖ = 1 := by rw [hpow4, norm_one]
    have hlt1 : ‖(α ^ 2 ^ k) ^ 4‖ < 1 := by
      rw [norm_pow, norm_pow]; exact pow_lt_one₀ (pow_nonneg (norm_nonneg α) _) (pow_lt_one₀ (norm_nonneg α) h1 (pow_ne_zero k (by decide))) (by decide)
    linarith

/-- Transcendence of the regular paperfolding constant. -/
theorem transcendental_paperfold_const :
    Transcendental ℚ (∑' n : ℕ, (paperfoldBit (n + 1) : ℝ) / 2 ^ (n + 1)) := by
  have hs_real : Summable (fun n : ℕ => (paperfoldBit n : ℝ) * ((1 : ℝ) / 2) ^ n) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    have hb : (paperfoldBit n : ℝ) ≤ 1 := by exact_mod_cast paperfoldBit_le_one n
    simpa using mul_le_mul_of_nonneg_right hb (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n)
  have hsplit := hs_real.sum_add_tsum_nat_add 1
  have hterm : (fun n : ℕ => (paperfoldBit (n + 1) : ℝ) / 2 ^ (n + 1)) =
      fun n => (paperfoldBit (n + 1) : ℝ) * ((1 : ℝ) / 2) ^ (n + 1) := by funext n; rw [one_div, inv_pow, div_eq_mul_inv]
  have hsum_eq : (∑' n : ℕ, (paperfoldBit (n + 1) : ℝ) / 2 ^ (n + 1)) = ∑' n : ℕ, (paperfoldBit n : ℝ) * ((1 : ℝ) / 2) ^ n := by
    rw [hterm, ← hsplit, sum_range_one, paperfoldBit_zero, Nat.cast_zero, zero_mul, zero_add]
  rw [hsum_eq, ← transcendental_algebraMap_iff ofReal_injective]
  have hcast : ((∑' n : ℕ, (paperfoldBit n : ℝ) * ((1 : ℝ) / 2) ^ n : ℝ) : ℂ) =
      ∑' n : ℕ, (paperfoldBit n : ℂ) * ((1 / 2 : ℝ) : ℂ) ^ n := by rw [ofReal_tsum]; exact tsum_congr fun n => by simp
  change Transcendental ℚ ((∑' n : ℕ, (paperfoldBit n : ℝ) * ((1 : ℝ) / 2) ^ n : ℝ) : ℂ); rw [hcast]
  have hhalf_alg : IsAlgebraic ℚ ((1 / 2 : ℝ) : ℂ) := by
    rw [show ((1 / 2 : ℝ) : ℂ) = algebraMap ℚ ℂ (1 / 2) by norm_num]; exact isAlgebraic_algebraMap _
  exact transcendental_paperfold_series _ hhalf_alg (by norm_num) (by norm_num)

/- Section 7: O3 Controls -/

/-- O3 control: the general order-one theorem recovers Thue-Morse transcendence. -/
theorem o3_order_one_mahler_implies_thue_morse :
    (∀ (d : ℕ) (hd : 2 ≤ d) (F : PowerSeries ℤ) (A B C : Polynomial ℤ) (M : ℕ),
      (∀ n : ℕ, |PowerSeries.coeff n F| ≤ (M : ℤ)) →
      (A : PowerSeries ℤ) * PowerSeries.expand d (by omega) F = (B : PowerSeries ℤ) * F + (C : PowerSeries ℤ) →
      (∀ P : Polynomial (Polynomial ℚ), P ≠ 0 →
        P.eval₂ Polynomial.coeToPowerSeries.ringHom (PowerSeries.map (Int.castRingHom ℚ) F) ≠ 0) →
      ∀ α : ℂ, IsAlgebraic ℚ α → 0 < ‖α‖ → ‖α‖ < 1 →
        (∀ k : ℕ, Polynomial.aeval (α ^ d ^ k) A ≠ 0) →
        Transcendental ℚ (∑' n : ℕ, ((PowerSeries.coeff n F : ℤ) : ℂ) * α ^ n)) →
    ∀ α : ℂ, IsAlgebraic ℚ α → 0 < ‖α‖ → ‖α‖ < 1 → Transcendental ℚ (thueMorseSignSeries α) := by
  intro h α hα h0 h1
  have key := h 2 le_rfl (thueMorseSignPS ℤ) (1 - X) 1 0 1 ?_ ?_ ?_ α hα h0 h1 ?_
  · have hfun : (fun n : ℕ => (((thueMorseSignPS ℤ).coeff n : ℤ) : ℂ) * α ^ n) = fun n => (thueMorseSign n : ℂ) * α ^ n :=
      funext fun n => by simp [thueMorseSignPS, PowerSeries.coeff_mk]
    rw [hfun] at key; exact key
  · intro n; simp only [thueMorseSignPS, PowerSeries.coeff_mk, thueMorseSign]; split_ifs <;> simp
  · have e := thueMorseSignPS_eq_one_sub_X_mul_expand ℤ
    simp only [coe_sub, coe_one, coe_X, coe_zero, one_mul, add_zero]; exact e.symm
  · intro Q hQ
    have hmap : PowerSeries.map (Int.castRingHom ℚ) (thueMorseSignPS ℤ) = thueMorseSignPS ℚ := by ext n; simp [thueMorseSignPS, PowerSeries.coeff_map, PowerSeries.coeff_mk]
    rw [hmap]; exact thueMorseSignPS_transcendental_over_poly Q hQ
  · intro k hk
    simp only [map_sub, map_one, aeval_X] at hk
    have hlt : ‖α ^ 2 ^ k‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) h1 (by positivity)
    have h1' : α ^ 2 ^ k = 1 := by linear_combination -hk
    rw [h1'] at hlt; simp at hlt

/-- O3 control: the 5 by 5 Hankel determinant of the regular paperfolding bits equals 1. -/
theorem o3_paperfold_hankel5_det_eq_one :
    (Matrix.of fun i j : Fin 5 => (paperfoldBit (i.val + j.val + 1) : ℤ)).det = 1 := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; decide

/-- O3 control: the rational geometric series satisfies an order-one Mahler equation and evaluates to 2 at 1/2. -/
theorem o3_rational_geometric_satisfies_order_one_mahler :
    ((Polynomial.X * (1 - Polynomial.X ^ 2) : Polynomial ℤ) : PowerSeries ℤ) *
      PowerSeries.expand 2 (by decide) (PowerSeries.mk fun _ : ℕ => (1 : ℤ)) =
    ((1 - Polynomial.X ^ 2 : Polynomial ℤ) : PowerSeries ℤ) *
      (PowerSeries.mk fun _ : ℕ => (1 : ℤ)) + ((-1 : Polynomial ℤ) : PowerSeries ℤ) ∧
    (∑' n : ℕ, ((1 : ℤ) : ℂ) * ((1 : ℂ) / 2) ^ n) = 2 := by
  constructor
  · let G : PowerSeries ℤ := PowerSeries.mk fun _ : ℕ => (1 : ℤ)
    have hG1 : (1 - PowerSeries.X : PowerSeries ℤ) * G = 1 := by
      ext n; rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one]
      rcases n with _ | n
      · simp [G]
      · rw [PowerSeries.coeff_succ_X_mul]; simp [G]
    have hG2 : (1 - PowerSeries.X ^ 2 : PowerSeries ℤ) * G.expand 2 (by decide) = 1 := by
      have h := congrArg (PowerSeries.expand 2 (by decide)) hG1
      have hpow : (PowerSeries.X : PowerSeries ℤ).expand 2 (by decide) = PowerSeries.X ^ 2 := by
        ext n
        by_cases hn2 : n = 2
        · simp [hn2]
        · rw [PowerSeries.coeff_expand, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
          split_ifs with hd h1 <;> first | exact absurd (show n = 2 by omega) hn2 | rfl
      rw [map_mul, map_sub, map_one, hpow] at h; exact h
    simp only [coe_mul, coe_sub, coe_one, coe_pow, coe_X, coe_neg]
    calc PowerSeries.X * (1 - PowerSeries.X ^ 2) * G.expand 2 (by decide)
        = PowerSeries.X * ((1 - PowerSeries.X ^ 2) * G.expand 2 (by decide)) := by ring
      _ = PowerSeries.X := by rw [hG2, mul_one]
      _ = (1 + PowerSeries.X) * ((1 - PowerSeries.X) * G) + (-1) := by rw [hG1]; ring
      _ = (1 - PowerSeries.X ^ 2) * G + (-1) := by ring
  · have hnorm : ‖(1 : ℂ) / 2‖ < 1 := by norm_num
    simp only [Int.cast_one, one_mul, tsum_geometric_of_norm_lt_one hnorm]; norm_num

/-- O3 control: the transcendence hypothesis on `F` is needed. The geometric series satisfies an
order-one Mahler equation whose polynomial `A` does not vanish along the orbit of `1 / 2`, and its
value at `1 / 2` is `2`. -/
theorem o3_order_one_mahler_needs_function_transcendence :
    ¬ ∀ (d : ℕ) (hd : 2 ≤ d) (F : PowerSeries ℤ) (A B C : Polynomial ℤ) (M : ℕ),
      (∀ n : ℕ, |PowerSeries.coeff n F| ≤ (M : ℤ)) →
      (A : PowerSeries ℤ) * PowerSeries.expand d (by omega) F = (B : PowerSeries ℤ) * F + (C : PowerSeries ℤ) →
      ∀ α : ℂ, IsAlgebraic ℚ α → 0 < ‖α‖ → ‖α‖ < 1 →
        (∀ k : ℕ, Polynomial.aeval (α ^ d ^ k) A ≠ 0) →
        Transcendental ℚ (∑' n : ℕ, ((PowerSeries.coeff n F : ℤ) : ℂ) * α ^ n) := by
  intro h
  obtain ⟨hfeq, hval⟩ := o3_rational_geometric_satisfies_order_one_mahler
  have halg : IsAlgebraic ℚ ((1 : ℂ) / 2) := by
    rw [show ((1 : ℂ) / 2) = algebraMap ℚ ℂ (1 / 2) by norm_num]
    exact isAlgebraic_algebraMap _
  have hA : ∀ k : ℕ, Polynomial.aeval (((1 : ℂ) / 2) ^ 2 ^ k) (X * (1 - X ^ 2) : Polynomial ℤ) ≠ 0 := by
    intro k hk
    have hlt : ‖((1 : ℂ) / 2) ^ 2 ^ k‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (by norm_num) (by positivity)
    have hpos : ((1 : ℂ) / 2) ^ 2 ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    simp only [map_mul, map_sub, map_one, map_pow, aeval_X] at hk
    rcases mul_eq_zero.mp hk with h0 | h1
    · exact hpos h0
    · have hsq : (((1 : ℂ) / 2) ^ 2 ^ k) ^ 2 = 1 := by linear_combination -h1
      have hn : ‖((1 : ℂ) / 2) ^ 2 ^ k‖ ^ 2 = 1 := by rw [← norm_pow, hsq, norm_one]
      nlinarith [norm_nonneg (((1 : ℂ) / 2) ^ 2 ^ k)]
  have key := h 2 le_rfl (PowerSeries.mk fun _ : ℕ => (1 : ℤ)) (X * (1 - X ^ 2)) (1 - X ^ 2) (-1) 1
    (fun n => by simp) hfeq ((1 : ℂ) / 2) halg (by norm_num) (by norm_num) hA
  apply key
  have hsum : (∑' n : ℕ, ((PowerSeries.coeff n (PowerSeries.mk fun _ : ℕ => (1 : ℤ)) : ℤ) : ℂ) * ((1 : ℂ) / 2) ^ n) = 2 := by
    simpa [PowerSeries.coeff_mk] using hval
  rw [hsum]
  rw [show (2 : ℂ) = algebraMap ℚ ℂ 2 by norm_num]
  exact isAlgebraic_algebraMap _

end PiTower.Round8MahlerOrderOneAndPaperfolding
