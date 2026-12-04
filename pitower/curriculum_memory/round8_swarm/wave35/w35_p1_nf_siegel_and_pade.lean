import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.NumberTheory.NumberField.House
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Floor
import PiTower.Verified.Round8ShidlovskiiLemma

/-
# Number-field Siegel's lemma and Siegel-Pade forms for strict `E`-functions

Wave 35 leaf `W35-P1` for Round 8 Strike #7 (number-field Siegel-Shidlovskii).

Part 1 (`SiegelConst`, `exists_siegelConst`): geometric form of Siegel's lemma over a number
field `K`, wrapping `NumberField.house.exists_ne_zero_int_vec_house_le` with a natural constant
`c ≥ 1` depending only on `K` and a natural exponent `e` with `p ≤ e (q - p)`, removing the
`a ≠ 0` and `0 < p` side conditions.

Part 2 (`IsEFunK`, `siegel_pade_forms_K`, controls): Siegel's auxiliary forms for strict
`E`-functions with coefficients in a number field `K`. For strict `E`-functions `f_1, …, f_m`
over `K` and `s ≥ 1` there is `C` such that for every `u ≥ 1`, with `n = s u`, there are
`P_j ∈ 𝓞 K[X]`, not all zero, of degree at most `n` and house at most `fact(n) C^n`, whose form
`∑ P_j f_j` vanishes at `0` to order `m n - u` and has `ν`-th coefficient of house at most
`fact(n) C^(n + ν) / fact(ν)`.

This is the number-field counterpart of `PiTower.Round8SiegelPadeForms.siegel_pade_forms`, with
the box principle replaced by Mathlib's Siegel lemma over `𝓞 K` via `SiegelConst`.
-/

namespace PiTower.Staging.W35P1NfSiegelAndPade

open scoped Polynomial PowerSeries NumberField
open NumberField
open PiTower.Round8ShidlovskiiLemma (Rform)

/- ## Part 1: Geometric Siegel's lemma over a number field -/

section

variable (K : Type*) [Field K] [NumberField K]

/-- `c` is a Siegel constant for `K`: every system of `p` equations in `q > p` unknowns with
coefficients in `𝓞 K` of house at most `A` has a nonzero solution in `𝓞 K` of house at most
`(c q A) ^ (e + 1)`, as soon as `p ≤ e (q - p)`. -/
def SiegelConst (c : ℕ) : Prop :=
  ∀ {α β : Type} [Fintype α] [Fintype β] (a : Matrix α β (𝓞 K))
      (A e : ℕ), 1 ≤ A → Fintype.card α < Fintype.card β →
      Fintype.card α ≤ e * (Fintype.card β - Fintype.card α) →
      (∀ k l, house ((a k l : 𝓞 K) : K) ≤ (A : ℝ)) →
      ∃ ξ : β → 𝓞 K, ξ ≠ 0 ∧ a.mulVec ξ = 0 ∧
        ∀ l, house ((ξ l : 𝓞 K) : K) ≤ (((c * Fintype.card β * A) ^ (e + 1) : ℕ) : ℝ)

/-- Siegel's lemma over a number field with a natural constant and a natural exponent. -/
theorem exists_siegelConst : ∃ c : ℕ, 1 ≤ c ∧ SiegelConst K c := by
  classical
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, ∀ {α β : Type} [Fintype α] [Fintype β] (a : Matrix α β (𝓞 K)),
      a ≠ 0 → 0 < Fintype.card α → Fintype.card α < Fintype.card β → ∀ A : ℝ,
      (∀ k l, house ((algebraMap (𝓞 K) K) (a k l)) ≤ A) →
      ∃ ξ : β → 𝓞 K, ξ ≠ 0 ∧ a.mulVec ξ = 0 ∧ ∀ l, house ((ξ l : 𝓞 K) : K) ≤
        c₀ * (c₀ * (Fintype.card β : ℝ) * A) ^
          ((Fintype.card α : ℝ) / ((Fintype.card β : ℝ) - (Fintype.card α : ℝ))) :=
    ⟨_, fun a ha h0 hpq A habs =>
      NumberField.house.exists_ne_zero_int_vec_house_le K a ha h0 hpq rfl habs rfl⟩
  obtain ⟨c, hc⟩ := exists_nat_ge (max |c₀| 1)
  have hc1 : (1 : ℝ) ≤ c := (le_max_right _ _).trans hc
  have hcc : |c₀| ≤ c := (le_max_left _ _).trans hc
  refine ⟨c, by exact_mod_cast hc1, ?_⟩
  intro α β _ _ a A e hA hpq hexp habs
  have hq0 : 0 < Fintype.card β := by omega
  have hbase : (1 : ℝ) ≤ ((c * Fintype.card β * A : ℕ) : ℝ) := by
    have : 1 ≤ c * Fintype.card β * A :=
      Nat.one_le_iff_ne_zero.mpr (by
        have hc' : 1 ≤ c := by exact_mod_cast hc1
        positivity)
    exact_mod_cast this
  by_cases ha : a = 0
  · have : Nonempty β := Fintype.card_pos_iff.mp hq0
    obtain ⟨b₀⟩ := this
    refine ⟨fun l => if l = b₀ then 1 else 0, ?_, by rw [ha, Matrix.zero_mulVec], fun l => ?_⟩
    · intro h
      have := congrFun h b₀
      simp at this
    · have h1 : house (((if l = b₀ then 1 else 0 : 𝓞 K) : 𝓞 K) : K) ≤ 1 := by
        by_cases hl : l = b₀
        · simp only [hl, ↓reduceIte]
          have : ((1 : 𝓞 K) : K) = ((1 : ℤ) : K) := by simp
          rw [this, house_intCast]
          simp
        · simp only [hl, ↓reduceIte]
          have : ((0 : 𝓞 K) : K) = ((0 : ℤ) : K) := by simp
          rw [this, house_intCast]
          simp
      exact h1.trans (by exact_mod_cast Nat.one_le_pow _ _ (by exact_mod_cast hbase))
  · have h0p : 0 < Fintype.card α := by
      rcases Nat.eq_zero_or_pos (Fintype.card α) with h | h
      · exfalso
        apply ha
        have : IsEmpty α := Fintype.card_eq_zero_iff.mp h
        ext k
        exact isEmptyElim k
      · exact h
    obtain ⟨ξ, hξ0, hξ, hb⟩ := hc₀ a ha h0p hpq (A : ℝ) (fun k l => by
      rw [← RingOfIntegers.coe_eq_algebraMap]; exact habs k l)
    refine ⟨ξ, hξ0, hξ, fun l => (hb l).trans ?_⟩
    set r : ℝ := (Fintype.card α : ℝ) / ((Fintype.card β : ℝ) - (Fintype.card α : ℝ)) with hr
    have hre : r ≤ (e : ℝ) := by
      have hd : (0 : ℝ) < (Fintype.card β : ℝ) - (Fintype.card α : ℝ) := by
        have : (Fintype.card α : ℝ) < (Fintype.card β : ℝ) := by exact_mod_cast hpq
        linarith
      rw [hr, div_le_iff₀ hd]
      have h1 : ((Fintype.card α : ℕ) : ℝ) ≤ ((e * (Fintype.card β - Fintype.card α) : ℕ) : ℝ) := by
        exact_mod_cast hexp
      rw [Nat.cast_mul, Nat.cast_sub hpq.le] at h1
      exact h1
    have hA' : (0 : ℝ) ≤ A := Nat.cast_nonneg _
    have hq' : (0 : ℝ) ≤ Fintype.card β := Nat.cast_nonneg _
    have hx : |c₀ * (Fintype.card β : ℝ) * A| ≤ ((c * Fintype.card β * A : ℕ) : ℝ) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hq', abs_of_nonneg hA']
      push_cast
      gcongr
    calc c₀ * (c₀ * (Fintype.card β : ℝ) * A) ^ r
        ≤ |c₀ * (c₀ * (Fintype.card β : ℝ) * A) ^ r| := le_abs_self _
      _ = |c₀| * |(c₀ * (Fintype.card β : ℝ) * A) ^ r| := abs_mul _ _
      _ ≤ |c₀| * |c₀ * (Fintype.card β : ℝ) * A| ^ r :=
          mul_le_mul_of_nonneg_left (Real.abs_rpow_le_abs_rpow _ _) (abs_nonneg _)
      _ ≤ ((c * Fintype.card β * A : ℕ) : ℝ) * ((c * Fintype.card β * A : ℕ) : ℝ) ^ (e : ℝ) := by
          have hr0 : 0 ≤ r := by
            rw [hr]
            apply div_nonneg (Nat.cast_nonneg _)
            have : (Fintype.card α : ℝ) < (Fintype.card β : ℝ) := by exact_mod_cast hpq
            linarith
          have h2 : |c₀ * (Fintype.card β : ℝ) * A| ^ r ≤
              ((c * Fintype.card β * A : ℕ) : ℝ) ^ r :=
            Real.rpow_le_rpow (abs_nonneg _) hx hr0
          have h3 : ((c * Fintype.card β * A : ℕ) : ℝ) ^ r ≤
              ((c * Fintype.card β * A : ℕ) : ℝ) ^ (e : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hbase hre
          have h4 : |c₀| ≤ ((c * Fintype.card β * A : ℕ) : ℝ) := by
            have h5 : (c : ℝ) ≤ ((c * Fintype.card β * A : ℕ) : ℝ) := by
              have : c ≤ c * Fintype.card β * A := by
                calc c = c * 1 * 1 := by ring
                  _ ≤ c * Fintype.card β * A :=
                      Nat.mul_le_mul (Nat.mul_le_mul_left _ hq0) hA
              exact_mod_cast this
            exact hcc.trans h5
          exact mul_le_mul h4 (h2.trans h3) (by positivity) (by positivity)
      _ = (((c * Fintype.card β * A) ^ (e + 1) : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]
          push_cast
          ring

end

/- ## Part 2: Strict `E`-functions and Siegel-Pade forms over a number field -/

noncomputable section

variable {K : Type*} [Field K] [NumberField K]

/-- Strict `E`-function with coefficients in the number field `K`. -/
def IsEFunK (f : K⟦X⟧) : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, ∃ d : ℕ, 0 < d ∧ d ≤ C ^ (n + 1) ∧
    ∀ k ≤ n, IsIntegral ℤ ((d : K) * ((k.factorial : K) * PowerSeries.coeff k f)) ∧
      house ((d : K) * ((k.factorial : K) * PowerSeries.coeff k f)) ≤ (C : ℝ) ^ (n + 1)

/- ### House arithmetic -/

private theorem house_zero' : house (0 : K) = 0 := by
  have h := house_intCast (K := K) 0
  simpa using h

private theorem house_natCast' (n : ℕ) : house (n : K) = n := by
  have h := house_intCast (K := K) (n : ℤ)
  simpa using h

private theorem house_natCast_mul (n : ℕ) (x : K) : house ((n : K) * x) = n * house x :=
  house_nat_mul x n

private theorem house_div_natCast (x : K) (n : ℕ) (hn : n ≠ 0) : house (x / (n : K)) = house x / n := by
  have hn' : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h := house_nat_mul (x / (n : K)) n
  rw [mul_div_cancel₀ x hn'] at h
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [h, mul_div_cancel_left₀ _ hn0]

/- ### A common constant for finitely many `E`-functions -/

private theorem exists_uniform_bounds_K {m : ℕ} (f : Fin m → K⟦X⟧) (hE : ∀ j, IsEFunK (f j)) :
    ∃ C₀ : ℕ, 1 ≤ C₀ ∧
      (∀ j k, house ((k.factorial : K) * PowerSeries.coeff k (f j)) ≤ (C₀ : ℝ) ^ (k + 1)) ∧
      ∀ (j : Fin m) (N : ℕ), ∃ d : ℕ, 0 < d ∧ d ≤ C₀ ^ (N + 1) ∧
        ∀ k ≤ N, IsIntegral ℤ ((d : K) * ((k.factorial : K) * PowerSeries.coeff k (f j))) ∧
          house ((d : K) * ((k.factorial : K) * PowerSeries.coeff k (f j))) ≤
            (C₀ : ℝ) ^ (N + 1) := by
  choose C hC using hE
  have hle : ∀ j, C j ≤ ∑ i, C i + 1 := fun j =>
    (Finset.single_le_sum (fun i _ => Nat.zero_le (C i)) (Finset.mem_univ j)).trans
      (Nat.le_succ _)
  have hleR : ∀ j, (C j : ℝ) ≤ ((∑ i, C i + 1 : ℕ) : ℝ) := fun j => by exact_mod_cast hle j
  refine ⟨∑ i, C i + 1, Nat.le_add_left 1 _, fun j k => ?_, fun j N => ?_⟩
  · obtain ⟨d, hd0, -, hz⟩ := hC j k
    obtain ⟨-, hz2⟩ := hz k le_rfl
    rw [house_natCast_mul] at hz2
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd0
    have h1 : house ((k.factorial : K) * PowerSeries.coeff k (f j)) ≤
        (d : ℝ) * house ((k.factorial : K) * PowerSeries.coeff k (f j)) :=
      le_mul_of_one_le_left (house_nonneg _) hd1
    exact h1.trans (hz2.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (hleR j) _))
  · obtain ⟨d, hd0, hd1, hz⟩ := hC j N
    refine ⟨d, hd0, hd1.trans (Nat.pow_le_pow_left (hle j) _), fun k hk => ?_⟩
    obtain ⟨hz1, hz2⟩ := hz k hk
    exact ⟨hz1, hz2.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (hleR j) _)⟩

/- ### The polynomials `∑ (fact(n)/fact(l)) c_l X^l` and their forms -/

/-- The polynomial `∑_{l ≤ n} (fact(n)/fact(l)) c_l X^l` over `𝓞 K`. -/
private def padePolyK (n : ℕ) (c : ℕ → 𝓞 K) : (𝓞 K)[X] :=
  ∑ l ∈ Finset.range (n + 1),
    Polynomial.C ((n.descFactorial (n - l) : 𝓞 K) * c l) * Polynomial.X ^ l

omit [NumberField K] in
private theorem coeff_padePolyK (n : ℕ) (c : ℕ → 𝓞 K) (hc : ∀ l, n < l → c l = 0) (l : ℕ) :
    (padePolyK n c).coeff l = (n.descFactorial (n - l) : 𝓞 K) * c l := by
  rw [padePolyK, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · have h1 : n < l := by
      have := Finset.mem_range.not.mp h
      omega
    rw [hc l h1, mul_zero]

omit [NumberField K] in
private theorem natDegree_padePolyK_le (n : ℕ) (c : ℕ → 𝓞 K) : (padePolyK n c).natDegree ≤ n := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l hl => ?_
  have h1 := Finset.mem_range.mp hl
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

private theorem descFactorial_le_factorial' (n k : ℕ) (hk : k ≤ n) :
    n.descFactorial k ≤ n.factorial := by
  have h := Nat.factorial_mul_descFactorial hk
  calc n.descFactorial k ≤ (n - k).factorial * n.descFactorial k :=
        Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
    _ = n.factorial := h

private theorem cast_descFactorial_K (n l : ℕ) (hl : l ≤ n) :
    ((n.descFactorial (n - l) : ℕ) : K) = (n.factorial : K) / (l.factorial : K) := by
  have h := Nat.factorial_mul_descFactorial (Nat.sub_le n l)
  rw [Nat.sub_sub_self hl] at h
  have hl0 : (l.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero l
  rw [eq_div_iff hl0, ← h]
  push_cast
  ring

private theorem pade_term_K (n ν l : ℕ) (hl : l ≤ ν) (cl : 𝓞 K) (hc : n < l → cl = 0) (g : K) :
    algebraMap (𝓞 K) K ((n.descFactorial (n - l) : 𝓞 K) * cl) * g =
      (n.factorial : K) / (ν.factorial : K) *
        ((ν.choose l : K) * algebraMap (𝓞 K) K cl * (((ν - l).factorial : K) * g)) := by
  by_cases hln : n < l
  · rw [hc hln]
    simp
  · have h1 : (l.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero l
    have h2 : ((ν - l).factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (ν - l)
    have h3 : (ν.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero ν
    rw [map_mul, map_natCast, cast_descFactorial_K n l (by omega), Nat.cast_choose K hl]
    field_simp

private theorem coeff_padePolyK_mul (n : ℕ) (c : ℕ → 𝓞 K) (hc : ∀ l, n < l → c l = 0)
    (g : K⟦X⟧) (ν : ℕ) :
    PowerSeries.coeff ν ((((padePolyK n c).map (algebraMap (𝓞 K) K) : K[X]) : K⟦X⟧) * g) =
      (n.factorial : K) / (ν.factorial : K) * ∑ l ∈ Finset.range (ν + 1),
        (ν.choose l : K) * algebraMap (𝓞 K) K (c l) *
          (((ν - l).factorial : K) * PowerSeries.coeff (ν - l) g) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => PowerSeries.coeff a
      (((padePolyK n c).map (algebraMap (𝓞 K) K) : K[X]) : K⟦X⟧) * PowerSeries.coeff b g),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hlν : l ≤ ν := by
    have := Finset.mem_range.mp hl
    omega
  rw [Polynomial.coeff_coe, Polynomial.coeff_map, coeff_padePolyK n c hc]
  exact pade_term_K n ν l hlν (c l) (hc l) _

private theorem coeff_Rform_padeK {m : ℕ} (f : Fin m → K⟦X⟧) (n : ℕ) (c : Fin m → ℕ → 𝓞 K)
    (hc : ∀ j l, n < l → c j l = 0) (ν : ℕ) :
    PowerSeries.coeff ν (Rform f (fun j => (padePolyK n (c j)).map (algebraMap (𝓞 K) K))) =
      (n.factorial : K) / (ν.factorial : K) * ∑ j, ∑ l ∈ Finset.range (ν + 1),
        (ν.choose l : K) * algebraMap (𝓞 K) K (c j l) *
          (((ν - l).factorial : K) * PowerSeries.coeff (ν - l) (f j)) := by
  rw [Rform, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => coeff_padePolyK_mul n (c j) (hc j) (f j) ν

private theorem house_coeff_Rform_padeK_le {m : ℕ} (f : Fin m → K⟦X⟧) (C₀ : ℕ) (hC₀ : 1 ≤ C₀)
    (ha : ∀ j k, house ((k.factorial : K) * PowerSeries.coeff k (f j)) ≤ (C₀ : ℝ) ^ (k + 1))
    (n : ℕ) (c : Fin m → ℕ → 𝓞 K) (hc : ∀ j l, n < l → c j l = 0) (Pb : ℕ)
    (hcb : ∀ j l, house (algebraMap (𝓞 K) K (c j l)) ≤ (Pb : ℝ)) (ν : ℕ) :
    house (PowerSeries.coeff ν
        (Rform f (fun j => (padePolyK n (c j)).map (algebraMap (𝓞 K) K)))) ≤
      (n.factorial : ℝ) / (ν.factorial : ℝ) * ((m * 2 ^ ν * Pb * C₀ ^ (ν + 1) : ℕ) : ℝ) := by
  have hν0 : ν.factorial ≠ 0 := Nat.factorial_ne_zero ν
  have hC₀' : (1 : ℝ) ≤ (C₀ : ℝ) := by exact_mod_cast hC₀
  rw [coeff_Rform_padeK f n c hc ν, div_mul_eq_mul_div, house_div_natCast _ _ hν0,
    house_natCast_mul, mul_div_assoc, div_mul_eq_mul_div, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hterm : ∀ j, ∀ l ∈ Finset.range (ν + 1),
      house ((ν.choose l : K) * algebraMap (𝓞 K) K (c j l) *
        (((ν - l).factorial : K) * PowerSeries.coeff (ν - l) (f j))) ≤
      (ν.choose l : ℝ) * ((Pb : ℝ) * (C₀ : ℝ) ^ (ν + 1)) := by
    intro j l _
    rw [mul_assoc, house_natCast_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h2 : house (((ν - l).factorial : K) * PowerSeries.coeff (ν - l) (f j)) ≤
        (C₀ : ℝ) ^ (ν + 1) :=
      (ha j (ν - l)).trans (pow_le_pow_right₀ hC₀' (by omega))
    exact (house_mul_le _ _).trans (mul_le_mul (hcb j l) h2 (house_nonneg _) (Nat.cast_nonneg _))
  calc house (∑ j, ∑ l ∈ Finset.range (ν + 1), (ν.choose l : K) * algebraMap (𝓞 K) K (c j l) *
          (((ν - l).factorial : K) * PowerSeries.coeff (ν - l) (f j)))
      ≤ ∑ j, ∑ l ∈ Finset.range (ν + 1), house ((ν.choose l : K) * algebraMap (𝓞 K) K (c j l) *
          (((ν - l).factorial : K) * PowerSeries.coeff (ν - l) (f j))) :=
        (house_sum_le_sum_house _ _).trans
          (Finset.sum_le_sum fun j _ => house_sum_le_sum_house _ _)
    _ ≤ ∑ _j : Fin m, ∑ l ∈ Finset.range (ν + 1),
          (ν.choose l : ℝ) * ((Pb : ℝ) * (C₀ : ℝ) ^ (ν + 1)) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l hl => hterm j l hl
    _ = ((m * 2 ^ ν * Pb * C₀ ^ (ν + 1) : ℕ) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Finset.sum_mul,
          ← Nat.cast_sum, Nat.sum_range_choose, nsmul_eq_mul]
        push_cast
        ring

/- ### Reindexing a truncated sum -/

omit [NumberField K] in
private theorem sum_range_eq_sum_fin_K (n ν : ℕ) (h y : ℕ → K) (hy : ∀ l, n < l → y l = 0) :
    ∑ l ∈ Finset.range (ν + 1), h l * y l =
      ∑ l : Fin (n + 1), if (l : ℕ) ≤ ν then h l * y l else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun l => if l ≤ ν then h l * y l else 0) (n + 1),
    ← Finset.sum_filter]
  have h1 : ∑ l ∈ Finset.range (ν + 1), h l * y l =
      ∑ l ∈ (Finset.range (ν + 1)).filter (fun l => l ≤ n), h l * y l := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs with hl
    · rfl
    · rw [hy l (by omega), mul_zero]
  rw [h1]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext l
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/- ### Siegel's lemma for the vanishing conditions -/

private theorem exists_siegel_solution_K (c : ℕ) (hS : SiegelConst K c) (m s u n : ℕ)
    (hn : n = s * u) (hm : 1 ≤ m) (hs : 1 ≤ s) (hu : 1 ≤ u) (zO : Fin m → ℕ → 𝓞 K) (Z : ℕ)
    (hZ : 1 ≤ Z) (hzO : ∀ j k, k ≤ m * n → house (algebraMap (𝓞 K) K (zO j k)) ≤ (Z : ℝ)) :
    ∃ x : Fin m × Fin (n + 1) → 𝓞 K, (∃ jl, x jl ≠ 0) ∧
      (∀ jl, house (algebraMap (𝓞 K) K (x jl)) ≤
        (((c * (m * (n + 1)) * (2 ^ (m * n) * Z)) ^ (m * s + 1) : ℕ) : ℝ)) ∧
      ∀ ν : ℕ, ν < m * n - u →
        ∑ j : Fin m, ∑ l : Fin (n + 1),
          (if (l : ℕ) ≤ ν then (ν.choose l : 𝓞 K) * zO j (ν - l) * x (j, l) else 0) = 0 := by
  classical
  let A : Matrix (Fin (m * n - u)) (Fin m × Fin (n + 1)) (𝓞 K) := fun i jl =>
    if (jl.2 : ℕ) ≤ (i : ℕ) then ((i : ℕ).choose jl.2 : 𝓞 K) * zO jl.1 ((i : ℕ) - jl.2) else 0
  have hA : ∀ i jl, house ((A i jl : 𝓞 K) : K) ≤ ((2 ^ (m * n) * Z : ℕ) : ℝ) := by
    intro i jl
    have hi := i.isLt
    rw [RingOfIntegers.coe_eq_algebraMap]
    simp only [A]
    split_ifs with h
    · rw [map_mul, map_natCast, house_natCast_mul]
      push_cast
      have h1 : (((i : ℕ).choose jl.2 : ℕ) : ℝ) ≤ 2 ^ (m * n) := by
        have h0 := (Nat.choose_le_two_pow (i : ℕ) jl.2).trans
          (Nat.pow_le_pow_right (by norm_num) (show (i : ℕ) ≤ m * n by omega))
        exact_mod_cast h0
      have h2 := hzO jl.1 ((i : ℕ) - jl.2) (by omega)
      exact mul_le_mul h1 h2 (house_nonneg _) (by positivity)
    · rw [map_zero, house_zero']
      positivity
  have hcardκ : Fintype.card (Fin m × Fin (n + 1)) = m * (n + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hcardι : Fintype.card (Fin (m * n - u)) = m * n - u := Fintype.card_fin _
  have hmn : m * n = m * s * u := by rw [hn, mul_assoc]
  have hule : u ≤ m * n := by
    rw [hmn]
    exact Nat.le_mul_of_pos_left u (Nat.mul_pos hm hs)
  have hlt : Fintype.card (Fin (m * n - u)) < Fintype.card (Fin m × Fin (n + 1)) := by
    rw [hcardκ, hcardι, Nat.mul_add, mul_one]
    omega
  have hexp : Fintype.card (Fin (m * n - u)) ≤
      m * s * (Fintype.card (Fin m × Fin (n + 1)) - Fintype.card (Fin (m * n - u))) := by
    rw [hcardκ, hcardι]
    have he : m * (n + 1) - (m * n - u) = m + u := by
      rw [Nat.mul_add, mul_one]
      omega
    rw [he, Nat.mul_add, ← hmn]
    omega
  have hZ' : 1 ≤ 2 ^ (m * n) * Z := Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨x, hx0, hxeq, hxb⟩ := hS A (2 ^ (m * n) * Z) (m * s) hZ' hlt hexp hA
  refine ⟨x, Function.ne_iff.mp hx0, fun jl => ?_, fun ν hν => ?_⟩
  · have h := hxb jl
    rw [hcardκ, RingOfIntegers.coe_eq_algebraMap] at h
    exact h
  · have h := congrFun hxeq ⟨ν, hν⟩
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at h
    have e : ∀ (j : Fin m) (l : Fin (n + 1)),
        (if (l : ℕ) ≤ ν then (ν.choose l : 𝓞 K) * zO j (ν - l) * x (j, l) else 0) =
          A ⟨ν, hν⟩ (j, l) * x (j, l) := by
      intro j l
      simp only [A]
      split_ifs
      · rfl
      · rw [zero_mul]
    rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => e j l]
    exact h

/- ### Constants -/

/-- The bound for the houses of the coefficients `d_j x_{j,l}`. -/
private def PboundK (m s C₀ c u : ℕ) : ℕ :=
  C₀ ^ (m * (s * u) + 1) *
    (c * (m * (s * u + 1)) * (2 ^ (m * (s * u)) * C₀ ^ (m * (s * u) + 1))) ^ (m * s + 1)

private theorem PboundK_le (m s C₀ c u : ℕ) (hm : 1 ≤ m) (hs : 1 ≤ s) (hC₀ : 1 ≤ C₀)
    (hc : 1 ≤ c) (hu : 1 ≤ u) :
    PboundK m s C₀ c u ≤ ((2 * C₀ * c) ^ (2 * m + 6 * m * (m * s + 1))) ^ (s * u) := by
  obtain ⟨n, hn⟩ : ∃ n, n = s * u := ⟨_, rfl⟩
  rw [PboundK, ← hn]
  have hn1 : 1 ≤ n := by
    rw [hn]
    exact Nat.mul_pos hs hu
  have hG0 : 0 < 2 * C₀ * c := by positivity
  have hG2 : 2 ≤ 2 * C₀ * c := by
    calc 2 = 2 * 1 * 1 := by norm_num
      _ ≤ 2 * C₀ * c := Nat.mul_le_mul (Nat.mul_le_mul_left _ hC₀) hc
  have hGC : C₀ ≤ 2 * C₀ * c := by
    calc C₀ = 1 * C₀ * 1 := by ring
      _ ≤ 2 * C₀ * c := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) hc
  have hGc : c ≤ 2 * C₀ * c := Nat.le_mul_of_pos_left c (by positivity)
  have hmn1 : m ≤ m * n := Nat.le_mul_of_pos_right m hn1
  have hmn0 : 1 ≤ m * n := hm.trans hmn1
  have h0 : c ≤ (2 * C₀ * c) ^ (m * n) :=
    hGc.trans (Nat.le_self_pow (by omega) _)
  have h1 : m * (n + 1) ≤ (2 * C₀ * c) ^ (2 * (m * n)) :=
    calc m * (n + 1) ≤ 2 ^ (m * (n + 1)) := Nat.lt_two_pow_self.le
      _ ≤ (2 * C₀ * c) ^ (m * (n + 1)) := Nat.pow_le_pow_left hG2 _
      _ ≤ (2 * C₀ * c) ^ (2 * (m * n)) :=
          Nat.pow_le_pow_right hG0 (by rw [Nat.mul_add, mul_one]; omega)
  have h2 : 2 ^ (m * n) ≤ (2 * C₀ * c) ^ (m * n) := Nat.pow_le_pow_left hG2 _
  have h3 : C₀ ^ (m * n + 1) ≤ (2 * C₀ * c) ^ (2 * (m * n)) :=
    calc C₀ ^ (m * n + 1) ≤ (2 * C₀ * c) ^ (m * n + 1) := Nat.pow_le_pow_left hGC _
      _ ≤ (2 * C₀ * c) ^ (2 * (m * n)) := Nat.pow_le_pow_right hG0 (by omega)
  have hK : c * (m * (n + 1)) * (2 ^ (m * n) * C₀ ^ (m * n + 1)) ≤
      (2 * C₀ * c) ^ (6 * (m * n)) :=
    calc c * (m * (n + 1)) * (2 ^ (m * n) * C₀ ^ (m * n + 1))
        ≤ (2 * C₀ * c) ^ (m * n) * (2 * C₀ * c) ^ (2 * (m * n)) *
            ((2 * C₀ * c) ^ (m * n) * (2 * C₀ * c) ^ (2 * (m * n))) :=
          Nat.mul_le_mul (Nat.mul_le_mul h0 h1) (Nat.mul_le_mul h2 h3)
      _ = (2 * C₀ * c) ^ (6 * (m * n)) := by
          rw [← pow_add, ← pow_add]
          congr 1
          ring
  calc C₀ ^ (m * n + 1) *
        (c * (m * (n + 1)) * (2 ^ (m * n) * C₀ ^ (m * n + 1))) ^ (m * s + 1)
      ≤ (2 * C₀ * c) ^ (2 * (m * n)) * ((2 * C₀ * c) ^ (6 * (m * n))) ^ (m * s + 1) :=
        Nat.mul_le_mul h3 (Nat.pow_le_pow_left hK _)
    _ = ((2 * C₀ * c) ^ (2 * m + 6 * m * (m * s + 1))) ^ n := by
        rw [← pow_mul, ← pow_add, ← pow_mul]
        congr 1
        ring

/- ### The construction -/

private theorem pade_core_K {m : ℕ} (c : ℕ) (hS : SiegelConst K c) (hm : 1 ≤ m) (f : Fin m → K⟦X⟧)
    (C₀ : ℕ) (hC₀ : 1 ≤ C₀)
    (ha : ∀ j k, house ((k.factorial : K) * PowerSeries.coeff k (f j)) ≤ (C₀ : ℝ) ^ (k + 1))
    (hden : ∀ (j : Fin m) (N : ℕ), ∃ d : ℕ, 0 < d ∧ d ≤ C₀ ^ (N + 1) ∧
      ∀ k ≤ N, IsIntegral ℤ ((d : K) * ((k.factorial : K) * PowerSeries.coeff k (f j))) ∧
        house ((d : K) * ((k.factorial : K) * PowerSeries.coeff k (f j))) ≤
          (C₀ : ℝ) ^ (N + 1))
    (s : ℕ) (hs : 1 ≤ s) (u : ℕ) (hu : 1 ≤ u) :
    ∃ P : Fin m → (𝓞 K)[X], P ≠ 0 ∧ (∀ j, (P j).natDegree ≤ s * u) ∧
      (∀ j l, house (algebraMap (𝓞 K) K ((P j).coeff l)) ≤
        ((s * u).factorial : ℝ) * ((PboundK m s C₀ c u : ℕ) : ℝ)) ∧
      (PowerSeries.X : K⟦X⟧) ^ (m * (s * u) - u) ∣
        Rform f (fun j => (P j).map (algebraMap (𝓞 K) K)) ∧
      ∀ ν : ℕ, house (PowerSeries.coeff ν (Rform f (fun j => (P j).map (algebraMap (𝓞 K) K)))) ≤
        ((s * u).factorial : ℝ) / (ν.factorial : ℝ) *
          ((m * 2 ^ ν * PboundK m s C₀ c u * C₀ ^ (ν + 1) : ℕ) : ℝ) := by
  classical
  choose d hd0 hdle hz using fun j => hden j (m * (s * u))
  let zK : Fin m → ℕ → K := fun j k =>
    (d j : K) * ((k.factorial : K) * PowerSeries.coeff k (f j))
  let zO : Fin m → ℕ → 𝓞 K := fun j k =>
    if h : IsIntegral ℤ (zK j k) then ⟨zK j k, h⟩ else 0
  have hzO_eq : ∀ j k, k ≤ m * (s * u) → algebraMap (𝓞 K) K (zO j k) = zK j k := by
    intro j k hk
    have h : IsIntegral ℤ (zK j k) := (hz j k hk).1
    simp only [zO, h, ↓reduceDIte]
    rfl
  have hzO_le : ∀ j k, k ≤ m * (s * u) →
      house (algebraMap (𝓞 K) K (zO j k)) ≤ ((C₀ ^ (m * (s * u) + 1) : ℕ) : ℝ) := by
    intro j k hk
    rw [hzO_eq j k hk]
    push_cast
    exact (hz j k hk).2
  obtain ⟨x, hx0, hxb, hxeq⟩ := exists_siegel_solution_K c hS m s u (s * u) rfl hm hs hu zO
    (C₀ ^ (m * (s * u) + 1)) (Nat.one_le_pow _ _ hC₀) hzO_le
  let xe : Fin m → ℕ → 𝓞 K := fun j l => if h : l < s * u + 1 then x (j, ⟨l, h⟩) else 0
  let cc : Fin m → ℕ → 𝓞 K := fun j l => (d j : 𝓞 K) * xe j l
  have hxe0 : ∀ j l, s * u < l → xe j l = 0 := by
    intro j l hl
    have hl' : ¬ l < s * u + 1 := by omega
    simp only [xe, hl', ↓reduceDIte]
  have hxefin : ∀ (j : Fin m) (l : Fin (s * u + 1)), xe j l = x (j, l) := by
    intro j l
    simp only [xe, l.isLt, ↓reduceDIte, Fin.eta]
  have hxeb : ∀ j l, house (algebraMap (𝓞 K) K (xe j l)) ≤
      (((c * (m * (s * u + 1)) * (2 ^ (m * (s * u)) * C₀ ^ (m * (s * u) + 1))) ^ (m * s + 1) :
        ℕ) : ℝ) := by
    intro j l
    by_cases hl : l < s * u + 1
    · simp only [xe, hl, ↓reduceDIte]
      exact hxb _
    · simp only [xe, hl, ↓reduceDIte, map_zero, house_zero']
      positivity
  have hc0 : ∀ j l, s * u < l → cc j l = 0 := by
    intro j l hl
    simp only [cc, hxe0 j l hl, mul_zero]
  have hcb : ∀ j l, house (algebraMap (𝓞 K) K (cc j l)) ≤ ((PboundK m s C₀ c u : ℕ) : ℝ) := by
    intro j l
    simp only [cc]
    rw [map_mul, map_natCast, house_natCast_mul, PboundK, Nat.cast_mul]
    have h1 : ((d j : ℕ) : ℝ) ≤ ((C₀ ^ (m * (s * u) + 1) : ℕ) : ℝ) := by exact_mod_cast hdle j
    exact mul_le_mul h1 (hxeb j l) (house_nonneg _) (Nat.cast_nonneg _)
  refine ⟨fun j => padePolyK (s * u) (cc j), ?_, fun j => natDegree_padePolyK_le _ _, ?_, ?_,
    house_coeff_Rform_padeK_le f C₀ hC₀ ha (s * u) cc hc0 _ hcb⟩
  · obtain ⟨⟨j, l⟩, hjl⟩ := hx0
    intro h0
    have h1 : (padePolyK (s * u) (cc j)).coeff l = 0 := by
      have h2 := congrFun h0 j
      simp only [Pi.zero_apply] at h2
      rw [h2, Polynomial.coeff_zero]
    rw [coeff_padePolyK _ _ (hc0 j)] at h1
    have hdf : (((s * u).descFactorial (s * u - l) : ℕ) : 𝓞 K) ≠ 0 := by
      have h3 : (s * u).descFactorial (s * u - l) ≠ 0 := by
        rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
        omega
      exact_mod_cast h3
    have hdj : ((d j : ℕ) : 𝓞 K) ≠ 0 := by
      have := hd0 j
      exact_mod_cast this.ne'
    rcases mul_eq_zero.mp h1 with h | h
    · exact hdf h
    · rcases mul_eq_zero.mp h with h | h
      · exact hdj h
      · rw [hxefin j l] at h
        exact hjl h
  · intro j l
    rw [coeff_padePolyK _ _ (hc0 j), map_mul, map_natCast, house_natCast_mul]
    have h1 : (((s * u).descFactorial (s * u - l) : ℕ) : ℝ) ≤ ((s * u).factorial : ℝ) := by
      exact_mod_cast descFactorial_le_factorial' (s * u) (s * u - l) (Nat.sub_le _ _)
    exact mul_le_mul h1 (hcb j l) (house_nonneg _) (Nat.cast_nonneg _)
  · rw [PowerSeries.X_pow_dvd_iff]
    intro ν hν
    rw [coeff_Rform_padeK f (s * u) cc hc0 ν]
    have hule : u ≤ m * (s * u) := by
      rw [← mul_assoc]
      exact Nat.le_mul_of_pos_left u (Nat.mul_pos hm hs)
    have key : ∀ j : Fin m, ∑ l ∈ Finset.range (ν + 1),
          (ν.choose l : K) * algebraMap (𝓞 K) K (cc j l) *
            (((ν - l).factorial : K) * PowerSeries.coeff (ν - l) (f j)) =
        algebraMap (𝓞 K) K (∑ l : Fin (s * u + 1),
          (if (l : ℕ) ≤ ν then (ν.choose l : 𝓞 K) * zO j (ν - l) * x (j, l) else 0)) := by
      intro j
      have e1 : ∀ l ∈ Finset.range (ν + 1), (ν.choose l : K) * algebraMap (𝓞 K) K (cc j l) *
          (((ν - l).factorial : K) * PowerSeries.coeff (ν - l) (f j)) =
          ((ν.choose l : K) * zK j (ν - l)) * algebraMap (𝓞 K) K (xe j l) := by
        intro l _
        simp only [cc, zK]
        rw [map_mul, map_natCast]
        ring
      rw [Finset.sum_congr rfl e1, sum_range_eq_sum_fin_K (s * u) ν
        (fun l => (ν.choose l : K) * zK j (ν - l))
        (fun l => algebraMap (𝓞 K) K (xe j l)) (fun l hl => by rw [hxe0 j l hl, map_zero]),
        map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs with hl
      · rw [hxefin j l, map_mul, map_mul, map_natCast, hzO_eq j (ν - l) (by omega)]
      · rw [map_zero]
    rw [Finset.sum_congr rfl (fun j _ => key j), ← map_sum, hxeq ν hν, map_zero, mul_zero]

/-- **Siegel's auxiliary forms over a number field.** For strict `E`-functions `f_1, …, f_m` with
coefficients in `K` and `s ≥ 1` there is a constant `C` such that for every `u ≥ 1`, with
`n = s u`, there are polynomials `P_j` over `𝓞 K`, not all zero, of degree at most `n` and house
at most `fact(n) C^n`, whose form `∑ P_j f_j` vanishes at `0` to order `m n - u` and has `ν`-th
coefficient of house at most `fact(n) C^(n + ν) / fact(ν)`. -/
theorem siegel_pade_forms_K {m : ℕ} (hm : 1 ≤ m) (f : Fin m → K⟦X⟧) (hE : ∀ j, IsEFunK (f j))
    (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, ∀ u : ℕ, 1 ≤ u → ∃ P : Fin m → (𝓞 K)[X], P ≠ 0 ∧
      (∀ j, (P j).natDegree ≤ s * u) ∧
      (∀ j l, house (algebraMap (𝓞 K) K ((P j).coeff l)) ≤
        ((s * u).factorial : ℝ) * (C : ℝ) ^ (s * u)) ∧
      (PowerSeries.X : K⟦X⟧) ^ (m * (s * u) - u) ∣
        Rform f (fun j => (P j).map (algebraMap (𝓞 K) K)) ∧
      ∀ ν : ℕ, house (PowerSeries.coeff ν (Rform f (fun j => (P j).map (algebraMap (𝓞 K) K)))) ≤
        ((s * u).factorial : ℝ) * (C : ℝ) ^ (s * u + ν) / (ν.factorial : ℝ) := by
  obtain ⟨C₀, hC₀, ha, hden⟩ := exists_uniform_bounds_K f hE
  obtain ⟨c, hc1, hS⟩ := exists_siegelConst K
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = (2 * C₀ * c) ^ (2 * m + 6 * m * (m * s + 1)) := ⟨_, rfl⟩
  have hC₂pos : 1 ≤ C₂ := by
    rw [hC₂]
    exact Nat.one_le_pow _ _ (by positivity)
  have hmC : 1 ≤ m * C₀ := Nat.mul_pos hm hC₀
  refine ⟨m * C₀ * C₂ * (2 * C₀), fun u hu => ?_⟩
  obtain ⟨P, hP0, hdeg, hht, hvan, htail⟩ := pade_core_K c hS hm f C₀ hC₀ ha hden s hs u hu
  have hPb : PboundK m s C₀ c u ≤ C₂ ^ (s * u) := by
    rw [hC₂]
    exact PboundK_le m s C₀ c u hm hs hC₀ hc1 hu
  have hn0 : s * u ≠ 0 := (Nat.mul_pos hs hu).ne'
  have hCC : C₂ * (m * C₀) ≤ m * C₀ * C₂ * (2 * C₀) := by
    rw [mul_comm C₂ (m * C₀)]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hGC : 2 * C₀ ≤ m * C₀ * C₂ * (2 * C₀) :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos hmC hC₂pos)
  have hC₂C : C₂ ≤ m * C₀ * C₂ * (2 * C₀) :=
    (Nat.le_mul_of_pos_right C₂ hmC).trans hCC
  refine ⟨P, hP0, hdeg, fun j l => (hht j l).trans ?_, hvan, fun ν => (htail ν).trans ?_⟩
  · have h1 : ((PboundK m s C₀ c u : ℕ) : ℝ) ≤ ((m * C₀ * C₂ * (2 * C₀) : ℕ) : ℝ) ^ (s * u) := by
      exact_mod_cast hPb.trans (Nat.pow_le_pow_left hC₂C _)
    exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  · have h2 : m * 2 ^ ν * PboundK m s C₀ c u * C₀ ^ (ν + 1) ≤
        (m * C₀ * C₂ * (2 * C₀)) ^ (s * u + ν) :=
      calc m * 2 ^ ν * PboundK m s C₀ c u * C₀ ^ (ν + 1)
          = PboundK m s C₀ c u * (m * C₀) * (2 * C₀) ^ ν := by
            rw [mul_pow, pow_succ]
            ring
        _ ≤ C₂ ^ (s * u) * (m * C₀) ^ (s * u) * (m * C₀ * C₂ * (2 * C₀)) ^ ν :=
            Nat.mul_le_mul (Nat.mul_le_mul hPb (Nat.le_self_pow hn0 _))
              (Nat.pow_le_pow_left hGC ν)
        _ = (C₂ * (m * C₀)) ^ (s * u) * (m * C₀ * C₂ * (2 * C₀)) ^ ν := by ring
        _ ≤ (m * C₀ * C₂ * (2 * C₀)) ^ (s * u) * (m * C₀ * C₂ * (2 * C₀)) ^ ν :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hCC _)
        _ = (m * C₀ * C₂ * (2 * C₀)) ^ (s * u + ν) := (pow_add _ _ _).symm
    have h3 : ((m * 2 ^ ν * PboundK m s C₀ c u * C₀ ^ (ν + 1) : ℕ) : ℝ) ≤
        ((m * C₀ * C₂ * (2 * C₀) : ℕ) : ℝ) ^ (s * u + ν) := by exact_mod_cast h2
    have hν0 : (0 : ℝ) < (ν.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos ν
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)) hν0.le

/- ### Controls -/

/-- Positive control: a rational strict `E`-function datum transfers to every number field. The
series `∑ X^k / fact(k)` is a strict `E`-function over `K`. -/
theorem isEFunK_exp : IsEFunK (PowerSeries.exp K) := by
  refine ⟨1, fun n => ⟨1, one_pos, by simp, fun k _ => ?_⟩⟩
  have hk : (k.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have h1 : ((1 : ℕ) : K) * ((k.factorial : K) * PowerSeries.coeff k (PowerSeries.exp K)) = 1 := by
    rw [PowerSeries.coeff_exp]
    simp [hk]
  rw [h1]
  refine ⟨isIntegral_one, ?_⟩
  have : house (1 : K) = 1 := by
    have h := house_intCast (K := K) 1
    simpa using h
  rw [this]
  simp

/-- True negative: `∑ X^k` (coefficients `fact(k)` in the `E`-normalisation) is not a strict
`E`-function over any number field. -/
theorem o3_not_isEFunK_geometric :
    ¬ IsEFunK (PowerSeries.mk fun _ : ℕ => (1 : K)) := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (C : ℝ) ^ (n + 1) < (n.factorial : ℝ) := by
    have h := FloorSemiring.tendsto_pow_div_factorial_atTop (C : ℝ)
    obtain ⟨N, hN⟩ :=
      (h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (C + 1) by positivity))).exists
    refine ⟨N, ?_⟩
    have hf : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
    rw [div_lt_iff₀ hf] at hN
    have h1 : (C : ℝ) ^ N * (C + 1) < N.factorial := by
      have h2 := mul_lt_mul_of_pos_right hN (show (0 : ℝ) < C + 1 by positivity)
      have h3 : 1 / ((C : ℝ) + 1) * N.factorial * (C + 1) = N.factorial := by field_simp
      rwa [h3] at h2
    calc (C : ℝ) ^ (N + 1) = (C : ℝ) ^ N * C := pow_succ _ _
      _ ≤ (C : ℝ) ^ N * (C + 1) := by gcongr; linarith
      _ < N.factorial := h1
  obtain ⟨d, hd0, -, hz⟩ := hC n
  obtain ⟨-, hz2⟩ := hz n le_rfl
  rw [PowerSeries.coeff_mk, mul_one, ← Nat.cast_mul, house_natCast'] at hz2
  have h1 : (n.factorial : ℝ) ≤ ((d * n.factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_left _ hd0
  linarith

end

end PiTower.Staging.W35P1NfSiegelAndPade
