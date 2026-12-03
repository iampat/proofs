import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.Cast.Order
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

/-
Wave 30 leaves B1 and B6 for Strike 4A (Ball-Rivoal 2000/2001):
closure properties of `LcmBdd` under `1`, `*`, `^`, and `∏`, together with
integrality and binomial bounds for constant and shifted block Lagrange
interpolation numerators over `0, 1, ..., n`.
-/

namespace PiTower.Round8BallRivoalLcmBddAndLagrangeCoeffs

open Finset

/-- A power series over `ℚ` whose `m`-th coefficient has denominator dividing `d^m` and absolute
value at most `M (m + 1)^e`. -/
def LcmBdd (d : ℕ) (M : ℝ) (e : ℕ) (f : PowerSeries ℚ) : Prop :=
  ∀ m : ℕ, (∃ z : ℤ, (d : ℚ) ^ m * PowerSeries.coeff m f = z) ∧
    |((PowerSeries.coeff m f : ℚ) : ℝ)| ≤ M * ((m : ℝ) + 1) ^ e

/-- The constant power series `1` satisfies `LcmBdd d 1 0 1` for every base `d`. -/
theorem lcmBdd_one (d : ℕ) : LcmBdd d 1 0 (1 : PowerSeries ℚ) := by
  intro m
  rw [PowerSeries.coeff_one]
  split_ifs with hm
  · subst hm
    refine ⟨⟨1, by simp⟩, by norm_num⟩
  · refine ⟨⟨0, by simp⟩, by norm_num⟩

/-- Cauchy product closure for `LcmBdd`: multiplying two bounded-denominator series multiplies
their constant factors and adds `1` to the sum of their polynomial growth exponents. -/
theorem lcmBdd_mul {d : ℕ} {M₁ M₂ : ℝ} {e₁ e₂ : ℕ} {f g : PowerSeries ℚ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hf : LcmBdd d M₁ e₁ f) (hg : LcmBdd d M₂ e₂ g) :
    LcmBdd d (M₁ * M₂) (e₁ + e₂ + 1) (f * g) := by
  intro m
  constructor
  · choose zf hzf using fun i => (hf i).1
    choose zg hzg using fun i => (hg i).1
    refine ⟨∑ p ∈ antidiagonal m, zf p.1 * zg p.2, ?_⟩
    rw [PowerSeries.coeff_mul, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' : p.1 + p.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [← hzf, ← hzg, ← hp', pow_add]
    ring
  · rw [PowerSeries.coeff_mul]
    push_cast
    calc |∑ p ∈ antidiagonal m, ((PowerSeries.coeff p.1 f : ℚ) : ℝ) * ((PowerSeries.coeff p.2 g : ℚ) : ℝ)|
        ≤ ∑ p ∈ antidiagonal m,
            |((PowerSeries.coeff p.1 f : ℚ) : ℝ) * ((PowerSeries.coeff p.2 g : ℚ) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ antidiagonal m, (M₁ * ((m : ℝ) + 1) ^ e₁) * (M₂ * ((m : ℝ) + 1) ^ e₂) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp' : p.1 + p.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          have h1 : ((p.1 : ℝ) + 1) ≤ (m : ℝ) + 1 := by
            have hle1 : p.1 ≤ m := hp' ▸ Nat.le_add_right p.1 p.2
            exact_mod_cast Nat.succ_le_succ hle1
          have h2 : ((p.2 : ℝ) + 1) ≤ (m : ℝ) + 1 := by
            have hle2 : p.2 ≤ m := hp' ▸ Nat.le_add_left p.2 p.1
            exact_mod_cast Nat.succ_le_succ hle2
          rw [abs_mul]
          refine mul_le_mul ((hf p.1).2.trans ?_) ((hg p.2).2.trans ?_) (abs_nonneg _) (by positivity)
          · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 _) hM₁
          · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 _) hM₂
      _ = M₁ * M₂ * ((m : ℝ) + 1) ^ (e₁ + e₂ + 1) := by
          rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
          push_cast
          ring

/-- Power closure for `LcmBdd` when the base series has polynomial growth exponent `0`. -/
theorem lcmBdd_pow {d : ℕ} {M : ℝ} {f : PowerSeries ℚ} (hM : 0 ≤ M) (hf : LcmBdd d M 0 f)
    (N : ℕ) : LcmBdd d (M ^ N) N (f ^ N) := by
  induction N with
  | zero =>
    simpa using lcmBdd_one d
  | succ N ih =>
    rw [pow_succ, pow_succ]
    simpa using lcmBdd_mul (pow_nonneg hM N) hM ih hf

/-- Finite product closure for `LcmBdd` over a `Finset` when each factor has exponent `0`. -/
theorem lcmBdd_prod {ι : Type*} (s : Finset ι) {d : ℕ} (M : ι → ℝ) (f : ι → PowerSeries ℚ)
    (hM : ∀ i ∈ s, 0 ≤ M i) (hf : ∀ i ∈ s, LcmBdd d (M i) 0 (f i)) :
    LcmBdd d (∏ i ∈ s, M i) s.card (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using lcmBdd_one d
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hMa : 0 ≤ M a := hM a (Finset.mem_insert_self a s)
    have hMs : 0 ≤ ∏ i ∈ s, M i :=
      Finset.prod_nonneg fun i hi => hM i (Finset.mem_insert_of_mem hi)
    have hfa : LcmBdd d (M a) 0 (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : LcmBdd d (∏ i ∈ s, M i) s.card (∏ i ∈ s, f i) :=
      ih (fun i hi => hM i (Finset.mem_insert_of_mem hi))
         (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hmul := lcmBdd_mul hMa hMs hfa hfs
    simpa [zero_add] using hmul

private lemma choose_le_two_pow (m k : ℕ) : m.choose k ≤ 2 ^ m := by
  by_cases hk : k < m + 1
  · rw [← Nat.sum_range_choose m]
    exact Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr hk)
  · have hgt : m < k := Nat.lt_of_succ_le (Nat.not_lt.mp hk)
    rw [Nat.choose_eq_zero_of_lt hgt]
    exact Nat.zero_le _

private lemma prod_asc_mul_factorial (m a : ℕ) :
    (∏ i ∈ Finset.range m, ((a + 1 + i : ℕ) : ℚ)) * (a.factorial : ℚ) =
      ((a + m).factorial : ℚ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, mul_right_comm, ih]
    have h1 : a + (m + 1) = (a + m) + 1 := (Nat.add_assoc a m 1).symm
    have h2 : a + 1 + m = a + m + 1 := Nat.add_right_comm a 1 m
    rw [h1, h2, Nat.factorial_succ]
    push_cast
    ring

private lemma prod_asc_eq_choose_mul_factorial (m a : ℕ) :
    (∏ i ∈ Finset.range m, ((a + 1 + i : ℕ) : ℚ)) =
      (((a + m).choose m : ℕ) : ℚ) * (m.factorial : ℚ) := by
  have hfac : (a.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
  apply mul_right_cancel₀ hfac
  rw [prod_asc_mul_factorial]
  have hchoose := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left m a)
  have hsub : a + m - m = a := Nat.add_sub_cancel a m
  rw [hsub] at hchoose
  have hchooseQ : (((a + m).choose m : ℕ) : ℚ) * (m.factorial : ℚ) * (a.factorial : ℚ) =
      ((a + m).factorial : ℚ) := by exact_mod_cast hchoose
  linarith

private lemma prod_range_sub_self (j : ℕ) :
    (∏ i ∈ Finset.range j, ((i : ℚ) - j)) = (-1 : ℚ) ^ j * (j.factorial : ℚ) := by
  rw [← Finset.prod_range_reflect]
  have hcongr :
      (∏ i ∈ Finset.range j, (((j - 1 - i : ℕ) : ℚ) - j)) =
        ∏ i ∈ Finset.range j, ((-1 : ℚ) * ((0 + 1 + i : ℕ) : ℚ)) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi' : i < j := Finset.mem_range.mp hi
    have hsub : j - 1 - i = j - (i + 1) := Nat.sub_sub j 1 i ▸ by rw [Nat.add_comm 1 i]
    rw [hsub, Nat.cast_sub hi']
    push_cast
    ring
  rw [hcongr, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have h0 := prod_asc_mul_factorial j 0
  simp only [Nat.factorial_zero, Nat.cast_one, mul_one, zero_add] at h0
  simp only [zero_add, h0]

private lemma prod_erase_sub (n j : ℕ) (hj : j ≤ n) :
    (∏ i ∈ (Finset.range (n + 1)).erase j, ((i : ℚ) - j)) =
      (-1 : ℚ) ^ j * (j.factorial : ℚ) * ((n - j).factorial : ℚ) := by
  induction n with
  | zero =>
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst hj0
    simp
  | succ n ih =>
    rcases Nat.of_le_succ hj with hle | rfl
    · have hne : n + 1 ≠ j := Nat.ne_of_gt (Nat.lt_succ_of_le hle)
      have hset : (Finset.range (n + 2)).erase j =
          insert (n + 1) ((Finset.range (n + 1)).erase j) := by
        rw [Finset.range_add_one, Finset.erase_insert_of_ne hne]
      have hnotin : n + 1 ∉ (Finset.range (n + 1)).erase j := by
        intro hmem
        exact Nat.lt_irrefl (n + 1) (Finset.mem_range.mp (Finset.mem_of_mem_erase hmem))
      rw [hset, Finset.prod_insert hnotin, ih hle]
      have hsub : n + 1 - j = (n - j) + 1 := Nat.succ_sub hle
      rw [hsub, Nat.factorial_succ, ← Nat.cast_sub (Nat.le_succ_of_le hle), hsub]
      push_cast
      ring
    · have hset : (Finset.range (n + 2)).erase (n + 1) = Finset.range (n + 1) := by
        rw [Finset.range_add_one, Finset.erase_insert (Finset.notMem_range_self)]
      rw [hset, prod_range_sub_self]
      simp

private lemma prod_icc_eq_prod_range (n : ℕ) (k : ℤ) :
    (∏ i ∈ Finset.Icc 1 n, ((k : ℚ) + (i : ℚ))) =
      ∏ i ∈ Finset.range n, ((k : ℚ) + ((i + 1 : ℕ) : ℚ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
    rw [Finset.prod_Icc_succ_top h1, ih, Finset.prod_range_succ]

private lemma prod_range_int_add_succ (n : ℕ) (k : ℤ) :
    ∃ q : ℤ, (∏ i ∈ Finset.range n, ((k : ℚ) + ((i + 1 : ℕ) : ℚ))) =
        (q : ℚ) * (n.factorial : ℚ) ∧
      |(q : ℝ)| ≤ (2 : ℝ) ^ (k.natAbs + n) := by
  by_cases hk0 : 0 ≤ k
  · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
    refine ⟨((a + n).choose n : ℤ), ?_, ?_⟩
    · have hcongr : (∏ i ∈ Finset.range n, (((a : ℤ) : ℚ) + ((i + 1 : ℕ) : ℚ))) =
          ∏ i ∈ Finset.range n, ((a + 1 + i : ℕ) : ℚ) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        push_cast
        ring
      rw [hcongr, prod_asc_eq_choose_mul_factorial]
      push_cast
      ring
    · push_cast
      rw [abs_of_nonneg (Nat.cast_nonneg _), Int.natAbs_natCast]
      exact_mod_cast choose_le_two_pow (a + n) n
  · by_cases hkn : k + (n : ℤ) < 0
    · have ha_nonneg : 0 ≤ -k - (n : ℤ) - 1 := by linarith [hkn]
      obtain ⟨a, hka⟩ := Int.eq_ofNat_of_zero_le ha_nonneg
      have hk_eq : k = -(a : ℤ) - (n : ℤ) - 1 := by linarith [hka]
      have hnatAbs : a + n + 1 = k.natAbs := by
        rw [hk_eq]
        have hneg : -(a : ℤ) - (n : ℤ) - 1 = -((a + n + 1 : ℕ) : ℤ) := by
          push_cast
          ring
        rw [hneg, Int.natAbs_neg, Int.natAbs_natCast]
      refine ⟨(-1 : ℤ) ^ n * ((a + n).choose n : ℤ), ?_, ?_⟩
      · rw [← Finset.prod_range_reflect]
        have hcongr : (∏ i ∈ Finset.range n, ((k : ℚ) + ((n - 1 - i + 1 : ℕ) : ℚ))) =
            ∏ i ∈ Finset.range n, ((-1 : ℚ) * ((a + 1 + i : ℕ) : ℚ)) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hi' : i < n := Finset.mem_range.mp hi
          have hsub : n - 1 - i + 1 = n - i := by
            rw [Nat.sub_right_comm n 1 i]
            exact Nat.sub_add_cancel (Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hi'))
          rw [hsub, Nat.cast_sub (le_of_lt hi'), hk_eq]
          push_cast
          ring
        rw [hcongr, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
          prod_asc_eq_choose_mul_factorial]
        push_cast
        ring
      · push_cast
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (Nat.cast_nonneg _)]
        have hle_exp : a + n ≤ k.natAbs + n := by
          rw [← hnatAbs]
          exact le_trans (Nat.le_succ (a + n)) (Nat.le_add_right (a + n + 1) n)
        calc ((a + n).choose n : ℝ)
            ≤ (2 : ℝ) ^ (a + n) := by exact_mod_cast choose_le_two_pow (a + n) n
          _ ≤ (2 : ℝ) ^ (k.natAbs + n) :=
            pow_le_pow_right₀ (by norm_num) hle_exp
    · refine ⟨0, ?_, by simp⟩
      have hk_lt : k < 0 := lt_of_not_ge hk0
      have hkn_ge : 0 ≤ k + (n : ℤ) := le_of_not_gt hkn
      have hi0_nonneg : 0 ≤ -k - 1 := by linarith [hk_lt]
      obtain ⟨i₀, hi0_eq⟩ := Int.eq_ofNat_of_zero_le hi0_nonneg
      have hk_eq : k = -(i₀ : ℤ) - 1 := by linarith [hi0_eq]
      have hi0_lt : i₀ < n := by
        have : (i₀ : ℤ) < (n : ℤ) := by linarith [hk_eq, hkn_ge]
        exact Int.lt_of_ofNat_lt_ofNat this
      have hzero : (∏ i ∈ Finset.range n, ((k : ℚ) + ((i + 1 : ℕ) : ℚ))) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_range.mpr hi0_lt) ?_
        rw [hk_eq]
        push_cast
        ring
      rw [hzero]
      simp

/-- Constant Lagrange denominator identity: `n.factorial` is an integer multiple `b` of the
Lagrange nodal product `∏_{i ≠ j} (i - j)` with `|b| = n.choose j`. -/
theorem const_lagrange_coeff (n j : ℕ) (hj : j ≤ n) :
    ∃ b : ℤ, (n.factorial : ℚ) = b * ∏ i ∈ (Finset.range (n + 1)).erase j, ((i : ℚ) - j) ∧
      |(b : ℝ)| = (n.choose j : ℝ) := by
  refine ⟨(-1 : ℤ) ^ j * (n.choose j : ℤ), ?_, ?_⟩
  · rw [prod_erase_sub n j hj]
    have hchoose := Nat.choose_mul_factorial_mul_factorial hj
    have hchooseQ : ((n.choose j : ℕ) : ℚ) * (j.factorial : ℚ) * ((n - j).factorial : ℚ) =
        (n.factorial : ℚ) := by exact_mod_cast hchoose
    have hsign : (-1 : ℚ) ^ j * (-1 : ℚ) ^ j = 1 := by
      rw [← mul_pow]
      norm_num
    push_cast
    calc (n.factorial : ℚ)
        = (-1 : ℚ) ^ j * (-1 : ℚ) ^ j *
            (((n.choose j : ℕ) : ℚ) * (j.factorial : ℚ) * ((n - j).factorial : ℚ)) := by
          rw [hsign, one_mul, hchooseQ]
      _ = (-1 : ℚ) ^ j * (n.choose j : ℚ) *
            ((-1 : ℚ) ^ j * (j.factorial : ℚ) * ((n - j).factorial : ℚ)) := by ring
  · push_cast
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg (n.choose j))]

/-- Shifted block Lagrange coefficient bound: the product of `n` consecutive shifted terms
`(c - j + i)` for `i ∈ [1, n]` is an integer multiple `b` of the Lagrange nodal product
`∏_{i ≠ j} (i - j)` with `|b| ≤ (n.choose j) * 2 ^ (c.natAbs + 2 * n)`. -/
theorem block_lagrange_coeff (n : ℕ) (c : ℤ) (j : ℕ) (hj : j ≤ n) :
    ∃ b : ℤ, (∏ i ∈ Finset.Icc 1 n, ((c : ℚ) - j + i)) =
        b * ∏ i ∈ (Finset.range (n + 1)).erase j, ((i : ℚ) - j) ∧
      |(b : ℝ)| ≤ (n.choose j : ℝ) * 2 ^ (c.natAbs + 2 * n) := by
  obtain ⟨b₀, hb₀_eq, hb₀_abs⟩ := const_lagrange_coeff n j hj
  obtain ⟨q, hq_eq, hq_abs⟩ := prod_range_int_add_succ n (c - (j : ℤ))
  refine ⟨q * b₀, ?_, ?_⟩
  · have hcongr : (∏ i ∈ Finset.Icc 1 n, ((c : ℚ) - j + i)) =
        ∏ i ∈ Finset.Icc 1 n, (((c - (j : ℤ) : ℤ) : ℚ) + (i : ℚ)) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      push_cast
      ring
    rw [hcongr, prod_icc_eq_prod_range, hq_eq, hb₀_eq]
    push_cast
    ring
  · push_cast
    rw [abs_mul, hb₀_abs, mul_comm |(q : ℝ)|]
    refine mul_le_mul_of_nonneg_left (hq_abs.trans ?_) (Nat.cast_nonneg _)
    refine pow_le_pow_right₀ (by norm_num) ?_
    have hnatAbs : (c - (j : ℤ)).natAbs ≤ c.natAbs + j := by
      simpa using Int.natAbs_sub_le c (j : ℤ)
    calc (c - (j : ℤ)).natAbs + n
        ≤ (c.natAbs + j) + n := Nat.add_le_add_right hnatAbs n
      _ ≤ (c.natAbs + n) + n := Nat.add_le_add_right (Nat.add_le_add_left hj c.natAbs) n
      _ = c.natAbs + 2 * n := by ring

/-- O3 hypothesis-necessity witness: the `+ 1` exponent increment in `lcmBdd_mul` cannot be
dropped, because `f = ∑ X^m` satisfies `LcmBdd 1 1 0 f` whereas `f * f` fails `LcmBdd 1 1 0 (f * f)`
at `m = 1` where the coefficient is `2`. -/
theorem o3_lcmBdd_mul_needs_exponent_increase :
    let f : PowerSeries ℚ := PowerSeries.mk (fun _ => (1 : ℚ))
    LcmBdd 1 1 0 f ∧ ¬ LcmBdd 1 1 0 (f * f) := by
  dsimp only
  constructor
  · intro m
    rw [PowerSeries.coeff_mk]
    refine ⟨⟨1, by simp⟩, by norm_num⟩
  · intro h
    have h1 := (h 1).2
    have hcoeff : PowerSeries.coeff 1
        (PowerSeries.mk (fun _ => (1 : ℚ)) * PowerSeries.mk (fun _ => (1 : ℚ))) = 2 := by
      rw [PowerSeries.coeff_mul]
      have hant : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := rfl
      rw [hant]
      simp [PowerSeries.coeff_mk]
    rw [hcoeff] at h1
    norm_num at h1

end PiTower.Round8BallRivoalLcmBddAndLagrangeCoeffs
