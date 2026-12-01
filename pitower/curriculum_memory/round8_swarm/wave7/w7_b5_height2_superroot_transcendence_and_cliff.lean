import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Data.Nat.GCD.Basic
import PiTower.Verified.Defs
import PiTower.Verified.FrozenRound4
import PiTower.Verified.GelfondSchneider
import PiTower.Verified.GelfondSchneiderCorollaries
import PiTower.Verified.MoonshotSuperRootDichotomyAndBounds
import PiTower.Verified.RationalTowerBarrier

/-!
# Complete Height-2 Super-Root Transcendence Classification & Height 2 → 3 → 4 Arithmetic Cliff
(`PiTower.Staging.W7B5Height2SuperRootTranscendence`)

Round 8 Wave 7 (Track B micro-worker W7-B5).

Formalizes **unconditionally in Lean 4** (zero `sorry`, standard axioms
`{propext, Classical.choice, Quot.sound}` only):

1. **Part 1 — Complete Transcendence Classification of ALL Height-2 Super-Roots (`∀ N ≥ 2`):**
   - Existence and uniqueness of `superRoot2 N > 1` with `(superRoot2 N) ^ (superRoot2 N) = N`
     for every `N ≥ 2` via `PiTower.MoonshotSuperRootDichotomyAndBounds.existsUnique_superRoot`
     (Intermediate Value Theorem + strict monotonicity on `[1, ∞)`).
   - `height2_rat_eq_nat_imp_nat`: any rational `r > 1` satisfying `r ^ r = N` is an integer
     `k ≥ 2` with `k ^ k = N`, via coprimality (`b ^ a ∣ a ^ a`).
   - `height2_superRoot_transcendental_or_nat`: for every real `x > 1` and `N ≥ 2` with
     `x ^ x = N`, either `Transcendental ℚ x` or `∃ k ≥ 2, x = k ∧ k ^ k = N`
     (combining the rational coprimality reduction with Gelfond–Schneider `gelfond_schneider_real`).
   - `height2_superRoot_transcendental_iff` and `transcendental_superRoot2_iff`:
     `Transcendental ℚ x ↔ ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ k = N`.
   - Concrete specializations: `transcendental_s2`, `transcendental_s3`, `transcendental_s10`,
     and `transcendental_s36` (unifying W6-A1's `r₀`), plus `superRoot2` variants.

2. **Part 2 — Exact Height-2 Rational-Approximation to 2-Logarithm-Form Bridge (LMN Interface):**
   - `height2_log_residual_eq_two_log_form`: exact identity
     `Real.log ((a / b) ^ (a / b)) - Real.log N = (a * Real.log (a / b) - b * Real.log N) / b`.
   - `height2_approx_iff_two_log_form`: two-sided Mean Value Theorem equivalence on `[1, x + 1]`
     with explicit positive constants `c₁ = 1` and `c₂ = Real.log (x + 1) + 1` (and `c₂ = Real.log 2 + 1`
     on `[1, 2]` for `N = 2`).
   - `height2_int_power_gap` & `height2_naive_liouville_lower_bound`: unconditional elementary
     positive lower bound on `|superRoot2 N - a / b|` whenever `¬ ∃ k ≥ 2, k ^ k = N`.

3. **Part 3 — Exact Height 2 → 3 → 4 Arithmetic Cliff & O3 Positive Controls:**
   - Height 2 (`s_N`): irrationality AND transcendence both unconditional (`↔ ¬ ∃ k ≥ 2, k ^ k = N`).
   - Height 3 (`u_N`): irrationality unconditional (`↔ ¬ ∃ k ≥ 2, k ^ (k ^ k) = N`), while
     algebraic irrational `u_N` forces `u_N ^ u_N` transcendental (`u_N ^ (transcendental) = N`),
     escaping Gelfond–Schneider and hitting the Lock-1 barrier (`lock1_superRoot3_transcendence_barrier_uniform`).
   - Height 4 (`t_N`): even rationality `r = t_N` hits `r ^ (transcendental) = N` via `t1_1b` and
     the Lock-1 rank `n = 3` exponential-field barrier (`PiTower.RationalTowerBarrier.r4_1b`).
   - O3 Positive Controls: `superRoot2 4 = 2` and `superRoot2 27 = 3` (rational algebraic witnesses
     for sharpness of `¬ ∃ k ≥ 2, k ^ k = N`).
-/

namespace PiTower.Staging.W7B5Height2SuperRootTranscendence

open PiTower.MoonshotSuperRootDichotomyAndBounds

/-! ## Section 1: Existence, Uniqueness & Transcendence Classification of Height-2 Super-Roots -/

/-- Strict monotonicity of `x ↦ x ^ x` on `[1, ∞)`. -/
theorem rpow_self_strictMonoOn_Ici_one :
    StrictMonoOn (fun x : ℝ => x ^ x) (Set.Ici 1) := by
  have hmono := tetration_strictMonoOn_Ici_one 2 (by decide)
  intro x hx y hy hxy
  simpa only [PiTower.tetration_two] using hmono hx hy hxy

/-- Continuity of `x ↦ x ^ x` on `[1, ∞)`. -/
theorem rpow_self_continuousOn_Ici_one :
    ContinuousOn (fun x : ℝ => x ^ x) (Set.Ici 1) := by
  have hcont := (continuousOn_tetration_Ioi_zero 2).mono (Set.Ici_subset_Ioi.mpr zero_lt_one)
  simpa only [PiTower.tetration_two] using hcont

/-- Existence and uniqueness of a real height-2 super-root `x > 1` with `x ^ x = y` for every `y > 1`
(via IVT and strict monotonicity on `[1, ∞)`). -/
theorem existsUnique_height2_superRoot {y : ℝ} (hy : 1 < y) :
    ∃! x : ℝ, 1 < x ∧ x ^ x = y := by
  simpa only [PiTower.tetration_two] using existsUnique_superRoot (h := 2) (by decide) hy

/-- The unique real height-2 super-root `superRoot2 N > 1` satisfying `x ^ x = N` for `N ≥ 2`
(and `1` for `N < 2`). -/
noncomputable def superRoot2 (N : ℕ) : ℝ :=
  if h : 2 ≤ N then
    Classical.choose
      (existsUnique_height2_superRoot (y := (N : ℝ)) (by exact_mod_cast (show 1 < N by omega))).exists
  else 1

/-- Specification of `superRoot2 N` for `N ≥ 2`: `1 < superRoot2 N` and
`(superRoot2 N) ^ (superRoot2 N) = N`. -/
theorem superRoot2_spec {N : ℕ} (hN : 2 ≤ N) :
    1 < superRoot2 N ∧ (superRoot2 N) ^ (superRoot2 N) = (N : ℝ) := by
  simp only [superRoot2, hN, ↓reduceDIte]
  exact Classical.choose_spec
    (existsUnique_height2_superRoot (y := (N : ℝ)) (by exact_mod_cast (show 1 < N by omega))).exists

/-- Uniqueness of `superRoot2 N` on `(1, ∞)` for `N ≥ 2`. -/
theorem superRoot2_unique {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : 1 < x)
    (hxeq : x ^ x = (N : ℝ)) : x = superRoot2 N := by
  obtain ⟨hs1, hseq⟩ := superRoot2_spec hN
  exact rpow_self_strictMonoOn_Ici_one.injOn hx.le hs1.le (hxeq.trans hseq.symm)

/-- Order characterization for `superRoot2 N`: for `a ≥ 1`, `a < superRoot2 N ↔ a ^ a < N`. -/
theorem lt_superRoot2_iff {N : ℕ} (hN : 2 ≤ N) {a : ℝ} (ha : 1 ≤ a) :
    a < superRoot2 N ↔ a ^ a < (N : ℝ) := by
  obtain ⟨hs1, hseq⟩ := superRoot2_spec hN
  constructor
  · intro h
    rw [← hseq]
    exact rpow_self_strictMonoOn_Ici_one ha hs1.le h
  · intro h
    by_contra hle
    push Not at hle
    have hge : (N : ℝ) ≤ a ^ a := by
      rw [← hseq]
      exact rpow_self_strictMonoOn_Ici_one.monotoneOn hs1.le ha hle
    linarith

/-- Order characterization for `superRoot2 N`: for `a ≥ 1`, `superRoot2 N < a ↔ N < a ^ a`. -/
theorem superRoot2_lt_iff {N : ℕ} (hN : 2 ≤ N) {a : ℝ} (ha : 1 ≤ a) :
    superRoot2 N < a ↔ (N : ℝ) < a ^ a := by
  obtain ⟨hs1, hseq⟩ := superRoot2_spec hN
  constructor
  · intro h
    rw [← hseq]
    exact rpow_self_strictMonoOn_Ici_one hs1.le ha h
  · intro h
    by_contra hle
    push Not at hle
    have hge : a ^ a ≤ (N : ℝ) := by
      rw [← hseq]
      exact rpow_self_strictMonoOn_Ici_one.monotoneOn ha hs1.le hle
    linarith

/-- For every `N ≥ 2`, `superRoot2 N < N` (since `N < N ^ N`). -/
theorem superRoot2_lt_self {N : ℕ} (hN : 2 ≤ N) : superRoot2 N < (N : ℝ) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  rw [superRoot2_lt_iff hN hN1]
  have hlt_nat : N < N ^ N := by
    calc N < N * N := lt_mul_of_one_lt_right (by omega) (by omega)
      _ = N ^ 2 := (pow_two N).symm
      _ ≤ N ^ N := Nat.pow_le_pow_right (by omega) hN
  have hpow : (N : ℝ) ^ (N : ℝ) = ((N ^ N : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, Nat.cast_pow]
  rw [hpow]
  exact_mod_cast hlt_nat

/-- Elementary rational height-2 classification: any rational `r > 1` with `r ^ r = N` (`N ≥ 2`)
must be a natural number `k ≥ 2` with `k ^ k = N` (by coprimality of reduced `a / b`). -/
theorem height2_rat_eq_nat_imp_nat {r : ℚ} (hr : 1 < r) {N : ℕ} (_hN : 2 ≤ N)
    (heq : (r : ℝ) ^ (r : ℝ) = (N : ℝ)) :
    ∃ k : ℕ, 2 ≤ k ∧ (r : ℝ) = (k : ℝ) ∧ k ^ k = N := by
  have hr_pos : 0 < r := lt_trans zero_lt_one hr
  have hnum_pos : (0 : ℤ) < r.num := Rat.num_pos.mpr hr_pos
  let a : ℕ := r.num.toNat
  let b : ℕ := r.den
  have ha_pos : 0 < a := by omega
  have hb_pos : 0 < b := r.pos
  have hcop_ab : Nat.Coprime a b := by
    have h1 : Nat.Coprime r.num.natAbs r.den := r.reduced
    have h2 : r.num.natAbs = a := by
      have := Int.natAbs_of_nonneg hnum_pos.le
      omega
    rwa [h2] at h1
  have hr_cast : (r : ℝ) = (a : ℝ) / (b : ℝ) := by
    rw [Rat.cast_def]
    have : (r.num : ℝ) = (a : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg hnum_pos.le).symm
    rw [this]
  have h1 : ((a : ℝ) / (b : ℝ)) ^ ((a : ℝ) / (b : ℝ)) = (N : ℝ) := by
    rw [← hr_cast, heq]
  have hpow_R : ((a : ℝ) / (b : ℝ)) ^ a = (N : ℝ) ^ b := by
    have h2 := congrArg (fun x : ℝ => x ^ b) h1
    rw [← Real.rpow_natCast (((a : ℝ) / (b : ℝ)) ^ ((a : ℝ) / (b : ℝ))) b,
      ← Real.rpow_mul (by positivity)] at h2
    rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hb_pos.ne'), Real.rpow_natCast] at h2
    exact h2
  have hcross_R : (a : ℝ) ^ a = (N : ℝ) ^ b * (b : ℝ) ^ a := by
    rw [div_pow] at hpow_R
    have hba_ne : (b : ℝ) ^ a ≠ 0 := pow_ne_zero a (Nat.cast_ne_zero.mpr hb_pos.ne')
    exact (div_eq_iff hba_ne).mp hpow_R
  have hcross_N : a ^ a = N ^ b * b ^ a := by exact_mod_cast hcross_R
  have hdvd : b ^ a ∣ a ^ a := ⟨N ^ b, by rw [hcross_N, mul_comm]⟩
  have hcop_ba_aa : Nat.Coprime (b ^ a) (a ^ a) := (hcop_ab.symm).pow a a
  have hba_eq_one : b ^ a = 1 := by
    have hgcd1 := hcop_ba_aa.gcd_eq_one
    have hgcd2 := Nat.gcd_eq_left hdvd
    rw [hgcd2] at hgcd1
    exact hgcd1
  have hb_eq_one : b = 1 := by
    by_contra hb_ne
    have hb_ge2 : 2 ≤ b := by omega
    have hba_ge2 : 2 ≤ b ^ a := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha_pos
        _ ≤ b ^ a := Nat.pow_le_pow_left hb_ge2 a
    omega
  have hr_eq_a : (r : ℝ) = (a : ℝ) := by
    rw [hr_cast, hb_eq_one]
    simp
  have ha_pow_N : a ^ a = N := by
    rw [hb_eq_one, pow_one, one_pow, mul_one] at hcross_N
    exact hcross_N
  have ha_ge2 : 2 ≤ a := by
    have h1a : (1 : ℝ) < (a : ℝ) := by
      rw [← hr_eq_a]
      exact_mod_cast hr
    have : 1 < a := by exact_mod_cast h1a
    omega
  exact ⟨a, ha_ge2, hr_eq_a, ha_pow_N⟩

/-- **Complete Height-2 Transcendence Dichotomy (`∀ N ≥ 2`):**
For ANY real `x > 1` and ANY integer `N ≥ 2` satisfying `x ^ x = N`, unconditionally either
`Transcendental ℚ x` or `x` is a natural number `k ≥ 2` with `k ^ k = N`. -/
theorem height2_superRoot_transcendental_or_nat {x : ℝ} {N : ℕ} (hx : 1 < x) (hN : 2 ≤ N)
    (heq : x ^ x = (N : ℝ)) :
    Transcendental ℚ x ∨ ∃ k : ℕ, 2 ≤ k ∧ x = (k : ℝ) ∧ k ^ k = N := by
  by_cases hrat : ∃ r : ℚ, (r : ℝ) = x
  · rcases hrat with ⟨r, rfl⟩
    have hr1 : (1 : ℚ) < r := by exact_mod_cast hx
    exact Or.inr (height2_rat_eq_nat_imp_nat hr1 hN heq)
  · left
    intro halg
    have hirr : Irrational x := hrat
    have hgs := PiTower.gelfond_schneider_real x x (lt_trans zero_lt_one hx) hx.ne' halg halg hirr
    rw [heq] at hgs
    exact hgs (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (N : ℚ)))

/-- **Exact Height-2 Transcendence Classification (`iff`):**
For any real `x > 1` and `N ≥ 2` with `x ^ x = N`, `x` is transcendental over `ℚ` if and only if
`N` is not of the form `k ^ k` (`k ≥ 2`). -/
theorem height2_superRoot_transcendental_iff {x : ℝ} {N : ℕ} (hx : 1 < x) (hN : 2 ≤ N)
    (heq : x ^ x = (N : ℝ)) :
    Transcendental ℚ x ↔ ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ k = N := by
  constructor
  · rintro htr ⟨k, hk2, hkk⟩
    have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
    have hkeq : (k : ℝ) ^ (k : ℝ) = (N : ℝ) := by
      rw [Real.rpow_natCast, ← Nat.cast_pow, hkk]
    have hxk : x = (k : ℝ) :=
      rpow_self_strictMonoOn_Ici_one.injOn hx.le hk1.le (heq.trans hkeq.symm)
    rw [hxk] at htr
    exact htr (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (k : ℚ)))
  · intro hno
    rcases height2_superRoot_transcendental_or_nat hx hN heq with htr | ⟨k, hk2, _, hkk⟩
    · exact htr
    · exact absurd ⟨k, hk2, hkk⟩ hno

/-- Exact transcendence `iff` for `superRoot2 N` (`∀ N ≥ 2`). -/
theorem transcendental_superRoot2_iff {N : ℕ} (hN : 2 ≤ N) :
    Transcendental ℚ (superRoot2 N) ↔ ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ k = N := by
  obtain ⟨hs1, hseq⟩ := superRoot2_spec hN
  exact height2_superRoot_transcendental_iff hs1 hN hseq

/-- Auxiliary lemma: no `N ≤ 255` with `N ≠ 4` and `N ≠ 27` equals `k ^ k` (`k ≥ 2`). -/
lemma not_selfPow_of_le_255 {N : ℕ} (hN : N ≤ 255) (hne4 : N ≠ 4) (hne27 : N ≠ 27) :
    ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ k = N := by
  rintro ⟨k, hk2, heq⟩
  rcases eq_or_lt_of_le hk2 with rfl | hk3
  · norm_num at heq; exact hne4 heq.symm
  · rcases eq_or_lt_of_le (show 3 ≤ k by omega) with rfl | hk4
    · norm_num at heq; exact hne27 heq.symm
    · have hk4_le : 4 ≤ k := by omega
      have hge : 256 ≤ k ^ k := by
        calc 256 = 4 ^ 4 := by norm_num
          _ ≤ 4 ^ k := Nat.pow_le_pow_right (by decide) hk4_le
          _ ≤ k ^ k := Nat.pow_le_pow_left hk4_le k
      omega

/-- Unconditional transcendence of `s_2` (`x > 1`, `x ^ x = 2`). -/
theorem transcendental_s2 {x : ℝ} (hx : 1 < x) (heq : x ^ x = 2) :
    Transcendental ℚ x :=
  (height2_superRoot_transcendental_iff (N := 2) hx (by decide) (by exact_mod_cast heq)).mpr
    (not_selfPow_of_le_255 (by decide) (by decide) (by decide))

/-- Unconditional transcendence of `s_3` (`x > 1`, `x ^ x = 3`). -/
theorem transcendental_s3 {x : ℝ} (hx : 1 < x) (heq : x ^ x = 3) :
    Transcendental ℚ x :=
  (height2_superRoot_transcendental_iff (N := 3) hx (by decide) (by exact_mod_cast heq)).mpr
    (not_selfPow_of_le_255 (by decide) (by decide) (by decide))

/-- Unconditional transcendence of `s_10` (`x > 1`, `x ^ x = 10`). -/
theorem transcendental_s10 {x : ℝ} (hx : 1 < x) (heq : x ^ x = 10) :
    Transcendental ℚ x :=
  (height2_superRoot_transcendental_iff (N := 10) hx (by decide) (by exact_mod_cast heq)).mpr
    (not_selfPow_of_le_255 (by decide) (by decide) (by decide))

/-- Unconditional transcendence of `s_36` (`x > 1`, `x ^ x = 36`, unifying W6-A1's `r₀`). -/
theorem transcendental_s36 {x : ℝ} (hx : 1 < x) (heq : x ^ x = 36) :
    Transcendental ℚ x :=
  (height2_superRoot_transcendental_iff (N := 36) hx (by decide) (by exact_mod_cast heq)).mpr
    (not_selfPow_of_le_255 (by decide) (by decide) (by decide))

/-- Unconditional transcendence of `superRoot2 2`. -/
theorem transcendental_superRoot2_two : Transcendental ℚ (superRoot2 2) :=
  (transcendental_superRoot2_iff (by decide)).mpr
    (not_selfPow_of_le_255 (by decide) (by decide) (by decide))

/-- Unconditional transcendence of `superRoot2 3`. -/
theorem transcendental_superRoot2_three : Transcendental ℚ (superRoot2 3) :=
  (transcendental_superRoot2_iff (by decide)).mpr
    (not_selfPow_of_le_255 (by decide) (by decide) (by decide))

/-- Unconditional transcendence of `superRoot2 10`. -/
theorem transcendental_superRoot2_ten : Transcendental ℚ (superRoot2 10) :=
  (transcendental_superRoot2_iff (by decide)).mpr
    (not_selfPow_of_le_255 (by decide) (by decide) (by decide))

/-- Unconditional transcendence of `superRoot2 36`. -/
theorem transcendental_superRoot2_thirtySix : Transcendental ℚ (superRoot2 36) :=
  (transcendental_superRoot2_iff (by decide)).mpr
    (not_selfPow_of_le_255 (by decide) (by decide) (by decide))


/-! ## Section 2: Height-2 Rational-Approximation to 2-Logarithm-Form Bridge & Liouville Bound -/

/-- Exact height-2 residual identity linking `log (r ^ r) - log N` for `r = a / b > 1`
to the 2-logarithm linear form `a * log (a / b) - b * log N`. -/
theorem height2_log_residual_eq_two_log_form {N a b : ℕ} (hb : 1 ≤ b) (hab : b < a) :
    Real.log (((a : ℝ) / (b : ℝ)) ^ ((a : ℝ) / (b : ℝ))) - Real.log (N : ℝ) =
      ((a : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) - (b : ℝ) * Real.log (N : ℝ)) / (b : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hr_pos : (0 : ℝ) < (a : ℝ) / (b : ℝ) := div_pos ha_pos hb_pos
  rw [Real.log_rpow hr_pos]
  field_simp [hb_pos.ne']

/-- Exact logarithmic reformulation of the 2-logarithm form as a single logarithm of a
rational power ratio:
`a * log (a / b) - b * log N = log (a ^ a / (N ^ b * b ^ a))`. -/
theorem height2_two_log_form_eq_log_ratio {N a b : ℕ} (hN : 2 ≤ N) (hb : 1 ≤ b) (hab : b < a) :
    (a : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) - (b : ℝ) * Real.log (N : ℝ) =
      Real.log (((a : ℝ) ^ a) / ((N : ℝ) ^ b * (b : ℝ) ^ a)) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNum_ne : ((a : ℝ) ^ a) ≠ 0 := pow_ne_zero a ha_pos.ne'
  have hNb_ne : ((N : ℝ) ^ b) ≠ 0 := pow_ne_zero b hN_pos.ne'
  have hba_ne : ((b : ℝ) ^ a) ≠ 0 := pow_ne_zero a hb_pos.ne'
  have hDen_ne : ((N : ℝ) ^ b * (b : ℝ) ^ a) ≠ 0 := mul_ne_zero hNb_ne hba_ne
  rw [Real.log_div ha_pos.ne' hb_pos.ne', Real.log_div hNum_ne hDen_ne,
    Real.log_mul hNb_ne hba_ne, Real.log_pow, Real.log_pow, Real.log_pow]
  ring

/-- Derivative of `t ↦ t * Real.log t` at any `t > 0` is `Real.log t + 1`. -/
theorem hasDerivAt_self_mul_log {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ => u * Real.log u) (Real.log t + 1) t := by
  have h : HasDerivAt (fun u : ℝ => u * Real.log u) (1 * Real.log t + t * t⁻¹) t :=
    (hasDerivAt_id t).mul (Real.hasDerivAt_log ht.ne')
  simpa [mul_inv_cancel₀ ht.ne', add_comm] using h

/-- Mean Value Theorem slope representation for `u ↦ u * Real.log u` on `[u, v]` (`0 < u < v`). -/
theorem self_mul_log_mvt_slope {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    ∃ c ∈ Set.Ioo u v, Real.log c + 1 = (v * Real.log v - u * Real.log u) / (v - u) := by
  have hcont : ContinuousOn (fun t : ℝ => t * Real.log t) (Set.Icc u v) :=
    continuousOn_id.mul (Real.continuousOn_log.mono fun t ht => ne_of_gt (lt_of_lt_of_le hu ht.1))
  have hderiv : ∀ t ∈ Set.Ioo u v, HasDerivAt (fun s : ℝ => s * Real.log s) (Real.log t + 1) t :=
    fun t ht => hasDerivAt_self_mul_log (lt_trans hu ht.1)
  exact exists_hasDerivAt_eq_slope (fun t : ℝ => t * Real.log t) (fun t : ℝ => Real.log t + 1)
    huv hcont hderiv

/-- Two-sided MVT increment bounds for `t ↦ t * Real.log t` on `[1, M]`:
for `1 ≤ u ≤ v ≤ M`, `v - u ≤ v * log v - u * log u ≤ (log M + 1) * (v - u)`. -/
theorem self_mul_log_sub_bounds {u v M : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) (hvM : v ≤ M) :
    v - u ≤ v * Real.log v - u * Real.log u ∧
      v * Real.log v - u * Real.log u ≤ (Real.log M + 1) * (v - u) := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · simp
  · have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
    obtain ⟨c, hc, hslope⟩ := self_mul_log_mvt_slope hu_pos hlt
    have hc1 : 1 ≤ c := le_trans hu hc.1.le
    have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc1
    have hcM : c ≤ M := le_trans hc.2.le hvM
    have hlogc_nonneg : 0 ≤ Real.log c := Real.log_nonneg hc1
    have hlogc_le : Real.log c ≤ Real.log M := Real.log_le_log hc_pos hcM
    have hv_sub_pos : 0 < v - u := sub_pos.mpr hlt
    have hdiff_eq : v * Real.log v - u * Real.log u = (Real.log c + 1) * (v - u) := by
      rw [hslope, div_mul_cancel₀ _ hv_sub_pos.ne']
    rw [hdiff_eq]
    constructor
    · nlinarith
    · exact mul_le_mul_of_nonneg_right (by linarith) hv_sub_pos.le

/-- Symmetric absolute-value form of `self_mul_log_sub_bounds` for `x, r ∈ [1, M]`. -/
theorem abs_self_mul_log_sub_bounds {x r M : ℝ} (hx1 : 1 ≤ x) (hxM : x ≤ M)
    (hr1 : 1 ≤ r) (hrM : r ≤ M) :
    |x - r| ≤ |r * Real.log r - x * Real.log x| ∧
      |r * Real.log r - x * Real.log x| ≤ (Real.log M + 1) * |x - r| := by
  rcases le_total x r with hxr | hrx
  · obtain ⟨hlo, hhi⟩ := self_mul_log_sub_bounds hx1 hxr hrM
    have h1 : |x - r| = r - x := by
      rw [abs_sub_comm]
      exact abs_of_nonneg (sub_nonneg.mpr hxr)
    have h2 : |r * Real.log r - x * Real.log x| = r * Real.log r - x * Real.log x :=
      abs_of_nonneg (le_trans (sub_nonneg.mpr hxr) hlo)
    rw [h1, h2]
    exact ⟨hlo, hhi⟩
  · obtain ⟨hlo, hhi⟩ := self_mul_log_sub_bounds hr1 hrx hxM
    have h1 : |x - r| = x - r := abs_of_nonneg (sub_nonneg.mpr hrx)
    have h2 : |r * Real.log r - x * Real.log x| = x * Real.log x - r * Real.log r := by
      rw [abs_sub_comm]
      exact abs_of_nonneg (le_trans (sub_nonneg.mpr hrx) hlo)
    rw [h1, h2]
    exact ⟨hlo, hhi⟩

/-- **Exact Height-2 Rational-Approximation to 2-Logarithm-Form Equivalence (LMN Interface):**
For any `N ≥ 2`, `x = superRoot2 N`, and rational `r = a / b ∈ (1, x + 1]`,
`|a * Real.log (a / b) - b * Real.log N| / b` is equivalent up to the explicit positive MVT
constants `c₁ = 1` and `c₂ = Real.log (x + 1) + 1` to `|x - a / b|`. -/
theorem height2_approx_iff_two_log_form {N a b : ℕ} (hN : 2 ≤ N) (hb : 1 ≤ b) (hab : b < a)
    (hr_le : (a : ℝ) / (b : ℝ) ≤ superRoot2 N + 1) :
    let x := superRoot2 N
    let c₁ : ℝ := 1
    let c₂ : ℝ := Real.log (x + 1) + 1
    0 < c₁ ∧ 0 < c₂ ∧
      c₁ * |x - (a : ℝ) / (b : ℝ)| ≤
        |(a : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) - (b : ℝ) * Real.log (N : ℝ)| / (b : ℝ) ∧
      |(a : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) - (b : ℝ) * Real.log (N : ℝ)| / (b : ℝ) ≤
        c₂ * |x - (a : ℝ) / (b : ℝ)| := by
  obtain ⟨hx1, hxeq⟩ := superRoot2_spec hN
  set x := superRoot2 N
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hr1 : (1 : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
    rw [one_le_div hb_pos]
    exact_mod_cast hab.le
  have hr_pos : (0 : ℝ) < (a : ℝ) / (b : ℝ) := div_pos ha_pos hb_pos
  have hx_pos : 0 < x := lt_trans zero_lt_one hx1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN_eq : Real.log (N : ℝ) = x * Real.log x := by
    rw [← hxeq, Real.log_rpow hx_pos]
  have hres_eq :
      ((a : ℝ) / (b : ℝ)) * Real.log ((a : ℝ) / (b : ℝ)) - x * Real.log x =
        ((a : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) - (b : ℝ) * Real.log (N : ℝ)) / (b : ℝ) := by
    rw [← hlogN_eq, ← Real.log_rpow hr_pos, height2_log_residual_eq_two_log_form hb hab]
  have habs_eq :
      |((a : ℝ) / (b : ℝ)) * Real.log ((a : ℝ) / (b : ℝ)) - x * Real.log x| =
        |(a : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) - (b : ℝ) * Real.log (N : ℝ)| / (b : ℝ) := by
    rw [hres_eq, abs_div, abs_of_pos hb_pos]
  have hc2_pos : 0 < Real.log (x + 1) + 1 := by
    have hx1_nonneg : 0 ≤ Real.log (x + 1) := Real.log_nonneg (by linarith)
    linarith
  obtain ⟨hlo, hhi⟩ := abs_self_mul_log_sub_bounds hx1.le (by linarith) hr1 hr_le
  refine ⟨zero_lt_one, hc2_pos, ?_, ?_⟩
  · simpa only [one_mul, habs_eq] using hlo
  · simpa only [habs_eq] using hhi

/-- Specialization of `height2_approx_iff_two_log_form` to `N = 2` on `[1, 2]`
(since `superRoot2 2 < 2`): `c₁ = 1` and `c₂ = Real.log 2 + 1`. -/
theorem height2_approx_iff_two_log_form_two {a b : ℕ} (hb : 1 ≤ b) (hab : b < a)
    (hr_le : (a : ℝ) / (b : ℝ) ≤ 2) :
    |superRoot2 2 - (a : ℝ) / (b : ℝ)| ≤
      |(a : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) - (b : ℝ) * Real.log (2 : ℝ)| / (b : ℝ) ∧
    |(a : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) - (b : ℝ) * Real.log (2 : ℝ)| / (b : ℝ) ≤
      (Real.log 2 + 1) * |superRoot2 2 - (a : ℝ) / (b : ℝ)| := by
  obtain ⟨hx1, hxeq⟩ := superRoot2_spec (N := 2) (by decide)
  have hx_lt2 : superRoot2 2 < 2 := superRoot2_lt_self (N := 2) (by decide)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hr1 : (1 : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
    rw [one_le_div hb_pos]
    exact_mod_cast hab.le
  have hr_pos : (0 : ℝ) < (a : ℝ) / (b : ℝ) := div_pos ha_pos hb_pos
  have hx_pos : 0 < superRoot2 2 := lt_trans zero_lt_one hx1
  have hlog2_eq : Real.log (2 : ℝ) = superRoot2 2 * Real.log (superRoot2 2) := by
    have h2 : (superRoot2 2) ^ (superRoot2 2) = (2 : ℝ) := by simpa using hxeq
    rw [← h2, Real.log_rpow hx_pos]
  have hres_eq :
      ((a : ℝ) / (b : ℝ)) * Real.log ((a : ℝ) / (b : ℝ)) -
        superRoot2 2 * Real.log (superRoot2 2) =
        ((a : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) - (b : ℝ) * Real.log (2 : ℝ)) / (b : ℝ) := by
    rw [← hlog2_eq, ← Real.log_rpow hr_pos]
    simpa using height2_log_residual_eq_two_log_form (N := 2) hb hab
  have habs_eq :
      |((a : ℝ) / (b : ℝ)) * Real.log ((a : ℝ) / (b : ℝ)) -
        superRoot2 2 * Real.log (superRoot2 2)| =
        |(a : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) - (b : ℝ) * Real.log (2 : ℝ)| / (b : ℝ) := by
    rw [hres_eq, abs_div, abs_of_pos hb_pos]
  obtain ⟨hlo, hhi⟩ := abs_self_mul_log_sub_bounds hx1.le hx_lt2.le hr1 hr_le
  rw [habs_eq] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- Elementary log separation between distinct positive natural numbers:
if `0 < U`, `0 < V`, `U ≠ V`, then `1 / max U V ≤ |Real.log (U / V)|`. -/
lemma inv_max_le_abs_log_div_of_ne {U V : ℕ} (hU : 0 < U) (hV : 0 < V) (hne : U ≠ V) :
    1 / max (U : ℝ) (V : ℝ) ≤ |Real.log ((U : ℝ) / (V : ℝ))| := by
  have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU
  have hV_pos : (0 : ℝ) < (V : ℝ) := by exact_mod_cast hV
  rcases lt_or_gt_of_ne hne with hUV | hVU
  · have hmax : max (U : ℝ) (V : ℝ) = (V : ℝ) := max_eq_right (by exact_mod_cast hUV.le)
    rw [hmax]
    have hUV1 : (U : ℝ) + 1 ≤ (V : ℝ) := by exact_mod_cast (show U + 1 ≤ V by omega)
    have hratio_pos : 0 < (V : ℝ) / (U : ℝ) := div_pos hV_pos hU_pos
    have hlog_ge : 1 - ((V : ℝ) / (U : ℝ))⁻¹ ≤ Real.log ((V : ℝ) / (U : ℝ)) :=
      Real.one_sub_inv_le_log_of_pos hratio_pos
    have hsimp : 1 - ((V : ℝ) / (U : ℝ))⁻¹ = ((V : ℝ) - (U : ℝ)) / (V : ℝ) := by
      rw [inv_div]
      field_simp [hV_pos.ne']
    have hlow : 1 / (V : ℝ) ≤ Real.log ((V : ℝ) / (U : ℝ)) := by
      calc 1 / (V : ℝ) ≤ ((V : ℝ) - (U : ℝ)) / (V : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hV_pos.le
        _ = 1 - ((V : ℝ) / (U : ℝ))⁻¹ := hsimp.symm
        _ ≤ Real.log ((V : ℝ) / (U : ℝ)) := hlog_ge
    have habs : Real.log ((V : ℝ) / (U : ℝ)) ≤ |Real.log ((U : ℝ) / (V : ℝ))| := by
      rw [Real.log_div hV_pos.ne' hU_pos.ne', Real.log_div hU_pos.ne' hV_pos.ne']
      rw [show Real.log (V : ℝ) - Real.log (U : ℝ) = -(Real.log (U : ℝ) - Real.log (V : ℝ)) by ring]
      exact neg_le_abs _
    exact hlow.trans habs
  · have hmax : max (U : ℝ) (V : ℝ) = (U : ℝ) := max_eq_left (by exact_mod_cast hVU.le)
    rw [hmax]
    have hVU1 : (V : ℝ) + 1 ≤ (U : ℝ) := by exact_mod_cast (show V + 1 ≤ U by omega)
    have hratio_pos : 0 < (U : ℝ) / (V : ℝ) := div_pos hU_pos hV_pos
    have hlog_ge : 1 - ((U : ℝ) / (V : ℝ))⁻¹ ≤ Real.log ((U : ℝ) / (V : ℝ)) :=
      Real.one_sub_inv_le_log_of_pos hratio_pos
    have hsimp : 1 - ((U : ℝ) / (V : ℝ))⁻¹ = ((U : ℝ) - (V : ℝ)) / (U : ℝ) := by
      rw [inv_div]
      field_simp [hU_pos.ne']
    have hlow : 1 / (U : ℝ) ≤ Real.log ((U : ℝ) / (V : ℝ)) := by
      calc 1 / (U : ℝ) ≤ ((U : ℝ) - (V : ℝ)) / (U : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hU_pos.le
        _ = 1 - ((U : ℝ) / (V : ℝ))⁻¹ := hsimp.symm
        _ ≤ Real.log ((U : ℝ) / (V : ℝ)) := hlog_ge
    exact hlow.trans (le_abs_self _)

/-- Non-collision of powers `a ^ a ≠ N ^ b * b ^ a` whenever `N ≥ 2` is not a self-power
`k ^ k` (`k ≥ 2`) and `1 ≤ b < a` (even without assuming `gcd a b = 1`). -/
theorem height2_power_ne_of_not_selfPow {N a b : ℕ} (hN : 2 ≤ N)
    (hno : ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ k = N) (hb : 1 ≤ b) (hab : b < a) :
    a ^ a ≠ N ^ b * b ^ a := by
  intro heq
  let r : ℚ := (a : ℚ) / (b : ℚ)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hb_pos_Q : (0 : ℚ) < (b : ℚ) := by exact_mod_cast (show 0 < b by omega)
  have hr1 : 1 < r := by
    dsimp only [r]
    rw [one_lt_div hb_pos_Q]
    exact_mod_cast hab
  have hr_cast : (r : ℝ) = (a : ℝ) / (b : ℝ) := by
    dsimp only [r]
    push_cast
    rfl
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast lt_trans zero_lt_one hr1
  have hpow_b : ((r : ℝ) ^ (r : ℝ)) ^ b = (N : ℝ) ^ b := by
    rw [← Real.rpow_natCast ((r : ℝ) ^ (r : ℝ)) b, ← Real.rpow_mul hr_pos.le,
      hr_cast, div_mul_cancel₀ _ hb_pos.ne', Real.rpow_natCast, div_pow]
    have hcross_R : (a : ℝ) ^ a = (N : ℝ) ^ b * (b : ℝ) ^ a := by exact_mod_cast heq
    rw [hcross_R, mul_div_cancel_right₀ _ (pow_ne_zero a hb_pos.ne')]
  have hrr_eq : (r : ℝ) ^ (r : ℝ) = (N : ℝ) := by
    exact (pow_left_inj₀ (Real.rpow_pos_of_pos hr_pos _).le (by positivity)
      (by omega : b ≠ 0)).mp hpow_b
  obtain ⟨k, hk2, _, hkk⟩ := height2_rat_eq_nat_imp_nat hr1 hN hrr_eq
  exact hno ⟨k, hk2, hkk⟩

/-- Elementary integer gap `1 ≤ |(a : ℤ) ^ a - (N : ℤ) ^ b * (b : ℤ) ^ a|` whenever `N ≥ 2`
is not of the form `k ^ k` (`k ≥ 2`) and `1 ≤ b < a`. -/
theorem height2_int_power_gap {N a b : ℕ} (hN : 2 ≤ N)
    (hno : ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ k = N) (hb : 1 ≤ b) (hab : b < a) :
    (1 : ℤ) ≤ |(a : ℤ) ^ a - (N : ℤ) ^ b * (b : ℤ) ^ a| := by
  have hne : a ^ a ≠ N ^ b * b ^ a := height2_power_ne_of_not_selfPow hN hno hb hab
  have hne_Z : (a : ℤ) ^ a - (N : ℤ) ^ b * (b : ℤ) ^ a ≠ 0 := by
    intro h0
    apply hne
    have hz : ((a ^ a : ℕ) : ℤ) = ((N ^ b * b ^ a : ℕ) : ℤ) := by
      push_cast
      linarith
    exact Int.ofNat.inj hz
  exact Int.one_le_abs hne_Z

/-- Elementary lower bound on the 2-logarithm form `|a * log (a / b) - b * log N|`
whenever `N ≥ 2` is not a self-power `k ^ k` (`k ≥ 2`) and `1 ≤ b < a`. -/
theorem height2_two_log_form_naive_lower_bound {N a b : ℕ} (hN : 2 ≤ N)
    (hno : ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ k = N) (hb : 1 ≤ b) (hab : b < a) :
    1 / max ((a : ℝ) ^ a) ((N : ℝ) ^ b * (b : ℝ) ^ a) ≤
      |(a : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) - (b : ℝ) * Real.log (N : ℝ)| := by
  rw [height2_two_log_form_eq_log_ratio hN hb hab]
  have hU_pos : 0 < a ^ a := Nat.pow_pos (by omega)
  have hV_pos : 0 < N ^ b * b ^ a := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hne : a ^ a ≠ N ^ b * b ^ a := height2_power_ne_of_not_selfPow hN hno hb hab
  have h := inv_max_le_abs_log_div_of_ne hU_pos hV_pos hne
  push_cast at h
  exact h

/-- **Completely Elementary Liouville-Type Lower Bound for `|superRoot2 N - a / b|`:**
Whenever `N ≥ 2` is not of the form `k ^ k` (`k ≥ 2`) and `1 ≤ b < a`, `superRoot2 N` is
unconditionally separated from `a / b` by an explicit computable positive function of `a, b, N`. -/
theorem height2_naive_liouville_lower_bound {N a b : ℕ} (hN : 2 ≤ N)
    (hno : ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ k = N) (hb : 1 ≤ b) (hab : b < a) :
    0 < 1 / ((b : ℝ) * ((N : ℝ) + 1) * max ((a : ℝ) ^ a) ((N : ℝ) ^ b * (b : ℝ) ^ a)) ∧
      1 / ((b : ℝ) * ((N : ℝ) + 1) * max ((a : ℝ) ^ a) ((N : ℝ) ^ b * (b : ℝ) ^ a)) ≤
        |superRoot2 N - (a : ℝ) / (b : ℝ)| := by
  set M : ℝ := max ((a : ℝ) ^ a) ((N : ℝ) ^ b * (b : ℝ) ^ a)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have ha_ge2 : 2 ≤ a := by omega
  have haa_ge4 : (4 : ℝ) ≤ (a : ℝ) ^ a := by
    have hnat : 4 ≤ a ^ a := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha_ge2
        _ ≤ a ^ a := Nat.pow_le_pow_left ha_ge2 a
    exact_mod_cast hnat
  have hM_ge4 : 4 ≤ M := le_trans haa_ge4 (le_max_left _ _)
  have hM_pos : 0 < M := by linarith
  have hdenom_ge12 : 12 ≤ (b : ℝ) * ((N : ℝ) + 1) * M := by
    have h1 : 3 ≤ (b : ℝ) * ((N : ℝ) + 1) := by nlinarith
    nlinarith
  have hdenom_pos : 0 < (b : ℝ) * ((N : ℝ) + 1) * M := by linarith
  refine ⟨div_pos one_pos hdenom_pos, ?_⟩
  by_cases hr_le : (a : ℝ) / (b : ℝ) ≤ superRoot2 N + 1
  · have hbridge := height2_approx_iff_two_log_form hN hb hab hr_le
    dsimp only at hbridge
    obtain ⟨_, hc2_pos, _, hupper⟩ := hbridge
    have hx_lt_N : superRoot2 N < (N : ℝ) := superRoot2_lt_self hN
    have hx_pos : 0 < superRoot2 N := lt_trans zero_lt_one (superRoot2_spec hN).1
    have hlog_le : Real.log (superRoot2 N + 1) + 1 ≤ (N : ℝ) + 1 := by
      have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < superRoot2 N + 1)
      linarith
    have hlog_form := height2_two_log_form_naive_lower_bound hN hno hb hab
    have hstep1 : 1 / ((b : ℝ) * M) ≤
        |(a : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) - (b : ℝ) * Real.log (N : ℝ)| / (b : ℝ) := by
      rw [mul_comm, div_mul_eq_div_div]
      exact div_le_div_of_nonneg_right hlog_form hb_pos.le
    have hstep2 : 1 / ((b : ℝ) * M) ≤
        (Real.log (superRoot2 N + 1) + 1) * |superRoot2 N - (a : ℝ) / (b : ℝ)| :=
      hstep1.trans hupper
    have hstep3 : 1 / ((b : ℝ) * M) ≤ ((N : ℝ) + 1) * |superRoot2 N - (a : ℝ) / (b : ℝ)| :=
      hstep2.trans (mul_le_mul_of_nonneg_right hlog_le (abs_nonneg _))
    rw [div_le_iff₀ hdenom_pos]
    have hstep3' := (div_le_iff₀ (mul_pos hb_pos hM_pos)).mp hstep3
    calc (1 : ℝ) ≤ ((N : ℝ) + 1) * |superRoot2 N - (a : ℝ) / (b : ℝ)| * ((b : ℝ) * M) := hstep3'
      _ = |superRoot2 N - (a : ℝ) / (b : ℝ)| * ((b : ℝ) * ((N : ℝ) + 1) * M) := by ring
  · push Not at hr_le
    have h1_lt : 1 < |superRoot2 N - (a : ℝ) / (b : ℝ)| := by
      have hlt : 1 < (a : ℝ) / (b : ℝ) - superRoot2 N := by linarith
      rw [abs_sub_comm]
      exact hlt.trans_le (le_abs_self _)
    have hinv_le1 : 1 / ((b : ℝ) * ((N : ℝ) + 1) * M) ≤ 1 :=
      div_le_one_of_le₀ (by linarith) hdenom_pos.le
    exact hinv_le1.trans h1_lt.le

/-- Concrete specialization of `height2_naive_liouville_lower_bound` at `N = 2` (for `s_2`). -/
theorem height2_naive_liouville_lower_bound_two {a b : ℕ} (hb : 1 ≤ b) (hab : b < a) :
    0 < 1 / (3 * (b : ℝ) * max ((a : ℝ) ^ a) ((2 : ℝ) ^ b * (b : ℝ) ^ a)) ∧
      1 / (3 * (b : ℝ) * max ((a : ℝ) ^ a) ((2 : ℝ) ^ b * (b : ℝ) ^ a)) ≤
        |superRoot2 2 - (a : ℝ) / (b : ℝ)| := by
  have h := height2_naive_liouville_lower_bound (N := 2) (by decide)
    (not_selfPow_of_le_255 (by decide) (by decide) (by decide)) hb hab
  have heq_den :
      (b : ℝ) * (((2 : ℕ) : ℝ) + 1) * max ((a : ℝ) ^ a) (((2 : ℕ) : ℝ) ^ b * (b : ℝ) ^ a) =
        3 * (b : ℝ) * max ((a : ℝ) ^ a) ((2 : ℝ) ^ b * (b : ℝ) ^ a) := by
    rw [show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num, show (2 : ℝ) + 1 = 3 by norm_num]
    ring
  rw [heq_den] at h
  exact h


/-! ## Section 3: The Exact Height 2 → 3 → 4 Arithmetic Cliff -/

/-- Height 2 irrationality `iff`: `superRoot2 N` is irrational iff `¬ ∃ k ≥ 2, k ^ k = N`. -/
theorem height2_irrational_iff {N : ℕ} (hN : 2 ≤ N) :
    Irrational (superRoot2 N) ↔ ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ k = N := by
  obtain ⟨hs1, hseq⟩ := superRoot2_spec hN
  constructor
  · rintro hirr ⟨k, hk2, hkk⟩
    have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
    have hkeq : (k : ℝ) ^ (k : ℝ) = (N : ℝ) := by
      rw [Real.rpow_natCast, ← Nat.cast_pow, hkk]
    have hsk : superRoot2 N = (k : ℝ) :=
      (superRoot2_unique hN hk1 hkeq).symm
    exact hirr ⟨(k : ℚ), by simp [hsk]⟩
  · intro hno
    exact ((transcendental_superRoot2_iff hN).mpr hno).irrational

/-- At height 2, transcendence and irrationality of `superRoot2 N` are unconditionally equivalent! -/
theorem height2_transcendental_iff_irrational {N : ℕ} (hN : 2 ≤ N) :
    Transcendental ℚ (superRoot2 N) ↔ Irrational (superRoot2 N) := by
  rw [transcendental_superRoot2_iff hN, height2_irrational_iff hN]

/-- Height 3 irrationality `iff`: `superRoot3 N` is irrational iff `¬ ∃ k ≥ 2, k ^ (k ^ k) = N`. -/
theorem height3_irrational_iff {N : ℕ} (hN : 2 ≤ N) :
    Irrational (superRoot3 (N : ℝ)) ↔ ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ (k ^ k) = N := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  constructor
  · rintro hirr ⟨k, hk2, hkkk⟩
    have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
    have hkeq : PiTower.tetration (k : ℝ) 3 = (N : ℝ) := by
      rw [PiTower.tetration_three, Real.rpow_natCast, ← Nat.cast_pow, Real.rpow_natCast,
        ← Nat.cast_pow, hkkk]
    have hsk : superRoot3 (N : ℝ) = (k : ℝ) := (superRoot3_unique hN1 hk1 hkeq).symm
    exact hirr ⟨(k : ℚ), by simp [hsk]⟩
  · intro hno
    exact irrational_superRoot3 N hN hno

/-- **Height 3 Cliff:** If `u = superRoot3 N` (`¬ ∃ k ≥ 2, ^3 k = N`) happened to be algebraic
over `ℚ`, then Gelfond–Schneider forces `u ^ u` to be **transcendental** over `ℚ`, so
`u ^ (u ^ u) = N` has algebraic base and **transcendental** exponent — outside Gelfond–Schneider! -/
theorem height3_algebraic_superRoot_forces_transcendental_exponent {N : ℕ} (hN : 2 ≤ N)
    (hno : ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ (k ^ k) = N)
    (halg : IsAlgebraic ℚ (superRoot3 (N : ℝ))) :
    Transcendental ℚ ((superRoot3 (N : ℝ)) ^ (superRoot3 (N : ℝ))) ∧
      (superRoot3 (N : ℝ)) ^ ((superRoot3 (N : ℝ)) ^ (superRoot3 (N : ℝ))) = (N : ℝ) := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  obtain ⟨hs1, hstet⟩ := superRoot3_spec hN1
  have hirr : Irrational (superRoot3 (N : ℝ)) := irrational_superRoot3 N hN hno
  have htr : Transcendental ℚ ((superRoot3 (N : ℝ)) ^ (superRoot3 (N : ℝ))) :=
    PiTower.gelfond_schneider_real (superRoot3 (N : ℝ)) (superRoot3 (N : ℝ))
      (lt_trans zero_lt_one hs1) hs1.ne' halg halg hirr
  rw [PiTower.tetration_three] at hstet
  exact ⟨htr, hstet⟩

/-- **Height 3 Lock-1 Transcendence Barrier (`∀ N ≥ 2`):**
There exists a countable algebraically closed char-0 exponential field `(K, E)` with standard
kernel `τ ℤ` in which an algebraic irrational `α` satisfies `^3 α = N` (`E ℓ = α`, `E (α * ℓ) = γ`
transcendental, `E (γ * ℓ) = N`) while `(K, E)` satisfies `Strong4EFull + 4E + 5E + 6E + LW + AIL +
Defect-1 Schanuel` and zero-defect `n`-tuple Schanuel over `ℚ` for all `n ≤ 2`. -/
theorem height3_transcendence_lock1_barrier (N : ℕ) (hN : 2 ≤ N) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (τ ℓ α γ : K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
      Transcendental ℚ τ ∧ IsAlgebraic ℚ α ∧ ¬ (∃ q : ℚ, (q : K) = α) ∧ Transcendental ℚ γ ∧
      ((E ℓ : Kˣ) : K) = α ∧ ((E (α * ℓ) : Kˣ) : K) = γ ∧
      ((E (γ * ℓ) : Kˣ) : K) = ((N : ℤ) : K) ∧
      (∀ z : K, E z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ) ∧
      PiTower.MoonshotFourExpAndTowerReductions.SatisfiesStrongFourExpFull K E ∧
      PiTower.MoonshotFourExpAndTowerReductions.SatisfiesStrongFourExp K E ∧
      PiTower.FrozenRound4.SatisfiesFourExp K E ∧
      PiTower.BarrierModelsSatisfyAil.SatisfiesFiveExp K E ∧
      PiTower.FrozenRound4.SatisfiesSixExp K E ∧
      PiTower.AsymmetricGelfondAndBarrierLw.SatisfiesLWOverQBar K E ∧
      PiTower.AsymmetricGelfondAndBarrierLw.SatisfiesLW K E ∧
      PiTower.FrozenRound4.SatisfiesAIL K E ∧
      PiTower.BarrierSchanuelDefectAndEulerGs.SatisfiesSchanuelDefect K E 1 ∧
      ¬ PiTower.BarrierSchanuelDefectAndEulerGs.SatisfiesSchanuelDefect K E 0 ∧
      (∀ (n : ℕ), n ≤ 2 → ∀ (u : Fin n → K), LinearIndependent ℚ u →
        (n : Cardinal) ≤
          Algebra.trdeg ℚ
            (IntermediateField.adjoin ℚ
              (Set.range u ∪ Set.range (fun i => ((E (u i) : Kˣ) : K))))) :=
  lock1_superRoot3_transcendence_barrier_uniform (N : ℤ) (by exact_mod_cast hN)

/-- **Height 4 Cliff:** At height 4 (`t = superRoot4 N`, `¬ ∃ k ≥ 2, ^4 k = N`), even
assuming `t` is a **rational** non-integer `r = t` immediately forces `^3 r = r ^ (r ^ r)`
to be **transcendental** over `ℚ` (via `t1_1b`), leaving `r ^ (transcendental) = N` outside
Gelfond–Schneider! -/
theorem height4_rational_superRoot_forces_transcendental_exponent {N : ℕ} (hN : 2 ≤ N)
    (hno : ¬ ∃ k : ℕ, 2 ≤ k ∧ PiTower.tetration (k : ℝ) 4 = (N : ℝ))
    {r : ℚ} (hr_eq : (r : ℝ) = superRoot4 (N : ℝ)) :
    Transcendental ℚ (PiTower.tetration (r : ℝ) 3) ∧
      (r : ℝ) ^ (PiTower.tetration (r : ℝ) 3) = (N : ℝ) := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  obtain ⟨ht1, httet⟩ := superRoot4_spec hN1
  have hr1_R : (1 : ℝ) < (r : ℝ) := by rw [hr_eq]; exact ht1
  have hr1 : (1 : ℚ) < r := by exact_mod_cast hr1_R
  have hr_pos : (0 : ℚ) < r := lt_trans zero_lt_one hr1
  have hnonint : ¬ ∃ m : ℤ, r = (m : ℚ) := by
    rintro ⟨m, rfl⟩
    have hm1 : (1 : ℤ) < m := by exact_mod_cast hr1
    let k : ℕ := m.toNat
    have hk2 : 2 ≤ k := by omega
    have hkm : (k : ℤ) = m := Int.toNat_of_nonneg (by omega)
    have hkr : (k : ℝ) = (m : ℝ) := by exact_mod_cast hkm
    have hk_tet : PiTower.tetration (k : ℝ) 4 = (N : ℝ) := by
      rw [hkr, show ((m : ℝ)) = ((m : ℚ) : ℝ) by push_cast; rfl, hr_eq]
      exact httet
    exact hno ⟨k, hk2, hk_tet⟩
  have htr3 : Transcendental ℚ (PiTower.tetration (r : ℝ) 3) := by
    rw [PiTower.tetration_three]
    exact PiTower.GelfondSchneiderCorollaries.t1_1b r hr_pos hnonint
  have hpow4 : (r : ℝ) ^ (PiTower.tetration (r : ℝ) 3) = (N : ℝ) := by
    rw [← PiTower.tetration_succ, hr_eq, httet]
  exact ⟨htr3, hpow4⟩

/-- **Height 4 Lock-1 Rank `n = 3` Irrationality Barrier:**
Directly imports `PiTower.RationalTowerBarrier.r4_1b` (`T_R4_1b`): for every non-integer
rational `r > 1` and every `N ≥ 2`, there is a countable algebraically closed char-0 exponential
field `(K, E)` with cyclic kernel `τ ℤ` realizing `^4 r = N` (`E λ = r`, `E (r λ) = β` alg. irrat.,
`E (β λ) = γ` transc., `E (γ λ) = N`) while satisfying Zilber's non-negativity off `T_r` (rank 3). -/
theorem height4_irrationality_lock1_rank3_barrier {r : ℚ} (hr : 1 < r)
    (hnonint : ¬ ∃ m : ℤ, r = (m : ℚ)) {N : ℕ} (hN : 2 ≤ N) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (τ lam β γ : K) (T_r : Submodule ℚ K) (t : Fin 3 → T_r),
      E 0 = 1 ∧
      (∀ a b : K, E (a + b) = E a * E b) ∧
      Function.Surjective E ∧
      Transcendental ℚ τ ∧
      IsAlgebraic ℚ β ∧ ¬ (∃ q : ℚ, (q : K) = β) ∧
      Transcendental ℚ γ ∧
      (t 0 : K) = lam ∧ (t 1 : K) = β * lam ∧ (t 2 : K) = γ * lam ∧
      ((E lam : Kˣ) : K) = (r : K) ∧
      ((E ((r : K) * lam) : Kˣ) : K) = β ∧
      ((E (β * lam) : Kˣ) : K) = γ ∧
      ((E (γ * lam) : Kˣ) : K) = ((N : ℤ) : K) ∧
      LinearIndependent ℚ t ∧
      T_r = Submodule.span ℚ (Set.range fun j : Fin 3 => (t j : K)) ∧
      (∀ z : K, E z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ) ∧
      (∀ V : Submodule ℚ K, FiniteDimensional ℚ V → ¬ T_r ≤ V →
        PiTower.FrozenRound4.ZilberPredimNonnegOverQBar (D := ⊤) (fun x => E x.1) V le_top) :=
  PiTower.RationalTowerBarrier.r4_1b r hr hnonint (N : ℤ) (by exact_mod_cast hN)

/-- **Master Theorem — The Uniform Height 2 → 3 → 4 Arithmetic Cliff (`∀ N ≥ 2`):**
Packages cleanly in one theorem:
1. **Height 2:** `Transcendental ℚ (superRoot2 N) ↔ Irrational (superRoot2 N) ↔ ¬ ∃ k ≥ 2, k ^ k = N`.
2. **Height 3:** `Irrational (superRoot3 N) ↔ ¬ ∃ k ≥ 2, k ^ (k ^ k) = N`, together with the
   unconditional Gelfond–Schneider dichotomy `Transcendental ℚ u_N ∨ Transcendental ℚ (^2 u_N)`
   whenever `¬ ∃ k ≥ 2, k ^ (k ^ k) = N` (whereas algebraic `u_N` hits `u_N ^ (transcendental) = N`).
3. **Height 4:** Unconditional Gelfond–Schneider trichotomy `Transcendental ℚ t_N ∨ Transcendental ℚ (^2 t_N)
   ∨ Transcendental ℚ (^3 t_N)` whenever `¬ ∃ k ≥ 2, ^4 k = N`, and even a rational `r = t_N`
   already forces `^3 r` to be transcendental (`r ^ (transcendental) = N`). -/
theorem height234_arithmetic_cliff (N : ℕ) (hN : 2 ≤ N) :
    ((Transcendental ℚ (superRoot2 N) ↔ Irrational (superRoot2 N)) ∧
     (Transcendental ℚ (superRoot2 N) ↔ ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ k = N)) ∧
    ((Irrational (superRoot3 (N : ℝ)) ↔ ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ (k ^ k) = N) ∧
     ((¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ (k ^ k) = N) →
       (Transcendental ℚ (superRoot3 (N : ℝ)) ∨
         Transcendental ℚ (PiTower.tetration (superRoot3 (N : ℝ)) 2)) ∧
       (IsAlgebraic ℚ (superRoot3 (N : ℝ)) →
         Transcendental ℚ ((superRoot3 (N : ℝ)) ^ (superRoot3 (N : ℝ)))))) ∧
    ((¬ ∃ k : ℕ, 2 ≤ k ∧ PiTower.tetration (k : ℝ) 4 = (N : ℝ)) →
      (Transcendental ℚ (superRoot4 (N : ℝ)) ∨
        Transcendental ℚ (PiTower.tetration (superRoot4 (N : ℝ)) 2) ∨
        Transcendental ℚ (PiTower.tetration (superRoot4 (N : ℝ)) 3)) ∧
      (∀ r : ℚ, (r : ℝ) = superRoot4 (N : ℝ) →
        Transcendental ℚ (PiTower.tetration (r : ℝ) 3))) := by
  refine ⟨⟨height2_transcendental_iff_irrational hN, transcendental_superRoot2_iff hN⟩,
    ⟨height3_irrational_iff hN, fun hno3 => ?_⟩, fun hno4 => ?_⟩
  · refine ⟨superRoot3_transcendental_dichotomy N hN hno3, fun halg => ?_⟩
    exact (height3_algebraic_superRoot_forces_transcendental_exponent hN hno3 halg).1
  · refine ⟨superRoot4_transcendental_trichotomy N hN hno4, fun r hr => ?_⟩
    exact (height4_rational_superRoot_forces_transcendental_exponent hN hno4 hr).1

/-- **Concrete `N = 2` Height 2 → 3 → 4 Cliff:**
- `s_2 = superRoot2 2` is unconditionally **transcendental** (hence irrational);
- `u_2 = superRoot3 2` is unconditionally **irrational**, with `Transcendental ℚ u_2 ∨ Transcendental ℚ (u_2 ^ u_2)`;
- `t_2 = superRoot4 2` satisfies the trichotomy `Transcendental ℚ t_2 ∨ Transcendental ℚ (^2 t_2) ∨ Transcendental ℚ (^3 t_2)`,
  while even rationality `r = t_2` forces `^3 r` transcendental (`r ^ (transcendental) = 2`). -/
theorem height234_arithmetic_cliff_two :
    Transcendental ℚ (superRoot2 2) ∧
    Irrational (superRoot2 2) ∧
    Irrational (superRoot3 2) ∧
    (Transcendental ℚ (superRoot3 2) ∨ Transcendental ℚ (PiTower.tetration (superRoot3 2) 2)) ∧
    (Transcendental ℚ (superRoot4 2) ∨
      Transcendental ℚ (PiTower.tetration (superRoot4 2) 2) ∨
      Transcendental ℚ (PiTower.tetration (superRoot4 2) 3)) ∧
    (∀ r : ℚ, (r : ℝ) = superRoot4 2 → Transcendental ℚ (PiTower.tetration (r : ℝ) 3)) := by
  have hno4 : ¬ ∃ k : ℕ, 2 ≤ k ∧ PiTower.tetration (k : ℝ) 4 = (2 : ℝ) := by
    rintro ⟨k, hk2, hkeq⟩
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    have hle : (65536 : ℝ) ≤ PiTower.tetration (k : ℝ) 4 := by
      rw [← tetration_two_four_eq]
      exact tetration_four_strictMonoOn_Ici_one.monotoneOn (by norm_num) hk1
        (by exact_mod_cast hk2)
    rw [hkeq] at hle
    norm_num at hle
  have hcliff := height234_arithmetic_cliff 2 (by decide)
  obtain ⟨_, ⟨_, h3⟩, h4⟩ := hcliff
  have hno3 : ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ (k ^ k) = 2 := by
    rintro ⟨k, hk2, hkkk⟩
    have : 16 ≤ k ^ (k ^ k) := by
      calc 16 = 2 ^ (2 ^ 2) := by norm_num
        _ ≤ 2 ^ (k ^ k) := Nat.pow_le_pow_right (by decide)
            (le_trans (Nat.pow_le_pow_left hk2 2) (Nat.pow_le_pow_right (by omega) hk2))
        _ ≤ k ^ (k ^ k) := Nat.pow_le_pow_left hk2 _
    omega
  obtain ⟨h3_dich, _⟩ := h3 hno3
  obtain ⟨h4_trich, h4_rat⟩ := h4 (by simpa using hno4)
  exact ⟨transcendental_superRoot2_two, transcendental_superRoot2_two.irrational,
    by simpa using irrational_superRoot3_two, by simpa using h3_dich,
    by simpa using h4_trich, by simpa using h4_rat⟩


/-! ## Section 4: Mandatory O3 Positive Controls (`N = 4` and `N = 27`) -/

/-- **O3 Positive Control (`N = 4 = 2 ^ 2`):**
`superRoot2 4 = 2`, witnessing rational and algebraic behavior when `∃ k ≥ 2, k ^ k = N`. -/
theorem o3_superRoot2_four_eq_two :
    superRoot2 4 = 2 ∧
    ¬ Transcendental ℚ (superRoot2 4) ∧
    ¬ Irrational (superRoot2 4) ∧
    IsAlgebraic ℚ (superRoot2 4) := by
  have h22 : (2 : ℝ) ^ (2 : ℝ) = (4 : ℝ) := by norm_num
  have hs4 : superRoot2 4 = 2 := (superRoot2_unique (N := 4) (by decide) (by norm_num) h22).symm
  have halg : IsAlgebraic ℚ (superRoot2 4) := by
    rw [hs4]
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ))
  refine ⟨hs4, fun htr => htr halg, ?_, halg⟩
  rw [hs4]
  intro hirr
  exact hirr ⟨2, by norm_num⟩

/-- **O3 Positive Control (`N = 27 = 3 ^ 3`):**
`superRoot2 27 = 3`, witnessing rational and algebraic behavior when `∃ k ≥ 2, k ^ k = N`. -/
theorem o3_superRoot2_twentySeven_eq_three :
    superRoot2 27 = 3 ∧
    ¬ Transcendental ℚ (superRoot2 27) ∧
    ¬ Irrational (superRoot2 27) ∧
    IsAlgebraic ℚ (superRoot2 27) := by
  have h33 : (3 : ℝ) ^ (3 : ℝ) = (27 : ℝ) := by norm_num
  have hs27 : superRoot2 27 = 3 :=
    (superRoot2_unique (N := 27) (by decide) (by norm_num) h33).symm
  have halg : IsAlgebraic ℚ (superRoot2 27) := by
    rw [hs27]
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (3 : ℚ))
  refine ⟨hs27, fun htr => htr halg, ?_, halg⟩
  rw [hs27]
  intro hirr
  exact hirr ⟨3, by norm_num⟩

/-- Combined sharpness witness for the height-2 transcendence classification:
`N ∈ {4, 27}` yield rational integers `2, 3`, whereas `N ∈ {2, 3, 10, 36}` yield
unconditionally transcendental super-roots. -/
theorem o3_height2_classification_sharpness :
    (superRoot2 4 = 2 ∧ ¬ Transcendental ℚ (superRoot2 4)) ∧
    (superRoot2 27 = 3 ∧ ¬ Transcendental ℚ (superRoot2 27)) ∧
    Transcendental ℚ (superRoot2 2) ∧
    Transcendental ℚ (superRoot2 3) ∧
    Transcendental ℚ (superRoot2 10) ∧
    Transcendental ℚ (superRoot2 36) :=
  ⟨⟨o3_superRoot2_four_eq_two.1, o3_superRoot2_four_eq_two.2.1⟩,
   ⟨o3_superRoot2_twentySeven_eq_three.1, o3_superRoot2_twentySeven_eq_three.2.1⟩,
   transcendental_superRoot2_two,
   transcendental_superRoot2_three,
   transcendental_superRoot2_ten,
   transcendental_superRoot2_thirtySix⟩

end PiTower.Staging.W7B5Height2SuperRootTranscendence
