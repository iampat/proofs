import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import PiTower.Verified.BorelDworkRationality
import PiTower.Verified.GelfondSchneider
import PiTower.Verified.GelfondSchneiderCorollaries
import PiTower.Verified.Round8AllHeightSuperRootConvergence
import PiTower.Verified.Round8BivariateGelfondResultant
import PiTower.Verified.Round8EffectiveTwoLogAndS2SuperLiouville
import PiTower.Verified.Round8ElementaryEMeasure
import PiTower.Verified.Round8Height2SuperRootTranscendence
import PiTower.Verified.Round8S2U2EffectiveBounds
import PiTower.Verified.SiegelAndSubharmonicBounds
import PiTower.Verified.SylvesterResultantAndGelfond

/-!
# Fixed-Degree Algebraic Super-Liouville Exclusion for `s_N` (`∀ D ≥ 1`) &
# Unconditional Algebraic-Power Exclusions for Height-3 `u_N = superRoot 3 N`

Wave 12 Track B (`W12-B1`).

Proves unconditionally in Lean 4 (zero `sorry`, standard axioms `{propext, Classical.choice, Quot.sound}` only):
1. **Part 1 — Unconditional Algebraic-Power Exclusions for Height-3 `u_N` & Height `2 → 3 → 4` Cliff:**
   - `height3_superRoot_transcendental_if_log_ratio_rat`: for any `N ≥ 2` and algebraic `α > 1`
     not in `ℕ` with `log N / log α ∈ ℚ`, `tetration α 3 ≠ N` and `superRoot 3 N ≠ α`.
   - `height3_superRoot_ne_rat_pow_self` & `height3_superRoot_ne_mult_dep_rat_pow`:
     for every `N ≥ 2`, `a ≥ 2` multiplicatively dependent with `N`, and `r : ℚ`,
     `superRoot 3 N ≠ a ^ r` (outside integer powers `k^(k^k) = N`).
   - `u2_ne_two_pow_rat` & `u2_ne_two_pow_nat_rpow_rat`: `u_2 ≠ 2^r` for all `r : ℚ`.
   - `height4_two_rat_pow_iff_and_transcendental_exp` & `height234_algebraic_cliff_two`:
     formal contrast across heights `2 → 3 → 4`.
2. **Part 2 — Unconditional Fixed-Degree Algebraic Super-Liouville Exclusion for `s_N` (`∀ D ≥ 1`):**
   - `gm2_alg_deriv_zero_count_le` & `exists_gm2_alg_deriv_ne_zero`: `G_m^2` multiplicity zero
     estimate over `Polynomial (Polynomial ℝ)` for irrational `α` (automatically injective
     eigenvalues `i + j * α` for all heights).
   - `exists_alg_two_log_bound_of_deg`: unconditional lower bound
     `exp (-C * (log H)^3 * log (log H + 2)) ≤ |α * log α - log N|` for all primitive
     irreducible `Q : ℤ[X]` with `1 ≤ Q.natDegree ≤ D`.
   - `unconditional_sN_alg_super_liouville_exclusion`, `unconditional_s2_alg_super_liouville_exclusion`,
     and `unconditional_s2_quad_super_liouville_exclusion`.
3. **Part 3 — Mandatory O3 Controls:**
   - `o3_superRoot2_four_fails_alg_bound`, `o3_height3_sixteen_witness`,
     `o3_quad_root_alpha_irrational_eigenvalues_injective`.
-/

namespace PiTower.Staging.W12B1S2AlgebraicAndU2Exclusions

open scoped Polynomial BigOperators Real Nat
open Polynomial Complex Finset Metric
open PiTower.Round8AllHeightSuperRootConvergence
open PiTower.Round8Height2SuperRootTranscendence
open PiTower.Round8S2U2EffectiveBounds
open PiTower.Round8EffectiveTwoLogAndS2SuperLiouville
open PiTower.Round8ElementaryEMeasure
open PiTower.Round8BivariateGelfondResultant
open PiTower.SiegelAndSubharmonicBounds
open PiTower.SylvesterResultantAndGelfond

/-! ## Part 1: Height-3 Algebraic-Power Exclusions & Height `2 → 3 → 4` Algebraic Cliff -/

private theorem isAlgebraic_nat_rpow_rat {a : ℕ} (ha : 1 ≤ a) {r : ℚ} (hr : 0 < r) :
    IsAlgebraic ℚ ((a : ℝ) ^ (r : ℝ)) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hnum_pos : (0 : ℤ) < r.num := Rat.num_pos.mpr hr
  let p : ℕ := r.num.toNat
  let q : ℕ := r.den
  have hq_pos : 0 < q := r.pos
  have hp_cast : (r.num : ℤ) = (p : ℤ) := (Int.toNat_of_nonneg hnum_pos.le).symm
  have hr_cast : (r : ℝ) = (p : ℝ) / (q : ℝ) := by
    rw [Rat.cast_def]
    have : (r.num : ℝ) = (p : ℝ) := by exact_mod_cast hp_cast
    rw [this]
  have hpow_eq : ((a : ℝ) ^ (r : ℝ)) ^ q = (((a ^ p : ℕ) : ℚ) : ℝ) := by
    rw [← Real.rpow_natCast ((a : ℝ) ^ (r : ℝ)) q, ← Real.rpow_mul ha_pos.le, hr_cast,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hq_pos.ne'), Real.rpow_natCast]
    push_cast
    rfl
  refine ⟨Polynomial.X ^ q - Polynomial.C ((a ^ p : ℕ) : ℚ), ?_, ?_⟩
  · intro h0
    have hc := congrArg (fun f : Polynomial ℚ => f.coeff q) h0
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C] at hc
    simp [hq_pos.ne'] at hc
  · simp [hpow_eq]

/-- If `α > 1` is algebraic over `ℚ`, `α ∉ ℕ`, and `log N / log α ∈ ℚ`, then unconditionally
`PiTower.tetration α 3 ≠ N` and `superRoot 3 N ≠ α`. -/
theorem height3_superRoot_transcendental_if_log_ratio_rat {N : ℕ} (hN : 2 ≤ N)
    {α : ℝ} (hα : 1 < α) (halg : IsAlgebraic ℚ α)
    (hlog : ∃ q : ℚ, Real.log (N : ℝ) / Real.log α = (q : ℝ))
    (hnot_nat : α ∉ Set.range (Nat.cast : ℕ → ℝ)) :
    PiTower.tetration α 3 ≠ (N : ℝ) ∧ superRoot 3 N ≠ α := by
  have htet_ne : PiTower.tetration α 3 ≠ (N : ℝ) := by
    intro htet
    by_cases hrat : ∃ r : ℚ, (r : ℝ) = α
    · rcases hrat with ⟨r, rfl⟩
      have hr1 : (1 : ℚ) < r := by exact_mod_cast hα
      by_cases hden1 : r.den = 1
      · have hnum_pos : (0 : ℤ) < r.num := Rat.num_pos.mpr (lt_trans zero_lt_one hr1)
        let k : ℕ := r.num.toNat
        have hk_cast : (k : ℝ) = (r : ℝ) := by
          have hr_num : r = (r.num : ℚ) := by
            conv_lhs => rw [← Rat.num_div_den r, hden1]
            simp
          have hk_int : (k : ℤ) = r.num := Int.toNat_of_nonneg hnum_pos.le
          calc (k : ℝ) = ((k : ℤ) : ℝ) := by push_cast; rfl
            _ = (r.num : ℝ) := by rw [hk_int]
            _ = ((r.num : ℚ) : ℝ) := by push_cast; rfl
            _ = (r : ℝ) := by rw [← hr_num]
        exact hnot_nat ⟨k, hk_cast⟩
      · have hden2 : 2 ≤ r.den := by have := r.pos; omega
        exact height3_tetration_ne_nat_of_rat_den_ge_two hr1 hden2 N htet
    · have hirr : Irrational α := hrat
      have hα_pos : 0 < α := zero_lt_one.trans hα
      have hlogα_pos : 0 < Real.log α := Real.log_pos hα
      have heq_rpow : α ^ (α ^ α) = (N : ℝ) := by
        simpa [PiTower.tetration_three] using htet
      have hlog_eq : α ^ α * Real.log α = Real.log (N : ℝ) := by
        have h := congrArg Real.log heq_rpow
        rwa [Real.log_rpow hα_pos] at h
      have haa_eq : α ^ α = Real.log (N : ℝ) / Real.log α :=
        eq_div_of_mul_eq hlogα_pos.ne' hlog_eq
      rcases hlog with ⟨q, hq⟩
      have haa_alg : IsAlgebraic ℚ (α ^ α) := by
        rw [haa_eq, hq]
        simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) q)
      have hgs := PiTower.gelfond_schneider_real α α hα_pos hα.ne' halg halg hirr
      exact hgs haa_alg
  refine ⟨htet_ne, fun heq => ?_⟩
  apply htet_ne
  rw [← heq]
  exact tetration_superRoot (by decide) hN

/-- Unconditional height-3 exclusion of non-integer rational powers `N^{p/q}` (`p, q ≥ 1`). -/
theorem height3_superRoot_ne_rat_pow_self_of_not_nat {N p q : ℕ} (hN : 2 ≤ N)
    (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hnot_nat : ((N : ℝ) ^ ((p : ℝ) / (q : ℝ))) ∉ Set.range (Nat.cast : ℕ → ℝ)) :
    superRoot 3 N ≠ (N : ℝ) ^ ((p : ℝ) / (q : ℝ)) := by
  let r : ℚ := (p : ℚ) / (q : ℚ)
  have hr_pos : 0 < r := by
    dsimp only [r]
    exact div_pos (by exact_mod_cast hp) (by exact_mod_cast hq)
  have hr_cast : (r : ℝ) = (p : ℝ) / (q : ℝ) := by
    dsimp only [r]; push_cast; rfl
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hα : 1 < (N : ℝ) ^ ((p : ℝ) / (q : ℝ)) :=
    Real.one_lt_rpow hN1 (div_pos (by exact_mod_cast hp) (by exact_mod_cast hq))
  have halg : IsAlgebraic ℚ ((N : ℝ) ^ ((p : ℝ) / (q : ℝ))) := by
    rw [← hr_cast]
    exact isAlgebraic_nat_rpow_rat (by omega) hr_pos
  have hlog : ∃ u : ℚ, Real.log (N : ℝ) / Real.log ((N : ℝ) ^ ((p : ℝ) / (q : ℝ))) = (u : ℝ) := by
    refine ⟨(q : ℚ) / (p : ℚ), ?_⟩
    rw [Real.log_rpow (zero_lt_one.trans hN1)]
    have hlogN_ne : Real.log (N : ℝ) ≠ 0 := (Real.log_pos hN1).ne'
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hlogN_ne, hp_ne, hq_ne]
  exact (height3_superRoot_transcendental_if_log_ratio_rat hN hα halg hlog hnot_nat).2

/-- Unconditional height-3 exclusion of ALL rational powers `N^{p/q}` (`p, q ≥ 1`) whenever
`N` is not of the form `k ^ (k ^ k)` (`k ≥ 2`). -/
theorem height3_superRoot_ne_rat_pow_self {N p q : ℕ} (hN : 2 ≤ N)
    (hno : ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ (k ^ k) = N) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    superRoot 3 N ≠ (N : ℝ) ^ ((p : ℝ) / (q : ℝ)) := by
  by_cases hnat : ((N : ℝ) ^ ((p : ℝ) / (q : ℝ))) ∈ Set.range (Nat.cast : ℕ → ℝ)
  · rcases hnat with ⟨k, hk_eq⟩
    intro hsr
    have hu1 : 1 < superRoot 3 N := one_lt_superRoot (by decide) hN
    have hk1 : (1 : ℝ) < (k : ℝ) := by linarith
    have hk2 : 2 ≤ k := by
      have hk1_nat : 1 < k := by exact_mod_cast hk1
      omega
    have htet := tetration_superRoot (h := 3) (N := N) (by decide) hN
    rw [hsr, ← hk_eq, PiTower.tetration_three, Real.rpow_natCast, ← Nat.cast_pow,
      Real.rpow_natCast, ← Nat.cast_pow] at htet
    exact hno ⟨k, hk2, by exact_mod_cast htet⟩
  · exact height3_superRoot_ne_rat_pow_self_of_not_nat hN hp hq hnat

/-- Multiplicatively-dependent base generalization: if `N ≥ 2`, `a ≥ 2`, `a^m = N^n` (`m, n ≥ 1`),
and `a^r` is not a natural number `k ≥ 2` with `k^(k^k) = N`, then `superRoot 3 N ≠ (a : ℝ) ^ (r : ℝ)`. -/
theorem height3_superRoot_ne_mult_dep_rat_pow {N a : ℕ} (hN : 2 ≤ N) (ha : 2 ≤ a) (r : ℚ)
    (hdep : ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧ a ^ m = N ^ n)
    (hnot_sol : ¬ ∃ k : ℕ, 2 ≤ k ∧ (a : ℝ) ^ (r : ℝ) = (k : ℝ) ∧ k ^ (k ^ k) = N) :
    superRoot 3 N ≠ (a : ℝ) ^ (r : ℝ) := by
  have ha1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 1 < a)
  have ha_pos : (0 : ℝ) < (a : ℝ) := zero_lt_one.trans ha1
  have hu1 : 1 < superRoot 3 N := one_lt_superRoot (by decide) hN
  by_cases hr_pos : 0 < r
  · have hr_R : (0 : ℝ) < (r : ℝ) := Rat.cast_pos.mpr hr_pos
    have hα : 1 < (a : ℝ) ^ (r : ℝ) := Real.one_lt_rpow ha1 hr_R
    have halg : IsAlgebraic ℚ ((a : ℝ) ^ (r : ℝ)) := isAlgebraic_nat_rpow_rat (by omega) hr_pos
    rcases hdep with ⟨m, n, hm1, hn1, hpow_eq⟩
    have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    have hN_pos : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans hN1
    have hlog_dep : (m : ℝ) * Real.log (a : ℝ) = (n : ℝ) * Real.log (N : ℝ) := by
      have hcast : ((a : ℝ) ^ m) = ((N : ℝ) ^ n) := by exact_mod_cast hpow_eq
      have h1 := congrArg Real.log hcast
      rwa [Real.log_pow, Real.log_pow] at h1
    have hlog : ∃ q : ℚ, Real.log (N : ℝ) / Real.log ((a : ℝ) ^ (r : ℝ)) = (q : ℝ) := by
      refine ⟨(m : ℚ) / ((n : ℚ) * r), ?_⟩
      rw [Real.log_rpow ha_pos]
      have hlogN_eq : Real.log (N : ℝ) = ((m : ℝ) / (n : ℝ)) * Real.log (a : ℝ) := by
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hn_ne]
        linarith
      rw [hlogN_eq]
      have hloga_ne : Real.log (a : ℝ) ≠ 0 := (Real.log_pos ha1).ne'
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hloga_ne, hn_ne, hr_R.ne']
    by_cases hnat : ((a : ℝ) ^ (r : ℝ)) ∈ Set.range (Nat.cast : ℕ → ℝ)
    · rcases hnat with ⟨k, hk_eq⟩
      intro hsr
      have hk1 : (1 : ℝ) < (k : ℝ) := by linarith
      have hk2 : 2 ≤ k := by
        have hk1_nat : 1 < k := by exact_mod_cast hk1
        omega
      have htet := tetration_superRoot (h := 3) (N := N) (by decide) hN
      rw [hsr, ← hk_eq, PiTower.tetration_three, Real.rpow_natCast, ← Nat.cast_pow,
        Real.rpow_natCast, ← Nat.cast_pow] at htet
      exact hnot_sol ⟨k, hk2, hk_eq.symm, by exact_mod_cast htet⟩
    · exact (height3_superRoot_transcendental_if_log_ratio_rat hN hα halg hlog hnat).2
  · push Not at hr_pos
    have hr_le : (r : ℝ) ≤ 0 := by exact_mod_cast hr_pos
    have hpow_le : (a : ℝ) ^ (r : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha1.le hr_le
    linarith

/-- Headline specialization: `u_2 = superRoot 3 2` equals NO rational power `2^r` (`r : ℚ`). -/
theorem u2_ne_two_pow_rat (r : ℚ) : superRoot 3 2 ≠ (2 : ℝ) ^ (r : ℝ) := by
  refine height3_superRoot_ne_mult_dep_rat_pow (N := 2) (a := 2) (by decide) (by decide) r
    ⟨1, 1, by decide, by decide, by norm_num⟩ ?_
  rintro ⟨k, hk2, _, hkkk⟩
  have hk16 : 16 ≤ k ^ (k ^ k) := by
    calc 16 = 2 ^ (2 ^ 2) := by norm_num
      _ ≤ 2 ^ (k ^ k) := Nat.pow_le_pow_right (by decide)
          (le_trans (Nat.pow_le_pow_left hk2 2) (Nat.pow_le_pow_right (by omega) hk2))
      _ ≤ k ^ (k ^ k) := Nat.pow_le_pow_left hk2 _
  omega

/-- General power-of-2 base specialization: `u_2 ≠ (2^k)^r` for all `k ≥ 1` and `r : ℚ`. -/
theorem u2_ne_two_pow_nat_rpow_rat {k : ℕ} (_hk : 1 ≤ k) (r : ℚ) :
    superRoot 3 2 ≠ ((2 ^ k : ℕ) : ℝ) ^ (r : ℝ) := by
  have hpow_eq : (((2 ^ k : ℕ) : ℝ) ^ (r : ℝ)) = (2 : ℝ) ^ (((k : ℚ) * r : ℚ) : ℝ) := by
    push_cast
    rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num)]
  rw [hpow_eq]
  exact u2_ne_two_pow_rat ((k : ℚ) * r)

/-- General algebraic exclusion for `u_2`: if `α > 1` is algebraic over `ℚ` and `log 2 / log α ∈ ℚ`,
then `superRoot 3 2 ≠ α`. -/
theorem u2_ne_alg_of_log_ratio_rat {α : ℝ} (hα : 1 < α) (halg : IsAlgebraic ℚ α)
    (hlog : ∃ q : ℚ, Real.log (2 : ℝ) / Real.log α = (q : ℝ)) :
    superRoot 3 2 ≠ α := by
  by_cases hnat : α ∈ Set.range (Nat.cast : ℕ → ℝ)
  · rcases hnat with ⟨k, rfl⟩
    intro hsr
    exact irrational_superRoot_three_two ⟨(k : ℚ), by simp [hsr]⟩
  · exact (height3_superRoot_transcendental_if_log_ratio_rat (N := 2) (by decide) hα halg
      (by simpa using hlog) hnat).2

/-- Height-4 rational-power behavior at `N = 2`: for `α = 2^{p/q}` (`p ≥ 1`, `q ≥ 2`, `gcd p q = 1`),
`α` is algebraic irrational, `α^α` is unconditionally transcendental over `ℚ` (via Gelfond–Schneider),
and `^4 α = 2 ↔ α^(α^α) = q / p`. -/
theorem height4_two_rat_pow_iff_and_transcendental_exp {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q)
    (hcop : Nat.Coprime p q) :
    let α : ℝ := (2 : ℝ) ^ ((p : ℝ) / (q : ℝ))
    IsAlgebraic ℚ α ∧ Irrational α ∧ Transcendental ℚ (α ^ α) ∧
      (PiTower.tetration α 4 = (2 : ℝ) ↔ α ^ (α ^ α) = (q : ℝ) / (p : ℝ)) := by
  intro α
  let r : ℚ := (p : ℚ) / (q : ℚ)
  have hr_pos : 0 < r := div_pos (by exact_mod_cast hp) (by exact_mod_cast (by omega : 0 < q))
  have hr_cast : (r : ℝ) = (p : ℝ) / (q : ℝ) := by dsimp only [r]; push_cast; rfl
  have hα_def : α = (2 : ℝ) ^ (r : ℝ) := by dsimp only [α]; rw [hr_cast]
  have halg : IsAlgebraic ℚ α := by
    rw [hα_def]
    exact isAlgebraic_nat_rpow_rat (by decide) hr_pos
  have hα1 : 1 < α :=
    Real.one_lt_rpow (by norm_num) (div_pos (by exact_mod_cast hp) (by exact_mod_cast (by omega : 0 < q)))
  have hα_pos : 0 < α := zero_lt_one.trans hα1
  have hirr : Irrational α := by
    rintro ⟨s, hs⟩
    have hs_gt1 : (1 : ℝ) < (s : ℝ) := hs.symm ▸ hα1
    have hs1 : (1 : ℚ) < s := by exact_mod_cast hs_gt1
    have hs_pos : 0 < s := zero_lt_one.trans hs1
    have hnum_pos : 0 < s.num := Rat.num_pos.mpr hs_pos
    let u : ℕ := s.num.toNat
    let v : ℕ := s.den
    have hu_pos : 0 < u := by omega
    have hv_pos : 0 < v := s.pos
    have hcop_uv : Nat.Coprime u v := by
      have h1 := s.reduced
      have h2 : s.num.natAbs = u := by omega
      rwa [h2] at h1
    have hs_cast : (s : ℝ) = (u : ℝ) / (v : ℝ) := by
      rw [Rat.cast_def]
      have : (s.num : ℝ) = (u : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hnum_pos.le).symm
      rw [this]
    have hpow_α : α ^ q = (2 : ℝ) ^ p := by
      dsimp only [α]
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((p : ℝ) / (q : ℝ))) q, ← Real.rpow_mul (by norm_num),
        div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_natCast]
    have hcross_R : (u : ℝ) ^ q = (2 : ℝ) ^ p * (v : ℝ) ^ q := by
      rw [← hs, hs_cast, div_pow] at hpow_α
      have hv_ne : (v : ℝ) ^ q ≠ 0 := pow_ne_zero q (Nat.cast_ne_zero.mpr hv_pos.ne')
      exact (div_eq_iff hv_ne).mp hpow_α
    have hcross_N : u ^ q = 2 ^ p * v ^ q := by exact_mod_cast hcross_R
    have hv_dvd : v ^ q ∣ u ^ q := ⟨2 ^ p, by rw [hcross_N, mul_comm]⟩
    have hvq1 : v ^ q = 1 := by
      have h1 := ((hcop_uv.symm).pow q q).gcd_eq_one
      have h2 := Nat.gcd_eq_left hv_dvd
      rwa [h2] at h1
    have hv1 : v = 1 := by
      by_contra hne
      have hv2 : 2 ≤ v := by omega
      have : 2 ≤ v ^ q := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) (by omega)
          _ ≤ v ^ q := Nat.pow_le_pow_left hv2 q
      omega
    rw [hv1, one_pow, mul_one] at hcross_N
    have hfac2 := congrArg (fun n : ℕ => n.factorization 2) hcross_N
    simp only [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Nat.Prime.factorization_self Nat.prime_two, mul_one] at hfac2
    have hq_dvd_p : q ∣ p := ⟨u.factorization 2, hfac2.symm⟩
    have hq1 : q = 1 := Nat.eq_one_of_dvd_one (hcop.symm ▸ Nat.dvd_gcd dvd_rfl hq_dvd_p)
    omega
  have htr : Transcendental ℚ (α ^ α) :=
    PiTower.gelfond_schneider_real α α hα_pos hα1.ne' halg halg hirr
  refine ⟨halg, hirr, htr, ?_⟩
  have htet4 : PiTower.tetration α 4 = α ^ (α ^ (α ^ α)) := by
    rw [PiTower.tetration_succ, PiTower.tetration_three]
  rw [htet4]
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hlogα_eq : Real.log α = ((p : ℝ) / (q : ℝ)) * Real.log 2 := by
    dsimp only [α]
    exact Real.log_rpow (by norm_num : (0 : ℝ) < 2) _
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlogα_pos : 0 < Real.log α := Real.log_pos hα1
  constructor
  · intro h4
    have hlog := congrArg Real.log h4
    rw [Real.log_rpow hα_pos, hlogα_eq] at hlog
    have h1 : α ^ (α ^ α) * ((p : ℝ) / (q : ℝ)) * Real.log 2 = 1 * Real.log 2 := by linarith
    have h2 : α ^ (α ^ α) * ((p : ℝ) / (q : ℝ)) = 1 := mul_right_cancel₀ hlog2_ne h1
    field_simp [hp_ne, hq_ne] at h2 ⊢
    linarith
  · intro h3
    have hpos_lhs : 0 < α ^ (α ^ (α ^ α)) := Real.rpow_pos_of_pos hα_pos _
    rw [← Real.exp_log hpos_lhs, ← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    congr 1
    rw [Real.log_rpow hα_pos, h3, hlogα_eq]
    field_simp [hp_ne, hq_ne]

/-- **Explicit Height `2 → 3 → 4` Algebraic Cliff Theorem (`N = 2`):**
- Height 2 (`s_2 = superRoot 2 2`): unconditionally **transcendental** (excluded from all `ℚ̄`);
- Height 3 (`u_2 = superRoot 3 2`): unconditionally **irrational**, excluded from `{2^r | r ∈ ℚ}`
  and all algebraic `α > 1` with `log 2 / log α ∈ ℚ`;
- Height 4 (`t_2 = superRoot 4 2`): on `{2^{p/q} | gcd p q = 1, q ≥ 2}`, `^4 α = 2 ↔ α^(α^α) = q/p`
  where `α^α` is unconditionally transcendental (hitting the Gelfond–Schneider wall). -/
theorem height234_algebraic_cliff_two :
    (∀ α : ℝ, IsAlgebraic ℚ α → superRoot 2 2 ≠ α) ∧
    (Irrational (superRoot 3 2) ∧
      (∀ r : ℚ, superRoot 3 2 ≠ (2 : ℝ) ^ (r : ℝ)) ∧
      (∀ α : ℝ, 1 < α → IsAlgebraic ℚ α → (∃ q : ℚ, Real.log (2 : ℝ) / Real.log α = (q : ℝ)) →
        superRoot 3 2 ≠ α)) ∧
    (∀ p q : ℕ, 1 ≤ p → 2 ≤ q → Nat.Coprime p q →
      let α : ℝ := (2 : ℝ) ^ ((p : ℝ) / (q : ℝ))
      Transcendental ℚ (α ^ α) ∧
        (PiTower.tetration α 4 = (2 : ℝ) ↔ α ^ (α ^ α) = (q : ℝ) / (p : ℝ))) := by
  refine ⟨fun α halg heq => ?_, ⟨irrational_superRoot_three_two, u2_ne_two_pow_rat,
      fun _ hα halg hlog => u2_ne_alg_of_log_ratio_rat hα halg hlog⟩,
    fun p q hp hq hcop => ?_⟩
  · rw [superRoot_two_eq_superRoot2 (by decide)] at heq
    exact transcendental_superRoot2_two (heq ▸ halg)
  · have h4 := height4_two_rat_pow_iff_and_transcendental_exp hp hq hcop
    exact ⟨h4.2.2.1, h4.2.2.2⟩


/-! ## Part 2A: `G_m^2` Multiplicity Zero Estimate Over `Polynomial (Polynomial ℝ)` for Irrational `α` -/

noncomputable def degXR (P : Polynomial (Polynomial ℝ)) : ℕ :=
  P.support.sup (fun j => (P.coeff j).natDegree)

noncomputable def degYR (P : Polynomial (Polynomial ℝ)) : ℕ :=
  P.natDegree

noncomputable def evalRealHom (z : ℂ) : Polynomial ℝ →+* ℂ :=
  (Polynomial.evalRingHom z).comp (Polynomial.mapRingHom Complex.ofRealHom)

noncomputable def bivarEvalRHom (z w : ℂ) : Polynomial (Polynomial ℝ) →+* ℂ :=
  (Polynomial.evalRingHom w).comp (Polynomial.mapRingHom (evalRealHom z))

noncomputable def bivarEvalR (z w : ℂ) (P : Polynomial (Polynomial ℝ)) : ℂ :=
  bivarEvalRHom z w P

noncomputable def xEulerDerivR (p : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.X * p.derivative

noncomputable def eulerDerivR (α : ℝ) (P : Polynomial (Polynomial ℝ)) : Polynomial (Polynomial ℝ) :=
  ∑ j ∈ P.support,
    Polynomial.C (xEulerDerivR (P.coeff j) + Polynomial.C ((j : ℝ) * α) * P.coeff j) *
      Polynomial.X ^ j

noncomputable def evalCurveR (α : ℝ) (x y : ℂ) (P : Polynomial (Polynomial ℝ)) (u : ℂ) : ℂ :=
  bivarEvalR (x * Complex.exp u) (y * Complex.exp ((α : ℂ) * u)) P

noncomputable def resYR (P Q : Polynomial (Polynomial ℝ)) : Polynomial ℝ :=
  Polynomial.resultant P Q

theorem weight_inj_of_irrational {α : ℝ} (hα : Irrational α)
    {i₁ i₂ j₁ j₂ : ℕ} (heq : (i₁ : ℝ) + (j₁ : ℝ) * α = (i₂ : ℝ) + (j₂ : ℝ) * α) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hj_eq : j₁ = j₂ := by
    by_contra hne
    have hj_diff : ((j₁ : ℝ) - (j₂ : ℝ)) ≠ 0 := by
      exact_mod_cast (show (j₁ : ℤ) - (j₂ : ℤ) ≠ 0 by omega)
    apply hα
    refine ⟨((i₂ : ℚ) - (i₁ : ℚ)) / ((j₁ : ℚ) - (j₂ : ℚ)), ?_⟩
    push_cast
    field_simp [hj_diff]
    linarith
  subst hj_eq
  have hi_eq : (i₁ : ℝ) = (i₂ : ℝ) := by linarith
  exact ⟨Nat.cast_injective hi_eq, rfl⟩

@[simp]
theorem degXR_zero : degXR 0 = 0 := by simp [degXR]

@[simp]
theorem degYR_zero : degYR 0 = 0 := by simp [degYR]

theorem degXR_C (p : Polynomial ℝ) : degXR (Polynomial.C p) = p.natDegree := by
  by_cases hp : p = 0
  · simp [hp]
  · simp [degXR, Polynomial.support_C hp]

theorem degYR_C (p : Polynomial ℝ) : degYR (Polynomial.C p) = 0 := by
  simp [degYR]

@[simp]
theorem degXR_one : degXR 1 = 0 := by
  rw [show (1 : Polynomial (Polynomial ℝ)) = Polynomial.C 1 from rfl, degXR_C,
    Polynomial.natDegree_one]

@[simp]
theorem degYR_one : degYR 1 = 0 := by simp [degYR]

theorem degXR_neg (P : Polynomial (Polynomial ℝ)) : degXR (-P) = degXR P := by
  simp [degXR, Polynomial.support_neg]

theorem degYR_neg (P : Polynomial (Polynomial ℝ)) : degYR (-P) = degYR P := by
  simp [degYR]

theorem natDegree_coeff_le_degXR (P : Polynomial (Polynomial ℝ)) (j : ℕ) :
    (P.coeff j).natDegree ≤ degXR P := by
  by_cases hj : j ∈ P.support
  · exact Finset.le_sup (f := fun k => (P.coeff k).natDegree) hj
  · rw [Polynomial.notMem_support_iff.mp hj]
    simp

theorem degXR_le_iff {P : Polynomial (Polynomial ℝ)} {B : ℕ} :
    degXR P ≤ B ↔ ∀ j, (P.coeff j).natDegree ≤ B := by
  constructor
  · intro h j
    exact (natDegree_coeff_le_degXR P j).trans h
  · intro h
    exact Finset.sup_le fun j _ => h j

theorem degXR_mul_le (P Q : Polynomial (Polynomial ℝ)) : degXR (P * Q) ≤ degXR P + degXR Q := by
  refine degXR_le_iff.mpr fun k => ?_
  rw [Polynomial.coeff_mul]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun x _ => ?_
  exact (Polynomial.natDegree_mul_le).trans
    (Nat.add_le_add (natDegree_coeff_le_degXR P x.1) (natDegree_coeff_le_degXR Q x.2))

theorem degYR_mul {P Q : Polynomial (Polynomial ℝ)} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    degYR (P * Q) = degYR P + degYR Q :=
  Polynomial.natDegree_mul hP hQ

private theorem coeff_sum_polyR {ι : Type*} (s : Finset ι) (f : ι → Polynomial (Polynomial ℝ)) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff (Polynomial ℝ) k) f s

theorem degXR_mul {P Q : Polynomial (Polynomial ℝ)} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    degXR (P * Q) = degXR P + degXR Q := by
  refine le_antisymm (degXR_mul_le P Q) ?_
  classical
  let SP : Finset ℕ := P.support.filter (fun j => (P.coeff j).natDegree = degXR P)
  let SQ : Finset ℕ := Q.support.filter (fun k => (Q.coeff k).natDegree = degXR Q)
  have hSP : SP.Nonempty := by
    obtain ⟨j, hj, hjdeg⟩ := Finset.exists_mem_eq_sup P.support
      (Polynomial.support_nonempty.mpr hP) (fun j => (P.coeff j).natDegree)
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjdeg.symm⟩⟩
  have hSQ : SQ.Nonempty := by
    obtain ⟨k, hk, hkdeg⟩ := Finset.exists_mem_eq_sup Q.support
      (Polynomial.support_nonempty.mpr hQ) (fun k => (Q.coeff k).natDegree)
    exact ⟨k, Finset.mem_filter.mpr ⟨hk, hkdeg.symm⟩⟩
  let j₀ : ℕ := SP.max' hSP
  let k₀ : ℕ := SQ.max' hSQ
  have hj₀_mem : j₀ ∈ SP := Finset.max'_mem SP hSP
  have hk₀_mem : k₀ ∈ SQ := Finset.max'_mem SQ hSQ
  have hj₀_supp : j₀ ∈ P.support := (Finset.mem_filter.mp hj₀_mem).1
  have hk₀_supp : k₀ ∈ Q.support := (Finset.mem_filter.mp hk₀_mem).1
  have hj₀_deg : (P.coeff j₀).natDegree = degXR P := (Finset.mem_filter.mp hj₀_mem).2
  have hk₀_deg : (Q.coeff k₀).natDegree = degXR Q := (Finset.mem_filter.mp hk₀_mem).2
  have hj₀_gt : ∀ j > j₀, (P.coeff j).natDegree < degXR P ∨ P.coeff j = 0 := by
    intro j hj
    by_cases hjs : j ∈ P.support
    · left
      have hle := natDegree_coeff_le_degXR P j
      have hne : (P.coeff j).natDegree ≠ degXR P := by
        intro heq
        have hjSP : j ∈ SP := Finset.mem_filter.mpr ⟨hjs, heq⟩
        have := Finset.le_max' SP j hjSP
        omega
      omega
    · right
      exact Polynomial.notMem_support_iff.mp hjs
  have hk₀_gt : ∀ k > k₀, (Q.coeff k).natDegree < degXR Q ∨ Q.coeff k = 0 := by
    intro k hk
    by_cases hks : k ∈ Q.support
    · left
      have hle := natDegree_coeff_le_degXR Q k
      have hne : (Q.coeff k).natDegree ≠ degXR Q := by
        intro heq
        have hkSQ : k ∈ SQ := Finset.mem_filter.mpr ⟨hks, heq⟩
        have := Finset.le_max' SQ k hkSQ
        omega
      omega
    · right
      exact Polynomial.notMem_support_iff.mp hks
  have hterm_zero : ∀ x ∈ Finset.antidiagonal (j₀ + k₀), x ≠ (j₀, k₀) →
      ((P.coeff x.1 * Q.coeff x.2).coeff (degXR P + degXR Q)) = 0 := by
    intro ⟨j, k⟩ hx hne
    rw [Finset.mem_antidiagonal] at hx
    have hgt : j > j₀ ∨ k > k₀ := by
      by_contra hnot
      push Not at hnot
      have hj_eq : j = j₀ := by omega
      have hk_eq : k = k₀ := by omega
      exact hne (Prod.ext hj_eq hk_eq)
    rcases hgt with hj | hk
    · rcases hj₀_gt j hj with hlt | h0
      · apply Polynomial.coeff_eq_zero_of_natDegree_lt
        refine (Polynomial.natDegree_mul_le).trans_lt ?_
        have hQle : (Q.coeff k).natDegree ≤ degXR Q := natDegree_coeff_le_degXR Q k
        dsimp only at *
        omega
      · simp [h0]
    · rcases hk₀_gt k hk with hlt | h0
      · apply Polynomial.coeff_eq_zero_of_natDegree_lt
        refine (Polynomial.natDegree_mul_le).trans_lt ?_
        have hPle : (P.coeff j).natDegree ≤ degXR P := natDegree_coeff_le_degXR P j
        dsimp only at *
        omega
      · simp [h0]
  have hcoeff : ((P * Q).coeff (j₀ + k₀)).coeff (degXR P + degXR Q) =
      (P.coeff j₀).coeff (degXR P) * (Q.coeff k₀).coeff (degXR Q) := by
    rw [Polynomial.coeff_mul, show (∑ x ∈ Finset.antidiagonal (j₀ + k₀),
      P.coeff x.1 * Q.coeff x.2).coeff (degXR P + degXR Q) =
      ∑ x ∈ Finset.antidiagonal (j₀ + k₀),
        (P.coeff x.1 * Q.coeff x.2).coeff (degXR P + degXR Q) from
      map_sum (Polynomial.lcoeff ℝ (degXR P + degXR Q)) _ _]
    rw [Finset.sum_eq_single (j₀, k₀)]
    · have hP0 : P.coeff j₀ ≠ 0 := Polynomial.mem_support_iff.mp hj₀_supp
      have hQ0 : Q.coeff k₀ ≠ 0 := Polynomial.mem_support_iff.mp hk₀_supp
      have hmul_deg : (P.coeff j₀ * Q.coeff k₀).natDegree = degXR P + degXR Q := by
        rw [Polynomial.natDegree_mul hP0 hQ0, hj₀_deg, hk₀_deg]
      have := Polynomial.leadingCoeff_mul (P.coeff j₀) (Q.coeff k₀)
      simpa [Polynomial.leadingCoeff, hmul_deg, hj₀_deg, hk₀_deg] using this
    · intro x hx hne
      exact hterm_zero x hx hne
    · intro hmem
      exfalso
      exact hmem (Finset.mem_antidiagonal.mpr rfl)
  have hP0 : P.coeff j₀ ≠ 0 := Polynomial.mem_support_iff.mp hj₀_supp
  have hQ0 : Q.coeff k₀ ≠ 0 := Polynomial.mem_support_iff.mp hk₀_supp
  have hlcP : (P.coeff j₀).coeff (degXR P) ≠ 0 := by
    rw [← hj₀_deg]
    exact Polynomial.leadingCoeff_ne_zero.mpr hP0
  have hlcQ : (Q.coeff k₀).coeff (degXR Q) ≠ 0 := by
    rw [← hk₀_deg]
    exact Polynomial.leadingCoeff_ne_zero.mpr hQ0
  have hne0 : ((P * Q).coeff (j₀ + k₀)).coeff (degXR P + degXR Q) ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero hlcP hlcQ
  have hdeg_ge : degXR P + degXR Q ≤ ((P * Q).coeff (j₀ + k₀)).natDegree :=
    Polynomial.le_natDegree_of_ne_zero hne0
  exact hdeg_ge.trans (natDegree_coeff_le_degXR (P * Q) (j₀ + k₀))

private theorem isUnit_bivarR_iff (u : Polynomial (Polynomial ℝ)) :
    IsUnit u ↔ ∃ c : ℝ, c ≠ 0 ∧ u = Polynomial.C (Polynomial.C c) := by
  constructor
  · intro hu
    rcases isUnit_iff_exists_inv.mp hu with ⟨v, huv⟩
    have hu0 : u ≠ 0 := fun h0 => by simp [h0] at huv
    have hv0 : v ≠ 0 := fun h0 => by simp [h0] at huv
    have hdegY : degYR u + degYR v = 0 := by rw [← degYR_mul hu0 hv0, huv, degYR_one]
    have huY0 : u.natDegree = 0 := by unfold degYR at hdegY; omega
    obtain ⟨a, ha⟩ := Polynomial.natDegree_eq_zero.mp huY0
    have hdegX : degXR u + degXR v = 0 := by rw [← degXR_mul hu0 hv0, huv, degXR_one]
    have huX0 : a.natDegree = 0 := by have := degXR_C a; rw [ha] at this; omega
    obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp huX0
    have ha_unit : IsUnit a := Polynomial.isUnit_C.mp (ha ▸ hu)
    have hc_unit : IsUnit c := Polynomial.isUnit_C.mp (hc ▸ ha_unit)
    exact ⟨c, hc_unit.ne_zero, by rw [← ha, ← hc]⟩
  · rintro ⟨c, hc, rfl⟩
    exact Polynomial.isUnit_C.mpr (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc))

theorem coeff_xEulerDerivR (p : Polynomial ℝ) (i : ℕ) :
    (xEulerDerivR p).coeff i = (i : ℝ) * p.coeff i := by
  unfold xEulerDerivR
  cases i with
  | zero => simp
  | succ k =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
    push_cast
    ring

theorem coeff_coeff_eulerDerivR (α : ℝ) (P : Polynomial (Polynomial ℝ)) (j i : ℕ) :
    ((eulerDerivR α P).coeff j).coeff i = ((i : ℝ) + (j : ℝ) * α) * ((P.coeff j).coeff i) := by
  unfold eulerDerivR
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hj : j ∈ P.support
  · rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, Polynomial.coeff_add, coeff_xEulerDerivR, Polynomial.coeff_C_mul]
      ring
    · intro b _ hbj
      simp [hbj.symm]
    · intro hnot
      exact absurd hj hnot
  · have hsum0 : (∑ x ∈ P.support,
        if j = x then xEulerDerivR (P.coeff x) + Polynomial.C ((x : ℝ) * α) * P.coeff x
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hne : j ≠ x := fun h => hj (h ▸ hx)
      simp [hne]
    rw [hsum0, Polynomial.coeff_zero, Polynomial.notMem_support_iff.mp hj]
    simp

theorem degXR_eulerDerivR_le (α : ℝ) (P : Polynomial (Polynomial ℝ)) :
    degXR (eulerDerivR α P) ≤ degXR P := by
  refine degXR_le_iff.mpr fun j => ?_
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [coeff_coeff_eulerDerivR]
  have hi_deg : (P.coeff j).natDegree < i := lt_of_le_of_lt (natDegree_coeff_le_degXR P j) hi
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi_deg, mul_zero]

theorem degYR_eulerDerivR_le (α : ℝ) (P : Polynomial (Polynomial ℝ)) :
    degYR (eulerDerivR α P) ≤ degYR P := by
  unfold degYR
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro j hj
  ext i
  rw [coeff_coeff_eulerDerivR, Polynomial.coeff_zero]
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj, Polynomial.coeff_zero, mul_zero]

theorem coeff_coeff_iterate_eulerDerivR (α : ℝ) (P : Polynomial (Polynomial ℝ)) (t j i : ℕ) :
    (((eulerDerivR α)^[t] P).coeff j).coeff i =
      ((i : ℝ) + (j : ℝ) * α) ^ t * ((P.coeff j).coeff i) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', coeff_coeff_eulerDerivR, ih]
    ring

private theorem poly_eq_sum_range_of_natDegree_le_R {R : Type*} [Semiring R]
    (p : Polynomial R) {N : ℕ} (hp : p.natDegree ≤ N) :
    p = ∑ i ∈ Finset.range (N + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ i := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hp)) fun i _ hi => ?_
  have hi_gt : p.natDegree < i := by
    rw [Finset.mem_range, not_lt] at hi
    exact hi
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi_gt, map_zero, zero_mul]

private theorem evalRealHom_eq_sum_range (z : ℂ) (p : Polynomial ℝ)
    {N : ℕ} (hp : p.natDegree ≤ N) :
    evalRealHom z p = ∑ i ∈ Finset.range (N + 1), ((p.coeff i : ℝ) : ℂ) * z ^ i := by
  have hp_sum := poly_eq_sum_range_of_natDegree_le_R p hp
  conv_lhs => rw [hp_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [evalRealHom]

theorem bivarEvalR_eq_sum_range (z w : ℂ) (P : Polynomial (Polynomial ℝ))
    {N_X N_Y : ℕ} (hNX : degXR P ≤ N_X) (hNY : degYR P ≤ N_Y) :
    bivarEvalR z w P =
      ∑ j ∈ Finset.range (N_Y + 1), ∑ i ∈ Finset.range (N_X + 1),
        (((P.coeff j).coeff i : ℝ) : ℂ) * z ^ i * w ^ j := by
  have hP := poly_eq_sum_range_of_natDegree_le_R P hNY
  have hev : bivarEvalR z w P =
      ∑ j ∈ Finset.range (N_Y + 1), evalRealHom z (P.coeff j) * w ^ j := by
    conv_lhs => rw [hP]
    simp only [bivarEvalR, map_sum, map_mul, map_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [bivarEvalRHom]
  rw [hev]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [evalRealHom_eq_sum_range z (P.coeff j) ((natDegree_coeff_le_degXR P j).trans hNX),
    Finset.sum_mul]

@[simp]
theorem bivarEvalR_zero (z w : ℂ) : bivarEvalR z w 0 = 0 := by simp [bivarEvalR]

@[simp]
theorem bivarEvalR_one (z w : ℂ) : bivarEvalR z w 1 = 1 := by simp [bivarEvalR]

theorem bivarEvalR_add (z w : ℂ) (P Q : Polynomial (Polynomial ℝ)) :
    bivarEvalR z w (P + Q) = bivarEvalR z w P + bivarEvalR z w Q := by simp [bivarEvalR]

theorem bivarEvalR_mul (z w : ℂ) (P Q : Polynomial (Polynomial ℝ)) :
    bivarEvalR z w (P * Q) = bivarEvalR z w P * bivarEvalR z w Q := by simp [bivarEvalR]

theorem bivarEvalR_C (z w : ℂ) (p : Polynomial ℝ) :
    bivarEvalR z w (Polynomial.C p) = evalRealHom z p := by
  simp [bivarEvalR, bivarEvalRHom]

@[simp]
theorem evalCurveR_zero_arg (α : ℝ) (x y : ℂ) (P : Polynomial (Polynomial ℝ)) :
    evalCurveR α x y P 0 = bivarEvalR x y P := by
  simp [evalCurveR]

theorem evalCurveR_add (α : ℝ) (x y : ℂ) (P Q : Polynomial (Polynomial ℝ)) (u : ℂ) :
    evalCurveR α x y (P + Q) u = evalCurveR α x y P u + evalCurveR α x y Q u :=
  bivarEvalR_add _ _ P Q

theorem evalCurveR_mul (α : ℝ) (x y : ℂ) (P Q : Polynomial (Polynomial ℝ)) (u : ℂ) :
    evalCurveR α x y (P * Q) u = evalCurveR α x y P u * evalCurveR α x y Q u :=
  bivarEvalR_mul _ _ P Q

theorem evalCurveR_eq_sum_range (α : ℝ) (x y : ℂ) (P : Polynomial (Polynomial ℝ))
    {N_X N_Y : ℕ} (hNX : degXR P ≤ N_X) (hNY : degYR P ≤ N_Y) (u : ℂ) :
    evalCurveR α x y P u =
      ∑ j ∈ Finset.range (N_Y + 1), ∑ i ∈ Finset.range (N_X + 1),
        (((P.coeff j).coeff i : ℝ) : ℂ) * x ^ i * y ^ j *
          Complex.exp (((((i : ℝ) + (j : ℝ) * α : ℝ) : ℂ)) * u) := by
  unfold evalCurveR
  rw [bivarEvalR_eq_sum_range _ _ P hNX hNY]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have hexp : Complex.exp ((i : ℂ) * u) * Complex.exp ((j : ℂ) * ((α : ℂ) * u)) =
      Complex.exp (((((i : ℝ) + (j : ℝ) * α : ℝ) : ℂ)) * u) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc (((P.coeff j).coeff i : ℝ) : ℂ) * (x ^ i * Complex.exp ((i : ℂ) * u)) *
        (y ^ j * Complex.exp ((j : ℂ) * ((α : ℂ) * u)))
      = (((P.coeff j).coeff i : ℝ) : ℂ) * x ^ i * y ^ j *
          (Complex.exp ((i : ℂ) * u) * Complex.exp ((j : ℂ) * ((α : ℂ) * u))) := by ring
    _ = (((P.coeff j).coeff i : ℝ) : ℂ) * x ^ i * y ^ j *
          Complex.exp (((((i : ℝ) + (j : ℝ) * α : ℝ) : ℂ)) * u) := by rw [hexp]

theorem hasDerivAt_evalCurveR (α : ℝ) (x y : ℂ) (P : Polynomial (Polynomial ℝ)) (u : ℂ) :
    HasDerivAt (evalCurveR α x y P) (evalCurveR α x y (eulerDerivR α P) u) u := by
  have hfunP : evalCurveR α x y P = fun v =>
      ∑ j ∈ Finset.range (degYR P + 1), ∑ i ∈ Finset.range (degXR P + 1),
        (((P.coeff j).coeff i : ℝ) : ℂ) * x ^ i * y ^ j *
          Complex.exp (((((i : ℝ) + (j : ℝ) * α : ℝ) : ℂ)) * v) := by
    funext v
    exact evalCurveR_eq_sum_range α x y P le_rfl le_rfl v
  have hfunD : evalCurveR α x y (eulerDerivR α P) u =
      ∑ j ∈ Finset.range (degYR P + 1), ∑ i ∈ Finset.range (degXR P + 1),
        ((((eulerDerivR α P).coeff j).coeff i : ℝ) : ℂ) * x ^ i * y ^ j *
          Complex.exp (((((i : ℝ) + (j : ℝ) * α : ℝ) : ℂ)) * u) :=
    evalCurveR_eq_sum_range α x y (eulerDerivR α P)
      (degXR_eulerDerivR_le α P) (degYR_eulerDerivR_le α P) u
  rw [hfunP, hfunD]
  refine HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun i _ => ?_
  have hlin : HasDerivAt (fun v : ℂ => (((i : ℝ) + (j : ℝ) * α : ℝ) : ℂ) * v)
      (((i : ℝ) + (j : ℝ) * α : ℝ) : ℂ) u := by
    simpa using (hasDerivAt_id u).const_mul (((i : ℝ) + (j : ℝ) * α : ℝ) : ℂ)
  have hexp := (Complex.hasDerivAt_exp ((((i : ℝ) + (j : ℝ) * α : ℝ) : ℂ) * u)).comp u hlin
  have hmul := hexp.const_mul ((((P.coeff j).coeff i : ℝ) : ℂ) * x ^ i * y ^ j)
  refine hmul.congr_deriv ?_
  rw [coeff_coeff_eulerDerivR]
  push_cast
  ring

theorem differentiable_evalCurveR (α : ℝ) (x y : ℂ) (P : Polynomial (Polynomial ℝ)) :
    Differentiable ℂ (evalCurveR α x y P) :=
  fun u => (hasDerivAt_evalCurveR α x y P u).differentiableAt

theorem contDiff_evalCurveR (α : ℝ) (x y : ℂ) (P : Polynomial (Polynomial ℝ)) :
    ContDiff ℂ ⊤ (evalCurveR α x y P) :=
  (differentiable_evalCurveR α x y P).contDiff

theorem deriv_evalCurveR (α : ℝ) (x y : ℂ) (P : Polynomial (Polynomial ℝ)) :
    deriv (evalCurveR α x y P) = evalCurveR α x y (eulerDerivR α P) :=
  funext fun u => (hasDerivAt_evalCurveR α x y P u).deriv

theorem iteratedDeriv_evalCurveR (α : ℝ) (x y : ℂ) (P : Polynomial (Polynomial ℝ)) (t : ℕ) :
    iteratedDeriv t (evalCurveR α x y P) = evalCurveR α x y ((eulerDerivR α)^[t] P) := by
  induction t generalizing P with
  | zero => simp
  | succ t ih =>
    rw [iteratedDeriv_succ', deriv_evalCurveR, ih, Function.iterate_succ_apply]

theorem iteratedDeriv_evalCurveR_zero (α : ℝ) (x y : ℂ) (P : Polynomial (Polynomial ℝ)) (t : ℕ) :
    iteratedDeriv t (evalCurveR α x y P) 0 = bivarEvalR x y ((eulerDerivR α)^[t] P) := by
  rw [iteratedDeriv_evalCurveR, evalCurveR_zero_arg]

theorem dvd_X_sub_C_pow_of_iteratedDeriv_comp_exp_eq_zero_complex :
    ∀ (k : ℕ) (f : Polynomial ℂ) {x₀ w : ℂ},
      x₀ ≠ 0 → w ≠ 0 →
      (∀ t < k, iteratedDeriv t (fun u : ℂ => f.eval (x₀ * Complex.exp (w * u))) 0 = 0) →
      (Polynomial.X - Polynomial.C x₀) ^ k ∣ f := by
  intro k
  induction k with
  | zero =>
    intro f x₀ w _ _ _
    simp
  | succ k ih =>
    intro f x₀ w hx₀ hw hvan
    have hroot : f.IsRoot x₀ := by
      have h0 := hvan 0 (Nat.zero_lt_succ k)
      simpa using h0
    obtain ⟨g, hfg⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    subst f
    let phi : ℂ → ℂ := fun u => x₀ * Complex.exp (w * u) - x₀
    let h : ℂ → ℂ := fun u => g.eval (x₀ * Complex.exp (w * u))
    have hcomp_eq : (fun u : ℂ => ((Polynomial.X - Polynomial.C x₀) * g).eval (x₀ * Complex.exp (w * u))) =
        phi * h := by
      funext u
      simp [phi, h, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hphi_diff : Differentiable ℂ phi := by
      intro u
      exact ((differentiableAt_const x₀).mul ((Complex.differentiable_exp.comp
        ((differentiable_const w).mul differentiable_id)) u)).sub (differentiableAt_const x₀)
    have hh_diff : Differentiable ℂ h :=
      g.differentiable.comp ((differentiable_const x₀).mul
        (Complex.differentiable_exp.comp ((differentiable_const w).mul differentiable_id)))
    have hphi_sm : ContDiff ℂ ⊤ phi := hphi_diff.contDiff
    have hh_sm : ContDiff ℂ ⊤ h := hh_diff.contDiff
    have hphi0 : phi 0 = 0 := by simp [phi]
    have hderiv_phi0 : deriv phi 0 = w * x₀ := by
      have hd : HasDerivAt phi (w * x₀) 0 := by
        have hlin : HasDerivAt (fun u : ℂ => w * u) w 0 := by
          simpa using (hasDerivAt_id (0 : ℂ)).const_mul w
        have hexp := (Complex.hasDerivAt_exp (w * 0)).comp (0 : ℂ) hlin
        have hmul := (hexp.const_mul x₀).sub (hasDerivAt_const (0 : ℂ) x₀)
        refine hmul.congr_deriv ?_
        simp [mul_comm]
      exact hd.deriv
    have hderiv_phi0_ne : deriv phi 0 ≠ 0 := by
      rw [hderiv_phi0]
      exact mul_ne_zero hw hx₀
    have hg_van : ∀ m : ℕ, m < k → iteratedDeriv m h 0 = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ihm =>
        intro hm
        have hmul0 := hvan (m + 1) (Nat.succ_lt_succ hm)
        rw [hcomp_eq, iteratedDeriv_mul (hphi_sm.contDiffAt.of_le le_top)
          (hh_sm.contDiffAt.of_le le_top)] at hmul0
        rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hmul0
        have h0_term : (((m + 1).choose 0 : ℂ) * iteratedDeriv 0 phi 0 * iteratedDeriv (m + 1 - 0) h 0) = 0 := by
          simp [iteratedDeriv_zero, hphi0]
        have hhi_sum : (∑ x ∈ Finset.range m,
            ((m + 1).choose (x + 1 + 1) : ℂ) * iteratedDeriv (x + 1 + 1) phi 0 *
              iteratedDeriv (m + 1 - (x + 1 + 1)) h 0) = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          have hx_lt : x < m := Finset.mem_range.mp hx
          have hsub_lt : m + 1 - (x + 1 + 1) < m := by omega
          rw [ihm _ hsub_lt (lt_trans hsub_lt hm), mul_zero]
        rw [h0_term, add_zero, hhi_sum, zero_add] at hmul0
        simp only [zero_add, Nat.choose_one_right, Nat.add_sub_cancel, iteratedDeriv_one, Nat.cast_add,
          Nat.cast_one] at hmul0
        have hne_m1 : ((m : ℂ) + 1) ≠ 0 := by
          exact_mod_cast Nat.succ_ne_zero m
        exact (mul_eq_zero.mp hmul0).resolve_left (mul_ne_zero hne_m1 hderiv_phi0_ne)
    have hg_dvd := ih g hx₀ hw hg_van
    rw [pow_succ']
    exact mul_dvd_mul_left _ hg_dvd

theorem not_dvd_eulerDerivR_of_irreducible {α : ℝ} (hα : Irrational α)
    {Q : Polynomial (Polynomial ℝ)} (hQ_irr : Irreducible Q)
    (hQ_X : 1 ≤ degXR Q) (hQ_Y : 1 ≤ degYR Q) :
    ¬ Q ∣ eulerDerivR α Q := by
  intro ⟨R, hR⟩
  have hQ0 : Q ≠ 0 := hQ_irr.ne_zero
  have hDQ0 : eulerDerivR α Q ≠ 0 := by
    intro h0
    have hleadY : Q.coeff (degYR Q) ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
    let i₀ := (Q.coeff (degYR Q)).natDegree
    have hleadX : (Q.coeff (degYR Q)).coeff i₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hleadY
    have hcoeff0 := congrArg (fun P : Polynomial (Polynomial ℝ) => (P.coeff (degYR Q)).coeff i₀) h0
    rw [coeff_coeff_eulerDerivR, Polynomial.coeff_zero, Polynomial.coeff_zero] at hcoeff0
    have hw_pos : ((i₀ : ℝ) + (degYR Q : ℝ) * α) ≠ 0 := by
      intro heq
      have h00 := weight_inj_of_irrational hα
        (show (i₀ : ℝ) + (degYR Q : ℝ) * α = ((0 : ℕ) : ℝ) + ((0 : ℕ) : ℝ) * α by simpa using heq)
      omega
    exact (mul_ne_zero hw_pos hleadX) hcoeff0
  have hR0 : R ≠ 0 := fun h0 => hDQ0 (by simp [h0] at hR; exact hR)
  have hR_degX : degXR R = 0 := by
    have h := degXR_eulerDerivR_le α Q
    rw [hR, degXR_mul hQ0 hR0] at h
    omega
  have hR_degY : degYR R = 0 := by
    have h := degYR_eulerDerivR_le α Q
    rw [hR, degYR_mul hQ0 hR0] at h
    omega
  obtain ⟨rPoly, hrPoly⟩ := Polynomial.natDegree_eq_zero.mp hR_degY
  have hrPoly_deg : rPoly.natDegree = 0 := by
    have := degXR_C rPoly
    rw [hrPoly] at this
    omega
  obtain ⟨lam, hlam⟩ := Polynomial.natDegree_eq_zero.mp hrPoly_deg
  have hR_eq : R = Polynomial.C (Polynomial.C lam) := by rw [← hrPoly, ← hlam]
  have hlam_all : ∀ j i, (Q.coeff j).coeff i ≠ 0 → ((i : ℝ) + (j : ℝ) * α) = lam := by
    intro j i hij
    have heq := congrArg (fun P : Polynomial (Polynomial ℝ) => (P.coeff j).coeff i) hR
    rw [coeff_coeff_eulerDerivR, hR_eq, mul_comm Q _, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul] at heq
    exact mul_right_cancel₀ hij heq
  have hj₀_ne : Q.coeff (degYR Q) ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
  let i₀ := (Q.coeff (degYR Q)).natDegree
  have hi₀_ne : (Q.coeff (degYR Q)).coeff i₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hj₀_ne
  have hlam_eq : ((i₀ : ℝ) + (degYR Q : ℝ) * α) = lam := hlam_all (degYR Q) i₀ hi₀_ne
  have hunique : ∀ j i, (Q.coeff j).coeff i ≠ 0 → i = i₀ ∧ j = degYR Q := by
    intro j i hij
    exact weight_inj_of_irrational hα ((hlam_all j i hij).trans hlam_eq.symm)
  have hQ_mono : Q = Polynomial.C (Polynomial.C ((Q.coeff (degYR Q)).coeff i₀) * Polynomial.X ^ i₀) *
      Polynomial.X ^ (degYR Q) := by
    ext j i
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with hj
    · subst hj
      rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs with hi
      · subst hi; rfl
      · by_contra hne
        exact hi (hunique (degYR Q) i hne).1
    · rw [Polynomial.coeff_zero]
      by_contra hne
      exact hj (hunique j i hne).2
  have hi₀_eq : i₀ = degXR Q := by
    by_contra hne
    have hdegX_mono : degXR Q ≤ i₀ := by
      rw [hQ_mono]
      refine degXR_le_iff.mpr fun j => ?_
      rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs
      · exact Polynomial.natDegree_C_mul_X_pow_le _ _
      · simp
    have := natDegree_coeff_le_degXR Q (degYR Q)
    omega
  have hi₀_pos : 1 ≤ i₀ := by omega
  have hsplit : Q = Polynomial.C (Polynomial.X : Polynomial ℝ) *
      (Polynomial.C (Polynomial.C ((Q.coeff (degYR Q)).coeff i₀) * Polynomial.X ^ (i₀ - 1)) *
        Polynomial.X ^ (degYR Q)) := by
    have hi₀_add : i₀ = 1 + (i₀ - 1) := by omega
    have hpow_split : Polynomial.C ((Q.coeff (degYR Q)).coeff i₀) * Polynomial.X ^ i₀ =
        Polynomial.X * (Polynomial.C ((Q.coeff (degYR Q)).coeff i₀) * Polynomial.X ^ (i₀ - 1)) := by
      nth_rw 2 [hi₀_add]
      rw [pow_add, pow_one]
      ring
    calc Q = Polynomial.C (Polynomial.C ((Q.coeff (degYR Q)).coeff i₀) * Polynomial.X ^ i₀) *
          Polynomial.X ^ (degYR Q) := hQ_mono
      _ = Polynomial.C (Polynomial.X *
            (Polynomial.C ((Q.coeff (degYR Q)).coeff i₀) * Polynomial.X ^ (i₀ - 1))) *
          Polynomial.X ^ (degYR Q) := by rw [hpow_split]
      _ = Polynomial.C (Polynomial.X : Polynomial ℝ) *
          (Polynomial.C (Polynomial.C ((Q.coeff (degYR Q)).coeff i₀) * Polynomial.X ^ (i₀ - 1)) *
            Polynomial.X ^ (degYR Q)) := by rw [map_mul, mul_assoc]
  rcases hQ_irr.isUnit_or_isUnit hsplit with hu1 | hu2
  · rcases (isUnit_bivarR_iff _).mp hu1 with ⟨c, _, hc⟩
    have hdegc := congrArg degXR hc
    rw [degXR_C, Polynomial.natDegree_X, degXR_C, Polynomial.natDegree_C] at hdegc
    omega
  · have hC0 : Polynomial.C ((Q.coeff (degYR Q)).coeff i₀) * Polynomial.X ^ (i₀ - 1) ≠ 0 :=
      mul_ne_zero (Polynomial.C_ne_zero.mpr hi₀_ne) (pow_ne_zero _ Polynomial.X_ne_zero)
    have hdeg_pos : degYR (Polynomial.C (Polynomial.C ((Q.coeff (degYR Q)).coeff i₀) *
        Polynomial.X ^ (i₀ - 1)) * Polynomial.X ^ (degYR Q)) = degYR Q := by
      rw [degYR_mul (Polynomial.C_ne_zero.mpr hC0) (pow_ne_zero _ Polynomial.X_ne_zero),
        degYR_C, zero_add]
      exact Polynomial.natDegree_X_pow (degYR Q)
    rcases (isUnit_bivarR_iff _).mp hu2 with ⟨c, _, hc⟩
    have hdegc := congrArg degYR hc
    rw [hdeg_pos, degYR_C] at hdegc
    omega

theorem exists_iteratedDeriv_evalCurveR_ne_zero {α : ℝ} (hα : Irrational α)
    {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    {Q : Polynomial (Polynomial ℝ)} (hQ : Q ≠ 0) :
    ∃ t : ℕ, iteratedDeriv t (evalCurveR α x y Q) 0 ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  have hdegX_t : ∀ t : ℕ, degXR ((eulerDerivR α)^[t] Q) ≤ degXR Q := by
    intro t
    induction t with
    | zero => exact le_rfl
    | succ t iht =>
      rw [Function.iterate_succ_apply']
      exact (degXR_eulerDerivR_le α _).trans iht
  have hdegY_t : ∀ t : ℕ, degYR ((eulerDerivR α)^[t] Q) ≤ degYR Q := by
    intro t
    induction t with
    | zero => exact le_rfl
    | succ t iht =>
      rw [Function.iterate_succ_apply']
      exact (degYR_eulerDerivR_le α _).trans iht
  have heval_sum : ∀ g : Polynomial ℂ,
      ∑ j ∈ Finset.range (degYR Q + 1), ∑ i ∈ Finset.range (degXR Q + 1),
        (((Q.coeff j).coeff i : ℝ) : ℂ) * x ^ i * y ^ j *
          g.eval ((((i : ℝ) + (j : ℝ) * α : ℝ) : ℂ)) = 0 := by
    intro g
    rw [g.as_sum_range_C_mul_X_pow]
    simp_rw [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    have hswap : ∑ j ∈ Finset.range (degYR Q + 1), ∑ i ∈ Finset.range (degXR Q + 1),
        (((Q.coeff j).coeff i : ℝ) : ℂ) * x ^ i * y ^ j *
          ∑ t ∈ Finset.range (g.natDegree + 1), g.coeff t * ((((i : ℝ) + (j : ℝ) * α : ℝ) : ℂ)) ^ t =
        ∑ t ∈ Finset.range (g.natDegree + 1), g.coeff t *
          (∑ j ∈ Finset.range (degYR Q + 1), ∑ i ∈ Finset.range (degXR Q + 1),
            ((((((eulerDerivR α)^[t] Q).coeff j).coeff i : ℝ) : ℂ)) * x ^ i * y ^ j) := by
      calc ∑ j ∈ Finset.range (degYR Q + 1), ∑ i ∈ Finset.range (degXR Q + 1),
            (((Q.coeff j).coeff i : ℝ) : ℂ) * x ^ i * y ^ j *
              ∑ t ∈ Finset.range (g.natDegree + 1), g.coeff t * ((((i : ℝ) + (j : ℝ) * α : ℝ) : ℂ)) ^ t
          = ∑ j ∈ Finset.range (degYR Q + 1), ∑ i ∈ Finset.range (degXR Q + 1),
              ∑ t ∈ Finset.range (g.natDegree + 1),
                (((Q.coeff j).coeff i : ℝ) : ℂ) * x ^ i * y ^ j *
                  (g.coeff t * ((((i : ℝ) + (j : ℝ) * α : ℝ) : ℂ)) ^ t) := by
            simp_rw [Finset.mul_sum]
        _ = ∑ j ∈ Finset.range (degYR Q + 1), ∑ t ∈ Finset.range (g.natDegree + 1),
              ∑ i ∈ Finset.range (degXR Q + 1),
                (((Q.coeff j).coeff i : ℝ) : ℂ) * x ^ i * y ^ j *
                  (g.coeff t * ((((i : ℝ) + (j : ℝ) * α : ℝ) : ℂ)) ^ t) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = ∑ t ∈ Finset.range (g.natDegree + 1), ∑ j ∈ Finset.range (degYR Q + 1),
              ∑ i ∈ Finset.range (degXR Q + 1),
                (((Q.coeff j).coeff i : ℝ) : ℂ) * x ^ i * y ^ j *
                  (g.coeff t * ((((i : ℝ) + (j : ℝ) * α : ℝ) : ℂ)) ^ t) := Finset.sum_comm
        _ = ∑ t ∈ Finset.range (g.natDegree + 1), g.coeff t *
              (∑ j ∈ Finset.range (degYR Q + 1), ∑ i ∈ Finset.range (degXR Q + 1),
                ((((((eulerDerivR α)^[t] Q).coeff j).coeff i : ℝ) : ℂ)) * x ^ i * y ^ j) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            symm
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [coeff_coeff_iterate_eulerDerivR]
            push_cast
            ring
    rw [hswap]
    refine Finset.sum_eq_zero fun t _ => ?_
    have hbt := bivarEvalR_eq_sum_range x y ((eulerDerivR α)^[t] Q) (hdegX_t t) (hdegY_t t)
    have ht0 := hall t
    rw [iteratedDeriv_evalCurveR_zero, hbt] at ht0
    rw [ht0, mul_zero]
  let S : Finset (ℕ × ℕ) := Finset.range (degYR Q + 1) ×ˢ Finset.range (degXR Q + 1)
  have hQ_leadY : Q.coeff (degYR Q) ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
  let i₀ := (Q.coeff (degYR Q)).natDegree
  have hQ_leadX : (Q.coeff (degYR Q)).coeff i₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_leadY
  let p₀ : ℕ × ℕ := (degYR Q, i₀)
  have hp₀_mem : p₀ ∈ S := Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_self _),
     Finset.mem_range.mpr (Nat.lt_succ_of_le (natDegree_coeff_le_degXR Q (degYR Q)))⟩
  let lam : ℕ × ℕ → ℂ := fun p => ((((p.2 : ℝ) + (p.1 : ℝ) * α : ℝ) : ℂ))
  let g : Polynomial ℂ := ∏ q ∈ S.erase p₀, (Polynomial.X - Polynomial.C (lam q))
  have hg_sum := heval_sum g
  rw [← Finset.sum_product'] at hg_sum
  change ∑ p ∈ S, (((Q.coeff p.1).coeff p.2 : ℝ) : ℂ) * x ^ p.2 * y ^ p.1 * g.eval (lam p) = 0 at hg_sum
  have hzero_other : ∀ p ∈ S, p ≠ p₀ → g.eval (lam p) = 0 := by
    intro p hp hp_ne
    have hp_er : p ∈ S.erase p₀ := Finset.mem_erase.mpr ⟨hp_ne, hp⟩
    dsimp [g]
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero hp_er (by simp)
  rw [Finset.sum_eq_single p₀ (fun p hp hp_ne => by rw [hzero_other p hp hp_ne, mul_zero])
    (fun h => absurd hp₀_mem h)] at hg_sum
  have hcoef_ne : (((Q.coeff p₀.1).coeff p₀.2 : ℝ) : ℂ) * x ^ p₀.2 * y ^ p₀.1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hQ_leadX) (pow_ne_zero _ hx))
      (pow_ne_zero _ hy)
  have hg_p₀_ne : g.eval (lam p₀) ≠ 0 := by
    dsimp [g]
    rw [Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun q hq => ?_
    have hq_ne : q ≠ p₀ := (Finset.mem_erase.mp hq).1
    intro hsub
    have hlam_eq : lam p₀ = lam q := sub_eq_zero.mp (by simpa using hsub)
    have hreal_eq : (p₀.2 : ℝ) + (p₀.1 : ℝ) * α = (q.2 : ℝ) + (q.1 : ℝ) * α :=
      Complex.ofReal_injective hlam_eq
    obtain ⟨hi, hj⟩ := weight_inj_of_irrational hα hreal_eq
    exact hq_ne (Prod.ext hj.symm hi.symm)
  exact (mul_ne_zero hcoef_ne hg_p₀_ne) hg_sum

private theorem natDegree_det_le_sum_col_R {k : ℕ} (M : Matrix (Fin k) (Fin k) (Polynomial ℝ))
    (b : Fin k → ℕ) (h : ∀ i j, (M i j).natDegree ≤ b j) :
    M.det.natDegree ≤ ∑ j : Fin k, b j := by
  rw [Matrix.det_apply']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine (Polynomial.natDegree_mul_le).trans ?_
  have h1 : ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : Polynomial ℝ)).natDegree = 0 := by
    rw [← Polynomial.C_eq_intCast]
    exact Polynomial.natDegree_C _
  rw [h1, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i : Fin k, (M (σ i) i).natDegree
      ≤ ∑ i : Fin k, b i := Finset.sum_le_sum fun i _ => h _ _

private theorem sylvester_entry_natDegree_le_R (P Q : Polynomial (Polynomial ℝ))
    (m n : ℕ) (i : Fin (m + n)) (j : Fin (m + n)) :
    ((P.sylvester Q m n) i j).natDegree ≤
      Fin.addCases (fun _ => degXR Q) (fun _ => degXR P) j := by
  induction j using Fin.addCases with
  | left j₁ =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact natDegree_coeff_le_degXR Q _
    · simp
  | right j₂ =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact natDegree_coeff_le_degXR P _
    · simp

theorem natDegree_resYR_le (P Q : Polynomial (Polynomial ℝ)) :
    (resYR P Q).natDegree ≤ degXR P * degYR Q + degXR Q * degYR P := by
  rw [resYR, Polynomial.resultant]
  refine (natDegree_det_le_sum_col_R _ _ (sylvester_entry_natDegree_le_R P Q P.natDegree Q.natDegree)).trans ?_
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  change P.natDegree * degXR Q + Q.natDegree * degXR P ≤ degXR P * degYR Q + degXR Q * degYR P
  unfold degYR
  ring_nf
  exact le_rfl

theorem exists_bezout_resYR (P Q : Polynomial (Polynomial ℝ)) (hdeg : 0 < degYR P + degYR Q) :
    ∃ U V : Polynomial (Polynomial ℝ), Polynomial.C (resYR P Q) = U * P + V * Q :=
  ⟨sylvesterBezoutA P Q P.natDegree Q.natDegree hdeg,
   sylvesterBezoutB P Q P.natDegree Q.natDegree hdeg,
   (sylvester_bezout P Q le_rfl le_rfl hdeg).symm⟩

theorem resYR_ne_zero_of_isRelPrime {P Q : Polynomial (Polynomial ℝ)} (hrel : IsRelPrime P Q) :
    resYR P Q ≠ 0 := by
  classical
  let K := FractionRing (Polynomial ℝ)
  let toK : Polynomial ℝ →+* K := algebraMap (Polynomial ℝ) K
  have hinj : Function.Injective toK := IsFractionRing.injective (Polynomial ℝ) K
  intro hres
  have hresK : (P.map toK).resultant (Q.map toK) = 0 := by
    rw [Polynomial.natDegree_map_eq_of_injective hinj, Polynomial.natDegree_map_eq_of_injective hinj,
      Polynomial.resultant_map_map, ← resYR, hres, map_zero]
  obtain ⟨hne, hnc⟩ := Polynomial.resultant_eq_zero_iff.mp hresK
  let g : Polynomial K := EuclideanDomain.gcd (P.map toK) (Q.map toK)
  have hg_dvdP : g ∣ P.map toK := EuclideanDomain.gcd_dvd_left _ _
  have hg_dvdQ : g ∣ Q.map toK := EuclideanDomain.gcd_dvd_right _ _
  have hg_nu : ¬ IsUnit g := by
    intro hgu
    apply hnc
    rcases hgu.exists_left_inv with ⟨u, hu⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab (P.map toK) (Q.map toK)
    refine ⟨u * EuclideanDomain.gcdA (P.map toK) (Q.map toK),
      u * EuclideanDomain.gcdB (P.map toK) (Q.map toK), ?_⟩
    calc (u * EuclideanDomain.gcdA (P.map toK) (Q.map toK)) * (P.map toK) +
          (u * EuclideanDomain.gcdB (P.map toK) (Q.map toK)) * (Q.map toK)
        = u * ((P.map toK) * EuclideanDomain.gcdA (P.map toK) (Q.map toK) +
            (Q.map toK) * EuclideanDomain.gcdB (P.map toK) (Q.map toK)) := by ring
      _ = u * g := by rw [← hbez]
      _ = 1 := hu
  have hg0 : g ≠ 0 := by
    intro hz
    rw [hz] at hg_dvdP hg_dvdQ
    have hP0 : P.map toK = 0 := zero_dvd_iff.mp hg_dvdP
    have hQ0 : Q.map toK = 0 := zero_dvd_iff.mp hg_dvdQ
    exact hne.elim (fun h => h hP0) (fun h => h hQ0)
  let gInt := IsLocalization.integerNormalization (nonZeroDivisors (Polynomial ℝ)) g
  let g₀ : Polynomial (Polynomial ℝ) := gInt.primPart
  have hg₀_prim : g₀.IsPrimitive := gInt.isPrimitive_primPart
  have hg₀_nu : ¬ IsUnit g₀ := by
    intro hu
    exact hg_nu (Polynomial.isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart hg0 hu)
  have hg₀_dvd_g : g₀.map toK ∣ g := by
    obtain ⟨b, hb, hbg⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors (Polynomial ℝ)) g
    have hb0 : toK b ≠ 0 := by
      intro hz
      exact (nonZeroDivisors.ne_zero hb) (hinj (hz.trans (map_zero toK).symm))
    have hmap : gInt.map toK = Polynomial.C (toK b) * g := by
      rw [Algebra.smul_def, Polynomial.algebraMap_apply] at hbg
      exact hbg
    have heq : Polynomial.C (toK gInt.content) * g₀.map toK = Polynomial.C (toK b) * g := by
      rw [← hmap, ← Polynomial.map_C, ← Polynomial.map_mul, ← gInt.eq_C_content_mul_primPart]
    refine ⟨Polynomial.C ((toK b)⁻¹ * toK gInt.content), ?_⟩
    have hinv : Polynomial.C (toK b)⁻¹ * Polynomial.C (toK b) = 1 := by
      rw [← map_mul Polynomial.C, inv_mul_cancel₀ hb0, map_one]
    calc g = Polynomial.C (toK b)⁻¹ * (Polynomial.C (toK b) * g) := by rw [← mul_assoc, hinv, one_mul]
      _ = Polynomial.C (toK b)⁻¹ * (Polynomial.C (toK gInt.content) * g₀.map toK) := by rw [heq]
      _ = g₀.map toK * Polynomial.C ((toK b)⁻¹ * toK gInt.content) := by
          rw [← mul_assoc, ← map_mul Polynomial.C, mul_comm]
  have hdvdP : g₀ ∣ P := hg₀_prim.dvd_of_fraction_map_dvd_fraction_map (hg₀_dvd_g.trans hg_dvdP)
  have hdvdQ : g₀ ∣ Q := hg₀_prim.dvd_of_fraction_map_dvd_fraction_map (hg₀_dvd_g.trans hg_dvdQ)
  exact hg₀_nu (hrel hdvdP hdvdQ)

theorem resYR_ne_zero_of_irreducible_not_dvd {Q P : Polynomial (Polynomial ℝ)}
    (hQ : Irreducible Q) (_hdeg : 1 ≤ degYR Q) (hdvd : ¬ Q ∣ P) :
    resYR Q P ≠ 0 :=
  resYR_ne_zero_of_isRelPrime (hQ.isRelPrime_iff_not_dvd.mpr hdvd)

theorem irreducible_sum_vanishOrder_le_alg {L₁ L₂ S₁ : ℕ}
    {α_r β_r : ℝ} (hα_irr : Irrational α_r) (hα : 1 < α_r) (hβ : 1 < β_r)
    (hfreq : Function.Injective (fun p : Fin L₁ × Fin L₂ =>
      (p.1.1 : ℝ) * Real.log α_r + (p.2.1 : ℝ) * Real.log β_r))
    {Q : Polynomial (Polynomial ℝ)} (hQ_irr : Irreducible Q)
    (hQX_lt : degXR Q < L₁) (hQY_lt : degYR Q < L₂) :
    let hne : ∀ s : ℕ, ∃ t : ℕ,
        iteratedDeriv t (evalCurveR α_r ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) Q) 0 ≠ 0 :=
      fun s => exists_iteratedDeriv_evalCurveR_ne_zero hα_irr
        (pow_ne_zero s (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hα).ne'))
        (pow_ne_zero s (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hβ).ne'))
        hQ_irr.ne_zero
    ∑ s ∈ Finset.range S₁,
        vanishOrder (evalCurveR α_r ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) Q) (hne s) ≤
      3 * degXR Q * degYR Q + degXR Q + degYR Q := by
  intro hne
  have hα_pos : 0 < α_r := zero_lt_one.trans hα
  have hβ_pos : 0 < β_r := zero_lt_one.trans hβ
  have hαC_inj : Set.InjOn (fun s : ℕ => ((α_r : ℂ) ^ s)) ((Finset.range S₁ : Finset ℕ) : Set ℕ) := by
    intro s₁ _ s₂ _ hsq
    have hnorm : α_r ^ s₁ = α_r ^ s₂ := by
      have hn := congrArg norm hsq
      simpa [norm_pow, Complex.norm_real, abs_of_pos hα_pos] using hn
    exact (pow_right_strictMono₀ hα).injective hnorm
  have hβC_inj : Set.InjOn (fun s : ℕ => ((β_r : ℂ) ^ s)) ((Finset.range S₁ : Finset ℕ) : Set ℕ) := by
    intro s₁ _ s₂ _ hsq
    have hnorm : β_r ^ s₁ = β_r ^ s₂ := by
      have hn := congrArg norm hsq
      simpa [norm_pow, Complex.norm_real, abs_of_pos hβ_pos] using hn
    exact (pow_right_strictMono₀ hβ).injective hnorm
  by_cases hQY0 : degYR Q = 0
  · obtain ⟨q, hq⟩ := Polynomial.natDegree_eq_zero.mp hQY0
    have hq_ne : q ≠ 0 := fun h0 => hQ_irr.ne_zero (by rw [← hq, h0]; simp)
    have hq_deg : q.natDegree = degXR Q := by
      have := degXR_C q
      rw [hq] at this
      exact this.symm
    let qC : Polynomial ℂ := q.map Complex.ofRealHom
    have hqC_ne : qC ≠ 0 :=
      (Polynomial.map_eq_zero_iff Complex.ofReal_injective).not.mpr hq_ne
    have hqC_deg : qC.natDegree = degXR Q := by
      rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective, hq_deg]
    have hdvd : ∀ s ∈ Finset.range S₁,
        (Polynomial.X - Polynomial.C ((α_r : ℂ) ^ s)) ^
          vanishOrder (evalCurveR α_r ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) Q) (hne s) ∣ qC := by
      intro s _
      refine dvd_X_sub_C_pow_of_iteratedDeriv_comp_exp_eq_zero_complex _ qC
        (pow_ne_zero s (Complex.ofReal_ne_zero.mpr hα_pos.ne')) one_ne_zero fun t ht => ?_
      have hfun : (fun u : ℂ => qC.eval ((α_r : ℂ) ^ s * Complex.exp ((1 : ℂ) * u))) =
          evalCurveR α_r ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) Q := by
        funext u
        rw [evalCurveR, ← hq, bivarEvalR_C, evalRealHom, one_mul]
        rfl
      rw [hfun]
      exact iteratedDeriv_lt_vanishOrder_eq_zero ht
    have hsum_le := sum_le_natDegree_of_dvd_X_sub_C_pow hqC_ne (Finset.range S₁)
      (fun s => (α_r : ℂ) ^ s) hαC_inj _ hdvd
    rw [hqC_deg] at hsum_le
    omega
  · have hQY_pos : 1 ≤ degYR Q := Nat.pos_of_ne_zero hQY0
    by_cases hQX0 : degXR Q = 0
    · let qY : Polynomial ℝ :=
        ∑ j ∈ Finset.range (degYR Q + 1), Polynomial.C ((Q.coeff j).coeff 0) * Polynomial.X ^ j
      have hQ_eq_qY : Q = qY.map Polynomial.C := by
        ext j i
        rw [Polynomial.coeff_map]
        cases i with
        | zero =>
          simp only [qY, Polynomial.coeff_C_zero, Polynomial.finsetSum_coeff,
            Polynomial.coeff_C_mul_X_pow]
          by_cases hj : j ≤ degYR Q
          · rw [Finset.sum_eq_single j]
            · simp
            · intro b _ hbj; simp [hbj.symm]
            · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hnot
          · have hj_gt : Q.natDegree < j := by unfold degYR at hj; omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj_gt, Polynomial.coeff_zero]
            symm
            refine Finset.sum_eq_zero fun b hb => ?_
            have hb_lt : b ≤ degYR Q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
            have hne : j ≠ b := by omega
            simp [hne]
        | succ k =>
          have hi_gt : (Q.coeff j).natDegree < k + 1 := by
            have := natDegree_coeff_le_degXR Q j
            omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi_gt, Polynomial.coeff_C_succ]
      have hqY_ne : qY ≠ 0 := fun h0 => hQ_irr.ne_zero (by simp [hQ_eq_qY, h0])
      have hqY_deg : qY.natDegree = degYR Q := by
        have hinjC : Function.Injective (Polynomial.C : ℝ → Polynomial ℝ) := Polynomial.C_injective
        have := congrArg degYR hQ_eq_qY
        unfold degYR at this ⊢
        rw [Polynomial.natDegree_map_eq_of_injective hinjC] at this
        exact this.symm
      let qYC : Polynomial ℂ := qY.map Complex.ofRealHom
      have hqYC_ne : qYC ≠ 0 :=
        (Polynomial.map_eq_zero_iff Complex.ofReal_injective).not.mpr hqY_ne
      have hqYC_deg : qYC.natDegree = degYR Q := by
        rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective, hqY_deg]
      have hdvd : ∀ s ∈ Finset.range S₁,
          (Polynomial.X - Polynomial.C ((β_r : ℂ) ^ s)) ^
            vanishOrder (evalCurveR α_r ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) Q) (hne s) ∣ qYC := by
        intro s _
        refine dvd_X_sub_C_pow_of_iteratedDeriv_comp_exp_eq_zero_complex _ qYC
          (pow_ne_zero s (Complex.ofReal_ne_zero.mpr hβ_pos.ne'))
          (Complex.ofReal_ne_zero.mpr hα_pos.ne') fun t ht => ?_
        have hfun : (fun u : ℂ => qYC.eval ((β_r : ℂ) ^ s * Complex.exp ((α_r : ℂ) * u))) =
            evalCurveR α_r ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) Q := by
          funext u
          rw [evalCurveR, hQ_eq_qY]
          have hcomp : (evalRealHom ((α_r : ℂ) ^ s * Complex.exp u)).comp
              (Polynomial.C : ℝ →+* Polynomial ℝ) = Complex.ofRealHom := by
            ext c
            simp [evalRealHom]
          change (qY.map Complex.ofRealHom).eval ((β_r : ℂ) ^ s * Complex.exp ((α_r : ℂ) * u)) =
            bivarEvalRHom ((α_r : ℂ) ^ s * Complex.exp u)
              ((β_r : ℂ) ^ s * Complex.exp ((α_r : ℂ) * u)) (qY.map Polynomial.C)
          simp only [bivarEvalRHom, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_map,
            hcomp]
          rfl
        rw [hfun]
        exact iteratedDeriv_lt_vanishOrder_eq_zero ht
      have hsum_le := sum_le_natDegree_of_dvd_X_sub_C_pow hqYC_ne (Finset.range S₁)
        (fun s => (β_r : ℂ) ^ s) hβC_inj _ hdvd
      rw [hqYC_deg] at hsum_le
      omega
    · have hQX_pos : 1 ≤ degXR Q := Nat.pos_of_ne_zero hQX0
      have hnot_dvd : ¬ Q ∣ eulerDerivR α_r Q :=
        not_dvd_eulerDerivR_of_irreducible hα_irr hQ_irr hQX_pos hQY_pos
      let R_Q : Polynomial ℝ := resYR Q (eulerDerivR α_r Q)
      have hR_ne : R_Q ≠ 0 := resYR_ne_zero_of_irreducible_not_dvd hQ_irr hQY_pos hnot_dvd
      have hR_deg : R_Q.natDegree ≤ 2 * degXR Q * degYR Q := by
        have h1 := natDegree_resYR_le Q (eulerDerivR α_r Q)
        have h2 := degXR_eulerDerivR_le α_r Q
        have h3 := degYR_eulerDerivR_le α_r Q
        calc R_Q.natDegree ≤ degXR Q * degYR (eulerDerivR α_r Q) +
              degXR (eulerDerivR α_r Q) * degYR Q := h1
          _ ≤ degXR Q * degYR Q + degXR Q * degYR Q :=
              Nat.add_le_add (Nat.mul_le_mul_left _ h3) (Nat.mul_le_mul_right _ h2)
          _ = 2 * degXR Q * degYR Q := by ring
      obtain ⟨U, V, hbez⟩ := exists_bezout_resYR Q (eulerDerivR α_r Q) (by omega)
      let RC : Polynomial ℂ := R_Q.map Complex.ofRealHom
      have hRC_ne : RC ≠ 0 :=
        (Polynomial.map_eq_zero_iff Complex.ofReal_injective).not.mpr hR_ne
      have hRC_deg : RC.natDegree ≤ 2 * degXR Q * degYR Q := by
        rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective]
        exact hR_deg
      have hdvd_tan : ∀ s ∈ Finset.range S₁,
          (Polynomial.X - Polynomial.C ((α_r : ℂ) ^ s)) ^
            (vanishOrder (evalCurveR α_r ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) Q) (hne s) - 1) ∣ RC := by
        intro s _
        let xs : ℂ := (α_r : ℂ) ^ s
        let ys : ℂ := (β_r : ℂ) ^ s
        refine dvd_X_sub_C_pow_of_iteratedDeriv_comp_exp_eq_zero_complex _ RC
          (pow_ne_zero s (Complex.ofReal_ne_zero.mpr hα_pos.ne')) one_ne_zero fun t ht => ?_
        have hfunRC : (fun u : ℂ => RC.eval (xs * Complex.exp ((1 : ℂ) * u))) =
            evalCurveR α_r xs ys (Polynomial.C R_Q) := by
          funext u
          simp only [evalCurveR, bivarEvalR_C, evalRealHom, RC, RingHom.comp_apply,
            Polynomial.coe_evalRingHom, Polynomial.coe_mapRingHom, one_mul]
        have hfunBez : evalCurveR α_r xs ys (Polynomial.C R_Q) =
            evalCurveR α_r xs ys U * evalCurveR α_r xs ys Q +
              evalCurveR α_r xs ys V * evalCurveR α_r xs ys (eulerDerivR α_r Q) := by
          funext u
          have hc := congrArg (fun P => evalCurveR α_r xs ys P u) hbez
          simpa [evalCurveR_add, evalCurveR_mul] using hc
        rw [hfunRC, hfunBez]
        have hU_sm : ContDiffAt ℂ t (evalCurveR α_r xs ys U) 0 :=
          ((contDiff_evalCurveR α_r xs ys U).of_le le_top).contDiffAt
        have hQ_sm : ContDiffAt ℂ t (evalCurveR α_r xs ys Q) 0 :=
          ((contDiff_evalCurveR α_r xs ys Q).of_le le_top).contDiffAt
        have hV_sm : ContDiffAt ℂ t (evalCurveR α_r xs ys V) 0 :=
          ((contDiff_evalCurveR α_r xs ys V).of_le le_top).contDiffAt
        have hDQ_sm : ContDiffAt ℂ t (evalCurveR α_r xs ys (eulerDerivR α_r Q)) 0 :=
          ((contDiff_evalCurveR α_r xs ys (eulerDerivR α_r Q)).of_le le_top).contDiffAt
        have hUQ_sm : ContDiffAt ℂ t (evalCurveR α_r xs ys U * evalCurveR α_r xs ys Q) 0 :=
          hU_sm.mul hQ_sm
        have hVDQ_sm : ContDiffAt ℂ t
            (evalCurveR α_r xs ys V * evalCurveR α_r xs ys (eulerDerivR α_r Q)) 0 :=
          hV_sm.mul hDQ_sm
        rw [iteratedDeriv_add hUQ_sm hVDQ_sm]
        have hterm1 : iteratedDeriv t (evalCurveR α_r xs ys U * evalCurveR α_r xs ys Q) 0 = 0 := by
          rw [iteratedDeriv_mul hU_sm hQ_sm]
          refine Finset.sum_eq_zero fun r hr => ?_
          have hr_le : r ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hsub_lt : t - r < vanishOrder (evalCurveR α_r ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) Q) (hne s) := by
            omega
          rw [show evalCurveR α_r xs ys Q = evalCurveR α_r ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) Q from rfl,
            iteratedDeriv_lt_vanishOrder_eq_zero hsub_lt, mul_zero]
        have hterm2 : iteratedDeriv t
            (evalCurveR α_r xs ys V * evalCurveR α_r xs ys (eulerDerivR α_r Q)) 0 = 0 := by
          rw [iteratedDeriv_mul hV_sm hDQ_sm]
          refine Finset.sum_eq_zero fun r hr => ?_
          have hr_le : r ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hDQ_eq : iteratedDeriv (t - r) (evalCurveR α_r xs ys (eulerDerivR α_r Q)) 0 =
              iteratedDeriv (t - r + 1) (evalCurveR α_r ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) Q) 0 := by
            rw [iteratedDeriv_evalCurveR, iteratedDeriv_evalCurveR, ← Function.iterate_succ_apply]
          have hsub_lt : t - r + 1 < vanishOrder (evalCurveR α_r ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) Q) (hne s) := by
            omega
          rw [hDQ_eq, iteratedDeriv_lt_vanishOrder_eq_zero hsub_lt, mul_zero]
        rw [hterm1, hterm2, add_zero]
      have htan_sum : ∑ s ∈ Finset.range S₁,
            (vanishOrder (evalCurveR α_r ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) Q) (hne s) - 1) ≤
          2 * degXR Q * degYR Q :=
        (sum_le_natDegree_of_dvd_X_sub_C_pow hRC_ne (Finset.range S₁)
          (fun s => (α_r : ℂ) ^ s) hαC_inj _ hdvd_tan).trans hRC_deg
      let Z₀ : Finset ℕ := (Finset.range S₁).filter
        (fun s => 1 ≤ vanishOrder (evalCurveR α_r ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) Q) (hne s))
      let M_dim := (degXR Q + 1) * (degYR Q + 1)
      let e_pair : Fin (degXR Q + 1) × Fin (degYR Q + 1) ≃ Fin M_dim := finProdFinEquiv
      let c_real : Fin M_dim → ℝ := fun idx =>
        let p := e_pair.symm idx
        (Q.coeff p.2.1).coeff p.1.1
      let ω_real : Fin M_dim → ℝ := fun idx =>
        let p := e_pair.symm idx
        (p.1.1 : ℝ) * Real.log α_r + (p.2.1 : ℝ) * Real.log β_r
      have hω_inj : Function.Injective ω_real := by
        intro idx₁ idx₂ h_eq
        let p₁ := e_pair.symm idx₁
        let p₂ := e_pair.symm idx₂
        let q₁ : Fin L₁ × Fin L₂ := (⟨p₁.1.1, by omega⟩, ⟨p₁.2.1, by omega⟩)
        let q₂ : Fin L₁ × Fin L₂ := (⟨p₂.1.1, by omega⟩, ⟨p₂.2.1, by omega⟩)
        have h_eq' : (q₁.1.1 : ℝ) * Real.log α_r + (q₁.2.1 : ℝ) * Real.log β_r =
            (q₂.1.1 : ℝ) * Real.log α_r + (q₂.2.1 : ℝ) * Real.log β_r := h_eq
        have hq := hfreq h_eq'
        have hp_eq : p₁ = p₂ := Prod.ext
          (Fin.ext (congrArg (fun q : Fin L₁ × Fin L₂ => q.1.1) hq))
          (Fin.ext (congrArg (fun q : Fin L₁ × Fin L₂ => q.2.1) hq))
        exact e_pair.symm.injective hp_eq
      have hc_ne : ∃ idx : Fin M_dim, c_real idx ≠ 0 := by
        have hleadY : Q.coeff (degYR Q) ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_irr.ne_zero
        let i₀ := (Q.coeff (degYR Q)).natDegree
        have hleadX : (Q.coeff (degYR Q)).coeff i₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hleadY
        let p : Fin (degXR Q + 1) × Fin (degYR Q + 1) :=
          (⟨i₀, Nat.lt_succ_of_le (natDegree_coeff_le_degXR Q (degYR Q))⟩,
           ⟨degYR Q, Nat.lt_succ_self _⟩)
        refine ⟨e_pair p, ?_⟩
        dsimp [c_real]
        rw [Equiv.symm_apply_apply]
        exact hleadX
      let Z_R : Finset ℝ := Z₀.image (Nat.cast : ℕ → ℝ)
      have hZ_R_van : ∀ x ∈ Z_R, ∑ idx : Fin M_dim, c_real idx * Real.exp (ω_real idx * x) = 0 := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨s, hsZ, rfl⟩
        have hs_ord : 1 ≤ vanishOrder (evalCurveR α_r ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) Q) (hne s) :=
          (Finset.mem_filter.mp hsZ).2
        have hev0 := iteratedDeriv_lt_vanishOrder_eq_zero (t := 0) hs_ord
        rw [iteratedDeriv_evalCurveR_zero, Function.iterate_zero_apply,
          bivarEvalR_eq_sum_range _ _ Q le_rfl le_rfl] at hev0
        have heq_sum :
            ((∑ idx : Fin M_dim, c_real idx * Real.exp (ω_real idx * (s : ℝ)) : ℝ) : ℂ) =
              ∑ j ∈ Finset.range (degYR Q + 1), ∑ i ∈ Finset.range (degXR Q + 1),
                (((Q.coeff j).coeff i : ℝ) : ℂ) * ((α_r : ℂ) ^ s) ^ i * ((β_r : ℂ) ^ s) ^ j := by
          push_cast
          rw [Fintype.sum_equiv e_pair.symm
            (fun idx : Fin M_dim =>
              (c_real idx : ℂ) * Complex.exp ((ω_real idx : ℂ) * (s : ℂ)))
            (fun p : Fin (degXR Q + 1) × Fin (degYR Q + 1) =>
              (((Q.coeff p.2.1).coeff p.1.1 : ℝ) : ℂ) *
                Complex.exp ((((p.1.1 : ℝ) * Real.log α_r + (p.2.1 : ℝ) * Real.log β_r) * (s : ℝ) : ℝ) : ℂ))
            (fun idx => by
              dsimp only [c_real, ω_real]
              push_cast
              rfl)]
          rw [Fintype.sum_prod_type]
          rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hexp_split : Complex.exp ((((i.1 : ℝ) * Real.log α_r + (j.1 : ℝ) * Real.log β_r) * (s : ℝ) : ℝ) : ℂ) =
              ((α_r : ℂ) ^ s) ^ i.1 * ((β_r : ℂ) ^ s) ^ j.1 := by
            have hreal : Real.exp (((i.1 : ℝ) * Real.log α_r + (j.1 : ℝ) * Real.log β_r) * (s : ℝ)) =
                (α_r ^ s) ^ i.1 * (β_r ^ s) ^ j.1 := by
              rw [add_mul, Real.exp_add]
              congr 1
              · rw [← Real.rpow_natCast α_r s, ← Real.rpow_natCast (α_r ^ (s : ℝ)) i.1,
                  ← Real.rpow_mul hα_pos.le, Real.rpow_def_of_pos hα_pos]
                congr 1; ring
              · rw [← Real.rpow_natCast β_r s, ← Real.rpow_natCast (β_r ^ (s : ℝ)) j.1,
                  ← Real.rpow_mul hβ_pos.le, Real.rpow_def_of_pos hβ_pos]
                congr 1; ring
            rw [← Complex.ofReal_exp, hreal]
            push_cast
            ring
          rw [hexp_split]
          ring
        rw [← heq_sum] at hev0
        exact Complex.ofReal_eq_zero.mp hev0
      have hrolle_lt := rolle_real_exp_sum_zero_count_lt c_real ω_real hω_inj hc_ne Z_R hZ_R_van
      have hZ_card : Z₀.card = Z_R.card :=
        (Finset.card_image_of_injective Z₀ Nat.cast_injective).symm
      have hZ_le : Z₀.card ≤ degXR Q * degYR Q + degXR Q + degYR Q := by
        have hlt : Z₀.card < (degXR Q + 1) * (degYR Q + 1) := hZ_card ▸ hrolle_lt
        have hexp : (degXR Q + 1) * (degYR Q + 1) = degXR Q * degYR Q + degXR Q + degYR Q + 1 := by ring
        omega
      have hsplit_ord : ∑ s ∈ Finset.range S₁,
            vanishOrder (evalCurveR α_r ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) Q) (hne s) ≤
          Z₀.card + ∑ s ∈ Finset.range S₁,
            (vanishOrder (evalCurveR α_r ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) Q) (hne s) - 1) := by
        have h1 : ∀ s ∈ Finset.range S₁,
            vanishOrder (evalCurveR α_r ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) Q) (hne s) =
              (if 1 ≤ vanishOrder (evalCurveR α_r ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) Q) (hne s) then 1 else 0) +
                (vanishOrder (evalCurveR α_r ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) Q) (hne s) - 1) := by
          intro s _; split_ifs with h <;> omega
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_boole]
        simp [Z₀]
      have h3_mul : 3 * degXR Q * degYR Q = degXR Q * degYR Q + 2 * degXR Q * degYR Q := by ring
      linarith only [hsplit_ord, hZ_le, htan_sum, h3_mul]

private theorem multiset_sum_mul_le_sum_mul_sum_R {α : Type*} (m : Multiset α) (f g : α → ℕ) :
    (m.map (fun x => f x * g x)).sum ≤ (m.map f).sum * (m.map g).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have hf0 : 0 ≤ (s.map f).sum := Nat.zero_le _
    have hg0 : 0 ≤ (s.map g).sum := Nat.zero_le _
    nlinarith

/-- **`G_m^2` Multiplicity Zero Estimate over `Polynomial (Polynomial ℝ)` for Irrational `α_r`:**
no degree-bound hypothesis `L₁ ≤ w₂` is needed since `i + j * α_r` is unconditionally injective. -/
theorem gm2_alg_deriv_zero_count_le {L₁ L₂ S₁ T₁ : ℕ}
    {α_r β_r : ℝ} (hα_irr : Irrational α_r) (hα : 1 < α_r) (hβ : 1 < β_r)
    (hfreq : Function.Injective (fun p : Fin L₁ × Fin L₂ =>
      (p.1.1 : ℝ) * Real.log α_r + (p.2.1 : ℝ) * Real.log β_r))
    {P : Polynomial (Polynomial ℝ)} (hP : P ≠ 0) (hPX : degXR P < L₁) (hPY : degYR P < L₂)
    (hvan : ∀ s < S₁, ∀ t < T₁,
      bivarEvalR ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) ((eulerDerivR α_r)^[t] P) = 0) :
    S₁ * T₁ ≤ 3 * degXR P * degYR P + degXR P + degYR P := by
  classical
  let M : Multiset (Polynomial (Polynomial ℝ)) := UniqueFactorizationMonoid.factors P
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hP
  have hM_irr : ∀ Q ∈ M, Irreducible Q := fun Q hQ =>
    UniqueFactorizationMonoid.irreducible_of_factor Q hQ
  have hM_ne : ∀ Q ∈ M, Q ≠ 0 := fun Q hQ => (hM_irr Q hQ).ne_zero
  obtain ⟨c_u, hc_u_ne, hc_u_eq⟩ := (isUnit_bivarR_iff u.val).mp u.isUnit
  have huc : (u : Polynomial (Polynomial ℝ)) = Polynomial.C (Polynomial.C c_u) := hc_u_eq
  have hM_degX : (M.map degXR).sum = degXR P := by
    have hprod_deg : ∀ m : Multiset (Polynomial (Polynomial ℝ)), (∀ A ∈ m, A ≠ 0) →
        (m.map degXR).sum = degXR m.prod := by
      intro m hm
      induction m using Multiset.induction_on with
      | empty => simp
      | @cons a s ih =>
        have ha : a ≠ 0 := hm a (Multiset.mem_cons_self a s)
        have hs : s.prod ≠ 0 := Multiset.prod_ne_zero (fun h => hm 0 (Multiset.mem_cons_of_mem h) rfl)
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons]
        rw [degXR_mul ha hs, ih (fun b hb => hm b (Multiset.mem_cons_of_mem hb))]
    have hCu_ne : Polynomial.C (Polynomial.C c_u) ≠ 0 :=
      Polynomial.C_ne_zero.mpr (Polynomial.C_ne_zero.mpr hc_u_ne)
    have hMprod_ne : M.prod ≠ 0 := Multiset.prod_ne_zero (fun h => hM_ne 0 h rfl)
    rw [hprod_deg M hM_ne]
    conv_rhs => rw [← hu, huc, degXR_mul hMprod_ne hCu_ne, degXR_C, Polynomial.natDegree_C, add_zero]
  have hM_degY : (M.map degYR).sum = degYR P := by
    have hprod_deg : ∀ m : Multiset (Polynomial (Polynomial ℝ)), (∀ A ∈ m, A ≠ 0) →
        (m.map degYR).sum = degYR m.prod := by
      intro m hm
      induction m using Multiset.induction_on with
      | empty => simp
      | @cons a s ih =>
        have ha : a ≠ 0 := hm a (Multiset.mem_cons_self a s)
        have hs : s.prod ≠ 0 := Multiset.prod_ne_zero (fun h => hm 0 (Multiset.mem_cons_of_mem h) rfl)
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons]
        rw [degYR_mul ha hs, ih (fun b hb => hm b (Multiset.mem_cons_of_mem hb))]
    have hCu_ne : Polynomial.C (Polynomial.C c_u) ≠ 0 :=
      Polynomial.C_ne_zero.mpr (Polynomial.C_ne_zero.mpr hc_u_ne)
    have hMprod_ne : M.prod ≠ 0 := Multiset.prod_ne_zero (fun h => hM_ne 0 h rfl)
    rw [hprod_deg M hM_ne]
    conv_rhs => rw [← hu, huc, degYR_mul hMprod_ne hCu_ne, degYR_C, add_zero]
  have hQ_le_P : ∀ Q ∈ M, degXR Q ≤ degXR P ∧ degYR Q ≤ degYR P := by
    intro Q hQ
    have hdvd_X : degXR Q ≤ (M.map degXR).sum :=
      Multiset.le_sum_of_mem (Multiset.mem_map.mpr ⟨Q, hQ, rfl⟩)
    have hdvd_Y : degYR Q ≤ (M.map degYR).sum :=
      Multiset.le_sum_of_mem (Multiset.mem_map.mpr ⟨Q, hQ, rfl⟩)
    rw [hM_degX] at hdvd_X
    rw [hM_degY] at hdvd_Y
    exact ⟨hdvd_X, hdvd_Y⟩
  have hα_pos : 0 < α_r := zero_lt_one.trans hα
  have hβ_pos : 0 < β_r := zero_lt_one.trans hβ
  have hP_ord_ex : ∀ s : ℕ, ∃ t : ℕ,
      iteratedDeriv t (evalCurveR α_r ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) P) 0 ≠ 0 :=
    fun s => exists_iteratedDeriv_evalCurveR_ne_zero hα_irr
      (pow_ne_zero s (Complex.ofReal_ne_zero.mpr hα_pos.ne'))
      (pow_ne_zero s (Complex.ofReal_ne_zero.mpr hβ_pos.ne'))
      hP
  have hT_le_ord : ∀ s < S₁, T₁ ≤ vanishOrder (evalCurveR α_r ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) P) (hP_ord_ex s) := by
    intro s hs
    by_contra hlt
    push Not at hlt
    have h0 := hvan s hs _ hlt
    have hne := iteratedDeriv_vanishOrder_ne_zero (hP_ord_ex s)
    rw [iteratedDeriv_evalCurveR_zero] at hne
    exact hne h0
  let ordQ : ℕ → Polynomial (Polynomial ℝ) → ℕ := fun s Q =>
    if hQ : Q ≠ 0 then
      vanishOrder (evalCurveR α_r ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) Q)
        (exists_iteratedDeriv_evalCurveR_ne_zero hα_irr
          (pow_ne_zero s (Complex.ofReal_ne_zero.mpr hα_pos.ne'))
          (pow_ne_zero s (Complex.ofReal_ne_zero.mpr hβ_pos.ne'))
          hQ)
    else 0
  have hord_subadd : ∀ s : ℕ,
      vanishOrder (evalCurveR α_r ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) P) (hP_ord_ex s) ≤
        (M.map (ordQ s)).sum := by
    intro s
    let xs : ℂ := (α_r : ℂ) ^ s
    let ys : ℂ := (β_r : ℂ) ^ s
    have hxs_ne : xs ≠ 0 := pow_ne_zero s (Complex.ofReal_ne_zero.mpr hα_pos.ne')
    have hys_ne : ys ≠ 0 := pow_ne_zero s (Complex.ofReal_ne_zero.mpr hβ_pos.ne')
    have hprod_ord : ∀ m : Multiset (Polynomial (Polynomial ℝ)),
        (∀ Q ∈ m, Q ≠ 0) →
        ∀ hmp : (∃ t, iteratedDeriv t (evalCurveR α_r xs ys m.prod) 0 ≠ 0),
        vanishOrder (evalCurveR α_r xs ys m.prod) hmp ≤ (m.map (ordQ s)).sum := by
      intro m
      induction m using Multiset.induction_on with
      | empty =>
        intro _ hmp
        have h1 : evalCurveR α_r xs ys (0 : Multiset (Polynomial (Polynomial ℝ))).prod = fun _ => 1 :=
          funext fun u => by simp [evalCurveR]
        have h0 : iteratedDeriv 0 (evalCurveR α_r xs ys (0 : Multiset (Polynomial (Polynomial ℝ))).prod) 0 ≠ 0 := by
          rw [h1]; simp
        simp only [Multiset.map_zero, Multiset.sum_zero]
        exact Nat.find_min' hmp h0
      | @cons a t ih =>
        intro hm hmp
        have ha_ne : a ≠ 0 := hm a (Multiset.mem_cons_self a t)
        have ht_ne : t.prod ≠ 0 :=
          Multiset.prod_ne_zero (fun h => hm 0 (Multiset.mem_cons_of_mem h) rfl)
        have ha_ex := exists_iteratedDeriv_evalCurveR_ne_zero hα_irr hxs_ne hys_ne ha_ne
        have ht_ex := exists_iteratedDeriv_evalCurveR_ne_zero hα_irr hxs_ne hys_ne ht_ne
        have hmul_fun : evalCurveR α_r xs ys (a ::ₘ t).prod =
            evalCurveR α_r xs ys a * evalCurveR α_r xs ys t.prod := by
          funext u
          rw [Multiset.prod_cons, evalCurveR_mul]
          rfl
        have hmp' : ∃ k, iteratedDeriv k (evalCurveR α_r xs ys a * evalCurveR α_r xs ys t.prod) 0 ≠ 0 :=
          hmul_fun ▸ hmp
        have hmul_le : vanishOrder (evalCurveR α_r xs ys (a ::ₘ t).prod) hmp ≤
            vanishOrder (evalCurveR α_r xs ys a) ha_ex +
              vanishOrder (evalCurveR α_r xs ys t.prod) ht_ex := by
          have h1 := vanishOrder_mul_le (contDiff_evalCurveR α_r xs ys a)
            (contDiff_evalCurveR α_r xs ys t.prod) ha_ex ht_ex hmp'
          rw [vanishOrder_congr hmul_fun hmp hmp']
          exact h1
        have hih := ih (fun Q hQ => hm Q (Multiset.mem_cons_of_mem hQ)) ht_ex
        have ha_ord : ordQ s a = vanishOrder (evalCurveR α_r xs ys a) ha_ex := by
          have hdif : ordQ s a = vanishOrder (evalCurveR α_r ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) a)
              (exists_iteratedDeriv_evalCurveR_ne_zero hα_irr
                (pow_ne_zero s (Complex.ofReal_ne_zero.mpr hα_pos.ne'))
                (pow_ne_zero s (Complex.ofReal_ne_zero.mpr hβ_pos.ne'))
                ha_ne) := by
            dsimp only [ordQ]
            rw [dite_eq_left_of_eq_true (eq_true ha_ne)]
          exact hdif.trans (vanishOrder_congr rfl _ ha_ex)
        rw [Multiset.map_cons, Multiset.sum_cons, ha_ord]
        omega
    have hM_ex := exists_iteratedDeriv_evalCurveR_ne_zero hα_irr hxs_ne hys_ne
      (Multiset.prod_ne_zero (fun h => hM_ne 0 h rfl))
    have hM_le := hprod_ord M hM_ne hM_ex
    have hP_eq_M : vanishOrder (evalCurveR α_r xs ys P) (hP_ord_ex s) =
        vanishOrder (evalCurveR α_r xs ys M.prod) hM_ex := by
      have hP_eq : evalCurveR α_r xs ys P = fun u₀ => (c_u : ℂ) * evalCurveR α_r xs ys M.prod u₀ := by
        funext u₀
        rw [← hu, huc, evalCurveR_mul]
        have hcu : evalCurveR α_r xs ys (Polynomial.C (Polynomial.C c_u)) u₀ = (c_u : ℂ) := by
          simp [evalCurveR, bivarEvalR_C, evalRealHom]
        rw [hcu, mul_comm]
      have hcf : ∃ t, iteratedDeriv t (fun u₀ => (c_u : ℂ) * evalCurveR α_r xs ys M.prod u₀) 0 ≠ 0 :=
        hP_eq ▸ hP_ord_ex s
      have hcm := vanishOrder_const_mul (c := (c_u : ℂ)) (Complex.ofReal_ne_zero.mpr hc_u_ne)
        (contDiff_evalCurveR α_r xs ys M.prod) hM_ex hcf
      exact (vanishOrder_congr hP_eq (hP_ord_ex s) hcf).trans hcm
    exact hP_eq_M.le.trans hM_le
  have hsum_ST : S₁ * T₁ ≤ ∑ s ∈ Finset.range S₁,
      vanishOrder (evalCurveR α_r ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) P) (hP_ord_ex s) := by
    calc S₁ * T₁ = ∑ _s ∈ Finset.range S₁, T₁ := by simp [Finset.sum_const]
      _ ≤ ∑ s ∈ Finset.range S₁,
          vanishOrder (evalCurveR α_r ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) P) (hP_ord_ex s) :=
        Finset.sum_le_sum fun s hs => hT_le_ord s (Finset.mem_range.mp hs)
  have hsum_swap : ∀ m : Multiset (Polynomial (Polynomial ℝ)),
      ∑ s ∈ Finset.range S₁, (m.map (ordQ s)).sum =
        (m.map (fun Q => ∑ s ∈ Finset.range S₁, ordQ s Q)).sum := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simp
    | @cons Q R ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Finset.sum_add_distrib, ih]
  have hM_bound : ∀ Q ∈ M, ∑ s ∈ Finset.range S₁, ordQ s Q ≤ 3 * degXR Q * degYR Q + degXR Q + degYR Q := by
    intro Q hQ
    have hQX_lt : degXR Q < L₁ := lt_of_le_of_lt (hQ_le_P Q hQ).1 hPX
    have hQY_lt : degYR Q < L₂ := lt_of_le_of_lt (hQ_le_P Q hQ).2 hPY
    have hQ_ne : Q ≠ 0 := hM_ne Q hQ
    have hirr := irreducible_sum_vanishOrder_le_alg (S₁ := S₁) hα_irr hα hβ hfreq
      (hM_irr Q hQ) hQX_lt hQY_lt
    have heq_sum : ∑ s ∈ Finset.range S₁, ordQ s Q =
        ∑ s ∈ Finset.range S₁,
          vanishOrder (evalCurveR α_r ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) Q)
            (exists_iteratedDeriv_evalCurveR_ne_zero hα_irr
              (pow_ne_zero s (Complex.ofReal_ne_zero.mpr hα_pos.ne'))
              (pow_ne_zero s (Complex.ofReal_ne_zero.mpr hβ_pos.ne'))
              hQ_ne) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      have hdif : ordQ s Q = vanishOrder (evalCurveR α_r ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) Q)
          (exists_iteratedDeriv_evalCurveR_ne_zero hα_irr
            (pow_ne_zero s (Complex.ofReal_ne_zero.mpr hα_pos.ne'))
            (pow_ne_zero s (Complex.ofReal_ne_zero.mpr hβ_pos.ne'))
            hQ_ne) := by
        dsimp only [ordQ]
        rw [dite_eq_left_of_eq_true (eq_true hQ_ne)]
      exact hdif.trans (vanishOrder_congr rfl _ _)
    rw [heq_sum]
    exact hirr
  have hmult_le : (M.map (fun Q => ∑ s ∈ Finset.range S₁, ordQ s Q)).sum ≤
      (M.map (fun Q => 3 * degXR Q * degYR Q + degXR Q + degYR Q)).sum :=
    Multiset.sum_map_le_sum_map _ _ hM_bound
  have hM_poly_sum : (M.map (fun Q => 3 * degXR Q * degYR Q + degXR Q + degYR Q)).sum =
      3 * (M.map (fun Q => degXR Q * degYR Q)).sum + (M.map degXR).sum + (M.map degYR).sum := by
    clear hsum_ST hord_subadd hT_le_ord hsum_swap hM_bound hmult_le
    induction M using Multiset.induction_on with
    | empty => simp
    | @cons Q R ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      rw [ih]
      ring
  have hM_prod_ineq : (M.map (fun Q => degXR Q * degYR Q)).sum ≤ degXR P * degYR P := by
    rw [← hM_degX, ← hM_degY]
    exact multiset_sum_mul_le_sum_mul_sum_R M degXR degYR
  calc S₁ * T₁ ≤ ∑ s ∈ Finset.range S₁,
        vanishOrder (evalCurveR α_r ((α_r : ℂ) ^ s) ((β_r : ℂ) ^ s) P) (hP_ord_ex s) := hsum_ST
    _ ≤ ∑ s ∈ Finset.range S₁, (M.map (ordQ s)).sum :=
        Finset.sum_le_sum fun s _ => hord_subadd s
    _ = (M.map (fun Q => ∑ s ∈ Finset.range S₁, ordQ s Q)).sum := hsum_swap M
    _ ≤ (M.map (fun Q => 3 * degXR Q * degYR Q + degXR Q + degYR Q)).sum := hmult_le
    _ = 3 * (M.map (fun Q => degXR Q * degYR Q)).sum + (M.map degXR).sum + (M.map degYR).sum := hM_poly_sum
    _ ≤ 3 * (degXR P * degYR P) + degXR P + degYR P := by
        rw [hM_degX, hM_degY]
        nlinarith
    _ = 3 * degXR P * degYR P + degXR P + degYR P := by ring

/-- Non-vanishing conclusion of `gm2_alg_deriv_zero_count_le`: when `3 * L₁ * L₂ ≤ S₁ * T₁`,
there exists `(s₀, t₀) ∈ Fin S₁ × Fin T₁` where `((eulerDerivR α_r)^[t₀] P)(α_r^{s₀}, β_r^{s₀}) ≠ 0`. -/
theorem exists_gm2_alg_deriv_ne_zero {L₁ L₂ S₁ T₁ : ℕ}
    {α_r β_r : ℝ} (hα_irr : Irrational α_r) (hα : 1 < α_r) (hβ : 1 < β_r)
    (hL₁_pos : 1 ≤ L₁) (hL₂_pos : 1 ≤ L₂)
    (hfreq : Function.Injective (fun p : Fin L₁ × Fin L₂ =>
      (p.1.1 : ℝ) * Real.log α_r + (p.2.1 : ℝ) * Real.log β_r))
    {P : Polynomial (Polynomial ℝ)} (hP : P ≠ 0) (hPX : degXR P < L₁) (hPY : degYR P < L₂)
    (hcount : 3 * L₁ * L₂ ≤ S₁ * T₁) :
    ∃ s₀ < S₁, ∃ t₀ < T₁,
      bivarEvalR ((α_r : ℂ) ^ s₀) ((β_r : ℂ) ^ s₀) ((eulerDerivR α_r)^[t₀] P) ≠ 0 := by
  by_contra hvan
  push Not at hvan
  have hle := gm2_alg_deriv_zero_count_le hα_irr hα hβ hfreq hP hPX hPY hvan
  have hlt : 3 * degXR P * degYR P + degXR P + degYR P < 3 * L₁ * L₂ := by
    zify
    have h1 : (degXR P : ℤ) ≤ (L₁ : ℤ) - 1 := by omega
    have h2 : (degYR P : ℤ) ≤ (L₂ : ℤ) - 1 := by omega
    have hL1 : (1 : ℤ) ≤ L₁ := by exact_mod_cast hL₁_pos
    have hL2 : (1 : ℤ) ≤ L₂ := by exact_mod_cast hL₂_pos
    have hprod : (degXR P : ℤ) * (degYR P : ℤ) ≤ ((L₁ : ℤ) - 1) * ((L₂ : ℤ) - 1) :=
      mul_le_mul h1 h2 (Int.natCast_nonneg _) (by omega)
    nlinarith
  omega

/-!
## Part 2B: Auxiliary Polynomial, Siegel Construction, Resultant Lower Bound, and Large-Height Theorem

We construct `auxBivarPolyAlg α c ∈ ℝ[X][Y]` and its univariate integer lifts
`evalPolyInt c N s t ∈ ℤ[X]`, establish Siegel's pigeonhole linear system modulo `Q` via `divRem`,
prove the resultant nonvanishing lower bound, derivative perturbation estimate, circle bound, and
derive the large-height effective algebraic two-log linear form lower bound `two_log_alg_large_irred`.
-/

private theorem coeff_sum_int {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff ℤ k) f s

private theorem coeff_sum_real {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff ℝ k) f s

noncomputable def auxBivarPolyAlg {L₁ L₂ d : ℕ} (α : ℝ)
    (c : Fin L₁ → Fin L₂ → Fin d → ℤ) : Polynomial (Polynomial ℝ) :=
  ∑ j : Fin L₂, Polynomial.monomial j.1
    (∑ i : Fin L₁, Polynomial.monomial i.1 (∑ k : Fin d, (c i j k : ℝ) * α ^ k.1))

theorem coeff_auxBivarPolyAlg {L₁ L₂ d : ℕ} (α : ℝ)
    (c : Fin L₁ → Fin L₂ → Fin d → ℤ) (j : ℕ) :
    (auxBivarPolyAlg α c).coeff j =
      if hj : j < L₂ then
        ∑ i : Fin L₁, Polynomial.monomial i.1 (∑ k : Fin d, (c i ⟨j, hj⟩ k : ℝ) * α ^ k.1)
      else 0 := by
  unfold auxBivarPolyAlg
  rw [coeff_sum_polyR]
  simp only [Polynomial.coeff_monomial]
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro x _ hx
      have hne : x.1 ≠ j := fun h => hx (Fin.ext h)
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun x _ => ?_
    have hne : x.1 ≠ j := fun h => hj (h ▸ x.2)
    simp [hne]

theorem coeff_coeff_auxBivarPolyAlg {L₁ L₂ d : ℕ} (α : ℝ)
    (c : Fin L₁ → Fin L₂ → Fin d → ℤ) (j i : ℕ) :
    ((auxBivarPolyAlg α c).coeff j).coeff i =
      if hj : j < L₂ then
        if hi : i < L₁ then ∑ k : Fin d, (c ⟨i, hi⟩ ⟨j, hj⟩ k : ℝ) * α ^ k.1
        else 0
      else 0 := by
  rw [coeff_auxBivarPolyAlg]
  by_cases hj : j < L₂
  · simp only [hj, ↓reduceDIte, coeff_sum_real]
    have hmon : ∀ (x : Fin L₁) (v : ℝ),
        (Polynomial.monomial x.1 v).coeff i = if x.1 = i then v else 0 := by
      intro x v
      by_cases hx : x.1 = i <;> simp [hx]
    simp_rw [hmon]
    by_cases hi : i < L₁
    · simp only [hi, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp
      · intro x _ hx
        have hne : x.1 ≠ i := fun h => hx (Fin.ext h)
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · simp only [hi, ↓reduceDIte]
      refine Finset.sum_eq_zero fun x _ => ?_
      have hne : x.1 ≠ i := fun h => hi (h ▸ x.2)
      simp [hne]
  · simp only [hj, ↓reduceDIte, Polynomial.coeff_zero]

theorem degXR_auxBivarPolyAlg_lt {L₁ L₂ d : ℕ} (α : ℝ)
    (c : Fin L₁ → Fin L₂ → Fin d → ℤ) (hL₁ : 1 ≤ L₁) :
    degXR (auxBivarPolyAlg α c) < L₁ := by
  have hle : degXR (auxBivarPolyAlg α c) ≤ L₁ - 1 := by
    refine degXR_le_iff.mpr fun j => ?_
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [coeff_coeff_auxBivarPolyAlg]
    split_ifs with hj hi_lt
    · omega
    · rfl
    · rfl
  omega

theorem degYR_auxBivarPolyAlg_lt {L₁ L₂ d : ℕ} (α : ℝ)
    (c : Fin L₁ → Fin L₂ → Fin d → ℤ) (hL₂ : 1 ≤ L₂) :
    degYR (auxBivarPolyAlg α c) < L₂ := by
  unfold degYR
  have hle : (auxBivarPolyAlg α c).natDegree ≤ L₂ - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [coeff_auxBivarPolyAlg]
    split_ifs with hj_lt
    · omega
    · rfl
  omega

private theorem isCoprime_rat_of_irreducible_not_dvd {f g : Polynomial ℚ}
    (hf : Irreducible f) (hnd : ¬ f ∣ g) : IsCoprime f g := by
  let d := EuclideanDomain.gcd f g
  have hdf : d ∣ f := EuclideanDomain.gcd_dvd_left f g
  have hdg : d ∣ g := EuclideanDomain.gcd_dvd_right f g
  have hd_unit : IsUnit d := by
    rcases hdf with ⟨q, hq⟩
    rcases hf.isUnit_or_isUnit hq with hd | hqu
    · exact hd
    · exfalso
      apply hnd
      rcases hqu.exists_right_inv with ⟨v, hv⟩
      have hfd : f ∣ d := ⟨v, by
        calc d = d * (q * v) := by rw [hv, mul_one]
          _ = (d * q) * v := by ring
          _ = f * v := by rw [hq]⟩
      exact hfd.trans hdg
  rcases hd_unit.exists_left_inv with ⟨u, hu⟩
  refine ⟨u * EuclideanDomain.gcdA f g, u * EuclideanDomain.gcdB f g, ?_⟩
  have hbez := EuclideanDomain.gcd_eq_gcd_ab f g
  calc (u * EuclideanDomain.gcdA f g) * f + (u * EuclideanDomain.gcdB f g) * g
      = u * (f * EuclideanDomain.gcdA f g + g * EuclideanDomain.gcdB f g) := by ring
    _ = u * d := by rw [← hbez]
    _ = 1 := hu

private theorem aeval_map_intCast_rat (P : Polynomial ℤ) (α : ℝ) :
    Polynomial.aeval α (P.map (Int.castRingHom ℚ)) = Polynomial.aeval α P := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.aeval_def]
  congr 1

private theorem aeval_real_cast_complex (P : Polynomial ℤ) (α : ℝ) :
    Polynomial.aeval (α : ℂ) P = ((Polynomial.aeval α P : ℝ) : ℂ) := by
  simp [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Complex.ofReal_sum]

theorem auxBivarPolyAlg_ne_zero {L₁ L₂ : ℕ} {Q : Polynomial ℤ}
    (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ)))
    (hQ_deg : 1 ≤ Q.natDegree) {α : ℝ} (hα_root : Polynomial.aeval α Q = 0)
    {c : Fin L₁ → Fin L₂ → Fin Q.natDegree → ℤ}
    (hc_ne : ∃ i j k, c i j k ≠ 0) :
    auxBivarPolyAlg α c ≠ 0 := by
  obtain ⟨i₀, j₀, k₀, hne⟩ := hc_ne
  let R : Polynomial ℤ := ∑ k : Fin Q.natDegree, Polynomial.monomial k.1 (c i₀ j₀ k)
  have hR_coeff : R.coeff k₀.1 = c i₀ j₀ k₀ := by
    dsimp [R]
    rw [coeff_sum_int]
    have hmon : ∀ k : Fin Q.natDegree,
        (Polynomial.monomial k.1 (c i₀ j₀ k)).coeff k₀.1 =
          if k.1 = k₀.1 then c i₀ j₀ k else 0 := fun k => by
      by_cases h : k.1 = k₀.1 <;> simp [h]
    simp_rw [hmon]
    rw [Finset.sum_eq_single k₀]
    · simp
    · intro k _ hk
      have hne' : k.1 ≠ k₀.1 := fun h => hk (Fin.ext h)
      simp [hne']
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hR_ne : R ≠ 0 := fun h => hne (by rw [← hR_coeff, h, Polynomial.coeff_zero])
  have hR_deg : R.natDegree < Q.natDegree := by
    have hle : R.natDegree ≤ Q.natDegree - 1 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
      refine (Polynomial.natDegree_monomial_le (c i₀ j₀ k)).trans ?_
      omega
    omega
  have hR_map_ne : R.map (Int.castRingHom ℚ) ≠ 0 := by
    intro h0
    apply hR_ne
    ext m
    have := congrArg (fun p : Polynomial ℚ => p.coeff m) h0
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast, Int.cast_eq_zero] at this
    exact this
  have hQ_map_deg : (Q.map (Int.castRingHom ℚ)).natDegree = Q.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective Q
  have hnot_dvd : ¬ (Q.map (Int.castRingHom ℚ)) ∣ (R.map (Int.castRingHom ℚ)) := by
    intro hdvd
    have hle := Polynomial.natDegree_le_of_dvd hdvd hR_map_ne
    have hR_map_deg : (R.map (Int.castRingHom ℚ)).natDegree ≤ R.natDegree :=
      Polynomial.natDegree_map_le
    omega
  have hcop : IsCoprime (Q.map (Int.castRingHom ℚ)) (R.map (Int.castRingHom ℚ)) :=
    isCoprime_rat_of_irreducible_not_dvd hQ_irr hnot_dvd
  obtain ⟨u, v, huv⟩ := hcop
  have hQ_rat_root : Polynomial.aeval α (Q.map (Int.castRingHom ℚ)) = 0 := by
    rw [aeval_map_intCast_rat]
    exact hα_root
  have hR_rat_ne : Polynomial.aeval α (R.map (Int.castRingHom ℚ)) ≠ 0 := by
    intro h0
    have h1 := congrArg (Polynomial.aeval α) huv
    rw [map_add, map_mul, map_mul, hQ_rat_root, h0, mul_zero, mul_zero, add_zero, map_one] at h1
    exact zero_ne_one h1
  have hsum_eq : Polynomial.aeval α (R.map (Int.castRingHom ℚ)) =
      ∑ k : Fin Q.natDegree, (c i₀ j₀ k : ℝ) * α ^ k.1 := by
    rw [aeval_map_intCast_rat]
    dsimp [R]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Polynomial.aeval_monomial]
  rw [hsum_eq] at hR_rat_ne
  intro hzero
  have hcoeff0 : ((auxBivarPolyAlg α c).coeff j₀.1).coeff i₀.1 = 0 := by
    rw [hzero, Polynomial.coeff_zero, Polynomial.coeff_zero]
  rw [coeff_coeff_auxBivarPolyAlg] at hcoeff0
  simp only [j₀.2, i₀.2, ↓reduceDIte] at hcoeff0
  exact hR_rat_ne hcoeff0

private theorem degXR_iterate_eulerDerivR_le (α : ℝ) (P : Polynomial (Polynomial ℝ)) (t : ℕ) :
    degXR ((eulerDerivR α)^[t] P) ≤ degXR P := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact (degXR_eulerDerivR_le α _).trans ih

private theorem degYR_iterate_eulerDerivR_le (α : ℝ) (P : Polynomial (Polynomial ℝ)) (t : ℕ) :
    degYR ((eulerDerivR α)^[t] P) ≤ degYR P := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact (degYR_eulerDerivR_le α _).trans ih

noncomputable def evalPolyInt {L₁ L₂ d : ℕ} (c : Fin L₁ → Fin L₂ → Fin d → ℤ) (N s t : ℕ) : Polynomial ℤ :=
  ∑ j : Fin L₂, ∑ i : Fin L₁,
    (∑ k : Fin d, Polynomial.monomial k.1 (c i j k)) *
      (Polynomial.C (i.1 : ℤ) + Polynomial.C (j.1 : ℤ) * Polynomial.X) ^ t *
      Polynomial.X ^ (i.1 * s) * Polynomial.C (((N : ℤ) ^ s) ^ j.1)

theorem aeval_evalPolyInt_eq_bivarEvalR {L₁ L₂ d : ℕ}
    (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) (α : ℝ)
    (c : Fin L₁ → Fin L₂ → Fin d → ℤ) (N s t : ℕ) :
    Polynomial.aeval (α : ℂ) (evalPolyInt c N s t) =
      bivarEvalR ((α : ℂ) ^ s) ((N : ℂ) ^ s)
        ((eulerDerivR α)^[t] (auxBivarPolyAlg α c)) := by
  have hdx : degXR ((eulerDerivR α)^[t] (auxBivarPolyAlg α c)) ≤ L₁ :=
    (degXR_iterate_eulerDerivR_le α (auxBivarPolyAlg α c) t).trans
      (degXR_auxBivarPolyAlg_lt α c hL₁).le
  have hdy : degYR ((eulerDerivR α)^[t] (auxBivarPolyAlg α c)) ≤ L₂ :=
    (degYR_iterate_eulerDerivR_le α (auxBivarPolyAlg α c) t).trans
      (degYR_auxBivarPolyAlg_lt α c hL₂).le
  rw [bivarEvalR_eq_sum_range _ _ _ hdx hdy]
  have hrangeY : ∀ (f : ℕ → ℂ), f L₂ = 0 → ∑ j ∈ Finset.range (L₂ + 1), f j = ∑ j : Fin L₂, f j.1 := by
    intro f hf
    rw [Finset.sum_range_succ, hf, add_zero, ← Fin.sum_univ_eq_sum_range]
  have hrangeX : ∀ (f : ℕ → ℂ), f L₁ = 0 → ∑ i ∈ Finset.range (L₁ + 1), f i = ∑ i : Fin L₁, f i.1 := by
    intro f hf
    rw [Finset.sum_range_succ, hf, add_zero, ← Fin.sum_univ_eq_sum_range]
  rw [hrangeY]
  · dsimp only [evalPolyInt]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum, hrangeX]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [coeff_coeff_iterate_eulerDerivR, coeff_coeff_auxBivarPolyAlg]
      simp only [j.2, i.2, ↓reduceDIte]
      have haev_c : Polynomial.aeval (α : ℂ) (∑ k : Fin d, Polynomial.monomial k.1 (c i j k)) =
          ((∑ k : Fin d, (c i j k : ℝ) * α ^ k.1 : ℝ) : ℂ) := by
        rw [map_sum, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [Polynomial.aeval_monomial]
      have haev_lin : Polynomial.aeval (α : ℂ)
          (Polynomial.C (i.1 : ℤ) + Polynomial.C (j.1 : ℤ) * Polynomial.X) =
          (((i.1 : ℝ) + (j.1 : ℝ) * α : ℝ) : ℂ) := by
        rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X]
        simp
      have haev_X : Polynomial.aeval (α : ℂ) ((Polynomial.X : Polynomial ℤ) ^ (i.1 * s)) =
          ((α : ℂ) ^ s) ^ i.1 := by
        rw [map_pow, Polynomial.aeval_X, mul_comm, pow_mul]
      have haev_N : Polynomial.aeval (α : ℂ) (Polynomial.C (((N : ℤ) ^ s) ^ j.1)) =
          ((N : ℂ) ^ s) ^ j.1 := by
        simp
      rw [map_mul, map_mul, map_mul, map_pow, haev_c, haev_lin, haev_X, haev_N]
      push_cast
      ring
    · rw [coeff_coeff_iterate_eulerDerivR, coeff_coeff_auxBivarPolyAlg]
      simp
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [coeff_coeff_iterate_eulerDerivR, coeff_coeff_auxBivarPolyAlg]
    simp

theorem natDegree_evalPolyInt_le {L₁ L₂ d : ℕ}
    (c : Fin L₁ → Fin L₂ → Fin d → ℤ) (N s t : ℕ) :
    (evalPolyInt c N s t).natDegree ≤ d + t + L₁ * s := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  refine (Polynomial.natDegree_mul_le).trans ?_
  have hc_deg : ((∑ k : Fin d, Polynomial.monomial k.1 (c i j k)) *
      (Polynomial.C (i.1 : ℤ) + Polynomial.C (j.1 : ℤ) * Polynomial.X) ^ t *
      Polynomial.X ^ (i.1 * s)).natDegree ≤ d + t + L₁ * s := by
    refine (Polynomial.natDegree_mul_le).trans ?_
    have h1 : (∑ k : Fin d, Polynomial.monomial k.1 (c i j k)).natDegree ≤ d := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
      exact (Polynomial.natDegree_monomial_le (c i j k)).trans (Nat.le_of_lt k.2)
    have h2 : ((Polynomial.C (i.1 : ℤ) + Polynomial.C (j.1 : ℤ) * Polynomial.X) ^ t).natDegree ≤ t := by
      refine (Polynomial.natDegree_pow_le).trans ?_
      have hlin : (Polynomial.C (i.1 : ℤ) + Polynomial.C (j.1 : ℤ) * Polynomial.X).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_add_le _ _).trans ?_
        simp only [Polynomial.natDegree_C, zero_max]
        exact (Polynomial.natDegree_mul_le (p := Polynomial.C (j.1 : ℤ)) (q := Polynomial.X)).trans
          (by simp)
      nlinarith
    have h3 : (Polynomial.X ^ (i.1 * s) : Polynomial ℤ).natDegree ≤ L₁ * s := by
      rw [Polynomial.natDegree_X_pow]
      exact Nat.mul_le_mul_right s (Nat.le_of_lt i.2)
    have hm := Polynomial.natDegree_mul_le (p := ∑ k : Fin d, Polynomial.monomial k.1 (c i j k))
      (q := (Polynomial.C (i.1 : ℤ) + Polynomial.C (j.1 : ℤ) * Polynomial.X) ^ t)
    omega
  simpa using hc_deg

theorem polyNorm_C_mul_le (a : ℤ) (p : Polynomial ℤ) :
    PiTower.Round8BivariateGelfondResultant.polyNorm (Polynomial.C a * p) ≤
      a.natAbs * PiTower.Round8BivariateGelfondResultant.polyNorm p := by
  rw [PiTower.Round8BivariateGelfondResultant.polyNorm_le_iff]
  intro m
  rw [Polynomial.coeff_C_mul, Int.natAbs_mul]
  exact Nat.mul_le_mul_left _ (PiTower.Round8BivariateGelfondResultant.natAbs_coeff_le_polyNorm p m)

theorem polyNorm_mul_C_le (p : Polynomial ℤ) (a : ℤ) :
    PiTower.Round8BivariateGelfondResultant.polyNorm (p * Polynomial.C a) ≤
      a.natAbs * PiTower.Round8BivariateGelfondResultant.polyNorm p := by
  rw [mul_comm]
  exact polyNorm_C_mul_le a p

theorem polyNorm_mul_X_pow_le (p : Polynomial ℤ) (m : ℕ) :
    PiTower.Round8BivariateGelfondResultant.polyNorm (p * Polynomial.X ^ m) ≤
      PiTower.Round8BivariateGelfondResultant.polyNorm p := by
  rw [PiTower.Round8BivariateGelfondResultant.polyNorm_le_iff]
  intro k
  by_cases hk : m ≤ k
  · rw [Polynomial.coeff_mul_X_pow']
    simp only [hk, ↓reduceIte]
    exact PiTower.Round8BivariateGelfondResultant.natAbs_coeff_le_polyNorm p (k - m)
  · rw [Polynomial.coeff_mul_X_pow']
    simp [hk]

theorem polyNorm_monomial_le (k : ℕ) (a : ℤ) :
    PiTower.Round8BivariateGelfondResultant.polyNorm (Polynomial.monomial k a) ≤ a.natAbs := by
  rw [PiTower.Round8BivariateGelfondResultant.polyNorm_le_iff]
  intro m
  by_cases h : k = m <;> simp [h]

theorem polyNorm_C_add_C_mul_X_pow_le {L₁ L₂ T : ℕ} (i j t : ℕ)
    (hi : i < L₁) (hj : j < L₂) (ht : t ≤ T) :
    PiTower.Round8BivariateGelfondResultant.polyNorm
        ((Polynomial.C (i : ℤ) + Polynomial.C (j : ℤ) * Polynomial.X) ^ t) ≤
      (2 * (L₁ + L₂)) ^ T := by
  have h1L : 1 ≤ 2 * (L₁ + L₂) := by omega
  have hexp : (Polynomial.C (i : ℤ) + Polynomial.C (j : ℤ) * Polynomial.X) ^ t =
      ∑ r ∈ Finset.range (t + 1),
        Polynomial.monomial (t - r) ((i : ℤ) ^ r * (j : ℤ) ^ (t - r) * (t.choose r : ℤ)) := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast]
    have hcoeff_eq : Polynomial.C ((i : ℤ) ^ r) * (Polynomial.C ((j : ℤ) ^ (t - r)) *
        Polynomial.X ^ (t - r)) * Polynomial.C (t.choose r : ℤ) =
        Polynomial.C ((i : ℤ) ^ r * (j : ℤ) ^ (t - r) * (t.choose r : ℤ)) *
          Polynomial.X ^ (t - r) := by
      calc Polynomial.C ((i : ℤ) ^ r) * (Polynomial.C ((j : ℤ) ^ (t - r)) *
              Polynomial.X ^ (t - r)) * Polynomial.C (t.choose r : ℤ)
          = (Polynomial.C ((i : ℤ) ^ r) * Polynomial.C ((j : ℤ) ^ (t - r)) *
              Polynomial.C (t.choose r : ℤ)) * Polynomial.X ^ (t - r) := by ring
        _ = Polynomial.C ((i : ℤ) ^ r * (j : ℤ) ^ (t - r) * (t.choose r : ℤ)) *
              Polynomial.X ^ (t - r) := by
            simp only [← Polynomial.C_mul]
    rw [hcoeff_eq, Polynomial.C_mul_X_pow_eq_monomial]
  rw [hexp, PiTower.Round8BivariateGelfondResultant.polyNorm_le_iff]
  intro m
  rw [coeff_sum_int]
  have hmon_it : ∀ x : ℕ,
      (Polynomial.monomial (t - x)
        ((i : ℤ) ^ x * (j : ℤ) ^ (t - x) * (t.choose x : ℤ))).coeff m =
      if t - x = m then (i : ℤ) ^ x * (j : ℤ) ^ (t - x) * (t.choose x : ℤ) else 0 := by
    intro x
    by_cases h : t - x = m <;> simp [h]
  simp_rw [hmon_it]
  by_cases hm : ∃ r ∈ Finset.range (t + 1), t - r = m
  · obtain ⟨r, hr, hrm⟩ := hm
    have hr_le : r ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [Finset.sum_eq_single r]
    · simp only [hrm, ↓reduceIte, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      have hpow_r : i ^ r * j ^ m ≤ (L₁ + L₂) ^ t := by
        rw [← hrm]
        calc i ^ r * j ^ (t - r)
            ≤ (L₁ + L₂) ^ r * (L₁ + L₂) ^ (t - r) :=
              Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _)
          _ = (L₁ + L₂) ^ (r + (t - r)) := (pow_add _ _ _).symm
          _ = (L₁ + L₂) ^ t := by rw [Nat.add_sub_of_le hr_le]
      have hchoose : t.choose r ≤ 2 ^ t := by
        calc t.choose r ≤ ∑ k ∈ Finset.range (t + 1), t.choose k :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) hr
          _ = 2 ^ t := Nat.sum_range_choose t
      calc i ^ r * j ^ m * t.choose r
          ≤ (L₁ + L₂) ^ t * 2 ^ t := Nat.mul_le_mul hpow_r hchoose
        _ = (2 * (L₁ + L₂)) ^ t := by rw [← mul_pow]; ring
        _ ≤ (2 * (L₁ + L₂)) ^ T := Nat.pow_le_pow_right h1L ht
    · intro x hx hxr
      have hx_le : x ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      have hne : t - x ≠ m := by omega
      simp [hne]
    · intro hnot
      exact absurd hr hnot
  · push Not at hm
    have h0 : (∑ x ∈ Finset.range (t + 1),
        if t - x = m then (i : ℤ) ^ x * (j : ℤ) ^ (t - x) * (t.choose x : ℤ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      simp [hm x hx]
    rw [h0]
    simp

private theorem natAbs_intCast_pow_pow_le {N s j L₂ S₁ K_N : ℕ}
    (hN : N ≤ 2 ^ K_N) (hs : s ≤ S₁) (hj : j ≤ L₂) :
    (((N : ℤ) ^ s) ^ j).natAbs ≤ 2 ^ (L₂ * S₁ * K_N) := by
  have h1 : (((N : ℤ) ^ s) ^ j).natAbs = N ^ (s * j) := by
    rw [Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast, ← pow_mul]
  rw [h1]
  calc N ^ (s * j) ≤ (2 ^ K_N) ^ (s * j) := Nat.pow_le_pow_left hN _
    _ = 2 ^ (K_N * (s * j)) := (pow_mul 2 K_N (s * j)).symm
    _ ≤ 2 ^ (L₂ * S₁ * K_N) := by
        apply Nat.pow_le_pow_right (by omega)
        calc K_N * (s * j) = j * s * K_N := by ring
          _ ≤ L₂ * S₁ * K_N := Nat.mul_le_mul_right K_N (Nat.mul_le_mul hj hs)

theorem polyNorm_evalPolyInt_le {L₁ L₂ d S₁ T B K_N H_c : ℕ}
    {c : Fin L₁ → Fin L₂ → Fin d → ℤ}
    (hc : ∀ i j k, |c i j k| ≤ (H_c : ℤ))
    (hL₁L₂ : 2 * (L₁ + L₂) ≤ 2 ^ B) (hN : N ≤ 2 ^ K_N)
    {s t : ℕ} (hs : s < S₁) (ht : t < T) :
    PiTower.Round8BivariateGelfondResultant.polyNorm (evalPolyInt c N s t) ≤
      (L₁ * L₂) * (d + 1) * H_c * 2 ^ (T * B) * 2 ^ (L₂ * S₁ * K_N) := by
  unfold evalPolyInt
  refine (PiTower.Round8BivariateGelfondResultant.polyNorm_sum_le _ _).trans ?_
  calc ∑ j : Fin L₂, PiTower.Round8BivariateGelfondResultant.polyNorm (∑ i : Fin L₁, _)
      ≤ ∑ j : Fin L₂, ∑ i : Fin L₁, PiTower.Round8BivariateGelfondResultant.polyNorm
          ((∑ k : Fin d, Polynomial.monomial k.1 (c i j k)) *
            (Polynomial.C (i.1 : ℤ) + Polynomial.C (j.1 : ℤ) * Polynomial.X) ^ t *
            Polynomial.X ^ (i.1 * s) * Polynomial.C (((N : ℤ) ^ s) ^ j.1)) :=
        Finset.sum_le_sum fun j _ => PiTower.Round8BivariateGelfondResultant.polyNorm_sum_le _ _
    _ ≤ ∑ _j : Fin L₂, ∑ _i : Fin L₁, (d + 1) * H_c * 2 ^ (T * B) * 2 ^ (L₂ * S₁ * K_N) := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
        have hterm2 : PiTower.Round8BivariateGelfondResultant.polyNorm
            ((Polynomial.C (i.1 : ℤ) + Polynomial.C (j.1 : ℤ) * Polynomial.X) ^ t) ≤ 2 ^ (T * B) := by
          calc PiTower.Round8BivariateGelfondResultant.polyNorm
                ((Polynomial.C (i.1 : ℤ) + Polynomial.C (j.1 : ℤ) * Polynomial.X) ^ t)
              ≤ (2 * (L₁ + L₂)) ^ T := polyNorm_C_add_C_mul_X_pow_le i.1 j.1 t i.2 j.2 ht.le
            _ ≤ (2 ^ B) ^ T := Nat.pow_le_pow_left hL₁L₂ T
            _ = 2 ^ (T * B) := by rw [← pow_mul, mul_comm]
        have hterm3 : (((N : ℤ) ^ s) ^ j.1).natAbs ≤ 2 ^ (L₂ * S₁ * K_N) :=
          natAbs_intCast_pow_pow_le hN (Nat.le_of_lt hs) (Nat.le_of_lt j.2)
        have h12 : PiTower.Round8BivariateGelfondResultant.polyNorm
            ((∑ k : Fin d, Polynomial.monomial k.1 (c i j k)) *
              (Polynomial.C (i.1 : ℤ) + Polynomial.C (j.1 : ℤ) * Polynomial.X) ^ t) ≤
            (d + 1) * H_c * 2 ^ (T * B) := by
          rw [Finset.sum_mul]
          refine (PiTower.Round8BivariateGelfondResultant.polyNorm_sum_le _ _).trans ?_
          calc ∑ k : Fin d, PiTower.Round8BivariateGelfondResultant.polyNorm
                (Polynomial.monomial k.1 (c i j k) *
                  (Polynomial.C (i.1 : ℤ) + Polynomial.C (j.1 : ℤ) * Polynomial.X) ^ t)
              ≤ ∑ _k : Fin d, H_c * 2 ^ (T * B) := Finset.sum_le_sum fun k _ => by
                have hmon : Polynomial.monomial k.1 (c i j k) *
                    (Polynomial.C (i.1 : ℤ) + Polynomial.C (j.1 : ℤ) * Polynomial.X) ^ t =
                    (Polynomial.C (c i j k) *
                      ((Polynomial.C (i.1 : ℤ) + Polynomial.C (j.1 : ℤ) * Polynomial.X) ^ t)) *
                      Polynomial.X ^ k.1 := by
                  rw [← Polynomial.C_mul_X_pow_eq_monomial]
                  ring
                rw [hmon]
                refine (polyNorm_mul_X_pow_le _ k.1).trans ((polyNorm_C_mul_le _ _).trans ?_)
                have hcab : (c i j k).natAbs ≤ H_c :=
                  Int.ofNat_le.mp (by simpa [Int.natCast_natAbs] using hc i j k)
                exact Nat.mul_le_mul hcab hterm2
            _ = d * H_c * 2 ^ (T * B) := by simp [mul_assoc]
            _ ≤ (d + 1) * H_c * 2 ^ (T * B) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right H_c (Nat.le_succ d))
        refine (polyNorm_mul_C_le _ _).trans ?_
        refine (Nat.mul_le_mul (le_refl _) (polyNorm_mul_X_pow_le _ _)).trans ?_
        calc (((N : ℤ) ^ s) ^ j.1).natAbs *
              PiTower.Round8BivariateGelfondResultant.polyNorm
                ((∑ k : Fin d, Polynomial.monomial k.1 (c i j k)) *
                  (Polynomial.C (i.1 : ℤ) + Polynomial.C (j.1 : ℤ) * Polynomial.X) ^ t)
            ≤ 2 ^ (L₂ * S₁ * K_N) * ((d + 1) * H_c * 2 ^ (T * B)) :=
              Nat.mul_le_mul hterm3 h12
          _ = (d + 1) * H_c * 2 ^ (T * B) * 2 ^ (L₂ * S₁ * K_N) := by ring
    _ = (L₁ * L₂) * (d + 1) * H_c * 2 ^ (T * B) * 2 ^ (L₂ * S₁ * K_N) := by
        simp; ring

def algBase_S (D : ℕ) : ℕ := 24 * (D + 1)
def algBase_U1 (D : ℕ) : ℕ := 16 * (D + 16)
def algBase_U2 (D K_N : ℕ) : ℕ := 128 * (D + 5) * K_N
def algBase_a1 (D K_N : ℕ) : ℕ := 2 * algBase_S D * algBase_U2 D K_N
def algBase_a2 (D : ℕ) : ℕ := 2 * algBase_S D * algBase_U1 D
def algBase_aT (D K_N : ℕ) : ℕ := 2 * algBase_S D * algBase_U1 D * algBase_U2 D K_N
def algC_big (D K_N : ℕ) : ℕ := 4 * algBase_S D * algBase_aT D K_N * (D + K_N + 50)
def algB0 (D K_N : ℕ) : ℕ := max 20 (algC_big D K_N)

private structure LargeAlgParams (D K_N B : ℕ) where
  S : ℕ
  S₁ : ℕ
  L₁ : ℕ
  L₂ : ℕ
  T : ℕ
  M_deg : ℕ
  M₁ : ℕ
  E_A : ℕ
  E_Hc : ℕ
  E_MR : ℕ
  E_lower : ℕ
  E_err : ℕ
  E_BH : ℕ
  E_Lambda : ℕ
  hS_eq : S = algBase_S D * B
  hS₁_eq : S₁ = 13 * S
  hL₁_eq : L₁ = algBase_a1 D K_N * B
  hL₂_eq : L₂ = algBase_a2 D * B * B
  hT_eq : T = algBase_aT D K_N * B * B
  hMdeg_eq : M_deg = D + T + L₁ * S
  hM₁_eq : M₁ = D + T + L₁ * S₁
  hEA_eq : E_A = B + T * B + 2 * M_deg * B + L₂ * S * K_N
  hEHc_eq : E_Hc = E_A + B
  hEMR_eq : E_MR = B + E_Hc + D * K_N + 10 * L₁ * S₁ * K_N + 10 * L₂ * S₁ * K_N
  hElower_eq : E_lower =
    B + D * K_N + 2 * M₁ * B + D * (2 * B + E_Hc + T * B + L₂ * S₁ * K_N) + (K_N + 2) * T
  hEerr_eq : E_err = 3 * B + E_Hc + D * K_N + 2 * T * B + 2 * L₁ * S₁ * K_N + 2 * L₂ * S₁ * K_N
  hEBH_eq : E_BH = E_err + B + 11 * S * T + 2 * T + 3 * T * B + 1
  hELam_eq : E_Lambda = E_lower + E_BH + 3
  hB20 : 20 ≤ B
  hKN4 : 4 ≤ K_N
  hKN_le_B : K_N ≤ B
  hS2 : 2 ≤ S
  hT1 : 1 ≤ T
  hL₁1 : 1 ≤ L₁
  hL₂1 : 1 ≤ L₂
  hsiegel_dim : 2 * S * T ≤ L₁ * L₂
  hzero_dim : 3 * L₁ * L₂ ≤ S₁ * T
  hmain : T * B + E_MR + E_lower + 3 ≤ S * T
  hnoninj : 4 * B + 2 * D * B + D * K_N + 1 ≤ E_Lambda
  hLam_ub : E_Lambda ≤ 16 * S * T
  hL₁L₂D_pow : L₁ * L₂ * (D + 1) ≤ 2 ^ B
  hM₁_pow : M₁ + 1 ≤ 2 ^ B
  hMdeg_pow : M_deg + 1 ≤ 2 ^ B
  hL₁L₂KN_pow : (L₁ + L₂) * K_N ≤ 2 ^ B
  h2L₁L₂_pow : 2 * (L₁ + L₂) ≤ 2 ^ B
  h78S_pow : 78 * S ≤ 2 ^ B
  hT_pow : T ≤ 2 ^ B
  hL₂_pow : L₂ ≤ 2 ^ B
  hD_pow : D + 1 ≤ 2 ^ B

private theorem alg_main_of {D K_N B S S₁ L₁ L₂ T M_deg M₁ E_A E_Hc E_MR E_lower low : ℕ}
    (hS₁ : S₁ = 13 * S)
    (hMdeg : M_deg = D + T + L₁ * S)
    (hM₁ : M₁ = D + T + L₁ * S₁)
    (hEA : E_A = B + T * B + 2 * M_deg * B + L₂ * S * K_N)
    (hEHc : E_Hc = E_A + B)
    (hEMR : E_MR = B + E_Hc + D * K_N + 10 * L₁ * S₁ * K_N + 10 * L₂ * S₁ * K_N)
    (hElow : E_lower =
      B + D * K_N + 2 * M₁ * B + D * (2 * B + E_Hc + T * B + L₂ * S₁ * K_N) + (K_N + 2) * T)
    (hlow_eq : low = (2 * D * D + 8 * D + 4) * B + (2 * D) * K_N + (K_N + 2) * T +
      130 * L₁ * S * K_N + 3)
    (hp1 : 4 * ((4 * D + 6) * (T * B)) ≤ S * T)
    (hp2 : 4 * ((2 * D + 28) * (L₁ * S * B)) ≤ S * T)
    (hp3 : 4 * ((14 * D + 131) * (L₂ * S * K_N)) ≤ S * T)
    (hp4 : 4 * low ≤ S * T) :
    T * B + E_MR + E_lower + 3 ≤ S * T := by
  have hEA_eq : E_A = 3 * (T * B) + 2 * (L₁ * S * B) + L₂ * S * K_N + (2 * D * B + B) := by
    rw [hEA, hMdeg]; ring
  have h1 : E_MR = E_A + 2 * B + D * K_N + 130 * (L₁ * S * K_N) + 130 * (L₂ * S * K_N) := by
    rw [hEMR, hEHc, hS₁]; ring
  have h2 : E_lower = 2 * (T * B) + 26 * (L₁ * S * B) + D * E_A + D * (T * B) +
      13 * D * (L₂ * S * K_N) + (5 * D * B + B + D * K_N + (K_N + 2) * T) := by
    rw [hElow, hEHc, hM₁, hS₁]; ring
  have hid : T * B + E_MR + E_lower + 3 =
      (4 * D + 6) * (T * B) + (2 * D + 28) * (L₁ * S * B) + (14 * D + 131) * (L₂ * S * K_N) + low := by
    rw [h1, h2, hEA_eq, hlow_eq]; ring
  rw [hid]
  omega

private theorem alg_lam_ub_of {S T B E_MR E_lower E_err E_BH E_Lambda : ℕ}
    (h1 : T * B + E_MR + E_lower + 3 ≤ S * T)
    (h2 : E_err ≤ E_MR + 2 * B + 2 * (T * B))
    (h3 : E_BH = E_err + B + 11 * (S * T) + 2 * T + 3 * (T * B) + 1)
    (h4 : E_Lambda = E_lower + E_BH + 3)
    (h5 : 4 * (T * B) ≤ S * T)
    (h6 : 2 * T + 3 * B + 1 ≤ S * T) :
    E_Lambda ≤ 16 * S * T := by
  rw [h4, h3]
  calc E_lower + (E_err + B + 11 * (S * T) + 2 * T + 3 * (T * B) + 1) + 3
      ≤ E_lower + ((E_MR + 2 * B + 2 * (T * B)) + B + 11 * (S * T) + 2 * T + 3 * (T * B) + 1) + 3 := by
        gcongr
    _ = (T * B + E_MR + E_lower + 3) + 4 * (T * B) + (2 * T + 3 * B + 1) + 11 * (S * T) := by ring
    _ ≤ S * T + S * T + S * T + 11 * (S * T) := by gcongr
    _ = 14 * (S * T) := by ring
    _ ≤ 16 * (S * T) := Nat.mul_le_mul_right _ (by omega)
    _ = 16 * S * T := by ring

private theorem alg_noninj_of {D K_N B S T M₁ E_lower E_err E_BH E_Lambda : ℕ}
    (hD : D ≤ M₁)
    (hElow : B + D * K_N + 2 * M₁ * B ≤ E_lower)
    (hEBH : E_BH = E_err + B + 11 * S * T + 2 * T + 3 * T * B + 1)
    (hELam : E_Lambda = E_lower + E_BH + 3)
    (h4B : 4 * B + D * K_N + 1 ≤ 11 * S * T) :
    4 * B + 2 * D * B + D * K_N + 1 ≤ E_Lambda := by
  have hDB : 2 * D * B ≤ 2 * M₁ * B := Nat.mul_le_mul_right B (Nat.mul_le_mul_left 2 hD)
  omega

private theorem alg_hp4_helper {D K_N B : ℕ} (hD : 1 ≤ D) (hKN : 4 ≤ K_N) (hB20 : 20 ≤ B)
    (hC : 4 * algBase_S D * algBase_aT D K_N * (D + K_N + 50) ≤ B) :
    4 * ((2 * D * D + 8 * D + 4) * B + (2 * D) * K_N + (K_N + 2) * (algBase_aT D K_N * B * B) +
      130 * (algBase_a1 D K_N * B) * (algBase_S D * B) * K_N + 3) ≤
      (algBase_S D * B) * (algBase_aT D K_N * B * B) := by
  have hB1 : 1 ≤ B := by omega
  have haS_pos : 1 ≤ algBase_S D := by unfold algBase_S; omega
  have hU1_pos : 1 ≤ algBase_U1 D := by unfold algBase_U1; omega
  have hU2_pos : 1 ≤ algBase_U2 D K_N := by unfold algBase_U2; exact Nat.mul_pos (by omega) (by omega)
  have ha1_le : algBase_a1 D K_N ≤ algBase_aT D K_N := by
    unfold algBase_a1 algBase_aT
    rw [mul_assoc (2 * algBase_S D), mul_comm (algBase_U1 D) (algBase_U2 D K_N), ← mul_assoc]
    exact Nat.le_mul_of_pos_right _ hU1_pos
  have haT_pos : 1 ≤ algBase_aT D K_N := by
    unfold algBase_aT
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) haS_pos) hU1_pos) hU2_pos
  have haTaS_B2 : 1 ≤ algBase_S D * algBase_aT D K_N * B ^ 2 :=
    Nat.mul_pos (Nat.mul_pos haS_pos haT_pos) (Nat.pow_pos hB1)
  have hDD : 2 * D * D + 8 * D + 4 ≤ algBase_S D * algBase_aT D K_N := by
    have hD1 : 2 * (D + 1) ≤ algBase_S D := by unfold algBase_S; omega
    have hdu : D + 4 ≤ algBase_U1 D := by unfold algBase_U1; omega
    have hut : algBase_U1 D ≤ algBase_aT D K_N := by
      unfold algBase_aT
      calc algBase_U1 D = 1 * algBase_U1 D * 1 := by ring
        _ ≤ (2 * algBase_S D) * algBase_U1 D * algBase_U2 D K_N :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hU2_pos
    have hD2 : D + 4 ≤ algBase_aT D K_N := hdu.trans hut
    have hle : 2 * D * D + 8 * D + 4 ≤ (2 * (D + 1)) * (D + 4) := by nlinarith
    exact hle.trans (Nat.mul_le_mul hD1 hD2)
  have hB1' : (2 * D * D + 8 * D + 4) * B ≤ algBase_S D * algBase_aT D K_N * K_N * B ^ 2 := by
    have hBK : B ≤ K_N * B ^ 2 := by
      calc B = 1 * B * 1 := by ring
        _ ≤ K_N * B * B := Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) hB1
        _ = K_N * B ^ 2 := by ring
    calc (2 * D * D + 8 * D + 4) * B ≤ (algBase_S D * algBase_aT D K_N) * B :=
          Nat.mul_le_mul_right B hDD
      _ ≤ (algBase_S D * algBase_aT D K_N) * (K_N * B ^ 2) := Nat.mul_le_mul_left _ hBK
      _ = algBase_S D * algBase_aT D K_N * K_N * B ^ 2 := by ring
  have hB2' : (2 * D) * K_N ≤ algBase_S D * algBase_aT D K_N * K_N * B ^ 2 := by
    have h2D : 2 * D ≤ algBase_S D := by unfold algBase_S; omega
    have h1_aTB2 : 1 ≤ algBase_aT D K_N * B ^ 2 := Nat.mul_pos haT_pos (Nat.pow_pos hB1)
    calc (2 * D) * K_N ≤ algBase_S D * K_N := Nat.mul_le_mul_right K_N h2D
      _ = algBase_S D * 1 * K_N := by ring
      _ ≤ algBase_S D * (algBase_aT D K_N * B ^ 2) * K_N :=
          Nat.mul_le_mul_right K_N (Nat.mul_le_mul_left _ h1_aTB2)
      _ = algBase_S D * algBase_aT D K_N * K_N * B ^ 2 := by ring
  have hB3' : (K_N + 2) * (algBase_aT D K_N * B * B) ≤
      2 * algBase_S D * algBase_aT D K_N * K_N * B ^ 2 := by
    have hK2 : K_N + 2 ≤ 2 * K_N := by omega
    have hT_le : algBase_aT D K_N * B * B ≤ algBase_S D * algBase_aT D K_N * B ^ 2 := by
      calc algBase_aT D K_N * B * B = 1 * (algBase_aT D K_N * B ^ 2) := by ring
        _ ≤ algBase_S D * (algBase_aT D K_N * B ^ 2) := Nat.mul_le_mul_right _ haS_pos
        _ = algBase_S D * algBase_aT D K_N * B ^ 2 := by ring
    calc (K_N + 2) * (algBase_aT D K_N * B * B) ≤
          (2 * K_N) * (algBase_S D * algBase_aT D K_N * B ^ 2) := Nat.mul_le_mul hK2 hT_le
      _ = 2 * algBase_S D * algBase_aT D K_N * K_N * B ^ 2 := by ring
  have hB4' : 130 * (algBase_a1 D K_N * B) * (algBase_S D * B) * K_N ≤
      130 * algBase_S D * algBase_aT D K_N * K_N * B ^ 2 := by
    calc 130 * (algBase_a1 D K_N * B) * (algBase_S D * B) * K_N
        = 130 * algBase_S D * algBase_a1 D K_N * K_N * B ^ 2 := by ring
      _ ≤ 130 * algBase_S D * algBase_aT D K_N * K_N * B ^ 2 := by gcongr
  have hB5' : 3 ≤ algBase_S D * algBase_aT D K_N * K_N * B ^ 2 := by
    have : 4 ≤ algBase_S D * algBase_aT D K_N * K_N * B ^ 2 := by
      calc 4 ≤ K_N := hKN
        _ = 1 * K_N := (one_mul _).symm
        _ ≤ (algBase_S D * algBase_aT D K_N * B ^ 2) * K_N := Nat.mul_le_mul_right K_N haTaS_B2
        _ = algBase_S D * algBase_aT D K_N * K_N * B ^ 2 := by ring
    omega
  let Z := algBase_S D * algBase_aT D K_N * K_N * B ^ 2
  have hlow_poly : (2 * D * D + 8 * D + 4) * B + (2 * D) * K_N +
      (K_N + 2) * (algBase_aT D K_N * B * B) +
      130 * (algBase_a1 D K_N * B) * (algBase_S D * B) * K_N + 3 ≤
      135 * Z := by
    have h1' : (2 * D * D + 8 * D + 4) * B ≤ Z := hB1'
    have h2' : (2 * D) * K_N ≤ Z := hB2'
    have h3' : (K_N + 2) * (algBase_aT D K_N * B * B) ≤ 2 * Z := by
      calc (K_N + 2) * (algBase_aT D K_N * B * B)
          ≤ 2 * algBase_S D * algBase_aT D K_N * K_N * B ^ 2 := hB3'
        _ = 2 * Z := by dsimp [Z]; ring
    have h4' : 130 * (algBase_a1 D K_N * B) * (algBase_S D * B) * K_N ≤ 130 * Z := by
      calc 130 * (algBase_a1 D K_N * B) * (algBase_S D * B) * K_N
          ≤ 130 * algBase_S D * algBase_aT D K_N * K_N * B ^ 2 := hB4'
        _ = 130 * Z := by dsimp [Z]; ring
    have h5' : 3 ≤ Z := hB5'
    omega
  have haT_135 : 135 ≤ algBase_S D * algBase_aT D K_N := by
    have hu1_16 : 16 ≤ algBase_U1 D := by unfold algBase_U1; omega
    have hu2_128 : 128 ≤ algBase_U2 D K_N := by
      unfold algBase_U2
      calc 128 ≤ 128 * (D + 5) := by omega
        _ ≤ 128 * (D + 5) * K_N := Nat.le_mul_of_pos_right _ (by omega)
    have haT_ge : 135 ≤ algBase_aT D K_N := by
      unfold algBase_aT
      calc 135 ≤ 1 * 16 * 128 := by omega
        _ ≤ (2 * algBase_S D) * algBase_U1 D * algBase_U2 D K_N :=
            Nat.mul_le_mul (Nat.mul_le_mul (by omega) hu1_16) hu2_128
    exact haT_ge.trans (Nat.le_mul_of_pos_left _ haS_pos)
  have h540 : 4 * 135 * K_N ≤ 4 * algBase_S D * algBase_aT D K_N * (D + K_N + 50) := by
    calc 4 * 135 * K_N ≤ 4 * (algBase_S D * algBase_aT D K_N) * K_N :=
          Nat.mul_le_mul_right K_N (Nat.mul_le_mul_left 4 haT_135)
      _ = 4 * algBase_S D * algBase_aT D K_N * K_N := by ring
      _ ≤ 4 * algBase_S D * algBase_aT D K_N * (D + K_N + 50) := Nat.mul_le_mul_left _ (by omega)
  calc 4 * ((2 * D * D + 8 * D + 4) * B + (2 * D) * K_N +
        (K_N + 2) * (algBase_aT D K_N * B * B) +
        130 * (algBase_a1 D K_N * B) * (algBase_S D * B) * K_N + 3)
      ≤ 4 * (135 * Z) := Nat.mul_le_mul_left 4 hlow_poly
    _ = (4 * 135 * K_N) * (algBase_S D * algBase_aT D K_N * B ^ 2) := by dsimp [Z]; ring
    _ ≤ (4 * algBase_S D * algBase_aT D K_N * (D + K_N + 50)) *
          (algBase_S D * algBase_aT D K_N * B ^ 2) := Nat.mul_le_mul_right _ h540
    _ ≤ B * (algBase_S D * algBase_aT D K_N * B ^ 2) := Nat.mul_le_mul_right _ hC
    _ = (algBase_S D * B) * (algBase_aT D K_N * B * B) := by ring

private theorem alg_pow_bounds_of {D K_N B S S₁ L₁ L₂ T M_deg M₁ : ℕ}
    (hD : 1 ≤ D) (hKN : 4 ≤ K_N) (hB20 : 20 ≤ B)
    (hC_pos : 4 * algBase_S D * algBase_aT D K_N * (D + K_N + 50) ≤ B)
    (hS_eq : S = algBase_S D * B)
    (hS₁_eq : S₁ = 13 * S)
    (hL₁_eq : L₁ = algBase_a1 D K_N * B)
    (hL₂_eq : L₂ = algBase_a2 D * B * B)
    (hT_eq : T = algBase_aT D K_N * B * B)
    (hMdeg_eq : M_deg = D + T + L₁ * S)
    (hM₁_eq : M₁ = D + T + L₁ * S₁) :
    L₁ * L₂ * (D + 1) ≤ 2 ^ B ∧
      M₁ + 1 ≤ 2 ^ B ∧
      M_deg + 1 ≤ 2 ^ B ∧
      (L₁ + L₂) * K_N ≤ 2 ^ B ∧
      2 * (L₁ + L₂) ≤ 2 ^ B ∧
      78 * S ≤ 2 ^ B ∧
      T ≤ 2 ^ B ∧
      L₂ ≤ 2 ^ B ∧
      D + 1 ≤ 2 ^ B := by
  have hB1 : 1 ≤ B := by omega
  have hB4_pow : B ^ 4 ≤ 2 ^ B :=
    (PiTower.Round8EffectiveTwoLogAndS2SuperLiouville.pow_four_le_two_pow_pred hB20).trans
      (Nat.pow_le_pow_right (by omega) (Nat.sub_le B 1))
  let aS := algBase_S D
  let U1 := algBase_U1 D
  let U2 := algBase_U2 D K_N
  let a1 := algBase_a1 D K_N
  let a2 := algBase_a2 D
  let aT := algBase_aT D K_N
  have haS_pos : 1 ≤ aS := by dsimp [aS, algBase_S]; omega
  have hU1_pos : 1 ≤ U1 := by dsimp [U1, algBase_U1]; omega
  have hU2_pos : 1 ≤ U2 := by dsimp [U2, algBase_U2]; exact Nat.mul_pos (by omega) (by omega)
  have ha1_eq : a1 = 2 * aS * U2 := rfl
  have ha2_eq : a2 = 2 * aS * U1 := rfl
  have haT_eq : aT = 2 * aS * U1 * U2 := rfl
  have ha1a2 : a1 * a2 = 2 * aS * aT := by rw [ha1_eq, ha2_eq, haT_eq]; ring
  have haT_pos : 1 ≤ aT := by rw [haT_eq]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) haS_pos) hU1_pos) hU2_pos
  have ha1_le_aT : a1 ≤ aT := by
    have heq : U1 * a1 = aT := by rw [ha1_eq, haT_eq]; ring
    rw [← heq]; exact Nat.le_mul_of_pos_left _ hU1_pos
  have ha2_le_aT : a2 ≤ aT := by
    have heq : U2 * a2 = aT := by rw [ha2_eq, haT_eq]; ring
    rw [← heq]; exact Nat.le_mul_of_pos_left _ hU2_pos
  have haTaS_B2 : 1 ≤ aS * aT * B ^ 2 :=
    Nat.mul_pos (Nat.mul_pos haS_pos haT_pos) (Nat.pow_pos hB1)
  have hC_ge : ∀ x, x ≤ 4 * aS * aT * (D + K_N + 50) * B ^ 3 → x ≤ 2 ^ B := by
    intro x hx
    refine hx.trans ?_
    calc 4 * aS * aT * (D + K_N + 50) * B ^ 3
        ≤ B * B ^ 3 := Nat.mul_le_mul_right _ hC_pos
      _ = B ^ 4 := by ring
      _ ≤ 2 ^ B := hB4_pow
  have haS_aT_B2 : ∀ c, c ≤ 4 * (D + K_N + 50) →
      c * aS * aT * B ^ 2 ≤ 4 * aS * aT * (D + K_N + 50) * B ^ 3 := by
    intro c hc
    calc c * aS * aT * B ^ 2 ≤ (4 * (D + K_N + 50)) * aS * aT * B ^ 2 := by gcongr
      _ = 4 * aS * aT * (D + K_N + 50) * B ^ 2 := by ring
      _ = 4 * aS * aT * (D + K_N + 50) * 1 * B ^ 2 := by ring
      _ ≤ 4 * aS * aT * (D + K_N + 50) * B * B ^ 2 := by gcongr
      _ = 4 * aS * aT * (D + K_N + 50) * B ^ 3 := by ring
  have hL₁L₂D_pow : L₁ * L₂ * (D + 1) ≤ 2 ^ B := by
    refine hC_ge _ ?_
    have heq : L₁ * L₂ * (D + 1) = 2 * aS * aT * (D + 1) * B ^ 3 := by
      calc L₁ * L₂ * (D + 1) = (a1 * a2) * (D + 1) * B ^ 3 := by rw [hL₁_eq, hL₂_eq]; ring
        _ = (2 * aS * aT) * (D + 1) * B ^ 3 := by rw [ha1a2]
        _ = 2 * aS * aT * (D + 1) * B ^ 3 := by ring
    rw [heq]
    gcongr <;> omega
  have hM₁_pow : M₁ + 1 ≤ 2 ^ B := by
    refine hC_ge _ ?_
    have hM1_eq : M₁ + 1 = (D + 1) + aT * B ^ 2 + 13 * a1 * aS * B ^ 2 := by
      rw [hM₁_eq, hT_eq, hL₁_eq, hS₁_eq, hS_eq]; ring
    have hD1 : D + 1 ≤ aS * aT * B ^ 2 := by
      calc D + 1 ≤ aS := by dsimp [aS, algBase_S]; omega
        _ = aS * 1 := (mul_one _).symm
        _ ≤ aS * (aT * B ^ 2) := Nat.mul_le_mul_left aS (Nat.mul_pos haT_pos (Nat.pow_pos hB1))
        _ = aS * aT * B ^ 2 := by ring
    have haT_le : aT * B ^ 2 ≤ aS * aT * B ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ haS_pos)
    have h13_le : 13 * a1 * aS * B ^ 2 ≤ 13 * (aS * aT * B ^ 2) := by
      calc 13 * a1 * aS * B ^ 2 = 13 * (aS * a1 * B ^ 2) := by ring
        _ ≤ 13 * (aS * aT * B ^ 2) := by gcongr
    have hsum : M₁ + 1 ≤ 15 * aS * aT * B ^ 2 := by
      rw [hM1_eq]
      calc (D + 1) + aT * B ^ 2 + 13 * a1 * aS * B ^ 2
          ≤ aS * aT * B ^ 2 + aS * aT * B ^ 2 + 13 * (aS * aT * B ^ 2) := by gcongr
        _ = 15 * aS * aT * B ^ 2 := by ring
    exact hsum.trans (haS_aT_B2 15 (by omega))
  have hMdeg_pow : M_deg + 1 ≤ 2 ^ B := by
    have : M_deg ≤ M₁ := by
      rw [hMdeg_eq, hM₁_eq, hS₁_eq]
      have : L₁ * S ≤ L₁ * (13 * S) := Nat.mul_le_mul_left L₁ (by omega)
      omega
    exact (Nat.succ_le_succ this).trans hM₁_pow
  have hL₁L₂KN_pow : (L₁ + L₂) * K_N ≤ 2 ^ B := by
    refine hC_ge _ ?_
    have ha1B : a1 * B ≤ aT * B ^ 2 := by
      calc a1 * B ≤ aT * B := Nat.mul_le_mul_right B ha1_le_aT
        _ ≤ aT * (B * B) := Nat.mul_le_mul_left aT (Nat.le_mul_of_pos_right B hB1)
        _ = aT * B ^ 2 := by ring
    have ha2B2 : a2 * B ^ 2 ≤ aT * B ^ 2 := Nat.mul_le_mul_right (B ^ 2) ha2_le_aT
    have hsum : (L₁ + L₂) * K_N ≤ 2 * K_N * aS * aT * B ^ 2 := by
      calc (L₁ + L₂) * K_N = (a1 * B + a2 * B ^ 2) * K_N := by rw [hL₁_eq, hL₂_eq]; ring
        _ ≤ (aT * B ^ 2 + aT * B ^ 2) * K_N := Nat.mul_le_mul_right K_N (Nat.add_le_add ha1B ha2B2)
        _ = 2 * K_N * 1 * aT * B ^ 2 := by ring
        _ ≤ 2 * K_N * aS * aT * B ^ 2 := by gcongr
    exact hsum.trans (haS_aT_B2 (2 * K_N) (by omega))
  have h2L₁L₂_pow : 2 * (L₁ + L₂) ≤ 2 ^ B := by
    calc 2 * (L₁ + L₂) ≤ K_N * (L₁ + L₂) := Nat.mul_le_mul_right _ (by omega)
      _ = (L₁ + L₂) * K_N := mul_comm _ _
      _ ≤ 2 ^ B := hL₁L₂KN_pow
  have h78S_pow : 78 * S ≤ 2 ^ B := by
    refine hC_ge _ ?_
    have h1 : 78 * S ≤ 78 * aS * aT * B ^ 2 := by
      calc 78 * S = 78 * aS * 1 * B := by rw [hS_eq]; ring
        _ ≤ 78 * aS * aT * (B * B) := Nat.mul_le_mul (Nat.mul_le_mul_left _ haT_pos)
            (Nat.le_mul_of_pos_right B hB1)
        _ = 78 * aS * aT * B ^ 2 := by ring
    exact h1.trans (haS_aT_B2 78 (by omega))
  have hT_pow : T ≤ 2 ^ B := by
    refine hC_ge _ ?_
    have h1 : T ≤ 1 * aS * aT * B ^ 2 := by
      calc T = 1 * aT * B ^ 2 := by rw [hT_eq]; ring
        _ ≤ aS * aT * B ^ 2 := by gcongr
        _ = 1 * aS * aT * B ^ 2 := by ring
    exact h1.trans (haS_aT_B2 1 (by omega))
  have hL₂_pow : L₂ ≤ 2 ^ B := by
    refine hC_ge _ ?_
    have h1 : L₂ ≤ 1 * aS * aT * B ^ 2 := by
      calc L₂ = 1 * a2 * B ^ 2 := by rw [hL₂_eq]; ring
        _ ≤ aS * aT * B ^ 2 := by gcongr
        _ = 1 * aS * aT * B ^ 2 := by ring
    exact h1.trans (haS_aT_B2 1 (by omega))
  have hD_pow : D + 1 ≤ 2 ^ B := by
    refine hC_ge _ ?_
    have h1 : D + 1 ≤ (D + 1) * aS * aT * B ^ 2 := by
      calc D + 1 = (D + 1) * 1 := (mul_one _).symm
        _ ≤ (D + 1) * (aS * aT * B ^ 2) := Nat.mul_le_mul_left _ haTaS_B2
        _ = (D + 1) * aS * aT * B ^ 2 := by ring
    exact h1.trans (haS_aT_B2 (D + 1) (by omega))
  exact ⟨hL₁L₂D_pow, hM₁_pow, hMdeg_pow, hL₁L₂KN_pow, h2L₁L₂_pow, h78S_pow, hT_pow, hL₂_pow, hD_pow⟩

private theorem exists_largeAlgParams_aux
    {D K_N B S S₁ L₁ L₂ T M_deg M₁ E_A E_Hc E_MR E_lower E_err E_BH E_Lambda : ℕ}
    (hD : 1 ≤ D) (hKN : 4 ≤ K_N) (hB : algB0 D K_N ≤ B)
    (hS_eq : S = algBase_S D * B)
    (hS₁_eq : S₁ = 13 * S)
    (hL₁_eq : L₁ = algBase_a1 D K_N * B)
    (hL₂_eq : L₂ = algBase_a2 D * B * B)
    (hT_eq : T = algBase_aT D K_N * B * B)
    (hMdeg_eq : M_deg = D + T + L₁ * S)
    (hM₁_eq : M₁ = D + T + L₁ * S₁)
    (hEA_eq : E_A = B + T * B + 2 * M_deg * B + L₂ * S * K_N)
    (hEHc_eq : E_Hc = E_A + B)
    (hEMR_eq : E_MR = B + E_Hc + D * K_N + 10 * L₁ * S₁ * K_N + 10 * L₂ * S₁ * K_N)
    (hElow_eq : E_lower =
      B + D * K_N + 2 * M₁ * B + D * (2 * B + E_Hc + T * B + L₂ * S₁ * K_N) + (K_N + 2) * T)
    (hEerr_eq : E_err = 3 * B + E_Hc + D * K_N + 2 * T * B + 2 * L₁ * S₁ * K_N + 2 * L₂ * S₁ * K_N)
    (hEBH_eq : E_BH = E_err + B + 11 * S * T + 2 * T + 3 * T * B + 1)
    (hELam_eq : E_Lambda = E_lower + E_BH + 3) :
    Nonempty (LargeAlgParams D K_N B) := by
  have hB20 : 20 ≤ B := le_trans (le_max_left _ _) hB
  have hBC : algC_big D K_N ≤ B := le_trans (le_max_right _ _) hB
  have hB1 : 1 ≤ B := by omega
  let aS := algBase_S D
  let U1 := algBase_U1 D
  let U2 := algBase_U2 D K_N
  let a1 := algBase_a1 D K_N
  let a2 := algBase_a2 D
  let aT := algBase_aT D K_N
  have haS_pos : 1 ≤ aS := by dsimp [aS, algBase_S]; omega
  have hU1_pos : 1 ≤ U1 := by dsimp [U1, algBase_U1]; omega
  have hU2_pos : 1 ≤ U2 := by dsimp [U2, algBase_U2]; exact Nat.mul_pos (by omega) (by omega)
  have ha1_eq : a1 = 2 * aS * U2 := rfl
  have ha2_eq : a2 = 2 * aS * U1 := rfl
  have haT_eq : aT = 2 * aS * U1 * U2 := rfl
  have ha1a2 : a1 * a2 = 2 * aS * aT := by rw [ha1_eq, ha2_eq, haT_eq]; ring
  have haT_U1 : U1 * a1 = aT := by rw [ha1_eq, haT_eq]; ring
  have haT_U2 : U2 * a2 = aT := by rw [ha2_eq, haT_eq]; ring
  have ha1_pos : 1 ≤ a1 := by rw [ha1_eq]; exact Nat.mul_pos (Nat.mul_pos (by omega) haS_pos) hU2_pos
  have ha2_pos : 1 ≤ a2 := by rw [ha2_eq]; exact Nat.mul_pos (Nat.mul_pos (by omega) haS_pos) hU1_pos
  have haT_pos : 1 ≤ aT := by rw [haT_eq]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) haS_pos) hU1_pos) hU2_pos
  have hC_pos : 4 * aS * aT * (D + K_N + 50) ≤ B := hBC
  have hKN_le_B : K_N ≤ B := by
    have h4ST : 1 ≤ 4 * aS * aT := Nat.mul_pos (Nat.mul_pos (by omega) haS_pos) haT_pos
    calc K_N ≤ D + K_N + 50 := by omega
      _ ≤ 4 * aS * aT * (D + K_N + 50) := Nat.le_mul_of_pos_left _ h4ST
      _ ≤ B := hC_pos
  have hS2 : 2 ≤ S := by
    have haS2 : 2 ≤ aS := by dsimp [aS, algBase_S]; omega
    rw [hS_eq]
    exact haS2.trans (Nat.le_mul_of_pos_right aS hB1)
  have hT1 : 1 ≤ T := by rw [hT_eq]; exact Nat.mul_pos (Nat.mul_pos haT_pos hB1) hB1
  have hL₁1 : 1 ≤ L₁ := by rw [hL₁_eq]; exact Nat.mul_pos ha1_pos hB1
  have hL₂1 : 1 ≤ L₂ := by rw [hL₂_eq]; exact Nat.mul_pos (Nat.mul_pos ha2_pos hB1) hB1
  have hL₁L₂_eq : L₁ * L₂ = 2 * S * T := by
    calc L₁ * L₂ = (a1 * a2) * B ^ 3 := by rw [hL₁_eq, hL₂_eq]; ring
      _ = (2 * aS * aT) * B ^ 3 := by rw [ha1a2]
      _ = 2 * S * T := by rw [hS_eq, hT_eq]; ring
  have hsiegel_dim : 2 * S * T ≤ L₁ * L₂ := hL₁L₂_eq.ge
  have hzero_dim : 3 * L₁ * L₂ ≤ S₁ * T := by
    have h1 : 3 * (L₁ * L₂) = 6 * (S * T) := by rw [hL₁L₂_eq]; ring
    have h2 : S₁ * T = 13 * (S * T) := by rw [hS₁_eq]; ring
    rw [mul_assoc 3 L₁ L₂, h1, h2]
    omega
  have hp1 : 4 * ((4 * D + 6) * (T * B)) ≤ S * T := by
    have hD_step : 4 * (4 * D + 6) ≤ aS := by dsimp [aS, algBase_S]; omega
    calc 4 * ((4 * D + 6) * (T * B)) = (4 * (4 * D + 6)) * (T * B) := by ring
      _ ≤ aS * (T * B) := Nat.mul_le_mul_right _ hD_step
      _ = S * T := by rw [hS_eq]; ring
  have hp2 : 4 * ((2 * D + 28) * (L₁ * S * B)) ≤ S * T := by
    have hU_step : 4 * (2 * D + 28) ≤ U1 := by dsimp [U1, algBase_U1]; omega
    calc 4 * ((2 * D + 28) * (L₁ * S * B))
        = (4 * (2 * D + 28)) * a1 * S * B ^ 2 := by rw [hL₁_eq]; ring
      _ ≤ U1 * a1 * S * B ^ 2 := by gcongr
      _ = aT * S * B ^ 2 := by rw [haT_U1]
      _ = S * T := by rw [hT_eq]; ring
  have hp3 : 4 * ((14 * D + 131) * (L₂ * S * K_N)) ≤ S * T := by
    have hU_step : 4 * (14 * D + 131) * K_N ≤ U2 := by
      have h5 : 4 * (14 * D + 131) ≤ 128 * (D + 5) := by omega
      dsimp [U2, algBase_U2]
      exact Nat.mul_le_mul_right K_N h5
    calc 4 * ((14 * D + 131) * (L₂ * S * K_N))
        = (4 * (14 * D + 131) * K_N) * a2 * S * B ^ 2 := by rw [hL₂_eq]; ring
      _ ≤ U2 * a2 * S * B ^ 2 := by gcongr
      _ = aT * S * B ^ 2 := by rw [haT_U2]
      _ = S * T := by rw [hT_eq]; ring
  have hp4 : 4 * ((2 * D * D + 8 * D + 4) * B + (2 * D) * K_N + (K_N + 2) * T +
      130 * L₁ * S * K_N + 3) ≤ S * T := by
    rw [hS_eq, hT_eq, hL₁_eq]
    exact alg_hp4_helper hD hKN hB20 hC_pos
  have hmain : T * B + E_MR + E_lower + 3 ≤ S * T :=
    alg_main_of hS₁_eq hMdeg_eq hM₁_eq hEA_eq hEHc_eq hEMR_eq hElow_eq rfl hp1 hp2 hp3 hp4
  have hEerr_le : E_err ≤ E_MR + 2 * B + 2 * (T * B) := by
    calc E_err
        = (B + E_Hc + D * K_N + 2 * (L₁ * S₁ * K_N) + 2 * (L₂ * S₁ * K_N)) +
            2 * B + 2 * (T * B) := by rw [hEerr_eq]; ring
      _ ≤ (B + E_Hc + D * K_N + 10 * (L₁ * S₁ * K_N) + 10 * (L₂ * S₁ * K_N)) +
            2 * B + 2 * (T * B) := by gcongr <;> omega
      _ = E_MR + 2 * B + 2 * (T * B) := by rw [hEMR_eq]; ring
  have h4TB : 4 * (T * B) ≤ S * T := by
    have : 4 ≤ aS := by dsimp [aS, algBase_S]; omega
    calc 4 * (T * B) ≤ aS * (T * B) := by gcongr
      _ = S * T := by rw [hS_eq]; ring
  have hmisc : 2 * T + 3 * B + 1 ≤ S * T := by
    have h5S : 5 * S ≤ 10 * T := by
      have hDU : 120 * (D + 1) ≤ aT := by
        have haS_g : 24 * (D + 1) = aS := rfl
        have hu1_g : 5 ≤ U1 := by dsimp [U1, algBase_U1]; omega
        rw [haT_eq]
        calc 120 * (D + 1) = 5 * aS := by rw [← haS_g]; ring
          _ ≤ U1 * aS := Nat.mul_le_mul_right aS hu1_g
          _ = 1 * aS * U1 * 1 := by ring
          _ ≤ 2 * aS * U1 * U2 :=
              Nat.mul_le_mul (Nat.mul_le_mul_right U1 (Nat.mul_le_mul_right aS (by omega))) hU2_pos
      calc 5 * S = 120 * (D + 1) * B := by rw [hS_eq]; dsimp [aS, algBase_S]; ring
        _ ≤ aT * B := Nat.mul_le_mul_right B hDU
        _ ≤ aT * (B * B) := Nat.mul_le_mul_left aT (Nat.le_mul_of_pos_right B hB1)
        _ = T := by rw [hT_eq]; ring
        _ ≤ 10 * T := by omega
    have hB_S : B ≤ S := by rw [hS_eq]; exact Nat.le_mul_of_pos_left B haS_pos
    have hS20 : 20 ≤ S := by
      have : 20 ≤ aS := by dsimp [aS, algBase_S]; omega
      rw [hS_eq]
      exact this.trans (Nat.le_mul_of_pos_right aS hB1)
    calc 2 * T + 3 * B + 1 ≤ 2 * T + 5 * B := by omega
      _ ≤ 2 * T + 5 * S := by gcongr
      _ ≤ 2 * T + 10 * T := by gcongr
      _ ≤ 20 * T := by omega
      _ ≤ S * T := Nat.mul_le_mul_right T hS20
  have hLam_ub : E_Lambda ≤ 16 * S * T :=
    alg_lam_ub_of hmain hEerr_le (by rw [hEBH_eq]; ring) hELam_eq h4TB hmisc
  have hnoninj : 4 * B + 2 * D * B + D * K_N + 1 ≤ E_Lambda := by
    have hDM : D ≤ M₁ := by rw [hM₁_eq]; omega
    have hElow_bd : B + D * K_N + 2 * M₁ * B ≤ E_lower := by rw [hElow_eq]; omega
    have h4B : 4 * B + D * K_N + 1 ≤ 11 * S * T := by
      have h1 : B ≤ S * T := by
        calc B ≤ S := by rw [hS_eq]; exact Nat.le_mul_of_pos_left B haS_pos
          _ ≤ S * T := Nat.le_mul_of_pos_right S hT1
      have h2 : D * K_N ≤ S * T := by
        have hD_S : D ≤ S := by
          have : D ≤ aS := by dsimp [aS, algBase_S]; omega
          rw [hS_eq]
          exact this.trans (Nat.le_mul_of_pos_right aS hB1)
        have hKN_T : K_N ≤ T := by
          have : K_N ≤ U2 := by
            dsimp [U2, algBase_U2]
            exact Nat.le_mul_of_pos_left K_N (by omega)
          have hUT : U2 ≤ aT := by
            rw [haT_eq]; exact Nat.le_mul_of_pos_left U2 (Nat.mul_pos (Nat.mul_pos (by omega) haS_pos) hU1_pos)
          rw [hT_eq]
          exact ((this.trans hUT).trans (Nat.le_mul_of_pos_right aT hB1)).trans
            (Nat.le_mul_of_pos_right (aT * B) hB1)
        exact Nat.mul_le_mul hD_S hKN_T
      have hST1 : 1 ≤ S * T := Nat.mul_pos (by omega) hT1
      calc 4 * B + D * K_N + 1 ≤ 4 * (S * T) + (S * T) + (S * T) := by omega
        _ = 6 * (S * T) := by ring
        _ ≤ 11 * (S * T) := Nat.mul_le_mul_right _ (by omega)
        _ = 11 * S * T := by ring
    exact alg_noninj_of hDM hElow_bd hEBH_eq hELam_eq h4B
  rcases alg_pow_bounds_of hD hKN hB20 hC_pos hS_eq hS₁_eq hL₁_eq hL₂_eq hT_eq hMdeg_eq hM₁_eq with
    ⟨hL₁L₂D_pow, hM₁_pow, hMdeg_pow, hL₁L₂KN_pow, h2L₁L₂_pow, h78S_pow, hT_pow, hL₂_pow, hD_pow⟩
  exact ⟨{
    S := S, S₁ := S₁, L₁ := L₁, L₂ := L₂, T := T,
    M_deg := M_deg, M₁ := M₁, E_A := E_A, E_Hc := E_Hc,
    E_MR := E_MR, E_lower := E_lower, E_err := E_err, E_BH := E_BH, E_Lambda := E_Lambda,
    hS_eq := hS_eq, hS₁_eq := hS₁_eq, hL₁_eq := hL₁_eq, hL₂_eq := hL₂_eq, hT_eq := hT_eq,
    hMdeg_eq := hMdeg_eq, hM₁_eq := hM₁_eq, hEA_eq := hEA_eq, hEHc_eq := hEHc_eq,
    hEMR_eq := hEMR_eq, hElower_eq := hElow_eq, hEerr_eq := hEerr_eq, hEBH_eq := hEBH_eq, hELam_eq := hELam_eq,
    hB20 := hB20, hKN4 := hKN, hKN_le_B := hKN_le_B,
    hS2 := hS2, hT1 := hT1, hL₁1 := hL₁1, hL₂1 := hL₂1,
    hsiegel_dim := hsiegel_dim, hzero_dim := hzero_dim, hmain := hmain,
    hnoninj := hnoninj, hLam_ub := hLam_ub,
    hL₁L₂D_pow := hL₁L₂D_pow, hM₁_pow := hM₁_pow, hMdeg_pow := hMdeg_pow,
    hL₁L₂KN_pow := hL₁L₂KN_pow, h2L₁L₂_pow := h2L₁L₂_pow, h78S_pow := h78S_pow,
    hT_pow := hT_pow, hL₂_pow := hL₂_pow, hD_pow := hD_pow
  }⟩

private theorem exists_largeAlgParams {D K_N B : ℕ}
    (hD : 1 ≤ D) (hKN : 4 ≤ K_N) (hB : algB0 D K_N ≤ B) :
    Nonempty (LargeAlgParams D K_N B) :=
  exists_largeAlgParams_aux hD hKN hB rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

private theorem polyL2_map_int_le {p : Polynomial ℤ} {d H : ℕ}
    (hpd : p.natDegree ≤ d) (hpH : PiTower.Round8BivariateGelfondResultant.polyNorm p ≤ H) :
    PiTower.SylvesterResultantAndGelfond.polyL2 (p.map (Int.castRingHom ℂ)) p.natDegree ≤
      ((d + 1 : ℕ) : ℝ) * (H : ℝ) := by
  have h1 := PiTower.SylvesterResultantAndGelfond.polyL2_le_sqrt_mul_supNorm
    (p.map (Int.castRingHom ℂ)) p.natDegree
  have hsup : (p.map (Int.castRingHom ℂ)).supNorm =
      (PiTower.Round8BivariateGelfondResultant.polyNorm p : ℝ) :=
    PiTower.Round8BivariateGelfondResultant.polySupNormInt_eq_polyNorm p
  have hsqrt : Real.sqrt ((p.natDegree : ℝ) + 1) ≤ ((d + 1 : ℕ) : ℝ) := by
    have h0 : (0 : ℝ) ≤ (p.natDegree : ℝ) + 1 := by positivity
    calc Real.sqrt ((p.natDegree : ℝ) + 1)
        ≤ Real.sqrt (((p.natDegree : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = (p.natDegree : ℝ) + 1 := Real.sqrt_sq h0
      _ ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hpd
  rw [hsup] at h1
  have hpH_R : (PiTower.Round8BivariateGelfondResultant.polyNorm p : ℝ) ≤ (H : ℝ) := by
    exact_mod_cast hpH
  calc PiTower.SylvesterResultantAndGelfond.polyL2 (p.map (Int.castRingHom ℂ)) p.natDegree
      ≤ Real.sqrt ((p.natDegree : ℝ) + 1) *
          (PiTower.Round8BivariateGelfondResultant.polyNorm p : ℝ) := h1
    _ ≤ ((d + 1 : ℕ) : ℝ) * (H : ℝ) := by
        exact mul_le_mul hsqrt hpH_R (Nat.cast_nonneg _) (by positivity)

private theorem two_log_alg_noninj {N D K_N B : ℕ}
    (hN : 2 ≤ N) (hD : 1 ≤ D)
    {Q : Polynomial ℤ} (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ)))
    (hQ_deg2 : 2 ≤ Q.natDegree) (hQ_degD : Q.natDegree ≤ D)
    {α : ℝ} (hα_root : Polynomial.aeval α Q = 0) (hα1 : 1 < α)
    (hα_le : α ≤ (N : ℝ) + 1) (hN_pow : N + 1 ≤ 2 ^ K_N)
    {H : ℕ} (hQ_H : PiTower.Round8BivariateGelfondResultant.polyNorm Q ≤ H)
    (hH_pow : H ≤ 2 ^ B)
    (P_par : LargeAlgParams D K_N B)
    (hnoninj : ¬ Function.Injective (fun p : Fin P_par.L₁ × Fin P_par.L₂ =>
      (p.1.1 : ℝ) * Real.log α + (p.2.1 : ℝ) * Real.log (N : ℝ))) :
    (1 / 2 : ℝ) ^ P_par.E_Lambda < |α * Real.log α - Real.log (N : ℝ)| := by
  dsimp [Function.Injective] at hnoninj
  push Not at hnoninj
  obtain ⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩, heq, hne⟩ := hnoninj
  have hlogα_pos : 0 < Real.log α := Real.log_pos hα1
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hlogN_half : (1 / 2 : ℝ) < Real.log (N : ℝ) := by
    have h2N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num : (0 : ℝ) < 2) h2N]
  have hdiff : ((i₁.1 : ℤ) - (i₂.1 : ℤ) : ℝ) * Real.log α =
      ((j₂.1 : ℤ) - (j₁.1 : ℤ) : ℝ) * Real.log (N : ℝ) := by
    push_cast
    linarith
  have hi_ne : i₁ ≠ i₂ := by
    intro hi
    subst hi
    have hj_eq_r : ((j₂.1 : ℤ) - (j₁.1 : ℤ) : ℝ) * Real.log (N : ℝ) = 0 := by linarith
    have hj0 : (j₂.1 : ℤ) - (j₁.1 : ℤ) = 0 := by
      rcases mul_eq_zero.mp hj_eq_r with h | h
      · exact_mod_cast h
      · exact absurd h hlogN_pos.ne'
    have hj : j₁ = j₂ := Fin.ext (by omega)
    exact hne (Prod.ext rfl hj)
  let u : ℕ := Int.natAbs ((i₁.1 : ℤ) - (i₂.1 : ℤ))
  let v : ℕ := Int.natAbs ((j₂.1 : ℤ) - (j₁.1 : ℤ))
  have hu1 : 1 ≤ u := Int.natAbs_pos.mpr (by intro h; apply hi_ne; exact Fin.ext (by omega))
  have hu_lt : u < P_par.L₁ := by
    have := i₁.2
    have := i₂.2
    dsimp [u]
    omega
  have hv_lt : v < P_par.L₂ := by
    have := j₁.2
    have := j₂.2
    dsimp [v]
    omega
  have huv_eq : (u : ℝ) * Real.log α = (v : ℝ) * Real.log (N : ℝ) := by
    have habs : |((i₁.1 : ℤ) - (i₂.1 : ℤ) : ℝ)| * Real.log α =
        |((j₂.1 : ℤ) - (j₁.1 : ℤ) : ℝ)| * Real.log (N : ℝ) := by
      have := congrArg abs hdiff
      simpa [abs_mul, abs_of_pos hlogα_pos, abs_of_pos hlogN_pos] using this
    have hu_abs : |((i₁.1 : ℤ) : ℝ) - ((i₂.1 : ℤ) : ℝ)| = (u : ℝ) := by
      have hi_sub : ((i₁.1 : ℤ) : ℝ) - ((i₂.1 : ℤ) : ℝ) = (((i₁.1 : ℤ) - (i₂.1 : ℤ) : ℤ) : ℝ) := by
        push_cast; rfl
      dsimp [u]
      rw [hi_sub, ← Int.cast_abs, Int.abs_eq_natAbs]
      rfl
    have hv_abs : |((j₂.1 : ℤ) : ℝ) - ((j₁.1 : ℤ) : ℝ)| = (v : ℝ) := by
      have hj_sub : ((j₂.1 : ℤ) : ℝ) - ((j₁.1 : ℤ) : ℝ) = (((j₂.1 : ℤ) - (j₁.1 : ℤ) : ℤ) : ℝ) := by
        push_cast; rfl
      dsimp [v]
      rw [hj_sub, ← Int.cast_abs, Int.abs_eq_natAbs]
      rfl
    rw [hu_abs, hv_abs] at habs
    exact habs
  have hv1 : 1 ≤ v := by
    by_contra hv0
    have hvz : v = 0 := by omega
    rw [hvz, Nat.cast_zero, zero_mul] at huv_eq
    have : (u : ℝ) = 0 := (mul_eq_zero.mp huv_eq).resolve_right hlogα_pos.ne'
    have : u = 0 := by exact_mod_cast this
    omega
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu1
  have hΛ_eq : (u : ℝ) * (α * Real.log α - Real.log (N : ℝ)) =
      ((v : ℝ) * α - (u : ℝ)) * Real.log (N : ℝ) := by
    calc (u : ℝ) * (α * Real.log α - Real.log (N : ℝ))
        = α * ((u : ℝ) * Real.log α) - (u : ℝ) * Real.log (N : ℝ) := by ring
      _ = α * ((v : ℝ) * Real.log (N : ℝ)) - (u : ℝ) * Real.log (N : ℝ) := by rw [huv_eq]
      _ = ((v : ℝ) * α - (u : ℝ)) * Real.log (N : ℝ) := by ring
  let R : Polynomial ℤ := Polynomial.C (v : ℤ) * Polynomial.X - Polynomial.C (u : ℤ)
  have hR_deg : R.natDegree = 1 := by
    dsimp [R]
    have hv0 : (v : ℤ) ≠ 0 := by exact_mod_cast (by omega : v ≠ 0)
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
    · refine (Polynomial.natDegree_sub_le _ _).trans ?_
      simp only [Polynomial.natDegree_C, Nat.max_zero]
      exact (Polynomial.natDegree_mul_le (p := Polynomial.C (v : ℤ)) (q := Polynomial.X)).trans
        (by simp)
    · simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
        one_ne_zero, ↓reduceIte, sub_zero]
      exact hv0
  have hR_map_deg : (R.map (Int.castRingHom ℚ)).natDegree = 1 := by
    rw [Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective R, hR_deg]
  have hQ_map_deg : (Q.map (Int.castRingHom ℚ)).natDegree = Q.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective Q
  have hR_ne : R.map (Int.castRingHom ℚ) ≠ 0 := by
    intro hz
    rw [hz, Polynomial.natDegree_zero] at hR_map_deg
    omega
  have hnot_dvd : ¬ (Q.map (Int.castRingHom ℚ)) ∣ (R.map (Int.castRingHom ℚ)) := by
    intro hdvd
    have := Polynomial.natDegree_le_of_dvd hdvd hR_ne
    omega
  have hcop : IsCoprime (Q.map (Int.castRingHom ℚ)) (R.map (Int.castRingHom ℚ)) :=
    isCoprime_rat_of_irreducible_not_dvd hQ_irr hnot_dvd
  have hres1 : (1 : ℝ) ≤ ‖((Q.resultant R : ℤ) : ℂ)‖ :=
    PiTower.SylvesterResultantAndGelfond.one_le_norm_resultant_int_of_isCoprime hcop
  have hres_le := PiTower.SylvesterResultantAndGelfond.norm_resultant_int_le_eval
    Q R (le_refl _) (le_refl _) (by omega) (α : ℂ)
  have hQ_evalC : Polynomial.aeval (α : ℂ) Q = 0 := by
    rw [aeval_real_cast_complex, hα_root, Complex.ofReal_zero]
  rw [hQ_evalC, norm_zero, mul_zero, zero_add] at hres_le
  have h1_le : (1 : ℝ) ≤ ‖((Q.resultant R : ℤ) : ℂ)‖ := hres1
  have hres_eq : Q.resultant R = Q.resultant R Q.natDegree R.natDegree := rfl
  have hnorm_bnd := h1_le.trans hres_le
  have hR_norm : PiTower.Round8BivariateGelfondResultant.polyNorm R ≤ P_par.L₁ + P_par.L₂ := by
    rw [PiTower.Round8BivariateGelfondResultant.polyNorm_le_iff]
    intro m
    dsimp [R]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    rcases m with _ | _ | m
    · simp only [zero_ne_one, ↓reduceIte, zero_sub, Int.natAbs_neg, Int.natAbs_natCast]
      omega
    · simp only [one_ne_zero, ↓reduceIte, sub_zero, Int.natAbs_natCast]
      omega
    · simp [Nat.succ_succ_ne_one]
  have hL2Q : PiTower.SylvesterResultantAndGelfond.polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree ≤
      (2 : ℝ) ^ (2 * B) := by
    have h1 := polyL2_map_int_le hQ_degD hQ_H
    have hD_R : ((D + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ B := by exact_mod_cast P_par.hD_pow
    have hH_R : (H : ℝ) ≤ (2 : ℝ) ^ B := by exact_mod_cast hH_pow
    calc PiTower.SylvesterResultantAndGelfond.polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree
        ≤ ((D + 1 : ℕ) : ℝ) * (H : ℝ) := h1
      _ ≤ (2 : ℝ) ^ B * (2 : ℝ) ^ B := mul_le_mul hD_R hH_R (Nat.cast_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (2 * B) := by rw [← pow_add]; ring_nf
  have hL2R : PiTower.SylvesterResultantAndGelfond.polyL2 (R.map (Int.castRingHom ℂ)) R.natDegree ≤
      (2 : ℝ) ^ B := by
    have h1 := polyL2_map_int_le hR_deg.le hR_norm
    have h2L : ((2 * (P_par.L₁ + P_par.L₂) : ℕ) : ℝ) ≤ (2 : ℝ) ^ B := by
      exact_mod_cast P_par.h2L₁L₂_pow
    rw [hR_deg] at h1 ⊢
    calc PiTower.SylvesterResultantAndGelfond.polyL2 (R.map (Int.castRingHom ℂ)) 1
        ≤ ((1 + 1 : ℕ) : ℝ) * ((P_par.L₁ + P_par.L₂ : ℕ) : ℝ) := h1
      _ = ((2 * (P_par.L₁ + P_par.L₂) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (2 : ℝ) ^ B := h2L
  have hmaxα : max (1 : ℝ) ‖(α : ℂ)‖ ≤ (2 : ℝ) ^ K_N := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ K_N := by exact_mod_cast Nat.one_le_pow K_N 2 (by omega)
    have hN_R : (N : ℝ) + 1 ≤ (2 : ℝ) ^ K_N := by exact_mod_cast hN_pow
    exact max_le h1 (hα_le.trans hN_R)
  have hR_eval_norm : ‖Polynomial.aeval (α : ℂ) R‖ = |(v : ℝ) * α - (u : ℝ)| := by
    have hr : Polynomial.aeval (α : ℂ) R = (((v : ℝ) * α - (u : ℝ) : ℝ) : ℂ) := by
      dsimp [R]
      simp [Complex.ofReal_sub, Complex.ofReal_mul]
    rw [hr, Complex.norm_real, Real.norm_eq_abs]
  have hdegQ_R : (Q.natDegree : ℝ) ≤ (2 : ℝ) ^ B := by
    have hD_le : D ≤ 2 ^ B := Nat.le_trans (Nat.le_succ D) P_par.hD_pow
    have : Q.natDegree ≤ 2 ^ B := hQ_degD.trans hD_le
    exact_mod_cast this
  have hmax_pow : max (1 : ℝ) ‖(α : ℂ)‖ ^ (Q.natDegree - 1) ≤ (2 : ℝ) ^ (D * K_N) := by
    calc max (1 : ℝ) ‖(α : ℂ)‖ ^ (Q.natDegree - 1)
        ≤ ((2 : ℝ) ^ K_N) ^ (Q.natDegree - 1) := pow_le_pow_left₀ (by positivity) hmaxα _
      _ ≤ ((2 : ℝ) ^ K_N) ^ D := by
          apply pow_le_pow_right₀
          · exact_mod_cast Nat.one_le_pow K_N 2 (by omega)
          · omega
      _ = (2 : ℝ) ^ (D * K_N) := by rw [← pow_mul]; ring_nf
  have hL2Q_pow : PiTower.SylvesterResultantAndGelfond.polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree ^
      R.natDegree ≤ (2 : ℝ) ^ (2 * B) := by
    rw [hR_deg, pow_one]; exact hL2Q
  have hL2R_pow : PiTower.SylvesterResultantAndGelfond.polyL2 (R.map (Int.castRingHom ℂ)) R.natDegree ^
      (Q.natDegree - 1) ≤ (2 : ℝ) ^ (D * B) := by
    have hL2R_nn : 0 ≤ PiTower.SylvesterResultantAndGelfond.polyL2
        (R.map (Int.castRingHom ℂ)) R.natDegree := Real.sqrt_nonneg _
    calc _ ≤ ((2 : ℝ) ^ B) ^ (Q.natDegree - 1) := pow_le_pow_left₀ hL2R_nn hL2R _
      _ ≤ ((2 : ℝ) ^ B) ^ D := by
          apply pow_le_pow_right₀
          · exact_mod_cast Nat.one_le_pow B 2 (by omega)
          · omega
      _ = (2 : ℝ) ^ (D * B) := by rw [← pow_mul]; ring_nf
  have hprod_le : (1 : ℝ) ≤ (2 : ℝ) ^ (3 * B + D * B + D * K_N) * |(v : ℝ) * α - (u : ℝ)| := by
    have hL2Q_nn : 0 ≤ PiTower.SylvesterResultantAndGelfond.polyL2
        (Q.map (Int.castRingHom ℂ)) Q.natDegree ^ R.natDegree :=
      pow_nonneg (Real.sqrt_nonneg _) _
    have hL2R_nn : 0 ≤ PiTower.SylvesterResultantAndGelfond.polyL2
        (R.map (Int.castRingHom ℂ)) R.natDegree ^ (Q.natDegree - 1) :=
      pow_nonneg (Real.sqrt_nonneg _) _
    have hcoeff_prod : (Q.natDegree : ℝ) * max 1 ‖(α : ℂ)‖ ^ (Q.natDegree - 1) *
        PiTower.SylvesterResultantAndGelfond.polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree ^ R.natDegree *
        PiTower.SylvesterResultantAndGelfond.polyL2 (R.map (Int.castRingHom ℂ)) R.natDegree ^ (Q.natDegree - 1) ≤
        (2 : ℝ) ^ (3 * B + D * B + D * K_N) := by
      calc (Q.natDegree : ℝ) * max 1 ‖(α : ℂ)‖ ^ (Q.natDegree - 1) * _ * _
          ≤ (2 : ℝ) ^ B * (2 : ℝ) ^ (D * K_N) * (2 : ℝ) ^ (2 * B) * (2 : ℝ) ^ (D * B) := by
            gcongr
        _ = (2 : ℝ) ^ (3 * B + D * B + D * K_N) := by
            rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
    rw [hR_eval_norm] at hnorm_bnd
    exact hnorm_bnd.trans (mul_le_mul_of_nonneg_right hcoeff_prod (abs_nonneg _))
  have hu_le_2B : (u : ℝ) ≤ (2 : ℝ) ^ B := by
    have : u ≤ 2 * (P_par.L₁ + P_par.L₂) := by omega
    exact_mod_cast this.trans P_par.h2L₁L₂_pow
  have hΛ_abs : (u : ℝ) * |α * Real.log α - Real.log (N : ℝ)| =
      |(v : ℝ) * α - (u : ℝ)| * Real.log (N : ℝ) := by
    have := congrArg abs hΛ_eq
    simpa [abs_mul, abs_of_pos hu_pos, abs_of_pos hlogN_pos] using this
  have hfinal_lt : (1 / 2 : ℝ) ^ (4 * B + 2 * D * B + D * K_N + 1) <
      |α * Real.log α - Real.log (N : ℝ)| := by
    have hval_lt : (1 : ℝ) < (2 : ℝ) ^ (4 * B + 2 * D * B + D * K_N + 1) *
        |α * Real.log α - Real.log (N : ℝ)| := by
      have hre : |α * Real.log α - Real.log (N : ℝ)| =
          |(v : ℝ) * α - (u : ℝ)| * (Real.log (N : ℝ) / (u : ℝ)) := by
        rw [div_eq_mul_inv, ← mul_assoc]
        field_simp [hu_pos.ne']
        calc |α * Real.log α - Real.log (N : ℝ)| * (u : ℝ)
            = (u : ℝ) * |α * Real.log α - Real.log (N : ℝ)| := mul_comm _ _
          _ = |(v : ℝ) * α - (u : ℝ)| * Real.log (N : ℝ) := hΛ_abs
          _ = Real.log (N : ℝ) * |α * (v : ℝ) - (u : ℝ)| := by rw [mul_comm _ (Real.log _), mul_comm α]
      rw [hre]
      have hlt1 : (1 : ℝ) < (2 : ℝ) ^ (B + 1) * (Real.log (N : ℝ) / (u : ℝ)) := by
        have hd := div_lt_div₀ hlogN_half hu_le_2B hlogN_pos.le hu_pos
        have hm := mul_lt_mul_of_pos_right hd (by positivity : (0 : ℝ) < (2 : ℝ) ^ B)
        have h12_lt : (1 : ℝ) / 2 < (Real.log (N : ℝ) / (u : ℝ)) * (2 : ℝ) ^ B := by
          have hne : (2 : ℝ) ^ B ≠ 0 := by positivity
          simpa [div_mul_cancel₀ _ hne] using hm
        have h21 : (2 : ℝ) ^ (B + 1) = 2 * (2 : ℝ) ^ B := by rw [pow_succ]; ring
        have h21_lt : 2 * ((1 : ℝ) / 2) < 2 * ((Real.log (N : ℝ) / (u : ℝ)) * (2 : ℝ) ^ B) :=
          mul_lt_mul_of_pos_left h12_lt (by norm_num)
        calc (1 : ℝ) = 2 * ((1 : ℝ) / 2) := by norm_num
          _ < 2 * ((Real.log (N : ℝ) / (u : ℝ)) * (2 : ℝ) ^ B) := h21_lt
          _ = (2 : ℝ) ^ (B + 1) * (Real.log (N : ℝ) / (u : ℝ)) := by rw [h21]; ring
      have hpos_r : 0 < (2 : ℝ) ^ (3 * B + D * B + D * K_N) * |(v : ℝ) * α - (u : ℝ)| :=
        lt_of_lt_of_le (by positivity) hprod_le
      calc (1 : ℝ) ≤ (2 : ℝ) ^ (3 * B + D * B + D * K_N) * |(v : ℝ) * α - (u : ℝ)| := hprod_le
        _ = 1 * ((2 : ℝ) ^ (3 * B + D * B + D * K_N) * |(v : ℝ) * α - (u : ℝ)|) := (one_mul _).symm
        _ < ((2 : ℝ) ^ (B + 1) * (Real.log (N : ℝ) / (u : ℝ))) *
              ((2 : ℝ) ^ (3 * B + D * B + D * K_N) * |(v : ℝ) * α - (u : ℝ)|) :=
            mul_lt_mul_of_pos_right hlt1 hpos_r
        _ = ((2 : ℝ) ^ (B + 1) * (2 : ℝ) ^ (3 * B + D * B + D * K_N)) *
              (|(v : ℝ) * α - (u : ℝ)| * (Real.log (N : ℝ) / (u : ℝ))) := by ring
        _ = (2 : ℝ) ^ (4 * B + D * B + D * K_N + 1) *
              (|(v : ℝ) * α - (u : ℝ)| * (Real.log (N : ℝ) / (u : ℝ))) := by
            rw [← pow_add]; ring_nf
        _ ≤ (2 : ℝ) ^ (4 * B + 2 * D * B + D * K_N + 1) *
              (|(v : ℝ) * α - (u : ℝ)| * (Real.log (N : ℝ) / (u : ℝ))) := by
            gcongr
            · norm_num
            · omega
    have hinv_eq : (1 / 2 : ℝ) ^ (4 * B + 2 * D * B + D * K_N + 1) =
        ((2 : ℝ) ^ (4 * B + 2 * D * B + D * K_N + 1))⁻¹ := by
      rw [one_div, inv_pow]
    rw [hinv_eq]
    exact (inv_lt_iff_one_lt_mul₀' (by positivity)).mpr hval_lt
  refine lt_of_le_of_lt ?_ hfinal_lt
  exact pow_le_pow_of_le_one (by positivity) (by norm_num) P_par.hnoninj

private noncomputable def baseMonomInt (N s t i j k : ℕ) : Polynomial ℤ :=
  Polynomial.monomial k 1 *
    (Polynomial.C (i : ℤ) + Polynomial.C (j : ℤ) * Polynomial.X) ^ t *
    Polynomial.X ^ (i * s) * Polynomial.C (((N : ℤ) ^ s) ^ j)

private theorem evalPolyInt_eq_sum {L₁ L₂ d : ℕ}
    (c : Fin L₁ → Fin L₂ → Fin d → ℤ) (N s t : ℕ) :
    evalPolyInt c N s t =
      ∑ p : Fin L₁ × Fin L₂ × Fin d,
        Polynomial.C (c p.1 p.2.1 p.2.2) * baseMonomInt N s t p.1.1 p.2.1.1 p.2.2.1 := by
  unfold evalPolyInt baseMonomInt
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_1,
    one_mul]
  ring

private theorem natDegree_baseMonomInt_le {L₁ d S T : ℕ}
    {N s t i j k : ℕ} (hi : i < L₁) (hk : k < d) (hs : s < S) (ht : t < T) :
    (baseMonomInt N s t i j k).natDegree ≤ d + T + L₁ * S := by
  unfold baseMonomInt
  refine (Polynomial.natDegree_mul_le).trans ?_
  simp only [Polynomial.natDegree_C, add_zero]
  refine (Polynomial.natDegree_mul_le).trans ?_
  have h1 : (Polynomial.monomial k (1 : ℤ) *
      (Polynomial.C (i : ℤ) + Polynomial.C (j : ℤ) * Polynomial.X) ^ t).natDegree ≤ d + T := by
    refine (Polynomial.natDegree_mul_le).trans ?_
    have hk_le : (Polynomial.monomial k (1 : ℤ)).natDegree ≤ d :=
      (Polynomial.natDegree_monomial_le (1 : ℤ)).trans hk.le
    have ht_le : ((Polynomial.C (i : ℤ) + Polynomial.C (j : ℤ) * Polynomial.X) ^ t).natDegree ≤ T := by
      refine (Polynomial.natDegree_pow_le).trans ?_
      have hlin : (Polynomial.C (i : ℤ) + Polynomial.C (j : ℤ) * Polynomial.X).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_add_le _ _).trans ?_
        simp only [Polynomial.natDegree_C, zero_max]
        exact (Polynomial.natDegree_mul_le (p := Polynomial.C (j : ℤ)) (q := Polynomial.X)).trans
          (by simp)
      nlinarith
    omega
  have h2 : (Polynomial.X ^ (i * s) : Polynomial ℤ).natDegree ≤ L₁ * S := by
    rw [Polynomial.natDegree_X_pow]
    exact Nat.mul_le_mul hi.le hs.le
  omega

private theorem polyNorm_baseMonomInt_le {L₁ L₂ S T B K_N : ℕ}
    (hL₁L₂ : 2 * (L₁ + L₂) ≤ 2 ^ B) (hN : N ≤ 2 ^ K_N)
    {s t i j k : ℕ} (hi : i < L₁) (hj : j < L₂) (hs : s < S) (ht : t < T) :
    PiTower.Round8BivariateGelfondResultant.polyNorm (baseMonomInt N s t i j k) ≤
      2 ^ (T * B + L₂ * S * K_N) := by
  unfold baseMonomInt
  refine (polyNorm_mul_C_le _ _).trans ?_
  refine (Nat.mul_le_mul (le_refl _) (polyNorm_mul_X_pow_le _ _)).trans ?_
  have hshift : Polynomial.monomial k (1 : ℤ) *
      (Polynomial.C (i : ℤ) + Polynomial.C (j : ℤ) * Polynomial.X) ^ t =
      (Polynomial.C (i : ℤ) + Polynomial.C (j : ℤ) * Polynomial.X) ^ t * Polynomial.X ^ k := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul, mul_comm]
  rw [hshift]
  have hnorm_lin : PiTower.Round8BivariateGelfondResultant.polyNorm
      ((Polynomial.C (i : ℤ) + Polynomial.C (j : ℤ) * Polynomial.X) ^ t * Polynomial.X ^ k) ≤
      2 ^ (T * B) := by
    refine (polyNorm_mul_X_pow_le _ k).trans ?_
    calc PiTower.Round8BivariateGelfondResultant.polyNorm
          ((Polynomial.C (i : ℤ) + Polynomial.C (j : ℤ) * Polynomial.X) ^ t)
        ≤ (2 * (L₁ + L₂)) ^ T := polyNorm_C_add_C_mul_X_pow_le i j t hi hj ht.le
      _ ≤ (2 ^ B) ^ T := Nat.pow_le_pow_left hL₁L₂ T
      _ = 2 ^ (T * B) := by rw [← pow_mul, mul_comm]
  have hnorm_N : (((N : ℤ) ^ s) ^ j).natAbs ≤ 2 ^ (L₂ * S * K_N) :=
    natAbs_intCast_pow_pow_le hN hs.le hj.le
  calc (((N : ℤ) ^ s) ^ j).natAbs *
        PiTower.Round8BivariateGelfondResultant.polyNorm
          ((Polynomial.C (i : ℤ) + Polynomial.C (j : ℤ) * Polynomial.X) ^ t * Polynomial.X ^ k)
      ≤ 2 ^ (L₂ * S * K_N) * 2 ^ (T * B) := Nat.mul_le_mul hnorm_N hnorm_lin
    _ = 2 ^ (T * B + L₂ * S * K_N) := by rw [← pow_add]; ring_nf

private noncomputable def redModQ (Q : Polynomial ℤ) (M : ℕ) (P : Polynomial ℤ) : Polynomial ℤ :=
  ∑ m ∈ Finset.range (M + 1),
    Polynomial.C (P.coeff m * Q.leadingCoeff ^ (M - m)) *
      PiTower.Round8ElementaryEMeasure.divRem Q m

private theorem coeff_redModQ_eq_zero_of_le (Q : Polynomial ℤ) (hQ : 1 ≤ Q.natDegree)
    (M : ℕ) (P : Polynomial ℤ) {u : ℕ} (hu : Q.natDegree ≤ u) :
    (redModQ Q M P).coeff u = 0 := by
  unfold redModQ
  rw [coeff_sum_int]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [Polynomial.coeff_C_mul,
    PiTower.Round8ElementaryEMeasure.coeff_divRem_eq_zero_of_le Q hQ m u hu, mul_zero]

private theorem aeval_redModQ (Q : Polynomial ℤ) (M : ℕ) (P : Polynomial ℤ)
    (hPM : P.natDegree ≤ M) {α : ℝ} (hα : Polynomial.aeval α Q = 0) :
    Polynomial.aeval (α : ℂ) (redModQ Q M P) =
      ((Q.leadingCoeff : ℂ) ^ M) * Polynomial.aeval (α : ℂ) P := by
  have hQ_C : Polynomial.aeval (α : ℂ) Q = 0 := by
    rw [aeval_real_cast_complex, hα, Complex.ofReal_zero]
  have hid : Polynomial.C (Q.leadingCoeff ^ M) * P =
      (∑ m ∈ Finset.range (M + 1),
        Polynomial.C (P.coeff m * Q.leadingCoeff ^ (M - m)) *
          PiTower.Round8ElementaryEMeasure.divQuot Q m) * Q + redModQ Q M P := by
    calc Polynomial.C (Q.leadingCoeff ^ M) * P
        = Polynomial.C (Q.leadingCoeff ^ M) *
            ∑ m ∈ Finset.range (M + 1), Polynomial.C (P.coeff m) * Polynomial.X ^ m := by
          congr 1; exact poly_eq_sum_range_of_natDegree_le_R P hPM
      _ = ∑ m ∈ Finset.range (M + 1),
            Polynomial.C (P.coeff m * Q.leadingCoeff ^ (M - m)) *
              (Polynomial.C (Q.leadingCoeff ^ m) * Polynomial.X ^ m) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hm_le : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          rw [← mul_assoc (Polynomial.C (Q.leadingCoeff ^ M)),
            ← mul_assoc (Polynomial.C (P.coeff m * Q.leadingCoeff ^ (M - m))),
            ← Polynomial.C_mul, ← Polynomial.C_mul]
          congr 2
          rw [mul_assoc (P.coeff m), ← pow_add, Nat.sub_add_cancel hm_le, mul_comm]
      _ = ∑ m ∈ Finset.range (M + 1),
            (Polynomial.C (P.coeff m * Q.leadingCoeff ^ (M - m)) *
                PiTower.Round8ElementaryEMeasure.divQuot Q m * Q +
              Polynomial.C (P.coeff m * Q.leadingCoeff ^ (M - m)) *
                PiTower.Round8ElementaryEMeasure.divRem Q m) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [PiTower.Round8ElementaryEMeasure.divQuot_mul_add_divRem Q m, mul_add, mul_assoc]
      _ = (∑ m ∈ Finset.range (M + 1),
            Polynomial.C (P.coeff m * Q.leadingCoeff ^ (M - m)) *
              PiTower.Round8ElementaryEMeasure.divQuot Q m) * Q + redModQ Q M P := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
          rfl
  have hev := congrArg (Polynomial.aeval (α : ℂ)) hid
  have hqc : Polynomial.aeval (α : ℂ) (Polynomial.C (Q.leadingCoeff ^ M)) =
      (Q.leadingCoeff : ℂ) ^ M := by
    rw [Polynomial.aeval_C, eq_intCast, Int.cast_pow]
  rw [map_add, map_mul, map_mul, hQ_C, mul_zero, zero_add, hqc] at hev
  exact hev.symm

private theorem natAbs_coeff_redModQ_le (Q : Polynomial ℤ) (hQ0 : Q ≠ 0) (M : ℕ)
    (P : Polynomial ℤ) {H : ℕ} (hQH : PiTower.Round8BivariateGelfondResultant.polyNorm Q ≤ H)
    (hH1 : 1 ≤ H) (u : ℕ) :
    ((redModQ Q M P).coeff u).natAbs ≤
      (M + 1) * PiTower.Round8BivariateGelfondResultant.polyNorm P * (2 * H) ^ M := by
  unfold redModQ
  rw [coeff_sum_int]
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc ∑ m ∈ Finset.range (M + 1),
        Int.natAbs ((Polynomial.C (P.coeff m * Q.leadingCoeff ^ (M - m)) *
          PiTower.Round8ElementaryEMeasure.divRem Q m).coeff u)
      ≤ ∑ _m ∈ Finset.range (M + 1),
          PiTower.Round8BivariateGelfondResultant.polyNorm P * (2 * H) ^ M := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hm_le : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [Polynomial.coeff_C_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow]
        have hPm := PiTower.Round8BivariateGelfondResultant.natAbs_coeff_le_polyNorm P m
        have hlc : Q.leadingCoeff.natAbs ≤ H :=
          (PiTower.Round8BivariateGelfondResultant.natAbs_coeff_le_polyNorm Q Q.natDegree).trans hQH
        have hrem := PiTower.Round8ElementaryEMeasure.natAbs_coeff_divRem_le Q hQ0 m u
        have h2H : (2 * PiTower.Round8BivariateGelfondResultant.polyNorm Q) ^ m ≤ (2 * H) ^ m :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hQH) m
        calc (P.coeff m).natAbs * Q.leadingCoeff.natAbs ^ (M - m) *
              ((PiTower.Round8ElementaryEMeasure.divRem Q m).coeff u).natAbs
            ≤ PiTower.Round8BivariateGelfondResultant.polyNorm P *
                (2 * H) ^ (M - m) * (2 * H) ^ m :=
              Nat.mul_le_mul (Nat.mul_le_mul hPm (Nat.pow_le_pow_left (hlc.trans (by omega)) _))
                (hrem.trans h2H)
          _ = PiTower.Round8BivariateGelfondResultant.polyNorm P *
                ((2 * H) ^ (M - m) * (2 * H) ^ m) := by ring
          _ = PiTower.Round8BivariateGelfondResultant.polyNorm P * (2 * H) ^ M := by
              rw [← pow_add, Nat.sub_add_cancel hm_le]
    _ = (M + 1) * PiTower.Round8BivariateGelfondResultant.polyNorm P * (2 * H) ^ M := by
        simp [Finset.card_range]; ring

private theorem exists_siegel_bivarPoly_alg {N D K_N B : ℕ}
    (hN_pow : N ≤ 2 ^ K_N)
    {Q : Polynomial ℤ} (hQ0 : Q ≠ 0) (hQ_deg : 1 ≤ Q.natDegree) (hQ_D : Q.natDegree ≤ D)
    {α : ℝ} (hα_root : Polynomial.aeval α Q = 0)
    {H : ℕ} (hQ_H : PiTower.Round8BivariateGelfondResultant.polyNorm Q ≤ H)
    (hH1 : 1 ≤ H) (hH_pow : H ≤ 2 ^ B)
    (P_par : LargeAlgParams D K_N B) :
    ∃ c : Fin P_par.L₁ → Fin P_par.L₂ → Fin Q.natDegree → ℤ,
      (∃ i j k, c i j k ≠ 0) ∧
      (∀ i j k, |c i j k| ≤ ((2 ^ P_par.E_Hc : ℕ) : ℤ)) ∧
      (∀ s < P_par.S, ∀ t < P_par.T,
        Polynomial.aeval (α : ℂ) (evalPolyInt c N s t) = 0) := by
  let d := Q.natDegree
  let ι := Fin P_par.S × Fin P_par.T × Fin d
  let κ := Fin P_par.L₁ × Fin P_par.L₂ × Fin d
  let A : ι → κ → ℤ := fun s_t_u i_j_k =>
    (redModQ Q P_par.M_deg
      (baseMonomInt N s_t_u.1.1 s_t_u.2.1.1 i_j_k.1.1 i_j_k.2.1.1 i_j_k.2.2.1)).coeff
      s_t_u.2.2.1
  have h2H_pow : 2 * H ≤ 2 ^ (2 * B) := by
    have h1B : B + 1 ≤ 2 * B := by have := P_par.hB20; omega
    calc 2 * H ≤ 2 * 2 ^ B := Nat.mul_le_mul_left 2 hH_pow
      _ = 2 ^ (B + 1) := by rw [pow_succ]; ring
      _ ≤ 2 ^ (2 * B) := Nat.pow_le_pow_right (by omega) h1B
  have hA_bnd : ∀ r : ι, ∀ p : κ, |A r p| ≤ ((2 ^ P_par.E_A : ℕ) : ℤ) := by
    rintro ⟨s, t, u⟩ ⟨i, j, k⟩
    dsimp [A]
    rw [← Int.natCast_natAbs]
    have hnat : ((redModQ Q P_par.M_deg (baseMonomInt N s.1 t.1 i.1 j.1 k.1)).coeff u.1).natAbs ≤
        2 ^ P_par.E_A := by
      refine (natAbs_coeff_redModQ_le Q hQ0 P_par.M_deg _ hQ_H hH1 u.1).trans ?_
      have hbase := polyNorm_baseMonomInt_le (k := k.1) P_par.h2L₁L₂_pow hN_pow i.2 j.2 s.2 t.2
      have hpow_2H : (2 * H) ^ P_par.M_deg ≤ 2 ^ (2 * P_par.M_deg * B) := by
        calc (2 * H) ^ P_par.M_deg ≤ (2 ^ (2 * B)) ^ P_par.M_deg := Nat.pow_le_pow_left h2H_pow _
          _ = 2 ^ (2 * P_par.M_deg * B) := by rw [← pow_mul]; ring_nf
      calc (P_par.M_deg + 1) *
            PiTower.Round8BivariateGelfondResultant.polyNorm
              (baseMonomInt N s.1 t.1 i.1 j.1 k.1) *
            (2 * H) ^ P_par.M_deg
          ≤ 2 ^ B * 2 ^ (P_par.T * B + P_par.L₂ * P_par.S * K_N) * 2 ^ (2 * P_par.M_deg * B) := by
            gcongr
            exact P_par.hMdeg_pow
        _ = 2 ^ P_par.E_A := by
            rw [← pow_add, ← pow_add, P_par.hEA_eq]
            ring_nf
    exact_mod_cast hnat
  have hcard : (Fintype.card κ * 2 ^ P_par.E_A * 2 ^ P_par.E_Hc + 1) ^ Fintype.card ι <
      (2 ^ P_par.E_Hc + 1) ^ Fintype.card κ := by
    have hcard_ι : Fintype.card ι = P_par.S * P_par.T * d := by
      simp [ι, Fintype.card_prod, Fintype.card_fin, mul_assoc]
    have hcard_κ : Fintype.card κ = P_par.L₁ * P_par.L₂ * d := by
      simp [κ, Fintype.card_prod, Fintype.card_fin, mul_assoc]
    have hdim_le : 2 * Fintype.card ι ≤ Fintype.card κ := by
      rw [hcard_ι, hcard_κ]
      calc 2 * (P_par.S * P_par.T * d) = (2 * P_par.S * P_par.T) * d := by ring
        _ ≤ (P_par.L₁ * P_par.L₂) * d := Nat.mul_le_mul_right d P_par.hsiegel_dim
    have hκ_B : Fintype.card κ + 1 ≤ 2 ^ B := by
      rw [hcard_κ]
      calc P_par.L₁ * P_par.L₂ * d + 1 ≤ P_par.L₁ * P_par.L₂ * D + 1 := by gcongr
        _ ≤ P_par.L₁ * P_par.L₂ * (D + 1) := by
            have h1 : 1 ≤ P_par.L₁ * P_par.L₂ := Nat.mul_pos P_par.hL₁1 P_par.hL₂1
            nlinarith
        _ ≤ 2 ^ B := P_par.hL₁L₂D_pow
    have hinner : Fintype.card κ * 2 ^ P_par.E_A * 2 ^ P_par.E_Hc + 1 <
        (2 ^ P_par.E_Hc + 1) ^ 2 := by
      have h1 : 1 ≤ 2 ^ P_par.E_A * 2 ^ P_par.E_Hc :=
        Nat.mul_pos (Nat.one_le_pow _ 2 (by omega)) (Nat.one_le_pow _ 2 (by omega))
      have hEH_pos : 1 ≤ 2 ^ P_par.E_Hc := Nat.one_le_pow _ 2 (by omega)
      calc Fintype.card κ * 2 ^ P_par.E_A * 2 ^ P_par.E_Hc + 1
          ≤ (Fintype.card κ + 1) * (2 ^ P_par.E_A * 2 ^ P_par.E_Hc) := by nlinarith
        _ ≤ 2 ^ B * (2 ^ P_par.E_A * 2 ^ P_par.E_Hc) := Nat.mul_le_mul_right _ hκ_B
        _ = 2 ^ P_par.E_Hc * 2 ^ P_par.E_Hc := by
            rw [P_par.hEHc_eq, pow_add]; ring
        _ < (2 ^ P_par.E_Hc + 1) ^ 2 := by nlinarith
    have hι_pos : 0 < Fintype.card ι := by
      rw [hcard_ι]
      exact Nat.mul_pos (Nat.mul_pos (by have := P_par.hS2; omega) P_par.hT1) hQ_deg
    have hpow_le : 1 ≤ 2 ^ P_par.E_Hc := Nat.one_le_pow _ 2 (by omega)
    calc (Fintype.card κ * 2 ^ P_par.E_A * 2 ^ P_par.E_Hc + 1) ^ Fintype.card ι
        < ((2 ^ P_par.E_Hc + 1) ^ 2) ^ Fintype.card ι := Nat.pow_lt_pow_left hinner hι_pos.ne'
      _ = (2 ^ P_par.E_Hc + 1) ^ (2 * Fintype.card ι) := by rw [← pow_mul]
      _ ≤ (2 ^ P_par.E_Hc + 1) ^ Fintype.card κ := Nat.pow_le_pow_right (by omega) hdim_le
  obtain ⟨x, hx_nz, hx_bd, hx_sys⟩ :=
    PiTower.SiegelAndSubharmonicBounds.siegel_pigeonhole_int A (2 ^ P_par.E_A) (2 ^ P_par.E_Hc)
      hA_bnd hcard
  let c : Fin P_par.L₁ → Fin P_par.L₂ → Fin d → ℤ := fun i j k => x (i, j, k)
  refine ⟨c, ?_, ?_, ?_⟩
  · obtain ⟨⟨i, j, k⟩, hnz⟩ := hx_nz
    exact ⟨i, j, k, hnz⟩
  · intro i j k
    exact hx_bd (i, j, k)
  · intro s hs t ht
    let R := redModQ Q P_par.M_deg (evalPolyInt c N s t)
    have hR_coeff_sum : ∀ u : ℕ, R.coeff u =
        ∑ p : κ, (redModQ Q P_par.M_deg
          (baseMonomInt N s t p.1.1 p.2.1.1 p.2.2.1)).coeff u * x p := by
      intro u
      dsimp [R]
      rw [evalPolyInt_eq_sum c N s t]
      unfold redModQ
      rw [coeff_sum_int]
      have hcomm : ∀ m ∈ Finset.range (P_par.M_deg + 1),
          ((Polynomial.C ((∑ p : κ, Polynomial.C (c p.1 p.2.1 p.2.2) *
              baseMonomInt N s t p.1.1 p.2.1.1 p.2.2.1).coeff m *
              Q.leadingCoeff ^ (P_par.M_deg - m)) *
            PiTower.Round8ElementaryEMeasure.divRem Q m).coeff u) =
          ∑ p : κ, (Polynomial.C ((baseMonomInt N s t p.1.1 p.2.1.1 p.2.2.1).coeff m *
              Q.leadingCoeff ^ (P_par.M_deg - m)) *
            PiTower.Round8ElementaryEMeasure.divRem Q m).coeff u * x p := by
        intro m _
        rw [Polynomial.coeff_C_mul, coeff_sum_int]
        simp only [Polynomial.coeff_C_mul, Finset.sum_mul, c]
        refine Finset.sum_congr rfl fun p _ => ?_
        ring
      rw [Finset.sum_congr rfl hcomm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_mul, coeff_sum_int]
    have hR_zero : R = 0 := by
      ext u
      rw [Polynomial.coeff_zero]
      by_cases hu : u < d
      · rw [hR_coeff_sum u]
        exact hx_sys (⟨s, hs⟩, ⟨t, ht⟩, ⟨u, hu⟩)
      · exact coeff_redModQ_eq_zero_of_le Q hQ_deg P_par.M_deg _ (Nat.le_of_not_lt hu)
    have heval_deg : (evalPolyInt c N s t).natDegree ≤ P_par.M_deg := by
      refine (natDegree_evalPolyInt_le c N s t).trans ?_
      have : Q.natDegree ≤ D := hQ_D
      rw [P_par.hMdeg_eq]
      nlinarith
    have haev := aeval_redModQ Q P_par.M_deg (evalPolyInt c N s t) heval_deg hα_root
    change Polynomial.aeval (α : ℂ) R = ((Q.leadingCoeff : ℂ) ^ P_par.M_deg) *
      Polynomial.aeval (α : ℂ) (evalPolyInt c N s t) at haev
    rw [hR_zero, map_zero] at haev
    have hlc_nz : ((Q.leadingCoeff : ℂ) ^ P_par.M_deg) ≠ 0 := by
      apply pow_ne_zero
      exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr hQ0
    exact (mul_eq_zero.mp haev.symm).resolve_left hlc_nz

private theorem irrational_of_irreducible_natDegree_ge_two {Q : Polynomial ℤ}
    (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ))) (hQ_deg2 : 2 ≤ Q.natDegree)
    {α : ℝ} (hα_root : Polynomial.aeval α Q = 0) : Irrational α := by
  rintro ⟨r, rfl⟩
  have hQ_rat_root : (Q.map (Int.castRingHom ℚ)).IsRoot r := by
    have h1 : Polynomial.aeval (r : ℝ) (Q.map (Int.castRingHom ℚ)) = 0 := by
      rw [aeval_map_intCast_rat]
      exact hα_root
    have h2 : (((Q.map (Int.castRingHom ℚ)).eval r : ℚ) : ℝ) = 0 := by
      have h3 : (Polynomial.aeval r (Q.map (Int.castRingHom ℚ)) : ℝ) =
          Polynomial.aeval (r : ℝ) (Q.map (Int.castRingHom ℚ)) := by
        rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
          Polynomial.eval₂_eq_sum_range]
        push_cast
        rfl
      rw [← h3] at h1
      simpa [Polynomial.aeval_def, Polynomial.eval₂_id] using h1
    change (Q.map (Int.castRingHom ℚ)).eval r = 0
    exact_mod_cast h2
  have hdvd : Polynomial.X - Polynomial.C r ∣ Q.map (Int.castRingHom ℚ) :=
    Polynomial.dvd_iff_isRoot.mpr hQ_rat_root
  rcases hdvd with ⟨g, hg⟩
  have hXC_nu : ¬ IsUnit (Polynomial.X - Polynomial.C r) := by
    intro hu
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hdeg1 : (Polynomial.X - Polynomial.C r).natDegree = 1 := Polynomial.natDegree_X_sub_C r
    omega
  rcases hQ_irr.isUnit_or_isUnit hg with h1 | h2
  · exact hXC_nu h1
  · have hg_deg : g.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit h2
    have hQ_ne : Q.map (Int.castRingHom ℚ) ≠ 0 := hQ_irr.ne_zero
    have hg_ne : g ≠ 0 := h2.ne_zero
    have hXC_ne : Polynomial.X - Polynomial.C r ≠ 0 := Polynomial.X_sub_C_ne_zero r
    have hdeg_eq : (Q.map (Int.castRingHom ℚ)).natDegree = 1 := by
      rw [hg, Polynomial.natDegree_mul hXC_ne hg_ne, Polynomial.natDegree_X_sub_C, hg_deg]
    have hmap_deg : (Q.map (Int.castRingHom ℚ)).natDegree = Q.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective Q
    omega

private theorem bivarEvalR_iterate_eulerDerivR_auxBivarPolyAlg {L₁ L₂ d : ℕ}
    (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) (α : ℝ)
    (c : Fin L₁ → Fin L₂ → Fin d → ℤ) (N s t : ℕ) :
    bivarEvalR ((α : ℂ) ^ s) ((N : ℂ) ^ s) ((eulerDerivR α)^[t] (auxBivarPolyAlg α c)) =
      ∑ ij : Fin L₁ × Fin L₂,
        (∑ k : Fin d, (c ij.1 ij.2 k : ℂ) * (α : ℂ) ^ k.1) *
          (((ij.1.1 : ℝ) + (ij.2.1 : ℝ) * α : ℝ) : ℂ) ^ t *
          ((α : ℂ) ^ s) ^ ij.1.1 * ((N : ℂ) ^ s) ^ ij.2.1 := by
  rw [← aeval_evalPolyInt_eq_bivarEvalR hL₁ hL₂ α c N s t]
  unfold evalPolyInt
  rw [map_sum]
  simp_rw [map_sum]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun ij _ => ?_
  have haev_c : Polynomial.aeval (α : ℂ) (∑ k : Fin d, Polynomial.monomial k.1 (c ij.1 ij.2 k)) =
      ∑ k : Fin d, (c ij.1 ij.2 k : ℂ) * (α : ℂ) ^ k.1 := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Polynomial.aeval_monomial]
  have haev_lin : Polynomial.aeval (α : ℂ)
      (Polynomial.C (ij.1.1 : ℤ) + Polynomial.C (ij.2.1 : ℤ) * Polynomial.X) =
      (((ij.1.1 : ℝ) + (ij.2.1 : ℝ) * α : ℝ) : ℂ) := by
    rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X]
    simp
  have haev_X : Polynomial.aeval (α : ℂ) ((Polynomial.X : Polynomial ℤ) ^ (ij.1.1 * s)) =
      ((α : ℂ) ^ s) ^ ij.1.1 := by
    rw [map_pow, Polynomial.aeval_X, mul_comm, pow_mul]
  have haev_N : Polynomial.aeval (α : ℂ) (Polynomial.C (((N : ℤ) ^ s) ^ ij.2.1)) =
      ((N : ℂ) ^ s) ^ ij.2.1 := by
    simp
  rw [map_mul, map_mul, map_mul, map_pow, haev_c, haev_lin, haev_X, haev_N]

private theorem two_log_alg_eval_lower_bound {N D K_N B : ℕ}
    (hN : 2 ≤ N)
    {Q : Polynomial ℤ} (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ)))
    (hQ_deg2 : 2 ≤ Q.natDegree) (hQ_degD : Q.natDegree ≤ D)
    {α : ℝ} (hα_root : Polynomial.aeval α Q = 0) (hα1 : 1 < α)
    (hα_le : α ≤ (N : ℝ) + 1) (hN_pow : N + 1 ≤ 2 ^ K_N)
    {H : ℕ} (hQ_H : PiTower.Round8BivariateGelfondResultant.polyNorm Q ≤ H)
    (hH_pow : H ≤ 2 ^ B)
    (P_par : LargeAlgParams D K_N B)
    (c : Fin P_par.L₁ → Fin P_par.L₂ → Fin Q.natDegree → ℤ)
    (hc : ∀ i j k, |c i j k| ≤ ((2 ^ P_par.E_Hc : ℕ) : ℤ))
    {s₀ t₀ : ℕ} (hs₀ : s₀ < P_par.S₁) (ht₀ : t₀ < P_par.T)
    (hval_ne : bivarEvalR ((α : ℂ) ^ s₀) ((N : ℂ) ^ s₀)
      ((eulerDerivR α)^[t₀] (auxBivarPolyAlg α c)) ≠ 0) :
    (1 / 2 : ℝ) ^ P_par.E_lower ≤
      ‖((Real.log (N : ℝ) / α : ℝ) : ℂ) ^ t₀ *
        bivarEvalR ((α : ℂ) ^ s₀) ((N : ℂ) ^ s₀)
          ((eulerDerivR α)^[t₀] (auxBivarPolyAlg α c))‖ := by
  let R := evalPolyInt c N s₀ t₀
  have hR_aeval_ne : Polynomial.aeval (α : ℂ) R ≠ 0 := by
    rw [aeval_evalPolyInt_eq_bivarEvalR P_par.hL₁1 P_par.hL₂1]
    exact hval_ne
  have hR_rat_ne : Polynomial.aeval α (R.map (Int.castRingHom ℚ)) ≠ 0 := by
    intro h0
    apply hR_aeval_ne
    rw [aeval_map_intCast_rat] at h0
    rw [aeval_real_cast_complex, h0, Complex.ofReal_zero]
  have hQ_rat_root : Polynomial.aeval α (Q.map (Int.castRingHom ℚ)) = 0 := by
    rw [aeval_map_intCast_rat]
    exact hα_root
  have hnot_dvd : ¬ (Q.map (Int.castRingHom ℚ)) ∣ (R.map (Int.castRingHom ℚ)) := by
    rintro ⟨g, hg⟩
    apply hR_rat_ne
    have h1 := congrArg (Polynomial.aeval α) hg
    rw [map_mul, hQ_rat_root, zero_mul] at h1
    exact h1
  have hcop : IsCoprime (Q.map (Int.castRingHom ℚ)) (R.map (Int.castRingHom ℚ)) :=
    isCoprime_rat_of_irreducible_not_dvd hQ_irr hnot_dvd
  have hres1 : (1 : ℝ) ≤ ‖((Q.resultant R : ℤ) : ℂ)‖ :=
    PiTower.SylvesterResultantAndGelfond.one_le_norm_resultant_int_of_isCoprime hcop
  have hres_le := PiTower.SylvesterResultantAndGelfond.norm_resultant_int_le_eval
    Q R (le_refl _) (le_refl _) (by omega) (α : ℂ)
  have hQ_evalC : Polynomial.aeval (α : ℂ) Q = 0 := by
    rw [aeval_real_cast_complex, hα_root, Complex.ofReal_zero]
  rw [hQ_evalC, norm_zero, mul_zero, zero_add] at hres_le
  have hnorm_bnd : (1 : ℝ) ≤
      (Q.natDegree : ℝ) * max 1 ‖(α : ℂ)‖ ^ (Q.natDegree - 1) *
        PiTower.SylvesterResultantAndGelfond.polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree ^
          R.natDegree *
        PiTower.SylvesterResultantAndGelfond.polyL2 (R.map (Int.castRingHom ℂ)) R.natDegree ^
          (Q.natDegree - 1) *
        ‖Polynomial.aeval (α : ℂ) R‖ :=
    hres1.trans hres_le
  have hdegQ_R : (Q.natDegree : ℝ) ≤ (2 : ℝ) ^ B := by
    have hD_le : D ≤ 2 ^ B := Nat.le_trans (Nat.le_succ D) P_par.hD_pow
    exact_mod_cast hQ_degD.trans hD_le
  have hmaxα : max (1 : ℝ) ‖(α : ℂ)‖ ≤ (2 : ℝ) ^ K_N := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ K_N := by exact_mod_cast Nat.one_le_pow K_N 2 (by omega)
    have hN_R : (N : ℝ) + 1 ≤ (2 : ℝ) ^ K_N := by exact_mod_cast hN_pow
    exact max_le h1 (hα_le.trans hN_R)
  have hmax_pow : max (1 : ℝ) ‖(α : ℂ)‖ ^ (Q.natDegree - 1) ≤ (2 : ℝ) ^ (D * K_N) := by
    calc max (1 : ℝ) ‖(α : ℂ)‖ ^ (Q.natDegree - 1)
        ≤ ((2 : ℝ) ^ K_N) ^ (Q.natDegree - 1) := pow_le_pow_left₀ (by positivity) hmaxα _
      _ ≤ ((2 : ℝ) ^ K_N) ^ D := by
          apply pow_le_pow_right₀
          · exact_mod_cast Nat.one_le_pow K_N 2 (by omega)
          · omega
      _ = (2 : ℝ) ^ (D * K_N) := by rw [← pow_mul]; ring_nf
  have hL2Q : PiTower.SylvesterResultantAndGelfond.polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree ≤
      (2 : ℝ) ^ (2 * B) := by
    have h1 := polyL2_map_int_le hQ_degD hQ_H
    have hD_R : ((D + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ B := by exact_mod_cast P_par.hD_pow
    have hH_R : (H : ℝ) ≤ (2 : ℝ) ^ B := by exact_mod_cast hH_pow
    calc PiTower.SylvesterResultantAndGelfond.polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree
        ≤ ((D + 1 : ℕ) : ℝ) * (H : ℝ) := h1
      _ ≤ (2 : ℝ) ^ B * (2 : ℝ) ^ B := mul_le_mul hD_R hH_R (Nat.cast_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (2 * B) := by rw [← pow_add]; ring_nf
  have hR_deg : R.natDegree ≤ P_par.M₁ := by
    refine (natDegree_evalPolyInt_le c N s₀ t₀).trans ?_
    rw [P_par.hM₁_eq]
    nlinarith
  have hL2Q_pow : PiTower.SylvesterResultantAndGelfond.polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree ^
      R.natDegree ≤ (2 : ℝ) ^ (2 * P_par.M₁ * B) := by
    have hL2Q_nn : 0 ≤ PiTower.SylvesterResultantAndGelfond.polyL2
        (Q.map (Int.castRingHom ℂ)) Q.natDegree := Real.sqrt_nonneg _
    calc _ ≤ ((2 : ℝ) ^ (2 * B)) ^ R.natDegree := pow_le_pow_left₀ hL2Q_nn hL2Q _
      _ ≤ ((2 : ℝ) ^ (2 * B)) ^ P_par.M₁ := by
          apply pow_le_pow_right₀
          · exact_mod_cast Nat.one_le_pow (2 * B) 2 (by omega)
          · exact hR_deg
      _ = (2 : ℝ) ^ (2 * P_par.M₁ * B) := by rw [← pow_mul]; ring_nf
  have hR_norm : PiTower.Round8BivariateGelfondResultant.polyNorm R ≤
      2 ^ (B + P_par.E_Hc + P_par.T * B + P_par.L₂ * P_par.S₁ * K_N) := by
    have hN_pow' : N ≤ 2 ^ K_N := by omega
    have h1 := polyNorm_evalPolyInt_le hc P_par.h2L₁L₂_pow hN_pow' hs₀ ht₀
    have hLD_pow : P_par.L₁ * P_par.L₂ * (Q.natDegree + 1) ≤ 2 ^ B := by
      have : Q.natDegree + 1 ≤ D + 1 := Nat.succ_le_succ hQ_degD
      calc P_par.L₁ * P_par.L₂ * (Q.natDegree + 1)
          ≤ P_par.L₁ * P_par.L₂ * (D + 1) := Nat.mul_le_mul_left _ this
        _ ≤ 2 ^ B := P_par.hL₁L₂D_pow
    refine h1.trans ?_
    calc P_par.L₁ * P_par.L₂ * (Q.natDegree + 1) * 2 ^ P_par.E_Hc * 2 ^ (P_par.T * B) *
          2 ^ (P_par.L₂ * P_par.S₁ * K_N)
        ≤ 2 ^ B * 2 ^ P_par.E_Hc * 2 ^ (P_par.T * B) * 2 ^ (P_par.L₂ * P_par.S₁ * K_N) := by
          gcongr
      _ = 2 ^ (B + P_par.E_Hc + P_par.T * B + P_par.L₂ * P_par.S₁ * K_N) := by
          simp only [← pow_add]
  have hL2R : PiTower.SylvesterResultantAndGelfond.polyL2 (R.map (Int.castRingHom ℂ)) R.natDegree ≤
      (2 : ℝ) ^ (2 * B + P_par.E_Hc + P_par.T * B + P_par.L₂ * P_par.S₁ * K_N) := by
    have h1 := polyL2_map_int_le hR_deg hR_norm
    have hM₁_R : ((P_par.M₁ + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ B := by exact_mod_cast P_par.hM₁_pow
    calc PiTower.SylvesterResultantAndGelfond.polyL2 (R.map (Int.castRingHom ℂ)) R.natDegree
        ≤ ((P_par.M₁ + 1 : ℕ) : ℝ) *
            ((2 ^ (B + P_par.E_Hc + P_par.T * B + P_par.L₂ * P_par.S₁ * K_N) : ℕ) : ℝ) := h1
      _ ≤ (2 : ℝ) ^ B *
            (2 : ℝ) ^ (B + P_par.E_Hc + P_par.T * B + P_par.L₂ * P_par.S₁ * K_N) := by
          gcongr
          push_cast; rfl
      _ = (2 : ℝ) ^ (2 * B + P_par.E_Hc + P_par.T * B + P_par.L₂ * P_par.S₁ * K_N) := by
          rw [← pow_add]; ring_nf
  have hL2R_pow : PiTower.SylvesterResultantAndGelfond.polyL2 (R.map (Int.castRingHom ℂ)) R.natDegree ^
      (Q.natDegree - 1) ≤
      (2 : ℝ) ^ (D * (2 * B + P_par.E_Hc + P_par.T * B + P_par.L₂ * P_par.S₁ * K_N)) := by
    have hL2R_nn : 0 ≤ PiTower.SylvesterResultantAndGelfond.polyL2
        (R.map (Int.castRingHom ℂ)) R.natDegree := Real.sqrt_nonneg _
    calc _ ≤ ((2 : ℝ) ^ (2 * B + P_par.E_Hc + P_par.T * B + P_par.L₂ * P_par.S₁ * K_N)) ^
            (Q.natDegree - 1) := pow_le_pow_left₀ hL2R_nn hL2R _
      _ ≤ ((2 : ℝ) ^ (2 * B + P_par.E_Hc + P_par.T * B + P_par.L₂ * P_par.S₁ * K_N)) ^ D := by
          apply pow_le_pow_right₀
          · exact_mod_cast Nat.one_le_pow
              (2 * B + P_par.E_Hc + P_par.T * B + P_par.L₂ * P_par.S₁ * K_N) 2 (by omega)
          · omega
      _ = (2 : ℝ) ^ (D * (2 * B + P_par.E_Hc + P_par.T * B + P_par.L₂ * P_par.S₁ * K_N)) := by
          rw [← pow_mul]; ring_nf
  let E_R : ℕ := B + D * K_N + 2 * P_par.M₁ * B +
    D * (2 * B + P_par.E_Hc + P_par.T * B + P_par.L₂ * P_par.S₁ * K_N)
  have hcoeff_prod : (Q.natDegree : ℝ) * max 1 ‖(α : ℂ)‖ ^ (Q.natDegree - 1) *
      PiTower.SylvesterResultantAndGelfond.polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree ^
        R.natDegree *
      PiTower.SylvesterResultantAndGelfond.polyL2 (R.map (Int.castRingHom ℂ)) R.natDegree ^
        (Q.natDegree - 1) ≤ (2 : ℝ) ^ E_R := by
    have hL2Q_nn : 0 ≤ PiTower.SylvesterResultantAndGelfond.polyL2
        (Q.map (Int.castRingHom ℂ)) Q.natDegree ^ R.natDegree := pow_nonneg (Real.sqrt_nonneg _) _
    have hL2R_nn : 0 ≤ PiTower.SylvesterResultantAndGelfond.polyL2
        (R.map (Int.castRingHom ℂ)) R.natDegree ^ (Q.natDegree - 1) := pow_nonneg (Real.sqrt_nonneg _) _
    calc (Q.natDegree : ℝ) * max 1 ‖(α : ℂ)‖ ^ (Q.natDegree - 1) * _ * _
        ≤ (2 : ℝ) ^ B * (2 : ℝ) ^ (D * K_N) * (2 : ℝ) ^ (2 * P_par.M₁ * B) *
            (2 : ℝ) ^ (D * (2 * B + P_par.E_Hc + P_par.T * B + P_par.L₂ * P_par.S₁ * K_N)) := by
          gcongr
      _ = (2 : ℝ) ^ E_R := by
          dsimp only [E_R]
          simp only [← pow_add]
  have hR_ge : (1 / 2 : ℝ) ^ E_R ≤ ‖Polynomial.aeval (α : ℂ) R‖ := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ E_R := by positivity
    rw [one_div, inv_pow, inv_le_iff_one_le_mul₀ hpos]
    have hprod : (1 : ℝ) ≤ (2 : ℝ) ^ E_R * ‖Polynomial.aeval (α : ℂ) R‖ :=
      hnorm_bnd.trans (mul_le_mul_of_nonneg_right hcoeff_prod (norm_nonneg _))
    linarith
  have hlogN_ge : (1 / 2 : ℝ) ≤ Real.log (N : ℝ) := by
    have h2N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    calc (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) h2N
  have hslope_ge : (1 / 2 : ℝ) ^ (K_N + 2) ≤ Real.log (N : ℝ) / α := by
    have hα_pos : 0 < α := zero_lt_one.trans hα1
    have hα_2K : α ≤ (2 : ℝ) ^ K_N := hα_le.trans (by exact_mod_cast hN_pow)
    have hpow_le : (2 : ℝ) ^ (K_N + 1) ≤ (2 : ℝ) ^ (K_N + 2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    calc (1 / 2 : ℝ) ^ (K_N + 2) ≤ (1 / 2 : ℝ) ^ (K_N + 1) := by
          rw [one_div, inv_pow, inv_pow]
          exact inv_anti₀ (by positivity) hpow_le
      _ = (1 / 2 : ℝ) / (2 : ℝ) ^ K_N := by rw [pow_succ', one_div, inv_pow]; ring
      _ ≤ Real.log (N : ℝ) / α := div_le_div₀ (by positivity) hlogN_ge hα_pos hα_2K
  have hslope_pow : (1 / 2 : ℝ) ^ ((K_N + 2) * P_par.T) ≤
      ‖((Real.log (N : ℝ) / α : ℝ) : ℂ) ^ t₀‖ := by
    have hnn : 0 ≤ Real.log (N : ℝ) / α := by positivity
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
    have hpow_t : ((1 / 2 : ℝ) ^ (K_N + 2)) ^ t₀ ≤ (Real.log (N : ℝ) / α) ^ t₀ :=
      pow_le_pow_left₀ (by positivity) hslope_ge t₀
    have hexp_t : (1 / 2 : ℝ) ^ ((K_N + 2) * P_par.T) ≤ (1 / 2 : ℝ) ^ ((K_N + 2) * t₀) := by
      rw [one_div, inv_pow, inv_pow]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by nlinarith [ht₀.le]))
    have h3 : ((1 / 2 : ℝ) ^ (K_N + 2)) ^ t₀ = (1 / 2 : ℝ) ^ ((K_N + 2) * t₀) := by rw [← pow_mul]
    rw [← h3] at hexp_t
    exact hexp_t.trans hpow_t
  rw [norm_mul, ← aeval_evalPolyInt_eq_bivarEvalR P_par.hL₁1 P_par.hL₂1]
  calc (1 / 2 : ℝ) ^ P_par.E_lower
      = (1 / 2 : ℝ) ^ ((K_N + 2) * P_par.T) * (1 / 2 : ℝ) ^ E_R := by
        rw [P_par.hElower_eq, ← pow_add]
        congr 1
        dsimp only [E_R]
        ring
    _ ≤ ‖((Real.log (N : ℝ) / α : ℝ) : ℂ) ^ t₀‖ * ‖Polynomial.aeval (α : ℂ) R‖ := by
        gcongr

private theorem two_log_alg_perturbation_bound {N D K_N B : ℕ}
    (hN : 2 ≤ N) {d : ℕ} (hd : d ≤ D)
    {α : ℝ} (hα1 : 1 < α) (hα_le : α ≤ (N : ℝ) + 1) (hN_pow : N + 1 ≤ 2 ^ K_N)
    (P_par : LargeAlgParams D K_N B)
    (c : Fin P_par.L₁ → Fin P_par.L₂ → Fin d → ℤ)
    (hc : ∀ i j k, |c i j k| ≤ ((2 ^ P_par.E_Hc : ℕ) : ℤ))
    {s t : ℕ} (hs : s ≤ P_par.S₁) (ht : t < P_par.T) :
    let c_alg : Fin P_par.L₁ × Fin P_par.L₂ → ℂ := fun ij =>
      ∑ k : Fin d, (c ij.1 ij.2 k : ℂ) * (α : ℂ) ^ k.1
    let ω : Fin P_par.L₁ × Fin P_par.L₂ → ℝ := fun ij =>
      (ij.1.1 : ℝ) * Real.log α + (ij.2.1 : ℝ) * Real.log (N : ℝ)
    ‖iteratedDeriv t (expSumFun c_alg (fun ij => (ω ij : ℂ))) (s : ℂ) -
        ((Real.log (N : ℝ) / α : ℝ) : ℂ) ^ t *
          bivarEvalR ((α : ℂ) ^ s) ((N : ℂ) ^ s)
            ((eulerDerivR α)^[t] (auxBivarPolyAlg α c))‖ ≤
      (2 : ℝ) ^ P_par.E_err * |α * Real.log α - Real.log (N : ℝ)| := by
  intro c_alg ω
  let ω₀ : Fin P_par.L₁ × Fin P_par.L₂ → ℝ := fun ij =>
    (Real.log (N : ℝ) / α) * ((ij.1.1 : ℝ) + (ij.2.1 : ℝ) * α)
  have hα_pos : 0 < α := zero_lt_one.trans hα1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hF_eval : iteratedDeriv t (expSumFun c_alg (fun ij => (ω ij : ℂ))) (s : ℂ) =
      ∑ ij : Fin P_par.L₁ × Fin P_par.L₂,
        c_alg ij * (ω ij : ℂ) ^ t * ((α : ℂ) ^ s) ^ ij.1.1 * ((N : ℂ) ^ s) ^ ij.2.1 := by
    rw [iteratedDeriv_expSumFun]
    refine Finset.sum_congr rfl fun ij _ => ?_
    have hexp : Complex.exp ((ω ij : ℂ) * (s : ℂ)) =
        ((α : ℂ) ^ s) ^ ij.1.1 * ((N : ℂ) ^ s) ^ ij.2.1 := by
      have hreal : Real.exp (ω ij * (s : ℝ)) = (α ^ s) ^ ij.1.1 * ((N : ℝ) ^ s) ^ ij.2.1 := by
        dsimp only [ω]
        rw [add_mul, Real.exp_add]
        congr 1
        · rw [← Real.rpow_natCast α s, ← Real.rpow_natCast (α ^ (s : ℝ)) ij.1.1,
            ← Real.rpow_mul hα_pos.le, Real.rpow_def_of_pos hα_pos]
          congr 1; ring
        · rw [← Real.rpow_natCast (N : ℝ) s, ← Real.rpow_natCast ((N : ℝ) ^ (s : ℝ)) ij.2.1,
            ← Real.rpow_mul hN_pos.le, Real.rpow_def_of_pos hN_pos]
          congr 1; ring
      have hcast : ((ω ij : ℂ) * (s : ℂ)) = ((ω ij * (s : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, ← Complex.ofReal_exp, hreal]
      push_cast; rfl
    rw [hexp]; ring
  have hP_eval : ((Real.log (N : ℝ) / α : ℝ) : ℂ) ^ t *
      bivarEvalR ((α : ℂ) ^ s) ((N : ℂ) ^ s) ((eulerDerivR α)^[t] (auxBivarPolyAlg α c)) =
      ∑ ij : Fin P_par.L₁ × Fin P_par.L₂,
        c_alg ij * (ω₀ ij : ℂ) ^ t * ((α : ℂ) ^ s) ^ ij.1.1 * ((N : ℂ) ^ s) ^ ij.2.1 := by
    rw [bivarEvalR_iterate_eulerDerivR_auxBivarPolyAlg P_par.hL₁1 P_par.hL₂1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij _ => ?_
    have hω₀_pow : ((Real.log (N : ℝ) / α : ℝ) : ℂ) ^ t *
        (((ij.1.1 : ℝ) + (ij.2.1 : ℝ) * α : ℝ) : ℂ) ^ t = (ω₀ ij : ℂ) ^ t := by
      rw [← mul_pow]
      congr 1
      dsimp only [ω₀]
      push_cast
      rfl
    calc ((Real.log (N : ℝ) / α : ℝ) : ℂ) ^ t *
          (c_alg ij * (((ij.1.1 : ℝ) + (ij.2.1 : ℝ) * α : ℝ) : ℂ) ^ t *
            ((α : ℂ) ^ s) ^ ij.1.1 * ((N : ℂ) ^ s) ^ ij.2.1)
        = c_alg ij * (((Real.log (N : ℝ) / α : ℝ) : ℂ) ^ t *
            (((ij.1.1 : ℝ) + (ij.2.1 : ℝ) * α : ℝ) : ℂ) ^ t) *
            ((α : ℂ) ^ s) ^ ij.1.1 * ((N : ℂ) ^ s) ^ ij.2.1 := by ring
      _ = _ := by rw [hω₀_pow]
  rw [hF_eval, hP_eval, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hα_le_K : α ≤ (2 : ℝ) ^ K_N := hα_le.trans (by exact_mod_cast hN_pow)
  have hN_le_K : (N : ℝ) ≤ (2 : ℝ) ^ K_N := by
    exact_mod_cast (show N ≤ 2 ^ K_N by omega)
  have hlog2_lt1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlogα_le_K : Real.log α ≤ (K_N : ℝ) := by
    calc Real.log α ≤ Real.log ((2 : ℝ) ^ K_N) := Real.log_le_log hα_pos hα_le_K
      _ = (K_N : ℝ) * Real.log 2 := Real.log_pow 2 K_N
      _ ≤ (K_N : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2_lt1 (Nat.cast_nonneg _)
      _ = (K_N : ℝ) := mul_one _
  have hlogN_le_K : Real.log (N : ℝ) ≤ (K_N : ℝ) := by
    calc Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ K_N) := Real.log_le_log hN_pos hN_le_K
      _ = (K_N : ℝ) * Real.log 2 := Real.log_pow 2 K_N
      _ ≤ (K_N : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2_lt1 (Nat.cast_nonneg _)
      _ = (K_N : ℝ) := mul_one _
  have hlogN_div_α : Real.log (N : ℝ) / α ≤ (K_N : ℝ) := by
    have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    calc Real.log (N : ℝ) / α ≤ Real.log (N : ℝ) / 1 :=
          div_le_div_of_nonneg_left hlogN_nn zero_lt_one hα1.le
      _ = Real.log (N : ℝ) := div_one _
      _ ≤ (K_N : ℝ) := hlogN_le_K
  have hLsum_K : ((P_par.L₁ + P_par.L₂ : ℕ) : ℝ) * (K_N : ℝ) ≤ (2 : ℝ) ^ B := by
    exact_mod_cast P_par.hL₁L₂KN_pow
  let M_ω : ℝ := (2 : ℝ) ^ (2 * B)
  have hM_ge1 : (1 : ℝ) ≤ M_ω := one_le_pow₀ (by norm_num)
  have h1_le_2B : (1 : ℝ) ≤ (2 : ℝ) ^ B := one_le_pow₀ (by norm_num)
  let Λ : ℝ := α * Real.log α - Real.log (N : ℝ)
  have hc_alg_bd : ∀ ij : Fin P_par.L₁ × Fin P_par.L₂,
      ‖c_alg ij‖ ≤ ((D + 1 : ℕ) : ℝ) * (2 : ℝ) ^ P_par.E_Hc * (2 : ℝ) ^ (D * K_N) := by
    intro ij
    dsimp only [c_alg]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k : Fin d, ‖(c ij.1 ij.2 k : ℂ) * (α : ℂ) ^ k.1‖
        ≤ ∑ _k : Fin d, (2 : ℝ) ^ P_par.E_Hc * (2 : ℝ) ^ (D * K_N) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul, norm_pow, Complex.norm_intCast, ← Int.cast_abs, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hα_pos]
          have hck : |(c ij.1 ij.2 k : ℝ)| ≤ (2 : ℝ) ^ P_par.E_Hc := by
            have := hc ij.1 ij.2 k
            exact_mod_cast this
          have hαk : α ^ k.1 ≤ (2 : ℝ) ^ (D * K_N) := by
            have hkD : k.1 ≤ D := (Nat.le_of_lt k.2).trans hd
            calc α ^ k.1 ≤ ((2 : ℝ) ^ K_N) ^ k.1 := pow_le_pow_left₀ hα_pos.le hα_le_K _
              _ ≤ ((2 : ℝ) ^ K_N) ^ D := pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hkD
              _ = (2 : ℝ) ^ (D * K_N) := by rw [← pow_mul]; congr 1; ring
          have hck_C : ‖(c ij.1 ij.2 k : ℂ)‖ ≤ (2 : ℝ) ^ P_par.E_Hc := by
            rw [Complex.norm_intCast, ← Int.cast_abs]
            exact_mod_cast hc ij.1 ij.2 k
          have hck' : (↑|c ij.1 ij.2 k| : ℝ) ≤ (2 : ℝ) ^ P_par.E_Hc := by
            exact_mod_cast hc ij.1 ij.2 k
          exact mul_le_mul hck' hαk (by positivity) (by positivity)
      _ = (d : ℝ) * ((2 : ℝ) ^ P_par.E_Hc * (2 : ℝ) ^ (D * K_N)) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ((D + 1 : ℕ) : ℝ) * (2 : ℝ) ^ P_par.E_Hc * (2 : ℝ) ^ (D * K_N) := by
          have hd1 : (d : ℝ) ≤ ((D + 1 : ℕ) : ℝ) := by exact_mod_cast hd.trans (Nat.le_succ D)
          calc (d : ℝ) * ((2 : ℝ) ^ P_par.E_Hc * (2 : ℝ) ^ (D * K_N))
              ≤ ((D + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ P_par.E_Hc * (2 : ℝ) ^ (D * K_N)) := by gcongr
            _ = ((D + 1 : ℕ) : ℝ) * (2 : ℝ) ^ P_par.E_Hc * (2 : ℝ) ^ (D * K_N) := by ring
  have hterm : ∀ ij : Fin P_par.L₁ × Fin P_par.L₂,
      ‖c_alg ij * (ω ij : ℂ) ^ t * ((α : ℂ) ^ s) ^ ij.1.1 * ((N : ℂ) ^ s) ^ ij.2.1 -
          c_alg ij * (ω₀ ij : ℂ) ^ t * ((α : ℂ) ^ s) ^ ij.1.1 * ((N : ℂ) ^ s) ^ ij.2.1‖ ≤
        ((D + 1 : ℕ) : ℝ) * (2 : ℝ) ^ P_par.E_Hc * (2 : ℝ) ^ (D * K_N) *
          (2 : ℝ) ^ (2 * B) * (2 : ℝ) ^ (2 * P_par.T * B) *
          (2 : ℝ) ^ (2 * P_par.L₁ * P_par.S₁ * K_N) *
          (2 : ℝ) ^ (2 * P_par.L₂ * P_par.S₁ * K_N) * |Λ| := by
    intro ij
    have hfac : c_alg ij * (ω ij : ℂ) ^ t * ((α : ℂ) ^ s) ^ ij.1.1 * ((N : ℂ) ^ s) ^ ij.2.1 -
        c_alg ij * (ω₀ ij : ℂ) ^ t * ((α : ℂ) ^ s) ^ ij.1.1 * ((N : ℂ) ^ s) ^ ij.2.1 =
        c_alg ij * ((ω ij : ℂ) ^ t - (ω₀ ij : ℂ) ^ t) *
          ((α : ℂ) ^ s) ^ ij.1.1 * ((N : ℂ) ^ s) ^ ij.2.1 := by ring
    rw [hfac, norm_mul, norm_mul, norm_mul]
    have hω_nn : 0 ≤ ω ij := by
      have hlogα_nn : 0 ≤ Real.log α := Real.log_nonneg hα1.le
      have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
      dsimp only [ω]; positivity
    have hω_le : ω ij ≤ M_ω := by
      dsimp only [ω, M_ω]
      calc (ij.1.1 : ℝ) * Real.log α + (ij.2.1 : ℝ) * Real.log (N : ℝ)
          ≤ (ij.1.1 : ℝ) * (K_N : ℝ) + (ij.2.1 : ℝ) * (K_N : ℝ) := by gcongr
        _ = ((ij.1.1 + ij.2.1 : ℕ) : ℝ) * (K_N : ℝ) := by push_cast; ring
        _ ≤ ((P_par.L₁ + P_par.L₂ : ℕ) : ℝ) * (K_N : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
            exact_mod_cast (show ij.1.1 + ij.2.1 ≤ P_par.L₁ + P_par.L₂ by
              have := ij.1.isLt; have := ij.2.isLt; omega)
        _ ≤ (2 : ℝ) ^ B := hLsum_K
        _ = (2 : ℝ) ^ B * 1 := (mul_one _).symm
        _ ≤ (2 : ℝ) ^ B * (2 : ℝ) ^ B := mul_le_mul_of_nonneg_left h1_le_2B (by positivity)
        _ = (2 : ℝ) ^ (2 * B) := by rw [← pow_add, two_mul]
    have hω₀_nn : 0 ≤ ω₀ ij := by
      have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
      dsimp only [ω₀]; positivity
    have hω₀_le : ω₀ ij ≤ M_ω := by
      dsimp only [ω₀, M_ω]
      have h1 : (ij.1.1 : ℝ) + (ij.2.1 : ℝ) * α ≤
          ((P_par.L₁ + P_par.L₂ : ℕ) : ℝ) * α := by
        have h2 : (ij.1.1 : ℝ) ≤ (ij.1.1 : ℝ) * α :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) hα1.le
        have h3 : (ij.1.1 : ℝ) + (ij.2.1 : ℝ) ≤ ((P_par.L₁ + P_par.L₂ : ℕ) : ℝ) := by
          exact_mod_cast (show ij.1.1 + ij.2.1 ≤ P_par.L₁ + P_par.L₂ by
            have := ij.1.isLt; have := ij.2.isLt; omega)
        calc (ij.1.1 : ℝ) + (ij.2.1 : ℝ) * α
            ≤ (ij.1.1 : ℝ) * α + (ij.2.1 : ℝ) * α := add_le_add_left h2 _
          _ = ((ij.1.1 : ℝ) + (ij.2.1 : ℝ)) * α := by ring
          _ ≤ ((P_par.L₁ + P_par.L₂ : ℕ) : ℝ) * α := mul_le_mul_of_nonneg_right h3 hα_pos.le
      calc (Real.log (N : ℝ) / α) * ((ij.1.1 : ℝ) + (ij.2.1 : ℝ) * α)
          ≤ (Real.log (N : ℝ) / α) * (((P_par.L₁ + P_par.L₂ : ℕ) : ℝ) * α) := by gcongr
        _ = Real.log (N : ℝ) * ((P_par.L₁ + P_par.L₂ : ℕ) : ℝ) := by field_simp [hα_pos.ne']
        _ ≤ (K_N : ℝ) * ((P_par.L₁ + P_par.L₂ : ℕ) : ℝ) := by gcongr
        _ = ((P_par.L₁ + P_par.L₂ : ℕ) : ℝ) * (K_N : ℝ) := mul_comm _ _
        _ ≤ (2 : ℝ) ^ B := hLsum_K
        _ = (2 : ℝ) ^ B * 1 := (mul_one _).symm
        _ ≤ (2 : ℝ) ^ B * (2 : ℝ) ^ B := mul_le_mul_of_nonneg_left h1_le_2B (by positivity)
        _ = (2 : ℝ) ^ (2 * B) := by rw [← pow_add, two_mul]
    have hdiff_le : |ω ij - ω₀ ij| ≤ (2 : ℝ) ^ B * |Λ| := by
      have hrew : ω ij - ω₀ ij = ((ij.1.1 : ℝ) / α) * Λ := by
        dsimp only [ω, ω₀, Λ]
        field_simp [hα_pos.ne']
        ring
      have hfrac_nn : 0 ≤ (ij.1.1 : ℝ) / α := by positivity
      have hi_le : (ij.1.1 : ℝ) ≤ (2 : ℝ) ^ B := by
        have : ij.1.1 ≤ 2 * (P_par.L₁ + P_par.L₂) := by have := ij.1.isLt; omega
        exact_mod_cast this.trans P_par.h2L₁L₂_pow
      have hfrac_le : (ij.1.1 : ℝ) / α ≤ (2 : ℝ) ^ B := by
        calc (ij.1.1 : ℝ) / α ≤ (ij.1.1 : ℝ) / 1 :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg _) zero_lt_one hα1.le
          _ = (ij.1.1 : ℝ) := div_one _
          _ ≤ (2 : ℝ) ^ B := hi_le
      rw [hrew, abs_mul, abs_of_nonneg hfrac_nn]
      exact mul_le_mul_of_nonneg_right hfrac_le (abs_nonneg _)
    have hpow_diff : ‖(ω ij : ℂ) ^ t - (ω₀ ij : ℂ) ^ t‖ ≤
        (2 : ℝ) ^ (2 * B) * (2 : ℝ) ^ (2 * P_par.T * B) * |Λ| := by
      have hcast : (ω ij : ℂ) ^ t - (ω₀ ij : ℂ) ^ t = (((ω ij) ^ t - (ω₀ ij) ^ t : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_eq_abs]
      have habs := abs_pow_sub_pow_le hM_ge1
        (by rwa [abs_of_nonneg hω_nn]) (by rwa [abs_of_nonneg hω₀_nn]) t
      have ht_le : (t : ℝ) ≤ (2 : ℝ) ^ B := by
        exact_mod_cast (ht.le.trans P_par.hT_pow)
      have hM_pow : M_ω ^ t ≤ (2 : ℝ) ^ (2 * P_par.T * B) := by
        dsimp only [M_ω]
        rw [← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by nlinarith [ht.le])
      calc |(ω ij) ^ t - (ω₀ ij) ^ t| ≤ (t : ℝ) * M_ω ^ t * |ω ij - ω₀ ij| := habs
        _ ≤ (2 : ℝ) ^ B * (2 : ℝ) ^ (2 * P_par.T * B) * ((2 : ℝ) ^ B * |Λ|) := by gcongr
        _ = ((2 : ℝ) ^ B * (2 : ℝ) ^ B) * (2 : ℝ) ^ (2 * P_par.T * B) * |Λ| := by ring
        _ = (2 : ℝ) ^ (2 * B) * (2 : ℝ) ^ (2 * P_par.T * B) * |Λ| := by
            rw [← pow_add, ← two_mul B]
    have hα_pow : ‖((α : ℂ) ^ s) ^ ij.1.1‖ ≤ (2 : ℝ) ^ (2 * P_par.L₁ * P_par.S₁ * K_N) := by
      rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα_pos, ← pow_mul]
      have hexp : s * ij.1.1 ≤ 2 * P_par.L₁ * P_par.S₁ := by nlinarith [ij.1.isLt.le, hs]
      calc α ^ (s * ij.1.1) ≤ ((2 : ℝ) ^ K_N) ^ (s * ij.1.1) := pow_le_pow_left₀ hα_pos.le hα_le_K _
        _ ≤ ((2 : ℝ) ^ K_N) ^ (2 * P_par.L₁ * P_par.S₁) := pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hexp
        _ = (2 : ℝ) ^ (2 * P_par.L₁ * P_par.S₁ * K_N) := by rw [← pow_mul]; congr 1; ring
    have hN_pow' : ‖((N : ℂ) ^ s) ^ ij.2.1‖ ≤ (2 : ℝ) ^ (2 * P_par.L₂ * P_par.S₁ * K_N) := by
      rw [norm_pow, norm_pow, Complex.norm_natCast, ← pow_mul]
      have hexp : s * ij.2.1 ≤ 2 * P_par.L₂ * P_par.S₁ := by nlinarith [ij.2.isLt.le, hs]
      calc (N : ℝ) ^ (s * ij.2.1) ≤ ((2 : ℝ) ^ K_N) ^ (s * ij.2.1) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hN_le_K _
        _ ≤ ((2 : ℝ) ^ K_N) ^ (2 * P_par.L₂ * P_par.S₁) := pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hexp
        _ = (2 : ℝ) ^ (2 * P_par.L₂ * P_par.S₁ * K_N) := by rw [← pow_mul]; congr 1; ring
    calc ‖c_alg ij‖ * ‖(ω ij : ℂ) ^ t - (ω₀ ij : ℂ) ^ t‖ *
          ‖((α : ℂ) ^ s) ^ ij.1.1‖ * ‖((N : ℂ) ^ s) ^ ij.2.1‖
        ≤ (((D + 1 : ℕ) : ℝ) * (2 : ℝ) ^ P_par.E_Hc * (2 : ℝ) ^ (D * K_N)) *
            ((2 : ℝ) ^ (2 * B) * (2 : ℝ) ^ (2 * P_par.T * B) * |Λ|) *
            (2 : ℝ) ^ (2 * P_par.L₁ * P_par.S₁ * K_N) *
            (2 : ℝ) ^ (2 * P_par.L₂ * P_par.S₁ * K_N) := by gcongr; exact hc_alg_bd ij
      _ = ((D + 1 : ℕ) : ℝ) * (2 : ℝ) ^ P_par.E_Hc * (2 : ℝ) ^ (D * K_N) *
            (2 : ℝ) ^ (2 * B) * (2 : ℝ) ^ (2 * P_par.T * B) *
            (2 : ℝ) ^ (2 * P_par.L₁ * P_par.S₁ * K_N) *
            (2 : ℝ) ^ (2 * P_par.L₂ * P_par.S₁ * K_N) * |Λ| := by ring
  calc ∑ ij : Fin P_par.L₁ × Fin P_par.L₂,
        ‖c_alg ij * (ω ij : ℂ) ^ t * ((α : ℂ) ^ s) ^ ij.1.1 * ((N : ℂ) ^ s) ^ ij.2.1 -
            c_alg ij * (ω₀ ij : ℂ) ^ t * ((α : ℂ) ^ s) ^ ij.1.1 * ((N : ℂ) ^ s) ^ ij.2.1‖
      ≤ ∑ _ij : Fin P_par.L₁ × Fin P_par.L₂,
          ((D + 1 : ℕ) : ℝ) * (2 : ℝ) ^ P_par.E_Hc * (2 : ℝ) ^ (D * K_N) *
            (2 : ℝ) ^ (2 * B) * (2 : ℝ) ^ (2 * P_par.T * B) *
            (2 : ℝ) ^ (2 * P_par.L₁ * P_par.S₁ * K_N) *
            (2 : ℝ) ^ (2 * P_par.L₂ * P_par.S₁ * K_N) * |Λ| :=
          Finset.sum_le_sum fun ij _ => hterm ij
    _ = ((P_par.L₁ * P_par.L₂ : ℕ) : ℝ) * ((D + 1 : ℕ) : ℝ) *
          ((2 : ℝ) ^ P_par.E_Hc * (2 : ℝ) ^ (D * K_N) * (2 : ℝ) ^ (2 * B) *
            (2 : ℝ) ^ (2 * P_par.T * B) * (2 : ℝ) ^ (2 * P_par.L₁ * P_par.S₁ * K_N) *
            (2 : ℝ) ^ (2 * P_par.L₂ * P_par.S₁ * K_N) * |Λ|) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod]; ring
    _ ≤ (2 : ℝ) ^ B *
          ((2 : ℝ) ^ P_par.E_Hc * (2 : ℝ) ^ (D * K_N) * (2 : ℝ) ^ (2 * B) *
            (2 : ℝ) ^ (2 * P_par.T * B) * (2 : ℝ) ^ (2 * P_par.L₁ * P_par.S₁ * K_N) *
            (2 : ℝ) ^ (2 * P_par.L₂ * P_par.S₁ * K_N) * |Λ|) := by
          gcongr
          exact_mod_cast P_par.hL₁L₂D_pow
    _ = (2 : ℝ) ^ P_par.E_err * |Λ| := by
          have hpow_eq : (2 : ℝ) ^ B * ((2 : ℝ) ^ P_par.E_Hc * (2 : ℝ) ^ (D * K_N) *
              (2 : ℝ) ^ (2 * B) * (2 : ℝ) ^ (2 * P_par.T * B) *
              (2 : ℝ) ^ (2 * P_par.L₁ * P_par.S₁ * K_N) *
              (2 : ℝ) ^ (2 * P_par.L₂ * P_par.S₁ * K_N)) = (2 : ℝ) ^ P_par.E_err := by
            rw [P_par.hEerr_eq]
            simp only [← pow_add]
            congr 1
            ring
          calc _ = ((2 : ℝ) ^ B * ((2 : ℝ) ^ P_par.E_Hc * (2 : ℝ) ^ (D * K_N) *
                (2 : ℝ) ^ (2 * B) * (2 : ℝ) ^ (2 * P_par.T * B) *
                (2 : ℝ) ^ (2 * P_par.L₁ * P_par.S₁ * K_N) *
                (2 : ℝ) ^ (2 * P_par.L₂ * P_par.S₁ * K_N))) * |Λ| := by ring
            _ = (2 : ℝ) ^ P_par.E_err * |Λ| := by rw [hpow_eq]

private theorem two_log_alg_circle_bound {N D K_N B : ℕ}
    (hN : 2 ≤ N) {d : ℕ} (hd : d ≤ D)
    {α : ℝ} (hα1 : 1 < α) (hα_le : α ≤ (N : ℝ) + 1) (hN_pow : N + 1 ≤ 2 ^ K_N)
    (P_par : LargeAlgParams D K_N B)
    (c : Fin P_par.L₁ → Fin P_par.L₂ → Fin d → ℤ)
    (hc : ∀ i j k, |c i j k| ≤ ((2 ^ P_par.E_Hc : ℕ) : ℤ))
    {w : ℂ} (hw : ‖w‖ = 5 * (P_par.S₁ : ℝ)) :
    let c_alg : Fin P_par.L₁ × Fin P_par.L₂ → ℂ := fun ij =>
      ∑ k : Fin d, (c ij.1 ij.2 k : ℂ) * (α : ℂ) ^ k.1
    let ω : Fin P_par.L₁ × Fin P_par.L₂ → ℝ := fun ij =>
      (ij.1.1 : ℝ) * Real.log α + (ij.2.1 : ℝ) * Real.log (N : ℝ)
    ‖expSumFun c_alg (fun ij => (ω ij : ℂ)) w‖ ≤ (2 : ℝ) ^ P_par.E_MR := by
  intro c_alg ω
  have hα_pos : 0 < α := zero_lt_one.trans hα1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hα_le_K : α ≤ (2 : ℝ) ^ K_N := hα_le.trans (by exact_mod_cast hN_pow)
  have hN_le_K : (N : ℝ) ≤ (2 : ℝ) ^ K_N := by
    exact_mod_cast (show N ≤ 2 ^ K_N by omega)
  have hlogα_nn : 0 ≤ Real.log α := Real.log_nonneg hα1.le
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hc_alg_bd : ∀ ij : Fin P_par.L₁ × Fin P_par.L₂,
      ‖c_alg ij‖ ≤ ((D + 1 : ℕ) : ℝ) * (2 : ℝ) ^ P_par.E_Hc * (2 : ℝ) ^ (D * K_N) := by
    intro ij
    dsimp only [c_alg]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k : Fin d, ‖(c ij.1 ij.2 k : ℂ) * (α : ℂ) ^ k.1‖
        ≤ ∑ _k : Fin d, (2 : ℝ) ^ P_par.E_Hc * (2 : ℝ) ^ (D * K_N) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul, norm_pow, Complex.norm_intCast, ← Int.cast_abs, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hα_pos]
          have hck : |(c ij.1 ij.2 k : ℝ)| ≤ (2 : ℝ) ^ P_par.E_Hc := by
            have := hc ij.1 ij.2 k
            exact_mod_cast this
          have hαk : α ^ k.1 ≤ (2 : ℝ) ^ (D * K_N) := by
            have hkD : k.1 ≤ D := (Nat.le_of_lt k.2).trans hd
            calc α ^ k.1 ≤ ((2 : ℝ) ^ K_N) ^ k.1 := pow_le_pow_left₀ hα_pos.le hα_le_K _
              _ ≤ ((2 : ℝ) ^ K_N) ^ D := pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hkD
              _ = (2 : ℝ) ^ (D * K_N) := by rw [← pow_mul]; congr 1; ring
          have hck_C : ‖(c ij.1 ij.2 k : ℂ)‖ ≤ (2 : ℝ) ^ P_par.E_Hc := by
            rw [Complex.norm_intCast, ← Int.cast_abs]
            exact_mod_cast hc ij.1 ij.2 k
          have hck' : (↑|c ij.1 ij.2 k| : ℝ) ≤ (2 : ℝ) ^ P_par.E_Hc := by
            exact_mod_cast hc ij.1 ij.2 k
          exact mul_le_mul hck' hαk (by positivity) (by positivity)
      _ = (d : ℝ) * ((2 : ℝ) ^ P_par.E_Hc * (2 : ℝ) ^ (D * K_N)) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ((D + 1 : ℕ) : ℝ) * (2 : ℝ) ^ P_par.E_Hc * (2 : ℝ) ^ (D * K_N) := by
          have hd1 : (d : ℝ) ≤ ((D + 1 : ℕ) : ℝ) := by exact_mod_cast hd.trans (Nat.le_succ D)
          calc (d : ℝ) * ((2 : ℝ) ^ P_par.E_Hc * (2 : ℝ) ^ (D * K_N))
              ≤ ((D + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ P_par.E_Hc * (2 : ℝ) ^ (D * K_N)) := by gcongr
            _ = ((D + 1 : ℕ) : ℝ) * (2 : ℝ) ^ P_par.E_Hc * (2 : ℝ) ^ (D * K_N) := by ring
  unfold expSumFun
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ ij : Fin P_par.L₁ × Fin P_par.L₂,
      ‖c_alg ij * Complex.exp ((ω ij : ℂ) * w)‖ ≤
        ((D + 1 : ℕ) : ℝ) * (2 : ℝ) ^ P_par.E_Hc * (2 : ℝ) ^ (D * K_N) *
          (2 : ℝ) ^ (10 * P_par.L₁ * P_par.S₁ * K_N) *
          (2 : ℝ) ^ (10 * P_par.L₂ * P_par.S₁ * K_N) := by
    intro ij
    rw [norm_mul]
    have hω_nn : 0 ≤ ω ij := by dsimp only [ω]; positivity
    have hre_eq : ((ω ij : ℂ) * w).re = ω ij * w.re := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hre_le : ω ij * w.re ≤ ω ij * (5 * (P_par.S₁ : ℝ)) := by
      have hwre : w.re ≤ 5 * (P_par.S₁ : ℝ) := (Complex.re_le_norm w).trans hw.le
      exact mul_le_mul_of_nonneg_left hwre hω_nn
    have hexp_eq : Real.exp (ω ij * (5 * (P_par.S₁ : ℝ))) =
        α ^ (5 * ij.1.1 * P_par.S₁) * (N : ℝ) ^ (5 * ij.2.1 * P_par.S₁) := by
      dsimp only [ω]
      rw [add_mul, Real.exp_add]
      congr 1
      · rw [← Real.rpow_natCast α (5 * ij.1.1 * P_par.S₁), Real.rpow_def_of_pos hα_pos]
        congr 1; push_cast; ring
      · rw [← Real.rpow_natCast (N : ℝ) (5 * ij.2.1 * P_par.S₁), Real.rpow_def_of_pos hN_pos]
        congr 1; push_cast; ring
    have hexp_bd : ‖Complex.exp ((ω ij : ℂ) * w)‖ ≤
        (2 : ℝ) ^ (10 * P_par.L₁ * P_par.S₁ * K_N) *
          (2 : ℝ) ^ (10 * P_par.L₂ * P_par.S₁ * K_N) := by
      rw [Complex.norm_exp, hre_eq]
      refine (Real.exp_le_exp.mpr hre_le).trans ?_
      rw [hexp_eq]
      have h1 : α ^ (5 * ij.1.1 * P_par.S₁) ≤ (2 : ℝ) ^ (10 * P_par.L₁ * P_par.S₁ * K_N) := by
        have hexp : 5 * ij.1.1 * P_par.S₁ ≤ 10 * P_par.L₁ * P_par.S₁ := by
          nlinarith [ij.1.isLt.le]
        calc α ^ (5 * ij.1.1 * P_par.S₁) ≤ ((2 : ℝ) ^ K_N) ^ (5 * ij.1.1 * P_par.S₁) :=
              pow_le_pow_left₀ hα_pos.le hα_le_K _
          _ ≤ ((2 : ℝ) ^ K_N) ^ (10 * P_par.L₁ * P_par.S₁) :=
              pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hexp
          _ = (2 : ℝ) ^ (10 * P_par.L₁ * P_par.S₁ * K_N) := by rw [← pow_mul]; congr 1; ring
      have h2 : (N : ℝ) ^ (5 * ij.2.1 * P_par.S₁) ≤ (2 : ℝ) ^ (10 * P_par.L₂ * P_par.S₁ * K_N) := by
        have hexp : 5 * ij.2.1 * P_par.S₁ ≤ 10 * P_par.L₂ * P_par.S₁ := by
          nlinarith [ij.2.isLt.le]
        calc (N : ℝ) ^ (5 * ij.2.1 * P_par.S₁) ≤ ((2 : ℝ) ^ K_N) ^ (5 * ij.2.1 * P_par.S₁) :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hN_le_K _
          _ ≤ ((2 : ℝ) ^ K_N) ^ (10 * P_par.L₂ * P_par.S₁) :=
              pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hexp
          _ = (2 : ℝ) ^ (10 * P_par.L₂ * P_par.S₁ * K_N) := by rw [← pow_mul]; congr 1; ring
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    calc ‖c_alg ij‖ * ‖Complex.exp ((ω ij : ℂ) * w)‖
        ≤ (((D + 1 : ℕ) : ℝ) * (2 : ℝ) ^ P_par.E_Hc * (2 : ℝ) ^ (D * K_N)) *
            ((2 : ℝ) ^ (10 * P_par.L₁ * P_par.S₁ * K_N) *
              (2 : ℝ) ^ (10 * P_par.L₂ * P_par.S₁ * K_N)) :=
          mul_le_mul (hc_alg_bd ij) hexp_bd (norm_nonneg _) (by positivity)
      _ = ((D + 1 : ℕ) : ℝ) * (2 : ℝ) ^ P_par.E_Hc * (2 : ℝ) ^ (D * K_N) *
            (2 : ℝ) ^ (10 * P_par.L₁ * P_par.S₁ * K_N) *
            (2 : ℝ) ^ (10 * P_par.L₂ * P_par.S₁ * K_N) := by ring
  calc ∑ ij : Fin P_par.L₁ × Fin P_par.L₂, ‖c_alg ij * Complex.exp ((ω ij : ℂ) * w)‖
      ≤ ∑ _ij : Fin P_par.L₁ × Fin P_par.L₂,
          ((D + 1 : ℕ) : ℝ) * (2 : ℝ) ^ P_par.E_Hc * (2 : ℝ) ^ (D * K_N) *
            (2 : ℝ) ^ (10 * P_par.L₁ * P_par.S₁ * K_N) *
            (2 : ℝ) ^ (10 * P_par.L₂ * P_par.S₁ * K_N) := Finset.sum_le_sum fun ij _ => hterm ij
    _ = ((P_par.L₁ * P_par.L₂ : ℕ) : ℝ) * ((D + 1 : ℕ) : ℝ) *
          ((2 : ℝ) ^ P_par.E_Hc * (2 : ℝ) ^ (D * K_N) *
            (2 : ℝ) ^ (10 * P_par.L₁ * P_par.S₁ * K_N) *
            (2 : ℝ) ^ (10 * P_par.L₂ * P_par.S₁ * K_N)) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod]; ring
    _ ≤ (2 : ℝ) ^ B *
          ((2 : ℝ) ^ P_par.E_Hc * (2 : ℝ) ^ (D * K_N) *
            (2 : ℝ) ^ (10 * P_par.L₁ * P_par.S₁ * K_N) *
            (2 : ℝ) ^ (10 * P_par.L₂ * P_par.S₁ * K_N)) := by
          gcongr
          exact_mod_cast P_par.hL₁L₂D_pow
    _ = (2 : ℝ) ^ P_par.E_MR := by
          rw [P_par.hEMR_eq]
          simp only [← pow_add]
          congr 1
          ring

private theorem two_log_alg_large_irred {N D K_N B : ℕ}
    (hN : 2 ≤ N) (hD : 1 ≤ D) (hKN : 4 ≤ K_N) (hB : algB0 D K_N ≤ B)
    {Q : Polynomial ℤ} (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ)))
    (hQ_deg2 : 2 ≤ Q.natDegree) (hQ_degD : Q.natDegree ≤ D)
    {α : ℝ} (hα_root : Polynomial.aeval α Q = 0) (hα1 : 1 < α)
    (hα_le : α ≤ (N : ℝ) + 1) (hN_pow : N + 1 ≤ 2 ^ K_N)
    {H : ℕ} (hQ_H : PiTower.Round8BivariateGelfondResultant.polyNorm Q ≤ H)
    (hH1 : 1 ≤ H) (hH_pow : H ≤ 2 ^ B) :
    (1 / 2 : ℝ) ^ (16 * (algBase_S D * B) * (algBase_aT D K_N * B * B)) ≤
      |α * Real.log α - Real.log (N : ℝ)| := by
  obtain ⟨P_par⟩ := exists_largeAlgParams hD hKN hB
  have hQ0 : Q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hQ_deg2
    omega
  have hQ_deg1 : 1 ≤ Q.natDegree := by omega
  have hN_pow' : N ≤ 2 ^ K_N := by omega
  let Λ : ℝ := α * Real.log α - Real.log (N : ℝ)
  let ω : Fin P_par.L₁ × Fin P_par.L₂ → ℝ := fun ij =>
    (ij.1.1 : ℝ) * Real.log α + (ij.2.1 : ℝ) * Real.log (N : ℝ)
  have hLambda_half : (1 / 2 : ℝ) ^ P_par.E_Lambda ≤ |Λ| := by
    by_cases hfreq : Function.Injective ω
    · obtain ⟨c, hc_ne, hc_bd, hvan⟩ := exists_siegel_bivarPoly_alg hN_pow' hQ0 hQ_deg1 hQ_degD
        hα_root hQ_H hH1 hH_pow P_par
      have hα_irr : Irrational α :=
        irrational_of_irreducible_natDegree_ge_two hQ_irr hQ_deg2 hα_root
      have hβ_gt1 : 1 < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hN)
      obtain ⟨s₀, hs₀, t₀, ht₀, hval_ne⟩ := exists_gm2_alg_deriv_ne_zero hα_irr hα1 hβ_gt1
        P_par.hL₁1 P_par.hL₂1 hfreq (auxBivarPolyAlg_ne_zero hQ_irr hQ_deg1 hα_root hc_ne)
        (degXR_auxBivarPolyAlg_lt α c P_par.hL₁1)
        (degYR_auxBivarPolyAlg_lt α c P_par.hL₂1) P_par.hzero_dim
      rw [Complex.ofReal_natCast] at hval_ne
      have hlower := two_log_alg_eval_lower_bound hN hQ_irr hQ_deg2 hQ_degD hα_root hα1 hα_le
        hN_pow hQ_H hH_pow P_par c hc_bd hs₀ ht₀ hval_ne
      let c_alg : Fin P_par.L₁ × Fin P_par.L₂ → ℂ := fun ij =>
        ∑ k : Fin Q.natDegree, (c ij.1 ij.2 k : ℂ) * (α : ℂ) ^ k.1
      let F := expSumFun c_alg (fun ij => (ω ij : ℂ))
      have hF_diff : Differentiable ℂ F := differentiable_expSumFun _ _
      let ε : ℝ := (2 : ℝ) ^ P_par.E_err * |Λ|
      have hε_nn : 0 ≤ ε := by dsimp only [ε]; positivity
      have hS_le_S₁ : P_par.S ≤ P_par.S₁ := by rw [P_par.hS₁_eq]; omega
      have hderiv_S : ∀ s < P_par.S, ∀ t < P_par.T, ‖iteratedDeriv t F (s : ℂ)‖ ≤ ε := by
        intro s hs t ht
        have h0 : bivarEvalR ((α : ℂ) ^ s) ((N : ℂ) ^ s)
            ((eulerDerivR α)^[t] (auxBivarPolyAlg α c)) = 0 := by
          rw [← aeval_evalPolyInt_eq_bivarEvalR P_par.hL₁1 P_par.hL₂1]
          exact hvan s hs t ht
        have hpert := two_log_alg_perturbation_bound hN hQ_degD hα1 hα_le hN_pow P_par c hc_bd
          (hs.le.trans hS_le_S₁) ht
        dsimp only at hpert
        rw [h0, mul_zero, sub_zero] at hpert
        exact hpert
      have hcircle : ∀ w : ℂ, ‖w‖ = 5 * (P_par.S₁ : ℝ) → ‖F w‖ ≤ (2 : ℝ) ^ P_par.E_MR :=
        fun w hw => two_log_alg_circle_bound hN hQ_degD hα1 hα_le hN_pow P_par c hc_bd hw
      let B_HS : ℝ := 2 * ε * (P_par.S : ℝ) * (2 : ℝ) ^ ((P_par.S + 2) * P_par.T) *
        (6 * (P_par.S₁ : ℝ)) ^ (2 * P_par.T) *
        (72 * (P_par.S₁ : ℝ) / (P_par.S : ℝ)) ^ (P_par.S * P_par.T)
      have hsphere_bd : ∀ z ∈ Metric.sphere (s₀ : ℂ) 1,
          ‖F z‖ ≤ (2 : ℝ) ^ P_par.E_MR * (1 / 2 : ℝ) ^ (P_par.S * P_par.T) + B_HS := by
        intro z hz
        have hz_dist : dist z (s₀ : ℂ) = 1 := Metric.mem_sphere.mp hz
        have hz_norm : ‖z‖ ≤ (P_par.S₁ : ℝ) := by
          calc ‖z‖ = ‖(z - (s₀ : ℂ)) + (s₀ : ℂ)‖ := by ring_nf
            _ ≤ ‖z - (s₀ : ℂ)‖ + ‖(s₀ : ℂ)‖ := norm_add_le _ _
            _ = dist z (s₀ : ℂ) + (s₀ : ℝ) := by rw [← dist_eq_norm, Complex.norm_natCast]
            _ = 1 + (s₀ : ℝ) := by rw [hz_dist]
            _ ≤ (P_par.S₁ : ℝ) := by exact_mod_cast (by omega : 1 + s₀ ≤ P_par.S₁)
        have hS_le_S₁R : (P_par.S : ℝ) ≤ (P_par.S₁ : ℝ) := by exact_mod_cast hS_le_S₁
        exact approx_schwarz_interpolation_bound_mult_sharp hF_diff P_par.hS2 P_par.hT1
          hS_le_S₁R (by positivity) hε_nn hderiv_S hcircle hz_norm
      have hcauchy : ‖iteratedDeriv t₀ F (s₀ : ℂ)‖ ≤
          (t₀.factorial : ℝ) * ((2 : ℝ) ^ P_par.E_MR * (1 / 2 : ℝ) ^ (P_par.S * P_par.T) + B_HS) := by
        have hc0 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le t₀ zero_lt_one
          hF_diff.differentiableOn.diffContOnCl hsphere_bd
        simpa only [one_pow, div_one] using hc0
      have hfac_bd : (t₀.factorial : ℝ) ≤ (2 : ℝ) ^ (P_par.T * B) := by
        have h1 : t₀.factorial ≤ P_par.T ^ P_par.T :=
          (Nat.factorial_le ht₀.le).trans (factorial_le_pow_self P_par.T)
        have h2 : P_par.T ^ P_par.T ≤ (2 ^ B) ^ P_par.T := Nat.pow_le_pow_left P_par.hT_pow P_par.T
        have h3 : ((t₀.factorial : ℕ) : ℝ) ≤ ((2 ^ (P_par.T * B) : ℕ) : ℝ) := by
          exact_mod_cast h1.trans (h2.trans_eq (by rw [← pow_mul, mul_comm B P_par.T]))
        simpa using h3
      have hterm1_bd : (t₀.factorial : ℝ) * ((2 : ℝ) ^ P_par.E_MR * (1 / 2 : ℝ) ^ (P_par.S * P_par.T)) ≤
          (1 / 2 : ℝ) ^ (P_par.E_lower + 3) := by
        calc (t₀.factorial : ℝ) * ((2 : ℝ) ^ P_par.E_MR * (1 / 2 : ℝ) ^ (P_par.S * P_par.T))
            ≤ (2 : ℝ) ^ (P_par.T * B) * ((2 : ℝ) ^ P_par.E_MR * (1 / 2 : ℝ) ^ (P_par.S * P_par.T)) := by gcongr
          _ = (2 : ℝ) ^ (P_par.T * B + P_par.E_MR) * (1 / 2 : ℝ) ^ (P_par.S * P_par.T) := by
              rw [← mul_assoc, ← pow_add]
          _ ≤ (1 / 2 : ℝ) ^ (P_par.E_lower + 3) :=
              two_pow_mul_half_pow_le (by have := P_par.hmain; omega)
      have hterm2_bd : (t₀.factorial : ℝ) * B_HS ≤ (2 : ℝ) ^ P_par.E_BH * |Λ| := by
        have hS_pow : (P_par.S : ℝ) ≤ (2 : ℝ) ^ B := by
          have : P_par.S ≤ 78 * P_par.S := by omega
          exact_mod_cast this.trans P_par.h78S_pow
        have h6S₁_pow : (6 * (P_par.S₁ : ℝ)) ^ (2 * P_par.T) ≤ (2 : ℝ) ^ (2 * P_par.T * B) := by
          have h1 : 6 * (P_par.S₁ : ℝ) ≤ (2 : ℝ) ^ B := by
            have heq : 6 * P_par.S₁ = 78 * P_par.S := by rw [P_par.hS₁_eq]; ring
            exact_mod_cast heq.symm ▸ P_par.h78S_pow
          calc (6 * (P_par.S₁ : ℝ)) ^ (2 * P_par.T) ≤ ((2 : ℝ) ^ B) ^ (2 * P_par.T) :=
                pow_le_pow_left₀ (by positivity) h1 _
            _ = (2 : ℝ) ^ (2 * P_par.T * B) := by rw [← pow_mul]; congr 1; ring
        have hratio_eq : 72 * (P_par.S₁ : ℝ) / (P_par.S : ℝ) ≤ (2 : ℝ) ^ 10 := by
          have hS0 : (P_par.S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := P_par.hS2; omega)
          rw [P_par.hS₁_eq]
          push_cast
          have hcalc : 72 * (13 * (P_par.S : ℝ)) / (P_par.S : ℝ) = 936 := by
            field_simp [hS0]; norm_num
          rw [hcalc]
          norm_num
        have hratio_pow : (72 * (P_par.S₁ : ℝ) / (P_par.S : ℝ)) ^ (P_par.S * P_par.T) ≤
            (2 : ℝ) ^ (10 * (P_par.S * P_par.T)) := by
          calc (72 * (P_par.S₁ : ℝ) / (P_par.S : ℝ)) ^ (P_par.S * P_par.T)
              ≤ ((2 : ℝ) ^ 10) ^ (P_par.S * P_par.T) := pow_le_pow_left₀ (by positivity) hratio_eq _
            _ = (2 : ℝ) ^ (10 * (P_par.S * P_par.T)) := by rw [← pow_mul]
        have hBH_nonneg : 0 ≤ B_HS := by dsimp only [B_HS]; positivity
        calc (t₀.factorial : ℝ) * B_HS
            ≤ (2 : ℝ) ^ (P_par.T * B) *
                (2 * ((2 : ℝ) ^ P_par.E_err * |Λ|) * (2 : ℝ) ^ B *
                  (2 : ℝ) ^ ((P_par.S + 2) * P_par.T) * (2 : ℝ) ^ (2 * P_par.T * B) *
                  (2 : ℝ) ^ (10 * (P_par.S * P_par.T))) := by
              refine mul_le_mul hfac_bd ?_ hBH_nonneg (by positivity)
              dsimp only [B_HS, ε]
              gcongr
          _ = ((2 : ℝ) ^ (P_par.T * B) * (2 : ℝ) ^ 1 * (2 : ℝ) ^ P_par.E_err * (2 : ℝ) ^ B *
                (2 : ℝ) ^ ((P_par.S + 2) * P_par.T) * (2 : ℝ) ^ (2 * P_par.T * B) *
                (2 : ℝ) ^ (10 * (P_par.S * P_par.T))) * |Λ| := by ring
          _ = (2 : ℝ) ^ P_par.E_BH * |Λ| := by
              congr 1
              rw [P_par.hEBH_eq]
              simp only [← pow_add]
              congr 1
              ring
      by_contra hlt
      push Not at hlt
      have hF_bd : ‖iteratedDeriv t₀ F (s₀ : ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (P_par.E_lower + 3) + (2 : ℝ) ^ P_par.E_BH * |Λ| := by
        calc ‖iteratedDeriv t₀ F (s₀ : ℂ)‖
            ≤ (t₀.factorial : ℝ) * ((2 : ℝ) ^ P_par.E_MR * (1 / 2 : ℝ) ^ (P_par.S * P_par.T) + B_HS) :=
              hcauchy
          _ = (t₀.factorial : ℝ) * ((2 : ℝ) ^ P_par.E_MR * (1 / 2 : ℝ) ^ (P_par.S * P_par.T)) +
                (t₀.factorial : ℝ) * B_HS := by ring
          _ ≤ (1 / 2 : ℝ) ^ (P_par.E_lower + 3) + (2 : ℝ) ^ P_par.E_BH * |Λ| :=
              add_le_add hterm1_bd hterm2_bd
      have hpert0 := two_log_alg_perturbation_bound hN hQ_degD hα1 hα_le hN_pow P_par c hc_bd
        hs₀.le ht₀
      dsimp only at hpert0
      have hpert0' : ‖iteratedDeriv t₀ F (s₀ : ℂ) -
            ((Real.log (N : ℝ) / α : ℝ) : ℂ) ^ t₀ *
              bivarEvalR ((α : ℂ) ^ s₀) ((N : ℂ) ^ s₀)
                ((eulerDerivR α)^[t₀] (auxBivarPolyAlg α c))‖ ≤
          (2 : ℝ) ^ P_par.E_BH * |Λ| := by
        refine hpert0.trans ?_
        have hE_le : P_par.E_err ≤ P_par.E_BH := by rw [P_par.hEBH_eq]; omega
        have : (2 : ℝ) ^ P_par.E_err ≤ (2 : ℝ) ^ P_par.E_BH := pow_le_pow_right₀ (by norm_num) hE_le
        gcongr
      have hBH_lam : (2 : ℝ) ^ P_par.E_BH * |Λ| ≤ (1 / 2 : ℝ) ^ (P_par.E_lower + 3) := by
        calc (2 : ℝ) ^ P_par.E_BH * |Λ|
            ≤ (2 : ℝ) ^ P_par.E_BH * (1 / 2 : ℝ) ^ P_par.E_Lambda := by gcongr
          _ ≤ (1 / 2 : ℝ) ^ (P_par.E_lower + 3) := by
              refine two_pow_mul_half_pow_le ?_
              rw [P_par.hELam_eq]
              omega
      have htri : (1 / 2 : ℝ) ^ P_par.E_lower ≤
          (2 : ℝ) ^ P_par.E_BH * |Λ| +
            ((1 / 2 : ℝ) ^ (P_par.E_lower + 3) + (2 : ℝ) ^ P_par.E_BH * |Λ|) := by
        calc (1 / 2 : ℝ) ^ P_par.E_lower
            ≤ ‖((Real.log (N : ℝ) / α : ℝ) : ℂ) ^ t₀ *
                bivarEvalR ((α : ℂ) ^ s₀) ((N : ℂ) ^ s₀)
                  ((eulerDerivR α)^[t₀] (auxBivarPolyAlg α c))‖ := hlower
          _ = ‖(((Real.log (N : ℝ) / α : ℝ) : ℂ) ^ t₀ *
                  bivarEvalR ((α : ℂ) ^ s₀) ((N : ℂ) ^ s₀)
                    ((eulerDerivR α)^[t₀] (auxBivarPolyAlg α c)) -
                  iteratedDeriv t₀ F (s₀ : ℂ)) + iteratedDeriv t₀ F (s₀ : ℂ)‖ := by ring_nf
          _ ≤ ‖iteratedDeriv t₀ F (s₀ : ℂ) -
                  ((Real.log (N : ℝ) / α : ℝ) : ℂ) ^ t₀ *
                    bivarEvalR ((α : ℂ) ^ s₀) ((N : ℂ) ^ s₀)
                      ((eulerDerivR α)^[t₀] (auxBivarPolyAlg α c))‖ +
                ‖iteratedDeriv t₀ F (s₀ : ℂ)‖ := by
              rw [norm_sub_rev]
              exact norm_add_le _ _
          _ ≤ (2 : ℝ) ^ P_par.E_BH * |Λ| +
                ((1 / 2 : ℝ) ^ (P_par.E_lower + 3) + (2 : ℝ) ^ P_par.E_BH * |Λ|) :=
              add_le_add hpert0' hF_bd
      have h18 : (1 / 2 : ℝ) ^ (P_par.E_lower + 3) = (1 / 2 : ℝ) ^ P_par.E_lower * (1 / 8 : ℝ) := by
        rw [pow_add]; norm_num
      have hpos_E : (0 : ℝ) < (1 / 2 : ℝ) ^ P_par.E_lower := by positivity
      linarith
    · exact (two_log_alg_noninj hN hD hQ_irr hQ_deg2 hQ_degD hα_root hα1 hα_le hN_pow
        hQ_H hH_pow P_par hfreq).le
  refine le_trans ?_ hLambda_half
  refine pow_le_pow_of_le_one (by positivity) (by norm_num) ?_
  calc P_par.E_Lambda ≤ 16 * P_par.S * P_par.T := P_par.hLam_ub
    _ = 16 * (algBase_S D * B) * (algBase_aT D K_N * B * B) := by
        rw [P_par.hS_eq, P_par.hT_eq]

private theorem exists_alg_two_log_small_gap {N D : ℕ} (hN : 2 ≤ N) (_hD : 1 ≤ D) (H₀ : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (Q : Polynomial ℤ), Q ≠ 0 → Q.natDegree ≤ D →
        PiTower.Round8BivariateGelfondResultant.polyNorm Q ≤ H₀ →
        ∀ (α : ℝ), Polynomial.aeval α Q = 0 → 1 < α → α ^ α ≠ (N : ℝ) →
          δ ≤ |α * Real.log α - Real.log (N : ℝ)| := by
  classical
  let decodePoly : (Fin (D + 1) → Fin (2 * H₀ + 1)) → Polynomial ℤ := fun v =>
    ∑ i : Fin (D + 1), Polynomial.monomial i.1 (((v i).1 : ℤ) - (H₀ : ℤ))
  let smallRoots : Finset ℝ :=
    (Finset.univ : Finset (Fin (D + 1) → Fin (2 * H₀ + 1))).biUnion fun v =>
      ((decodePoly v).map (Int.castRingHom ℝ)).roots.toFinset
  let validRoots : Finset ℝ :=
    smallRoots.filter (fun α => 1 < α ∧ α ^ α ≠ (N : ℝ))
  let δ : ℝ := if h : validRoots.Nonempty then
    validRoots.inf' h (fun α => |α * Real.log α - Real.log (N : ℝ)|) else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with hne
    · rw [Finset.lt_inf'_iff]
      intro α hα
      have hα_filt := (Finset.mem_filter.mp hα).2
      have hα1 : 1 < α := hα_filt.1
      have hpow_ne : α ^ α ≠ (N : ℝ) := hα_filt.2
      rw [abs_pos, sub_ne_zero]
      intro hlog_eq
      apply hpow_ne
      have hα_pos : 0 < α := zero_lt_one.trans hα1
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hlog_pow : Real.log (α ^ α) = Real.log (N : ℝ) := by
        rw [Real.log_rpow hα_pos, hlog_eq]
      calc α ^ α = Real.exp (Real.log (α ^ α)) := (Real.exp_log (Real.rpow_pos_of_pos hα_pos α)).symm
        _ = Real.exp (Real.log (N : ℝ)) := by rw [hlog_pow]
        _ = (N : ℝ) := Real.exp_log hN_pos
    · norm_num
  refine ⟨δ, hδ_pos, fun Q hQ0 hQD hQH α hα_root hα1 hpow_ne => ?_⟩
  have hv_bd : ∀ i : Fin (D + 1), (Q.coeff i.1 + (H₀ : ℤ)).toNat < 2 * H₀ + 1 := by
    intro i
    have hcoeff_abs : (Q.coeff i.1).natAbs ≤ H₀ :=
      (PiTower.Round8BivariateGelfondResultant.natAbs_coeff_le_polyNorm Q i.1).trans hQH
    have hlow : -(H₀ : ℤ) ≤ Q.coeff i.1 := by
      have := neg_abs_le (Q.coeff i.1)
      have h1 : |Q.coeff i.1| ≤ (H₀ : ℤ) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast hcoeff_abs
      linarith
    have hhi : Q.coeff i.1 ≤ (H₀ : ℤ) := by
      have := le_abs_self (Q.coeff i.1)
      have h1 : |Q.coeff i.1| ≤ (H₀ : ℤ) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast hcoeff_abs
      linarith
    omega
  let v : Fin (D + 1) → Fin (2 * H₀ + 1) := fun i =>
    ⟨(Q.coeff i.1 + (H₀ : ℤ)).toNat, hv_bd i⟩
  have hdec : decodePoly v = Q := by
    ext m
    dsimp only [decodePoly]
    rw [coeff_sum_int]
    have hmon : ∀ i : Fin (D + 1),
        (Polynomial.monomial i.1 (((v i).1 : ℤ) - (H₀ : ℤ))).coeff m =
          if i.1 = m then Q.coeff i.1 else 0 := by
      intro i
      by_cases him : i.1 = m
      · have hmon_eq : (Polynomial.monomial i.1 (((v i).1 : ℤ) - (H₀ : ℤ))).coeff m =
            (((v i).1 : ℤ) - (H₀ : ℤ)) := by
          simp [Polynomial.coeff_monomial, him]
        rw [hmon_eq]
        simp only [him, ↓reduceIte]
        have hcoeff_abs : (Q.coeff i.1).natAbs ≤ H₀ :=
          (PiTower.Round8BivariateGelfondResultant.natAbs_coeff_le_polyNorm Q i.1).trans hQH
        have hnn : 0 ≤ Q.coeff i.1 + (H₀ : ℤ) := by
          have := neg_abs_le (Q.coeff i.1)
          have h1 : |Q.coeff i.1| ≤ (H₀ : ℤ) := by
            rw [← Int.natCast_natAbs]
            exact_mod_cast hcoeff_abs
          linarith
        have hto : (((Q.coeff i.1 + (H₀ : ℤ)).toNat : ℤ)) = Q.coeff i.1 + (H₀ : ℤ) :=
          Int.toNat_of_nonneg hnn
        dsimp only [v]
        rw [← him]
        omega
      · simp [Polynomial.coeff_monomial, him]
    simp_rw [hmon]
    by_cases hm : m < D + 1
    · rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp
      · intro i _ him
        have hne : i.1 ≠ m := fun h => him (Fin.ext h)
        simp [hne]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    · have hlt : Q.natDegree < m := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : i.1 ≠ m := fun h => hm (h ▸ i.2)
      simp [hne]
  have hQR_ne : Q.map (Int.castRingHom ℝ) ≠ 0 := by
    intro h0
    apply hQ0
    ext m
    have := congrArg (fun p : Polynomial ℝ => p.coeff m) h0
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast, Int.cast_eq_zero] at this
    exact this
  have hQR_root : (Q.map (Int.castRingHom ℝ)).IsRoot α := by
    rw [Polynomial.IsRoot, ← Polynomial.eval₂_eq_eval_map]
    simpa [Polynomial.aeval_def] using hα_root
  have hα_mem_small : α ∈ smallRoots := by
    rw [Finset.mem_biUnion]
    refine ⟨v, Finset.mem_univ v, ?_⟩
    rw [hdec, Multiset.mem_toFinset, Polynomial.mem_roots hQR_ne]
    exact hQR_root
  have hα_mem_valid : α ∈ validRoots := Finset.mem_filter.mpr ⟨hα_mem_small, hα1, hpow_ne⟩
  have hne : validRoots.Nonempty := ⟨α, hα_mem_valid⟩
  dsimp only [δ]
  simp only [hne, ↓reduceDIte]
  exact Finset.inf'_le (fun α => |α * Real.log α - Real.log (N : ℝ)|) hα_mem_valid

/-- **Unconditional Effective Algebraic Two-Logarithm Cubic Lower Bound (`∀ N ≥ 2`, `∀ D ≥ 1`):**
For every `N ≥ 2` and `D ≥ 1`, there exists `C > 0` such that for every irreducible `Q : ℤ[X]`
with `1 ≤ Q.natDegree ≤ D`, `H = max 2 (polyNorm Q)`, and every real root `α` of `Q` with
`1 < α ≤ N + 1` and `α ^ α ≠ N`,
`Real.exp (-C * (Real.log H) ^ 3) ≤ |α * Real.log α - Real.log N|`. -/
theorem exists_alg_two_log_cubic_bound_of_deg {N D : ℕ} (hN : 2 ≤ N) (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Q : Polynomial ℤ), Irreducible (Q.map (Int.castRingHom ℚ)) →
        1 ≤ Q.natDegree → Q.natDegree ≤ D →
        ∀ (α : ℝ), Polynomial.aeval α Q = 0 → 1 < α → α ≤ (N : ℝ) + 1 →
          α ^ α ≠ (N : ℝ) →
          let H : ℕ := max 2 (PiTower.Round8BivariateGelfondResultant.polyNorm Q)
          Real.exp (-C * (Real.log (H : ℝ)) ^ 3) ≤ |α * Real.log α - Real.log (N : ℝ)| := by
  let K_N : ℕ := max 4 (Nat.log 2 (N + 1) + 1)
  have hKN4 : 4 ≤ K_N := le_max_left _ _
  have hN1_pow : N + 1 ≤ 2 ^ K_N := by
    have h1 : N + 1 < 2 ^ (Nat.log 2 (N + 1) + 1) :=
      Nat.lt_pow_succ_log_self (by decide) (N + 1)
    exact h1.le.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  let B₀ : ℕ := algB0 D K_N
  let H₀ : ℕ := 2 ^ B₀
  obtain ⟨C₁, hC₁_pos, hLMN⟩ := exists_hasTwoLogCubicBound N hN
  obtain ⟨δ, hδ_pos, hsmall⟩ := exists_alg_two_log_small_gap hN hD H₀
  let C_deg1 : ℝ := 8 * C₁ + 8
  let C_small : ℝ := max 1 (8 * max 0 (-Real.log δ))
  let C_large : ℝ := (1024 * algBase_S D * algBase_aT D K_N : ℝ)
  let C : ℝ := max C_deg1 (max C_small C_large)
  have hC_deg1_pos : 0 < C_deg1 := by dsimp only [C_deg1]; linarith
  have hC_pos : 0 < C := lt_of_lt_of_le hC_deg1_pos (le_max_left _ _)
  refine ⟨C, hC_pos, fun Q hQ_irr hQ_deg1 hQ_degD α hα_root hα1 hα_le hpow_ne => ?_⟩
  intro H
  have hH2 : 2 ≤ H := le_max_left _ _
  have hQ_H : PiTower.Round8BivariateGelfondResultant.polyNorm Q ≤ H := le_max_right _ _
  have hQ0 : Q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hQ_deg1
    omega
  have hH_ge2_R : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH2
  have hlogH_ge : (1 / 2 : ℝ) ≤ Real.log (H : ℝ) := by
    calc (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      _ ≤ Real.log (H : ℝ) := Real.log_le_log (by norm_num) hH_ge2_R
  have hlogH_pos : 0 < Real.log (H : ℝ) := by linarith
  by_cases hdeg1 : Q.natDegree = 1
  · have hQ_sum : Q = ∑ m ∈ Finset.range (1 + 1), Polynomial.C (Q.coeff m) * Polynomial.X ^ m :=
      poly_eq_sum_range_of_natDegree_le_R Q hdeg1.le
    have hQ_lin : Q = Polynomial.C (Q.coeff 0) + Polynomial.C (Q.coeff 1) * Polynomial.X := by
      calc Q = ∑ m ∈ Finset.range (1 + 1), Polynomial.C (Q.coeff m) * Polynomial.X ^ m := hQ_sum
        _ = Polynomial.C (Q.coeff 0) * Polynomial.X ^ 0 +
              Polynomial.C (Q.coeff 1) * Polynomial.X ^ 1 := by
            rw [Finset.sum_range_succ, Finset.sum_range_one]
        _ = Polynomial.C (Q.coeff 0) + Polynomial.C (Q.coeff 1) * Polynomial.X := by
            rw [pow_zero, mul_one, pow_one]
    have hev_lin : (Q.coeff 0 : ℝ) + (Q.coeff 1 : ℝ) * α = 0 := by
      have h1 := hα_root
      conv_lhs at h1 => rw [hQ_lin]
      simpa using h1
    have hmul_eq : (Q.coeff 1 : ℝ) * α = -(Q.coeff 0 : ℝ) := by linarith
    let a : ℕ := (Q.coeff 0).natAbs
    let b : ℕ := (Q.coeff 1).natAbs
    have hb_ne0 : Q.coeff 1 ≠ 0 := by
      have hlc := Polynomial.leadingCoeff_ne_zero.mpr hQ0
      rwa [Polynomial.leadingCoeff, hdeg1] at hlc
    have hb1 : 1 ≤ b := Int.natAbs_pos.mpr hb_ne0
    have hba_eq : (b : ℝ) * α = (a : ℝ) := by
      have habs := congrArg abs hmul_eq
      rw [abs_mul, abs_neg, abs_of_pos (zero_lt_one.trans hα1)] at habs
      have ha_abs : |(Q.coeff 0 : ℝ)| = (a : ℝ) := by
        dsimp only [a]
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have hb_abs : |(Q.coeff 1 : ℝ)| = (b : ℝ) := by
        dsimp only [b]
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rwa [hb_abs, ha_abs] at habs
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
    have hα_eq : α = (a : ℝ) / (b : ℝ) := (eq_div_iff hb_pos.ne').mpr (by linarith)
    let a' : ℕ := 2 * a
    let b' : ℕ := 2 * b
    have hb'2 : 2 ≤ b' := by dsimp only [b']; omega
    have hba'_R : (b : ℝ) < (a : ℝ) := by nlinarith
    have hba' : b < a := by exact_mod_cast hba'_R
    have hb'a' : b' < a' := by dsimp only [a', b']; omega
    have ha_le_R : (a : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * (b : ℝ) := by
      push_cast
      nlinarith
    have ha_le_N : a ≤ (N + 1) * b := by exact_mod_cast ha_le_R
    have ha'_le : a' ≤ (N + 1) * b' := by dsimp only [a', b']; nlinarith
    have hα_eq' : (a' : ℝ) / (b' : ℝ) = α := by
      dsimp only [a', b']
      push_cast
      rw [hα_eq]
      field_simp
    have hpow_ne_Z : (a' : ℤ) ^ a' ≠ (N : ℤ) ^ b' * (b' : ℤ) ^ a' := by
      intro heq
      apply hpow_ne
      have heq_R : (a' : ℝ) ^ a' = (N : ℝ) ^ b' * (b' : ℝ) ^ a' := by exact_mod_cast heq
      have hα_pos : 0 < α := zero_lt_one.trans hα1
      have hb'_ne_R : (b' : ℝ) ≠ 0 := by
        exact_mod_cast (show b' ≠ 0 by omega)
      have hpow_b' : (α ^ α) ^ b' = (N : ℝ) ^ b' := by
        calc (α ^ α) ^ b' = α ^ (α * (b' : ℝ)) := by
              rw [← Real.rpow_natCast (α ^ α) b', ← Real.rpow_mul hα_pos.le]
          _ = α ^ (a' : ℝ) := by
              congr 1
              rw [← hα_eq']
              field_simp [hb'_ne_R]
          _ = ((a' : ℝ) / (b' : ℝ)) ^ a' := by rw [Real.rpow_natCast, hα_eq']
          _ = (a' : ℝ) ^ a' / (b' : ℝ) ^ a' := div_pow _ _ _
          _ = ((N : ℝ) ^ b' * (b' : ℝ) ^ a') / (b' : ℝ) ^ a' := by rw [heq_R]
          _ = (N : ℝ) ^ b' := mul_div_cancel_right₀ _ (pow_ne_zero a' hb'_ne_R)
      exact (pow_left_inj₀ (Real.rpow_pos_of_pos hα_pos α).le
        (by exact_mod_cast (by omega : 0 ≤ N)) (by omega : b' ≠ 0)).mp hpow_b'
    have hLMN_b' := hLMN a' b' hb'2 hb'a' ha'_le hpow_ne_Z
    have hb'_pos : (0 : ℝ) < (b' : ℝ) := by exact_mod_cast (by omega : 0 < b')
    have hform_eq :
        |(a' : ℝ) * Real.log ((a' : ℝ) / (b' : ℝ)) - (b' : ℝ) * Real.log (N : ℝ)| =
          (b' : ℝ) * |α * Real.log α - Real.log (N : ℝ)| := by
      have h1 : (a' : ℝ) * Real.log ((a' : ℝ) / (b' : ℝ)) - (b' : ℝ) * Real.log (N : ℝ) =
          (b' : ℝ) * (α * Real.log α - Real.log (N : ℝ)) := by
        rw [hα_eq']
        have hmul_a' : (a' : ℝ) = (b' : ℝ) * α := by
          rw [← hα_eq']
          field_simp [hb'_pos.ne']
        rw [hmul_a']
        ring
      rw [h1, abs_mul, abs_of_pos hb'_pos]
    rw [hform_eq] at hLMN_b'
    have hb_le_H : b ≤ H :=
      (PiTower.Round8BivariateGelfondResultant.natAbs_coeff_le_polyNorm Q 1).trans hQ_H
    have hb'_le_H2 : b' ≤ H ^ 2 := by
      dsimp only [b']
      nlinarith
    have hlogb'_le : Real.log (b' : ℝ) ≤ 2 * Real.log (H : ℝ) := by
      have hb'_le_R : (b' : ℝ) ≤ (H : ℝ) ^ 2 := by exact_mod_cast hb'_le_H2
      calc Real.log (b' : ℝ) ≤ Real.log ((H : ℝ) ^ 2) := Real.log_le_log hb'_pos hb'_le_R
        _ = 2 * Real.log (H : ℝ) := by rw [Real.log_pow]; norm_num
    have hlogb'_nn : 0 ≤ Real.log (b' : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b'))
    have hexp_b' : Real.exp (-C * (Real.log (H : ℝ)) ^ 3) * (b' : ℝ) ≤
        Real.exp (-C₁ * (Real.log (b' : ℝ)) ^ 3) := by
      have hrew : Real.exp (-C * (Real.log (H : ℝ)) ^ 3) * (b' : ℝ) =
          Real.exp (-C * (Real.log (H : ℝ)) ^ 3 + Real.log (b' : ℝ)) := by
        rw [Real.exp_add, Real.exp_log hb'_pos]
      rw [hrew, Real.exp_le_exp]
      have hcub_b' : (Real.log (b' : ℝ)) ^ 3 ≤ 8 * (Real.log (H : ℝ)) ^ 3 := by
        calc (Real.log (b' : ℝ)) ^ 3 ≤ (2 * Real.log (H : ℝ)) ^ 3 :=
              pow_le_pow_left₀ hlogb'_nn hlogb'_le 3
          _ = 8 * (Real.log (H : ℝ)) ^ 3 := by ring
      have h18 : (1 / 8 : ℝ) ≤ (Real.log (H : ℝ)) ^ 3 := by
        have h := pow_le_pow_left₀ (by norm_num) hlogH_ge 3
        norm_num at h
        exact h
      have hlogb'_cub : Real.log (b' : ℝ) ≤ 8 * (Real.log (H : ℝ)) ^ 3 := by
        have h1 : Real.log (b' : ℝ) ≤ 2 * Real.log (H : ℝ) := hlogb'_le
        have h2 : 2 * Real.log (H : ℝ) ≤ 8 * (Real.log (H : ℝ)) ^ 3 := by
          have hsq : (1 / 4 : ℝ) ≤ (Real.log (H : ℝ)) ^ 2 := by
            have h := pow_le_pow_left₀ (by norm_num) hlogH_ge 2
            norm_num at h
            exact h
          nlinarith
        exact h1.trans h2
      have hC_ge : C_deg1 ≤ C := le_max_left _ _
      have hC_mul : (8 * C₁ + 8) * (Real.log (H : ℝ)) ^ 3 ≤ C * (Real.log (H : ℝ)) ^ 3 := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hlogH_pos.le 3)
        exact hC_ge
      nlinarith
    have hmul_le : Real.exp (-C * (Real.log (H : ℝ)) ^ 3) * (b' : ℝ) ≤
        |α * Real.log α - Real.log (N : ℝ)| * (b' : ℝ) := by
      calc Real.exp (-C * (Real.log (H : ℝ)) ^ 3) * (b' : ℝ)
          ≤ Real.exp (-C₁ * (Real.log (b' : ℝ)) ^ 3) := hexp_b'
        _ ≤ (b' : ℝ) * |α * Real.log α - Real.log (N : ℝ)| := hLMN_b'
        _ = |α * Real.log α - Real.log (N : ℝ)| * (b' : ℝ) := mul_comm _ _
    exact le_of_mul_le_mul_right hmul_le hb'_pos
  · have hQ_deg2 : 2 ≤ Q.natDegree := by omega
    by_cases hH_small : H ≤ H₀
    · have hgap := hsmall Q hQ0 hQ_degD (hQ_H.trans hH_small) α hα_root hα1 hpow_ne
      have hexp_le : Real.exp (-C * (Real.log (H : ℝ)) ^ 3) ≤ δ := by
        have hδ_eq : δ = Real.exp (Real.log δ) := (Real.exp_log hδ_pos).symm
        rw [hδ_eq, Real.exp_le_exp]
        have h18 : (1 / 8 : ℝ) ≤ (Real.log (H : ℝ)) ^ 3 := by
          have h := pow_le_pow_left₀ (by norm_num) hlogH_ge 3
          norm_num at h
          exact h
        have hC_ge : C_small ≤ C := (le_max_left _ _).trans (le_max_right _ _)
        have hC_small_pos : 0 < C_small := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
        have hlog_neg : -Real.log δ ≤ C_small * (1 / 8 : ℝ) := by
          have h1 : -Real.log δ ≤ max 0 (-Real.log δ) := le_max_right _ _
          have h2 : 8 * max 0 (-Real.log δ) ≤ C_small := le_max_right _ _
          linarith
        have h1 : C_small * (1 / 8 : ℝ) ≤ C_small * (Real.log (H : ℝ)) ^ 3 :=
          mul_le_mul_of_nonneg_left h18 hC_small_pos.le
        have h2 : C_small * (Real.log (H : ℝ)) ^ 3 ≤ C * (Real.log (H : ℝ)) ^ 3 :=
          mul_le_mul_of_nonneg_right hC_ge (pow_nonneg hlogH_pos.le 3)
        linarith
      exact hexp_le.trans hgap
    · have hH_gt : H₀ < H := not_le.mp hH_small
      let B : ℕ := Nat.log 2 H + 1
      have hH_pos : 0 < H := by omega
      have hH_lt_B : H < 2 ^ B := Nat.lt_pow_succ_log_self (by decide) H
      have hB_lo : 2 ^ (B - 1) ≤ H := Nat.pow_log_le_self 2 hH_pos.ne'
      have hB₀_lt_B : B₀ < B := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hH_gt.trans hH_lt_B)
      have hB₀_le_B : B₀ ≤ B := hB₀_lt_B.le
      have hB20 : 20 ≤ B := le_trans (le_max_left 20 _) hB₀_le_B
      have hH1 : 1 ≤ H := by omega
      have hlarge := two_log_alg_large_irred hN hD hKN4 hB₀_le_B hQ_irr hQ_deg2 hQ_degD hα_root
        hα1 hα_le hN1_pow hQ_H hH1 hH_lt_B.le
      have hB_le_log : (B : ℝ) ≤ 4 * Real.log (H : ℝ) := by
        have hlog2_half : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hpow_R : ((2 ^ (B - 1) : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast hB_lo
        have hlog_pow : ((B - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (H : ℝ) := by
          calc ((B - 1 : ℕ) : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (B - 1)) :=
                (Real.log_pow 2 (B - 1)).symm
            _ = Real.log ((2 ^ (B - 1) : ℕ) : ℝ) := by push_cast; rfl
            _ ≤ Real.log (H : ℝ) := Real.log_le_log (by positivity) hpow_R
        have hBm1_le : ((B - 1 : ℕ) : ℝ) ≤ 2 * Real.log (H : ℝ) := by
          have h1 : ((B - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ≤ ((B - 1 : ℕ) : ℝ) * Real.log 2 :=
            mul_le_mul_of_nonneg_left hlog2_half (Nat.cast_nonneg _)
          linarith
        have hB_le_2 : (B : ℝ) ≤ 2 * ((B - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show B ≤ 2 * (B - 1) by omega)
        linarith
      have hlog2_lt1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      let E : ℕ := 16 * (algBase_S D * B) * (algBase_aT D K_N * B * B)
      have hexp_eq : (1 / 2 : ℝ) ^ E = Real.exp (-((E : ℝ) * Real.log 2)) := by
        have hhalf : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
          rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
        rw [hhalf, ← Real.exp_nat_mul]
        congr 1; ring
      have hexp_arg : (E : ℝ) * Real.log 2 ≤ C * (Real.log (H : ℝ)) ^ 3 := by
        have hE_R : (E : ℝ) = 16 * (algBase_S D : ℝ) * (algBase_aT D K_N : ℝ) * (B : ℝ) ^ 3 := by
          dsimp only [E]; push_cast; ring
        have hC_ge : C_large ≤ C := (le_max_right _ _).trans (le_max_right _ _)
        calc (E : ℝ) * Real.log 2 ≤ (E : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left hlog2_lt1 (Nat.cast_nonneg _)
          _ = 16 * (algBase_S D : ℝ) * (algBase_aT D K_N : ℝ) * (B : ℝ) ^ 3 := by rw [mul_one, hE_R]
          _ ≤ 16 * (algBase_S D : ℝ) * (algBase_aT D K_N : ℝ) * (4 * Real.log (H : ℝ)) ^ 3 := by
              gcongr
          _ = C_large * (Real.log (H : ℝ)) ^ 3 := by
              dsimp only [C_large]; ring
          _ ≤ C * (Real.log (H : ℝ)) ^ 3 :=
              mul_le_mul_of_nonneg_right hC_ge (pow_nonneg hlogH_pos.le 3)
      have hexp_bd : Real.exp (-C * (Real.log (H : ℝ)) ^ 3) ≤ (1 / 2 : ℝ) ^ E := by
        rw [hexp_eq, Real.exp_le_exp]
        linarith
      exact hexp_bd.trans hlarge

/-- **Unconditional Effective Algebraic Two-Logarithm Lower Bound (`∀ N ≥ 2`, `∀ D ≥ 1`):**
Matches the `(log H)^3 * log(log H + 2)` effective threshold across all primitive irreducible
`Q : ℤ[X]` with `1 ≤ Q.natDegree ≤ D`. -/
theorem exists_alg_two_log_bound_of_deg {N D : ℕ} (hN : 2 ≤ N) (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Q : Polynomial ℤ), Q.IsPrimitive → Irreducible (Q.map (Int.castRingHom ℚ)) →
        1 ≤ Q.natDegree → Q.natDegree ≤ D →
        ∀ (α : ℝ), Polynomial.aeval α Q = 0 → 1 < α → α ≤ (N : ℝ) + 1 →
          α ^ α ≠ (N : ℝ) →
          let H : ℕ := max 2 (PiTower.Round8BivariateGelfondResultant.polyNorm Q)
          Real.exp (-C * (Real.log (H : ℝ)) ^ 3 * Real.log (Real.log (H : ℝ) + 2)) ≤
            |α * Real.log α - Real.log (N : ℝ)| := by
  obtain ⟨C₀, hC₀_pos, hbd⟩ := exists_alg_two_log_cubic_bound_of_deg hN hD
  refine ⟨2 * C₀, by linarith, fun Q _hQ_prim hQ_irr hQ_deg1 hQ_degD α hα_root hα1 hα_le hpow_ne => ?_⟩
  intro H
  have hH2 : 2 ≤ H := le_max_left _ _
  have hlogH_nn : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ H))
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log (Real.log (H : ℝ) + 2) := by
    calc (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      _ ≤ Real.log (Real.log (H : ℝ) + 2) := Real.log_le_log (by norm_num) (by linarith)
  have harg : -C₀ * (Real.log (H : ℝ)) ^ 3 ≥
      -(2 * C₀) * (Real.log (H : ℝ)) ^ 3 * Real.log (Real.log (H : ℝ) + 2) := by
    have h1 : (1 / 2 : ℝ) * (2 * C₀ * (Real.log (H : ℝ)) ^ 3) ≤
        Real.log (Real.log (H : ℝ) + 2) * (2 * C₀ * (Real.log (H : ℝ)) ^ 3) :=
      mul_le_mul_of_nonneg_right hlog2_ge (by positivity)
    linarith
  have hexp : Real.exp (-(2 * C₀) * (Real.log (H : ℝ)) ^ 3 * Real.log (Real.log (H : ℝ) + 2)) ≤
      Real.exp (-C₀ * (Real.log (H : ℝ)) ^ 3) := Real.exp_le_exp.mpr harg
  exact hexp.trans (hbd Q hQ_irr hQ_deg1 hQ_degD α hα_root hα1 hα_le hpow_ne)

private theorem exists_irreducible_factor_root_prim {n : ℕ} :
    ∀ (P₀ : Polynomial ℤ), P₀.natDegree = n → P₀.IsPrimitive → 1 ≤ P₀.natDegree →
      ∀ {α : ℝ}, Polynomial.aeval α P₀ = 0 →
        ∃ Q : Polynomial ℤ, Q.IsPrimitive ∧ Irreducible (Q.map (Int.castRingHom ℚ)) ∧
          1 ≤ Q.natDegree ∧ Q ∣ P₀ ∧ Polynomial.aeval α Q = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P₀ hn hP₀_prim hP₀_deg α hα
    obtain ⟨Q, B, e, hQ_prim, hQ_irr, hQ_deg1, he1, hB_prim, hPB, _⟩ :=
      PiTower.SylvesterResultantAndGelfond.exists_primitive_irreducible_primary_split hP₀_prim hP₀_deg
    have hsplit : Polynomial.aeval α (Q ^ e) = 0 ∨ Polynomial.aeval α B = 0 := by
      have hev := congrArg (Polynomial.aeval α) hPB
      rw [hα, map_mul] at hev
      exact mul_eq_zero.mp hev.symm
    rcases hsplit with hQe | hB0
    · have hQ0 : Polynomial.aeval α Q = 0 := by
        rw [map_pow] at hQe
        by_contra hne
        exact (pow_ne_zero e hne) hQe
      exact ⟨Q, hQ_prim, hQ_irr, hQ_deg1, dvd_trans (dvd_pow_self Q (by omega)) ⟨B, hPB⟩, hQ0⟩
    · have hB_deg1 : 1 ≤ B.natDegree := by
        by_contra hB0_deg
        have hBz : B.natDegree = 0 := by omega
        obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hBz
        have hBc : (c : ℝ) = 0 := by
          have := hB0
          rw [← hc, Polynomial.aeval_C] at this
          simpa using this
        have hc0 : c = 0 := by exact_mod_cast hBc
        have hB_zero : B = 0 := by rw [← hc, hc0, map_zero]
        exact hB_prim.ne_zero hB_zero
      have hdeg_sum : P₀.natDegree = e * Q.natDegree + B.natDegree := by
        rw [hPB, Polynomial.natDegree_mul (pow_ne_zero e hQ_prim.ne_zero) hB_prim.ne_zero,
          Polynomial.natDegree_pow]
      have hB_lt : B.natDegree < n := by
        have h1 : 1 ≤ e * Q.natDegree := Nat.mul_pos he1 hQ_deg1
        omega
      obtain ⟨Q', hQ'_prim, hQ'_irr, hQ'_deg1, hQ'_dvd, hαQ'⟩ :=
        ih B.natDegree hB_lt B rfl hB_prim hB_deg1 hB0
      exact ⟨Q', hQ'_prim, hQ'_irr, hQ'_deg1,
        dvd_trans hQ'_dvd ⟨Q ^ e, by rw [hPB, mul_comm]⟩, hαQ'⟩

private theorem exists_irreducible_factor_root {P : Polynomial ℤ} (hP : P ≠ 0)
    (hP_deg : 1 ≤ P.natDegree) {α : ℝ} (hα : Polynomial.aeval α P = 0) :
    ∃ Q : Polynomial ℤ, Q.IsPrimitive ∧ Irreducible (Q.map (Int.castRingHom ℚ)) ∧
      1 ≤ Q.natDegree ∧ Q ∣ P ∧ Polynomial.aeval α Q = 0 := by
  let P₀ := P.primPart
  have hP₀_prim : P₀.IsPrimitive := P.isPrimitive_primPart
  have hP₀_dvd : P₀ ∣ P := P.primPart_dvd
  have hP_eq : Polynomial.C P.content * P₀ = P := P.eq_C_content_mul_primPart.symm
  have hc_ne : P.content ≠ 0 := (Polynomial.content_eq_zero_iff.not).mpr hP
  have hP₀_deg : P₀.natDegree = P.natDegree := by
    have h1 := congrArg Polynomial.natDegree hP_eq
    rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hc_ne) hP₀_prim.ne_zero,
      Polynomial.natDegree_C, zero_add] at h1
    exact h1
  have hα₀ : Polynomial.aeval α P₀ = 0 := by
    have h1 : Polynomial.aeval α (Polynomial.C P.content * P₀) = 0 := by
      rw [hP_eq, hα]
    rw [map_mul, Polynomial.aeval_C] at h1
    change ((P.content : ℤ) : ℝ) * Polynomial.aeval α P₀ = 0 at h1
    have hc_R : ((P.content : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc_ne
    exact (mul_eq_zero.mp h1).resolve_left hc_R
  obtain ⟨Q, hQ_prim, hQ_irr, hQ_deg1, hQ_dvd, hαQ⟩ :=
    exists_irreducible_factor_root_prim P₀ rfl hP₀_prim (by omega) hα₀
  exact ⟨Q, hQ_prim, hQ_irr, hQ_deg1, hQ_dvd.trans hP₀_dvd, hαQ⟩

private theorem polyNorm_le_polyL2Int (Q : Polynomial ℤ) :
    (PiTower.Round8BivariateGelfondResultant.polyNorm Q : ℝ) ≤
      PiTower.SylvesterResultantAndGelfond.polyL2Int Q := by
  rw [← PiTower.Round8BivariateGelfondResultant.polySupNormInt_eq_polyNorm Q]
  unfold PiTower.SylvesterResultantAndGelfond.polySupNormInt
    PiTower.SylvesterResultantAndGelfond.polyL2Int
    PiTower.SylvesterResultantAndGelfond.polyL2
  let QC : Polynomial ℂ := Q.map (Int.castRingHom ℂ)
  obtain ⟨k, hk⟩ := QC.exists_eq_supNorm
  change QC.supNorm ≤ Real.sqrt (PiTower.SylvesterResultantAndGelfond.polyL2Sq QC Q.natDegree)
  rw [hk]
  by_cases hk_le : k ≤ Q.natDegree
  · have hmem : k ∈ Finset.range (Q.natDegree + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le)
    have hsq : ‖QC.coeff k‖ ^ 2 ≤ PiTower.SylvesterResultantAndGelfond.polyL2Sq QC Q.natDegree := by
      unfold PiTower.SylvesterResultantAndGelfond.polyL2Sq
      exact Finset.single_le_sum (f := fun j => ‖QC.coeff j‖ ^ 2) (fun _ _ => sq_nonneg _) hmem
    have hsq' := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _)] at hsq'
  · have hQC_deg : QC.natDegree ≤ Q.natDegree := Polynomial.natDegree_map_le
    have hcoeff0 : QC.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hcoeff0, norm_zero]
    exact Real.sqrt_nonneg _

private theorem log_max_two_polyNorm_le_of_dvd {Q P : Polynomial ℤ}
    (hP0 : P ≠ 0) (hQ0 : Q ≠ 0) (hdvd : Q ∣ P) {D : ℕ} (hPD : P.natDegree ≤ D) :
    Real.log ((max 2 (PiTower.Round8BivariateGelfondResultant.polyNorm Q) : ℕ) : ℝ) ≤
      (3 * (D : ℝ) + 2) *
        Real.log ((PiTower.Round8BivariateGelfondResultant.polyNorm P : ℝ) + 2) := by
  have hQ_pos_nat : 1 ≤ PiTower.Round8BivariateGelfondResultant.polyNorm Q :=
    PiTower.Round8BivariateGelfondResultant.one_le_polyNorm_of_ne_zero hQ0
  have hQ_pos : (0 : ℝ) < (PiTower.Round8BivariateGelfondResultant.polyNorm Q : ℝ) := by
    exact_mod_cast hQ_pos_nat
  have hP_pos : 0 < PiTower.SylvesterResultantAndGelfond.polySupNormInt P :=
    lt_of_lt_of_le one_pos
      (PiTower.SylvesterResultantAndGelfond.one_le_polySupNormInt_of_ne_zero hP0)
  have hL2_le : (PiTower.Round8BivariateGelfondResultant.polyNorm Q : ℝ) ≤
      Real.exp ((3 / 2 : ℝ) * PiTower.SylvesterResultantAndGelfond.polyNaiveSizeInt P) := by
    calc (PiTower.Round8BivariateGelfondResultant.polyNorm Q : ℝ)
        ≤ PiTower.SylvesterResultantAndGelfond.polyL2Int Q := polyNorm_le_polyL2Int Q
      _ ≤ Real.exp (PiTower.SylvesterResultantAndGelfond.polySizeInt Q) :=
          PiTower.SylvesterResultantAndGelfond.polyL2Int_le_exp_polySizeInt hQ0
      _ ≤ Real.exp (PiTower.SylvesterResultantAndGelfond.polySizeInt P) :=
          Real.exp_le_exp.mpr (PiTower.SylvesterResultantAndGelfond.polySizeInt_le_of_dvd hP0 hdvd)
      _ ≤ Real.exp ((3 / 2 : ℝ) * PiTower.SylvesterResultantAndGelfond.polyNaiveSizeInt P) :=
          Real.exp_le_exp.mpr
            (PiTower.SylvesterResultantAndGelfond.polySizeInt_le_three_halves_polyNaiveSizeInt hP0)
  have hlogQ_le : Real.log (PiTower.Round8BivariateGelfondResultant.polyNorm Q : ℝ) ≤
      (3 / 2 : ℝ) *
        ((D : ℝ) + Real.log ((PiTower.Round8BivariateGelfondResultant.polyNorm P : ℝ) + 2)) := by
    have h1 : Real.log (PiTower.Round8BivariateGelfondResultant.polyNorm Q : ℝ) ≤
        (3 / 2 : ℝ) * PiTower.SylvesterResultantAndGelfond.polyNaiveSizeInt P := by
      calc Real.log (PiTower.Round8BivariateGelfondResultant.polyNorm Q : ℝ)
          ≤ Real.log (Real.exp ((3 / 2 : ℝ) *
              PiTower.SylvesterResultantAndGelfond.polyNaiveSizeInt P)) :=
            Real.log_le_log hQ_pos hL2_le
        _ = (3 / 2 : ℝ) * PiTower.SylvesterResultantAndGelfond.polyNaiveSizeInt P := Real.log_exp _
    have h2 : PiTower.SylvesterResultantAndGelfond.polyNaiveSizeInt P ≤
        (D : ℝ) + Real.log ((PiTower.Round8BivariateGelfondResultant.polyNorm P : ℝ) + 2) := by
      unfold PiTower.SylvesterResultantAndGelfond.polyNaiveSizeInt
      rw [PiTower.Round8BivariateGelfondResultant.polySupNormInt_eq_polyNorm P]
      have hdeg_R : (P.natDegree : ℝ) ≤ (D : ℝ) := by exact_mod_cast hPD
      have hlog_R : Real.log (PiTower.Round8BivariateGelfondResultant.polyNorm P : ℝ) ≤
          Real.log ((PiTower.Round8BivariateGelfondResultant.polyNorm P : ℝ) + 2) := by
        rw [← PiTower.Round8BivariateGelfondResultant.polySupNormInt_eq_polyNorm P]
        refine Real.log_le_log hP_pos ?_
        rw [PiTower.Round8BivariateGelfondResultant.polySupNormInt_eq_polyNorm P]
        linarith
      linarith
    nlinarith
  have hlogP_ge : (1 / 2 : ℝ) ≤
      Real.log ((PiTower.Round8BivariateGelfondResultant.polyNorm P : ℝ) + 2) := by
    have h2_le_P : (2 : ℝ) ≤ (PiTower.Round8BivariateGelfondResultant.polyNorm P : ℝ) + 2 := by
      linarith [Nat.cast_nonneg (α := ℝ) (PiTower.Round8BivariateGelfondResultant.polyNorm P)]
    calc (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      _ ≤ Real.log ((PiTower.Round8BivariateGelfondResultant.polyNorm P : ℝ) + 2) :=
          Real.log_le_log (by norm_num) h2_le_P
  have hlogP_nn : 0 ≤ Real.log ((PiTower.Round8BivariateGelfondResultant.polyNorm P : ℝ) + 2) := by
    linarith
  by_cases hQ2 : PiTower.Round8BivariateGelfondResultant.polyNorm Q ≤ 2
  · have hmax : max 2 (PiTower.Round8BivariateGelfondResultant.polyNorm Q) = 2 := max_eq_left hQ2
    rw [hmax]
    push_cast
    have h2_le : Real.log 2 ≤ Real.log ((PiTower.Round8BivariateGelfondResultant.polyNorm P : ℝ) + 2) := by
      have h2_le_P : (2 : ℝ) ≤ (PiTower.Round8BivariateGelfondResultant.polyNorm P : ℝ) + 2 := by
        linarith [Nat.cast_nonneg (α := ℝ) (PiTower.Round8BivariateGelfondResultant.polyNorm P)]
      exact Real.log_le_log (by norm_num) h2_le_P
    have hD_nn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
    nlinarith
  · have hQ_gt2 : 2 < PiTower.Round8BivariateGelfondResultant.polyNorm Q := not_le.mp hQ2
    have hmax : max 2 (PiTower.Round8BivariateGelfondResultant.polyNorm Q) =
        PiTower.Round8BivariateGelfondResultant.polyNorm Q := max_eq_right hQ_gt2.le
    rw [hmax]
    have hD_le : (D : ℝ) ≤ 2 * (D : ℝ) *
        Real.log ((PiTower.Round8BivariateGelfondResultant.polyNorm P : ℝ) + 2) := by
      have := mul_le_mul_of_nonneg_left hlogP_ge (by positivity : 0 ≤ 2 * (D : ℝ))
      linarith
    have hcalc : (3 / 2 : ℝ) *
        ((D : ℝ) + Real.log ((PiTower.Round8BivariateGelfondResultant.polyNorm P : ℝ) + 2)) ≤
        (3 * (D : ℝ) + 2) *
          Real.log ((PiTower.Round8BivariateGelfondResultant.polyNorm P : ℝ) + 2) := by
      nlinarith
    exact hlogQ_le.trans hcalc

/-- **Unconditional Effective Fixed-Degree Algebraic Super-Liouville Exclusion (Cubic Form, `∀ N ≥ 2`, `∀ D ≥ 1`):**
For every `N ≥ 2` with `¬ ∃ k ≥ 2, k ^ k = N` and every `D ≥ 1`, there exists `C > 0` such that
for every nonzero `P : ℤ[X]` with `1 ≤ P.natDegree ≤ D` and every real root `α` of `P`,
`Real.exp (-C * (Real.log (polyNorm P + 2)) ^ 3) ≤ |superRoot2 N - α|`. -/
theorem unconditional_sN_alg_cubic_super_liouville_exclusion {N D : ℕ} (hN : 2 ≤ N)
    (hno : ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ k = N) (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : Polynomial ℤ), P ≠ 0 → 1 ≤ P.natDegree → P.natDegree ≤ D →
        ∀ (α : ℝ), Polynomial.aeval α P = 0 →
          Real.exp (-C * (Real.log ((PiTower.Round8BivariateGelfondResultant.polyNorm P : ℝ) + 2)) ^ 3) ≤
            |superRoot2 N - α| := by
  obtain ⟨C₀, hC₀_pos, h2log⟩ := exists_alg_two_log_cubic_bound_of_deg hN hD
  let x : ℝ := superRoot2 N
  have hx_gt : (3 / 2 : ℝ) < x := three_halves_lt_superRoot2 hN
  have hx_lt_N : x < (N : ℝ) := superRoot2_lt_self hN
  have hx_spec := superRoot2_spec hN
  let c₂ : ℝ := Real.log (x + 1) + 1
  have hlog_x1_nn : 0 ≤ Real.log (x + 1) := Real.log_nonneg (by linarith)
  have hc2_ge1 : 1 ≤ c₂ := by dsimp only [c₂]; linarith
  have hc2_pos : 0 < c₂ := by linarith
  have hlog_c2_nn : 0 ≤ Real.log c₂ := Real.log_nonneg hc2_ge1
  let K_fac : ℝ := 3 * (D : ℝ) + 2
  have hK_pos : 0 < K_fac := by dsimp only [K_fac]; positivity
  let C : ℝ := C₀ * K_fac ^ 3 + 8 * Real.log c₂ + 8
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos, fun P hP0 hP_deg1 hPD α hα => ?_⟩
  let L_P : ℝ := Real.log ((PiTower.Round8BivariateGelfondResultant.polyNorm P : ℝ) + 2)
  have hLP_ge : (1 / 2 : ℝ) ≤ L_P := by
    have h2_le_P : (2 : ℝ) ≤ (PiTower.Round8BivariateGelfondResultant.polyNorm P : ℝ) + 2 := by
      linarith [Nat.cast_nonneg (α := ℝ) (PiTower.Round8BivariateGelfondResultant.polyNorm P)]
    dsimp only [L_P]
    calc (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      _ ≤ Real.log ((PiTower.Round8BivariateGelfondResultant.polyNorm P : ℝ) + 2) :=
          Real.log_le_log (by norm_num) h2_le_P
  have hLP3_ge : (1 / 8 : ℝ) ≤ L_P ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num) hLP_ge 3
    norm_num at h
    exact h
  have hexp_half : Real.exp (-C * L_P ^ 3) ≤ 1 / 2 := by
    have hC_ge8 : 8 ≤ C := by dsimp only [C]; nlinarith [pow_pos hK_pos 3]
    have harg_le : -C * L_P ^ 3 ≤ -1 := by nlinarith
    have hexp1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
      have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) h2_le_e
    exact (Real.exp_le_exp.mpr harg_le).trans hexp1
  by_cases hα_le1 : α ≤ 1
  · have hdiff : 1 / 2 < |x - α| := by
      have h1 : 1 / 2 < x - α := by linarith
      exact h1.trans_le (le_abs_self _)
    exact hexp_half.trans hdiff.le
  · have hα1 : 1 < α := not_le.mp hα_le1
    by_cases hα_gt : x + 1 < α
    · have hdiff : 1 < |x - α| := by
        rw [abs_sub_comm]
        exact (by linarith : 1 < α - x).trans_le (le_abs_self _)
      linarith
    · have hα_le_x1 : α ≤ x + 1 := not_lt.mp hα_gt
      have hα_le_N1 : α ≤ (N : ℝ) + 1 := by linarith
      have hα_alg : IsAlgebraic ℚ α := ⟨P.map (Int.castRingHom ℚ), by
        intro h0
        apply hP0
        ext m
        have := congrArg (fun p : Polynomial ℚ => p.coeff m) h0
        simp only [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast, Int.cast_eq_zero] at this
        exact this,
        by simpa [aeval_map_intCast_rat] using hα⟩
      have htr_x : Transcendental ℚ x := (transcendental_superRoot2_iff hN).mpr hno
      have hpow_ne : α ^ α ≠ (N : ℝ) := by
        intro hpow
        have heq_x : α = x := superRoot2_unique hN hα1 hpow
        rw [heq_x] at hα_alg
        exact htr_x hα_alg
      obtain ⟨Q, _hQ_prim, hQ_irr, hQ_deg1, hQ_dvd, hαQ⟩ :=
        exists_irreducible_factor_root hP0 hP_deg1 hα
      have hQ0 : Q ≠ 0 := by
        intro h0
        rw [h0, Polynomial.natDegree_zero] at hQ_deg1
        omega
      have hQD : Q.natDegree ≤ D := (Polynomial.natDegree_le_of_dvd hQ_dvd hP0).trans hPD
      have h2log_Q := h2log Q hQ_irr hQ_deg1 hQD α hαQ hα1 hα_le_N1 hpow_ne
      dsimp only at h2log_Q
      have hlogN_eq : Real.log (N : ℝ) = x * Real.log x := by
        rw [← hx_spec.2, Real.log_rpow (by linarith)]
      have hmvt := (abs_self_mul_log_sub_bounds hx_spec.1.le (by linarith) hα1.le hα_le_x1).2
      rw [hlogN_eq] at h2log_Q
      have habs_sub : |α * Real.log α - x * Real.log x| ≤ c₂ * |x - α| := hmvt
      have hdiv_c2 : Real.exp (-C₀ * (Real.log ((max 2 (PiTower.Round8BivariateGelfondResultant.polyNorm Q) : ℕ) : ℝ)) ^ 3) / c₂ ≤
          |x - α| := by
        rw [div_le_iff₀ hc2_pos]
        exact (h2log_Q.trans habs_sub).trans (by rw [mul_comm])
      have hlogQ_le := log_max_two_polyNorm_le_of_dvd hP0 hQ0 hQ_dvd hPD
      have hlogQ_nn : 0 ≤ Real.log ((max 2 (PiTower.Round8BivariateGelfondResultant.polyNorm Q) : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ max 2
          (PiTower.Round8BivariateGelfondResultant.polyNorm Q) by omega))
      have hcub_le :
          (Real.log ((max 2 (PiTower.Round8BivariateGelfondResultant.polyNorm Q) : ℕ) : ℝ)) ^ 3 ≤
            (K_fac * L_P) ^ 3 :=
        pow_le_pow_left₀ hlogQ_nn hlogQ_le 3
      have hdiv_eq :
          Real.exp (-C₀ * (Real.log ((max 2 (PiTower.Round8BivariateGelfondResultant.polyNorm Q) : ℕ) : ℝ)) ^ 3) / c₂ =
            Real.exp (-C₀ * (Real.log ((max 2 (PiTower.Round8BivariateGelfondResultant.polyNorm Q) : ℕ) : ℝ)) ^ 3 -
              Real.log c₂) := by
        rw [Real.exp_sub, Real.exp_log hc2_pos]
      have hexp_le : Real.exp (-C * L_P ^ 3) ≤
          Real.exp (-C₀ * (Real.log ((max 2 (PiTower.Round8BivariateGelfondResultant.polyNorm Q) : ℕ) : ℝ)) ^ 3) / c₂ := by
        rw [hdiv_eq, Real.exp_le_exp]
        have h1 : C₀ * (Real.log ((max 2 (PiTower.Round8BivariateGelfondResultant.polyNorm Q) : ℕ) : ℝ)) ^ 3 ≤
            C₀ * K_fac ^ 3 * L_P ^ 3 := by
          calc C₀ * (Real.log ((max 2 (PiTower.Round8BivariateGelfondResultant.polyNorm Q) : ℕ) : ℝ)) ^ 3
              ≤ C₀ * (K_fac * L_P) ^ 3 := mul_le_mul_of_nonneg_left hcub_le hC₀_pos.le
            _ = C₀ * K_fac ^ 3 * L_P ^ 3 := by ring
        have h2 : Real.log c₂ ≤ 8 * Real.log c₂ * L_P ^ 3 := by nlinarith
        dsimp only [C]
        nlinarith [pow_pos (by linarith : 0 < L_P) 3]
      exact hexp_le.trans hdiv_c2

/-- **Unconditional Effective Fixed-Degree Algebraic Super-Liouville Exclusion (`∀ N ≥ 2`, `∀ D ≥ 1`):**
For every `N ≥ 2` with `¬ ∃ k ≥ 2, k ^ k = N` and every `D ≥ 1`, there exists `C > 0` such that
for every nonzero `P : ℤ[X]` with `1 ≤ P.natDegree ≤ D` and every real root `α` of `P`,
`Real.exp (-C * (Real.log (polyNorm P + 2)) ^ 3 * Real.log (Real.log (polyNorm P + 2) + 2)) ≤ |superRoot2 N - α|`. -/
theorem unconditional_sN_alg_super_liouville_exclusion {N D : ℕ} (hN : 2 ≤ N)
    (hno : ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ k = N) (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : Polynomial ℤ), P ≠ 0 → 1 ≤ P.natDegree → P.natDegree ≤ D →
        ∀ (α : ℝ), Polynomial.aeval α P = 0 →
          Real.exp (-C * (Real.log ((PiTower.Round8BivariateGelfondResultant.polyNorm P : ℝ) + 2)) ^ 3 *
              Real.log (Real.log ((PiTower.Round8BivariateGelfondResultant.polyNorm P : ℝ) + 2) + 2)) ≤
            |superRoot2 N - α| := by
  obtain ⟨C₀, hC₀_pos, hbd⟩ := unconditional_sN_alg_cubic_super_liouville_exclusion hN hno hD
  refine ⟨2 * C₀, by linarith, fun P hP0 hP_deg1 hPD α hα => ?_⟩
  let L_P : ℝ := Real.log ((PiTower.Round8BivariateGelfondResultant.polyNorm P : ℝ) + 2)
  have h2_le_P : (2 : ℝ) ≤ (PiTower.Round8BivariateGelfondResultant.polyNorm P : ℝ) + 2 := by
    linarith [Nat.cast_nonneg (α := ℝ) (PiTower.Round8BivariateGelfondResultant.polyNorm P)]
  have hLP_nn : 0 ≤ L_P := Real.log_nonneg (by linarith)
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log (L_P + 2) := by
    calc (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      _ ≤ Real.log (L_P + 2) := Real.log_le_log (by norm_num) (by linarith)
  have harg : -C₀ * L_P ^ 3 ≥ -(2 * C₀) * L_P ^ 3 * Real.log (L_P + 2) := by
    have h1 : (1 / 2 : ℝ) * (2 * C₀ * L_P ^ 3) ≤ Real.log (L_P + 2) * (2 * C₀ * L_P ^ 3) :=
      mul_le_mul_of_nonneg_right hlog2_ge (by positivity)
    linarith
  have hexp : Real.exp (-(2 * C₀) * L_P ^ 3 * Real.log (L_P + 2)) ≤ Real.exp (-C₀ * L_P ^ 3) :=
    Real.exp_le_exp.mpr harg
  exact hexp.trans (hbd P hP0 hP_deg1 hPD α hα)

private theorem no_selfPow_two : ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ k = 2 := by
  rintro ⟨k, hk2, hkk⟩
  have hk4 : 4 ≤ k ^ k :=
    calc 4 = 2 ^ 2 := by decide
      _ ≤ k ^ 2 := Nat.pow_le_pow_left hk2 2
      _ ≤ k ^ k := Nat.pow_le_pow_right (by omega) hk2
  omega

/-- Specialization of `unconditional_sN_alg_cubic_super_liouville_exclusion` to `s_2` (`N = 2`, `∀ D ≥ 1`). -/
theorem unconditional_s2_alg_cubic_super_liouville_exclusion {D : ℕ} (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : Polynomial ℤ), P ≠ 0 → 1 ≤ P.natDegree → P.natDegree ≤ D →
        ∀ (α : ℝ), Polynomial.aeval α P = 0 →
          Real.exp (-C * (Real.log ((PiTower.Round8BivariateGelfondResultant.polyNorm P : ℝ) + 2)) ^ 3) ≤
            |superRoot2 2 - α| :=
  unconditional_sN_alg_cubic_super_liouville_exclusion (N := 2) (by decide) no_selfPow_two hD

/-- Specialization of `unconditional_sN_alg_super_liouville_exclusion` to `s_2` (`N = 2`, `∀ D ≥ 1`). -/
theorem unconditional_s2_alg_super_liouville_exclusion {D : ℕ} (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : Polynomial ℤ), P ≠ 0 → 1 ≤ P.natDegree → P.natDegree ≤ D →
        ∀ (α : ℝ), Polynomial.aeval α P = 0 →
          Real.exp (-C * (Real.log ((PiTower.Round8BivariateGelfondResultant.polyNorm P : ℝ) + 2)) ^ 3 *
              Real.log (Real.log ((PiTower.Round8BivariateGelfondResultant.polyNorm P : ℝ) + 2) + 2)) ≤
            |superRoot2 2 - α| :=
  unconditional_sN_alg_super_liouville_exclusion (N := 2) (by decide) no_selfPow_two hD

/-- Quadratic algebraic super-Liouville exclusion for `s_2` (`D = 2`). -/
theorem unconditional_s2_quad_super_liouville_exclusion :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : Polynomial ℤ), P ≠ 0 → 1 ≤ P.natDegree → P.natDegree ≤ 2 →
        ∀ (α : ℝ), Polynomial.aeval α P = 0 →
          Real.exp (-C * (Real.log ((PiTower.Round8BivariateGelfondResultant.polyNorm P : ℝ) + 2)) ^ 3 *
              Real.log (Real.log ((PiTower.Round8BivariateGelfondResultant.polyNorm P : ℝ) + 2) + 2)) ≤
            |superRoot2 2 - α| :=
  unconditional_s2_alg_super_liouville_exclusion (D := 2) (by decide)

/-! ## Part 3: Mandatory O3 Controls -/

/-- **O3 Control 1 (`N = 4` exact integer root `superRoot2 4 = 2`):**
At `N = 4`, `superRoot2 4 = 2` is a root of `P = X - 2` (`deg P = 1`), so `|superRoot2 4 - 2| = 0`
violates the effective algebraic super-Liouville lower bound for every `C : ℝ`, confirming that
`¬ ∃ k ≥ 2, k ^ k = N` is essential. -/
theorem o3_superRoot2_four_fails_alg_bound :
    let P : Polynomial ℤ := Polynomial.X - Polynomial.C 2
    P ≠ 0 ∧ P.natDegree = 1 ∧ Polynomial.aeval (2 : ℝ) P = 0 ∧
      superRoot2 4 = 2 ∧ |superRoot2 4 - 2| = 0 ∧
      ∀ C : ℝ, |superRoot2 4 - 2| <
        Real.exp (-C * (Real.log ((PiTower.Round8BivariateGelfondResultant.polyNorm P : ℝ) + 2)) ^ 3 *
          Real.log (Real.log ((PiTower.Round8BivariateGelfondResultant.polyNorm P : ℝ) + 2) + 2)) := by
  intro P
  have hP0 : P ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : Polynomial ℤ => p.coeff 1) h0
    simp [P] at hc
  have hPdeg : P.natDegree = 1 := Polynomial.natDegree_X_sub_C (2 : ℤ)
  have hPaev : Polynomial.aeval (2 : ℝ) P = 0 := by
    dsimp only [P]
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, eq_intCast]
    norm_num
  have hs4 : superRoot2 4 = 2 :=
    PiTower.Round8EffectiveTwoLogAndS2SuperLiouville.o3_superRoot2_four_eq_two
  have hdiff0 : |superRoot2 4 - 2| = 0 := by
    rw [hs4]
    norm_num
  refine ⟨hP0, hPdeg, hPaev, hs4, hdiff0, fun C => ?_⟩
  rw [hdiff0]
  exact Real.exp_pos _

/-- **O3 Control 2 (`N = 16` height-3 exact witness `superRoot 3 16 = 2 = 16^{1/4}`):**
At `N = 16 = 2^(2^2)`, `superRoot 3 16 = 2 = 16 ^ (1/4)`, confirming that `¬ ∃ k ≥ 2, k^(k^k) = N`
is necessary in `height3_superRoot_ne_rat_pow_self`. -/
theorem o3_height3_sixteen_witness :
    superRoot 3 16 = 2 ∧
      superRoot 3 16 = (16 : ℝ) ^ ((1 : ℝ) / (4 : ℝ)) ∧
      2 ^ (2 ^ 2) = 16 := by
  have h316 : superRoot 3 16 = 2 := o3_superRoot_three_sixteen_eq_two.1
  have h16 : (16 : ℝ) ^ ((1 : ℝ) / (4 : ℝ)) = 2 := by
    have hpow : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
    rw [hpow, ← Real.rpow_mul (by norm_num)]
    norm_num
  refine ⟨h316, ?_, by decide⟩
  rw [h316, h16]

/-- **O3 Control 3 (Irrational quadratic root `√2` has injective `(i, j) ↦ i + j * α`, vs rational `3/2` collision):**
Illustrates why `d ≥ 2` irreducible algebraic numbers automatically satisfy `weight_inj_of_irrational`,
whereas rational `3/2` has `3 + 0 * (3/2) = 0 + 2 * (3/2)`. -/
theorem o3_quad_root_alpha_irrational_eigenvalues_injective :
    (Irrational (Real.sqrt 2) ∧
      Polynomial.aeval (Real.sqrt 2) (Polynomial.X ^ 2 - Polynomial.C 2 : Polynomial ℤ) = 0 ∧
      Function.Injective (fun p : ℕ × ℕ => (p.1 : ℝ) + (p.2 : ℝ) * Real.sqrt 2)) ∧
    ¬ Function.Injective (fun p : ℕ × ℕ => (p.1 : ℝ) + (p.2 : ℝ) * (3 / 2 : ℝ)) := by
  refine ⟨⟨irrational_sqrt_two, ?_, ?_⟩, ?_⟩
  · rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, eq_intCast,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  · rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
    have h := weight_inj_of_irrational irrational_sqrt_two heq
    exact Prod.ext h.1 h.2
  · intro hinj
    have hEq : ((3, 0) : ℕ × ℕ) = (0, 2) := hinj (by norm_num)
    simp at hEq

end PiTower.Staging.W12B1S2AlgebraicAndU2Exclusions
