import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import PiTower.Verified.BarrierSchanuelDefectAndEulerGs
import PiTower.Verified.Defs
import PiTower.Verified.GelfondSchneider
import PiTower.Verified.GelfondSchneiderCorollaries
import PiTower.Verified.MinimalHypotheses
import PiTower.Verified.MoonshotFourExpAndTowerReductions
import PiTower.Verified.MoonshotRationalTowerGaloisAndBounds
import PiTower.Verified.MoonshotSuperRootDichotomyAndBounds
import PiTower.Verified.MoonshotTrillionDenomAndSuperExpRationals

/-!
# Round 8 Wave 1 (`w1_b1_t2_backward_lean`): Sharpened Subspace-Schanuel and Non-Schanuel Backward Reductions for `Irrational (superRoot4 2)`

Target: `t_2 ∉ ℚ`, equivalently `Irrational (superRoot4 2)` or
`∀ r : ℚ, 0 < r → r.den ≠ 1 → PiTower.tetration (r : ℝ) 4 ≠ 2`.

All conditional assumptions enter strictly as explicit `Prop` parameters.
-/

namespace PiTower.Staging.W1B1T2Backward

open scoped Cardinal Polynomial
open PiTower.MoonshotSuperRootDichotomyAndBounds
open PiTower.MoonshotFourExpAndTowerReductions

/-! ## Section 1: Canonical Equivalences & Two-Trillion Farey Window Localization -/

/-- A rational number `r` has denominator `≠ 1` if and only if it is not an integer. -/
theorem rat_den_ne_one_iff_not_int (r : ℚ) :
    r.den ≠ 1 ↔ ¬ ∃ m : ℤ, r = (m : ℚ) := by
  constructor
  · rintro hne ⟨m, rfl⟩
    exact hne (Rat.den_intCast m)
  · intro hno h1
    apply hno
    refine ⟨r.num, ?_⟩
    have hmul := Rat.mul_den_eq_num r
    rw [h1, Nat.cast_one, mul_one] at hmul
    exact hmul

/-- Agreement between `MoonshotSuperRootDichotomyAndBounds.superRoot4 2` and
`MoonshotRationalTowerGaloisAndBounds.superRoot4 2`. -/
theorem superRoot4_dichotomy_eq_galois :
    superRoot4 2 = PiTower.MoonshotRationalTowerGaloisAndBounds.superRoot4 2 := by
  obtain ⟨ht1, hteq⟩ := superRoot4_spec (y := 2) (by norm_num)
  have h5_eq : ∀ (x : ℝ) (n : ℕ), PiTower.FrozenRound5.tetration x n = PiTower.tetration x n := by
    intro x n
    induction n with
    | zero => rfl
    | succ n ih => simp [PiTower.FrozenRound5.tetration, PiTower.tetration, ih]
  have hteq5 : PiTower.FrozenRound5.tetration (superRoot4 2) 4 = ((2 : ℕ) : ℝ) := by
    rw [h5_eq]
    simpa using hteq
  exact (PiTower.MoonshotRationalTowerGaloisAndBounds.superRoot_eq_of_tetration_eq
    (h := 4) (by decide) ht1.le hteq5).symm

/-- Exact equivalence between `Irrational (superRoot4 2)` and height-4 exclusion of `2`
for all positive non-integer rationals. -/
theorem irrational_superRoot4_two_iff_tet4_ne_two :
    Irrational (superRoot4 2) ↔
      ∀ r : ℚ, 0 < r → r.den ≠ 1 → PiTower.tetration (r : ℝ) 4 ≠ 2 := by
  obtain ⟨ht1, hteq⟩ := superRoot4_spec (y := 2) (by norm_num)
  constructor
  · intro hirr r hr0 hden heq
    have hr1 : (1 : ℝ) < (r : ℝ) := by
      by_contra hle1
      push Not at hle1
      have hr0_R : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr0
      have h2_le : PiTower.tetration (r : ℝ) 2 ≤ 1 := by
        rw [PiTower.tetration_two]
        exact Real.rpow_le_one hr0_R.le hle1 hr0_R.le
      have h3_le : PiTower.tetration (r : ℝ) 3 ≤ 1 := by
        rw [PiTower.tetration_succ]
        exact Real.rpow_le_one hr0_R.le hle1 (PiTower.tetration_nonneg hr0_R 2)
      have h4_le : PiTower.tetration (r : ℝ) 4 ≤ 1 := by
        rw [PiTower.tetration_succ]
        exact Real.rpow_le_one hr0_R.le hle1 (PiTower.tetration_nonneg hr0_R 3)
      linarith
    have hrt : (r : ℝ) = superRoot4 2 := superRoot4_unique (by norm_num) hr1 heq
    exact hirr ⟨r, hrt⟩
  · rintro hall ⟨r, hrt⟩
    have hr1_R : (1 : ℝ) < (r : ℝ) := by rw [hrt]; exact ht1
    have hr0 : (0 : ℚ) < r := by exact_mod_cast (lt_trans zero_lt_one hr1_R)
    have hlt2_R : (r : ℝ) < 2 := by
      rw [hrt]
      exact lt_trans superRoot4_two_bounds.2 (by norm_num)
    have hr1 : (1 : ℚ) < r := by exact_mod_cast hr1_R
    have hlt2 : r < 2 := by exact_mod_cast hlt2_R
    have hden : r.den ≠ 1 := by
      rw [rat_den_ne_one_iff_not_int]
      rintro ⟨m, rfl⟩
      have hm1 : (1 : ℤ) < m := by exact_mod_cast hr1
      have hm2 : m < 2 := by exact_mod_cast hlt2
      omega
    exact hall r hr0 hden (by rw [hrt]; exact hteq)

/-- Predicate isolating the certified two-trillion Farey window around `superRoot4 2` from
`MoonshotTrillionDenomAndSuperExpRationals`. Every rational candidate for `superRoot4 2` must lie
in this open interval and have denominator `≥ 2,406,306,770,200`. -/
def InTrillionFareyWindow (r : ℚ) : Prop :=
  (1747377566824 : ℚ) / 1207919145973 < r ∧
    r < (1733589253813 : ℚ) / 1198387624227 ∧
    2406306770200 ≤ r.den

/-- Every rational in `InTrillionFareyWindow` automatically satisfies `1 < r < 3/2` and `r.den ≠ 1`. -/
theorem inTrillionFareyWindow_props {r : ℚ} (hw : InTrillionFareyWindow r) :
    1 < r ∧ r < 3 / 2 ∧ r.den ≠ 1 := by
  rcases hw with ⟨hlo, hhi, hden⟩
  refine ⟨by linarith, by linarith, by omega⟩

/-- Exact localization of `Irrational (superRoot4 2)` to `InTrillionFareyWindow`. -/
theorem irrational_superRoot4_two_iff_trillion_window :
    Irrational (superRoot4 2) ↔
      ∀ r : ℚ, InTrillionFareyWindow r → PiTower.tetration (r : ℝ) 4 ≠ 2 := by
  obtain ⟨ht1, hteq⟩ := superRoot4_spec (y := 2) (by norm_num)
  constructor
  · intro hirr r hw
    obtain ⟨hr1, _, hden⟩ := inTrillionFareyWindow_props hw
    exact irrational_superRoot4_two_iff_tet4_ne_two.mp hirr r (lt_trans zero_lt_one hr1) hden
  · rintro hwin ⟨r, hrt⟩
    obtain ⟨hlo_R, hhi_R⟩ :=
      PiTower.MoonshotTrillionDenomAndSuperExpRationals.superRoot4_two_farey_bounds_trillion
    rw [← hrt] at hlo_R hhi_R
    have hlo : (1747377566824 : ℚ) / 1207919145973 < r := by
      have h : (((1747377566824 : ℚ) / 1207919145973 : ℚ) : ℝ) < (r : ℝ) := by
        push_cast; exact hlo_R
      exact_mod_cast h
    have hhi : r < (1733589253813 : ℚ) / 1198387624227 := by
      have h : (r : ℝ) < (((1733589253813 : ℚ) / 1198387624227 : ℚ) : ℝ) := by
        push_cast; exact hhi_R
      exact_mod_cast h
    have hden_gt : ¬ r.den ≤ 2406306770199 := fun hle =>
      PiTower.MoonshotTrillionDenomAndSuperExpRationals.superRoot4_two_ne_rat_den_le_2406306770199
        r hle hrt.symm
    exact hwin r ⟨hlo, hhi, by omega⟩ (by rw [hrt]; exact hteq)

/-! ## Section 2: Unconditional Multiplicative Independence & Transcendence of `log r / log 2` -/

/-- For any rational `r > 1` with `r.den ≠ 1`, `r` and `2` are multiplicatively independent in `ℚ`. -/
theorem rat_zpow_eq_two_zpow_imp_zero {r : ℚ} (hr : 1 < r) (hden : r.den ≠ 1)
    {m n : ℤ} (h : r ^ m = (2 : ℚ) ^ n) : m = 0 ∧ n = 0 := by
  have hpow_pos : ∀ (k : ℕ) (n' : ℤ), 1 ≤ k → r ^ k ≠ (2 : ℚ) ^ n' := by
    intro k n' hk heq
    have hrk_gt1 : (1 : ℚ) < r ^ k := one_lt_pow₀ hr (by omega)
    have h2n_gt1 : (1 : ℚ) < (2 : ℚ) ^ n' := by rwa [← heq]
    have hn'_pos : 0 < n' := by
      by_contra hle
      push Not at hle
      have hle1 : (2 : ℚ) ^ n' ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) hle
      linarith
    have h2_int : (2 : ℚ) ^ n' = (((2 ^ n'.toNat : ℕ) : ℤ) : ℚ) := by
      have hn'_eq : n' = (n'.toNat : ℤ) := (Int.toNat_of_nonneg hn'_pos.le).symm
      nth_rw 1 [hn'_eq]
      rw [zpow_natCast]
      push_cast; rfl
    have hden_one : (r ^ k).den = 1 := by
      rw [heq, h2_int, Rat.den_intCast]
    have hden_pow : (r ^ k).den = r.den ^ k := Rat.den_pow r k
    rw [hden_pow] at hden_one
    have hge2 : 2 ≤ r.den := by
      have hp := r.pos
      omega
    have hpow_ge2 : 2 ≤ r.den ^ k := le_trans hge2 (Nat.le_self_pow (by omega) _)
    omega
  rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
  · exfalso
    have hinv : r ^ (-m).toNat = (2 : ℚ) ^ (-n) := by
      rw [← zpow_natCast r (-m).toNat, Int.toNat_of_nonneg (by omega), zpow_neg, zpow_neg, h]
    exact hpow_pos (-m).toNat (-n) (by omega) hinv
  · simp only [zpow_zero] at h
    refine ⟨rfl, ?_⟩
    by_contra hn0
    rcases lt_or_gt_of_ne hn0 with hn_neg | hn_pos
    · have hlt : (2 : ℚ) ^ n < 1 := zpow_lt_one_of_neg₀ (by norm_num) hn_neg
      linarith
    · have hgt : (1 : ℚ) < (2 : ℚ) ^ n := one_lt_zpow₀ (by norm_num) hn_pos
      linarith
  · exfalso
    have hnat : r ^ m.toNat = (2 : ℚ) ^ n := by
      rw [← zpow_natCast r m.toNat, Int.toNat_of_nonneg hm_pos.le]
      exact h
    exact hpow_pos m.toNat n (by omega) hnat

/-- Unconditional irrationality of `log r / log 2` for every non-integer rational `r > 1`. -/
theorem irrational_log_rat_div_log_two {r : ℚ} (hr : 1 < r) (hden : r.den ≠ 1) :
    Irrational (Real.log (r : ℝ) / Real.log 2) := by
  rintro ⟨q, hq⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr_pos_R : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (lt_trans zero_lt_one hr)
  have heq1 : (q.den : ℝ) * Real.log (r : ℝ) = (q.num : ℝ) * Real.log 2 := by
    have h1 : Real.log (r : ℝ) = (q : ℝ) * Real.log 2 :=
      (div_eq_iff hlog2_pos.ne').mp hq.symm
    have h2 : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by exact_mod_cast Rat.den_mul_eq_num q
    calc (q.den : ℝ) * Real.log (r : ℝ)
        = (q.den : ℝ) * ((q : ℝ) * Real.log 2) := by rw [h1]
      _ = ((q.den : ℝ) * (q : ℝ)) * Real.log 2 := by ring
      _ = (q.num : ℝ) * Real.log 2 := by rw [h2]
  have hexp : ((r : ℝ) ^ (q.den : ℤ)) = (2 : ℝ) ^ q.num := by
    have h := congrArg Real.exp heq1
    have hl : Real.exp ((q.den : ℝ) * Real.log (r : ℝ)) = (r : ℝ) ^ (q.den : ℤ) := by
      rw [zpow_natCast, ← Real.rpow_natCast, Real.rpow_def_of_pos hr_pos_R, mul_comm]
    have hr' : Real.exp ((q.num : ℝ) * Real.log 2) = (2 : ℝ) ^ q.num := by
      rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    rwa [hl, hr'] at h
  have hrat : r ^ (q.den : ℤ) = (2 : ℚ) ^ q.num := by
    have hexpQ : ((r ^ (q.den : ℤ) : ℚ) : ℝ) = (((2 : ℚ) ^ q.num : ℚ) : ℝ) := by
      push_cast; exact hexp
    exact_mod_cast hexpQ
  have hm0 := (rat_zpow_eq_two_zpow_imp_zero hr hden hrat).1
  exact absurd (Int.ofNat_eq_zero.mp hm0) q.den_ne_zero

/-- Unconditional transcendence of `log r / log 2` for every non-integer rational `r > 1`
(via Gelfond–Schneider applied to `2 ^ (log r / log 2) = r`). -/
theorem transcendental_log_rat_div_log_two {r : ℚ} (hr : 1 < r) (hden : r.den ≠ 1) :
    Transcendental ℚ (Real.log (r : ℝ) / Real.log 2) := by
  intro halg
  have hirr := irrational_log_rat_div_log_two hr hden
  have h2_alg : IsAlgebraic ℚ (2 : ℝ) := by
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ))
  have hgs := PiTower.gelfond_schneider_real 2 (Real.log (r : ℝ) / Real.log 2)
    (by norm_num) (by norm_num) h2_alg halg hirr
  have hr_pos_R : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (lt_trans zero_lt_one hr)
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hrpow : (2 : ℝ) ^ (Real.log (r : ℝ) / Real.log 2) = (r : ℝ) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_div_cancel₀ _ hlog2_ne,
      Real.exp_log hr_pos_R]
  rw [hrpow] at hgs
  exact hgs (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) r))

/-- Unconditional `ℚ`-linear independence of `![log 2, log r, (r^r) * log r]` for every rational
`r > 1` with `r.den ≠ 1`. -/
theorem linIndep_log_two_log_rat_rpow_mul_log {r : ℚ} (hr : 1 < r) (hden : r.den ≠ 1) :
    LinearIndependent ℚ ![Real.log 2, Real.log (r : ℝ), ((r : ℝ) ^ (r : ℝ)) * Real.log (r : ℝ)] := by
  have hr_pos : (0 : ℚ) < r := lt_trans zero_lt_one hr
  have hr1_R : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr_pos_R : (0 : ℝ) < (r : ℝ) := lt_trans zero_lt_one hr1_R
  have hlogr_pos : 0 < Real.log (r : ℝ) := Real.log_pos hr1_R
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnonint : ¬ ∃ m : ℤ, r = (m : ℚ) := (rat_den_ne_one_iff_not_int r).mp hden
  have hrr_alg : IsAlgebraic ℚ ((r : ℝ) ^ (r : ℝ)) :=
    PiTower.GelfondSchneiderCorollaries.isAlgebraic_rat_rpow_self hr_pos
  have hrr_irr : Irrational ((r : ℝ) ^ (r : ℝ)) :=
    PiTower.GelfondSchneiderCorollaries.t1_1a r hr_pos hnonint
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : (g 0 : ℝ) * Real.log 2 + (g 1 : ℝ) * Real.log (r : ℝ) +
      (g 2 : ℝ) * (((r : ℝ) ^ (r : ℝ)) * Real.log (r : ℝ)) = 0 := by
    simpa [Fin.sum_univ_three, Rat.smul_def, add_assoc] using hg
  by_cases hg2 : g 2 = 0
  · rw [hg2, Rat.cast_zero, zero_mul, add_zero] at hsum
    have hg1 : g 1 = 0 := by
      by_contra h1
      apply irrational_log_rat_div_log_two hr hden
      refine ⟨-(g 0 / g 1), ?_⟩
      have h1R : (g 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr h1
      push_cast
      field_simp [h1R, hlog2_pos.ne']
      linarith
    have hg0 : g 0 = 0 := by
      rw [hg1, Rat.cast_zero, zero_mul, add_zero] at hsum
      exact Rat.cast_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_right hlog2_pos.ne')
    intro i; fin_cases i
    · exact hg0
    · exact hg1
    · exact hg2
  · exfalso
    have hg2R : (g 2 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hg2
    by_cases hg0 : g 0 = 0
    · rw [hg0, Rat.cast_zero, zero_mul, zero_add] at hsum
      have hfac : ((g 1 : ℝ) + (g 2 : ℝ) * ((r : ℝ) ^ (r : ℝ))) * Real.log (r : ℝ) = 0 := by
        linarith
      have hlin := (mul_eq_zero.mp hfac).resolve_right hlogr_pos.ne'
      apply hrr_irr
      refine ⟨-(g 1 / g 2), ?_⟩
      push_cast; field_simp [hg2R]; linarith
    · have hg0R : (g 0 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hg0
      let β : ℝ := -(((g 1 : ℝ) + (g 2 : ℝ) * ((r : ℝ) ^ (r : ℝ))) / (g 0 : ℝ))
      have hβ_alg : IsAlgebraic ℚ β := by
        have ha0 : IsAlgebraic ℚ (g 0 : ℝ) := by
          simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (g 0))
        have ha1 : IsAlgebraic ℚ (g 1 : ℝ) := by
          simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (g 1))
        have ha2 : IsAlgebraic ℚ (g 2 : ℝ) := by
          simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (g 2))
        exact ((ha1.add (ha2.mul hrr_alg)).mul ha0.inv).neg
      have hβ_irr : Irrational β := by
        rintro ⟨q, hq⟩
        apply hrr_irr
        refine ⟨(-(q * g 0) - g 1) / g 2, ?_⟩
        dsimp only [β] at hq
        push_cast
        field_simp [hg0R, hg2R] at hq ⊢
        linarith
      have hr_alg : IsAlgebraic ℚ (r : ℝ) := by
        simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) r)
      have hgs := PiTower.gelfond_schneider_real (r : ℝ) β hr_pos_R hr1_R.ne' hr_alg hβ_alg hβ_irr
      have hrpow_eq : (r : ℝ) ^ β = 2 := by
        have hexp_arg : Real.log (r : ℝ) * β = Real.log 2 := by
          dsimp only [β]
          field_simp [hg0R]
          linarith
        rw [Real.rpow_def_of_pos hr_pos_R, hexp_arg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      rw [hrpow_eq] at hgs
      exact hgs (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ)))

/-- O3 negative control at `r = 2` (`r.den = 1`): `![log 2, log 2, 4 * log 2]` is `ℚ`-linearly
dependent, confirming `r.den ≠ 1` is required in `linIndep_log_two_log_rat_rpow_mul_log`. -/
theorem o3_not_linIndep_log_two_at_two :
    ¬ LinearIndependent ℚ ![Real.log 2, Real.log (2 : ℝ), ((2 : ℝ) ^ (2 : ℝ)) * Real.log (2 : ℝ)] := by
  intro hli
  have hrel : ∑ i : Fin 3, (![(1 : ℚ), -1, 0] i) •
      (![Real.log 2, Real.log (2 : ℝ), ((2 : ℝ) ^ (2 : ℝ)) * Real.log (2 : ℝ)] i) = 0 := by
    simp [Fin.sum_univ_three]
  have h0 := Fintype.linearIndependent_iff.mp hli ![(1 : ℚ), -1, 0] hrel 0
  norm_num at h0

/-! ## Section 3: Goal 1 — Single-Subspace Real Schanuel Reductions Without Linear-Independence Side Hypotheses -/

/-- Real exponential graph `V ∪ exp(V)` of a `ℚ`-subspace `V ≤ ℝ`. -/
noncomputable def realExpGraphSet (V : Submodule ℚ ℝ) : Set ℝ :=
  (V : Set ℝ) ∪ (Real.exp '' (V : Set ℝ))

/-- Subspace-form real Schanuel predimension inequality on a single `ℚ`-subspace `V ≤ ℝ`, stated
with zero linear-independence side hypotheses. -/
def RealSubspaceSchanuelAt (V : Submodule ℚ ℝ) : Prop :=
  (Module.finrank ℚ V : Cardinal) ≤
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (realExpGraphSet V))

/-- Canonical height-3 exponent subspace `span_ℚ {log x, (x^x) * log x, (^3 x) * log x}` in `ℝ`. -/
noncomputable def towerExponentSpan (x : ℝ) : Submodule ℚ ℝ :=
  Submodule.span ℚ {Real.log x, (x ^ x) * Real.log x, PiTower.tetration x 3 * Real.log x}

private theorem range_vec3_eq_set (a b c : ℝ) :
    Set.range ![a, b, c] = {a, b, c} := by
  ext z
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

private theorem finrank_span_triple_le_three (a b c : ℝ) :
    Module.finrank ℚ (Submodule.span ℚ ({a, b, c} : Set ℝ)) ≤ 3 := by
  classical
  rw [← range_vec3_eq_set a b c]
  calc Module.finrank ℚ (Submodule.span ℚ (Set.range ![a, b, c]))
      ≤ (Set.range ![a, b, c]).toFinset.card := finrank_span_le_card _
    _ = Fintype.card (Set.range ![a, b, c]) := Set.toFinset_card _
    _ ≤ Fintype.card (Fin 3) := Fintype.card_range_le _
    _ = 3 := Fintype.card_fin 3

/-- Transfer theorem for `Real.exp`: for any generating set `S ⊆ ℝ`, adjoining `span_ℚ S ∪ exp(span_ℚ S)`
over `ℚ` has the exact same transcendence degree as adjoining `S ∪ exp(S)`. -/
theorem trdeg_realExpGraphSet_span_eq (S : Set ℝ) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (realExpGraphSet (Submodule.span ℚ S))) =
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (S ∪ (Real.exp '' S))) := by
  refine le_antisymm ?_ ?_
  · let G : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (S ∪ (Real.exp '' S))
    refine PiTower.BarrierSchanuelDefectAndEulerGs.trdeg_adjoin_le_of_forall_isAlgebraic G ?_
    rintro z (hzV | ⟨v, hvV, rfl⟩)
    · have hzG : z ∈ G := by
        induction hzV using Submodule.span_induction with
        | mem x hx => exact IntermediateField.subset_adjoin ℚ _ (Or.inl hx)
        | zero => exact G.zero_mem
        | add x y _ _ hx hy => exact G.add_mem hx hy
        | smul q x _ hx =>
          rw [Rat.smul_def]
          exact G.mul_mem (G.algebraMap_mem q) hx
      exact isAlgebraic_algebraMap (R := ↥G) (A := ℝ) ⟨z, hzG⟩
    · let E : ℝ → ℝˣ := fun x => Units.mk0 (Real.exp x) (Real.exp_ne_zero x)
      have h0 : E 0 = 1 := Units.ext Real.exp_zero
      have hadd : ∀ a b : ℝ, E (a + b) = E a * E b := fun a b => Units.ext (Real.exp_add a b)
      have hS_mem : ∀ s ∈ S, ((E s : ℝˣ) : ℝ) ∈ G := fun s hs =>
        IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨s, hs, rfl⟩)
      exact PiTower.BarrierSchanuelDefectAndEulerGs.isAlgebraic_E_of_mem_span_over
        h0 hadd G hS_mem hvV
  · refine PiTower.BarrierSchanuelDefectAndEulerGs.trdeg_adjoin_mono ℚ ?_
    rintro z (hzS | ⟨s, hsS, rfl⟩)
    · exact Or.inl (Submodule.subset_span hzS)
    · exact Or.inr ⟨s, Submodule.subset_span hsS, rfl⟩

/-- Tuple specialization of `trdeg_realExpGraphSet_span_eq`. -/
theorem trdeg_realExpGraphSet_span_range_eq {n : ℕ} (z : Fin n → ℝ) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (realExpGraphSet (Submodule.span ℚ (Set.range z)))) =
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Real.exp ∘ z))) := by
  rw [trdeg_realExpGraphSet_span_eq]
  have himg : Real.exp '' Set.range z = Set.range (Real.exp ∘ z) := by
    ext y; simp [Function.comp_apply]
  rw [himg]

/-- `RealSchanuelProp n` implies `RealSubspaceSchanuelAt V` for every finite-dimensional subspace `V`
of `finrank ≤ n` (via prime-logarithm rank antitonicity `realSchanuel_antitone`). -/
theorem realSubspaceSchanuelAt_of_realSchanuelProp {n : ℕ} (hS : RealSchanuelProp n)
    (V : Submodule ℚ ℝ) [FiniteDimensional ℚ V] (hrank : Module.finrank ℚ V ≤ n) :
    RealSubspaceSchanuelAt V := by
  let m : ℕ := Module.finrank ℚ V
  have hSm : RealSchanuelProp m := realSchanuel_antitone hrank hS
  let b := Module.finBasis ℚ V
  let z : Fin m → ℝ := fun i => (b i : ℝ)
  have hz_li : LinearIndependent ℚ z := b.linearIndependent.map' V.subtype V.ker_subtype
  have htr := hSm z hz_li
  have hsub : Set.range z ∪ Set.range (Real.exp ∘ z) ⊆ realExpGraphSet V := by
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact Or.inl (b i).2
    · exact Or.inr ⟨z i, (b i).2, rfl⟩
  exact htr.trans (PiTower.BarrierSchanuelDefectAndEulerGs.trdeg_adjoin_mono ℚ hsub)

/-- For every non-integer rational `r > 1`, `RealSubspaceSchanuelAt (towerExponentSpan (r : ℝ))`
(stated with zero linear-independence side hypotheses) is equivalent to `RealSchanuelAt (ratTowerExponents r)`. -/
theorem realSubspaceSchanuelAt_towerExponentSpan_iff (r : ℚ) (hr : 1 < r) (hden : r.den ≠ 1) :
    RealSubspaceSchanuelAt (towerExponentSpan (r : ℝ)) ↔ RealSchanuelAt (ratTowerExponents r) := by
  have hnonint : ¬ ∃ m : ℤ, r = (m : ℚ) := (rat_den_ne_one_iff_not_int r).mp hden
  have hli : LinearIndependent ℚ (ratTowerExponents r) :=
    linIndep_ratTowerExponents r hr hnonint
  have hset : ({Real.log (r : ℝ), ((r : ℝ) ^ (r : ℝ)) * Real.log (r : ℝ),
      PiTower.tetration (r : ℝ) 3 * Real.log (r : ℝ)} : Set ℝ) =
      Set.range (ratTowerExponents r) := by
    rw [← range_vec3_eq_set]
    congr 1
    ext i; fin_cases i <;> simp [ratTowerExponents]
  have hspan : towerExponentSpan (r : ℝ) = Submodule.span ℚ (Set.range (ratTowerExponents r)) := by
    unfold towerExponentSpan
    rw [hset]
  have hrank : Module.finrank ℚ (towerExponentSpan (r : ℝ)) = 3 := by
    rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]
  unfold RealSubspaceSchanuelAt RealSchanuelAt
  rw [hrank, hspan, trdeg_realExpGraphSet_span_range_eq]
  exact ⟨fun h _ => h, fun h => h hli⟩

/-- Goal 1A: For any rational `r > 1` with `r.den ≠ 1`, the single-subspace predimension inequality
`RealSubspaceSchanuelAt (towerExponentSpan (r : ℝ))` on `span_ℚ {log r, r^r * log r, (^3 r) * log r}`
(without any linear-independence side hypothesis) implies `Transcendental ℚ (PiTower.tetration (r : ℝ) 4)`. -/
theorem realSubspaceSchanuelAt_rat_implies_transcendental_tet4 (r : ℚ) (hr : 1 < r)
    (hden : r.den ≠ 1) (hsub : RealSubspaceSchanuelAt (towerExponentSpan (r : ℝ))) :
    Transcendental ℚ (PiTower.tetration (r : ℝ) 4) := by
  have hS3 := (realSubspaceSchanuelAt_towerExponentSpan_iff r hr hden).mp hsub
  exact realSchanuelAt3_implies_transcendental_tet4_rat r hr
    ((rat_den_ne_one_iff_not_int r).mp hden) hS3

/-- Direct corollary of `realSubspaceSchanuelAt_rat_implies_transcendental_tet4`:
`RealSubspaceSchanuelAt (towerExponentSpan (r : ℝ))` implies `PiTower.tetration (r : ℝ) 4 ≠ 2`. -/
theorem realSubspaceSchanuelAt_rat_implies_tet4_ne_two (r : ℚ) (hr : 1 < r)
    (hden : r.den ≠ 1) (hsub : RealSubspaceSchanuelAt (towerExponentSpan (r : ℝ))) :
    PiTower.tetration (r : ℝ) 4 ≠ 2 := by
  intro heq
  apply realSubspaceSchanuelAt_rat_implies_transcendental_tet4 r hr hden hsub
  rw [heq]
  simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ))

/-- Farey-localized subspace reduction: assuming `RealSubspaceSchanuelAt (towerExponentSpan (r : ℝ))`
only for rationals `r` in the certified two-trillion Farey window implies `Irrational (superRoot4 2)`. -/
theorem irrational_superRoot4_two_of_subspace_schanuel_window
    (hwin : ∀ r : ℚ, InTrillionFareyWindow r → RealSubspaceSchanuelAt (towerExponentSpan (r : ℝ))) :
    Irrational (superRoot4 2) := by
  rw [irrational_superRoot4_two_iff_trillion_window]
  intro r hw
  obtain ⟨hr1, _, hden⟩ := inTrillionFareyWindow_props hw
  exact realSubspaceSchanuelAt_rat_implies_tet4_ne_two r hr1 hden (hwin r hw)

/-- Single intrinsic `ℚ`-subspace attached directly to `t_2 = superRoot4 2`
(eliminating universal quantification over `r : ℚ`). -/
noncomputable def superRoot4TwoSpan : Submodule ℚ ℝ :=
  towerExponentSpan (superRoot4 2)

/-- Unconditional identity `^3 (superRoot4 2) * log (superRoot4 2) = log 2`, showing that
`superRoot4TwoSpan` equals `span_ℚ {log 2, log t_2, (t_2 ^ t_2) * log t_2}` (height-2 generators). -/
theorem superRoot4TwoSpan_eq_logTwoSpan :
    superRoot4TwoSpan =
      Submodule.span ℚ
        {Real.log 2, Real.log (superRoot4 2), (superRoot4 2 ^ superRoot4 2) * Real.log (superRoot4 2)} := by
  obtain ⟨ht1, hteq⟩ := superRoot4_spec (y := 2) (by norm_num)
  have ht_pos : 0 < superRoot4 2 := lt_trans zero_lt_one ht1
  have hlog_eq : PiTower.tetration (superRoot4 2) 3 * Real.log (superRoot4 2) = Real.log 2 := by
    have h1 := congrArg Real.log hteq
    rwa [PiTower.tetration_exp_log ht_pos 3, Real.log_exp] at h1
  unfold superRoot4TwoSpan towerExponentSpan
  rw [hlog_eq]
  congr 1
  ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- `RealSchanuelProp 3` implies the single-subspace inequality `RealSubspaceSchanuelAt superRoot4TwoSpan`. -/
theorem realSchanuel3_implies_subspace_superRoot4_two (hS3 : RealSchanuelProp 3) :
    RealSubspaceSchanuelAt superRoot4TwoSpan := by
  let S : Set ℝ := {Real.log (superRoot4 2),
    (superRoot4 2 ^ superRoot4 2) * Real.log (superRoot4 2),
    PiTower.tetration (superRoot4 2) 3 * Real.log (superRoot4 2)}
  have hfinS : S.Finite := by simp [S]
  have : FiniteDimensional ℚ superRoot4TwoSpan :=
    FiniteDimensional.span_of_finite ℚ hfinS
  have hle3 : Module.finrank ℚ superRoot4TwoSpan ≤ 3 :=
    finrank_span_triple_le_three _ _ _
  exact realSubspaceSchanuelAt_of_realSchanuelProp hS3 superRoot4TwoSpan hle3

/-- Goal 1B (Single-Subspace Collapse): the single predimension inequality
`RealSubspaceSchanuelAt superRoot4TwoSpan` on `span_ℚ {log t_2, (t_2^{t_2}) * log t_2, (^3 t_2) * log t_2}`
(zero quantifier over `r`, zero linear-independence hypothesis) implies `Irrational (superRoot4 2)`. -/
theorem realSubspaceSchanuelAt_superRoot4_two_implies_irrational
    (hsub : RealSubspaceSchanuelAt superRoot4TwoSpan) :
    Irrational (superRoot4 2) := by
  obtain ⟨ht1, hteq⟩ := superRoot4_spec (y := 2) (by norm_num)
  rintro ⟨r, hrt⟩
  have hr1_R : (1 : ℝ) < (r : ℝ) := by rw [hrt]; exact ht1
  have hr1 : (1 : ℚ) < r := by exact_mod_cast hr1_R
  have hlt2_R : (r : ℝ) < 2 := by
    rw [hrt]
    exact lt_trans superRoot4_two_bounds.2 (by norm_num)
  have hlt2 : r < 2 := by exact_mod_cast hlt2_R
  have hden : r.den ≠ 1 := by
    rw [rat_den_ne_one_iff_not_int]
    rintro ⟨m, rfl⟩
    have hm1 : (1 : ℤ) < m := by exact_mod_cast hr1
    have hm2 : m < 2 := by exact_mod_cast hlt2
    omega
  have hsub_r : RealSubspaceSchanuelAt (towerExponentSpan (r : ℝ)) := by
    unfold superRoot4TwoSpan at hsub
    rwa [← hrt] at hsub
  have hne := realSubspaceSchanuelAt_rat_implies_tet4_ne_two r hr1 hden hsub_r
  rw [hrt] at hne
  exact hne hteq

/-- Single-tuple counterpart: `RealSchanuelAt` at the single 3-tuple attached to `superRoot4 2`
also implies `Irrational (superRoot4 2)`. -/
theorem realSchanuelAt_superRoot4_two_implies_irrational
    (hS : RealSchanuelAt
      ![Real.log (superRoot4 2),
        (superRoot4 2 ^ superRoot4 2) * Real.log (superRoot4 2),
        PiTower.tetration (superRoot4 2) 3 * Real.log (superRoot4 2)]) :
    Irrational (superRoot4 2) := by
  obtain ⟨ht1, hteq⟩ := superRoot4_spec (y := 2) (by norm_num)
  rintro ⟨r, hrt⟩
  have hr1_R : (1 : ℝ) < (r : ℝ) := by rw [hrt]; exact ht1
  have hr1 : (1 : ℚ) < r := by exact_mod_cast hr1_R
  have hlt2 : r < 2 := by
    have hlt2_R : (r : ℝ) < 2 := by
      rw [hrt]; exact lt_trans superRoot4_two_bounds.2 (by norm_num)
    exact_mod_cast hlt2_R
  have hnonint : ¬ ∃ m : ℤ, r = (m : ℚ) := by
    rintro ⟨m, rfl⟩
    have hm1 : (1 : ℤ) < m := by exact_mod_cast hr1
    have hm2 : m < 2 := by exact_mod_cast hlt2
    omega
  have hS_r : RealSchanuelAt (ratTowerExponents r) := by
    convert hS using 1
    ext i; fin_cases i <;> simp [ratTowerExponents, hrt]
  have htr := realSchanuelAt3_implies_transcendental_tet4_rat r hr1 hnonint hS_r
  rw [hrt, hteq] at htr
  exact htr (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ)))

/-! ## Section 4: Goal 2A — Transcendence-Degree-3, Projective Transcendence-Degree-2, & Double-Logarithm Radical Bridges -/

/-- The 4-generator real intermediate field `ℚ(x^x, ^3 x, log x, log 2)`. -/
noncomputable def towerLogTwoField (x : ℝ) : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ {x ^ x, PiTower.tetration x 3, Real.log x, Real.log 2}

/-- Target-specific height-2 exponent subspace `span_ℚ {log 2, log x, (x^x) * log x}`. -/
noncomputable def logTwoTowerSpan (x : ℝ) : Submodule ℚ ℝ :=
  Submodule.span ℚ {Real.log 2, Real.log x, (x ^ x) * Real.log x}

private theorem real_algIndep_of_card_le_trdeg {m : ℕ} (v : Fin m → ℝ)
    (hle : (m : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range v))) :
    AlgebraicIndependent ℚ v := by
  let vC : Fin m → ℂ := fun i => ((v i : ℝ) : ℂ)
  let LR : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (Set.range v)
  let LC : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range vC)
  let ι : ℝ →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ ℝ ℂ
  have hsub : LR.map ι ≤ LC := by
    rintro z ⟨y, hy, rfl⟩
    have hmap : LR ≤ LC.comap ι := by
      rw [IntermediateField.adjoin_le_iff]
      rintro w ⟨i, rfl⟩
      exact IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩
    exact hmap hy
  let ψ : ↥LR →ₐ[ℚ] ↥LC := (IntermediateField.inclusion hsub).comp (LR.equivMap ι).toAlgHom
  have hψ_inj : Function.Injective ψ :=
    (IntermediateField.inclusion_injective hsub).comp (LR.equivMap ι).injective
  have hleC : (m : Cardinal) ≤ Algebra.trdeg ℚ LC := hle.trans (trdeg_le_of_injective ψ hψ_inj)
  exact PiTower.algIndep_real_of_ofReal (PiTower.algIndep_of_card_le_trdeg_adjoin vC hleC)

private theorem cardinal_two_le_of_three_le_add_one {T : Cardinal}
    (h : ((3 : ℕ) : Cardinal) ≤ T + 1) : ((2 : ℕ) : Cardinal) ≤ T := by
  by_cases hfin : T < Cardinal.aleph0
  · obtain ⟨m, rfl⟩ := Cardinal.lt_aleph0.mp hfin
    have hnat : 3 ≤ m + 1 := by exact_mod_cast h
    exact_mod_cast (show 2 ≤ m by omega)
  · have hge : Cardinal.aleph0 ≤ T := le_of_not_gt hfin
    exact (Cardinal.natCast_lt_aleph0 (n := 2)).le.trans hge

/-- Exact subfield identity for `r : ℚ` with `1 < r`: the Schanuel field of
`![log 2, log r, (r^r) * log r]` coincides as an intermediate field with `ℚ(r^r, ^3 r, log r, log 2)`. -/
theorem schanuelField_logTwo_eq_towerLogTwoField (r : ℚ) (hr : 1 < r) :
    let z : Fin 3 → ℝ := ![Real.log 2, Real.log (r : ℝ), ((r : ℝ) ^ (r : ℝ)) * Real.log (r : ℝ)]
    IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Real.exp ∘ z)) =
      towerLogTwoField (r : ℝ) := by
  intro z
  have hr1_R : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr_pos_R : (0 : ℝ) < (r : ℝ) := lt_trans zero_lt_one hr1_R
  have hlogr_ne : Real.log (r : ℝ) ≠ 0 := (Real.log_pos hr1_R).ne'
  refine le_antisymm ?_ ?_
  · let L := towerLogTwoField (r : ℝ)
    have hrr : (r : ℝ) ^ (r : ℝ) ∈ L :=
      IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)
    have htet3 : PiTower.tetration (r : ℝ) 3 ∈ L :=
      IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have hlogr : Real.log (r : ℝ) ∈ L :=
      IntermediateField.subset_adjoin ℚ _
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    have hlog2 : Real.log 2 ∈ L :=
      IntermediateField.subset_adjoin ℚ _
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    rw [IntermediateField.adjoin_le_iff]
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact hlog2
      · exact hlogr
      · exact L.mul_mem hrr hlogr
    · simp only [Function.comp_apply]
      fin_cases i
      · change Real.exp (Real.log 2) ∈ L
        rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        exact L.natCast_mem 2
      · change Real.exp (Real.log (r : ℝ)) ∈ L
        rw [Real.exp_log hr_pos_R]
        exact L.algebraMap_mem r
      · change Real.exp (((r : ℝ) ^ (r : ℝ)) * Real.log (r : ℝ)) ∈ L
        have hexp3 : Real.exp (((r : ℝ) ^ (r : ℝ)) * Real.log (r : ℝ)) =
            PiTower.tetration (r : ℝ) 3 := by
          rw [PiTower.tetration_exp_log hr_pos_R 2, PiTower.tetration_two]
        rw [hexp3]
        exact htet3
  · let M := IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Real.exp ∘ z))
    have hz0 : Real.log 2 ∈ M := IntermediateField.subset_adjoin ℚ _ (Or.inl ⟨0, rfl⟩)
    have hz1 : Real.log (r : ℝ) ∈ M := IntermediateField.subset_adjoin ℚ _ (Or.inl ⟨1, rfl⟩)
    have hz2 : ((r : ℝ) ^ (r : ℝ)) * Real.log (r : ℝ) ∈ M :=
      IntermediateField.subset_adjoin ℚ _ (Or.inl ⟨2, rfl⟩)
    have he2 : PiTower.tetration (r : ℝ) 3 ∈ M := by
      have hmem : Real.exp (z 2) ∈ M :=
        IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨2, rfl⟩)
      have hexp3 : Real.exp (z 2) = PiTower.tetration (r : ℝ) 3 := by
        change Real.exp (((r : ℝ) ^ (r : ℝ)) * Real.log (r : ℝ)) = _
        rw [PiTower.tetration_exp_log hr_pos_R 2, PiTower.tetration_two]
      rwa [hexp3] at hmem
    unfold towerLogTwoField
    rw [IntermediateField.adjoin_le_iff]
    rintro x (rfl | rfl | rfl | rfl)
    · have hdiv : (r : ℝ) ^ (r : ℝ) = (((r : ℝ) ^ (r : ℝ)) * Real.log (r : ℝ)) * (Real.log (r : ℝ))⁻¹ := by
        field_simp [hlogr_ne]
      rw [hdiv]
      exact M.mul_mem hz2 (M.inv_mem hz1)
    · exact he2
    · exact hz1
    · exact hz0

/-- Exact equivalence for non-integer rationals `r > 1`: subspace Schanuel on
`logTwoTowerSpan (r : ℝ) = span_ℚ {log 2, log r, (r^r) * log r}` holds if and only if
`3 ≤ Algebra.trdeg ℚ ℚ(r^r, ^3 r, log r, log 2)`. -/
theorem realSubspaceSchanuelAt_logTwoSpan_iff_trdeg_ge_three (r : ℚ) (hr : 1 < r)
    (hden : r.den ≠ 1) :
    RealSubspaceSchanuelAt (logTwoTowerSpan (r : ℝ)) ↔
      ((3 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ (towerLogTwoField (r : ℝ)) := by
  let z : Fin 3 → ℝ := ![Real.log 2, Real.log (r : ℝ), ((r : ℝ) ^ (r : ℝ)) * Real.log (r : ℝ)]
  have hli : LinearIndependent ℚ z := linIndep_log_two_log_rat_rpow_mul_log hr hden
  have hspan : logTwoTowerSpan (r : ℝ) = Submodule.span ℚ (Set.range z) := by
    unfold logTwoTowerSpan
    rw [range_vec3_eq_set]
  have hrank : Module.finrank ℚ (logTwoTowerSpan (r : ℝ)) = 3 := by
    rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]
  unfold RealSubspaceSchanuelAt
  rw [hrank, hspan, trdeg_realExpGraphSet_span_range_eq, schanuelField_logTwo_eq_towerLogTwoField r hr]

/-- Strict projective weakening (`trdeg ≥ 3` → `trdeg ≥ 2`): for any rational `r > 1`,
`3 ≤ trdeg_ℚ ℚ(r^r, ^3 r, log r, log 2)` implies the 2-variable algebraic independence
`AlgebraicIndependent ℚ ![^3 r, log r / log 2]` (eliminating `log 2`'s transcendence degree). -/
theorem trdeg_ge_three_implies_algIndep_tet3_log_div (r : ℚ) (hr : 1 < r)
    (htr : ((3 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ (towerLogTwoField (r : ℝ))) :
    AlgebraicIndependent ℚ ![PiTower.tetration (r : ℝ) 3, Real.log (r : ℝ) / Real.log 2] := by
  have hr_pos : (0 : ℚ) < r := lt_trans zero_lt_one hr
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  let u : Fin 2 → ℝ := ![PiTower.tetration (r : ℝ) 3, Real.log (r : ℝ) / Real.log 2]
  let K := IntermediateField.adjoin ℚ
    (insert ((r : ℝ) ^ (r : ℝ)) (insert (Real.log 2) (Set.range u)))
  have hrr : (r : ℝ) ^ (r : ℝ) ∈ K := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)
  have hlog2 : Real.log 2 ∈ K :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hu0 : PiTower.tetration (r : ℝ) 3 ∈ K :=
    IntermediateField.subset_adjoin ℚ _
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨0, rfl⟩))
  have hu1 : Real.log (r : ℝ) / Real.log 2 ∈ K :=
    IntermediateField.subset_adjoin ℚ _
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨1, rfl⟩))
  have hsub : towerLogTwoField (r : ℝ) ≤ K := by
    unfold towerLogTwoField
    rw [IntermediateField.adjoin_le_iff]
    rintro x (rfl | rfl | rfl | rfl)
    · exact hrr
    · exact hu0
    · have hmul : Real.log (r : ℝ) = (Real.log (r : ℝ) / Real.log 2) * Real.log 2 :=
        (div_mul_cancel₀ _ hlog2_ne).symm
      rw [hmul]
      exact K.mul_mem hu1 hlog2
    · exact hlog2
  have hmono := trdeg_le_of_injective (IntermediateField.inclusion hsub)
    (IntermediateField.inclusion_injective hsub)
  have hrr_alg : IsAlgebraic ℚ ((r : ℝ) ^ (r : ℝ)) :=
    PiTower.GelfondSchneiderCorollaries.isAlgebraic_rat_rpow_self hr_pos
  have hle_add1 : Algebra.trdeg ℚ K ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range u)) + 1 :=
    (PiTower.RationalTowers.trdeg_adjoin_insert_le_of_isAlgebraic hrr_alg _).trans
      (trdeg_adjoin_insert_le_add_one (Real.log 2) (Set.range u))
  have h2 : ((2 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range u)) :=
    cardinal_two_le_of_three_le_add_one (htr.trans (hmono.trans hle_add1))
  exact real_algIndep_of_card_le_trdeg u h2

/-- Two-variable algebraic independence `AlgebraicIndependent ℚ ![^3 x, log x / log 2]` excludes
`PiTower.tetration x 4 = 2` for every real `x > 0` (since `^4 x = 2` forces `^3 x * (log x / log 2) = 1`). -/
theorem algIndep_tet3_log_div_implies_tet4_ne_two {x : ℝ} (hx : 0 < x)
    (hind : AlgebraicIndependent ℚ ![PiTower.tetration x 3, Real.log x / Real.log 2]) :
    PiTower.tetration x 4 ≠ 2 := by
  intro heq
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hlog_eq : PiTower.tetration x 3 * Real.log x = Real.log 2 := by
    have h1 := congrArg Real.log heq
    rwa [PiTower.tetration_exp_log hx 3, Real.log_exp] at h1
  have hprod : PiTower.tetration x 3 * (Real.log x / Real.log 2) = 1 := by
    field_simp [hlog2_ne]
    exact hlog_eq
  let P : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 * MvPolynomial.X 1 - 1
  have hP_eval : MvPolynomial.aeval ![PiTower.tetration x 3, Real.log x / Real.log 2] P = 0 := by
    simp only [P, map_sub, map_mul, map_one, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, hprod, sub_self]
  have hP_zero : P = 0 := (algebraicIndependent_iff.mp hind) P hP_eval
  have hc := congrArg (MvPolynomial.eval 0) hP_zero
  simp [P] at hc

/-- Transcendence-degree-3 condition on `ℚ(r^r, ^3 r, log r, log 2)` implies `PiTower.tetration (r : ℝ) 4 ≠ 2`. -/
theorem trdeg_ge_three_rat_implies_tet4_ne_two (r : ℚ) (hr : 1 < r)
    (htr : ((3 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ (towerLogTwoField (r : ℝ))) :
    PiTower.tetration (r : ℝ) 4 ≠ 2 :=
  algIndep_tet3_log_div_implies_tet4_ne_two (by exact_mod_cast (lt_trans zero_lt_one hr))
    (trdeg_ge_three_implies_algIndep_tet3_log_div r hr htr)

/-- Farey-localized 2-variable algebraic-independence reduction for `Irrational (superRoot4 2)`
(strictly weaker than `3 ≤ trdeg_ℚ ℚ(r^r, ^3 r, log r, log 2)`). -/
theorem irrational_superRoot4_two_of_algIndep_tet3_log_div_window
    (hwin : ∀ r : ℚ, InTrillionFareyWindow r →
      AlgebraicIndependent ℚ ![PiTower.tetration (r : ℝ) 3, Real.log (r : ℝ) / Real.log 2]) :
    Irrational (superRoot4 2) := by
  rw [irrational_superRoot4_two_iff_trillion_window]
  intro r hw
  obtain ⟨hr1, _, _⟩ := inTrillionFareyWindow_props hw
  exact algIndep_tet3_log_div_implies_tet4_ne_two
    (by exact_mod_cast (lt_trans zero_lt_one hr1)) (hwin r hw)

/-- Farey-localized `trdeg ≥ 3` reduction on `ℚ(r^r, ^3 r, log r, log 2)` for `Irrational (superRoot4 2)`. -/
theorem irrational_superRoot4_two_of_trdeg_ge_three_window
    (hwin : ∀ r : ℚ, InTrillionFareyWindow r →
      ((3 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ (towerLogTwoField (r : ℝ))) :
    Irrational (superRoot4 2) :=
  irrational_superRoot4_two_of_algIndep_tet3_log_div_window fun r hw =>
    trdeg_ge_three_implies_algIndep_tet3_log_div r (inTrillionFareyWindow_props hw).1 (hwin r hw)

/-- Single-field `trdeg ≥ 3` reduction directly at `t_2 = superRoot4 2` (zero quantifiers over `r`):
if `ℚ(t_2^{t_2}, ^3 t_2, log t_2, log 2)` has transcendence degree at least `3` over `ℚ`, then
`Transcendental ℚ (superRoot4 2 ^ superRoot4 2)` and `Irrational (superRoot4 2)`. -/
theorem trdeg_ge_three_superRoot4_two_implies_irrational
    (htr : ((3 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ (towerLogTwoField (superRoot4 2))) :
    Transcendental ℚ (superRoot4 2 ^ superRoot4 2) ∧ Irrational (superRoot4 2) := by
  obtain ⟨ht1, hteq⟩ := superRoot4_spec (y := 2) (by norm_num)
  have ht_pos : 0 < superRoot4 2 := lt_trans zero_lt_one ht1
  have hlog_eq : PiTower.tetration (superRoot4 2) 3 * Real.log (superRoot4 2) = Real.log 2 := by
    have h1 := congrArg Real.log hteq
    rwa [PiTower.tetration_exp_log ht_pos 3, Real.log_exp] at h1
  have htr_sub : Transcendental ℚ (superRoot4 2 ^ superRoot4 2) := by
    intro halg
    let v : Fin 2 → ℝ := ![PiTower.tetration (superRoot4 2) 3, Real.log (superRoot4 2)]
    let K := IntermediateField.adjoin ℚ (insert (superRoot4 2 ^ superRoot4 2) (Set.range v))
    have hsub : towerLogTwoField (superRoot4 2) ≤ K := by
      unfold towerLogTwoField
      rw [IntermediateField.adjoin_le_iff]
      rintro x (rfl | rfl | rfl | rfl)
      · exact IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)
      · exact IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨0, rfl⟩)
      · exact IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨1, rfl⟩)
      · rw [← hlog_eq]
        exact K.mul_mem
          (IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨0, rfl⟩))
          (IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨1, rfl⟩))
    have hmono := trdeg_le_of_injective (IntermediateField.inclusion hsub)
      (IntermediateField.inclusion_injective hsub)
    have hle2 : Algebra.trdeg ℚ K ≤ ((2 : ℕ) : Cardinal) :=
      (PiTower.RationalTowers.trdeg_adjoin_insert_le_of_isAlgebraic halg _).trans
        (PiTower.RationalTowers.trdeg_adjoin_range_real_le v)
    have h32 : (3 : ℕ) ≤ 2 := by exact_mod_cast (htr.trans (hmono.trans hle2))
    omega
  refine ⟨htr_sub, ?_⟩
  rintro ⟨r, hrt⟩
  have hr_pos : (0 : ℚ) < r := by
    have hr1_R : (1 : ℝ) < (r : ℝ) := by rw [hrt]; exact ht1
    exact_mod_cast (lt_trans zero_lt_one hr1_R)
  have halg : IsAlgebraic ℚ ((r : ℝ) ^ (r : ℝ)) :=
    PiTower.GelfondSchneiderCorollaries.isAlgebraic_rat_rpow_self hr_pos
  rw [hrt] at halg
  exact htr_sub halg

/-- O3 negative control at `N = 65536` (`superRoot4 65536 = 2`): `ℚ(t^t, ^3 t, log t, log 2)` has
transcendence degree at most `1` (`< 3`), confirming `trdeg ≥ 3` fails at integer super-roots. -/
theorem o3_trdeg_superRoot4_65536_le_one :
    Algebra.trdeg ℚ (towerLogTwoField (superRoot4 65536)) ≤ ((1 : ℕ) : Cardinal) := by
  have ht2 : superRoot4 65536 = 2 := by
    exact (superRoot4_unique (by norm_num) (by norm_num) tetration_two_four_eq).symm
  rw [ht2]
  let v : Fin 1 → ℝ := ![Real.log 2]
  let K := IntermediateField.adjoin ℚ (Set.range v)
  have h22 : (2 : ℝ) ^ (2 : ℝ) = 4 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have h23 : PiTower.tetration (2 : ℝ) 3 = 16 := by
    rw [PiTower.tetration_three, h22, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hsub : towerLogTwoField 2 ≤ K := by
    unfold towerLogTwoField
    rw [IntermediateField.adjoin_le_iff]
    rintro x (rfl | rfl | rfl | rfl)
    · rw [h22]; exact K.natCast_mem 4
    · rw [h23]; exact K.natCast_mem 16
    · exact IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
  have hmono := trdeg_le_of_injective (IntermediateField.inclusion hsub)
    (IntermediateField.inclusion_injective hsub)
  exact hmono.trans (PiTower.RationalTowers.trdeg_adjoin_range_real_le v)

/-! ### Double-Logarithm Radical & `p`-adic Valuation Bridge (`log (log 2 / log r) / log r`) -/

/-- Iterated logarithmic quotient `Λ(x) = log(log 2 / log x) / log x` (tower-free expression). -/
noncomputable def doubleLogRatio (x : ℝ) : ℝ :=
  Real.log (Real.log 2 / Real.log x) / Real.log x

/-- Exact radical and `p`-adic consequence of `PiTower.tetration (r : ℝ) 4 = 2` for `r : ℚ` (`1 < r`):
`doubleLogRatio (r : ℝ) = r ^ r`, its `r.den`-th power is the rational `r ^ r.num.toNat`, and at
every prime `p ∣ r.den` that rational has strictly negative `p`-adic valuation. -/
theorem tet4_eq_two_implies_doubleLogRatio_pow_and_padic {r : ℚ} (hr : 1 < r)
    (heq : PiTower.tetration (r : ℝ) 4 = 2) :
    doubleLogRatio (r : ℝ) = (r : ℝ) ^ (r : ℝ) ∧
      doubleLogRatio (r : ℝ) ^ r.den = ((r ^ r.num.toNat : ℚ) : ℝ) ∧
      ∀ p : ℕ, p.Prime → p ∣ r.den → padicValRat p (r ^ r.num.toNat) < 0 := by
  have hr1_R : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr_pos_R : (0 : ℝ) < (r : ℝ) := lt_trans zero_lt_one hr1_R
  have hlogr_pos : 0 < Real.log (r : ℝ) := Real.log_pos hr1_R
  have hlog3 : PiTower.tetration (r : ℝ) 3 * Real.log (r : ℝ) = Real.log 2 := by
    have h1 := congrArg Real.log heq
    rwa [PiTower.tetration_exp_log hr_pos_R 3, Real.log_exp] at h1
  have htet3_eq : PiTower.tetration (r : ℝ) 3 = Real.log 2 / Real.log (r : ℝ) :=
    (eq_div_iff hlogr_pos.ne').mpr hlog3
  have hlog2 : ((r : ℝ) ^ (r : ℝ)) * Real.log (r : ℝ) = Real.log (Real.log 2 / Real.log (r : ℝ)) := by
    have h1 := congrArg Real.log htet3_eq
    rwa [PiTower.tetration_exp_log hr_pos_R 2, PiTower.tetration_two, Real.log_exp] at h1
  have hdl : doubleLogRatio (r : ℝ) = (r : ℝ) ^ (r : ℝ) := by
    unfold doubleLogRatio
    rw [← hlog2, mul_div_cancel_right₀ _ hlogr_pos.ne']
  have hnum_pos : 0 < r.num := Rat.num_pos.mpr (lt_trans zero_lt_one hr)
  have hpow : ((r : ℝ) ^ (r : ℝ)) ^ r.den = ((r ^ r.num.toNat : ℚ) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos_R.le]
    have hmul : (r : ℝ) * (r.den : ℝ) = (r.num.toNat : ℝ) := by
      have h1 : (r : ℝ) * (r.den : ℝ) = (r.num : ℝ) := by exact_mod_cast Rat.mul_den_eq_num r
      have h2 : (r.num.toNat : ℤ) = r.num := Int.toNat_of_nonneg hnum_pos.le
      rw [h1]
      exact_mod_cast h2.symm
    rw [hmul, Real.rpow_natCast]
    push_cast
    rfl
  refine ⟨hdl, by rw [hdl, hpow], ?_⟩
  intro p hp hdvd
  have : Fact p.Prime := ⟨hp⟩
  have hnum_nat_pos : 0 < r.num.toNat := by omega
  have hcop : Nat.Coprime r.num.toNat r.den := by
    have habs : r.num.natAbs = r.num.toNat := by omega
    rw [← habs]
    exact r.reduced
  have hp_not_dvd_num : ¬ p ∣ r.num.toNat := fun hpn =>
    hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hcop hpn hdvd)
  have hv_num : padicValRat p (r.num.toNat : ℚ) = 0 := by
    rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hp_not_dvd_num]
    rfl
  rcases hdvd with ⟨k, hk⟩
  have hk_ne : k ≠ 0 := by
    intro hk0
    rw [hk0, mul_zero] at hk
    exact r.den_ne_zero hk
  have hv_den_ge1 : (1 : ℤ) ≤ padicValRat p (r.den : ℚ) := by
    have hden_eq : (r.den : ℚ) = (p : ℚ) * (k : ℚ) := by exact_mod_cast hk
    rw [hden_eq, padicValRat.mul (Nat.cast_ne_zero.mpr hp.ne_zero) (Nat.cast_ne_zero.mpr hk_ne),
      padicValRat.self hp.one_lt, padicValRat.of_nat]
    omega
  have hr_split : r = (r.num.toNat : ℚ) / (r.den : ℚ) := by
    refine (eq_div_iff (Nat.cast_ne_zero.mpr r.den_ne_zero)).mpr ?_
    rw [Rat.mul_den_eq_num]
    have h2 : (r.num.toNat : ℤ) = r.num := Int.toNat_of_nonneg hnum_pos.le
    exact_mod_cast h2.symm
  have hv_r : padicValRat p r < 0 := by
    rw [hr_split, padicValRat.div (Nat.cast_ne_zero.mpr hnum_nat_pos.ne')
      (Nat.cast_ne_zero.mpr r.den_ne_zero), hv_num]
    linarith
  rw [padicValRat.pow]
  exact mul_neg_of_pos_of_neg (by exact_mod_cast hnum_nat_pos) hv_r

/-- Non-Schanuel single-number irrationality bridge: if `doubleLogRatio (r : ℝ) ^ r.den` is
irrational (in particular if `doubleLogRatio (r : ℝ)` is transcendental), then `^4 r ≠ 2`. -/
theorem tet4_rat_ne_two_of_irrational_doubleLogRatio_pow {r : ℚ} (hr : 1 < r)
    (hirr : Irrational (doubleLogRatio (r : ℝ) ^ r.den)) :
    PiTower.tetration (r : ℝ) 4 ≠ 2 := by
  intro heq
  obtain ⟨_, hpow, _⟩ := tet4_eq_two_implies_doubleLogRatio_pow_and_padic hr heq
  exact hirr ⟨r ^ r.num.toNat, hpow.symm⟩

/-- Farey-localized double-logarithm power irrationality implies `Irrational (superRoot4 2)`. -/
theorem irrational_superRoot4_two_of_irrational_doubleLogRatio_pow_window
    (hwin : ∀ r : ℚ, InTrillionFareyWindow r → Irrational (doubleLogRatio (r : ℝ) ^ r.den)) :
    Irrational (superRoot4 2) := by
  rw [irrational_superRoot4_two_iff_trillion_window]
  intro r hw
  exact tet4_rat_ne_two_of_irrational_doubleLogRatio_pow
    (inTrillionFareyWindow_props hw).1 (hwin r hw)

/-- Farey-localized single-number transcendence of `doubleLogRatio (r : ℝ)` implies
`Irrational (superRoot4 2)` (`Transcendental ℚ Λ(r) → Irrational (Λ(r) ^ r.den) → ^4 r ≠ 2`). -/
theorem irrational_superRoot4_two_of_transcendental_doubleLogRatio_window
    (hwin : ∀ r : ℚ, InTrillionFareyWindow r → Transcendental ℚ (doubleLogRatio (r : ℝ))) :
    Irrational (superRoot4 2) := by
  refine irrational_superRoot4_two_of_irrational_doubleLogRatio_pow_window fun r hw => ?_
  rintro ⟨q, hq⟩
  apply hwin r hw
  refine IsAlgebraic.of_pow r.pos ?_
  rw [← hq]
  simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) q)

/-! ## Section 5: Goal 2B — Calculus-Free `[1, 21]` Bilipschitz Pinch & Pure Rational-Tower Diophantine Characterization -/

private theorem one_le_tetration_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    ∀ n : ℕ, 1 ≤ PiTower.tetration x n
  | 0 => by simp
  | n + 1 => by
    rw [PiTower.tetration_succ]
    exact Real.one_le_rpow hx (le_trans zero_le_one (one_le_tetration_of_one_le hx n))

private theorem tetration_mono_of_one_le {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    ∀ n : ℕ, PiTower.tetration x n ≤ PiTower.tetration y n
  | 0 => by simp
  | n + 1 =>
    (tetration_strictMonoOn_Ici_one (n + 1) (Nat.succ_pos n)).monotoneOn hx (le_trans hx hxy) hxy

private theorem sub_le_rpow_sub {x y e : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) (he : 1 ≤ e) :
    y - x ≤ y ^ e - x ^ e := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hdiv1 : 1 ≤ y / x := (one_le_div hx0).mpr hxy
  have hrpow1 : y / x ≤ (y / x) ^ e := by
    simpa using Real.rpow_le_rpow_of_exponent_le hdiv1 he
  rw [Real.div_rpow (le_trans hx0.le hxy) hx0.le] at hrpow1
  have hx_pos_e : 0 < x ^ e := Real.rpow_pos_of_pos hx0 e
  have hmul1 : (y / x) * x ^ e ≤ y ^ e := (le_div_iff₀ hx_pos_e).mp hrpow1
  have hxe_ge_x : x ≤ x ^ e := by
    simpa using Real.rpow_le_rpow_of_exponent_le hx he
  have hdiv_ge1 : 1 ≤ x ^ e / x := (one_le_div hx0).mpr hxe_ge_x
  have hid1 : (y / x) * x ^ e = y * (x ^ e / x) := by ring
  have hid2 : x * (x ^ e / x) = x ^ e := mul_div_cancel₀ _ hx0.ne'
  have hstep1 : y - x ≤ (y - x) * (x ^ e / x) :=
    le_mul_of_one_le_right (sub_nonneg.mpr hxy) hdiv_ge1
  nlinarith

/-- Calculus-free anti-contraction on `[1, ∞)`: for every `1 ≤ x ≤ y` and `1 ≤ h`,
`y - x ≤ PiTower.tetration y h - PiTower.tetration x h`. -/
theorem sub_le_tetration_sub {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) {h : ℕ} (hh : 1 ≤ h) :
    y - x ≤ PiTower.tetration y h - PiTower.tetration x h := by
  cases h with
  | zero => exact absurd hh (by decide)
  | succ h' =>
    rw [PiTower.tetration_succ, PiTower.tetration_succ]
    have h1 : y - x ≤ y ^ PiTower.tetration x h' - x ^ PiTower.tetration x h' :=
      sub_le_rpow_sub hx hxy (one_le_tetration_of_one_le hx h')
    have h2 : y ^ PiTower.tetration x h' ≤ y ^ PiTower.tetration y h' :=
      Real.rpow_le_rpow_of_exponent_le (le_trans hx hxy) (tetration_mono_of_one_le hx hxy h')
    linarith

/-- Absolute anti-contraction at height 4 on `[1, ∞)`. -/
theorem abs_sub_le_abs_tetration_four_sub {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |x - y| ≤ |PiTower.tetration x 4 - PiTower.tetration y 4| := by
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm x y, abs_sub_comm (PiTower.tetration x 4)]
    have h1 := sub_le_tetration_sub hx hxy (h := 4) (by decide)
    rw [abs_of_nonneg (sub_nonneg.mpr hxy), abs_of_nonneg (by linarith)]
    exact h1
  · have h1 := sub_le_tetration_sub hy hyx (h := 4) (by decide)
    rw [abs_of_nonneg (sub_nonneg.mpr hyx), abs_of_nonneg (by linarith)]
    exact h1

private theorem exp_sub_exp_le (a b : ℝ) :
    Real.exp b - Real.exp a ≤ Real.exp b * (b - a) := by
  have h := Real.add_one_le_exp (a - b)
  rw [Real.exp_sub] at h
  have hmul : (a - b + 1) * Real.exp b ≤ Real.exp a :=
    (le_div_iff₀ (Real.exp_pos b)).mp h
  linarith

private theorem log_sub_log_le {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    Real.log y - Real.log x ≤ y - x := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
  have h := Real.add_one_le_exp (Real.log (y / x))
  rw [Real.exp_log (div_pos hy0 hx0), Real.log_div hy0.ne' hx0.ne'] at h
  have h1 : Real.log y - Real.log x ≤ (y - x) / x := by
    have hd : y / x - 1 = (y - x) / x := by field_simp [hx0.ne']
    linarith
  exact h1.trans (div_le_self (sub_nonneg.mpr hxy) hx)

/-- Calculus-free Lipschitz upper bound on `[1, 3/2]`:
`PiTower.tetration y 4 - PiTower.tetration x 4 ≤ 21 * (y - x)` for all `1 ≤ x ≤ y ≤ 3 / 2`. -/
theorem tetration_four_sub_le_21_mul_sub {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) (hy : y ≤ 3 / 2) :
    PiTower.tetration y 4 - PiTower.tetration x 4 ≤ 21 * (y - x) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
  have hlogy_nonneg : 0 ≤ Real.log y := Real.log_nonneg (le_trans hx hxy)
  have hlogx_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlogy_le : Real.log y ≤ 1 / 2 := by
    have h1 := log_sub_log_le le_rfl (le_trans hx hxy)
    rw [Real.log_one, sub_zero] at h1
    linarith
  have hlog_diff : Real.log y - Real.log x ≤ y - x := log_sub_log_le hx hxy
  have h32_tet2 : PiTower.tetration (3 / 2 : ℝ) 2 ≤ 2 := by
    rw [PiTower.tetration_two]
    have hsq : ((3 / 2 : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) < (2 : ℝ) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      have hexp : (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast]
      norm_num
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 2) (3 / 2 : ℝ)]
  have hy_tet2_le : PiTower.tetration y 2 ≤ 2 :=
    (tetration_mono_of_one_le (le_trans hx hxy) hy 2).trans h32_tet2
  have hx_tet2_le : PiTower.tetration x 2 ≤ 2 :=
    (tetration_mono_of_one_le hx hxy 2).trans hy_tet2_le
  have hy_tet3_le : PiTower.tetration y 3 ≤ 9 / 4 := by
    have h32_tet3 : PiTower.tetration (3 / 2 : ℝ) 3 ≤ 9 / 4 := by
      rw [PiTower.tetration_succ]
      calc (3 / 2 : ℝ) ^ PiTower.tetration (3 / 2 : ℝ) 2
          ≤ (3 / 2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h32_tet2
        _ = 9 / 4 := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            norm_num
    exact (tetration_mono_of_one_le (le_trans hx hxy) hy 3).trans h32_tet3
  have hx_tet3_le : PiTower.tetration x 3 ≤ 9 / 4 :=
    (tetration_mono_of_one_le hx hxy 3).trans hy_tet3_le
  have hy_tet4_le : PiTower.tetration y 4 ≤ 3 :=
    (tetration_mono_of_one_le (le_trans hx hxy) hy 4).trans tetration_three_div_two_four_lt_three.le
  -- Rung 2 difference
  have he2_diff : y * Real.log y - x * Real.log x ≤ 2 * (y - x) := by
    have hid : y * Real.log y - x * Real.log x =
        (y - x) * Real.log y + x * (Real.log y - Real.log x) := by ring
    have hx_le : x ≤ 3 / 2 := le_trans hxy hy
    nlinarith
  have htet2_diff : PiTower.tetration y 2 - PiTower.tetration x 2 ≤ 4 * (y - x) := by
    have hexp2 : PiTower.tetration y 2 - PiTower.tetration x 2 ≤
        PiTower.tetration y 2 * (y * Real.log y - x * Real.log x) := by
      have hx2_eq : PiTower.tetration x 2 = Real.exp (x * Real.log x) := by
        rw [PiTower.tetration_exp_log hx0 1, PiTower.tetration_one]
      have hy2_eq : PiTower.tetration y 2 = Real.exp (y * Real.log y) := by
        rw [PiTower.tetration_exp_log hy0 1, PiTower.tetration_one]
      rw [hx2_eq, hy2_eq]
      exact exp_sub_exp_le (x * Real.log x) (y * Real.log y)
    have hy2_pos : 0 ≤ PiTower.tetration y 2 := PiTower.tetration_nonneg hy0 2
    nlinarith
  -- Rung 3 difference
  have he3_diff : PiTower.tetration y 2 * Real.log y - PiTower.tetration x 2 * Real.log x ≤
      4 * (y - x) := by
    have hid : PiTower.tetration y 2 * Real.log y - PiTower.tetration x 2 * Real.log x =
        (PiTower.tetration y 2 - PiTower.tetration x 2) * Real.log y +
          PiTower.tetration x 2 * (Real.log y - Real.log x) := by ring
    have hdiff2_nonneg : 0 ≤ PiTower.tetration y 2 - PiTower.tetration x 2 :=
      sub_nonneg.mpr (tetration_mono_of_one_le hx hxy 2)
    have hx2_nonneg : 0 ≤ PiTower.tetration x 2 := PiTower.tetration_nonneg hx0 2
    nlinarith
  have htet3_diff : PiTower.tetration y 3 - PiTower.tetration x 3 ≤ 9 * (y - x) := by
    have hexp3 : PiTower.tetration y 3 - PiTower.tetration x 3 ≤
        PiTower.tetration y 3 *
          (PiTower.tetration y 2 * Real.log y - PiTower.tetration x 2 * Real.log x) := by
      have h := exp_sub_exp_le (PiTower.tetration x 2 * Real.log x)
        (PiTower.tetration y 2 * Real.log y)
      rwa [← PiTower.tetration_exp_log hx0 2, ← PiTower.tetration_exp_log hy0 2] at h
    have hy3_nonneg : 0 ≤ PiTower.tetration y 3 := PiTower.tetration_nonneg hy0 3
    nlinarith
  -- Rung 4 difference
  have he4_diff : PiTower.tetration y 3 * Real.log y - PiTower.tetration x 3 * Real.log x ≤
      7 * (y - x) := by
    have hid : PiTower.tetration y 3 * Real.log y - PiTower.tetration x 3 * Real.log x =
        (PiTower.tetration y 3 - PiTower.tetration x 3) * Real.log y +
          PiTower.tetration x 3 * (Real.log y - Real.log x) := by ring
    have hdiff3_nonneg : 0 ≤ PiTower.tetration y 3 - PiTower.tetration x 3 :=
      sub_nonneg.mpr (tetration_mono_of_one_le hx hxy 3)
    have hx3_nonneg : 0 ≤ PiTower.tetration x 3 := PiTower.tetration_nonneg hx0 3
    nlinarith
  have hexp4 : PiTower.tetration y 4 - PiTower.tetration x 4 ≤
      PiTower.tetration y 4 *
        (PiTower.tetration y 3 * Real.log y - PiTower.tetration x 3 * Real.log x) := by
    have h := exp_sub_exp_le (PiTower.tetration x 3 * Real.log x)
      (PiTower.tetration y 3 * Real.log y)
    rwa [← PiTower.tetration_exp_log hx0 3, ← PiTower.tetration_exp_log hy0 3] at h
  have hy4_nonneg : 0 ≤ PiTower.tetration y 4 := PiTower.tetration_nonneg hy0 4
  nlinarith

/-- Two-sided `[1, 21]` bilipschitz inequality for `PiTower.tetration · 4` on `[1, 3 / 2]`. -/
theorem bilipschitz_tetration_four_on_Icc {x y : ℝ}
    (hx1 : 1 ≤ x) (hx2 : x ≤ 3 / 2) (hy1 : 1 ≤ y) (hy2 : y ≤ 3 / 2) :
    |x - y| ≤ |PiTower.tetration x 4 - PiTower.tetration y 4| ∧
      |PiTower.tetration x 4 - PiTower.tetration y 4| ≤ 21 * |x - y| := by
  refine ⟨abs_sub_le_abs_tetration_four_sub hx1 hy1, ?_⟩
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm x y, abs_sub_comm (PiTower.tetration x 4)]
    have hlo := tetration_mono_of_one_le hx1 hxy 4
    rw [abs_of_nonneg (sub_nonneg.mpr hlo), abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact tetration_four_sub_le_21_mul_sub hx1 hxy hy2
  · have hlo := tetration_mono_of_one_le hy1 hyx 4
    rw [abs_of_nonneg (sub_nonneg.mpr hlo), abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact tetration_four_sub_le_21_mul_sub hy1 hyx hx2

private theorem dirichlet_rat_approx (ξ : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ∃ r : ℚ, r.den ≤ N ∧ |(r : ℝ) - ξ| < 1 / ((r.den : ℝ) * (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let frac : ℝ → ℝ := fun t => t - (⌊t⌋ : ℝ)
  have hfrac_nonneg : ∀ t : ℝ, 0 ≤ frac t := fun t => sub_nonneg.mpr (Int.floor_le t)
  have hfrac_lt_one : ∀ t : ℝ, frac t < 1 := fun t =>
    sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t)
  let bin : Fin (N + 1) → Fin N := fun k =>
    ⟨⌊frac ((k : ℝ) * ξ) * (N : ℝ)⌋₊, by
      have hlt : frac ((k : ℝ) * ξ) * (N : ℝ) < (N : ℝ) := by
        calc frac ((k : ℝ) * ξ) * (N : ℝ) < 1 * (N : ℝ) :=
              mul_lt_mul_of_pos_right (hfrac_lt_one _) hN_pos
          _ = (N : ℝ) := one_mul _
      exact (Nat.floor_lt (mul_nonneg (hfrac_nonneg _) hN_pos.le)).mpr hlt⟩
  obtain ⟨u, v, huv_ne, huv_bin⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt bin (by simp)
  obtain ⟨j, i, hji, hbin_eq⟩ :
      ∃ j i : Fin (N + 1), (j : ℕ) < (i : ℕ) ∧ (bin j).1 = (bin i).1 := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv_ne) with hlt | hgt
    · exact ⟨u, v, hlt, congrArg Fin.val huv_bin⟩
    · exact ⟨v, u, hgt, (congrArg Fin.val huv_bin).symm⟩
  let b : ℕ := (bin i).1
  have hi_lo : (b : ℝ) ≤ frac ((i : ℝ) * ξ) * (N : ℝ) :=
    Nat.floor_le (mul_nonneg (hfrac_nonneg _) hN_pos.le)
  have hi_hi : frac ((i : ℝ) * ξ) * (N : ℝ) < (b : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hj_lo : (b : ℝ) ≤ frac ((j : ℝ) * ξ) * (N : ℝ) := by
    change ((bin i).1 : ℝ) ≤ _
    rw [← hbin_eq]
    exact Nat.floor_le (mul_nonneg (hfrac_nonneg _) hN_pos.le)
  have hj_hi : frac ((j : ℝ) * ξ) * (N : ℝ) < (b : ℝ) + 1 := by
    change _ < ((bin i).1 : ℝ) + 1
    rw [← hbin_eq]
    exact Nat.lt_floor_add_one _
  have habs_lt1 : |frac ((i : ℝ) * ξ) * (N : ℝ) - frac ((j : ℝ) * ξ) * (N : ℝ)| < 1 :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  let q : ℕ := (i : ℕ) - (j : ℕ)
  have hq_pos : 1 ≤ q := by omega
  have hq_le : q ≤ N := by
    have hi_lt : (i : ℕ) < N + 1 := i.2
    omega
  have hq_pos_R : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  let p : ℤ := ⌊(i : ℝ) * ξ⌋ - ⌊(j : ℝ) * ξ⌋
  have hdiff_eq :
      ((p : ℝ) - (q : ℝ) * ξ) * (N : ℝ) =
        -(frac ((i : ℝ) * ξ) * (N : ℝ) - frac ((j : ℝ) * ξ) * (N : ℝ)) := by
    have hq_cast : (q : ℝ) = ((i : ℕ) : ℝ) - ((j : ℕ) : ℝ) := Nat.cast_sub hji.le
    dsimp only [frac, p]
    rw [hq_cast]
    push_cast
    ring
  have hpq_lt1 : |(p : ℝ) - (q : ℝ) * ξ| * (N : ℝ) < 1 := by
    rw [← abs_of_pos hN_pos, ← abs_mul, hdiff_eq, abs_neg]
    exact habs_lt1
  let r : ℚ := (p : ℚ) / (q : ℚ)
  have hr_mul : r.num * (q : ℤ) = p * (r.den : ℤ) := by
    have h1 : r * (q : ℚ) = (p : ℚ) :=
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))
    have h2 : (r * (r.den : ℚ)) * (q : ℚ) = (p : ℚ) * (r.den : ℚ) := by
      calc (r * (r.den : ℚ)) * (q : ℚ) = (r * (q : ℚ)) * (r.den : ℚ) := by ring
        _ = (p : ℚ) * (r.den : ℚ) := by rw [h1]
    rw [Rat.mul_den_eq_num] at h2
    exact_mod_cast h2
  have hdvd : r.den ∣ q := by
    have habs_eq : r.num.natAbs * q = p.natAbs * r.den := by
      have h := congrArg Int.natAbs hr_mul
      simpa [Int.natAbs_mul] using h
    have hdvd_mul : r.den ∣ r.num.natAbs * q := ⟨p.natAbs, by linarith⟩
    exact r.reduced.symm.dvd_of_dvd_mul_left hdvd_mul
  have hrden_le_q : r.den ≤ q := Nat.le_of_dvd hq_pos hdvd
  refine ⟨r, le_trans hrden_le_q hq_le, ?_⟩
  have hr_cast : (r : ℝ) - ξ = ((p : ℝ) - (q : ℝ) * ξ) / (q : ℝ) := by
    dsimp only [r]
    push_cast
    field_simp [hq_pos_R.ne']
  have hlt_qN : |(r : ℝ) - ξ| < 1 / ((q : ℝ) * (N : ℝ)) := by
    rw [hr_cast, abs_div, abs_of_pos hq_pos_R, div_lt_div_iff₀ hq_pos_R (mul_pos hq_pos_R hN_pos)]
    nlinarith
  have hle_den : 1 / ((q : ℝ) * (N : ℝ)) ≤ 1 / ((r.den : ℝ) * (N : ℝ)) := by
    have hrden_pos : (0 : ℝ) < (r.den : ℝ) := Nat.cast_pos.mpr r.pos
    exact one_div_le_one_div_of_le (mul_pos hrden_pos hN_pos)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hrden_le_q) hN_pos.le)
  exact lt_of_lt_of_le hlt_qN hle_den

/-- Pure rational-tower quadratic Diophantine approximation predicate around a target value `y : ℝ`
(mentions only `PiTower.tetration (r : ℝ) 4`, never mentioning `superRoot4`, `trdeg`, or `Schanuel`). -/
def QuadraticTowerApproxAt (y C : ℝ) : Prop :=
  0 < C ∧ ∀ ε : ℝ, 0 < ε →
    ∃ r : ℚ, 1 < r ∧
      0 < |PiTower.tetration (r : ℝ) 4 - y| ∧
      |PiTower.tetration (r : ℝ) 4 - y| < ε ∧
      |PiTower.tetration (r : ℝ) 4 - y| ≤ C / (r.den : ℝ) ^ 2

/-- Any value `y = PiTower.tetration (r₀ : ℝ) 4` attained at a rational `r₀ ≥ 1` violates
`QuadraticTowerApproxAt y C` for EVERY `C : ℝ` (via `abs_sub_le_abs_tetration_four_sub` and Liouville gap). -/
theorem not_quadraticTowerApproxAt_of_tet4_rat (r₀ : ℚ) (hr₀ : 1 ≤ r₀) (C : ℝ) :
    ¬ QuadraticTowerApproxAt (PiTower.tetration (r₀ : ℝ) 4) C := by
  rintro ⟨hC_pos, happrox⟩
  let q₀ : ℕ := r₀.den
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr r₀.pos
  have hq₀_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast r₀.pos
  let ε : ℝ := 1 / ((C + 1) * (q₀ : ℝ) ^ 2)
  have hε_pos : 0 < ε := by positivity
  obtain ⟨r, hr1, hpos_diff, hlt_ε, hle_C⟩ := happrox ε hε_pos
  have hr_ne : r ≠ r₀ := by
    intro heq
    rw [heq, sub_self, abs_zero] at hpos_diff
    exact lt_irrefl 0 hpos_diff
  have hgap : 1 / ((r.den : ℝ) * (q₀ : ℝ)) ≤ |(r : ℝ) - (r₀ : ℝ)| := by
    have hden_pos : (0 : ℝ) < (r.den : ℝ) * (q₀ : ℝ) :=
      mul_pos (Nat.cast_pos.mpr r.pos) hq₀_pos
    let m : ℤ := r.num * (q₀ : ℤ) - r₀.num * (r.den : ℤ)
    have hm_ne : m ≠ 0 := by
      intro hm0
      apply hr_ne
      have h1 : (r * (r.den : ℚ)) * (q₀ : ℚ) = (r₀ * (q₀ : ℚ)) * (r.den : ℚ) := by
        rw [Rat.mul_den_eq_num r, Rat.mul_den_eq_num r₀]
        have hm_eq : r.num * (q₀ : ℤ) = r₀.num * (r.den : ℤ) := sub_eq_zero.mp hm0
        exact_mod_cast hm_eq
      have hdenQ : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_ne_zero
      have hq₀Q : (q₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r₀.den_ne_zero
      exact mul_right_cancel₀ hq₀Q (mul_right_cancel₀ hdenQ (by linear_combination h1))
    have hm_ge1 : (1 : ℝ) ≤ |(m : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hm_ne
    have hsub_eq : (r : ℝ) - (r₀ : ℝ) = (m : ℝ) / ((r.den : ℝ) * (q₀ : ℝ)) := by
      have h1 : (r : ℝ) * (r.den : ℝ) = (r.num : ℝ) := by exact_mod_cast Rat.mul_den_eq_num r
      have h2 : (r₀ : ℝ) * (q₀ : ℝ) = (r₀.num : ℝ) := by exact_mod_cast Rat.mul_den_eq_num r₀
      have hrden_ne : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_ne_zero
      rw [eq_div_iff hden_pos.ne']
      dsimp only [m]
      push_cast
      linear_combination (q₀ : ℝ) * h1 - (r.den : ℝ) * h2
    rw [hsub_eq, abs_div, abs_of_pos hden_pos]
    exact div_le_div_of_nonneg_right hm_ge1 hden_pos.le
  have hr1_R : (1 : ℝ) ≤ (r : ℝ) := (by exact_mod_cast hr1 : (1 : ℝ) < (r : ℝ)).le
  have hr₀_R : (1 : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hr₀
  have htet_lo : 1 / ((r.den : ℝ) * (q₀ : ℝ)) ≤
      |PiTower.tetration (r : ℝ) 4 - PiTower.tetration (r₀ : ℝ) 4| :=
    hgap.trans (abs_sub_le_abs_tetration_four_sub hr1_R hr₀_R)
  have hrden_pos : (0 : ℝ) < (r.den : ℝ) := Nat.cast_pos.mpr r.pos
  have hgt_rden : (C + 1) * (q₀ : ℝ) < (r.den : ℝ) := by
    have hlt := lt_of_le_of_lt htet_lo hlt_ε
    dsimp only [ε] at hlt
    have hmul := (one_div_lt_one_div (mul_pos hrden_pos hq₀_pos) (by positivity)).mp hlt
    nlinarith
  have hle_rden : (r.den : ℝ) ≤ C * (q₀ : ℝ) := by
    have hle := htet_lo.trans hle_C
    have hmul : (r.den : ℝ) ^ 2 ≤ C * ((r.den : ℝ) * (q₀ : ℝ)) := by
      have h1 := (div_le_div_iff₀ (mul_pos hrden_pos hq₀_pos) (sq_pos_of_pos hrden_pos)).mp hle
      linarith
    nlinarith
  nlinarith

/-- Non-Schanuel Diophantine backward reduction: `QuadraticTowerApproxAt 2 C` for ANY `C : ℝ`
implies `Irrational (superRoot4 2)`. -/
theorem irrational_superRoot4_two_of_quadratic_tower_approx {C : ℝ}
    (happrox : QuadraticTowerApproxAt 2 C) :
    Irrational (superRoot4 2) := by
  obtain ⟨ht1, hteq⟩ := superRoot4_spec (y := 2) (by norm_num)
  rintro ⟨r₀, hrt⟩
  have hr₀1 : (1 : ℚ) ≤ r₀ := by
    have hR : (1 : ℝ) ≤ (r₀ : ℝ) := by rw [hrt]; exact ht1.le
    exact_mod_cast hR
  rw [← hteq, ← hrt] at happrox
  exact not_quadraticTowerApproxAt_of_tet4_rat r₀ hr₀1 C happrox

/-- Exact Diophantine characterization of `Irrational (superRoot4 2)` in terms of rational
height-4 power towers alone (with explicit constant `C = 21` via Dirichlet + `[1, 21]` bilipschitz). -/
theorem irrational_superRoot4_two_iff_quadratic_tower_approx :
    Irrational (superRoot4 2) ↔ QuadraticTowerApproxAt 2 21 := by
  constructor
  · intro hirr
    obtain ⟨ht1, hteq⟩ := superRoot4_spec (y := 2) (by norm_num)
    obtain ⟨hlo_t, hhi_t⟩ := superRoot4_two_bounds
    refine ⟨by norm_num, fun ε hε => ?_⟩
    let δ : ℝ := min (ε / 21) (1 / 25)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
    let N : ℕ := ⌊1 / δ⌋₊ + 1
    have hN1 : 1 ≤ N := Nat.succ_pos _
    have hN_gt : 1 / δ < (N : ℝ) := by
      dsimp only [N]
      push_cast
      exact Nat.lt_floor_add_one (1 / δ)
    have hinvN_lt : 1 / (N : ℝ) < δ :=
      (one_div_lt hδ_pos (Nat.cast_pos.mpr hN1)).mp hN_gt
    obtain ⟨r, hr_den_le, hr_dist⟩ := dirichlet_rat_approx (superRoot4 2) N hN1
    have hrden_ge1 : (1 : ℝ) ≤ (r.den : ℝ) := by exact_mod_cast r.pos
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hdist_lt_δ : |(r : ℝ) - superRoot4 2| < δ := by
      have h1 : 1 / ((r.den : ℝ) * (N : ℝ)) ≤ 1 / (N : ℝ) :=
        one_div_le_one_div_of_le hN_pos (le_mul_of_one_le_left hN_pos.le hrden_ge1)
      exact lt_of_lt_of_le hr_dist (h1.trans hinvN_lt.le)
    have hdist_lt_25 : |(r : ℝ) - superRoot4 2| < 1 / 25 :=
      lt_of_lt_of_le hdist_lt_δ (min_le_right _ _)
    have habs_bounds := abs_lt.mp hdist_lt_25
    have hr_gt1_R : (1 : ℝ) < (r : ℝ) := by linarith
    have hr_le32_R : (r : ℝ) ≤ 3 / 2 := by linarith
    have hr_gt1 : (1 : ℚ) < r := by exact_mod_cast hr_gt1_R
    have hr_ne_t : (r : ℝ) ≠ superRoot4 2 := fun h => hirr ⟨r, h⟩
    have htet_ne : PiTower.tetration (r : ℝ) 4 ≠ 2 := by
      intro heq
      exact hr_ne_t (superRoot4_unique (by norm_num) hr_gt1_R heq)
    have hbilip := (bilipschitz_tetration_four_on_Icc hr_gt1_R.le hr_le32_R ht1.le
      (by linarith)).2
    rw [hteq] at hbilip
    have hdist_le_sq : |(r : ℝ) - superRoot4 2| ≤ 1 / (r.den : ℝ) ^ 2 := by
      have hrden_pos : (0 : ℝ) < (r.den : ℝ) := Nat.cast_pos.mpr r.pos
      have hrden_le_R : (r.den : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hr_den_le
      have hsq : 1 / ((r.den : ℝ) * (N : ℝ)) ≤ 1 / (r.den : ℝ) ^ 2 := by
        rw [sq]
        exact one_div_le_one_div_of_le (mul_pos hrden_pos hrden_pos)
          (mul_le_mul_of_nonneg_left hrden_le_R hrden_pos.le)
      exact hr_dist.le.trans hsq
    refine ⟨r, hr_gt1, abs_pos.mpr (sub_ne_zero.mpr htet_ne), ?_, ?_⟩
    · have hlt_ε21 : |(r : ℝ) - superRoot4 2| < ε / 21 :=
        lt_of_lt_of_le hdist_lt_δ (min_le_left _ _)
      linarith
    · calc |PiTower.tetration (r : ℝ) 4 - 2|
          ≤ 21 * |(r : ℝ) - superRoot4 2| := hbilip
        _ ≤ 21 * (1 / (r.den : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hdist_le_sq (by norm_num)
        _ = 21 / (r.den : ℝ) ^ 2 := by ring
  · exact irrational_superRoot4_two_of_quadratic_tower_approx

/-- O3 negative control at `65536 = ^4 2` (`superRoot4 65536 = 2 ∈ ℚ`): no constant `C` satisfies
`QuadraticTowerApproxAt 65536 C`. -/
theorem o3_not_quadratic_tower_approx_at_65536 (C : ℝ) :
    ¬ QuadraticTowerApproxAt 65536 C := by
  have h := not_quadraticTowerApproxAt_of_tet4_rat 2 (by norm_num) C
  rwa [Rat.cast_ofNat, tetration_two_four_eq] at h

end PiTower.Staging.W1B1T2Backward
