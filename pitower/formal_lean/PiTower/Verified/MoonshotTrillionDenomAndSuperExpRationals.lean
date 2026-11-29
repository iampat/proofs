import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PiTower.Verified.Defs
import PiTower.Verified.IntervalBounds
import PiTower.Verified.MoonshotFareySuperRootAndRationalExclusion
import PiTower.Verified.MoonshotSuperRootDichotomyAndBounds
import PiTower.Verified.Tet2Tet3NonInt

/-!
# Round 6 Moonshot Track `R6.M2e`: Two-Trillion / Half-Trillion Lean-Kernel Denominator Exclusions (`t_2 > 2.4 × 10^{12}`, `2^{2^{√2}} > 5.19 × 10^{11}`), Super-Exponential Rational Height-4 Non-Integrality Beyond `r = 2` (`15/8, 19/10, 21/10, 11/5, 9/4` up to 54 Digits), & Anisotropic Five-Exponentials Philippon Necessity

This module formalizes four connected moonshot results extending `MoonshotFareySuperRootAndRationalExclusion`
from `q ~ 10^4` past the half-trillion / two-trillion barrier and across the `r = 2` (`^4 2 = 65536`)
super-exponential rational height-4 threshold, together with the anisotropic `𝔾_a × 𝔾_m³` Philippon
necessity obstruction:

1. **62-Digit Størmer 7-Smooth Logarithmic Basis (`S0_HighPrecisionLogBasis`):**
   - Pure kernel-checked 66-digit enclosures of the unimodular Størmer 7-smooth unit-fraction
     ratios `126/125` (`u = 1/251`), `225/224` (`u = 1/449`), `2401/2400` (`u = 1/4801`), and
     `4375/4374` (`u = 1/8749`) via `log_one_add_div_one_sub_bounds`, yielding 62-digit enclosures
     `log_two_bounds_d62`, `log_three_bounds_d62`, `log_five_bounds_d62`, `log_seven_bounds_d62`,
     plus 42-digit `log_eleven_bounds_d42` via `9801/9800` (`u = 1/19601`, 5 terms).

2. **Two-Trillion (`q ≤ 2,406,306,770,199`) Gap-Free `(1, 3/2]` Exclusion & `t_2` Denominator Bound
   (`S1_TwoTrillionSuperRootAndGapFree`):**
   - Exploits the large partial quotient `a_{21} = 125` of `t_2 = superRoot4 2` via 3-term
     `log_ratio_bounds` around 7-smooth anchors to prove:
     `1747377566824 / 1207919145973 < superRoot4 2 < 1733589253813 / 1198387624227`
     with exact Farey determinant `1733589253813 * 1207919145973 - 1747377566824 * 1198387624227 = 1`
     (`superRoot4_two_farey_bounds_trillion`).
   - Deduces `superRoot4_two_ne_rat_den_le_2406306770199`, `tetration_four_ne_two_of_nonneg_rat_den_le_2406306770199`,
     and 100% gap-free `tetration_four_not_int_on_Ioc_three_half_den_le_2406306770199` across ALL
     rationals `r ∈ (1, 3 / 2]` with `r.den ≤ 2,406,306,770,199` (`> 2.406 × 10^{12}`).

3. **Half-Trillion (`q ≤ 519,851,026,750`) Lean-Kernel Bound on `2^{2^{√2}}` & Unified Half-Trillion
   Moonshot Package (`S2_HalfTrillionSqrt2AndPackage`):**
   - Certifies 28-digit `sqrt_two_bounds_d28` and adjacent Farey convergents (`k = 26, 27`)
     `897069001471 / 141428690434 < 2 ^ (2 ^ √2) < 2400297608162 / 378422336317` (det `= 1`,
     `two_tower_sqrt2_farey_bounds_d23`), yielding `two_tower_sqrt2_ne_rat_den_le_519851026750`.
   - Combines with `pi_rpow_pi_ne_rat_den_le_556647443347` and `superRoot4_two_ne_rat_den_le_2406306770199`
     into the unified `moonshot_half_trillion_denom_package`: for ALL `q : ℚ` with `q.den ≤ 500,000,000,000`,
     `π ^ π ≠ q`, `2 ^ (2 ^ √2) ≠ q`, AND `superRoot4 2 ≠ q`.

4. **Crossing the `r = 2` (`^4 2 = 65,536`) Barrier: Concrete Super-Exponential Rational Height-4
   Non-Integrality (`S3_SuperExpRationalHeight4NonInt`):**
   - Unconditional consecutive-integer brackets and non-integrality at:
     - `r = 15 / 8` (`127 < ^4 (15/8) < 128`),
     - `r = 19 / 10` (`281 < ^4 (19/10) < 282`),
     - `r = 21 / 10` (`> 2`, 11 digits: `84899120142 < ^4 (21/10) < 84899120143`),
     - `r = 11 / 5` (`> 2`, 30 digits / 99 bits: `710566566677394410586696108268 < ^4 (11/5) < ...69`),
     - `r = 9 / 4` (`> 2`, 54 digits / 179 bits: `564967375645824646850229991713387282476367207217543083 < ^4 (9/4) < ...84`).

5. **Anisotropic No-Shortcut Theorem for `𝔾_a × 𝔾_m³` Laurent Determinants & Mandatory `O3` Witnesses
   (`S4_AnisotropicPhilipponNecessityAndO3`):**
   - `anisotropic_one_point_jet_violates_laurent_rank` (plus `..._of_pairs`, `..._of_max`, and
     `philippon_gain_necessary_for_laurent_rank`): proves algebraically that any 1D per-point `W`-line
     jet threshold `d₀ + d₃ ≤ t` combined with 2D torus Tijdeman `d₁ + d₂ < s₁ + s₂`, `u`-tail `t < α`,
     and `ζ`-tail `(d₁ + d₂ + s₁ + s₂) / 2 ≤ α` strictly violates the Laurent low-rank requirement
     `2 * α ≤ d₀ + d₁ + d₂ + d₃` — proving Philippon's multi-point `+ s` gain is strictly necessary.
   - `O3` witnesses: `o3_philippon_scale_satisfies_laurent_rank` (`(18, 7, 7, 7, 18, 11, 11, 19)`),
     `o3_anisotropic_torus_hypothesis_necessary`, `o3_anisotropic_u_tail_hypothesis_necessary`,
     `o3_anisotropic_zeta_tail_hypothesis_necessary`, and exact mediant sharpness witnesses
     `o3_mediant_2406306770200_attained` and `o3_mediant_519851026751_attained`.

## O5 Novelty & Evidence Ledger (dated check 2026-11-29)
- 62-digit Størmer 7-smooth log basis, two-trillion `t_2` Farey bracket and gap-free `(1, 3/2]`
  height-4 exclusion (`q ≤ 2,406,306,770,199`), half-trillion `2^(2^√2)` bracket (`q ≤ 519,851,026,750`)
  and unified `5 × 10^{11}` moonshot package, super-exponential rational height-4 non-integrality
  beyond `r = 2` (`15/8, 19/10, 21/10, 11/5, 9/4` up to 54 digits), anisotropic `𝔾_a × 𝔾_m³`
  one-point jet no-shortcut theorem, and `O3` witnesses:
  **first formalization** (unconditional; zero conjectures).
- Prior art: C. Størmer (1897), J. Farey (1816), P. Philippon (1986, *Bull. Soc. Math. France* 114),
  M. Waldschmidt (2000, Grundlehren 326).
- Evidence class: **Lean kernel**. External / Human Gate: **no**. No `new mathematics` claim.
-/

namespace PiTower.MoonshotTrillionDenomAndSuperExpRationals

open Finset PiTower.MoonshotSuperRootDichotomyAndBounds
  PiTower.MoonshotFareySuperRootAndRationalExclusion

/-! ## Section 0: 62-Digit Størmer 7-Smooth Logarithmic Basis & Log-Chain Helpers -/

section S0_HighPrecisionLogBasis

/-- 66-digit enclosure of `Real.log (126 / 125)` via `u = 1 / 251` (`n = 14`). -/
theorem log_126_div_125_bounds_d66 :
    (7968169649176873510797339067844788430761916782062180311515152283 / (10 ^ 33 * 10 ^ 33) : ℝ) ≤ Real.log (126 / 125 : ℝ) ∧
      Real.log (126 / 125 : ℝ) ≤ (7968169649176873510797339067844788430761916782062180311515152284 / (10 ^ 33 * 10 ^ 33) : ℝ) := by
  have h := PiTower.log_one_add_div_one_sub_bounds (u := (1 / 251 : ℝ)) (by norm_num) (by norm_num) 14
  have heq : ((1 + (1 / 251 : ℝ)) / (1 - 1 / 251)) = 126 / 125 := by norm_num
  rw [heq] at h
  exact ⟨le_trans (by norm_num [Finset.sum_range_succ]) h.1,
    h.2.trans (by norm_num [Finset.sum_range_succ])⟩

/-- 66-digit enclosure of `Real.log (225 / 224)` via `u = 1 / 449` (`n = 13`). -/
theorem log_225_div_224_bounds_d66 :
    (4454350349380279800495789563364118331598422799396888231894252818 / (10 ^ 33 * 10 ^ 33) : ℝ) ≤ Real.log (225 / 224 : ℝ) ∧
      Real.log (225 / 224 : ℝ) ≤ (4454350349380279800495789563364118331598422799396888231894252819 / (10 ^ 33 * 10 ^ 33) : ℝ) := by
  have h := PiTower.log_one_add_div_one_sub_bounds (u := (1 / 449 : ℝ)) (by norm_num) (by norm_num) 13
  have heq : ((1 + (1 / 449 : ℝ)) / (1 - 1 / 449)) = 225 / 224 := by norm_num
  rw [heq] at h
  exact ⟨le_trans (by norm_num [Finset.sum_range_succ]) h.1,
    h.2.trans (by norm_num [Finset.sum_range_succ])⟩

/-- 66-digit enclosure of `Real.log (2401 / 2400)` via `u = 1 / 4801` (`n = 9`). -/
theorem log_2401_div_2400_bounds_d66 :
    (416579885216232738486463106935094472144980166383587674170435697 / (10 ^ 33 * 10 ^ 33) : ℝ) ≤ Real.log (2401 / 2400 : ℝ) ∧
      Real.log (2401 / 2400 : ℝ) ≤ (416579885216232738486463106935094472144980166383587674170435698 / (10 ^ 33 * 10 ^ 33) : ℝ) := by
  have h := PiTower.log_one_add_div_one_sub_bounds (u := (1 / 4801 : ℝ)) (by norm_num) (by norm_num) 9
  have heq : ((1 + (1 / 4801 : ℝ)) / (1 - 1 / 4801)) = 2401 / 2400 := by norm_num
  rw [heq] at h
  exact ⟨le_trans (by norm_num [Finset.sum_range_succ]) h.1,
    h.2.trans (by norm_num [Finset.sum_range_succ])⟩

/-- 66-digit enclosure of `Real.log (4375 / 4374)` via `u = 1 / 8749` (`n = 8`). -/
theorem log_4375_div_4374_bounds_d66 :
    (228597555001654324441296432073787131556107536430659846441370878 / (10 ^ 33 * 10 ^ 33) : ℝ) ≤ Real.log (4375 / 4374 : ℝ) ∧
      Real.log (4375 / 4374 : ℝ) ≤ (228597555001654324441296432073787131556107536430659846441370879 / (10 ^ 33 * 10 ^ 33) : ℝ) := by
  have h := PiTower.log_one_add_div_one_sub_bounds (u := (1 / 8749 : ℝ)) (by norm_num) (by norm_num) 8
  have heq : ((1 + (1 / 8749 : ℝ)) / (1 - 1 / 8749)) = 4375 / 4374 := by norm_num
  rw [heq] at h
  exact ⟨le_trans (by norm_num [Finset.sum_range_succ]) h.1,
    h.2.trans (by norm_num [Finset.sum_range_succ])⟩

private lemma stormer_log_equations :
    Real.log (126 / 125 : ℝ) = Real.log 2 + 2 * Real.log 3 - 3 * Real.log 5 + Real.log 7 ∧
    Real.log (225 / 224 : ℝ) = -5 * Real.log 2 + 2 * Real.log 3 + 2 * Real.log 5 - Real.log 7 ∧
    Real.log (2401 / 2400 : ℝ) = -5 * Real.log 2 - Real.log 3 - 2 * Real.log 5 + 4 * Real.log 7 ∧
    Real.log (4375 / 4374 : ℝ) = -Real.log 2 - 7 * Real.log 3 + 4 * Real.log 5 + Real.log 7 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hs : (126 / 125 : ℝ) = (2 * (3 : ℝ) ^ 2 * 7) / (5 : ℝ) ^ 3 := by norm_num
    rw [hs, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  · have hs : (225 / 224 : ℝ) = ((3 : ℝ) ^ 2 * (5 : ℝ) ^ 2) / ((2 : ℝ) ^ 5 * 7) := by norm_num
    rw [hs, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  · have hs : (2401 / 2400 : ℝ) = (7 : ℝ) ^ 4 / ((2 : ℝ) ^ 5 * 3 * (5 : ℝ) ^ 2) := by norm_num
    rw [hs, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  · have hs : (4375 / 4374 : ℝ) = ((5 : ℝ) ^ 4 * 7) / (2 * (3 : ℝ) ^ 7) := by norm_num
    rw [hs, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast; ring

/-- 62-decimal-digit enclosure of `Real.log 2` from the unimodular Størmer 7-smooth basis. -/
theorem log_two_bounds_d62 :
    (69314718055994530941723212145817656807550013436025525412068000 / 10 ^ 62 : ℝ) ≤ Real.log 2 ∧
      Real.log 2 ≤ (69314718055994530941723212145817656807550013436025525412068001 / 10 ^ 62 : ℝ) := by
  obtain ⟨e1, e2, e3, e4⟩ := stormer_log_equations
  have hlin : Real.log 2 = 72 * Real.log (126 / 125 : ℝ) + 27 * Real.log (225 / 224 : ℝ) -
      19 * Real.log (2401 / 2400 : ℝ) + 31 * Real.log (4375 / 4374 : ℝ) := by
    linarith only [e1, e2, e3, e4]
  have b1 := log_126_div_125_bounds_d66
  have b2 := log_225_div_224_bounds_d66
  have b3 := log_2401_div_2400_bounds_d66
  have b4 := log_4375_div_4374_bounds_d66
  constructor
  · rw [hlin]; linarith only [b1.1, b2.1, b3.2, b4.1]
  · rw [hlin]; linarith only [b1.2, b2.2, b3.1, b4.2]

/-- 28-decimal-digit enclosure of `Real.log 2` (compact specialization of `log_two_bounds_d62`). -/
theorem log_two_bounds_d28 :
    (6931471805599453094172321214 / 10 ^ 28 : ℝ) ≤ Real.log 2 ∧
      Real.log 2 ≤ (6931471805599453094172321215 / 10 ^ 28 : ℝ) := by
  have h := log_two_bounds_d62
  constructor
  · exact le_trans (by norm_num) h.1
  · exact h.2.trans (by norm_num)

/-- 62-decimal-digit enclosure of `Real.log 3` from the unimodular Størmer 7-smooth basis. -/
theorem log_three_bounds_d62 :
    (109861228866810969139524523692252570464749055782274945173469433 / 10 ^ 62 : ℝ) ≤ Real.log 3 ∧
      Real.log 3 ≤ (109861228866810969139524523692252570464749055782274945173469434 / 10 ^ 62 : ℝ) := by
  obtain ⟨e1, e2, e3, e4⟩ := stormer_log_equations
  have hlin : Real.log 3 = 114 * Real.log (126 / 125 : ℝ) + 43 * Real.log (225 / 224 : ℝ) -
      30 * Real.log (2401 / 2400 : ℝ) + 49 * Real.log (4375 / 4374 : ℝ) := by
    linarith only [e1, e2, e3, e4]
  have b1 := log_126_div_125_bounds_d66
  have b2 := log_225_div_224_bounds_d66
  have b3 := log_2401_div_2400_bounds_d66
  have b4 := log_4375_div_4374_bounds_d66
  constructor
  · rw [hlin]; linarith only [b1.1, b2.1, b3.2, b4.1]
  · rw [hlin]; linarith only [b1.2, b2.2, b3.1, b4.2]

/-- 62-decimal-digit enclosure of `Real.log 5` from the unimodular Størmer 7-smooth basis. -/
theorem log_five_bounds_d62 :
    (160943791243410037460075933322618763952560135426851772191264789 / 10 ^ 62 : ℝ) ≤ Real.log 5 ∧
      Real.log 5 ≤ (160943791243410037460075933322618763952560135426851772191264790 / 10 ^ 62 : ℝ) := by
  obtain ⟨e1, e2, e3, e4⟩ := stormer_log_equations
  have hlin : Real.log 5 = 167 * Real.log (126 / 125 : ℝ) + 63 * Real.log (225 / 224 : ℝ) -
      44 * Real.log (2401 / 2400 : ℝ) + 72 * Real.log (4375 / 4374 : ℝ) := by
    linarith only [e1, e2, e3, e4]
  have b1 := log_126_div_125_bounds_d66
  have b2 := log_225_div_224_bounds_d66
  have b3 := log_2401_div_2400_bounds_d66
  have b4 := log_4375_div_4374_bounds_d66
  constructor
  · rw [hlin]; linarith only [b1.1, b2.1, b3.2, b4.1]
  · rw [hlin]; linarith only [b1.2, b2.2, b3.1, b4.2]

/-- 62-decimal-digit enclosure of `Real.log 7` from the unimodular Størmer 7-smooth basis. -/
theorem log_seven_bounds_d62 :
    (194591014905531330510535274344317972963708472958186118845939014 / 10 ^ 62 : ℝ) ≤ Real.log 7 ∧
      Real.log 7 ≤ (194591014905531330510535274344317972963708472958186118845939016 / 10 ^ 62 : ℝ) := by
  obtain ⟨e1, e2, e3, e4⟩ := stormer_log_equations
  have hlin : Real.log 7 = 202 * Real.log (126 / 125 : ℝ) + 76 * Real.log (225 / 224 : ℝ) -
      53 * Real.log (2401 / 2400 : ℝ) + 87 * Real.log (4375 / 4374 : ℝ) := by
    linarith only [e1, e2, e3, e4]
  have b1 := log_126_div_125_bounds_d66
  have b2 := log_225_div_224_bounds_d66
  have b3 := log_2401_div_2400_bounds_d66
  have b4 := log_4375_div_4374_bounds_d66
  constructor
  · rw [hlin]; linarith only [b1.1, b2.1, b3.2, b4.1]
  · rw [hlin]; linarith only [b1.2, b2.2, b3.1, b4.2]

/-- 42-decimal-digit enclosure of `Real.log 11` via `9801 / 9800 = 3^4 * 11^2 / (2^3 * 5^2 * 7^2)`
(`u = 1 / 19601`, 5 terms). -/
theorem log_eleven_bounds_d42 :
    (2397895272798370544061943577965129299821706 / 10 ^ 42 : ℝ) ≤ Real.log 11 ∧
      Real.log 11 ≤ (2397895272798370544061943577965129299821707 / 10 ^ 42 : ℝ) := by
  have h := PiTower.log_one_add_div_one_sub_bounds (u := (1 / 19601 : ℝ)) (by norm_num) (by norm_num) 5
  have heq : ((1 + (1 / 19601 : ℝ)) / (1 - 1 / 19601)) = 9801 / 9800 := by norm_num
  rw [heq] at h
  have h98_lo : (102035610516566040947585907096975681503368 / (10 ^ 22 * 10 ^ 23) : ℝ) ≤ Real.log (9801 / 9800 : ℝ) :=
    le_trans (by norm_num [Finset.sum_range_succ]) h.1
  have h98_hi : Real.log (9801 / 9800 : ℝ) ≤ (102035610516566040947585907096975681503369 / (10 ^ 22 * 10 ^ 23) : ℝ) :=
    h.2.trans (by norm_num [Finset.sum_range_succ])
  have hlog98 : Real.log (9801 / 9800 : ℝ) =
      4 * Real.log 3 + 2 * Real.log 11 - 3 * Real.log 2 - 2 * Real.log 5 - 2 * Real.log 7 := by
    have hs : (9801 / 9800 : ℝ) = ((3 : ℝ) ^ 4 * (11 : ℝ) ^ 2) / ((2 : ℝ) ^ 3 * (5 : ℝ) ^ 2 * (7 : ℝ) ^ 2) := by
      norm_num
    rw [hs, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hl2 := log_two_bounds_d62
  have hl3 := log_three_bounds_d62
  have hl5 := log_five_bounds_d62
  have hl7 := log_seven_bounds_d62
  constructor
  · linarith only [hlog98, h98_lo, hl2.1, hl3.2, hl5.1, hl7.1]
  · linarith only [hlog98, h98_hi, hl2.2, hl3.1, hl5.2, hl7.2]

/-- Pure-logarithm upper-bound propagation for `PiTower.tetration x 4 < y`. -/
theorem tetration_four_lt_of_log_chain {x u2 u3 y : ℝ}
    (hx : 1 < x) (hu2 : 0 < u2) (hu3 : 0 < u3) (hy : 0 < y)
    (h1 : x * Real.log x < Real.log u2)
    (h2 : u2 * Real.log x < Real.log u3)
    (h3 : u3 * Real.log x < Real.log y) :
    PiTower.tetration x 4 < y := by
  have hxpos : 0 < x := lt_trans zero_lt_one hx
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have ht2 : PiTower.tetration x 2 < u2 := by
    rw [PiTower.tetration_exp_log hxpos 1, PiTower.tetration_one]
    exact (Real.exp_lt_exp.mpr h1).trans_eq (Real.exp_log hu2)
  have ht3 : PiTower.tetration x 3 < u3 := by
    rw [PiTower.tetration_exp_log hxpos 2]
    have hmul : PiTower.tetration x 2 * Real.log x < Real.log u3 :=
      (mul_lt_mul_of_pos_right ht2 hlogx).trans h2
    exact (Real.exp_lt_exp.mpr hmul).trans_eq (Real.exp_log hu3)
  rw [PiTower.tetration_exp_log hxpos 3]
  have hmul : PiTower.tetration x 3 * Real.log x < Real.log y :=
    (mul_lt_mul_of_pos_right ht3 hlogx).trans h3
  exact (Real.exp_lt_exp.mpr hmul).trans_eq (Real.exp_log hy)

/-- Pure-logarithm lower-bound propagation for `y < PiTower.tetration x 4`. -/
theorem lt_tetration_four_of_log_chain {x l2 l3 y : ℝ}
    (hx : 1 < x) (hl2 : 0 < l2) (hl3 : 0 < l3) (hy : 0 < y)
    (h1 : Real.log l2 < x * Real.log x)
    (h2 : Real.log l3 < l2 * Real.log x)
    (h3 : Real.log y < l3 * Real.log x) :
    y < PiTower.tetration x 4 := by
  have hxpos : 0 < x := lt_trans zero_lt_one hx
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have ht2 : l2 < PiTower.tetration x 2 := by
    rw [PiTower.tetration_exp_log hxpos 1, PiTower.tetration_one]
    exact (Real.exp_log hl2).symm.trans_lt (Real.exp_lt_exp.mpr h1)
  have ht3 : l3 < PiTower.tetration x 3 := by
    rw [PiTower.tetration_exp_log hxpos 2]
    have hmul : Real.log l3 < PiTower.tetration x 2 * Real.log x :=
      h2.trans (mul_lt_mul_of_pos_right ht2 hlogx)
    exact (Real.exp_log hl3).symm.trans_lt (Real.exp_lt_exp.mpr hmul)
  rw [PiTower.tetration_exp_log hxpos 3]
  have hmul : Real.log y < PiTower.tetration x 3 * Real.log x :=
    h3.trans (mul_lt_mul_of_pos_right ht3 hlogx)
  exact (Real.exp_log hy).symm.trans_lt (Real.exp_lt_exp.mpr hmul)

/-- Pure-logarithm lower-bound helper for `a < b ^ (b ^ c)`. -/
theorem lt_rpow_rpow_of_log_chain {a m b c : ℝ}
    (ha : 0 < a) (hm : 0 < m) (hb : 1 < b)
    (h1 : Real.log a < m * Real.log b)
    (h2 : Real.log m < c * Real.log b) :
    a < b ^ (b ^ c) := by
  have hbpos : 0 < b := lt_trans zero_lt_one hb
  have hlogb : 0 < Real.log b := Real.log_pos hb
  have hm_lt : m < b ^ c := by
    rw [Real.rpow_def_of_pos hbpos, mul_comm]
    exact (Real.exp_log hm).symm.trans_lt (Real.exp_lt_exp.mpr h2)
  rw [Real.rpow_def_of_pos hbpos, mul_comm]
  have hmul : Real.log a < (b ^ c) * Real.log b :=
    h1.trans (mul_lt_mul_of_pos_right hm_lt hlogb)
  exact (Real.exp_log ha).symm.trans_lt (Real.exp_lt_exp.mpr hmul)

/-- Pure-logarithm upper-bound helper for `b ^ (b ^ c) < d`. -/
theorem rpow_rpow_lt_of_log_chain {m d b c : ℝ}
    (hm : 0 < m) (hd : 0 < d) (hb : 1 < b)
    (h1 : c * Real.log b < Real.log m)
    (h2 : m * Real.log b < Real.log d) :
    b ^ (b ^ c) < d := by
  have hbpos : 0 < b := lt_trans zero_lt_one hb
  have hlogb : 0 < Real.log b := Real.log_pos hb
  have hlt_m : b ^ c < m := by
    rw [Real.rpow_def_of_pos hbpos, mul_comm]
    exact (Real.exp_lt_exp.mpr h1).trans_eq (Real.exp_log hm)
  rw [Real.rpow_def_of_pos hbpos, mul_comm]
  have hmul : (b ^ c) * Real.log b < Real.log d :=
    (mul_lt_mul_of_pos_right hlt_m hlogb).trans h2
  exact (Real.exp_lt_exp.mpr hmul).trans_eq (Real.exp_log hd)

end S0_HighPrecisionLogBasis

/-! ## Section 1: Two-Trillion (`q ≤ 2,406,306,770,199`) Gap-Free `(1, 3/2]` Exclusion & `t_2` Denominator Bound -/

section S1_TwoTrillionSuperRootAndGapFree

/-- Certified upper bound `PiTower.tetration (1747377566824 / 1207919145973) 4 < 2` (`k = 22`
convergent of `t_2 = superRoot4 2`, `diff ≈ -1.916e-25`). -/
theorem tetration_1747377566824_div_1207919145973_four_lt_two :
    PiTower.tetration (1747377566824 / 1207919145973 : ℝ) 4 < 2 := by
  have hl2 := log_two_bounds_d62
  have hl2s := log_two_bounds_d28
  have hl3 := log_three_bounds_d62
  have hl5 := log_five_bounds_d62
  have hl7 := log_seven_bounds_d62
  have hr_x1 := PiTower.log_ratio_bounds (a := (3494994464877424173 : ℝ)) (b := 3494755133648000000) (by norm_num) (by norm_num) 3
  have hr_x1_b : (6848063042721688360056876 / 10 ^ 29 : ℝ) ≤ Real.log (3494994464877424173 / 3494755133648000000 : ℝ) :=
    le_trans (by norm_num [Finset.sum_range_succ]) hr_x1.1
  have hlog_x1_eq : Real.log ((1747377566824 / 1207919145973 : ℝ)) = -7 * Real.log 2 + 10 * Real.log 3 - 6 * Real.log 5 + 2 * Real.log 7 - Real.log (3494994464877424173 / 3494755133648000000 : ℝ) := by
    have hsplit : ((1747377566824 / 1207919145973 : ℝ)) = (((3 : ℝ) ^ 10 * (7 : ℝ) ^ 2) / ((2 : ℝ) ^ 7 * (5 : ℝ) ^ 6)) / (3494994464877424173 / 3494755133648000000 : ℝ) := by norm_num
    conv_lhs => rw [hsplit]
    rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_x1_hi : Real.log ((1747377566824 / 1207919145973 : ℝ)) ≤ (3692169656370768937543764378 / 10 ^ 28 : ℝ) := by
    rw [hlog_x1_eq]; linarith only [hl2.1, hl3.2, hl5.1, hl7.2, hr_x1_b]
  set u2 : ℝ := ((2 : ℝ) ^ 12 / (7 : ℝ) ^ 4) / (25144243124412 / 25143846373259 : ℝ)
  set u3 : ℝ := ((5 : ℝ) ^ 12 / ((2 : ℝ) ^ 15 * (3 : ℝ) ^ 4 * (7 : ℝ) ^ 2)) * (7554359821311 / 7553754617662 : ℝ)
  have hr_u2 := PiTower.log_ratio_bounds (a := (25144243124412 : ℝ)) (b := 25143846373259) (by norm_num) (by norm_num) 3
  have hr_u2_b : Real.log (25144243124412 / 25143846373259 : ℝ) ≤ (1577913008711960526742962 / 10 ^ 29 : ℝ) :=
    hr_u2.2.trans (by norm_num [Finset.sum_range_succ])
  have hlog_u2_eq : Real.log (u2) = 12 * Real.log 2 - 4 * Real.log 7 - Real.log (25144243124412 / 25143846373259 : ℝ) := by
    dsimp only [u2]
    rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_u2_lo : (5341097913680033729801070541 / 10 ^ 28 : ℝ) ≤ Real.log (u2) := by
    rw [hlog_u2_eq]; linarith only [hl2.1, hl7.2, hr_u2_b]
  have hr_u3 := PiTower.log_ratio_bounds (a := (7554359821311 : ℝ)) (b := 7553754617662) (by norm_num) (by norm_num) 3
  have hr_u3_b : (8011637081097656278409990 / 10 ^ 29 : ℝ) ≤ Real.log (7554359821311 / 7553754617662 : ℝ) :=
    le_trans (by norm_num [Finset.sum_range_succ]) hr_u3.1
  have hlog_u3_eq : Real.log (u3) = -15 * Real.log 2 - 4 * Real.log 3 + 12 * Real.log 5 - 2 * Real.log 7 + Real.log (7554359821311 / 7553754617662 : ℝ) := by
    dsimp only [u3]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_u3_lo : (6298579043977704547217278421 / 10 ^ 28 : ℝ) ≤ Real.log (u3) := by
    rw [hlog_u3_eq]; linarith only [hl2.2, hl3.2, hl5.1, hl7.2, hr_u3_b]
  have h1 : (1747377566824 / 1207919145973 : ℝ) * Real.log (1747377566824 / 1207919145973 : ℝ) < Real.log u2 := by
    have hm : (1747377566824 / 1207919145973 : ℝ) * Real.log (1747377566824 / 1207919145973 : ℝ) ≤
        (1747377566824 / 1207919145973 : ℝ) * (3692169656370768937543764378 / 10 ^ 28 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_x1_hi (by norm_num)
    have hn : (1747377566824 / 1207919145973 : ℝ) * (3692169656370768937543764378 / 10 ^ 28 : ℝ) <
        (5341097913680033729801070541 / 10 ^ 28 : ℝ) := by norm_num
    exact lt_of_le_of_lt hm (lt_of_lt_of_le hn hlog_u2_lo)
  have h2 : u2 * Real.log (1747377566824 / 1207919145973 : ℝ) < Real.log u3 := by
    have hm : u2 * Real.log (1747377566824 / 1207919145973 : ℝ) ≤
        u2 * (3692169656370768937543764378 / 10 ^ 28 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_x1_hi (by positivity)
    have hn : u2 * (3692169656370768937543764378 / 10 ^ 28 : ℝ) < (6298579043977704547217278421 / 10 ^ 28 : ℝ) := by
      norm_num [u2]
    exact lt_of_le_of_lt hm (lt_of_lt_of_le hn hlog_u3_lo)
  have h3 : u3 * Real.log (1747377566824 / 1207919145973 : ℝ) < Real.log 2 := by
    have hm : u3 * Real.log (1747377566824 / 1207919145973 : ℝ) ≤
        u3 * (3692169656370768937543764378 / 10 ^ 28 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_x1_hi (by positivity)
    have hn : u3 * (3692169656370768937543764378 / 10 ^ 28 : ℝ) < (6931471805599453094172321214 / 10 ^ 28 : ℝ) := by
      norm_num [u3]
    exact lt_of_le_of_lt hm (lt_of_lt_of_le hn hl2s.1)
  exact tetration_four_lt_of_log_chain
    (x := 1747377566824 / 1207919145973) (u2 := u2) (u3 := u3) (y := 2)
    (by norm_num) (by positivity) (by positivity) (by norm_num) h1 h2 h3

/-- Certified lower bound `2 < PiTower.tetration (1733589253813 / 1198387624227) 4` (`k = 21`
convergent of `t_2 = superRoot4 2`, `diff ≈ +4.992e-25`). -/
theorem two_lt_tetration_1733589253813_div_1198387624227_four :
    (2 : ℝ) < PiTower.tetration (1733589253813 / 1198387624227 : ℝ) 4 := by
  have hl2 := log_two_bounds_d62
  have hl2s := log_two_bounds_d28
  have hl3 := log_three_bounds_d62
  have hl5 := log_five_bounds_d62
  have hl7 := log_seven_bounds_d62
  have hr_x2 := PiTower.log_ratio_bounds (a := (3467415950326026027 : ℝ)) (b := 3467178507626000000) (by norm_num) (by norm_num) 3
  have hr_x2_b : Real.log (3467415950326026027 / 3467178507626000000 : ℝ) ≤ (6848063042721688360009122 / 10 ^ 29 : ℝ) :=
    hr_x2.2.trans (by norm_num [Finset.sum_range_succ])
  have hlog_x2_eq : Real.log ((1733589253813 / 1198387624227 : ℝ)) = -7 * Real.log 2 + 10 * Real.log 3 - 6 * Real.log 5 + 2 * Real.log 7 - Real.log (3467415950326026027 / 3467178507626000000 : ℝ) := by
    have hsplit : ((1733589253813 / 1198387624227 : ℝ)) = (((3 : ℝ) ^ 10 * (7 : ℝ) ^ 2) / ((2 : ℝ) ^ 7 * (5 : ℝ) ^ 6)) / (3467415950326026027 / 3467178507626000000 : ℝ) := by norm_num
    conv_lhs => rw [hsplit]
    rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_x2_lo : (3692169656370768937543769153 / 10 ^ 28 : ℝ) ≤ Real.log ((1733589253813 / 1198387624227 : ℝ)) := by
    rw [hlog_x2_eq]; linarith only [hl2.2, hl3.1, hl5.2, hl7.1, hr_x2_b]
  set l2 : ℝ := ((2 : ℝ) ^ 12 / (7 : ℝ) ^ 4) / (2613753366502 / 2613712124073 : ℝ)
  set l3 : ℝ := ((5 : ℝ) ^ 12 / ((2 : ℝ) ^ 15 * (3 : ℝ) ^ 4 * (7 : ℝ) ^ 2)) * (7541634995828 / 7541030811605 : ℝ)
  have hr_l2 := PiTower.log_ratio_bounds (a := (2613753366502 : ℝ)) (b := 2613712124073) (by norm_num) (by norm_num) 3
  have hr_l2_b : (1577913008711960526654708 / 10 ^ 29 : ℝ) ≤ Real.log (2613753366502 / 2613712124073 : ℝ) :=
    le_trans (by norm_num [Finset.sum_range_succ]) hr_l2.1
  have hlog_l2_eq : Real.log (l2) = 12 * Real.log 2 - 4 * Real.log 7 - Real.log (2613753366502 / 2613712124073 : ℝ) := by
    dsimp only [l2]
    rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_l2_hi : Real.log (l2) ≤ (5341097913680033729801079367 / 10 ^ 28 : ℝ) := by
    rw [hlog_l2_eq]; linarith only [hl2.2, hl7.1, hr_l2_b]
  have hr_l3 := PiTower.log_ratio_bounds (a := (7541634995828 : ℝ)) (b := 7541030811605) (by norm_num) (by norm_num) 3
  have hr_l3_b : Real.log (7541634995828 / 7541030811605 : ℝ) ≤ (8011637081097656278376638 / 10 ^ 29 : ℝ) :=
    hr_l3.2.trans (by norm_num [Finset.sum_range_succ])
  have hlog_l3_eq : Real.log (l3) = -15 * Real.log 2 - 4 * Real.log 3 + 12 * Real.log 5 - 2 * Real.log 7 + Real.log (7541634995828 / 7541030811605 : ℝ) := by
    dsimp only [l3]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_l3_hi : Real.log (l3) ≤ (6298579043977704547217275087 / 10 ^ 28 : ℝ) := by
    rw [hlog_l3_eq]; linarith only [hl2.1, hl3.1, hl5.2, hl7.1, hr_l3_b]
  have h1 : Real.log l2 < (1733589253813 / 1198387624227 : ℝ) * Real.log (1733589253813 / 1198387624227 : ℝ) := by
    have hm : (1733589253813 / 1198387624227 : ℝ) * (3692169656370768937543769153 / 10 ^ 28 : ℝ) ≤
        (1733589253813 / 1198387624227 : ℝ) * Real.log (1733589253813 / 1198387624227 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_x2_lo (by norm_num)
    have hn : (5341097913680033729801079367 / 10 ^ 28 : ℝ) <
        (1733589253813 / 1198387624227 : ℝ) * (3692169656370768937543769153 / 10 ^ 28 : ℝ) := by norm_num
    exact lt_of_le_of_lt hlog_l2_hi (lt_of_lt_of_le hn hm)
  have h2 : Real.log l3 < l2 * Real.log (1733589253813 / 1198387624227 : ℝ) := by
    have hm : l2 * (3692169656370768937543769153 / 10 ^ 28 : ℝ) ≤
        l2 * Real.log (1733589253813 / 1198387624227 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_x2_lo (by positivity)
    have hn : (6298579043977704547217275087 / 10 ^ 28 : ℝ) < l2 * (3692169656370768937543769153 / 10 ^ 28 : ℝ) := by
      norm_num [l2]
    exact lt_of_le_of_lt hlog_l3_hi (lt_of_lt_of_le hn hm)
  have h3 : Real.log 2 < l3 * Real.log (1733589253813 / 1198387624227 : ℝ) := by
    have hm : l3 * (3692169656370768937543769153 / 10 ^ 28 : ℝ) ≤
        l3 * Real.log (1733589253813 / 1198387624227 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_x2_lo (by positivity)
    have hn : (6931471805599453094172321215 / 10 ^ 28 : ℝ) < l3 * (3692169656370768937543769153 / 10 ^ 28 : ℝ) := by
      norm_num [l3]
    exact lt_of_le_of_lt hl2s.2 (lt_of_lt_of_le hn hm)
  exact lt_tetration_four_of_log_chain
    (x := 1733589253813 / 1198387624227) (l2 := l2) (l3 := l3) (y := 2)
    (by norm_num) (by positivity) (by positivity) (by norm_num) h1 h2 h3

/-- **Two-Trillion Farey-Convergent Bracket (`k = 22, 21`, `a_{21} = 125`) for `t_2 = superRoot4 2`:**
`1747377566824 / 1207919145973 < superRoot4 2 < 1733589253813 / 1198387624227`,
with exact Farey determinant `1733589253813 * 1207919145973 - 1747377566824 * 1198387624227 = 1`. -/
theorem superRoot4_two_farey_bounds_trillion :
    (1747377566824 : ℝ) / 1207919145973 < superRoot4 2 ∧
      superRoot4 2 < (1733589253813 : ℝ) / 1198387624227 :=
  ⟨(lt_superRoot4_iff (by norm_num) (by norm_num)).mpr
      tetration_1747377566824_div_1207919145973_four_lt_two,
   (superRoot4_lt_iff (by norm_num) (by norm_num)).mpr
      two_lt_tetration_1733589253813_div_1198387624227_four⟩

/-- **Two-Trillion Lean-Kernel Denominator Exclusion for `t_2 = superRoot4 2` (`q ≤ 2,406,306,770,199`):**
No rational number `r` with `r.den ≤ 2,406,306,770,199` equals `superRoot4 2`. -/
theorem superRoot4_two_ne_rat_den_le_2406306770199 :
    ∀ r : ℚ, r.den ≤ 2406306770199 → superRoot4 2 ≠ (r : ℝ) := by
  intro r hr
  obtain ⟨hlo, hhi⟩ := superRoot4_two_farey_bounds_trillion
  exact farey_ne_rat_of_strict_bracket
    (p₁ := 1747377566824) (q₁ := 1207919145973)
    (p₂ := 1733589253813) (q₂ := 1198387624227)
    (by norm_num) (by norm_num) (by norm_num) hlo hhi (by omega)

/-- **Two-Trillion Non-Negative Rational Exclusion for `^4 r = 2` (`q ≤ 2,406,306,770,199`):**
No non-negative rational `r : ℚ` with `r.den ≤ 2,406,306,770,199` satisfies `PiTower.tetration (r : ℝ) 4 = 2`. -/
theorem tetration_four_ne_two_of_nonneg_rat_den_le_2406306770199 :
    ∀ r : ℚ, 0 ≤ r → r.den ≤ 2406306770199 → PiTower.tetration (r : ℝ) 4 ≠ 2 := by
  intro r hr0 hden
  by_cases hr1 : 1 < r
  · intro heq
    have hr1_R : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
    have hsr : (r : ℝ) = superRoot4 2 := superRoot4_unique (by norm_num) hr1_R heq
    exact superRoot4_two_ne_rat_den_le_2406306770199 r hden hsr.symm
  · push Not at hr1
    rcases eq_or_lt_of_le hr0 with rfl | hrpos
    · have h0 : PiTower.tetration (0 : ℝ) 4 = 1 := by simp [PiTower.tetration]
      rw [Rat.cast_zero, h0]; norm_num
    · have hrpos_R : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrpos
      have hrle1_R : (r : ℝ) ≤ 1 := by exact_mod_cast hr1
      have h2_le : PiTower.tetration (r : ℝ) 2 ≤ 1 := by
        rw [PiTower.tetration_two]
        exact Real.rpow_le_one hrpos_R.le hrle1_R hrpos_R.le
      have h3_le : PiTower.tetration (r : ℝ) 3 ≤ 1 := by
        rw [PiTower.tetration_succ]
        exact Real.rpow_le_one hrpos_R.le hrle1_R (PiTower.tetration_nonneg hrpos_R 2)
      have h4_le : PiTower.tetration (r : ℝ) 4 ≤ 1 := by
        rw [PiTower.tetration_succ]
        exact Real.rpow_le_one hrpos_R.le hrle1_R (PiTower.tetration_nonneg hrpos_R 3)
      linarith

/-- **Two-Trillion (`q ≤ 2,406,306,770,199`) 100% Gap-Free Rational Height-4 Non-Integrality on `(1, 3 / 2]`:**
For EVERY rational `r ∈ (1, 3 / 2]` with `r.den ≤ 2,406,306,770,199`, `PiTower.tetration (r : ℝ) 4`
is not an integer. -/
theorem tetration_four_not_int_on_Ioc_three_half_den_le_2406306770199 :
    ∀ r : ℚ, 1 < r → r ≤ 3 / 2 → r.den ≤ 2406306770199 →
      ¬ ∃ N : ℤ, PiTower.tetration (r : ℝ) 4 = (N : ℝ) := by
  intro r hr1 hrhi hden
  have hr1_R : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hrhi_R : (r : ℝ) ≤ 3 / 2 := by
    have hq : (r : ℝ) ≤ ((3 / 2 : ℚ) : ℝ) := by exact_mod_cast hrhi
    simpa using hq
  obtain ⟨hlo_sr, hhi_sr⟩ := superRoot4_two_farey_bounds_trillion
  rcases farey_real_dichotomy_of_strict_bracket
      (p₁ := 1747377566824) (q₁ := 1207919145973)
      (p₂ := 1733589253813) (q₂ := 1198387624227)
      (by norm_num) (by norm_num) (by norm_num) hlo_sr hhi_sr (r := r) (by omega) with
    ⟨hr_le, _⟩ | ⟨_, hge_r⟩
  · have h1 : (1 : ℝ) < PiTower.tetration (r : ℝ) 4 := PiTower.one_lt_tetration hr1_R (by decide)
    have h2 : PiTower.tetration (r : ℝ) 4 < 2 :=
      lt_of_le_of_lt
        (tetration_four_strictMonoOn_Ici_one.monotoneOn hr1_R.le (by norm_num) hr_le)
        tetration_1747377566824_div_1207919145973_four_lt_two
    exact PiTower.not_exists_int_of_strict_bracket (k := 1) (by simpa using h1) (by simpa using h2)
  · have h1 : (2 : ℝ) < PiTower.tetration (r : ℝ) 4 :=
      lt_of_lt_of_le two_lt_tetration_1733589253813_div_1198387624227_four
        (tetration_four_strictMonoOn_Ici_one.monotoneOn (by norm_num) hr1_R.le hge_r)
    have h2 : PiTower.tetration (r : ℝ) 4 < 3 :=
      lt_of_le_of_lt
        (tetration_four_strictMonoOn_Ici_one.monotoneOn hr1_R.le (by norm_num) hrhi_R)
        tetration_three_div_two_four_lt_three
    exact PiTower.not_exists_int_of_strict_bracket (k := 2) (by simpa using h1) (by simpa using h2)

end S1_TwoTrillionSuperRootAndGapFree

/-! ## Section 2: Half-Trillion (`q ≤ 519,851,026,750`) Bound on `2 ^ (2 ^ √2)` & Unified Half-Trillion Package -/

section S2_HalfTrillionSqrt2AndPackage

/-- 28-decimal-digit enclosure of `Real.sqrt 2` by squaring rationals. -/
theorem sqrt_two_bounds_d28 :
    (14142135623730950488016887242 / 10 ^ 28 : ℝ) < Real.sqrt 2 ∧
      Real.sqrt 2 < (14142135623730950488016887243 / 10 ^ 28 : ℝ) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hlo_sq : (14142135623730950488016887242 / 10 ^ 28 : ℝ) ^ 2 < 2 := by norm_num
  have hhi_sq : (2 : ℝ) < (14142135623730950488016887243 / 10 ^ 28 : ℝ) ^ 2 := by norm_num
  constructor
  · nlinarith only [hsq, hnn, hlo_sq]
  · nlinarith only [hsq, hnn, hhi_sq]

private theorem two_tower_sqrt2_gt_d23 :
    (897069001471 : ℝ) / 141428690434 < (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) := by
  have hl2 := log_two_bounds_d62
  have hl2s := log_two_bounds_d28
  have hl3 := log_three_bounds_d62
  have hl5 := log_five_bounds_d62
  have hl7 := log_seven_bounds_d62
  have hs2 := sqrt_two_bounds_d28
  set ml : ℝ := (((2 : ℝ) ^ 12 * (5 : ℝ) ^ 8) / ((3 : ℝ) ^ 6 * (7 : ℝ) ^ 7)) * (2356900882947 / 2356822039633 : ℝ)
  have hr_A := PiTower.log_ratio_bounds (a := (227082431078924288 : ℝ)) (b := 227070590997346875) (by norm_num) (by norm_num) 3
  have hr_A_b : (5214137528344818628846943 / 10 ^ 29 : ℝ) ≤ Real.log (227082431078924288 / 227070590997346875 : ℝ) :=
    le_trans (by norm_num [Finset.sum_range_succ]) hr_A.1
  have hlog_A_eq : Real.log ((897069001471 / 141428690434 : ℝ)) = 15 * Real.log 2 - 4 * Real.log 3 - 5 * Real.log 5 + 2 * Real.log 7 - Real.log (227082431078924288 / 227070590997346875 : ℝ) := by
    have hsplit : ((897069001471 / 141428690434 : ℝ)) = (((2 : ℝ) ^ 15 * (7 : ℝ) ^ 2) / ((3 : ℝ) ^ 4 * (5 : ℝ) ^ 5)) / (227082431078924288 / 227070590997346875 : ℝ) := by norm_num
    conv_lhs => rw [hsplit]
    rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_A_hi : Real.log ((897069001471 / 141428690434 : ℝ)) ≤ (18473371482915821646981212256 / 10 ^ 28 : ℝ) := by
    rw [hlog_A_eq]; linarith only [hl2.2, hl3.1, hl5.1, hl7.2, hr_A_b]
  have hr_ml := PiTower.log_ratio_bounds (a := (2356900882947 : ℝ)) (b := 2356822039633) (by norm_num) (by norm_num) 3
  have hr_ml_b : Real.log (2356900882947 / 2356822039633 : ℝ) ≤ (3345267225176600998124987 / 10 ^ 29 : ℝ) :=
    hr_ml.2.trans (by norm_num [Finset.sum_range_succ])
  have hlog_ml_eq : Real.log (ml) = 12 * Real.log 2 - 6 * Real.log 3 + 8 * Real.log 5 - 7 * Real.log 7 + Real.log (2356900882947 / 2356822039633 : ℝ) := by
    dsimp only [ml]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_ml_hi : Real.log (ml) ≤ (9802581434685471917139007476 / 10 ^ 28 : ℝ) := by
    rw [hlog_ml_eq]; linarith only [hl2.2, hl3.1, hl5.2, hl7.1, hr_ml_b]
  have h1 : Real.log (897069001471 / 141428690434 : ℝ) < ml * Real.log 2 := by
    have hm : ml * (6931471805599453094172321214 / 10 ^ 28 : ℝ) ≤ ml * Real.log 2 :=
      mul_le_mul_of_nonneg_left hl2s.1 (by positivity)
    have hn : (18473371482915821646981212256 / 10 ^ 28 : ℝ) < ml * (6931471805599453094172321214 / 10 ^ 28 : ℝ) := by
      norm_num [ml]
    exact lt_of_le_of_lt hlog_A_hi (lt_of_lt_of_le hn hm)
  have h2 : Real.log ml < Real.sqrt 2 * Real.log 2 := by
    have hm : (14142135623730950488016887242 / 10 ^ 28 : ℝ) * (6931471805599453094172321214 / 10 ^ 28 : ℝ) <
        Real.sqrt 2 * Real.log 2 :=
      mul_lt_mul hs2.1 hl2s.1 (by norm_num) (Real.sqrt_nonneg 2)
    have hn : (9802581434685471917139007476 / 10 ^ 28 : ℝ) ≤
        (14142135623730950488016887242 / 10 ^ 28 : ℝ) * (6931471805599453094172321214 / 10 ^ 28 : ℝ) := by norm_num
    exact lt_of_le_of_lt (hlog_ml_hi.trans hn) hm
  exact lt_rpow_rpow_of_log_chain
    (a := 897069001471 / 141428690434) (m := ml) (b := 2) (c := Real.sqrt 2)
    (by norm_num) (by positivity) (by norm_num) h1 h2

private theorem two_tower_sqrt2_lt_d23 :
    (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) < (2400297608162 : ℝ) / 378422336317 := by
  have hl2 := log_two_bounds_d62
  have hl2s := log_two_bounds_d28
  have hl3 := log_three_bounds_d62
  have hl5 := log_five_bounds_d62
  have hl7 := log_seven_bounds_d62
  have hs2 := sqrt_two_bounds_d28
  set mh : ℝ := (((2 : ℝ) ^ 12 * (5 : ℝ) ^ 8) / ((3 : ℝ) ^ 6 * (7 : ℝ) ^ 7)) * (2387318513325 / 2387238652477 : ℝ)
  have hr_B := PiTower.log_ratio_bounds (a := (303803506352668672 : ℝ)) (b := 303787666033003125) (by norm_num) (by norm_num) 3
  have hr_B_b : Real.log (303803506352668672 / 303787666033003125 : ℝ) ≤ (5214137528344818628552368 / 10 ^ 29 : ℝ) :=
    hr_B.2.trans (by norm_num [Finset.sum_range_succ])
  have hlog_B_eq : Real.log ((2400297608162 / 378422336317 : ℝ)) = 15 * Real.log 2 - 4 * Real.log 3 - 5 * Real.log 5 + 2 * Real.log 7 - Real.log (303803506352668672 / 303787666033003125 : ℝ) := by
    have hsplit : ((2400297608162 / 378422336317 : ℝ)) = (((2 : ℝ) ^ 15 * (7 : ℝ) ^ 2) / ((3 : ℝ) ^ 4 * (5 : ℝ) ^ 5)) / (303803506352668672 / 303787666033003125 : ℝ) := by norm_num
    conv_lhs => rw [hsplit]
    rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_B_lo : (18473371482915821646981241712 / 10 ^ 28 : ℝ) ≤ Real.log ((2400297608162 / 378422336317 : ℝ)) := by
    rw [hlog_B_eq]; linarith only [hl2.1, hl3.2, hl5.2, hl7.1, hr_B_b]
  have hr_mh := PiTower.log_ratio_bounds (a := (2387318513325 : ℝ)) (b := 2387238652477) (by norm_num) (by norm_num) 3
  have hr_mh_b : (3345267225176600998231625 / 10 ^ 29 : ℝ) ≤ Real.log (2387318513325 / 2387238652477 : ℝ) :=
    le_trans (by norm_num [Finset.sum_range_succ]) hr_mh.1
  have hlog_mh_eq : Real.log (mh) = 12 * Real.log 2 - 6 * Real.log 3 + 8 * Real.log 5 - 7 * Real.log 7 + Real.log (2387318513325 / 2387238652477 : ℝ) := by
    dsimp only [mh]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_mh_lo : (9802581434685471917139018139 / 10 ^ 28 : ℝ) ≤ Real.log (mh) := by
    rw [hlog_mh_eq]; linarith only [hl2.1, hl3.2, hl5.1, hl7.2, hr_mh_b]
  have h1 : Real.sqrt 2 * Real.log 2 < Real.log mh := by
    have hm : Real.sqrt 2 * Real.log 2 <
        (14142135623730950488016887243 / 10 ^ 28 : ℝ) * (6931471805599453094172321215 / 10 ^ 28 : ℝ) :=
      mul_lt_mul hs2.2 hl2s.2 (Real.log_pos (by norm_num)) (by norm_num)
    have hn : (14142135623730950488016887243 / 10 ^ 28 : ℝ) * (6931471805599453094172321215 / 10 ^ 28 : ℝ) ≤
        (9802581434685471917139018139 / 10 ^ 28 : ℝ) := by norm_num
    exact lt_of_lt_of_le (lt_of_lt_of_le hm hn) hlog_mh_lo
  have h2 : mh * Real.log 2 < Real.log (2400297608162 / 378422336317 : ℝ) := by
    have hm : mh * Real.log 2 ≤ mh * (6931471805599453094172321215 / 10 ^ 28 : ℝ) :=
      mul_le_mul_of_nonneg_left hl2s.2 (by positivity)
    have hn : mh * (6931471805599453094172321215 / 10 ^ 28 : ℝ) < (18473371482915821646981241712 / 10 ^ 28 : ℝ) := by
      norm_num [mh]
    exact lt_of_le_of_lt hm (lt_of_lt_of_le hn hlog_B_lo)
  exact rpow_rpow_lt_of_log_chain
    (m := mh) (d := 2400297608162 / 378422336317) (b := 2) (c := Real.sqrt 2)
    (by positivity) (by norm_num) (by norm_num) h1 h2

/-- **Half-Trillion Farey-Convergent Bracket (`k = 26, 27`) for `2 ^ (2 ^ √2)`:**
`897069001471 / 141428690434 < 2 ^ (2 ^ √2) < 2400297608162 / 378422336317`
(`2400297608162 * 141428690434 - 897069001471 * 378422336317 = 1`). -/
theorem two_tower_sqrt2_farey_bounds_d23 :
    (897069001471 : ℝ) / 141428690434 < (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) ∧
      (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) < (2400297608162 : ℝ) / 378422336317 :=
  ⟨two_tower_sqrt2_gt_d23, two_tower_sqrt2_lt_d23⟩

/-- **Half-Trillion Lean-Kernel Denominator Exclusion for `2 ^ (2 ^ √2)` (`q ≤ 519,851,026,750`):**
No rational number `q` with `q.den ≤ 519,851,026,750` equals `(2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2)`. -/
theorem two_tower_sqrt2_ne_rat_den_le_519851026750 :
    ∀ q : ℚ, q.den ≤ 519851026750 → (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) ≠ (q : ℝ) := by
  intro q hq
  obtain ⟨hlo, hhi⟩ := two_tower_sqrt2_farey_bounds_d23
  exact farey_ne_rat_of_strict_bracket
    (p₁ := 897069001471) (q₁ := 141428690434)
    (p₂ := 2400297608162) (q₂ := 378422336317)
    (by norm_num) (by norm_num) (by norm_num) hlo hhi (by omega)

/-- **Unified Half-Trillion (`q ≤ 500,000,000,000`) Moonshot Denominator Exclusion Package (`T_R5_4c`):**
For EVERY rational number `q : ℚ` of denominator at most `5 × 10^11`:
1. `Real.pi ^ Real.pi ≠ (q : ℝ)`,
2. `(2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) ≠ (q : ℝ)`, AND
3. `superRoot4 2 ≠ (q : ℝ)`. -/
theorem moonshot_half_trillion_denom_package :
    ∀ q : ℚ, q.den ≤ 500000000000 →
      Real.pi ^ Real.pi ≠ (q : ℝ) ∧
        (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) ≠ (q : ℝ) ∧
        superRoot4 2 ≠ (q : ℝ) := by
  intro q hq
  exact ⟨pi_rpow_pi_ne_rat_den_le_556647443347 q (by omega),
    two_tower_sqrt2_ne_rat_den_le_519851026750 q (by omega),
    superRoot4_two_ne_rat_den_le_2406306770199 q (by omega)⟩

end S2_HalfTrillionSqrt2AndPackage

/-! ## Section 3: Crossing the `r = 2` (`^4 2 = 65,536`) Barrier: Concrete Super-Exponential Rational Height-4 Non-Integrality (`15/8, 19/10, 21/10, 11/5, 9/4`) -/

section S3_SuperExpRationalHeight4NonInt

private theorem tetration_fifteen_div_eight_four_gt :
    (127 : ℝ) < PiTower.tetration (15 / 8 : ℝ) 4 := by
  have hl2 := log_two_bounds_d62
  have hl3 := log_three_bounds_d62
  have hl5 := log_five_bounds_d62
  have hl7 := log_seven_bounds_d62
  have hlogx_eq : Real.log (15 / 8 : ℝ) = Real.log 3 + Real.log 5 - 3 * Real.log 2 := by
    have hs : (15 / 8 : ℝ) = (3 * 5 : ℝ) / (2 : ℝ) ^ 3 := by norm_num
    rw [hs, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast; ring
  have hlogx_lo : (6286086594 / 10 ^ 10 : ℝ) ≤ Real.log (15 / 8 : ℝ) := by
    rw [hlogx_eq]; linarith only [hl3.1, hl5.1, hl2.2]
  have hlogx_hi : Real.log (15 / 8 : ℝ) ≤ (6286086595 / 10 ^ 10 : ℝ) := by
    rw [hlogx_eq]; linarith only [hl3.2, hl5.2, hl2.1]
  set l2 : ℝ := ((2 : ℝ) ^ 10 / ((3 : ℝ) ^ 2 * (5 : ℝ) * (7 : ℝ))) / (2280 / 2279 : ℝ)
  set l3 : ℝ := (((2 : ℝ) * (3 : ℝ) ^ 3) / (7 : ℝ)) / (1068 / 1067 : ℝ)
  have hr_l2 := PiTower.log_ratio_bounds (a := (2280 : ℝ)) (b := 2279) (by norm_num) (by norm_num) 1
  have hr_l2_b : (438692 / 10 ^ 9 : ℝ) ≤ Real.log (2280 / 2279 : ℝ) :=
    le_trans (by norm_num [Finset.sum_range_succ]) hr_l2.1
  have hlog_l2_eq : Real.log (l2) = 10 * Real.log 2 - 2 * Real.log 3 - Real.log 5 - Real.log 7 - Real.log (2280 / 2279 : ℝ) := by
    dsimp only [l2]
    rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_l2_hi : Real.log (l2) ≤ (117846048 / 10 ^ 8 : ℝ) := by
    rw [hlog_l2_eq]; linarith only [hl2.2, hl3.1, hl5.1, hl7.1, hr_l2_b]
  have hr_l3 := PiTower.log_ratio_bounds (a := (1068 : ℝ)) (b := 1067) (by norm_num) (by norm_num) 1
  have hr_l3_b : (936768 / 10 ^ 9 : ℝ) ≤ Real.log (1068 / 1067 : ℝ) :=
    le_trans (by norm_num [Finset.sum_range_succ]) hr_l3.1
  have hlog_l3_eq : Real.log (l3) = Real.log 2 + 3 * Real.log 3 - Real.log 7 - Real.log (1068 / 1067 : ℝ) := by
    dsimp only [l3]
    rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast; ring
  have hlog_l3_hi : Real.log (l3) ≤ (204213713 / 10 ^ 8 : ℝ) := by
    rw [hlog_l3_eq]; linarith only [hl2.2, hl3.2, hl7.1, hr_l3_b]
  have hr_N := PiTower.log_ratio_bounds (a := (15876 : ℝ)) (b := 15875) (by norm_num) (by norm_num) 1
  have hr_N_b : (62990 / 10 ^ 9 : ℝ) ≤ Real.log (15876 / 15875 : ℝ) :=
    le_trans (by norm_num [Finset.sum_range_succ]) hr_N.1
  have hlog_N_eq : Real.log ((127 : ℝ)) = 2 * Real.log 2 + 4 * Real.log 3 - 3 * Real.log 5 + 2 * Real.log 7 - Real.log (15876 / 15875 : ℝ) := by
    have hsplit : ((127 : ℝ)) = (((2 : ℝ) ^ 2 * (3 : ℝ) ^ 4 * (7 : ℝ) ^ 2) / (5 : ℝ) ^ 3) / (15876 / 15875 : ℝ) := by norm_num
    conv_lhs => rw [hsplit]
    rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_N_hi : Real.log ((127 : ℝ)) ≤ (484418709 / 10 ^ 8 : ℝ) := by
    rw [hlog_N_eq]; linarith only [hl2.2, hl3.2, hl5.1, hl7.2, hr_N_b]
  have h1 : Real.log l2 < (15 / 8 : ℝ) * Real.log (15 / 8 : ℝ) := by
    have hm : (15 / 8 : ℝ) * (6286086594 / 10 ^ 10 : ℝ) ≤ (15 / 8 : ℝ) * Real.log (15 / 8 : ℝ) :=
      mul_le_mul_of_nonneg_left hlogx_lo (by norm_num)
    have hn : (117846048 / 10 ^ 8 : ℝ) < (15 / 8 : ℝ) * (6286086594 / 10 ^ 10 : ℝ) := by
      norm_num
    exact lt_of_le_of_lt hlog_l2_hi (lt_of_lt_of_le hn hm)
  have h2 : Real.log l3 < l2 * Real.log (15 / 8 : ℝ) := by
    have hm : l2 * (6286086594 / 10 ^ 10 : ℝ) ≤ l2 * Real.log (15 / 8 : ℝ) :=
      mul_le_mul_of_nonneg_left hlogx_lo (by positivity)
    have hn : (204213713 / 10 ^ 8 : ℝ) < l2 * (6286086594 / 10 ^ 10 : ℝ) := by
      norm_num [l2]
    exact lt_of_le_of_lt hlog_l3_hi (lt_of_lt_of_le hn hm)
  have h3 : Real.log (127 : ℝ) < l3 * Real.log (15 / 8 : ℝ) := by
    have hm : l3 * (6286086594 / 10 ^ 10 : ℝ) ≤ l3 * Real.log (15 / 8 : ℝ) :=
      mul_le_mul_of_nonneg_left hlogx_lo (by positivity)
    have hn : (484418709 / 10 ^ 8 : ℝ) < l3 * (6286086594 / 10 ^ 10 : ℝ) := by
      norm_num [l3]
    exact lt_of_le_of_lt hlog_N_hi (lt_of_lt_of_le hn hm)
  exact lt_tetration_four_of_log_chain
    (x := 15 / 8) (l2 := l2) (l3 := l3) (y := 127)
    (by norm_num) (by positivity) (by positivity) (by norm_num) h1 h2 h3

private theorem tetration_fifteen_div_eight_four_lt :
    PiTower.tetration (15 / 8 : ℝ) 4 < 128 := by
  have hl2 := log_two_bounds_d62
  have hl3 := log_three_bounds_d62
  have hl5 := log_five_bounds_d62
  have hl7 := log_seven_bounds_d62
  have hlogx_eq : Real.log (15 / 8 : ℝ) = Real.log 3 + Real.log 5 - 3 * Real.log 2 := by
    have hs : (15 / 8 : ℝ) = (3 * 5 : ℝ) / (2 : ℝ) ^ 3 := by norm_num
    rw [hs, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast; ring
  have hlogx_lo : (6286086594 / 10 ^ 10 : ℝ) ≤ Real.log (15 / 8 : ℝ) := by
    rw [hlogx_eq]; linarith only [hl3.1, hl5.1, hl2.2]
  have hlogx_hi : Real.log (15 / 8 : ℝ) ≤ (6286086595 / 10 ^ 10 : ℝ) := by
    rw [hlogx_eq]; linarith only [hl3.2, hl5.2, hl2.1]
  set u2 : ℝ := ((2 : ℝ) ^ 10 / ((3 : ℝ) ^ 2 * (5 : ℝ) * (7 : ℝ))) / (4466 / 4465 : ℝ)
  set u3 : ℝ := (((2 : ℝ) * (3 : ℝ) ^ 3) / (7 : ℝ)) * (2249 / 2248 : ℝ)
  have hr_u2 := PiTower.log_ratio_bounds (a := (4466 : ℝ)) (b := 4465) (by norm_num) (by norm_num) 1
  have hr_u2_b : Real.log (4466 / 4465 : ℝ) ≤ (223940 / 10 ^ 9 : ℝ) :=
    hr_u2.2.trans (by norm_num [Finset.sum_range_succ])
  have hlog_u2_eq : Real.log (u2) = 10 * Real.log 2 - 2 * Real.log 3 - Real.log 5 - Real.log 7 - Real.log (4466 / 4465 : ℝ) := by
    dsimp only [u2]
    rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_u2_lo : (117867522 / 10 ^ 8 : ℝ) ≤ Real.log (u2) := by
    rw [hlog_u2_eq]; linarith only [hl2.1, hl3.2, hl5.2, hl7.2, hr_u2_b]
  have hr_u3 := PiTower.log_ratio_bounds (a := (2249 : ℝ)) (b := 2248) (by norm_num) (by norm_num) 1
  have hr_u3_b : (444740 / 10 ^ 9 : ℝ) ≤ Real.log (2249 / 2248 : ℝ) :=
    le_trans (by norm_num [Finset.sum_range_succ]) hr_u3.1
  have hlog_u3_eq : Real.log (u3) = Real.log 2 + 3 * Real.log 3 - Real.log 7 + Real.log (2249 / 2248 : ℝ) := by
    dsimp only [u3]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast; ring
  have hlog_u3_lo : (204351863 / 10 ^ 8 : ℝ) ≤ Real.log (u3) := by
    rw [hlog_u3_eq]; linarith only [hl2.1, hl3.1, hl7.2, hr_u3_b]
  have hr_N1 := PiTower.log_ratio_bounds (a := (4000 : ℝ)) (b := 3969) (by norm_num) (by norm_num) 1
  have hr_N1_b : (7780148 / 10 ^ 9 : ℝ) ≤ Real.log (4000 / 3969 : ℝ) :=
    le_trans (by norm_num [Finset.sum_range_succ]) hr_N1.1
  have hlog_N1_eq : Real.log ((128 : ℝ)) = 2 * Real.log 2 + 4 * Real.log 3 - 3 * Real.log 5 + 2 * Real.log 7 + Real.log (4000 / 3969 : ℝ) := by
    have hsplit : ((128 : ℝ)) = (((2 : ℝ) ^ 2 * (3 : ℝ) ^ 4 * (7 : ℝ) ^ 2) / (5 : ℝ) ^ 3) * (4000 / 3969 : ℝ) := by norm_num
    conv_lhs => rw [hsplit]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_N1_lo : (485203022 / 10 ^ 8 : ℝ) ≤ Real.log ((128 : ℝ)) := by
    rw [hlog_N1_eq]; linarith only [hl2.1, hl3.1, hl5.2, hl7.1, hr_N1_b]
  have h1 : (15 / 8 : ℝ) * Real.log (15 / 8 : ℝ) < Real.log u2 := by
    have hm : (15 / 8 : ℝ) * Real.log (15 / 8 : ℝ) ≤ (15 / 8 : ℝ) * (6286086595 / 10 ^ 10 : ℝ) :=
      mul_le_mul_of_nonneg_left hlogx_hi (by norm_num)
    have hn : (15 / 8 : ℝ) * (6286086595 / 10 ^ 10 : ℝ) < (117867522 / 10 ^ 8 : ℝ) := by
      norm_num
    exact lt_of_le_of_lt hm (lt_of_lt_of_le hn hlog_u2_lo)
  have h2 : u2 * Real.log (15 / 8 : ℝ) < Real.log u3 := by
    have hm : u2 * Real.log (15 / 8 : ℝ) ≤ u2 * (6286086595 / 10 ^ 10 : ℝ) :=
      mul_le_mul_of_nonneg_left hlogx_hi (by positivity)
    have hn : u2 * (6286086595 / 10 ^ 10 : ℝ) < (204351863 / 10 ^ 8 : ℝ) := by
      norm_num [u2]
    exact lt_of_le_of_lt hm (lt_of_lt_of_le hn hlog_u3_lo)
  have h3 : u3 * Real.log (15 / 8 : ℝ) < Real.log (128 : ℝ) := by
    have hm : u3 * Real.log (15 / 8 : ℝ) ≤ u3 * (6286086595 / 10 ^ 10 : ℝ) :=
      mul_le_mul_of_nonneg_left hlogx_hi (by positivity)
    have hn : u3 * (6286086595 / 10 ^ 10 : ℝ) < (485203022 / 10 ^ 8 : ℝ) := by
      norm_num [u3]
    exact lt_of_le_of_lt hm (lt_of_lt_of_le hn hlog_N1_lo)
  exact tetration_four_lt_of_log_chain
    (x := 15 / 8) (u2 := u2) (u3 := u3) (y := 128)
    (by norm_num) (by positivity) (by positivity) (by norm_num) h1 h2 h3

/-- Certified strict consecutive-integer bracket `127 < PiTower.tetration (15 / 8) 4 < 128`
(`^4 (15/8) ≈ 127.5701`). -/
theorem tetration_fifteen_div_eight_four_bounds :
    (127 : ℝ) < PiTower.tetration (15 / 8 : ℝ) 4 ∧
      PiTower.tetration (15 / 8 : ℝ) 4 < 128 :=
  ⟨tetration_fifteen_div_eight_four_gt, tetration_fifteen_div_eight_four_lt⟩

/-- Unconditional height-4 non-integrality at `r = 15 / 8`. -/
theorem tetration_fifteen_div_eight_four_not_int :
    ¬ ∃ N : ℤ, PiTower.tetration (15 / 8 : ℝ) 4 = (N : ℝ) := by
  obtain ⟨hlo, hhi⟩ := tetration_fifteen_div_eight_four_bounds
  exact PiTower.not_exists_int_of_strict_bracket (k := 127) (by simpa using hlo) (by simpa using hhi)

private theorem tetration_nineteen_div_ten_four_gt :
    (281 : ℝ) < PiTower.tetration (19 / 10 : ℝ) 4 := by
  have hl2 := log_two_bounds_d62
  have hl3 := log_three_bounds_d62
  have hl5 := log_five_bounds_d62
  have hl7 := log_seven_bounds_d62
  have hr2019 := PiTower.log_ratio_bounds (a := (20 : ℝ)) (b := 19) (by norm_num) (by norm_num) 2
  have hr2019_lo : (512932899 / 10 ^ 10 : ℝ) ≤ Real.log (20 / 19 : ℝ) :=
    le_trans (by norm_num [Finset.sum_range_succ]) hr2019.1
  have hr2019_hi : Real.log (20 / 19 : ℝ) ≤ (512933122 / 10 ^ 10 : ℝ) :=
    hr2019.2.trans (by norm_num [Finset.sum_range_succ])
  have hlogx_eq : Real.log (19 / 10 : ℝ) = Real.log 2 - Real.log (20 / 19 : ℝ) := by
    have hs : (19 / 10 : ℝ) = (2 : ℝ) / (20 / 19 : ℝ) := by norm_num
    conv_lhs => rw [hs]
    rw [Real.log_div (by positivity) (by positivity)]
  have hlogx_lo : (6418538683 / 10 ^ 10 : ℝ) ≤ Real.log (19 / 10 : ℝ) := by
    rw [hlogx_eq]; linarith only [hl2.1, hr2019_hi]
  have hlogx_hi : Real.log (19 / 10 : ℝ) ≤ (6418538907 / 10 ^ 10 : ℝ) := by
    rw [hlogx_eq]; linarith only [hl2.2, hr2019_lo]
  set l2 : ℝ := (((2 : ℝ) ^ 8 * (3 : ℝ) ^ 4) / ((5 : ℝ) ^ 3 * (7 : ℝ) ^ 2)) * (36621 / 36620 : ℝ)
  set l3 : ℝ := (((3 : ℝ) ^ 2 * (5 : ℝ) ^ 3) / (2 : ℝ) ^ 7) / (1957 / 1956 : ℝ)
  have hr_l2 := PiTower.log_ratio_bounds (a := (36621 : ℝ)) (b := 36620) (by norm_num) (by norm_num) 1
  have hr_l2_b : Real.log (36621 / 36620 : ℝ) ≤ (27308 / 10 ^ 9 : ℝ) :=
    hr_l2.2.trans (by norm_num [Finset.sum_range_succ])
  have hlog_l2_eq : Real.log (l2) = 8 * Real.log 2 + 4 * Real.log 3 - 3 * Real.log 5 - 2 * Real.log 7 + Real.log (36621 / 36620 : ℝ) := by
    dsimp only [l2]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_l2_hi : Real.log (l2) ≤ (121951988 / 10 ^ 8 : ℝ) := by
    rw [hlog_l2_eq]; linarith only [hl2.2, hl3.2, hl5.1, hl7.1, hr_l2_b]
  have hr_l3 := PiTower.log_ratio_bounds (a := (1957 : ℝ)) (b := 1956) (by norm_num) (by norm_num) 1
  have hr_l3_b : (511116 / 10 ^ 9 : ℝ) ≤ Real.log (1957 / 1956 : ℝ) :=
    le_trans (by norm_num [Finset.sum_range_succ]) hr_l3.1
  have hlog_l3_eq : Real.log (l3) = -7 * Real.log 2 + 2 * Real.log 3 + 3 * Real.log 5 - Real.log (1957 / 1956 : ℝ) := by
    dsimp only [l3]
    rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_l3_hi : Real.log (l3) ≤ (217299694 / 10 ^ 8 : ℝ) := by
    rw [hlog_l3_eq]; linarith only [hl2.1, hl3.2, hl5.2, hr_l3_b]
  have hr_N := PiTower.log_ratio_bounds (a := (175625 : ℝ)) (b := 175616) (by norm_num) (by norm_num) 1
  have hr_N_b : Real.log (175625 / 175616 : ℝ) ≤ (51247 / 10 ^ 9 : ℝ) :=
    hr_N.2.trans (by norm_num [Finset.sum_range_succ])
  have hlog_N_eq : Real.log ((281 : ℝ)) = 9 * Real.log 2 - 4 * Real.log 5 + 3 * Real.log 7 + Real.log (175625 / 175616 : ℝ) := by
    have hsplit : ((281 : ℝ)) = (((2 : ℝ) ^ 9 * (7 : ℝ) ^ 3) / (5 : ℝ) ^ 4) * (175625 / 175616 : ℝ) := by norm_num
    conv_lhs => rw [hsplit]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_N_hi : Real.log ((281 : ℝ)) ≤ (563835467 / 10 ^ 8 : ℝ) := by
    rw [hlog_N_eq]; linarith only [hl2.2, hl5.1, hl7.2, hr_N_b]
  have h1 : Real.log l2 < (19 / 10 : ℝ) * Real.log (19 / 10 : ℝ) := by
    have hm : (19 / 10 : ℝ) * (6418538683 / 10 ^ 10 : ℝ) ≤ (19 / 10 : ℝ) * Real.log (19 / 10 : ℝ) :=
      mul_le_mul_of_nonneg_left hlogx_lo (by norm_num)
    have hn : (121951988 / 10 ^ 8 : ℝ) < (19 / 10 : ℝ) * (6418538683 / 10 ^ 10 : ℝ) := by
      norm_num
    exact lt_of_le_of_lt hlog_l2_hi (lt_of_lt_of_le hn hm)
  have h2 : Real.log l3 < l2 * Real.log (19 / 10 : ℝ) := by
    have hm : l2 * (6418538683 / 10 ^ 10 : ℝ) ≤ l2 * Real.log (19 / 10 : ℝ) :=
      mul_le_mul_of_nonneg_left hlogx_lo (by positivity)
    have hn : (217299694 / 10 ^ 8 : ℝ) < l2 * (6418538683 / 10 ^ 10 : ℝ) := by
      norm_num [l2]
    exact lt_of_le_of_lt hlog_l3_hi (lt_of_lt_of_le hn hm)
  have h3 : Real.log (281 : ℝ) < l3 * Real.log (19 / 10 : ℝ) := by
    have hm : l3 * (6418538683 / 10 ^ 10 : ℝ) ≤ l3 * Real.log (19 / 10 : ℝ) :=
      mul_le_mul_of_nonneg_left hlogx_lo (by positivity)
    have hn : (563835467 / 10 ^ 8 : ℝ) < l3 * (6418538683 / 10 ^ 10 : ℝ) := by
      norm_num [l3]
    exact lt_of_le_of_lt hlog_N_hi (lt_of_lt_of_le hn hm)
  exact lt_tetration_four_of_log_chain
    (x := 19 / 10) (l2 := l2) (l3 := l3) (y := 281)
    (by norm_num) (by positivity) (by positivity) (by norm_num) h1 h2 h3

private theorem tetration_nineteen_div_ten_four_lt :
    PiTower.tetration (19 / 10 : ℝ) 4 < 282 := by
  have hl2 := log_two_bounds_d62
  have hl3 := log_three_bounds_d62
  have hl5 := log_five_bounds_d62
  have hl7 := log_seven_bounds_d62
  have hr2019 := PiTower.log_ratio_bounds (a := (20 : ℝ)) (b := 19) (by norm_num) (by norm_num) 2
  have hr2019_lo : (512932899 / 10 ^ 10 : ℝ) ≤ Real.log (20 / 19 : ℝ) :=
    le_trans (by norm_num [Finset.sum_range_succ]) hr2019.1
  have hr2019_hi : Real.log (20 / 19 : ℝ) ≤ (512933122 / 10 ^ 10 : ℝ) :=
    hr2019.2.trans (by norm_num [Finset.sum_range_succ])
  have hlogx_eq : Real.log (19 / 10 : ℝ) = Real.log 2 - Real.log (20 / 19 : ℝ) := by
    have hs : (19 / 10 : ℝ) = (2 : ℝ) / (20 / 19 : ℝ) := by norm_num
    conv_lhs => rw [hs]
    rw [Real.log_div (by positivity) (by positivity)]
  have hlogx_lo : (6418538683 / 10 ^ 10 : ℝ) ≤ Real.log (19 / 10 : ℝ) := by
    rw [hlogx_eq]; linarith only [hl2.1, hr2019_hi]
  have hlogx_hi : Real.log (19 / 10 : ℝ) ≤ (6418538907 / 10 ^ 10 : ℝ) := by
    rw [hlogx_eq]; linarith only [hl2.2, hr2019_lo]
  set u2 : ℝ := (((2 : ℝ) ^ 8 * (3 : ℝ) ^ 4) / ((5 : ℝ) ^ 3 * (7 : ℝ) ^ 2)) * (7369 / 7368 : ℝ)
  set u3 : ℝ := (((3 : ℝ) ^ 2 * (5 : ℝ) ^ 3) / (2 : ℝ) ^ 7)
  have hr_u2 := PiTower.log_ratio_bounds (a := (7369 : ℝ)) (b := 7368) (by norm_num) (by norm_num) 1
  have hr_u2_b : (135712 / 10 ^ 9 : ℝ) ≤ Real.log (7369 / 7368 : ℝ) :=
    le_trans (by norm_num [Finset.sum_range_succ]) hr_u2.1
  have hlog_u2_eq : Real.log (u2) = 8 * Real.log 2 + 4 * Real.log 3 - 3 * Real.log 5 - 2 * Real.log 7 + Real.log (7369 / 7368 : ℝ) := by
    dsimp only [u2]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_u2_lo : (121962827 / 10 ^ 8 : ℝ) ≤ Real.log (u2) := by
    rw [hlog_u2_eq]; linarith only [hl2.1, hl3.1, hl5.2, hl7.2, hr_u2_b]
  have hlog_u3_eq : Real.log (u3) = -7 * Real.log 2 + 2 * Real.log 3 + 3 * Real.log 5 := by
    dsimp only [u3]
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_u3_lo : (217350805 / 10 ^ 8 : ℝ) ≤ Real.log (u3) := by
    rw [hlog_u3_eq]; linarith only [hl2.2, hl3.1, hl5.1]
  have hr_N1 := PiTower.log_ratio_bounds (a := (88125 : ℝ)) (b := 87808) (by norm_num) (by norm_num) 1
  have hr_N1_b : (3603644 / 10 ^ 9 : ℝ) ≤ Real.log (88125 / 87808 : ℝ) :=
    le_trans (by norm_num [Finset.sum_range_succ]) hr_N1.1
  have hlog_N1_eq : Real.log ((282 : ℝ)) = 9 * Real.log 2 - 4 * Real.log 5 + 3 * Real.log 7 + Real.log (88125 / 87808 : ℝ) := by
    have hsplit : ((282 : ℝ)) = (((2 : ℝ) ^ 9 * (7 : ℝ) ^ 3) / (5 : ℝ) ^ 4) * (88125 / 87808 : ℝ) := by norm_num
    conv_lhs => rw [hsplit]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_N1_lo : (564190706 / 10 ^ 8 : ℝ) ≤ Real.log ((282 : ℝ)) := by
    rw [hlog_N1_eq]; linarith only [hl2.1, hl5.2, hl7.1, hr_N1_b]
  have h1 : (19 / 10 : ℝ) * Real.log (19 / 10 : ℝ) < Real.log u2 := by
    have hm : (19 / 10 : ℝ) * Real.log (19 / 10 : ℝ) ≤ (19 / 10 : ℝ) * (6418538907 / 10 ^ 10 : ℝ) :=
      mul_le_mul_of_nonneg_left hlogx_hi (by norm_num)
    have hn : (19 / 10 : ℝ) * (6418538907 / 10 ^ 10 : ℝ) < (121962827 / 10 ^ 8 : ℝ) := by
      norm_num
    exact lt_of_le_of_lt hm (lt_of_lt_of_le hn hlog_u2_lo)
  have h2 : u2 * Real.log (19 / 10 : ℝ) < Real.log u3 := by
    have hm : u2 * Real.log (19 / 10 : ℝ) ≤ u2 * (6418538907 / 10 ^ 10 : ℝ) :=
      mul_le_mul_of_nonneg_left hlogx_hi (by positivity)
    have hn : u2 * (6418538907 / 10 ^ 10 : ℝ) < (217350805 / 10 ^ 8 : ℝ) := by
      norm_num [u2]
    exact lt_of_le_of_lt hm (lt_of_lt_of_le hn hlog_u3_lo)
  have h3 : u3 * Real.log (19 / 10 : ℝ) < Real.log (282 : ℝ) := by
    have hm : u3 * Real.log (19 / 10 : ℝ) ≤ u3 * (6418538907 / 10 ^ 10 : ℝ) :=
      mul_le_mul_of_nonneg_left hlogx_hi (by positivity)
    have hn : u3 * (6418538907 / 10 ^ 10 : ℝ) < (564190706 / 10 ^ 8 : ℝ) := by
      norm_num [u3]
    exact lt_of_le_of_lt hm (lt_of_lt_of_le hn hlog_N1_lo)
  exact tetration_four_lt_of_log_chain
    (x := 19 / 10) (u2 := u2) (u3 := u3) (y := 282)
    (by norm_num) (by positivity) (by positivity) (by norm_num) h1 h2 h3

/-- Certified strict consecutive-integer bracket `281 < PiTower.tetration (19 / 10) 4 < 282`
(`^4 (19/10) ≈ 281.0865`). -/
theorem tetration_nineteen_div_ten_four_bounds :
    (281 : ℝ) < PiTower.tetration (19 / 10 : ℝ) 4 ∧
      PiTower.tetration (19 / 10 : ℝ) 4 < 282 :=
  ⟨tetration_nineteen_div_ten_four_gt, tetration_nineteen_div_ten_four_lt⟩

/-- Unconditional height-4 non-integrality at `r = 19 / 10`. -/
theorem tetration_nineteen_div_ten_four_not_int :
    ¬ ∃ N : ℤ, PiTower.tetration (19 / 10 : ℝ) 4 = (N : ℝ) := by
  obtain ⟨hlo, hhi⟩ := tetration_nineteen_div_ten_four_bounds
  exact PiTower.not_exists_int_of_strict_bracket (k := 281) (by simpa using hlo) (by simpa using hhi)

private theorem tetration_twentyone_div_ten_four_gt :
    (84899120142 : ℝ) < PiTower.tetration (21 / 10 : ℝ) 4 := by
  have hl2 := log_two_bounds_d62
  have hl3 := log_three_bounds_d62
  have hl5 := log_five_bounds_d62
  have hl7 := log_seven_bounds_d62
  have hlogx_eq : Real.log (21 / 10 : ℝ) = Real.log 3 + Real.log 7 - Real.log 2 - Real.log 5 := by
    have hs : (21 / 10 : ℝ) = (3 * 7 : ℝ) / (2 * 5 : ℝ) := by norm_num
    rw [hs, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    ring
  have hlogx_lo : (741937344729377312 / 10 ^ 18 : ℝ) ≤ Real.log (21 / 10 : ℝ) := by
    rw [hlogx_eq]; linarith only [hl3.1, hl7.1, hl2.2, hl5.2]
  have hlogx_hi : Real.log (21 / 10 : ℝ) ≤ (741937344729377313 / 10 ^ 18 : ℝ) := by
    rw [hlogx_eq]; linarith only [hl3.2, hl7.2, hl2.1, hl5.1]
  set l2 : ℝ := (((5 : ℝ) ^ 5 * (7 : ℝ)) / ((2 : ℝ) ^ 9 * (3 : ℝ) ^ 2)) * (9028914 / 9024239 : ℝ)
  set l3 : ℝ := (((3 : ℝ) ^ 4 * (5 : ℝ) * (7 : ℝ) ^ 3) / (2 : ℝ) ^ 12) * (3453572 / 3453287 : ℝ)
  have hr_l2 := PiTower.log_ratio_bounds (a := (9028914 : ℝ)) (b := 9024239) (by norm_num) (by norm_num) 2
  have hr_l2_b : Real.log (9028914 / 9024239 : ℝ) ≤ (51791508159271 / 10 ^ 17 : ℝ) :=
    hr_l2.2.trans (by norm_num [Finset.sum_range_succ])
  have hlog_l2_eq : Real.log (l2) = -9 * Real.log 2 - 2 * Real.log 3 + 5 * Real.log 5 + Real.log 7 + Real.log (9028914 / 9024239 : ℝ) := by
    dsimp only [l2]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_l2_hi : Real.log (l2) ≤ (15580684239316808 / 10 ^ 16 : ℝ) := by
    rw [hlog_l2_eq]; linarith only [hl2.1, hl3.1, hl5.2, hl7.2, hr_l2_b]
  have hr_l3 := PiTower.log_ratio_bounds (a := (3453572 : ℝ)) (b := 3453287) (by norm_num) (by norm_num) 2
  have hr_l3_b : Real.log (3453572 / 3453287 : ℝ) ≤ (8252665941545 / 10 ^ 17 : ℝ) :=
    hr_l3.2.trans (by norm_num [Finset.sum_range_succ])
  have hlog_l3_eq : Real.log (l3) = -12 * Real.log 2 + 4 * Real.log 3 + Real.log 5 + 3 * Real.log 7 + Real.log (3453572 / 3453287 : ℝ) := by
    dsimp only [l3]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_l3_hi : Real.log (l3) ≤ (35239338742125508 / 10 ^ 16 : ℝ) := by
    rw [hlog_l3_eq]; linarith only [hl2.1, hl3.2, hl5.2, hl7.2, hr_l3_b]
  have hr_N := PiTower.log_ratio_bounds (a := (14155776000 : ℝ)) (b := 14149853357) (by norm_num) (by norm_num) 2
  have hr_N_b : (41847810636779 / 10 ^ 17 : ℝ) ≤ Real.log (14155776000 / 14149853357 : ℝ) :=
    le_trans (by norm_num [Finset.sum_range_succ]) hr_N.1
  have hlog_N_eq : Real.log ((84899120142 : ℝ)) = 23 * Real.log 2 + 4 * Real.log 3 + 3 * Real.log 5 - Real.log (14155776000 / 14149853357 : ℝ) := by
    have hsplit : ((84899120142 : ℝ)) = ((2 : ℝ) ^ 23 * (3 : ℝ) ^ 4 * (5 : ℝ) ^ 3) / (14155776000 / 14149853357 : ℝ) := by norm_num
    conv_lhs => rw [hsplit]
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_N_hi : Real.log ((84899120142 : ℝ)) ≤ (251647295667471143 / 10 ^ 16 : ℝ) := by
    rw [hlog_N_eq]; linarith only [hl2.2, hl3.2, hl5.2, hr_N_b]
  have h1 : Real.log l2 < (21 / 10 : ℝ) * Real.log (21 / 10 : ℝ) := by
    have hm : (21 / 10 : ℝ) * (741937344729377312 / 10 ^ 18 : ℝ) ≤ (21 / 10 : ℝ) * Real.log (21 / 10 : ℝ) :=
      mul_le_mul_of_nonneg_left hlogx_lo (by norm_num)
    have hn : (15580684239316808 / 10 ^ 16 : ℝ) < (21 / 10 : ℝ) * (741937344729377312 / 10 ^ 18 : ℝ) := by
      norm_num
    exact lt_of_le_of_lt hlog_l2_hi (lt_of_lt_of_le hn hm)
  have h2 : Real.log l3 < l2 * Real.log (21 / 10 : ℝ) := by
    have hm : l2 * (741937344729377312 / 10 ^ 18 : ℝ) ≤ l2 * Real.log (21 / 10 : ℝ) :=
      mul_le_mul_of_nonneg_left hlogx_lo (by positivity)
    have hn : (35239338742125508 / 10 ^ 16 : ℝ) < l2 * (741937344729377312 / 10 ^ 18 : ℝ) := by
      norm_num [l2]
    exact lt_of_le_of_lt hlog_l3_hi (lt_of_lt_of_le hn hm)
  have h3 : Real.log (84899120142 : ℝ) < l3 * Real.log (21 / 10 : ℝ) := by
    have hm : l3 * (741937344729377312 / 10 ^ 18 : ℝ) ≤ l3 * Real.log (21 / 10 : ℝ) :=
      mul_le_mul_of_nonneg_left hlogx_lo (by positivity)
    have hn : (251647295667471143 / 10 ^ 16 : ℝ) < l3 * (741937344729377312 / 10 ^ 18 : ℝ) := by
      norm_num [l3]
    exact lt_of_le_of_lt hlog_N_hi (lt_of_lt_of_le hn hm)
  exact lt_tetration_four_of_log_chain
    (x := 21 / 10) (l2 := l2) (l3 := l3) (y := 84899120142)
    (by norm_num) (by positivity) (by positivity) (by norm_num) h1 h2 h3

private theorem tetration_twentyone_div_ten_four_lt :
    PiTower.tetration (21 / 10 : ℝ) 4 < 84899120143 := by
  have hl2 := log_two_bounds_d62
  have hl3 := log_three_bounds_d62
  have hl5 := log_five_bounds_d62
  have hl7 := log_seven_bounds_d62
  have hlogx_eq : Real.log (21 / 10 : ℝ) = Real.log 3 + Real.log 7 - Real.log 2 - Real.log 5 := by
    have hs : (21 / 10 : ℝ) = (3 * 7 : ℝ) / (2 * 5 : ℝ) := by norm_num
    rw [hs, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    ring
  have hlogx_lo : (741937344729377312 / 10 ^ 18 : ℝ) ≤ Real.log (21 / 10 : ℝ) := by
    rw [hlogx_eq]; linarith only [hl3.1, hl7.1, hl2.2, hl5.2]
  have hlogx_hi : Real.log (21 / 10 : ℝ) ≤ (741937344729377313 / 10 ^ 18 : ℝ) := by
    rw [hlogx_eq]; linarith only [hl3.2, hl7.2, hl2.1, hl5.1]
  set u2 : ℝ := (((5 : ℝ) ^ 5 * (7 : ℝ)) / ((2 : ℝ) ^ 9 * (3 : ℝ) ^ 2)) * (6294167 / 6290908 : ℝ)
  set u3 : ℝ := (((3 : ℝ) ^ 4 * (5 : ℝ) * (7 : ℝ) ^ 3) / (2 : ℝ) ^ 12) * (12978160 / 12977089 : ℝ)
  have hr_u2 := PiTower.log_ratio_bounds (a := (6294167 : ℝ)) (b := 6290908) (by norm_num) (by norm_num) 2
  have hr_u2_b : (51791508161030 / 10 ^ 17 : ℝ) ≤ Real.log (6294167 / 6290908 : ℝ) :=
    le_trans (by norm_num [Finset.sum_range_succ]) hr_u2.1
  have hlog_u2_eq : Real.log (u2) = -9 * Real.log 2 - 2 * Real.log 3 + 5 * Real.log 5 + Real.log 7 + Real.log (6294167 / 6290908 : ℝ) := by
    dsimp only [u2]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_u2_lo : (15580684239316983 / 10 ^ 16 : ℝ) ≤ Real.log (u2) := by
    rw [hlog_u2_eq]; linarith only [hl2.2, hl3.2, hl5.1, hl7.1, hr_u2_b]
  have hr_u3 := PiTower.log_ratio_bounds (a := (12978160 : ℝ)) (b := 12977089) (by norm_num) (by norm_num) 2
  have hr_u3_b : (8252665968319 / 10 ^ 17 : ℝ) ≤ Real.log (12978160 / 12977089 : ℝ) :=
    le_trans (by norm_num [Finset.sum_range_succ]) hr_u3.1
  have hlog_u3_eq : Real.log (u3) = -12 * Real.log 2 + 4 * Real.log 3 + Real.log 5 + 3 * Real.log 7 + Real.log (12978160 / 12977089 : ℝ) := by
    dsimp only [u3]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_u3_lo : (35239338742128185 / 10 ^ 16 : ℝ) ≤ Real.log (u3) := by
    rw [hlog_u3_eq]; linarith only [hl2.2, hl3.1, hl5.1, hl7.1, hr_u3_b]
  have hr_N1 := PiTower.log_ratio_bounds (a := (84934656000 : ℝ)) (b := 84899120143) (by norm_num) (by norm_num) 2
  have hr_N1_b : Real.log (84934656000 / 84899120143 : ℝ) ≤ (41847809458912 / 10 ^ 17 : ℝ) :=
    hr_N1.2.trans (by norm_num [Finset.sum_range_succ])
  have hlog_N1_eq : Real.log ((84899120143 : ℝ)) = 23 * Real.log 2 + 4 * Real.log 3 + 3 * Real.log 5 - Real.log (84934656000 / 84899120143 : ℝ) := by
    have hsplit : ((84899120143 : ℝ)) = ((2 : ℝ) ^ 23 * (3 : ℝ) ^ 4 * (5 : ℝ) ^ 3) / (84934656000 / 84899120143 : ℝ) := by norm_num
    conv_lhs => rw [hsplit]
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_N1_lo : (251647295667588928 / 10 ^ 16 : ℝ) ≤ Real.log ((84899120143 : ℝ)) := by
    rw [hlog_N1_eq]; linarith only [hl2.1, hl3.1, hl5.1, hr_N1_b]
  have h1 : (21 / 10 : ℝ) * Real.log (21 / 10 : ℝ) < Real.log u2 := by
    have hm : (21 / 10 : ℝ) * Real.log (21 / 10 : ℝ) ≤ (21 / 10 : ℝ) * (741937344729377313 / 10 ^ 18 : ℝ) :=
      mul_le_mul_of_nonneg_left hlogx_hi (by norm_num)
    have hn : (21 / 10 : ℝ) * (741937344729377313 / 10 ^ 18 : ℝ) < (15580684239316983 / 10 ^ 16 : ℝ) := by
      norm_num
    exact lt_of_le_of_lt hm (lt_of_lt_of_le hn hlog_u2_lo)
  have h2 : u2 * Real.log (21 / 10 : ℝ) < Real.log u3 := by
    have hm : u2 * Real.log (21 / 10 : ℝ) ≤ u2 * (741937344729377313 / 10 ^ 18 : ℝ) :=
      mul_le_mul_of_nonneg_left hlogx_hi (by positivity)
    have hn : u2 * (741937344729377313 / 10 ^ 18 : ℝ) < (35239338742128185 / 10 ^ 16 : ℝ) := by
      norm_num [u2]
    exact lt_of_le_of_lt hm (lt_of_lt_of_le hn hlog_u3_lo)
  have h3 : u3 * Real.log (21 / 10 : ℝ) < Real.log (84899120143 : ℝ) := by
    have hm : u3 * Real.log (21 / 10 : ℝ) ≤ u3 * (741937344729377313 / 10 ^ 18 : ℝ) :=
      mul_le_mul_of_nonneg_left hlogx_hi (by positivity)
    have hn : u3 * (741937344729377313 / 10 ^ 18 : ℝ) < (251647295667588928 / 10 ^ 16 : ℝ) := by
      norm_num [u3]
    exact lt_of_le_of_lt hm (lt_of_lt_of_le hn hlog_N1_lo)
  exact tetration_four_lt_of_log_chain
    (x := 21 / 10) (u2 := u2) (u3 := u3) (y := 84899120143)
    (by norm_num) (by positivity) (by positivity) (by norm_num) h1 h2 h3

/-- Certified strict consecutive-integer bracket `84899120142 < PiTower.tetration (21 / 10) 4 < 84899120143`
(`^4 (21/10) ≈ 84899120142.8157`). -/
theorem tetration_twentyone_div_ten_four_bounds :
    (84899120142 : ℝ) < PiTower.tetration (21 / 10 : ℝ) 4 ∧
      PiTower.tetration (21 / 10 : ℝ) 4 < 84899120143 :=
  ⟨tetration_twentyone_div_ten_four_gt, tetration_twentyone_div_ten_four_lt⟩

/-- Unconditional height-4 non-integrality at `r = 21 / 10`. -/
theorem tetration_twentyone_div_ten_four_not_int :
    ¬ ∃ N : ℤ, PiTower.tetration (21 / 10 : ℝ) 4 = (N : ℝ) := by
  obtain ⟨hlo, hhi⟩ := tetration_twentyone_div_ten_four_bounds
  exact PiTower.not_exists_int_of_strict_bracket (k := 84899120142) (by simpa using hlo) (by simpa using hhi)

private theorem tetration_eleven_div_five_four_gt :
    (710566566677394410586696108268 : ℝ) < PiTower.tetration (11 / 5 : ℝ) 4 := by
  have hl2 := log_two_bounds_d62
  have hl3 := log_three_bounds_d62
  have hl5 := log_five_bounds_d62
  have hl7 := log_seven_bounds_d62
  have hl11 := log_eleven_bounds_d42
  have hlogx_eq : Real.log (11 / 5 : ℝ) = Real.log 11 - Real.log 5 :=
    Real.log_div (by norm_num) (by norm_num)
  have hlogx_lo : (78845736036427016946118424473894166029 / 10 ^ 38 : ℝ) ≤ Real.log (11 / 5 : ℝ) := by
    rw [hlogx_eq]; linarith only [hl11.1, hl5.2]
  have hlogx_hi : Real.log (11 / 5 : ℝ) ≤ (78845736036427016946118424473894166030 / 10 ^ 38 : ℝ) := by
    rw [hlogx_eq]; linarith only [hl11.2, hl5.1]
  set l2 : ℝ := (((2 : ℝ) ^ 7 * (5 : ℝ) ^ 6) / ((3 : ℝ) * (7 : ℝ) ^ 6)) * (63610177582715921 / 63608801246563219 : ℝ)
  set l3 : ℝ := (((3 : ℝ) ^ 7 * (5 : ℝ) ^ 3) / ((2 : ℝ) ^ 6 * (7 : ℝ) ^ 2)) * (20438626716240284 / 20437571718075589 : ℝ)
  have hr_l2 := PiTower.log_ratio_bounds (a := (63610177582715921 : ℝ)) (b := 63608801246563219) (by norm_num) (by norm_num) 4
  have hr_l2_b : Real.log (63610177582715921 / 63608801246563219 : ℝ) ≤ (216372771644813167861864429123927 / 10 ^ 37 : ℝ) :=
    hr_l2.2.trans (by norm_num [Finset.sum_range_succ])
  have hlog_l2_eq : Real.log (l2) = 7 * Real.log 2 - Real.log 3 + 6 * Real.log 5 - 6 * Real.log 7 + Real.log (63610177582715921 / 63608801246563219 : ℝ) := by
    dsimp only [l2]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_l2_hi : Real.log (l2) ≤ (1734606192801394372814605338425670124 / 10 ^ 36 : ℝ) := by
    rw [hlog_l2_eq]; linarith only [hl2.2, hl3.1, hl5.2, hl7.1, hr_l2_b]
  have hr_l3 := PiTower.log_ratio_bounds (a := (20438626716240284 : ℝ)) (b := 20437571718075589) (by norm_num) (by norm_num) 4
  have hr_l3_b : Real.log (20438626716240284 / 20437571718075589 : ℝ) ≤ (516191918690549430550116971696848 / 10 ^ 37 : ℝ) :=
    hr_l3.2.trans (by norm_num [Finset.sum_range_succ])
  have hlog_l3_eq : Real.log (l3) = -6 * Real.log 2 + 7 * Real.log 3 + 3 * Real.log 5 - 2 * Real.log 7 + Real.log (20438626716240284 / 20437571718075589 : ℝ) := by
    dsimp only [l3]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_l3_hi : Real.log (l3) ≤ (4467947995700639551797951454197993669 / 10 ^ 36 : ℝ) := by
    rw [hlog_l3_eq]; linarith only [hl2.1, hl3.2, hl5.2, hl7.1, hr_l3_b]
  have hr_N := PiTower.log_ratio_bounds (a := (177644041666560000000000000000 : ℝ)) (b := 177641641669348602646674027067) (by norm_num) (by norm_num) 4
  have hr_N_b : (135102387965616721810696771131362 / 10 ^ 37 : ℝ) ≤ Real.log (177644041666560000000000000000 / 177641641669348602646674027067 : ℝ) :=
    le_trans (by norm_num [Finset.sum_range_succ]) hr_N.1
  have hlog_N_eq : Real.log ((710566566677394410586696108268 : ℝ)) = 42 * Real.log 2 + 2 * Real.log 3 + 16 * Real.log 5 + 6 * Real.log 7 - Real.log (177644041666560000000000000000 / 177641641669348602646674027067 : ℝ) := by
    have hsplit : ((710566566677394410586696108268 : ℝ)) = ((2 : ℝ) ^ 42 * (3 : ℝ) ^ 2 * (5 : ℝ) ^ 16 * (7 : ℝ) ^ 6) / (177644041666560000000000000000 / 177641641669348602646674027067 : ℝ) := by norm_num
    conv_lhs => rw [hsplit]
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_N_hi : Real.log ((710566566677394410586696108268 : ℝ)) ≤ (68735860143892611640886324297689434743 / 10 ^ 36 : ℝ) := by
    rw [hlog_N_eq]; linarith only [hl2.2, hl3.2, hl5.2, hl7.2, hr_N_b]
  have h1 : Real.log l2 < (11 / 5 : ℝ) * Real.log (11 / 5 : ℝ) := by
    have hm : (11 / 5 : ℝ) * (78845736036427016946118424473894166029 / 10 ^ 38 : ℝ) ≤ (11 / 5 : ℝ) * Real.log (11 / 5 : ℝ) :=
      mul_le_mul_of_nonneg_left hlogx_lo (by norm_num)
    have hn : (1734606192801394372814605338425670124 / 10 ^ 36 : ℝ) < (11 / 5 : ℝ) * (78845736036427016946118424473894166029 / 10 ^ 38 : ℝ) := by
      norm_num
    exact lt_of_le_of_lt hlog_l2_hi (lt_of_lt_of_le hn hm)
  have h2 : Real.log l3 < l2 * Real.log (11 / 5 : ℝ) := by
    have hm : l2 * (78845736036427016946118424473894166029 / 10 ^ 38 : ℝ) ≤ l2 * Real.log (11 / 5 : ℝ) :=
      mul_le_mul_of_nonneg_left hlogx_lo (by positivity)
    have hn : (4467947995700639551797951454197993669 / 10 ^ 36 : ℝ) < l2 * (78845736036427016946118424473894166029 / 10 ^ 38 : ℝ) := by
      norm_num [l2]
    exact lt_of_le_of_lt hlog_l3_hi (lt_of_lt_of_le hn hm)
  have h3 : Real.log (710566566677394410586696108268 : ℝ) < l3 * Real.log (11 / 5 : ℝ) := by
    have hm : l3 * (78845736036427016946118424473894166029 / 10 ^ 38 : ℝ) ≤ l3 * Real.log (11 / 5 : ℝ) :=
      mul_le_mul_of_nonneg_left hlogx_lo (by positivity)
    have hn : (68735860143892611640886324297689434743 / 10 ^ 36 : ℝ) < l3 * (78845736036427016946118424473894166029 / 10 ^ 38 : ℝ) := by
      norm_num [l3]
    exact lt_of_le_of_lt hlog_N_hi (lt_of_lt_of_le hn hm)
  exact lt_tetration_four_of_log_chain
    (x := 11 / 5) (l2 := l2) (l3 := l3) (y := 710566566677394410586696108268)
    (by norm_num) (by positivity) (by positivity) (by norm_num) h1 h2 h3

private theorem tetration_eleven_div_five_four_lt :
    PiTower.tetration (11 / 5 : ℝ) 4 < 710566566677394410586696108269 := by
  have hl2 := log_two_bounds_d62
  have hl3 := log_three_bounds_d62
  have hl5 := log_five_bounds_d62
  have hl7 := log_seven_bounds_d62
  have hl11 := log_eleven_bounds_d42
  have hlogx_eq : Real.log (11 / 5 : ℝ) = Real.log 11 - Real.log 5 :=
    Real.log_div (by norm_num) (by norm_num)
  have hlogx_lo : (78845736036427016946118424473894166029 / 10 ^ 38 : ℝ) ≤ Real.log (11 / 5 : ℝ) := by
    rw [hlogx_eq]; linarith only [hl11.1, hl5.2]
  have hlogx_hi : Real.log (11 / 5 : ℝ) ≤ (78845736036427016946118424473894166030 / 10 ^ 38 : ℝ) := by
    rw [hlogx_eq]; linarith only [hl11.2, hl5.1]
  set u2 : ℝ := (((2 : ℝ) ^ 7 * (5 : ℝ) ^ 6) / ((3 : ℝ) * (7 : ℝ) ^ 6)) * (93182128722052501 / 93180112536319029 : ℝ)
  set u3 : ℝ := (((3 : ℝ) ^ 7 * (5 : ℝ) ^ 3) / ((2 : ℝ) ^ 6 * (7 : ℝ) ^ 2)) * (79288385638888559 / 79284292942129036 : ℝ)
  have hr_u2 := PiTower.log_ratio_bounds (a := (93182128722052501 : ℝ)) (b := 93180112536319029) (by norm_num) (by norm_num) 4
  have hr_u2_b : (216372771644813167861864429140798 / 10 ^ 37 : ℝ) ≤ Real.log (93182128722052501 / 93180112536319029 : ℝ) :=
    le_trans (by norm_num [Finset.sum_range_succ]) hr_u2.1
  have hlog_u2_eq : Real.log (u2) = 7 * Real.log 2 - Real.log 3 + 6 * Real.log 5 - 6 * Real.log 7 + Real.log (93182128722052501 / 93180112536319029 : ℝ) := by
    dsimp only [u2]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_u2_lo : (1734606192801394372814605338425671811 / 10 ^ 36 : ℝ) ≤ Real.log (u2) := by
    rw [hlog_u2_eq]; linarith only [hl2.1, hl3.2, hl5.1, hl7.2, hr_u2_b]
  have hr_u3 := PiTower.log_ratio_bounds (a := (79288385638888559 : ℝ)) (b := 79284292942129036) (by norm_num) (by norm_num) 4
  have hr_u3_b : (516191918690549430550116971863466 / 10 ^ 37 : ℝ) ≤ Real.log (79288385638888559 / 79284292942129036 : ℝ) :=
    le_trans (by norm_num [Finset.sum_range_succ]) hr_u3.1
  have hlog_u3_eq : Real.log (u3) = -6 * Real.log 2 + 7 * Real.log 3 + 3 * Real.log 5 - 2 * Real.log 7 + Real.log (79288385638888559 / 79284292942129036 : ℝ) := by
    dsimp only [u3]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_u3_lo : (4467947995700639551797951454198010329 / 10 ^ 36 : ℝ) ≤ Real.log (u3) := by
    rw [hlog_u3_eq]; linarith only [hl2.2, hl3.1, hl5.1, hl7.2, hr_u3_b]
  have hr_N1 := PiTower.log_ratio_bounds (a := (710576166666240000000000000000 : ℝ)) (b := 710566566677394410586696108269) (by norm_num) (by norm_num) 4
  have hr_N1_b : Real.log (710576166666240000000000000000 / 710566566677394410586696108269 : ℝ) ≤ (135102387965616721810696757058086 / 10 ^ 37 : ℝ) :=
    hr_N1.2.trans (by norm_num [Finset.sum_range_succ])
  have hlog_N1_eq : Real.log ((710566566677394410586696108269 : ℝ)) = 42 * Real.log 2 + 2 * Real.log 3 + 16 * Real.log 5 + 6 * Real.log 7 - Real.log (710576166666240000000000000000 / 710566566677394410586696108269 : ℝ) := by
    have hsplit : ((710566566677394410586696108269 : ℝ)) = ((2 : ℝ) ^ 42 * (3 : ℝ) ^ 2 * (5 : ℝ) ^ 16 * (7 : ℝ) ^ 6) / (710576166666240000000000000000 / 710566566677394410586696108269 : ℝ) := by norm_num
    conv_lhs => rw [hsplit]
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_N1_lo : (68735860143892611640886324297690842070 / 10 ^ 36 : ℝ) ≤ Real.log ((710566566677394410586696108269 : ℝ)) := by
    rw [hlog_N1_eq]; linarith only [hl2.1, hl3.1, hl5.1, hl7.1, hr_N1_b]
  have h1 : (11 / 5 : ℝ) * Real.log (11 / 5 : ℝ) < Real.log u2 := by
    have hm : (11 / 5 : ℝ) * Real.log (11 / 5 : ℝ) ≤ (11 / 5 : ℝ) * (78845736036427016946118424473894166030 / 10 ^ 38 : ℝ) :=
      mul_le_mul_of_nonneg_left hlogx_hi (by norm_num)
    have hn : (11 / 5 : ℝ) * (78845736036427016946118424473894166030 / 10 ^ 38 : ℝ) < (1734606192801394372814605338425671811 / 10 ^ 36 : ℝ) := by
      norm_num
    exact lt_of_le_of_lt hm (lt_of_lt_of_le hn hlog_u2_lo)
  have h2 : u2 * Real.log (11 / 5 : ℝ) < Real.log u3 := by
    have hm : u2 * Real.log (11 / 5 : ℝ) ≤ u2 * (78845736036427016946118424473894166030 / 10 ^ 38 : ℝ) :=
      mul_le_mul_of_nonneg_left hlogx_hi (by positivity)
    have hn : u2 * (78845736036427016946118424473894166030 / 10 ^ 38 : ℝ) < (4467947995700639551797951454198010329 / 10 ^ 36 : ℝ) := by
      norm_num [u2]
    exact lt_of_le_of_lt hm (lt_of_lt_of_le hn hlog_u3_lo)
  have h3 : u3 * Real.log (11 / 5 : ℝ) < Real.log (710566566677394410586696108269 : ℝ) := by
    have hm : u3 * Real.log (11 / 5 : ℝ) ≤ u3 * (78845736036427016946118424473894166030 / 10 ^ 38 : ℝ) :=
      mul_le_mul_of_nonneg_left hlogx_hi (by positivity)
    have hn : u3 * (78845736036427016946118424473894166030 / 10 ^ 38 : ℝ) < (68735860143892611640886324297690842070 / 10 ^ 36 : ℝ) := by
      norm_num [u3]
    exact lt_of_le_of_lt hm (lt_of_lt_of_le hn hlog_N1_lo)
  exact tetration_four_lt_of_log_chain
    (x := 11 / 5) (u2 := u2) (u3 := u3) (y := 710566566677394410586696108269)
    (by norm_num) (by positivity) (by positivity) (by norm_num) h1 h2 h3

/-- Certified strict consecutive-integer bracket `710566566677394410586696108268 < PiTower.tetration (11 / 5) 4 < 710566566677394410586696108269`
(`^4 (11/5) ≈ 7.105665666773944e29`). -/
theorem tetration_eleven_div_five_four_bounds :
    (710566566677394410586696108268 : ℝ) < PiTower.tetration (11 / 5 : ℝ) 4 ∧
      PiTower.tetration (11 / 5 : ℝ) 4 < 710566566677394410586696108269 :=
  ⟨tetration_eleven_div_five_four_gt, tetration_eleven_div_five_four_lt⟩

/-- Unconditional height-4 non-integrality at `r = 11 / 5`. -/
theorem tetration_eleven_div_five_four_not_int :
    ¬ ∃ N : ℤ, PiTower.tetration (11 / 5 : ℝ) 4 = (N : ℝ) := by
  obtain ⟨hlo, hhi⟩ := tetration_eleven_div_five_four_bounds
  exact PiTower.not_exists_int_of_strict_bracket (k := 710566566677394410586696108268) (by simpa using hlo) (by simpa using hhi)

private theorem tetration_nine_div_four_four_gt :
    (564967375645824646850229991713387282476367207217543083 : ℝ) < PiTower.tetration (9 / 4 : ℝ) 4 := by
  have hl2 := log_two_bounds_d62
  have hl3 := log_three_bounds_d62
  have hl5 := log_five_bounds_d62
  have hl7 := log_seven_bounds_d62
  have hlogx_eq : Real.log (9 / 4 : ℝ) = 2 * Real.log 3 - 2 * Real.log 2 := by
    have hs : (9 / 4 : ℝ) = (3 : ℝ) ^ 2 / (2 : ℝ) ^ 2 := by norm_num
    rw [hs, Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlogx_lo : (8109302162163287639560262309286982731439808469249883952280286 / (10 ^ 30 * 10 ^ 31) : ℝ) ≤ Real.log (9 / 4 : ℝ) := by
    rw [hlogx_eq]; linarith only [hl3.1, hl2.2]
  have hlogx_hi : Real.log (9 / 4 : ℝ) ≤ (8109302162163287639560262309286982731439808469249883952280287 / (10 ^ 30 * 10 ^ 31) : ℝ) := by
    rw [hlogx_eq]; linarith only [hl3.2, hl2.1]
  set l2 : ℝ := (((3 : ℝ) ^ 11 * (7 : ℝ)) / ((2 : ℝ) ^ 6 * (5 : ℝ) ^ 5)) * (88332118297528058565636921536 / 88330324501321692906652561443 : ℝ)
  set l3 : ℝ := (((5 : ℝ) ^ 11 * (7 : ℝ)) / ((2 : ℝ) ^ 10 * (3 : ℝ) ^ 7)) * (82909536924798177300068031516 / 82908071823138384532777857847 : ℝ)
  have hr_l2 := PiTower.log_ratio_bounds (a := (88332118297528058565636921536 : ℝ)) (b := 88330324501321692906652561443) (by norm_num) (by norm_num) 6
  have hr_l2_b : Real.log (88332118297528058565636921536 / 88330324501321692906652561443 : ℝ) ≤ (203076123935379551980648786062398954836174532388660093031 / (10 ^ 30 * 10 ^ 31) : ℝ) :=
    hr_l2.2.trans (by norm_num [Finset.sum_range_succ])
  have hlog_l2_eq : Real.log (l2) = -6 * Real.log 2 + 11 * Real.log 3 - 5 * Real.log 5 + Real.log 7 + Real.log (88332118297528058565636921536 / 88330324501321692906652561443 : ℝ) := by
    dsimp only [l2]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_l2_hi : Real.log (l2) ≤ (1824592986486739718901059019589571114573956905581223889263012 / (10 ^ 30 * 10 ^ 30) : ℝ) := by
    rw [hlog_l2_eq]; linarith only [hl2.1, hl3.2, hl5.1, hl7.2, hr_l2_b]
  have hr_l3 := PiTower.log_ratio_bounds (a := (82909536924798177300068031516 : ℝ)) (b := 82908071823138384532777857847) (by norm_num) (by norm_num) 6
  have hr_l3_b : Real.log (82909536924798177300068031516 / 82908071823138384532777857847 : ℝ) ≤ (176712433726870398396043214539628450460384411786300682985 / (10 ^ 30 * 10 ^ 31) : ℝ) :=
    hr_l3.2.trans (by norm_num [Finset.sum_range_succ])
  have hlog_l3_eq : Real.log (l3) = -10 * Real.log 2 - 7 * Real.log 3 + 11 * Real.log 5 + Real.log 7 + Real.log (82909536924798177300068031516 / 82908071823138384532777857847 : ℝ) := by
    dsimp only [l3]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_l3_hi : Real.log (l3) ≤ (5027987030797569178814507140213252113976310416614936056217156 / (10 ^ 30 * 10 ^ 30) : ℝ) := by
    rw [hlog_l3_eq]; linarith only [hl2.1, hl3.1, hl5.2, hl7.2, hr_l3_b]
  have hr_N := PiTower.log_ratio_bounds (a := (188322458548608215616743330571129094158789069072514361 : ℝ)) (b := 188321755489238952000000000000000000000000000000000000) (by norm_num) (by norm_num) 5
  have hr_N_b : Real.log (188322458548608215616743330571129094158789069072514361 / 188321755489238952000000000000000000000000000000000000 : ℝ) ≤ (37332811340826080100752416420290195005133564064309934759 / (10 ^ 30 * 10 ^ 31) : ℝ) :=
    hr_N.2.trans (by norm_num [Finset.sum_range_succ])
  have hlog_N_eq : Real.log ((564967375645824646850229991713387282476367207217543083 : ℝ)) = 39 * Real.log 2 + 30 * Real.log 3 + 36 * Real.log 5 + 3 * Real.log 7 + Real.log (188322458548608215616743330571129094158789069072514361 / 188321755489238952000000000000000000000000000000000000 : ℝ) := by
    have hsplit : ((564967375645824646850229991713387282476367207217543083 : ℝ)) = ((2 : ℝ) ^ 39 * (3 : ℝ) ^ 30 * (5 : ℝ) ^ 36 * (7 : ℝ) ^ 3) * (188322458548608215616743330571129094158789069072514361 / 188321755489238952000000000000000000000000000000000000 : ℝ) := by norm_num
    conv_lhs => rw [hsplit]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_N_hi : Real.log ((564967375645824646850229991713387282476367207217543083 : ℝ)) ≤ (123768607729955845292680814146258593535221625430501066447974322 / (10 ^ 30 * 10 ^ 30) : ℝ) := by
    rw [hlog_N_eq]; linarith only [hl2.2, hl3.2, hl5.2, hl7.2, hr_N_b]
  have h1 : Real.log l2 < (9 / 4 : ℝ) * Real.log (9 / 4 : ℝ) := by
    have hm : (9 / 4 : ℝ) * (8109302162163287639560262309286982731439808469249883952280286 / (10 ^ 30 * 10 ^ 31) : ℝ) ≤ (9 / 4 : ℝ) * Real.log (9 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left hlogx_lo (by norm_num)
    have hn : (1824592986486739718901059019589571114573956905581223889263012 / (10 ^ 30 * 10 ^ 30) : ℝ) < (9 / 4 : ℝ) * (8109302162163287639560262309286982731439808469249883952280286 / (10 ^ 30 * 10 ^ 31) : ℝ) := by
      norm_num
    exact lt_of_le_of_lt hlog_l2_hi (lt_of_lt_of_le hn hm)
  have h2 : Real.log l3 < l2 * Real.log (9 / 4 : ℝ) := by
    have hm : l2 * (8109302162163287639560262309286982731439808469249883952280286 / (10 ^ 30 * 10 ^ 31) : ℝ) ≤ l2 * Real.log (9 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left hlogx_lo (by positivity)
    have hn : (5027987030797569178814507140213252113976310416614936056217156 / (10 ^ 30 * 10 ^ 30) : ℝ) < l2 * (8109302162163287639560262309286982731439808469249883952280286 / (10 ^ 30 * 10 ^ 31) : ℝ) := by
      norm_num [l2]
    exact lt_of_le_of_lt hlog_l3_hi (lt_of_lt_of_le hn hm)
  have h3 : Real.log (564967375645824646850229991713387282476367207217543083 : ℝ) < l3 * Real.log (9 / 4 : ℝ) := by
    have hm : l3 * (8109302162163287639560262309286982731439808469249883952280286 / (10 ^ 30 * 10 ^ 31) : ℝ) ≤ l3 * Real.log (9 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left hlogx_lo (by positivity)
    have hn : (123768607729955845292680814146258593535221625430501066447974322 / (10 ^ 30 * 10 ^ 30) : ℝ) < l3 * (8109302162163287639560262309286982731439808469249883952280286 / (10 ^ 30 * 10 ^ 31) : ℝ) := by
      norm_num [l3]
    exact lt_of_le_of_lt hlog_N_hi (lt_of_lt_of_le hn hm)
  exact lt_tetration_four_of_log_chain
    (x := 9 / 4) (l2 := l2) (l3 := l3) (y := 564967375645824646850229991713387282476367207217543083)
    (by norm_num) (by positivity) (by positivity) (by norm_num) h1 h2 h3

private theorem tetration_nine_div_four_four_lt :
    PiTower.tetration (9 / 4 : ℝ) 4 < 564967375645824646850229991713387282476367207217543084 := by
  have hl2 := log_two_bounds_d62
  have hl3 := log_three_bounds_d62
  have hl5 := log_five_bounds_d62
  have hl7 := log_seven_bounds_d62
  have hlogx_eq : Real.log (9 / 4 : ℝ) = 2 * Real.log 3 - 2 * Real.log 2 := by
    have hs : (9 / 4 : ℝ) = (3 : ℝ) ^ 2 / (2 : ℝ) ^ 2 := by norm_num
    rw [hs, Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlogx_lo : (8109302162163287639560262309286982731439808469249883952280286 / (10 ^ 30 * 10 ^ 31) : ℝ) ≤ Real.log (9 / 4 : ℝ) := by
    rw [hlogx_eq]; linarith only [hl3.1, hl2.2]
  have hlogx_hi : Real.log (9 / 4 : ℝ) ≤ (8109302162163287639560262309286982731439808469249883952280287 / (10 ^ 30 * 10 ^ 31) : ℝ) := by
    rw [hlogx_eq]; linarith only [hl3.2, hl2.1]
  set u2 : ℝ := (((3 : ℝ) ^ 11 * (7 : ℝ)) / ((2 : ℝ) ^ 6 * (5 : ℝ) ^ 5)) * (48383046352717544263736778198 / 48382063818542290059160343867 : ℝ)
  set u3 : ℝ := (((5 : ℝ) ^ 11 * (7 : ℝ)) / ((2 : ℝ) ^ 10 * (3 : ℝ) ^ 7)) * (27693024127833556479143021861 / 27692534761988332047375950609 : ℝ)
  have hr_u2 := PiTower.log_ratio_bounds (a := (48383046352717544263736778198 : ℝ)) (b := 48382063818542290059160343867) (by norm_num) (by norm_num) 6
  have hr_u2_b : (203076123935379551980648786062398954836174532388660097710 / (10 ^ 30 * 10 ^ 31) : ℝ) ≤ Real.log (48383046352717544263736778198 / 48382063818542290059160343867 : ℝ) :=
    le_trans (by norm_num [Finset.sum_range_succ]) hr_u2.1
  have hlog_u2_eq : Real.log (u2) = -6 * Real.log 2 + 11 * Real.log 3 - 5 * Real.log 5 + Real.log 7 + Real.log (48383046352717544263736778198 / 48382063818542290059160343867 : ℝ) := by
    dsimp only [u2]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_u2_lo : (1824592986486739718901059019589571114573956905581223889263479 / (10 ^ 30 * 10 ^ 30) : ℝ) ≤ Real.log (u2) := by
    rw [hlog_u2_eq]; linarith only [hl2.2, hl3.1, hl5.2, hl7.1, hr_u2_b]
  have hr_u3 := PiTower.log_ratio_bounds (a := (27693024127833556479143021861 : ℝ)) (b := 27692534761988332047375950609) (by norm_num) (by norm_num) 6
  have hr_u3_b : (176712433726870398396043214539628450460384411786300783159 / (10 ^ 30 * 10 ^ 31) : ℝ) ≤ Real.log (27693024127833556479143021861 / 27692534761988332047375950609 : ℝ) :=
    le_trans (by norm_num [Finset.sum_range_succ]) hr_u3.1
  have hlog_u3_eq : Real.log (u3) = -10 * Real.log 2 - 7 * Real.log 3 + 11 * Real.log 5 + Real.log 7 + Real.log (27693024127833556479143021861 / 27692534761988332047375950609 : ℝ) := by
    dsimp only [u3]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_u3_lo : (5027987030797569178814507140213252113976310416614936056227172 / (10 ^ 30 * 10 ^ 30) : ℝ) ≤ Real.log (u3) := by
    rw [hlog_u3_eq]; linarith only [hl2.2, hl3.2, hl5.1, hl7.1, hr_u3_b]
  have hr_N1 := PiTower.log_ratio_bounds (a := (141241843911456161712557497928346820619091801804385771 : ℝ)) (b := 141241316616929214000000000000000000000000000000000000) (by norm_num) (by norm_num) 5
  have hr_N1_b : (37332811340826080100752416420290195005133564064327634895 / (10 ^ 30 * 10 ^ 31) : ℝ) ≤ Real.log (141241843911456161712557497928346820619091801804385771 / 141241316616929214000000000000000000000000000000000000 : ℝ) :=
    le_trans (by norm_num [Finset.sum_range_succ]) hr_N1.1
  have hlog_N1_eq : Real.log ((564967375645824646850229991713387282476367207217543084 : ℝ)) = 39 * Real.log 2 + 30 * Real.log 3 + 36 * Real.log 5 + 3 * Real.log 7 + Real.log (141241843911456161712557497928346820619091801804385771 / 141241316616929214000000000000000000000000000000000000 : ℝ) := by
    have hsplit : ((564967375645824646850229991713387282476367207217543084 : ℝ)) = ((2 : ℝ) ^ 39 * (3 : ℝ) ^ 30 * (5 : ℝ) ^ 36 * (7 : ℝ) ^ 3) * (141241843911456161712557497928346820619091801804385771 / 141241316616929214000000000000000000000000000000000000 : ℝ) := by norm_num
    conv_lhs => rw [hsplit]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_N1_lo : (123768607729955845292680814146258593535221625430501066449744333 / (10 ^ 30 * 10 ^ 30) : ℝ) ≤ Real.log ((564967375645824646850229991713387282476367207217543084 : ℝ)) := by
    rw [hlog_N1_eq]; linarith only [hl2.1, hl3.1, hl5.1, hl7.1, hr_N1_b]
  have h1 : (9 / 4 : ℝ) * Real.log (9 / 4 : ℝ) < Real.log u2 := by
    have hm : (9 / 4 : ℝ) * Real.log (9 / 4 : ℝ) ≤ (9 / 4 : ℝ) * (8109302162163287639560262309286982731439808469249883952280287 / (10 ^ 30 * 10 ^ 31) : ℝ) :=
      mul_le_mul_of_nonneg_left hlogx_hi (by norm_num)
    have hn : (9 / 4 : ℝ) * (8109302162163287639560262309286982731439808469249883952280287 / (10 ^ 30 * 10 ^ 31) : ℝ) < (1824592986486739718901059019589571114573956905581223889263479 / (10 ^ 30 * 10 ^ 30) : ℝ) := by
      norm_num
    exact lt_of_le_of_lt hm (lt_of_lt_of_le hn hlog_u2_lo)
  have h2 : u2 * Real.log (9 / 4 : ℝ) < Real.log u3 := by
    have hm : u2 * Real.log (9 / 4 : ℝ) ≤ u2 * (8109302162163287639560262309286982731439808469249883952280287 / (10 ^ 30 * 10 ^ 31) : ℝ) :=
      mul_le_mul_of_nonneg_left hlogx_hi (by positivity)
    have hn : u2 * (8109302162163287639560262309286982731439808469249883952280287 / (10 ^ 30 * 10 ^ 31) : ℝ) < (5027987030797569178814507140213252113976310416614936056227172 / (10 ^ 30 * 10 ^ 30) : ℝ) := by
      norm_num [u2]
    exact lt_of_le_of_lt hm (lt_of_lt_of_le hn hlog_u3_lo)
  have h3 : u3 * Real.log (9 / 4 : ℝ) < Real.log (564967375645824646850229991713387282476367207217543084 : ℝ) := by
    have hm : u3 * Real.log (9 / 4 : ℝ) ≤ u3 * (8109302162163287639560262309286982731439808469249883952280287 / (10 ^ 30 * 10 ^ 31) : ℝ) :=
      mul_le_mul_of_nonneg_left hlogx_hi (by positivity)
    have hn : u3 * (8109302162163287639560262309286982731439808469249883952280287 / (10 ^ 30 * 10 ^ 31) : ℝ) < (123768607729955845292680814146258593535221625430501066449744333 / (10 ^ 30 * 10 ^ 30) : ℝ) := by
      norm_num [u3]
    exact lt_of_le_of_lt hm (lt_of_lt_of_le hn hlog_N1_lo)
  exact tetration_four_lt_of_log_chain
    (x := 9 / 4) (u2 := u2) (u3 := u3) (y := 564967375645824646850229991713387282476367207217543084)
    (by norm_num) (by positivity) (by positivity) (by norm_num) h1 h2 h3

/-- Certified strict consecutive-integer bracket `564967375645824646850229991713387282476367207217543083 < PiTower.tetration (9 / 4) 4 < 564967375645824646850229991713387282476367207217543084`
(`^4 (9/4) ≈ 5.649673756458246e53`). -/
theorem tetration_nine_div_four_four_bounds :
    (564967375645824646850229991713387282476367207217543083 : ℝ) < PiTower.tetration (9 / 4 : ℝ) 4 ∧
      PiTower.tetration (9 / 4 : ℝ) 4 < 564967375645824646850229991713387282476367207217543084 :=
  ⟨tetration_nine_div_four_four_gt, tetration_nine_div_four_four_lt⟩

/-- Unconditional height-4 non-integrality at `r = 9 / 4`. -/
theorem tetration_nine_div_four_four_not_int :
    ¬ ∃ N : ℤ, PiTower.tetration (9 / 4 : ℝ) 4 = (N : ℝ) := by
  obtain ⟨hlo, hhi⟩ := tetration_nine_div_four_four_bounds
  exact PiTower.not_exists_int_of_strict_bracket (k := 564967375645824646850229991713387282476367207217543083) (by simpa using hlo) (by simpa using hhi)

end S3_SuperExpRationalHeight4NonInt

/-! ## Section 4: Anisotropic No-Shortcut Theorem for `𝔾_a × 𝔾_m³` Laurent Determinants & Mandatory `O3` Witnesses -/

section S4_AnisotropicPhilipponNecessityAndO3

/-- **Anisotropic No-Shortcut Theorem for `𝔾_a × 𝔾_m³` Laurent Determinants (`R6.M2e`):**
For ANY real exponents `d₀ d₁ d₂ d₃ t s₁ s₂ α : ℝ`:
1. `d₀ + d₃ ≤ t` (1D per-point `W`-line jet threshold `T ≥ (D₀ + 1)(D₃ + 1)` of
   `GaGm3TorusAndSubgroupZeroEstimate` Part 2),
2. `d₁ + d₂ < s₁ + s₂` (2D torus Tijdeman threshold `S₁ S₂ > (D₁ + 1)(D₂ + 1)`),
3. `t < α` (analytic `u`-series tail convergence `A > T`), and
4. `(d₁ + d₂ + s₁ + s₂) / 2 ≤ α` (analytic `ζ`-series tail & Liouville height domination),
we strictly have `d₀ + d₁ + d₂ + d₃ < 2 * α`, violating the Laurent low-rank condition
`2 * α ≤ d₀ + d₁ + d₂ + d₃`. Thus no 1D per-point jet zero estimate can close the anisotropic
Five-Exponentials Laurent determinant without Philippon's multi-point `+ s` gain. -/
theorem anisotropic_one_point_jet_violates_laurent_rank
    {d₀ d₁ d₂ d₃ t s₁ s₂ α : ℝ}
    (hjet : d₀ + d₃ ≤ t)
    (htorus : d₁ + d₂ < s₁ + s₂)
    (hu : t < α)
    (hzeta : (d₁ + d₂ + s₁ + s₂) / 2 ≤ α) :
    d₀ + d₁ + d₂ + d₃ < 2 * α := by
  linarith

/-- Pairwise analytic `ζ`-tail corollary: `d₁ + s₁ ≤ α ∧ d₂ + s₂ ≤ α` implies
`(d₁ + d₂ + s₁ + s₂) / 2 ≤ α`, so the one-point jet threshold strictly violates Laurent low-rank. -/
theorem anisotropic_one_point_jet_violates_laurent_rank_of_pairs
    {d₀ d₁ d₂ d₃ t s₁ s₂ α : ℝ}
    (hjet : d₀ + d₃ ≤ t)
    (htorus : d₁ + d₂ < s₁ + s₂)
    (hu : t < α)
    (hzeta1 : d₁ + s₁ ≤ α)
    (hzeta2 : d₂ + s₂ ≤ α) :
    d₀ + d₁ + d₂ + d₃ < 2 * α :=
  anisotropic_one_point_jet_violates_laurent_rank hjet htorus hu (by linarith)

/-- Max-form analytic `ζ`-tail corollary: `max d₁ d₂ + max s₁ s₂ ≤ α` implies
`(d₁ + d₂ + s₁ + s₂) / 2 ≤ α`, so the one-point jet threshold strictly violates Laurent low-rank. -/
theorem anisotropic_one_point_jet_violates_laurent_rank_of_max
    {d₀ d₁ d₂ d₃ t s₁ s₂ α : ℝ}
    (hjet : d₀ + d₃ ≤ t)
    (htorus : d₁ + d₂ < s₁ + s₂)
    (hu : t < α)
    (hmax : max d₁ d₂ + max s₁ s₂ ≤ α) :
    d₀ + d₁ + d₂ + d₃ < 2 * α := by
  have h1 : d₁ ≤ max d₁ d₂ := le_max_left d₁ d₂
  have h2 : d₂ ≤ max d₁ d₂ := le_max_right d₁ d₂
  have h3 : s₁ ≤ max s₁ s₂ := le_max_left s₁ s₂
  have h4 : s₂ ≤ max s₁ s₂ := le_max_right s₁ s₂
  exact anisotropic_one_point_jet_violates_laurent_rank hjet htorus hu (by linarith)

/-- **Philippon Multi-Point Gain Necessity (Contrapositive):**
Any exponent tuple satisfying the 2D torus Tijdeman condition `d₁ + d₂ < s₁ + s₂`, analytic
`u`-tail `t < α`, analytic `ζ`-tail `(d₁ + d₂ + s₁ + s₂) / 2 ≤ α`, AND the Laurent low-rank
requirement `2 * α ≤ d₀ + d₁ + d₂ + d₃` MUST strictly break the one-point `W`-line jet threshold:
`t < d₀ + d₃`. -/
theorem philippon_gain_necessary_for_laurent_rank
    {d₀ d₁ d₂ d₃ t s₁ s₂ α : ℝ}
    (htorus : d₁ + d₂ < s₁ + s₂)
    (hu : t < α)
    (hzeta : (d₁ + d₂ + s₁ + s₂) / 2 ≤ α)
    (hrank : 2 * α ≤ d₀ + d₁ + d₂ + d₃) :
    t < d₀ + d₃ := by
  by_contra hle
  push Not at hle
  have hlt := anisotropic_one_point_jet_violates_laurent_rank hle htorus hu hzeta
  linarith

/-- **`O3` Witness (Philippon Multi-Point Scale Achieves Laurent Low-Rank & Proves `hjet` Necessity):**
At `(d₀, d₁, d₂, d₃, t, s₁, s₂, α) = (18, 7, 7, 7, 18, 11, 11, 19)`:
- Philippon's multi-point `+ s` gain holds: `18 + 7 ≤ 18 + min 11 11` (`25 ≤ 29`),
- 2D torus Tijdeman holds: `7 + 7 < 11 + 11` (`14 < 22`),
- analytic `u`-tail holds: `18 < 19`,
- analytic `ζ`-tail holds: `7 + 11 < 19` (hence `(7 + 7 + 11 + 11) / 2 ≤ 19`),
- Laurent low-rank STRICTLY holds: `2 * 19 < 18 + 7 + 7 + 7` (`38 < 39`),
- while the one-point jet hypothesis fails: `¬ (18 + 7 ≤ 18)`. -/
theorem o3_philippon_scale_satisfies_laurent_rank :
    let d₀ : ℝ := 18
    let d₁ : ℝ := 7
    let d₂ : ℝ := 7
    let d₃ : ℝ := 7
    let t : ℝ := 18
    let s₁ : ℝ := 11
    let s₂ : ℝ := 11
    let α : ℝ := 19
    (d₀ + d₃ ≤ t + min s₁ s₂) ∧
      (d₁ + d₂ < s₁ + s₂) ∧
      (t < α) ∧
      (d₁ + s₁ < α ∧ d₂ + s₂ < α ∧ (d₁ + d₂ + s₁ + s₂) / 2 ≤ α) ∧
      (2 * α < d₀ + d₁ + d₂ + d₃) ∧
      ¬ (d₀ + d₃ ≤ t) := by
  norm_num

/-- **`O3` Necessity Witness (`htorus` is Necessary):**
Dropping `d₁ + d₂ < s₁ + s₂` allows `(d₀, d₁, d₂, d₃, t, s₁, s₂, α) = (9, 10, 10, 0, 9, 0, 0, 10)`
to satisfy `hjet`, `hu`, `hzeta`, AND `2 * α < d₀ + d₁ + d₂ + d₃`. -/
theorem o3_anisotropic_torus_hypothesis_necessary :
    let d₀ : ℝ := 9
    let d₁ : ℝ := 10
    let d₂ : ℝ := 10
    let d₃ : ℝ := 0
    let t : ℝ := 9
    let s₁ : ℝ := 0
    let s₂ : ℝ := 0
    let α : ℝ := 10
    (d₀ + d₃ ≤ t) ∧ (t < α) ∧ ((d₁ + d₂ + s₁ + s₂) / 2 ≤ α) ∧
      (2 * α < d₀ + d₁ + d₂ + d₃) ∧ ¬ (d₁ + d₂ < s₁ + s₂) := by
  norm_num

/-- **`O3` Necessity Witness (`hu` is Necessary):**
Dropping `t < α` allows `(d₀, d₁, d₂, d₃, t, s₁, s₂, α) = (12, 4, 4, 0, 12, 5, 5, 9)` to satisfy
`hjet`, `htorus`, `hzeta`, AND `2 * α < d₀ + d₁ + d₂ + d₃`. -/
theorem o3_anisotropic_u_tail_hypothesis_necessary :
    let d₀ : ℝ := 12
    let d₁ : ℝ := 4
    let d₂ : ℝ := 4
    let d₃ : ℝ := 0
    let t : ℝ := 12
    let s₁ : ℝ := 5
    let s₂ : ℝ := 5
    let α : ℝ := 9
    (d₀ + d₃ ≤ t) ∧ (d₁ + d₂ < s₁ + s₂) ∧ ((d₁ + d₂ + s₁ + s₂) / 2 ≤ α) ∧
      (2 * α < d₀ + d₁ + d₂ + d₃) ∧ ¬ (t < α) := by
  norm_num

/-- **`O3` Necessity Witness (`hzeta` is Necessary):**
Dropping `(d₁ + d₂ + s₁ + s₂) / 2 ≤ α` allows `(d₀, d₁, d₂, d₃, t, s₁, s₂, α) = (9, 6, 6, 0, 9, 7, 7, 10)`
to satisfy `hjet`, `htorus`, `hu`, AND `2 * α < d₀ + d₁ + d₂ + d₃`. -/
theorem o3_anisotropic_zeta_tail_hypothesis_necessary :
    let d₀ : ℝ := 9
    let d₁ : ℝ := 6
    let d₂ : ℝ := 6
    let d₃ : ℝ := 0
    let t : ℝ := 9
    let s₁ : ℝ := 7
    let s₂ : ℝ := 7
    let α : ℝ := 10
    (d₀ + d₃ ≤ t) ∧ (d₁ + d₂ < s₁ + s₂) ∧ (t < α) ∧
      (2 * α < d₀ + d₁ + d₂ + d₃) ∧ ¬ ((d₁ + d₂ + s₁ + s₂) / 2 ≤ α) := by
  norm_num

/-- **`O3` Exact Sharpness Witness (`2,406,306,770,199` is Sharp to the Single Integer):**
The mediant `r = 3480966820637 / 2406306770200` lies strictly inside
`(1747377566824 / 1207919145973, 1733589253813 / 1198387624227)` and attains exact reduced
denominator `r.den = 2406306770200 = 1207919145973 + 1198387624227`. -/
theorem o3_mediant_2406306770200_attained :
    let r : ℚ := 3480966820637 / 2406306770200
    (1747377566824 : ℚ) / 1207919145973 < r ∧
      r < (1733589253813 : ℚ) / 1198387624227 ∧
      r.den = 2406306770200 := by
  have h := farey_mediant_mem_and_den_eq
    (p₁ := 1747377566824) (q₁ := 1207919145973)
    (p₂ := 1733589253813) (q₂ := 1198387624227)
    (by norm_num) (by norm_num) (by norm_num)
  simpa using h

/-- **`O3` Exact Sharpness Witness for `2 ^ (2 ^ √2)` (`519,851,026,750` is Sharp to the Single Integer):**
The mediant `r = 3297366609633 / 519851026751` lies strictly inside
`(897069001471 / 141428690434, 2400297608162 / 378422336317)` and attains exact reduced
denominator `r.den = 519851026751 = 141428690434 + 378422336317`. -/
theorem o3_mediant_519851026751_attained :
    let r : ℚ := 3297366609633 / 519851026751
    (897069001471 : ℚ) / 141428690434 < r ∧
      r < (2400297608162 : ℚ) / 378422336317 ∧
      r.den = 519851026751 := by
  have h := farey_mediant_mem_and_den_eq
    (p₁ := 897069001471) (q₁ := 141428690434)
    (p₂ := 2400297608162) (q₂ := 378422336317)
    (by norm_num) (by norm_num) (by norm_num)
  simpa using h

end S4_AnisotropicPhilipponNecessityAndO3

end PiTower.MoonshotTrillionDenomAndSuperExpRationals
