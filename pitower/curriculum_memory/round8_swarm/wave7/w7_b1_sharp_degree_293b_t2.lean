import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Algebraic.Basic
import PiTower.Verified.Defs
import PiTower.Verified.GelfondSchneider
import PiTower.Verified.GelfondSchneiderCorollaries
import PiTower.Verified.MoonshotSuperRootDichotomyAndBounds
import PiTower.Verified.MoonshotTrillionDenomAndSuperExpRationals

/-!
# Round 8 Wave 7 (`w7_b1_sharp_degree_293b_t2`): Exact Sharp Algebraic-Degree Lower Bound `[ℚ(r^r) : ℚ] ≥ 293,534,171,136` on `r ∈ (1, 3/2)` (`t_2`), Sharpness Witness `(25/24)^9`, & Unrestricted `176,319,369,216` Bound (`(7/6)^16`)

Track B (`t2_irrational`) | Wave 7 micro-worker W7-B1.

## Summary of Formalized Results (`PiTower.Staging.W7B1SharpDegree293B`)

1. **Pure Binomial Minimal Polynomial, Root-Power Factorization & Symbolic Degree Upper Bound (Section 1):**
   - `minpoly_rat_rpow_self_binomial` and `rpow_degree_dvd_den_and_two_pow_div_le_den` (from W6-B1):
     for every positive non-integer rational `r`, letting `d := [ℚ(r^r) : ℚ]` and `m := r.den / d`,
     `d * m = r.den` and `∃ q₀ : ℚ, 0 < q₀ ∧ q₀ ^ m = r ∧ r.den = q₀.den ^ m ∧ 2 ≤ q₀.den`.
   - `rpow_degree_le_of_eq_pow`: symbolic degree upper bound `[ℚ(r^r) : ℚ] ≤ d₀` whenever
     `s ^ k = r` and `k * d₀ = r.den`, without expanding huge exponents like `25 ^ 9` or `7 ^ 16`.

2. **Exact Exponent-Base Constraint on `(1, 3/2)` & Sharp `293,534,171,136` Lower Bound (Section 2):**
   - `rat_root_den_constraint_of_Ioo_one_three_halves`: when `1 < r < 3 / 2` and `q₀ ^ m = r` (`m ≥ 1`),
     `((v + 1) / v) ^ m ≤ r < 3 / 2` where `v := q₀.den`, so `2 * (v + 1) ^ m < 3 * v ^ m`, and by
     discrete Bernoulli's inequality (`bernoulli_nat_succ`), **`2 * m + 1 ≤ q₀.den`**.
   - `rpow_degree_ge_293_billion_of_Ioo_one_three_halves`: 3-case split (`m ≤ 8`, `m = 9`, `10 ≤ m`)
     proving unconditionally that EVERY rational `r ∈ (1, 3 / 2)` with `2406306770200 ≤ r.den`
     satisfies `293534171136 ≤ [ℚ(r^r) : ℚ]`.

3. **Exact Sharpness Witness `(25 / 24) ^ 9` & Specialization to `t_2` (`^4 r = 2`) (Section 3):**
   - `rpow_degree_293_billion_sharp_witness`: proves unconditionally for `r_* := ((25 : ℚ) / 24) ^ 9`
     that `1 < r_* < 3 / 2`, `r_*.den = 24 ^ 9 ≥ 2406306770200`, and `[ℚ(r_*^{r_*}) : ℚ] = 293534171136`.
   - `tet4_eq_two_implies_rpow_degree_ge_293_billion`: specializes to every `r : ℚ` (`0 < r`) with
     `PiTower.tetration (r : ℝ) 4 = 2` to obtain `293534171136 ≤ [ℚ(r^r) : ℚ]`.

4. **Unrestricted Sharp Lower Bound (`176,319,369,216`) & O3 Hypothesis-Necessity Controls (Section 4):**
   - `rpow_degree_ge_176_billion_of_den_ge_trillion`: proves without `r < 3 / 2` that every `r > 0`
     with `2406306770200 ≤ r.den` satisfies `176319369216 ≤ [ℚ(r^r) : ℚ]`.
   - `o3_control_unrestricted_sharp_witness_seven_sixths_pow_16`: proves `r_u := ((7 : ℚ) / 6) ^ 16`
     satisfies `3 / 2 < r_u`, `r_u.den = 6 ^ 16 ≥ 2406306770200`, and `[ℚ(r_u^{r_u}) : ℚ] = 176319369216 < 293534171136`,
     confirming that `r < 3 / 2` is strictly necessary to reach `293,534,171,136`.
   - `o3_control_small_den_five_fourths_degree_four`: proves `r_s := 5 / 4 ∈ (1, 3 / 2)` satisfies
     `r_s.den = 4 < 2406306770200` and `[ℚ(r_s^{r_s}) : ℚ] = 4 < 293534171136`, confirming that
     `2406306770200 ≤ r.den` is strictly necessary.
-/

namespace PiTower.Staging.W7B1SharpDegree293B

open Polynomial IntermediateField

/-! ## Section 1: Pure Binomial Minimal Polynomial, Factorization & Symbolic Upper Bound -/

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

/-- Radical identity `((r : ℝ) ^ (r : ℝ)) ^ r.den = ((r ^ r.num.toNat : ℚ) : ℝ)` for `r > 0`. -/
theorem rpow_self_pow_den_eq {r : ℚ} (hr : 0 < r) :
    ((r : ℝ) ^ (r : ℝ)) ^ r.den = ((r ^ r.num.toNat : ℚ) : ℝ) := by
  have hr_R : (0 : ℝ) < (r : ℝ) := Rat.cast_pos.mpr hr
  have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr_R.le]
  have hmul : (r : ℝ) * (r.den : ℝ) = (r.num.toNat : ℝ) := by
    have h1 : (r : ℝ) * (r.den : ℝ) = (r.num : ℝ) := by exact_mod_cast Rat.mul_den_eq_num r
    have h2 : (r.num.toNat : ℤ) = r.num := Int.toNat_of_nonneg hnum_pos.le
    rw [h1]
    exact_mod_cast h2.symm
  rw [hmul, Real.rpow_natCast, Rat.cast_pow]

private theorem monic_eq_of_dvd_of_natDegree_eq {K : Type*} [Field K] {f g : K[X]}
    (hf : f.Monic) (hg : g.Monic) (hdvd : f ∣ g) (hdeg : f.natDegree = g.natDegree) : f = g := by
  rcases hdvd with ⟨h, rfl⟩
  have hf0 : f ≠ 0 := hf.ne_zero
  have hh0 : h ≠ 0 := right_ne_zero_of_mul hg.ne_zero
  have hdeg_mul : (f * h).natDegree = f.natDegree + h.natDegree := Polynomial.natDegree_mul hf0 hh0
  have hh_deg0 : h.natDegree = 0 := by omega
  have hh_eq_C : h = C (h.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hh_deg0
  have hlc : (f * h).leadingCoeff = 1 := hg.leadingCoeff
  rw [Polynomial.leadingCoeff_mul, hf.leadingCoeff, one_mul, hh_eq_C, Polynomial.leadingCoeff_C] at hlc
  rw [hh_eq_C, hlc, map_one, mul_one]

/-- Pure binomial minimal polynomial theorem for `r^r`: for every rational `r > 0`, let
`α = (r : ℝ) ^ (r : ℝ)` and `d = (minpoly ℚ α).natDegree`. Then `minpoly ℚ α = X ^ d - C q` for a
positive rational `q > 0`, with `d ∣ r.den`, `α ^ d = (q : ℝ)`, `q ^ (r.den / d) = r ^ r.num.toNat`,
and `[ℚ(α) : ℚ] = d`. -/
theorem minpoly_rat_rpow_self_binomial {r : ℚ} (hr : 0 < r) :
    let α : ℝ := (r : ℝ) ^ (r : ℝ)
    let d : ℕ := (minpoly ℚ α).natDegree
    ∃ q : ℚ, 0 < q ∧
      minpoly ℚ α = X ^ d - C q ∧
      α ^ d = (q : ℝ) ∧
      d ∣ r.den ∧
      q ^ (r.den / d) = r ^ r.num.toNat ∧
      Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {α}) = d := by
  intro α d
  have hr_R : (0 : ℝ) < (r : ℝ) := Rat.cast_pos.mpr hr
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hr_R (r : ℝ)
  have hα_alg : IsAlgebraic ℚ α := PiTower.GelfondSchneiderCorollaries.isAlgebraic_rat_rpow_self hr
  have hα_int : IsIntegral ℚ α := hα_alg.isIntegral
  let M : ℚ[X] := minpoly ℚ α
  have hM_monic : M.Monic := minpoly.monic hα_int
  have hM_irr : Irreducible M := minpoly.irreducible hα_int
  have hd_pos : 0 < d := minpoly.natDegree_pos hα_int
  let a : ℕ := r.num.toNat
  let b : ℕ := r.den
  have hb_pos : 0 < b := r.pos
  have hpow_b : α ^ b = ((r ^ a : ℚ) : ℝ) := rpow_self_pow_den_eq hr
  have hM_dvd_b : M ∣ X ^ b - C (r ^ a) := by
    refine minpoly.dvd ℚ α ?_
    simp [hpow_b]
  have hnorm_pow : (Algebra.norm ℚ (AdjoinRoot.root M)) ^ b = (r ^ a) ^ d := by
    have heval := eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ hM_dvd_b (AdjoinRoot.eval₂_root M)
    rw [eval₂_sub, eval₂_pow, eval₂_C, eval₂_X, sub_eq_zero] at heval
    rw [← map_pow, heval, ← AdjoinRoot.algebraMap_eq, Algebra.norm_algebraMap,
      (AdjoinRoot.powerBasis hM_irr.ne_zero).finrank, AdjoinRoot.powerBasis_dim hM_irr.ne_zero]
  let q : ℚ := |Algebra.norm ℚ (AdjoinRoot.root M)|
  have hra_pos : (0 : ℚ) < r ^ a := pow_pos hr a
  have hrad_pos : (0 : ℚ) < (r ^ a) ^ d := pow_pos hra_pos d
  have hqb_eq : q ^ b = (r ^ a) ^ d := by
    dsimp only [q]
    rw [← abs_pow, hnorm_pow, abs_of_pos hrad_pos]
  have hq_pos : 0 < q := by
    dsimp only [q]
    refine abs_pos.mpr ?_
    intro h0
    rw [h0, zero_pow hb_pos.ne'] at hnorm_pow
    exact hrad_pos.ne' hnorm_pow.symm
  have hαd_eq : α ^ d = (q : ℝ) := by
    have hpow_R : (α ^ d) ^ b = (q : ℝ) ^ b := by
      calc (α ^ d) ^ b = α ^ (d * b) := (pow_mul α d b).symm
        _ = α ^ (b * d) := by rw [mul_comm]
        _ = (α ^ b) ^ d := pow_mul α b d
        _ = (((r ^ a) ^ d : ℚ) : ℝ) := by rw [hpow_b, ← Rat.cast_pow]
        _ = ((q ^ b : ℚ) : ℝ) := by rw [hqb_eq]
        _ = (q : ℝ) ^ b := by rw [Rat.cast_pow]
    exact (pow_left_inj₀ (pow_nonneg hα_pos.le d) (Rat.cast_nonneg.mpr hq_pos.le) hb_pos.ne').mp hpow_R
  have hM_dvd_d : M ∣ X ^ d - C q := by
    refine minpoly.dvd ℚ α ?_
    simp [hαd_eq]
  have hM_eq : M = X ^ d - C q :=
    monic_eq_of_dvd_of_natDegree_eq hM_monic (monic_X_pow_sub_C q hd_pos.ne') hM_dvd_d
      (by rw [natDegree_X_pow_sub_C])
  let g : ℕ := Nat.gcd d b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b hd_pos
  let u : ℤ := Nat.gcdA d b
  let v : ℤ := Nat.gcdB d b
  have hbez : (g : ℤ) = (d : ℤ) * u + (b : ℤ) * v := Nat.gcd_eq_gcd_ab d b
  let q_g : ℚ := q ^ u * (r ^ a) ^ v
  have hαg_eq : α ^ g = (q_g : ℝ) := by
    calc α ^ g = α ^ (g : ℤ) := (zpow_natCast α g).symm
      _ = α ^ ((d : ℤ) * u + (b : ℤ) * v) := by rw [hbez]
      _ = α ^ ((d : ℤ) * u) * α ^ ((b : ℤ) * v) := zpow_add₀ hα_pos.ne' _ _
      _ = (α ^ d) ^ u * (α ^ b) ^ v := by rw [zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
      _ = (q : ℝ) ^ u * ((r ^ a : ℚ) : ℝ) ^ v := by rw [hαd_eq, hpow_b]
      _ = (q_g : ℝ) := by dsimp only [q_g]; push_cast; rfl
  have hM_dvd_g : M ∣ X ^ g - C q_g := by
    refine minpoly.dvd ℚ α ?_
    simp [hαg_eq]
  have hd_le_g : d ≤ g := by
    have hle := Polynomial.natDegree_le_of_dvd hM_dvd_g (X_pow_sub_C_ne_zero hg_pos q_g)
    rwa [natDegree_X_pow_sub_C] at hle
  have hg_le_d : g ≤ d := Nat.le_of_dvd hd_pos (Nat.gcd_dvd_left d b)
  have hg_eq_d : g = d := le_antisymm hg_le_d hd_le_g
  have hd_dvd_b : d ∣ b := by
    have h : g ∣ b := Nat.gcd_dvd_right d b
    rwa [hg_eq_d] at h
  have hqk_eq : q ^ (b / d) = r ^ a := by
    have hmul_k : d * (b / d) = b := Nat.mul_div_cancel' hd_dvd_b
    have hpow_d : (q ^ (b / d)) ^ d = (r ^ a) ^ d := by
      rw [← pow_mul, mul_comm, hmul_k, hqb_eq]
    have hqk_nonneg : (0 : ℚ) ≤ q ^ (b / d) := pow_nonneg hq_pos.le _
    exact (pow_left_inj₀ hqk_nonneg hra_pos.le hd_pos.ne').mp hpow_d
  have hfinrank : Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {α}) = d :=
    IntermediateField.adjoin.finrank hα_int
  exact ⟨q, hq_pos, hM_eq, hαd_eq, hd_dvd_b, hqk_eq, hfinrank⟩

/-- Exact root-power factorization and exponential co-divisor bound `2 ^ (r.den / d) ≤ r.den`:
for every positive non-integer rational `r` (`0 < r`, `r.den ≠ 1`), let
`d := Module.finrank ℚ (IntermediateField.adjoin ℚ {((r : ℝ) ^ (r : ℝ))})` and `m := r.den / d`.
Then `d * m = r.den`, `r = q₀ ^ m` for a positive rational `q₀` with `q₀.den ≥ 2` and
`r.den = q₀.den ^ m`, and consequently `2 ^ m ≤ r.den`. -/
theorem rpow_degree_dvd_den_and_two_pow_div_le_den {r : ℚ} (hr : 0 < r) (hden : r.den ≠ 1) :
    let d : ℕ := Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {((r : ℝ) ^ (r : ℝ))})
    let m : ℕ := r.den / d
    d * m = r.den ∧
      (∃ q₀ : ℚ, 0 < q₀ ∧ q₀ ^ m = r ∧ r.den = q₀.den ^ m ∧ 2 ≤ q₀.den) ∧
      2 ^ m ≤ r.den := by
  intro d m
  obtain ⟨q, _, _, _, hd_dvd, hqm_eq, hfin⟩ := minpoly_rat_rpow_self_binomial hr
  have hd_eq : d = (minpoly ℚ ((r : ℝ) ^ (r : ℝ))).natDegree := hfin
  have hd_dvd' : d ∣ r.den := hd_eq ▸ hd_dvd
  have hdm : d * m = r.den := Nat.mul_div_cancel' hd_dvd'
  have hm_pos : 0 < m := by
    by_contra hm0
    simp only [not_lt, Nat.le_zero] at hm0
    rw [hm0, mul_zero] at hdm
    exact r.den_ne_zero hdm.symm
  have hqm_eq' : q ^ m = r ^ r.num.toNat := by
    dsimp only [m]
    rwa [hd_eq]
  have hm_dvd : m ∣ r.den := ⟨d, by linarith⟩
  have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr
  have hcop_ab : Nat.Coprime r.num.toNat r.den := by
    have habs : r.num.natAbs = r.num.toNat := by omega
    rw [← habs]
    exact r.reduced
  have hcop_am : r.num.toNat.Coprime m := hcop_ab.coprime_dvd_right hm_dvd
  obtain ⟨s₀, hs₀⟩ := (pow_mem_range_pow_of_coprime hcop_am r).mp ⟨q, hqm_eq'⟩
  dsimp only at hs₀
  let q₀ : ℚ := |s₀|
  have hq₀_pow : q₀ ^ m = r := by
    dsimp only [q₀]
    rw [← abs_pow, hs₀, abs_of_pos hr]
  have hq₀_pos : 0 < q₀ := by
    dsimp only [q₀]
    refine abs_pos.mpr ?_
    intro hs0
    rw [hs0, zero_pow hm_pos.ne'] at hs₀
    exact hr.ne' hs₀.symm
  have hden_pow : r.den = q₀.den ^ m := by
    rw [← hq₀_pow, Rat.den_pow]
  have hq₀_den_ge2 : 2 ≤ q₀.den := by
    have hpos : 0 < q₀.den := q₀.pos
    by_contra hlt2
    have h1 : q₀.den = 1 := by omega
    rw [h1, one_pow] at hden_pow
    exact hden hden_pow
  have h2m : 2 ^ m ≤ r.den := by
    rw [hden_pow]
    exact Nat.pow_le_pow_left hq₀_den_ge2 m
  exact ⟨hdm, ⟨q₀, hq₀_pos, hq₀_pow, hden_pow, hq₀_den_ge2⟩, h2m⟩

/-- Symbolic degree upper bound: if `r = s ^ k` (`r, s > 0`) and `k * d₀ = r.den` (`d₀ > 0`),
then `(r^r) ^ d₀ = s ^ r.num.toNat ∈ ℚ`, hence `[ℚ(r^r) : ℚ] ≤ d₀` without expanding large
exponents. -/
theorem rpow_degree_le_of_eq_pow {r s : ℚ} {k d₀ : ℕ}
    (hr : 0 < r) (hs : 0 < s) (hsk : s ^ k = r)
    (hd₀ : 0 < d₀) (hmul : k * d₀ = r.den) :
    Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {((r : ℝ) ^ (r : ℝ))}) ≤ d₀ := by
  let α : ℝ := (r : ℝ) ^ (r : ℝ)
  let a : ℕ := r.num.toNat
  obtain ⟨_, _, _, _, _, _, hfin⟩ := minpoly_rat_rpow_self_binomial hr
  have hr_R : (0 : ℝ) < (r : ℝ) := Rat.cast_pos.mpr hr
  have hs_R : (0 : ℝ) < (s : ℝ) := Rat.cast_pos.mpr hs
  have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq0 : k = 0 := by omega
    rw [hk_eq0, zero_mul] at hmul
    exact r.den_ne_zero hmul.symm
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  have hmul_R : (r.den : ℝ) = (k : ℝ) * (d₀ : ℝ) := by exact_mod_cast hmul.symm
  have hr_den_eq_a : (r : ℝ) * (r.den : ℝ) = (a : ℝ) := by
    have h1 : (r : ℝ) * (r.den : ℝ) = (r.num : ℝ) := by exact_mod_cast Rat.mul_den_eq_num r
    have h2 : (a : ℤ) = r.num := Int.toNat_of_nonneg hnum_pos.le
    rw [h1]
    exact_mod_cast h2.symm
  have hαd₀ : α ^ d₀ = ((s ^ a : ℚ) : ℝ) := by
    dsimp only [α]
    rw [← Real.rpow_natCast ((r : ℝ) ^ (r : ℝ)) d₀, ← Real.rpow_mul hr_R.le]
    have hmul_div : (r : ℝ) * (d₀ : ℝ) = (a : ℝ) / (k : ℝ) := by
      apply (eq_div_iff hk_ne).mpr
      calc (r : ℝ) * (d₀ : ℝ) * (k : ℝ)
          = (r : ℝ) * ((k : ℝ) * (d₀ : ℝ)) := by ring
        _ = (r : ℝ) * (r.den : ℝ) := by rw [hmul_R]
        _ = (a : ℝ) := hr_den_eq_a
    have hr_eq_sk : (r : ℝ) = (s : ℝ) ^ (k : ℝ) := by
      have h := congrArg (Rat.cast (K := ℝ)) hsk.symm
      simpa [Rat.cast_pow, Real.rpow_natCast] using h
    rw [hmul_div, hr_eq_sk, ← Real.rpow_mul hs_R.le]
    have hexp2 : (k : ℝ) * ((a : ℝ) / (k : ℝ)) = (a : ℝ) := mul_div_cancel₀ _ hk_ne
    rw [hexp2, Real.rpow_natCast, Rat.cast_pow]
  have hdvd : minpoly ℚ α ∣ X ^ d₀ - C (s ^ a) := by
    refine minpoly.dvd ℚ α ?_
    simp [hαd₀]
  have hdeg_le : (minpoly ℚ α).natDegree ≤ d₀ := by
    have h := Polynomial.natDegree_le_of_dvd hdvd (X_pow_sub_C_ne_zero hd₀ _)
    rwa [natDegree_X_pow_sub_C] at h
  exact hfin.trans_le hdeg_le

/-! ## Section 2: Exact `(1, 3/2)` Exponent-Base Constraint & Sharp `293,534,171,136` Lower Bound -/

/-- Discrete Bernoulli inequality over `ℕ`: `v ^ (k + 1) + (k + 1) * v ^ k ≤ (v + 1) ^ (k + 1)`. -/
theorem bernoulli_nat_succ (v k : ℕ) :
    v ^ (k + 1) + (k + 1) * v ^ k ≤ (v + 1) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc v ^ (k + 2) + (k + 2) * v ^ (k + 1)
        ≤ (v ^ (k + 2) + (k + 2) * v ^ (k + 1)) + (k + 1) * v ^ k := Nat.le_add_right _ _
      _ = (v ^ (k + 1) + (k + 1) * v ^ k) * (v + 1) := by ring
      _ ≤ (v + 1) ^ (k + 1) * (v + 1) := Nat.mul_le_mul_right (v + 1) ih
      _ = (v + 1) ^ (k + 2) := by ring

/-- Pure integer consequence of `2 * (v + 1) ^ m < 3 * v ^ m` (`v ≥ 1`, `m ≥ 1`): `2 * m + 1 ≤ v`. -/
theorem two_mul_add_one_le_of_two_mul_add_one_pow_lt_three_mul_pow {v m : ℕ}
    (hv : 0 < v) (hm : 1 ≤ m) (h : 2 * (v + 1) ^ m < 3 * v ^ m) :
    2 * m + 1 ≤ v := by
  let k : ℕ := m - 1
  have hk : k + 1 = m := by omega
  have hbern : v ^ (k + 1) + (k + 1) * v ^ k ≤ (v + 1) ^ (k + 1) := bernoulli_nat_succ v k
  rw [hk] at hbern
  have hvk_pos : 0 < v ^ k := Nat.pow_pos hv
  have hmul : (2 * v + 2 * m) * v ^ k < (3 * v) * v ^ k := by
    calc (2 * v + 2 * m) * v ^ k
        = 2 * (v ^ m + m * v ^ k) := by rw [← hk]; ring
      _ ≤ 2 * (v + 1) ^ m := Nat.mul_le_mul_left 2 hbern
      _ < 3 * v ^ m := h
      _ = (3 * v) * v ^ k := by rw [← hk]; ring
  have hlt := (Nat.mul_lt_mul_right hvk_pos).mp hmul
  omega

/-- Exact interval constraint on `q₀.den` when `r ∈ (1, 3 / 2)` and `q₀ ^ m = r` (`q₀ > 0`, `m ≥ 1`):
`2 * (q₀.den + 1) ^ m < 3 * q₀.den ^ m` and hence `2 * m + 1 ≤ q₀.den`. -/
theorem rat_root_den_constraint_of_Ioo_one_three_halves {r q₀ : ℚ} {m : ℕ}
    (hr1 : 1 < r) (hr32 : r < 3 / 2) (hq₀ : 0 < q₀) (hm : 1 ≤ m) (hpow : q₀ ^ m = r) :
    2 * (q₀.den + 1) ^ m < 3 * q₀.den ^ m ∧ 2 * m + 1 ≤ q₀.den := by
  have hq₀_gt1 : 1 < q₀ := by
    by_contra hle1
    push Not at hle1
    have hpow_le : r ≤ 1 := by
      rw [← hpow]
      exact pow_le_one₀ hq₀.le hle1
    linarith
  have hden_lt_num : (q₀.den : ℤ) < q₀.num := by
    have hmul : q₀ * (q₀.den : ℚ) = (q₀.num : ℚ) := Rat.mul_den_eq_num q₀
    have hden_pos_Q : (0 : ℚ) < (q₀.den : ℚ) := Nat.cast_pos.mpr q₀.pos
    have hQ : (q₀.den : ℚ) < (q₀.num : ℚ) := by
      rw [← hmul]
      nlinarith
    exact_mod_cast hQ
  have hsucc_le_num : ((q₀.den + 1 : ℕ) : ℚ) ≤ (q₀.num : ℚ) := by
    have hZ : ((q₀.den + 1 : ℕ) : ℤ) ≤ q₀.num := by omega
    exact_mod_cast hZ
  have hfrac_le_q₀ : ((q₀.den + 1 : ℕ) : ℚ) / (q₀.den : ℚ) ≤ q₀ := by
    have hden_pos_Q : (0 : ℚ) < (q₀.den : ℚ) := Nat.cast_pos.mpr q₀.pos
    refine (div_le_iff₀ hden_pos_Q).mpr ?_
    rwa [Rat.mul_den_eq_num]
  have hfrac_pow_lt : (((q₀.den + 1 : ℕ) : ℚ) / (q₀.den : ℚ)) ^ m < 3 / 2 := by
    have hpow_le : (((q₀.den + 1 : ℕ) : ℚ) / (q₀.den : ℚ)) ^ m ≤ r := by
      calc (((q₀.den + 1 : ℕ) : ℚ) / (q₀.den : ℚ)) ^ m
          ≤ q₀ ^ m := pow_le_pow_left₀ (by positivity) hfrac_le_q₀ m
        _ = r := hpow
    exact lt_of_le_of_lt hpow_le hr32
  have hden_pow_pos : (0 : ℚ) < (q₀.den : ℚ) ^ m := pow_pos (Nat.cast_pos.mpr q₀.pos) m
  have hQ_ineq : (2 : ℚ) * ((q₀.den + 1 : ℕ) : ℚ) ^ m < (3 : ℚ) * (q₀.den : ℚ) ^ m := by
    rw [div_pow] at hfrac_pow_lt
    have h1 : ((q₀.den + 1 : ℕ) : ℚ) ^ m < (3 / 2 : ℚ) * (q₀.den : ℚ) ^ m :=
      (div_lt_iff₀ hden_pow_pos).mp hfrac_pow_lt
    linarith
  have hN_ineq : 2 * (q₀.den + 1) ^ m < 3 * q₀.den ^ m := by
    exact_mod_cast hQ_ineq
  exact ⟨hN_ineq, two_mul_add_one_le_of_two_mul_add_one_pow_lt_three_mul_pow q₀.pos hm hN_ineq⟩

/-- Generic exponential domination helper: if `2 ≤ b`, `1 ≤ m₀`, and `D * m₀ ≤ b ^ m₀`, then
`D * m ≤ b ^ m` for every `m ≥ m₀`. -/
private theorem mul_le_base_pow_of_ge {b m₀ D m : ℕ}
    (hb : 2 ≤ b) (hm₀ : 1 ≤ m₀) (hbase : D * m₀ ≤ b ^ m₀) (hm : m₀ ≤ m) :
    D * m ≤ b ^ m := by
  induction m, hm using Nat.le_induction with
  | base => exact hbase
  | succ k hk ih =>
    calc D * (k + 1)
        = D * k + D * 1 := by ring
      _ ≤ D * k + D * k := Nat.add_le_add_left (Nat.mul_le_mul_left D (by omega)) _
      _ = 2 * (D * k) := by ring
      _ ≤ b * (D * k) := Nat.mul_le_mul_right (D * k) hb
      _ ≤ b * b ^ k := Nat.mul_le_mul_left b ih
      _ = b ^ (k + 1) := by ring

/-- Generic base lower-bound helper from `B₀ ≤ v ^ m` and `m ≤ mhi`: if `2 ≤ v₀` and
`(v₀ - 1) ^ mhi < B₀`, then `v₀ ≤ v`. -/
private theorem base_ge_of_pow_ge {v m mhi B₀ v₀ : ℕ}
    (hm : m ≤ mhi) (hv₀ : 2 ≤ v₀) (hB : B₀ ≤ v ^ m) (hlt : (v₀ - 1) ^ mhi < B₀) :
    v₀ ≤ v := by
  by_contra hlt_v
  have hv_le : v ≤ v₀ - 1 := by omega
  have hpow_le : v ^ m ≤ (v₀ - 1) ^ mhi :=
    (Nat.pow_le_pow_left hv_le m).trans (Nat.pow_le_pow_right (by omega) hm)
  omega

/-- **Exact Sharp Degree Lower Bound across `r ∈ (1, 3/2)` in the Trillion Farey Window:**
For EVERY rational `r ∈ (1, 3 / 2)` with `2406306770200 ≤ r.den`,
`293534171136 ≤ Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {((r : ℝ) ^ (r : ℝ))})`. -/
theorem rpow_degree_ge_293_billion_of_Ioo_one_three_halves :
    ∀ r : ℚ, 1 < r → r < 3 / 2 → 2406306770200 ≤ r.den →
      293534171136 ≤ Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {((r : ℝ) ^ (r : ℝ))}) := by
  intro r hr1 hr32 hden_ge
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hden_ne1 : r.den ≠ 1 := by omega
  set d : ℕ := Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {((r : ℝ) ^ (r : ℝ))})
  set m : ℕ := r.den / d
  obtain ⟨hdm, ⟨q₀, hq₀_pos, hq₀_pow, hden_pow, _⟩, _⟩ :=
    rpow_degree_dvd_den_and_two_pow_div_le_den hr0 hden_ne1
  have hdm' : d * m = r.den := hdm
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    simp only [not_le, Nat.lt_one_iff] at hm0
    rw [hm0, mul_zero] at hdm'
    exact r.den_ne_zero hdm'.symm
  have hconstraint := (rat_root_den_constraint_of_Ioo_one_three_halves hr1 hr32 hq₀_pos hm_pos hq₀_pow).2
  have hdm_pow : d * m = q₀.den ^ m := hdm'.trans hden_pow
  have hB_pow : 2406306770200 ≤ q₀.den ^ m := hden_pow ▸ hden_ge
  by_cases hm8 : m ≤ 8
  · -- Case 1 (`m ≤ 8`): `d * 8 ≥ d * m = r.den ≥ 2406306770200 > 293534171135 * 8`.
    have hmul_le : r.den ≤ d * 8 := hdm' ▸ Nat.mul_le_mul_left d hm8
    omega
  · by_cases hm9 : m = 9
    · -- Case 2 (`m = 9`): `q₀.den ^ 9 ≥ 2406306770200 > 23 ^ 9` forces `24 ≤ q₀.den`, hence `d * 9 ≥ 24 ^ 9`.
      have hden_ge24 : 24 ≤ q₀.den :=
        base_ge_of_pow_ge (m := m) (mhi := 9) (B₀ := 2406306770200) (v₀ := 24)
          (by omega) (by decide) hB_pow (by norm_num)
      have hpow24 : 24 ^ 9 ≤ q₀.den ^ 9 := Nat.pow_le_pow_left hden_ge24 9
      have h9 : 24 ^ 9 ≤ d * 9 := by
        calc 24 ^ 9 ≤ q₀.den ^ 9 := hpow24
          _ = q₀.den ^ m := by rw [hm9]
          _ = d * m := hdm_pow.symm
          _ = d * 9 := by rw [hm9]
      omega
    · -- Case 3 (`10 ≤ m`): `21 ≤ 2 * m + 1 ≤ q₀.den`, so `293534171136 * m ≤ 21 ^ m ≤ q₀.den ^ m = d * m`.
      have hm10 : 10 ≤ m := by omega
      have hden_ge21 : 21 ≤ q₀.den := by omega
      have h21_pow : 293534171136 * m ≤ 21 ^ m :=
        mul_le_base_pow_of_ge (b := 21) (m₀ := 10) (D := 293534171136)
          (by decide) (by decide) (by norm_num) hm10
      have hle_dm : 293534171136 * m ≤ d * m :=
        h21_pow.trans ((Nat.pow_le_pow_left hden_ge21 m).trans hdm_pow.symm.le)
      exact Nat.le_of_mul_le_mul_right hle_dm hm_pos

/-! ## Section 3: Exact Sharpness Witness `((25 : ℚ) / 24) ^ 9` & Specialization to `t_2` (`^4 r = 2`) -/

/-- **Exact Sharpness Witness (`r_* = (25 / 24) ^ 9`):**
Unconditionally certifies all four properties for `r_* := ((25 : ℚ) / 24) ^ 9`:
1. `1 < r_* ∧ r_* < 3 / 2`,
2. `r_*.den = 24 ^ 9` and `2406306770200 ≤ r_*.den`,
3. `Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {((r_* : ℝ) ^ (r_* : ℝ))}) = 293534171136`. -/
theorem rpow_degree_293_billion_sharp_witness :
    let r_star : ℚ := ((25 : ℚ) / 24) ^ 9
    1 < r_star ∧
      r_star < 3 / 2 ∧
      r_star.den = 24 ^ 9 ∧
      2406306770200 ≤ r_star.den ∧
      Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {((r_star : ℝ) ^ (r_star : ℝ))}) =
        293534171136 := by
  intro r_star
  have hr1 : 1 < r_star := by norm_num [r_star]
  have hr32 : r_star < 3 / 2 := by norm_num [r_star]
  have hrden : r_star.den = 24 ^ 9 := by
    dsimp only [r_star]
    rw [Rat.den_pow]
    norm_num
  have hden_ge : 2406306770200 ≤ r_star.den := by
    rw [hrden]
    norm_num
  have hd_le :
      Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {((r_star : ℝ) ^ (r_star : ℝ))}) ≤
        293534171136 := by
    refine rpow_degree_le_of_eq_pow (r := r_star) (s := 25 / 24) (k := 9) (d₀ := 293534171136)
      (zero_lt_one.trans hr1) (by norm_num) rfl (by decide) ?_
    rw [hrden]
    norm_num
  have hd_ge :
      293534171136 ≤
        Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {((r_star : ℝ) ^ (r_star : ℝ))}) :=
    rpow_degree_ge_293_billion_of_Ioo_one_three_halves r_star hr1 hr32 hden_ge
  exact ⟨hr1, hr32, hrden, hden_ge, le_antisymm hd_le hd_ge⟩

/-- **Sharp `t_2` Specialization (`≥ 293,534,171,136`):**
For every positive rational `r : ℚ` satisfying `PiTower.tetration (r : ℝ) 4 = 2`,
`293534171136 ≤ Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {((r : ℝ) ^ (r : ℝ))})`
unconditionally. -/
theorem tet4_eq_two_implies_rpow_degree_ge_293_billion :
    ∀ r : ℚ, 0 < r → PiTower.tetration (r : ℝ) 4 = 2 →
      293534171136 ≤ Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {((r : ℝ) ^ (r : ℝ))}) := by
  intro r hr h4
  have hr0_R : (0 : ℝ) < (r : ℝ) := Rat.cast_pos.mpr hr
  have hr1 : 1 < r := by
    by_contra hle1
    push Not at hle1
    have hle1_R : (r : ℝ) ≤ 1 := by exact_mod_cast hle1
    have h2_le : PiTower.tetration (r : ℝ) 2 ≤ 1 := by
      rw [PiTower.tetration_two]
      exact Real.rpow_le_one hr0_R.le hle1_R hr0_R.le
    have h3_le : PiTower.tetration (r : ℝ) 3 ≤ 1 := by
      rw [PiTower.tetration_succ]
      exact Real.rpow_le_one hr0_R.le hle1_R (PiTower.tetration_nonneg hr0_R 2)
    have h4_le : PiTower.tetration (r : ℝ) 4 ≤ 1 := by
      rw [PiTower.tetration_succ]
      exact Real.rpow_le_one hr0_R.le hle1_R (PiTower.tetration_nonneg hr0_R 3)
    linarith
  have hr1_R : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hsr : (r : ℝ) = PiTower.MoonshotSuperRootDichotomyAndBounds.superRoot4 2 :=
    PiTower.MoonshotSuperRootDichotomyAndBounds.superRoot4_unique (by norm_num) hr1_R h4
  have hsr_lt : PiTower.MoonshotSuperRootDichotomyAndBounds.superRoot4 2 < 1447 / 1000 :=
    PiTower.MoonshotSuperRootDichotomyAndBounds.superRoot4_two_bounds.2
  have hr32_R : (r : ℝ) < ((3 / 2 : ℚ) : ℝ) := by
    have h32_eq : ((3 / 2 : ℚ) : ℝ) = 3 / 2 := by norm_num
    rw [h32_eq, hsr]
    linarith
  have hr32 : r < 3 / 2 := by exact_mod_cast hr32_R
  have hden_ge : 2406306770200 ≤ r.den := by
    by_contra hlt
    exact PiTower.MoonshotTrillionDenomAndSuperExpRationals.tetration_four_ne_two_of_nonneg_rat_den_le_2406306770199
      r hr.le (by omega) h4
  exact rpow_degree_ge_293_billion_of_Ioo_one_three_halves r hr1 hr32 hden_ge

/-! ## Section 4: Unrestricted Sharp Lower Bound (`176,319,369,216`) & O3 Hypothesis-Necessity Controls -/

private theorem prime_dvd_base_of_mul_eq_pow {d m v p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ m) (heq : d * m = v ^ m) : p ∣ v := by
  have hp_pow : p ∣ v ^ m := heq ▸ dvd_mul_of_dvd_right hdvd d
  exact hp.dvd_of_dvd_pow hp_pow

/-- **Unrestricted Sharp Lower Bound across all `r > 0` with `2406306770200 ≤ r.den`:**
Even without `r < 3 / 2`, every positive rational `r` with `2406306770200 ≤ r.den` satisfies
`176319369216 ≤ Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {((r : ℝ) ^ (r : ℝ))})`. -/
theorem rpow_degree_ge_176_billion_of_den_ge_trillion :
    ∀ r : ℚ, 0 < r → 2406306770200 ≤ r.den →
      176319369216 ≤ Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {((r : ℝ) ^ (r : ℝ))}) := by
  intro r hr hden_ge
  have hden_ne1 : r.den ≠ 1 := by omega
  set d : ℕ := Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {((r : ℝ) ^ (r : ℝ))})
  set m : ℕ := r.den / d
  obtain ⟨hdm, ⟨q₀, _, _, hden_pow, hq₀_den_ge2⟩, _⟩ :=
    rpow_degree_dvd_den_and_two_pow_div_le_den hr hden_ne1
  have hdm' : d * m = r.den := hdm
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    simp only [not_le, Nat.lt_one_iff] at hm0
    rw [hm0, mul_zero] at hdm'
    exact r.den_ne_zero hdm'.symm
  have hdm_pow : d * m = q₀.den ^ m := hdm'.trans hden_pow
  have hB_pow : 2406306770200 ≤ q₀.den ^ m := hden_pow ▸ hden_ge
  have hfinish : ∀ (b m₀ : ℕ), 2 ≤ b → 1 ≤ m₀ → 176319369216 * m₀ ≤ b ^ m₀ →
      m₀ ≤ m → b ≤ q₀.den → 176319369216 ≤ d := by
    intro b m₀ hb hm₀ hbase hm_ge hq_ge
    have hpow := mul_le_base_pow_of_ge hb hm₀ hbase hm_ge
    have hdm_le : 176319369216 * m ≤ d * m :=
      hpow.trans ((Nat.pow_le_pow_left hq_ge m).trans hdm_pow.symm.le)
    exact Nat.le_of_mul_le_mul_right hdm_le hm_pos
  by_cases hm13 : m ≤ 13
  · have hmul_le : r.den ≤ d * 13 := hdm' ▸ Nat.mul_le_mul_left d hm13
    omega
  · by_cases hm14 : m = 14
    · have hv8 : 8 ≤ q₀.den :=
        base_ge_of_pow_ge (m := m) (mhi := 14) (B₀ := 2406306770200) (v₀ := 8)
          (by omega) (by decide) hB_pow (by norm_num)
      exact hfinish 8 14 (by decide) (by decide) (by norm_num) (by omega) hv8
    · by_cases hm15 : m = 15
      · have hv7 : 7 ≤ q₀.den :=
          base_ge_of_pow_ge (m := m) (mhi := 15) (B₀ := 2406306770200) (v₀ := 7)
            (by omega) (by decide) hB_pow (by norm_num)
        exact hfinish 7 15 (by decide) (by decide) (by norm_num) (by omega) hv7
      · by_cases hm17 : m ≤ 17
        · have hv6 : 6 ≤ q₀.den :=
            base_ge_of_pow_ge (m := m) (mhi := 17) (B₀ := 2406306770200) (v₀ := 6)
              hm17 (by decide) hB_pow (by norm_num)
          exact hfinish 6 16 (by decide) (by decide) (by norm_num) (by omega) hv6
        · by_cases hm20 : m ≤ 20
          · have hv5 : 5 ≤ q₀.den :=
              base_ge_of_pow_ge (m := m) (mhi := 20) (B₀ := 2406306770200) (v₀ := 5)
                hm20 (by decide) hB_pow (by norm_num)
            exact hfinish 5 18 (by decide) (by decide) (by norm_num) (by omega) hv5
          · by_cases hm25 : m ≤ 25
            · have hv4 : 4 ≤ q₀.den :=
                base_ge_of_pow_ge (m := m) (mhi := 25) (B₀ := 2406306770200) (v₀ := 4)
                  hm25 (by decide) hB_pow (by norm_num)
              exact hfinish 4 21 (by decide) (by decide) (by norm_num) (by omega) hv4
            · by_cases hm26 : m = 26
              · have hv3 : 3 ≤ q₀.den :=
                  base_ge_of_pow_ge (m := m) (mhi := 26) (B₀ := 2406306770200) (v₀ := 3)
                    (by omega) (by decide) hB_pow (by norm_num)
                have hne3 : q₀.den ≠ 3 := by
                  intro h3
                  have h2dvd : 2 ∣ q₀.den :=
                    prime_dvd_base_of_mul_eq_pow Nat.prime_two (by rw [hm26]; decide) hdm_pow
                  omega
                have hv4 : 4 ≤ q₀.den := by omega
                exact hfinish 4 26 (by decide) (by decide) (by norm_num) (by omega) hv4
              · by_cases hm41 : m ≤ 41
                · have hv3 : 3 ≤ q₀.den :=
                    base_ge_of_pow_ge (m := m) (mhi := 41) (B₀ := 2406306770200) (v₀ := 3)
                      hm41 (by decide) hB_pow (by norm_num)
                  exact hfinish 3 27 (by decide) (by decide) (by norm_num) (by omega) hv3
                · by_cases hm42 : m = 42
                  · have hne2 : q₀.den ≠ 2 := by
                      intro h2
                      have h3dvd : 3 ∣ q₀.den :=
                        prime_dvd_base_of_mul_eq_pow Nat.prime_three (by rw [hm42]; decide) hdm_pow
                      omega
                    have hv3 : 3 ≤ q₀.den := by omega
                    exact hfinish 3 42 (by decide) (by decide) (by norm_num) (by omega) hv3
                  · have hm43 : 43 ≤ m := by omega
                    exact hfinish 2 43 (by decide) (by decide) (by norm_num) hm43 hq₀_den_ge2

/-- **O3 Control (Hypothesis Necessity for `r < 3 / 2`):**
`r_u := ((7 : ℚ) / 6) ^ 16` satisfies `3 / 2 < r_u` (outside `(1, 3 / 2)`),
`r_u.den = 6 ^ 16 ≥ 2406306770200`, and `[ℚ(r_u^{r_u}) : ℚ] = 176319369216 < 293534171136`,
proving that `r < 3 / 2` is strictly required to reach `293,534,171,136`. -/
theorem o3_control_unrestricted_sharp_witness_seven_sixths_pow_16 :
    let r_u : ℚ := ((7 : ℚ) / 6) ^ 16
    1 < r_u ∧
      3 / 2 < r_u ∧
      ¬ r_u < 3 / 2 ∧
      r_u.den = 6 ^ 16 ∧
      2406306770200 ≤ r_u.den ∧
      Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {((r_u : ℝ) ^ (r_u : ℝ))}) =
        176319369216 ∧
      Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {((r_u : ℝ) ^ (r_u : ℝ))}) <
        293534171136 := by
  intro r_u
  have hr1 : 1 < r_u := by norm_num [r_u]
  have hr_gt : 3 / 2 < r_u := by norm_num [r_u]
  have hr_not_lt : ¬ r_u < 3 / 2 := not_lt.mpr hr_gt.le
  have hrden : r_u.den = 6 ^ 16 := by
    dsimp only [r_u]
    rw [Rat.den_pow]
    norm_num
  have hden_ge : 2406306770200 ≤ r_u.den := by
    rw [hrden]
    norm_num
  have hd_le :
      Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {((r_u : ℝ) ^ (r_u : ℝ))}) ≤
        176319369216 := by
    refine rpow_degree_le_of_eq_pow (r := r_u) (s := 7 / 6) (k := 16) (d₀ := 176319369216)
      (zero_lt_one.trans hr1) (by norm_num) rfl (by decide) ?_
    rw [hrden]
    norm_num
  have hd_ge :
      176319369216 ≤
        Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {((r_u : ℝ) ^ (r_u : ℝ))}) :=
    rpow_degree_ge_176_billion_of_den_ge_trillion r_u (zero_lt_one.trans hr1) hden_ge
  have hd_eq :
      Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {((r_u : ℝ) ^ (r_u : ℝ))}) =
        176319369216 := le_antisymm hd_le hd_ge
  exact ⟨hr1, hr_gt, hr_not_lt, hrden, hden_ge, hd_eq, by omega⟩

/-- **O3 Control (Hypothesis Necessity for `2406306770200 ≤ r.den`):**
`r_s := 5 / 4` lies in `(1, 3 / 2)` (`1 < r_s < 3 / 2`), fails `2406306770200 ≤ r_s.den` (`r_s.den = 4`),
and has `[ℚ(r_s^{r_s}) : ℚ] = 4 < 293534171136`. -/
theorem o3_control_small_den_five_fourths_degree_four :
    let r_s : ℚ := 5 / 4
    1 < r_s ∧
      r_s < 3 / 2 ∧
      r_s.den = 4 ∧
      r_s.den < 2406306770200 ∧
      Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {((r_s : ℝ) ^ (r_s : ℝ))}) = 4 ∧
      Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {((r_s : ℝ) ^ (r_s : ℝ))}) <
        293534171136 := by
  intro r_s
  have hr1 : 1 < r_s := by norm_num [r_s]
  have hr0 : 0 < r_s := zero_lt_one.trans hr1
  have hr32 : r_s < 3 / 2 := by norm_num [r_s]
  have hrden : r_s.den = 4 := by norm_num [r_s]
  have hden_ne1 : r_s.den ≠ 1 := by omega
  set d : ℕ := Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {((r_s : ℝ) ^ (r_s : ℝ))})
  set m : ℕ := r_s.den / d
  obtain ⟨hdm, ⟨q₀, hq₀_pos, hq₀_pow, hden_pow, hq₀_den_ge2⟩, h2m⟩ :=
    rpow_degree_dvd_den_and_two_pow_div_le_den hr0 hden_ne1
  have hdm' : d * m = 4 := hdm.trans hrden
  have hq₀_pow' : q₀ ^ m = r_s := hq₀_pow
  have hden_pow' : r_s.den = q₀.den ^ m := hden_pow
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    simp only [not_le, Nat.lt_one_iff] at hm0
    rw [hm0, mul_zero] at hdm'
    omega
  have hm_le2 : m ≤ 2 := by
    have h2m' : 2 ^ m ≤ 4 := hrden ▸ h2m
    by_contra hgt2
    have hm3 : 3 ≤ m := by omega
    have h8 : (2 : ℕ) ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm3
    omega
  have hm_ne2 : m ≠ 2 := by
    intro hm2
    rw [hm2, hrden] at hden_pow'
    have hq₀_den_eq2 : q₀.den = 2 := by
      have hsq : q₀.den * q₀.den = 4 := by simpa [pow_two] using hden_pow'.symm
      nlinarith
    have hmul_num : q₀ * 2 = (q₀.num : ℚ) := by
      have h := Rat.mul_den_eq_num q₀
      rwa [hq₀_den_eq2] at h
    have hnum_sq : (q₀.num : ℚ) ^ 2 = 5 := by
      calc (q₀.num : ℚ) ^ 2 = (q₀ * 2) ^ 2 := by rw [hmul_num]
        _ = q₀ ^ 2 * 4 := by ring
        _ = r_s * 4 := by rw [← hm2, hq₀_pow']
        _ = 5 := by norm_num [r_s]
    have hnum_sq_Z : q₀.num ^ 2 = 5 := by exact_mod_cast hnum_sq
    have hle2 : q₀.num ≤ 2 → q₀.num ^ 2 ≤ 4 := fun h => by
      have hpos : 0 < q₀.num := Rat.num_pos.mpr hq₀_pos
      nlinarith
    have hge3 : 3 ≤ q₀.num → 9 ≤ q₀.num ^ 2 := fun h => by nlinarith
    omega
  have hm1 : m = 1 := by omega
  have hd4 : d = 4 := by
    rw [hm1, mul_one] at hdm'
    exact hdm'
  exact ⟨hr1, hr32, hrden, by omega, hd4, by omega⟩

end PiTower.Staging.W7B1SharpDegree293B
