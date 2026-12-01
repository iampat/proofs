import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import PiTower.Verified.Defs
import PiTower.Verified.GelfondSchneider
import PiTower.Verified.GelfondSchneiderCorollaries
import PiTower.Verified.HermiteLindemann
import PiTower.Verified.MoonshotRationalTowerGaloisAndBounds
import PiTower.Verified.MoonshotSuperRootDichotomyAndBounds
import PiTower.Verified.MoonshotTrillionDenomAndSuperExpRationals

/-!
# Round 8 Wave 2 (`w2_b1_t2_padic_cliff`): Exact `p`-adic Valuation, Binomial Minimal-Polynomial, Non-Integrality, & Height-3 vs. Height-4 Cliff Around `t_2 ∉ ℚ`

Track B (`t2_irrational`) | Niche `N6_recombination` (`W1-B1` + `W1-B4`).

All conditional assumptions enter strictly as explicit `Prop` parameters (none needed here: every
theorem in this file is unconditional).
-/

namespace PiTower.Staging.W2B1T2PadicCliff

open Polynomial
open scoped Cardinal
open PiTower.MoonshotSuperRootDichotomyAndBounds

/-! ## Section 1: Exact Arithmetic & Prime-Divisor Anatomy of Non-Integer Rationals `r > 1` -/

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

/-- Decomposition `r = (r.num.toNat : ℚ) / (r.den : ℚ)` for every positive rational `r > 0`. -/
theorem rat_eq_num_toNat_div_den {r : ℚ} (hr : 0 < r) :
    r = (r.num.toNat : ℚ) / (r.den : ℚ) := by
  have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr
  refine (eq_div_iff (Nat.cast_ne_zero.mpr r.den_ne_zero)).mpr ?_
  rw [Rat.mul_den_eq_num]
  have h2 : (r.num.toNat : ℤ) = r.num := Int.toNat_of_nonneg hnum_pos.le
  exact_mod_cast h2.symm

/-- Exact arithmetic constraints for any non-integer rational `r > 1`:
`2 ≤ r.den < r.num.toNat`, `gcd(r.num.toNat, r.den) = 1`, and `r.den` has a prime divisor. -/
theorem rat_gt_one_nonint_num_den {r : ℚ} (hr : 1 < r) (hden : r.den ≠ 1) :
    2 ≤ r.den ∧ r.den < r.num.toNat ∧ Nat.Coprime r.num.toNat r.den ∧
      ∃ p : ℕ, p.Prime ∧ p ∣ r.den := by
  have hpos_den : 0 < r.den := r.pos
  have hge2 : 2 ≤ r.den := by omega
  have hr0 : (0 : ℚ) < r := lt_trans zero_lt_one hr
  have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr0
  have hgt_den : r.den < r.num.toNat := by
    have hsplit := rat_eq_num_toNat_div_den hr0
    have hden_pos_Q : (0 : ℚ) < (r.den : ℚ) := Nat.cast_pos.mpr hpos_den
    have h1 : (r.den : ℚ) < (r.num.toNat : ℚ) := by
      have hdiv : (1 : ℚ) < (r.num.toNat : ℚ) / (r.den : ℚ) := by rwa [← hsplit]
      rwa [one_lt_div hden_pos_Q] at hdiv
    exact_mod_cast h1
  have hcop : Nat.Coprime r.num.toNat r.den := by
    have habs : r.num.natAbs = r.num.toNat := by omega
    rw [← habs]
    exact r.reduced
  exact ⟨hge2, hgt_den, hcop, Nat.exists_prime_and_dvd hden⟩

/-- Exact `p`-adic valuation of `r ^ r.num.toNat` at every prime `p ∣ r.den` (`r > 0`):
`padicValRat p (r ^ r.num.toNat) = -(r.num.toNat : ℤ) * (multiplicity p r.den : ℤ) < 0`. -/
theorem padicValRat_rat_pow_num_eq {r : ℚ} (hr : 0 < r) {p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ r.den) :
    padicValRat p (r ^ r.num.toNat) = -((r.num.toNat : ℤ) * (multiplicity p r.den : ℤ)) ∧
      padicValRat p (r ^ r.num.toNat) < 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr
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
  have hv_den : padicValRat p (r.den : ℚ) = (multiplicity p r.den : ℤ) := padicValRat.of_nat
  have hmult_pos : 1 ≤ multiplicity p r.den := by
    by_contra hlt1
    have hm0 : multiplicity p r.den = 0 := by omega
    rcases Nat.multiplicity_eq_zero_iff.mp hm0 with hp1 | hden0 | hndvd
    · exact hp.ne_one hp1
    · exact r.den_ne_zero hden0
    · exact hndvd hdvd
  have hv_r : padicValRat p r = -(multiplicity p r.den : ℤ) := by
    conv_lhs => rw [rat_eq_num_toNat_div_den hr]
    rw [padicValRat.div (Nat.cast_ne_zero.mpr hnum_nat_pos.ne') (Nat.cast_ne_zero.mpr r.den_ne_zero),
      hv_num, hv_den, zero_sub]
  have heq : padicValRat p (r ^ r.num.toNat) =
      -((r.num.toNat : ℤ) * (multiplicity p r.den : ℤ)) := by
    rw [padicValRat.pow, hv_r, mul_neg]
  refine ⟨heq, ?_⟩
  rw [heq]
  have hpos_prod : (0 : ℤ) < (r.num.toNat : ℤ) * (multiplicity p r.den : ℤ) :=
    mul_pos (by exact_mod_cast hnum_nat_pos) (by omega)
  linarith

/-! ## Section 2: Exact Binomial `minpoly`, Degree Characterization, & Non-Integrality of `r^r` -/

/-- Pure radical identity `((r : ℝ) ^ (r : ℝ)) ^ r.den = ((r ^ r.num.toNat : ℚ) : ℝ)` for `r > 0`. -/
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

/-- **Pure Binomial Minimal Polynomial Theorem for `r^r`:**
For every rational `r > 0`, let `α = (r : ℝ) ^ (r : ℝ)` and `d = (minpoly ℚ α).natDegree`.
Then `minpoly ℚ α = X ^ d - C q` for a positive rational `q > 0`, with `d ∣ r.den`,
`α ^ d = (q : ℝ)`, `q ^ (r.den / d) = r ^ r.num.toNat`, and `[ℚ(α) : ℚ] = d`. -/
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

/-- For every positive non-integer rational `r`, `r ^ r` is irrational algebraic of degree `d ≥ 2`
dividing `r.den`. -/
theorem two_le_natDegree_minpoly_rpow_self {r : ℚ} (hr : 0 < r) (hden : r.den ≠ 1) :
    Irrational ((r : ℝ) ^ (r : ℝ)) ∧
      IsAlgebraic ℚ ((r : ℝ) ^ (r : ℝ)) ∧
      2 ≤ (minpoly ℚ ((r : ℝ) ^ (r : ℝ))).natDegree ∧
      (minpoly ℚ ((r : ℝ) ^ (r : ℝ))).natDegree ∣ r.den := by
  have hnonint : ¬ ∃ m : ℤ, r = (m : ℚ) := (rat_den_ne_one_iff_not_int r).mp hden
  have hirr : Irrational ((r : ℝ) ^ (r : ℝ)) :=
    PiTower.GelfondSchneiderCorollaries.t1_1a r hr hnonint
  have halg : IsAlgebraic ℚ ((r : ℝ) ^ (r : ℝ)) :=
    PiTower.GelfondSchneiderCorollaries.isAlgebraic_rat_rpow_self hr
  obtain ⟨q, _, _, hαd, hd_dvd, _, _⟩ := minpoly_rat_rpow_self_binomial hr
  have hd_pos : 0 < (minpoly ℚ ((r : ℝ) ^ (r : ℝ))).natDegree :=
    minpoly.natDegree_pos halg.isIntegral
  have hd_ne1 : (minpoly ℚ ((r : ℝ) ^ (r : ℝ))).natDegree ≠ 1 := by
    intro hd1
    rw [hd1, pow_one] at hαd
    exact hirr ⟨q, hαd.symm⟩
  exact ⟨hirr, halg, by omega, hd_dvd⟩

/-- **Exact Power-Root Criterion for Full Degree `[ℚ(r^r) : ℚ] = r.den`:**
For every rational `r > 0`, `(minpoly ℚ ((r : ℝ) ^ (r : ℝ))).natDegree = r.den` holds iff
`minpoly ℚ ((r : ℝ) ^ (r : ℝ)) = X ^ r.den - C (r ^ r.num.toNat)`, and iff `r` is not a `k`-th
power of a positive rational for any divisor `2 ≤ k ∣ r.den`. -/
theorem natDegree_minpoly_rpow_self_eq_den_iff {r : ℚ} (hr : 0 < r) :
    ((minpoly ℚ ((r : ℝ) ^ (r : ℝ))).natDegree = r.den ↔
      minpoly ℚ ((r : ℝ) ^ (r : ℝ)) = X ^ r.den - C (r ^ r.num.toNat)) ∧
    ((minpoly ℚ ((r : ℝ) ^ (r : ℝ))).natDegree = r.den ↔
      ¬ ∃ (k : ℕ) (s : ℚ), 2 ≤ k ∧ k ∣ r.den ∧ 0 < s ∧ s ^ k = r) := by
  obtain ⟨q, _, hM_eq, _, hd_dvd, hqk_eq, _⟩ := minpoly_rat_rpow_self_binomial hr
  set α : ℝ := (r : ℝ) ^ (r : ℝ)
  set d : ℕ := (minpoly ℚ α).natDegree
  have hd_pos : 0 < d :=
    minpoly.natDegree_pos (PiTower.GelfondSchneiderCorollaries.isAlgebraic_rat_rpow_self hr).isIntegral
  constructor
  · constructor
    · intro hdb
      have hk1 : r.den / d = 1 := by rw [← hdb, Nat.div_self hd_pos]
      rw [hk1, pow_one] at hqk_eq
      rw [hM_eq, hdb, hqk_eq]
    · intro hpoly
      have hdeg := congrArg Polynomial.natDegree hpoly
      rwa [natDegree_X_pow_sub_C] at hdeg
  · constructor
    · rintro hdb ⟨k, s, hk2, hk_dvd, hs_pos, hsk⟩
      rcases hk_dvd with ⟨m, hm_eq⟩
      have hm_pos : 0 < m := by
        by_contra hm0
        simp only [not_lt, Nat.le_zero] at hm0
        rw [hm0, mul_zero] at hm_eq
        exact r.den_ne_zero hm_eq
      have hm_lt_den : m < r.den := by
        rw [hm_eq]
        exact lt_mul_of_one_lt_left hm_pos hk2
      have hαm_eq : α ^ m = ((s ^ r.num.toNat : ℚ) : ℝ) := by
        have hr_R : (0 : ℝ) < (r : ℝ) := Rat.cast_pos.mpr hr
        have hs_R : (0 : ℝ) < (s : ℝ) := Rat.cast_pos.mpr hs_pos
        have hr_eq : (r : ℝ) = (r.num.toNat : ℝ) / ((k : ℝ) * (m : ℝ)) := by
          have h1 : (r : ℝ) = (r.num.toNat : ℝ) / (r.den : ℝ) := by
            conv_lhs => rw [rat_eq_num_toNat_div_den hr]
            push_cast; rfl
          rw [h1, hm_eq]
          push_cast; rfl
        have hsk_R : (r : ℝ) = (s : ℝ) ^ k := by exact_mod_cast hsk.symm
        dsimp only [α]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr_R.le]
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hexp : (r : ℝ) * (m : ℝ) = (r.num.toNat : ℝ) / (k : ℝ) := by
          rw [hr_eq]; field_simp [hm_ne, hk_ne]
        have hexp2 : (k : ℝ) * ((r.num.toNat : ℝ) / (k : ℝ)) = (r.num.toNat : ℝ) := by
          field_simp [hk_ne]
        rw [hexp, hsk_R, ← Real.rpow_natCast (s : ℝ) k, ← Real.rpow_mul hs_R.le,
          hexp2, Real.rpow_natCast, Rat.cast_pow]
      have hdvd_m : minpoly ℚ α ∣ X ^ m - C (s ^ r.num.toNat) := by
        refine minpoly.dvd ℚ α ?_
        simp [hαm_eq]
      have hd_le_m : d ≤ m := by
        have hle := Polynomial.natDegree_le_of_dvd hdvd_m (X_pow_sub_C_ne_zero hm_pos _)
        rwa [natDegree_X_pow_sub_C] at hle
      omega
    · intro hno
      by_contra hne
      set k : ℕ := r.den / d
      have hdk : d * k = r.den := Nat.mul_div_cancel' hd_dvd
      have hk2 : 2 ≤ k := by
        by_contra hlt2
        match hk : k with
        | 0 =>
          rw [mul_zero] at hdk
          exact r.den_ne_zero hdk.symm
        | 1 =>
          rw [mul_one] at hdk
          exact hne hdk
        | k' + 2 =>
          exact hlt2 (by omega)
      have hk_dvd : k ∣ r.den := ⟨d, by linarith⟩
      have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr
      have hcop_ab : Nat.Coprime r.num.toNat r.den := by
        have habs : r.num.natAbs = r.num.toNat := by omega
        rw [← habs]; exact r.reduced
      have hcop_ak : r.num.toNat.Coprime k := hcop_ab.coprime_dvd_right hk_dvd
      obtain ⟨s₀, hs₀⟩ := (pow_mem_range_pow_of_coprime hcop_ak r).mp ⟨q, hqk_eq⟩
      dsimp only at hs₀
      let s : ℚ := |s₀|
      have hs_pow : s ^ k = r := by
        dsimp only [s]
        rw [← abs_pow, hs₀, abs_of_pos hr]
      have hs_pos : 0 < s := by
        dsimp only [s]
        refine abs_pos.mpr ?_
        intro hs0
        rw [hs0, zero_pow (Nat.ne_zero_of_lt hk2)] at hs₀
        exact hr.ne' hs₀.symm
      exact hno ⟨k, s, hk2, hk_dvd, hs_pos, hs_pow⟩

/-- Whenever `r.den` is squarefree (`r > 0`), `r^r` has full degree `r.den` over `ℚ` and minimal
polynomial `X ^ r.den - C (r ^ r.num.toNat)`. -/
theorem natDegree_minpoly_rpow_self_eq_den_of_squarefree_den {r : ℚ} (hr : 0 < r)
    (hsq : Squarefree r.den) :
    (minpoly ℚ ((r : ℝ) ^ (r : ℝ))).natDegree = r.den ∧
      minpoly ℚ ((r : ℝ) ^ (r : ℝ)) = X ^ r.den - C (r ^ r.num.toNat) := by
  obtain ⟨hiff_poly, hiff_pow⟩ := natDegree_minpoly_rpow_self_eq_den_iff hr
  have hdeg : (minpoly ℚ ((r : ℝ) ^ (r : ℝ))).natDegree = r.den := by
    rw [hiff_pow]
    rintro ⟨k, s, hk2, hk_dvd, _, hsk⟩
    have hden_pow : r.den = s.den ^ k := by rw [← hsk, Rat.den_pow]
    have hmul_dvd : s.den * s.den ∣ r.den := by
      refine ⟨s.den ^ (k - 2), ?_⟩
      rw [hden_pow, ← pow_two, ← pow_add]
      congr 1
      omega
    have hs1 : s.den = 1 := Nat.isUnit_iff.mp (hsq s.den hmul_dvd)
    rw [hs1, one_pow] at hden_pow
    rw [hden_pow] at hk_dvd
    have hk_le1 : k ≤ 1 := Nat.le_of_dvd one_pos hk_dvd
    omega
  exact ⟨hdeg, hiff_poly.mp hdeg⟩

/-- O3 witness at `r = 9 / 4` (`r.den = 4`, `(3 / 2)^2 = 9 / 4`): `[ℚ((9/4)^(9/4)) : ℚ] = 2 < 4`,
confirming that the non-power condition in `natDegree_minpoly_rpow_self_eq_den_iff` is necessary. -/
theorem o3_natDegree_minpoly_rpow_nine_fourths_eq_two :
    (minpoly ℚ (((9 / 4 : ℚ) : ℝ) ^ ((9 / 4 : ℚ) : ℝ))).natDegree = 2 := by
  have hden_ne1 : (9 / 4 : ℚ).den ≠ 1 := by norm_num
  have hge2 : 2 ≤ (minpoly ℚ (((9 / 4 : ℚ) : ℝ) ^ ((9 / 4 : ℚ) : ℝ))).natDegree :=
    (two_le_natDegree_minpoly_rpow_self (r := 9 / 4) (by norm_num) hden_ne1).2.2.1
  have hsq : (((9 / 4 : ℚ) : ℝ) ^ ((9 / 4 : ℚ) : ℝ)) ^ 2 = ((19683 / 512 : ℚ) : ℝ) := by
    have h94 : ((9 / 4 : ℚ) : ℝ) = ((3 / 2 : ℝ) ^ (2 : ℕ)) := by norm_num
    rw [h94, ← Real.rpow_natCast (((3 / 2 : ℝ) ^ (2 : ℕ)) ^ ((3 / 2 : ℝ) ^ (2 : ℕ))) 2,
      ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (3 / 2 : ℝ) 2,
      ← Real.rpow_mul (by norm_num)]
    have hexp : ((2 : ℕ) : ℝ) * (((3 / 2 : ℝ) ^ ((2 : ℕ) : ℝ)) * ((2 : ℕ) : ℝ)) = ((9 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      norm_num
    rw [hexp, Real.rpow_natCast]
    norm_num
  have hdvd : minpoly ℚ (((9 / 4 : ℚ) : ℝ) ^ ((9 / 4 : ℚ) : ℝ)) ∣ X ^ 2 - C (19683 / 512 : ℚ) := by
    refine minpoly.dvd ℚ _ ?_
    simp only [map_sub, map_pow, aeval_X, aeval_C, hsq]
    simp
  have hle2 : (minpoly ℚ (((9 / 4 : ℚ) : ℝ) ^ ((9 / 4 : ℚ) : ℝ))).natDegree ≤ 2 := by
    have h := Polynomial.natDegree_le_of_dvd hdvd (X_pow_sub_C_ne_zero (by decide) _)
    rwa [natDegree_X_pow_sub_C] at h
  omega

/-- Canonical rational-valued `p`-adic valuation `v_p(r^r)` defined intrinsically from `minpoly ℚ (r^r)`
as `padicValRat p |(minpoly ℚ (r^r)).coeff 0| / (minpoly ℚ (r^r)).natDegree`. -/
noncomputable def rpowPadicVal (p : ℕ) (r : ℚ) : ℚ :=
  (padicValRat p (|(minpoly ℚ ((r : ℝ) ^ (r : ℝ))).coeff 0|) : ℚ) /
    ((minpoly ℚ ((r : ℝ) ^ (r : ℝ))).natDegree : ℚ)

/-- Exact `p`-adic valuation identity `b * v_p(r^r) = -a * v_p(b) < 0` at every prime `p ∣ r.den`
for any positive rational `r` (`r > 0`). -/
theorem den_mul_rpowPadicVal_eq {r : ℚ} (hr : 0 < r) {p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ r.den) :
    (r.den : ℚ) * rpowPadicVal p r =
        -((r.num.toNat : ℚ) * (multiplicity p r.den : ℚ)) ∧
      (r.den : ℚ) * rpowPadicVal p r < 0 ∧
      rpowPadicVal p r < 0 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨q, hq_pos, hM_eq, _, hd_dvd, hqk_eq, _⟩ := minpoly_rat_rpow_self_binomial hr
  set α : ℝ := (r : ℝ) ^ (r : ℝ)
  set d : ℕ := (minpoly ℚ α).natDegree
  have hd_pos : 0 < d :=
    minpoly.natDegree_pos (PiTower.GelfondSchneiderCorollaries.isAlgebraic_rat_rpow_self hr).isIntegral
  have hcoeff0 : |(minpoly ℚ α).coeff 0| = q := by
    simp [hM_eq, hd_pos.ne, abs_of_pos hq_pos]
  set k : ℕ := r.den / d
  have hdk : d * k = r.den := Nat.mul_div_cancel' hd_dvd
  have hv_qk : (k : ℤ) * padicValRat p q = padicValRat p (r ^ r.num.toNat) := by
    rw [← hqk_eq, padicValRat.pow]
  obtain ⟨hv_ra, _⟩ := padicValRat_rat_pow_num_eq hr hp hdvd
  have hmul_eq : (r.den : ℚ) * rpowPadicVal p r =
      -((r.num.toNat : ℚ) * (multiplicity p r.den : ℚ)) := by
    unfold rpowPadicVal
    change (r.den : ℚ) * ((padicValRat p |(minpoly ℚ α).coeff 0| : ℚ) / (d : ℚ)) = _
    rw [hcoeff0]
    have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hden_Q : (r.den : ℚ) = (d : ℚ) * (k : ℚ) := by exact_mod_cast hdk.symm
    have h1 : (r.den : ℚ) * ((padicValRat p q : ℚ) / (d : ℚ)) = (k : ℚ) * (padicValRat p q : ℚ) := by
      rw [hden_Q]; field_simp [hd_ne]
    have h2 : (k : ℚ) * (padicValRat p q : ℚ) = (padicValRat p (r ^ r.num.toNat) : ℚ) := by
      exact_mod_cast hv_qk
    have h3 : (padicValRat p (r ^ r.num.toNat) : ℚ) =
        -((r.num.toNat : ℚ) * (multiplicity p r.den : ℚ)) := by
      rw [hv_ra, Int.cast_neg, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
    exact h1.trans (h2.trans h3)
  have hmul_neg : (r.den : ℚ) * rpowPadicVal p r < 0 := by
    rw [hmul_eq]
    have hneg_Z : -((r.num.toNat : ℤ) * (multiplicity p r.den : ℤ)) < 0 := by
      rwa [← hv_ra]
    exact_mod_cast hneg_Z
  have hden_pos_Q : (0 : ℚ) < (r.den : ℚ) := Nat.cast_pos.mpr r.pos
  have hval_neg : rpowPadicVal p r < 0 := by
    by_contra hge0
    push Not at hge0
    have hnonneg : (0 : ℚ) ≤ (r.den : ℚ) * rpowPadicVal p r := mul_nonneg hden_pos_Q.le hge0
    linarith
  exact ⟨hmul_eq, hmul_neg, hval_neg⟩

/-- Primitive integer minimal polynomial of `(r : ℝ) ^ (r : ℝ)` over `ℤ`, obtained by clearing the
denominator of the pure binomial `minpoly ℚ ((r : ℝ) ^ (r : ℝ))`. -/
noncomputable def intMinpolyRpow (r : ℚ) : ℤ[X] :=
  let q := |(minpoly ℚ ((r : ℝ) ^ (r : ℝ))).coeff 0|
  let d := (minpoly ℚ ((r : ℝ) ^ (r : ℝ))).natDegree
  C (q.den : ℤ) * X ^ d - C q.num

/-- **Exact Primitive `ℤ[X]` Minimal Polynomial & Leading-Coefficient Prime Divisibility:**
For every positive non-integer rational `r` (`0 < r`, `r.den ≠ 1`), `intMinpolyRpow r` is primitive,
irreducible in `ℤ[X]`, annihilates `r^r`, has non-unit leading coefficient `≥ 2`, and a prime `p`
divides `(intMinpolyRpow r).leadingCoeff` if and only if `p ∣ r.den`. -/
theorem intMinpolyRpow_spec {r : ℚ} (hr : 0 < r) (hden : r.den ≠ 1) :
    (intMinpolyRpow r).IsPrimitive ∧
      Irreducible (intMinpolyRpow r) ∧
      Polynomial.aeval ((r : ℝ) ^ (r : ℝ)) (intMinpolyRpow r) = 0 ∧
      (intMinpolyRpow r).natDegree = (minpoly ℚ ((r : ℝ) ^ (r : ℝ))).natDegree ∧
      2 ≤ (intMinpolyRpow r).leadingCoeff ∧
      ¬ IsUnit (intMinpolyRpow r).leadingCoeff ∧
      ∀ p : ℕ, p.Prime → (p ∣ r.den ↔ (p : ℤ) ∣ (intMinpolyRpow r).leadingCoeff) := by
  obtain ⟨q, hq_pos, hM_eq, _, hd_dvd, hqk_eq, _⟩ := minpoly_rat_rpow_self_binomial hr
  obtain ⟨_, halg, hd_ge2, _⟩ := two_le_natDegree_minpoly_rpow_self hr hden
  set α : ℝ := (r : ℝ) ^ (r : ℝ)
  set d : ℕ := (minpoly ℚ α).natDegree
  have hd_pos : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) hd_ge2
  have hcoeff0 : |(minpoly ℚ α).coeff 0| = q := by
    simp [hM_eq, hd_pos.ne, abs_of_pos hq_pos]
  have hf_eq : intMinpolyRpow r = C (q.den : ℤ) * X ^ d - C q.num := by
    unfold intMinpolyRpow
    change C (|(minpoly ℚ α).coeff 0|.den : ℤ) * X ^ d - C |(minpoly ℚ α).coeff 0|.num = _
    rw [hcoeff0]
  have hqden_ne0 : (q.den : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  have hdeg_left : (C (q.den : ℤ) * X ^ d).natDegree = d := by
    rw [Polynomial.natDegree_C_mul hqden_ne0, Polynomial.natDegree_X_pow]
  have hdeg_right : (C q.num : ℤ[X]).natDegree < (C (q.den : ℤ) * X ^ d).natDegree := by
    rw [hdeg_left, Polynomial.natDegree_C]
    exact hd_pos
  have hf_deg : (intMinpolyRpow r).natDegree = d := by
    rw [hf_eq, Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg_right, hdeg_left]
  have hf_lc : (intMinpolyRpow r).leadingCoeff = (q.den : ℤ) := by
    rw [Polynomial.leadingCoeff, hf_deg, hf_eq, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C]
    simp [hd_pos.ne']
  have hf_prim : (intMinpolyRpow r).IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro m hm
    rcases hm with ⟨g, hg⟩
    have hcd : (intMinpolyRpow r).coeff d = m * g.coeff d := by
      have h := congrArg (fun P : ℤ[X] => P.coeff d) hg
      simpa [Polynomial.coeff_C_mul] using h
    have hc0 : (intMinpolyRpow r).coeff 0 = m * g.coeff 0 := by
      have h := congrArg (fun P : ℤ[X] => P.coeff 0) hg
      simpa [Polynomial.coeff_C_mul] using h
    rw [hf_eq, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C] at hcd hc0
    simp [hd_pos.ne, hd_pos.ne'] at hcd hc0
    have hdvd_den : m.natAbs ∣ q.den := by
      have h := congrArg Int.natAbs hcd
      rw [Int.natAbs_natCast, Int.natAbs_mul] at h
      exact ⟨(g.coeff d).natAbs, h⟩
    have hdvd_num : m.natAbs ∣ q.num.natAbs := by
      have h := congrArg Int.natAbs hc0
      rw [Int.natAbs_neg, Int.natAbs_mul] at h
      exact ⟨(g.coeff 0).natAbs, h⟩
    have hm1 : m.natAbs = 1 := Nat.eq_one_of_dvd_coprimes q.reduced hdvd_num hdvd_den
    exact Int.isUnit_iff_natAbs_eq.mpr hm1
  have hf_map : (intMinpolyRpow r).map (Int.castRingHom ℚ) = C (q.den : ℚ) * minpoly ℚ α := by
    have hq_mul : C (q.den : ℚ) * C q = C (q.num : ℚ) := by
      rw [← C_mul, Rat.den_mul_eq_num]
    rw [hf_eq, hM_eq, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, Polynomial.map_C]
    change C (q.den : ℚ) * X ^ d - C (q.num : ℚ) = C (q.den : ℚ) * (X ^ d - C q)
    rw [mul_sub, hq_mul]
  have hf_irr : Irreducible (intMinpolyRpow r) := by
    rw [IsPrimitive.Int.irreducible_iff_irreducible_map_cast hf_prim, hf_map]
    have hu : IsUnit (C (q.den : ℚ) : ℚ[X]) :=
      isUnit_C.mpr (Nat.cast_ne_zero.mpr q.den_ne_zero).isUnit
    have hassoc : Associated (minpoly ℚ α) (C (q.den : ℚ) * minpoly ℚ α) := by
      rw [mul_comm]
      exact associated_mul_unit_right _ _ hu
    exact hassoc.irreducible (minpoly.irreducible halg.isIntegral)
  have hf_aeval : Polynomial.aeval α (intMinpolyRpow r) = 0 := by
    have hmap_aeval : Polynomial.aeval α ((intMinpolyRpow r).map (Int.castRingHom ℚ)) =
        Polynomial.aeval α (intMinpolyRpow r) := by
      simpa using (Polynomial.aeval_map_algebraMap ℚ α (intMinpolyRpow r))
    rw [← hmap_aeval, hf_map, map_mul, minpoly.aeval ℚ α, mul_zero]
  set k : ℕ := r.den / d
  have hdk : d * k = r.den := Nat.mul_div_cancel' hd_dvd
  have hk_pos : 0 < k := by
    by_contra hk0
    simp only [not_lt, Nat.le_zero] at hk0
    rw [hk0, mul_zero] at hdk
    exact r.den_ne_zero hdk.symm
  have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr
  have ha_pos : 0 < r.num.toNat := by omega
  have hden_pow_eq : q.den ^ k = r.den ^ r.num.toNat := by
    rw [← Rat.den_pow, hqk_eq, Rat.den_pow]
  have hqden_ge2 : 2 ≤ q.den := by
    by_contra hlt2
    rcases (show q.den = 0 ∨ q.den = 1 by omega) with h0 | h1
    · exact q.den_ne_zero h0
    · rw [h1, one_pow] at hden_pow_eq
      have hrden_ge2 : 2 ≤ r.den := by have hp := r.pos; omega
      have hrpow_ge2 : 2 ≤ r.den ^ r.num.toNat := le_trans hrden_ge2 (Nat.le_self_pow ha_pos.ne' _)
      omega
  have hlc_ge2 : (2 : ℤ) ≤ (intMinpolyRpow r).leadingCoeff := by
    rw [hf_lc]; exact_mod_cast hqden_ge2
  have hnot_unit : ¬ IsUnit (intMinpolyRpow r).leadingCoeff := by
    intro hu
    have habs1 : (intMinpolyRpow r).leadingCoeff.natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp hu
    rw [hf_lc, Int.natAbs_natCast] at habs1
    omega
  refine ⟨hf_prim, hf_irr, hf_aeval, hf_deg, hlc_ge2, hnot_unit, ?_⟩
  intro p hp
  rw [hf_lc, Int.natCast_dvd_natCast]
  constructor
  · intro hpr
    have hp_pow : p ∣ r.den ^ r.num.toNat := dvd_pow hpr ha_pos.ne'
    rw [← hden_pow_eq] at hp_pow
    exact hp.dvd_of_dvd_pow hp_pow
  · intro hpq
    have hp_pow : p ∣ q.den ^ k := dvd_pow hpq hk_pos.ne'
    rw [hden_pow_eq] at hp_pow
    exact hp.dvd_of_dvd_pow hp_pow

/-- **Universal Leading-Coefficient Divisibility over `ℤ[X]`:**
For every positive non-integer rational `r` and ANY nonzero integer polynomial `P : ℤ[X]` with
`Polynomial.aeval ((r : ℝ) ^ (r : ℝ)) P = 0`, every prime `p ∣ r.den` divides `P.leadingCoeff`. -/
theorem prime_dvd_leadingCoeff_of_int_aeval_rpow_zero {r : ℚ} (hr : 0 < r) (hden : r.den ≠ 1)
    {P : ℤ[X]} (_ : P ≠ 0) (haeval : Polynomial.aeval ((r : ℝ) ^ (r : ℝ)) P = 0)
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ r.den) :
    (p : ℤ) ∣ P.leadingCoeff := by
  obtain ⟨hf_prim, _, _, _, _, _, hprime_iff⟩ := intMinpolyRpow_spec hr hden
  obtain ⟨q, hq_pos, hM_eq, _, _, _, _⟩ := minpoly_rat_rpow_self_binomial hr
  set α : ℝ := (r : ℝ) ^ (r : ℝ)
  set d : ℕ := (minpoly ℚ α).natDegree
  have hd_pos : 0 < d :=
    minpoly.natDegree_pos (PiTower.GelfondSchneiderCorollaries.isAlgebraic_rat_rpow_self hr).isIntegral
  have hcoeff0 : |(minpoly ℚ α).coeff 0| = q := by
    simp [hM_eq, hd_pos.ne, abs_of_pos hq_pos]
  have hf_eq : intMinpolyRpow r = C (q.den : ℤ) * X ^ d - C q.num := by
    unfold intMinpolyRpow
    change C (|(minpoly ℚ α).coeff 0|.den : ℤ) * X ^ d - C |(minpoly ℚ α).coeff 0|.num = _
    rw [hcoeff0]
  have hf_map : (intMinpolyRpow r).map (Int.castRingHom ℚ) = C (q.den : ℚ) * minpoly ℚ α := by
    have hq_mul : C (q.den : ℚ) * C q = C (q.num : ℚ) := by
      rw [← C_mul, Rat.den_mul_eq_num]
    rw [hf_eq, hM_eq, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, Polynomial.map_C]
    change C (q.den : ℚ) * X ^ d - C (q.num : ℚ) = C (q.den : ℚ) * (X ^ d - C q)
    rw [mul_sub, hq_mul]
  have hP_map_aeval : Polynomial.aeval α (P.map (Int.castRingHom ℚ)) = 0 := by
    have hmap : Polynomial.aeval α (P.map (Int.castRingHom ℚ)) = Polynomial.aeval α P := by
      simpa using (Polynomial.aeval_map_algebraMap ℚ α P)
    rw [hmap, haeval]
  have hM_dvd : minpoly ℚ α ∣ P.map (Int.castRingHom ℚ) := minpoly.dvd ℚ α hP_map_aeval
  have hf_map_dvd : (intMinpolyRpow r).map (Int.castRingHom ℚ) ∣ P.map (Int.castRingHom ℚ) := by
    rw [hf_map]
    rcases hM_dvd with ⟨R, hR⟩
    refine ⟨C (q.den : ℚ)⁻¹ * R, ?_⟩
    have hqden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
    exact (calc C (q.den : ℚ) * minpoly ℚ α * (C (q.den : ℚ)⁻¹ * R)
        = (C (q.den : ℚ) * C (q.den : ℚ)⁻¹) * (minpoly ℚ α * R) := by ring
      _ = 1 * (minpoly ℚ α * R) := by rw [← C_mul, mul_inv_cancel₀ hqden_ne, C_1]
      _ = P.map (Int.castRingHom ℚ) := by rw [one_mul, ← hR]).symm
  have hf_dvd_P : intMinpolyRpow r ∣ P :=
    (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hf_prim).mpr hf_map_dvd
  rcases hf_dvd_P with ⟨Q, rfl⟩
  rw [Polynomial.leadingCoeff_mul]
  exact dvd_mul_of_dvd_left ((hprime_iff p hp).mp hdvd) _

/-- **Non-Algebraic-Integrality Theorem (`r^r ∉ 𝒪_ℚ̄`):**
For every positive non-integer rational `r` (`0 < r`, `r.den ≠ 1`), `(r : ℝ) ^ (r : ℝ)` is NOT
integral over `ℤ`. -/
theorem not_isIntegral_int_rat_rpow_self {r : ℚ} (hr : 0 < r) (hden : r.den ≠ 1) :
    ¬ IsIntegral ℤ ((r : ℝ) ^ (r : ℝ)) := by
  rintro ⟨P, hP_monic, hP_eval⟩
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hden
  have haeval : Polynomial.aeval ((r : ℝ) ^ (r : ℝ)) P = 0 := hP_eval
  have hp_dvd_1 : (p : ℤ) ∣ 1 := by
    rw [← hP_monic.leadingCoeff]
    exact prime_dvd_leadingCoeff_of_int_aeval_rpow_zero hr hden hP_monic.ne_zero haeval hp hdvd
  have hp_le1 : p ≤ 1 := Nat.le_of_dvd one_pos (Int.natCast_dvd_natCast.mp hp_dvd_1)
  exact absurd hp_le1 (not_le.mpr hp.one_lt)

/-- O3 negative control at `r = 2` (`r.den = 1`): `(2 : ℝ) ^ (2 : ℝ) = 4` IS integral over `ℤ`,
confirming `r.den ≠ 1` is strictly necessary in `not_isIntegral_int_rat_rpow_self`. -/
theorem o3_isIntegral_int_two_rpow_two : IsIntegral ℤ ((2 : ℝ) ^ (2 : ℝ)) := by
  have h4 : (2 : ℝ) ^ (2 : ℝ) = ((4 : ℤ) : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [h4]
  exact isIntegral_algebraMap

/-! ## Section 3: Goal 1 Master Package — Prime-Valuation, Transcendence, & Radical Constraints Under `^4 r = 2` -/

/-- Height 3 is unconditionally transcendental over `ℚ` for every positive non-integer rational `r`. -/
theorem transcendental_tetration_three_rat {r : ℚ} (hr : 0 < r) (hden : r.den ≠ 1) :
    Transcendental ℚ (PiTower.tetration (r : ℝ) 3) := by
  rw [PiTower.tetration_three]
  exact PiTower.GelfondSchneiderCorollaries.t1_1b r hr ((rat_den_ne_one_iff_not_int r).mp hden)

/-- Multiplicative independence of `r` and `2` in `ℚ` for every non-integer rational `r > 1`. -/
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
    have hden_one : (r ^ k).den = 1 := by rw [heq, h2_int, Rat.den_intCast]
    rw [Rat.den_pow] at hden_one
    have hge2 : 2 ≤ r.den := by have hp := r.pos; omega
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
    · linarith [zpow_lt_one_of_neg₀ (a := (2 : ℚ)) (by norm_num) hn_neg]
    · linarith [one_lt_zpow₀ (a := (2 : ℚ)) (by norm_num) hn_pos]
  · exfalso
    have hnat : r ^ m.toNat = (2 : ℚ) ^ n := by
      rw [← zpow_natCast r m.toNat, Int.toNat_of_nonneg hm_pos.le]
      exact h
    exact hpow_pos m.toNat n (by omega) hnat

/-- Unconditional irrationality of `Real.log 2 / Real.log (r : ℝ)` for every non-integer rational `r > 1`. -/
theorem irrational_log_two_div_log_rat {r : ℚ} (hr : 1 < r) (hden : r.den ≠ 1) :
    Irrational (Real.log 2 / Real.log (r : ℝ)) := by
  rintro ⟨q, hq⟩
  have hr1_R : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr_pos_R : (0 : ℝ) < (r : ℝ) := lt_trans zero_lt_one hr1_R
  have hlogr_pos : 0 < Real.log (r : ℝ) := Real.log_pos hr1_R
  have heq1 : (q.num : ℝ) * Real.log (r : ℝ) = (q.den : ℝ) * Real.log 2 := by
    have h1 : Real.log 2 = (q : ℝ) * Real.log (r : ℝ) :=
      (div_eq_iff hlogr_pos.ne').mp hq.symm
    have h2 : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by exact_mod_cast Rat.den_mul_eq_num q
    calc (q.num : ℝ) * Real.log (r : ℝ)
        = ((q.den : ℝ) * (q : ℝ)) * Real.log (r : ℝ) := by rw [h2]
      _ = (q.den : ℝ) * ((q : ℝ) * Real.log (r : ℝ)) := by ring
      _ = (q.den : ℝ) * Real.log 2 := by rw [h1]
  have hexp : (r : ℝ) ^ q.num = (2 : ℝ) ^ (q.den : ℤ) := by
    have h := congrArg Real.exp heq1
    have hl : Real.exp ((q.num : ℝ) * Real.log (r : ℝ)) = (r : ℝ) ^ q.num := by
      rw [← Real.rpow_intCast, Real.rpow_def_of_pos hr_pos_R, mul_comm]
    have hr' : Real.exp ((q.den : ℝ) * Real.log 2) = (2 : ℝ) ^ (q.den : ℤ) := by
      rw [zpow_natCast, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    rwa [hl, hr'] at h
  have hrat : r ^ q.num = (2 : ℚ) ^ (q.den : ℤ) := by
    have hexpQ : ((r ^ q.num : ℚ) : ℝ) = (((2 : ℚ) ^ (q.den : ℤ) : ℚ) : ℝ) := by
      push_cast; exact hexp
    exact_mod_cast hexpQ
  have hn0 := (rat_zpow_eq_two_zpow_imp_zero hr hden hrat).2
  exact absurd (Int.ofNat_eq_zero.mp hn0) q.den_ne_zero

/-- Unconditional transcendence of `Real.log 2 / Real.log (r : ℝ)` for every non-integer rational
`r > 1` (by Gelfond–Schneider applied to `r ^ (log 2 / log r) = 2`). -/
theorem transcendental_log_two_div_log_rat {r : ℚ} (hr : 1 < r) (hden : r.den ≠ 1) :
    Transcendental ℚ (Real.log 2 / Real.log (r : ℝ)) := by
  intro halg
  have hr1_R : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr_pos_R : (0 : ℝ) < (r : ℝ) := lt_trans zero_lt_one hr1_R
  have hlogr_ne : Real.log (r : ℝ) ≠ 0 := (Real.log_pos hr1_R).ne'
  have hr_alg : IsAlgebraic ℚ (r : ℝ) := by
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) r)
  have hgs := PiTower.gelfond_schneider_real (r : ℝ) (Real.log 2 / Real.log (r : ℝ))
    hr_pos_R hr1_R.ne' hr_alg halg (irrational_log_two_div_log_rat hr hden)
  have hrpow : (r : ℝ) ^ (Real.log 2 / Real.log (r : ℝ)) = 2 := by
    rw [Real.rpow_def_of_pos hr_pos_R, mul_div_cancel₀ _ hlogr_ne,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [hrpow] at hgs
  exact hgs (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ)))

/-- Iterated logarithmic quotient `doubleLogRatio x = log(log 2 / log x) / log x`. -/
noncomputable def doubleLogRatio (x : ℝ) : ℝ :=
  Real.log (Real.log 2 / Real.log x) / Real.log x

/-- **Goal 1 Master Theorem (`tet4_eq_two_prime_valuation_and_algebraic_constraints`):**
For any non-integer rational `r > 1` (`r.den ≠ 1`):
1. Unconditionally: `r.num.toNat > r.den ≥ 2`, `∃ p, p.Prime ∧ p ∣ r.den`, `r^r` is irrational
   non-integral algebraic of degree `≥ 2`, and BOTH `^3 r` and `log 2 / log r` are transcendental.
2. Under `PiTower.tetration (r : ℝ) 4 = 2`: `^3 r = log 2 / log r`, `doubleLogRatio r = r^r` is an
   irrational non-integral algebraic root of `X ^ r.den - C (r ^ r.num.toNat)` whose `p`-adic
   valuation at every prime `p ∣ r.den` satisfies `r.den * rpowPadicVal p r = -r.num.toNat * v_p(r.den) < 0`,
   and every prime `p ∣ r.den` divides the leading coefficient of `intMinpolyRpow r`. -/
theorem tet4_eq_two_prime_valuation_and_algebraic_constraints {r : ℚ} (hr : 1 < r)
    (hden : r.den ≠ 1) :
    (2 ≤ r.den ∧ r.den < r.num.toNat ∧ Nat.Coprime r.num.toNat r.den ∧
      ∃ p : ℕ, p.Prime ∧ p ∣ r.den) ∧
    (Irrational ((r : ℝ) ^ (r : ℝ)) ∧ IsAlgebraic ℚ ((r : ℝ) ^ (r : ℝ)) ∧
      2 ≤ (minpoly ℚ ((r : ℝ) ^ (r : ℝ))).natDegree ∧ ¬ IsIntegral ℤ ((r : ℝ) ^ (r : ℝ))) ∧
    (Transcendental ℚ (PiTower.tetration (r : ℝ) 3) ∧
      Transcendental ℚ (Real.log 2 / Real.log (r : ℝ))) ∧
    (PiTower.tetration (r : ℝ) 4 = 2 →
      PiTower.tetration (r : ℝ) 3 = Real.log 2 / Real.log (r : ℝ) ∧
      doubleLogRatio (r : ℝ) = (r : ℝ) ^ (r : ℝ) ∧
      Irrational (doubleLogRatio (r : ℝ)) ∧
      IsAlgebraic ℚ (doubleLogRatio (r : ℝ)) ∧
      ¬ IsIntegral ℤ (doubleLogRatio (r : ℝ)) ∧
      Polynomial.aeval (doubleLogRatio (r : ℝ)) (X ^ r.den - C (r ^ r.num.toNat) : ℚ[X]) = 0 ∧
      ∀ p : ℕ, p.Prime → p ∣ r.den →
        (r.den : ℚ) * rpowPadicVal p r = -((r.num.toNat : ℚ) * (multiplicity p r.den : ℚ)) ∧
        (r.den : ℚ) * rpowPadicVal p r < 0 ∧
        padicValRat p (r ^ r.num.toNat) = -((r.num.toNat : ℤ) * (multiplicity p r.den : ℤ)) ∧
        (p : ℤ) ∣ (intMinpolyRpow r).leadingCoeff) := by
  have hr0 : (0 : ℚ) < r := lt_trans zero_lt_one hr
  obtain ⟨hirr, halg, hdeg2, _⟩ := two_le_natDegree_minpoly_rpow_self hr0 hden
  have hnot_int : ¬ IsIntegral ℤ ((r : ℝ) ^ (r : ℝ)) := not_isIntegral_int_rat_rpow_self hr0 hden
  refine ⟨rat_gt_one_nonint_num_den hr hden, ⟨hirr, halg, hdeg2, hnot_int⟩,
    ⟨transcendental_tetration_three_rat hr0 hden, transcendental_log_two_div_log_rat hr hden⟩, ?_⟩
  intro heq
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
  have haeval : Polynomial.aeval (doubleLogRatio (r : ℝ))
      (X ^ r.den - C (r ^ r.num.toNat) : ℚ[X]) = 0 := by
    rw [hdl]
    simp [rpow_self_pow_den_eq hr0]
  obtain ⟨_, _, _, _, _, _, hprime_lc⟩ := intMinpolyRpow_spec hr0 hden
  refine ⟨htet3_eq, hdl, by rwa [hdl], by rwa [hdl], by rwa [hdl], haeval, ?_⟩
  intro p hp hdvd
  obtain ⟨hpad1, hpad2, _⟩ := den_mul_rpowPadicVal_eq hr0 hp hdvd
  obtain ⟨hpad_rat, _⟩ := padicValRat_rat_pow_num_eq hr0 hp hdvd
  exact ⟨hpad1, hpad2, hpad_rat, (hprime_lc p hp).mp hdvd⟩

/-! ## Section 4: Goal 2 — Height-3 vs. Height-4 Unified Structural Cliff Theorem -/

/-- Exact real equivalence on `(1, ∞)`: `^4 x = 2 ↔ ^3 x = log 2 / log x`. -/
theorem tetration_four_eq_two_iff_tet3_eq_log_ratio {x : ℝ} (hx : 1 < x) :
    PiTower.tetration x 4 = 2 ↔ PiTower.tetration x 3 = Real.log 2 / Real.log x := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx
  constructor
  · intro heq
    have h1 := congrArg Real.log heq
    rw [PiTower.tetration_exp_log hx0 3, Real.log_exp] at h1
    exact (eq_div_iff hlogx_pos.ne').mpr h1
  · intro hdiv
    have hmul : PiTower.tetration x 3 * Real.log x = Real.log 2 :=
      (eq_div_iff hlogx_pos.ne').mp hdiv
    rw [PiTower.tetration_exp_log hx0 3, hmul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

/-- Exact real equivalence on `(1, ∞)` in iterated-logarithm form:
`^4 x = 2 ↔ (x ^ x) * log x + log (log x) = log (log 2)` (and `↔ doubleLogRatio x = x ^ x`). -/
theorem tetration_four_eq_two_iff_iterated_log {x : ℝ} (hx : 1 < x) :
    (PiTower.tetration x 4 = 2 ↔
      (x ^ x) * Real.log x + Real.log (Real.log x) = Real.log (Real.log 2)) ∧
    (PiTower.tetration x 4 = 2 ↔ doubleLogRatio x = x ^ x) := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv_pos : 0 < Real.log 2 / Real.log x := div_pos hlog2_pos hlogx_pos
  have hstep1 : PiTower.tetration x 3 = Real.log 2 / Real.log x ↔
      (x ^ x) * Real.log x = Real.log (Real.log 2 / Real.log x) := by
    rw [PiTower.tetration_exp_log hx0 2, PiTower.tetration_two]
    constructor
    · intro h
      have h1 := congrArg Real.log h
      rwa [Real.log_exp] at h1
    · intro h
      rw [h, Real.exp_log hdiv_pos]
  have hlog_div : Real.log (Real.log 2 / Real.log x) =
      Real.log (Real.log 2) - Real.log (Real.log x) :=
    Real.log_div hlog2_pos.ne' hlogx_pos.ne'
  constructor
  · rw [tetration_four_eq_two_iff_tet3_eq_log_ratio hx, hstep1, hlog_div]
    constructor <;> intro h <;> linarith
  · rw [tetration_four_eq_two_iff_tet3_eq_log_ratio hx, hstep1]
    unfold doubleLogRatio
    constructor
    · intro h; rw [← h, mul_div_cancel_right₀ _ hlogx_pos.ne']
    · intro h
      have hm := (div_eq_iff hlogx_pos.ne').mp h
      exact hm.symm

/-- Exact equivalence between `Irrational (superRoot4 2)` and exclusion of `^4 r = 2` over `r > 1`
with `r.den ≠ 1`. -/
theorem irrational_superRoot4_two_iff_gt_one_tet4_ne_two :
    Irrational (superRoot4 2) ↔
      ∀ r : ℚ, 1 < r → r.den ≠ 1 → PiTower.tetration (r : ℝ) 4 ≠ 2 := by
  obtain ⟨ht1, hteq⟩ := superRoot4_spec (y := 2) (by norm_num)
  constructor
  · intro hirr r hr1 _ heq
    have hr1_R : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
    exact hirr ⟨r, superRoot4_unique (by norm_num) hr1_R heq⟩
  · rintro hall ⟨r, hrt⟩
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
    exact hall r hr1 hden (by rw [hrt]; exact hteq)

/-- Exact Baker-vs-GS log-ratio equivalence for `Irrational (superRoot4 2)`. -/
theorem irrational_superRoot4_two_iff_tet3_ne_log_ratio :
    Irrational (superRoot4 2) ↔
      ∀ r : ℚ, 1 < r → r.den ≠ 1 →
        PiTower.tetration (r : ℝ) 3 ≠ Real.log 2 / Real.log (r : ℝ) := by
  rw [irrational_superRoot4_two_iff_gt_one_tet4_ne_two]
  refine ⟨fun H r hr hden => ?_, fun H r hr hden => ?_⟩
  · have hr_R : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    exact mt (tetration_four_eq_two_iff_tet3_eq_log_ratio hr_R).mpr (H r hr hden)
  · have hr_R : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    exact mt (tetration_four_eq_two_iff_tet3_eq_log_ratio hr_R).mp (H r hr hden)

/-- Exact iterated-logarithm equivalence for `Irrational (superRoot4 2)`. -/
theorem irrational_superRoot4_two_iff_iterated_log :
    Irrational (superRoot4 2) ↔
      ∀ r : ℚ, 1 < r → r.den ≠ 1 →
        ((r : ℝ) ^ (r : ℝ)) * Real.log (r : ℝ) + Real.log (Real.log (r : ℝ)) ≠
          Real.log (Real.log 2) := by
  rw [irrational_superRoot4_two_iff_gt_one_tet4_ne_two]
  refine ⟨fun H r hr hden => ?_, fun H r hr hden => ?_⟩
  · have hr_R : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    exact mt (tetration_four_eq_two_iff_iterated_log hr_R).1.mpr (H r hr hden)
  · have hr_R : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    exact mt (tetration_four_eq_two_iff_iterated_log hr_R).1.mp (H r hr hden)

/-- **Goal 2 Master Theorem (`height3_vs_height4_unified_cliff`):**
Packages side-by-side in one theorem:
- Height 3 (unconditionally proved): `Irrational (superRoot3 2)` because `^3 r` is Gelfond–Schneider
  transcendental for every non-integer rational `r > 1`, hence `^3 r ≠ 2`.
- Height 4 (exact structural cliff): `Irrational (superRoot4 2)` is equivalent to disequality
  between the Gelfond–Schneider transcendental `^3 r` and the Baker log-ratio transcendental
  `log 2 / log r` (and equivalently to the iterated-log form `r^r * log r + log (log r) ≠ log (log 2)`
  and radical form `doubleLogRatio r ≠ r^r`). -/
theorem height3_vs_height4_unified_cliff :
    Irrational (superRoot3 2) ∧
    (∀ r : ℚ, 1 < r → r.den ≠ 1 → PiTower.tetration (r : ℝ) 3 ≠ 2) ∧
    (Irrational (superRoot4 2) ↔
      ∀ r : ℚ, 1 < r → r.den ≠ 1 →
        PiTower.tetration (r : ℝ) 3 ≠ Real.log 2 / Real.log (r : ℝ)) ∧
    (Irrational (superRoot4 2) ↔
      ∀ r : ℚ, 1 < r → r.den ≠ 1 →
        ((r : ℝ) ^ (r : ℝ)) * Real.log (r : ℝ) + Real.log (Real.log (r : ℝ)) ≠
          Real.log (Real.log 2)) ∧
    (Irrational (superRoot4 2) ↔
      ∀ r : ℚ, 1 < r → r.den ≠ 1 → doubleLogRatio (r : ℝ) ≠ (r : ℝ) ^ (r : ℝ)) := by
  refine ⟨irrational_superRoot3_two, ?_, irrational_superRoot4_two_iff_tet3_ne_log_ratio,
    irrational_superRoot4_two_iff_iterated_log, ?_⟩
  · intro r hr hden heq
    apply transcendental_tetration_three_rat (lt_trans zero_lt_one hr) hden
    rw [heq]
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ))
  · rw [irrational_superRoot4_two_iff_gt_one_tet4_ne_two]
    refine ⟨fun H r hr hden => ?_, fun H r hr hden => ?_⟩
    · have hr_R : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
      exact mt (tetration_four_eq_two_iff_iterated_log hr_R).2.mpr (H r hr hden)
    · have hr_R : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
      exact mt (tetration_four_eq_two_iff_iterated_log hr_R).2.mp (H r hr hden)

/-! ## Section 5: Goal 3 — New Unconditional Exclusions & Exact `2^k` Lock-1 Barrier Boundary -/

/-- No non-integer rational `r > 1` can equal a rational power `(B : ℝ) ^ ((m : ℝ) / n)` of ANY
integer `B ≥ 2` (`n ≠ 0`). -/
theorem rat_ne_int_rpow_div {r : ℚ} (hr : 1 < r) (hden : r.den ≠ 1) {B m n : ℤ}
    (hB : 2 ≤ B) (hn : n ≠ 0) :
    (r : ℝ) ≠ (B : ℝ) ^ ((m : ℝ) / (n : ℝ)) := by
  intro heq
  have hr1_R : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr_pos_R : (0 : ℝ) < (r : ℝ) := lt_trans zero_lt_one hr1_R
  have hB1_R : (1 : ℝ) < (B : ℝ) := by exact_mod_cast (show (1 : ℤ) < B by omega)
  have hB_pos_R : (0 : ℝ) < (B : ℝ) := lt_trans zero_lt_one hB1_R
  have hlog : Real.log (r : ℝ) = ((m : ℝ) / (n : ℝ)) * Real.log (B : ℝ) := by
    have h1 := congrArg Real.log heq
    rwa [Real.log_rpow hB_pos_R] at h1
  let q : ℚ := (m : ℚ) / (n : ℚ)
  have hq_pos : 0 < q := by
    have hq_R : ((q : ℚ) : ℝ) = (m : ℝ) / (n : ℝ) := by dsimp only [q]; push_cast; rfl
    have hpos_R : 0 < (q : ℝ) := by
      rw [hq_R] at *
      by_contra hle
      push Not at hle
      have hmul_nonpos : ((m : ℝ) / (n : ℝ)) * Real.log (B : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hle (Real.log_pos hB1_R).le
      linarith [Real.log_pos hr1_R]
    exact_mod_cast hpos_R
  have hqnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  have heq_mul : (q.den : ℝ) * Real.log (r : ℝ) = (q.num.toNat : ℝ) * Real.log (B : ℝ) := by
    have hq_R : (q : ℝ) = (m : ℝ) / (n : ℝ) := by dsimp only [q]; push_cast; rfl
    rw [← hq_R] at hlog
    have h2 : (q.den : ℝ) * (q : ℝ) = (q.num.toNat : ℝ) := by
      have h3 : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by exact_mod_cast Rat.den_mul_eq_num q
      have h4 : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg hqnum_pos.le
      rw [h3]; exact_mod_cast h4.symm
    calc (q.den : ℝ) * Real.log (r : ℝ)
        = (q.den : ℝ) * ((q : ℝ) * Real.log (B : ℝ)) := by rw [hlog]
      _ = ((q.den : ℝ) * (q : ℝ)) * Real.log (B : ℝ) := by ring
      _ = (q.num.toNat : ℝ) * Real.log (B : ℝ) := by rw [h2]
  have hexp : (r : ℝ) ^ q.den = (B : ℝ) ^ q.num.toNat := by
    have h := congrArg Real.exp heq_mul
    have hl : Real.exp ((q.den : ℝ) * Real.log (r : ℝ)) = (r : ℝ) ^ q.den := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hr_pos_R, mul_comm]
    have hr' : Real.exp ((q.num.toNat : ℝ) * Real.log (B : ℝ)) = (B : ℝ) ^ q.num.toNat := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hB_pos_R, mul_comm]
    rwa [hl, hr'] at h
  have hrat : r ^ q.den = ((B ^ q.num.toNat : ℤ) : ℚ) := by
    have hR : ((r ^ q.den : ℚ) : ℝ) = (((B ^ q.num.toNat : ℤ) : ℚ) : ℝ) := by
      push_cast; exact hexp
    exact_mod_cast hR
  have hden_one : (r ^ q.den).den = 1 := by rw [hrat, Rat.den_intCast]
  rw [Rat.den_pow] at hden_one
  have hge2 : 2 ≤ r.den := by have hp := r.pos; omega
  have hpow_ge2 : 2 ≤ r.den ^ q.den := le_trans hge2 (Nat.le_self_pow q.den_ne_zero _)
  omega

/-- Direct base-2 specialization: `(r : ℝ) ≠ (2 : ℝ) ^ ((m : ℝ) / n)` for all `m n : ℤ` (`n ≠ 0`). -/
theorem rat_ne_two_rpow_div {r : ℚ} (hr : 1 < r) (hden : r.den ≠ 1) {m n : ℤ} (hn : n ≠ 0) :
    (r : ℝ) ≠ (2 : ℝ) ^ ((m : ℝ) / (n : ℝ)) :=
  rat_ne_int_rpow_div hr hden (B := 2) le_rfl hn

/-- **O2-Uniform Size-Free Exclusion of Iterated Prime-Power Roots (`p ^ (p ^ k)`):**
For EVERY prime `p` and EVERY integer `k : ℤ`, `PiTower.tetration ((p : ℝ) ^ ((p : ℝ) ^ k)) 4 ≠ p`
(proved purely via `p`-adic valuation + Gelfond–Schneider, using zero decimal bounds). -/
theorem tetration_four_prime_rpow_zpow_ne_prime (p : ℕ) (hp : p.Prime) (k : ℤ) :
    PiTower.tetration ((p : ℝ) ^ ((p : ℝ) ^ k)) 4 ≠ (p : ℝ) := by
  have hp1_R : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp_pos_R : (0 : ℝ) < (p : ℝ) := lt_trans zero_lt_one hp1_R
  set x : ℝ := (p : ℝ) ^ ((p : ℝ) ^ k)
  have hpk_pos : 0 < (p : ℝ) ^ k := zpow_pos hp_pos_R k
  have hx_gt1 : 1 < x := Real.one_lt_rpow hp1_R hpk_pos
  have hx_pos : 0 < x := lt_trans zero_lt_one hx_gt1
  rcases le_or_gt 0 k with hk_nonneg | hk_neg
  · have hpk_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ k := one_le_zpow₀ hp1_R.le hk_nonneg
    have hp_le_x : (p : ℝ) ≤ x := by
      calc (p : ℝ) = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one (p : ℝ)).symm
        _ ≤ (p : ℝ) ^ ((p : ℝ) ^ k) := Real.rpow_le_rpow_of_exponent_le hp1_R.le hpk_ge1
    have hx_lt_tet4 : x < PiTower.tetration x 4 := by
      have h := PiTower.tetration_strictMono_nat hx_gt1 (show 1 < 4 by decide)
      rwa [PiTower.tetration_one] at h
    exact (lt_of_le_of_lt hp_le_x hx_lt_tet4).ne'
  · intro heq
    have : Fact p.Prime := ⟨hp⟩
    let m : ℕ := (-k).toNat
    have hm_pos : 1 ≤ m := by omega
    have hk_eq : k = -(m : ℤ) := by
      have h := Int.toNat_of_nonneg (show 0 ≤ -k by omega)
      omega
    have hpk_inv : (p : ℝ) ^ k = ((p ^ m : ℕ) : ℝ)⁻¹ := by
      rw [hk_eq, zpow_neg, zpow_natCast]
      push_cast; rfl
    have hx_pow_pm : x ^ (p ^ m) = (p : ℝ) := by
      dsimp only [x]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos_R.le, hpk_inv,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (pow_ne_zero m hp.ne_zero)), Real.rpow_one]
    have hx_alg : IsAlgebraic ℚ x := by
      refine ⟨X ^ (p ^ m) - C (p : ℚ), X_pow_sub_C_ne_zero (pow_pos hp.pos m) (p : ℚ), ?_⟩
      simp [hx_pow_pm]
    have hx_irr : Irrational x := by
      rintro ⟨s, hs⟩
      have hspow_R : (s : ℝ) ^ (p ^ m) = (p : ℝ) := by rw [hs, hx_pow_pm]
      have hspow_Q : s ^ (p ^ m) = (p : ℚ) := by
        have h : ((s ^ (p ^ m) : ℚ) : ℝ) = ((p : ℚ) : ℝ) := by push_cast; exact hspow_R
        exact_mod_cast h
      have hpm_split : p ^ m = p ^ (m - 1) * p := by
        rw [← pow_succ, Nat.sub_add_cancel hm_pos]
      have hsq_Q : (s ^ (p ^ (m - 1))) ^ p = (p : ℚ) := by
        rw [← pow_mul, ← hpm_split, hspow_Q]
      have hv := congrArg (padicValRat p) hsq_Q
      rw [padicValRat.pow, padicValRat.self hp.one_lt] at hv
      have hdvd1 : (p : ℤ) ∣ 1 := ⟨padicValRat p (s ^ (p ^ (m - 1))), hv.symm⟩
      have hp_le1 : p ≤ 1 := Nat.le_of_dvd one_pos (Int.natCast_dvd_natCast.mp hdvd1)
      exact absurd hp_le1 (not_le.mpr hp.one_lt)
    have hxx_tr : Transcendental ℚ (x ^ x) :=
      PiTower.gelfond_schneider_real x x hx_pos hx_gt1.ne' hx_alg hx_alg hx_irr
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp1_R
    have hlogx : Real.log x = ((p ^ m : ℕ) : ℝ)⁻¹ * Real.log (p : ℝ) := by
      dsimp only [x]
      rw [Real.log_rpow hp_pos_R, hpk_inv]
    have htet3_log : PiTower.tetration x 3 * Real.log x = Real.log (p : ℝ) := by
      have h1 := congrArg Real.log heq
      rwa [PiTower.tetration_exp_log hx_pos 3, Real.log_exp] at h1
    have hpm_ne : ((p ^ m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero m hp.ne_zero)
    have htet3_eq : PiTower.tetration x 3 = ((p ^ m : ℕ) : ℝ) := by
      rw [hlogx] at htet3_log
      have h1 : PiTower.tetration x 3 * ((p ^ m : ℕ) : ℝ)⁻¹ = 1 :=
        mul_right_cancel₀ hlogp_pos.ne' (by linarith)
      exact eq_of_mul_inv_eq_one h1
    have htet2_log : (x ^ x) * Real.log x = (m : ℝ) * Real.log (p : ℝ) := by
      have h1 := congrArg Real.log htet3_eq
      rw [PiTower.tetration_exp_log hx_pos 2, PiTower.tetration_two, Real.log_exp,
        Nat.cast_pow, Real.log_pow] at h1
      exact h1
    have hxx_eq : x ^ x = algebraMap ℚ ℝ ((m * p ^ m : ℕ) : ℚ) := by
      rw [hlogx] at htet2_log
      have h1 : (x ^ x) * ((p ^ m : ℕ) : ℝ)⁻¹ = (m : ℝ) :=
        mul_right_cancel₀ hlogp_pos.ne' (by linarith)
      have h2 : x ^ x = (m : ℝ) * ((p ^ m : ℕ) : ℝ) := (div_eq_iff hpm_ne).mp h1
      rw [h2]
      simp
    exact hxx_tr (hxx_eq ▸ isAlgebraic_algebraMap ((m * p ^ m : ℕ) : ℚ))

/-- Size-free `p = 2` corollary: `superRoot4 2 ≠ (2 : ℝ) ^ ((2 : ℝ) ^ k)` for every `k : ℤ`
(excluding `√2`, `2^(1/4)`, `2^(1/8)`, ..., `2`, `4`, `16`, ... with zero decimal bounds). -/
theorem superRoot4_two_ne_two_rpow_two_zpow (k : ℤ) :
    superRoot4 2 ≠ (2 : ℝ) ^ ((2 : ℝ) ^ k) := by
  intro heq
  obtain ⟨_, hteq⟩ := superRoot4_spec (y := 2) (by norm_num)
  rw [heq] at hteq
  exact tetration_four_prime_rpow_zpow_ne_prime 2 Nat.prime_two k (by simpa using hteq)

/-- Unconditional exclusion of ALL integer powers and `n`-th roots of `2`:
`superRoot4 2 ≠ (2 : ℝ) ^ ((1 : ℝ) / (n : ℝ))` for every `n : ℤ`. -/
theorem superRoot4_two_ne_two_rpow_inv_int (n : ℤ) :
    superRoot4 2 ≠ (2 : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := by
  obtain ⟨hlo_t, hhi_t⟩ := superRoot4_two_bounds
  rcases le_or_gt n 0 with hn_nonpos | hn_pos
  · have hexp_nonpos : (1 : ℝ) / (n : ℝ) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos zero_le_one (Int.cast_nonpos.mpr hn_nonpos)
    have hle1 : (2 : ℝ) ^ ((1 : ℝ) / (n : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hexp_nonpos
    linarith
  · rcases eq_or_lt_of_le (show (1 : ℤ) ≤ n by omega) with rfl | hn_gt1
    · simp only [Int.cast_one, div_one, Real.rpow_one]
      linarith
    · have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show (2 : ℤ) ≤ n by omega)
      have hexp_le : (1 : ℝ) / (n : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) hn_ge2
      have hrpow_le : (2 : ℝ) ^ ((1 : ℝ) / (n : ℝ)) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      have hsqrt_lt : (2 : ℝ) ^ (1 / 2 : ℝ) < 1446 / 1000 := by
        have hsq : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 < (1446 / 1000 : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          have hexp1 : (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 := by norm_num
          rw [hexp1, Real.rpow_one]
          norm_num
        nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (1 / 2 : ℝ)]
      linarith

/-- Predicate isolating the certified two-trillion Farey window around `superRoot4 2`. -/
def InTrillionFareyWindow (r : ℚ) : Prop :=
  (1747377566824 : ℚ) / 1207919145973 < r ∧
    r < (1733589253813 : ℚ) / 1198387624227 ∧
    2406306770200 ≤ r.den

/-- **Exact Farey Numerator/Gap Bounds, Base-Power Exclusion, & All-Branch Complex GS Transcendence:**
For any positive rational `r` (`0 < r`) with `PiTower.tetration (r : ℝ) 4 = 2`, unconditionally:
- `1 < r < 3/2`, `r.den ≠ 1`, and `InTrillionFareyWindow r`,
- `2406306770200 ≤ r.den`, `3480966820637 ≤ r.num.toNat`, and `1074660050437 ≤ r.num.toNat - r.den`,
- `(r : ℝ) ≠ (B : ℝ) ^ ((m : ℝ) / n)` for all `B ≥ 2` and `n ≠ 0`,
- For every `n ≥ 1`, every `n`-th root of unity `ζ ∈ ℂ` (`ζ ^ n = 1`), and every `j : ℕ`, the
  complex Galois branch `Complex.exp (ζ ^ j * log(log 2 / log r))` is transcendental over `ℚ`. -/
theorem tet4_eq_two_farey_and_galois_constraints {r : ℚ} (hr0 : 0 < r)
    (heq : PiTower.tetration (r : ℝ) 4 = 2) :
    1 < r ∧ r < 3 / 2 ∧ r.den ≠ 1 ∧ InTrillionFareyWindow r ∧
    2406306770200 ≤ r.den ∧
    3480966820637 ≤ r.num.toNat ∧
    1074660050437 ≤ r.num.toNat - r.den ∧
    (∀ (B m n : ℤ), 2 ≤ B → n ≠ 0 → (r : ℝ) ≠ (B : ℝ) ^ ((m : ℝ) / (n : ℝ))) ∧
    (∀ (n : ℕ) (ζ : ℂ), 1 ≤ n → ζ ^ n = 1 → ∀ j : ℕ,
      Transcendental ℚ
        (Complex.exp (ζ ^ j * ((Real.log (Real.log 2 / Real.log (r : ℝ)) : ℝ) : ℂ)))) := by
  have hr0_R : (0 : ℝ) < (r : ℝ) := Rat.cast_pos.mpr hr0
  have hr1_R : (1 : ℝ) < (r : ℝ) := by
    by_contra hle1
    push Not at hle1
    have h2 : PiTower.tetration (r : ℝ) 2 ≤ 1 := by
      rw [PiTower.tetration_two]
      exact Real.rpow_le_one hr0_R.le hle1 hr0_R.le
    have h3 : PiTower.tetration (r : ℝ) 3 ≤ 1 := by
      rw [PiTower.tetration_succ]
      exact Real.rpow_le_one hr0_R.le hle1 (PiTower.tetration_nonneg hr0_R 2)
    have h4 : PiTower.tetration (r : ℝ) 4 ≤ 1 := by
      rw [PiTower.tetration_succ]
      exact Real.rpow_le_one hr0_R.le hle1 (PiTower.tetration_nonneg hr0_R 3)
    linarith
  have hr1 : (1 : ℚ) < r := by exact_mod_cast hr1_R
  have hrt : (r : ℝ) = superRoot4 2 := superRoot4_unique (by norm_num) hr1_R heq
  obtain ⟨hlo_R, hhi_R⟩ :=
    PiTower.MoonshotTrillionDenomAndSuperExpRationals.superRoot4_two_farey_bounds_trillion
  rw [← hrt] at hlo_R hhi_R
  have hlo : (1747377566824 : ℚ) / 1207919145973 < r := by
    have h : (((1747377566824 : ℚ) / 1207919145973 : ℚ) : ℝ) < (r : ℝ) := by push_cast; exact hlo_R
    exact_mod_cast h
  have hhi : r < (1733589253813 : ℚ) / 1198387624227 := by
    have h : (r : ℝ) < (((1733589253813 : ℚ) / 1198387624227 : ℚ) : ℝ) := by push_cast; exact hhi_R
    exact_mod_cast h
  have hden_ge : 2406306770200 ≤ r.den := by
    by_contra hlt
    exact PiTower.MoonshotTrillionDenomAndSuperExpRationals.superRoot4_two_ne_rat_den_le_2406306770199
      r (by omega) hrt.symm
  have hwin : InTrillionFareyWindow r := ⟨hlo, hhi, hden_ge⟩
  have hlt32 : r < 3 / 2 := by linarith
  have hden_ne1 : r.den ≠ 1 := by omega
  let a : ℕ := r.num.toNat
  let b : ℕ := r.den
  have hsplit := rat_eq_num_toNat_div_den hr0
  have hb_pos_Q : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr r.pos
  have hineq1_Q : (1747377566824 : ℚ) * (b : ℚ) < (a : ℚ) * 1207919145973 := by
    rw [hsplit] at hlo
    exact (div_lt_div_iff₀ (by norm_num) hb_pos_Q).mp hlo
  have hineq2_Q : (a : ℚ) * 1198387624227 < (1733589253813 : ℚ) * (b : ℚ) := by
    rw [hsplit] at hhi
    exact (div_lt_div_iff₀ hb_pos_Q (by norm_num)).mp hhi
  have hineq1 : 1747377566824 * b < a * 1207919145973 := by exact_mod_cast hineq1_Q
  have hineq2 : a * 1198387624227 < 1733589253813 * b := by exact_mod_cast hineq2_Q
  have ha_ge : 3480966820637 ≤ a := by omega
  have hgap_ge : 1074660050437 ≤ a - b := by omega
  refine ⟨hr1, hlt32, hden_ne1, hwin, hden_ge, ha_ge, hgap_ge,
    fun B m n hB hn => rat_ne_int_rpow_div hr1 hden_ne1 hB hn, ?_⟩
  intro n ζ hn1 hζn j
  obtain ⟨_, _, _, hcond⟩ := tet4_eq_two_prime_valuation_and_algebraic_constraints hr1 hden_ne1
  obtain ⟨_, hdl, _, _, _, _, _⟩ := hcond heq
  have hlogr_pos : 0 < Real.log (r : ℝ) := Real.log_pos hr1_R
  have hlog_eq : Real.log (Real.log 2 / Real.log (r : ℝ)) =
      ((r : ℝ) ^ (r : ℝ)) * Real.log (r : ℝ) := by
    unfold doubleLogRatio at hdl
    exact (div_eq_iff hlogr_pos.ne').mp hdl
  rw [hlog_eq]
  have hr_alg_C : IsAlgebraic ℚ (r : ℂ) := by
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) r)
  have hζ_alg : IsAlgebraic ℚ ζ := by
    refine ⟨X ^ n - 1, X_pow_sub_C_ne_zero hn1 1, ?_⟩
    simp [hζn]
  have hrr_alg_C : IsAlgebraic ℚ (((r : ℝ) ^ (r : ℝ) : ℝ) : ℂ) :=
    PiTower.GelfondSchneiderCorollaries.isAlgebraic_ofReal
      (PiTower.GelfondSchneiderCorollaries.isAlgebraic_rat_rpow_self hr0)
  let β : ℂ := ζ ^ j * (((r : ℝ) ^ (r : ℝ) : ℝ) : ℂ)
  have hβ_alg : IsAlgebraic ℚ β := (hζ_alg.pow j).mul hrr_alg_C
  have hn_ne0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn1
  have hζ_norm : ‖ζ‖ = 1 := by
    have hnpow : ‖ζ‖ ^ n = 1 := by rw [← norm_pow, hζn, norm_one]
    exact (pow_left_inj₀ (norm_nonneg ζ) zero_le_one hn_ne0).mp (by simpa using hnpow)
  have hrr_pos : 0 < (r : ℝ) ^ (r : ℝ) := Real.rpow_pos_of_pos hr0_R (r : ℝ)
  have hrr_irr : Irrational ((r : ℝ) ^ (r : ℝ)) :=
    (two_le_natDegree_minpoly_rpow_self hr0 hden_ne1).1
  have hβ_irr : ¬ ∃ q : ℚ, β = (q : ℂ) := by
    rintro ⟨q, hq⟩
    have hnorm := congrArg norm hq
    simp only [β, norm_mul, norm_pow, hζ_norm, one_pow, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hrr_pos.le] at hnorm
    have hq_norm : ‖(q : ℂ)‖ = ((|q| : ℚ) : ℝ) := by
      have h1 : (q : ℂ) = ((q : ℝ) : ℂ) := by norm_cast
      rw [h1, Complex.norm_real, Real.norm_eq_abs, Rat.cast_abs]
    rw [hq_norm] at hnorm
    exact hrr_irr ⟨|q|, hnorm.symm⟩
  have hlogr_C_ne : ((Real.log (r : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hlogr_pos.ne'
  have hexp_logr : Complex.exp ((Real.log (r : ℝ) : ℝ) : ℂ) = (r : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hr0_R]
    norm_cast
  have hgs := PiTower.gelfond_schneider_complex hr_alg_C hβ_alg hβ_irr hlogr_C_ne hexp_logr
  have harg : β * ((Real.log (r : ℝ) : ℝ) : ℂ) =
      ζ ^ j * ((((r : ℝ) ^ (r : ℝ) * Real.log (r : ℝ) : ℝ)) : ℂ) := by
    dsimp only [β]
    push_cast; ring
  rwa [harg] at hgs

private theorem rat_div_nat_num_den_of_coprime {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) :
    ((a : ℚ) / (b : ℚ)).num.toNat = a ∧ ((a : ℚ) / (b : ℚ)).den = b := by
  let r : ℚ := (a : ℚ) / (b : ℚ)
  have hr_pos : 0 < r := div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)
  have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
  have hmul : r.num * (b : ℤ) = (a : ℤ) * (r.den : ℤ) := by
    have h1 : r * (b : ℚ) = (a : ℚ) := div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hb.ne')
    have h2 : (r * (r.den : ℚ)) * (b : ℚ) = (a : ℚ) * (r.den : ℚ) := by
      calc (r * (r.den : ℚ)) * (b : ℚ) = (r * (b : ℚ)) * (r.den : ℚ) := by ring
        _ = (a : ℚ) * (r.den : ℚ) := by rw [h1]
    rw [Rat.mul_den_eq_num] at h2
    exact_mod_cast h2
  have hmul_nat : r.num.toNat * b = a * r.den := by
    have h := congrArg Int.natAbs hmul
    have habs : r.num.natAbs = r.num.toNat := by omega
    simpa [Int.natAbs_mul, habs] using h
  have hcop_r : Nat.Coprime r.num.toNat r.den := by
    have habs : r.num.natAbs = r.num.toNat := by omega
    rw [← habs]; exact r.reduced
  have hdvd1 : r.den ∣ b := hcop_r.symm.dvd_of_dvd_mul_left ⟨a, by linarith⟩
  have hdvd2 : b ∣ r.den := hcop.symm.dvd_of_dvd_mul_left ⟨r.num.toNat, by linarith⟩
  have hden_eq : r.den = b := Nat.dvd_antisymm hdvd1 hdvd2
  rw [hden_eq] at hmul_nat
  have hnum_eq : r.num.toNat = a := Nat.eq_of_mul_eq_mul_right hb hmul_nat
  exact ⟨hnum_eq, hden_eq⟩

/-- **Barrier Theorem (`o3_barrier_admits_pow2_num_and_pow2_den_in_trillion_window`):**
There exist explicit rationals `r_num2` (with pure power-of-`2` numerator `r_num2.num.toNat = 2 ^ 81`)
and `r_den2` (with pure power-of-`2` denominator `r_den2.den = 2 ^ 80`), BOTH lying strictly inside
`InTrillionFareyWindow`, such that BOTH admit countable algebraically closed char-0 Lock-1
exponential fields `(K, E)` satisfying `^4_lam r = 2`, the multi-branch Galois torus law for all
roots of unity, defect-0 Schanuel on the entire algebraic line `ℚ̄ · lam`, and global defect-1
Schanuel. Thus no unordered `p`-adic, cyclotomic, or Galois argument can rule out `a = 2 ^ k` or
`b = 2 ^ k` for `^4 (a / b) = 2`. -/
theorem o3_barrier_admits_pow2_num_and_pow2_den_in_trillion_window :
    ∃ r_num2 r_den2 : ℚ,
      InTrillionFareyWindow r_num2 ∧ r_num2.num.toNat = 2 ^ 81 ∧
      InTrillionFareyWindow r_den2 ∧ r_den2.den = 2 ^ 80 ∧
      (∀ r ∈ ({r_num2, r_den2} : Set ℚ),
        ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
          (E : K → Kˣ) (τ lam β γ : K),
          E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
          (∀ z : K, E z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ) ∧
          ((E lam : Kˣ) : K) = (r : K) ∧
          ((E ((r : K) * lam) : Kˣ) : K) = β ∧
          β ^ r.den = (r : K) ^ r.num.toNat ∧
          IsAlgebraic ℚ β ∧ ¬ (∃ q : ℚ, (q : K) = β) ∧
          ((E (β * lam) : Kˣ) : K) = γ ∧ ((E (γ * lam) : Kˣ) : K) = (2 : K) ∧
          Transcendental ℚ γ ∧
          (∀ (n : ℕ) (ζ : K), 1 < n → IsPrimitiveRoot ζ n →
            ∏ j : Fin n, ((E (ζ ^ (j : ℕ) * β * lam) : Kˣ) : K) = 1) ∧
          PiTower.MoonshotRationalTowerGaloisAndBounds.SchanuelOnAlgebraicLine K E lam ∧
          PiTower.BarrierSchanuelDefectAndEulerGs.SatisfiesSchanuelDefect K E 1) := by
  let a1 : ℕ := 2 ^ 81
  let b1 : ℕ := 1671401386052812072825267
  let a2 : ℕ := 1748833822355970151876981
  let b2 : ℕ := 2 ^ 80
  let r_num2 : ℚ := (a1 : ℚ) / (b1 : ℚ)
  let r_den2 : ℚ := (a2 : ℚ) / (b2 : ℚ)
  have hcop1 : Nat.Coprime a1 b1 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by norm_num : ¬ 2 ∣ b1)).pow_left 81
  have hcop2 : Nat.Coprime a2 b2 :=
    (((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by norm_num : ¬ 2 ∣ a2)).pow_left 80).symm
  obtain ⟨hnum1, hden1⟩ := rat_div_nat_num_den_of_coprime (by positivity) (by norm_num) hcop1
  obtain ⟨_, hden2⟩ := rat_div_nat_num_den_of_coprime (by norm_num) (by positivity) hcop2
  have hwin1 : InTrillionFareyWindow r_num2 := by
    refine ⟨by norm_num [r_num2, a1, b1], by norm_num [r_num2, a1, b1], ?_⟩
    rw [hden1]; norm_num [b1]
  have hwin2 : InTrillionFareyWindow r_den2 := by
    refine ⟨by norm_num [r_den2, a2, b2], by norm_num [r_den2, a2, b2], ?_⟩
    rw [hden2]; norm_num [b2]
  have hlo_gt1 : (1 : ℚ) < (1747377566824 : ℚ) / 1207919145973 := by norm_num
  refine ⟨r_num2, r_den2, hwin1, hnum1, hwin2, hden2, ?_⟩
  intro r hr_mem
  have hr_props : 1 < r ∧ ¬ ∃ m : ℤ, r = (m : ℚ) := by
    rcases hr_mem with rfl | rfl
    · exact ⟨lt_trans hlo_gt1 hwin1.1,
        (rat_den_ne_one_iff_not_int r_num2).mp (by have := hwin1.2.2; omega)⟩
    · exact ⟨lt_trans hlo_gt1 hwin2.1,
        (rat_den_ne_one_iff_not_int r_den2).mp (by have := hwin2.2.2; omega)⟩
  obtain ⟨K, hF, hCZ, hAC, hCnt, E, τ, lam, β, γ, h0, hadd, hsurj, hker, hE1, hE2, hβpow,
    hβalg, hβirr, hE3, hE4, hγtr, htorus, hline, _, hdef1, _⟩ :=
    PiTower.MoonshotRationalTowerGaloisAndBounds.barrier_realizes_galois_branches
      r hr_props.1 hr_props.2 2 (by norm_num)
  exact ⟨K, hF, hCZ, hAC, hCnt, E, τ, lam, β, γ, h0, hadd, hsurj, hker, hE1, hE2, hβpow,
    hβalg, hβirr, hE3, by simpa using hE4, hγtr, htorus, hline, hdef1⟩

end PiTower.Staging.W2B1T2PadicCliff
