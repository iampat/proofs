import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PiTower.Verified.Round8DysonGelfondApproximation
import PiTower.Verified.Round8RidoutTwoSidedCore
import PiTower.Verified.Round8RothLemmaBivariate
import PiTower.Verified.Round8RothLemmaMVar
import PiTower.Verified.Round8RothTheorem
import PiTower.Verified.Round8ThreeBaseRothShiftDivisibility

/-
# Three-Term Ridout Core Theorem

This module proves `ridout_three_term_ordered` and `ridout_three_term_core`:
for pairwise coprime bases `a, b, g ≥ 1`, nonnegative exponents `μx + μy + μz < 1`,
and `c ≥ 1`, there are only finitely many coprime triples `(x, y, z)` of positive
integers satisfying `x + y = z` with `x = u_x * g ^ f`, `y = u_y * a ^ l`,
`z = u_z * b ^ k`, and free factors bounded by `c * x ^ μx`, `c * y ^ μy`, `c * z ^ μz`.
-/

namespace PiTower.Staging.W23B1RidoutThreeTermCore

open PiTower.Round8RothLemmaBivariate (rothShift RothIndexGE)
open PiTower.Round8DysonGelfondApproximation (degreeOf_rothShift_le)
open PiTower.Round8RothLemmaMVar (roth_lemma_m_var)
open PiTower.Round8RothTheorem (prod_rpow_eq_rpow_sum)
open PiTower.Round8RidoutTwoSidedCore (ridout_two_sided_core)
open PiTower.Round8ThreeBaseRothShiftDivisibility
  (intShiftOne rothShift_intShiftOne_sub rothShift_three_base_eq_zero_criterion
    three_centre_auxiliary_of_slab_index)

/- Section 1: Seed Lemmas and O3 Controls -/

/-- Exponent margin of the three-term argument, uniform in the position `θ₀` of `log x / log z`. -/
theorem three_term_exponent_margin :
    ∀ μx μy μz : ℝ, 0 ≤ μx → 0 ≤ μy → 0 ≤ μz → μx + μy + μz < 1 → ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ θ₀ : ℝ, θ₀ ≤ 1 → 1 - (1 - θ₀ - ε) * ((1 - ε) / 2 - ε) + ε < (1 - μy - ε) * ((1 - ε) / 2 - ε) + (1 - μz) * ((1 - ε) / 2) + θ₀ * (1 - μx) * ((1 - ε) / 2 - ε) := by
  intro μx μy μz hx hy hz hsum
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (1 - (μx + μy + μz)) / 12 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hε12 : ε ≤ 1 / 12 := by rw [hε]; linarith
  have hμx : μx = 1 - 12 * ε - μy - μz := by rw [hε]; ring
  refine ⟨ε, hε0, by linarith, ?_⟩
  intro θ₀ h1
  have hA : 0 ≤ (1 - ε) / 2 - ε := by linarith
  have hslack : 0 ≤ μx - θ₀ * μx := by nlinarith
  have hz1 : 0 ≤ 1 - 12 * ε - μz := by linarith
  have key : ((1 - μy - ε) * ((1 - ε) / 2 - ε) + (1 - μz) * ((1 - ε) / 2) + θ₀ * (1 - μx) * ((1 - ε) / 2 - ε)) -
      (1 - (1 - θ₀ - ε) * ((1 - ε) / 2 - ε) + ε) =
      ((1 - ε) / 2 - ε) * (μx - θ₀ * μx) + ε * (1 - 3 * ε) + ε * (1 - 12 * ε - μz) := by
    rw [hμx]
    ring
  have h1' : 0 ≤ ((1 - ε) / 2 - ε) * (μx - θ₀ * μx) := mul_nonneg hA hslack
  have h2' : 0 < ε * (1 - 3 * ε) := mul_pos hε0 (by linarith)
  have h3' : 0 ≤ ε * (1 - 12 * ε - μz) := mul_nonneg hε0.le hz1
  linarith

/-- O3 control: with exponents `(0, 1, 0)` of sum `1` the set contains every `(1, 2 ^ (k + 1) - 1, 2 ^ (k + 1))`. -/
theorem o3_three_term_core_needs_exponent_sum_lt_one :
    ¬ {t : ℕ × ℕ × ℕ | 1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧ Nat.Coprime t.1 t.2.1 ∧ (∃ u f : ℕ, t.1 = u * 1 ^ f ∧ (u : ℝ) ≤ (1 : ℝ) * (t.1 : ℝ) ^ (0 : ℝ)) ∧ (∃ u l : ℕ, t.2.1 = u * 1 ^ l ∧ (u : ℝ) ≤ (1 : ℝ) * (t.2.1 : ℝ) ^ (1 : ℝ)) ∧ (∃ u k : ℕ, t.2.2 = u * 2 ^ k ∧ (u : ℝ) ≤ (1 : ℝ) * (t.2.2 : ℝ) ^ (0 : ℝ))}.Finite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => ((1, 2 ^ (k + 1) - 1, 2 ^ (k + 1)) : ℕ × ℕ × ℕ)) ?_ ?_
  · intro i j hij
    have h : (2 : ℕ) ^ (i + 1) = 2 ^ (j + 1) := congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) hij
    have := Nat.pow_right_injective (le_refl 2) h
    omega
  · intro k
    have h2 : 2 ≤ 2 ^ (k + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    refine ⟨le_refl 1, ?_, ?_, ?_, ⟨1, 0, by simp, by simp⟩, ⟨2 ^ (k + 1) - 1, 0, by simp, by simp⟩,
      ⟨1, k + 1, by simp, by simp⟩⟩
    · show 1 ≤ 2 ^ (k + 1) - 1
      omega
    · show 1 + (2 ^ (k + 1) - 1) = 2 ^ (k + 1)
      omega
    · exact Nat.coprime_one_left _

/-- Membership control: `1 + 8 = 9` with the bases `2` and `3`. -/
theorem o3_three_term_core_member_one_eight_nine :
    ((1, 8, 9) : ℕ × ℕ × ℕ) ∈ {t : ℕ × ℕ × ℕ | 1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧ Nat.Coprime t.1 t.2.1 ∧ (∃ u f : ℕ, t.1 = u * 1 ^ f ∧ (u : ℝ) ≤ (1 : ℝ) * (t.1 : ℝ) ^ (0 : ℝ)) ∧ (∃ u l : ℕ, t.2.1 = u * 2 ^ l ∧ (u : ℝ) ≤ (1 : ℝ) * (t.2.1 : ℝ) ^ (0 : ℝ)) ∧ (∃ u k : ℕ, t.2.2 = u * 3 ^ k ∧ (u : ℝ) ≤ (1 : ℝ) * (t.2.2 : ℝ) ^ (0 : ℝ))} := by
  refine ⟨le_refl 1, by norm_num, by norm_num, by decide, ⟨1, 0, by simp, by simp⟩,
    ⟨1, 3, by norm_num, by simp⟩, ⟨1, 2, by norm_num, by simp⟩⟩

/-- The solutions of `x + y = z` with a small first term: `y / z` is then close to `1`, and the
two-sided core at `α = 1` applies. No hypothesis on the base of `x` is needed, and the bases `a = 1`
and `b = 1` are allowed. -/
theorem three_term_small_first_term_finite :
    ∀ (a b : ℕ), 1 ≤ a → 1 ≤ b → ∀ (μy μz c η : ℝ), 0 ≤ μy → μy ≤ 1 → 0 ≤ μz → μz ≤ 1 → 1 ≤ c → 0 < η → μy + μz < 1 - 2 * η → {t : ℕ × ℕ × ℕ | 1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧ Nat.Coprime t.1 t.2.1 ∧ (t.1 : ℝ) ≤ (t.2.2 : ℝ) ^ η ∧ (∃ u l : ℕ, t.2.1 = u * a ^ l ∧ (u : ℝ) ≤ c * (t.2.1 : ℝ) ^ μy) ∧ (∃ u k : ℕ, t.2.2 = u * b ^ k ∧ (u : ℝ) ≤ c * (t.2.2 : ℝ) ^ μz)}.Finite := by
  intro a b ha hb μy μz c η hμy0 hμy1 hμz0 hμz1 hc hη hsum
  have hfin := ridout_two_sided_core 1 isAlgebraic_one one_ne_zero a b ha hb μy μz c (1 - 2 * η)
    hμy0 hμy1 hμz0 hμz1 hc hsum
  refine Set.Finite.of_finite_image (f := fun t : ℕ × ℕ × ℕ => (((t.2.1 : ℕ) : ℤ), t.2.2))
    (hfin.subset ?_) ?_
  · rintro _ ⟨⟨x, y, z⟩, ⟨hx, hy, hxyz, hcop, hsmall, ⟨u, l, hyu, hu⟩, ⟨v, k, hzv, hv⟩⟩, rfl⟩
    simp only at hx hy hxyz hcop hsmall hyu hu hzv hv
    have hz1 : 1 ≤ z := by omega
    have hz2 : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 2 ≤ z)
    have hzpos : (0 : ℝ) < (z : ℝ) := by linarith
    refine ⟨hz1, ?_, ⟨(u : ℤ), l, ?_, ?_⟩, ⟨v, k, hzv, hv⟩, ?_⟩
    · have hyz : Nat.Coprime y z := by
        rw [← hxyz]
        exact (Nat.coprime_add_self_right).mpr hcop.symm
      exact Nat.isCoprime_iff_coprime.mpr hyz
    · show ((y : ℕ) : ℤ) = (u : ℤ) * (a : ℤ) ^ l
      exact_mod_cast hyu
    · simpa using hu
    · have hxz : (x : ℝ) + (y : ℝ) = (z : ℝ) := by exact_mod_cast hxyz
      have h1 : (1 : ℝ) - ((y : ℤ) : ℝ) / (z : ℝ) = (x : ℝ) / (z : ℝ) := by
        push_cast
        field_simp
        linarith
      rw [h1, abs_of_nonneg (by positivity)]
      have h2 : (x : ℝ) / (z : ℝ) ≤ (z : ℝ) ^ (η - 1) := by
        rw [Real.rpow_sub_one hzpos.ne']
        exact div_le_div_of_nonneg_right hsmall hzpos.le
      have h3 : (z : ℝ) ^ (η - 1) < (z : ℝ) ^ (-(1 - 2 * η)) :=
        Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
      linarith
  · rintro ⟨x, y, z⟩ ⟨-, -, hxyz, -⟩ ⟨x', y', z'⟩ ⟨-, -, hxyz', -⟩ h
    simp only [Prod.mk.injEq, Nat.cast_inj] at h
    simp only at hxyz hxyz'
    obtain ⟨hy, hz⟩ := h
    have hx : x = x' := by omega
    rw [hx, hy, hz]

/- Section 2: Elementary Bounds and Chain Extraction -/

private lemma nat_floor_le_of_le_cast {X : ℝ} {N : ℕ} (h : X ≤ (N : ℝ)) : Nat.floor X ≤ N := by
  by_cases hX : 0 ≤ X
  · exact_mod_cast (Nat.floor_le hX).trans h
  · rw [Nat.floor_eq_zero.mpr (by linarith)]
    exact Nat.zero_le N

private lemma cast_sub_le_nat_sub_cast (j i : ℕ) : (j : ℝ) - (i : ℝ) ≤ ((j - i : ℕ) : ℝ) := by
  by_cases hij : i ≤ j
  · rw [Nat.cast_sub hij]
  · have hlt : j < i := Nat.lt_of_not_ge hij
    rw [Nat.sub_eq_zero_of_le hlt.le, Nat.cast_zero]
    have hltR : (j : ℝ) < (i : ℝ) := by exact_mod_cast hlt
    linarith

private lemma finite_triples_le_z (Z₀ : ℕ) :
    {t : ℕ × ℕ × ℕ | t.1 + t.2.1 = t.2.2 ∧ t.2.2 ≤ Z₀}.Finite := by
  let S : Finset (ℕ × ℕ × ℕ) :=
    Finset.range (Z₀ + 1) ×ˢ (Finset.range (Z₀ + 1) ×ˢ Finset.range (Z₀ + 1))
  refine S.finite_toSet.subset ?_
  rintro ⟨x, y, z⟩ ⟨hxyz, hz⟩
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, S] at hxyz hz ⊢
  exact ⟨by omega, by omega, by omega⟩

private lemma nat_le_of_le_mul_rpow {n : ℕ} {c μ : ℝ}
    (hn : 1 ≤ n) (hc : 1 ≤ c) (hμ : μ < 1) (h : (n : ℝ) ≤ c * (n : ℝ) ^ μ) :
    (n : ℝ) ≤ c ^ (1 / (1 - μ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hc_pos : 0 < c := by linarith
  have h1μ : 0 < 1 - μ := by linarith
  have hpow_pos : 0 < (n : ℝ) ^ μ := Real.rpow_pos_of_pos hn_pos μ
  have hsub : (n : ℝ) ^ (1 - μ) ≤ c := by
    rw [Real.rpow_sub hn_pos, Real.rpow_one, div_le_iff₀ hpow_pos]
    linarith
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hn_pos.le _) hsub (by positivity : 0 ≤ 1 / (1 - μ))
  rwa [← Real.rpow_mul hn_pos.le, mul_one_div_cancel h1μ.ne', Real.rpow_one] at h1

private lemma exists_three_term_gt (P : ℕ × ℕ × ℕ → Prop)
    (hsum : ∀ t, P t → t.1 + t.2.1 = t.2.2) (hinf : {t | P t}.Infinite) (Z₀ : ℕ) :
    ∃ t : ℕ × ℕ × ℕ, P t ∧ Z₀ < t.2.2 := by
  by_contra hnone
  have hle : ∀ t, P t → t.2.2 ≤ Z₀ := fun t ht => by
    by_contra hgt
    exact hnone ⟨t, ht, Nat.lt_of_not_ge hgt⟩
  exact hinf ((finite_triples_le_z Z₀).subset fun t ht => ⟨hsum t ht, hle t ht⟩)

private lemma exists_three_term_chain (P : ℕ × ℕ × ℕ → Prop)
    (hsum : ∀ t, P t → t.1 + t.2.1 = t.2.2) (hinf : {t | P t}.Infinite) (Z₀ K₁ n : ℕ) :
    ∃ t : Fin (n + 1) → ℕ × ℕ × ℕ,
      Z₀ < (t 0).2.2 ∧
      (∀ h : Fin n, (t h.castSucc).2.2 ^ K₁ < (t h.succ).2.2) ∧
      (∀ h, P (t h)) := by
  induction n with
  | zero =>
    obtain ⟨t₀, ht₀, hz₀⟩ := exists_three_term_gt P hsum hinf Z₀
    exact ⟨fun _ => t₀, hz₀, fun h => Fin.elim0 h, fun _ => ht₀⟩
  | succ m ih =>
    obtain ⟨t, hz0, hstep, hP⟩ := ih
    obtain ⟨t_last, ht_last, hz_last⟩ := exists_three_term_gt P hsum hinf ((t (Fin.last m)).2.2 ^ K₁)
    refine ⟨Fin.snoc t t_last, ?_, ?_, ?_⟩
    · have h0 : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
      rw [h0, Fin.snoc_castSucc]
      exact hz0
    · intro h
      refine Fin.lastCases ?_ (fun j => ?_) h
      · have hcast : (Fin.last m).castSucc = Fin.castSucc (Fin.last m) := rfl
        have hsucc : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext (by simp)
        rw [hcast, Fin.snoc_castSucc, hsucc, Fin.snoc_last]
        exact hz_last
      · have hsucc : j.castSucc.succ = j.succ.castSucc := Fin.ext (by simp)
        rw [Fin.snoc_castSucc, hsucc, Fin.snoc_castSucc]
        exact hstep j
    · intro h
      refine Fin.lastCases ?_ (fun j => ?_) h
      · simpa using ht_last
      · simpa using hP j

/- Section 3: One-Centered Vanishing Transfer for Three-Base Solutions -/

private theorem rothIndexGE_three_term_of_one_center
    (m : ℕ) (P : MvPolynomial (Fin (m + 2)) ℤ)
    (r f l k u_x u_y u_z x y z : Fin (m + 2) → ℕ)
    (a b g B_c : ℕ) (μx μy μz c θ₀ δ t : ℝ)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hg : 2 ≤ g) (hBc : 1 ≤ B_c)
    (hag : Nat.Coprime a g) (hbg : Nat.Coprime b g)
    (hμx0 : 0 ≤ μx) (hμx1 : μx ≤ 1) (hμy0 : 0 ≤ μy) (hμy1 : μy ≤ 1)
    (hμz0 : 0 ≤ μz) (hμz1 : μz ≤ 1)
    (hc : 1 ≤ c) (hθ₀0 : 0 ≤ θ₀)
    (hr_pos : ∀ h, 1 ≤ r h) (hr_le_r0 : ∀ h, r h ≤ r 0) (hz0_ge2 : 2 ≤ z 0)
    (hx_pos : ∀ h, 1 ≤ x h) (hy_pos : ∀ h, 1 ≤ y h)
    (hxyz : ∀ h, x h + y h = z h) (hxy_le : ∀ h, x h ≤ y h)
    (hx_bin_lo : ∀ h, (z h : ℝ) ^ θ₀ ≤ (x h : ℝ))
    (hx_bin_hi : ∀ h, (x h : ℝ) ≤ (z h : ℝ) ^ (θ₀ + δ))
    (hx_eq : ∀ h, x h = u_x h * g ^ f h) (hux_bd : ∀ h, (u_x h : ℝ) ≤ c * (x h : ℝ) ^ μx)
    (hy_eq : ∀ h, y h = u_y h * a ^ l h) (huy_bd : ∀ h, (u_y h : ℝ) ≤ c * (y h : ℝ) ^ μy)
    (hz_eq : ∀ h, z h = u_z h * b ^ k h) (huz_bd : ∀ h, (u_z h : ℝ) ≤ c * (z h : ℝ) ^ μz)
    (hzz_lo : ∀ h, (z 0 : ℝ) ^ (r 0) ≤ (z h : ℝ) ^ (r h))
    (hzz_hi : ∀ h, (z h : ℝ) ^ (r h) ≤ ((z 0 : ℝ) ^ (r 0)) ^ 2)
    (hz_prod_hi : (∏ h : Fin (m + 2), (z h : ℝ) ^ (r h)) ≤ (z 0 : ℝ) ^ ((m + 3) * r 0))
    (hdeg : ∀ h, P.degreeOf h ≤ r h)
    (hB : ∀ j, |P.coeff j| ≤ (B_c : ℤ) ^ (∑ h, r h))
    (hslab : ∀ j ∈ P.support,
      t ≤ (∑ h, (j h : ℝ) / (r h : ℝ)) ∧
        (∑ h, (j h : ℝ) / (r h : ℝ)) ≤ ((m + 2 : ℕ) : ℝ) - t)
    (hidx : RothIndexGE P (fun _ => 1) r t)
    (hC_all :
      (16 * (B_c : ℝ)) ^ (m + 2) *
        ((a : ℝ) * (b : ℝ) * (g : ℝ) * (2 * c ^ 3) ^ (m + 2)) <
      (z 0 : ℝ) ^ (max 0 (1 - θ₀ - δ) * (t - 1) +
        (2 - μy - μz + θ₀ * (1 - μx)) * t - 4 - ((m : ℝ) + 3))) :
    RothIndexGE P (fun h => (y h : ℝ) / (z h : ℝ)) r 1 := by
  intro i hi
  let _ := hμx0
  let _ := hμy0
  let _ := hμz0
  let R : ℕ := ∑ h : Fin (m + 2), r h
  have hr0_ge1 : 1 ≤ r 0 := hr_pos 0
  have hr0_pos : (0 : ℝ) < (r 0 : ℝ) := Nat.cast_pos.mpr hr0_ge1
  have hz0_pos : (0 : ℝ) < (z 0 : ℝ) := by exact_mod_cast (by omega : 0 < z 0)
  have hz0_gt1 : (1 : ℝ) < (z 0 : ℝ) := by exact_mod_cast (by omega : 1 < z 0)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  have ha_gt1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 1 < a)
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hg_gt1 : (1 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 1 < g)
  have hlog_a_pos : 0 < Real.log (a : ℝ) := Real.log_pos ha_gt1
  have hlog_b_pos : 0 < Real.log (b : ℝ) := Real.log_pos hb_gt1
  have hlog_g_pos : 0 < Real.log (g : ℝ) := Real.log_pos hg_gt1
  have hc_pos : 0 < c := by linarith
  have h2c_ge1 : 1 ≤ 2 * c := by linarith
  have h2c_pos : 0 < 2 * c := by linarith
  have hz_pos : ∀ h : Fin (m + 2), 1 ≤ z h := fun h => by
    have := hx_pos h
    have := hxyz h
    omega
  have hz_posR : ∀ h : Fin (m + 2), (0 : ℝ) < (z h : ℝ) := fun h =>
    Nat.cast_pos.mpr (hz_pos h)
  have hR_le : R ≤ (m + 2) * r 0 := by
    calc R = ∑ h : Fin (m + 2), r h := rfl
      _ ≤ ∑ _h : Fin (m + 2), r 0 := Finset.sum_le_sum fun h _ => hr_le_r0 h
      _ = (m + 2) * r 0 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hbase_ge1 : 1 ≤ 16 * (B_c : ℝ) := by
    have h1 : (1 : ℝ) ≤ (B_c : ℝ) := by exact_mod_cast hBc
    linarith
  have hpow_R_le : (16 * (B_c : ℝ)) ^ R ≤ ((16 * (B_c : ℝ)) ^ (m + 2)) ^ (r 0) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hbase_ge1 hR_le
  let L_log : ℝ := (r 0 : ℝ) * Real.log (z 0 : ℝ)
  have hlog_z0_pos : 0 < Real.log (z 0 : ℝ) := Real.log_pos hz0_gt1
  have hL_log_pos : 0 < L_log := mul_pos hr0_pos hlog_z0_pos
  have hlog_zh_lo : ∀ h : Fin (m + 2), L_log ≤ (r h : ℝ) * Real.log (z h : ℝ) := by
    intro h
    have h1 : Real.log ((z 0 : ℝ) ^ (r 0)) ≤ Real.log ((z h : ℝ) ^ (r h)) :=
      Real.log_le_log (pow_pos hz0_pos _) (hzz_lo h)
    simpa [L_log, Real.log_pow] using h1
  have hlog_zh_hi : ∀ h : Fin (m + 2), (r h : ℝ) * Real.log (z h : ℝ) ≤ 2 * L_log := by
    intro h
    have h1 : Real.log ((z h : ℝ) ^ (r h)) ≤ Real.log (((z 0 : ℝ) ^ (r 0)) ^ 2) :=
      Real.log_le_log (pow_pos (hz_posR h) _) (hzz_hi h)
    rw [Real.log_pow, Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    dsimp [L_log]
    linarith
  have hi_sum_le_r0 : (∑ h : Fin (m + 2), (i h : ℝ)) ≤ (r 0 : ℝ) := by
    have h1 : ∀ h : Fin (m + 2), (i h : ℝ) ≤ (r 0 : ℝ) * ((i h : ℝ) / (r h : ℝ)) := by
      intro h
      have hrh_pos : (0 : ℝ) < (r h : ℝ) := Nat.cast_pos.mpr (hr_pos h)
      have hr_le : (r h : ℝ) ≤ (r 0 : ℝ) := by exact_mod_cast hr_le_r0 h
      calc (i h : ℝ) = (r h : ℝ) * ((i h : ℝ) / (r h : ℝ)) := by field_simp [hrh_pos.ne']
        _ ≤ (r 0 : ℝ) * ((i h : ℝ) / (r h : ℝ)) :=
          mul_le_mul_of_nonneg_right hr_le (div_nonneg (Nat.cast_nonneg _) hrh_pos.le)
    calc (∑ h : Fin (m + 2), (i h : ℝ))
        ≤ ∑ h : Fin (m + 2), (r 0 : ℝ) * ((i h : ℝ) / (r h : ℝ)) :=
          Finset.sum_le_sum fun h _ => h1 h
      _ = (r 0 : ℝ) * ∑ h : Fin (m + 2), (i h : ℝ) / (r h : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (r 0 : ℝ) * 1 := mul_le_mul_of_nonneg_left hi.le hr0_pos.le
      _ = (r 0 : ℝ) := mul_one _
  -- Step 1: Exponent `A_exp` for base `a` dividing `y`.
  let X_A : ℝ := ((1 - μy) * t - 2) * L_log - ((m + 2 : ℕ) : ℝ) * (r 0 : ℝ) * Real.log (2 * c)
  let A_exp : ℕ := Nat.floor (X_A / Real.log (a : ℝ))
  have hA_cond : ∀ j ∈ P.support, A_exp ≤ ∑ h, l h * (j h - i h) := by
    intro j hj
    refine nat_floor_le_of_le_cast ?_
    rw [div_le_iff₀ hlog_a_pos]
    have hterm_lo : ∀ h : Fin (m + 2),
        (1 - μy) * Real.log (z h : ℝ) - Real.log (2 * c) ≤ (l h : ℝ) * Real.log (a : ℝ) := by
      intro h
      have hzh_pos : (0 : ℝ) < (z h : ℝ) := hz_posR h
      have hyh_pos : (0 : ℝ) < (y h : ℝ) := Nat.cast_pos.mpr (hy_pos h)
      have hz_half_le : (z h : ℝ) / 2 ≤ (y h : ℝ) := by
        have h1 : z h ≤ 2 * y h := by have := hxyz h; have := hxy_le h; omega
        have h2 : (z h : ℝ) ≤ 2 * (y h : ℝ) := by exact_mod_cast h1
        linarith
      have hy_eq_real : (y h : ℝ) = (u_y h : ℝ) * (a : ℝ) ^ l h := by exact_mod_cast hy_eq h
      have hy_le_mul : (y h : ℝ) ≤ (c * (y h : ℝ) ^ μy) * (a : ℝ) ^ l h := by
        calc (y h : ℝ) = (u_y h : ℝ) * (a : ℝ) ^ l h := hy_eq_real
          _ ≤ (c * (y h : ℝ) ^ μy) * (a : ℝ) ^ l h :=
            mul_le_mul_of_nonneg_right (huy_bd h) (by positivity)
      have hy_sub_le : (y h : ℝ) ^ (1 - μy) ≤ c * (a : ℝ) ^ l h := by
        have hy_rpow_pos : 0 < (y h : ℝ) ^ μy := Real.rpow_pos_of_pos hyh_pos μy
        rw [Real.rpow_sub hyh_pos, Real.rpow_one, div_le_iff₀ hy_rpow_pos]
        linarith [hy_le_mul]
      have h2_rpow_le : (2 : ℝ) ^ (1 - μy) ≤ 2 := by
        calc (2 : ℝ) ^ (1 - μy) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := Real.rpow_one 2
      have hz_sub_le : (z h : ℝ) ^ (1 - μy) ≤ (2 * c) * (a : ℝ) ^ l h := by
        have h1 : ((z h : ℝ) / 2) ^ (1 - μy) ≤ (y h : ℝ) ^ (1 - μy) :=
          Real.rpow_le_rpow (by positivity) hz_half_le (sub_nonneg.mpr hμy1)
        rw [Real.div_rpow hzh_pos.le (by norm_num)] at h1
        have h2 : (z h : ℝ) ^ (1 - μy) / 2 ≤ (z h : ℝ) ^ (1 - μy) / (2 : ℝ) ^ (1 - μy) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hzh_pos.le _)
            (Real.rpow_pos_of_pos (by norm_num) _) h2_rpow_le
        have h3 : (z h : ℝ) ^ (1 - μy) / 2 ≤ c * (a : ℝ) ^ l h := h2.trans (h1.trans hy_sub_le)
        have h4 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp h3
        linarith [h4]
      have hlog_le : Real.log ((z h : ℝ) ^ (1 - μy)) ≤ Real.log ((2 * c) * (a : ℝ) ^ l h) :=
        Real.log_le_log (Real.rpow_pos_of_pos hzh_pos _) hz_sub_le
      rw [Real.log_rpow hzh_pos, Real.log_mul h2c_pos.ne' (pow_pos ha_pos _).ne',
        Real.log_pow] at hlog_le
      linarith
    have hterm_hi : ∀ h : Fin (m + 2), (l h : ℝ) * Real.log (a : ℝ) ≤ Real.log (z h : ℝ) := by
      intro h
      have hu_ge1 : 1 ≤ u_y h := by
        rcases Nat.eq_zero_or_pos (u_y h) with hu0 | hu_pos
        · have := hy_eq h; have := hy_pos h; rw [hu0, zero_mul] at *; omega
        · exact hu_pos
      have ha_pow_le : (a : ℝ) ^ l h ≤ (z h : ℝ) := by
        have h1 : a ^ l h ≤ y h := by
          calc a ^ l h = 1 * a ^ l h := (one_mul _).symm
            _ ≤ u_y h * a ^ l h := Nat.mul_le_mul_right _ hu_ge1
            _ = y h := (hy_eq h).symm
        have h2 : y h ≤ z h := by have := hxyz h; omega
        exact_mod_cast h1.trans h2
      have hlog_le := Real.log_le_log (pow_pos ha_pos _) ha_pow_le
      rwa [Real.log_pow] at hlog_le
    have hterm_diff : ∀ h : Fin (m + 2),
        ((j h : ℝ) / (r h : ℝ)) * (1 - μy) * L_log - (r 0 : ℝ) * Real.log (2 * c) -
            ((i h : ℝ) / (r h : ℝ)) * (2 * L_log) ≤
          ((l h * (j h - i h) : ℕ) : ℝ) * Real.log (a : ℝ) := by
      intro h
      have hj_le : j h ≤ r h := le_trans (MvPolynomial.monomial_le_degreeOf h hj) (hdeg h)
      have hrh_pos : (0 : ℝ) < (r h : ℝ) := Nat.cast_pos.mpr (hr_pos h)
      have hj_le_r0 : (j h : ℝ) ≤ (r 0 : ℝ) := by exact_mod_cast le_trans hj_le (hr_le_r0 h)
      have hlog_2c_nonneg : 0 ≤ Real.log (2 * c) := Real.log_nonneg h2c_ge1
      have hj_nonneg : (0 : ℝ) ≤ (j h : ℝ) := Nat.cast_nonneg _
      have hi_nonneg : (0 : ℝ) ≤ (i h : ℝ) := Nat.cast_nonneg _
      have hj_mul1 : (j h : ℝ) * ((1 - μy) * Real.log (z h : ℝ) - Real.log (2 * c)) ≤
          (j h : ℝ) * ((l h : ℝ) * Real.log (a : ℝ)) :=
        mul_le_mul_of_nonneg_left (hterm_lo h) hj_nonneg
      have hi_mul1 : (i h : ℝ) * ((l h : ℝ) * Real.log (a : ℝ)) ≤ (i h : ℝ) * Real.log (z h : ℝ) :=
        mul_le_mul_of_nonneg_left (hterm_hi h) hi_nonneg
      have hj_mul2 : ((j h : ℝ) / (r h : ℝ)) * (1 - μy) * L_log ≤
          (j h : ℝ) * ((1 - μy) * Real.log (z h : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_left (hlog_zh_lo h)
          (mul_nonneg (div_nonneg hj_nonneg hrh_pos.le) (sub_nonneg.mpr hμy1))
        have hid : (j h : ℝ) / (r h : ℝ) * (1 - μy) * ((r h : ℝ) * Real.log (z h : ℝ)) =
            (j h : ℝ) * ((1 - μy) * Real.log (z h : ℝ)) := by
          field_simp [hrh_pos.ne']
        linarith [h1, hid]
      have hj_mul3 : (j h : ℝ) * Real.log (2 * c) ≤ (r 0 : ℝ) * Real.log (2 * c) :=
        mul_le_mul_of_nonneg_right hj_le_r0 hlog_2c_nonneg
      have hi_mul2 : (i h : ℝ) * Real.log (z h : ℝ) ≤ ((i h : ℝ) / (r h : ℝ)) * (2 * L_log) := by
        have h1 := mul_le_mul_of_nonneg_left (hlog_zh_hi h) (div_nonneg hi_nonneg hrh_pos.le)
        have hid : (i h : ℝ) / (r h : ℝ) * ((r h : ℝ) * Real.log (z h : ℝ)) =
            (i h : ℝ) * Real.log (z h : ℝ) := by
          field_simp [hrh_pos.ne']
        linarith [h1, hid]
      have hdiff_nat : ((j h : ℝ) - (i h : ℝ)) * ((l h : ℝ) * Real.log (a : ℝ)) ≤
          ((l h * (j h - i h) : ℕ) : ℝ) * Real.log (a : ℝ) := by
        have h1 : ((j h : ℝ) - (i h : ℝ)) * ((l h : ℝ) * Real.log (a : ℝ)) ≤
            ((j h - i h : ℕ) : ℝ) * ((l h : ℝ) * Real.log (a : ℝ)) :=
          mul_le_mul_of_nonneg_right (cast_sub_le_nat_sub_cast (j h) (i h))
            (mul_nonneg (Nat.cast_nonneg _) hlog_a_pos.le)
        calc ((j h : ℝ) - (i h : ℝ)) * ((l h : ℝ) * Real.log (a : ℝ))
            ≤ ((j h - i h : ℕ) : ℝ) * ((l h : ℝ) * Real.log (a : ℝ)) := h1
          _ = ((l h * (j h - i h) : ℕ) : ℝ) * Real.log (a : ℝ) := by rw [Nat.cast_mul]; ring
      linarith
    have hj_term_le : t * (1 - μy) * L_log ≤
        (∑ h : Fin (m + 2), (j h : ℝ) / (r h : ℝ)) * (1 - μy) * L_log := by
      have h1 := mul_le_mul_of_nonneg_right (hslab j hj).1
        (mul_nonneg (sub_nonneg.mpr hμy1) hL_log_pos.le)
      linarith
    have hi_term_le : (∑ h : Fin (m + 2), (i h : ℝ) / (r h : ℝ)) * (2 * L_log) ≤ 2 * L_log :=
      (mul_le_mul_of_nonneg_right hi.le (by positivity : 0 ≤ 2 * L_log)).trans_eq (one_mul _)
    have hX_le : X_A ≤ ∑ h : Fin (m + 2),
        (((j h : ℝ) / (r h : ℝ)) * (1 - μy) * L_log - (r 0 : ℝ) * Real.log (2 * c) -
          ((i h : ℝ) / (r h : ℝ)) * (2 * L_log)) := by
      simp_rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      dsimp [X_A]
      linarith
    have hsum_le : X_A ≤ (∑ h : Fin (m + 2), ((l h * (j h - i h) : ℕ) : ℝ)) * Real.log (a : ℝ) :=
      calc X_A ≤ ∑ h : Fin (m + 2),
            (((j h : ℝ) / (r h : ℝ)) * (1 - μy) * L_log - (r 0 : ℝ) * Real.log (2 * c) -
              ((i h : ℝ) / (r h : ℝ)) * (2 * L_log)) := hX_le
        _ ≤ ∑ h : Fin (m + 2), ((l h * (j h - i h) : ℕ) : ℝ) * Real.log (a : ℝ) :=
            Finset.sum_le_sum fun h _ => hterm_diff h
        _ = (∑ h : Fin (m + 2), ((l h * (j h - i h) : ℕ) : ℝ)) * Real.log (a : ℝ) := by
            rw [← Finset.sum_mul]
    simpa [Nat.cast_sum] using hsum_le
  have hA_lb : (z 0 : ℝ) ^ (((1 - μy) * t - 2) * (r 0 : ℝ)) ≤
      (a : ℝ) ^ (r 0) * (2 * c) ^ ((m + 2) * r 0) * (a : ℝ) ^ A_exp := by
    have hz_exp : (z 0 : ℝ) ^ (((1 - μy) * t - 2) * (r 0 : ℝ)) =
        Real.exp X_A * (2 * c) ^ ((m + 2) * r 0) := by
      have h1 : (z 0 : ℝ) ^ (((1 - μy) * t - 2) * (r 0 : ℝ)) =
          Real.exp (((1 - μy) * t - 2) * L_log) := by
        rw [Real.rpow_def_of_pos hz0_pos]
        congr 1
        dsimp [L_log]
        ring
      have h2 : (2 * c) ^ ((m + 2) * r 0) =
          Real.exp (((m + 2 : ℕ) : ℝ) * (r 0 : ℝ) * Real.log (2 * c)) := by
        rw [← Real.rpow_natCast (2 * c) ((m + 2) * r 0), Real.rpow_def_of_pos h2c_pos]
        congr 1
        push_cast
        ring
      rw [h1, h2, ← Real.exp_add]
      congr 1
      dsimp [X_A]
      ring
    have hexp_A : Real.exp X_A ≤ (a : ℝ) * (a : ℝ) ^ A_exp := by
      have hX_lt : X_A < ((A_exp : ℝ) + 1) * Real.log (a : ℝ) :=
        (div_lt_iff₀ hlog_a_pos).mp (Nat.lt_floor_add_one _)
      have hexp_lt : Real.exp X_A < Real.exp (((A_exp : ℝ) + 1) * Real.log (a : ℝ)) :=
        Real.exp_lt_exp.mpr hX_lt
      have hexp_eq : Real.exp (((A_exp : ℝ) + 1) * Real.log (a : ℝ)) =
          (a : ℝ) * (a : ℝ) ^ A_exp := by
        rw [mul_comm, ← Real.rpow_def_of_pos ha_pos, Real.rpow_add ha_pos, Real.rpow_one,
          Real.rpow_natCast]
        ring
      exact (hexp_lt.trans_eq hexp_eq).le
    have ha_le_pow : (a : ℝ) ≤ (a : ℝ) ^ (r 0) := le_self_pow₀ ha_gt1.le (by omega : r 0 ≠ 0)
    rw [hz_exp]
    calc Real.exp X_A * (2 * c) ^ ((m + 2) * r 0)
        ≤ ((a : ℝ) * (a : ℝ) ^ A_exp) * (2 * c) ^ ((m + 2) * r 0) :=
          mul_le_mul_of_nonneg_right hexp_A (by positivity)
      _ = (a : ℝ) * (2 * c) ^ ((m + 2) * r 0) * (a : ℝ) ^ A_exp := by ring
      _ ≤ (a : ℝ) ^ (r 0) * (2 * c) ^ ((m + 2) * r 0) * (a : ℝ) ^ A_exp :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha_le_pow (by positivity))
            (by positivity)
  -- Step 2: Exponent `B_exp` for base `b` dividing `z`.
  let X_B : ℝ := (1 - μz) * t * L_log - ((m + 2 : ℕ) : ℝ) * (r 0 : ℝ) * Real.log c
  let B_exp : ℕ := Nat.floor (X_B / Real.log (b : ℝ))
  have hB_cond : ∀ j ∈ P.support, B_exp ≤ ∑ h, k h * (r h - j h) := by
    intro j hj
    refine nat_floor_le_of_le_cast ?_
    rw [div_le_iff₀ hlog_b_pos]
    have hterm_log : ∀ h : Fin (m + 2),
        (1 - μz) * Real.log (z h : ℝ) - Real.log c ≤ (k h : ℝ) * Real.log (b : ℝ) := by
      intro h
      have hzh_pos : (0 : ℝ) < (z h : ℝ) := hz_posR h
      have hz_eq_real : (z h : ℝ) = (u_z h : ℝ) * (b : ℝ) ^ k h := by exact_mod_cast hz_eq h
      have hz_le_mul : (z h : ℝ) ≤ (c * (z h : ℝ) ^ μz) * (b : ℝ) ^ k h := by
        calc (z h : ℝ) = (u_z h : ℝ) * (b : ℝ) ^ k h := hz_eq_real
          _ ≤ (c * (z h : ℝ) ^ μz) * (b : ℝ) ^ k h :=
            mul_le_mul_of_nonneg_right (huz_bd h) (by positivity)
      have hz_sub_le : (z h : ℝ) ^ (1 - μz) ≤ c * (b : ℝ) ^ k h := by
        have hz_rpow_pos : 0 < (z h : ℝ) ^ μz := Real.rpow_pos_of_pos hzh_pos μz
        rw [Real.rpow_sub hzh_pos, Real.rpow_one, div_le_iff₀ hz_rpow_pos]
        linarith [hz_le_mul]
      have hlog_le : Real.log ((z h : ℝ) ^ (1 - μz)) ≤ Real.log (c * (b : ℝ) ^ k h) :=
        Real.log_le_log (Real.rpow_pos_of_pos hzh_pos _) hz_sub_le
      rw [Real.log_rpow hzh_pos, Real.log_mul hc_pos.ne' (pow_pos hb_pos _).ne',
        Real.log_pow] at hlog_le
      linarith
    have hterm_mul : ∀ h : Fin (m + 2),
        (1 - (j h : ℝ) / (r h : ℝ)) * (1 - μz) * L_log - (r 0 : ℝ) * Real.log c ≤
          ((k h * (r h - j h) : ℕ) : ℝ) * Real.log (b : ℝ) := by
      intro h
      have hj_le : j h ≤ r h := le_trans (MvPolynomial.monomial_le_degreeOf h hj) (hdeg h)
      have hrh_pos : (0 : ℝ) < (r h : ℝ) := Nat.cast_pos.mpr (hr_pos h)
      have hdiff_nonneg : 0 ≤ ((r h - j h : ℕ) : ℝ) := Nat.cast_nonneg _
      have hdiff_id : ((r h - j h : ℕ) : ℝ) = (r h : ℝ) * (1 - (j h : ℝ) / (r h : ℝ)) := by
        rw [Nat.cast_sub hj_le]
        field_simp [hrh_pos.ne']
      have hdiff_le_r0 : ((r h - j h : ℕ) : ℝ) ≤ (r 0 : ℝ) := by
        exact_mod_cast le_trans (Nat.sub_le _ _) (hr_le_r0 h)
      have h1_nonneg : 0 ≤ 1 - (j h : ℝ) / (r h : ℝ) := by
        rw [hdiff_id] at hdiff_nonneg
        exact nonneg_of_mul_nonneg_right hdiff_nonneg hrh_pos
      have hmul1 : ((r h - j h : ℕ) : ℝ) * ((1 - μz) * Real.log (z h : ℝ) - Real.log c) ≤
          ((k h * (r h - j h) : ℕ) : ℝ) * Real.log (b : ℝ) := by
        have := mul_le_mul_of_nonneg_left (hterm_log h) hdiff_nonneg
        simpa [Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using this
      have hmul2 : (1 - (j h : ℝ) / (r h : ℝ)) * (1 - μz) * L_log ≤
          ((r h - j h : ℕ) : ℝ) * ((1 - μz) * Real.log (z h : ℝ)) := by
        have hL := mul_le_mul_of_nonneg_left (hlog_zh_lo h)
          (mul_nonneg h1_nonneg (sub_nonneg.mpr hμz1))
        calc (1 - (j h : ℝ) / (r h : ℝ)) * (1 - μz) * L_log
            ≤ (1 - (j h : ℝ) / (r h : ℝ)) * (1 - μz) * ((r h : ℝ) * Real.log (z h : ℝ)) := by
              linarith
          _ = ((r h - j h : ℕ) : ℝ) * ((1 - μz) * Real.log (z h : ℝ)) := by
              rw [hdiff_id]; ring
      have hmul3 : ((r h - j h : ℕ) : ℝ) * Real.log c ≤ (r 0 : ℝ) * Real.log c :=
        mul_le_mul_of_nonneg_right hdiff_le_r0 (Real.log_nonneg hc)
      linarith
    have hsum_rem : t ≤ ∑ h : Fin (m + 2), (1 - (j h : ℝ) / (r h : ℝ)) := by
      have hid : ∑ h : Fin (m + 2), (1 - (j h : ℝ) / (r h : ℝ)) =
          ((m + 2 : ℕ) : ℝ) - ∑ h : Fin (m + 2), (j h : ℝ) / (r h : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
      linarith [(hslab j hj).2]
    have hX_le : X_B ≤ ∑ h : Fin (m + 2),
        ((1 - (j h : ℝ) / (r h : ℝ)) * (1 - μz) * L_log - (r 0 : ℝ) * Real.log c) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hmul := mul_le_mul_of_nonneg_right hsum_rem
        (mul_nonneg (sub_nonneg.mpr hμz1) hL_log_pos.le)
      dsimp [X_B]
      linarith
    have hsum_le : X_B ≤ (∑ h : Fin (m + 2), ((k h * (r h - j h) : ℕ) : ℝ)) * Real.log (b : ℝ) :=
      calc X_B ≤ ∑ h : Fin (m + 2),
            ((1 - (j h : ℝ) / (r h : ℝ)) * (1 - μz) * L_log - (r 0 : ℝ) * Real.log c) := hX_le
        _ ≤ ∑ h : Fin (m + 2), ((k h * (r h - j h) : ℕ) : ℝ) * Real.log (b : ℝ) :=
            Finset.sum_le_sum fun h _ => hterm_mul h
        _ = (∑ h : Fin (m + 2), ((k h * (r h - j h) : ℕ) : ℝ)) * Real.log (b : ℝ) := by
            rw [← Finset.sum_mul]
    simpa [Nat.cast_sum] using hsum_le
  have hB_lb : (z 0 : ℝ) ^ ((1 - μz) * t * (r 0 : ℝ)) ≤
      (b : ℝ) ^ (r 0) * c ^ ((m + 2) * r 0) * (b : ℝ) ^ B_exp := by
    have hz_exp : (z 0 : ℝ) ^ ((1 - μz) * t * (r 0 : ℝ)) = Real.exp X_B * c ^ ((m + 2) * r 0) := by
      have h1 : (z 0 : ℝ) ^ ((1 - μz) * t * (r 0 : ℝ)) = Real.exp ((1 - μz) * t * L_log) := by
        rw [Real.rpow_def_of_pos hz0_pos]
        congr 1
        dsimp [L_log]
        ring
      have h2 : c ^ ((m + 2) * r 0) = Real.exp (((m + 2 : ℕ) : ℝ) * (r 0 : ℝ) * Real.log c) := by
        rw [← Real.rpow_natCast c ((m + 2) * r 0), Real.rpow_def_of_pos hc_pos]
        congr 1
        push_cast
        ring
      rw [h1, h2, ← Real.exp_add]
      congr 1
      dsimp [X_B]
      ring
    have hexp_B : Real.exp X_B ≤ (b : ℝ) * (b : ℝ) ^ B_exp := by
      have hX_lt : X_B < ((B_exp : ℝ) + 1) * Real.log (b : ℝ) :=
        (div_lt_iff₀ hlog_b_pos).mp (Nat.lt_floor_add_one _)
      have hexp_lt : Real.exp X_B < Real.exp (((B_exp : ℝ) + 1) * Real.log (b : ℝ)) :=
        Real.exp_lt_exp.mpr hX_lt
      have hexp_eq : Real.exp (((B_exp : ℝ) + 1) * Real.log (b : ℝ)) =
          (b : ℝ) * (b : ℝ) ^ B_exp := by
        rw [mul_comm, ← Real.rpow_def_of_pos hb_pos, Real.rpow_add hb_pos, Real.rpow_one,
          Real.rpow_natCast]
        ring
      exact (hexp_lt.trans_eq hexp_eq).le
    have hb_le_pow : (b : ℝ) ≤ (b : ℝ) ^ (r 0) := le_self_pow₀ hb_gt1.le (by omega : r 0 ≠ 0)
    rw [hz_exp]
    calc Real.exp X_B * c ^ ((m + 2) * r 0)
        ≤ ((b : ℝ) * (b : ℝ) ^ B_exp) * c ^ ((m + 2) * r 0) :=
          mul_le_mul_of_nonneg_right hexp_B (by positivity)
      _ = (b : ℝ) * c ^ ((m + 2) * r 0) * (b : ℝ) ^ B_exp := by ring
      _ ≤ (b : ℝ) ^ (r 0) * c ^ ((m + 2) * r 0) * (b : ℝ) ^ B_exp :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb_le_pow (by positivity))
            (by positivity)
  -- Step 3: Exponent `G_exp` for base `g` dividing `x`.
  let X_G : ℝ := (θ₀ * (1 - μx) * t - 2) * L_log - ((m + 2 : ℕ) : ℝ) * (r 0 : ℝ) * Real.log c
  let G_exp : ℕ := Nat.floor (X_G / Real.log (g : ℝ))
  have hG_cond : ∀ s ∈ (intShiftOne P).support, G_exp ≤ ∑ h, f h * (s h - i h) := by
    intro s hs
    have hs_map : s ∈ (MvPolynomial.map (Int.castRingHom ℝ) (intShiftOne P)).support := by
      rwa [MvPolynomial.support_map_of_injective _ Int.cast_injective]
    rw [(rothShift_intShiftOne_sub (m + 2) P (fun _ => 0)).1] at hs_map
    have hs_le : ∀ h, s h ≤ r h := fun h =>
      le_trans (MvPolynomial.monomial_le_degreeOf h hs_map)
        (le_trans (degreeOf_rothShift_le P (fun _ => 1) h) (hdeg h))
    have hs_ne : (rothShift P (fun _ => 1)).coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs_map
    have hs_sum_ge : t ≤ ∑ h : Fin (m + 2), (s h : ℝ) / (r h : ℝ) := by
      by_contra hlt
      exact hs_ne (hidx s (lt_of_not_ge hlt))
    refine nat_floor_le_of_le_cast ?_
    rw [div_le_iff₀ hlog_g_pos]
    have hterm_lo : ∀ h : Fin (m + 2),
        θ₀ * (1 - μx) * Real.log (z h : ℝ) - Real.log c ≤ (f h : ℝ) * Real.log (g : ℝ) := by
      intro h
      have hzh_pos : (0 : ℝ) < (z h : ℝ) := hz_posR h
      have hxh_pos : (0 : ℝ) < (x h : ℝ) := Nat.cast_pos.mpr (hx_pos h)
      have hx_eq_real : (x h : ℝ) = (u_x h : ℝ) * (g : ℝ) ^ f h := by exact_mod_cast hx_eq h
      have hx_le_mul : (x h : ℝ) ≤ (c * (x h : ℝ) ^ μx) * (g : ℝ) ^ f h := by
        calc (x h : ℝ) = (u_x h : ℝ) * (g : ℝ) ^ f h := hx_eq_real
          _ ≤ (c * (x h : ℝ) ^ μx) * (g : ℝ) ^ f h :=
            mul_le_mul_of_nonneg_right (hux_bd h) (by positivity)
      have hx_sub_le : (x h : ℝ) ^ (1 - μx) ≤ c * (g : ℝ) ^ f h := by
        have hx_rpow_pos : 0 < (x h : ℝ) ^ μx := Real.rpow_pos_of_pos hxh_pos μx
        rw [Real.rpow_sub hxh_pos, Real.rpow_one, div_le_iff₀ hx_rpow_pos]
        linarith [hx_le_mul]
      have hz_sub_le : (z h : ℝ) ^ (θ₀ * (1 - μx)) ≤ c * (g : ℝ) ^ f h := by
        have h1 : ((z h : ℝ) ^ θ₀) ^ (1 - μx) ≤ (x h : ℝ) ^ (1 - μx) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hzh_pos.le _) (hx_bin_lo h) (sub_nonneg.mpr hμx1)
        rw [← Real.rpow_mul hzh_pos.le] at h1
        exact h1.trans hx_sub_le
      have hlog_le : Real.log ((z h : ℝ) ^ (θ₀ * (1 - μx))) ≤ Real.log (c * (g : ℝ) ^ f h) :=
        Real.log_le_log (Real.rpow_pos_of_pos hzh_pos _) hz_sub_le
      rw [Real.log_rpow hzh_pos, Real.log_mul hc_pos.ne' (pow_pos hg_pos _).ne',
        Real.log_pow] at hlog_le
      linarith
    have hterm_hi : ∀ h : Fin (m + 2), (f h : ℝ) * Real.log (g : ℝ) ≤ Real.log (z h : ℝ) := by
      intro h
      have hu_ge1 : 1 ≤ u_x h := by
        rcases Nat.eq_zero_or_pos (u_x h) with hu0 | hu_pos
        · have := hx_eq h; have := hx_pos h; rw [hu0, zero_mul] at *; omega
        · exact hu_pos
      have hg_pow_le : (g : ℝ) ^ f h ≤ (z h : ℝ) := by
        have h1 : g ^ f h ≤ x h := by
          calc g ^ f h = 1 * g ^ f h := (one_mul _).symm
            _ ≤ u_x h * g ^ f h := Nat.mul_le_mul_right _ hu_ge1
            _ = x h := (hx_eq h).symm
        have h2 : x h ≤ z h := by have := hxyz h; omega
        exact_mod_cast h1.trans h2
      have hlog_le := Real.log_le_log (pow_pos hg_pos _) hg_pow_le
      rwa [Real.log_pow] at hlog_le
    have hterm_diff : ∀ h : Fin (m + 2),
        ((s h : ℝ) / (r h : ℝ)) * (θ₀ * (1 - μx)) * L_log - (r 0 : ℝ) * Real.log c -
            ((i h : ℝ) / (r h : ℝ)) * (2 * L_log) ≤
          ((f h * (s h - i h) : ℕ) : ℝ) * Real.log (g : ℝ) := by
      intro h
      have hrh_pos : (0 : ℝ) < (r h : ℝ) := Nat.cast_pos.mpr (hr_pos h)
      have hs_le_r0 : (s h : ℝ) ≤ (r 0 : ℝ) := by exact_mod_cast le_trans (hs_le h) (hr_le_r0 h)
      have hs_nonneg : (0 : ℝ) ≤ (s h : ℝ) := Nat.cast_nonneg _
      have hi_nonneg : (0 : ℝ) ≤ (i h : ℝ) := Nat.cast_nonneg _
      have hθμ_nonneg : 0 ≤ θ₀ * (1 - μx) := mul_nonneg hθ₀0 (sub_nonneg.mpr hμx1)
      have hs_mul1 : (s h : ℝ) * (θ₀ * (1 - μx) * Real.log (z h : ℝ) - Real.log c) ≤
          (s h : ℝ) * ((f h : ℝ) * Real.log (g : ℝ)) :=
        mul_le_mul_of_nonneg_left (hterm_lo h) hs_nonneg
      have hi_mul1 : (i h : ℝ) * ((f h : ℝ) * Real.log (g : ℝ)) ≤ (i h : ℝ) * Real.log (z h : ℝ) :=
        mul_le_mul_of_nonneg_left (hterm_hi h) hi_nonneg
      have hs_mul2 : ((s h : ℝ) / (r h : ℝ)) * (θ₀ * (1 - μx)) * L_log ≤
          (s h : ℝ) * (θ₀ * (1 - μx) * Real.log (z h : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_left (hlog_zh_lo h)
          (mul_nonneg (div_nonneg hs_nonneg hrh_pos.le) hθμ_nonneg)
        have hid : (s h : ℝ) / (r h : ℝ) * (θ₀ * (1 - μx)) * ((r h : ℝ) * Real.log (z h : ℝ)) =
            (s h : ℝ) * (θ₀ * (1 - μx) * Real.log (z h : ℝ)) := by
          field_simp [hrh_pos.ne']
        linarith [h1, hid]
      have hs_mul3 : (s h : ℝ) * Real.log c ≤ (r 0 : ℝ) * Real.log c :=
        mul_le_mul_of_nonneg_right hs_le_r0 (Real.log_nonneg hc)
      have hi_mul2 : (i h : ℝ) * Real.log (z h : ℝ) ≤ ((i h : ℝ) / (r h : ℝ)) * (2 * L_log) := by
        have h1 := mul_le_mul_of_nonneg_left (hlog_zh_hi h) (div_nonneg hi_nonneg hrh_pos.le)
        have hid : (i h : ℝ) / (r h : ℝ) * ((r h : ℝ) * Real.log (z h : ℝ)) =
            (i h : ℝ) * Real.log (z h : ℝ) := by
          field_simp [hrh_pos.ne']
        linarith [h1, hid]
      have hdiff_nat : ((s h : ℝ) - (i h : ℝ)) * ((f h : ℝ) * Real.log (g : ℝ)) ≤
          ((f h * (s h - i h) : ℕ) : ℝ) * Real.log (g : ℝ) := by
        have h1 : ((s h : ℝ) - (i h : ℝ)) * ((f h : ℝ) * Real.log (g : ℝ)) ≤
            ((s h - i h : ℕ) : ℝ) * ((f h : ℝ) * Real.log (g : ℝ)) :=
          mul_le_mul_of_nonneg_right (cast_sub_le_nat_sub_cast (s h) (i h))
            (mul_nonneg (Nat.cast_nonneg _) hlog_g_pos.le)
        calc ((s h : ℝ) - (i h : ℝ)) * ((f h : ℝ) * Real.log (g : ℝ))
            ≤ ((s h - i h : ℕ) : ℝ) * ((f h : ℝ) * Real.log (g : ℝ)) := h1
          _ = ((f h * (s h - i h) : ℕ) : ℝ) * Real.log (g : ℝ) := by rw [Nat.cast_mul]; ring
      linarith
    have hs_term_le : t * (θ₀ * (1 - μx)) * L_log ≤
        (∑ h : Fin (m + 2), (s h : ℝ) / (r h : ℝ)) * (θ₀ * (1 - μx)) * L_log := by
      have h1 := mul_le_mul_of_nonneg_right hs_sum_ge
        (mul_nonneg (mul_nonneg hθ₀0 (sub_nonneg.mpr hμx1)) hL_log_pos.le)
      linarith
    have hi_term_le : (∑ h : Fin (m + 2), (i h : ℝ) / (r h : ℝ)) * (2 * L_log) ≤ 2 * L_log :=
      (mul_le_mul_of_nonneg_right hi.le (by positivity : 0 ≤ 2 * L_log)).trans_eq (one_mul _)
    have hX_le : X_G ≤ ∑ h : Fin (m + 2),
        (((s h : ℝ) / (r h : ℝ)) * (θ₀ * (1 - μx)) * L_log - (r 0 : ℝ) * Real.log c -
          ((i h : ℝ) / (r h : ℝ)) * (2 * L_log)) := by
      simp_rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      dsimp [X_G]
      linarith
    have hsum_le : X_G ≤ (∑ h : Fin (m + 2), ((f h * (s h - i h) : ℕ) : ℝ)) * Real.log (g : ℝ) :=
      calc X_G ≤ ∑ h : Fin (m + 2),
            (((s h : ℝ) / (r h : ℝ)) * (θ₀ * (1 - μx)) * L_log - (r 0 : ℝ) * Real.log c -
              ((i h : ℝ) / (r h : ℝ)) * (2 * L_log)) := hX_le
        _ ≤ ∑ h : Fin (m + 2), ((f h * (s h - i h) : ℕ) : ℝ) * Real.log (g : ℝ) :=
            Finset.sum_le_sum fun h _ => hterm_diff h
        _ = (∑ h : Fin (m + 2), ((f h * (s h - i h) : ℕ) : ℝ)) * Real.log (g : ℝ) := by
            rw [← Finset.sum_mul]
    simpa [Nat.cast_sum] using hsum_le
  have hG_lb : (z 0 : ℝ) ^ ((θ₀ * (1 - μx) * t - 2) * (r 0 : ℝ)) ≤
      (g : ℝ) ^ (r 0) * c ^ ((m + 2) * r 0) * (g : ℝ) ^ G_exp := by
    have hz_exp : (z 0 : ℝ) ^ ((θ₀ * (1 - μx) * t - 2) * (r 0 : ℝ)) =
        Real.exp X_G * c ^ ((m + 2) * r 0) := by
      have h1 : (z 0 : ℝ) ^ ((θ₀ * (1 - μx) * t - 2) * (r 0 : ℝ)) =
          Real.exp ((θ₀ * (1 - μx) * t - 2) * L_log) := by
        rw [Real.rpow_def_of_pos hz0_pos]
        congr 1
        dsimp [L_log]
        ring
      have h2 : c ^ ((m + 2) * r 0) = Real.exp (((m + 2 : ℕ) : ℝ) * (r 0 : ℝ) * Real.log c) := by
        rw [← Real.rpow_natCast c ((m + 2) * r 0), Real.rpow_def_of_pos hc_pos]
        congr 1
        push_cast
        ring
      rw [h1, h2, ← Real.exp_add]
      congr 1
      dsimp [X_G]
      ring
    have hexp_G : Real.exp X_G ≤ (g : ℝ) * (g : ℝ) ^ G_exp := by
      have hX_lt : X_G < ((G_exp : ℝ) + 1) * Real.log (g : ℝ) :=
        (div_lt_iff₀ hlog_g_pos).mp (Nat.lt_floor_add_one _)
      have hexp_lt : Real.exp X_G < Real.exp (((G_exp : ℝ) + 1) * Real.log (g : ℝ)) :=
        Real.exp_lt_exp.mpr hX_lt
      have hexp_eq : Real.exp (((G_exp : ℝ) + 1) * Real.log (g : ℝ)) =
          (g : ℝ) * (g : ℝ) ^ G_exp := by
        rw [mul_comm, ← Real.rpow_def_of_pos hg_pos, Real.rpow_add hg_pos, Real.rpow_one,
          Real.rpow_natCast]
        ring
      exact (hexp_lt.trans_eq hexp_eq).le
    have hg_le_pow : (g : ℝ) ≤ (g : ℝ) ^ (r 0) := le_self_pow₀ hg_gt1.le (by omega : r 0 ≠ 0)
    rw [hz_exp]
    calc Real.exp X_G * c ^ ((m + 2) * r 0)
        ≤ ((g : ℝ) * (g : ℝ) ^ G_exp) * c ^ ((m + 2) * r 0) :=
          mul_le_mul_of_nonneg_right hexp_G (by positivity)
      _ = (g : ℝ) * c ^ ((m + 2) * r 0) * (g : ℝ) ^ G_exp := by ring
      _ ≤ (g : ℝ) ^ (r 0) * c ^ ((m + 2) * r 0) * (g : ℝ) ^ G_exp :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg_le_pow (by positivity))
            (by positivity)
  -- Step 4: One-centered Taylor upper bound `E`.
  let lam : ℝ := max 0 (1 - θ₀ - δ)
  have hlam_nonneg : 0 ≤ lam := le_max_left _ _
  let E : ℝ := (z 0 : ℝ) ^ (-lam * (t - 1) * (r 0 : ℝ))
  have hE_nonneg : 0 ≤ E := Real.rpow_nonneg hz0_pos.le _
  have hE_bound : ∀ s : Fin (m + 2) →₀ ℕ, (∀ h, s h ≤ r h) →
      t ≤ (∑ h, (s h : ℝ) / (r h : ℝ)) →
      (∏ h, ((x h : ℝ) / (z h : ℝ)) ^ (s h - i h)) ≤ E := by
    intro s _ ht_s
    have hdiff_sum : t - 1 ≤ ∑ h : Fin (m + 2), ((s h - i h : ℕ) : ℝ) / (r h : ℝ) := by
      have hterm_le : ∀ h : Fin (m + 2),
          (s h : ℝ) / (r h : ℝ) - (i h : ℝ) / (r h : ℝ) ≤
            ((s h - i h : ℕ) : ℝ) / (r h : ℝ) := fun h => by
        have hrh_pos : (0 : ℝ) < (r h : ℝ) := Nat.cast_pos.mpr (hr_pos h)
        rw [← sub_div]
        exact div_le_div_of_nonneg_right (cast_sub_le_nat_sub_cast (s h) (i h)) hrh_pos.le
      have hsum_sub :
          (∑ h : Fin (m + 2), (s h : ℝ) / (r h : ℝ)) -
            (∑ h : Fin (m + 2), (i h : ℝ) / (r h : ℝ)) ≤
            ∑ h : Fin (m + 2), ((s h - i h : ℕ) : ℝ) / (r h : ℝ) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun h _ => hterm_le h
      linarith
    have hxz_le : ∀ h : Fin (m + 2), (x h : ℝ) / (z h : ℝ) ≤ (z h : ℝ) ^ (-lam) := by
      intro h
      have hzh_pos : (0 : ℝ) < (z h : ℝ) := hz_posR h
      by_cases hlam : 0 ≤ 1 - θ₀ - δ
      · have hlam_eq : lam = 1 - θ₀ - δ := max_eq_right hlam
        rw [hlam_eq, show -(1 - θ₀ - δ) = (θ₀ + δ) - 1 by ring, Real.rpow_sub_one hzh_pos.ne']
        exact div_le_div_of_nonneg_right (hx_bin_hi h) hzh_pos.le
      · have hlam_eq : lam = 0 := max_eq_left (by linarith)
        rw [hlam_eq, neg_zero, Real.rpow_zero]
        have hx_le_z : (x h : ℝ) ≤ (z h : ℝ) := by
          have := hxyz h
          exact_mod_cast (by omega : x h ≤ z h)
        exact (div_le_one hzh_pos).mpr hx_le_z
    have hpow_fac : ∀ h : Fin (m + 2),
        ((x h : ℝ) / (z h : ℝ)) ^ (s h - i h) ≤
          (z 0 : ℝ) ^ (-lam * (r 0 : ℝ) * (((s h - i h : ℕ) : ℝ) / (r h : ℝ))) := by
      intro h
      have hzh_pos : (0 : ℝ) < (z h : ℝ) := hz_posR h
      have hrh_pos : (0 : ℝ) < (r h : ℝ) := Nat.cast_pos.mpr (hr_pos h)
      have h1 : ((x h : ℝ) / (z h : ℝ)) ^ (s h - i h) ≤ ((z h : ℝ) ^ (-lam)) ^ (s h - i h) :=
        pow_le_pow_left₀ (by positivity) (hxz_le h) _
      have hexp_h : ((z h : ℝ) ^ (-lam)) ^ (s h - i h) =
          ((z h : ℝ) ^ (r h)) ^ (-lam * (((s h - i h : ℕ) : ℝ) / (r h : ℝ))) := by
        rw [← Real.rpow_natCast ((z h : ℝ) ^ (-lam)), ← Real.rpow_mul hzh_pos.le,
          ← Real.rpow_natCast (z h : ℝ) (r h), ← Real.rpow_mul hzh_pos.le]
        congr 1
        field_simp [hrh_pos.ne']
      have hexp_0 : ((z 0 : ℝ) ^ (r 0)) ^ (-lam * (((s h - i h : ℕ) : ℝ) / (r h : ℝ))) =
          (z 0 : ℝ) ^ (-lam * (r 0 : ℝ) * (((s h - i h : ℕ) : ℝ) / (r h : ℝ))) := by
        rw [← Real.rpow_natCast (z 0 : ℝ) (r 0), ← Real.rpow_mul hz0_pos.le]
        ring_nf
      have hle_base : ((z h : ℝ) ^ (r h)) ^ (-lam * (((s h - i h : ℕ) : ℝ) / (r h : ℝ))) ≤
          ((z 0 : ℝ) ^ (r 0)) ^ (-lam * (((s h - i h : ℕ) : ℝ) / (r h : ℝ))) :=
        Real.rpow_le_rpow_of_nonpos (pow_pos hz0_pos _) (hzz_lo h)
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam_nonneg) (by positivity))
      exact h1.trans (hexp_h.symm ▸ hle_base.trans_eq hexp_0)
    calc ∏ h : Fin (m + 2), ((x h : ℝ) / (z h : ℝ)) ^ (s h - i h)
        ≤ ∏ h : Fin (m + 2),
            (z 0 : ℝ) ^ (-lam * (r 0 : ℝ) * (((s h - i h : ℕ) : ℝ) / (r h : ℝ))) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) fun h _ => hpow_fac h
      _ = (z 0 : ℝ) ^ (∑ h : Fin (m + 2),
            -lam * (r 0 : ℝ) * (((s h - i h : ℕ) : ℝ) / (r h : ℝ))) :=
          prod_rpow_eq_rpow_sum hz0_pos _
      _ = (z 0 : ℝ) ^ (-lam * (r 0 : ℝ) *
            ∑ h : Fin (m + 2), ((s h - i h : ℕ) : ℝ) / (r h : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ E := by
          refine Real.rpow_le_rpow_of_exponent_le hz0_gt1.le ?_
          have hmul := mul_le_mul_of_nonneg_left hdiff_sum (mul_nonneg hlam_nonneg hr0_pos.le)
          linarith
  -- Step 5: Combine lower bounds and apply the three-base vanishing criterion.
  let K_abg : ℝ := (a : ℝ) * (b : ℝ) * (g : ℝ) * (2 * c ^ 3) ^ (m + 2)
  have hK_pos : 0 < K_abg := by positivity
  have hK_pow_pos : 0 < K_abg ^ (r 0) := pow_pos hK_pos _
  have hABG_lb :
      (z 0 : ℝ) ^ (((2 - μy - μz + θ₀ * (1 - μx)) * t - 4) * (r 0 : ℝ)) ≤
        K_abg ^ (r 0) * ((a : ℝ) ^ A_exp * (b : ℝ) ^ B_exp * (g : ℝ) ^ G_exp) := by
    have hmul := mul_le_mul (mul_le_mul hA_lb hB_lb (by positivity) (by positivity))
      hG_lb (by positivity) (by positivity)
    have hlhs :
        (z 0 : ℝ) ^ (((1 - μy) * t - 2) * (r 0 : ℝ)) *
            (z 0 : ℝ) ^ ((1 - μz) * t * (r 0 : ℝ)) *
            (z 0 : ℝ) ^ ((θ₀ * (1 - μx) * t - 2) * (r 0 : ℝ)) =
          (z 0 : ℝ) ^ (((2 - μy - μz + θ₀ * (1 - μx)) * t - 4) * (r 0 : ℝ)) := by
      rw [← Real.rpow_add hz0_pos, ← Real.rpow_add hz0_pos]
      congr 1
      ring
    have hc_id :
        (2 * c) ^ ((m + 2) * r 0) * c ^ ((m + 2) * r 0) * c ^ ((m + 2) * r 0) =
          ((2 * c ^ 3) ^ (m + 2)) ^ (r 0) := by
      rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow]
      congr 1
      rw [← mul_pow, ← mul_pow]
      congr 1
      ring
    have hrhs :
        ((a : ℝ) ^ (r 0) * (2 * c) ^ ((m + 2) * r 0) * (a : ℝ) ^ A_exp) *
            ((b : ℝ) ^ (r 0) * c ^ ((m + 2) * r 0) * (b : ℝ) ^ B_exp) *
            ((g : ℝ) ^ (r 0) * c ^ ((m + 2) * r 0) * (g : ℝ) ^ G_exp) =
          K_abg ^ (r 0) * ((a : ℝ) ^ A_exp * (b : ℝ) ^ B_exp * (g : ℝ) ^ G_exp) := by
      calc ((a : ℝ) ^ (r 0) * (2 * c) ^ ((m + 2) * r 0) * (a : ℝ) ^ A_exp) *
              ((b : ℝ) ^ (r 0) * c ^ ((m + 2) * r 0) * (b : ℝ) ^ B_exp) *
              ((g : ℝ) ^ (r 0) * c ^ ((m + 2) * r 0) * (g : ℝ) ^ G_exp)
          = ((a : ℝ) ^ (r 0) * (b : ℝ) ^ (r 0) * (g : ℝ) ^ (r 0) *
              ((2 * c) ^ ((m + 2) * r 0) * c ^ ((m + 2) * r 0) * c ^ ((m + 2) * r 0))) *
              ((a : ℝ) ^ A_exp * (b : ℝ) ^ B_exp * (g : ℝ) ^ G_exp) := by ring
        _ = ((a : ℝ) ^ (r 0) * (b : ℝ) ^ (r 0) * (g : ℝ) ^ (r 0) *
              ((2 * c ^ 3) ^ (m + 2)) ^ (r 0)) *
              ((a : ℝ) ^ A_exp * (b : ℝ) ^ B_exp * (g : ℝ) ^ G_exp) := by rw [hc_id]
        _ = K_abg ^ (r 0) * ((a : ℝ) ^ A_exp * (b : ℝ) ^ B_exp * (g : ℝ) ^ G_exp) := by
            simp only [K_abg, mul_pow]
    calc (z 0 : ℝ) ^ (((2 - μy - μz + θ₀ * (1 - μx)) * t - 4) * (r 0 : ℝ))
        = _ := hlhs.symm
      _ ≤ _ := hmul
      _ = K_abg ^ (r 0) * ((a : ℝ) ^ A_exp * (b : ℝ) ^ B_exp * (g : ℝ) ^ G_exp) := hrhs
  let Δ : ℝ := lam * (t - 1) + (2 - μy - μz + θ₀ * (1 - μx)) * t - 4 - ((m : ℝ) + 3)
  have hC_pow : ((16 * (B_c : ℝ)) ^ (m + 2) * K_abg) ^ (r 0) < (z 0 : ℝ) ^ (Δ * (r 0 : ℝ)) := by
    have hC' : (16 * (B_c : ℝ)) ^ (m + 2) * K_abg < (z 0 : ℝ) ^ Δ := hC_all
    have hpow := pow_lt_pow_left₀ hC' (by positivity) (by omega : r 0 ≠ 0)
    rwa [← Real.rpow_natCast ((z 0 : ℝ) ^ Δ) (r 0), ← Real.rpow_mul hz0_pos.le] at hpow
  have hz_prod_cast :
      (∏ h : Fin (m + 2), (z h : ℝ) ^ (r h)) ≤ (z 0 : ℝ) ^ (((m : ℝ) + 3) * (r 0 : ℝ)) := by
    have hpow_eq : (z 0 : ℝ) ^ ((m + 3) * r 0) = (z 0 : ℝ) ^ (((m : ℝ) + 3) * (r 0 : ℝ)) := by
      rw [← Real.rpow_natCast (z 0 : ℝ) ((m + 3) * r 0)]
      congr 1
      push_cast
      ring
    exact hz_prod_hi.trans_eq hpow_eq
  have hstrict :
      (16 * (B_c : ℝ)) ^ R * (∏ h : Fin (m + 2), (z h : ℝ) ^ (r h)) * E <
        (a : ℝ) ^ A_exp * (b : ℝ) ^ B_exp * (g : ℝ) ^ G_exp := by
    have hmul_K :
        ((16 * (B_c : ℝ)) ^ R * (∏ h : Fin (m + 2), (z h : ℝ) ^ (r h)) * E) * K_abg ^ (r 0) <
          ((a : ℝ) ^ A_exp * (b : ℝ) ^ B_exp * (g : ℝ) ^ G_exp) * K_abg ^ (r 0) := by
      have h1 :
          (16 * (B_c : ℝ)) ^ R * K_abg ^ (r 0) ≤ ((16 * (B_c : ℝ)) ^ (m + 2) * K_abg) ^ (r 0) :=
        (mul_le_mul_of_nonneg_right hpow_R_le hK_pow_pos.le).trans_eq (mul_pow _ _ _).symm
      have h2 :
          ((16 * (B_c : ℝ)) ^ R * (∏ h : Fin (m + 2), (z h : ℝ) ^ (r h)) * E) * K_abg ^ (r 0) <
            (z 0 : ℝ) ^ (Δ * (r 0 : ℝ)) * (z 0 : ℝ) ^ (((m : ℝ) + 3) * (r 0 : ℝ)) * E := by
        have hleft_lt :
            (16 * (B_c : ℝ)) ^ R * K_abg ^ (r 0) * (∏ h : Fin (m + 2), (z h : ℝ) ^ (r h)) <
              (z 0 : ℝ) ^ (Δ * (r 0 : ℝ)) * (z 0 : ℝ) ^ (((m : ℝ) + 3) * (r 0 : ℝ)) := by
          have hprod_pos : 0 < ∏ h : Fin (m + 2), (z h : ℝ) ^ (r h) :=
            Finset.prod_pos fun h _ => pow_pos (hz_posR h) _
          calc (16 * (B_c : ℝ)) ^ R * K_abg ^ (r 0) * (∏ h : Fin (m + 2), (z h : ℝ) ^ (r h))
              < (z 0 : ℝ) ^ (Δ * (r 0 : ℝ)) * (∏ h : Fin (m + 2), (z h : ℝ) ^ (r h)) :=
                mul_lt_mul_of_pos_right (h1.trans_lt hC_pow) hprod_pos
            _ ≤ (z 0 : ℝ) ^ (Δ * (r 0 : ℝ)) * (z 0 : ℝ) ^ (((m : ℝ) + 3) * (r 0 : ℝ)) :=
                mul_le_mul_of_nonneg_left hz_prod_cast (Real.rpow_pos_of_pos hz0_pos _).le
        have hE_pos : 0 < E := Real.rpow_pos_of_pos hz0_pos _
        have hmul_E := mul_lt_mul_of_pos_right hleft_lt hE_pos
        calc ((16 * (B_c : ℝ)) ^ R * (∏ h : Fin (m + 2), (z h : ℝ) ^ (r h)) * E) * K_abg ^ (r 0)
            = ((16 * (B_c : ℝ)) ^ R * K_abg ^ (r 0) *
                (∏ h : Fin (m + 2), (z h : ℝ) ^ (r h))) * E := by ring
          _ < (z 0 : ℝ) ^ (Δ * (r 0 : ℝ)) * (z 0 : ℝ) ^ (((m : ℝ) + 3) * (r 0 : ℝ)) * E := hmul_E
      have h3 :
          (z 0 : ℝ) ^ (Δ * (r 0 : ℝ)) * (z 0 : ℝ) ^ (((m : ℝ) + 3) * (r 0 : ℝ)) * E =
            (z 0 : ℝ) ^ (((2 - μy - μz + θ₀ * (1 - μx)) * t - 4) * (r 0 : ℝ)) := by
        dsimp [E]
        rw [← Real.rpow_add hz0_pos, ← Real.rpow_add hz0_pos]
        congr 1
        dsimp [Δ]
        ring
      have h4 :
          (z 0 : ℝ) ^ (((2 - μy - μz + θ₀ * (1 - μx)) * t - 4) * (r 0 : ℝ)) ≤
            ((a : ℝ) ^ A_exp * (b : ℝ) ^ B_exp * (g : ℝ) ^ G_exp) * K_abg ^ (r 0) :=
        hABG_lb.trans_eq (mul_comm _ _)
      exact (h2.trans_eq h3).trans_le h4
    exact lt_of_mul_lt_mul_right hmul_K hK_pow_pos.le
  exact rothShift_three_base_eq_zero_criterion (m + 2) B_c P r f l k u_x u_y u_z x y z
    a b g A_exp B_exp G_exp t E hE_nonneg (by omega) (by omega) (by omega) hag hbg
    hz_pos hxyz hx_eq hy_eq hz_eq hdeg hB hidx i hA_cond hB_cond hG_cond hE_bound hstrict

/- Section 4: Bin Finiteness via Roth's Multivariate Lemma -/

private theorem ridout_three_term_bin_finite
    (a b g : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hg : 2 ≤ g)
    (hag : Nat.Coprime a g) (hbg : Nat.Coprime b g)
    (μx μy μz c θ₀ : ℝ)
    (hμx : 0 ≤ μx) (hμy : 0 ≤ μy) (hμz : 0 ≤ μz) (hc : 1 ≤ c) (hsum : μx + μy + μz < 1)
    (hθ₀0 : 0 ≤ θ₀) (hθ₀1 : θ₀ ≤ 1) :
    {t : ℕ × ℕ × ℕ |
      1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧ t.1 ≤ t.2.1 ∧ Nat.Coprime t.1 t.2.1 ∧
      (t.2.2 : ℝ) ^ θ₀ ≤ (t.1 : ℝ) ∧
      (t.1 : ℝ) ≤ (t.2.2 : ℝ) ^ (θ₀ + (1 - (μx + μy + μz)) / 4) ∧
      (∃ u f : ℕ, t.1 = u * g ^ f ∧ (u : ℝ) ≤ c * (t.1 : ℝ) ^ μx) ∧
      (∃ u l : ℕ, t.2.1 = u * a ^ l ∧ (u : ℝ) ≤ c * (t.2.1 : ℝ) ^ μy) ∧
      (∃ u k : ℕ, t.2.2 = u * b ^ k ∧ (u : ℝ) ≤ c * (t.2.2 : ℝ) ^ μz)}.Finite := by
  by_contra hinf
  have hinf_set :
      {t : ℕ × ℕ × ℕ |
        1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧ t.1 ≤ t.2.1 ∧ Nat.Coprime t.1 t.2.1 ∧
        (t.2.2 : ℝ) ^ θ₀ ≤ (t.1 : ℝ) ∧
        (t.1 : ℝ) ≤ (t.2.2 : ℝ) ^ (θ₀ + (1 - (μx + μy + μz)) / 4) ∧
        (∃ u f : ℕ, t.1 = u * g ^ f ∧ (u : ℝ) ≤ c * (t.1 : ℝ) ^ μx) ∧
        (∃ u l : ℕ, t.2.1 = u * a ^ l ∧ (u : ℝ) ≤ c * (t.2.1 : ℝ) ^ μy) ∧
        (∃ u k : ℕ, t.2.2 = u * b ^ k ∧ (u : ℝ) ≤ c * (t.2.2 : ℝ) ^ μz)}.Infinite := hinf
  have hμx1 : μx ≤ 1 := by linarith
  have hμy1 : μy ≤ 1 := by linarith
  have hμz1 : μz ≤ 1 := by linarith
  let σ : ℝ := 1 - (μx + μy + μz)
  have hσ_pos : 0 < σ := by dsimp [σ]; linarith
  have hσ_le1 : σ ≤ 1 := by dsimp [σ]; linarith
  let δ : ℝ := σ / 4
  let ε' : ℝ := σ / 8
  let γ : ℝ := σ / 8
  have hε'0 : 0 < ε' := by dsimp [ε']; linarith
  have hε'1 : ε' < 1 := by dsimp [ε']; linarith
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  let lam : ℝ := max 0 (1 - θ₀ - δ)
  have hlam_le1 : lam ≤ 1 := max_le (by norm_num) (by dsimp [δ]; linarith)
  let m : ℕ := max (Nat.ceil (16 * Real.log 8 / ε' ^ 2)) (Nat.ceil (7 / γ))
  have hm_log : 16 * Real.log 8 ≤ ε' ^ 2 * ((m + 2 : ℕ) : ℝ) := by
    have h1 : 16 * Real.log 8 / ε' ^ 2 ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_left _ _))
    have h2 : 16 * Real.log 8 ≤ ε' ^ 2 * (m : ℝ) := by
      have := (div_le_iff₀ (sq_pos_of_pos hε'0)).mp h1
      linarith
    have h3 : (m : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right m 2
    nlinarith [sq_nonneg ε']
  let t : ℝ := ((m + 2 : ℕ) : ℝ) / 2 * (1 - ε')
  let Δ : ℝ := lam * (t - 1) + (2 - μy - μz + θ₀ * (1 - μx)) * t - 4 - ((m : ℝ) + 3)
  have hΔ_gt1 : 1 < Δ := by
    have hcoeff_sum : 2 + 3 * σ / 4 ≤ lam + (2 - μy - μz + θ₀ * (1 - μx)) := by
      have h1 : 1 - θ₀ - δ ≤ lam := le_max_right _ _
      have h2 : θ₀ * μx ≤ μx := mul_le_of_le_one_left hμx hθ₀1
      have h3 : θ₀ * (1 - μx) = θ₀ - θ₀ * μx := by ring
      dsimp [σ, δ] at h1 ⊢
      rw [h3]
      linarith
    have hcoeff_mul :
        (2 + 3 * σ / 4) * (1 - ε') / 2 - 1 ≤
          (lam + (2 - μy - μz + θ₀ * (1 - μx))) * (1 - ε') / 2 - 1 := by
      have h1 : 0 ≤ (1 - ε') / 2 := by linarith
      nlinarith
    have hγ_le : γ ≤ (2 + 3 * σ / 4) * (1 - ε') / 2 - 1 := by
      have hquad : 0 ≤ σ * (8 - 3 * σ) / 64 := by
        have : 0 ≤ 8 - 3 * σ := by linarith
        positivity
      have hid : (2 + 3 * σ / 4) * (1 - ε') / 2 - 1 - γ = σ * (8 - 3 * σ) / 64 := by
        dsimp [ε', γ]
        ring
      linarith
    have hm_gt : 7 / γ < ((m + 2 : ℕ) : ℝ) := by
      have hceil : 7 / γ ≤ (m : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
      have hm2 : (m : ℝ) < ((m + 2 : ℕ) : ℝ) := by push_cast; linarith
      exact hceil.trans_lt hm2
    have hmul : 7 < γ * ((m + 2 : ℕ) : ℝ) :=
      ((div_lt_iff₀ hγ_pos).mp hm_gt).trans_eq (mul_comm _ _)
    have hcoeff_prod :
        γ * ((m + 2 : ℕ) : ℝ) ≤
          ((lam + (2 - μy - μz + θ₀ * (1 - μx))) * (1 - ε') / 2 - 1) * ((m + 2 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (hγ_le.trans hcoeff_mul) (Nat.cast_nonneg _)
    have hid :
        Δ = ((lam + (2 - μy - μz + θ₀ * (1 - μx))) * (1 - ε') / 2 - 1) * ((m + 2 : ℕ) : ℝ) -
          (5 + lam) := by
      dsimp [Δ, t]
      push_cast
      ring
    linarith
  have hΔ_pos : 0 < Δ := by linarith
  obtain ⟨B_c, hBc1, haux⟩ := three_centre_auxiliary_of_slab_index
  obtain ⟨ω, C, hω0, hω1, hroth⟩ := roth_lemma_m_var m 1 (by norm_num) le_rfl
  let C_all : ℝ := (16 * (B_c : ℝ)) ^ (m + 2) *
    ((a : ℝ) * (b : ℝ) * (g : ℝ) * (2 * c ^ 3) ^ (m + 2))
  have hC_all_pos : 0 < C_all := by
    have hB_pos : (0 : ℝ) < (B_c : ℝ) := Nat.cast_pos.mpr hBc1
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
    positivity
  let C₀ : ℝ := max 1 (max C ((B_c : ℝ) ^ (m + 2)))
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let K₁ : ℕ := Nat.ceil (2 / ω) + 1
  let Z₀ : ℕ := max 2 (max (Nat.ceil (C₀ ^ (1 / ω)) + 1) (Nat.ceil (C_all ^ (1 / Δ)) + 1))
  obtain ⟨T, hz0_gt, hz_step, hT_mem⟩ :=
    exists_three_term_chain _ (fun _ ht => ht.2.2.1) hinf_set Z₀ K₁ (m + 1)
  let x : Fin (m + 2) → ℕ := fun h => (T h).1
  let y : Fin (m + 2) → ℕ := fun h => (T h).2.1
  let z : Fin (m + 2) → ℕ := fun h => (T h).2.2
  have hx_pos : ∀ h, 1 ≤ x h := fun h => (hT_mem h).1
  have hy_pos : ∀ h, 1 ≤ y h := fun h => (hT_mem h).2.1
  have hxyz : ∀ h, x h + y h = z h := fun h => (hT_mem h).2.2.1
  have hxy_le : ∀ h, x h ≤ y h := fun h => (hT_mem h).2.2.2.1
  have hcop_xy : ∀ h, Nat.Coprime (x h) (y h) := fun h => (hT_mem h).2.2.2.2.1
  have hx_bin_lo : ∀ h, (z h : ℝ) ^ θ₀ ≤ (x h : ℝ) := fun h => (hT_mem h).2.2.2.2.2.1
  have hx_bin_hi : ∀ h, (x h : ℝ) ≤ (z h : ℝ) ^ (θ₀ + δ) := fun h => (hT_mem h).2.2.2.2.2.2.1
  have hx_ex : ∀ h, ∃ u f : ℕ, x h = u * g ^ f ∧ (u : ℝ) ≤ c * (x h : ℝ) ^ μx :=
    fun h => (hT_mem h).2.2.2.2.2.2.2.1
  have hy_ex : ∀ h, ∃ u l : ℕ, y h = u * a ^ l ∧ (u : ℝ) ≤ c * (y h : ℝ) ^ μy :=
    fun h => (hT_mem h).2.2.2.2.2.2.2.2.1
  have hz_ex : ∀ h, ∃ u k : ℕ, z h = u * b ^ k ∧ (u : ℝ) ≤ c * (z h : ℝ) ^ μz :=
    fun h => (hT_mem h).2.2.2.2.2.2.2.2.2
  let u_x : Fin (m + 2) → ℕ := fun h => Classical.choose (hx_ex h)
  let f : Fin (m + 2) → ℕ := fun h => Classical.choose (Classical.choose_spec (hx_ex h))
  let u_y : Fin (m + 2) → ℕ := fun h => Classical.choose (hy_ex h)
  let l : Fin (m + 2) → ℕ := fun h => Classical.choose (Classical.choose_spec (hy_ex h))
  let u_z : Fin (m + 2) → ℕ := fun h => Classical.choose (hz_ex h)
  let k : Fin (m + 2) → ℕ := fun h => Classical.choose (Classical.choose_spec (hz_ex h))
  have hx_eq : ∀ h, x h = u_x h * g ^ f h := fun h => (Classical.choose_spec (Classical.choose_spec (hx_ex h))).1
  have hux_bd : ∀ h, (u_x h : ℝ) ≤ c * (x h : ℝ) ^ μx :=
    fun h => (Classical.choose_spec (Classical.choose_spec (hx_ex h))).2
  have hy_eq : ∀ h, y h = u_y h * a ^ l h := fun h => (Classical.choose_spec (Classical.choose_spec (hy_ex h))).1
  have huy_bd : ∀ h, (u_y h : ℝ) ≤ c * (y h : ℝ) ^ μy :=
    fun h => (Classical.choose_spec (Classical.choose_spec (hy_ex h))).2
  have hz_eq : ∀ h, z h = u_z h * b ^ k h := fun h => (Classical.choose_spec (Classical.choose_spec (hz_ex h))).1
  have huz_bd : ∀ h, (u_z h : ℝ) ≤ c * (z h : ℝ) ^ μz :=
    fun h => (Classical.choose_spec (Classical.choose_spec (hz_ex h))).2
  have hz_mono : ∀ i j : Fin (m + 2), i ≤ j → z i ≤ z j := by
    have haux_mono : ∀ s : ℕ, ∀ hs : s < m + 2, ∀ i : Fin (m + 2), i.val ≤ s → z i ≤ z ⟨s, hs⟩ := by
      intro s
      induction s with
      | zero =>
        intro hs i hi
        have hi0 : i = ⟨0, hs⟩ := Fin.ext (Nat.le_zero.mp hi)
        subst hi0
        exact le_rfl
      | succ s ih =>
        intro hs i hi
        rcases eq_or_lt_of_le hi with heq | hlt
        · have his : i = ⟨s + 1, hs⟩ := Fin.ext heq
          subst his
          exact le_rfl
        · have hs' : s < m + 1 := by omega
          have h1 := ih (Nat.lt_succ_of_lt hs') i (Nat.lt_succ_iff.mp hlt)
          have hstep_s := hz_step ⟨s, hs'⟩
          have hcast : (⟨s, hs'⟩ : Fin (m + 1)).castSucc = ⟨s, Nat.lt_succ_of_lt hs'⟩ := rfl
          have hsucc : (⟨s, hs'⟩ : Fin (m + 1)).succ = ⟨s + 1, hs⟩ := rfl
          change z (⟨s, hs'⟩ : Fin (m + 1)).castSucc ^ K₁ < z (⟨s, hs'⟩ : Fin (m + 1)).succ at hstep_s
          rw [hcast, hsucc] at hstep_s
          have hpow : z ⟨s, Nat.lt_succ_of_lt hs'⟩ ≤ z ⟨s, Nat.lt_succ_of_lt hs'⟩ ^ K₁ :=
            Nat.le_self_pow (by omega : K₁ ≠ 0) _
          omega
    intro i j hij
    exact haux_mono j.val j.isLt i hij
  have hz0_ge2 : 2 ≤ z 0 := by
    have h1 : 2 ≤ Z₀ := le_max_left _ _
    change Z₀ < z 0 at hz0_gt
    omega
  have hz_ge2 : ∀ h : Fin (m + 2), 2 ≤ z h := fun h => le_trans hz0_ge2 (hz_mono 0 h (Fin.zero_le h))
  have hz0_C₀ : C₀ < (z 0 : ℝ) ^ ω := by
    have hnt : Nat.ceil (C₀ ^ (1 / ω)) < z 0 := by
      have h1 : Nat.ceil (C₀ ^ (1 / ω)) + 1 ≤ Z₀ := (le_max_left _ _).trans (le_max_right _ _)
      change Z₀ < z 0 at hz0_gt
      omega
    have hlt : C₀ ^ (1 / ω) < (z 0 : ℝ) := (Nat.le_ceil _).trans_lt (by exact_mod_cast hnt)
    have hrpow := Real.rpow_lt_rpow (by positivity) hlt hω0
    rwa [← Real.rpow_mul hC₀_pos.le, one_div_mul_cancel hω0.ne', Real.rpow_one] at hrpow
  have hz_C : ∀ h : Fin (m + 2), C ≤ (z h : ℝ) ^ ω := fun h => by
    have hC_le : C ≤ C₀ := (le_max_left _ _).trans (le_max_right _ _)
    have hz0_le : (z 0 : ℝ) ≤ (z h : ℝ) := by exact_mod_cast hz_mono 0 h (Fin.zero_le h)
    have hrpow : (z 0 : ℝ) ^ ω ≤ (z h : ℝ) ^ ω :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hz0_le hω0.le
    exact (hC_le.trans hz0_C₀.le).trans hrpow
  have hz0_B : (B_c : ℝ) ^ (m + 2) ≤ (z 0 : ℝ) ^ ω :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hz0_C₀.le
  have hC_all_lt : C_all < (z 0 : ℝ) ^ Δ := by
    have hnt : Nat.ceil (C_all ^ (1 / Δ)) < z 0 := by
      have h1 : Nat.ceil (C_all ^ (1 / Δ)) + 1 ≤ Z₀ := (le_max_right _ _).trans (le_max_right _ _)
      change Z₀ < z 0 at hz0_gt
      omega
    have hlt : C_all ^ (1 / Δ) < (z 0 : ℝ) := (Nat.le_ceil _).trans_lt (by exact_mod_cast hnt)
    have hrpow := Real.rpow_lt_rpow (by positivity) hlt hΔ_pos
    rwa [← Real.rpow_mul hC_all_pos.le, one_div_mul_cancel hΔ_pos.ne', Real.rpow_one] at hrpow
  let Z_last : ℕ := z (Fin.last (m + 1))
  let P_tail : ℕ := ∏ h : Fin (m + 1), z h.succ
  let r₀ : ℕ := max 1 (max (Nat.log (z 0) Z_last + 1) (Nat.log (z 0) P_tail + 1))
  have hr₀_ge1 : 1 ≤ r₀ := le_max_left _ _
  let r : Fin (m + 2) → ℕ := fun h => if h = 0 then r₀ else Nat.log (z h) (z 0 ^ r₀) + 1
  have hr_zero : r 0 = r₀ := by simp [r]
  have hr_pos : ∀ h : Fin (m + 2), 1 ≤ r h := by
    intro h
    by_cases h0 : h = 0
    · subst h0; simpa [r] using hr₀_ge1
    · simp [r, h0]
  have hzz_lo_nat : ∀ h : Fin (m + 2), z 0 ^ r₀ ≤ z h ^ r h := by
    intro h
    by_cases h0 : h = 0
    · subst h0; simp [r]
    · simp only [r, h0, ↓reduceIte]
      exact (Nat.lt_pow_succ_log_self (by have := hz_ge2 h; omega : 1 < z h) (z 0 ^ r₀)).le
  have hzz_lo : ∀ h : Fin (m + 2), (z 0 : ℝ) ^ (r 0) ≤ (z h : ℝ) ^ (r h) := fun h => by
    rw [hr_zero]
    exact_mod_cast hzz_lo_nat h
  have hZ_last_lt : Z_last < z 0 ^ r₀ := by
    have h1 : Z_last < z 0 ^ (Nat.log (z 0) Z_last + 1) :=
      Nat.lt_pow_succ_log_self (by omega : 1 < z 0) Z_last
    have h2 : Nat.log (z 0) Z_last + 1 ≤ r₀ := (le_max_left _ _).trans (le_max_right _ _)
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega : 0 < z 0) h2)
  have hzz_hi_nat : ∀ h : Fin (m + 2), z h ^ r h ≤ (z 0 ^ r₀) ^ 2 := by
    intro h
    by_cases h0 : h = 0
    · subst h0
      rw [hr_zero, sq]
      exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega : 0 < z 0))
    · have hr_eq : r h = Nat.log (z h) (z 0 ^ r₀) + 1 := by simp [r, h0]
      have h1 : z h ^ r h = z h ^ (Nat.log (z h) (z 0 ^ r₀)) * z h := by rw [hr_eq, pow_succ]
      have h2 : z h ^ (Nat.log (z h) (z 0 ^ r₀)) ≤ z 0 ^ r₀ :=
        Nat.pow_log_le_self (z h) (pow_ne_zero r₀ (by omega))
      have h3 : z h ≤ z 0 ^ r₀ := (hz_mono h (Fin.last (m + 1)) (Fin.le_last _)).trans hZ_last_lt.le
      rw [h1, sq]
      exact Nat.mul_le_mul h2 h3
  have hzz_hi : ∀ h : Fin (m + 2), (z h : ℝ) ^ (r h) ≤ ((z 0 : ℝ) ^ (r 0)) ^ 2 := fun h => by
    rw [hr_zero]
    exact_mod_cast hzz_hi_nat h
  have hprod_hi_nat : ∏ h : Fin (m + 2), z h ^ r h ≤ z 0 ^ ((m + 3) * r₀) := by
    rw [Fin.prod_univ_succ, hr_zero]
    have htail_fac : ∀ h : Fin (m + 1), z h.succ ^ r h.succ ≤ z 0 ^ r₀ * z h.succ := fun h => by
      have hne : h.succ ≠ 0 := Fin.succ_ne_zero h
      have hr_eq : r h.succ = Nat.log (z h.succ) (z 0 ^ r₀) + 1 := by simp [r, hne]
      rw [hr_eq, pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self (z h.succ) (pow_ne_zero r₀ (by omega)))
    have htail_prod :
        ∏ h : Fin (m + 1), z h.succ ^ r h.succ ≤ (z 0 ^ r₀) ^ (m + 1) * P_tail := by
      calc ∏ h : Fin (m + 1), z h.succ ^ r h.succ
          ≤ ∏ h : Fin (m + 1), (z 0 ^ r₀ * z h.succ) :=
            Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun h _ => htail_fac h
        _ = (∏ _h : Fin (m + 1), z 0 ^ r₀) * (∏ h : Fin (m + 1), z h.succ) :=
            Finset.prod_mul_distrib
        _ = (z 0 ^ r₀) ^ (m + 1) * P_tail := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hP_tail_le : P_tail ≤ z 0 ^ r₀ := by
      have hlt := Nat.lt_pow_succ_log_self (by omega : 1 < z 0) P_tail
      have hexp : Nat.log (z 0) P_tail + 1 ≤ r₀ := (le_max_right _ _).trans (le_max_right _ _)
      exact hlt.le.trans (Nat.pow_le_pow_right (by omega : 0 < z 0) hexp)
    calc z 0 ^ r₀ * ∏ h : Fin (m + 1), z h.succ ^ r h.succ
        ≤ z 0 ^ r₀ * ((z 0 ^ r₀) ^ (m + 1) * z 0 ^ r₀) :=
          Nat.mul_le_mul_left _ (htail_prod.trans (Nat.mul_le_mul_left _ hP_tail_le))
      _ = (z 0 ^ r₀) ^ (m + 3) := by ring
      _ = z 0 ^ ((m + 3) * r₀) := by rw [← pow_mul, Nat.mul_comm]
  have hprod_hi : ∏ h : Fin (m + 2), (z h : ℝ) ^ (r h) ≤ (z 0 : ℝ) ^ ((m + 3) * r 0) := by
    rw [hr_zero]
    exact_mod_cast hprod_hi_nat
  have hr_ratio : ∀ h : Fin (m + 1), (r h.succ : ℝ) ≤ ω * (r h.castSucc : ℝ) := by
    intro h
    have hne : h.succ ≠ 0 := Fin.succ_ne_zero h
    let a_log : ℕ := Nat.log (z h.succ) (z 0 ^ r₀)
    have hr_succ : r h.succ = a_log + 1 := by simp [r, hne, a_log]
    have ha_pos : 1 ≤ a_log := by
      refine Nat.le_log_of_pow_le (by have := hz_ge2 h.succ; omega : 1 < z h.succ) ?_
      rw [pow_one]
      exact (hz_mono h.succ (Fin.last (m + 1)) (Fin.le_last _)).trans hZ_last_lt.le
    have hpow_le : z h.castSucc ^ (K₁ * a_log) ≤ z h.castSucc ^ (r h.castSucc) := by
      calc z h.castSucc ^ (K₁ * a_log) = (z h.castSucc ^ K₁) ^ a_log := pow_mul _ _ _
        _ ≤ z h.succ ^ a_log := Nat.pow_le_pow_left (hz_step h).le a_log
        _ ≤ z 0 ^ r₀ := Nat.pow_log_le_self (z h.succ) (pow_ne_zero r₀ (by omega))
        _ ≤ z h.castSucc ^ (r h.castSucc) := hzz_lo_nat h.castSucc
    have hKa_le : K₁ * a_log ≤ r h.castSucc :=
      (Nat.pow_le_pow_iff_right (by have := hz_ge2 h.castSucc; omega : 1 < z h.castSucc)).mp hpow_le
    have hr_le_2a : (r h.succ : ℝ) ≤ 2 * (a_log : ℝ) := by
      rw [hr_succ]
      exact_mod_cast (by omega : a_log + 1 ≤ 2 * a_log)
    have hK₁_real : 2 ≤ ω * (K₁ : ℝ) := by
      have hceil : 2 / ω ≤ (K₁ : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
      have hmul := mul_le_mul_of_nonneg_left hceil hω0.le
      rwa [mul_div_cancel₀ _ hω0.ne'] at hmul
    calc (r h.succ : ℝ) ≤ 2 * (a_log : ℝ) := hr_le_2a
      _ ≤ (ω * (K₁ : ℝ)) * (a_log : ℝ) := mul_le_mul_of_nonneg_right hK₁_real (Nat.cast_nonneg a_log)
      _ = ω * ((K₁ * a_log : ℕ) : ℝ) := by push_cast; ring
      _ ≤ ω * (r h.castSucc : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hKa_le) hω0.le
  have hr_le_r0 : ∀ h : Fin (m + 2), r h ≤ r 0 := by
    have haux_r : ∀ s : ℕ, ∀ hs : s < m + 2, r ⟨s, hs⟩ ≤ r 0 := by
      intro s
      induction s with
      | zero => intro hs; exact le_rfl
      | succ s ih =>
        intro hs
        have hs' : s < m + 1 := by omega
        have hih := ih (Nat.lt_succ_of_lt hs')
        have hstep := hr_ratio ⟨s, hs'⟩
        have hcast : (⟨s, hs'⟩ : Fin (m + 1)).castSucc = ⟨s, Nat.lt_succ_of_lt hs'⟩ := rfl
        have hsucc : (⟨s, hs'⟩ : Fin (m + 1)).succ = ⟨s + 1, hs⟩ := rfl
        rw [hcast, hsucc] at hstep
        have hle_real : (r ⟨s + 1, hs⟩ : ℝ) ≤ (r ⟨s, Nat.lt_succ_of_lt hs'⟩ : ℝ) :=
          hstep.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hω1)
        exact le_trans (by exact_mod_cast hle_real) hih
    intro h
    exact haux_r h.val h.isLt
  obtain ⟨P, hP_ne, hP_deg, hP_coeff, hP_slab, hP_idx⟩ :=
    haux ε' hε'0 hε'1 (m + 2) hm_log r hr_pos
  have hP_coeff_roth : ∀ j, (|P.coeff j| : ℝ) ≤ (z 0 : ℝ) ^ (ω * (r 0 : ℝ)) := fun j => by
    have hsum_le : ∑ h : Fin (m + 2), r h ≤ (m + 2) * r 0 := by
      calc ∑ h : Fin (m + 2), r h ≤ ∑ _h : Fin (m + 2), r 0 := Finset.sum_le_sum fun h _ => hr_le_r0 h
        _ = (m + 2) * r 0 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have h1 : (|P.coeff j| : ℝ) ≤ (B_c : ℝ) ^ (∑ h : Fin (m + 2), r h) := by exact_mod_cast hP_coeff j
    have h2 : (B_c : ℝ) ^ (∑ h : Fin (m + 2), r h) ≤ (B_c : ℝ) ^ ((m + 2) * r 0) :=
      pow_le_pow_right₀ (by exact_mod_cast hBc1) hsum_le
    have h3 : (B_c : ℝ) ^ ((m + 2) * r 0) ≤ ((z 0 : ℝ) ^ ω) ^ (r 0) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) hz0_B (r 0)
    have h4 : ((z 0 : ℝ) ^ ω) ^ (r 0) = (z 0 : ℝ) ^ (ω * (r 0 : ℝ)) := by
      rw [← Real.rpow_natCast ((z 0 : ℝ) ^ ω) (r 0), ← Real.rpow_mul (by positivity)]
    exact h1.trans (h2.trans (h3.trans_eq h4))
  have hP_slab' : ∀ j ∈ P.support,
      t ≤ (∑ h : Fin (m + 2), (j h : ℝ) / (r h : ℝ)) ∧
        (∑ h : Fin (m + 2), (j h : ℝ) / (r h : ℝ)) ≤ ((m + 2 : ℕ) : ℝ) - t := by
    intro j hj
    have hid : ((m + 2 : ℕ) : ℝ) - t = ((m + 2 : ℕ) : ℝ) / 2 * (1 + ε') := by
      dsimp [t]
      ring
    rw [hid]
    exact hP_slab j hj
  have hP_rat_idx : RothIndexGE P (fun h => (y h : ℝ) / (z h : ℝ)) r 1 :=
    rothIndexGE_three_term_of_one_center m P r f l k u_x u_y u_z x y z
      a b g B_c μx μy μz c θ₀ δ t ha hb hg hBc1 hag hbg hμx hμx1 hμy hμy1 hμz hμz1 hc hθ₀0
      hr_pos hr_le_r0 hz0_ge2 hx_pos hy_pos hxyz hxy_le hx_bin_lo hx_bin_hi
      hx_eq hux_bd hy_eq huy_bd hz_eq huz_bd hzz_lo hzz_hi hprod_hi hP_deg hP_coeff hP_slab' hP_idx
      hC_all_lt
  have hcop_yz : ∀ h : Fin (m + 2), IsCoprime ((y h : ℕ) : ℤ) ((z h : ℕ) : ℤ) := fun h => by
    have hyz : Nat.Coprime (y h) (z h) := by
      rw [← hxyz h]
      exact (Nat.coprime_add_self_right).mpr (hcop_xy h).symm
    exact Nat.isCoprime_iff_coprime.mpr hyz
  have harg_eq : (fun h : Fin (m + 2) => (((y h : ℕ) : ℤ) : ℝ) / (z h : ℝ)) =
      fun h => (y h : ℝ) / (z h : ℝ) := by
    ext h
    simp
  rw [← harg_eq] at hP_rat_idx
  exact hroth r (fun h => (y h : ℤ)) z P hr_pos hr_ratio hcop_yz hz_C hzz_lo hP_ne hP_deg
    hP_coeff_roth hP_rat_idx

/- Section 5: Ordered and General Three-Term Ridout Core Theorems -/

/-- Ordered three-term Ridout theorem: finiteness of coprime triples `(x, y, z)` with `x + y = z`,
`x ≤ y`, and `g, a, b`-power factors with free exponents `μx + μy + μz < 1`. -/
theorem ridout_three_term_ordered :
    ∀ (a b g : ℕ), 1 ≤ a → 1 ≤ b → 1 ≤ g → Nat.Coprime a b → Nat.Coprime a g → Nat.Coprime b g →
      ∀ (μx μy μz c : ℝ), 0 ≤ μx → 0 ≤ μy → 0 ≤ μz → 1 ≤ c → μx + μy + μz < 1 →
        {t : ℕ × ℕ × ℕ | 1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧ t.1 ≤ t.2.1 ∧ Nat.Coprime t.1 t.2.1 ∧
          (∃ u f : ℕ, t.1 = u * g ^ f ∧ (u : ℝ) ≤ c * (t.1 : ℝ) ^ μx) ∧
          (∃ u l : ℕ, t.2.1 = u * a ^ l ∧ (u : ℝ) ≤ c * (t.2.1 : ℝ) ^ μy) ∧
          (∃ u k : ℕ, t.2.2 = u * b ^ k ∧ (u : ℝ) ≤ c * (t.2.2 : ℝ) ^ μz)}.Finite := by
  intro a b g ha hb hg hab hag hbg μx μy μz c hμx hμy hμz hc hsum
  let _ := hab
  let S : Set (ℕ × ℕ × ℕ) :=
    {t : ℕ × ℕ × ℕ | 1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧ t.1 ≤ t.2.1 ∧ Nat.Coprime t.1 t.2.1 ∧
      (∃ u f : ℕ, t.1 = u * g ^ f ∧ (u : ℝ) ≤ c * (t.1 : ℝ) ^ μx) ∧
      (∃ u l : ℕ, t.2.1 = u * a ^ l ∧ (u : ℝ) ≤ c * (t.2.1 : ℝ) ^ μy) ∧
      (∃ u k : ℕ, t.2.2 = u * b ^ k ∧ (u : ℝ) ≤ c * (t.2.2 : ℝ) ^ μz)}
  change S.Finite
  by_cases hb1 : b = 1
  · let Z_b : ℕ := Nat.ceil (c ^ (1 / (1 - μz)))
    refine (finite_triples_le_z Z_b).subset ?_
    rintro ⟨x, y, z⟩ ⟨hx, hy, hxyz, -, -, -, -, ⟨u, k, hzu, hu⟩⟩
    simp only at hx hy hxyz hzu hu
    have hz1 : 1 ≤ z := by omega
    have hzu' : z = u := by simpa [hb1] using hzu
    have hz_le_c : (z : ℝ) ≤ c * (z : ℝ) ^ μz := by
      have huR : (z : ℝ) = (u : ℝ) := by exact_mod_cast hzu'
      linarith [hu, huR]
    have hz_le : (z : ℝ) ≤ c ^ (1 / (1 - μz)) := nat_le_of_le_mul_rpow hz1 hc (by linarith) hz_le_c
    exact ⟨hxyz, by exact_mod_cast hz_le.trans (Nat.le_ceil _)⟩
  · by_cases ha1 : a = 1
    · let Z_a : ℕ := 2 * Nat.ceil (c ^ (1 / (1 - μy)))
      refine (finite_triples_le_z Z_a).subset ?_
      rintro ⟨x, y, z⟩ ⟨-, hy, hxyz, hxy, -, -, ⟨u, l, hyu, hu⟩, -⟩
      simp only at hy hxyz hxy hyu hu
      have hyu' : y = u := by simpa [ha1] using hyu
      have hy_le_c : (y : ℝ) ≤ c * (y : ℝ) ^ μy := by
        have huR : (y : ℝ) = (u : ℝ) := by exact_mod_cast hyu'
        linarith [hu, huR]
      have hy_le : (y : ℝ) ≤ c ^ (1 / (1 - μy)) := nat_le_of_le_mul_rpow hy hc (by linarith) hy_le_c
      have hy_nat : y ≤ Nat.ceil (c ^ (1 / (1 - μy))) := by exact_mod_cast hy_le.trans (Nat.le_ceil _)
      show x + y = z ∧ z ≤ Z_a
      exact ⟨hxyz, by omega⟩
    · have ha2 : 2 ≤ a := by omega
      have hb2 : 2 ≤ b := by omega
      let σ : ℝ := 1 - (μx + μy + μz)
      let δ : ℝ := σ / 4
      have hσ_pos : 0 < σ := by dsimp [σ]; linarith
      have hδ_pos : 0 < δ := by dsimp [δ]; linarith
      let S_small : Set (ℕ × ℕ × ℕ) := {t ∈ S | (t.1 : ℝ) ≤ (t.2.2 : ℝ) ^ δ}
      let S_large : Set (ℕ × ℕ × ℕ) := {t ∈ S | (t.2.2 : ℝ) ^ δ < (t.1 : ℝ)}
      have hS_sub : S ⊆ S_small ∪ S_large := by
        intro t ht
        rcases le_or_gt (t.1 : ℝ) ((t.2.2 : ℝ) ^ δ) with hle | hgt
        · exact Or.inl ⟨ht, hle⟩
        · exact Or.inr ⟨ht, hgt⟩
      have hsmall_fin : S_small.Finite := by
        have hfin := three_term_small_first_term_finite a b ha hb μy μz c δ hμy (by linarith)
          hμz (by linarith) hc hδ_pos (by dsimp [δ, σ]; linarith)
        refine hfin.subset ?_
        rintro t ⟨⟨hx, hy, hxyz, _, hcop, _, h_y, h_z⟩, hsmall⟩
        exact ⟨hx, hy, hxyz, hcop, hsmall, h_y, h_z⟩
      have hlarge_fin : S_large.Finite := by
        by_cases hg1 : g = 1
        · let Z_g : ℕ := Nat.ceil ((c ^ (1 / (1 - μx))) ^ (1 / δ))
          refine (finite_triples_le_z Z_g).subset ?_
          rintro ⟨x, y, z⟩ ⟨⟨hx, hy, hxyz, -, -, ⟨u, f, hxu, hu⟩, -, -⟩, hgt⟩
          simp only at hx hy hxyz hxu hu hgt
          have hz1 : 1 ≤ z := by omega
          have hxu' : x = u := by simpa [hg1] using hxu
          have hx_le_c : (x : ℝ) ≤ c * (x : ℝ) ^ μx := by
            have huR : (x : ℝ) = (u : ℝ) := by exact_mod_cast hxu'
            linarith [hu, huR]
          have hx_le : (x : ℝ) ≤ c ^ (1 / (1 - μx)) := nat_le_of_le_mul_rpow hx hc (by linarith) hx_le_c
          have hz_rpow_le : (z : ℝ) ^ δ ≤ c ^ (1 / (1 - μx)) := hgt.le.trans hx_le
          have hz_le : (z : ℝ) ≤ (c ^ (1 / (1 - μx))) ^ (1 / δ) := by
            have hz_pos : (0 : ℝ) ≤ (z : ℝ) := Nat.cast_nonneg _
            have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hz_pos _) hz_rpow_le (by positivity : 0 ≤ 1 / δ)
            rwa [← Real.rpow_mul hz_pos, mul_one_div_cancel hδ_pos.ne', Real.rpow_one] at h1
          exact ⟨hxyz, by exact_mod_cast hz_le.trans (Nat.le_ceil _)⟩
        · have hg2 : 2 ≤ g := by omega
          let N : ℕ := Nat.ceil (1 / δ)
          let Bin : ℕ → Set (ℕ × ℕ × ℕ) := fun j =>
            {t : ℕ × ℕ × ℕ |
              1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧ t.1 ≤ t.2.1 ∧ Nat.Coprime t.1 t.2.1 ∧
              (t.2.2 : ℝ) ^ ((j : ℝ) * δ) ≤ (t.1 : ℝ) ∧
              (t.1 : ℝ) ≤ (t.2.2 : ℝ) ^ ((j : ℝ) * δ + δ) ∧
              (∃ u f : ℕ, t.1 = u * g ^ f ∧ (u : ℝ) ≤ c * (t.1 : ℝ) ^ μx) ∧
              (∃ u l : ℕ, t.2.1 = u * a ^ l ∧ (u : ℝ) ≤ c * (t.2.1 : ℝ) ^ μy) ∧
              (∃ u k : ℕ, t.2.2 = u * b ^ k ∧ (u : ℝ) ≤ c * (t.2.2 : ℝ) ^ μz)}
          have hbin_fin : ∀ j ∈ Finset.range N, (Bin j).Finite := fun j hj => by
            have hj_lt : (j : ℝ) < 1 / δ := Nat.lt_ceil.mp (Finset.mem_range.mp hj)
            have hjδ_le : (j : ℝ) * δ ≤ 1 := ((lt_div_iff₀ hδ_pos).mp hj_lt).le
            exact ridout_three_term_bin_finite a b g ha2 hb2 hg2 hag hbg μx μy μz c ((j : ℝ) * δ)
              hμx hμy hμz hc hsum (mul_nonneg (Nat.cast_nonneg _) hδ_pos.le) hjδ_le
          have hcover : S_large ⊆ ⋃ j ∈ Finset.range N, Bin j := by
            rintro ⟨x, y, z⟩ ⟨⟨hx, hy, hxyz, hxy, hcop, h_x, h_y, h_z⟩, _⟩
            simp only at hx hy hxyz hxy hcop h_x h_y h_z
            have hz2 : 2 ≤ z := by omega
            have hz_gt1 : (1 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 1 < z)
            have hz_pos : (0 : ℝ) < (z : ℝ) := by linarith
            have hx_ge1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
            have hx_pos : (0 : ℝ) < (x : ℝ) := by linarith
            have hx_lt_z : (x : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : x < z)
            have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos hz_gt1
            have hlogx_nonneg : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg hx_ge1
            have hlogx_lt_z : Real.log (x : ℝ) < Real.log (z : ℝ) := Real.log_lt_log hx_pos hx_lt_z
            let τ : ℝ := Real.log (x : ℝ) / Real.log (z : ℝ)
            have hτ_nonneg : 0 ≤ τ := div_nonneg hlogx_nonneg hlogz_pos.le
            have hτ_lt1 : τ < 1 := (div_lt_one hlogz_pos).mpr hlogx_lt_z
            let j : ℕ := Nat.floor (τ / δ)
            have hj_lt_N : j < N := by
              rw [Nat.lt_ceil]
              have h1 : (j : ℝ) ≤ τ / δ := Nat.floor_le (div_nonneg hτ_nonneg hδ_pos.le)
              have h2 : τ / δ < 1 / δ := div_lt_div_of_pos_right hτ_lt1 hδ_pos
              exact h1.trans_lt h2
            have hj_lo : (j : ℝ) * δ ≤ τ := (le_div_iff₀ hδ_pos).mp (Nat.floor_le (div_nonneg hτ_nonneg hδ_pos.le))
            have hj_hi : τ ≤ (j : ℝ) * δ + δ := by
              have hlt : τ / δ < (j : ℝ) + 1 := Nat.lt_floor_add_one _
              have hmul := (div_lt_iff₀ hδ_pos).mp hlt
              linarith
            have hlo_rpow : (z : ℝ) ^ ((j : ℝ) * δ) ≤ (x : ℝ) := by
              rw [Real.rpow_def_of_pos hz_pos, ← Real.exp_log hx_pos]
              refine Real.exp_le_exp.mpr ?_
              have hmul := (le_div_iff₀ hlogz_pos).mp hj_lo
              linarith
            have hhi_rpow : (x : ℝ) ≤ (z : ℝ) ^ ((j : ℝ) * δ + δ) := by
              rw [Real.rpow_def_of_pos hz_pos, ← Real.exp_log hx_pos]
              refine Real.exp_le_exp.mpr ?_
              have hmul := (div_le_iff₀ hlogz_pos).mp hj_hi
              linarith
            exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj_lt_N,
              ⟨hx, hy, hxyz, hxy, hcop, hlo_rpow, hhi_rpow, h_x, h_y, h_z⟩⟩
          exact ((Finset.finite_toSet _).biUnion hbin_fin).subset hcover
      exact (hsmall_fin.union hlarge_fin).subset hS_sub

/-- Unordered three-term Ridout core theorem: finiteness of coprime triples `(x, y, z)` with
`x + y = z` and `g, a, b`-power factors with free exponents `μx + μy + μz < 1`. -/
theorem ridout_three_term_core :
    ∀ (a b g : ℕ), 1 ≤ a → 1 ≤ b → 1 ≤ g → Nat.Coprime a b → Nat.Coprime a g → Nat.Coprime b g →
      ∀ (μx μy μz c : ℝ), 0 ≤ μx → 0 ≤ μy → 0 ≤ μz → 1 ≤ c → μx + μy + μz < 1 →
        {t : ℕ × ℕ × ℕ | 1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧ Nat.Coprime t.1 t.2.1 ∧
          (∃ u f : ℕ, t.1 = u * g ^ f ∧ (u : ℝ) ≤ c * (t.1 : ℝ) ^ μx) ∧
          (∃ u l : ℕ, t.2.1 = u * a ^ l ∧ (u : ℝ) ≤ c * (t.2.1 : ℝ) ^ μy) ∧
          (∃ u k : ℕ, t.2.2 = u * b ^ k ∧ (u : ℝ) ≤ c * (t.2.2 : ℝ) ^ μz)}.Finite := by
  intro a b g ha hb hg hab hag hbg μx μy μz c hμx hμy hμz hc hsum
  let S : Set (ℕ × ℕ × ℕ) :=
    {t : ℕ × ℕ × ℕ | 1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧ Nat.Coprime t.1 t.2.1 ∧
      (∃ u f : ℕ, t.1 = u * g ^ f ∧ (u : ℝ) ≤ c * (t.1 : ℝ) ^ μx) ∧
      (∃ u l : ℕ, t.2.1 = u * a ^ l ∧ (u : ℝ) ≤ c * (t.2.1 : ℝ) ^ μy) ∧
      (∃ u k : ℕ, t.2.2 = u * b ^ k ∧ (u : ℝ) ≤ c * (t.2.2 : ℝ) ^ μz)}
  change S.Finite
  let S₁ : Set (ℕ × ℕ × ℕ) := {t ∈ S | t.1 ≤ t.2.1}
  let S₂ : Set (ℕ × ℕ × ℕ) := {t ∈ S | t.2.1 ≤ t.1}
  have hS_sub : S ⊆ S₁ ∪ S₂ := by
    intro t ht
    rcases le_total t.1 t.2.1 with hle | hge
    · exact Or.inl ⟨ht, hle⟩
    · exact Or.inr ⟨ht, hge⟩
  have hS₁_fin : S₁.Finite := by
    have hfin := ridout_three_term_ordered a b g ha hb hg hab hag hbg μx μy μz c hμx hμy hμz hc hsum
    refine hfin.subset ?_
    rintro t ⟨⟨hx, hy, hxyz, hcop, h_x, h_y, h_z⟩, hxy⟩
    exact ⟨hx, hy, hxyz, hxy, hcop, h_x, h_y, h_z⟩
  have hS₂_fin : S₂.Finite := by
    have hfin := ridout_three_term_ordered g b a hg hb ha hbg.symm hag.symm hab.symm
      μy μx μz c hμy hμx hμz hc (by linarith)
    refine Set.Finite.of_finite_image (f := fun t : ℕ × ℕ × ℕ => (t.2.1, t.1, t.2.2))
      (hfin.subset ?_) ?_
    · rintro _ ⟨⟨x, y, z⟩, ⟨⟨hx, hy, hxyz, hcop, h_x, h_y, h_z⟩, hyx⟩, rfl⟩
      have hx' : 1 ≤ x := hx
      have hy' : 1 ≤ y := hy
      have hxyz' : x + y = z := hxyz
      have hyx' : y ≤ x := hyx
      have hcop' : Nat.Coprime x y := hcop
      exact ⟨hy', hx', show y + x = z by omega, hyx', hcop'.symm, h_y, h_x, h_z⟩
    · rintro ⟨x, y, z⟩ - ⟨x', y', z'⟩ - h
      simp only [Prod.mk.injEq] at h
      obtain ⟨hy, hx, hz⟩ := h
      rw [hx, hy, hz]
  exact (hS₁_fin.union hS₂_fin).subset hS_sub

end PiTower.Staging.W23B1RidoutThreeTermCore
