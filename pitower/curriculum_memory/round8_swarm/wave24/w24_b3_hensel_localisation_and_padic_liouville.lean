import Mathlib.Algebra.Polynomial.Identities
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.FieldTheory.Separable
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integral
import PiTower.Verified.Round8ThueEquationFiniteness

/-
# Hensel Root Localisation and `ℓ`-adic Liouville Bound for Thue Forms

This module formalizes the `ℓ`-adic Hensel root localization and Liouville-type divisibility
bounds for homogeneous binary forms `thueEval F x y`:
1. `padic_liouville_divisibility_bound`: if `F : ℤ[X]` is irreducible over `ℚ` of degree `≥ 2`
   and `ℓ ≥ 2`, then `(ℓ : ℝ) ^ k ≤ C * (max |x| |y|) ^ F.natDegree` whenever
   `(x ≠ 0 ∨ y ≠ 0)` and `(ℓ : ℤ) ^ k ∣ thueEval F x y`.
2. `exists_padic_root_near_of_pow_dvd_thueEval`: for prime `ℓ`, irreducible `F` over `ℚ`, and
   `ℓ ∤ y`, sufficient divisibility `ℓ ^ (k + c) ∣ thueEval F x y` yields a root `θ : ℤ_[ℓ]`
   of `F` satisfying `‖(x : ℤ_[ℓ]) - θ * (y : ℤ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (-k)`.
3. `exists_common_padic_root_of_infinite`: infinite-set pigeonhole over the finite root set of
   `F` in `ℤ_[ℓ]` extracts an infinite subset localized near a single common root `θ`.
4. `o3_hensel_localisation_needs_loss`: O3 control showing that the additive valuation loss `c`
   cannot be dropped in general (`X ^ 2 + 1` at `ℓ = 2`, `(x, y, k) = (1, 1, 1)`).
-/

namespace PiTower.Staging.W24B3HenselLocalisationAndPadicLiouville

noncomputable section

open Polynomial
open PiTower.Round8ThueEquationFiniteness (thueEval)

/- ## Section 1: `ℓ`-adic Liouville Divisibility Bound -/

/-- For an irreducible polynomial `F : ℤ[X]` over `ℚ` of degree at least `2` and any integer base
`ℓ ≥ 2`, any integer-power divisor `ℓ ^ k ∣ thueEval F x y` at a nonzero integer pair `(x, y)`
is bounded by `C * (max |x| |y|) ^ F.natDegree`. -/
theorem padic_liouville_divisibility_bound :
    ∀ F : Polynomial ℤ, Irreducible (F.map (Int.castRingHom ℚ)) → 2 ≤ F.natDegree → ∀ ℓ : ℕ, 2 ≤ ℓ →
      ∃ C : ℝ, 0 < C ∧ ∀ (x y : ℤ) (k : ℕ), (x ≠ 0 ∨ y ≠ 0) → (ℓ : ℤ) ^ k ∣ thueEval F x y →
        (ℓ : ℝ) ^ k ≤ C * (max |(x : ℝ)| |(y : ℝ)|) ^ F.natDegree := by
  intro F hF_irr hd ℓ _
  let S : ℝ := ∑ i ∈ Finset.range (F.natDegree + 1), |(F.coeff i : ℝ)|
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨S + 1, by linarith, fun x y k hxy hdvd => ?_⟩
  have hne : thueEval F x y ≠ 0 := by
    intro h0
    have hmem : (x, y) ∈ {p : ℤ × ℤ | thueEval F p.1 p.2 = 0} := h0
    rw [PiTower.Round8ThueEquationFiniteness.thue_equation_zero_eq_singleton F hF_irr hd,
      Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hxy with hx | hy
    · exact hx hmem.1
    · exact hy hmem.2
  have hpow_le_abs : (ℓ : ℝ) ^ k ≤ |((thueEval F x y : ℤ) : ℝ)| := by
    rcases hdvd with ⟨m, hm⟩
    have hm_ne : m ≠ 0 := by
      intro hm0
      rw [hm0, mul_zero] at hm
      exact hne hm
    have hm_ge1 : (1 : ℝ) ≤ |(m : ℝ)| := by
      exact_mod_cast Int.one_le_abs hm_ne
    have hcast : ((thueEval F x y : ℤ) : ℝ) = (ℓ : ℝ) ^ k * (m : ℝ) := by
      exact_mod_cast hm
    rw [hcast, abs_mul, abs_pow, Nat.abs_cast]
    calc
      (ℓ : ℝ) ^ k = (ℓ : ℝ) ^ k * 1 := (mul_one _).symm
      _ ≤ (ℓ : ℝ) ^ k * |(m : ℝ)| := mul_le_mul_of_nonneg_left hm_ge1 (by positivity)
  let M : ℝ := max |(x : ℝ)| |(y : ℝ)|
  have hxM : |(x : ℝ)| ≤ M := le_max_left _ _
  have hyM : |(y : ℝ)| ≤ M := le_max_right _ _
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) hxM
  have habs_le_S : |((thueEval F x y : ℤ) : ℝ)| ≤ S * M ^ F.natDegree := by
    dsimp [thueEval]
    push_cast
    calc
      |∑ i ∈ Finset.range (F.natDegree + 1),
          (F.coeff i : ℝ) * (x : ℝ) ^ i * (y : ℝ) ^ (F.natDegree - i)|
          ≤ ∑ i ∈ Finset.range (F.natDegree + 1),
              |(F.coeff i : ℝ) * (x : ℝ) ^ i * (y : ℝ) ^ (F.natDegree - i)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (F.natDegree + 1), |(F.coeff i : ℝ)| * M ^ F.natDegree := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi_le : i ≤ F.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [abs_mul, abs_mul, abs_pow, abs_pow]
          have hpow : |(x : ℝ)| ^ i * |(y : ℝ)| ^ (F.natDegree - i) ≤ M ^ F.natDegree := by
            calc
              |(x : ℝ)| ^ i * |(y : ℝ)| ^ (F.natDegree - i)
                  ≤ M ^ i * M ^ (F.natDegree - i) :=
                    mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hxM i)
                      (pow_le_pow_left₀ (abs_nonneg _) hyM (F.natDegree - i))
                      (pow_nonneg (abs_nonneg _) _) (pow_nonneg hM_nonneg _)
              _ = M ^ (i + (F.natDegree - i)) := (pow_add M i (F.natDegree - i)).symm
              _ = M ^ F.natDegree := by rw [Nat.add_sub_cancel' hi_le]
          calc
            |(F.coeff i : ℝ)| * |(x : ℝ)| ^ i * |(y : ℝ)| ^ (F.natDegree - i)
                = |(F.coeff i : ℝ)| * (|(x : ℝ)| ^ i * |(y : ℝ)| ^ (F.natDegree - i)) := by ring
            _ ≤ |(F.coeff i : ℝ)| * M ^ F.natDegree :=
                mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
      _ = S * M ^ F.natDegree := by rw [← Finset.sum_mul]
  have hS_le : S * M ^ F.natDegree ≤ (S + 1) * M ^ F.natDegree :=
    mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hM_nonneg _)
  exact hpow_le_abs.trans (habs_le_S.trans hS_le)

/- ## Section 2: Bezout Identity, Homogeneous Evaluation, and Hensel Localisation -/

private lemma exists_int_bezout_derivative (F : Polynomial ℤ)
    (hF_irr : Irreducible (F.map (Int.castRingHom ℚ))) :
    ∃ (U V : Polynomial ℤ) (D : ℤ), D ≠ 0 ∧ U * F + V * F.derivative = Polynomial.C D := by
  have hsep : (F.map (Int.castRingHom ℚ)).Separable := hF_irr.separable
  rcases (Polynomial.separable_def' (F.map (Int.castRingHom ℚ))).mp hsep with ⟨a, b, hab⟩
  obtain ⟨ca, hca_mem, hca⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) a
  obtain ⟨cb, hcb_mem, hcb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) b
  have hca_ne : ca ≠ 0 := nonZeroDivisors.ne_zero hca_mem
  have hcb_ne : cb ≠ 0 := nonZeroDivisors.ne_zero hcb_mem
  let a' : Polynomial ℤ := IsLocalization.integerNormalization (nonZeroDivisors ℤ) a
  let b' : Polynomial ℤ := IsLocalization.integerNormalization (nonZeroDivisors ℤ) b
  refine ⟨Polynomial.C cb * a', Polynomial.C ca * b', ca * cb, mul_ne_zero hca_ne hcb_ne, ?_⟩
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  have hmap_a : a'.map (Int.castRingHom ℚ) = Polynomial.C (ca : ℚ) * a := by
    change a'.map (algebraMap ℤ ℚ) = Polynomial.C (ca : ℚ) * a
    rw [hca, Algebra.smul_def, eq_intCast]
    ext i
    simp
  have hmap_b : b'.map (Int.castRingHom ℚ) = Polynomial.C (cb : ℚ) * b := by
    change b'.map (algebraMap ℤ ℚ) = Polynomial.C (cb : ℚ) * b
    rw [hcb, Algebra.smul_def, eq_intCast]
    ext i
    simp
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_C,
    ← Polynomial.derivative_map, hmap_a, hmap_b]
  have hmul : Polynomial.C ((ca : ℚ) * (cb : ℚ)) *
      (a * F.map (Int.castRingHom ℚ) + b * (F.map (Int.castRingHom ℚ)).derivative) =
      Polynomial.C ((ca : ℚ) * (cb : ℚ)) * 1 := by
    rw [hab]
  rw [mul_one] at hmul
  simp only [eq_intCast]
  calc
    Polynomial.C (cb : ℚ) * (Polynomial.C (ca : ℚ) * a) * F.map (Int.castRingHom ℚ) +
        Polynomial.C (ca : ℚ) * (Polynomial.C (cb : ℚ) * b) * (F.map (Int.castRingHom ℚ)).derivative
        = Polynomial.C ((ca : ℚ) * (cb : ℚ)) *
            (a * F.map (Int.castRingHom ℚ) + b * (F.map (Int.castRingHom ℚ)).derivative) := by
          simp only [Polynomial.C_mul]
          ring
    _ = Polynomial.C ((ca : ℚ) * (cb : ℚ)) := hmul
    _ = Polynomial.C ((ca * cb : ℤ) : ℚ) := by push_cast; rfl

private lemma pow_mul_aeval_eq_thueEval {ℓ : ℕ} [Fact ℓ.Prime] (F : Polynomial ℤ) (x y : ℤ)
    (a : ℤ_[ℓ]) (ha : a * (y : ℤ_[ℓ]) = (x : ℤ_[ℓ])) :
    (y : ℤ_[ℓ]) ^ F.natDegree * Polynomial.aeval a F = (thueEval F x y : ℤ_[ℓ]) := by
  rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
  dsimp [thueEval]
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ F.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : (y : ℤ_[ℓ]) ^ F.natDegree = (y : ℤ_[ℓ]) ^ i * (y : ℤ_[ℓ]) ^ (F.natDegree - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hi_le]
  have hax : a ^ i * (y : ℤ_[ℓ]) ^ i = (x : ℤ_[ℓ]) ^ i := by
    rw [← mul_pow, ha]
  calc
    (y : ℤ_[ℓ]) ^ F.natDegree * ((algebraMap ℤ ℤ_[ℓ]) (F.coeff i) * a ^ i)
        = (F.coeff i : ℤ_[ℓ]) * (a ^ i * (y : ℤ_[ℓ]) ^ i) * (y : ℤ_[ℓ]) ^ (F.natDegree - i) := by
          rw [hpow]
          simp only [eq_intCast]
          ring
    _ = (F.coeff i : ℤ_[ℓ]) * (x : ℤ_[ℓ]) ^ i * (y : ℤ_[ℓ]) ^ (F.natDegree - i) := by rw [hax]

private lemma padic_norm_aeval_eq_deriv_mul_dist {ℓ : ℕ} [Fact ℓ.Prime] (F : Polynomial ℤ)
    (a θ : ℤ_[ℓ]) (hθ : Polynomial.aeval θ F = 0)
    (hdist : ‖θ - a‖ < ‖Polynomial.aeval a F.derivative‖) :
    ‖Polynomial.aeval a F‖ = ‖Polynomial.aeval a F.derivative‖ * ‖θ - a‖ := by
  obtain ⟨q, hq⟩ := (F.map (algebraMap ℤ ℤ_[ℓ])).binomExpansion a (θ - a)
  simp only [Polynomial.eval_map_algebraMap, Polynomial.derivative_map] at hq
  have hadd : a + (θ - a) = θ := add_sub_cancel a θ
  rw [hadd, hθ] at hq
  have hfa : Polynomial.aeval a F = -(Polynomial.aeval a F.derivative + q * (θ - a)) * (θ - a) := by
    linear_combination -hq
  have hq_lt : ‖q * (θ - a)‖ < ‖Polynomial.aeval a F.derivative‖ := by
    calc
      ‖q * (θ - a)‖ = ‖q‖ * ‖θ - a‖ := norm_mul q (θ - a)
      _ ≤ 1 * ‖θ - a‖ := mul_le_mul_of_nonneg_right (PadicInt.norm_le_one q) (norm_nonneg _)
      _ = ‖θ - a‖ := one_mul _
      _ < ‖Polynomial.aeval a F.derivative‖ := hdist
  have hsum_norm : ‖Polynomial.aeval a F.derivative + q * (θ - a)‖ =
      ‖Polynomial.aeval a F.derivative‖ := by
    rw [PadicInt.norm_add_eq_max_of_ne (ne_of_gt hq_lt), max_eq_left (le_of_lt hq_lt)]
  rw [hfa, norm_mul, norm_neg, hsum_norm]

/-- Hensel root localization for homogeneous polynomial evaluations: if `F : ℤ[X]` is irreducible
over `ℚ`, there exists a fixed valuation loss constant `c : ℕ` such that whenever `ℓ ∤ y` and
`ℓ ^ (k + c) ∣ thueEval F x y`, there is an `ℓ`-adic integer root `θ : ℤ_[ℓ]` of `F` with
`‖(x : ℤ_[ℓ]) - θ * (y : ℤ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (-(k : ℤ))`. -/
theorem exists_padic_root_near_of_pow_dvd_thueEval :
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (F : Polynomial ℤ), Irreducible (F.map (Int.castRingHom ℚ)) →
      ∃ c : ℕ, ∀ (x y : ℤ) (k : ℕ), ¬ ((ℓ : ℤ) ∣ y) → (ℓ : ℤ) ^ (k + c) ∣ thueEval F x y →
        ∃ θ : ℤ_[ℓ], Polynomial.aeval θ F = 0 ∧ ‖(x : ℤ_[ℓ]) - θ * (y : ℤ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (-(k : ℤ)) := by
  intro ℓ hℓ F hF_irr
  obtain ⟨U, V, D, hD, hbez⟩ := exists_int_bezout_derivative F hF_irr
  let v : ℕ := (D : ℤ_[ℓ]).valuation
  let c : ℕ := 2 * v + 1
  refine ⟨c, fun x y k hy hdvd => ?_⟩
  have hD_cast : (D : ℤ_[ℓ]) ≠ 0 := Int.cast_ne_zero.mpr hD
  have hD_norm : ‖(D : ℤ_[ℓ])‖ = (ℓ : ℝ) ^ (-(v : ℤ)) :=
    PadicInt.norm_eq_zpow_neg_valuation hD_cast
  have hy_norm : ‖(y : ℤ_[ℓ])‖ = 1 := by
    refine le_antisymm (PadicInt.norm_le_one _) ?_
    by_contra hlt
    rw [not_le, PadicInt.norm_intCast_lt_one_iff] at hlt
    exact hy hlt
  let a : ℤ_[ℓ] := (x : ℤ_[ℓ]) * (y : ℤ_[ℓ]).inv
  have ha : a * (y : ℤ_[ℓ]) = (x : ℤ_[ℓ]) := by
    dsimp [a]
    rw [mul_assoc, PadicInt.inv_mul hy_norm, mul_one]
  have heval : (y : ℤ_[ℓ]) ^ F.natDegree * Polynomial.aeval a F = (thueEval F x y : ℤ_[ℓ]) :=
    pow_mul_aeval_eq_thueEval F x y a ha
  have hfa_norm : ‖Polynomial.aeval a F‖ ≤ (ℓ : ℝ) ^ (-((k + c : ℕ) : ℤ)) := by
    have hnorm_eq : ‖Polynomial.aeval a F‖ = ‖(thueEval F x y : ℤ_[ℓ])‖ := by
      have h1 := congrArg norm heval
      rw [norm_mul, norm_pow, hy_norm, one_pow, one_mul] at h1
      exact h1
    rw [hnorm_eq, PadicInt.norm_int_le_pow_iff_dvd]
    simpa [Nat.cast_pow] using hdvd
  have hℓ_gt1 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ.out.one_lt
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by linarith
  have hbez_a : Polynomial.aeval a U * Polynomial.aeval a F +
      Polynomial.aeval a V * Polynomial.aeval a F.derivative = (D : ℤ_[ℓ]) := by
    have h1 := congrArg (Polynomial.aeval a) hbez
    rw [map_add, map_mul, map_mul, Polynomial.aeval_C, eq_intCast] at h1
    exact h1
  have hUF_lt : ‖Polynomial.aeval a U * Polynomial.aeval a F‖ < ‖(D : ℤ_[ℓ])‖ := by
    have hle1 : ‖Polynomial.aeval a U * Polynomial.aeval a F‖ ≤ ‖Polynomial.aeval a F‖ := by
      rw [norm_mul]
      calc
        ‖Polynomial.aeval a U‖ * ‖Polynomial.aeval a F‖ ≤ 1 * ‖Polynomial.aeval a F‖ :=
          mul_le_mul_of_nonneg_right (PadicInt.norm_le_one _) (norm_nonneg _)
        _ = ‖Polynomial.aeval a F‖ := one_mul _
    have hlt_pow : (ℓ : ℝ) ^ (-((k + c : ℕ) : ℤ)) < (ℓ : ℝ) ^ (-(v : ℤ)) := by
      rw [zpow_lt_zpow_iff_right₀ hℓ_gt1]
      dsimp [c]
      omega
    exact hle1.trans_lt (hfa_norm.trans_lt (hlt_pow.trans_eq hD_norm.symm))
  have hVF'_eq : ‖Polynomial.aeval a V * Polynomial.aeval a F.derivative‖ = ‖(D : ℤ_[ℓ])‖ := by
    have htri : ‖(D : ℤ_[ℓ])‖ ≤
        max ‖Polynomial.aeval a U * Polynomial.aeval a F‖
          ‖Polynomial.aeval a V * Polynomial.aeval a F.derivative‖ := by
      rw [← hbez_a]
      exact PadicInt.nonarchimedean _ _
    have hle : ‖(D : ℤ_[ℓ])‖ ≤ ‖Polynomial.aeval a V * Polynomial.aeval a F.derivative‖ :=
      (le_max_iff.mp htri).resolve_left (not_le_of_gt hUF_lt)
    have hsum : Polynomial.aeval a V * Polynomial.aeval a F.derivative =
        (D : ℤ_[ℓ]) + -(Polynomial.aeval a U * Polynomial.aeval a F) := by
      linear_combination hbez_a
    have hle2 : ‖Polynomial.aeval a V * Polynomial.aeval a F.derivative‖ ≤ ‖(D : ℤ_[ℓ])‖ := by
      rw [hsum]
      exact (PadicInt.nonarchimedean _ _).trans (max_le le_rfl (by simpa using hUF_lt.le))
    exact le_antisymm hle2 hle
  have hF'_ge : (ℓ : ℝ) ^ (-(v : ℤ)) ≤ ‖Polynomial.aeval a F.derivative‖ := by
    rw [← hD_norm, ← hVF'_eq, norm_mul]
    calc
      ‖Polynomial.aeval a V‖ * ‖Polynomial.aeval a F.derivative‖
          ≤ 1 * ‖Polynomial.aeval a F.derivative‖ :=
            mul_le_mul_of_nonneg_right (PadicInt.norm_le_one _) (norm_nonneg _)
      _ = ‖Polynomial.aeval a F.derivative‖ := one_mul _
  have hhensel_cond : ‖Polynomial.aeval a F‖ < ‖Polynomial.aeval a F.derivative‖ ^ 2 := by
    have hsq : ((ℓ : ℝ) ^ (-(v : ℤ))) ^ 2 ≤ ‖Polynomial.aeval a F.derivative‖ ^ 2 :=
      pow_le_pow_left₀ (zpow_nonneg hℓ_pos.le _) hF'_ge 2
    have hpow_lt : (ℓ : ℝ) ^ (-((k + c : ℕ) : ℤ)) < ((ℓ : ℝ) ^ (-(v : ℤ))) ^ 2 := by
      rw [← zpow_natCast, ← zpow_mul, zpow_lt_zpow_iff_right₀ hℓ_gt1]
      dsimp [c]
      omega
    exact hfa_norm.trans_lt (hpow_lt.trans_le hsq)
  obtain ⟨θ, hθ_root, hθ_dist, _, _⟩ := hensels_lemma hhensel_cond
  refine ⟨θ, hθ_root, ?_⟩
  have hdist_eq : ‖Polynomial.aeval a F‖ = ‖Polynomial.aeval a F.derivative‖ * ‖θ - a‖ :=
    padic_norm_aeval_eq_deriv_mul_dist F a θ hθ_root hθ_dist
  have hθa_le : ‖θ - a‖ ≤ (ℓ : ℝ) ^ (-(k : ℤ)) := by
    have hmul_le : (ℓ : ℝ) ^ (-(v : ℤ)) * ‖θ - a‖ ≤ (ℓ : ℝ) ^ (-(v : ℤ)) * (ℓ : ℝ) ^ (-(k : ℤ)) := by
      calc
        (ℓ : ℝ) ^ (-(v : ℤ)) * ‖θ - a‖
            ≤ ‖Polynomial.aeval a F.derivative‖ * ‖θ - a‖ :=
              mul_le_mul_of_nonneg_right hF'_ge (norm_nonneg _)
        _ = ‖Polynomial.aeval a F‖ := hdist_eq.symm
        _ ≤ (ℓ : ℝ) ^ (-((k + c : ℕ) : ℤ)) := hfa_norm
        _ ≤ (ℓ : ℝ) ^ (-(v : ℤ) + -(k : ℤ)) := by
            rw [zpow_le_zpow_iff_right₀ hℓ_gt1]
            dsimp [c]
            omega
        _ = (ℓ : ℝ) ^ (-(v : ℤ)) * (ℓ : ℝ) ^ (-(k : ℤ)) := zpow_add₀ hℓ_pos.ne' _ _
    exact (mul_le_mul_iff_right₀ (zpow_pos hℓ_pos _)).mp hmul_le
  have hsub_eq : (x : ℤ_[ℓ]) - θ * (y : ℤ_[ℓ]) = (a - θ) * (y : ℤ_[ℓ]) := by
    rw [sub_mul, ha]
  rw [hsub_eq, norm_mul, hy_norm, mul_one, norm_sub_rev]
  exact hθa_le

/- ## Section 3: Infinite-Set Pigeonhole over `ℤ_[ℓ]` Roots -/

/-- Infinite-set pigeonhole for `ℓ`-adic Hensel root localization: any infinite set
`T ⊆ ℤ × ℤ × ℕ` of triples `(x, y, k)` with `ℓ ∤ y` and `ℓ ^ (k + c) ∣ thueEval F x y` has an
infinite subset localized near a single common root `θ : ℤ_[ℓ]` of `F`. -/
theorem exists_common_padic_root_of_infinite :
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (F : Polynomial ℤ), Irreducible (F.map (Int.castRingHom ℚ)) →
      ∃ c : ℕ, ∀ T : Set (ℤ × ℤ × ℕ), T.Infinite →
        (∀ s ∈ T, ¬ ((ℓ : ℤ) ∣ s.2.1) ∧ (ℓ : ℤ) ^ (s.2.2 + c) ∣ thueEval F s.1 s.2.1) →
        ∃ θ : ℤ_[ℓ], Polynomial.aeval θ F = 0 ∧
          {s : ℤ × ℤ × ℕ | s ∈ T ∧ ‖(s.1 : ℤ_[ℓ]) - θ * (s.2.1 : ℤ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (-(s.2.2 : ℤ))}.Infinite := by
  intro ℓ hℓ F hF_irr
  classical
  obtain ⟨c, hc⟩ := exists_padic_root_near_of_pow_dvd_thueEval ℓ F hF_irr
  refine ⟨c, fun T hT_inf hT_cond => ?_⟩
  let Fpadic : Polynomial ℤ_[ℓ] := F.map (algebraMap ℤ ℤ_[ℓ])
  have hF_ne : F ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hF_irr
    exact hF_irr.ne_zero rfl
  have hFpadic_ne : Fpadic ≠ 0 := by
    intro h0
    have hinj : Function.Injective (algebraMap ℤ ℤ_[ℓ]) := by
      have hcast : algebraMap ℤ ℤ_[ℓ] = Int.castRingHom ℤ_[ℓ] := RingHom.ext_int _ _
      rw [hcast]
      exact Int.cast_injective
    exact hF_ne ((Polynomial.map_eq_zero_iff hinj).mp h0)
  let R : Set ℤ_[ℓ] := {θ : ℤ_[ℓ] | Polynomial.aeval θ F = 0}
  have hR_finite : R.Finite := by
    refine (Fpadic.roots.toFinset.finite_toSet).subset fun θ hθ => ?_
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hFpadic_ne,
      Polynomial.IsRoot.def, Fpadic, Polynomial.eval_map_algebraMap]
    exact hθ
  let S : ℤ_[ℓ] → Set (ℤ × ℤ × ℕ) := fun θ =>
    {s : ℤ × ℤ × ℕ | s ∈ T ∧ ‖(s.1 : ℤ_[ℓ]) - θ * (s.2.1 : ℤ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (-(s.2.2 : ℤ))}
  have hcover : T ⊆ ⋃ θ ∈ R, S θ := by
    intro s hsT
    obtain ⟨hy, hdvd⟩ := hT_cond s hsT
    obtain ⟨θ, hθ_root, hθ_dist⟩ := hc s.1 s.2.1 s.2.2 hy hdvd
    exact Set.mem_biUnion hθ_root ⟨hsT, hθ_dist⟩
  by_contra hno
  push Not at hno
  have hS_fin : ∀ θ ∈ R, (S θ).Finite := hno
  have hT_fin : T.Finite := (hR_finite.biUnion hS_fin).subset hcover
  exact hT_inf hT_fin

/- ## Section 4: O3 Hypothesis-Necessity Control -/

/-- O3 hypothesis-necessity control: without the additive valuation loss `c` in the exponent
`k + c`, `2 ^ k ∣ thueEval (X ^ 2 + 1) x y` with `2 ∤ y` does not force the existence of a root
of `X ^ 2 + 1` in `ℤ_[2]` (witnessed at `x = 1, y = 1, k = 1`). -/
theorem o3_hensel_localisation_needs_loss :
    ¬ (∀ (x y : ℤ) (k : ℕ), ¬ ((2 : ℤ) ∣ y) → (2 : ℤ) ^ k ∣ thueEval (Polynomial.X ^ 2 + 1 : Polynomial ℤ) x y →
      ∃ θ : ℤ_[2], Polynomial.aeval θ (Polynomial.X ^ 2 + 1 : Polynomial ℤ) = 0 ∧
        ‖(x : ℤ_[2]) - θ * (y : ℤ_[2])‖ ≤ (2 : ℝ) ^ (-(k : ℤ))) := by
  intro hall
  have hnot_dvd : ¬ ((2 : ℤ) ∣ 1) := by decide
  have heval_one : thueEval (Polynomial.X ^ 2 + 1 : Polynomial ℤ) 1 1 = 2 := by
    have hdeg : (Polynomial.X ^ 2 + 1 : Polynomial ℤ).natDegree = 2 := by simp
    dsimp [thueEval]
    rw [hdeg, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [Polynomial.coeff_one, Polynomial.coeff_X_pow]
  have hdvd : (2 : ℤ) ^ 1 ∣ thueEval (Polynomial.X ^ 2 + 1 : Polynomial ℤ) 1 1 := by
    rw [heval_one, pow_one]
  obtain ⟨θ, hθ, _⟩ := hall 1 1 1 hnot_dvd hdvd
  have hθ_sq : θ ^ 2 + 1 = 0 := by
    simpa only [map_add, map_pow, Polynomial.aeval_X, map_one] using hθ
  have hmod : (PadicInt.toZModPow 2 θ) ^ 2 + 1 = 0 := by
    have h := congrArg (PadicInt.toZModPow 2) hθ_sq
    simpa only [map_add, map_pow, map_one, map_zero] using h
  have hno_sol : ∀ z : ZMod (2 ^ 2), z ^ 2 + 1 ≠ 0 := by decide
  exact hno_sol (PadicInt.toZModPow 2 θ) hmod

end

end PiTower.Staging.W24B3HenselLocalisationAndPadicLiouville
