import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds

/-
# Wave 38, leaf A6: the growth trick

Strike 8, track A. Pure arithmetic over `ℕ` that replaces the Hilbert-Serre theorem.

`μ(δ) = dim (S/J)_δ` and `κ(δ) = dim (S/I(a))_δ`. The rank bound gives `μ ≤ D κ`, and
multiplication by a form of degree `e` in `I(a) \ J` gives `κ(δ+e) + μ(δ) ≤ μ(δ+e)`. Then
`D μ(δ) ≤ (D-1) μ(δ+e)`, so `D^k μ(0) ≤ (D-1)^k μ(k e)`: geometric growth of ratio `D/(D-1)`,
against `μ(δ) ≤ binom(δ+m, m) ≤ (δ+m)^m`, which is polynomial in `δ`.

Staged only: not promoted, no CI run.
-/

namespace PiTower.Staging.W38A6GrowthTrick

noncomputable section

open Filter Topology

/-- One step of the growth trick: from `μ ≤ D κ` and `κ(δ+e) + μ(δ) ≤ μ(δ+e)` one gets
`D μ(δ) ≤ (D-1) μ(δ+e)`. -/
theorem growth_trick_step (D e : ℕ) (μ κ : ℕ → ℕ) (hle : ∀ δ, μ δ ≤ D * κ δ)
    (hk : ∀ δ, κ (δ + e) + μ δ ≤ μ (δ + e)) (δ : ℕ) : D * μ δ ≤ (D - 1) * μ (δ + e) := by
  rcases D with _ | n
  · simp
  · have h1 := hle (δ + e)
    have h2 := Nat.mul_le_mul_left (n + 1) (hk δ)
    simp only [Nat.add_sub_cancel]
    nlinarith

/-- Iterated growth trick: `D^k μ(0) ≤ (D-1)^k μ(k e)` for every `k`. -/
theorem growth_trick_iter (D e : ℕ) (μ κ : ℕ → ℕ) (hle : ∀ δ, μ δ ≤ D * κ δ)
    (hk : ∀ δ, κ (δ + e) + μ δ ≤ μ (δ + e)) (k : ℕ) :
    D ^ k * μ 0 ≤ (D - 1) ^ k * μ (k * e) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs := growth_trick_step D e μ κ hle hk (k * e)
    have he : (k + 1) * e = k * e + e := by ring
    calc D ^ (k + 1) * μ 0 = D * (D ^ k * μ 0) := by ring
      _ ≤ D * ((D - 1) ^ k * μ (k * e)) := Nat.mul_le_mul_left D ih
      _ = (D - 1) ^ k * (D * μ (k * e)) := by ring
      _ ≤ (D - 1) ^ k * ((D - 1) * μ (k * e + e)) := Nat.mul_le_mul_left _ hs
      _ = (D - 1) ^ (k + 1) * μ ((k + 1) * e) := by rw [he]; ring

/-- **Growth trick.** The hypotheses are contradictory: `μ ≤ D κ` with
`κ(δ+e) + μ(δ) ≤ μ(δ+e)` and `1 ≤ μ(0)` force geometric growth of `μ` along `k e`, which the
polynomial bound `μ(δ) ≤ binom(δ+m, m)` forbids. -/
theorem growth_trick (D e m : ℕ) (he : 1 ≤ e) (μ κ : ℕ → ℕ) (h0 : 1 ≤ μ 0)
    (hup : ∀ δ, μ δ ≤ (δ + m).choose m) (hle : ∀ δ, μ δ ≤ D * κ δ)
    (hk : ∀ δ, κ (δ + e) + μ δ ≤ μ (δ + e)) : False := by
  -- The cases `D = 0` and `D = 1` contradict `1 ≤ μ 0` directly.
  rcases Nat.lt_or_ge D 2 with hD | hD
  · have h1 := hle e
    have h2 := hk 0
    have h3 := hle 0
    rw [Nat.zero_add] at h2
    obtain rfl | rfl : D = 0 ∨ D = 1 := by omega
    · omega
    · omega
  -- Main case `D ≥ 2`: compare `r^k` with `(e+m)^m k^m`, where `r = D/(D-1) > 1`.
  have hD1 : (1 : ℝ) ≤ ((D - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ D - 1)
  have hDpos : (0 : ℝ) < ((D - 1 : ℕ) : ℝ) := by linarith
  have hDD : ((D - 1 : ℕ) : ℝ) + 1 = (D : ℝ) := by
    have : D - 1 + 1 = D := by omega
    exact_mod_cast this
  set r : ℝ := (D : ℝ) / ((D - 1 : ℕ) : ℝ) with hr_def
  have hr : 1 < r := by
    rw [hr_def, one_lt_div hDpos]
    linarith
  have hr0 : 0 < r := by linarith
  set C : ℝ := ((e + m : ℕ) : ℝ) ^ m with hC_def
  have hCpos : 0 < C := by
    have : (0 : ℝ) < ((e + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < e + m)
    positivity
  -- For `k ≥ 1`: `r^k ≤ C k^m`.
  have hbound : ∀ k : ℕ, 1 ≤ k → r ^ k ≤ C * (k : ℝ) ^ m := by
    intro k hk1
    have hit := growth_trick_iter D e μ κ hle hk k
    have hlin : k * e + m ≤ (e + m) * k := by nlinarith
    have hnat : D ^ k ≤ (D - 1) ^ k * ((e + m) ^ m * k ^ m) := by
      calc D ^ k ≤ D ^ k * μ 0 := Nat.le_mul_of_pos_right _ h0
        _ ≤ (D - 1) ^ k * μ (k * e) := hit
        _ ≤ (D - 1) ^ k * (k * e + m).choose m := Nat.mul_le_mul_left _ (hup _)
        _ ≤ (D - 1) ^ k * (k * e + m) ^ m :=
            Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)
        _ ≤ (D - 1) ^ k * ((e + m) * k) ^ m :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlin _)
        _ = (D - 1) ^ k * ((e + m) ^ m * k ^ m) := by rw [Nat.mul_pow]
    have hreal : (D : ℝ) ^ k ≤ ((D - 1 : ℕ) : ℝ) ^ k * (C * (k : ℝ) ^ m) := by
      rw [hC_def]
      exact_mod_cast hnat
    have hpk : (0 : ℝ) < ((D - 1 : ℕ) : ℝ) ^ k := pow_pos hDpos k
    rw [hr_def, div_pow, div_le_iff₀ hpk]
    linarith
  -- But `k^m / r^k → 0`.
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt m hr
  have hev : ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ m / r ^ k < C⁻¹ :=
    hlim.eventually (gt_mem_nhds (inv_pos.mpr hCpos))
  obtain ⟨k, hklt, hk1⟩ := (hev.and (eventually_ge_atTop 1)).exists
  have hb := hbound k hk1
  have hrk : 0 < r ^ k := pow_pos hr0 k
  rw [div_lt_iff₀ hrk] at hklt
  have : C * (k : ℝ) ^ m < C * (C⁻¹ * r ^ k) := mul_lt_mul_of_pos_left hklt hCpos
  rw [← mul_assoc, mul_inv_cancel₀ hCpos.ne', one_mul] at this
  linarith

end

end PiTower.Staging.W38A6GrowthTrick
