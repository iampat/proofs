import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

/-!
# Sum of Interior Angles of a Triangle

This module gives a self-contained proof (without invoking Mathlib's `Euclidean.Triangle`
angle-sum theorem) that the sum of the three interior angles of a triangle in any
Euclidean affine space is `π` radians (equivalently, `180` degrees).

## Proof Idea
1. For any two nonzero vectors `a` and `b` with `a + b ≠ 0`, the vector `a + b` lies
   between `a` and `b`, so `angle a (a + b) + angle (a + b) b = angle a b`.
   We prove this directly from the inner-product formula for `cos (angle x y)`,
   Cauchy–Schwarz (which ensures the sum of the two sub-angles is at most `π`),
   and the cosine addition formula.
2. Given triangle `(p₁, p₂, p₃)` with `p₁ ≠ p₂`, set `u = p₁ -ᵥ p₂` and `v = p₃ -ᵥ p₂`.
   Applying (1) to `a = v` and `b = -u` (so `a + b = v - u = p₃ -ᵥ p₁`) gives
   `∠ p₂ p₃ p₁ + ∠ p₃ p₁ p₂ = angle v (-u)`.
3. Adding `∠ p₁ p₂ p₃ = angle u v` and using `angle v (-u) = π - angle u v`
   (supplementary angles along the line through `u` and `-u`) yields `π`.
-/

namespace TriangleAngles

open Real InnerProductGeometry
open scoped RealInnerProductSpace

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- For nonzero vectors `a` and `b` with `a + b ≠ 0`, the angle between `a` and `b`
splits as the sum of the angles with `a + b`. -/
theorem angle_add_angle_add_eq_angle {a b : V} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    angle a (a + b) + angle (a + b) b = angle a b := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hab_pos : 0 < ‖a + b‖ := norm_pos_iff.mpr hab
  have hα_nonneg : 0 ≤ angle a (a + b) := angle_nonneg _ _
  have hα_le_pi : angle a (a + b) ≤ π := angle_le_pi _ _
  have hβ_nonneg : 0 ≤ angle (a + b) b := angle_nonneg _ _
  have hβ_le_pi : angle (a + b) b ≤ π := angle_le_pi _ _
  have hγ_nonneg : 0 ≤ angle a b := angle_nonneg _ _
  have hγ_le_pi : angle a b ≤ π := angle_le_pi _ _
  -- Step 1: Cosine formulas in terms of inner products.
  have hcos_α : cos (angle a (a + b)) = ⟪a, a + b⟫ / (‖a‖ * ‖a + b‖) := cos_angle a (a + b)
  have hcos_β : cos (angle (a + b) b) = ⟪a + b, b⟫ / (‖a + b‖ * ‖b‖) := cos_angle (a + b) b
  have hcos_γ : cos (angle a b) = ⟪a, b⟫ / (‖a‖ * ‖b‖) := cos_angle a b
  -- Step 2: Show `angle a (a + b) + angle (a + b) b ≤ π` via `cos α + cos β ≥ 0` (Cauchy–Schwarz).
  have hcs : |⟪a, b⟫| ≤ ‖a‖ * ‖b‖ := abs_real_inner_le_norm a b
  have hinner_nonneg : 0 ≤ ‖a‖ * ‖b‖ + ⟪a, b⟫ := by linarith [neg_abs_le ⟪a, b⟫]
  have hnorm_sq : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * ⟪a, b⟫ + ‖b‖ ^ 2 := norm_add_sq_real a b
  have hcos_sum_nonneg : 0 ≤ cos (angle a (a + b)) + cos (angle (a + b) b) := by
    rw [hcos_α, hcos_β, inner_add_right, inner_add_left, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    have hnum : 0 ≤ (‖a‖ + ‖b‖) * (‖a‖ * ‖b‖ + ⟪a, b⟫) :=
      mul_nonneg (by positivity) hinner_nonneg
    have hden : 0 < ‖a‖ * ‖b‖ * ‖a + b‖ := by positivity
    have h_eq : (‖a‖ ^ 2 + ⟪a, b⟫) / (‖a‖ * ‖a + b‖) + (⟪a, b⟫ + ‖b‖ ^ 2) / (‖a + b‖ * ‖b‖) =
        ((‖a‖ + ‖b‖) * (‖a‖ * ‖b‖ + ⟪a, b⟫)) / (‖a‖ * ‖b‖ * ‖a + b‖) := by
      field_simp
      ring
    rw [h_eq]
    exact div_nonneg hnum hden.le
  have hαβ_le_pi : angle a (a + b) + angle (a + b) b ≤ π := by
    by_contra! hgt
    have hlt : π - angle (a + b) b < angle a (a + b) := by linarith
    have hcos_lt : cos (angle a (a + b)) < cos (π - angle (a + b) b) :=
      strictAntiOn_cos ⟨sub_nonneg.mpr hβ_le_pi, sub_le_self π hβ_nonneg⟩
        ⟨hα_nonneg, hα_le_pi⟩ hlt
    rw [cos_pi_sub] at hcos_lt
    linarith
  -- Step 3: Compute `sin α` and `sin β` via the common discriminant `D = ‖a‖²‖b‖² - ⟪a, b⟫²`.
  have hD_nonneg : 0 ≤ ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2 := by
    have hsq : ⟪a, b⟫ ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 := by
      rw [← sq_abs ⟪a, b⟫]
      exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
    nlinarith
  have hsin_α_sq : sin (angle a (a + b)) ^ 2 =
      (‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2) / (‖a‖ * ‖a + b‖) ^ 2 := by
    rw [sin_sq, hcos_α, inner_add_right, real_inner_self_eq_norm_sq]
    field_simp
    rw [hnorm_sq]
    ring
  have hsin_β_sq : sin (angle (a + b) b) ^ 2 =
      (‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2) / (‖a + b‖ * ‖b‖) ^ 2 := by
    rw [sin_sq, hcos_β, inner_add_left, real_inner_self_eq_norm_sq]
    field_simp
    rw [hnorm_sq]
    ring
  have hsin_α : sin (angle a (a + b)) =
      √(‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2) / (‖a‖ * ‖a + b‖) := by
    have hs : 0 ≤ sin (angle a (a + b)) := sin_nonneg_of_nonneg_of_le_pi hα_nonneg hα_le_pi
    rw [← sqrt_sq hs, hsin_α_sq, sqrt_div hD_nonneg, sqrt_sq (by positivity)]
  have hsin_β : sin (angle (a + b) b) =
      √(‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2) / (‖a + b‖ * ‖b‖) := by
    have hs : 0 ≤ sin (angle (a + b) b) := sin_nonneg_of_nonneg_of_le_pi hβ_nonneg hβ_le_pi
    rw [← sqrt_sq hs, hsin_β_sq, sqrt_div hD_nonneg, sqrt_sq (by positivity)]
  -- Step 4: Show `cos (α + β) = cos γ`, then conclude `α + β = γ` by injectivity on `[0, π]`.
  have hcos_eq : cos (angle a (a + b) + angle (a + b) b) = cos (angle a b) := by
    rw [cos_add, hcos_α, hcos_β, hsin_α, hsin_β, hcos_γ,
      inner_add_right, inner_add_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    have hsqD : √(‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2) ^ 2 =
        ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2 := sq_sqrt hD_nonneg
    field_simp
    rw [hsqD, hnorm_sq]
    ring
  exact injOn_cos ⟨add_nonneg hα_nonneg hβ_nonneg, hαβ_le_pi⟩ ⟨hγ_nonneg, hγ_le_pi⟩ hcos_eq

end

section

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

open EuclideanGeometry

/-- Convert an angle from radians to degrees. -/
noncomputable def radToDeg (θ : ℝ) : ℝ := θ * 180 / π

/-- The sum of the three interior angles of a triangle `(p₁, p₂, p₃)` (with `p₁ ≠ p₂`)
is `π` radians. -/
theorem triangle_interior_angle_sum_eq_pi {p₁ p₂ p₃ : P} (h : p₁ ≠ p₂) :
    ∠ p₁ p₂ p₃ + ∠ p₂ p₃ p₁ + ∠ p₃ p₁ p₂ = π := by
  unfold EuclideanGeometry.angle
  set u := p₁ -ᵥ p₂
  set v := p₃ -ᵥ p₂
  have hu : u ≠ 0 := vsub_ne_zero.mpr h
  -- Rewrite all three angles in terms of `u` and `v`.
  have h1 : p₃ -ᵥ p₁ = v - u := by simp [u, v, vsub_sub_vsub_cancel_right]
  have h2 : p₂ -ᵥ p₃ = -v := by simp [v]
  have h3 : p₁ -ᵥ p₃ = -(v - u) := by simp [u, v, vsub_sub_vsub_cancel_right]
  have h4 : p₂ -ᵥ p₁ = -u := by simp [u]
  rw [h2, h3, h1, h4, InnerProductGeometry.angle_neg_neg]
  by_cases hv : v = 0
  · -- Degenerate case `p₃ = p₂`: two right angles and one zero angle.
    rw [hv]
    simp [hu]
  · by_cases hvu : v + (-u) = 0
    · -- Degenerate case `p₃ = p₁`: `v = u`, so `angle u u = 0` and two right angles.
      have hvu_eq : v = u := eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hvu)
      rw [hvu_eq]
      simp [hu]
    · -- Main case: `p₁, p₂, p₃` are pairwise distinct.
      have hsplit : InnerProductGeometry.angle v (v + -u) +
          InnerProductGeometry.angle (v + -u) (-u) = InnerProductGeometry.angle v (-u) :=
        angle_add_angle_add_eq_angle hv (neg_ne_zero.mpr hu) hvu
      have hsub : v - u = v + -u := sub_eq_add_neg v u
      rw [hsub, add_assoc, hsplit, InnerProductGeometry.angle_neg_right,
        InnerProductGeometry.angle_comm v u]
      ring

/-- The sum of the three interior angles of a triangle in degrees is `180`. -/
theorem triangle_interior_angle_sum_eq_180_deg {p₁ p₂ p₃ : P} (h : p₁ ≠ p₂) :
    radToDeg (∠ p₁ p₂ p₃) + radToDeg (∠ p₂ p₃ p₁) + radToDeg (∠ p₃ p₁ p₂) = 180 := by
  unfold radToDeg
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hsum : ∠ p₁ p₂ p₃ + ∠ p₂ p₃ p₁ + ∠ p₃ p₁ p₂ = π :=
    triangle_interior_angle_sum_eq_pi h
  calc
    ∠ p₁ p₂ p₃ * 180 / π + ∠ p₂ p₃ p₁ * 180 / π + ∠ p₃ p₁ p₂ * 180 / π
        = (∠ p₁ p₂ p₃ + ∠ p₂ p₃ p₁ + ∠ p₃ p₁ p₂) * 180 / π := by ring
    _ = π * 180 / π := by rw [hsum]
    _ = 180 := by field_simp [hpi]

end

end TriangleAngles

#print axioms TriangleAngles.triangle_interior_angle_sum_eq_pi
#print axioms TriangleAngles.triangle_interior_angle_sum_eq_180_deg
