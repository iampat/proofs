import Mathlib.Geometry.Euclidean.Triangle

/-!
# Sum of Interior Angles of a Triangle

This module proves that the sum of the three interior angles of a triangle in any
Euclidean affine space is `π` radians (equivalently, `180` degrees).
-/

namespace TriangleAngles

open EuclideanGeometry Real

section

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- Convert an angle from radians to degrees. -/
noncomputable def radToDeg (θ : ℝ) : ℝ := θ * 180 / π

/-- The sum of the three interior angles of a triangle `(p₁, p₂, p₃)` (with `p₁ ≠ p₂`)
is `π` radians. -/
theorem triangle_interior_angle_sum_eq_pi {p₁ p₂ p₃ : P} (h : p₁ ≠ p₂) :
    ∠ p₁ p₂ p₃ + ∠ p₂ p₃ p₁ + ∠ p₃ p₁ p₂ = π :=
  angle_add_angle_add_angle_eq_pi p₃ h.symm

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
