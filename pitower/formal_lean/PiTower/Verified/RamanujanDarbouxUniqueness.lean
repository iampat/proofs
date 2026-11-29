import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import PiTower.Verified.EisensteinQSeries

/-!
# Nesterenko 1996 Lemma 3.1: Complete Darboux Polynomial & Invariant Principal Prime Ideal Uniqueness
(`PiTower.Verified.RamanujanDarbouxUniqueness`)

Clean-room Lean 4 formalization of Wave-13 Task `R5.16d` (Nesterenko 1996, *Mat. Sb.* 187(9),
Lemma 3.1) on the Ramanujan differential polynomial ring `(ℚ[P, Q, R], ramanujanDeriv)` with
`P = X 0`, `Q = X 1`, `R = X 2`, and modular discriminant `Δ = Q³ - R²`:

1. **Part 1 — Cofactor Forcing Without Any Homogeneity Assumption (`cofactor_is_C_mul_P`):**
   Using the modular weight grading `wt = ![2, 4, 6]` (`wtComp`, `wtMax`, `wtMin`), because
   `ramanujanDeriv` shifts every weighted-homogeneous component of weight `w` strictly to weight
   `w + 2`:
   - Comparing maximum and minimum weighted degrees in `ramanujanDeriv F = L * F` (`F ≠ 0`) forces
     `wtMax L ≤ 2` and `2 ≤ wtMin L` whenever `L ≠ 0`, so `L` is weighted-homogeneous of weight `2`
     and `L = C c₁ * P`.
   - Consequently, every weighted-homogeneous component `wtComp w F` independently satisfies
     `ramanujanDeriv (wtComp w F) = C c₁ * P * wtComp w F` (`ramanujanDeriv_wtComp_eq_of_eq_C_mul_P`).

2. **Part 2 — Cuspidal Quotient Intertwining `(P, Q, R) ↦ (u, t², t³)` & Darboux Classification:**
   - Defines `cuspParam : ℚ[P, Q, R] →ₐ[ℚ] ℚ[u, t]` sending `(P, Q, R) ↦ (u, t², t³)` and the
     quotient derivation `cuspDeriv` with `cuspDeriv u = (1/12) • (u² - t²)` and
     `cuspDeriv t = (1/6) • (u * t - t²)`.
   - Proves `cuspParam_intertwine : ∀ F, cuspParam (ramanujanDeriv F) = cuspDeriv (cuspParam F)`.
   - Proves `ker_cuspParam_eq_span_delta : RingHom.ker cuspParam.toRingHom = Ideal.span {Δ}` via
     canonical reduction `F = embedPQ G₀ + R * embedPQ G₁ + Δ * H` and parity involution `t ↦ -t`.
   - Proves the operator factorization `cuspDeriv H = (u - t) * cuspLop H`.
   - Dehomogenizing at `t = 1` (`cuspPoly : (P, Q, R) ↦ (X, 1, 1) ∈ ℚ[X]`) reduces
     `ramanujanDeriv G = C c' * P * G` for weighted-homogeneous `G` of weight `w` not divisible by
     `Δ` to the univariate ODE `(X - 1) * (C w * h - (X - 1) * h') = C (12 * c') * X * h` with
     `2 * deg h ≤ w`, forcing `c' = 0` and `w = 0` (`weighted_not_delta_dvd_forces_constant`).
   - Deduces by strong induction on `w` (`weighted_darboux_classification`) and component matching
     that any nonzero `F ∈ ℚ[P, Q, R]` (not assumed weighted-homogeneous!) with
     `ramanujanDeriv F = L * F` satisfies `F = C c * Δ ^ k` and `L = C (k : ℚ) * P`
     (`ramanujanDeriv_eq_mul_iff`).

3. **Part 3 — Corollaries & `O3` True-Negative / Sharpness Witnesses:**
   - `ramanujan_darboux_iff`: `F ≠ 0 → (F ∣ ramanujanDeriv F ↔ ∃ c k, c ≠ 0 ∧ F = C c * Δ ^ k)`.
   - `ramanujan_irreducible_darboux_iff`: for irreducible `F`, `F ∣ ramanujanDeriv F ↔ Associated F Δ`.
   - `unique_principal_invariant_prime_ideal`: `Ideal.span {Δ}` is the unique nonzero principal
     `ramanujanDeriv`-invariant prime ideal of `ℚ[P, Q, R]`.
   - `isRelPrime_ramanujanDeriv_of_irreducible`: for any irreducible `F` not associated to `Δ`,
     `IsRelPrime F (ramanujanDeriv F)`.
   - Concrete `O3` witnesses: `¬ (P ∣ ramanujanDeriv P)`, `¬ (Q ∣ ramanujanDeriv Q)`,
     `¬ (R ∣ ramanujanDeriv R)`, `¬ ((P² - Q) ∣ ramanujanDeriv (P² - Q))`, the extra cuspidal
     Darboux polynomial `(u - t) ∣ cuspDeriv (u - t)` on `{Δ = 0}` with no Darboux lift to
     `ℚ[P, Q, R]`, and the height-2 `ramanujanDeriv`-invariant cuspidal curve ideal
     `Ideal.span {Q - P², R - P³} ≠ Ideal.span {Δ}` witnessing sharpness of principality.
-/

namespace PiTower.RamanujanDarbouxUniqueness

open MvPolynomial PiTower.RamanujanDifferentialRing PiTower.EisensteinQSeries

/-! ## Part 1. Weighted Degree Bounds & Cofactor Forcing `ramanujanDeriv F = L * F ⇒ L = C c * P` -/

/-- Weighted-homogeneous component of weight `n` with respect to modular weights `wt = ![2, 4, 6]`. -/
noncomputable abbrev wtComp (n : ℕ) :
    MvPolynomial (Fin 3) ℚ →ₗ[ℚ] MvPolynomial (Fin 3) ℚ :=
  weightedHomogeneousComponent wt n

/-- Maximum modular weight (`weightedTotalDegree wt F`) of a polynomial in `ℚ[P, Q, R]`. -/
noncomputable def wtMax (F : MvPolynomial (Fin 3) ℚ) : ℕ :=
  weightedTotalDegree wt F

/-- Minimum modular weight across the support of `F` (`0` if `F = 0`). -/
noncomputable def wtMin (F : MvPolynomial (Fin 3) ℚ) : ℕ :=
  if h : F.support.Nonempty then F.support.inf' h (Finsupp.weight wt) else 0

/-- Explicit formula for the modular weight `2 * d 0 + 4 * d 1 + 6 * d 2` of an exponent `d`. -/
theorem weight_wt_apply (d : Fin 3 →₀ ℕ) :
    Finsupp.weight wt d = 2 * d 0 + 4 * d 1 + 6 * d 2 := by
  simp only [Finsupp.weight, LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_apply]
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_three]
  simp [wt]
  ring

theorem le_wtMax {F : MvPolynomial (Fin 3) ℚ} {d : Fin 3 →₀ ℕ} (hd : d ∈ F.support) :
    Finsupp.weight wt d ≤ wtMax F :=
  le_weightedTotalDegree wt hd

theorem wtMin_le {F : MvPolynomial (Fin 3) ℚ} {d : Fin 3 →₀ ℕ} (hd : d ∈ F.support) :
    wtMin F ≤ Finsupp.weight wt d := by
  have hne : F.support.Nonempty := ⟨d, hd⟩
  simp only [wtMin, dite_eq_left hne]
  exact Finset.inf'_le _ hd

/-- If `wtMax F ≤ w` and `w ≤ wtMin F`, then `F` is weighted-homogeneous of weight `w`. -/
theorem WH_of_wtMax_le_of_le_wtMin {F : MvPolynomial (Fin 3) ℚ} {w : ℕ}
    (hmax : wtMax F ≤ w) (hmin : w ≤ wtMin F) : WH F w := by
  intro d hd
  have hmem : d ∈ F.support := mem_support_iff.mpr hd
  have h1 := le_wtMax hmem
  have h2 := wtMin_le hmem
  omega

theorem wtComp_eq_zero_of_gt_wtMax {F : MvPolynomial (Fin 3) ℚ} {n : ℕ} (h : wtMax F < n) :
    wtComp n F = 0 :=
  weightedHomogeneousComponent_eq_zero n F h

theorem wtComp_eq_zero_of_lt_wtMin {F : MvPolynomial (Fin 3) ℚ} {n : ℕ} (h : n < wtMin F) :
    wtComp n F = 0 := by
  apply weightedHomogeneousComponent_eq_zero'
  intro d hd
  have := wtMin_le hd
  omega

/-- For `F ≠ 0`, its top weighted-homogeneous component `wtComp (wtMax F) F` is nonzero. -/
theorem wtComp_wtMax_ne_zero {F : MvPolynomial (Fin 3) ℚ} (hF : F ≠ 0) :
    wtComp (wtMax F) F ≠ 0 := by
  have hne : F.support.Nonempty := support_nonempty.mpr hF
  obtain ⟨d, hd, hsup⟩ := Finset.exists_mem_eq_sup F.support hne (Finsupp.weight wt)
  intro h0
  have hcoeff : (wtComp (wtMax F) F).coeff d = 0 := by simp [h0]
  rw [coeff_weightedHomogeneousComponent] at hcoeff
  have hwt : Finsupp.weight wt d = wtMax F := hsup.symm
  rw [ite_eq_left hwt] at hcoeff
  exact mem_support_iff.mp hd hcoeff

/-- For `F ≠ 0`, its bottom weighted-homogeneous component `wtComp (wtMin F) F` is nonzero. -/
theorem wtComp_wtMin_ne_zero {F : MvPolynomial (Fin 3) ℚ} (hF : F ≠ 0) :
    wtComp (wtMin F) F ≠ 0 := by
  have hne : F.support.Nonempty := support_nonempty.mpr hF
  obtain ⟨d, hd, hinf⟩ := Finset.exists_mem_eq_inf' hne (Finsupp.weight wt)
  intro h0
  have hcoeff : (wtComp (wtMin F) F).coeff d = 0 := by simp [h0]
  rw [coeff_weightedHomogeneousComponent] at hcoeff
  have hwt : Finsupp.weight wt d = wtMin F := by
    simp only [wtMin, dite_eq_left hne, hinf]
  rw [ite_eq_left hwt] at hcoeff
  exact mem_support_iff.mp hd hcoeff

/-- If all weighted-homogeneous components of `F` vanish, then `F = 0`. -/
theorem eq_zero_of_forall_wtComp_eq_zero {F : MvPolynomial (Fin 3) ℚ}
    (h : ∀ n : ℕ, wtComp n F = 0) : F = 0 := by
  by_contra hF
  exact wtComp_wtMax_ne_zero hF (h (wtMax F))

/-- If `wtComp n F = 0` for all `n ≠ w`, then `F = wtComp w F` and `WH F w`. -/
theorem eq_wtComp_of_forall_ne_eq_zero {F : MvPolynomial (Fin 3) ℚ} {w : ℕ}
    (h : ∀ n : ℕ, n ≠ w → wtComp n F = 0) : F = wtComp w F := by
  ext d
  rw [coeff_weightedHomogeneousComponent]
  by_cases hwt : Finsupp.weight wt d = w
  · rw [ite_eq_left hwt]
  · rw [ite_eq_right hwt]
    have h0 := congrArg (fun p : MvPolynomial (Fin 3) ℚ => p.coeff d) (h (Finsupp.weight wt d) hwt)
    simpa [coeff_weightedHomogeneousComponent] using h0

/-- `ramanujanDeriv` commutes with `wtComp` with a shift of `+2` in weight. -/
theorem wtComp_ramanujanDeriv_add_two (n : ℕ) (F : MvPolynomial (Fin 3) ℚ) :
    wtComp (n + 2) (ramanujanDeriv F) = ramanujanDeriv (wtComp n F) := by
  induction F using MvPolynomial.induction_on' with
  | monomial d c =>
    have hm : WH (monomial d c) (Finsupp.weight wt d) :=
      isWeightedHomogeneous_monomial wt d c rfl
    have hDm : WH (ramanujanDeriv (monomial d c)) (Finsupp.weight wt d + 2) :=
      ramanujanDeriv_isWeightedHomogeneous hm
    rw [weightedHomogeneousComponent_of_mem hm, weightedHomogeneousComponent_of_mem hDm]
    by_cases h : n = Finsupp.weight wt d
    · subst h; simp
    · simp [h]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, map_add, map_add]

/-- Every weighted-homogeneous component of `ramanujanDeriv F` of weight `< 2` vanishes. -/
theorem wtComp_ramanujanDeriv_of_lt_two {k : ℕ} (hk : k < 2) (F : MvPolynomial (Fin 3) ℚ) :
    wtComp k (ramanujanDeriv F) = 0 := by
  induction F using MvPolynomial.induction_on' with
  | monomial d c =>
    have hm : WH (monomial d c) (Finsupp.weight wt d) :=
      isWeightedHomogeneous_monomial wt d c rfl
    have hDm : WH (ramanujanDeriv (monomial d c)) (Finsupp.weight wt d + 2) :=
      ramanujanDeriv_isWeightedHomogeneous hm
    rw [weightedHomogeneousComponent_of_mem hDm, ite_eq_right (by omega)]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, add_zero]

theorem wtComp_ramanujanDeriv_eq_zero_of_gt {F : MvPolynomial (Fin 3) ℚ} {n : ℕ}
    (h : wtMax F + 2 < n) : wtComp n (ramanujanDeriv F) = 0 := by
  have hn : n = (n - 2) + 2 := by omega
  rw [hn, wtComp_ramanujanDeriv_add_two, wtComp_eq_zero_of_gt_wtMax (by omega), map_zero]

theorem wtComp_ramanujanDeriv_eq_zero_of_lt {F : MvPolynomial (Fin 3) ℚ} {n : ℕ}
    (h : n < wtMin F + 2) : wtComp n (ramanujanDeriv F) = 0 := by
  by_cases hn2 : n < 2
  · exact wtComp_ramanujanDeriv_of_lt_two hn2 F
  · have hn : n = (n - 2) + 2 := by omega
    rw [hn, wtComp_ramanujanDeriv_add_two, wtComp_eq_zero_of_lt_wtMin (by omega), map_zero]

/-- Cauchy product decomposition of `wtComp n (L * F)` across `Finset.antidiagonal n`. -/
theorem wtComp_mul (n : ℕ) (L F : MvPolynomial (Fin 3) ℚ) :
    wtComp n (L * F) = ∑ ij ∈ Finset.antidiagonal n, wtComp ij.1 L * wtComp ij.2 F := by
  induction L using MvPolynomial.induction_on' with
  | monomial d₁ c₁ =>
    induction F using MvPolynomial.induction_on' with
    | monomial d₂ c₂ =>
      have h1 : WH (monomial d₁ c₁) (Finsupp.weight wt d₁) :=
        isWeightedHomogeneous_monomial wt d₁ c₁ rfl
      have h2 : WH (monomial d₂ c₂) (Finsupp.weight wt d₂) :=
        isWeightedHomogeneous_monomial wt d₂ c₂ rfl
      have h12 : WH (monomial d₁ c₁ * monomial d₂ c₂)
          (Finsupp.weight wt d₁ + Finsupp.weight wt d₂) := h1.mul h2
      rw [weightedHomogeneousComponent_of_mem h12]
      by_cases hn : n = Finsupp.weight wt d₁ + Finsupp.weight wt d₂
      · rw [ite_eq_left hn, Finset.sum_eq_single (Finsupp.weight wt d₁, Finsupp.weight wt d₂)]
        · simp [weightedHomogeneousComponent_of_mem h1, weightedHomogeneousComponent_of_mem h2]
        · intro ij hij hne
          rw [weightedHomogeneousComponent_of_mem h1, weightedHomogeneousComponent_of_mem h2]
          by_cases hfst : ij.1 = Finsupp.weight wt d₁
          · have hsnd : ij.2 ≠ Finsupp.weight wt d₂ := by
              intro hsnd
              exact hne (Prod.ext hfst hsnd)
            simp [hfst, hsnd]
          · simp [hfst]
        · intro hnot
          exfalso
          apply hnot
          rw [Finset.mem_antidiagonal, hn]
      · rw [ite_eq_right hn, Finset.sum_eq_zero]
        intro ij hij
        rw [Finset.mem_antidiagonal] at hij
        rw [weightedHomogeneousComponent_of_mem h1, weightedHomogeneousComponent_of_mem h2]
        by_cases hfst : ij.1 = Finsupp.weight wt d₁
        · have hsnd : ij.2 ≠ Finsupp.weight wt d₂ := by omega
          simp [hfst, hsnd]
        · simp [hfst]
    | add p q hp hq =>
      simp only [mul_add, map_add, hp, hq, ← Finset.sum_add_distrib]
  | add p q hp hq =>
    simp only [add_mul, map_add, hp, hq, ← Finset.sum_add_distrib]

/-- If `WH L m`, then `wtComp (n + m) (L * F) = L * wtComp n F`. -/
theorem wtComp_mul_of_WH_left {L : MvPolynomial (Fin 3) ℚ} {m : ℕ} (hL : WH L m)
    (n : ℕ) (F : MvPolynomial (Fin 3) ℚ) :
    wtComp (n + m) (L * F) = L * wtComp n F := by
  rw [mul_comm, weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right hL (by omega),
    Nat.add_sub_cancel, mul_comm]

/-- Top weighted component of a product: `wtComp (wtMax L + wtMax F) (L * F)` factors. -/
theorem wtComp_wtMax_mul (L F : MvPolynomial (Fin 3) ℚ) :
    wtComp (wtMax L + wtMax F) (L * F) = wtComp (wtMax L) L * wtComp (wtMax F) F := by
  rw [wtComp_mul, Finset.sum_eq_single (wtMax L, wtMax F)]
  · intro ij hij hne
    rw [Finset.mem_antidiagonal] at hij
    by_cases h1 : wtMax L < ij.1
    · rw [wtComp_eq_zero_of_gt_wtMax h1, zero_mul]
    · have h2 : wtMax F < ij.2 := by
        rcases eq_or_lt_of_le (Nat.le_of_not_lt h1) with heq | hlt
        · exfalso; apply hne; ext
          · exact heq
          · omega
        · omega
      rw [wtComp_eq_zero_of_gt_wtMax h2, mul_zero]
  · intro hnot
    exfalso; apply hnot; rw [Finset.mem_antidiagonal]

/-- Bottom weighted component of a product: `wtComp (wtMin L + wtMin F) (L * F)` factors. -/
theorem wtComp_wtMin_mul (L F : MvPolynomial (Fin 3) ℚ) :
    wtComp (wtMin L + wtMin F) (L * F) = wtComp (wtMin L) L * wtComp (wtMin F) F := by
  rw [wtComp_mul, Finset.sum_eq_single (wtMin L, wtMin F)]
  · intro ij hij hne
    rw [Finset.mem_antidiagonal] at hij
    by_cases h1 : ij.1 < wtMin L
    · rw [wtComp_eq_zero_of_lt_wtMin h1, zero_mul]
    · have h2 : ij.2 < wtMin F := by
        rcases eq_or_lt_of_le (Nat.le_of_not_lt h1) with heq | hlt
        · exfalso; apply hne; ext
          · exact heq.symm
          · omega
        · omega
      rw [wtComp_eq_zero_of_lt_wtMin h2, mul_zero]
  · intro hnot
    exfalso; apply hnot; rw [Finset.mem_antidiagonal]

/-- Every weight-`0` polynomial in `ℚ[P, Q, R]` is a constant `C (G.coeff 0)`. -/
theorem eq_C_of_WH_zero {G : MvPolynomial (Fin 3) ℚ} (hG : WH G 0) :
    G = C (G.coeff 0) := by
  have huniq : ∀ d : Fin 3 →₀ ℕ, Finsupp.weight wt d = 0 → d = 0 := by
    intro d hd
    rw [weight_wt_apply] at hd
    ext i
    fin_cases i <;> simp <;> omega
  exact hG.eq_monomial_of_unique_weight huniq

/-- Every weight-`2` polynomial in `ℚ[P, Q, R]` is a scalar multiple `C c * P` (`wt(Q)=4, wt(R)=6`). -/
theorem eq_C_mul_P_of_WH_two {L : MvPolynomial (Fin 3) ℚ} (hL : WH L 2) :
    L = C (L.coeff (Finsupp.single 0 1)) * P := by
  have huniq : ∀ d : Fin 3 →₀ ℕ, Finsupp.weight wt d = 2 → d = Finsupp.single 0 1 := by
    intro d hd
    rw [weight_wt_apply] at hd
    ext i
    fin_cases i <;> simp <;> omega
  have hmono := hL.eq_monomial_of_unique_weight huniq
  conv_lhs => rw [hmono]
  rw [P, X, C_mul_monomial, mul_one]

/-- **Part 1 (Cofactor Forcing Without Homogeneity):** If `F ≠ 0` satisfies
`ramanujanDeriv F = L * F` in `ℚ[P, Q, R]`, then `L = C c * P` for some `c : ℚ`. -/
theorem cofactor_is_C_mul_P {F L : MvPolynomial (Fin 3) ℚ} (hF : F ≠ 0)
    (hD : ramanujanDeriv F = L * F) :
    ∃ c : ℚ, L = C c * P := by
  by_cases hL : L = 0
  · refine ⟨0, ?_⟩
    simp [hL]
  · have hmax_ne : wtComp (wtMax L + wtMax F) (ramanujanDeriv F) ≠ 0 := by
      rw [hD, wtComp_wtMax_mul]
      exact mul_ne_zero (wtComp_wtMax_ne_zero hL) (wtComp_wtMax_ne_zero hF)
    have hmax_le : wtMax L ≤ 2 := by
      by_contra hgt
      exact hmax_ne (wtComp_ramanujanDeriv_eq_zero_of_gt (by omega))
    have hmin_ne : wtComp (wtMin L + wtMin F) (ramanujanDeriv F) ≠ 0 := by
      rw [hD, wtComp_wtMin_mul]
      exact mul_ne_zero (wtComp_wtMin_ne_zero hL) (wtComp_wtMin_ne_zero hF)
    have hmin_ge : 2 ≤ wtMin L := by
      by_contra hlt
      exact hmin_ne (wtComp_ramanujanDeriv_eq_zero_of_lt (by omega))
    have hWH : WH L 2 := WH_of_wtMax_le_of_le_wtMin hmax_le hmin_ge
    exact ⟨L.coeff (Finsupp.single 0 1), eq_C_mul_P_of_WH_two hWH⟩

/-- When `ramanujanDeriv F = C c * P * F`, every weighted-homogeneous component `wtComp w F`
independently satisfies the same eigenvalue equation `ramanujanDeriv (wtComp w F) = C c * P * wtComp w F`. -/
theorem ramanujanDeriv_wtComp_eq_of_eq_C_mul_P {F : MvPolynomial (Fin 3) ℚ} {c : ℚ}
    (hD : ramanujanDeriv F = C c * P * F) (w : ℕ) :
    ramanujanDeriv (wtComp w F) = C c * P * wtComp w F := by
  have hL : WH (C c * P) 2 := WH_P.C_mul c
  rw [← wtComp_ramanujanDeriv_add_two, hD, wtComp_mul_of_WH_left hL]

/-- If `Δ * G₁` is weighted-homogeneous of weight `w` and `G₁ ≠ 0`, then `12 ≤ w` and
`G₁` is weighted-homogeneous of weight `w - 12`. -/
theorem WH_of_delta_mul {G₁ : MvPolynomial (Fin 3) ℚ} {w : ℕ}
    (hG : WH (Δ * G₁) w) (hG₁ : G₁ ≠ 0) :
    12 ≤ w ∧ WH G₁ (w - 12) := by
  have hmaxD : wtMax Δ = 12 := by
    have hne := wtComp_wtMax_ne_zero delta_ne_zero
    by_contra h
    exact hne (WH_delta.weightedHomogeneousComponent_ne (wtMax Δ) h)
  have hminD : wtMin Δ = 12 := by
    have hne := wtComp_wtMin_ne_zero delta_ne_zero
    by_contra h
    exact hne (WH_delta.weightedHomogeneousComponent_ne (wtMin Δ) h)
  have hmax_eq : 12 + wtMax G₁ = w := by
    have hne : wtComp (wtMax Δ + wtMax G₁) (Δ * G₁) ≠ 0 := by
      rw [wtComp_wtMax_mul]
      exact mul_ne_zero (wtComp_wtMax_ne_zero delta_ne_zero) (wtComp_wtMax_ne_zero hG₁)
    rw [hmaxD] at hne
    by_contra h
    exact hne (hG.weightedHomogeneousComponent_ne (12 + wtMax G₁) h)
  have hmin_eq : 12 + wtMin G₁ = w := by
    have hne : wtComp (wtMin Δ + wtMin G₁) (Δ * G₁) ≠ 0 := by
      rw [wtComp_wtMin_mul]
      exact mul_ne_zero (wtComp_wtMin_ne_zero delta_ne_zero) (wtComp_wtMin_ne_zero hG₁)
    rw [hminD] at hne
    by_contra h
    exact hne (hG.weightedHomogeneousComponent_ne (12 + wtMin G₁) h)
  refine ⟨by omega, WH_of_wtMax_le_of_le_wtMin (by omega) (by omega)⟩

/-! ## Part 2. Cuspidal Quotient Intertwining `(P, Q, R) ↦ (u, t², t³)` & Darboux Classification -/

/-- Variable `u = X 0` in the cuspidal parameter ring `ℚ[u, t]`. -/
noncomputable abbrev u : MvPolynomial (Fin 2) ℚ := X 0

/-- Variable `t = X 1` in the cuspidal parameter ring `ℚ[u, t]`. -/
noncomputable abbrev t : MvPolynomial (Fin 2) ℚ := X 1

/-- The cuspidal quotient homomorphism `cuspParam : ℚ[P, Q, R] →ₐ[ℚ] ℚ[u, t]` sending
`P ↦ u`, `Q ↦ t²`, `R ↦ t³` (parametrizing the discriminant surface `Δ = Q³ - R² = 0`). -/
noncomputable def cuspParam : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
  aeval ![u, t ^ (2 : ℕ), t ^ (3 : ℕ)]

/-- The quotient derivation `cuspDeriv` on `ℚ[u, t]` defined by
`cuspDeriv u = (1/12) • (u² - t²)` and `cuspDeriv t = (1/6) • (u * t - t²)`. -/
noncomputable def cuspDeriv :
    Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ) :=
  mkDerivation ℚ
    ![((1 : ℚ) / 12) • (u ^ (2 : ℕ) - t ^ (2 : ℕ)),
      ((1 : ℚ) / 6) • (u * t - t ^ (2 : ℕ))]

/-- The factored derivation `cuspLop` on `ℚ[u, t]` defined by
`cuspLop u = (1/12) • (u + t)` and `cuspLop t = (1/6) • t`, so `cuspDeriv = (u - t) • cuspLop`. -/
noncomputable def cuspLop :
    Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ) :=
  mkDerivation ℚ
    ![((1 : ℚ) / 12) • (u + t),
      ((1 : ℚ) / 6) • t]

theorem cuspDeriv_u : cuspDeriv u = ((1 : ℚ) / 12) • (u ^ (2 : ℕ) - t ^ (2 : ℕ)) := by
  simp [cuspDeriv, u, t, mkDerivation_X]

theorem cuspDeriv_t : cuspDeriv t = ((1 : ℚ) / 6) • (u * t - t ^ (2 : ℕ)) := by
  simp [cuspDeriv, u, t, mkDerivation_X]

theorem cuspLop_u : cuspLop u = ((1 : ℚ) / 12) • (u + t) := by
  simp [cuspLop, u, t, mkDerivation_X]

theorem cuspLop_t : cuspLop t = ((1 : ℚ) / 6) • t := by
  simp [cuspLop, u, t, mkDerivation_X]

/-- **Cuspidal Intertwining (`cuspParam_intertwine`):** `cuspParam` intertwines `ramanujanDeriv`
on `ℚ[P, Q, R]` with `cuspDeriv` on `ℚ[u, t]`. -/
theorem cuspParam_intertwine (F : MvPolynomial (Fin 3) ℚ) :
    cuspParam (ramanujanDeriv F) = cuspDeriv (cuspParam F) := by
  have hC6 : (C ((1 : ℚ) / 6) : MvPolynomial (Fin 2) ℚ) = 2 * C (1 / 12) := by
    rw [← map_ofNat C, ← map_mul]; norm_num
  have hC3 : (C ((1 : ℚ) / 3) : MvPolynomial (Fin 2) ℚ) = 4 * C (1 / 12) := by
    rw [← map_ofNat C, ← map_mul]; norm_num
  have hC2 : (C ((1 : ℚ) / 2) : MvPolynomial (Fin 2) ℚ) = 6 * C (1 / 12) := by
    rw [← map_ofNat C, ← map_mul]; norm_num
  symm
  refine intertwine cuspParam cuspDeriv (fun i => ?_) F
  fin_cases i
  · show cuspDeriv (cuspParam P) = cuspParam (ramanujanDeriv P)
    rw [ramanujanDeriv_P]
    simp [cuspParam, P, Q, cuspDeriv_u]
  · show cuspDeriv (cuspParam Q) = cuspParam (ramanujanDeriv Q)
    rw [ramanujanDeriv_Q]
    simp only [cuspParam, Q, P, R, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Derivation.leibniz_pow,
      Nat.reduceSub, pow_one, cuspDeriv_t, map_smul, map_sub, map_mul,
      nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
    simp only [Algebra.smul_def, ← C_eq_algebraMap, hC6, hC3]
    ring
  · show cuspDeriv (cuspParam R) = cuspParam (ramanujanDeriv R)
    rw [ramanujanDeriv_R]
    simp only [cuspParam, Q, P, R, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Derivation.leibniz_pow,
      Nat.reduceSub, cuspDeriv_t, map_smul, map_sub, map_mul, map_pow,
      nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
    simp only [Algebra.smul_def, ← C_eq_algebraMap, hC6, hC2]
    ring

/-- **Operator Factorization of `cuspDeriv`:** `cuspDeriv = (u - t) • cuspLop` as derivations. -/
theorem cuspDeriv_eq_u_sub_t_smul_cuspLop :
    cuspDeriv = (u - t) • cuspLop := by
  apply derivation_ext
  intro i
  fin_cases i
  · show cuspDeriv u = ((u - t) • cuspLop) u
    simp only [smul_apply, cuspDeriv_u, cuspLop_u, smul_eq_mul, Algebra.smul_def]
    ring
  · show cuspDeriv t = ((u - t) • cuspLop) t
    simp only [smul_apply, cuspDeriv_t, cuspLop_t, smul_eq_mul, Algebra.smul_def]
    ring

/-- Every polynomial `H ∈ ℚ[u, t]` satisfies `cuspDeriv H = (u - t) * cuspLop H`. -/
theorem cuspDeriv_eq_mul_cuspLop (H : MvPolynomial (Fin 2) ℚ) :
    cuspDeriv H = (u - t) * cuspLop H := by
  rw [cuspDeriv_eq_u_sub_t_smul_cuspLop, smul_apply, smul_eq_mul]

/-- `(u - t)` divides `cuspDeriv H` for every `H ∈ ℚ[u, t]`. -/
theorem u_sub_t_dvd_cuspDeriv (H : MvPolynomial (Fin 2) ℚ) :
    (u - t) ∣ cuspDeriv H :=
  ⟨cuspLop H, cuspDeriv_eq_mul_cuspLop H⟩

theorem cuspParam_delta : cuspParam Δ = 0 := by
  simp [Δ, Q, R, cuspParam]
  ring

/-- Embedding `ℚ[P, Q] →ₐ[ℚ] ℚ[P, Q, R]` of the first two variables. -/
noncomputable def embedPQ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ :=
  aeval ![P, Q]

/-- Map `(X 0, X 1) ↦ (u, t²)` on `ℚ[u, t]`. -/
noncomputable def sqT : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
  aeval ![u, t ^ (2 : ℕ)]

/-- Parity involution `(u, t) ↦ (u, -t)` on `ℚ[u, t]`. -/
noncomputable def negT : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
  aeval ![u, -t]

/-- Every `F ∈ ℚ[P, Q, R]` reduces modulo `Δ = Q³ - R²` to `G₀(P, Q) + R * G₁(P, Q) + Δ * H`. -/
theorem exists_mod_delta_decomp (F : MvPolynomial (Fin 3) ℚ) :
    ∃ (G₀ G₁ : MvPolynomial (Fin 2) ℚ) (H : MvPolynomial (Fin 3) ℚ),
      F = embedPQ G₀ + R * embedPQ G₁ + Δ * H := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    refine ⟨C a, 0, 0, ?_⟩
    simp
  | add p q hp hq =>
    rcases hp with ⟨G₀, G₁, H, rfl⟩
    rcases hq with ⟨G₀', G₁', H', rfl⟩
    refine ⟨G₀ + G₀', G₁ + G₁', H + H', ?_⟩
    simp only [map_add]
    ring
  | mul_X p i hp =>
    rcases hp with ⟨G₀, G₁, H, rfl⟩
    fin_cases i
    · refine ⟨G₀ * X 0, G₁ * X 0, H * P, ?_⟩
      have hX : embedPQ (X 0) = P := by simp [embedPQ]
      simp only [Fin.zero_eta, map_mul, hX, P]
      ring
    · refine ⟨G₀ * X 1, G₁ * X 1, H * Q, ?_⟩
      have hX : embedPQ (X 1) = Q := by simp [embedPQ]
      simp only [Fin.mk_one, map_mul, hX, Q]
      ring
    · refine ⟨G₁ * X 1 ^ (3 : ℕ), G₀, H * R - embedPQ G₁, ?_⟩
      have hX : embedPQ (X 1) = Q := by simp [embedPQ]
      simp only [Fin.reduceFinMk, map_mul, map_pow, hX, Δ, R]
      ring

theorem cuspParam_embedPQ (G : MvPolynomial (Fin 2) ℚ) :
    cuspParam (embedPQ G) = sqT G := by
  have hcomp : cuspParam.comp embedPQ = sqT := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [cuspParam, embedPQ, sqT, P, Q]
  exact AlgHom.congr_fun hcomp G

theorem negT_sqT (G : MvPolynomial (Fin 2) ℚ) :
    negT (sqT G) = sqT G := by
  have hcomp : negT.comp sqT = sqT := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [negT, sqT, u, t]
  exact AlgHom.congr_fun hcomp G

/-- Exponent map `(d 0, d 1) ↦ (d 0, 2 * d 1)` induced by `sqT`. -/
noncomputable def doubleSecond (d : Fin 2 →₀ ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (d 0) + Finsupp.single 1 (2 * d 1)

theorem doubleSecond_injective : Function.Injective doubleSecond := by
  intro d₁ d₂ h
  ext i
  fin_cases i
  · have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
    simpa [doubleSecond] using h0
  · have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
    simpa [doubleSecond] using h1

theorem sqT_monomial (d : Fin 2 →₀ ℕ) (c : ℚ) :
    sqT (monomial d c) = monomial (doubleSecond d) c := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  have h0 : sqT (X 0) = u := by simp [sqT]
  have h1 : sqT (X 1) = t ^ (2 : ℕ) := by simp [sqT]
  have hC : sqT (C c) = C c := by simp [sqT]
  simp only [map_mul, map_pow, h0, h1, hC, ← pow_mul]
  have hs0 : doubleSecond d 0 = d 0 := by simp [doubleSecond]
  have hs1 : doubleSecond d 1 = 2 * d 1 := by simp [doubleSecond]
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, hs0, hs1]

theorem coeff_sqT_doubleSecond (G : MvPolynomial (Fin 2) ℚ) (d : Fin 2 →₀ ℕ) :
    (sqT G).coeff (doubleSecond d) = G.coeff d := by
  induction G using MvPolynomial.induction_on' with
  | monomial d' c =>
    rw [sqT_monomial, coeff_monomial, coeff_monomial]
    simp [doubleSecond_injective.eq_iff]
  | add p q hp hq =>
    simp [hp, hq]

theorem sqT_injective : Function.Injective sqT := by
  intro G₁ G₂ h
  ext d
  rw [← coeff_sqT_doubleSecond G₁ d, ← coeff_sqT_doubleSecond G₂ d, h]

/-- **Kernel of `cuspParam` (`ker_cuspParam_eq_span_delta`):** The kernel of the cuspidal
parametrization `(P, Q, R) ↦ (u, t², t³)` is the principal ideal `Ideal.span {Δ}`. -/
theorem ker_cuspParam_eq_span_delta :
    RingHom.ker cuspParam.toRingHom = Ideal.span ({Δ} : Set (MvPolynomial (Fin 3) ℚ)) := by
  ext F
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Ideal.mem_span_singleton]
  constructor
  · intro hF
    obtain ⟨G₀, G₁, H, rfl⟩ := exists_mod_delta_decomp F
    have h1 : sqT G₀ + t ^ (3 : ℕ) * sqT G₁ = 0 := by
      have hmap := hF
      simp only [map_add, map_mul, cuspParam_embedPQ, cuspParam_delta, zero_mul, add_zero] at hmap
      have hR : cuspParam R = t ^ (3 : ℕ) := by simp [cuspParam, R]
      rwa [hR] at hmap
    have h2 : sqT G₀ - t ^ (3 : ℕ) * sqT G₁ = 0 := by
      have hneg := congrArg negT h1
      have ht : negT t = -t := by simp [negT, t]
      simp only [map_add, map_mul, map_pow, map_zero, negT_sqT, ht] at hneg
      linear_combination hneg
    have hG₀_sq : sqT G₀ = 0 := by
      have hsum : (2 : MvPolynomial (Fin 2) ℚ) * sqT G₀ = 0 := by
        linear_combination h1 + h2
      have h2ne : (2 : MvPolynomial (Fin 2) ℚ) ≠ 0 := by
        intro h0
        have := congrArg (eval (![0, 1] : Fin 2 → ℚ)) h0
        simp at this
      exact (mul_eq_zero.mp hsum).resolve_left h2ne
    have hG₁_sq : sqT G₁ = 0 := by
      have hsub : (2 : MvPolynomial (Fin 2) ℚ) * t ^ (3 : ℕ) * sqT G₁ = 0 := by
        linear_combination h1 - h2
      have h2t_ne : (2 : MvPolynomial (Fin 2) ℚ) * t ^ (3 : ℕ) ≠ 0 := by
        intro h0
        have := congrArg (eval (![0, 1] : Fin 2 → ℚ)) h0
        simp [t] at this
      exact (mul_eq_zero.mp hsub).resolve_left h2t_ne
    have hG₀ : G₀ = 0 := sqT_injective (hG₀_sq.trans (map_zero sqT).symm)
    have hG₁ : G₁ = 0 := sqT_injective (hG₁_sq.trans (map_zero sqT).symm)
    refine ⟨H, ?_⟩
    simp [hG₀, hG₁]
  · rintro ⟨H, rfl⟩
    simp [cuspParam_delta]

theorem cuspParam_eq_zero_iff_delta_dvd (F : MvPolynomial (Fin 3) ℚ) :
    cuspParam F = 0 ↔ Δ ∣ F := by
  have h := Ideal.ext_iff.mp ker_cuspParam_eq_span_delta F
  simpa [RingHom.mem_ker, Ideal.mem_span_singleton] using h

/-- Dehomogenization at `t = 1`: `(u, t) ↦ (X, 1) ∈ ℚ[X]`. -/
noncomputable def dehomog : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial ℚ :=
  aeval ![Polynomial.X, 1]

/-- Univariate cuspidal specialization `cuspPoly : (P, Q, R) ↦ (X, 1, 1) ∈ ℚ[X]`. -/
noncomputable def cuspPoly : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] Polynomial ℚ :=
  dehomog.comp cuspParam

/-- Rehomogenization of a univariate polynomial in `ℚ[X]` to degree `m` in `ℚ[u, t]`. -/
noncomputable def rehomog (m : ℕ) (p : Polynomial ℚ) : MvPolynomial (Fin 2) ℚ :=
  p.sum (fun a c => C c * u ^ a * t ^ (m - a))

theorem cuspParam_monomial (d : Fin 3 →₀ ℕ) (r : ℚ) :
    cuspParam (monomial d r) = C r * u ^ (d 0) * t ^ (2 * d 1 + 3 * d 2) := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  have h0 : cuspParam (X 0) = u := by simp [cuspParam]
  have h1 : cuspParam (X 1) = t ^ (2 : ℕ) := by simp [cuspParam]
  have h2 : cuspParam (X 2) = t ^ (3 : ℕ) := by simp [cuspParam]
  have hC : cuspParam (C r) = C r := by simp [cuspParam]
  simp only [map_mul, map_pow, h0, h1, h2, hC, pow_add, ← pow_mul]
  ring

theorem cuspPoly_monomial (d : Fin 3 →₀ ℕ) (r : ℚ) :
    cuspPoly (monomial d r) = Polynomial.monomial (d 0) r := by
  rw [cuspPoly, AlgHom.comp_apply, cuspParam_monomial]
  have hu : dehomog u = Polynomial.X := by simp [dehomog, u]
  have ht : dehomog t = 1 := by simp [dehomog, t]
  have hC : dehomog (C r) = Polynomial.C r := by simp [dehomog]
  simp only [map_mul, map_pow, hu, ht, hC, one_pow, mul_one, Polynomial.C_mul_X_pow_eq_monomial]

/-- On any weighted-homogeneous `G` of weight `w`, `rehomog (w / 2)` recovers `cuspParam G`
from its univariate specialization `cuspPoly G`. -/
theorem rehomog_cuspPoly {G : MvPolynomial (Fin 3) ℚ} {w : ℕ} (hG : WH G w) :
    rehomog (w / 2) (cuspPoly G) = cuspParam G := by
  induction hG using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero =>
    simp [rehomog]
  | add p q hp hq ihp ihq =>
    rw [map_add, map_add, ← ihp, ← ihq, rehomog]
    exact Polynomial.sum_add_index (cuspPoly p) (cuspPoly q) _
      (fun _ => by simp) (fun _ _ _ => by simp [add_mul])
  | monomial d r hr =>
    have hw : 2 * d 0 + 4 * d 1 + 6 * d 2 = w := by rw [← weight_wt_apply, hr]
    have hsub : w / 2 - d 0 = 2 * d 1 + 3 * d 2 := by omega
    simp [cuspPoly_monomial, cuspParam_monomial, rehomog, hsub]

/-- For weighted-homogeneous `G` of weight `w`, `cuspPoly G = 0 ↔ Δ ∣ G`. -/
theorem cuspPoly_eq_zero_iff_delta_dvd {G : MvPolynomial (Fin 3) ℚ} {w : ℕ} (hG : WH G w) :
    cuspPoly G = 0 ↔ Δ ∣ G := by
  rw [← cuspParam_eq_zero_iff_delta_dvd]
  constructor
  · intro h0
    rw [← rehomog_cuspPoly hG, h0, rehomog, Polynomial.sum_zero_index]
  · intro h0
    rw [cuspPoly, AlgHom.comp_apply, h0, map_zero]

/-- For weighted-homogeneous `G` of weight `w`, `2 * (cuspPoly G).natDegree ≤ w`. -/
theorem natDegree_cuspPoly_mul_two_le {G : MvPolynomial (Fin 3) ℚ} {w : ℕ} (hG : WH G w) :
    2 * (cuspPoly G).natDegree ≤ w := by
  induction hG using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero =>
    simp
  | add p q hp hq ihp ihq =>
    rw [map_add]
    have hdeg := Polynomial.natDegree_add_le (cuspPoly p) (cuspPoly q)
    omega
  | monomial d r hr =>
    have hw : 2 * d 0 + 4 * d 1 + 6 * d 2 = w := by rw [← weight_wt_apply, hr]
    rw [cuspPoly_monomial]
    have hdeg := Polynomial.natDegree_monomial_le (a := r) (m := d 0)
    omega

/-- **Univariate ODE Specialization at `t = 1` (`cuspPoly_ramanujanDeriv`):**
For weighted-homogeneous `G` of weight `w` and `h = cuspPoly G ∈ ℚ[X]`,
`12 * cuspPoly (ramanujanDeriv G) = (X - 1) * (w * h - (X - 1) * h')`. -/
theorem cuspPoly_ramanujanDeriv {G : MvPolynomial (Fin 3) ℚ} {w : ℕ} (hG : WH G w) :
    (12 : Polynomial ℚ) * cuspPoly (ramanujanDeriv G) =
      (Polynomial.X - 1) *
        ((w : Polynomial ℚ) * cuspPoly G - (Polynomial.X - 1) * (cuspPoly G).derivative) := by
  induction hG using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero =>
    simp
  | add p q hp hq ihp ihq =>
    rw [map_add ramanujanDeriv, map_add cuspPoly, mul_add, ihp, ihq,
      map_add cuspPoly, Polynomial.derivative_add]
    ring
  | monomial d r hr =>
    have hw : 2 * d 0 + 4 * d 1 + 6 * d 2 = w := by rw [← weight_wt_apply, hr]
    have hmono : monomial d r = C r * P ^ (d 0) * Q ^ (d 1) * R ^ (d 2) := by
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
      simp [P, Q, R, mul_assoc]
    have hD : ramanujanDeriv (monomial d r) =
        C r * (ramanujanDeriv (P ^ (d 0)) * Q ^ (d 1) * R ^ (d 2) +
               P ^ (d 0) * ramanujanDeriv (Q ^ (d 1)) * R ^ (d 2) +
               P ^ (d 0) * Q ^ (d 1) * ramanujanDeriv (R ^ (d 2))) := by
      rw [hmono]
      have hC0 : ramanujanDeriv (C r) = 0 := by
        rw [← algebraMap_eq, Derivation.map_algebraMap]
      simp only [Derivation.leibniz, hC0, smul_eq_mul]
      ring
    have hP0 : cuspPoly P = Polynomial.X := by simp [cuspPoly, cuspParam, dehomog, P, u]
    have hQ0 : cuspPoly Q = 1 := by simp [cuspPoly, cuspParam, dehomog, Q, t]
    have hR0 : cuspPoly R = 1 := by simp [cuspPoly, cuspParam, dehomog, R, t]
    have hC0 : cuspPoly (C r) = Polynomial.C r := by simp [cuspPoly, cuspParam, dehomog]
    have hDP : (12 : Polynomial ℚ) * cuspPoly (ramanujanDeriv P) = Polynomial.X ^ (2 : ℕ) - 1 := by
      have h12 : (12 : Polynomial ℚ) * Polynomial.C (1 / 12) = 1 := by
        rw [← Polynomial.C_ofNat, ← Polynomial.C_mul]; norm_num
      rw [ramanujanDeriv_P, map_smul, map_sub, map_pow, hP0, hQ0,
        Polynomial.smul_eq_C_mul, ← mul_assoc, h12, one_mul]
    have hDQ : (12 : Polynomial ℚ) * cuspPoly (ramanujanDeriv Q) = 4 * (Polynomial.X - 1) := by
      have h4 : (12 : Polynomial ℚ) * Polynomial.C (1 / 3) = 4 := by
        rw [← Polynomial.C_ofNat, ← Polynomial.C_mul]; norm_num; exact Polynomial.C_ofNat 4
      rw [ramanujanDeriv_Q, map_smul, map_sub, map_mul, hP0, hQ0, hR0, mul_one,
        Polynomial.smul_eq_C_mul, ← mul_assoc, h4]
    have hDR : (12 : Polynomial ℚ) * cuspPoly (ramanujanDeriv R) = 6 * (Polynomial.X - 1) := by
      have h6 : (12 : Polynomial ℚ) * Polynomial.C (1 / 2) = 6 := by
        rw [← Polynomial.C_ofNat, ← Polynomial.C_mul]; norm_num; exact Polynomial.C_ofNat 6
      rw [ramanujanDeriv_R, map_smul, map_sub, map_mul, map_pow, hP0, hQ0, hR0, mul_one, one_pow,
        Polynomial.smul_eq_C_mul, ← mul_assoc, h6]
    have hXP : (d 0 : Polynomial ℚ) * Polynomial.X * Polynomial.X ^ (d 0 - 1) =
        (d 0 : Polynomial ℚ) * Polynomial.X ^ (d 0) := by
      rcases eq_or_ne (d 0) 0 with h0 | h0
      · simp [h0]
      · have h1 : Polynomial.X * Polynomial.X ^ (d 0 - 1) =
            (Polynomial.X : Polynomial ℚ) ^ (d 0) := by
          rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
        rw [mul_assoc, h1]
    rw [cuspPoly_monomial, Polynomial.derivative_monomial,
      ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      hD]
    simp only [Derivation.leibniz_pow, smul_eq_mul,
      map_mul, map_add, map_pow, nsmul_eq_mul, hP0, hQ0, hR0, hC0, one_pow, mul_one,
      map_natCast]
    have hw' : (w : Polynomial ℚ) =
        2 * (d 0 : Polynomial ℚ) + 4 * (d 1 : Polynomial ℚ) + 6 * (d 2 : Polynomial ℚ) := by
      rw [← hw]
      push_cast
      ring
    rw [hw']
    linear_combination
      Polynomial.C r * (d 0 : Polynomial ℚ) * Polynomial.X ^ (d 0 - 1) * hDP +
      Polynomial.C r * Polynomial.X ^ (d 0) * (d 1 : Polynomial ℚ) * hDQ +
      Polynomial.C r * Polynomial.X ^ (d 0) * (d 2 : Polynomial ℚ) * hDR +
      2 * Polynomial.C r * (Polynomial.X - 1) * hXP

theorem polynomial_X_sub_one_ne_zero : (Polynomial.X - 1 : Polynomial ℚ) ≠ 0 :=
  Polynomial.X_sub_C_ne_zero 1

/-- **Univariate ODE Root-Multiplicity Elimination (`ode_at_one_forces_zero`):**
If `g ∈ ℚ[X]` (`g ≠ 0`) satisfies `(X - 1) * (C α * g - (X - 1) * g') = C β * X * g`, then
dividing out the root multiplicity `r ≤ deg g` of `X = 1` forces `β = 0` and `α = r`. -/
theorem ode_at_one_forces_zero :
    ∀ (n : ℕ) (g : Polynomial ℚ) (α β : ℚ),
      g ≠ 0 → g.natDegree ≤ n →
      (Polynomial.X - 1) * (Polynomial.C α * g - (Polynomial.X - 1) * g.derivative) =
        Polynomial.C β * Polynomial.X * g →
      β = 0 ∧ ∃ r ≤ g.natDegree, α = (r : ℚ) := by
  intro n
  induction n with
  | zero =>
    intro g α β hg hdeg hode
    have h0 : g.eval 1 ≠ 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)] at hg ⊢
      simpa using hg
    have hev1 := congrArg (Polynomial.eval 1) hode
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_C, sub_self, zero_mul, mul_one] at hev1
    have hβ : β = 0 := (mul_eq_zero.mp hev1.symm).resolve_right h0
    rw [hβ, Polynomial.C_0, zero_mul, zero_mul] at hode
    have hode2 := mul_left_cancel₀ polynomial_X_sub_one_ne_zero
      (hode.trans (mul_zero (Polynomial.X - 1)).symm)
    have hev2 := congrArg (Polynomial.eval 1) hode2
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, sub_self, zero_mul, sub_zero] at hev2
    have hα : α = 0 := (mul_eq_zero.mp hev2).resolve_right h0
    exact ⟨hβ, 0, Nat.zero_le _, by simp [hα]⟩
  | succ n ih =>
    intro g α β hg hdeg hode
    by_cases h0 : g.eval 1 = 0
    · have hdvd : (Polynomial.X - 1) ∣ g := by
        simpa using Polynomial.dvd_iff_isRoot.mpr h0
      rcases hdvd with ⟨g₁, rfl⟩
      have hg₁ : g₁ ≠ 0 := right_ne_zero_of_mul hg
      have hdeg1 : ((Polynomial.X - 1) * g₁).natDegree = g₁.natDegree + 1 := by
        rw [Polynomial.natDegree_mul polynomial_X_sub_one_ne_zero hg₁]
        have : (Polynomial.X - 1 : Polynomial ℚ).natDegree = 1 :=
          Polynomial.natDegree_X_sub_C 1
        omega
      have hdeg_g₁ : g₁.natDegree ≤ n := by omega
      have hder : ((Polynomial.X - 1) * g₁).derivative =
          g₁ + (Polynomial.X - 1) * g₁.derivative := by
        rw [Polynomial.derivative_mul]
        simp
      have hode_g₁ :
          (Polynomial.X - 1) *
            ((Polynomial.X - 1) *
              (Polynomial.C (α - 1) * g₁ - (Polynomial.X - 1) * g₁.derivative)) =
          (Polynomial.X - 1) * (Polynomial.C β * Polynomial.X * g₁) := by
        have hstep := hode
        rw [hder] at hstep
        rw [map_sub, Polynomial.C_1]
        linear_combination hstep
      have hode_g₁' := mul_left_cancel₀ polynomial_X_sub_one_ne_zero hode_g₁
      rcases ih g₁ (α - 1) β hg₁ hdeg_g₁ hode_g₁' with ⟨hβ, r₁, hr₁, hα₁⟩
      refine ⟨hβ, r₁ + 1, by omega, ?_⟩
      push_cast
      linarith
    · have hev1 := congrArg (Polynomial.eval 1) hode
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_C, sub_self, zero_mul, mul_one] at hev1
      have hβ : β = 0 := (mul_eq_zero.mp hev1.symm).resolve_right h0
      rw [hβ, Polynomial.C_0, zero_mul, zero_mul] at hode
      have hode2 := mul_left_cancel₀ polynomial_X_sub_one_ne_zero
        (hode.trans (mul_zero (Polynomial.X - 1)).symm)
      have hev2 := congrArg (Polynomial.eval 1) hode2
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one, sub_self, zero_mul, sub_zero] at hev2
      have hα : α = 0 := (mul_eq_zero.mp hev2).resolve_right h0
      exact ⟨hβ, 0, Nat.zero_le _, by simp [hα]⟩

/-- **Core Cuspidal Elimination Lemma:** If `G ∈ ℚ[P, Q, R]` is weighted-homogeneous of weight `w`,
not divisible by `Δ`, and satisfies `ramanujanDeriv G = C c' * P * G`, then `w = 0`, `c' = 0`,
and `G` is a nonzero rational constant. -/
theorem weighted_not_delta_dvd_forces_constant {G : MvPolynomial (Fin 3) ℚ} {w : ℕ} {c' : ℚ}
    (hG : WH G w) (hndvd : ¬ (Δ ∣ G)) (hD : ramanujanDeriv G = C c' * P * G) :
    w = 0 ∧ c' = 0 ∧ G = C (G.coeff 0) ∧ G.coeff 0 ≠ 0 := by
  have hh_ne : cuspPoly G ≠ 0 := by
    rwa [Ne, cuspPoly_eq_zero_iff_delta_dvd hG]
  have hdeg2 : 2 * (cuspPoly G).natDegree ≤ w := natDegree_cuspPoly_mul_two_le hG
  have hode :
      (Polynomial.X - 1) *
        (Polynomial.C (w : ℚ) * cuspPoly G - (Polynomial.X - 1) * (cuspPoly G).derivative) =
      Polynomial.C (12 * c') * Polynomial.X * cuspPoly G := by
    have h1 := (cuspPoly_ramanujanDeriv hG).symm
    rw [← Polynomial.C_eq_natCast] at h1
    rw [h1, hD, map_mul, map_mul]
    have hP0 : cuspPoly P = Polynomial.X := by simp [cuspPoly, cuspParam, dehomog, P, u]
    have hC0 : cuspPoly (C c') = Polynomial.C c' := by simp [cuspPoly, cuspParam, dehomog]
    rw [hP0, hC0, Polynomial.C_mul]
    have h12 : (12 : Polynomial ℚ) = Polynomial.C 12 := by
      simpa using (Polynomial.C_ofNat 12).symm
    rw [h12]
    ring
  obtain ⟨hβ, r, hr_le, hα⟩ :=
    ode_at_one_forces_zero (cuspPoly G).natDegree (cuspPoly G) (w : ℚ) (12 * c')
      hh_ne le_rfl hode
  have hc' : c' = 0 := by linarith
  have hwr : w = r := by exact_mod_cast hα
  have hw0 : w = 0 := by omega
  have hG0 : WH G 0 := hw0 ▸ hG
  have hGC : G = C (G.coeff 0) := eq_C_of_WH_zero hG0
  have hcoeff_ne : G.coeff 0 ≠ 0 := by
    intro h0
    apply hndvd
    rw [hGC, h0, map_zero]
    exact dvd_zero Δ
  exact ⟨hw0, hc', hGC, hcoeff_ne⟩

/-- **Weighted-Homogeneous Darboux Classification:** Every nonzero weighted-homogeneous
`G ∈ ℚ[P, Q, R]` of weight `w` satisfying `ramanujanDeriv G = C c' * P * G` has the form
`G = C α * Δ ^ k` with `α ≠ 0`, `w = 12 * k`, and `c' = k`. -/
theorem weighted_darboux_classification :
    ∀ (w : ℕ) {G : MvPolynomial (Fin 3) ℚ} {c' : ℚ},
      WH G w → G ≠ 0 → ramanujanDeriv G = C c' * P * G →
      ∃ (α : ℚ) (k : ℕ), α ≠ 0 ∧ w = 12 * k ∧ c' = (k : ℚ) ∧ G = C α * Δ ^ k := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro G c' hG hG_ne hD
    by_cases hdvd : Δ ∣ G
    · rcases hdvd with ⟨G₁, rfl⟩
      have hG₁_ne : G₁ ≠ 0 := right_ne_zero_of_mul hG_ne
      obtain ⟨hw12, hWH₁⟩ := WH_of_delta_mul hG hG₁_ne
      have hD₁ : ramanujanDeriv G₁ = C (c' - 1) * P * G₁ := by
        have hstep : Δ * ramanujanDeriv G₁ = Δ * (C (c' - 1) * P * G₁) := by
          have hleib : ramanujanDeriv (Δ * G₁) = Δ * ramanujanDeriv G₁ + G₁ * (P * Δ) := by
            rw [Derivation.leibniz, ramanujanDeriv_delta, smul_eq_mul, smul_eq_mul]
          rw [hD] at hleib
          rw [map_sub, C_1]
          linear_combination -hleib
        exact mul_left_cancel₀ delta_ne_zero hstep
      obtain ⟨α, k₁, hα, hw₁, hc₁, hG₁_eq⟩ :=
        ih (w - 12) (by omega) hWH₁ hG₁_ne hD₁
      refine ⟨α, k₁ + 1, hα, by omega, ?_, ?_⟩
      · push_cast
        linarith
      · rw [hG₁_eq, pow_succ]
        ring
    · obtain ⟨hw0, hc', hGC, hcoeff_ne⟩ :=
        weighted_not_delta_dvd_forces_constant hG hdvd hD
      refine ⟨G.coeff 0, 0, hcoeff_ne, by omega, by simp [hc'], ?_⟩
      simpa using hGC

/-- Forward formula: `ramanujanDeriv (C c * Δ ^ k) = (C (k : ℚ) * P) * (C c * Δ ^ k)`. -/
theorem ramanujanDeriv_C_mul_delta_pow (c : ℚ) (k : ℕ) :
    ramanujanDeriv (C c * Δ ^ k) = (C (k : ℚ) * P) * (C c * Δ ^ k) := by
  have hC0 : ramanujanDeriv (C c) = 0 := by
    rw [← algebraMap_eq, Derivation.map_algebraMap]
  rw [Derivation.leibniz, hC0, smul_zero, add_zero, smul_eq_mul]
  cases k with
  | zero => simp
  | succ m =>
    rw [Derivation.leibniz_pow, ramanujanDeriv_delta, Nat.add_sub_cancel, nsmul_eq_mul,
      ← C_eq_natCast, pow_succ Δ m]
    ring

/-- **Complete Darboux & Eigenvalue Classification (`ramanujanDeriv_eq_mul_iff`, No Homogeneity
Assumed):** For any nonzero `F ∈ ℚ[P, Q, R]` and any `L ∈ ℚ[P, Q, R]`,
`ramanujanDeriv F = L * F` if and only if `F = C c * Δ ^ k` and `L = C (k : ℚ) * P`
for some `c ≠ 0` and `k : ℕ`. -/
theorem ramanujanDeriv_eq_mul_iff {F L : MvPolynomial (Fin 3) ℚ} (hF : F ≠ 0) :
    ramanujanDeriv F = L * F ↔
      ∃ (c : ℚ) (k : ℕ), c ≠ 0 ∧ F = C c * Δ ^ k ∧ L = C (k : ℚ) * P := by
  constructor
  · intro hD
    obtain ⟨c₁, rfl⟩ := cofactor_is_C_mul_P hF hD
    have hcomp_ne : wtComp (wtMax F) F ≠ 0 := wtComp_wtMax_ne_zero hF
    have hcomp_WH : WH (wtComp (wtMax F) F) (wtMax F) :=
      weightedHomogeneousComponent_isWeightedHomogeneous (wtMax F) F
    have hcomp_D : ramanujanDeriv (wtComp (wtMax F) F) = C c₁ * P * wtComp (wtMax F) F :=
      ramanujanDeriv_wtComp_eq_of_eq_C_mul_P hD (wtMax F)
    obtain ⟨α, k, hα, hw_max, hc₁, htop_eq⟩ :=
      weighted_darboux_classification (wtMax F) hcomp_WH hcomp_ne hcomp_D
    have hother_zero : ∀ w : ℕ, w ≠ wtMax F → wtComp w F = 0 := by
      intro w hw_ne
      by_contra hw_nz
      have hWH_w : WH (wtComp w F) w :=
        weightedHomogeneousComponent_isWeightedHomogeneous w F
      have hD_w : ramanujanDeriv (wtComp w F) = C c₁ * P * wtComp w F :=
        ramanujanDeriv_wtComp_eq_of_eq_C_mul_P hD w
      obtain ⟨_, k', _, hw', hc₁', _⟩ :=
        weighted_darboux_classification w hWH_w hw_nz hD_w
      have hk_eq : k' = k := by
        have : (k' : ℚ) = (k : ℚ) := hc₁'.symm.trans hc₁
        exact_mod_cast this
      exact hw_ne (by omega)
    have hF_eq : F = C α * Δ ^ k :=
      (eq_wtComp_of_forall_ne_eq_zero hother_zero).trans htop_eq
    exact ⟨α, k, hα, hF_eq, by rw [hc₁]⟩
  · rintro ⟨c, k, _, rfl, rfl⟩
    exact ramanujanDeriv_C_mul_delta_pow c k

/-! ## Part 3. Corollaries & `O3` True-Negative / Sharpness Witnesses -/

/-- **Corollary 1 (`ramanujan_darboux_iff`, Nesterenko 1996 Lemma 3.1 Darboux Polynomials):**
A nonzero polynomial `F ∈ ℚ[P, Q, R]` divides `ramanujanDeriv F` if and only if
`F = C c * Δ ^ k` for some `c ≠ 0` and `k : ℕ`. -/
theorem ramanujan_darboux_iff {F : MvPolynomial (Fin 3) ℚ} (hF : F ≠ 0) :
    F ∣ ramanujanDeriv F ↔ ∃ (c : ℚ) (k : ℕ), c ≠ 0 ∧ F = C c * Δ ^ k := by
  constructor
  · rintro ⟨L, hL⟩
    rw [mul_comm] at hL
    obtain ⟨c, k, hc, hF_eq, _⟩ := (ramanujanDeriv_eq_mul_iff hF).mp hL
    exact ⟨c, k, hc, hF_eq⟩
  · rintro ⟨c, k, _, rfl⟩
    refine ⟨C (k : ℚ) * P, ?_⟩
    rw [ramanujanDeriv_C_mul_delta_pow]
    ring

/-- For `c ≠ 0`, `C c` is a unit in `ℚ[P, Q, R]` and `C c * Δ` is associated to `Δ`. -/
theorem associated_C_mul_delta_of_ne_zero {c : ℚ} (hc : c ≠ 0) :
    Associated (C c * Δ) Δ := by
  have h : Associated Δ (C c * Δ) := by
    refine ⟨Units.map C.toMonoidHom (Units.mk0 c hc), ?_⟩
    simp [mul_comm]
  exact h.symm

/-- **Corollary 2 (`ramanujan_irreducible_darboux_iff`):** For any irreducible polynomial
`F ∈ ℚ[P, Q, R]`, `F ∣ ramanujanDeriv F` if and only if `Associated F Δ`. -/
theorem ramanujan_irreducible_darboux_iff {F : MvPolynomial (Fin 3) ℚ} (hF : Irreducible F) :
    F ∣ ramanujanDeriv F ↔ Associated F Δ := by
  constructor
  · intro hdvd
    obtain ⟨c, k, hc, hF_eq⟩ := (ramanujan_darboux_iff hF.ne_zero).mp hdvd
    have huC : IsUnit (C c : MvPolynomial (Fin 3) ℚ) :=
      (Units.map C.toMonoidHom (Units.mk0 c hc)).isUnit
    match k with
    | 0 =>
      exfalso
      rw [pow_zero, mul_one] at hF_eq
      exact hF.not_isUnit (hF_eq ▸ huC)
    | 1 =>
      rw [pow_one] at hF_eq
      rw [hF_eq]
      exact associated_C_mul_delta_of_ne_zero hc
    | m + 2 =>
      exfalso
      have hfac : F = (C c * Δ ^ (m + 1)) * Δ := by
        rw [hF_eq, pow_succ]
        ring
      rcases hF.isUnit_or_isUnit hfac with hu1 | hu2
      · have hu_delta : IsUnit Δ := by
          refine isUnit_of_dvd_unit ⟨C c * Δ ^ m, ?_⟩ hu1
          rw [pow_succ']
          ring
        exact delta_irreducible.not_isUnit hu_delta
      · exact delta_irreducible.not_isUnit hu2
  · intro hassoc
    have hmem : F ∈ Ideal.span ({Δ} : Set (MvPolynomial (Fin 3) ℚ)) :=
      Ideal.mem_span_singleton.mpr hassoc.symm.dvd
    have hDmem : ramanujanDeriv F ∈ Ideal.span ({Δ} : Set (MvPolynomial (Fin 3) ℚ)) :=
      delta_ideal_invariant F hmem
    exact dvd_trans hassoc.dvd (Ideal.mem_span_singleton.mp hDmem)

/-- **Corollary 3 (`unique_principal_invariant_prime_ideal`, Nesterenko 1996 Lemma 3.1):**
`Ideal.span {Δ}` is the unique nonzero principal `ramanujanDeriv`-invariant prime ideal of
`ℚ[P, Q, R]`. -/
theorem unique_principal_invariant_prime_ideal (F : MvPolynomial (Fin 3) ℚ) :
    ((Ideal.span ({F} : Set (MvPolynomial (Fin 3) ℚ))).IsPrime ∧ F ≠ 0 ∧
      ∀ g ∈ Ideal.span ({F} : Set (MvPolynomial (Fin 3) ℚ)),
        ramanujanDeriv g ∈ Ideal.span ({F} : Set (MvPolynomial (Fin 3) ℚ))) ↔
      Ideal.span ({F} : Set (MvPolynomial (Fin 3) ℚ)) =
        Ideal.span ({Δ} : Set (MvPolynomial (Fin 3) ℚ)) := by
  constructor
  · rintro ⟨hprime, hF_ne, hinv⟩
    have hF_irr : Irreducible F :=
      ((Ideal.span_singleton_prime hF_ne).mp hprime).irreducible
    have hdvd : F ∣ ramanujanDeriv F :=
      Ideal.mem_span_singleton.mp (hinv F (Ideal.subset_span (Set.mem_singleton F)))
    have hassoc : Associated F Δ :=
      (ramanujan_irreducible_darboux_iff hF_irr).mp hdvd
    exact Ideal.span_singleton_eq_span_singleton.mpr hassoc
  · intro heq
    have hF_ne : F ≠ 0 := by
      rintro rfl
      have hmem : Δ ∈ Ideal.span ({(0 : MvPolynomial (Fin 3) ℚ)} : Set (MvPolynomial (Fin 3) ℚ)) := by
        rw [heq]
        exact Ideal.subset_span (Set.mem_singleton Δ)
      rw [Ideal.mem_span_singleton, zero_dvd_iff] at hmem
      exact delta_ne_zero hmem
    rw [heq]
    exact ⟨delta_ideal_isPrime, hF_ne, delta_ideal_invariant⟩

/-- **Corollary 4 (`isRelPrime_ramanujanDeriv_of_irreducible`, Coprimality for Nesterenko
Elimination):** Every irreducible polynomial `F ∈ ℚ[P, Q, R]` not associated to `Δ` is relatively
prime to its Ramanujan derivative `ramanujanDeriv F`. -/
theorem isRelPrime_ramanujanDeriv_of_irreducible {F : MvPolynomial (Fin 3) ℚ}
    (hF : Irreducible F) (hnot : ¬ Associated F Δ) :
    IsRelPrime F (ramanujanDeriv F) :=
  hF.isRelPrime_iff_not_dvd.mpr (mt (ramanujan_irreducible_darboux_iff hF).mp hnot)

/-! ### Concrete `O3` True-Negative & Hypothesis-Necessity Witnesses -/

/-- `O3` True-Negative Witness 1: `P` is not a Darboux polynomial (`¬ (P ∣ ramanujanDeriv P)`). -/
theorem o3_not_dvd_ramanujanDeriv_P : ¬ (P ∣ ramanujanDeriv P) := by
  rintro ⟨L, hL⟩
  have hev := congrArg (eval (![0, 1, 0] : Fin 3 → ℚ)) hL
  rw [ramanujanDeriv_P] at hev
  simp [P, Q] at hev

/-- `O3` True-Negative Witness 2: `Q` is not a Darboux polynomial (`¬ (Q ∣ ramanujanDeriv Q)`). -/
theorem o3_not_dvd_ramanujanDeriv_Q : ¬ (Q ∣ ramanujanDeriv Q) := by
  rintro ⟨L, hL⟩
  have hev := congrArg (eval (![0, 0, 1] : Fin 3 → ℚ)) hL
  rw [ramanujanDeriv_Q] at hev
  simp [P, Q, R] at hev

/-- `O3` True-Negative Witness 3: `R` is not a Darboux polynomial (`¬ (R ∣ ramanujanDeriv R)`). -/
theorem o3_not_dvd_ramanujanDeriv_R : ¬ (R ∣ ramanujanDeriv R) := by
  rintro ⟨L, hL⟩
  have hev := congrArg (eval (![0, 1, 0] : Fin 3 → ℚ)) hL
  rw [ramanujanDeriv_R] at hev
  simp [P, Q, R] at hev

/-- `O3` True-Negative Witness 4: `P² - Q` (`= 12 * ramanujanDeriv P`) is not a Darboux polynomial
(`¬ ((P² - Q) ∣ ramanujanDeriv (P² - Q))`). -/
theorem o3_not_dvd_ramanujanDeriv_P_sq_sub_Q :
    ¬ ((P ^ (2 : ℕ) - Q) ∣ ramanujanDeriv (P ^ (2 : ℕ) - Q)) := by
  rintro ⟨L, hL⟩
  have hev := congrArg (eval (![1, 1, 0] : Fin 3 → ℚ)) hL
  have hD : ramanujanDeriv (P ^ (2 : ℕ) - Q) =
      (2 : ℕ) • (P * ramanujanDeriv P) - ramanujanDeriv Q := by
    rw [map_sub, Derivation.leibniz_pow]
    simp
  rw [hD, ramanujanDeriv_P, ramanujanDeriv_Q] at hev
  simp [P, Q, R] at hev

/-- `O3` Cuspidal Quotient Witness 5a: On the cuspidal quotient ring `(ℚ[u, t], cuspDeriv)`,
`u - t` satisfies `cuspDeriv (u - t) = (1/12) • (u - t)²`, so `(u - t) ∣ cuspDeriv (u - t)` is an
extra Darboux polynomial on the cusp locus `Δ = 0`. -/
theorem o3_cuspDeriv_u_sub_t :
    cuspDeriv (u - t) = ((1 : ℚ) / 12) • (u - t) ^ (2 : ℕ) ∧
      (u - t) ∣ cuspDeriv (u - t) := by
  have hC6 : (C ((1 : ℚ) / 6) : MvPolynomial (Fin 2) ℚ) = 2 * C (1 / 12) := by
    rw [← map_ofNat C, ← map_mul]; norm_num
  refine ⟨?_, u_sub_t_dvd_cuspDeriv (u - t)⟩
  rw [map_sub, cuspDeriv_u, cuspDeriv_t]
  simp only [Algebra.smul_def, ← C_eq_algebraMap, hC6]
  ring

/-- Exponent `(d 0, 2 * d 1 + 3 * d 2)` in `ℚ[u, t]` produced by `cuspParam` on `monomial d r`. -/
noncomputable def cuspExp (d : Fin 3 →₀ ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (d 0) + Finsupp.single 1 (2 * d 1 + 3 * d 2)

/-- `O3` Cuspidal Quotient Witness 5b: Every polynomial in `Set.range cuspParam` has vanishing
linear `t`-coefficient `coeff (Finsupp.single 1 1)`, so neither `t` nor the cuspidal Darboux
polynomial `u - t` lies in `Set.range cuspParam`. -/
theorem coeff_single_one_one_cuspParam (F : MvPolynomial (Fin 3) ℚ) :
    (cuspParam F).coeff (Finsupp.single 1 1) = 0 := by
  induction F using MvPolynomial.induction_on' with
  | monomial d r =>
    rw [cuspParam_monomial]
    have hmono : C r * u ^ (d 0) * t ^ (2 * d 1 + 3 * d 2) =
        monomial (cuspExp d) r := by
      have hs0 : cuspExp d 0 = d 0 := by simp [cuspExp]
      have hs1 : cuspExp d 1 = 2 * d 1 + 3 * d 2 := by simp [cuspExp]
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
        hs0, hs1, mul_assoc]
    rw [hmono, coeff_monomial, ite_eq_right]
    intro h
    have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
    simp [cuspExp] at h1
    omega
  | add p q hp hq =>
    simp [hp, hq]

theorem o3_u_sub_t_notMem_range_cuspParam :
    u - t ∉ Set.range cuspParam := by
  rintro ⟨F, hF⟩
  have hcoeff := coeff_single_one_one_cuspParam F
  rw [hF] at hcoeff
  have hne : (Finsupp.single (0 : Fin 2) 1) ≠ Finsupp.single 1 1 := by
    intro h
    have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
    simp at h0
  have hut : (u - t).coeff (Finsupp.single 1 1) = -1 := by
    simp [u, t, X, coeff_monomial, hne]
  linarith

/-- `O3` Cuspidal Quotient Witness 5c: No Darboux polynomial `F ∈ ℚ[P, Q, R]` with `cuspParam F ≠ 0`
can lift `u - t` even up to divisibility (`¬ ((u - t) ∣ cuspParam F)`). -/
theorem o3_no_darboux_lift_of_u_sub_t {F : MvPolynomial (Fin 3) ℚ}
    (hdarb : F ∣ ramanujanDeriv F) (hnz : cuspParam F ≠ 0) :
    ¬ ((u - t) ∣ cuspParam F) := by
  have hF_ne : F ≠ 0 := by
    rintro rfl
    exact hnz (map_zero cuspParam)
  obtain ⟨c, k, hc, rfl⟩ := (ramanujan_darboux_iff hF_ne).mp hdarb
  cases k with
  | zero =>
    rintro ⟨H, hH⟩
    have hev := congrArg (eval (![1, 1] : Fin 2 → ℚ)) hH
    simp [cuspParam, u, t] at hev
    exact hc hev
  | succ m =>
    exfalso
    apply hnz
    simp [pow_succ, cuspParam_delta]

/-- The height-2 rational normal cuspidal curve ideal `⟨Q - P², R - P³⟩` in `ℚ[P, Q, R]`. -/
noncomputable def cuspCurveIdeal : Ideal (MvPolynomial (Fin 3) ℚ) :=
  Ideal.span ({Q - P ^ (2 : ℕ), R - P ^ (3 : ℕ)} : Set (MvPolynomial (Fin 3) ℚ))

theorem Q_sub_P_sq_mem_cuspCurveIdeal : Q - P ^ (2 : ℕ) ∈ cuspCurveIdeal :=
  Ideal.subset_span (by simp)

theorem R_sub_P_cube_mem_cuspCurveIdeal : R - P ^ (3 : ℕ) ∈ cuspCurveIdeal :=
  Ideal.subset_span (by simp)

/-- `Δ = Q³ - R²` lies in the height-2 cuspidal curve ideal `⟨Q - P², R - P³⟩`. -/
theorem delta_mem_cuspCurveIdeal : Δ ∈ cuspCurveIdeal := by
  have hdecomp : Δ = (Q ^ (2 : ℕ) + Q * P ^ (2 : ℕ) + P ^ (4 : ℕ)) * (Q - P ^ (2 : ℕ)) -
      (R + P ^ (3 : ℕ)) * (R - P ^ (3 : ℕ)) := by
    dsimp only [Δ]
    ring
  rw [hdecomp]
  exact Submodule.sub_mem _
    (Ideal.mul_mem_left _ _ Q_sub_P_sq_mem_cuspCurveIdeal)
    (Ideal.mul_mem_left _ _ R_sub_P_cube_mem_cuspCurveIdeal)

/-- `O3` Height-2 Sharpness Witness 6 (`o3_cusp_curve_invariant`): The height-2 prime ideal
`cuspCurveIdeal = Ideal.span {Q - P², R - P³}` is a proper `ramanujanDeriv`-invariant ideal
strictly larger than `Ideal.span {Δ}`, proving that the principal (height-1) hypothesis in
`unique_principal_invariant_prime_ideal` is strictly necessary. -/
theorem o3_cusp_curve_invariant :
    (∀ f ∈ cuspCurveIdeal, ramanujanDeriv f ∈ cuspCurveIdeal) ∧
      (1 : MvPolynomial (Fin 3) ℚ) ∉ cuspCurveIdeal ∧
      cuspCurveIdeal ≠ Ideal.span ({Δ} : Set (MvPolynomial (Fin 3) ℚ)) := by
  have hC6 : (C ((1 : ℚ) / 6) : MvPolynomial (Fin 3) ℚ) = 2 * C (1 / 12) := by
    rw [← map_ofNat C, ← map_mul]; norm_num
  have hC4 : (C ((1 : ℚ) / 4) : MvPolynomial (Fin 3) ℚ) = 3 * C (1 / 12) := by
    rw [← map_ofNat C, ← map_mul]; norm_num
  have hC3 : (C ((1 : ℚ) / 3) : MvPolynomial (Fin 3) ℚ) = 4 * C (1 / 12) := by
    rw [← map_ofNat C, ← map_mul]; norm_num
  have hC2 : (C ((1 : ℚ) / 2) : MvPolynomial (Fin 3) ℚ) = 6 * C (1 / 12) := by
    rw [← map_ofNat C, ← map_mul]; norm_num
  have hD1 : ramanujanDeriv (Q - P ^ (2 : ℕ)) ∈ cuspCurveIdeal := by
    have h1 : ramanujanDeriv (Q - P ^ (2 : ℕ)) =
        (C ((1 : ℚ) / 2) * P) * (Q - P ^ (2 : ℕ)) -
          C ((1 : ℚ) / 3) * (R - P ^ (3 : ℕ)) := by
      rw [map_sub, Derivation.leibniz_pow, ramanujanDeriv_Q, ramanujanDeriv_P]
      simp only [Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
      simp only [Algebra.smul_def, ← C_eq_algebraMap, hC2, hC3]
      ring
    rw [h1]
    exact Submodule.sub_mem _
      (Ideal.mul_mem_left _ _ Q_sub_P_sq_mem_cuspCurveIdeal)
      (Ideal.mul_mem_left _ _ R_sub_P_cube_mem_cuspCurveIdeal)
  have hD2 : ramanujanDeriv (R - P ^ (3 : ℕ)) ∈ cuspCurveIdeal := by
    have h2 : ramanujanDeriv (R - P ^ (3 : ℕ)) =
        -(C ((1 : ℚ) / 4) * (2 * Q + P ^ (2 : ℕ))) * (Q - P ^ (2 : ℕ)) +
          (C ((1 : ℚ) / 2) * P) * (R - P ^ (3 : ℕ)) := by
      rw [map_sub, Derivation.leibniz_pow, ramanujanDeriv_R, ramanujanDeriv_P]
      simp only [Nat.reduceSub, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
      simp only [Algebra.smul_def, ← C_eq_algebraMap, hC4, hC2]
      ring
    rw [h2]
    exact Submodule.add_mem _
      (Ideal.mul_mem_left _ _ Q_sub_P_sq_mem_cuspCurveIdeal)
      (Ideal.mul_mem_left _ _ R_sub_P_cube_mem_cuspCurveIdeal)
  have hinv : ∀ f ∈ cuspCurveIdeal, ramanujanDeriv f ∈ cuspCurveIdeal := by
    intro f hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx'
      · exact hD1
      · rcases Set.mem_singleton_iff.mp hx' with rfl
        exact hD2
    · simp
    · intro x y _ _ ihx ihy
      rw [map_add]
      exact Submodule.add_mem _ ihx ihy
    · intro a x hx ihx
      rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact Submodule.add_mem _
        (Ideal.mul_mem_left _ a ihx)
        (Ideal.mul_mem_right (ramanujanDeriv a) _ hx)
  have hev_ones : ∀ f ∈ cuspCurveIdeal, eval (![1, 1, 1] : Fin 3 → ℚ) f = 0 := by
    intro f hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx'
      · simp [P, Q]
      · rcases Set.mem_singleton_iff.mp hx' with rfl
        simp [P, R]
    · simp
    · intro x y _ _ ihx ihy
      simp [ihx, ihy]
    · intro a x _ ihx
      simp [ihx]
  refine ⟨hinv, ?_, ?_⟩
  · intro h1
    have := hev_ones 1 h1
    norm_num at this
  · intro heq
    have hmem : Q - P ^ (2 : ℕ) ∈ Ideal.span ({Δ} : Set (MvPolynomial (Fin 3) ℚ)) :=
      heq ▸ Q_sub_P_sq_mem_cuspCurveIdeal
    rw [Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨g, hg⟩
    have hev := congrArg (eval (![0, 1, 1] : Fin 3 → ℚ)) hg
    simp [Δ, P, Q, R] at hev

end PiTower.RamanujanDarbouxUniqueness
