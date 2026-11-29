import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.IntermediateValue
import PiTower.Verified.PsdGramAndChebyshevHankel

/-!
# Zudilin's determinantal criterion for non-injective maps, and `log 3`
(`PiTower.Verified.ZudilinNonInjectiveAndLogThree`)

Clean-room Lean 4 module. Source: W. Zudilin, *A determinantal approach to irrationality*,
Constr. Approx. 45 (2017), 301-310 (arXiv:1507.05697): Proposition 2 in the one-dimensional
interval case, and the `log 3` half of Theorem 3. No theorem here uses a transcendence theorem
for the exponential function, an irrationality result on `π`, or the prime number theorem
(checked by a transitive constant-closure scan).

1. **Hankel positivity without injectivity.** For `w` continuous and positive on `[a, b]` and
   `u` continuous and **non-constant** on `[a, b]` (`∃ s t ∈ [a, b], u s ≠ u t`), the pushforward
   Hankel matrix `momentComp w u a b n` is positive definite for every `n`
   (`momentComp_posDef_of_nonconst`, `momentComp_det_pos_of_nonconst`). By the intermediate value
   theorem the image `u '' [a, b]` contains a non-degenerate interval, so a nonzero polynomial
   `P` has a point `x` with `P (u x) ≠ 0` (`exists_eval_ne_zero_of_nonconst`), and the continuous
   nonnegative integrand `w (P ∘ u)^2` has positive integral. `PsdGramAndChebyshevHankel` needed
   `Set.InjOn u (Set.Icc a b)` here; injectivity implies non-constancy (`exists_ne_of_injOn`).
2. **The criterion.** `irrational_of_moment_forms_of_det_pos` (from Hankel positivity alone),
   `irrational_of_moment_forms_nonconst` and `irrational_of_moment_forms_lcm_nonconst`:
   moments `∫ w u^k = α (θ γ_k - δ_k)`, `Den k` clearing `γ_k, δ_k`, `Den k ≤ K B^k`,
   `u([a, b]) ⊆ [c, d]` and `B^3 ((d - c)/4)^2 < 1` give `Irrational θ`. This is Zudilin's
   condition `ε Δ^(3/2) / 4 < 1` with `ε = d - c`, `Δ = B`.
3. **Zudilin's integrals for `log 3`.** `log3Weight x = 1/x`, `log3Map x = (x-1)(3-x)/x` on
   `[1, 3]`; `log_three_moment_forms`: `∫_1^3 (1/x) u^n dx = (log 3) γ_n - δ_n` with
   `γ_n = ∑_j C(n,j)^2 3^j ∈ ℤ` (`log3Gamma`) and
   `δ_n = -∑_{j,m} (-1)^(j+m) C(n,j) C(n,m) (3^j - 3^m)/(j - m) ∈ ℚ` (`log3Delta`), cleared by
   `lcmUpto n` alone (`lcmUpto_mul_log3Delta`): writing `u = (x - 1)(3 x⁻¹ - 1)`, the term
   `3^m x^(j-m-1)` integrates to `(3^j - 3^m)/(j - m)`, so no power of `3` is left in a
   denominator.
4. **`hankel_not_rat_log_three : Irrational (Real.log 3)`.** The map is not injective
   (`o3_log3Map_not_injOn`), non-constant (`log3Map_nonconst`), with image `[0, 4 - 2 √3]`
   (`log3Map_mapsTo`, `log3Map_sqrt_three`); the margin is
   `(149/50)^3 ((4 - 2 √3)/4)^2 < 1/2` (`log3_hankel_margin_lt_half`, value about `0.475`).
5. **O3 witnesses.** `o3_nonconst_needed` (Zudilin's example `ξ = 1`, `r_n = 2^(-n)`: constant
   map, every other hypothesis and the margin hold, `θ = 1` rational),
   `o3_lebesgue_rational_moments_margin_gt_one` (Zudilin's example `z(x) = x` on `[0, 1]`: every
   hypothesis but the margin holds, `θ = 0` rational), `o3_log3Map_not_injOn`,
   `o3_one_form_fails_log3_while_hankel_succeeds`, `o3_log3_moment_values`, `o3_log3_enclosure`
   (`56/51 < log 3 < 11/10` from the third moment alone).
6. **The classical one-form criterion fails on the same moments.**
   `o3_log3_one_form_not_tendsto_zero`: the integer linear forms `lcmUpto n * ∫_1^3 (1/x) u^n dx`
   do not tend to `0` (they are `≥ 153/25000` for even `n`, by `4^m ≤ (2m+1) lcmUpto (2m)` and
   `u ≥ 13/25` on `[8/5, 19/10]`), so `IrrationalityMeasureCertificate.irrational_of_linear_forms`
   cannot be applied to them.

Scope: Zudilin's hypothesis (d) allows a domain in `ℝ^m` with a positive measure. This module
treats an interval `[a, b] ⊂ ℝ` with a continuous positive density, which is the case needed for
`log 3`; the multi-dimensional case (his remarks on the `ζ(2)`, `ζ(3)` integrals) is not
formalized here.
-/

namespace PiTower.ZudilinNonInjectiveAndLogThree

open Matrix MeasureTheory Filter Topology Polynomial
open scoped MatrixOrder
open PiTower.HolonomyTaylorAndHankelBridge PiTower.ArcsinDenominatorAndS6
open PiTower.PsdGramAndChebyshevHankel

/-! ## Section 1: Pushforward Hankel positivity for a non-constant map -/

/-- An injective map on a non-degenerate interval is non-constant there, so the non-constancy
hypothesis used below is weaker than `Set.InjOn u (Set.Icc a b)`. -/
theorem exists_ne_of_injOn {u : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hinj : Set.InjOn u (Set.Icc a b)) :
    ∃ s ∈ Set.Icc a b, ∃ t ∈ Set.Icc a b, u s ≠ u t :=
  ⟨a, Set.left_mem_Icc.mpr hab.le, b, Set.right_mem_Icc.mpr hab.le, fun h =>
    hab.ne (hinj (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le) h)⟩

/-- A map that is non-constant on `[a, b]` forces `a < b`. -/
theorem lt_of_exists_ne_on_Icc {u : ℝ → ℝ} {a b : ℝ}
    (hnc : ∃ s ∈ Set.Icc a b, ∃ t ∈ Set.Icc a b, u s ≠ u t) : a < b := by
  obtain ⟨s, hs, t, ht, hst⟩ := hnc
  by_contra h
  push Not at h
  have hs' : s = a := le_antisymm (hs.2.trans h) hs.1
  have ht' : t = a := le_antisymm (ht.2.trans h) ht.1
  exact hst (by rw [hs', ht'])

/-- **Intermediate values:** if `u` is continuous on `[a, b]` and `s, t ∈ [a, b]`, the whole
interval between `u s` and `u t` lies in the image `u '' [a, b]`. -/
theorem uIcc_subset_image_Icc {u : ℝ → ℝ} {a b s t : ℝ} (hu : ContinuousOn u (Set.Icc a b))
    (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    Set.uIcc (u s) (u t) ⊆ u '' Set.Icc a b := by
  have hsub : Set.uIcc s t ⊆ Set.Icc a b := Set.uIcc_subset_Icc hs ht
  exact (intermediate_value_uIcc (hu.mono hsub)).trans (Set.image_mono hsub)

/-- A continuous non-constant map on `[a, b]` takes infinitely many values. -/
theorem infinite_image_of_nonconst {u : ℝ → ℝ} {a b : ℝ} (hu : ContinuousOn u (Set.Icc a b))
    (hnc : ∃ s ∈ Set.Icc a b, ∃ t ∈ Set.Icc a b, u s ≠ u t) :
    (u '' Set.Icc a b).Infinite := by
  obtain ⟨s, hs, t, ht, hst⟩ := hnc
  exact (Set.Icc_infinite (inf_lt_sup.mpr hst)).mono (uIcc_subset_image_Icc hu hs ht)

/-- A nonzero real polynomial does not vanish identically on the image of a continuous
non-constant map: some `x ∈ [a, b]` has `p (u x) ≠ 0`. -/
theorem exists_eval_ne_zero_of_nonconst {u : ℝ → ℝ} {a b : ℝ}
    (hu : ContinuousOn u (Set.Icc a b))
    (hnc : ∃ s ∈ Set.Icc a b, ∃ t ∈ Set.Icc a b, u s ≠ u t) {p : Polynomial ℝ} (hp : p ≠ 0) :
    ∃ x ∈ Set.Icc a b, p.eval (u x) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  refine infinite_image_of_nonconst hu hnc ((Polynomial.finite_setOfPred_isRoot hp).subset ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact hcon x hx

/-- **Strict positivity of the pushforward quadratic form for a non-constant map:** for a
continuous weight positive on `[a, b]` (`a < b`) and a continuous `u` that is non-constant on
`[a, b]` (no injectivity), `0 < vᵀ M v` for every nonzero `v`. -/
theorem momentComp_quadratic_form_pos_of_nonconst {w u : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw : ContinuousOn w (Set.Icc a b)) (hpos : ∀ t ∈ Set.Icc a b, 0 < w t)
    (hu : ContinuousOn u (Set.Icc a b))
    (hnc : ∃ s ∈ Set.Icc a b, ∃ t ∈ Set.Icc a b, u s ≠ u t) (n : ℕ)
    {v : Fin (n + 1) → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ (momentComp w u a b n *ᵥ v) := by
  rw [momentComp_quadratic_form hab.le hw hu]
  obtain ⟨x, hx, hne⟩ := exists_eval_ne_zero_of_nonconst hu hnc (vecPoly_ne_zero hv)
  rw [eval_vecPoly] at hne
  refine intervalIntegral.integral_pos hab
    (hw.mul ((continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (hu.pow _)).pow 2))
    (fun t ht => mul_nonneg (hpos t (Set.Ioc_subset_Icc_self ht)).le (sq_nonneg _))
    ⟨x, hx, mul_pos (hpos x hx) (lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hne).symm)⟩

/-- The pushforward Hankel matrix of a continuous non-constant map (positive continuous weight)
is positive definite. -/
theorem momentComp_posDef_of_nonconst {w u : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw : ContinuousOn w (Set.Icc a b)) (hpos : ∀ t ∈ Set.Icc a b, 0 < w t)
    (hu : ContinuousOn u (Set.Icc a b))
    (hnc : ∃ s ∈ Set.Icc a b, ∃ t ∈ Set.Icc a b, u s ≠ u t) (n : ℕ) :
    (momentComp w u a b n).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨momentComp_isHermitian w u a b n, fun v hv => ?_⟩
  simpa using momentComp_quadratic_form_pos_of_nonconst hab hw hpos hu hnc n hv

/-- **Pushforward Hankel determinant positivity without injectivity:**
`0 < det (∫ w * u^(i+j))` for every `n`, for `u` continuous and non-constant on `[a, b]`. -/
theorem momentComp_det_pos_of_nonconst {w u : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw : ContinuousOn w (Set.Icc a b)) (hpos : ∀ t ∈ Set.Icc a b, 0 < w t)
    (hu : ContinuousOn u (Set.Icc a b))
    (hnc : ∃ s ∈ Set.Icc a b, ∃ t ∈ Set.Icc a b, u s ≠ u t) (n : ℕ) :
    0 < (momentComp w u a b n).det :=
  (momentComp_posDef_of_nonconst hab hw hpos hu hnc n).det_pos

/-- **`hankel_comp_det_pos_and_chebyshev_bound_of_nonconst`:** for a non-constant map,
`0 < det M ≤ (∫ w)^(n+1) * 4^n * ((d - c)/4)^(n (n+1))`. -/
theorem hankel_comp_det_pos_and_chebyshev_bound_of_nonconst {w u : ℝ → ℝ} {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) (hw : ContinuousOn w (Set.Icc a b))
    (hpos : ∀ t ∈ Set.Icc a b, 0 < w t) (hu : ContinuousOn u (Set.Icc a b))
    (hnc : ∃ s ∈ Set.Icc a b, ∃ t ∈ Set.Icc a b, u s ≠ u t)
    (hmaps : Set.MapsTo u (Set.Icc a b) (Set.Icc c d)) (n : ℕ) :
    0 < (momentComp w u a b n).det ∧
      (momentComp w u a b n).det ≤
        (∫ t in a..b, w t) ^ (n + 1) * 4 ^ n * ((d - c) / 4) ^ (n * (n + 1)) :=
  ⟨momentComp_det_pos_of_nonconst hab hw hpos hu hnc n,
    momentComp_det_chebyshev_bound hab.le hcd hw (fun t ht => (hpos t ht).le) hu hmaps n⟩

/-! ## Section 2: The determinantal criterion without injectivity -/

/-- **Determinantal moment criterion from Hankel positivity
(`irrational_of_moment_forms_of_det_pos`):** let `w ≥ 0` and `u` be continuous on `[a, b]` with
`u([a, b]) ⊆ [c, d]` (`c < d`), and suppose every pushforward Hankel determinant is positive.
If the moments satisfy `∫ w u^k = α (θ γ_k - δ_k)` with `α ≠ 0`, where `Den k`
(divisibility-monotone, `Den k ≤ K B^k`) clears `γ_k, δ_k` into `ℤ`, and
`B^3 ((d - c)/4)^2 < 1`, then `θ` is irrational. Injectivity of `u` enters the criterion of
`PsdGramAndChebyshevHankel` only through this positivity. -/
theorem irrational_of_moment_forms_of_det_pos {θ : ℝ} {w u : ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c < d) (hw : ContinuousOn w (Set.Icc a b))
    (hwnn : ∀ t ∈ Set.Icc a b, 0 ≤ w t) (hu : ContinuousOn u (Set.Icc a b))
    (hmaps : Set.MapsTo u (Set.Icc a b) (Set.Icc c d))
    (hdet : ∀ n, 0 < (momentComp w u a b n).det)
    {α : ℝ} (hα : α ≠ 0) (γ δ : ℕ → ℝ)
    (hg : ∀ k, ∫ t in a..b, w t * u t ^ k = α * (θ * γ k - δ k))
    (Den : ℕ → ℕ) (hDpos : ∀ k, 0 < Den k) (hDdvd : ∀ k l, k ≤ l → Den k ∣ Den l)
    (hγ : ∀ k, ∃ z : ℤ, (Den k : ℝ) * γ k = z) (hδ : ∀ k, ∃ z : ℤ, (Den k : ℝ) * δ k = z)
    {K B : ℝ} (hB : 0 ≤ B) (hDle : ∀ k, (Den k : ℝ) ≤ K * B ^ k)
    (hmargin : B ^ 3 * ((d - c) / 4) ^ 2 < 1) : Irrational θ := by
  apply irrational_of_hankel_linear_forms γ δ Den hDpos hDdvd hγ hδ
  intro s _
  set W := ∫ t in a..b, w t with hWdef
  set ρ := (d - c) / 4 with hρdef
  have hρ : 0 ≤ ρ := by rw [hρdef]; linarith
  have hW : 0 ≤ W := intervalIntegral.integral_nonneg hab fun t ht => hwnn t ht
  have hK : 0 ≤ K := by
    have := hDle 0
    rw [pow_zero, mul_one] at this
    exact (Nat.cast_nonneg _).trans this
  set y : ℝ := s * K * W * |α|⁻¹ with hydef
  have hy : 0 ≤ y := by positivity
  set τ : ℝ := B ^ 3 * ρ ^ 2 with hτdef
  obtain ⟨n, hn⟩ := exists_pow_mul_pow_sq_lt_one (show 0 ≤ 16 * y ^ 2 by positivity)
    (show 0 ≤ τ by positivity) hmargin
  set A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun i j : Fin (n + 1) => θ * γ (i + j) - δ (i + j) with hAdef
  have hA : A = α⁻¹ • momentComp w u a b n := by
    ext i j
    simp only [hAdef, momentComp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hg]
    field_simp
  have hAdet : A.det = α⁻¹ ^ (n + 1) * (momentComp w u a b n).det := by
    rw [hA, det_smul, Fintype.card_fin]
  have hMpos : 0 < (momentComp w u a b n).det := hdet n
  have hMle : (momentComp w u a b n).det ≤ W ^ (n + 1) * 4 ^ n * ρ ^ (n * (n + 1)) :=
    momentComp_det_chebyshev_bound hab hcd hw hwnn hu hmaps n
  refine ⟨n, ?_, ?_⟩
  · rw [hAdet]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hα)) hMpos.ne'
  -- bound the clearing factor
  have hprod : ∏ i : Fin (n + 1), (Den (n + i) : ℝ) ≤
      K ^ (n + 1) * B ^ (∑ i : Fin (n + 1), (n + (i : ℕ))) := by
    calc ∏ i : Fin (n + 1), (Den (n + i) : ℝ) ≤ ∏ i : Fin (n + 1), (K * B ^ (n + (i : ℕ))) :=
          Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => hDle _)
      _ = K ^ (n + 1) * B ^ (∑ i : Fin (n + 1), (n + (i : ℕ))) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Finset.prod_pow_eq_pow_sum]
  set Sn := ∑ i : Fin (n + 1), (n + (i : ℕ)) with hSn
  have hS2 : 2 * Sn = 3 * (n * (n + 1)) := two_mul_sum_fin_add n
  have habsdet : |A.det| ≤ |α|⁻¹ ^ (n + 1) * (W ^ (n + 1) * 4 ^ n * ρ ^ (n * (n + 1))) := by
    rw [hAdet, abs_mul, abs_pow, abs_inv, abs_of_pos hMpos]
    exact mul_le_mul_of_nonneg_left hMle (by positivity)
  set P : ℝ := y ^ (n + 1) * 4 ^ n * (B ^ Sn * ρ ^ (n * (n + 1))) with hPdef
  have hle : (s : ℝ) ^ (n + 1) * (∏ i : Fin (n + 1), (Den (n + i) : ℝ)) * |A.det| ≤ P := by
    calc (s : ℝ) ^ (n + 1) * (∏ i : Fin (n + 1), (Den (n + i) : ℝ)) * |A.det|
        ≤ (s : ℝ) ^ (n + 1) * (K ^ (n + 1) * B ^ Sn) *
            (|α|⁻¹ ^ (n + 1) * (W ^ (n + 1) * 4 ^ n * ρ ^ (n * (n + 1)))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hprod (by positivity)) habsdet
            (abs_nonneg _) (by positivity)
      _ = P := by rw [hPdef, hydef]; ring
  have hP0 : 0 ≤ P := by positivity
  have hP2 : P ^ 2 ≤ (16 * y ^ 2) ^ (n + 1) * τ ^ (n * (n + 1)) := by
    have hBρ : (B ^ Sn * ρ ^ (n * (n + 1))) ^ 2 = τ ^ (n * (n + 1)) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm Sn 2, hS2, hτdef, mul_pow, ← pow_mul,
        ← pow_mul, mul_comm 2 (n * (n + 1))]
    have h16 : (16 : ℝ) ^ n ≤ 16 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
    calc P ^ 2 = (y ^ 2) ^ (n + 1) * 16 ^ n * τ ^ (n * (n + 1)) := by
          rw [hPdef, mul_pow, mul_pow, hBρ, ← pow_mul, ← pow_mul, ← pow_mul,
            show (16 : ℝ) = 4 ^ 2 by norm_num, ← pow_mul]
          ring
      _ ≤ (y ^ 2) ^ (n + 1) * 16 ^ (n + 1) * τ ^ (n * (n + 1)) := by
          gcongr
      _ = (16 * y ^ 2) ^ (n + 1) * τ ^ (n * (n + 1)) := by rw [mul_pow]; ring
  have hP1 : P < 1 := by
    by_contra h
    push Not at h
    nlinarith
  exact lt_of_le_of_lt hle hP1

/-- **Zudilin's Proposition 2 on an interval, for a non-constant map
(`irrational_of_moment_forms_nonconst`):** let `w` be continuous and positive on `[a, b]`
(`a < b`) and `u` continuous and **non-constant** on `[a, b]` (no injectivity), with
`u([a, b]) ⊆ [c, d]` (`c < d`). Suppose the moments satisfy `∫ w u^k = α (θ γ_k - δ_k)` with
`α ≠ 0`, where `Den k` (divisibility-monotone, `Den k ≤ K B^k`) clears `γ_k, δ_k` into `ℤ`.
If `B^3 ((d - c)/4)^2 < 1` (Zudilin's `ε Δ^(3/2) / 4 < 1` with `ε = d - c`, `Δ = B`), then `θ`
is irrational. -/
theorem irrational_of_moment_forms_nonconst {θ : ℝ} {w u : ℝ → ℝ} {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) (hw : ContinuousOn w (Set.Icc a b))
    (hpos : ∀ t ∈ Set.Icc a b, 0 < w t) (hu : ContinuousOn u (Set.Icc a b))
    (hnc : ∃ s ∈ Set.Icc a b, ∃ t ∈ Set.Icc a b, u s ≠ u t)
    (hmaps : Set.MapsTo u (Set.Icc a b) (Set.Icc c d))
    {α : ℝ} (hα : α ≠ 0) (γ δ : ℕ → ℝ)
    (hg : ∀ k, ∫ t in a..b, w t * u t ^ k = α * (θ * γ k - δ k))
    (Den : ℕ → ℕ) (hDpos : ∀ k, 0 < Den k) (hDdvd : ∀ k l, k ≤ l → Den k ∣ Den l)
    (hγ : ∀ k, ∃ z : ℤ, (Den k : ℝ) * γ k = z) (hδ : ∀ k, ∃ z : ℤ, (Den k : ℝ) * δ k = z)
    {K B : ℝ} (hB : 0 ≤ B) (hDle : ∀ k, (Den k : ℝ) ≤ K * B ^ k)
    (hmargin : B ^ 3 * ((d - c) / 4) ^ 2 < 1) : Irrational θ :=
  irrational_of_moment_forms_of_det_pos hab.le hcd hw (fun t ht => (hpos t ht).le) hu hmaps
    (momentComp_det_pos_of_nonconst hab hw hpos hu hnc) hα γ δ hg Den hDpos hDdvd hγ hδ hB hDle
    hmargin

/-- **`lcmUpto` corollary for a non-constant map (`irrational_of_moment_forms_lcm_nonconst`):**
with `lcmUpto k` clearing `γ_k, δ_k` (`lcmUpto k ≤ C (149/50)^k`, `ChebyshevSubThreeLcm`, no
prime number theorem), the margin is `(149/50)^3 ((d - c)/4)^2 < 1`. -/
theorem irrational_of_moment_forms_lcm_nonconst {θ : ℝ} {w u : ℝ → ℝ} {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) (hw : ContinuousOn w (Set.Icc a b))
    (hpos : ∀ t ∈ Set.Icc a b, 0 < w t) (hu : ContinuousOn u (Set.Icc a b))
    (hnc : ∃ s ∈ Set.Icc a b, ∃ t ∈ Set.Icc a b, u s ≠ u t)
    (hmaps : Set.MapsTo u (Set.Icc a b) (Set.Icc c d))
    {α : ℝ} (hα : α ≠ 0) (γ δ : ℕ → ℝ)
    (hg : ∀ k, ∫ t in a..b, w t * u t ^ k = α * (θ * γ k - δ k))
    (hγ : ∀ k, ∃ z : ℤ, (lcmUpto k : ℝ) * γ k = z) (hδ : ∀ k, ∃ z : ℤ, (lcmUpto k : ℝ) * δ k = z)
    (hmargin : ((149 : ℝ) / 50) ^ 3 * ((d - c) / 4) ^ 2 < 1) : Irrational θ :=
  irrational_of_moment_forms_nonconst hab hcd hw hpos hu hnc hmaps hα γ δ hg lcmUpto
    PiTower.HolonomyCauchyAndVandermonde.lcmUpto_pos (fun _ _ h => lcmUpto_dvd_of_le h) hγ hδ
    (by norm_num) (fun k => PiTower.ChebyshevSubThreeLcm.lcmUpto_cast_le_149_div_50_pow k) hmargin

/-- The injective criterion `PsdGramAndChebyshevHankel.irrational_of_moment_forms_geometric` is the
special case of `irrational_of_moment_forms_nonconst` in which `u` is injective on `[a, b]`. -/
theorem irrational_of_moment_forms_injOn {θ : ℝ} {w u : ℝ → ℝ} {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) (hw : ContinuousOn w (Set.Icc a b))
    (hpos : ∀ t ∈ Set.Icc a b, 0 < w t) (hu : ContinuousOn u (Set.Icc a b))
    (hinj : Set.InjOn u (Set.Icc a b)) (hmaps : Set.MapsTo u (Set.Icc a b) (Set.Icc c d))
    {α : ℝ} (hα : α ≠ 0) (γ δ : ℕ → ℝ)
    (hg : ∀ k, ∫ t in a..b, w t * u t ^ k = α * (θ * γ k - δ k))
    (Den : ℕ → ℕ) (hDpos : ∀ k, 0 < Den k) (hDdvd : ∀ k l, k ≤ l → Den k ∣ Den l)
    (hγ : ∀ k, ∃ z : ℤ, (Den k : ℝ) * γ k = z) (hδ : ∀ k, ∃ z : ℤ, (Den k : ℝ) * δ k = z)
    {K B : ℝ} (hB : 0 ≤ B) (hDle : ∀ k, (Den k : ℝ) ≤ K * B ^ k)
    (hmargin : B ^ 3 * ((d - c) / 4) ^ 2 < 1) : Irrational θ :=
  irrational_of_moment_forms_nonconst hab hcd hw hpos hu (exists_ne_of_injOn hab hinj) hmaps hα
    γ δ hg Den hDpos hDdvd hγ hδ hB hDle hmargin

/-! ## Section 3: Zudilin's integrals `∫_1^3 ((x-1)(3-x))^n / x^(n+1) dx` -/

/-- Zudilin's weight `1 / x` on `[1, 3]`. -/
noncomputable def log3Weight (x : ℝ) : ℝ := 1 / x

/-- Zudilin's folded map `(x - 1) (3 - x) / x` on `[1, 3]`: it vanishes at both endpoints and
has its maximum `4 - 2 √3 = (√3 - 1)^2` at `x = √3`. -/
noncomputable def log3Map (x : ℝ) : ℝ := (x - 1) * (3 - x) / x

/-- Coefficient of `log 3` in the `n`-th moment: `γ_n = ∑_{j ≤ n} C(n, j)^2 3^j`
(`1, 4, 22, 136, 886, ...`). -/
def log3Gamma (n : ℕ) : ℤ := ∑ j ∈ Finset.range (n + 1), (n.choose j : ℤ) ^ 2 * 3 ^ j

/-- Rational part of the `n`-th moment:
`δ_n = -∑_{j, m ≤ n} (-1)^(j+m) C(n, j) C(n, m) (3^j - 3^m) / (j - m)`
(`0, 4, 24, 448/3, 2920/3, ...`). The diagonal terms `j = m` vanish (zero numerator). -/
def log3Delta (n : ℕ) : ℚ :=
  -∑ j ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
    (-1) ^ (j + m) * (n.choose j : ℚ) * (n.choose m : ℚ) *
      ((3 ^ j - 3 ^ m) / ((j : ℚ) - (m : ℚ)))

/-- **Double binomial expansion of the integrand** (Zudilin, Section 3): for `x ≠ 0`,
`(1/x) ((x-1)(3-x)/x)^n = ∑_{j, m ≤ n} (-1)^(j+m) C(n,j) C(n,m) 3^m x^(j-m-1)`, from
`(x-1)(3-x)/x = (x - 1) (3 x⁻¹ - 1)`. -/
theorem log3_integrand_eq (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    log3Weight x * log3Map x ^ n =
      ∑ j ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
        ((-1) ^ (j + m) * (n.choose j : ℝ) * (n.choose m : ℝ)) *
          ((3 : ℝ) ^ m * x ^ ((j : ℤ) - (m : ℤ) - 1)) := by
  have hmap : log3Map x = (x - 1) * (3 * x⁻¹ - 1) := by
    unfold log3Map
    field_simp
  rw [hmap, mul_pow, sub_pow x 1 n, sub_pow (3 * x⁻¹) 1 n, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hsign : (-1 : ℝ) ^ (j + n) * (-1) ^ (m + n) = (-1) ^ (j + m) := by
    rw [← pow_add, show j + n + (m + n) = (j + m) + 2 * n by ring, pow_add, pow_mul]
    simp
  have hz : x ^ ((j : ℤ) - (m : ℤ) - 1) = x ^ j * x⁻¹ ^ m * x⁻¹ := by
    rw [zpow_sub₀ hx, zpow_sub₀ hx, zpow_natCast, zpow_natCast, zpow_one, inv_pow]
    field_simp
  rw [hz, ← hsign]
  simp only [log3Weight, mul_pow, one_pow, mul_one]
  ring

/-- **Termwise integral:** `3^m ∫_1^3 x^(j-m-1) dx` equals `3^j log 3` on the diagonal `j = m`
and `(3^j - 3^m)/(j - m)` off it. The factor `3^m` absorbs the negative power of `3` when
`j < m`, so only `|j - m| ≤ n` remains in the denominator. -/
theorem integral_log3_term (j m : ℕ) :
    (3 : ℝ) ^ m * ∫ x in (1 : ℝ)..3, x ^ ((j : ℤ) - (m : ℤ) - 1) =
      (if j = m then (3 : ℝ) ^ j * Real.log 3 else 0) +
        ((3 : ℝ) ^ j - 3 ^ m) / ((j : ℝ) - (m : ℝ)) := by
  by_cases h : j = m
  · subst h
    have he : ((j : ℤ) - (j : ℤ) - 1) = -1 := by ring
    rw [he]
    simp only [_root_.zpow_neg_one, ↓reduceIte]
    rw [integral_inv_of_pos one_pos (by norm_num : (0 : ℝ) < 3), div_one]
    simp
  · have h0 : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) 3 := Set.notMem_uIcc_of_lt one_pos (by norm_num)
    have hne : ((j : ℤ) - (m : ℤ) - 1) ≠ -1 := by omega
    have hd : (((j : ℤ) - (m : ℤ) - 1 : ℤ) : ℝ) + 1 = (j : ℝ) - (m : ℝ) := by
      push_cast
      ring
    have hjm : (j : ℝ) - (m : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
    have h3 : (3 : ℝ) ^ m ≠ 0 := by positivity
    simp only [h, ↓reduceIte]
    rw [zero_add, integral_zpow (Or.inr ⟨hne, h0⟩), hd, sub_add_cancel, _root_.one_zpow,
      zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]
    field_simp

/-- **Exact moment linear forms (`log_three_moment_forms`, Zudilin 2017, Section 3):** for every
`n`, `∫_1^3 (1/x) ((x-1)(3-x)/x)^n dx = (log 3) γ_n - δ_n` with `γ_n ∈ ℤ`, `δ_n ∈ ℚ`. -/
theorem log_three_moment_forms (n : ℕ) :
    ∫ x in (1 : ℝ)..3, log3Weight x * log3Map x ^ n =
      Real.log 3 * (log3Gamma n : ℝ) - (log3Delta n : ℝ) := by
  have h0 : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) 3 := Set.notMem_uIcc_of_lt one_pos (by norm_num)
  have hcongr : ∀ x ∈ Set.uIcc (1 : ℝ) 3, log3Weight x * log3Map x ^ n =
      ∑ p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
        ((-1) ^ (p.1 + p.2) * (n.choose p.1 : ℝ) * (n.choose p.2 : ℝ)) *
          ((3 : ℝ) ^ p.2 * x ^ ((p.1 : ℤ) - (p.2 : ℤ) - 1)) := by
    intro x hx
    rw [Finset.sum_product]
    exact log3_integrand_eq n (fun h => h0 (h ▸ hx))
  have hG : (log3Gamma n : ℝ) = ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) ^ 2 * 3 ^ j := by
    simp [log3Gamma]
  have hD : (log3Delta n : ℝ) = -∑ j ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
      (-1) ^ (j + m) * (n.choose j : ℝ) * (n.choose m : ℝ) *
        (((3 : ℝ) ^ j - 3 ^ m) / ((j : ℝ) - (m : ℝ))) := by
    simp [log3Delta]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_const_mul, integral_log3_term]
    rw [Finset.sum_product, hG, hD, sub_neg_eq_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq]
    simp only [hj, ↓reduceIte]
    rw [Even.neg_one_pow ⟨j, rfl⟩]
    ring
  · intro p _
    exact ((intervalIntegral.intervalIntegrable_zpow (Or.inr h0)).const_mul _).const_mul _

/-- Each off-diagonal coefficient `(3^j - 3^m)/(j - m)` (`j, m ≤ n`) is cleared by `lcmUpto n`. -/
theorem lcmUpto_mul_log3_term {n j m : ℕ} (hj : j ≤ n) (hm : m ≤ n) :
    ∃ z : ℤ, (lcmUpto n : ℚ) * (((3 : ℚ) ^ j - 3 ^ m) / ((j : ℚ) - (m : ℚ))) = z := by
  rcases lt_trichotomy j m with h | h | h
  · obtain ⟨q, hq⟩ := dvd_lcmUpto_of_le (k := m - j) (n := n) (by omega) (by omega)
    refine ⟨-((q : ℤ) * (3 ^ j - 3 ^ m)), ?_⟩
    have hne : (j : ℚ) - (m : ℚ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h.ne)
    rw [hq]
    push_cast [Nat.cast_sub h.le]
    field_simp
    ring
  · subst h
    exact ⟨0, by simp⟩
  · obtain ⟨q, hq⟩ := dvd_lcmUpto_of_le (k := j - m) (n := n) (by omega) (by omega)
    refine ⟨(q : ℤ) * (3 ^ j - 3 ^ m), ?_⟩
    have hne : (j : ℚ) - (m : ℚ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h.ne')
    rw [hq]
    push_cast [Nat.cast_sub h.le]
    field_simp

/-- **Denominators of the moments:** `lcmUpto n * δ_n ∈ ℤ`, with no extra power of `3`. -/
theorem lcmUpto_mul_log3Delta (n : ℕ) : ∃ z : ℤ, (lcmUpto n : ℚ) * log3Delta n = z := by
  have h := exists_int_mul_sum (Finset.range (n + 1)) (D := (lcmUpto n : ℚ))
    (x := fun j => ∑ m ∈ Finset.range (n + 1), (-1) ^ (j + m) * (n.choose j : ℚ) *
      (n.choose m : ℚ) * ((3 ^ j - 3 ^ m) / ((j : ℚ) - (m : ℚ))))
    (fun j hj => exists_int_mul_sum _ fun m hm => by
      obtain ⟨z, hz⟩ := lcmUpto_mul_log3_term (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
      refine ⟨(-1) ^ (j + m) * (n.choose j : ℤ) * (n.choose m : ℤ) * z, ?_⟩
      push_cast
      rw [← hz]
      ring)
  obtain ⟨z, hz⟩ := h
  refine ⟨-z, ?_⟩
  rw [log3Delta, mul_neg, hz]
  push_cast
  rfl

/-- Real-cast form of the `γ` clearing (`γ_n` is an integer). -/
theorem lcmUpto_mul_log3Gamma_real (n : ℕ) :
    ∃ z : ℤ, (lcmUpto n : ℝ) * ((log3Gamma n : ℤ) : ℝ) = z :=
  ⟨lcmUpto n * log3Gamma n, by push_cast; ring⟩

/-- Real-cast form of `lcmUpto_mul_log3Delta`. -/
theorem lcmUpto_mul_log3Delta_real (n : ℕ) :
    ∃ z : ℤ, (lcmUpto n : ℝ) * ((log3Delta n : ℚ) : ℝ) = z := by
  obtain ⟨z, hz⟩ := lcmUpto_mul_log3Delta n
  exact ⟨z, by exact_mod_cast congrArg (Rat.cast : ℚ → ℝ) hz⟩

/-! ## Section 4: Analytic data of the folded map and `Irrational (Real.log 3)` -/

theorem log3Weight_pos {x : ℝ} (hx : x ∈ Set.Icc (1 : ℝ) 3) : 0 < log3Weight x :=
  one_div_pos.mpr (lt_of_lt_of_le one_pos hx.1)

theorem continuousOn_log3Weight : ContinuousOn log3Weight (Set.Icc 1 3) := by
  unfold log3Weight
  exact continuousOn_const.div continuousOn_id fun x hx => (lt_of_lt_of_le one_pos hx.1).ne'

theorem continuousOn_log3Map : ContinuousOn log3Map (Set.Icc 1 3) := by
  unfold log3Map
  exact ((continuousOn_id.sub continuousOn_const).mul (continuousOn_const.sub continuousOn_id)).div
    continuousOn_id fun x hx => (lt_of_lt_of_le one_pos hx.1).ne'

theorem log3Map_one : log3Map 1 = 0 := by simp [log3Map]

theorem log3Map_three : log3Map 3 = 0 := by simp [log3Map]

theorem log3Map_two : log3Map 2 = 1 / 2 := by norm_num [log3Map]

theorem log3Map_nonneg {x : ℝ} (hx : x ∈ Set.Icc (1 : ℝ) 3) : 0 ≤ log3Map x :=
  div_nonneg (mul_nonneg (by linarith [hx.1]) (by linarith [hx.2])) (by linarith [hx.1])

/-- The folded map is **non-constant** on `[1, 3]` (`u(1) = 0 ≠ 1/2 = u(2)`). -/
theorem log3Map_nonconst :
    ∃ s ∈ Set.Icc (1 : ℝ) 3, ∃ t ∈ Set.Icc (1 : ℝ) 3, log3Map s ≠ log3Map t :=
  ⟨1, ⟨le_rfl, by norm_num⟩, 2, ⟨by norm_num, by norm_num⟩, by
    rw [log3Map_one, log3Map_two]; norm_num⟩

theorem sqrt_three_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-- Rational lower bound `1.732 < √3`. -/
theorem sqrt_three_gt : (1732 : ℝ) / 1000 < Real.sqrt 3 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1732 / 1000)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Rational upper bound `√3 < 1.733`. -/
theorem sqrt_three_lt : Real.sqrt 3 < (1733 : ℝ) / 1000 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-- **Image enclosure:** `u([1, 3]) ⊆ [0, 4 - 2 √3]`, from
`(4 - 2 √3) x - (x - 1)(3 - x) = (x - √3)^2 ≥ 0`. -/
theorem log3Map_mapsTo :
    Set.MapsTo log3Map (Set.Icc 1 3) (Set.Icc 0 (4 - 2 * Real.sqrt 3)) := by
  intro x hx
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx.1
  refine ⟨log3Map_nonneg hx, ?_⟩
  unfold log3Map
  rw [div_le_iff₀ hx0]
  nlinarith [sq_nonneg (x - Real.sqrt 3), sqrt_three_sq]

/-- The enclosure is attained: `u(√3) = 4 - 2 √3` (with `√3 ∈ [1, 3]`), so `[0, 4 - 2 √3]` is
exactly the image of `[1, 3]`. -/
theorem log3Map_sqrt_three : log3Map (Real.sqrt 3) = 4 - 2 * Real.sqrt 3 := by
  have hs : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  unfold log3Map
  rw [div_eq_iff hs]
  linear_combination sqrt_three_sq

theorem sqrt_three_mem_Icc : Real.sqrt 3 ∈ Set.Icc (1 : ℝ) 3 :=
  ⟨by linarith [sqrt_three_gt], by linarith [sqrt_three_lt]⟩

/-- The maximum in Zudilin's form: `4 - 2 √3 = (√3 - 1)^2`. -/
theorem four_sub_two_sqrt_three_eq : 4 - 2 * Real.sqrt 3 = (Real.sqrt 3 - 1) ^ 2 := by
  linear_combination (-1 : ℝ) * sqrt_three_sq

/-- **Hankel margin for `log 3`, with room to spare:**
`(149/50)^3 ((4 - 2 √3)/4)^2 < 1/2` (value about `0.475`). -/
theorem log3_hankel_margin_lt_half :
    ((149 : ℝ) / 50) ^ 3 * ((4 - 2 * Real.sqrt 3 - 0) / 4) ^ 2 < 1 / 2 := by
  have hs2 := sqrt_three_sq
  have hgt := sqrt_three_gt
  have e : ((149 : ℝ) / 50) ^ 3 * ((4 - 2 * Real.sqrt 3 - 0) / 4) ^ 2 =
      ((149 : ℝ) / 50) ^ 3 * (7 - 4 * Real.sqrt 3) / 4 := by
    linear_combination ((149 : ℝ) / 50) ^ 3 / 4 * hs2
  rw [e]
  linarith

theorem log3_hankel_margin :
    ((149 : ℝ) / 50) ^ 3 * ((4 - 2 * Real.sqrt 3 - 0) / 4) ^ 2 < 1 :=
  log3_hankel_margin_lt_half.trans (by norm_num)

/-- **`hankel_not_rat_log_three`: `log 3` is irrational** (Zudilin 2017, Theorem 3), by the
determinantal criterion for the non-injective map `(x-1)(3-x)/x` on `[1, 3]`. The proof uses
no transcendence theorem for the exponential function and no prime number theorem: the
denominators are bounded by `lcmUpto n ≤ C (149/50)^n` (`ChebyshevSubThreeLcm`). -/
theorem hankel_not_rat_log_three : Irrational (Real.log 3) :=
  irrational_of_moment_forms_lcm_nonconst (a := 1) (b := 3) (c := 0)
    (d := 4 - 2 * Real.sqrt 3) (by norm_num) (by linarith [sqrt_three_lt]) continuousOn_log3Weight
    (fun _ hx => log3Weight_pos hx) continuousOn_log3Map log3Map_nonconst log3Map_mapsTo
    one_ne_zero (fun k => ((log3Gamma k : ℤ) : ℝ)) (fun k => ((log3Delta k : ℚ) : ℝ))
    (fun k => by rw [log_three_moment_forms k, one_mul])
    lcmUpto_mul_log3Gamma_real lcmUpto_mul_log3Delta_real log3_hankel_margin

/-! ## Section 5: O3 hypothesis-necessity witnesses and structural comparison -/

/-- All hypotheses of `irrational_of_moment_forms_nonconst` other than the non-constancy of `u`
and the margin inequality `B^3 ((d - c)/4)^2 < 1`. Used to state the O3 witnesses below. -/
def MomentFormsData (θ : ℝ) (w u : ℝ → ℝ) (a b c d α : ℝ) (γ δ : ℕ → ℝ) (Den : ℕ → ℕ)
    (K B : ℝ) : Prop :=
  a < b ∧ c < d ∧ ContinuousOn w (Set.Icc a b) ∧ (∀ t ∈ Set.Icc a b, 0 < w t) ∧
    ContinuousOn u (Set.Icc a b) ∧ Set.MapsTo u (Set.Icc a b) (Set.Icc c d) ∧ α ≠ 0 ∧
    (∀ k, ∫ t in a..b, w t * u t ^ k = α * (θ * γ k - δ k)) ∧ (∀ k, 0 < Den k) ∧
    (∀ k l, k ≤ l → Den k ∣ Den l) ∧ (∀ k, ∃ z : ℤ, (Den k : ℝ) * γ k = z) ∧
    (∀ k, ∃ z : ℤ, (Den k : ℝ) * δ k = z) ∧ 0 ≤ B ∧ ∀ k, (Den k : ℝ) ≤ K * B ^ k

/-- `irrational_of_moment_forms_nonconst` restated through `MomentFormsData`: the data package,
non-constancy and the margin together give irrationality. -/
theorem irrational_of_momentFormsData {θ : ℝ} {w u : ℝ → ℝ} {a b c d α : ℝ} {γ δ : ℕ → ℝ}
    {Den : ℕ → ℕ} {K B : ℝ} (h : MomentFormsData θ w u a b c d α γ δ Den K B)
    (hnc : ∃ s ∈ Set.Icc a b, ∃ t ∈ Set.Icc a b, u s ≠ u t)
    (hmargin : B ^ 3 * ((d - c) / 4) ^ 2 < 1) : Irrational θ := by
  obtain ⟨hab, hcd, hw, hpos, hu, hmaps, hα, hg, hDpos, hDdvd, hγ, hδ, hB, hDle⟩ := h
  exact irrational_of_moment_forms_nonconst hab hcd hw hpos hu hnc hmaps hα γ δ hg Den hDpos
    hDdvd hγ hδ hB hDle hmargin

/-- **Non-vacuity:** the `log 3` data satisfies the full package. -/
theorem log3_momentFormsData :
    MomentFormsData (Real.log 3) log3Weight log3Map 1 3 0 (4 - 2 * Real.sqrt 3) 1
      (fun k => ((log3Gamma k : ℤ) : ℝ)) (fun k => ((log3Delta k : ℚ) : ℝ)) lcmUpto
      (PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) (149 / 50) :=
  ⟨by norm_num, by linarith [sqrt_three_lt], continuousOn_log3Weight,
    fun _ hx => log3Weight_pos hx, continuousOn_log3Map, log3Map_mapsTo, one_ne_zero,
    fun k => by rw [log_three_moment_forms k, one_mul],
    PiTower.HolonomyCauchyAndVandermonde.lcmUpto_pos, fun _ _ h => lcmUpto_dvd_of_le h,
    lcmUpto_mul_log3Gamma_real, lcmUpto_mul_log3Delta_real, by norm_num,
    fun k => PiTower.ChebyshevSubThreeLcm.lcmUpto_cast_le_149_div_50_pow k⟩

/-- **O3 (the injective criterion cannot be applied to `log 3`):** the folded map is not
injective on `[1, 3]` (`u(1) = 0 = u(3)`), so the hypothesis `Set.InjOn u (Set.Icc a b)` of
`PsdGramAndChebyshevHankel.irrational_of_moment_forms_lcm` fails for it. -/
theorem o3_log3Map_not_injOn : ¬ Set.InjOn log3Map (Set.Icc 1 3) := fun h => by
  have h13 := h (Set.left_mem_Icc.mpr (by norm_num)) (Set.right_mem_Icc.mpr (by norm_num))
    (log3Map_one.trans log3Map_three.symm)
  norm_num at h13

/-- **O3 (non-constancy is needed; Zudilin's example `ξ = 1`, `r_n = 2^(-n)`):** for the
constant map `u = 1/2` with weight `1` on `[0, 1]`, the moments are
`2^(-k) = 1 * 1 - (1 - 2^(-k))`, cleared by `Den k = 2^k ≤ 1 * 2^k`; the whole data package
holds and the margin is `2^3 ((1/2)/4)^2 = 1/8 < 1`, yet `θ = 1` is rational. Only
non-constancy fails. -/
theorem o3_nonconst_needed :
    MomentFormsData 1 (fun _ => 1) (fun _ => 1 / 2) 0 1 0 (1 / 2) 1 (fun _ => 1)
        (fun k => 1 - (1 / 2) ^ k) (fun k => 2 ^ k) 1 2 ∧
      (2 : ℝ) ^ 3 * ((1 / 2 - 0) / 4) ^ 2 < 1 ∧ ¬ Irrational (1 : ℝ) ∧
      ¬ ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
        (fun _ : ℝ => (1 : ℝ) / 2) s ≠ (fun _ : ℝ => (1 : ℝ) / 2) t := by
  refine ⟨⟨one_pos, by norm_num, continuousOn_const, fun _ _ => one_pos, continuousOn_const,
    fun _ _ => ⟨by norm_num, le_rfl⟩, one_ne_zero, fun k => ?_, fun k => by positivity,
    fun k l h => pow_dvd_pow 2 h, fun k => ⟨2 ^ k, by push_cast; ring⟩, fun k => ⟨2 ^ k - 1, ?_⟩,
    by norm_num, fun k => by push_cast; rw [one_mul]⟩, by norm_num, fun h => h ⟨1, by simp⟩, ?_⟩
  · simp
  · push_cast
    rw [mul_sub, mul_one, ← mul_pow]
    norm_num
  · rintro ⟨s, -, t, -, hst⟩
    exact hst rfl

/-- **O3 (the margin is needed; Zudilin's example `z(x) = x` on `[0, 1]`):** for the Lebesgue
moments `∫_0^1 t^k dt = 1/(k+1) = 0 * 0 - (-1/(k+1))`, cleared by `Den k = lcmUpto (k + 1)`
`≤ (C * 149/50) (149/50)^k`, the whole data package holds and `u = id` is non-constant (even
injective), yet `θ = 0` is rational. Only the margin fails: `(149/50)^3 (1/4)^2 > 1` (about
`1.654`). -/
theorem o3_lebesgue_rational_moments_margin_gt_one :
    MomentFormsData 0 (fun _ => 1) id 0 1 0 1 1 (fun _ => 0) (fun k => -(1 / ((k : ℝ) + 1)))
        (fun k => lcmUpto (k + 1))
        ((PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) * (149 / 50)) (149 / 50) ∧
      (∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1, id s ≠ id t) ∧
      ¬ Irrational (0 : ℝ) ∧ 1 < ((149 : ℝ) / 50) ^ 3 * ((1 - 0) / 4) ^ 2 := by
  refine ⟨⟨one_pos, one_pos, continuousOn_const, fun _ _ => one_pos, continuousOn_id,
    Set.mapsTo_id _, one_ne_zero, fun k => ?_,
    fun k => PiTower.HolonomyCauchyAndVandermonde.lcmUpto_pos _,
    fun k l h => lcmUpto_dvd_of_le (Nat.succ_le_succ h), fun k => ⟨0, by simp⟩, fun k => ?_,
    by norm_num, fun k => ?_⟩, ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, by simp⟩,
    fun h => h ⟨0, by simp⟩, by norm_num⟩
  · simp only [id, one_mul, zero_mul, zero_sub, neg_neg]
    rw [integral_pow]
    simp
  · obtain ⟨q, hq⟩ := dvd_lcmUpto_of_le (k := k + 1) (n := k + 1) (by omega) le_rfl
    refine ⟨-(q : ℤ), ?_⟩
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    show ((lcmUpto (k + 1) : ℕ) : ℝ) * -(1 / ((k : ℝ) + 1)) = ((-(q : ℤ) : ℤ) : ℝ)
    rw [hq]
    push_cast
    field_simp
  · have h := PiTower.ChebyshevSubThreeLcm.lcmUpto_cast_le_149_div_50_pow (k + 1)
    rw [pow_succ] at h
    show ((lcmUpto (k + 1) : ℕ) : ℝ) ≤
      (PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) * (149 / 50) * (149 / 50) ^ k
    linarith

/-- **1-form bound versus rank-2 Hankel margin (`o3_one_form_fails_log3_while_hankel_succeeds`):**
on the folded map, the sup-norm bound of the classical linear-forms criterion has base
`(sup u) * Δ > 1` both for `Δ = 271/100 < e` (the prime number theorem rate) and for
`Δ = 149/50`, so it gives no convergence to `0`; the Hankel margin is below `1/2`. -/
theorem o3_one_form_fails_log3_while_hankel_succeeds :
    1 < (4 - 2 * Real.sqrt 3) * (271 / 100) ∧ 1 < (4 - 2 * Real.sqrt 3) * (149 / 50) ∧
      ((149 : ℝ) / 50) ^ 3 * ((4 - 2 * Real.sqrt 3) / 4) ^ 2 < 1 / 2 := by
  have hlt := sqrt_three_lt
  refine ⟨by linarith, by linarith, ?_⟩
  have h := log3_hankel_margin_lt_half
  rwa [sub_zero] at h

/-- **O3 (explicit moment data):** the first coefficients `γ_n = 1, 4, 22, 136` and
`δ_n = 0, 4, 24, 448/3`; `δ_3 = 448/3` is not an integer, so the clearing by `lcmUpto n` is
not vacuous. -/
theorem o3_log3_moment_values :
    log3Gamma 0 = 1 ∧ log3Gamma 1 = 4 ∧ log3Gamma 2 = 22 ∧ log3Gamma 3 = 136 ∧
      log3Delta 0 = 0 ∧ log3Delta 1 = 4 ∧ log3Delta 2 = 24 ∧ log3Delta 3 = 448 / 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [log3Gamma, log3Delta, Finset.sum_range_succ, Nat.choose]

/-! ## Section 6: The classical one-form criterion fails on the same moments -/

/-- The central binomial coefficient divides `lcm(1, ..., 2m)`. -/
theorem centralBinom_dvd_lcmUpto (m : ℕ) : Nat.centralBinom m ∣ lcmUpto (2 * m) := by
  have hL : lcmUpto (2 * m) ≠ 0 := (PiTower.HolonomyCauchyAndVandermonde.lcmUpto_pos _).ne'
  rw [← Nat.factorization_prime_le_iff_dvd (Nat.centralBinom_ne_zero m) hL]
  intro p hp
  rw [Nat.centralBinom_eq_two_mul_choose]
  exact Nat.factorization_choose_le_log.trans
    ((hp.pow_dvd_iff_le_factorization hL).mp
      (PiTower.ChebyshevSubThreeLcm.pow_log_dvd_lcmUpto hp (2 * m)))

/-- Elementary lower bound `4^m ≤ (2m + 1) lcm(1, ..., 2m)`. -/
theorem four_pow_le_mul_lcmUpto (m : ℕ) : 4 ^ m ≤ (2 * m + 1) * lcmUpto (2 * m) :=
  (Nat.four_pow_le_two_mul_add_one_mul_centralBinom m).trans
    (Nat.mul_le_mul_left _ (Nat.le_of_dvd (PiTower.HolonomyCauchyAndVandermonde.lcmUpto_pos _)
      (centralBinom_dvd_lcmUpto m)))

/-- On `[8/5, 19/10]` the folded map is at least `13/25 > 1/2`. -/
theorem log3Map_ge_of_mem {x : ℝ} (hx : x ∈ Set.Icc ((8 : ℝ) / 5) (19 / 10)) :
    13 / 25 ≤ log3Map x := by
  have hx0 : 0 < x := by linarith [hx.1]
  unfold log3Map
  rw [le_div_iff₀ hx0]
  nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)]

theorem continuousOn_log3_integrand (n : ℕ) :
    ContinuousOn (fun x => log3Weight x * log3Map x ^ n) (Set.Icc 1 3) :=
  continuousOn_log3Weight.mul (continuousOn_log3Map.pow n)

theorem intervalIntegrable_log3_integrand (n : ℕ) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 3) : IntervalIntegrable (fun x => log3Weight x * log3Map x ^ n) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  exact (continuousOn_log3_integrand n).mono (Set.Icc_subset_Icc ha hb)

/-- **Lower bound for the moments:** `(3/20) (13/25)^n ≤ ∫_1^3 (1/x) u^n dx`. -/
theorem log3_moment_lower_bound (n : ℕ) :
    (3 : ℝ) / 20 * (13 / 25) ^ n ≤ ∫ x in (1 : ℝ)..3, log3Weight x * log3Map x ^ n := by
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (1 : ℝ) 3)]
      fun x => log3Weight x * log3Map x ^ n := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => ?_
    have hx' := Set.Ioc_subset_Icc_self hx
    exact mul_nonneg (log3Weight_pos hx').le (pow_nonneg (log3Map_nonneg hx') n)
  have hsub : ∫ x in (8 : ℝ) / 5..19 / 10, log3Weight x * log3Map x ^ n ≤
      ∫ x in (1 : ℝ)..3, log3Weight x * log3Map x ^ n :=
    intervalIntegral.integral_mono_interval (by norm_num) (by norm_num) (by norm_num) hnn
      (intervalIntegrable_log3_integrand n le_rfl (by norm_num) le_rfl)
  have hconst : ∫ _x in (8 : ℝ) / 5..19 / 10, (1 / 2 : ℝ) * (13 / 25) ^ n ≤
      ∫ x in (8 : ℝ) / 5..19 / 10, log3Weight x * log3Map x ^ n := by
    refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (intervalIntegrable_log3_integrand n (by norm_num) (by norm_num) (by norm_num))
      fun x hx => ?_
    have hx1 : x ∈ Set.Icc (1 : ℝ) 3 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hx0 : 0 < x := by linarith [hx.1]
    have hw : (1 : ℝ) / 2 ≤ log3Weight x := by
      unfold log3Weight
      rw [div_le_div_iff₀ (by norm_num) hx0]
      linarith [hx.2]
    exact mul_le_mul hw (pow_le_pow_left₀ (by norm_num) (log3Map_ge_of_mem hx) n)
      (by positivity) (log3Weight_pos hx1).le
  rw [intervalIntegral.integral_const, smul_eq_mul] at hconst
  calc (3 : ℝ) / 20 * (13 / 25) ^ n = (19 / 10 - 8 / 5) * (1 / 2 * (13 / 25) ^ n) := by ring
    _ ≤ ∫ x in (1 : ℝ)..3, log3Weight x * log3Map x ^ n := hconst.trans hsub

/-- **Upper bound for the moments:** `∫_1^3 (1/x) u^n dx ≤ (4 - 2 √3)^n log 3`. -/
theorem log3_moment_upper_bound (n : ℕ) :
    ∫ x in (1 : ℝ)..3, log3Weight x * log3Map x ^ n ≤
      (4 - 2 * Real.sqrt 3) ^ n * Real.log 3 := by
  have hW : ∫ x in (1 : ℝ)..3, log3Weight x * (4 - 2 * Real.sqrt 3) ^ n =
      (4 - 2 * Real.sqrt 3) ^ n * Real.log 3 := by
    rw [intervalIntegral.integral_mul_const]
    simp only [log3Weight]
    rw [integral_one_div_of_pos one_pos (by norm_num : (0 : ℝ) < 3), div_one, mul_comm]
  rw [← hW]
  refine intervalIntegral.integral_mono_on (by norm_num)
    (intervalIntegrable_log3_integrand n le_rfl (by norm_num) le_rfl) ?_ fun x hx => ?_
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 3)]
    exact continuousOn_log3Weight.mul continuousOn_const
  · exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (log3Map_nonneg hx) (log3Map_mapsTo hx).2 n) (log3Weight_pos hx).le

/-- **O3 (the moment forms are live):** the third moment `136 log 3 - 448/3`, squeezed between
`(3/20)(13/25)^3 > 0` and `(4 - 2 √3)^3 log 3`, gives `56/51 < log 3 < 11/10`
(`1.0980 < 1.0986 < 1.1`) with no library bound on `log 3`. -/
theorem o3_log3_enclosure : (56 : ℝ) / 51 < Real.log 3 ∧ Real.log 3 < 11 / 10 := by
  have hval : ∫ x in (1 : ℝ)..3, log3Weight x * log3Map x ^ 3 =
      Real.log 3 * 136 - 448 / 3 := by
    rw [log_three_moment_forms 3, o3_log3_moment_values.2.2.2.1,
      o3_log3_moment_values.2.2.2.2.2.2.2]
    norm_num
  have hlo := log3_moment_lower_bound 3
  have hhi := log3_moment_upper_bound 3
  rw [hval] at hlo hhi
  have hs2 := sqrt_three_sq
  have hgt := sqrt_three_gt
  have hcube : (4 - 2 * Real.sqrt 3) ^ 3 = 208 - 120 * Real.sqrt 3 := by
    linear_combination (48 - 8 * Real.sqrt 3) * hs2
  rw [hcube] at hhi
  have hL : (56 : ℝ) / 51 < Real.log 3 := by
    norm_num at hlo
    linarith
  refine ⟨hL, ?_⟩
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ Real.log 3 by linarith) (sub_nonneg.mpr hgt.le)]

/-- **The natural one-forms stay away from zero:** for every `m`,
`153/25000 ≤ lcmUpto (2m) * ∫_1^3 (1/x) u^(2m) dx`
(from `4^m ≤ (2m+1) lcmUpto (2m)`, `u ≥ 13/25` on `[8/5, 19/10]` and
`(4 * 169/625)^m ≥ 1 + 51 m/625`). -/
theorem log3_one_form_even_lower_bound (m : ℕ) :
    (153 : ℝ) / 25000 ≤
      (lcmUpto (2 * m) : ℝ) * ∫ x in (1 : ℝ)..3, log3Weight x * log3Map x ^ (2 * m) := by
  have h1 : (4 : ℝ) ^ m ≤ (2 * (m : ℝ) + 1) * (lcmUpto (2 * m) : ℝ) := by
    exact_mod_cast four_pow_le_mul_lcmUpto m
  have h2 := log3_moment_lower_bound (2 * m)
  have h3 : 1 + (m : ℝ) * (51 / 625) ≤ (1 + 51 / 625) ^ m :=
    one_add_mul_le_pow (by norm_num) m
  have hL : (0 : ℝ) ≤ (lcmUpto (2 * m) : ℝ) := Nat.cast_nonneg _
  have hpow : ((13 : ℝ) / 25) ^ (2 * m) = (169 / 625) ^ m := by
    rw [pow_mul]
    norm_num
  have h4 : (4 : ℝ) ^ m * (169 / 625) ^ m = (1 + 51 / 625) ^ m := by
    rw [← mul_pow]
    norm_num
  rw [hpow] at h2
  set L := (lcmUpto (2 * m) : ℝ) with hLdef
  set q := ((169 : ℝ) / 625) ^ m with hqdef
  have hq : 0 ≤ q := by positivity
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h5 : 1 + (m : ℝ) * (51 / 625) ≤ (2 * (m : ℝ) + 1) * (L * q) := by
    calc 1 + (m : ℝ) * (51 / 625) ≤ 4 ^ m * q := by rw [h4]; exact h3
      _ ≤ (2 * (m : ℝ) + 1) * L * q := mul_le_mul_of_nonneg_right h1 hq
      _ = (2 * (m : ℝ) + 1) * (L * q) := by ring
  have h6 : (51 : ℝ) / 1250 ≤ L * q := by
    by_contra hcon
    push Not at hcon
    have h7 : (2 * (m : ℝ) + 1) * (L * q) < (2 * (m : ℝ) + 1) * (51 / 1250) :=
      mul_lt_mul_of_pos_left hcon (by positivity)
    linarith
  calc (153 : ℝ) / 25000 = 3 / 20 * (51 / 1250) := by norm_num
    _ ≤ 3 / 20 * (L * q) := by linarith
    _ = L * (3 / 20 * q) := by ring
    _ ≤ L * ∫ x in (1 : ℝ)..3, log3Weight x * log3Map x ^ (2 * m) :=
        mul_le_mul_of_nonneg_left h2 hL

/-- **O3 (the classical one-form criterion fails on these moments):** the linear forms
`lcmUpto n * ∫_1^3 (1/x) u^n dx ∈ ℤ log 3 + ℤ` do **not** tend to `0` (they are at least
`153/25000` for every even `n`), so the hypothesis `hlim` of
`IrrationalityMeasureCertificate.irrational_of_linear_forms` fails for them, while the Hankel
determinants of the same moments prove `hankel_not_rat_log_three`. -/
theorem o3_log3_one_form_not_tendsto_zero :
    ¬ Tendsto (fun n : ℕ =>
      (lcmUpto n : ℝ) * ∫ x in (1 : ℝ)..3, log3Weight x * log3Map x ^ n) atTop (𝓝 0) := by
  intro h
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h) (153 / 25000) (by norm_num)
  have hlt := hN (2 * N) (by omega)
  rw [Real.dist_eq, sub_zero] at hlt
  have hge := log3_one_form_even_lower_bound N
  linarith [le_abs_self
    ((lcmUpto (2 * N) : ℝ) * ∫ x in (1 : ℝ)..3, log3Weight x * log3Map x ^ (2 * N))]

/-- The `lcmUpto n`-cleared moments are integer linear forms in `1` and `log 3`. -/
theorem exists_log3_integer_forms :
    ∃ p q : ℕ → ℤ, ∀ n, (q n : ℝ) * Real.log 3 - (p n : ℝ) =
      (lcmUpto n : ℝ) * ∫ x in (1 : ℝ)..3, log3Weight x * log3Map x ^ n := by
  choose P hP using lcmUpto_mul_log3Delta_real
  refine ⟨P, fun n => lcmUpto n * log3Gamma n, fun n => ?_⟩
  rw [log_three_moment_forms n, ← hP n]
  push_cast
  ring

/-- The same statement for integer sequences: whenever `q_n log 3 - p_n` (`p_n, q_n ∈ ℤ`) are the
`lcmUpto n`-cleared moments, `|q_n log 3 - p_n|` does not tend to `0`. Such sequences exist
(`exists_log3_integer_forms`). -/
theorem o3_log3_integer_forms_not_tendsto_zero (p q : ℕ → ℤ)
    (h : ∀ n, (q n : ℝ) * Real.log 3 - (p n : ℝ) =
      (lcmUpto n : ℝ) * ∫ x in (1 : ℝ)..3, log3Weight x * log3Map x ^ n) :
    ¬ Tendsto (fun n => |(q n : ℝ) * Real.log 3 - (p n : ℝ)|) atTop (𝓝 0) := by
  intro hlim
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (153 / 25000) (by norm_num)
  have hlt := hN (2 * N) (by omega)
  rw [Real.dist_eq, sub_zero, abs_abs, h] at hlt
  have hge := log3_one_form_even_lower_bound N
  linarith [le_abs_self
    ((lcmUpto (2 * N) : ℝ) * ∫ x in (1 : ℝ)..3, log3Weight x * log3Map x ^ (2 * N))]

end PiTower.ZudilinNonInjectiveAndLogThree
