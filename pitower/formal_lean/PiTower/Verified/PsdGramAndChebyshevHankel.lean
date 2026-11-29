import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import PiTower.Verified.HolonomyTaylorAndHankelBridge
import PiTower.Verified.ChebyshevSubThreeLcm

/-!
# PSD Gram-Diagonal Inequality, Shifted Chebyshev Pushforward Bound & Linear-Forms Criteria
(`PiTower.Verified.PsdGramAndChebyshevHankel`)

Clean-room Lean 4 module. No theorem here uses `irrational_pi`, `transcendental_pi` or any other
irrationality result on `π` (checked by a transitive constant-closure scan).

1. **Hadamard's PSD diagonal inequality** `posSemidef_det_le_prod_diag`: for a positive
   semidefinite real matrix `G`, `G.det ≤ ∏ i, G i i` (via `G = R * R` with `R = CFC.sqrt G`
   symmetric and the column Hadamard bound of `HadamardDeterminantBound`); Gram form
   `gram_det_le_prod_diag`.
2. **Pushforward Hankel matrices** `momentComp w u a b n` (entries `∫ w * u^(i+j)`):
   positive definite for a continuous weight positive on `[a, b]` and a continuous `u` injective
   on `[a, b]`; positive semidefinite for `w ≥ 0`; monic congruence with the Gram matrix of
   `Q_i ∘ u`; and the **diagonal bound** `det M ≤ (∫ w)^(n+1) * ∏ S_i^2` whenever
   `|Q_i| ≤ S_i` on `[c, d] ⊇ u([a, b])`. This removes the half-exponent loss of
   `hankel_det_le_hadamard_monic` (which bounds `(det M)^2` by a product of row sums).
3. **Shifted monic Chebyshev family** on `[c, d]`: `Q_0 = 1`,
   `Q_k = 2 ((d-c)/4)^k T_k((2x - c - d)/(d - c))` (monic, degree `k`, `|Q_k| ≤ 2((d-c)/4)^k`),
   giving `momentComp_det_chebyshev_bound`:
   `det M ≤ (∫ w)^(n+1) * 4^n * ((d - c)/4)^(n (n+1))`.
4. **Gaussian-integer linear-forms criterion**: `gaussInt_one_le_norm_of_ne_zero`,
   `not_gaussRat_of_gaussInt_linear_forms` (`θ : ℂ` is not of the form `r / s`, `r ∈ ℤ[i]`,
   `s ∈ ℕ⁺`) and `irrational_of_gaussInt_linear_forms` (`θ : ℝ`).
5. **Determinant linear-forms criteria with row clearing**: `irrational_of_rowCleared_det_forms`,
   the Hankel form `irrational_of_hankel_linear_forms` (row `i` of `(θ γ_{i+j} - δ_{i+j})` is
   cleared by `Den (n + i)`, so the total clearing factor is `∏_i Den (n + i)`, exponent
   `(3/2) n^2` in the base of `Den`, instead of `Den(2n)^(n+1)`, exponent `2 n^2`), and the
   end-to-end `irrational_of_moment_forms_geometric` (margin `B^3 ((d - c)/4)^2 < 1` for
   `Den k ≤ K B^k`) with the `lcmUpto` corollary `irrational_of_moment_forms_lcm`
   (margin `(149/50)^3 ((d - c)/4)^2 < 1`).
6. **Conditional `π` instance** `irrational_of_piMomentIntegrality`: the weight
   `√2 / (t² + √2 t + 1)` and the map `√2 t / (t² + √2 t + 1)` on `[0, 1]` (range
   `[0, √2 - 1]`) satisfy all analytic hypotheses (proved here); the arithmetic input
   `PiMomentIntegrality` (moments `= π γ_k - δ_k` with `4 · 2^⌈k/2⌉ · lcm(1..k)` clearing
   `γ_k, δ_k`) is an explicit `Prop` hypothesis, not proved here. Margin:
   `(√2 · 149/50)^3 ((√2 - 1)/4)^2 < 1` (`pi_moment_margin`, about `0.80`).
7. **O3 witnesses**: `o3_nonsymmetric_fails_diag_bound`, `o3_indefinite_symmetric_fails_diag_bound`,
   `o3_constant_map_moment_det_zero`, `o3_gaussInt_nonvanishing_needed`,
   `o3_gaussInt_tendsto_needed`, `o3_complex_theta_gaussRat_not_rat`.
-/

namespace PiTower.PsdGramAndChebyshevHankel

open Matrix MeasureTheory Filter Topology Polynomial
open scoped MatrixOrder
open PiTower.HolonomyTaylorAndHankelBridge PiTower.ArcsinDenominatorAndS6

/-! ## Section 1: Hadamard's PSD diagonal inequality -/

/-- **Hadamard's PSD diagonal inequality (`posSemidef_det_le_prod_diag`):** for every positive
semidefinite real `m × m` matrix `G`, `G.det ≤ ∏ i, G i i`. -/
theorem posSemidef_det_le_prod_diag {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosSemidef) :
    G.det ≤ ∏ i, G i i := by
  have h0 : 0 ≤ G := Matrix.nonneg_iff_posSemidef.mpr hG
  set R := CFC.sqrt G with hR
  have hRR : R * R = G := CFC.sqrt_mul_sqrt_self G h0
  have hsa : IsSelfAdjoint R := (CFC.sqrt_nonneg G).isSelfAdjoint
  have hT : Rᵀ = R := by
    have := hsa.star_eq
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
    exact this
  have hsymm : ∀ i j, R i j = R j i := fun i j => by
    rw [← transpose_apply R j i, hT]
  have hdet : G.det = R.det ^ 2 := by rw [← hRR, det_mul, sq]
  have hdiag : ∀ j, G j j = ∑ i, R i j ^ 2 := by
    intro j
    rw [← hRR]
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsymm j i, sq]
  rw [hdet]
  refine (PiTower.HadamardDeterminantBound.hadamard_det_sq_le_prod_col_sum_sq_real R).trans ?_
  exact le_of_eq (Finset.prod_congr rfl fun j _ => (hdiag j).symm)

/-- Positive definite form of `posSemidef_det_le_prod_diag`. -/
theorem posDef_det_le_prod_diag {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) :
    G.det ≤ ∏ i, G i i :=
  posSemidef_det_le_prod_diag hG.posSemidef

/-- **Gram form (`gram_det_le_prod_diag`):** `det (Bᵀ B) ≤ ∏_i ∑_j B_{ji}^2`. -/
theorem gram_det_le_prod_diag {k m : ℕ} (B : Matrix (Fin k) (Fin m) ℝ) :
    (Bᵀ * B).det ≤ ∏ i, ∑ j, B j i ^ 2 := by
  have h := posSemidef_det_le_prod_diag (posSemidef_conjTranspose_mul_self B)
  rw [conjTranspose_eq_transpose_of_trivial] at h
  refine h.trans (le_of_eq (Finset.prod_congr rfl fun i _ => ?_))
  rw [Matrix.mul_apply]
  simp [sq]

/-! ## Section 2: Pushforward Hankel matrices `∫ w * u^(i+j)` -/

/-- Pushforward Hankel moment matrix `M i j = ∫ t in a..b, w t * u t ^ (i + j)`. -/
noncomputable def momentComp (w u : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j => ∫ t in a..b, w t * u t ^ ((i : ℕ) + (j : ℕ))

/-- Gram matrix `G i j = ∫ t in a..b, w t * Q_i(u t) * Q_j(u t)` of a pulled-back polynomial
family. -/
noncomputable def polyGramComp (w u : ℝ → ℝ) (a b : ℝ) (n : ℕ)
    (Q : Fin (n + 1) → Polynomial ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j => ∫ t in a..b, w t * (Q i).eval (u t) * (Q j).eval (u t)

theorem momentComp_id (w : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    momentComp w id a b n = hankelMoment w a b n := rfl

theorem polyGramComp_id (w : ℝ → ℝ) (a b : ℝ) (n : ℕ) (Q : Fin (n + 1) → Polynomial ℝ) :
    polyGramComp w id a b n Q = polyGram w a b n Q := rfl

theorem intervalIntegrable_weight_mul_on {w g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hw : ContinuousOn w (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b)) :
    IntervalIntegrable (fun t => w t * g t) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  exact hw.mul hg

/-- **Bilinear moment identity:** `∑_k ∑_l x_k M_{kl} y_l = ∫ w (∑ x_k u^k) (∑ y_l u^l)`. -/
theorem momentComp_bilinear {w u : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hw : ContinuousOn w (Set.Icc a b)) (hu : ContinuousOn u (Set.Icc a b)) (n : ℕ)
    (x y : Fin (n + 1) → ℝ) :
    ∑ k, ∑ l, x k * momentComp w u a b n k l * y l =
      ∫ t in a..b, w t * (∑ k, x k * u t ^ (k : ℕ)) * (∑ l, y l * u t ^ (l : ℕ)) := by
  have hint : ∀ (k l : Fin (n + 1)),
      IntervalIntegrable (fun t => w t * u t ^ ((k : ℕ) + (l : ℕ))) volume a b :=
    fun k l => intervalIntegrable_weight_mul_on hab hw (hu.pow _)
  have hpt : (fun t => w t * (∑ k, x k * u t ^ (k : ℕ)) * (∑ l, y l * u t ^ (l : ℕ))) =
      fun t => ∑ k, ∑ l, x k * y l * (w t * u t ^ ((k : ℕ) + (l : ℕ))) := by
    funext t
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [pow_add]
    ring
  rw [hpt, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [intervalIntegral.integral_const_mul]
      simp only [momentComp, Matrix.of_apply]
      ring
    · exact fun l _ => (hint k l).const_mul _
  · intro k _
    have : (fun t => ∑ l, x k * y l * (w t * u t ^ ((k : ℕ) + (l : ℕ)))) =
        ∑ l, fun t => x k * y l * (w t * u t ^ ((k : ℕ) + (l : ℕ))) := by
      funext t; simp
    rw [this]
    exact IntervalIntegrable.sum _ fun l _ => (hint k l).const_mul _

/-- Quadratic-form identity `vᵀ M v = ∫ w (∑ v_i u^i)^2`. -/
theorem momentComp_quadratic_form {w u : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hw : ContinuousOn w (Set.Icc a b)) (hu : ContinuousOn u (Set.Icc a b)) (n : ℕ)
    (v : Fin (n + 1) → ℝ) :
    v ⬝ᵥ (momentComp w u a b n *ᵥ v) = ∫ t in a..b, w t * (∑ i, v i * u t ^ (i : ℕ)) ^ 2 := by
  have h := momentComp_bilinear hab hw hu n v v
  have hl : v ⬝ᵥ (momentComp w u a b n *ᵥ v) =
      ∑ k, ∑ l, v k * momentComp w u a b n k l * v l := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hl, h]
  congr 1
  funext t
  ring

theorem momentComp_isHermitian (w u : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    (momentComp w u a b n).IsHermitian := by
  ext i j
  simp [momentComp, Matrix.conjTranspose_apply, add_comm]

/-- **Strict positivity of the pushforward quadratic form** for a continuous weight positive on
`[a, b]` (`a < b`) and a continuous `u` injective on `[a, b]`. -/
theorem momentComp_quadratic_form_pos {w u : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw : ContinuousOn w (Set.Icc a b)) (hpos : ∀ t ∈ Set.Icc a b, 0 < w t)
    (hu : ContinuousOn u (Set.Icc a b)) (hinj : Set.InjOn u (Set.Icc a b)) (n : ℕ)
    {v : Fin (n + 1) → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ (momentComp w u a b n *ᵥ v) := by
  rw [momentComp_quadratic_form hab.le hw hu]
  set p := vecPoly v
  have hp : p ≠ 0 := vecPoly_ne_zero hv
  set f : ℝ → ℝ := fun t => w t * (∑ i, v i * u t ^ (i : ℕ)) ^ 2 with hf
  have hfi : IntervalIntegrable f volume a b :=
    intervalIntegrable_weight_mul_on hab.le hw
      ((continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (hu.pow _)).pow 2)
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.uIoc a b)] f := by
    refine ae_restrict_of_forall_mem measurableSet_uIoc fun t ht => ?_
    rw [Set.uIoc_of_le hab.le] at ht
    exact mul_nonneg (hpos t (Set.Ioc_subset_Icc_self ht)).le (sq_nonneg _)
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hnonneg hfi]
  refine ⟨hab, ?_⟩
  set Z : Set ℝ := Set.Icc a b ∩ u ⁻¹' {x : ℝ | p.IsRoot x} with hZ
  have hfin : Z.Finite := by
    refine Set.Finite.of_finite_image ?_ (hinj.mono Set.inter_subset_left)
    refine (Polynomial.finite_setOfPred_isRoot hp).subset ?_
    rintro _ ⟨t, ⟨_, ht⟩, rfl⟩
    exact ht
  have hsub : Set.Ioo a b \ Z ⊆ Function.support f ∩ Set.Ioc a b := by
    rintro t ⟨ht, htZ⟩
    refine ⟨?_, Set.Ioo_subset_Ioc_self ht⟩
    rw [Function.mem_support]
    have hwt := hpos t (Set.Ioo_subset_Icc_self ht)
    have hpt : p.eval (u t) ≠ 0 := fun h => htZ ⟨Set.Ioo_subset_Icc_self ht, h⟩
    rw [eval_vecPoly] at hpt
    exact mul_ne_zero hwt.ne' (pow_ne_zero 2 hpt)
  calc (0 : ENNReal) < volume (Set.Ioo a b) := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    _ = volume (Set.Ioo a b \ Z) := (measure_sdiff_null (hfin.measure_zero volume)).symm
    _ ≤ volume (Function.support f ∩ Set.Ioc a b) := measure_mono hsub

/-- The pushforward Hankel matrix is positive definite (continuous weight positive on `[a, b]`,
`a < b`, continuous `u` injective on `[a, b]`). -/
theorem momentComp_posDef {w u : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw : ContinuousOn w (Set.Icc a b)) (hpos : ∀ t ∈ Set.Icc a b, 0 < w t)
    (hu : ContinuousOn u (Set.Icc a b)) (hinj : Set.InjOn u (Set.Icc a b)) (n : ℕ) :
    (momentComp w u a b n).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨momentComp_isHermitian w u a b n, fun v hv => ?_⟩
  simpa using momentComp_quadratic_form_pos hab hw hpos hu hinj n hv

/-- **Pushforward Hankel determinant positivity:** `0 < det (∫ w * u^(i+j))`. -/
theorem momentComp_det_pos {w u : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw : ContinuousOn w (Set.Icc a b)) (hpos : ∀ t ∈ Set.Icc a b, 0 < w t)
    (hu : ContinuousOn u (Set.Icc a b)) (hinj : Set.InjOn u (Set.Icc a b)) (n : ℕ) :
    0 < (momentComp w u a b n).det :=
  (momentComp_posDef hab hw hpos hu hinj n).det_pos

/-- The pushforward Hankel matrix is positive semidefinite for a nonnegative continuous weight. -/
theorem momentComp_posSemidef {w u : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hw : ContinuousOn w (Set.Icc a b)) (hwnn : ∀ t ∈ Set.Icc a b, 0 ≤ w t)
    (hu : ContinuousOn u (Set.Icc a b)) (n : ℕ) :
    (momentComp w u a b n).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨momentComp_isHermitian w u a b n, fun v => ?_⟩
  simp only [star_trivial]
  rw [momentComp_quadratic_form hab hw hu]
  exact intervalIntegral.integral_nonneg hab fun t ht => mul_nonneg (hwnn t ht) (sq_nonneg _)

/-- Gram matrix of `Q_i ∘ u` as a congruence of the pushforward Hankel matrix:
`G = C M Cᵀ`, `C i k = coeff k (Q i)` (valid whenever `deg Q_i = i`). -/
theorem polyGramComp_eq_mul {w u : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hw : ContinuousOn w (Set.Icc a b)) (hu : ContinuousOn u (Set.Icc a b))
    {n : ℕ} {Q : Fin (n + 1) → Polynomial ℝ} (hdeg : ∀ i, (Q i).natDegree = i) :
    polyGramComp w u a b n Q =
      coeffMatrix Q * momentComp w u a b n * (coeffMatrix Q).transpose := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm, momentComp_bilinear hab hw hu n]
  simp only [polyGramComp, Matrix.of_apply, eval_eq_sum_coeffMatrix hdeg]

/-- **Monic column operations:** for `Q k` monic of degree `k`, `det G = det M`. -/
theorem polyGramComp_det_eq {w u : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hw : ContinuousOn w (Set.Icc a b)) (hu : ContinuousOn u (Set.Icc a b)) {n : ℕ}
    (Q : Fin (n + 1) → Polynomial ℝ) (hQ : ∀ i, (Q i).Monic) (hdeg : ∀ i, (Q i).natDegree = i) :
    (polyGramComp w u a b n Q).det = (momentComp w u a b n).det := by
  rw [polyGramComp_eq_mul hab hw hu hdeg, det_mul, det_mul, det_transpose,
    det_coeffMatrix hQ hdeg, one_mul, mul_one]

theorem polyGramComp_posSemidef {w u : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hw : ContinuousOn w (Set.Icc a b)) (hwnn : ∀ t ∈ Set.Icc a b, 0 ≤ w t)
    (hu : ContinuousOn u (Set.Icc a b)) {n : ℕ} {Q : Fin (n + 1) → Polynomial ℝ}
    (hdeg : ∀ i, (Q i).natDegree = i) :
    (polyGramComp w u a b n Q).PosSemidef := by
  rw [polyGramComp_eq_mul hab hw hu hdeg]
  have h := (momentComp_posSemidef hab hw hwnn hu n).mul_mul_conjTranspose_same (coeffMatrix Q)
  rwa [conjTranspose_eq_transpose_of_trivial] at h

/-- Diagonal bound `G i i ≤ (∫ w) * S_i^2` when `|Q_i| ≤ S_i` on `[c, d] ⊇ u([a, b])`. -/
theorem polyGramComp_diag_le {w u : ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b)
    (hw : ContinuousOn w (Set.Icc a b)) (hwnn : ∀ t ∈ Set.Icc a b, 0 ≤ w t)
    (hu : ContinuousOn u (Set.Icc a b)) (hmaps : Set.MapsTo u (Set.Icc a b) (Set.Icc c d))
    {n : ℕ} (Q : Fin (n + 1) → Polynomial ℝ) (S : Fin (n + 1) → ℝ)
    (hS : ∀ i, ∀ x ∈ Set.Icc c d, |(Q i).eval x| ≤ S i) (i : Fin (n + 1)) :
    polyGramComp w u a b n Q i i ≤ (∫ t in a..b, w t) * S i ^ 2 := by
  simp only [polyGramComp, Matrix.of_apply]
  rw [← intervalIntegral.integral_mul_const]
  have hQu : ContinuousOn (fun t => (Q i).eval (u t)) (Set.Icc a b) :=
    (Q i).continuous.comp_continuousOn hu
  have e : (fun t => w t * (Q i).eval (u t) * (Q i).eval (u t)) =
      fun t => w t * ((Q i).eval (u t) * (Q i).eval (u t)) := by
    funext t; ring
  rw [e]
  refine intervalIntegral.integral_mono_on hab
    (intervalIntegrable_weight_mul_on hab hw (hQu.mul hQu))
    (intervalIntegrable_weight_mul_on hab hw continuousOn_const) fun t ht => ?_
  have hb := hS i (u t) (hmaps ht)
  have hsq : (Q i).eval (u t) * (Q i).eval (u t) ≤ S i ^ 2 := by
    rw [← sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  exact mul_le_mul_of_nonneg_left hsq (hwnn t ht)

theorem polyGramComp_diag_nonneg {w u : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hwnn : ∀ t ∈ Set.Icc a b, 0 ≤ w t) {n : ℕ} (Q : Fin (n + 1) → Polynomial ℝ)
    (i : Fin (n + 1)) : 0 ≤ polyGramComp w u a b n Q i i := by
  simp only [polyGramComp, Matrix.of_apply]
  refine intervalIntegral.integral_nonneg hab fun t ht => ?_
  rw [mul_assoc]
  exact mul_nonneg (hwnn t ht) (mul_self_nonneg _)

/-- **PSD diagonal bound for pushforward Hankel determinants (`momentComp_det_le_prod_sq`):**
if `Q i` is monic of degree `i` with `|Q_i| ≤ S_i` on `[c, d]` and `u` maps `[a, b]` into
`[c, d]`, then `det M ≤ (∫ w)^(n+1) * ∏ S_i^2`. -/
theorem momentComp_det_le_prod_sq {w u : ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b)
    (hw : ContinuousOn w (Set.Icc a b)) (hwnn : ∀ t ∈ Set.Icc a b, 0 ≤ w t)
    (hu : ContinuousOn u (Set.Icc a b)) (hmaps : Set.MapsTo u (Set.Icc a b) (Set.Icc c d))
    {n : ℕ} (Q : Fin (n + 1) → Polynomial ℝ) (hQ : ∀ i, (Q i).Monic)
    (hdeg : ∀ i, (Q i).natDegree = i) (S : Fin (n + 1) → ℝ)
    (hS : ∀ i, ∀ x ∈ Set.Icc c d, |(Q i).eval x| ≤ S i) :
    (momentComp w u a b n).det ≤ (∫ t in a..b, w t) ^ (n + 1) * ∏ i, S i ^ 2 := by
  rw [← polyGramComp_det_eq hab hw hu Q hQ hdeg]
  refine (posSemidef_det_le_prod_diag (polyGramComp_posSemidef hab hw hwnn hu hdeg)).trans ?_
  calc ∏ i, polyGramComp w u a b n Q i i ≤ ∏ i, ((∫ t in a..b, w t) * S i ^ 2) :=
        Finset.prod_le_prod₀ (fun i _ => polyGramComp_diag_nonneg hab hwnn Q i)
          (fun i _ => polyGramComp_diag_le hab hw hwnn hu hmaps Q S hS i)
    _ = (∫ t in a..b, w t) ^ (n + 1) * ∏ i, S i ^ 2 := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Sharpened `R5.5b` bound (`hankel_det_le_prod_sq_monic`):** for the plain Hankel matrix
`∫ w t^(i+j)`, `det M ≤ (∫ w)^(n+1) * ∏ S_i^2` whenever `|Q_i| ≤ S_i` on `[a, b]`. -/
theorem hankel_det_le_prod_sq_monic {w : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hw : ContinuousOn w (Set.Icc a b)) (hwnn : ∀ t ∈ Set.Icc a b, 0 ≤ w t) {n : ℕ}
    (Q : Fin (n + 1) → Polynomial ℝ) (hQ : ∀ i, (Q i).Monic) (hdeg : ∀ i, (Q i).natDegree = i)
    (S : Fin (n + 1) → ℝ) (hS : ∀ i, ∀ t ∈ Set.Icc a b, |(Q i).eval t| ≤ S i) :
    (hankelMoment w a b n).det ≤ (∫ t in a..b, w t) ^ (n + 1) * ∏ i, S i ^ 2 := by
  rw [← momentComp_id]
  exact momentComp_det_le_prod_sq hab hw hwnn continuousOn_id (Set.mapsTo_id _) Q hQ hdeg S hS

/-! ## Section 3: Shifted monic Chebyshev polynomials on `[c, d]` -/

/-- The affine map `x ↦ (2x - c - d)/(d - c)` sending `[c, d]` onto `[-1, 1]`. -/
noncomputable def chebAffine (c d : ℝ) : Polynomial ℝ :=
  Polynomial.C (2 / (d - c)) * X + Polynomial.C (-(c + d) / (d - c))

/-- Shifted Chebyshev polynomial `2 ((d-c)/4)^k T_k((2x - c - d)/(d - c))`. -/
noncomputable def chebShift (c d : ℝ) (k : ℕ) : Polynomial ℝ :=
  Polynomial.C (2 * ((d - c) / 4) ^ k) * (Polynomial.Chebyshev.T ℝ (k : ℤ)).comp (chebAffine c d)

theorem natDegree_chebAffine {c d : ℝ} (hcd : c < d) : (chebAffine c d).natDegree = 1 :=
  Polynomial.natDegree_linear (div_ne_zero two_ne_zero (sub_pos.mpr hcd).ne')

theorem leadingCoeff_chebAffine {c d : ℝ} (hcd : c < d) :
    (chebAffine c d).leadingCoeff = 2 / (d - c) :=
  Polynomial.leadingCoeff_linear (div_ne_zero two_ne_zero (sub_pos.mpr hcd).ne')

theorem eval_chebAffine (c d x : ℝ) :
    (chebAffine c d).eval x = (2 * x - c - d) / (d - c) := by
  simp only [chebAffine, eval_add, eval_mul, eval_C, eval_X]
  ring

theorem natDegree_chebShift {c d : ℝ} (hcd : c < d) (k : ℕ) : (chebShift c d k).natDegree = k := by
  have hρ : (0 : ℝ) < (d - c) / 4 := by linarith
  rw [chebShift, natDegree_C_mul (by positivity), natDegree_comp, natDegree_chebAffine hcd,
    Polynomial.Chebyshev.natDegree_T, mul_one, Int.natAbs_natCast]

theorem monic_chebShift {c d : ℝ} (hcd : c < d) {k : ℕ} (hk : 1 ≤ k) : (chebShift c d k).Monic := by
  have hdc : (0 : ℝ) < d - c := sub_pos.mpr hcd
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  unfold Polynomial.Monic
  rw [chebShift, leadingCoeff_mul, leadingCoeff_C,
    leadingCoeff_comp (by rw [natDegree_chebAffine hcd]; exact one_ne_zero),
    leadingCoeff_chebAffine hcd, Polynomial.Chebyshev.leadingCoeff_T,
    Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast, Nat.add_sub_cancel]
  have h : (d - c) / 4 * (2 / (d - c)) = 1 / 2 := by field_simp; ring
  have h2 : ((d - c) / 4) ^ (m + 1) * (2 / (d - c)) ^ (m + 1) = (1 / 2) ^ (m + 1) := by
    rw [← mul_pow, h]
  calc 2 * ((d - c) / 4) ^ (m + 1) * (2 ^ m * (2 / (d - c)) ^ (m + 1))
      = 2 * 2 ^ m * (((d - c) / 4) ^ (m + 1) * (2 / (d - c)) ^ (m + 1)) := by ring
    _ = 2 * 2 ^ m * (1 / 2) ^ (m + 1) := by rw [h2]
    _ = 1 := by rw [one_div, inv_pow, pow_succ]; field_simp

/-- `|T_k(y)| ≤ 1` for `y ∈ [-1, 1]`. -/
theorem abs_eval_T_le_one {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) (k : ℤ) :
    |(Polynomial.Chebyshev.T ℝ k).eval y| ≤ 1 := by
  rw [← Real.cos_arccos hy.1 hy.2, Polynomial.Chebyshev.T_real_cos]
  exact Real.abs_cos_le_one _

/-- **Shifted Chebyshev bound:** `|Q_k(x)| ≤ 2 ((d - c)/4)^k` for `x ∈ [c, d]`. -/
theorem abs_eval_chebShift_le {c d : ℝ} (hcd : c < d) (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc c d) :
    |(chebShift c d k).eval x| ≤ 2 * ((d - c) / 4) ^ k := by
  have hdc : (0 : ℝ) < d - c := sub_pos.mpr hcd
  have hy : (chebAffine c d).eval x ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [eval_chebAffine]
    constructor
    · rw [le_div_iff₀ hdc]; linarith [hx.1]
    · rw [div_le_iff₀ hdc]; linarith [hx.2]
  rw [chebShift, eval_mul, eval_C, eval_comp, abs_mul, abs_of_nonneg (by positivity)]
  calc 2 * ((d - c) / 4) ^ k * |(Polynomial.Chebyshev.T ℝ (k : ℤ)).eval ((chebAffine c d).eval x)|
      ≤ 2 * ((d - c) / 4) ^ k * 1 :=
        mul_le_mul_of_nonneg_left (abs_eval_T_le_one hy _) (by positivity)
    _ = 2 * ((d - c) / 4) ^ k := mul_one _

/-- Monic shifted Chebyshev family: `Q_0 = 1`, `Q_k = chebShift c d k` for `k ≥ 1`. -/
noncomputable def chebFamily (c d : ℝ) (n : ℕ) : Fin (n + 1) → Polynomial ℝ :=
  fun i => if (i : ℕ) = 0 then 1 else chebShift c d i

/-- Sup bounds of the shifted Chebyshev family: `1` for `k = 0`, `2 ((d-c)/4)^k` otherwise. -/
noncomputable def chebBound (c d : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1 else 2 * ((d - c) / 4) ^ k

theorem chebFamily_monic {c d : ℝ} (hcd : c < d) (n : ℕ) (i : Fin (n + 1)) :
    (chebFamily c d n i).Monic := by
  unfold chebFamily
  split_ifs with h
  · exact monic_one
  · exact monic_chebShift hcd (Nat.one_le_iff_ne_zero.mpr h)

theorem chebFamily_natDegree {c d : ℝ} (hcd : c < d) (n : ℕ) (i : Fin (n + 1)) :
    (chebFamily c d n i).natDegree = i := by
  unfold chebFamily
  split_ifs with h
  · rw [natDegree_one, h]
  · exact natDegree_chebShift hcd i

theorem abs_eval_chebFamily_le {c d : ℝ} (hcd : c < d) (n : ℕ) (i : Fin (n + 1)) {x : ℝ}
    (hx : x ∈ Set.Icc c d) : |(chebFamily c d n i).eval x| ≤ chebBound c d i := by
  unfold chebFamily chebBound
  split_ifs with h
  · simp
  · exact abs_eval_chebShift_le hcd i hx

theorem prod_chebBound_sq (c d : ℝ) (n : ℕ) :
    ∏ i : Fin (n + 1), chebBound c d i ^ 2 = 4 ^ n * ((d - c) / 4) ^ (n * (n + 1)) := by
  rw [Fin.prod_univ_eq_prod_range (fun k => chebBound c d k ^ 2) (n + 1)]
  induction n with
  | zero => simp [chebBound]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    simp only [chebBound, Nat.add_one_ne_zero, ↓reduceIte]
    rw [show (n + 1) * (n + 1 + 1) = n * (n + 1) + (n + 1) + (n + 1) by ring, pow_add, pow_add]
    ring

/-- **Shifted monic Chebyshev pushforward bound (`momentComp_det_chebyshev_bound`):**
for a continuous nonnegative weight on `[a, b]` and a continuous `u` mapping `[a, b]` into
`[c, d]` (`c < d`), `det (∫ w u^(i+j)) ≤ (∫ w)^(n+1) * 4^n * ((d - c)/4)^(n (n+1))`. -/
theorem momentComp_det_chebyshev_bound {w u : ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c < d)
    (hw : ContinuousOn w (Set.Icc a b)) (hwnn : ∀ t ∈ Set.Icc a b, 0 ≤ w t)
    (hu : ContinuousOn u (Set.Icc a b)) (hmaps : Set.MapsTo u (Set.Icc a b) (Set.Icc c d))
    (n : ℕ) :
    (momentComp w u a b n).det ≤
      (∫ t in a..b, w t) ^ (n + 1) * 4 ^ n * ((d - c) / 4) ^ (n * (n + 1)) := by
  have h := momentComp_det_le_prod_sq hab hw hwnn hu hmaps (chebFamily c d n)
    (chebFamily_monic hcd n) (chebFamily_natDegree hcd n) (fun i => chebBound c d i)
    (fun i x hx => abs_eval_chebFamily_le hcd n i hx)
  rw [prod_chebBound_sq, ← mul_assoc] at h
  exact h

/-- **`hankel_comp_det_pos_and_chebyshev_bound`:** under the positivity and injectivity
hypotheses, `0 < det M ≤ (∫ w)^(n+1) * 4^n * ((d - c)/4)^(n (n+1))`. -/
theorem hankel_comp_det_pos_and_chebyshev_bound {w u : ℝ → ℝ} {a b c d : ℝ} (hab : a < b)
    (hcd : c < d) (hw : ContinuousOn w (Set.Icc a b)) (hpos : ∀ t ∈ Set.Icc a b, 0 < w t)
    (hu : ContinuousOn u (Set.Icc a b)) (hinj : Set.InjOn u (Set.Icc a b))
    (hmaps : Set.MapsTo u (Set.Icc a b) (Set.Icc c d)) (n : ℕ) :
    0 < (momentComp w u a b n).det ∧
      (momentComp w u a b n).det ≤
        (∫ t in a..b, w t) ^ (n + 1) * 4 ^ n * ((d - c) / 4) ^ (n * (n + 1)) :=
  ⟨momentComp_det_pos hab hw hpos hu hinj n,
    momentComp_det_chebyshev_bound hab.le hcd hw (fun t ht => (hpos t ht).le) hu hmaps n⟩

/-- **Chebyshev bound for the plain Hankel matrix (`hankel_det_chebyshev_bound`):**
`det (∫_a^b w t^(i+j)) ≤ (∫ w)^(n+1) * 4^n * ((b - a)/4)^(n (n+1))`. -/
theorem hankel_det_chebyshev_bound {w : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw : ContinuousOn w (Set.Icc a b)) (hwnn : ∀ t ∈ Set.Icc a b, 0 ≤ w t) (n : ℕ) :
    (hankelMoment w a b n).det ≤
      (∫ t in a..b, w t) ^ (n + 1) * 4 ^ n * ((b - a) / 4) ^ (n * (n + 1)) := by
  rw [← momentComp_id]
  exact momentComp_det_chebyshev_bound hab.le hab hw hwnn continuousOn_id (Set.mapsTo_id _) n

/-! ## Section 4: Gaussian-integer linear-forms criterion -/

/-- A nonzero Gaussian integer has complex absolute value at least `1`. -/
theorem gaussInt_one_le_norm_of_ne_zero {z : GaussianInt} (hz : z ≠ 0) : 1 ≤ ‖(z : ℂ)‖ := by
  have h0 : 0 < z.norm := GaussianInt.norm_pos.mpr hz
  have h1 : (1 : ℝ) ≤ (z.norm : ℝ) := by exact_mod_cast h0
  rw [GaussianInt.intCast_real_norm, Complex.normSq_eq_norm_sq] at h1
  nlinarith [norm_nonneg (z : ℂ)]

/-- **Gaussian linear-forms criterion over `ℂ`:** if `q_n θ - p_n` (`p_n, q_n ∈ ℤ[i]`) is
nonzero infinitely often and tends to `0`, then `θ` is not of the form `r / s` with `r ∈ ℤ[i]`,
`s ∈ ℕ`, `0 < s` (that is, `θ ∉ ℚ(i)`). -/
theorem not_gaussRat_of_gaussInt_linear_forms {θ : ℂ} {p q : ℕ → GaussianInt}
    (hne : ∀ N, ∃ n ≥ N, (q n : ℂ) * θ - (p n : ℂ) ≠ 0)
    (hlim : Tendsto (fun n => ‖(q n : ℂ) * θ - (p n : ℂ)‖) atTop (𝓝 0)) :
    ∀ (r : GaussianInt) (s : ℕ), 0 < s → θ ≠ (r : ℂ) / (s : ℂ) := by
  intro r s hs hθ
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (1 / s) (by positivity)
  obtain ⟨n, hn, hne'⟩ := hne N
  have hlt := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
  set z : GaussianInt := q n * r - (s : GaussianInt) * p n with hzdef
  have hz : (z : ℂ) = (s : ℂ) * ((q n : ℂ) * θ - (p n : ℂ)) := by
    rw [hθ, hzdef]
    simp only [GaussianInt.toComplex_sub, GaussianInt.toComplex_mul, map_natCast]
    field_simp
  have hz0 : z ≠ 0 := by
    intro h
    apply hne'
    have h2 := hz
    rw [h, GaussianInt.toComplex_zero] at h2
    exact (mul_eq_zero.mp h2.symm).resolve_left hsC
  have h1 := gaussInt_one_le_norm_of_ne_zero hz0
  rw [hz, norm_mul, Complex.norm_natCast] at h1
  have h3 : (s : ℝ) * ‖(q n : ℂ) * θ - (p n : ℂ)‖ < s * (1 / s) :=
    mul_lt_mul_of_pos_left hlt hs'
  rw [mul_one_div_cancel hs'.ne'] at h3
  linarith

/-- **Gaussian linear-forms irrationality criterion (`irrational_of_gaussInt_linear_forms`):**
for real `θ`, if `q_n θ - p_n` (`p_n, q_n ∈ ℤ[i]`) is nonzero infinitely often and tends to
`0`, then `θ` is irrational. -/
theorem irrational_of_gaussInt_linear_forms {θ : ℝ} {p q : ℕ → GaussianInt}
    (hne : ∀ N, ∃ n ≥ N, (q n : ℂ) * (θ : ℂ) - (p n : ℂ) ≠ 0)
    (hlim : Tendsto (fun n => ‖(q n : ℂ) * (θ : ℂ) - (p n : ℂ)‖) atTop (𝓝 0)) :
    Irrational θ := by
  rintro ⟨x, hx⟩
  apply not_gaussRat_of_gaussInt_linear_forms hne hlim (x.num : GaussianInt) x.den x.pos
  rw [← hx, map_intCast, Complex.ofReal_ratCast, Rat.cast_def]

/-! ## Section 5: Determinant linear-forms criteria with row clearing -/

/-- If row `i` of `A` is cleared into `ℤ` by `r i`, then `(∏ r_i) det A ∈ ℤ`. -/
theorem exists_int_det_of_row_clear {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (r : Fin m → ℝ)
    (h : ∀ i j, ∃ z : ℤ, r i * A i j = z) : ∃ z : ℤ, (∏ i, r i) * A.det = z := by
  choose Z hZ using h
  refine ⟨(Matrix.of Z).det, ?_⟩
  have hmat : Matrix.diagonal r * A = (Matrix.of Z).map (Int.cast : ℤ → ℝ) := by
    ext i j
    simp [Matrix.diagonal_mul, hZ]
  have h2 := congrArg Matrix.det hmat
  rw [det_mul, det_diagonal] at h2
  rw [h2]
  have h3 := (Int.castRingHom ℝ).map_det (Matrix.of Z)
  simp only [eq_intCast, RingHom.mapMatrix_apply] at h3
  rw [h3]
  rfl

/-- **Row-cleared determinant irrationality criterion (`irrational_of_rowCleared_det_forms`):**
let `A_n = (θ α_n(i,j) - β_n(i,j))` be `(n+1) × (n+1)` real matrices whose row `i` is cleared
into `ℤ` by `ρ_n(i) ∈ ℕ` (for `α_n` and `β_n`). If for every `s > 0` some `n` has `det A_n ≠ 0`
and `s^(n+1) (∏_i ρ_n(i)) |det A_n| < 1`, then `θ` is irrational. -/
theorem irrational_of_rowCleared_det_forms {θ : ℝ}
    (α β : (n : ℕ) → Fin (n + 1) → Fin (n + 1) → ℝ) (ρ : (n : ℕ) → Fin (n + 1) → ℕ)
    (hρ : ∀ n i, 0 < ρ n i)
    (hα : ∀ n i j, ∃ z : ℤ, (ρ n i : ℝ) * α n i j = z)
    (hβ : ∀ n i j, ∃ z : ℤ, (ρ n i : ℝ) * β n i j = z)
    (hsmall : ∀ s : ℕ, 0 < s → ∃ n : ℕ,
      (Matrix.of fun i j => θ * α n i j - β n i j).det ≠ 0 ∧
      (s : ℝ) ^ (n + 1) * (∏ i, (ρ n i : ℝ)) *
        |(Matrix.of fun i j => θ * α n i j - β n i j).det| < 1) :
    Irrational θ := by
  rintro ⟨x, hx⟩
  obtain ⟨n, hne, hlt⟩ := hsmall x.den x.pos
  set A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j => θ * α n i j - β n i j
    with hAdef
  have hθ : θ * x.den = x.num := by
    rw [← hx, Rat.cast_def, div_mul_cancel₀]
    exact_mod_cast x.den_nz
  have hrow : ∀ i j, ∃ z : ℤ, ((x.den : ℝ) * ρ n i) * A i j = z := by
    intro i j
    obtain ⟨za, ha⟩ := hα n i j
    obtain ⟨zb, hb⟩ := hβ n i j
    refine ⟨x.num * za - x.den * zb, ?_⟩
    simp only [hAdef, Matrix.of_apply]
    push_cast
    linear_combination (↑(ρ n i) * α n i j) * hθ + (x.num : ℝ) * ha - (x.den : ℝ) * hb
  obtain ⟨z, hz⟩ := exists_int_det_of_row_clear A _ hrow
  have hpos : (0 : ℝ) < ∏ i, ((x.den : ℝ) * ρ n i) :=
    Finset.prod_pos fun i _ => mul_pos (by exact_mod_cast x.pos) (by exact_mod_cast hρ n i)
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hz
    exact hne ((mul_eq_zero.mp hz).resolve_left hpos.ne')
  have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz0
  rw [← hz, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ => by positivity),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
  linarith

/-- **Hankel linear-forms criterion with row clearing (`irrational_of_hankel_linear_forms`):**
let `Den k ∣ Den l` for `k ≤ l` clear `γ_k` and `δ_k` into `ℤ`. If for every `s > 0` some `n`
has `det (θ γ_{i+j} - δ_{i+j}) ≠ 0` and `s^(n+1) (∏_{i ≤ n} Den(n+i)) |det| < 1`, then `θ` is
irrational. Row `i` (entries `i + j ≤ n + i`) is cleared by `Den (n + i)`. -/
theorem irrational_of_hankel_linear_forms {θ : ℝ} (γ δ : ℕ → ℝ) (Den : ℕ → ℕ)
    (hDpos : ∀ k, 0 < Den k) (hDdvd : ∀ k l, k ≤ l → Den k ∣ Den l)
    (hγ : ∀ k, ∃ z : ℤ, (Den k : ℝ) * γ k = z) (hδ : ∀ k, ∃ z : ℤ, (Den k : ℝ) * δ k = z)
    (hsmall : ∀ s : ℕ, 0 < s → ∃ n : ℕ,
      (Matrix.of fun i j : Fin (n + 1) => θ * γ (i + j) - δ (i + j)).det ≠ 0 ∧
      (s : ℝ) ^ (n + 1) * (∏ i : Fin (n + 1), (Den (n + i) : ℝ)) *
        |(Matrix.of fun i j : Fin (n + 1) => θ * γ (i + j) - δ (i + j)).det| < 1) :
    Irrational θ := by
  have hclear : ∀ (f : ℕ → ℝ), (∀ k, ∃ z : ℤ, (Den k : ℝ) * f k = z) →
      ∀ (n : ℕ) (i j : Fin (n + 1)), ∃ z : ℤ, (Den (n + i) : ℝ) * f (i + j) = z := by
    intro f hf n i j
    obtain ⟨z, hz⟩ := hf (i + j)
    obtain ⟨m, hm⟩ := hDdvd (i + j) (n + i) (by omega)
    refine ⟨m * z, ?_⟩
    rw [hm]
    push_cast
    rw [← hz]
    ring
  exact irrational_of_rowCleared_det_forms (fun _ i j => γ (i + j)) (fun _ i j => δ (i + j))
    (fun n i => Den (n + i)) (fun n i => hDpos _) (hclear γ hγ) (hclear δ hδ) hsmall

/-- Quadratic-beats-linear: for `0 ≤ X` and `0 ≤ τ < 1`, some `n` has
`X^(n+1) τ^(n (n+1)) < 1`. -/
theorem exists_pow_mul_pow_sq_lt_one {X τ : ℝ} (hX : 0 ≤ X) (hτ0 : 0 ≤ τ) (hτ : τ < 1) :
    ∃ n : ℕ, X ^ (n + 1) * τ ^ (n * (n + 1)) < 1 := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (X + 1) by positivity) hτ
  refine ⟨n, ?_⟩
  have h1 : X * τ ^ n < 1 := by
    have hX1 : (0 : ℝ) < X + 1 := by linarith
    rw [lt_div_iff₀ hX1] at hn
    nlinarith [pow_nonneg hτ0 n]
  have h2 : X ^ (n + 1) * τ ^ (n * (n + 1)) = (X * τ ^ n) ^ (n + 1) := by
    rw [mul_pow, ← pow_mul]
  rw [h2]
  exact pow_lt_one₀ (mul_nonneg hX (pow_nonneg hτ0 n)) h1 (Nat.succ_ne_zero n)

theorem two_mul_sum_fin_add (n : ℕ) : 2 * ∑ i : Fin (n + 1), (n + (i : ℕ)) = 3 * (n * (n + 1)) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => n + i) (n + 1), Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h := Finset.sum_range_id_mul_two (n + 1)
  rw [Nat.add_sub_cancel] at h
  nlinarith [h]

/-- **End-to-end moment linear-forms criterion (`irrational_of_moment_forms_geometric`):**
let `w` be continuous and positive on `[a, b]` (`a < b`) and `u` continuous, injective on
`[a, b]`, with `u([a, b]) ⊆ [c, d]` (`c < d`). Suppose the moments satisfy
`∫ w u^k = α (θ γ_k - δ_k)` with `α ≠ 0`, where `Den k` (divisibility-monotone,
`Den k ≤ K B^k`) clears `γ_k, δ_k` into `ℤ`. If `B^3 ((d - c)/4)^2 < 1`, then `θ` is
irrational. -/
theorem irrational_of_moment_forms_geometric {θ : ℝ} {w u : ℝ → ℝ} {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) (hw : ContinuousOn w (Set.Icc a b))
    (hpos : ∀ t ∈ Set.Icc a b, 0 < w t) (hu : ContinuousOn u (Set.Icc a b))
    (hinj : Set.InjOn u (Set.Icc a b)) (hmaps : Set.MapsTo u (Set.Icc a b) (Set.Icc c d))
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
  have hW : 0 ≤ W := intervalIntegral.integral_nonneg hab.le fun t ht => (hpos t ht).le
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
  have hdet : A.det = α⁻¹ ^ (n + 1) * (momentComp w u a b n).det := by
    rw [hA, det_smul, Fintype.card_fin]
  obtain ⟨hMpos, hMle⟩ := hankel_comp_det_pos_and_chebyshev_bound hab hcd hw hpos hu hinj hmaps n
  refine ⟨n, ?_, ?_⟩
  · rw [hdet]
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
    rw [hdet, abs_mul, abs_pow, abs_inv, abs_of_pos hMpos]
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

/-- **`lcmUpto` corollary (`irrational_of_moment_forms_lcm`):** with `lcmUpto k` clearing
`γ_k, δ_k` (`lcmUpto k ≤ C (149/50)^k`, `ChebyshevSubThreeLcm`), the margin is
`(149/50)^3 ((d - c)/4)^2 < 1`, i.e. `d - c < 4 / 2.98^(3/2) ≈ 0.7776`. -/
theorem irrational_of_moment_forms_lcm {θ : ℝ} {w u : ℝ → ℝ} {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) (hw : ContinuousOn w (Set.Icc a b))
    (hpos : ∀ t ∈ Set.Icc a b, 0 < w t) (hu : ContinuousOn u (Set.Icc a b))
    (hinj : Set.InjOn u (Set.Icc a b)) (hmaps : Set.MapsTo u (Set.Icc a b) (Set.Icc c d))
    {α : ℝ} (hα : α ≠ 0) (γ δ : ℕ → ℝ)
    (hg : ∀ k, ∫ t in a..b, w t * u t ^ k = α * (θ * γ k - δ k))
    (hγ : ∀ k, ∃ z : ℤ, (lcmUpto k : ℝ) * γ k = z) (hδ : ∀ k, ∃ z : ℤ, (lcmUpto k : ℝ) * δ k = z)
    (hmargin : ((149 : ℝ) / 50) ^ 3 * ((d - c) / 4) ^ 2 < 1) : Irrational θ :=
  irrational_of_moment_forms_geometric hab hcd hw hpos hu hinj hmaps hα γ δ hg lcmUpto
    PiTower.HolonomyCauchyAndVandermonde.lcmUpto_pos (fun _ _ h => lcmUpto_dvd_of_le h) hγ hδ (by norm_num)
    (fun k => PiTower.ChebyshevSubThreeLcm.lcmUpto_cast_le_149_div_50_pow k) hmargin

/-- Width `d - c ≤ 3/4` suffices for the `lcmUpto` margin. -/
theorem lcm_margin_of_width_le {c d : ℝ} (hcd : c ≤ d) (h : d - c ≤ 3 / 4) :
    ((149 : ℝ) / 50) ^ 3 * ((d - c) / 4) ^ 2 < 1 := by
  have h0 : 0 ≤ (d - c) / 4 := by linarith
  have h1 : ((d - c) / 4) ^ 2 ≤ (3 / 16) ^ 2 := pow_le_pow_left₀ h0 (by linarith) 2
  nlinarith

/-! ## Section 6: Conditional `π` instance (weight `√2/(t²+√2t+1)`, map `√2 t/(t²+√2t+1)`) -/

/-- Quadratic `t² + √2 t + 1`, positive on `ℝ`. -/
noncomputable def piQuad (t : ℝ) : ℝ := t ^ 2 + Real.sqrt 2 * t + 1

/-- Weight `√2 / (t² + √2 t + 1)` on `[0, 1]`. -/
noncomputable def piWeight (t : ℝ) : ℝ := Real.sqrt 2 / piQuad t

/-- Map `√2 t / (t² + √2 t + 1)`, strictly increasing from `[0, 1]` onto `[0, √2 - 1]`. -/
noncomputable def piMap (t : ℝ) : ℝ := Real.sqrt 2 * t / piQuad t

/-- Clearing denominators `4 · 2^⌈k/2⌉ · lcm(1..k)` (numerically checked for `k ≤ 60`). -/
def piDen (k : ℕ) : ℕ := 4 * 2 ^ ((k + 1) / 2) * lcmUpto k

/-- **Arithmetic input (explicit hypothesis, not proved here):** the moments
`∫_0^1 piWeight · piMap^k` equal `π γ_k - δ_k` with `piDen k · γ_k, piDen k · δ_k ∈ ℤ`. -/
def PiMomentIntegrality : Prop :=
  ∃ γ δ : ℕ → ℝ, (∀ k, ∫ t in (0 : ℝ)..1, piWeight t * piMap t ^ k = Real.pi * γ k - δ k) ∧
    (∀ k, ∃ z : ℤ, (piDen k : ℝ) * γ k = z) ∧ (∀ k, ∃ z : ℤ, (piDen k : ℝ) * δ k = z)

theorem sqrt_two_sq' : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem piQuad_pos (t : ℝ) : 0 < piQuad t := by
  unfold piQuad
  nlinarith [sq_nonneg (t + Real.sqrt 2 / 2), sqrt_two_sq']

theorem continuous_piQuad : Continuous piQuad := by
  unfold piQuad; fun_prop

theorem continuous_piWeight : Continuous piWeight :=
  continuous_const.div continuous_piQuad fun t => (piQuad_pos t).ne'

theorem continuous_piMap : Continuous piMap :=
  (continuous_const.mul continuous_id).div continuous_piQuad fun t => (piQuad_pos t).ne'

theorem piWeight_pos (t : ℝ) : 0 < piWeight t :=
  div_pos (Real.sqrt_pos.mpr (by norm_num)) (piQuad_pos t)

theorem one_lt_sqrt_two' : 1 < Real.sqrt 2 := by
  have := PiTower.ChebyshevSubThreeLcm.seven_div_five_lt_sqrt_two
  linarith

theorem piMap_injOn : Set.InjOn piMap (Set.Icc 0 1) := by
  intro s hs t ht hst
  unfold piMap at hst
  rw [div_eq_div_iff (piQuad_pos s).ne' (piQuad_pos t).ne'] at hst
  unfold piQuad at hst
  have h2 : Real.sqrt 2 * ((s - t) * (1 - s * t)) = 0 := by linear_combination hst
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd h (by linarith [one_lt_sqrt_two'])
  · rcases mul_eq_zero.mp h with h' | h'
    · linarith
    · nlinarith [hs.1, hs.2, ht.1, ht.2, mul_nonneg hs.1 ht.1]

theorem piMap_mapsTo : Set.MapsTo piMap (Set.Icc 0 1) (Set.Icc 0 (Real.sqrt 2 - 1)) := by
  intro t ht
  have hq := piQuad_pos t
  have hs1 := one_lt_sqrt_two'
  constructor
  · exact div_nonneg (mul_nonneg (by linarith) ht.1) hq.le
  · unfold piMap
    rw [div_le_iff₀ hq]
    unfold piQuad
    nlinarith [mul_nonneg (sub_nonneg.mpr hs1.le) (sq_nonneg (t - 1)), sqrt_two_sq']

theorem piDen_pos (k : ℕ) : 0 < piDen k := by
  unfold piDen
  exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by positivity)) (PiTower.HolonomyCauchyAndVandermonde.lcmUpto_pos k)

theorem piDen_dvd {k l : ℕ} (hkl : k ≤ l) : piDen k ∣ piDen l := by
  unfold piDen
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 4)
    (pow_dvd_pow 2 (Nat.div_le_div_right (by omega)))) (lcmUpto_dvd_of_le hkl)

theorem piDen_le (k : ℕ) :
    (piDen k : ℝ) ≤ (4 * Real.sqrt 2 * PiTower.ChebyshevSubThreeLcm.chebSubThreeConst) *
      (Real.sqrt 2 * (149 / 50)) ^ k := by
  have hs1 := one_lt_sqrt_two'
  have h2 : ((2 : ℕ) : ℝ) ^ ((k + 1) / 2) ≤ Real.sqrt 2 ^ (k + 1) := by
    rw [Nat.cast_ofNat, show (2 : ℝ) ^ ((k + 1) / 2) = Real.sqrt 2 ^ (2 * ((k + 1) / 2)) by
      rw [pow_mul, sqrt_two_sq']]
    exact pow_le_pow_right₀ hs1.le (show 2 * ((k + 1) / 2) ≤ k + 1 by omega)
  have hl := PiTower.ChebyshevSubThreeLcm.lcmUpto_cast_le_149_div_50_pow k
  unfold piDen
  push_cast
  calc 4 * (2 : ℝ) ^ ((k + 1) / 2) * (lcmUpto k : ℝ)
      ≤ 4 * Real.sqrt 2 ^ (k + 1) *
          ((PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) * ((149 : ℝ) / 50) ^ k) := by
        gcongr
        exact_mod_cast h2
    _ = _ := by rw [mul_pow, pow_succ]; ring

/-- **`π`-instance margin:** `(√2 · 149/50)^3 ((√2 - 1)/4)^2 < 1` (value about `0.80`). -/
theorem pi_moment_margin :
    (Real.sqrt 2 * (149 / 50)) ^ 3 * ((Real.sqrt 2 - 1 - 0) / 4) ^ 2 < 1 := by
  set s := Real.sqrt 2 with hs
  have hs2 : s ^ 2 = 2 := sqrt_two_sq'
  have hlt : s < 14143 / 10000 := by
    rw [hs, Real.sqrt_lt' (by norm_num)]; norm_num
  have hid : s ^ 3 * (s - 1) ^ 2 = 6 * s - 8 := by
    linear_combination (s ^ 3 - 2 * s ^ 2 + 3 * s - 4) * hs2
  have e : (s * (149 / 50)) ^ 3 * ((s - 1 - 0) / 4) ^ 2 =
      ((149 : ℝ) / 50) ^ 3 * (s ^ 3 * (s - 1) ^ 2) / 16 := by ring
  rw [e, hid]
  nlinarith

/-- **Conditional holonomy-native `π` irrationality (`irrational_of_piMomentIntegrality`):**
the arithmetic input `PiMomentIntegrality` implies `Irrational π`. All analytic inputs
(positivity, injectivity, range `[0, √2 - 1]`, determinant bounds, margin) are proved here; no
irrationality result on `π` is used. -/
theorem irrational_of_piMomentIntegrality (h : PiMomentIntegrality) : Irrational Real.pi := by
  obtain ⟨γ, δ, hg, hγ, hδ⟩ := h
  exact irrational_of_moment_forms_geometric (a := 0) (b := 1) (c := 0) (d := Real.sqrt 2 - 1)
    one_pos (by linarith [one_lt_sqrt_two']) continuous_piWeight.continuousOn
    (fun t _ => piWeight_pos t) continuous_piMap.continuousOn piMap_injOn piMap_mapsTo
    one_ne_zero γ δ (fun k => by rw [hg k, one_mul]) piDen piDen_pos (fun _ _ h => piDen_dvd h) hγ hδ
    (by positivity) piDen_le pi_moment_margin

/-! ## Section 7: O3 hypothesis-necessity witnesses -/

/-- **O3 (symmetry needed):** the non-symmetric `!![1, 2; -2, 1]` has `det = 5 > 1 = ∏ diag`,
and is not positive semidefinite. -/
theorem o3_nonsymmetric_fails_diag_bound :
    (!![1, 2; -2, 1] : Matrix (Fin 2) (Fin 2) ℝ).det = 5 ∧
      ∏ i, (!![1, 2; -2, 1] : Matrix (Fin 2) (Fin 2) ℝ) i i = 1 ∧
      ¬ (!![1, 2; -2, 1] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two_of]; norm_num
  · simp [Fin.prod_univ_two]
  · intro h
    have := h.1.apply 0 1
    simp at this
    norm_num at this

/-- The symmetric indefinite matrix `!![0, 1, 1; 1, 0, 1; 1, 1, 0]`. -/
def o3IndefMatrix : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 1; 1, 0, 1; 1, 1, 0]

/-- **O3 (positive semidefiniteness needed, not just symmetry):** `o3IndefMatrix` is symmetric
with `det = 2 > 0 = ∏ diag`, and is not positive semidefinite. -/
theorem o3_indefinite_symmetric_fails_diag_bound :
    o3IndefMatrix.IsHermitian ∧ o3IndefMatrix.det = 2 ∧ ∏ i, o3IndefMatrix i i = 0 ∧
      ¬ o3IndefMatrix.PosSemidef := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [o3IndefMatrix]
  · rw [o3IndefMatrix, Matrix.det_fin_three]; simp; norm_num
  · simp [o3IndefMatrix, Fin.prod_univ_three]
  · intro h
    have h2 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h).2 ![1, -1, 0]
    simp [o3IndefMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_three] at h2
    norm_num at h2

/-- **O3 (injectivity needed for positivity):** for the constant map `u = 0` and `n ≥ 1`, the
pushforward Hankel matrix is singular (row `1` vanishes), whatever the weight. -/
theorem o3_constant_map_moment_det_zero (w : ℝ → ℝ) (a b : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (momentComp w (fun _ => 0) a b n).det = 0 := by
  refine Matrix.det_eq_zero_of_row_eq_zero (⟨1, by omega⟩ : Fin (n + 1)) fun j => ?_
  simp [momentComp]

/-- **O3 (nonvanishing infinitely often needed):** `p = q = 0` gives linear forms tending to `0`
for the rational `θ = 0`. -/
theorem o3_gaussInt_nonvanishing_needed :
    ¬ Irrational (0 : ℝ) ∧
      Tendsto (fun _ : ℕ => ‖((0 : GaussianInt) : ℂ) * ((0 : ℝ) : ℂ) - ((0 : GaussianInt) : ℂ)‖)
        atTop (𝓝 0) := by
  refine ⟨fun h => h ⟨0, by simp⟩, ?_⟩
  simp

/-- **O3 (convergence to `0` needed):** `q = 1`, `p = 0` gives nonzero forms for the rational
`θ = 1/2`. -/
theorem o3_gaussInt_tendsto_needed :
    ¬ Irrational ((1 : ℝ) / 2) ∧
      ∀ N : ℕ, ∃ n ≥ N, ((1 : GaussianInt) : ℂ) * (((1 : ℝ) / 2 : ℝ) : ℂ) -
        ((0 : GaussianInt) : ℂ) ≠ 0 := by
  refine ⟨fun h => h ⟨1 / 2, by push_cast; ring⟩, fun N => ⟨N, le_rfl, ?_⟩⟩
  simp

/-- **O3 (the complex criterion detects `ℚ(i)`, not `ℚ`):** `θ = I/2` is not a rational complex
number, yet `2 θ - I = 0` with `2, I ∈ ℤ[i]`, so no Gaussian linear forms for `θ` can be
nonzero infinitely often while tending to `0`. -/
theorem o3_complex_theta_gaussRat_not_rat :
    (∀ x : ℚ, (x : ℂ) ≠ Complex.I / 2) ∧
      ((2 : GaussianInt) : ℂ) * (Complex.I / 2) - ((⟨0, 1⟩ : GaussianInt) : ℂ) = 0 := by
  refine ⟨fun x hx => ?_, ?_⟩
  · have := congrArg Complex.im hx
    simp at this
  · have h2 : ((2 : GaussianInt) : ℂ) = 2 := map_ofNat GaussianInt.toComplex 2
    rw [h2, GaussianInt.toComplex_def']
    push_cast
    ring

end PiTower.PsdGramAndChebyshevHankel
