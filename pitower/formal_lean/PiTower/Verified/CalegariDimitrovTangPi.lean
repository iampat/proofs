import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import PiTower.Verified.BorelDworkRationality

/-!
# Calegari–Dimitrov–Tang §3.3 Holonomy Uniformizers & Rank-7 Collapse (`PiTower.Verified.CalegariDimitrovTangPi`)

Clean-room Lean 4 formalization of the analytic uniformization, denominator-cap, and
rank-7 (`k = 6`, `dim = 7`) holonomy collapse components of Calegari–Dimitrov–Tang
(`arXiv:2510.04156`, Theorem 2.1, Lemma 3.2, §3.3 Eq. 3.13) at `(α, β) = (-1/2, 1/2)`:

1. **Lemma 3.2 Closed-Form Uniformizers & Symmetry:**
   - `phiNum (v : ℂ) := -Complex.cos v / 2` and `pullbackH (v : ℂ) := -2 * v / Complex.sin v`
     are even (`φ_num (-v) = φ_num v`, `pullbackH (-v) = pullbackH v`), evaluate at `v₀ = π / 2`
     to `0` and `-π`, clear the branch-point radical (`1 - 4 * phiNum v ^ 2 = (Complex.sin v) ^ 2`),
     and satisfy critical values `phiNum (n * π) = -((-1)^n) / 2`.
   - `psiPi (z : ℂ) := Complex.sin (2 * z) / 2` and `pullbackHPsi (z : ℂ) := -(4 * z + π) / Complex.cos (2 * z)`
     satisfy `psiPi 0 = 0`, `deriv psiPi 0 = 1`, `pullbackHPsi 0 = -π`, and
     `1 - 4 * psiPi z ^ 2 = (Complex.cos (2 * z)) ^ 2`.
   - Along any local branch `v(z)` solving `v(z)^2 = π^2/4 + 2π z` with `v(0) = π/2`,
     `deriv v 0 = 2` and `deriv (phiNum ∘ v) 0 = 1` (confirming unit conformal mapping radius).
2. **Sharpened Theorem 2.1 Denominator Cap (`τ_k = H_k - k / (2 * (k + 1))`):**
   - Proves by exact induction that the CDT Theorem 2.1 matrix cap
     `(1 / (k + 1)^2) * ∑_{i=0}^k (2i + 1) * H_i` equals `sharpenedCap k := H_k - k / (2 * (k + 1))`.
   - Certifies `harmonicSum 6 = 49 / 20`, `sharpenedCap 6 = 283 / 140`,
     `sharpenedCap k < harmonicSum k` for all `k ≥ 1`, and the strict exponential separation
     `Real.exp (sharpenedCap 6) < 8 < Real.exp (harmonicSum 6)` plus positive CDT §3.3 slope
     `0 < 2 * Real.log 7 - sharpenedCap 6`.
3. **Rank-7 (`k = 6`, `dim = 7`) Overconvergent Holonomy Collapse:**
   - Connects `BorelDworkRationality.holonomy_poly_relation_of_exp_denom_jet_vanishing` and
     `BorelDworkRationality.andre_bost_disk_finrank_le` to any 7-tuple `f : Fin 7 → ℂ → ℂ`,
     instantiating the concrete `(k = 6, R = 7, R_eff = 7^2 = 49, D = 8)` witness showing exact
     rank-7 holonomy collapse on `Metric.ball 0 (7^2)`.
-/

namespace PiTower.CalegariDimitrovTangPi

open scoped Polynomial
open Complex Metric Finset Filter
open PiTower.BorelDworkRationality

/-! ## Section 1: CDT §3.3 Lemma 3.2 Closed-Form Uniformizers & Symmetry -/

/-- Closed-form `v`-parametrized uniformizer `φ_num(v) = -cos(v) / 2` for `(α, β) = (-1/2, 1/2)`. -/
noncomputable def phiNum (v : ℂ) : ℂ := -Complex.cos v / 2

/-- Pullback of the Apéry-limit function `H(z) = B(z) - π A(z)` along `φ`, expressed in `v`:
`H(φ(z)) = -2 v / sin(v)` where `v^2 = π^2 / 4 + 2 π z`. -/
noncomputable def pullbackH (v : ℂ) : ℂ := -2 * v / Complex.sin v

/-- Closed-form second uniformizer `ψ(z) = sin(2 z) / 2` for `(α, β) = (-1/2, 1/2)`. -/
noncomputable def psiPi (z : ℂ) : ℂ := Complex.sin (2 * z) / 2

/-- Pullback of `H` along `ψ`: `H(ψ(z)) = -(4 z + π) / cos(2 z)`. -/
noncomputable def pullbackHPsi (z : ℂ) : ℂ := -(4 * z + (Real.pi : ℂ)) / Complex.cos (2 * z)

/-- Evenness of `phiNum`: `phiNum (-v) = phiNum v` (so `phiNum v` is an entire function of `v^2`). -/
theorem phiNum_even (v : ℂ) : phiNum (-v) = phiNum v := by
  simp [phiNum, Complex.cos_neg]

/-- Evenness of `pullbackH`: `pullbackH (-v) = pullbackH v` (so `pullbackH v` is meromorphic in `v^2`). -/
theorem pullbackH_even (v : ℂ) : pullbackH (-v) = pullbackH v := by
  simp only [pullbackH, Complex.sin_neg]
  ring

/-- Basepoint evaluation of `phiNum` at `v₀ = π / 2`: `phiNum (π / 2) = 0`. -/
theorem phiNum_pi_div_two : phiNum ((Real.pi : ℂ) / 2) = 0 := by
  simp [phiNum, Complex.cos_pi_div_two]

/-- Basepoint evaluation of `pullbackH` at `v₀ = π / 2`: `pullbackH (π / 2) = -π`. -/
theorem pullbackH_pi_div_two : pullbackH ((Real.pi : ℂ) / 2) = -(Real.pi : ℂ) := by
  simp only [pullbackH, Complex.sin_pi_div_two, div_one]
  ring

/-- Basepoint evaluation of `pullbackHPsi` at `z = 0`: `pullbackHPsi 0 = -π`, matching `pullbackH (π / 2)`. -/
theorem pullbackHPsi_zero : pullbackHPsi 0 = -(Real.pi : ℂ) := by
  simp [pullbackHPsi]

/-- Critical values of `phiNum` at `v = n * π`: `phiNum (n * π) = -((-1)^n) / 2` (`±1/2`). -/
theorem phiNum_nat_mul_pi (n : ℕ) : phiNum ((n : ℂ) * (Real.pi : ℂ)) = -((-1 : ℂ) ^ n) / 2 := by
  have hcos : Complex.cos ((n : ℂ) * (Real.pi : ℂ)) = (-1 : ℂ) ^ n := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_cos,
      Real.cos_nat_mul_pi]
    push_cast
    rfl
  simp [phiNum, hcos]

/-- Branch-point radical resolution along `φ`: `1 - 4 * phiNum(v)^2 = sin(v)^2`. -/
theorem one_sub_four_mul_phiNum_sq (v : ℂ) :
    1 - 4 * (phiNum v) ^ 2 = (Complex.sin v) ^ 2 := by
  have hsc := Complex.sin_sq_add_cos_sq v
  dsimp only [phiNum]
  linear_combination -hsc

/-- Branch-point radical resolution along `ψ`: `1 - 4 * psiPi(z)^2 = cos(2 z)^2`. -/
theorem one_sub_four_mul_psiPi_sq (z : ℂ) :
    1 - 4 * (psiPi z) ^ 2 = (Complex.cos (2 * z)) ^ 2 := by
  have hsc := Complex.sin_sq_add_cos_sq (2 * z)
  dsimp only [psiPi]
  linear_combination -hsc

/-- Basepoint vanishing of `ψ`: `psiPi 0 = 0`. -/
theorem psiPi_zero : psiPi 0 = 0 := by
  simp [psiPi]

/-- Complex derivative of `psiPi` at every `z : ℂ`: `HasDerivAt psiPi (cos (2 z)) z`. -/
theorem hasDerivAt_psiPi (z : ℂ) : HasDerivAt psiPi (Complex.cos (2 * z)) z := by
  have h1 : HasDerivAt (fun w : ℂ => 2 * w) 2 z := by
    simpa using (hasDerivAt_id z).const_mul (2 : ℂ)
  have h2 : HasDerivAt (fun w : ℂ => Complex.sin (2 * w)) (Complex.cos (2 * z) * 2) z :=
    (Complex.hasDerivAt_sin (2 * z)).comp z h1
  have h3 : HasDerivAt psiPi (Complex.cos (2 * z) * 2 / 2) z := h2.div_const (2 : ℂ)
  have hsimp : Complex.cos (2 * z) * 2 / 2 = Complex.cos (2 * z) := by ring
  exact hsimp ▸ h3

/-- Unit conformal mapping radius of `ψ` at `0`: `deriv psiPi 0 = 1`. -/
theorem deriv_psiPi_zero : deriv psiPi 0 = 1 := by
  rw [(hasDerivAt_psiPi 0).deriv]
  simp

/-- Complex derivative of `phiNum` at every `v : ℂ`: `HasDerivAt phiNum (sin v / 2) v`. -/
theorem hasDerivAt_phiNum (v : ℂ) : HasDerivAt phiNum (Complex.sin v / 2) v := by
  have h1 : HasDerivAt (fun w : ℂ => -Complex.cos w) (Complex.sin v) v := by
    simpa using (Complex.hasDerivAt_cos v).fun_neg
  exact h1.div_const (2 : ℂ)

/-- Implicit derivative of any local branch `v(z)` solving `v(z)^2 = π^2/4 + 2π z` with `v(0) = π/2`:
`deriv v 0 = 2`. -/
theorem deriv_v_zero_eq_two {v : ℂ → ℂ} (hv_diff : DifferentiableAt ℂ v 0)
    (hv0 : v 0 = (Real.pi : ℂ) / 2)
    (hv_sq : (fun z : ℂ => (v z) ^ 2) =ᶠ[nhds (0 : ℂ)]
      (fun z : ℂ => (Real.pi : ℂ) ^ 2 / 4 + 2 * (Real.pi : ℂ) * z)) :
    deriv v 0 = 2 := by
  have hderiv_lhs : HasDerivAt (fun z : ℂ => (v z) ^ 2) (2 * v 0 * deriv v 0) 0 := by
    have hpow := hv_diff.hasDerivAt.fun_pow 2
    have hsimp : (2 : ℕ) * v 0 ^ (2 - 1) * deriv v 0 = 2 * v 0 * deriv v 0 := by
      simp [pow_one]
    exact hsimp ▸ hpow
  have hderiv_rhs : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) ^ 2 / 4 + 2 * (Real.pi : ℂ) * z)
      (2 * (Real.pi : ℂ)) 0 := by
    have hmul : HasDerivAt (fun z : ℂ => 2 * (Real.pi : ℂ) * z) (2 * (Real.pi : ℂ)) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (2 * (Real.pi : ℂ))
    simpa using hmul.const_add ((Real.pi : ℂ) ^ 2 / 4)
  have heq : deriv (fun z : ℂ => (v z) ^ 2) 0 =
      deriv (fun z : ℂ => (Real.pi : ℂ) ^ 2 / 4 + 2 * (Real.pi : ℂ) * z) 0 :=
    hv_sq.deriv_eq
  rw [hderiv_lhs.deriv, hderiv_rhs.deriv, hv0] at heq
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hmul_eq : (Real.pi : ℂ) * deriv v 0 = (Real.pi : ℂ) * 2 := by
    linear_combination heq
  exact mul_left_cancel₀ hpi_ne hmul_eq

/-- Unit conformal mapping radius of `φ(z) = phiNum (v z)` along `v(z)^2 = π^2/4 + 2π z` with
`v(0) = π/2`: `deriv (phiNum ∘ v) 0 = 1`. -/
theorem deriv_phi_comp_zero {v : ℂ → ℂ} (hv_diff : DifferentiableAt ℂ v 0)
    (hv0 : v 0 = (Real.pi : ℂ) / 2)
    (hv_sq : (fun z : ℂ => (v z) ^ 2) =ᶠ[nhds (0 : ℂ)]
      (fun z : ℂ => (Real.pi : ℂ) ^ 2 / 4 + 2 * (Real.pi : ℂ) * z)) :
    deriv (fun z : ℂ => phiNum (v z)) 0 = 1 := by
  have hv' : deriv v 0 = 2 := deriv_v_zero_eq_two hv_diff hv0 hv_sq
  have hcomp : HasDerivAt (fun z : ℂ => phiNum (v z)) ((Complex.sin (v 0) / 2) * deriv v 0) 0 :=
    (hasDerivAt_phiNum (v 0)).comp (0 : ℂ) hv_diff.hasDerivAt
  rw [hcomp.deriv, hv0, hv', Complex.sin_pi_div_two]
  norm_num

/-- Real-variable Apéry-limit function `H(x) = -(2 * arcsin(2x) + π) / √(1 - 4 x^2)`
from CDT §3.3 Eq. (3.13). -/
noncomputable def Hreal (x : ℝ) : ℝ :=
  -(2 * Real.arcsin (2 * x) + Real.pi) / Real.sqrt (1 - 4 * x ^ 2)

/-- **CDT §3.3 Pullback Identity along `φ` (Blueprint Subgoal S5):**
For every `v ∈ (0, π)`, `Hreal (-cos(v) / 2) = -2 v / sin(v)`. -/
theorem pullback_H_phi_real (v : ℝ) (h0 : 0 < v) (hπ : v < Real.pi) :
    Hreal (-(Real.cos v) / 2) = -2 * v / Real.sin v := by
  have hs : 0 < Real.sin v := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  have h1 : Real.arcsin (2 * (-(Real.cos v) / 2)) = v - Real.pi / 2 := by
    rw [show 2 * (-(Real.cos v) / 2) = -Real.cos v by ring, Real.arcsin_neg,
      Real.arcsin_eq_pi_div_two_sub_arccos, Real.arccos_cos h0.le hπ.le]
    ring
  have h2 : Real.sqrt (1 - 4 * (-(Real.cos v) / 2) ^ 2) = Real.sin v := by
    rw [show 1 - 4 * (-(Real.cos v) / 2) ^ 2 = Real.sin v ^ 2 by
      have := Real.sin_sq_add_cos_sq v; nlinarith]
    exact Real.sqrt_sq hs.le
  unfold Hreal
  rw [h1, h2]
  congr 1
  ring

/-- **CDT §3.3 Pullback Identity along `ψ`:**
For every `z ∈ (-π/4, π/4)`, `Hreal (sin(2z) / 2) = -(4z + π) / cos(2z)`. -/
theorem pullback_H_psi_real (z : ℝ) (h1 : -(Real.pi / 4) < z) (h2 : z < Real.pi / 4) :
    Hreal (Real.sin (2 * z) / 2) = -(4 * z + Real.pi) / Real.cos (2 * z) := by
  have hmem : 2 * z ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have hcos : 0 < Real.cos (2 * z) := Real.cos_pos_of_mem_Ioo hmem
  have hasin : Real.arcsin (2 * (Real.sin (2 * z) / 2)) = 2 * z := by
    rw [show 2 * (Real.sin (2 * z) / 2) = Real.sin (2 * z) by ring]
    exact Real.arcsin_sin hmem.1.le hmem.2.le
  have hsqrt : Real.sqrt (1 - 4 * (Real.sin (2 * z) / 2) ^ 2) = Real.cos (2 * z) := by
    rw [show 1 - 4 * (Real.sin (2 * z) / 2) ^ 2 = Real.cos (2 * z) ^ 2 by
      have := Real.sin_sq_add_cos_sq (2 * z); nlinarith]
    exact Real.sqrt_sq hcos.le
  unfold Hreal
  rw [hasin, hsqrt]
  congr 1
  ring

/-- **Infinite-Order Deck-Translation Monodromy along `ψ`:**
Shifting by `n * π` translates `pullbackHPsi` by `-4 n π / cos(2z)` (`H ↦ H - 4nπ A`),
certifying the infinite dihedral monodromy shift of CDT §3.3. -/
theorem pullbackHPsi_add_nat_mul_pi (z : ℂ) (n : ℕ) :
    pullbackHPsi (z + (n : ℂ) * (Real.pi : ℂ)) =
      pullbackHPsi z - (4 * (n : ℂ) * (Real.pi : ℂ)) / Complex.cos (2 * z) := by
  unfold pullbackHPsi
  have hcos : Complex.cos (2 * (z + (n : ℂ) * (Real.pi : ℂ))) = Complex.cos (2 * z) := by
    rw [show 2 * (z + (n : ℂ) * (Real.pi : ℂ)) = 2 * z + (n : ℂ) * (2 * (Real.pi : ℂ)) by ring]
    exact Complex.cos_add_nat_mul_two_pi (2 * z) n
  rw [hcos]
  ring

/-! ## Section 2: Sharpened Harmonic Denominator Cap (`τ_k = H_k - k / (2 * (k + 1))`) -/

/-- Exact rational harmonic sum `H_k = ∑_{j=1}^k 1 / j`. -/
def harmonicSum (k : ℕ) : ℚ :=
  ∑ j ∈ Finset.Icc 1 k, (1 : ℚ) / j

/-- Sharpened CDT Theorem 2.1 denominator cap for `{1, H, ..., H^k}`:
`τ_k = H_k - k / (2 * (k + 1))`. -/
def sharpenedCap (k : ℕ) : ℚ :=
  harmonicSum k - (k : ℚ) / (2 * (k + 1))

/-- Direct CDT Theorem 2.1 matrix cap formula `(1 / (k + 1)^2) * ∑_{i=0}^k (2i + 1) * H_i`
for the triangular denominator-capping matrix of `{1, H, ..., H^k}`. -/
def cdtMatrixCap (k : ℕ) : ℚ :=
  (∑ i ∈ Finset.range (k + 1), ((2 * i + 1 : ℕ) : ℚ) * harmonicSum i) / ((k + 1 : ℚ) ^ 2)

theorem harmonicSum_zero : harmonicSum 0 = 0 := by
  simp [harmonicSum]

theorem harmonicSum_succ (k : ℕ) :
    harmonicSum (k + 1) = harmonicSum k + (1 : ℚ) / (k + 1 : ℚ) := by
  unfold harmonicSum
  have hset : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : k + 1 ∉ Finset.Icc 1 k := by
    simp only [Finset.mem_Icc]
    omega
  rw [hset, Finset.sum_insert hnotmem, add_comm]
  push_cast
  rfl

/-- Closed-form weighted harmonic summation identity:
`∑_{i=0}^k (2i + 1) * H_i = (k + 1)^2 * H_k - k * (k + 1) / 2`. -/
theorem weighted_harmonic_sum_eq (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), ((2 * i + 1 : ℕ) : ℚ) * harmonicSum i =
      ((k + 1 : ℚ) ^ 2) * harmonicSum k - (k : ℚ) * (k + 1 : ℚ) / 2 := by
  induction k with
  | zero =>
    simp [harmonicSum_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, harmonicSum_succ]
    have hne : ((n + 1 : ℚ)) ≠ 0 := by positivity
    push_cast
    field_simp [hne]
    ring

/-- **Exact Equivalence of CDT Theorem 2.1 Matrix Cap and Sharpened Formula:**
For every `k : ℕ`, `cdtMatrixCap k = sharpenedCap k`. -/
theorem cdtMatrixCap_eq_sharpenedCap (k : ℕ) :
    cdtMatrixCap k = sharpenedCap k := by
  unfold cdtMatrixCap sharpenedCap
  rw [weighted_harmonic_sum_eq]
  have hne : (k + 1 : ℚ) ≠ 0 := by positivity
  field_simp [hne]

/-- Exact harmonic sum at `k = 6`: `H_6 = 49 / 20`. -/
theorem harmonicSum_six : harmonicSum 6 = 49 / 20 := by
  rw [harmonicSum_succ, harmonicSum_succ, harmonicSum_succ,
    harmonicSum_succ, harmonicSum_succ, harmonicSum_succ, harmonicSum_zero]
  norm_num

/-- Exact sharpened denominator cap at `k = 6`: `τ_6 = 283 / 140`. -/
theorem sharpenedCap_six : sharpenedCap 6 = 283 / 140 := by
  unfold sharpenedCap
  rw [harmonicSum_six]
  norm_num

/-- For every `k ≥ 1`, the sharpened cap strictly beats the naive harmonic sum:
`sharpenedCap k < harmonicSum k`. -/
theorem sharpenedCap_lt_harmonicSum {k : ℕ} (hk : 1 ≤ k) :
    sharpenedCap k < harmonicSum k := by
  unfold sharpenedCap
  have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hden_pos : (0 : ℚ) < 2 * ((k : ℚ) + 1) := by positivity
  have hpos : (0 : ℚ) < (k : ℚ) / (2 * ((k : ℚ) + 1)) := div_pos hk_pos hden_pos
  linarith

/-- Explicit savings at `k = 6`: `283 / 140 < 49 / 20` (saving `3 / 7`). -/
theorem sharpenedCap_six_lt_harmonicSum_six :
    sharpenedCap 6 < harmonicSum 6 ∧ harmonicSum 6 - sharpenedCap 6 = 3 / 7 := by
  rw [sharpenedCap_six, harmonicSum_six]
  constructor <;> norm_num

/-- Certified real bound: `sharpenedCap 6 = 283 / 140 < log 8` (`2.02143 < 2.07944`). -/
theorem sharpenedCap_six_lt_log_eight :
    (sharpenedCap 6 : ℝ) < Real.log 8 := by
  rw [sharpenedCap_six]
  have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    have hpow : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [hpow, Real.log_pow]
    norm_num
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  rw [h8]
  push_cast
  linarith

/-- Exponential separation (lower half): `exp(τ_6) < 8` (`7.549 < 8`). -/
theorem exp_sharpenedCap_six_lt_eight :
    Real.exp (sharpenedCap 6 : ℝ) < 8 := by
  calc Real.exp (sharpenedCap 6 : ℝ)
      < Real.exp (Real.log 8) := Real.exp_lt_exp.mpr sharpenedCap_six_lt_log_eight
    _ = 8 := Real.exp_log (by norm_num)

/-- Exponential separation (upper half): `8 < exp(H_6)` (`8 < 11.588`), proving that `D = 8`
is strictly achieved by `sharpenedCap 6` and strictly missed by the naive cap `harmonicSum 6`. -/
theorem eight_lt_exp_harmonicSum_six :
    (8 : ℝ) < Real.exp (harmonicSum 6 : ℝ) := by
  have hlt : Real.log (8 : ℝ) < (harmonicSum 6 : ℝ) := by
    rw [harmonicSum_six]
    have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
      have hpow : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [hpow, Real.log_pow]
      norm_num
    have hlog2 : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
    rw [h8]
    push_cast
    linarith
  calc (8 : ℝ) = Real.exp (Real.log 8) := (Real.exp_log (by norm_num)).symm
    _ < Real.exp (harmonicSum 6 : ℝ) := Real.exp_lt_exp.mpr hlt

/-- Positive CDT §3.3 slope at `(d = 1, k = 6, R = 7)`: `0 < 2 * log 7 - τ_6`
(since `τ_6 < log 8 < log 49 = 2 * log 7`). -/
theorem cdt_pi_slope_pos_at_k6_R7 :
    (0 : ℝ) < 2 * Real.log 7 - (sharpenedCap 6 : ℝ) := by
  have hlog_lt : Real.log (8 : ℝ) < Real.log ((7 : ℝ) ^ (2 : ℕ)) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at hlog_lt
  have hcap : (sharpenedCap 6 : ℝ) < Real.log 8 := sharpenedCap_six_lt_log_eight
  norm_num at hlog_lt
  linarith

/-! ## Section 3: Rank-7 (`k = 6`, `dim = 7`) Overconvergent Holonomy Collapse -/

/-- **General Rank-7 (`dim = 7`, `{1, H, ..., H^6}` Model) Holonomy Relation Collapse:**
For ANY 7 disk-holomorphic functions `f : Fin 7 → ℂ → ℂ` on `Metric.ball 0 R` (`1 ≤ D < R`),
polynomial coefficients `P : Fin 7 → Polynomial ℂ`, `0 < C`, `0 < M`, and denominator sequence
`1 ≤ d n ≤ C * D^n`, if the linear combination `F(z) = ∑ j : Fin 7, (P j).eval z * f j z`
satisfies `‖F z‖ ≤ M` on `‖z‖ ≤ R`, vanishes at `0` to order `K ≥ denomCutoff R D C M 0`, and
has integer-scaled Taylor coefficients `(d n : ℂ) * iteratedDeriv n F 0 = n! * a` for `n ≥ K`,
then `F = 0` identically on `Metric.ball 0 R`. -/
theorem rank7_holonomy_relation_vanish
    {K : ℕ} {R D C M : ℝ} {P : Fin 7 → Polynomial ℂ} {f : Fin 7 → ℂ → ℂ} {d : ℕ → ℕ}
    (hf : ∀ j : Fin 7, DiffContOnCl ℂ (f j) (Metric.ball (0 : ℂ) R))
    (hD : 1 ≤ D) (hDR : D < R) (hC : 0 < C) (hM : 0 < M)
    (hK : denomCutoff R D C M 0 ≤ K)
    (hbound : ∀ z : ℂ, ‖z‖ ≤ R → ‖∑ j : Fin 7, (P j).eval z * f j z‖ ≤ M)
    (hjet : ∀ n : ℕ, n < K →
      iteratedDeriv n (fun z => ∑ j : Fin 7, (P j).eval z * f j z) 0 = 0)
    (hd_pos : ∀ n : ℕ, 1 ≤ d n)
    (hd_growth : ∀ n : ℕ, (d n : ℝ) ≤ C * D ^ n)
    (hint : ∀ n : ℕ, K ≤ n → ∃ a : ℤ,
      (d n : ℂ) * iteratedDeriv n (fun z => ∑ j : Fin 7, (P j).eval z * f j z) 0 =
        (n.factorial : ℂ) * (a : ℂ)) :
    ∀ z ∈ Metric.ball (0 : ℂ) R, ∑ j : Fin 7, (P j).eval z * f j z = 0 :=
  holonomy_poly_relation_of_exp_denom_jet_vanishing hf (lt_of_lt_of_le zero_lt_one hD)
    hDR hC hM hK hbound hjet hd_pos hd_growth hint

/-- **Rank-7 Overconvergent Disk Subspace Dimension Bound:**
For any 7-tuple `f : Fin 7 → ℂ → ℂ` satisfying the uniform overconvergent denominator-slope
hypotheses on `Metric.ball 0 R` (`1 ≤ D < R`), the `ℂ`-span of their restrictions to
`Metric.ball 0 R` has `Module.finrank ℂ ≤ denomCutoff R D C M N₀`. -/
theorem rank7_holonomy_subspace_finrank_le
    {R D C M : ℝ} {N₀ : ℕ} {f : Fin 7 → ℂ → ℂ} {d : Fin 7 → ℕ → ℕ}
    (hD : 1 ≤ D) (hDR : D < R) (hC : 0 < C) (hM : 0 < M)
    (hf : ∀ j : Fin 7, DiffContOnCl ℂ (f j) (Metric.ball (0 : ℂ) R))
    (hbound : ∀ j : Fin 7, ∀ z : ℂ, ‖z‖ ≤ R → ‖f j z‖ ≤ M)
    (hd_pos : ∀ j : Fin 7, ∀ n : ℕ, 1 ≤ d j n)
    (hd_growth : ∀ j : Fin 7, ∀ n : ℕ, (d j n : ℝ) ≤ C * D ^ n)
    (hint : ∀ j : Fin 7, ∀ n : ℕ, N₀ ≤ n → ∃ a : ℤ,
      (d j n : ℂ) * iteratedDeriv n (f j) 0 = (n.factorial : ℂ) * (a : ℂ)) :
    Module.finrank ℂ
      (Submodule.span ℂ (Set.range fun j : Fin 7 => fun z : Metric.ball (0 : ℂ) R => f j z.1)) ≤
      denomCutoff R D C M N₀ := by
  refine andre_bost_disk_finrank_le hD hDR hC hM _ ?_
  rintro g ⟨j, rfl⟩
  exact ⟨f j, d j, fun _ => rfl, hf j, hbound j, hd_pos j, hd_growth j, hint j⟩

/-- Explicit cutoff evaluation at the CDT §3.3 `(k = 6, R = 7, R_eff = 7^2 = 49, D = 8)`
unit-normalized parameters `(C = 1, M = 1, N₀ = 0)`: `denomCutoff (7^2) 8 1 1 0 = 1`. -/
theorem denomCutoff_cdt_pi_unit :
    denomCutoff ((7 : ℝ) ^ (2 : ℕ)) 8 1 1 0 = 1 := by
  unfold denomCutoff
  simp

/-- **Concrete CDT §3.3 Rank-7 Parameter Witness (`k = 6, R = 7, R_eff = 7^2 = 49, D = 8`):**
Combines:
1. Strict denominator separation `exp(τ_6) < 8 < exp(H_6)` and overconvergence `8 < 7^2`,
2. Positive holonomy slope `0 < 2 * log 7 - τ_6`, and
3. Unconditional rank-7 holonomy collapse on `Metric.ball 0 (7^2)` for any 7 disk-holomorphic
   functions with denominator growth `≤ C * 8^n` and jet vanishing up to `denomCutoff (7^2) 8 C M 0`. -/
theorem cdt_pi_rank7_witness_collapse :
    Real.exp (sharpenedCap 6 : ℝ) < 8 ∧
    (8 : ℝ) < Real.exp (harmonicSum 6 : ℝ) ∧
    (8 : ℝ) < (7 : ℝ) ^ (2 : ℕ) ∧
    (0 : ℝ) < 2 * Real.log 7 - (sharpenedCap 6 : ℝ) ∧
    ∀ {K : ℕ} {C M : ℝ} {P : Fin 7 → Polynomial ℂ} {f : Fin 7 → ℂ → ℂ} {d : ℕ → ℕ},
      (∀ j : Fin 7, DiffContOnCl ℂ (f j) (Metric.ball (0 : ℂ) ((7 : ℝ) ^ (2 : ℕ)))) →
      0 < C → 0 < M →
      denomCutoff ((7 : ℝ) ^ (2 : ℕ)) 8 C M 0 ≤ K →
      (∀ z : ℂ, ‖z‖ ≤ (7 : ℝ) ^ (2 : ℕ) → ‖∑ j : Fin 7, (P j).eval z * f j z‖ ≤ M) →
      (∀ n : ℕ, n < K →
        iteratedDeriv n (fun z => ∑ j : Fin 7, (P j).eval z * f j z) 0 = 0) →
      (∀ n : ℕ, 1 ≤ d n) →
      (∀ n : ℕ, (d n : ℝ) ≤ C * (8 : ℝ) ^ n) →
      (∀ n : ℕ, K ≤ n → ∃ a : ℤ,
        (d n : ℂ) * iteratedDeriv n (fun z => ∑ j : Fin 7, (P j).eval z * f j z) 0 =
          (n.factorial : ℂ) * (a : ℂ)) →
      ∀ z ∈ Metric.ball (0 : ℂ) ((7 : ℝ) ^ (2 : ℕ)),
        ∑ j : Fin 7, (P j).eval z * f j z = 0 := by
  refine ⟨exp_sharpenedCap_six_lt_eight, eight_lt_exp_harmonicSum_six, by norm_num,
    cdt_pi_slope_pos_at_k6_R7, ?_⟩
  intro K C M P f d hf hC hM hK hbound hjet hd_pos hd_growth hint
  exact rank7_holonomy_relation_vanish hf (by norm_num) (by norm_num) hC hM hK
    hbound hjet hd_pos hd_growth hint

end PiTower.CalegariDimitrovTangPi
