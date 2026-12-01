import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.NumberTheory.NumberField.House
import PiTower.Verified.AbstractExpImplications
import PiTower.Verified.BarrierSchanuelDefectAndEulerGs
import PiTower.Verified.FrozenRound4
import PiTower.Verified.GelfondSchneider
import PiTower.Verified.HermiteLindemann
import PiTower.Verified.SchneiderEngine
import PiTower.Verified.SiegelAndSubharmonicBounds
import PiTower.Verified.TijdemanZeroEstimate

/-!
# Inhomogeneous Baker's Theorem for Two Logarithms (`W14-A2`, Stage 2 Complete)

Unconditional qualitative Baker theorem at `n = 2` for `(ℂ, Complex.exp)`: reduction to the
inhomogeneous irrational case, two-variable auxiliary function and diagonal chain rule,
number-field Siegel construction, Schwarz extrapolation induction across `k ≤ 8`, Tijdeman
zero-count contradiction, transcendence of `Real.pi + Real.log 2`, the `n ≤ 2` restriction of
`SatisfiesBaker ℂ complexExpUnit`, and O3 necessity controls.
-/

namespace PiTower.Staging.W14A2BakerTwoLogsComplete

open scoped Polynomial NumberField
open Complex Finset Metric

/-! ## Section 1: Exact Reduction Theorem and `π + log 2` Corollary -/

/-- Qualitative Baker property at `n = 2` for `(ℂ, Complex.exp)`. -/
def BakerN2Prop : Prop :=
  ∀ (lam : Fin 2 → ℂ),
    LinearIndependent ℚ lam →
    (∀ i : Fin 2, IsAlgebraic ℚ (Complex.exp (lam i))) →
    LinearIndependent ↥(algebraicClosure ℚ ℂ) (Fin.cons (1 : ℂ) lam)

/-- Core inhomogeneous irrational case of two-logarithm Baker's theorem. -/
def BakerN2InhomIrrationalCore : Prop :=
  ¬ ∃ (lam₁ lam₂ β₀ β₁ : ℂ),
    LinearIndependent ℚ ![lam₁, lam₂] ∧
    IsAlgebraic ℚ (Complex.exp lam₁) ∧ IsAlgebraic ℚ (Complex.exp lam₂) ∧
    IsAlgebraic ℚ β₀ ∧ IsAlgebraic ℚ β₁ ∧ β₀ ≠ 0 ∧
    (¬ ∃ q : ℚ, β₁ = (q : ℂ)) ∧ lam₂ = β₀ + β₁ * lam₁

private theorem exp_int_mul_eq_zpow (n : ℤ) (z : ℂ) :
    Complex.exp ((n : ℂ) * z) = Complex.exp z ^ n := by
  cases n with
  | ofNat k => simpa using Complex.exp_nat_mul z k
  | negSucc k =>
    have hneg : ((Int.negSucc k : ℤ) : ℂ) * z = -(((k + 1 : ℕ) : ℂ) * z) := by push_cast; ring
    rw [hneg, Complex.exp_neg, Complex.exp_nat_mul, zpow_negSucc]

private theorem isAlgebraic_neg {x : ℂ} (hx : IsAlgebraic ℚ x) : IsAlgebraic ℚ (-x) :=
  mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℂ).neg_mem (mem_algebraicClosure_iff.mpr hx))

private theorem isAlgebraic_div {x y : ℂ} (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    IsAlgebraic ℚ (x / y) :=
  mem_algebraicClosure_iff.mp
    ((algebraicClosure ℚ ℂ).div_mem (mem_algebraicClosure_iff.mpr hx) (mem_algebraicClosure_iff.mpr hy))

private theorem isAlgebraic_mul {x y : ℂ} (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    IsAlgebraic ℚ (x * y) :=
  mem_algebraicClosure_iff.mp
    ((algebraicClosure ℚ ℂ).mul_mem (mem_algebraicClosure_iff.mpr hx) (mem_algebraicClosure_iff.mpr hy))

private theorem isAlgebraic_pow {x : ℂ} (hx : IsAlgebraic ℚ x) (n : ℕ) : IsAlgebraic ℚ (x ^ n) :=
  mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℂ).pow_mem (mem_algebraicClosure_iff.mpr hx) n)

private theorem isAlgebraic_zpow {x : ℂ} (hx : IsAlgebraic ℚ x) (n : ℤ) : IsAlgebraic ℚ (x ^ n) := by
  cases n with
  | ofNat k => simpa using isAlgebraic_pow hx k
  | negSucc k =>
    rw [zpow_negSucc]
    exact mem_algebraicClosure_iff.mp
      ((algebraicClosure ℚ ℂ).inv_mem (mem_algebraicClosure_iff.mpr (isAlgebraic_pow hx (k + 1))))

private theorem isAlgebraic_rat (q : ℚ) : IsAlgebraic ℚ (q : ℂ) := by
  simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) q)

private theorem isAlgebraic_I : IsAlgebraic ℚ Complex.I :=
  ⟨Polynomial.X ^ 2 + 1, fun h0 => by
    have := congrArg (fun p : ℚ[X] => p.eval 0) h0; simp at this, by simp⟩

/-- Unconditional reduction of `BakerN2Prop` to `BakerN2InhomIrrationalCore`. -/
theorem baker_n2_reduction_to_inhomogeneous_irrational (hcore : BakerN2InhomIrrationalCore) :
    BakerN2Prop := by
  intro lam hli halg
  set lam₁ : ℂ := lam 0; set lam₂ : ℂ := lam 1
  have hli' : LinearIndependent ℚ ![lam₁, lam₂] :=
    (show lam = ![lam₁, lam₂] from by ext i; fin_cases i <;> rfl) ▸ hli
  have hlam₁_ne : lam₁ ≠ 0 := hli.ne_zero 0
  have hα₁ : IsAlgebraic ℚ (Complex.exp lam₁) := halg 0
  have hα₂ : IsAlgebraic ℚ (Complex.exp lam₂) := halg 1
  by_contra hdep
  rw [Fintype.not_linearIndependent_iff] at hdep
  obtain ⟨c, hc_sum, i₀, hi₀⟩ := hdep
  have hrel_c : (c 0 : ℂ) + (c 1 : ℂ) * lam₁ + (c 2 : ℂ) * lam₂ = 0 := by
    rw [Fin.sum_univ_succ, Fin.cons_zero] at hc_sum; simp_rw [Fin.cons_succ] at hc_sum
    rw [Fin.sum_univ_two] at hc_sum
    simpa [Algebra.smul_def, lam₁, lam₂, add_assoc] using hc_sum
  have hc0_alg : IsAlgebraic ℚ (c 0 : ℂ) := mem_algebraicClosure_iff.mp (c 0).2
  have hc1_alg : IsAlgebraic ℚ (c 1 : ℂ) := mem_algebraicClosure_iff.mp (c 1).2
  have hc2_alg : IsAlgebraic ℚ (c 2 : ℂ) := mem_algebraicClosure_iff.mp (c 2).2
  by_cases hc2 : (c 2 : ℂ) = 0
  · by_cases hc1 : (c 1 : ℂ) = 0
    · have hc0 : (c 0 : ℂ) = 0 := by rw [hc1, hc2] at hrel_c; simpa using hrel_c
      apply hi₀; fin_cases i₀ <;> exact Subtype.ext (by assumption)
    · have hlam₁_eq : lam₁ = -(c 0 : ℂ) / (c 1 : ℂ) := by
        rw [hc2, zero_mul, add_zero] at hrel_c; field_simp [hc1]; linear_combination hrel_c
      exact PiTower.transcendental_exp_of_isAlgebraic_ne_zero
        (hlam₁_eq ▸ isAlgebraic_div (isAlgebraic_neg hc0_alg) hc1_alg) hlam₁_ne hα₁
  · set β₀ : ℂ := -(c 0 : ℂ) / (c 2 : ℂ); set β₁ : ℂ := -(c 1 : ℂ) / (c 2 : ℂ)
    have hβ₀_alg : IsAlgebraic ℚ β₀ := isAlgebraic_div (isAlgebraic_neg hc0_alg) hc2_alg
    have hβ₁_alg : IsAlgebraic ℚ β₁ := isAlgebraic_div (isAlgebraic_neg hc1_alg) hc2_alg
    have hlam₂_eq : lam₂ = β₀ + β₁ * lam₁ := by
      dsimp only [β₀, β₁]; field_simp [hc2]; linear_combination hrel_c
    by_cases hβ₀ : β₀ = 0
    · have hlam₂_hom : lam₂ = β₁ * lam₁ := by rw [hlam₂_eq, hβ₀, zero_add]
      have hβ₁_irr : ¬ ∃ q : ℚ, β₁ = (q : ℂ) := by
        rintro ⟨q, hq⟩
        have hlin : (q : ℂ) * lam₁ + ((-1 : ℚ) : ℂ) * lam₂ = 0 := by
          rw [← hq, hlam₂_hom]; push_cast; ring
        have hp := (PiTower.AbstractExpImplications.pair_of_linInd hli' q (-1) hlin).2
        norm_num at hp
      have htrans := PiTower.gelfond_schneider_complex hα₁ hβ₁_alg hβ₁_irr hlam₁_ne rfl
      rw [← hlam₂_hom] at htrans; exact htrans hα₂
    · by_cases hβ₁_rat : ∃ q : ℚ, β₁ = (q : ℂ)
      · rcases hβ₁_rat with ⟨q, hq⟩
        have hq_mul : (q.den : ℂ) * β₁ = (q.num : ℂ) := by
          have hC := congrArg (algebraMap ℚ ℂ) (Rat.mul_den_eq_num q)
          simp only [map_mul, map_natCast, map_intCast, eq_ratCast] at hC
          rw [hq, mul_comm]; exact hC
        have hexp_eq : (q.den : ℂ) * β₀ = (q.den : ℂ) * lam₂ - (q.num : ℂ) * lam₁ := by
          calc (q.den : ℂ) * β₀ = (q.den : ℂ) * (lam₂ - β₁ * lam₁) := by rw [hlam₂_eq]; ring
            _ = (q.den : ℂ) * lam₂ - ((q.den : ℂ) * β₁) * lam₁ := by ring
            _ = (q.den : ℂ) * lam₂ - (q.num : ℂ) * lam₁ := by rw [hq_mul]
        have hexp_alg : IsAlgebraic ℚ (Complex.exp ((q.den : ℂ) * β₀)) := by
          rw [hexp_eq, Complex.exp_sub, Complex.exp_nat_mul, exp_int_mul_eq_zpow]
          exact isAlgebraic_div (isAlgebraic_pow hα₂ q.den) (isAlgebraic_zpow hα₁ q.num)
        exact PiTower.transcendental_exp_of_isAlgebraic_ne_zero
          (isAlgebraic_mul (isAlgebraic_rat (q.den : ℚ)) hβ₀_alg)
          (mul_ne_zero (Nat.cast_ne_zero.mpr q.den_nz) hβ₀) hexp_alg
      · exact hcore ⟨lam₁, lam₂, β₀, β₁, hli', hα₁, hα₂, hβ₀_alg, hβ₁_alg, hβ₀, hβ₁_rat, hlam₂_eq⟩

/-- Direct corollary of `BakerN2Prop`: `π + log 2` is transcendental over `ℚ`. -/
theorem transcendental_pi_add_log_two_of_baker_n2 (hbaker : BakerN2Prop) :
    Transcendental ℚ ((Real.pi : ℂ) + ((Real.log 2 : ℝ) : ℂ)) := by
  let lam : Fin 2 → ℂ := ![Complex.I * (Real.pi : ℂ), ((Real.log 2 : ℝ) : ℂ)]
  have hli : LinearIndependent ℚ lam := by
    apply PiTower.AbstractExpImplications.linInd_pair
    intro s t hrel
    have him := congrArg Complex.im hrel
    simp only [Complex.add_im, Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im,
      mul_zero, zero_mul, one_mul, add_zero, zero_add] at him
    have hs0 : s = 0 := Rat.cast_injective ((mul_eq_zero.mp him).resolve_right Real.pi_ne_zero)
    have hre := congrArg Complex.re hrel
    simp only [hs0, Rat.cast_zero, zero_mul, zero_add, Complex.mul_re, Complex.ratCast_re,
      Complex.ratCast_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, mul_zero,
      sub_zero] at hre
    exact ⟨hs0, Rat.cast_injective ((mul_eq_zero.mp hre).resolve_right (Real.log_pos (by norm_num)).ne')⟩
  have halg_exp : ∀ i : Fin 2, IsAlgebraic ℚ (Complex.exp (lam i)) := by
    have h0 : Complex.exp (Complex.I * (Real.pi : ℂ)) = (-1 : ℂ) := by rw [mul_comm, Complex.exp_pi_mul_I]
    have h1 : Complex.exp ((Real.log 2 : ℝ) : ℂ) = (2 : ℂ) := by
      rw [← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_cast
    intro i; match i with
    | 0 => change IsAlgebraic ℚ (Complex.exp (Complex.I * (Real.pi : ℂ))); rw [h0]; exact isAlgebraic_rat (-1)
    | 1 => change IsAlgebraic ℚ (Complex.exp ((Real.log 2 : ℝ) : ℂ)); rw [h1]; exact isAlgebraic_rat 2
  have hQbar := hbaker lam hli halg_exp
  intro halg_sum
  let c : Fin 3 → ↥(algebraicClosure ℚ ℂ) :=
    ![⟨-((Real.pi : ℂ) + ((Real.log 2 : ℝ) : ℂ)), mem_algebraicClosure_iff.mpr (isAlgebraic_neg halg_sum)⟩,
      ⟨-Complex.I, mem_algebraicClosure_iff.mpr (isAlgebraic_neg isAlgebraic_I)⟩, 1]
  have hc_sum : ∑ i : Fin 3, c i • (@Fin.cons 2 (fun _ => ℂ) (1 : ℂ) lam i) = 0 := by
    rw [Fin.sum_univ_succ, Fin.cons_zero]; simp_rw [Fin.cons_succ]; rw [Fin.sum_univ_two]
    simp only [c, lam, Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def, mul_one]
    change -((Real.pi : ℂ) + ((Real.log 2 : ℝ) : ℂ)) +
      ((-Complex.I) * (Complex.I * (Real.pi : ℂ)) + 1 * ((Real.log 2 : ℝ) : ℂ)) = 0
    calc _ = -(Real.pi : ℂ) - (Complex.I * Complex.I) * (Real.pi : ℂ) := by ring
      _ = -(Real.pi : ℂ) - (-1) * (Real.pi : ℂ) := by rw [Complex.I_mul_I]
      _ = 0 := by ring
  exact one_ne_zero ((Fintype.linearIndependent_iff.mp hQbar c hc_sum) 2)

/-! ## Section 2: Baker Auxiliary Function and Mixed Partial Derivative Algebra -/

def bakerL0 (N : ℕ) : ℕ := N ^ 7
def bakerL1 (N : ℕ) : ℕ := N ^ 4
def bakerT0 (N : ℕ) : ℕ := 256 * N ^ 6
def bakerS0 (N : ℕ) : ℕ := N ^ 2
def bakerS (N k : ℕ) : ℕ := N ^ (2 + k)
def bakerT (N k : ℕ) : ℕ := 2 ^ (8 - k) * N ^ 6

theorem bakerS_zero (N : ℕ) : bakerS N 0 = bakerS0 N := by simp [bakerS, bakerS0]
theorem bakerT_zero (N : ℕ) : bakerT N 0 = bakerT0 N := by norm_num [bakerT, bakerT0]
theorem bakerS_succ (N k : ℕ) : bakerS N (k + 1) = N * bakerS N k := by
  simp only [bakerS, show 2 + (k + 1) = (2 + k) + 1 by omega, pow_succ']
theorem bakerT_eq_two_mul_succ {N k : ℕ} (hk : k ≤ 7) : bakerT N k = 2 * bakerT N (k + 1) := by
  simp only [bakerT, show 8 - k = (8 - (k + 1)) + 1 by omega, pow_succ']; ring
theorem bakerS_eight (N : ℕ) : bakerS N 8 = N ^ 10 := by simp [bakerS]
theorem bakerT_eight (N : ℕ) : bakerT N 8 = N ^ 6 := by simp [bakerT]

/-- Exact `w₁`-derivative polynomial factor for `w₁ ^ l₀ * exp (l₂ * β₀ * w₁)`. -/
def polyDerivFactor (l₀ l₂ m₁ : ℕ) (β₀ z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (m₁ + 1),
    (Nat.choose m₁ j : ℂ) * (Nat.descFactorial l₀ j : ℂ) *
      z ^ (l₀ - j) * ((l₂ : ℂ) * β₀) ^ (m₁ - j)

/-- Baker's `(m₁, m₂)` partial-derivative auxiliary function on `(z, lam₁ * z)`. -/
noncomputable def bakerPhi (L₀ L₁ : ℕ) (lam₁ lam₂ β₀ β₁ : ℂ)
    (c : Fin (L₀ + 1) → Fin (L₁ + 1) → Fin (L₁ + 1) → ℂ) (m₁ m₂ : ℕ) (z : ℂ) : ℂ :=
  ∑ l₀ : Fin (L₀ + 1), ∑ l₁ : Fin (L₁ + 1), ∑ l₂ : Fin (L₁ + 1),
    c l₀ l₁ l₂ * polyDerivFactor l₀.1 l₂.1 m₁ β₀ z *
      ((l₁.1 : ℂ) + (l₂.1 : ℂ) * β₁) ^ m₂ *
      Complex.exp (((l₁.1 : ℂ) * lam₁ + (l₂.1 : ℂ) * lam₂) * z)

/-- Algebraic expression equal to `bakerPhi` at integer evaluation points `z = s`. -/
def bakerDerivVal (L₀ L₁ : ℕ) (α₁ α₂ β₀ β₁ : ℂ)
    (c : Fin (L₀ + 1) → Fin (L₁ + 1) → Fin (L₁ + 1) → ℤ) (m₁ m₂ s : ℕ) : ℂ :=
  ∑ l₀ : Fin (L₀ + 1), ∑ l₁ : Fin (L₁ + 1), ∑ l₂ : Fin (L₁ + 1),
    (c l₀ l₁ l₂ : ℂ) * polyDerivFactor l₀.1 l₂.1 m₁ β₀ (s : ℂ) *
      ((l₁.1 : ℂ) + (l₂.1 : ℂ) * β₁) ^ m₂ * (α₁ ^ (l₁.1 * s) * α₂ ^ (l₂.1 * s))

theorem bakerPhi_nat_eq_bakerDerivVal {L₀ L₁ : ℕ} {lam₁ lam₂ α₁ α₂ β₀ β₁ : ℂ}
    (hα₁ : Complex.exp lam₁ = α₁) (hα₂ : Complex.exp lam₂ = α₂)
    (c : Fin (L₀ + 1) → Fin (L₁ + 1) → Fin (L₁ + 1) → ℤ) (m₁ m₂ s : ℕ) :
    bakerPhi L₀ L₁ lam₁ lam₂ β₀ β₁ (fun l₀ l₁ l₂ => (c l₀ l₁ l₂ : ℂ)) m₁ m₂ (s : ℂ) =
      bakerDerivVal L₀ L₁ α₁ α₂ β₀ β₁ c m₁ m₂ s := by
  simp only [bakerPhi, bakerDerivVal]
  refine Finset.sum_congr rfl fun l₀ _ => Finset.sum_congr rfl fun l₁ _ =>
    Finset.sum_congr rfl fun l₂ _ => ?_
  have hexp : Complex.exp (((l₁.1 : ℂ) * lam₁ + (l₂.1 : ℂ) * lam₂) * (s : ℂ)) =
      α₁ ^ (l₁.1 * s) * α₂ ^ (l₂.1 * s) := by
    rw [show ((l₁.1 : ℂ) * lam₁ + (l₂.1 : ℂ) * lam₂) * (s : ℂ) =
        ((l₁.1 * s : ℕ) : ℂ) * lam₁ + ((l₂.1 * s : ℕ) : ℂ) * lam₂ by push_cast; ring,
      Complex.exp_add, Complex.exp_nat_mul, Complex.exp_nat_mul, hα₁, hα₂]
  rw [hexp]

theorem differentiable_bakerPhi (L₀ L₁ : ℕ) (lam₁ lam₂ β₀ β₁ : ℂ)
    (c : Fin (L₀ + 1) → Fin (L₁ + 1) → Fin (L₁ + 1) → ℂ) (m₁ m₂ : ℕ) :
    Differentiable ℂ (bakerPhi L₀ L₁ lam₁ lam₂ β₀ β₁ c m₁ m₂) := by
  unfold bakerPhi polyDerivFactor; fun_prop

private theorem pascal_sum_shift (t : ℕ) (G : ℕ → ℂ) :
    (∑ r ∈ Finset.range (t + 1), (Nat.choose t r : ℂ) * G (r + 1)) +
      (∑ r ∈ Finset.range (t + 1), (Nat.choose t r : ℂ) * G r) =
      ∑ r ∈ Finset.range (t + 2), (Nat.choose (t + 1) r : ℂ) * G r := by
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul,
    Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul,
    Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul,
    Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul]
  have hsum : (∑ r ∈ Finset.range t, (Nat.choose t r : ℂ) * G (r + 1)) +
      (∑ r ∈ Finset.range t, (Nat.choose t (r + 1) : ℂ) * G (r + 1)) =
      ∑ r ∈ Finset.range t, (Nat.choose (t + 1) (r + 1) : ℂ) * G (r + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Nat.choose_succ_succ]; push_cast; ring
  linear_combination hsum

private theorem hasDerivAt_descFactorial_pow (l₀ j : ℕ) (z : ℂ) :
    HasDerivAt (fun w : ℂ => (Nat.descFactorial l₀ j : ℂ) * w ^ (l₀ - j))
      ((Nat.descFactorial l₀ (j + 1) : ℂ) * z ^ (l₀ - (j + 1))) z := by
  by_cases hj : j < l₀
  · have hp : HasDerivAt (fun w : ℂ => w ^ (l₀ - j)) (((l₀ - j : ℕ) : ℂ) * z ^ (l₀ - j - 1)) z := by
      simpa using hasDerivAt_pow (l₀ - j) z
    refine (hp.const_mul (Nat.descFactorial l₀ j : ℂ)).congr_deriv ?_
    rw [show l₀ - j - 1 = l₀ - (j + 1) by omega, Nat.descFactorial_succ, Nat.cast_mul]; ring
  · have hdf0 : Nat.descFactorial l₀ (j + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    simp only [show l₀ - j = 0 by omega, pow_zero, mul_one, hdf0, Nat.cast_zero, zero_mul]
    exact hasDerivAt_const z _

private theorem hasDerivAt_polyDerivFactor (l₀ l₂ m₁ : ℕ) (β₀ z : ℂ) :
    HasDerivAt (fun w : ℂ => polyDerivFactor l₀ l₂ m₁ β₀ w)
      (∑ j ∈ Finset.range (m₁ + 1),
        (Nat.choose m₁ j : ℂ) * (Nat.descFactorial l₀ (j + 1) : ℂ) *
          z ^ (l₀ - (j + 1)) * ((l₂ : ℂ) * β₀) ^ (m₁ - j)) z := by
  unfold polyDerivFactor
  have hsum : HasDerivAt
      (fun w : ℂ => ∑ j ∈ Finset.range (m₁ + 1), (Nat.choose m₁ j : ℂ) *
        (Nat.descFactorial l₀ j : ℂ) * w ^ (l₀ - j) * ((l₂ : ℂ) * β₀) ^ (m₁ - j))
      (∑ j ∈ Finset.range (m₁ + 1), ((Nat.choose m₁ j : ℂ) *
        ((Nat.descFactorial l₀ (j + 1) : ℂ) * z ^ (l₀ - (j + 1)))) * ((l₂ : ℂ) * β₀) ^ (m₁ - j)) z :=
    HasDerivAt.fun_sum fun j _ => by
      simpa only [mul_assoc] using
        ((hasDerivAt_descFactorial_pow l₀ j z).const_mul (Nat.choose m₁ j : ℂ)).mul_const (((l₂ : ℂ) * β₀) ^ (m₁ - j))
  exact hsum.congr_deriv (Finset.sum_congr rfl fun j _ => by ring)

private theorem polyDerivFactor_succ_eq (l₀ l₂ m₁ : ℕ) (β₀ z : ℂ) :
    (∑ j ∈ Finset.range (m₁ + 1),
        (Nat.choose m₁ j : ℂ) * (Nat.descFactorial l₀ (j + 1) : ℂ) *
          z ^ (l₀ - (j + 1)) * ((l₂ : ℂ) * β₀) ^ (m₁ - j)) +
      ((l₂ : ℂ) * β₀) * polyDerivFactor l₀ l₂ m₁ β₀ z =
      polyDerivFactor l₀ l₂ (m₁ + 1) β₀ z := by
  let G : ℕ → ℂ := fun j => (Nat.descFactorial l₀ j : ℂ) * z ^ (l₀ - j) * ((l₂ : ℂ) * β₀) ^ (m₁ + 1 - j)
  have hA : ∑ j ∈ Finset.range (m₁ + 1), (Nat.choose m₁ j : ℂ) * (Nat.descFactorial l₀ (j + 1) : ℂ) *
      z ^ (l₀ - (j + 1)) * ((l₂ : ℂ) * β₀) ^ (m₁ - j) =
      ∑ j ∈ Finset.range (m₁ + 1), (Nat.choose m₁ j : ℂ) * G (j + 1) :=
    Finset.sum_congr rfl fun j _ => by simp only [G, show m₁ + 1 - (j + 1) = m₁ - j by omega]; ring
  have hB : ((l₂ : ℂ) * β₀) * polyDerivFactor l₀ l₂ m₁ β₀ z =
      ∑ j ∈ Finset.range (m₁ + 1), (Nat.choose m₁ j : ℂ) * G j := by
    simp only [polyDerivFactor, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => by
      have hj_le : j ≤ m₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [G, show m₁ + 1 - j = (m₁ - j) + 1 by omega, pow_succ']; ring
  have hC : polyDerivFactor l₀ l₂ (m₁ + 1) β₀ z =
      ∑ j ∈ Finset.range (m₁ + 2), (Nat.choose (m₁ + 1) j : ℂ) * G j :=
    Finset.sum_congr rfl fun j _ => by simp only [G]; ring
  rw [hA, hB, hC]; exact pascal_sum_shift m₁ G

private theorem hasDerivAt_bakerPhi_term {lam₁ lam₂ β₀ β₁ : ℂ}
    (hrel : lam₂ = β₀ + β₁ * lam₁) (c_val : ℂ) (l₀ l₁ l₂ m₁ m₂ : ℕ) (z : ℂ) :
    HasDerivAt
      (fun w : ℂ => c_val * polyDerivFactor l₀ l₂ m₁ β₀ w *
        ((l₁ : ℂ) + (l₂ : ℂ) * β₁) ^ m₂ * Complex.exp (((l₁ : ℂ) * lam₁ + (l₂ : ℂ) * lam₂) * w))
      (c_val * polyDerivFactor l₀ l₂ (m₁ + 1) β₀ z * ((l₁ : ℂ) + (l₂ : ℂ) * β₁) ^ m₂ *
        Complex.exp (((l₁ : ℂ) * lam₁ + (l₂ : ℂ) * lam₂) * z) +
       lam₁ * (c_val * polyDerivFactor l₀ l₂ m₁ β₀ z * ((l₁ : ℂ) + (l₂ : ℂ) * β₁) ^ (m₂ + 1) *
        Complex.exp (((l₁ : ℂ) * lam₁ + (l₂ : ℂ) * lam₂) * z))) z := by
  have hp := hasDerivAt_polyDerivFactor l₀ l₂ m₁ β₀ z
  have hexp := (Complex.hasDerivAt_exp _).comp z
    (by simpa using (hasDerivAt_id z).const_mul ((l₁ : ℂ) * lam₁ + (l₂ : ℂ) * lam₂))
  have hcmul := (hp.mul hexp).const_mul (c_val * ((l₁ : ℂ) + (l₂ : ℂ) * β₁) ^ m₂)
  rw [show (fun w : ℂ => c_val * polyDerivFactor l₀ l₂ m₁ β₀ w * ((l₁ : ℂ) + (l₂ : ℂ) * β₁) ^ m₂ *
      Complex.exp (((l₁ : ℂ) * lam₁ + (l₂ : ℂ) * lam₂) * w)) =
      (fun w : ℂ => c_val * ((l₁ : ℂ) + (l₂ : ℂ) * β₁) ^ m₂ *
        (polyDerivFactor l₀ l₂ m₁ β₀ w * Complex.exp (((l₁ : ℂ) * lam₁ + (l₂ : ℂ) * lam₂) * w))) by funext w; ring]
  refine hcmul.congr_deriv ?_
  have hfreq : (l₁ : ℂ) * lam₁ + (l₂ : ℂ) * lam₂ = (l₂ : ℂ) * β₀ + lam₁ * ((l₁ : ℂ) + (l₂ : ℂ) * β₁) := by
    rw [hrel]; ring
  dsimp only [Function.comp_def]
  rw [hfreq, pow_succ, ← polyDerivFactor_succ_eq l₀ l₂ m₁ β₀ z]; ring

/-- Diagonal first derivative formula for `bakerPhi`. -/
theorem hasDerivAt_bakerPhi {L₀ L₁ : ℕ} {lam₁ lam₂ β₀ β₁ : ℂ}
    (hrel : lam₂ = β₀ + β₁ * lam₁)
    (c : Fin (L₀ + 1) → Fin (L₁ + 1) → Fin (L₁ + 1) → ℂ) (m₁ m₂ : ℕ) (z : ℂ) :
    HasDerivAt (bakerPhi L₀ L₁ lam₁ lam₂ β₀ β₁ c m₁ m₂)
      (bakerPhi L₀ L₁ lam₁ lam₂ β₀ β₁ c (m₁ + 1) m₂ z +
        lam₁ * bakerPhi L₀ L₁ lam₁ lam₂ β₀ β₁ c m₁ (m₂ + 1) z) z := by
  unfold bakerPhi
  refine (HasDerivAt.fun_sum fun l₀ _ => HasDerivAt.fun_sum fun l₁ _ => HasDerivAt.fun_sum fun l₂ _ =>
    hasDerivAt_bakerPhi_term hrel (c l₀ l₁ l₂) l₀.1 l₁.1 l₂.1 m₁ m₂ z).congr_deriv ?_
  simp only [Finset.sum_add_distrib, Finset.mul_sum]

/-- Exact diagonal chain rule for `bakerPhi` along `z ↦ (z, lam₁ * z)`. -/
theorem iteratedDeriv_bakerPhi_diagonal {L₀ L₁ : ℕ} {lam₁ lam₂ β₀ β₁ : ℂ}
    (hrel : lam₂ = β₀ + β₁ * lam₁)
    (c : Fin (L₀ + 1) → Fin (L₁ + 1) → Fin (L₁ + 1) → ℂ) :
    ∀ (t m₁ m₂ : ℕ) (z : ℂ),
      iteratedDeriv t (bakerPhi L₀ L₁ lam₁ lam₂ β₀ β₁ c m₁ m₂) z =
        ∑ r ∈ Finset.range (t + 1), (Nat.choose t r : ℂ) * lam₁ ^ (t - r) *
          bakerPhi L₀ L₁ lam₁ lam₂ β₀ β₁ c (m₁ + r) (m₂ + (t - r)) z := by
  intro t; induction t with
  | zero => intro m₁ m₂ z; simp [iteratedDeriv_zero]
  | succ t ih =>
    intro m₁ m₂ z
    have hfun : iteratedDeriv t (bakerPhi L₀ L₁ lam₁ lam₂ β₀ β₁ c m₁ m₂) =
        fun w : ℂ => ∑ r ∈ Finset.range (t + 1), (Nat.choose t r : ℂ) * lam₁ ^ (t - r) *
          bakerPhi L₀ L₁ lam₁ lam₂ β₀ β₁ c (m₁ + r) (m₂ + (t - r)) w := funext (ih m₁ m₂)
    have hderiv : HasDerivAt (iteratedDeriv t (bakerPhi L₀ L₁ lam₁ lam₂ β₀ β₁ c m₁ m₂))
        (∑ r ∈ Finset.range (t + 1), (Nat.choose t r : ℂ) * lam₁ ^ (t - r) *
          (bakerPhi L₀ L₁ lam₁ lam₂ β₀ β₁ c (m₁ + r + 1) (m₂ + (t - r)) z +
            lam₁ * bakerPhi L₀ L₁ lam₁ lam₂ β₀ β₁ c (m₁ + r) (m₂ + (t - r) + 1) z)) z := by
      rw [hfun]
      exact HasDerivAt.fun_sum fun r _ => (hasDerivAt_bakerPhi hrel c (m₁ + r) (m₂ + (t - r)) z).const_mul _
    rw [iteratedDeriv_succ, hderiv.deriv]
    let G : ℕ → ℂ := fun r =>
      lam₁ ^ (t + 1 - r) * bakerPhi L₀ L₁ lam₁ lam₂ β₀ β₁ c (m₁ + r) (m₂ + (t + 1 - r)) z
    have hsplit : (∑ r ∈ Finset.range (t + 1), (Nat.choose t r : ℂ) * lam₁ ^ (t - r) *
        (bakerPhi L₀ L₁ lam₁ lam₂ β₀ β₁ c (m₁ + r + 1) (m₂ + (t - r)) z +
          lam₁ * bakerPhi L₀ L₁ lam₁ lam₂ β₀ β₁ c (m₁ + r) (m₂ + (t - r) + 1) z)) =
        (∑ r ∈ Finset.range (t + 1), (Nat.choose t r : ℂ) * G (r + 1)) +
        (∑ r ∈ Finset.range (t + 1), (Nat.choose t r : ℂ) * G r) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr_le : r ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      simp only [G, show t + 1 - (r + 1) = t - r by omega, show t + 1 - r = (t - r) + 1 by omega,
        show m₁ + (r + 1) = m₁ + r + 1 by omega, show m₂ + ((t - r) + 1) = m₂ + (t - r) + 1 by omega,
        pow_succ']; ring
    rw [hsplit, pascal_sum_shift t G]
    exact Finset.sum_congr rfl fun r _ => by simp only [G]; ring

theorem iteratedDeriv_bakerPhi_eq_zero_of_vanish {L₀ L₁ : ℕ} {lam₁ lam₂ β₀ β₁ : ℂ}
    (hrel : lam₂ = β₀ + β₁ * lam₁)
    (c : Fin (L₀ + 1) → Fin (L₁ + 1) → Fin (L₁ + 1) → ℂ)
    {T : ℕ} {z : ℂ}
    (hvan : ∀ m₁' m₂' : ℕ, m₁' + m₂' < T → bakerPhi L₀ L₁ lam₁ lam₂ β₀ β₁ c m₁' m₂' z = 0)
    {m₁ m₂ t : ℕ} (ht : m₁ + m₂ + t < T) :
    iteratedDeriv t (bakerPhi L₀ L₁ lam₁ lam₂ β₀ β₁ c m₁ m₂) z = 0 := by
  rw [iteratedDeriv_bakerPhi_diagonal hrel c t m₁ m₂ z]
  refine Finset.sum_eq_zero fun r hr => ?_
  have hr_le : r ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [hvan _ _ (by omega), mul_zero]

theorem bakerPhi_zero_zero_eq_expPoly (L₀ L₁ : ℕ) (lam₁ lam₂ β₀ β₁ : ℂ)
    (c : Fin (L₀ + 1) → Fin (L₁ + 1) → Fin (L₁ + 1) → ℂ) (z : ℂ) :
    bakerPhi L₀ L₁ lam₁ lam₂ β₀ β₁ c 0 0 z =
      ∑ p : Fin (L₁ + 1) × Fin (L₁ + 1),
        (∑ l₀ : Fin (L₀ + 1), Polynomial.C (c l₀ p.1 p.2) * Polynomial.X ^ l₀.1).eval z *
          Complex.exp (((p.1.1 : ℂ) * lam₁ + (p.2.1 : ℂ) * lam₂) * z) := by
  simp only [bakerPhi, show ∀ l₀ l₂ : ℕ, polyDerivFactor l₀ l₂ 0 β₀ z = z ^ l₀ from fun _ _ => by simp [polyDerivFactor],
    pow_zero, mul_one]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext l₁; rw [Finset.sum_comm]
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Polynomial.coe_evalRingHom, map_sum]; simp [Finset.sum_mul]

/-! ## Section 3: Number-Field Algebraic Setup and Integer Siegel Construction -/

private theorem exists_basis_repr_bound_numberField (K : Type*) [Field K] [NumberField K]
    [DecidableEq (K →+* ℂ)] :
    ∃ C_b : ℝ, 1 ≤ C_b ∧ ∀ (x : 𝓞 K) (r : K →+* ℂ),
      (|(((NumberField.RingOfIntegers.basis K).reindex (NumberField.equivReindex K).symm).repr x r : ℤ)| : ℝ) ≤
        C_b * NumberField.house (algebraMap (𝓞 K) K x) := by
  have hex : ∃ c₀ : ℝ, ∀ (x : 𝓞 K) (r : K →+* ℂ),
      ‖(((NumberField.integralBasis K).reindex (NumberField.equivReindex K).symm).repr (x : K) r : ℂ)‖ ≤
        c₀ * NumberField.house (algebraMap (𝓞 K) K x) :=
    ⟨_, fun x r => NumberField.house.basis_repr_norm_le_const_mul_house K x r⟩
  rcases hex with ⟨c₀, hc₀⟩
  refine ⟨max 1 c₀, le_max_left _ _, fun x r => ?_⟩
  have h1 := hc₀ x r
  simp only [Module.Basis.repr_reindex, Finsupp.equivMapDomain_apply, Equiv.symm_symm,
    NumberField.integralBasis_repr_apply, algebraMap_int_eq, eq_intCast, Rat.cast_intCast,
    Complex.norm_intCast] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (NumberField.house_nonneg _))

private theorem exists_ne_zero_int_vec_of_matrix_ringOfIntegers
    {K : Type*} [Field K] [NumberField K] [DecidableEq (K →+* ℂ)]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : Matrix ι κ (𝓞 K)) {p q : ℕ} (hp : Fintype.card ι = p) (hq : Fintype.card κ = q)
    (hp_pos : 0 < p) (hpq : 2 * (Module.finrank ℚ K * p) ≤ q)
    {C_b A : ℝ} (hCb : 1 ≤ C_b) (hA : 1 ≤ A)
    (hCb_bd : ∀ (x : 𝓞 K) (r : K →+* ℂ),
      (|(((NumberField.RingOfIntegers.basis K).reindex (NumberField.equivReindex K).symm).repr x r : ℤ)| : ℝ) ≤
        C_b * NumberField.house (algebraMap (𝓞 K) K x))
    (hhouse : ∀ i j, NumberField.house (algebraMap (𝓞 K) K (a i j)) ≤ A) :
    ∃ c : κ → ℤ, (∃ j, c j ≠ 0) ∧ (∀ j, (|c j| : ℝ) ≤ (q : ℝ) * (2 * C_b * A)) ∧
      (∀ i, ∑ j : κ, a i j * (c j : 𝓞 K) = 0) := by
  classical
  let b := (NumberField.RingOfIntegers.basis K).reindex (NumberField.equivReindex K).symm
  let M : ι × (K →+* ℂ) → κ → ℤ := fun ir j => b.repr (a ir.1 j) ir.2
  let B : ℕ := Nat.ceil (C_b * A)
  have hB_ge1 : 1 ≤ B := by exact_mod_cast (one_le_mul_of_one_le_of_one_le hCb hA).trans (Nat.le_ceil _)
  have hB_le : (B : ℝ) ≤ 2 * C_b * A := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ C_b * A by positivity); nlinarith
  have hM_bd : ∀ ir j, |M ir j| ≤ (B : ℤ) := fun ⟨i, r⟩ j => by
    exact_mod_cast ((hCb_bd (a i j) r).trans (mul_le_mul_of_nonneg_left (hhouse i j) (by linarith))).trans (Nat.le_ceil _)
  let m : ℕ := Fintype.card (ι × (K →+* ℂ))
  have hm_eq : m = Module.finrank ℚ K * p := by
    simp only [m, Fintype.card_prod, hp, NumberField.Embeddings.card, mul_comm]
  have hm_pos : 0 < m := by rw [hm_eq]; exact Nat.mul_pos Module.finrank_pos hp_pos
  have h2m_le_q : 2 * m ≤ q := hm_eq ▸ hpq
  let H : ℕ := q * B
  have hqB_pos : 1 ≤ q * B := Nat.mul_pos (by omega) hB_ge1
  have hcard : (Fintype.card κ * B * H + 1) ^ Fintype.card (ι × (K →+* ℂ)) < (H + 1) ^ Fintype.card κ := by
    change (Fintype.card κ * B * H + 1) ^ m < (H + 1) ^ Fintype.card κ
    rw [hq]
    apply PiTower.SiegelAndSubharmonicBounds.siegel_height_criterion hqB_pos (by omega)
    calc (q * B) ^ m ≤ (q * B) ^ (q - m) := Nat.pow_le_pow_right hqB_pos (by omega)
      _ < (q * B + 1) ^ (q - m) := Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega)
  obtain ⟨c, hc_ne, hc_H, hc_sum⟩ :=
    PiTower.SiegelAndSubharmonicBounds.siegel_pigeonhole_int M B H hM_bd hcard
  refine ⟨c, hc_ne, fun j => ?_, fun i => ?_⟩
  · have h1 : (|c j| : ℝ) ≤ (H : ℝ) := by exact_mod_cast hc_H j
    rw [show (H : ℝ) = (q : ℝ) * (B : ℝ) from by simp [H]] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hB_le (Nat.cast_nonneg q))
  · apply b.repr.injective; ext r
    simp only [map_zero, Finsupp.zero_apply]
    have hcoord : (b.coord r) (∑ j : κ, a i j * (c j : 𝓞 K)) = 0 := by
      rw [map_sum]
      trans (∑ j : κ, M (i, r) j * c j)
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [show a i j * (c j : 𝓞 K) = c j • a i j by rw [zsmul_eq_mul, mul_comm],
          map_zsmul, smul_eq_mul, b.coord_apply, mul_comm]
      · exact hc_sum (i, r)
    simpa [b.coord_apply] using hcoord

section BakerNF

/-- Integer-ring lift of `polyDerivFactor l₀ l₂ m₁ β₀ s` multiplied by `qβ₀ ^ m₁`. -/
def polyDerivFactorInt {K : Type*} [Field K] [NumberField K]
    (qβ₀ : ℕ) (β₀_int : 𝓞 K) (l₀ l₂ m₁ s : ℕ) : 𝓞 K :=
  ∑ j ∈ Finset.range (m₁ + 1),
    (Nat.choose m₁ j : 𝓞 K) * (Nat.descFactorial l₀ j : 𝓞 K) *
      (s : 𝓞 K) ^ (l₀ - j) * (qβ₀ : 𝓞 K) ^ j * ((l₂ : 𝓞 K) * β₀_int) ^ (m₁ - j)

/-- Integer-ring lift of one `(l₀, l₁, l₂)` coefficient in `bakerDerivVal`. -/
def bakerEntryInt {K : Type*} [Field K] [NumberField K]
    (qα₁ qα₂ qβ₀ qβ₁ : ℕ) (α₁_int α₂_int β₀_int β₁_int : 𝓞 K)
    (L₁ S m₁ m₂ s l₀ l₁ l₂ : ℕ) : 𝓞 K :=
  polyDerivFactorInt qβ₀ β₀_int l₀ l₂ m₁ s *
    ((qβ₁ : 𝓞 K) * (l₁ : 𝓞 K) + (l₂ : 𝓞 K) * β₁_int) ^ m₂ *
    (qα₁ : 𝓞 K) ^ (L₁ * S - l₁ * s) * α₁_int ^ (l₁ * s) *
    (qα₂ : 𝓞 K) ^ (L₁ * S - l₂ * s) * α₂_int ^ (l₂ * s)

private theorem bakerEntryInt_val {K : IntermediateField ℚ ℂ} [NumberField K]
    {α₁ α₂ β₀ β₁ : ℂ} {qα₁ qα₂ qβ₀ qβ₁ : ℕ} {α₁_int α₂_int β₀_int β₁_int : 𝓞 K}
    (hα₁_v : ((algebraMap (𝓞 K) K α₁_int : K) : ℂ) = (qα₁ : ℂ) * α₁)
    (hα₂_v : ((algebraMap (𝓞 K) K α₂_int : K) : ℂ) = (qα₂ : ℂ) * α₂)
    (hβ₀_v : ((algebraMap (𝓞 K) K β₀_int : K) : ℂ) = (qβ₀ : ℂ) * β₀)
    (hβ₁_v : ((algebraMap (𝓞 K) K β₁_int : K) : ℂ) = (qβ₁ : ℂ) * β₁)
    {L₁ S m₁ m₂ s l₀ l₁ l₂ : ℕ} (hl₁ : l₁ ≤ L₁) (hl₂ : l₂ ≤ L₁) (hs : s ≤ S) :
    ((algebraMap (𝓞 K) K
        (bakerEntryInt qα₁ qα₂ qβ₀ qβ₁ α₁_int α₂_int β₀_int β₁_int L₁ S m₁ m₂ s l₀ l₁ l₂) : K) : ℂ) =
      (qβ₀ : ℂ) ^ m₁ * (qβ₁ : ℂ) ^ m₂ * (qα₁ : ℂ) ^ (L₁ * S) * (qα₂ : ℂ) ^ (L₁ * S) *
        (polyDerivFactor l₀ l₂ m₁ β₀ (s : ℂ) * ((l₁ : ℂ) + (l₂ : ℂ) * β₁) ^ m₂ *
          (α₁ ^ (l₁ * s) * α₂ ^ (l₂ * s))) := by
  let ι_C : K →+* ℂ := K.val.toRingHom
  have hpoly : ι_C (algebraMap (𝓞 K) K (polyDerivFactorInt qβ₀ β₀_int l₀ l₂ m₁ s)) =
      (qβ₀ : ℂ) ^ m₁ * polyDerivFactor l₀ l₂ m₁ β₀ (s : ℂ) := by
    simp only [polyDerivFactorInt, polyDerivFactor, map_sum, map_mul, map_pow, map_natCast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ m₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hβ₀' : ι_C (algebraMap (𝓞 K) K β₀_int) = (qβ₀ : ℂ) * β₀ := hβ₀_v
    rw [hβ₀', ← mul_assoc (l₂ : ℂ), mul_comm (l₂ : ℂ) (qβ₀ : ℂ), mul_assoc (qβ₀ : ℂ), mul_pow]
    have hpow : (qβ₀ : ℂ) ^ j * (qβ₀ : ℂ) ^ (m₁ - j) = (qβ₀ : ℂ) ^ m₁ := by
      rw [← pow_add, Nat.add_sub_of_le hj_le]
    linear_combination (Nat.choose m₁ j : ℂ) * (Nat.descFactorial l₀ j : ℂ) *
      (s : ℂ) ^ (l₀ - j) * ((l₂ : ℂ) * β₀) ^ (m₁ - j) * hpow
  have hα₁' : ι_C (algebraMap (𝓞 K) K α₁_int) = (qα₁ : ℂ) * α₁ := hα₁_v
  have hα₂' : ι_C (algebraMap (𝓞 K) K α₂_int) = (qα₂ : ℂ) * α₂ := hα₂_v
  have hβ₁' : ι_C (algebraMap (𝓞 K) K β₁_int) = (qβ₁ : ℂ) * β₁ := hβ₁_v
  change ι_C (algebraMap (𝓞 K) K
    (bakerEntryInt qα₁ qα₂ qβ₀ qβ₁ α₁_int α₂_int β₀_int β₁_int L₁ S m₁ m₂ s l₀ l₁ l₂)) = _
  simp only [bakerEntryInt, map_mul, map_pow, map_add, map_natCast]
  rw [hpoly, hα₁', hα₂', hβ₁']
  have hlin : ((qβ₁ : ℂ) * (l₁ : ℂ) + (l₂ : ℂ) * ((qβ₁ : ℂ) * β₁)) ^ m₂ =
      (qβ₁ : ℂ) ^ m₂ * ((l₁ : ℂ) + (l₂ : ℂ) * β₁) ^ m₂ := by rw [← mul_pow]; congr 1; ring
  have hp1 : (qα₁ : ℂ) ^ (L₁ * S - l₁ * s) * ((qα₁ : ℂ) * α₁) ^ (l₁ * s) =
      (qα₁ : ℂ) ^ (L₁ * S) * α₁ ^ (l₁ * s) := by
    rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.mul_le_mul hl₁ hs)]
  have hp2 : (qα₂ : ℂ) ^ (L₁ * S - l₂ * s) * ((qα₂ : ℂ) * α₂) ^ (l₂ * s) =
      (qα₂ : ℂ) ^ (L₁ * S) * α₂ ^ (l₂ * s) := by
    rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.mul_le_mul hl₂ hs)]
  calc _ = (qβ₀ : ℂ) ^ m₁ * polyDerivFactor l₀ l₂ m₁ β₀ (s : ℂ) *
          ((qβ₁ : ℂ) ^ m₂ * ((l₁ : ℂ) + (l₂ : ℂ) * β₁) ^ m₂) *
          ((qα₁ : ℂ) ^ (L₁ * S - l₁ * s) * ((qα₁ : ℂ) * α₁) ^ (l₁ * s)) *
          ((qα₂ : ℂ) ^ (L₁ * S - l₂ * s) * ((qα₂ : ℂ) * α₂) ^ (l₂ * s)) := by rw [hlin]; ring
    _ = _ := by rw [hp1, hp2]; ring

private theorem house_mul4_le {K : Type*} [Field K] [NumberField K] (a b c d : K) :
    NumberField.house (a * b * c * d) ≤
      NumberField.house a * NumberField.house b * NumberField.house c * NumberField.house d := by
  have hd := NumberField.house_nonneg d; have hc := NumberField.house_nonneg c
  calc NumberField.house (a * b * c * d) ≤ NumberField.house (a * b * c) * NumberField.house d :=
        NumberField.house_mul_le _ _
    _ ≤ (NumberField.house (a * b) * NumberField.house c) * NumberField.house d :=
        mul_le_mul_of_nonneg_right (NumberField.house_mul_le _ _) hd
    _ ≤ (NumberField.house a * NumberField.house b * NumberField.house c) * NumberField.house d :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (NumberField.house_mul_le _ _) hc) hd

private theorem house_bakerEntryInt_le {K : Type*} [Field K] [NumberField K]
    {qα₁ qα₂ qβ₀ qβ₁ : ℕ} {α₁_int α₂_int β₀_int β₁_int : 𝓞 K} {H₀ : ℝ} (hH₀ : 1 ≤ H₀)
    (hqα₁ : (qα₁ : ℝ) ≤ H₀) (hqα₂ : (qα₂ : ℝ) ≤ H₀) (hqβ₀ : (qβ₀ : ℝ) ≤ H₀) (hqβ₁ : (qβ₁ : ℝ) ≤ H₀)
    (hhα₁ : NumberField.house (algebraMap (𝓞 K) K α₁_int) ≤ H₀)
    (hhα₂ : NumberField.house (algebraMap (𝓞 K) K α₂_int) ≤ H₀)
    (hhβ₀ : NumberField.house (algebraMap (𝓞 K) K β₀_int) ≤ H₀)
    (hhβ₁ : NumberField.house (algebraMap (𝓞 K) K β₁_int) ≤ H₀)
    {L₀ L₁ S T m₁ m₂ s l₀ l₁ l₂ : ℕ} (hL₀ : 1 ≤ L₀) (hL₁ : L₁ ≤ L₀) (hS : 1 ≤ S)
    (hl₀ : l₀ ≤ L₀) (hl₁ : l₁ ≤ L₁) (hl₂ : l₂ ≤ L₁) (hs : s ≤ S) (hm : m₁ + m₂ ≤ T) :
    NumberField.house (algebraMap (𝓞 K) K
      (bakerEntryInt qα₁ qα₂ qβ₀ qβ₁ α₁_int α₂_int β₀_int β₁_int L₁ S m₁ m₂ s l₀ l₁ l₂)) ≤
      (2 * (L₀ : ℝ) * H₀) ^ T * (S : ℝ) ^ L₀ * H₀ ^ (2 * L₁ * S) := by
  have hS_ge1 : (1 : ℝ) ≤ (S : ℝ) := Nat.one_le_cast.mpr hS
  have h2LH_ge1 : 1 ≤ 2 * (L₀ : ℝ) * H₀ := by
    have : (1 : ℝ) ≤ (L₀ : ℝ) := Nat.one_le_cast.mpr hL₀; nlinarith
  have hnn := NumberField.house_nonneg (K := K)
  have hnat : ∀ r : ℕ, NumberField.house (r : K) = (r : ℝ) := fun r => by
    simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r)] using NumberField.house_intCast (K := K) (r : ℤ)
  have hpoly : NumberField.house (algebraMap (𝓞 K) K (polyDerivFactorInt qβ₀ β₀_int l₀ l₂ m₁ s)) ≤
      (2 * (L₀ : ℝ) * H₀) ^ m₁ * (S : ℝ) ^ L₀ := by
    simp only [polyDerivFactorInt, map_sum]
    refine (NumberField.house_sum_le_sum_house _ _).trans ?_
    have hterm : ∀ j ∈ Finset.range (m₁ + 1),
        NumberField.house (algebraMap (𝓞 K) K ((Nat.choose m₁ j : 𝓞 K) * (Nat.descFactorial l₀ j : 𝓞 K) *
          (s : 𝓞 K) ^ (l₀ - j) * (qβ₀ : 𝓞 K) ^ j * ((l₂ : 𝓞 K) * β₀_int) ^ (m₁ - j))) ≤
          (Nat.choose m₁ j : ℝ) * ((L₀ : ℝ) * H₀) ^ m₁ * (S : ℝ) ^ L₀ := fun j hj => by
      have hj_le : j ≤ m₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [map_mul, map_pow, map_natCast]
      have h12 : NumberField.house ((Nat.choose m₁ j : K) * (Nat.descFactorial l₀ j : K)) ≤
          (Nat.choose m₁ j : ℝ) * (L₀ : ℝ) ^ j := (NumberField.house_mul_le _ _).trans <| by
        rw [hnat, hnat]
        exact mul_le_mul_of_nonneg_left ((show (Nat.descFactorial l₀ j : ℝ) ≤ (l₀ : ℝ) ^ j by
          exact_mod_cast Nat.descFactorial_le_pow l₀ j).trans
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hl₀) j)) (Nat.cast_nonneg _)
      have hs_pow : NumberField.house ((s : K) ^ (l₀ - j)) ≤ (S : ℝ) ^ L₀ := by
        rw [NumberField.house_pow, hnat]
        exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hs) _).trans (pow_le_pow_right₀ hS_ge1 (by omega))
      have hq_pow : NumberField.house ((qβ₀ : K) ^ j) ≤ H₀ ^ j := by
        rw [NumberField.house_pow, hnat]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hqβ₀ j
      have hβ₀_pow : NumberField.house (((l₂ : K) * (algebraMap (𝓞 K) K β₀_int)) ^ (m₁ - j)) ≤
          ((L₀ : ℝ) * H₀) ^ (m₁ - j) := by
        rw [NumberField.house_pow]; refine pow_le_pow_left₀ (hnn _) ((NumberField.house_mul_le _ _).trans ?_) _
        rw [hnat]; exact mul_le_mul (by exact_mod_cast hl₂.trans hL₁) hhβ₀ (hnn _) (Nat.cast_nonneg L₀)
      have hle := (house_mul4_le ((Nat.choose m₁ j : K) * (Nat.descFactorial l₀ j : K))
          ((s : K) ^ (l₀ - j)) ((qβ₀ : K) ^ j) (((l₂ : K) * (algebraMap (𝓞 K) K β₀_int)) ^ (m₁ - j))).trans
        (mul_le_mul (mul_le_mul (mul_le_mul h12 hs_pow (hnn _) (by positivity))
          hq_pow (hnn _) (by positivity)) hβ₀_pow (hnn _) (by positivity))
      have hm1_eq : (L₀ : ℝ) ^ j * H₀ ^ j * ((L₀ : ℝ) * H₀) ^ (m₁ - j) = ((L₀ : ℝ) * H₀) ^ m₁ := by
        rw [← mul_pow, ← pow_add, Nat.add_sub_of_le hj_le]
      exact hle.trans_eq (by calc _ = (Nat.choose m₁ j : ℝ) * ((L₀ : ℝ) ^ j * H₀ ^ j * ((L₀ : ℝ) * H₀) ^ (m₁ - j)) * (S : ℝ) ^ L₀ := by ring
        _ = _ := by rw [hm1_eq])
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul,
      show (∑ j ∈ Finset.range (m₁ + 1), (Nat.choose m₁ j : ℝ)) = (2 : ℝ) ^ m₁ by exact_mod_cast Nat.sum_range_choose m₁,
      ← mul_pow, ← mul_assoc]
  have hlin_β₁ : NumberField.house (((qβ₁ : K) * (l₁ : K) + (l₂ : K) * (algebraMap (𝓞 K) K β₁_int)) ^ m₂) ≤
      (2 * (L₀ : ℝ) * H₀) ^ m₂ := by
    rw [NumberField.house_pow]; refine pow_le_pow_left₀ (hnn _) ?_ m₂
    calc NumberField.house ((qβ₁ : K) * (l₁ : K) + (l₂ : K) * (algebraMap (𝓞 K) K β₁_int))
        ≤ NumberField.house ((qβ₁ : K) * (l₁ : K)) + NumberField.house ((l₂ : K) * (algebraMap (𝓞 K) K β₁_int)) := NumberField.house_add_le _ _
      _ ≤ NumberField.house (qβ₁ : K) * NumberField.house (l₁ : K) + NumberField.house (l₂ : K) * NumberField.house (algebraMap (𝓞 K) K β₁_int) :=
          add_le_add (NumberField.house_mul_le _ _) (NumberField.house_mul_le _ _)
      _ ≤ H₀ * (L₀ : ℝ) + (L₀ : ℝ) * H₀ := by
          rw [hnat, hnat, hnat]; exact add_le_add (mul_le_mul hqβ₁ (by exact_mod_cast hl₁.trans hL₁) (Nat.cast_nonneg _) (by linarith))
            (mul_le_mul (by exact_mod_cast hl₂.trans hL₁) hhβ₁ (hnn _) (Nat.cast_nonneg L₀))
      _ = 2 * (L₀ : ℝ) * H₀ := by ring
  have hα_bd : ∀ {qα : ℕ} {α_int : 𝓞 K} {l : ℕ}, (qα : ℝ) ≤ H₀ → NumberField.house (algebraMap (𝓞 K) K α_int) ≤ H₀ → l ≤ L₁ →
      NumberField.house ((qα : K) ^ (L₁ * S - l * s) * (algebraMap (𝓞 K) K α_int) ^ (l * s)) ≤ H₀ ^ (L₁ * S) := fun hq hα hl =>
    (NumberField.house_mul_le _ _).trans <| by
      rw [NumberField.house_pow, NumberField.house_pow, hnat]
      exact (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hq _) (pow_le_pow_left₀ (hnn _) hα _)
        (pow_nonneg (hnn _) _) (by positivity)).trans_eq (by rw [← pow_add, Nat.sub_add_cancel (Nat.mul_le_mul hl hs)])
  simp only [bakerEntryInt, map_mul, map_pow, map_add, map_natCast]
  rw [show algebraMap (𝓞 K) K (polyDerivFactorInt qβ₀ β₀_int l₀ l₂ m₁ s) *
      ((qβ₁ : K) * (l₁ : K) + (l₂ : K) * algebraMap (𝓞 K) K β₁_int) ^ m₂ *
      (qα₁ : K) ^ (L₁ * S - l₁ * s) * algebraMap (𝓞 K) K α₁_int ^ (l₁ * s) *
      (qα₂ : K) ^ (L₁ * S - l₂ * s) * algebraMap (𝓞 K) K α₂_int ^ (l₂ * s) =
      algebraMap (𝓞 K) K (polyDerivFactorInt qβ₀ β₀_int l₀ l₂ m₁ s) *
        ((qβ₁ : K) * (l₁ : K) + (l₂ : K) * algebraMap (𝓞 K) K β₁_int) ^ m₂ *
        ((qα₁ : K) ^ (L₁ * S - l₁ * s) * algebraMap (𝓞 K) K α₁_int ^ (l₁ * s)) *
        ((qα₂ : K) ^ (L₁ * S - l₂ * s) * algebraMap (𝓞 K) K α₂_int ^ (l₂ * s)) by ring]
  have hm_pow : (2 * (L₀ : ℝ) * H₀) ^ m₁ * (2 * (L₀ : ℝ) * H₀) ^ m₂ ≤ (2 * (L₀ : ℝ) * H₀) ^ T := by
    rw [← pow_add]; exact pow_le_pow_right₀ h2LH_ge1 hm
  have hH_pow : H₀ ^ (L₁ * S) * H₀ ^ (L₁ * S) = H₀ ^ (2 * L₁ * S) := by rw [← pow_add]; congr 1; ring
  have hprod : ((2 * (L₀ : ℝ) * H₀) ^ m₁ * (S : ℝ) ^ L₀) * (2 * (L₀ : ℝ) * H₀) ^ m₂ *
      H₀ ^ (L₁ * S) * H₀ ^ (L₁ * S) ≤ (2 * (L₀ : ℝ) * H₀) ^ T * (S : ℝ) ^ L₀ * H₀ ^ (2 * L₁ * S) := by
    calc _ = ((2 * (L₀ : ℝ) * H₀) ^ m₁ * (2 * (L₀ : ℝ) * H₀) ^ m₂) * (S : ℝ) ^ L₀ * (H₀ ^ (L₁ * S) * H₀ ^ (L₁ * S)) := by ring
      _ ≤ _ := by rw [hH_pow]; gcongr
  exact (house_mul4_le _ _ _ _).trans <| (mul_le_mul (mul_le_mul (mul_le_mul hpoly hlin_β₁ (hnn _) (by positivity))
    (hα_bd hqα₁ hhα₁ hl₁) (hnn _) (by positivity)) (hα_bd hqα₂ hhα₂ hl₂) (hnn _) (by positivity)).trans hprod

end BakerNF

private theorem exists_baker_nf_setup {α₁ α₂ β₀ β₁ : ℂ}
    (hα₁ : IsAlgebraic ℚ α₁) (hα₂ : IsAlgebraic ℚ α₂) (hβ₀ : IsAlgebraic ℚ β₀) (hβ₁ : IsAlgebraic ℚ β₁) :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K)
      (qα₁ qα₂ qβ₀ qβ₁ : ℕ) (α₁_int α₂_int β₀_int β₁_int : 𝓞 K) (H₀ : ℝ),
      1 ≤ qα₁ ∧ 1 ≤ qα₂ ∧ 1 ≤ qβ₀ ∧ 1 ≤ qβ₁ ∧
      ((algebraMap (𝓞 K) K α₁_int : K) : ℂ) = (qα₁ : ℂ) * α₁ ∧
      ((algebraMap (𝓞 K) K α₂_int : K) : ℂ) = (qα₂ : ℂ) * α₂ ∧
      ((algebraMap (𝓞 K) K β₀_int : K) : ℂ) = (qβ₀ : ℂ) * β₀ ∧
      ((algebraMap (𝓞 K) K β₁_int : K) : ℂ) = (qβ₁ : ℂ) * β₁ ∧
      1 ≤ H₀ ∧ (qα₁ : ℝ) ≤ H₀ ∧ (qα₂ : ℝ) ≤ H₀ ∧ (qβ₀ : ℝ) ≤ H₀ ∧ (qβ₁ : ℝ) ≤ H₀ ∧
      NumberField.house (algebraMap (𝓞 K) K α₁_int) ≤ H₀ ∧
      NumberField.house (algebraMap (𝓞 K) K α₂_int) ≤ H₀ ∧
      NumberField.house (algebraMap (𝓞 K) K β₀_int) ≤ H₀ ∧
      NumberField.house (algebraMap (𝓞 K) K β₁_int) ≤ H₀ ∧ ‖β₀‖ ≤ H₀ ∧ ‖β₁‖ ≤ H₀ := by
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({α₁, α₂, β₀, β₁} : Set ℂ)
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin fun x hx => by
    rcases hx with rfl | rfl | rfl | rfl <;> exact ‹IsAlgebraic ℚ _›.isIntegral
  have hNF : NumberField K := NumberField.mk
  obtain ⟨qα₁, hqα₁, hα₁_int⟩ := PiTower.SchneiderEngine.exists_pos_nat_mul_isIntegral
    (⟨α₁, IntermediateField.subset_adjoin ℚ _ (by simp)⟩ : K) hα₁
  obtain ⟨qα₂, hqα₂, hα₂_int⟩ := PiTower.SchneiderEngine.exists_pos_nat_mul_isIntegral
    (⟨α₂, IntermediateField.subset_adjoin ℚ _ (by simp)⟩ : K) hα₂
  obtain ⟨qβ₀, hqβ₀, hβ₀_int⟩ := PiTower.SchneiderEngine.exists_pos_nat_mul_isIntegral
    (⟨β₀, IntermediateField.subset_adjoin ℚ _ (by simp)⟩ : K) hβ₀
  obtain ⟨qβ₁, hqβ₁, hβ₁_int⟩ := PiTower.SchneiderEngine.exists_pos_nat_mul_isIntegral
    (⟨β₁, IntermediateField.subset_adjoin ℚ _ (by simp)⟩ : K) hβ₁
  let α₁_int : 𝓞 K := ⟨_, hα₁_int⟩; let α₂_int : 𝓞 K := ⟨_, hα₂_int⟩
  let β₀_int : 𝓞 K := ⟨_, hβ₀_int⟩; let β₁_int : 𝓞 K := ⟨_, hβ₁_int⟩
  let H₀ : ℝ := max 1 (max (qα₁ : ℝ) (max (qα₂ : ℝ) (max (qβ₀ : ℝ) (max (qβ₁ : ℝ)
    (max (NumberField.house (algebraMap (𝓞 K) K α₁_int)) (max (NumberField.house (algebraMap (𝓞 K) K α₂_int))
      (max (NumberField.house (algebraMap (𝓞 K) K β₀_int)) (NumberField.house (algebraMap (𝓞 K) K β₁_int)))))))))
  have hhβ₀ : NumberField.house (algebraMap (𝓞 K) K β₀_int) ≤ H₀ := by simp only [H₀, le_max_iff, le_refl, true_or, or_true]
  have hhβ₁ : NumberField.house (algebraMap (𝓞 K) K β₁_int) ≤ H₀ := by simp only [H₀, le_max_iff, le_refl, or_true]
  have hnorm_bd : ∀ {q : ℕ} {x : ℂ} {x_int : 𝓞 K}, 1 ≤ q → ((algebraMap (𝓞 K) K x_int : K) : ℂ) = (q : ℂ) * x →
      NumberField.house (algebraMap (𝓞 K) K x_int) ≤ H₀ → ‖x‖ ≤ H₀ := by
    intro q x x_int hq hx_eq hhx
    have hemb : ‖((q : ℂ) * x)‖ ≤ NumberField.house (algebraMap (𝓞 K) K x_int) := by
      simpa [hx_eq] using NumberField.norm_embedding_le_house (algebraMap (𝓞 K) K x_int) K.val.toRingHom
    rw [norm_mul, Complex.norm_natCast] at hemb
    exact (le_mul_of_one_le_left (norm_nonneg x) (Nat.one_le_cast.mpr hq)).trans (hemb.trans hhx)
  refine ⟨K, hNF, qα₁, qα₂, qβ₀, qβ₁, α₁_int, α₂_int, β₀_int, β₁_int, H₀, hqα₁, hqα₂, hqβ₀, hqβ₁,
    rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hhβ₀, hhβ₁, hnorm_bd hqβ₀ rfl hhβ₀, hnorm_bd hqβ₁ rfl hhβ₁⟩ <;>
    simp only [H₀, le_max_iff, le_refl, true_or, or_true]

private theorem one_le_log_of_three_le {N : ℕ} (hN : 3 ≤ N) : (1 : ℝ) ≤ Real.log (N : ℝ) := by
  have h3 : Real.exp 1 < (N : ℝ) := by
    have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [Real.exp_one_lt_d9]
  simpa using (Real.log_lt_log (Real.exp_pos 1) h3).le

private theorem baker_Q_cnt_le_pow18 {N : ℕ} (hN : 3 ≤ N) : ((bakerL0 N + 1) * (bakerL1 N + 1) ^ 2 : ℕ) ≤ N ^ 18 := by
  have h1 : N ^ 7 + 1 ≤ 2 * N ^ 7 := by have := Nat.one_le_pow 7 N (by omega); omega
  have h2 : N ^ 4 + 1 ≤ 2 * N ^ 4 := by have := Nat.one_le_pow 4 N (by omega); omega
  have h8 : 8 ≤ N ^ 3 := (by norm_num : 8 ≤ 3 ^ 3).trans (Nat.pow_le_pow_left hN 3)
  calc (bakerL0 N + 1) * (bakerL1 N + 1) ^ 2 ≤ (2 * N ^ 7) * (2 * N ^ 4) ^ 2 := Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 2)
    _ = 8 * N ^ 15 := by ring
    _ ≤ N ^ 3 * N ^ 15 := Nat.mul_le_mul_right _ h8
    _ = N ^ 18 := by ring

private theorem baker_log_Q_le {Q N : ℕ} (hQ_pos : 0 < Q) (hQ_le : Q ≤ N ^ 18) (hN3 : 3 ≤ N) (k : ℕ) :
    Real.log (Q : ℝ) ≤ 18 * ((N : ℝ) ^ (7 + k) * Real.log (N : ℝ)) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hQ_pos' : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
  have hl : Real.log (Q : ℝ) ≤ 18 * Real.log (N : ℝ) :=
    (Real.log_le_log hQ_pos' (by exact_mod_cast hQ_le : (Q : ℝ) ≤ (N : ℝ) ^ 18)).trans_eq (by rw [Real.log_pow]; push_cast; rfl)
  have h1 := le_mul_of_one_le_left (Real.log_nonneg (Nat.one_le_cast.mpr hQ_pos)) (one_le_pow₀ (n := 7 + k) hN1)
  have h2 := mul_le_mul_of_nonneg_left hl (pow_nonneg (by linarith : 0 ≤ (N : ℝ)) (7 + k))
  linarith only [h1, h2]

private theorem baker_mul_log_2L0H0_le {N k : ℕ} {T H₀ cT : ℝ}
    (hN3 : 3 ≤ N) (hH₀ : 1 ≤ H₀) (hT_nn : 0 ≤ T) (hT : T ≤ cT * (N : ℝ) ^ (7 + k)) :
    T * Real.log (2 * (bakerL0 N : ℝ) * H₀) ≤ cT * (Real.log (2 * H₀) + 7) * ((N : ℝ) ^ (7 + k) * Real.log (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN : (1 : ℝ) ≤ Real.log (N : ℝ) := one_le_log_of_three_le hN3
  have hlog2H₀ : 0 ≤ Real.log (2 * H₀) := Real.log_nonneg (by linarith)
  have hsplit : Real.log (2 * (bakerL0 N : ℝ) * H₀) = Real.log (2 * H₀) + 7 * Real.log (N : ℝ) := by
    rw [show 2 * (bakerL0 N : ℝ) * H₀ = (2 * H₀) * (N : ℝ) ^ 7 by dsimp only [bakerL0]; push_cast; ring,
      Real.log_mul (by linarith) (by positivity), Real.log_pow]; push_cast; rfl
  have hbd : Real.log (2 * H₀) + 7 * Real.log (N : ℝ) ≤ (Real.log (2 * H₀) + 7) * Real.log (N : ℝ) := by nlinarith only [hlog2H₀, hlogN]
  have h1 := mul_le_mul_of_nonneg_left hbd hT_nn
  have h2 := mul_le_mul_of_nonneg_right hT (mul_nonneg (by linarith : 0 ≤ Real.log (2 * H₀) + 7) (by linarith : 0 ≤ Real.log (N : ℝ)))
  rw [hsplit]; exact (h1.trans h2).trans_eq (by ring)

/-- Number-field Siegel construction: produces nonzero integer coefficients bounded by
`exp (C * N ^ 7 * log N)` such that `bakerDerivVal` vanishes for `m₁ + m₂ < 256 * N ^ 6`, `s < N ^ 2`. -/
theorem exists_baker_aux_coeffs {α₁ α₂ β₀ β₁ : ℂ}
    (hα₁ : IsAlgebraic ℚ α₁) (hα₂ : IsAlgebraic ℚ α₂) (hβ₀ : IsAlgebraic ℚ β₀) (hβ₁ : IsAlgebraic ℚ β₁) :
    ∃ (N₀ : ℕ) (C : ℝ), 3 ≤ N₀ ∧ 0 < C ∧ ∀ N : ℕ, N₀ ≤ N →
      ∃ c : Fin (bakerL0 N + 1) → Fin (bakerL1 N + 1) → Fin (bakerL1 N + 1) → ℤ,
        (∃ l₀ l₁ l₂, c l₀ l₁ l₂ ≠ 0) ∧
        (∀ l₀ l₁ l₂, (|c l₀ l₁ l₂| : ℝ) ≤ Real.exp (C * (N : ℝ) ^ 7 * Real.log (N : ℝ))) ∧
        (∀ m₁ m₂ s : ℕ, m₁ + m₂ < bakerT0 N → s < bakerS0 N → bakerDerivVal (bakerL0 N) (bakerL1 N) α₁ α₂ β₀ β₁ c m₁ m₂ s = 0) := by
  classical
  obtain ⟨K, hNF, qα₁, qα₂, qβ₀, qβ₁, α₁_int, α₂_int, β₀_int, β₁_int, H₀,
    hqα₁, hqα₂, hqβ₀, hqβ₁, hα₁_v, hα₂_v, hβ₀_v, hβ₁_v, hH₀_ge1,
    hqα₁_le, hqα₂_le, hqβ₀_le, hqβ₁_le, hhα₁_le, hhα₂_le, hhβ₀_le, hhβ₁_le, -, -⟩ :=
    exists_baker_nf_setup hα₁ hα₂ hβ₀ hβ₁
  let d : ℕ := Module.finrank ℚ K
  obtain ⟨C_b, hCb_ge1, hCb_bd⟩ := exists_basis_repr_bound_numberField K
  let N₀ : ℕ := max 3 (131072 * d)
  let C : ℝ := 18 + Real.log (2 * C_b) + 256 * (Real.log (2 * H₀) + 7) + 2 + 2 * Real.log H₀
  have hC_pos : 0 < C := by
    have := Real.log_nonneg (show 1 ≤ 2 * C_b by linarith); have := Real.log_nonneg (show 1 ≤ 2 * H₀ by linarith)
    have := Real.log_nonneg hH₀_ge1; dsimp only [C]; positivity
  refine ⟨N₀, C, le_max_left _ _, hC_pos, fun N hN => ?_⟩
  have hN3 : 3 ≤ N := (le_max_left _ _).trans hN
  have hNd : 131072 * d ≤ N := (le_max_right _ _).trans hN
  have hN_pos : 0 < N := by omega
  let L₀ := bakerL0 N; let L₁ := bakerL1 N; let T₀ := bakerT0 N; let S₀ := bakerS0 N
  have hL₀_ge1 : 1 ≤ L₀ := Nat.one_le_pow 7 N hN_pos
  have hS₀_ge1 : 1 ≤ S₀ := Nat.one_le_pow 2 N hN_pos
  have hL₁_le_L₀ : L₁ ≤ L₀ := Nat.pow_le_pow_right hN_pos (by decide)
  let ι := Fin S₀ × Fin T₀ × Fin T₀
  let κ := Fin (L₀ + 1) × Fin (L₁ + 1) × Fin (L₁ + 1)
  let mat : Matrix ι κ (𝓞 K) := fun sm l =>
    if sm.2.1.1 + sm.2.2.1 < T₀ then
      bakerEntryInt qα₁ qα₂ qβ₀ qβ₁ α₁_int α₂_int β₀_int β₁_int L₁ S₀ sm.2.1.1 sm.2.2.1 sm.1.1 l.1.1 l.2.1.1 l.2.2.1
    else 0
  let A : ℝ := (2 * (L₀ : ℝ) * H₀) ^ T₀ * (S₀ : ℝ) ^ L₀ * H₀ ^ (2 * L₁ * S₀)
  have hA_ge1 : 1 ≤ A := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by nlinarith [Nat.one_le_cast (α := ℝ).mpr hL₀_ge1]))
      (one_le_pow₀ (Nat.one_le_cast.mpr hS₀_ge1))) (one_le_pow₀ hH₀_ge1)
  have hhouse_mat : ∀ sm l, NumberField.house (algebraMap (𝓞 K) K (mat sm l)) ≤ A := by
    rintro ⟨s, m₁, m₂⟩ ⟨l₀, l₁, l₂⟩; dsimp only [mat]; split_ifs with hm
    · exact house_bakerEntryInt_le hH₀_ge1 hqα₁_le hqα₂_le hqβ₀_le hqβ₁_le hhα₁_le hhα₂_le hhβ₀_le hhβ₁_le
        hL₀_ge1 hL₁_le_L₀ hS₀_ge1 (Nat.le_of_lt_succ l₀.2) (Nat.le_of_lt_succ l₁.2) (Nat.le_of_lt_succ l₂.2) s.2.le hm.le
    · rw [map_zero, show (0 : K) = ((0 : ℤ) : K) by simp, NumberField.house_intCast]; simp; linarith
  have hp_pos : 0 < S₀ * T₀ * T₀ := by
    have : 0 < T₀ := by dsimp only [T₀, bakerT0]; positivity
    exact Nat.mul_pos (Nat.mul_pos hS₀_ge1 this) this
  have hpq : 2 * (Module.finrank ℚ K * (S₀ * T₀ * T₀)) ≤ (L₀ + 1) * (L₁ + 1) ^ 2 := by
    calc 2 * (Module.finrank ℚ K * (S₀ * T₀ * T₀)) = (131072 * d) * N ^ 14 := by dsimp only [d, S₀, T₀, bakerS0, bakerT0]; ring
      _ ≤ N * N ^ 14 := Nat.mul_le_mul_right _ hNd
      _ = N ^ 7 * (N ^ 4) ^ 2 := by ring
      _ ≤ (L₀ + 1) * (L₁ + 1) ^ 2 := Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_left (Nat.le_succ _) 2)
  obtain ⟨c_flat, hc_ne, hc_bd, hc_sum⟩ := exists_ne_zero_int_vec_of_matrix_ringOfIntegers mat
    (by simp [ι, Fintype.card_prod, mul_assoc]) (by simp [κ, Fintype.card_prod, sq]) hp_pos hpq hCb_ge1 hA_ge1 hCb_bd hhouse_mat
  let c : Fin (L₀ + 1) → Fin (L₁ + 1) → Fin (L₁ + 1) → ℤ := fun l₀ l₁ l₂ => c_flat (l₀, l₁, l₂)
  refine ⟨c, by rcases hc_ne with ⟨⟨l₀, l₁, l₂⟩, hl⟩; exact ⟨l₀, l₁, l₂, hl⟩, ?_, ?_⟩
  · intro l₀ l₁ l₂
    have hlogN : (1 : ℝ) ≤ Real.log (N : ℝ) := one_le_log_of_three_le hN3
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hQ_pos : 0 < (L₀ + 1) * (L₁ + 1) ^ 2 := Nat.mul_pos (Nat.succ_pos _) (pow_pos (Nat.succ_pos _) 2)
    have hlogQ : Real.log (((L₀ + 1) * (L₁ + 1) ^ 2 : ℕ) : ℝ) ≤ 18 * (N : ℝ) ^ 7 * Real.log (N : ℝ) := by
      simpa only [Nat.add_zero, mul_assoc] using baker_log_Q_le hQ_pos (baker_Q_cnt_le_pow18 hN3) hN3 0
    have hlogCb : Real.log (2 * C_b) ≤ Real.log (2 * C_b) * (N : ℝ) ^ 7 * Real.log (N : ℝ) := by
      have := Real.log_nonneg (show 1 ≤ 2 * C_b by linarith)
      have := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 7) hN1) hlogN; nlinarith
    have hlogA : Real.log A = (T₀ : ℝ) * Real.log (2 * (L₀ : ℝ) * H₀) + (L₀ : ℝ) * Real.log (S₀ : ℝ) + ((2 * L₁ * S₀ : ℕ) : ℝ) * Real.log H₀ := by
      dsimp only [A]; rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    have hT₀_le : (T₀ : ℝ) ≤ 256 * (N : ℝ) ^ (7 + 0) := by
      rw [show (T₀ : ℝ) = 256 * (N : ℝ) ^ 6 by dsimp only [T₀, bakerT0]; push_cast; ring, Nat.add_zero]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN1 (by norm_num : 6 ≤ 7)) (by norm_num)
    have hterm1 : (T₀ : ℝ) * Real.log (2 * (L₀ : ℝ) * H₀) ≤ 256 * (Real.log (2 * H₀) + 7) * (N : ℝ) ^ 7 * Real.log (N : ℝ) := by
      simpa only [Nat.add_zero, mul_assoc] using baker_mul_log_2L0H0_le (k := 0) hN3 hH₀_ge1 (Nat.cast_nonneg T₀) hT₀_le
    have hterm2 : (L₀ : ℝ) * Real.log (S₀ : ℝ) = 2 * (N : ℝ) ^ 7 * Real.log (N : ℝ) := by
      rw [show (S₀ : ℝ) = (N : ℝ) ^ 2 by dsimp only [S₀, bakerS0]; push_cast; rfl,
        show (L₀ : ℝ) = (N : ℝ) ^ 7 by dsimp only [L₀, bakerL0]; push_cast; rfl, Real.log_pow]; push_cast; ring
    have hterm3 : ((2 * L₁ * S₀ : ℕ) : ℝ) * Real.log H₀ ≤ 2 * Real.log H₀ * (N : ℝ) ^ 7 * Real.log (N : ℝ) := by
      have hnn := Real.log_nonneg hH₀_ge1
      rw [show ((2 * L₁ * S₀ : ℕ) : ℝ) = 2 * (N : ℝ) ^ 6 by dsimp only [L₁, S₀, bakerL1, bakerS0]; push_cast; ring]
      calc 2 * (N : ℝ) ^ 6 * Real.log H₀ ≤ 2 * (N : ℝ) ^ 7 * Real.log H₀ := by gcongr; norm_num
        _ ≤ 2 * (N : ℝ) ^ 7 * (Real.log H₀ * Real.log (N : ℝ)) := by gcongr; exact le_mul_of_one_le_right hnn hlogN
        _ = _ := by ring
    have htot : Real.log ((((L₀ + 1) * (L₁ + 1) ^ 2 : ℕ) : ℝ) * (2 * C_b * A)) ≤ C * (N : ℝ) ^ 7 * Real.log (N : ℝ) := by
      rw [Real.log_mul (Nat.cast_pos.mpr hQ_pos).ne' (by positivity), Real.log_mul (by linarith) (by positivity), hlogA]; dsimp only [C]; linarith
    exact ((hc_bd (l₀, l₁, l₂)).trans (Real.exp_log (by positivity)).symm.le).trans (Real.exp_le_exp.mpr htot)
  · intro m₁ m₂ s hm hs
    have hC := congrArg (fun x : 𝓞 K => (K.val (algebraMap (𝓞 K) K x) : ℂ)) (hc_sum (⟨s, hs⟩, ⟨m₁, by omega⟩, ⟨m₂, by omega⟩))
    simp only [map_zero, map_sum, map_mul, map_intCast] at hC
    have hterm : ∀ l₀ : Fin (L₀ + 1), ∀ l₁ l₂ : Fin (L₁ + 1),
        (K.val (algebraMap (𝓞 K) K (mat (⟨s, hs⟩, ⟨m₁, by omega⟩, ⟨m₂, by omega⟩) (l₀, l₁, l₂))) : ℂ) =
          (qβ₀ : ℂ) ^ m₁ * (qβ₁ : ℂ) ^ m₂ * (qα₁ : ℂ) ^ (L₁ * S₀) * (qα₂ : ℂ) ^ (L₁ * S₀) *
            (polyDerivFactor l₀.1 l₂.1 m₁ β₀ (s : ℂ) * ((l₁.1 : ℂ) + (l₂.1 : ℂ) * β₁) ^ m₂ * (α₁ ^ (l₁.1 * s) * α₂ ^ (l₂.1 * s))) :=
      fun l₀ l₁ l₂ => by
        simp only [mat, show m₁ + m₂ < T₀ from hm, ite_true]
        exact bakerEntryInt_val hα₁_v hα₂_v hβ₀_v hβ₁_v (Nat.le_of_lt_succ l₁.2) (Nat.le_of_lt_succ l₂.2) hs.le
    rw [Fintype.sum_prod_type] at hC; simp_rw [Fintype.sum_prod_type, hterm] at hC
    have hfact : (qβ₀ : ℂ) ^ m₁ * (qβ₁ : ℂ) ^ m₂ * (qα₁ : ℂ) ^ (L₁ * S₀) * (qα₂ : ℂ) ^ (L₁ * S₀) *
        bakerDerivVal L₀ L₁ α₁ α₂ β₀ β₁ c m₁ m₂ s = 0 := by
      rw [← hC, bakerDerivVal]; simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by dsimp only [c]; ring
    exact (mul_eq_zero.mp hfact).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))) (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))))
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))) (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))))

/-! ## Section 4: Stage-1 Schwarz Extrapolation Step -/

private theorem norm_polyDerivFactor_le {l₀ l₂ m₁ L₀ L₁ : ℕ} {β₀ w : ℂ} {H₀ R : ℝ}
    (hL₁ : L₁ ≤ L₀) (hH₀ : 1 ≤ H₀) (hβ₀ : ‖β₀‖ ≤ H₀) (hR : 1 ≤ R) (hw : ‖w‖ ≤ R) (hl₀ : l₀ ≤ L₀) (hl₂ : l₂ ≤ L₁) :
    ‖polyDerivFactor l₀ l₂ m₁ β₀ w‖ ≤ (2 * (L₀ : ℝ) * H₀) ^ m₁ * R ^ L₀ := by
  unfold polyDerivFactor
  have hsum : ∑ j ∈ Finset.range (m₁ + 1),
      ‖(Nat.choose m₁ j : ℂ) * (Nat.descFactorial l₀ j : ℂ) * w ^ (l₀ - j) * ((l₂ : ℂ) * β₀) ^ (m₁ - j)‖ ≤
      ∑ j ∈ Finset.range (m₁ + 1), (Nat.choose m₁ j : ℝ) * ((L₀ : ℝ) * H₀) ^ m₁ * R ^ L₀ :=
    Finset.sum_le_sum fun j hj => by
      have hj_le : j ≤ m₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [norm_mul, norm_pow, Complex.norm_natCast]
      have hdf : (Nat.descFactorial l₀ j : ℝ) ≤ ((L₀ : ℝ) * H₀) ^ j :=
        ((by exact_mod_cast Nat.descFactorial_le_pow l₀ j : (Nat.descFactorial l₀ j : ℝ) ≤ (l₀ : ℝ) ^ j).trans
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hl₀ : (l₀ : ℝ) ≤ (L₀ : ℝ)) j)).trans
          (by rw [mul_pow]; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hH₀))
      have hw_pow : ‖w‖ ^ (l₀ - j) ≤ R ^ L₀ := (pow_le_pow_left₀ (norm_nonneg w) hw _).trans (pow_le_pow_right₀ hR (by omega))
      have hβ_pow : ((l₂ : ℝ) * ‖β₀‖) ^ (m₁ - j) ≤ ((L₀ : ℝ) * H₀) ^ (m₁ - j) :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul (by exact_mod_cast hl₂.trans hL₁) hβ₀ (norm_nonneg _) (Nat.cast_nonneg L₀)) _
      have hm1 : ((L₀ : ℝ) * H₀) ^ j * ((L₀ : ℝ) * H₀) ^ (m₁ - j) = ((L₀ : ℝ) * H₀) ^ m₁ := by rw [← pow_add, Nat.add_sub_of_le hj_le]
      calc _ ≤ (Nat.choose m₁ j : ℝ) * ((L₀ : ℝ) * H₀) ^ j * R ^ L₀ * ((L₀ : ℝ) * H₀) ^ (m₁ - j) := by gcongr
        _ = (Nat.choose m₁ j : ℝ) * ((L₀ : ℝ) * H₀) ^ m₁ * R ^ L₀ := by rw [← hm1]; ring
  refine (norm_sum_le _ _).trans (hsum.trans_eq ?_)
  rw [← Finset.sum_mul, ← Finset.sum_mul, show (∑ j ∈ Finset.range (m₁ + 1), (Nat.choose m₁ j : ℝ)) = (2 : ℝ) ^ m₁ by
    exact_mod_cast Nat.sum_range_choose m₁, ← mul_pow, ← mul_assoc]

private theorem norm_bakerPhi_le_on_circle {L₀ L₁ T m₁ m₂ : ℕ} {lam₁ lam₂ β₀ β₁ w : ℂ}
    {H₀ R B_c : ℝ} (c : Fin (L₀ + 1) → Fin (L₁ + 1) → Fin (L₁ + 1) → ℤ)
    (hL₀ : 1 ≤ L₀) (hL₁ : L₁ ≤ L₀) (hH₀ : 1 ≤ H₀) (hβ₀ : ‖β₀‖ ≤ H₀) (hβ₁ : ‖β₁‖ ≤ H₀)
    (hR : 1 ≤ R) (hw : ‖w‖ = R) (hm : m₁ + m₂ ≤ T) (hBc : 0 ≤ B_c) (hc_bd : ∀ l₀ l₁ l₂, (|c l₀ l₁ l₂| : ℝ) ≤ B_c) :
    ‖bakerPhi L₀ L₁ lam₁ lam₂ β₀ β₁ (fun l₀ l₁ l₂ => (c l₀ l₁ l₂ : ℂ)) m₁ m₂ w‖ ≤
      (((L₀ + 1) * (L₁ + 1) ^ 2 : ℕ) : ℝ) * B_c * (2 * (L₀ : ℝ) * H₀) ^ T * R ^ L₀ * Real.exp ((L₁ : ℝ) * (‖lam₁‖ + ‖lam₂‖) * R) := by
  have hL₀1 : (1 : ℝ) ≤ (L₀ : ℝ) := Nat.one_le_cast.mpr hL₀; have h2LH1 : 1 ≤ 2 * (L₀ : ℝ) * H₀ := by nlinarith
  let M_bd : ℝ := B_c * (2 * (L₀ : ℝ) * H₀) ^ T * R ^ L₀ * Real.exp ((L₁ : ℝ) * (‖lam₁‖ + ‖lam₂‖) * R)
  have hterm : ∀ (l₀ : Fin (L₀ + 1)) (l₁ l₂ : Fin (L₁ + 1)),
      ‖(c l₀ l₁ l₂ : ℂ) * polyDerivFactor l₀.1 l₂.1 m₁ β₀ w * ((l₁.1 : ℂ) + (l₂.1 : ℂ) * β₁) ^ m₂ *
        Complex.exp (((l₁.1 : ℂ) * lam₁ + (l₂.1 : ℂ) * lam₂) * w)‖ ≤ M_bd := fun l₀ l₁ l₂ => by
    simp only [norm_mul, norm_pow, Complex.norm_intCast, Complex.norm_exp]
    have hpf : ‖polyDerivFactor l₀.1 l₂.1 m₁ β₀ w‖ ≤ (2 * (L₀ : ℝ) * H₀) ^ m₁ * R ^ L₀ :=
      norm_polyDerivFactor_le hL₁ hH₀ hβ₀ hR hw.le (Nat.le_of_lt_succ l₀.2) (Nat.le_of_lt_succ l₂.2)
    have hl₁L₀ : (l₁.1 : ℝ) ≤ (L₀ : ℝ) := by exact_mod_cast (Nat.le_of_lt_succ l₁.2).trans hL₁
    have hl₂L₀ : (l₂.1 : ℝ) ≤ (L₀ : ℝ) := by exact_mod_cast (Nat.le_of_lt_succ l₂.2).trans hL₁
    have hlin : ‖(l₁.1 : ℂ) + (l₂.1 : ℂ) * β₁‖ ≤ 2 * (L₀ : ℝ) * H₀ :=
      calc ‖(l₁.1 : ℂ) + (l₂.1 : ℂ) * β₁‖ ≤ ‖(l₁.1 : ℂ)‖ + ‖(l₂.1 : ℂ) * β₁‖ := norm_add_le _ _
        _ = (l₁.1 : ℝ) + (l₂.1 : ℝ) * ‖β₁‖ := by simp only [norm_mul, Complex.norm_natCast]
        _ ≤ (L₀ : ℝ) + (L₀ : ℝ) * H₀ := by gcongr
        _ ≤ 2 * (L₀ : ℝ) * H₀ := by nlinarith [hL₀1, hH₀]
    have hexp : Real.exp ((((l₁.1 : ℂ) * lam₁ + (l₂.1 : ℂ) * lam₂) * w).re) ≤ Real.exp ((L₁ : ℝ) * (‖lam₁‖ + ‖lam₂‖) * R) :=
      Real.exp_le_exp.mpr <| by
        have hl₁' : (l₁.1 : ℝ) ≤ (L₁ : ℝ) := by exact_mod_cast Nat.le_of_lt_succ l₁.2
        have hl₂' : (l₂.1 : ℝ) ≤ (L₁ : ℝ) := by exact_mod_cast Nat.le_of_lt_succ l₂.2
        have hlam_sum : (l₁.1 : ℝ) * ‖lam₁‖ + (l₂.1 : ℝ) * ‖lam₂‖ ≤ (L₁ : ℝ) * (‖lam₁‖ + ‖lam₂‖) := by nlinarith [norm_nonneg lam₁, norm_nonneg lam₂]
        calc (((l₁.1 : ℂ) * lam₁ + (l₂.1 : ℂ) * lam₂) * w).re ≤ ‖((l₁.1 : ℂ) * lam₁ + (l₂.1 : ℂ) * lam₂) * w‖ := Complex.re_le_norm _
          _ = ‖(l₁.1 : ℂ) * lam₁ + (l₂.1 : ℂ) * lam₂‖ * R := by rw [norm_mul, hw]
          _ ≤ ((l₁.1 : ℝ) * ‖lam₁‖ + (l₂.1 : ℝ) * ‖lam₂‖) * R := by gcongr; exact (norm_add_le _ _).trans_eq (by simp only [norm_mul, Complex.norm_natCast])
          _ ≤ (L₁ : ℝ) * (‖lam₁‖ + ‖lam₂‖) * R := mul_le_mul_of_nonneg_right hlam_sum (by linarith)
    have hcb := hc_bd l₀ l₁ l₂; have hlin_pow := pow_le_pow_left₀ (norm_nonneg _) hlin m₂
    have hm_pow : (2 * (L₀ : ℝ) * H₀) ^ m₁ * (2 * (L₀ : ℝ) * H₀) ^ m₂ ≤ (2 * (L₀ : ℝ) * H₀) ^ T := by rw [← pow_add]; exact pow_le_pow_right₀ h2LH1 hm
    calc (|(c l₀ l₁ l₂ : ℤ)| : ℝ) * ‖polyDerivFactor l₀.1 l₂.1 m₁ β₀ w‖ * ‖(l₁.1 : ℂ) + (l₂.1 : ℂ) * β₁‖ ^ m₂ *
          Real.exp ((((l₁.1 : ℂ) * lam₁ + (l₂.1 : ℂ) * lam₂) * w).re)
        ≤ B_c * ((2 * (L₀ : ℝ) * H₀) ^ m₁ * R ^ L₀) * (2 * (L₀ : ℝ) * H₀) ^ m₂ * Real.exp ((L₁ : ℝ) * (‖lam₁‖ + ‖lam₂‖) * R) := by gcongr
      _ = B_c * ((2 * (L₀ : ℝ) * H₀) ^ m₁ * (2 * (L₀ : ℝ) * H₀) ^ m₂) * R ^ L₀ * Real.exp ((L₁ : ℝ) * (‖lam₁‖ + ‖lam₂‖) * R) := by ring
      _ ≤ M_bd := by dsimp only [M_bd]; gcongr
  unfold bakerPhi
  refine ((norm_sum_le _ _).trans <| Finset.sum_le_sum fun l₀ _ => (norm_sum_le _ _).trans <|
    Finset.sum_le_sum fun l₁ _ => (norm_sum_le _ _).trans <| Finset.sum_le_sum fun l₂ _ => hterm l₀ l₁ l₂).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, M_bd]; push_cast; ring

private theorem baker_log_lt_of_sqrt_bound {C : ℝ} {N : ℕ} (hC : 0 < C)
    (hN : Nat.ceil ((2 * C / Real.log 2) ^ 2) + 1 ≤ N) : C * Real.log (N : ℝ) < Real.log 2 * (N : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsq_lt : (2 * C / Real.log 2) ^ 2 < (N : ℝ) := by
    have := Nat.le_ceil ((2 * C / Real.log 2) ^ 2)
    have : ((Nat.ceil ((2 * C / Real.log 2) ^ 2) : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hsqrt_gt : 2 * C / Real.log 2 < Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_sq (show 0 ≤ 2 * C / Real.log 2 by positivity)]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hlog_sqrt := (Real.log_le_sub_one_of_pos hsqrt_pos).trans_lt (by linarith : Real.sqrt (N : ℝ) - 1 < Real.sqrt (N : ℝ))
  have hlogN : Real.log (N : ℝ) < 2 * Real.sqrt (N : ℝ) := by rw [Real.log_sqrt hN_pos.le] at hlog_sqrt; linarith
  have h2 : 2 * C < Real.log 2 * Real.sqrt (N : ℝ) := by linarith [(div_lt_iff₀ hlog2).mp hsqrt_gt]
  calc C * Real.log (N : ℝ) < 2 * C * Real.sqrt (N : ℝ) := by nlinarith
    _ < (Real.log 2 * Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ) := mul_lt_mul_of_pos_right h2 hsqrt_pos
    _ = Real.log 2 * (N : ℝ) := by rw [mul_assoc, Real.mul_self_sqrt hN_pos.le]

private theorem baker_step_log_contradiction {d N k D_nat Q_cnt L₀ L₁ S₀' S₁' T₁' : ℕ}
    {H₀ Λ C_c C_step B_circ H_bd : ℝ} (hd_pos : 0 < d) (hN3 : 3 ≤ N) (hk : k ≤ 7)
    (hL₀_eq : L₀ = bakerL0 N) (hL₁_eq : L₁ = bakerL1 N) (hS₁_eq : S₁' = bakerS N (k + 1))
    (hQ_le : Q_cnt ≤ N ^ 18) (hT₁_le : T₁' ≤ 128 * N ^ 6) (hS₀T₁_ge : N ^ (8 + k) ≤ S₀' * T₁')
    (hQ_pos : 0 < Q_cnt) (hD_pos : 0 < D_nat) (hH₀_ge1 : 1 ≤ H₀) (hCc : 0 ≤ C_c) (hΛ : 0 ≤ Λ)
    (hC_step_pos : 0 < C_step) (hN_sqrt : Nat.ceil ((2 * C_step / Real.log 2) ^ 2) + 1 ≤ N)
    (hC_step_eq : C_step = 130 * Real.log H₀ + (d : ℝ) * (18 + C_c + 128 * (Real.log (2 * H₀) + 7) + 12 + 2 * Real.log H₀) + 5 * Λ)
    (hD_le : (D_nat : ℝ) ≤ H₀ ^ (T₁' + 2 * L₁ * S₁'))
    (hB_eq : B_circ = (Q_cnt : ℝ) * Real.exp (C_c * (N : ℝ) ^ 7 * Real.log (N : ℝ)) *
      (2 * (L₀ : ℝ) * H₀) ^ T₁' * (5 * (S₁' : ℝ)) ^ L₀ * Real.exp ((L₁ : ℝ) * Λ * (5 * (S₁' : ℝ))))
    (hH_eq : H_bd = (Q_cnt : ℝ) * Real.exp (C_c * (N : ℝ) ^ 7 * Real.log (N : ℝ)) *
      (2 * (L₀ : ℝ) * H₀) ^ T₁' * (S₁' : ℝ) ^ L₀ * H₀ ^ (2 * L₁ * S₁'))
    (hliouville : (1 : ℝ) ≤ (D_nat : ℝ) * B_circ * (1 / 2 : ℝ) ^ (S₀' * T₁') * H_bd ^ (d - 1)) : False := by
  have hN_pos : 0 < N := by omega
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hlogN : (1 : ℝ) ≤ Real.log (N : ℝ) := one_le_log_of_three_le hN3
  have hL₀1 : 1 ≤ L₀ := by rw [hL₀_eq]; exact Nat.one_le_pow 7 N hN_pos
  have hS₁1 : 1 ≤ S₁' := by rw [hS₁_eq]; exact Nat.one_le_pow _ N hN_pos
  have hL₀_pos : (0 : ℝ) < (L₀ : ℝ) := Nat.cast_pos.mpr hL₀1; have hr_pos : (0 : ℝ) < (S₁' : ℝ) := Nat.cast_pos.mpr hS₁1
  have hr1 : (1 : ℝ) ≤ (S₁' : ℝ) := Nat.one_le_cast.mpr hS₁1; have hQ_pos' : (0 : ℝ) < (Q_cnt : ℝ) := Nat.cast_pos.mpr hQ_pos
  have hD_pos' : (0 : ℝ) < (D_nat : ℝ) := Nat.cast_pos.mpr hD_pos; have hlogH₀_nn : 0 ≤ Real.log H₀ := Real.log_nonneg hH₀_ge1
  let Mpow : ℝ := (N : ℝ) ^ (7 + k) * Real.log (N : ℝ)
  have hMpow_nn : 0 ≤ Mpow := mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (by linarith)
  have hN7k : (N : ℝ) ^ 7 ≤ (N : ℝ) ^ (7 + k) := pow_le_pow_right₀ hN1 (by omega)
  have hN6k : (N : ℝ) ^ 6 ≤ (N : ℝ) ^ (7 + k) := pow_le_pow_right₀ hN1 (by omega)
  have hT_le : (T₁' : ℝ) ≤ 128 * (N : ℝ) ^ (7 + k) := (show (T₁' : ℝ) ≤ 128 * (N : ℝ) ^ 6 by exact_mod_cast hT₁_le).trans (by nlinarith only [hN6k])
  have hLS_eq : ((2 * L₁ * S₁' : ℕ) : ℝ) = 2 * (N : ℝ) ^ (7 + k) := by
    rw [hL₁_eq, hS₁_eq]; dsimp only [bakerL1, bakerS]; push_cast; rw [mul_assoc 2, ← pow_add, show 4 + (2 + (k + 1)) = 7 + k by omega]
  have hlogD : Real.log (D_nat : ℝ) ≤ 130 * Real.log H₀ * Mpow := by
    have h1 := (Real.log_le_log hD_pos' hD_le).trans_eq (Real.log_pow H₀ _)
    have h2 : ((T₁' + 2 * L₁ * S₁' : ℕ) : ℝ) ≤ 130 * (N : ℝ) ^ (7 + k) := by rw [Nat.cast_add, hLS_eq]; linarith only [hT_le]
    have h3 := mul_le_mul_of_nonneg_right h2 hlogH₀_nn
    have h4 := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hlogH₀_nn hlogN) (by positivity : 0 ≤ 130 * (N : ℝ) ^ (7 + k))
    dsimp only [Mpow]; linarith only [h1, h3, h4]
  have hlogQ : Real.log (Q_cnt : ℝ) ≤ 18 * Mpow := baker_log_Q_le hQ_pos hQ_le hN3 k
  have hlogBc : C_c * (N : ℝ) ^ 7 * Real.log (N : ℝ) ≤ C_c * Mpow := by
    dsimp only [Mpow]; linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN7k hCc) (by linarith : 0 ≤ Real.log (N : ℝ))]
  have hlogT : (T₁' : ℝ) * Real.log (2 * (L₀ : ℝ) * H₀) ≤ 128 * (Real.log (2 * H₀) + 7) * Mpow := by
    rw [hL₀_eq]; exact baker_mul_log_2L0H0_le hN3 hH₀_ge1 (Nat.cast_nonneg T₁') hT_le
  have hlogR : (L₀ : ℝ) * Real.log (5 * (S₁' : ℝ)) ≤ 12 * Mpow := by
    have h5 : (5 : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast (by norm_num : 5 ≤ 3 ^ 2).trans (Nat.pow_le_pow_left hN3 2)
    have hS_le : (S₁' : ℝ) ≤ (N : ℝ) ^ 10 := by rw [hS₁_eq]; exact_mod_cast Nat.pow_le_pow_right hN_pos (by omega : 2 + (k + 1) ≤ 10)
    have hR_le : 5 * (S₁' : ℝ) ≤ (N : ℝ) ^ 12 :=
      (mul_le_mul h5 hS_le (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
    have hl : Real.log (5 * (S₁' : ℝ)) ≤ 12 * Real.log (N : ℝ) :=
      (Real.log_le_log (by linarith : 0 < 5 * (S₁' : ℝ)) hR_le).trans_eq (by rw [Real.log_pow]; norm_num)
    have hL₀_le : (L₀ : ℝ) ≤ (N : ℝ) ^ (7 + k) := by rw [hL₀_eq]; dsimp only [bakerL0]; push_cast; exact hN7k
    exact ((mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hL₀_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) (by linarith : 0 ≤ Real.log (N : ℝ))))).trans_eq
      (by dsimp only [Mpow]; ring)
  have hlogS : (L₀ : ℝ) * Real.log (S₁' : ℝ) ≤ 12 * Mpow :=
    (mul_le_mul_of_nonneg_left (Real.log_le_log hr_pos (by linarith)) (Nat.cast_nonneg _)).trans hlogR
  have hlogH_bd : ((2 * L₁ * S₁' : ℕ) : ℝ) * Real.log H₀ ≤ 2 * Real.log H₀ * Mpow := by
    rw [hLS_eq]; dsimp only [Mpow]
    linarith only [mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hlogH₀_nn hlogN) (by positivity : 0 ≤ 2 * (N : ℝ) ^ (7 + k))]
  have hlog_exp_R : (L₁ : ℝ) * Λ * (5 * (S₁' : ℝ)) ≤ 5 * Λ * Mpow := by
    have h1 : (L₁ : ℝ) * Λ * (5 * (S₁' : ℝ)) = 5 * Λ * (N : ℝ) ^ (7 + k) := by
      rw [hL₁_eq, hS₁_eq]; dsimp only [bakerL1, bakerS]; push_cast; rw [show 7 + k = 4 + (2 + (k + 1)) by omega, pow_add]; ring
    dsimp only [Mpow]; linarith only [h1, le_mul_of_one_le_right (by positivity : 0 ≤ 5 * Λ * (N : ℝ) ^ (7 + k)) hlogN]
  have hlog_Bcirc : Real.log B_circ ≤ (18 + C_c + 128 * (Real.log (2 * H₀) + 7) + 12 + 5 * Λ) * Mpow := by
    rw [hB_eq, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_exp, Real.log_exp]; linarith only [hlogQ, hlogBc, hlogT, hlogR, hlog_exp_R]
  have hlog_Hbd : Real.log H_bd ≤ (18 + C_c + 128 * (Real.log (2 * H₀) + 7) + 12 + 2 * Real.log H₀) * Mpow := by
    rw [hH_eq, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_exp]; linarith only [hlogQ, hlogBc, hlogT, hlogS, hlogH_bd]
  have hHbd_ge1 : 1 ≤ H_bd := by
    rw [hH_eq]; exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hQ_pos) (Real.one_le_exp (by positivity)))
        (one_le_pow₀ (by nlinarith [Nat.one_le_cast (α := ℝ).mpr hL₀1, hH₀_ge1]))) (one_le_pow₀ hr1)) (one_le_pow₀ hH₀_ge1)
  have hBcirc_pos : 0 < B_circ := by rw [hB_eq]; positivity
  have hd_sub : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast Nat.sub_add_cancel hd_pos
  have hlog_all : 0 ≤ Real.log (D_nat : ℝ) + Real.log B_circ - ((S₀' * T₁' : ℕ) : ℝ) * Real.log 2 + ((d - 1 : ℕ) : ℝ) * Real.log H_bd := by
    have h0 := (by rw [← Real.log_one]; exact Real.log_le_log zero_lt_one hliouville :
      0 ≤ Real.log ((D_nat : ℝ) * B_circ * (1 / 2 : ℝ) ^ (S₀' * T₁') * H_bd ^ (d - 1)))
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, one_div, Real.log_inv, Real.log_pow] at h0; linarith only [h0]
  have hdm := mul_le_mul_of_nonneg_left hlog_Hbd (Nat.cast_nonneg (d - 1))
  have hsum : Real.log (D_nat : ℝ) + Real.log B_circ + ((d - 1 : ℕ) : ℝ) * Real.log H_bd ≤ C_step * Mpow := by
    have h0 : 0 ≤ 2 * Real.log H₀ * Mpow := mul_nonneg (mul_nonneg zero_le_two hlogH₀_nn) hMpow_nn
    have h_d_comb : (18 + C_c + 128 * (Real.log (2 * H₀) + 7) + 12 + 2 * Real.log H₀) * Mpow +
        ((d - 1 : ℕ) : ℝ) * ((18 + C_c + 128 * (Real.log (2 * H₀) + 7) + 12 + 2 * Real.log H₀) * Mpow) =
        (d : ℝ) * (18 + C_c + 128 * (Real.log (2 * H₀) + 7) + 12 + 2 * Real.log H₀) * Mpow := by
      calc _ = (1 + ((d - 1 : ℕ) : ℝ)) * ((18 + C_c + 128 * (Real.log (2 * H₀) + 7) + 12 + 2 * Real.log H₀) * Mpow) := by ring
        _ = _ := by rw [add_comm 1 _, hd_sub]; ring
    rw [hC_step_eq]; linarith only [hlogD, hlog_Bcirc, hdm, h0, h_d_comb]
  have hlog2_neg := mul_le_mul_of_nonneg_right (by exact_mod_cast hS₀T₁_ge : (N : ℝ) ^ (8 + k) ≤ ((S₀' * T₁' : ℕ) : ℝ))
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  have hpow_split : (N : ℝ) ^ (8 + k) = (N : ℝ) * (N : ℝ) ^ (7 + k) := by rw [show 8 + k = 1 + (7 + k) by omega, pow_add]; ring
  have hneg : C_step * ((N : ℝ) ^ (7 + k) * Real.log (N : ℝ)) - ((N : ℝ) * (N : ℝ) ^ (7 + k)) * Real.log 2 < 0 := by
    have h0 := mul_neg_of_neg_of_pos (sub_neg.mpr (baker_log_lt_of_sqrt_bound hC_step_pos hN_sqrt)) (pow_pos (Nat.cast_pos.mpr hN_pos) (7 + k))
    rw [show (C_step * Real.log (N : ℝ) - Real.log 2 * (N : ℝ)) * (N : ℝ) ^ (7 + k) =
      C_step * ((N : ℝ) ^ (7 + k) * Real.log (N : ℝ)) - ((N : ℝ) * (N : ℝ) ^ (7 + k)) * Real.log 2 by ring] at h0; exact h0
  rw [hpow_split] at hlog2_neg; dsimp only [Mpow] at hsum; linarith only [hlog_all, hsum, hlog2_neg, hneg]

/-- Stage-1 Schwarz Extrapolation Step: if `bakerDerivVal` vanishes for `m₁ + m₂ < T_k` and `s < S_k`
(with `k ≤ 7` and `N ≥ N₀`), it also vanishes for `m₁ + m₂ < T_{k+1}` and `s < S_{k+1}`. -/
theorem baker_extrapolation_step {lam₁ lam₂ β₀ β₁ : ℂ}
    (hα₁ : IsAlgebraic ℚ (Complex.exp lam₁)) (hα₂ : IsAlgebraic ℚ (Complex.exp lam₂))
    (hβ₀ : IsAlgebraic ℚ β₀) (hβ₁ : IsAlgebraic ℚ β₁) (hrel : lam₂ = β₀ + β₁ * lam₁) {C_c : ℝ} (hCc : 0 ≤ C_c) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ (N k : ℕ), N₀ ≤ N → k ≤ 7 →
      ∀ (c : Fin (bakerL0 N + 1) → Fin (bakerL1 N + 1) → Fin (bakerL1 N + 1) → ℤ),
        (∀ l₀ l₁ l₂, (|c l₀ l₁ l₂| : ℝ) ≤ Real.exp (C_c * (N : ℝ) ^ 7 * Real.log (N : ℝ))) →
        (∀ m₁ m₂ s : ℕ, m₁ + m₂ < bakerT N k → s < bakerS N k →
          bakerDerivVal (bakerL0 N) (bakerL1 N) (Complex.exp lam₁) (Complex.exp lam₂) β₀ β₁ c m₁ m₂ s = 0) →
        (∀ m₁ m₂ s : ℕ, m₁ + m₂ < bakerT N (k + 1) → s < bakerS N (k + 1) →
          bakerDerivVal (bakerL0 N) (bakerL1 N) (Complex.exp lam₁) (Complex.exp lam₂) β₀ β₁ c m₁ m₂ s = 0) := by
  classical
  obtain ⟨K, hNF, qα₁, qα₂, qβ₀, qβ₁, α₁_int, α₂_int, β₀_int, β₁_int, H₀,
    hqα₁, hqα₂, hqβ₀, hqβ₁, hα₁_v, hα₂_v, hβ₀_v, hβ₁_v, hH₀_ge1,
    hqα₁_le, hqα₂_le, hqβ₀_le, hqβ₁_le, hhα₁_le, hhα₂_le, hhβ₀_le, hhβ₁_le, hβ₀_norm, hβ₁_norm⟩ :=
    exists_baker_nf_setup hα₁ hα₂ hβ₀ hβ₁
  let d : ℕ := Module.finrank ℚ K; have hd_pos : 0 < d := Module.finrank_pos; let Λ : ℝ := ‖lam₁‖ + ‖lam₂‖
  let C_step : ℝ := 130 * Real.log H₀ + (d : ℝ) * (18 + C_c + 128 * (Real.log (2 * H₀) + 7) + 12 + 2 * Real.log H₀) + 5 * Λ
  have hC_step_pos : 0 < C_step := by
    have := Real.log_nonneg hH₀_ge1; have := Real.log_nonneg (show 1 ≤ 2 * H₀ by linarith)
    have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd_pos; have : 0 ≤ Λ := add_nonneg (norm_nonneg _) (norm_nonneg _); dsimp only [C_step]; nlinarith
  let N₀ : ℕ := max 3 (Nat.ceil ((2 * C_step / Real.log 2) ^ 2) + 1)
  refine ⟨N₀, le_max_left _ _, fun N k hN hk c hc_bd hvan m₁ m₂ s hm hs => ?_⟩
  have hN3 : 3 ≤ N := (le_max_left _ _).trans hN
  have hN_sqrt : Nat.ceil ((2 * C_step / Real.log 2) ^ 2) + 1 ≤ N := (le_max_right _ _).trans hN
  have hN_pos : 0 < N := by omega
  by_contra hval_ne
  let L₀ := bakerL0 N; let L₁ := bakerL1 N; let S₀' := bakerS N k; let S₁' := bakerS N (k + 1)
  let T₀' := bakerT N k; let T₁' := bakerT N (k + 1)
  have hL₀1 : 1 ≤ L₀ := Nat.one_le_pow 7 N hN_pos; have hL₁L₀ : L₁ ≤ L₀ := Nat.pow_le_pow_right hN_pos (by decide)
  have hS₁1 : 1 ≤ S₁' := Nat.one_le_pow _ N hN_pos; have hS_succ : S₁' = N * S₀' := bakerS_succ N k
  have hT_half : T₀' = 2 * T₁' := bakerT_eq_two_mul_succ hk
  have hT₁_le : T₁' ≤ 128 * N ^ 6 := by
    have h2 : 2 ^ (7 - k) ≤ 128 := (Nat.pow_le_pow_right (by norm_num) (by omega : 7 - k ≤ 7)).trans (by norm_num)
    dsimp only [T₁', bakerT]; rw [show 8 - (k + 1) = 7 - k by omega]; exact Nat.mul_le_mul_right _ h2
  have hT₁_ge : N ^ 6 ≤ T₁' := Nat.le_mul_of_pos_left _ (pow_pos (by norm_num) _)
  let f : ℂ → ℂ := bakerPhi L₀ L₁ lam₁ lam₂ β₀ β₁ (fun l₀ l₁ l₂ => (c l₀ l₁ l₂ : ℂ)) m₁ m₂
  let Z : Finset ℂ := (Finset.range S₀').image (Nat.cast : ℕ → ℂ); let mult : ℂ → ℕ := fun _ => T₁'
  let r : ℝ := (S₁' : ℝ); let R : ℝ := 5 * r
  have hr_pos : 0 < r := Nat.cast_pos.mpr hS₁1; have hR1 : 1 ≤ R := by dsimp only [R]; linarith [Nat.one_le_cast (α := ℝ).mpr hS₁1]
  have hZ_zero : ∀ w ∈ Z, ∀ t < mult w, iteratedDeriv t f w = 0 := fun w hw t ht => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw; have hj_lt : j < S₀' := Finset.mem_range.mp hj
    have ht' : t < T₁' := ht; have hm_t : m₁ + m₂ + t < T₀' := by have : m₁ + m₂ < T₁' := hm; rw [hT_half]; omega
    refine iteratedDeriv_bakerPhi_eq_zero_of_vanish hrel _ (T := T₀') (fun m₁' m₂' hm' => ?_) hm_t
    rw [bakerPhi_nat_eq_bakerDerivVal rfl rfl]; exact hvan m₁' m₂' j hm' hj_lt
  have hZ_norm : ∀ w ∈ Z, ‖w‖ ≤ r := fun w hw => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw; dsimp only [r]; rw [Complex.norm_natCast]
    exact_mod_cast (Finset.mem_range.mp hj).le.trans (by rw [hS_succ]; exact Nat.le_mul_of_pos_left _ hN_pos)
  have hs_norm : ‖(s : ℂ)‖ ≤ r := by dsimp only [r]; rw [Complex.norm_natCast]; exact_mod_cast hs.le
  let Q_cnt : ℕ := (L₀ + 1) * (L₁ + 1) ^ 2; let B_c : ℝ := Real.exp (C_c * (N : ℝ) ^ 7 * Real.log (N : ℝ))
  let B_circ : ℝ := (Q_cnt : ℝ) * B_c * (2 * (L₀ : ℝ) * H₀) ^ T₁' * R ^ L₀ * Real.exp ((L₁ : ℝ) * Λ * R)
  have hQ_pos : 0 < Q_cnt := Nat.mul_pos (Nat.succ_pos _) (pow_pos (Nat.succ_pos _) 2)
  have hBc_pos : 0 < B_c := Real.exp_pos _; have h2LH_pos : 0 < 2 * (L₀ : ℝ) * H₀ := by positivity
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  have hcircle : ∀ w : ℂ, ‖w‖ = R → ‖f w‖ ≤ B_circ := fun w hw =>
    norm_bakerPhi_le_on_circle c hL₀1 hL₁L₀ hH₀_ge1 hβ₀_norm hβ₁_norm hR1 hw hm.le hBc_pos.le hc_bd
  have hsch := PiTower.TijdemanZeroEstimate.schwarz_interpolation_bound_mult
    (differentiable_bakerPhi L₀ L₁ lam₁ lam₂ β₀ β₁ _ m₁ m₂) Z mult hZ_zero
    hr_pos.le (by dsimp only [R]; linarith) (by dsimp only [B_circ]; positivity) hZ_norm hs_norm hcircle
  have hZ_sum : ∑ z ∈ Z, mult z = S₀' * T₁' := by
    rw [Finset.sum_const, Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range, smul_eq_mul]
  have hratio : (2 * r) / (R - r) = 1 / 2 := by dsimp only [R]; field_simp [hr_pos.ne']; ring
  have hf_s : bakerPhi L₀ L₁ lam₁ lam₂ β₀ β₁ (fun l₀ l₁ l₂ => (c l₀ l₁ l₂ : ℂ)) m₁ m₂ (s : ℂ) =
      bakerDerivVal L₀ L₁ (Complex.exp lam₁) (Complex.exp lam₂) β₀ β₁ c m₁ m₂ s := bakerPhi_nat_eq_bakerDerivVal rfl rfl c m₁ m₂ s
  rw [hZ_sum, hratio, hf_s] at hsch
  let η : 𝓞 K := ∑ l₀ : Fin (L₀ + 1), ∑ l₁ : Fin (L₁ + 1), ∑ l₂ : Fin (L₁ + 1),
    (c l₀ l₁ l₂ : 𝓞 K) * bakerEntryInt qα₁ qα₂ qβ₀ qβ₁ α₁_int α₂_int β₀_int β₁_int L₁ S₁' m₁ m₂ s l₀.1 l₁.1 l₂.1
  let D_nat : ℕ := qβ₀ ^ m₁ * qβ₁ ^ m₂ * qα₁ ^ (L₁ * S₁') * qα₂ ^ (L₁ * S₁')
  have hD_pos : 0 < D_nat := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos hqβ₀ _) (pow_pos hqβ₁ _)) (pow_pos hqα₁ _)) (pow_pos hqα₂ _)
  have hη_val : K.val (algebraMap (𝓞 K) K η) = (D_nat : ℂ) * bakerDerivVal L₀ L₁ (Complex.exp lam₁) (Complex.exp lam₂) β₀ β₁ c m₁ m₂ s := by
    simp only [η, bakerDerivVal, map_sum, map_mul, map_intCast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l₀ _ => Finset.sum_congr rfl fun l₁ _ => Finset.sum_congr rfl fun l₂ _ => ?_
    have hbev := bakerEntryInt_val hα₁_v hα₂_v hβ₀_v hβ₁_v (m₁ := m₁) (m₂ := m₂) (l₀ := l₀.1)
      (Nat.le_of_lt_succ l₁.2) (Nat.le_of_lt_succ l₂.2) hs.le
    change (c l₀ l₁ l₂ : ℂ) * ((algebraMap (𝓞 K) K _) : ℂ) = _; rw [hbev]; push_cast [D_nat]; ring
  have hη_ne : algebraMap (𝓞 K) K η ≠ 0 := fun h0 => by
    have h1 := congrArg K.val h0; rw [map_zero, hη_val] at h1; dsimp only [L₀, L₁] at h1
    exact hval_ne ((mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne'))
  have hnorm_η : ‖K.val (algebraMap (𝓞 K) K η)‖ ≤ (D_nat : ℝ) * B_circ * (1 / 2 : ℝ) ^ (S₀' * T₁') := by
    rw [hη_val, norm_mul, Complex.norm_natCast]; exact (mul_le_mul_of_nonneg_left hsch (Nat.cast_nonneg _)).trans_eq (by ring)
  let H_bd : ℝ := (Q_cnt : ℝ) * B_c * (2 * (L₀ : ℝ) * H₀) ^ T₁' * (S₁' : ℝ) ^ L₀ * H₀ ^ (2 * L₁ * S₁')
  have hhouse_η : NumberField.house (algebraMap (𝓞 K) K η) ≤ H_bd := by
    let term_bd : ℝ := B_c * ((2 * (L₀ : ℝ) * H₀) ^ T₁' * (S₁' : ℝ) ^ L₀ * H₀ ^ (2 * L₁ * S₁'))
    have hterm_h : ∀ (l₀ : Fin (L₀ + 1)) (l₁ l₂ : Fin (L₁ + 1)),
        NumberField.house ((algebraMap (𝓞 K) K (c l₀ l₁ l₂ : 𝓞 K)) *
          algebraMap (𝓞 K) K (bakerEntryInt qα₁ qα₂ qβ₀ qβ₁ α₁_int α₂_int β₀_int β₁_int L₁ S₁' m₁ m₂ s l₀.1 l₁.1 l₂.1)) ≤ term_bd :=
      fun l₀ l₁ l₂ => (NumberField.house_mul_le _ _).trans <| mul_le_mul
        (by rw [map_intCast, NumberField.house_intCast]; simpa only [Int.cast_abs] using hc_bd l₀ l₁ l₂)
        (house_bakerEntryInt_le hH₀_ge1 hqα₁_le hqα₂_le hqβ₀_le hqβ₁_le hhα₁_le hhα₂_le hhβ₀_le hhβ₁_le
          hL₀1 hL₁L₀ hS₁1 (Nat.le_of_lt_succ l₀.2) (Nat.le_of_lt_succ l₁.2) (Nat.le_of_lt_succ l₂.2) hs.le hm.le)
        (NumberField.house_nonneg _) hBc_pos.le
    simp only [η, map_sum]
    refine (NumberField.house_sum_le_sum_house _ _).trans <| (Finset.sum_le_sum fun l₀ _ =>
      (NumberField.house_sum_le_sum_house _ _).trans <| Finset.sum_le_sum fun l₁ _ =>
        (NumberField.house_sum_le_sum_house _ _).trans <| Finset.sum_le_sum fun l₂ _ => hterm_h l₀ l₁ l₂).trans_eq ?_
    simp [H_bd, term_bd, Q_cnt, Finset.sum_const, nsmul_eq_mul, sq, mul_assoc, mul_left_comm, mul_comm]
  have hliouville : (1 : ℝ) ≤ (D_nat : ℝ) * B_circ * (1 / 2 : ℝ) ^ (S₀' * T₁') * H_bd ^ (d - 1) :=
    ((PiTower.SchneiderEngine.one_le_norm_algebraNorm_of_ne_zero η hη_ne).trans
      (NumberField.norm_norm_le_norm_mul_house_pow (algebraMap (𝓞 K) K η) K.val.toRingHom)).trans
      (mul_le_mul hnorm_η (pow_le_pow_left₀ (NumberField.house_nonneg _) hhouse_η _) (pow_nonneg (NumberField.house_nonneg _) _) (by positivity))
  have hD_le : (D_nat : ℝ) ≤ H₀ ^ (T₁' + 2 * L₁ * S₁') := by
    have hp1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hqβ₀_le m₁; have hp2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hqβ₁_le m₂
    have hp3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hqα₁_le (L₁ * S₁'); have hp4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hqα₂_le (L₁ * S₁')
    have hm12 : H₀ ^ m₁ * H₀ ^ m₂ ≤ H₀ ^ T₁' := by rw [← pow_add]; exact pow_le_pow_right₀ hH₀_ge1 hm.le
    calc (D_nat : ℝ) = (qβ₀ : ℝ) ^ m₁ * (qβ₁ : ℝ) ^ m₂ * (qα₁ : ℝ) ^ (L₁ * S₁') * (qα₂ : ℝ) ^ (L₁ * S₁') := by dsimp only [D_nat]; push_cast; rfl
      _ ≤ H₀ ^ m₁ * H₀ ^ m₂ * H₀ ^ (L₁ * S₁') * H₀ ^ (L₁ * S₁') := by gcongr
      _ = (H₀ ^ m₁ * H₀ ^ m₂) * (H₀ ^ (L₁ * S₁') * H₀ ^ (L₁ * S₁')) := by ring
      _ ≤ H₀ ^ T₁' * H₀ ^ (2 * L₁ * S₁') := by rw [← pow_add H₀ (L₁ * S₁') (L₁ * S₁'), show L₁ * S₁' + L₁ * S₁' = 2 * L₁ * S₁' by ring]; gcongr
      _ = H₀ ^ (T₁' + 2 * L₁ * S₁') := by rw [← pow_add]
  have hS₀T₁_ge : N ^ (8 + k) ≤ S₀' * T₁' := calc N ^ (8 + k) = N ^ (2 + k) * N ^ 6 := by rw [← pow_add]; congr 1; omega
    _ ≤ S₀' * T₁' := Nat.mul_le_mul_left _ hT₁_ge
  exact baker_step_log_contradiction hd_pos hN3 hk rfl rfl rfl (baker_Q_cnt_le_pow18 hN3) hT₁_le hS₀T₁_ge
    hQ_pos hD_pos hH₀_ge1 hCc (add_nonneg (norm_nonneg _) (norm_nonneg _)) hC_step_pos hN_sqrt rfl hD_le rfl rfl hliouville

/-! ## Section 5: Stage-2 Extrapolation Induction, Tijdeman Contradiction, and Main Theorems -/

/-- Asymptotic zero-count inequality: for `N` sufficiently large relative to `Λ ≥ 0`,
Tijdeman's upper bound on the zero count of `bakerPhi ... 0 0` is strictly smaller than `N ^ 10 * N ^ 6`. -/
theorem baker_tijdeman_count_lt {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ N₁ : ℕ, 3 ≤ N₁ ∧ ∀ N : ℕ, N₁ ≤ N →
      (Real.log 5 / Real.log 2) * (((N ^ 4 + 1) ^ 2 * (N ^ 7 + 1) : ℕ) : ℝ) +
        (6 / Real.log 2) * (N : ℝ) ^ 10 * ((N : ℝ) ^ 4 * Λ) <
      ((N ^ 10 * N ^ 6 : ℕ) : ℝ) := by
  refine ⟨Nat.ceil (20 + 9 * Λ) + 3, by omega, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hN1_R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have h1 : N ^ 4 + 1 ≤ 2 * N ^ 4 := by have := Nat.one_le_pow 4 N hN1; omega
  have h2 : N ^ 7 + 1 ≤ 2 * N ^ 7 := by have := Nat.one_le_pow 7 N hN1; omega
  have hdeg_nat : (N ^ 4 + 1) ^ 2 * (N ^ 7 + 1) ≤ 8 * N ^ 15 :=
    calc (N ^ 4 + 1) ^ 2 * (N ^ 7 + 1) ≤ (2 * N ^ 4) ^ 2 * (2 * N ^ 7) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left h1 2) h2
      _ = 8 * N ^ 15 := by ring
  have hdeg : (((N ^ 4 + 1) ^ 2 * (N ^ 7 + 1) : ℕ) : ℝ) ≤ 8 * (N : ℝ) ^ 15 := by
    exact_mod_cast hdeg_nat
  have hterm1 : (Real.log 5 / Real.log 2) * (((N ^ 4 + 1) ^ 2 * (N ^ 7 + 1) : ℕ) : ℝ) ≤
      20 * (N : ℝ) ^ 15 := by
    have hlog := PiTower.TijdemanZeroEstimate.log_five_div_log_two_le
    have hmul := mul_le_mul hlog hdeg (Nat.cast_nonneg _) (by norm_num)
    linarith
  have hN14_15 : (N : ℝ) ^ 14 ≤ (N : ℝ) ^ 15 := pow_le_pow_right₀ hN1_R (by norm_num)
  have hterm2 : (6 / Real.log 2) * (N : ℝ) ^ 10 * ((N : ℝ) ^ 4 * Λ) ≤ 9 * Λ * (N : ℝ) ^ 15 := by
    have h6 := PiTower.TijdemanZeroEstimate.six_div_log_two_le
    calc (6 / Real.log 2) * (N : ℝ) ^ 10 * ((N : ℝ) ^ 4 * Λ)
        = (6 / Real.log 2) * (Λ * (N : ℝ) ^ 14) := by ring
      _ ≤ 9 * (Λ * (N : ℝ) ^ 14) := mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = (9 * Λ) * (N : ℝ) ^ 14 := by ring
      _ ≤ 9 * Λ * (N : ℝ) ^ 15 := mul_le_mul_of_nonneg_left hN14_15 (by positivity)
  have hN_gt : 20 + 9 * Λ < (N : ℝ) := by
    have hceil := Nat.le_ceil (20 + 9 * Λ)
    have hcast : ((Nat.ceil (20 + 9 * Λ) + 3 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    push_cast at hcast
    linarith
  have hpow15_pos : (0 : ℝ) < (N : ℝ) ^ 15 := pow_pos (by positivity) 15
  have hrhs : ((N ^ 10 * N ^ 6 : ℕ) : ℝ) = (N : ℝ) * (N : ℝ) ^ 15 := by push_cast; ring
  rw [hrhs]
  nlinarith [mul_lt_mul_of_pos_right hN_gt hpow15_pos]

/-- Iterating `baker_extrapolation_step` across `k ≤ 8` from `exists_baker_aux_coeffs` yields
vanishing of `bakerDerivVal` for all `m₁ + m₂ < bakerT N 8` (`= N ^ 6`) and `s < bakerS N 8` (`= N ^ 10`). -/
theorem baker_vanish_final {lam₁ lam₂ β₀ β₁ : ℂ}
    (hα₁ : IsAlgebraic ℚ (Complex.exp lam₁)) (hα₂ : IsAlgebraic ℚ (Complex.exp lam₂))
    (hβ₀ : IsAlgebraic ℚ β₀) (hβ₁ : IsAlgebraic ℚ β₁) (hrel : lam₂ = β₀ + β₁ * lam₁) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∃ c : Fin (bakerL0 N + 1) → Fin (bakerL1 N + 1) → Fin (bakerL1 N + 1) → ℤ,
        (∃ l₀ l₁ l₂, c l₀ l₁ l₂ ≠ 0) ∧
        (∀ m₁ m₂ s : ℕ, m₁ + m₂ < bakerT N 8 → s < bakerS N 8 →
          bakerDerivVal (bakerL0 N) (bakerL1 N) (Complex.exp lam₁) (Complex.exp lam₂) β₀ β₁ c m₁ m₂ s = 0) := by
  obtain ⟨N₁, C, hN₁3, hC_pos, haux⟩ := exists_baker_aux_coeffs hα₁ hα₂ hβ₀ hβ₁
  obtain ⟨N₂, _, hstep⟩ := baker_extrapolation_step hα₁ hα₂ hβ₀ hβ₁ hrel hC_pos.le
  refine ⟨max N₁ N₂, hN₁3.trans (le_max_left _ _), fun N hN => ?_⟩
  obtain ⟨c, hc_ne, hc_bd, hvan0⟩ := haux N ((le_max_left _ _).trans hN)
  have hvan_k : ∀ k ≤ 8, ∀ m₁ m₂ s : ℕ, m₁ + m₂ < bakerT N k → s < bakerS N k →
      bakerDerivVal (bakerL0 N) (bakerL1 N) (Complex.exp lam₁) (Complex.exp lam₂) β₀ β₁ c m₁ m₂ s = 0 := by
    intro k
    induction k with
    | zero =>
      intro _ m₁ m₂ s hm hs
      rw [bakerT_zero] at hm; rw [bakerS_zero] at hs
      exact hvan0 m₁ m₂ s hm hs
    | succ k ih =>
      intro hk
      exact hstep N k ((le_max_right _ _).trans hN) (by omega) c hc_bd (ih (by omega))
  exact ⟨c, hc_ne, hvan_k 8 le_rfl⟩

/-- Unconditional proof of `BakerN2InhomIrrationalCore` by pairing `baker_vanish_final`
with `PiTower.TijdemanZeroEstimate.tijdeman_mult_zero_count_of_injective` and `baker_tijdeman_count_lt`. -/
theorem baker_n2_inhom_irrational_core : BakerN2InhomIrrationalCore := by
  rintro ⟨lam₁, lam₂, β₀, β₁, hli, hα₁, hα₂, hβ₀, hβ₁, -, -, hrel⟩
  obtain ⟨N₀, _, hvanN⟩ := baker_vanish_final hα₁ hα₂ hβ₀ hβ₁ hrel
  obtain ⟨N₁, _, hcntN⟩ := baker_tijdeman_count_lt (Λ := ‖lam₁‖ + ‖lam₂‖) (by positivity)
  let N : ℕ := max N₀ N₁
  obtain ⟨c, hc_ne, hvan⟩ := hvanN N (le_max_left _ _)
  have hcnt := hcntN N (le_max_right _ _)
  let L₀ : ℕ := bakerL0 N
  let L₁ : ℕ := bakerL1 N
  let k : ℕ := (L₁ + 1) * (L₁ + 1)
  let e : Fin (L₁ + 1) × Fin (L₁ + 1) ≃ Fin k := finProdFinEquiv
  let P_prod : Fin (L₁ + 1) × Fin (L₁ + 1) → ℂ[X] := fun p =>
    ∑ l₀ : Fin (L₀ + 1), Polynomial.C (c l₀ p.1 p.2 : ℂ) * Polynomial.X ^ l₀.1
  let ω_prod : Fin (L₁ + 1) × Fin (L₁ + 1) → ℂ := fun p =>
    (p.1.1 : ℂ) * lam₁ + (p.2.1 : ℂ) * lam₂
  let P : Fin k → ℂ[X] := P_prod ∘ e.symm
  let ω : Fin k → ℂ := ω_prod ∘ e.symm
  let d : Fin k → ℕ := fun _ => L₀
  have hphi_eq : bakerPhi L₀ L₁ lam₁ lam₂ β₀ β₁ (fun l₀ l₁ l₂ => (c l₀ l₁ l₂ : ℂ)) 0 0 =
      PiTower.TijdemanZeroEstimate.expPoly P ω := by
    funext z
    rw [bakerPhi_zero_zero_eq_expPoly, PiTower.TijdemanZeroEstimate.expPoly]
    exact (Equiv.sum_comp e.symm (fun p => (P_prod p).eval z * Complex.exp (ω_prod p * z))).symm
  have hd : ∀ j : Fin k, (P j).natDegree ≤ d j := fun j =>
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => by
      dsimp only [P, P_prod, d, Function.comp_apply] at hm ⊢
      rw [← Polynomial.lcoeff_apply, map_sum]
      exact Finset.sum_eq_zero fun l₀ _ => by
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
  have hω_prod_inj : Function.Injective ω_prod := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ h
    dsimp only [ω_prod] at h
    have hlin : (((a₁.1 : ℚ) - (b₁.1 : ℚ) : ℚ) : ℂ) * lam₁ +
        (((a₂.1 : ℚ) - (b₂.1 : ℚ) : ℚ) : ℂ) * lam₂ = 0 := by
      push_cast; linear_combination h
    obtain ⟨h1, h2⟩ := PiTower.AbstractExpImplications.pair_of_linInd hli _ _ hlin
    exact Prod.ext (Fin.ext (Nat.cast_injective (sub_eq_zero.mp h1)))
      (Fin.ext (Nat.cast_injective (sub_eq_zero.mp h2)))
  have hω_inj : Function.Injective ω := hω_prod_inj.comp e.symm.injective
  have hP_ne : ∃ j : Fin k, P j ≠ 0 := by
    rcases hc_ne with ⟨l₀, l₁, l₂, hc_nz⟩
    refine ⟨e (l₁, l₂), fun h0 => ?_⟩
    have hcoeff := congrArg (fun p : ℂ[X] => p.coeff l₀.1) h0
    dsimp only [P, P_prod, Function.comp_apply] at hcoeff
    rw [Equiv.symm_apply_apply, Polynomial.coeff_zero, ← Polynomial.lcoeff_apply, map_sum] at hcoeff
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at hcoeff
    rw [Finset.sum_eq_single l₀ (fun i _ hi => ite_eq_right (fun h => hi (Fin.ext h.symm)))
      (fun h => absurd (Finset.mem_univ l₀) h), ite_eq_left rfl] at hcoeff
    exact hc_nz (Int.cast_eq_zero.mp hcoeff)
  let r : ℝ := (N : ℝ) ^ 10
  let Ω : ℝ := (N : ℝ) ^ 4 * (‖lam₁‖ + ‖lam₂‖)
  have hω_bd : ∀ j : Fin k, ‖ω j‖ ≤ Ω := fun j => by
    let p := e.symm j
    have hp1 : (p.1.1 : ℝ) ≤ (N : ℝ) ^ 4 := by
      simpa [L₁, bakerL1] using (show (p.1.1 : ℝ) ≤ (L₁ : ℝ) by exact_mod_cast Nat.le_of_lt_succ p.1.2)
    have hp2 : (p.2.1 : ℝ) ≤ (N : ℝ) ^ 4 := by
      simpa [L₁, bakerL1] using (show (p.2.1 : ℝ) ≤ (L₁ : ℝ) by exact_mod_cast Nat.le_of_lt_succ p.2.2)
    calc ‖ω j‖ = ‖(p.1.1 : ℂ) * lam₁ + (p.2.1 : ℂ) * lam₂‖ := rfl
      _ ≤ ‖(p.1.1 : ℂ) * lam₁‖ + ‖(p.2.1 : ℂ) * lam₂‖ := norm_add_le _ _
      _ = (p.1.1 : ℝ) * ‖lam₁‖ + (p.2.1 : ℝ) * ‖lam₂‖ := by simp
      _ ≤ (N : ℝ) ^ 4 * ‖lam₁‖ + (N : ℝ) ^ 4 * ‖lam₂‖ := by gcongr
      _ = Ω := by dsimp only [Ω]; ring
  let Z : Finset ℂ := (Finset.range (N ^ 10)).image (Nat.cast : ℕ → ℂ)
  let mult : ℂ → ℕ := fun _ => N ^ 6
  have hZ : ∀ z ∈ Z, ‖z‖ ≤ r := fun z hz => by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
    dsimp only [r]
    rw [Complex.norm_natCast]
    exact_mod_cast (Finset.mem_range.mp hs).le
  have hzero : ∀ z ∈ Z, ∀ t < mult z,
      iteratedDeriv t (PiTower.TijdemanZeroEstimate.expPoly P ω) z = 0 := fun z hz t ht => by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
    have hs_lt : s < bakerS N 8 := by rw [bakerS_eight]; exact Finset.mem_range.mp hs
    rw [← hphi_eq]
    refine iteratedDeriv_bakerPhi_eq_zero_of_vanish hrel _ (T := bakerT N 8) (fun m₁ m₂ hm => ?_)
      (by rw [bakerT_eight]; dsimp only [mult] at ht; omega)
    rw [bakerPhi_nat_eq_bakerDerivVal rfl rfl]
    exact hvan m₁ m₂ s hm hs_lt
  have htij := PiTower.TijdemanZeroEstimate.tijdeman_mult_zero_count_of_injective
    d hd hω_inj hP_ne (by dsimp only [r]; positivity) hω_bd Z mult hZ hzero
  have hsum_Z : ∑ z ∈ Z, mult z = N ^ 10 * N ^ 6 := by
    rw [Finset.sum_const, Finset.card_image_of_injective _ Nat.cast_injective,
      Finset.card_range, smul_eq_mul]
  have hsum_d : ∑ j : Fin k, (d j + 1) = (N ^ 4 + 1) ^ 2 * (N ^ 7 + 1) := by
    dsimp only [d]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    simp [k, L₀, L₁, bakerL0, bakerL1, sq]
  rw [hsum_Z, hsum_d] at htij
  linarith

/-- Unconditional qualitative Baker theorem for two logarithms over `(ℂ, Complex.exp)`. -/
theorem baker_two_logarithms_complex : BakerN2Prop :=
  baker_n2_reduction_to_inhomogeneous_irrational baker_n2_inhom_irrational_core

/-- Unconditional transcendence of `(Real.pi : ℂ) + (Real.log 2 : ℂ)` over `ℚ` in `ℂ`. -/
theorem transcendental_pi_add_log_two_complex :
    Transcendental ℚ ((Real.pi : ℂ) + ((Real.log 2 : ℝ) : ℂ)) :=
  transcendental_pi_add_log_two_of_baker_n2 baker_two_logarithms_complex

/-- Unconditional transcendence of `Real.pi + Real.log 2` over `ℚ` in `ℝ`. -/
theorem transcendental_pi_add_log_two :
    Transcendental ℚ (Real.pi + Real.log 2) := by
  rintro ⟨p, hp, hpe⟩
  refine transcendental_pi_add_log_two_complex ⟨p, hp, ?_⟩
  have hcomp : Polynomial.aeval ((Real.pi + Real.log 2 : ℝ) : ℂ) p =
      ((Polynomial.aeval (Real.pi + Real.log 2) p : ℝ) : ℂ) := by
    simpa using (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℚ ℝ ℂ)
      (Real.pi + Real.log 2) p)
  simpa [Complex.ofReal_add, hpe] using hcomp

/-- The `n ≤ 2` restriction of `FrozenRound4.SatisfiesBaker ℂ complexExpUnit`. -/
theorem satisfiesBaker_complex_of_le_two {n : ℕ} (hn : n ≤ 2) (lam : Fin n → ℂ)
    (hli : LinearIndependent ℚ lam)
    (halg : ∀ i : Fin n, IsAlgebraic ℚ ((PiTower.BarrierSchanuelDefectAndEulerGs.complexExpUnit (lam i) : ℂˣ) : ℂ)) :
    LinearIndependent ↥(algebraicClosure ℚ ℂ) (Fin.cons (1 : ℂ) lam) := by
  match n with
  | 0 =>
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    rw [Fin.sum_univ_one, Fin.cons_zero, Algebra.smul_def, mul_one] at hc
    exact Subtype.ext hc
  | 1 =>
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hrel : (c 0 : ℂ) + (c 1 : ℂ) * lam 0 = 0 := by
      rw [Fin.sum_univ_two, Fin.cons_zero, Fin.cons_one] at hc
      simpa [Algebra.smul_def] using hc
    by_cases hc1 : (c 1 : ℂ) = 0
    · have hc0 : (c 0 : ℂ) = 0 := by rw [hc1, zero_mul, add_zero] at hrel; exact hrel
      intro i; fin_cases i <;> exact Subtype.ext (by assumption)
    · have hlam0_eq : lam 0 = -(c 0 : ℂ) / (c 1 : ℂ) := by
        field_simp [hc1]; linear_combination hrel
      have hlam0_alg : IsAlgebraic ℚ (lam 0) :=
        hlam0_eq ▸ isAlgebraic_div (isAlgebraic_neg (mem_algebraicClosure_iff.mp (c 0).2))
          (mem_algebraicClosure_iff.mp (c 1).2)
      exact False.elim
        (PiTower.transcendental_exp_of_isAlgebraic_ne_zero hlam0_alg (hli.ne_zero 0) (halg 0))
  | 2 => exact baker_two_logarithms_complex lam hli halg
  | n + 3 => omega

/-! ## Section 6: O3 Necessity Controls -/

/-- O3 Control 1: dropping `LinearIndependent ℚ lam` (`λ₁ = log 2, λ₂ = log 4`) fails. -/
theorem o3_baker_n2_fails_for_dep_logs :
    let lam : Fin 2 → ℂ := ![((Real.log 2 : ℝ) : ℂ), ((Real.log 4 : ℝ) : ℂ)]
    (¬ LinearIndependent ℚ lam) ∧ (∀ i : Fin 2, IsAlgebraic ℚ (Complex.exp (lam i))) ∧
    (¬ LinearIndependent ↥(algebraicClosure ℚ ℂ) (Fin.cons (1 : ℂ) lam)) := by
  intro lam
  have hlog4 : ((Real.log 4 : ℝ) : ℂ) = 2 * ((Real.log 2 : ℝ) : ℂ) := by
    rw [show Real.log 4 = 2 * Real.log 2 from by rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num]
    push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · intro hli; have hp := (PiTower.AbstractExpImplications.pair_of_linInd hli 2 (-1) (by simp [lam, hlog4])).2; norm_num at hp
  · have h0 : Complex.exp ((Real.log 2 : ℝ) : ℂ) = (2 : ℂ) := by rw [← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_cast
    have h1 : Complex.exp ((Real.log 4 : ℝ) : ℂ) = (4 : ℂ) := by rw [← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 4)]; norm_cast
    intro i; match i with
    | 0 => change IsAlgebraic ℚ (Complex.exp ((Real.log 2 : ℝ) : ℂ)); rw [h0]; exact isAlgebraic_rat 2
    | 1 => change IsAlgebraic ℚ (Complex.exp ((Real.log 4 : ℝ) : ℂ)); rw [h1]; exact isAlgebraic_rat 4
  · intro hli; let c : Fin 3 → ↥(algebraicClosure ℚ ℂ) := ![0, 2, -1]
    have hc_sum : ∑ i : Fin 3, c i • (@Fin.cons 2 (fun _ => ℂ) (1 : ℂ) lam i) = 0 := by
      rw [Fin.sum_univ_succ, Fin.cons_zero]; simp_rw [Fin.cons_succ]; rw [Fin.sum_univ_two]
      change (0 : ℂ) * 1 + ((2 : ℂ) * ((Real.log 2 : ℝ) : ℂ) + (-1 : ℂ) * ((Real.log 4 : ℝ) : ℂ)) = 0; rw [hlog4]; ring
    have hc2 := (Fintype.linearIndependent_iff.mp hli c hc_sum) 2; simp [c] at hc2

/-- O3 Control 2: dropping algebraicity of `exp (lam i)` (`λ₁ = 1, λ₂ = π`) fails. -/
theorem o3_baker_n2_fails_for_transcendental_exp :
    let lam : Fin 2 → ℂ := ![(1 : ℂ), (Real.pi : ℂ)]
    LinearIndependent ℚ lam ∧ (¬ ∀ i : Fin 2, IsAlgebraic ℚ (Complex.exp (lam i))) ∧
    (¬ LinearIndependent ↥(algebraicClosure ℚ ℂ) (Fin.cons (1 : ℂ) lam)) := by
  intro lam; refine ⟨?_, ?_, ?_⟩
  · apply PiTower.AbstractExpImplications.linInd_pair; intro s t hrel
    have hre : (s : ℝ) + (t : ℝ) * Real.pi = 0 := by
      simpa [Complex.add_re, Complex.mul_re, Complex.ratCast_re, Complex.ratCast_im, Complex.ofReal_re, Complex.ofReal_im] using congrArg Complex.re hrel
    have ht0 : t = 0 := by
      by_contra ht; have htR : (t : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr ht
      have hpi_rat : Real.pi = -((s : ℝ) / (t : ℝ)) := by field_simp [htR]; linarith
      exact PiTower.transcendental_pi_of_hermite_lindemann (by rw [hpi_rat]; simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (-(s / t))))
    rw [ht0, Rat.cast_zero, zero_mul, add_zero] at hre; exact ⟨Rat.cast_injective hre, ht0⟩
  · intro hall; rcases (by simpa [lam, Complex.ofReal_exp] using hall 1 : IsAlgebraic ℚ ((Real.exp Real.pi : ℝ) : ℂ)) with ⟨p, hp, hpe⟩
    refine PiTower.transcendental_exp_pi ⟨p, hp, ?_⟩
    have hcomp : Polynomial.aeval ((Real.exp Real.pi : ℝ) : ℂ) p = ((Polynomial.aeval (Real.exp Real.pi) p : ℝ) : ℂ) := by
      simpa using (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℚ ℝ ℂ) (Real.exp Real.pi) p)
    rw [hcomp] at hpe; exact Complex.ofReal_injective hpe
  · intro hli; let c : Fin 3 → ↥(algebraicClosure ℚ ℂ) := ![1, -1, 0]
    have hc_sum : ∑ i : Fin 3, c i • (@Fin.cons 2 (fun _ => ℂ) (1 : ℂ) lam i) = 0 := by rw [Fin.sum_univ_three]; simp [c, lam, Algebra.smul_def]
    have hc0 := (Fintype.linearIndependent_iff.mp hli c hc_sum) 0; simp [c] at hc0

end PiTower.Staging.W14A2BakerTwoLogsComplete
