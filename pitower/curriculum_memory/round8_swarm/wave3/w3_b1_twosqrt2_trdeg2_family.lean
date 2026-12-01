import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import PiTower.Verified.CoupledPiTowerTrdegTwo
import PiTower.Verified.FiveExponentialsTheorem
import PiTower.Verified.GelfondSchneider
import PiTower.Verified.MoonshotFourExpAndTowerReductions
import PiTower.Verified.ObstructionTheory
import PiTower.Verified.PiTowerTrdegTwo
import PiTower.Verified.SixExponentials

/-!
# Round 8 Wave 3 (`w3_b1_twosqrt2_trdeg2_family`): Infinite-Family Six Exponentials, Unconditional Waldschmidt `trdeg ≥ 2`, and Sharp Strong-4E / 5E Analysis on the `yTower` Family

Track B (`two_pow_two_sqrt2_irrational`), Niche `N6_recombination`.

Defines the full `ℤ`-indexed conjugate power-tower family
`yTower (k : ℤ) : ℝ := (2 : ℝ) ^ (((2 : ℝ) ^ Real.sqrt 2) ^ k)`
(with `yTower 0 = 2`, `yTower 1 = 2^(2^√2)`, `yTower (-1) = 2^(2^(-√2))`,
`yTower 2 = 2^(4^√2)`, etc.) and proves three kernel-verified packages:

1. **Unconditional Infinite-Family Six Exponentials & Combinatorial Sumset Bounds (`Section 1–2`):**
   - Exact evaluations `yTower_zero`, `yTower_one`, `yTower_neg_one`, `yTower_two`, `yTower_neg_two`,
     `log_yTower`, `yTower_rpow_zpow`, and strict monotonicity `yTower_strictMono`.
   - General `zpow` `ℚ`-linear independence for arbitrary finite injective families `s : Fin n → ℤ`.
   - General `2 × 3` sumset exclusion (`exists_transcendental_yTower_sumset_fin` and
     `exists_transcendental_yTower_sumset_two_three`): for any distinct `a₁, a₂ : ℤ` and any
     three distinct `b₁, b₂, b₃ : ℤ`, at least one of the six values `yTower (aᵢ + bⱼ)` is
     transcendental over `ℚ`.
   - Uniform nonzero-step triple theorem (`exists_transcendental_yTower_triple`): for EVERY
     `m : ℤ` (`m ≠ 0`), at least one of `yTower (-m)`, `yTower m`, `yTower (2 * m)` is
     transcendental over `ℚ`.
   - Combinatorial shift & progression bounds: for every `d ≠ 0`, no three distinct indices
     `b₁, b₂, b₃` can have all six values `yTower bⱼ, yTower (bⱼ + d)` algebraic over `ℚ`
     (`not_all_algebraic_yTower_shift_triple`, Finset bound `card_algebraic_yTower_shift_le_two`);
     every 4-term arithmetic progression (`exists_transcendental_yTower_ap4`) and every 4
     consecutive integers `k, k+1, k+2, k+3` (`exists_transcendental_yTower_four_consecutive`)
     contain a transcendental `yTower` value; and when `0` lies in the 4-term window, `yTower 0 = 2`
     drops out so 3 nonzero indices suffice (`exists_transcendental_yTower_one_two_three`, etc.).

2. **Unconditional Waldschmidt / Gel'fond `trdeg ≥ 2` Theorems on `yTower` (`Section 3`):**
   - Applies `PiTower.PiTowerTrdegTwo.ga_gm_trdeg_two_four_three` (`4 × 3` derivative-free engine)
     to arbitrary `4 × 3` integer sumsets in `yTower` (`yTower_sumset_four_three_not_all_algebraic_over`).
   - Uniform 6-term progression `trdeg ≥ 2` (`exists_algIndep_twoSqrt2_yTower_ap6`) and
     zero-collapsed **5-element** `yTower` families (`yTower 0 = 2 ∈ ℚ` eliminates one slot for free):
     at least one of `{yTower (-1), yTower 1, yTower 2, yTower 3, yTower 4}` (and likewise
     `{1, 2, 3, 4, 5}` and `{-2, -1, 1, 2, 3}`, and scaled by any `d ≠ 0`) is algebraically
     independent of `2^√2` over `ℚ`, giving `2 ≤ trdeg_ℚ ℚ(2^√2, y_{-1}, y_1, y_2, y_3, y_4)`.
   - **Pure-`yTower` vs. Wave-2 Triple Dichotomy (`yTower_pure_five_trdeg_two_or_triple_algIndep_base`):**
     unconditionally, EITHER an element of the 3-term Wave-2 triple `{y_{-1}, y_1, y_2}` is already
     algebraically independent of `2^√2` over `ℚ`, OR two elements of the **pure** 5-element set
     `{y_{-1}, y_1, y_2, y_3, y_4}` are algebraically independent over `ℚ`
     (`2 ≤ trdeg_ℚ ℚ(y_{-1}, y_1, y_2, y_3, y_4)` with zero extra generators).
   - Also applies `PiTower.CoupledPiTowerTrdegTwo.ga2_gm2_trdeg_two_three_two` (`3 × 2` engine with
     derivatives) to shrink the `yTower` slice to the 3-element Wave-2 triple `{y_{-1}, y_1, y_2}`:
     `2 ≤ trdeg_ℚ ℚ(2^√2, log 2, yTower (-1), yTower 1, yTower 2)`.

3. **Sharp Strong Four-Exponentials & Five-Exponentials Analysis vs. Lock-1 Decoy `u = log_2 6` (`Section 4`):**
   - Clean `def` statements (zero axioms) for `StrongFourExponentialsConjecture`,
     `StrongFourExponentialsFullConjecture`, and `FiveExponentialsConjecture`.
   - Proves the positive Strong-4E upgrade (`strongFourExp_implies_shifted_yPlus_or_yMinus_transcendental`)
     and the 5E reciprocal disjunction (`fiveExp_implies_yPlus_or_yMinus_or_exp_gamma_twoSqrt2`).
   - Proves honestly that **neither Strong 4E nor 5E upgrades `Transcendental ℚ yPlus ∨ Transcendental ℚ yMinus`
     to `Transcendental ℚ yPlus` alone** via any `Transcendental ℚ u` conjugate-grid mechanism:
     the Lock-1 decoy `uDecoy = log 6 / log 2` is unconditionally `> 1` and `Transcendental ℚ uDecoy`
     (`transcendental_uDecoy`), satisfies `yTowerOf uDecoy 1 = 6 ∈ ℤ`, and satisfies both Strong 4E
     and 5E on the conjugate grids by forcing `yMinusDecoy = 2^(log 2 / log 6)`, `yDoubleDecoy`,
     and `exp(γ * uDecoy)` (`γ ∈ ℚ̄ˣ`) to be transcendental (`strongFourExp_consistent_at_uDecoy`).
   - Further proves that inserting `√2` directly into `FiveExponentialsConjecture` yields
     unconditionally vacuous conclusions (`fiveExp_sqrt2_slope_vacuous`, `fiveExp_sqrt2_col_vacuous`),
     while under `StrongFourExponentialsFullConjecture` + `yPlus ∈ ℚ`, the 5th slot
     `exp(γ * 2^√2)` is transcendental for every nonzero algebraic `γ`
     (`strongFourExpFull_and_yPlus_rat_forces_fifth_slot_transcendental`).
-/

namespace PiTower.Staging.W3B1TwoSqrt2Trdeg2

open scoped Cardinal Polynomial
open IntermediateField

/-! ## Section 1: The Integer-Indexed Conjugate Tower `yTower` & Basic Identities -/

/-- The base exponent `α = 2 ^ √2`, unconditionally transcendental over `ℚ` by Gelfond–Schneider. -/
noncomputable def twoSqrt2 : ℝ :=
  (2 : ℝ) ^ Real.sqrt 2

/-- Full `ℤ`-indexed conjugate power-tower family `yTower k = 2 ^ ((2 ^ √2) ^ k)`. -/
noncomputable def yTower (k : ℤ) : ℝ :=
  (2 : ℝ) ^ (((2 : ℝ) ^ Real.sqrt 2) ^ k)

/-- Alias `yPlus = yTower 1 = 2 ^ (2 ^ √2)` matching Wave 2 (`w2_b2`). -/
noncomputable def yPlus : ℝ :=
  (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2)

/-- Alias `yMinus = yTower (-1) = 2 ^ (2 ^ (-√2))` matching Wave 2 (`w2_b2`). -/
noncomputable def yMinus : ℝ :=
  (2 : ℝ) ^ ((2 : ℝ) ^ (-Real.sqrt 2))

/-- Positivity of `2 ^ √2`. -/
theorem twoSqrt2_pos : 0 < (2 : ℝ) ^ Real.sqrt 2 :=
  Real.rpow_pos_of_pos (by norm_num) _

/-- Strict lower bound `1 < 2 ^ √2`. -/
theorem one_lt_twoSqrt2 : 1 < (2 : ℝ) ^ Real.sqrt 2 :=
  Real.one_lt_rpow (by norm_num) (Real.sqrt_pos.mpr (by norm_num))

/-- `yTower 0 = 2`. -/
theorem yTower_zero : yTower 0 = 2 := by
  unfold yTower
  rw [zpow_zero, Real.rpow_one]

/-- `yTower 1 = 2 ^ (2 ^ √2)`. -/
theorem yTower_one : yTower 1 = (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) := by
  unfold yTower
  rw [zpow_one]

/-- `yTower 1 = yPlus`. -/
theorem yTower_one_eq_yPlus : yTower 1 = yPlus :=
  yTower_one

/-- `yTower (-1) = 2 ^ (2 ^ (-√2))`. -/
theorem yTower_neg_one : yTower (-1) = (2 : ℝ) ^ ((2 : ℝ) ^ (-Real.sqrt 2)) := by
  unfold yTower
  rw [zpow_neg_one, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]

/-- `yTower (-1) = yMinus`. -/
theorem yTower_neg_one_eq_yMinus : yTower (-1) = yMinus :=
  yTower_neg_one

/-- Quartic-base exponent identity `4 ^ √2 = (2 ^ √2) ^ 2`. -/
theorem four_rpow_sqrt2_eq_sq :
    (4 : ℝ) ^ Real.sqrt 2 = ((2 : ℝ) ^ Real.sqrt 2) ^ (2 : ℕ) := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h4, ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]

/-- `yTower 2 = 2 ^ (4 ^ √2)`. -/
theorem yTower_two : yTower 2 = (2 : ℝ) ^ ((4 : ℝ) ^ Real.sqrt 2) := by
  unfold yTower
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, ← four_rpow_sqrt2_eq_sq]

/-- `yTower (-2) = 2 ^ (4 ^ (-√2))`. -/
theorem yTower_neg_two : yTower (-2) = (2 : ℝ) ^ ((4 : ℝ) ^ (-Real.sqrt 2)) := by
  unfold yTower
  have h4 : (4 : ℝ) ^ (-Real.sqrt 2) = (((2 : ℝ) ^ Real.sqrt 2) ^ (2 : ℕ))⁻¹ := by
    rw [← four_rpow_sqrt2_eq_sq, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
  rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, h4]

/-- Positivity of `yTower k` for every `k : ℤ`. -/
theorem yTower_pos (k : ℤ) : 0 < yTower k :=
  Real.rpow_pos_of_pos (by norm_num) _

/-- Strict lower bound `1 < yTower k` for every `k : ℤ`. -/
theorem one_lt_yTower (k : ℤ) : 1 < yTower k :=
  Real.one_lt_rpow (by norm_num) (zpow_pos twoSqrt2_pos k)

/-- Natural logarithm identity `log (yTower k) = (2 ^ √2) ^ k * log 2` for every `k : ℤ`. -/
theorem log_yTower (k : ℤ) :
    Real.log (yTower k) = ((2 : ℝ) ^ Real.sqrt 2) ^ k * Real.log 2 := by
  unfold yTower
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.log_exp, mul_comm]

/-- Shift-power law `(yTower k) ^ ((2 ^ √2) ^ m) = yTower (k + m)` for all `k, m : ℤ`. -/
theorem yTower_rpow_zpow (k m : ℤ) :
    (yTower k) ^ (((2 : ℝ) ^ Real.sqrt 2) ^ m) = yTower (k + m) := by
  unfold yTower
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), zpow_add₀ twoSqrt2_pos.ne' k m]

/-- Strict monotonicity of `k ↦ yTower k` on `ℤ`. -/
theorem yTower_strictMono : StrictMono yTower := by
  intro k m hkm
  unfold yTower
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
    (zpow_right_strictMono₀ one_lt_twoSqrt2 hkm)

/-- Injectivity of `yTower : ℤ → ℝ`. -/
theorem yTower_injective : Function.Injective yTower :=
  yTower_strictMono.injective

/-- `yTower 0 = 2` is algebraic over `ℚ`, hence not transcendental over `ℚ`. -/
theorem isAlgebraic_yTower_zero : IsAlgebraic ℚ (yTower 0) := by
  rw [yTower_zero]
  simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ))

/-- `yTower 0` is not transcendental over `ℚ`. -/
theorem not_transcendental_yTower_zero : ¬ Transcendental ℚ (yTower 0) :=
  fun h => h isAlgebraic_yTower_zero

/-! ## Section 2: Unconditional Infinite-Family Six Exponentials & Combinatorial Sumset Bounds -/

/-- General `zpow` `ℚ`-linear independence in `ℂ`: for any `t : ℂ` transcendental over `ℚ`,
any nonzero scalar `c : ℂ`, and any injective integer index map `s : Fin n → ℤ`, the family
`i ↦ c * t ^ (s i)` is `ℚ`-linearly independent. -/
theorem linearIndependent_mul_zpow_of_transcendental {t c : ℂ} (ht : Transcendental ℚ t)
    (hc : c ≠ 0) {n : ℕ} {s : Fin n → ℤ} (hs : Function.Injective s) :
    LinearIndependent ℚ (fun i : Fin n => c * t ^ (s i)) := by
  have ht0 : t ≠ 0 := fun h0 => ht (h0 ▸ isAlgebraic_zero)
  let B : ℕ := ∑ i : Fin n, (s i).natAbs
  have hnonneg : ∀ i : Fin n, 0 ≤ s i + (B : ℤ) := by
    intro i
    have hle : (s i).natAbs ≤ B :=
      Finset.single_le_sum (f := fun j : Fin n => (s j).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    have habs : -((s i).natAbs : ℤ) ≤ s i := neg_le_of_abs_le (by exact_mod_cast le_rfl)
    omega
  have hlt : ∀ i : Fin n, (s i + (B : ℤ)).toNat < 2 * B + 1 := by
    intro i
    have hle : (s i).natAbs ≤ B :=
      Finset.single_le_sum (f := fun j : Fin n => (s j).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    have habs : s i ≤ ((s i).natAbs : ℤ) := le_of_abs_le (by exact_mod_cast le_rfl)
    omega
  let e : Fin n → Fin (2 * B + 1) := fun i => ⟨(s i + (B : ℤ)).toNat, hlt i⟩
  have he_cast : ∀ i : Fin n, ((e i : ℕ) : ℤ) = s i + (B : ℤ) := fun i =>
    Int.toNat_of_nonneg (hnonneg i)
  have he_inj : Function.Injective e := by
    intro i j hij
    have h1 : ((e i : ℕ) : ℤ) = ((e j : ℕ) : ℤ) := by
      exact_mod_cast congrArg Fin.val hij
    rw [he_cast i, he_cast j] at h1
    exact hs (add_right_cancel h1)
  have hpow : LinearIndependent ℚ (fun i : Fin n => t ^ (e i : ℕ)) :=
    (PiTower.PiTowerTrdegTwo.linearIndependent_pow_of_transcendental ht (2 * B + 1)).comp e he_inj
  have hscale_ne : c * (t ^ (B : ℤ))⁻¹ ≠ 0 :=
    mul_ne_zero hc (inv_ne_zero (zpow_ne_zero B ht0))
  have hscaled := hpow.map' (LinearMap.mulLeft ℚ (c * (t ^ (B : ℤ))⁻¹))
    (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ hscale_ne))
  convert hscaled using 1
  funext i
  simp only [Function.comp_apply, LinearMap.mulLeft_apply]
  have hz : t ^ (e i : ℕ) = t ^ (s i) * t ^ (B : ℤ) := by
    rw [← zpow_natCast, he_cast i, zpow_add₀ ht0]
  rw [hz]
  have htb : t ^ (B : ℤ) ≠ 0 := zpow_ne_zero B ht0
  exact (calc c * (t ^ (B : ℤ))⁻¹ * (t ^ (s i) * t ^ (B : ℤ))
      = c * t ^ (s i) * (t ^ (B : ℤ))⁻¹ * t ^ (B : ℤ) := by ring
    _ = c * t ^ (s i) := inv_mul_cancel_right₀ htb _).symm

/-- Complex lift of `PiTower.transcendental_two_rpow_sqrt_two`. -/
theorem transcendental_twoSqrt2_C :
    Transcendental ℚ (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) :=
  PiTower.MoonshotFourExpAndTowerReductions.transcendental_two_rpow_sqrt_two_C

/-- Complex exponential evaluation on the `yTower` grid:
`exp (((2^√2)^a * log 2) * (2^√2)^b) = yTower (a + b)` (coerced to `ℂ`). -/
theorem cexp_yTower_grid (a b : ℤ) :
    Complex.exp (((((2 : ℝ) ^ Real.sqrt 2) ^ a * Real.log 2 : ℝ) : ℂ) *
      ((((2 : ℝ) ^ Real.sqrt 2) ^ b : ℝ) : ℂ)) =
      ((yTower (a + b) : ℝ) : ℂ) := by
  unfold yTower
  rw [← Complex.ofReal_mul, ← Complex.ofReal_exp]
  congr 1
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) (((2 : ℝ) ^ Real.sqrt 2) ^ (a + b)),
    zpow_add₀ twoSqrt2_pos.ne' a b]
  ring

/-- Commuted complex exponential evaluation on the `yTower` grid:
`exp ((2^√2)^a * ((2^√2)^b * log 2)) = yTower (a + b)` (coerced to `ℂ`). -/
theorem cexp_yTower_grid' (a b : ℤ) :
    Complex.exp (((((2 : ℝ) ^ Real.sqrt 2) ^ a : ℝ) : ℂ) *
      ((((2 : ℝ) ^ Real.sqrt 2) ^ b * Real.log 2 : ℝ) : ℂ)) =
      ((yTower (a + b) : ℝ) : ℂ) := by
  rw [mul_comm, cexp_yTower_grid b a, add_comm]

/-- **General `2 × 3` Sumset Exclusion (`Fin`-indexed form):**
For ANY injective `a : Fin 2 → ℤ` and ANY injective `b : Fin 3 → ℤ`, at least one of the six
numbers `yTower (a i + b j)` is unconditionally transcendental over `ℚ`. -/
theorem exists_transcendental_yTower_sumset_fin
    {a : Fin 2 → ℤ} {b : Fin 3 → ℤ}
    (ha : Function.Injective a) (hb : Function.Injective b) :
    ∃ (i : Fin 2) (j : Fin 3), Transcendental ℚ (yTower (a i + b j)) := by
  let x : Fin 2 → ℂ := fun i => (((((2 : ℝ) ^ Real.sqrt 2) ^ (a i) * Real.log 2 : ℝ)) : ℂ)
  let y : Fin 3 → ℂ := fun j => (((((2 : ℝ) ^ Real.sqrt 2) ^ (b j) : ℝ)) : ℂ)
  have hlog2_ne : ((Real.log 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne'
  have hx : LinearIndependent ℚ x := by
    have h1 := linearIndependent_mul_zpow_of_transcendental transcendental_twoSqrt2_C hlog2_ne ha
    convert h1 using 1
    funext i
    simp only [x, Complex.ofReal_mul, Complex.ofReal_zpow, mul_comm]
  have hy : LinearIndependent ℚ y := by
    have h1 := linearIndependent_mul_zpow_of_transcendental transcendental_twoSqrt2_C one_ne_zero hb
    convert h1 using 1
    funext j
    simp only [y, Complex.ofReal_zpow, one_mul]
  obtain ⟨i, j, htr⟩ := PiTower.SixExponentials.t1_4a x y hx hy
  refine ⟨i, j, ?_⟩
  change Transcendental ℚ (Complex.exp (x i * y j)) at htr
  rw [show x i * y j =
      ((((2 : ℝ) ^ Real.sqrt 2) ^ (a i) * Real.log 2 : ℝ) : ℂ) *
        ((((2 : ℝ) ^ Real.sqrt 2) ^ (b j) : ℝ) : ℂ) from rfl,
    cexp_yTower_grid (a i) (b j)] at htr
  exact PiTower.transcendental_real_of_ofReal htr

/-- **General `2 × 3` Sumset Exclusion (Explicit 6-Disjunct Form):**
For ANY distinct `a₁, a₂ : ℤ` and ANY pairwise distinct `b₁, b₂, b₃ : ℤ`, at least one of the six
numbers `yTower (aᵢ + bⱼ)` is unconditionally transcendental over `ℚ`. -/
theorem exists_transcendental_yTower_sumset_two_three
    {a₁ a₂ b₁ b₂ b₃ : ℤ} (ha : a₁ ≠ a₂)
    (hb₁₂ : b₁ ≠ b₂) (hb₁₃ : b₁ ≠ b₃) (hb₂₃ : b₂ ≠ b₃) :
    Transcendental ℚ (yTower (a₁ + b₁)) ∨
    Transcendental ℚ (yTower (a₁ + b₂)) ∨
    Transcendental ℚ (yTower (a₁ + b₃)) ∨
    Transcendental ℚ (yTower (a₂ + b₁)) ∨
    Transcendental ℚ (yTower (a₂ + b₂)) ∨
    Transcendental ℚ (yTower (a₂ + b₃)) := by
  have ha_inj : Function.Injective ![a₁, a₂] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hb_inj : Function.Injective ![b₁, b₂, b₃] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  obtain ⟨i, j, htr⟩ := exists_transcendental_yTower_sumset_fin ha_inj hb_inj
  fin_cases i <;> fin_cases j
  · exact Or.inl htr
  · exact Or.inr (Or.inl htr)
  · exact Or.inr (Or.inr (Or.inl htr))
  · exact Or.inr (Or.inr (Or.inr (Or.inl htr)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl htr))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr htr))))

/-- **Uniform Infinite-Family Six Exponentials Triple Theorem (`exists_transcendental_yTower_triple`):**
For EVERY nonzero integer `m : ℤ` (`m ≠ 0`), at least one of `yTower (-m)`, `yTower m`, and
`yTower (2 * m)` is unconditionally transcendental over `ℚ`.
Proof: apply `exists_transcendental_yTower_sumset_two_three` to `a = (0, -m)` and `b = (0, m, 2m)`;
the six sumset indices `{0, m, 2m, -m, 0, m}` collapse to `{0, -m, m, 2m}`, and `yTower 0 = 2 ∈ ℚ`. -/
theorem exists_transcendental_yTower_triple (m : ℤ) (hm : m ≠ 0) :
    Transcendental ℚ (yTower (-m)) ∨
    Transcendental ℚ (yTower m) ∨
    Transcendental ℚ (yTower (2 * m)) := by
  have ha : (0 : ℤ) ≠ -m := by omega
  have hb₁₂ : (0 : ℤ) ≠ m := by omega
  have hb₁₃ : (0 : ℤ) ≠ 2 * m := by omega
  have hb₂₃ : m ≠ 2 * m := by omega
  rcases exists_transcendental_yTower_sumset_two_three ha hb₁₂ hb₁₃ hb₂₃ with
    h | h | h | h | h | h
  · exfalso
    rw [zero_add] at h
    exact not_transcendental_yTower_zero h
  · rw [zero_add] at h
    exact Or.inr (Or.inl h)
  · rw [zero_add] at h
    exact Or.inr (Or.inr h)
  · rw [add_zero] at h
    exact Or.inl h
  · exfalso
    rw [neg_add_cancel] at h
    exact not_transcendental_yTower_zero h
  · rw [show -m + 2 * m = m by ring] at h
    exact Or.inr (Or.inl h)

/-- Uniform irrationality corollary for every nonzero `m : ℤ`. -/
theorem exists_irrational_yTower_triple (m : ℤ) (hm : m ≠ 0) :
    Irrational (yTower (-m)) ∨ Irrational (yTower m) ∨ Irrational (yTower (2 * m)) := by
  rcases exists_transcendental_yTower_triple m hm with h | h | h
  · exact Or.inl h.irrational
  · exact Or.inr (Or.inl h.irrational)
  · exact Or.inr (Or.inr h.irrational)

/-- **Combinatorial Shift-`d` Exclusion (`exists_transcendental_yTower_shift_triple`):**
For every nonzero shift `d : ℤ` (`d ≠ 0`) and any three pairwise distinct integers `b₁, b₂, b₃ : ℤ`,
at least one of the six values `yTower bⱼ`, `yTower (bⱼ + d)` (`j = 1, 2, 3`) is transcendental over `ℚ`. -/
theorem exists_transcendental_yTower_shift_triple
    {d b₁ b₂ b₃ : ℤ} (hd : d ≠ 0)
    (hb₁₂ : b₁ ≠ b₂) (hb₁₃ : b₁ ≠ b₃) (hb₂₃ : b₂ ≠ b₃) :
    Transcendental ℚ (yTower b₁) ∨
    Transcendental ℚ (yTower b₂) ∨
    Transcendental ℚ (yTower b₃) ∨
    Transcendental ℚ (yTower (b₁ + d)) ∨
    Transcendental ℚ (yTower (b₂ + d)) ∨
    Transcendental ℚ (yTower (b₃ + d)) := by
  have h := exists_transcendental_yTower_sumset_two_three (a₁ := 0) (a₂ := d)
    (by omega) hb₁₂ hb₁₃ hb₂₃
  simpa only [zero_add, add_comm d] using h

/-- **Negated-Algebraic Shift-`d` Bound (`not_all_algebraic_yTower_shift_triple`):**
For every `d : ℤ` (`d ≠ 0`), NO three distinct integers `b₁, b₂, b₃ : ℤ` can have all six values
`yTower b₁, yTower b₂, yTower b₃, yTower (b₁ + d), yTower (b₂ + d), yTower (b₃ + d)` algebraic over `ℚ`. -/
theorem not_all_algebraic_yTower_shift_triple
    {d b₁ b₂ b₃ : ℤ} (hd : d ≠ 0)
    (hb₁₂ : b₁ ≠ b₂) (hb₁₃ : b₁ ≠ b₃) (hb₂₃ : b₂ ≠ b₃) :
    ¬ (IsAlgebraic ℚ (yTower b₁) ∧ IsAlgebraic ℚ (yTower b₂) ∧ IsAlgebraic ℚ (yTower b₃) ∧
      IsAlgebraic ℚ (yTower (b₁ + d)) ∧ IsAlgebraic ℚ (yTower (b₂ + d)) ∧
      IsAlgebraic ℚ (yTower (b₃ + d))) := by
  rintro ⟨h1, h2, h3, h4, h5, h6⟩
  rcases exists_transcendental_yTower_shift_triple hd hb₁₂ hb₁₃ hb₂₃ with
    ht | ht | ht | ht | ht | ht
  · exact ht h1
  · exact ht h2
  · exact ht h3
  · exact ht h4
  · exact ht h5
  · exact ht h6

/-- **Finset Difference-Multiplicity Bound (`card_algebraic_yTower_shift_le_two`):**
For every nonzero shift `d : ℤ` (`d ≠ 0`), any finite set `A : Finset ℤ` of indices satisfying
`∀ b ∈ A, IsAlgebraic ℚ (yTower b) ∧ IsAlgebraic ℚ (yTower (b + d))` has cardinality `A.card ≤ 2`. -/
theorem card_algebraic_yTower_shift_le_two
    {d : ℤ} (hd : d ≠ 0) (A : Finset ℤ)
    (halg : ∀ b ∈ A, IsAlgebraic ℚ (yTower b) ∧ IsAlgebraic ℚ (yTower (b + d))) :
    A.card ≤ 2 := by
  by_contra hgt
  have h2 : 2 < A.card := by omega
  obtain ⟨b₁, hb₁, b₂, hb₂, hb₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
  have hcard_erase : 0 < (A.erase b₂ |>.erase b₁).card := by
    have he2 : (A.erase b₂).card = A.card - 1 := Finset.card_erase_of_mem hb₂
    have hb₁_mem : b₁ ∈ A.erase b₂ := Finset.mem_erase.mpr ⟨hb₁₂, hb₁⟩
    have he1 : ((A.erase b₂).erase b₁).card = (A.erase b₂).card - 1 :=
      Finset.card_erase_of_mem hb₁_mem
    omega
  obtain ⟨b₃, hb₃_mem⟩ := Finset.card_pos.mp hcard_erase
  have hb₃₁ : b₃ ≠ b₁ := (Finset.mem_erase.mp hb₃_mem).1
  have hb₃₂ : b₃ ≠ b₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hb₃_mem).2).1
  have hb₃ : b₃ ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb₃_mem)
  exact not_all_algebraic_yTower_shift_triple hd hb₁₂ hb₃₁.symm hb₃₂.symm
    ⟨(halg b₁ hb₁).1, (halg b₂ hb₂).1, (halg b₃ hb₃).1,
      (halg b₁ hb₁).2, (halg b₂ hb₂).2, (halg b₃ hb₃).2⟩

/-- **Uniform 4-Term Arithmetic Progression Theorem (`exists_transcendental_yTower_ap4`):**
For EVERY starting index `k : ℤ` and EVERY nonzero common difference `d : ℤ` (`d ≠ 0`),
at least one of `yTower k`, `yTower (k + d)`, `yTower (k + 2 * d)`, `yTower (k + 3 * d)` is
unconditionally transcendental over `ℚ` (via `{0, d} + {k, k + d, k + 2d}`). -/
theorem exists_transcendental_yTower_ap4 (k d : ℤ) (hd : d ≠ 0) :
    Transcendental ℚ (yTower k) ∨
    Transcendental ℚ (yTower (k + d)) ∨
    Transcendental ℚ (yTower (k + 2 * d)) ∨
    Transcendental ℚ (yTower (k + 3 * d)) := by
  have hb₁₂ : k ≠ k + d := by omega
  have hb₁₃ : k ≠ k + 2 * d := by omega
  have hb₂₃ : k + d ≠ k + 2 * d := by omega
  rcases exists_transcendental_yTower_shift_triple hd hb₁₂ hb₁₃ hb₂₃ with
    h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl h)
  · rw [show k + d + d = k + 2 * d by ring] at h
    exact Or.inr (Or.inr (Or.inl h))
  · rw [show k + 2 * d + d = k + 3 * d by ring] at h
    exact Or.inr (Or.inr (Or.inr h))

/-- **Four Consecutive Integers Exclusion (`exists_transcendental_yTower_four_consecutive`):**
For EVERY integer `k : ℤ`, at least one of the four consecutive tower values
`yTower k`, `yTower (k + 1)`, `yTower (k + 2)`, `yTower (k + 3)` is transcendental over `ℚ`. -/
theorem exists_transcendental_yTower_four_consecutive (k : ℤ) :
    Transcendental ℚ (yTower k) ∨
    Transcendental ℚ (yTower (k + 1)) ∨
    Transcendental ℚ (yTower (k + 2)) ∨
    Transcendental ℚ (yTower (k + 3)) := by
  simpa using exists_transcendental_yTower_ap4 k 1 one_ne_zero

/-- Negated-algebraic form: NO four consecutive integers `k, k+1, k+2, k+3` can all have
algebraic `yTower` values over `ℚ`. -/
theorem not_all_algebraic_yTower_four_consecutive (k : ℤ) :
    ¬ (IsAlgebraic ℚ (yTower k) ∧ IsAlgebraic ℚ (yTower (k + 1)) ∧
      IsAlgebraic ℚ (yTower (k + 2)) ∧ IsAlgebraic ℚ (yTower (k + 3))) := by
  rintro ⟨h0, h1, h2, h3⟩
  rcases exists_transcendental_yTower_four_consecutive k with ht | ht | ht | ht
  · exact ht h0
  · exact ht h1
  · exact ht h2
  · exact ht h3

/-- **Zero-in-Window 3-Term Collapse (`{d, 2d, 3d}`):**
For every `d : ℤ` (`d ≠ 0`), taking `k = 0` in `exists_transcendental_yTower_ap4` eliminates
`yTower 0 = 2 ∈ ℚ`, so at least one of `yTower d`, `yTower (2 * d)`, `yTower (3 * d)` is
transcendental over `ℚ`. -/
theorem exists_transcendental_yTower_ap3_from_zero (d : ℤ) (hd : d ≠ 0) :
    Transcendental ℚ (yTower d) ∨
    Transcendental ℚ (yTower (2 * d)) ∨
    Transcendental ℚ (yTower (3 * d)) := by
  rcases exists_transcendental_yTower_ap4 0 d hd with h | h | h | h
  · exact absurd h not_transcendental_yTower_zero
  · rw [zero_add] at h; exact Or.inl h
  · rw [zero_add] at h; exact Or.inr (Or.inl h)
  · rw [zero_add] at h; exact Or.inr (Or.inr h)

/-- Concrete positive 3-consecutive window (`k = 0`): at least one of `yTower 1`, `yTower 2`,
`yTower 3` is unconditionally transcendental over `ℚ`. -/
theorem exists_transcendental_yTower_one_two_three :
    Transcendental ℚ (yTower 1) ∨
    Transcendental ℚ (yTower 2) ∨
    Transcendental ℚ (yTower 3) := by
  simpa using exists_transcendental_yTower_ap3_from_zero 1 one_ne_zero

/-- Concrete negative 3-consecutive window (`k = -3`, `d = -1`): at least one of
`yTower (-1)`, `yTower (-2)`, `yTower (-3)` is unconditionally transcendental over `ℚ`. -/
theorem exists_transcendental_yTower_neg_one_two_three :
    Transcendental ℚ (yTower (-1)) ∨
    Transcendental ℚ (yTower (-2)) ∨
    Transcendental ℚ (yTower (-3)) := by
  simpa using exists_transcendental_yTower_ap3_from_zero (-1) (by omega)

/-! ## Section 3: Unconditional Waldschmidt / Gel'fond `trdeg ≥ 2` Theorems on `yTower` -/

/-- Helper: integer powers of an element algebraic over a field extension `F` remain algebraic over `F`. -/
private theorem isAlgebraic_zpow_over {F : Type*} [Field F] [Algebra F ℂ]
    {z : ℂ} (hz : IsAlgebraic F z) (k : ℤ) :
    IsAlgebraic F (z ^ k) := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast]
    exact hz.pow n
  · rw [zpow_neg, zpow_natCast]
    exact (hz.pow n).inv

/-- **General `4 × 3` Sumset `trdeg ≥ 2` Engine (`yTower_sumset_four_three_not_all_algebraic_over`):**
Applying `PiTower.PiTowerTrdegTwo.ga_gm_trdeg_two_four_three` unconditionally to
`x i = (2^√2)^(a i)` and `y j = (2^√2)^(b j) * log 2`: for ANY injective `a : Fin 4 → ℤ`,
ANY injective `b : Fin 3 → ℤ`, and ANY complex number `θ : ℂ`, `2 ^ √2` and the twelve values
`yTower (a i + b j)` cannot all be algebraic over `ℚ⟮θ⟯`. -/
theorem yTower_sumset_four_three_not_all_algebraic_over
    {a : Fin 4 → ℤ} {b : Fin 3 → ℤ}
    (ha : Function.Injective a) (hb : Function.Injective b) (θ : ℂ) :
    ¬ (IsAlgebraic ℚ⟮θ⟯ (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) ∧
      ∀ (i : Fin 4) (j : Fin 3), IsAlgebraic ℚ⟮θ⟯ ((yTower (a i + b j) : ℝ) : ℂ)) := by
  rintro ⟨hα, hY⟩
  let x : Fin 4 → ℂ := fun i => (((((2 : ℝ) ^ Real.sqrt 2) ^ (a i) : ℝ)) : ℂ)
  let y : Fin 3 → ℂ := fun j => (((((2 : ℝ) ^ Real.sqrt 2) ^ (b j) * Real.log 2 : ℝ)) : ℂ)
  have hlog2_ne : ((Real.log 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne'
  have hx : LinearIndependent ℚ x := by
    have h1 := linearIndependent_mul_zpow_of_transcendental transcendental_twoSqrt2_C one_ne_zero ha
    convert h1 using 1
    funext i
    simp only [x, Complex.ofReal_zpow, one_mul]
  have hy : LinearIndependent ℚ y := by
    have h1 := linearIndependent_mul_zpow_of_transcendental transcendental_twoSqrt2_C hlog2_ne hb
    convert h1 using 1
    funext j
    simp only [y, Complex.ofReal_mul, Complex.ofReal_zpow, mul_comm]
  refine PiTower.PiTowerTrdegTwo.ga_gm_trdeg_two_four_three hx hy θ ⟨fun i => ?_, fun i j => ?_⟩
  · dsimp only [x]
    rw [Complex.ofReal_zpow]
    exact isAlgebraic_zpow_over hα (a i)
  · dsimp only [x, y]
    rw [cexp_yTower_grid' (a i) (b j)]
    exact hY i j

/-- Specializing `θ = 2 ^ √2` in `yTower_sumset_four_three_not_all_algebraic_over`:
for ANY injective `a : Fin 4 → ℤ` and ANY injective `b : Fin 3 → ℤ`, at least one of the
sumset values `yTower (a i + b j)` is algebraically independent of `2 ^ √2` over `ℚ`. -/
theorem exists_algIndep_twoSqrt2_yTower_sumset
    {a : Fin 4 → ℤ} {b : Fin 3 → ℤ}
    (ha : Function.Injective a) (hb : Function.Injective b) :
    ∃ (i : Fin 4) (j : Fin 3),
      AlgebraicIndependent ℚ ![(2 : ℝ) ^ Real.sqrt 2, yTower (a i + b j)] := by
  let θ : ℂ := (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ)
  have hθ_alg : IsAlgebraic ℚ⟮θ⟯ θ := PiTower.CoupledPiTowerTrdegTwo.isAlgebraic_gen θ
  by_contra hcon
  push Not at hcon
  refine yTower_sumset_four_three_not_all_algebraic_over ha hb θ ⟨hθ_alg, fun i j => ?_⟩
  by_contra htr
  exact hcon i j
    (PiTower.CoupledPiTowerTrdegTwo.algebraicIndependent_real_pair transcendental_twoSqrt2_C htr)

/-- **Uniform 6-Term Progression `trdeg ≥ 2` (`exists_algIndep_twoSqrt2_yTower_ap6`):**
For EVERY starting index `k : ℤ` and EVERY nonzero step `d : ℤ` (`d ≠ 0`), at least one of the
six progression values `yTower (k + m * d)` (`m ∈ {0, 1, 2, 3, 4, 5}`) is algebraically
independent of `2 ^ √2` over `ℚ`. -/
theorem exists_algIndep_twoSqrt2_yTower_ap6 (k d : ℤ) (hd : d ≠ 0) :
    ∃ m ∈ Finset.range 6,
      AlgebraicIndependent ℚ ![(2 : ℝ) ^ Real.sqrt 2, yTower (k + (m : ℤ) * d)] := by
  let a : Fin 4 → ℤ := fun i => (i : ℤ) * d
  let b : Fin 3 → ℤ := fun j => k + (j : ℤ) * d
  have ha : Function.Injective a := by
    intro i₁ i₂ h
    dsimp only [a] at h
    have h1 : (i₁ : ℤ) = (i₂ : ℤ) := mul_right_cancel₀ hd h
    exact Fin.ext (by exact_mod_cast h1)
  have hb : Function.Injective b := by
    intro j₁ j₂ h
    dsimp only [b] at h
    have h1 : (j₁ : ℤ) = (j₂ : ℤ) := mul_right_cancel₀ hd (add_left_cancel h)
    exact Fin.ext (by exact_mod_cast h1)
  obtain ⟨i, j, hind⟩ := exists_algIndep_twoSqrt2_yTower_sumset ha hb
  refine ⟨(i : ℕ) + (j : ℕ), ?_, ?_⟩
  · rw [Finset.mem_range]
    have hi := i.isLt
    have hj := j.isLt
    omega
  · have hidx : a i + b j = k + (((i : ℕ) + (j : ℕ) : ℕ) : ℤ) * d := by
      dsimp only [a, b]
      push_cast
      ring
    rwa [← hidx]

/-- `2 ^ √2` and `(2 : ℝ)` are NOT algebraically independent over `ℚ` (since `2 ∈ ℚ`), so the
`0`-index slot `yTower 0 = 2` is automatically excluded from any `AlgebraicIndependent` witness. -/
private theorem not_algIndep_twoSqrt2_yTower_zero :
    ¬ AlgebraicIndependent ℚ ![(2 : ℝ) ^ Real.sqrt 2, yTower 0] := by
  intro hind
  exact not_transcendental_yTower_zero (hind.transcendental 1)

/-- **Uniform Zero-Collapsed 5-Element `trdeg ≥ 2` (`exists_algIndep_twoSqrt2_yTower_five_scaled`):**
For EVERY nonzero `d : ℤ` (`d ≠ 0`), setting `k = -d` in `exists_algIndep_twoSqrt2_yTower_ap6`
produces indices `{-d, 0, d, 2d, 3d, 4d}`; since `yTower 0 = 2 ∈ ℚ` cannot be algebraically
independent of `2 ^ √2`, at least one of the **FIVE** values
`yTower (-d), yTower d, yTower (2 * d), yTower (3 * d), yTower (4 * d)` is unconditionally
algebraically independent of `2 ^ √2` over `ℚ`! -/
theorem exists_algIndep_twoSqrt2_yTower_five_scaled (d : ℤ) (hd : d ≠ 0) :
    ∃ s ∈ ({-d, d, 2 * d, 3 * d, 4 * d} : Finset ℤ),
      AlgebraicIndependent ℚ ![(2 : ℝ) ^ Real.sqrt 2, yTower s] := by
  obtain ⟨m, hm, hind⟩ := exists_algIndep_twoSqrt2_yTower_ap6 (-d) d hd
  rw [Finset.mem_range] at hm
  interval_cases m
  · refine ⟨-d, by simp, ?_⟩
    simpa using hind
  · exfalso
    have h0 : -d + ((1 : ℕ) : ℤ) * d = 0 := by ring
    rw [h0] at hind
    exact not_algIndep_twoSqrt2_yTower_zero hind
  · refine ⟨d, by simp, ?_⟩
    have heq : -d + ((2 : ℕ) : ℤ) * d = d := by ring
    rwa [heq] at hind
  · refine ⟨2 * d, by simp, ?_⟩
    have heq : -d + ((3 : ℕ) : ℤ) * d = 2 * d := by ring
    rwa [heq] at hind
  · refine ⟨3 * d, by simp, ?_⟩
    have heq : -d + ((4 : ℕ) : ℤ) * d = 3 * d := by ring
    rwa [heq] at hind
  · refine ⟨4 * d, by simp, ?_⟩
    have heq : -d + ((5 : ℕ) : ℤ) * d = 4 * d := by ring
    rwa [heq] at hind

/-- **Sharp 5-Element `yTower` Algebraic-Independence Theorem (`{-1, 1, 2, 3, 4}`):**
At least one of the FIVE numbers `yTower (-1), yTower 1, yTower 2, yTower 3, yTower 4` is
unconditionally algebraically independent of `2 ^ √2` over `ℚ`. -/
theorem yTower_five_exists_algIndep_twoSqrt2 :
    ∃ k ∈ ({-1, 1, 2, 3, 4} : Finset ℤ),
      AlgebraicIndependent ℚ ![(2 : ℝ) ^ Real.sqrt 2, yTower k] := by
  simpa using exists_algIndep_twoSqrt2_yTower_five_scaled 1 one_ne_zero

/-- Explicit 5-fold algebraic-independence disjunction on `{-1, 1, 2, 3, 4}`. -/
theorem yTower_five_algIndep_disjunction :
    AlgebraicIndependent ℚ ![(2 : ℝ) ^ Real.sqrt 2, yTower (-1)] ∨
    AlgebraicIndependent ℚ ![(2 : ℝ) ^ Real.sqrt 2, yTower 1] ∨
    AlgebraicIndependent ℚ ![(2 : ℝ) ^ Real.sqrt 2, yTower 2] ∨
    AlgebraicIndependent ℚ ![(2 : ℝ) ^ Real.sqrt 2, yTower 3] ∨
    AlgebraicIndependent ℚ ![(2 : ℝ) ^ Real.sqrt 2, yTower 4] := by
  obtain ⟨k, hk, hind⟩ := yTower_five_exists_algIndep_twoSqrt2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl hind
  · exact Or.inr (Or.inl hind)
  · exact Or.inr (Or.inr (Or.inl hind))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hind)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hind)))

/-- Symmetric 5-element window `{-2, -1, 1, 2, 3}` (`k = -2`, `d = 1` in `ap6`):
at least one of `yTower (-2), yTower (-1), yTower 1, yTower 2, yTower 3` is algebraically
independent of `2 ^ √2` over `ℚ`. -/
theorem yTower_sym_five_exists_algIndep_twoSqrt2 :
    ∃ k ∈ ({-2, -1, 1, 2, 3} : Finset ℤ),
      AlgebraicIndependent ℚ ![(2 : ℝ) ^ Real.sqrt 2, yTower k] := by
  obtain ⟨m, hm, hind⟩ := exists_algIndep_twoSqrt2_yTower_ap6 (-2) 1 one_ne_zero
  rw [Finset.mem_range] at hm
  interval_cases m
  · exact ⟨-2, by simp, by simpa using hind⟩
  · exact ⟨-1, by simp, by simpa using hind⟩
  · exfalso
    exact not_algIndep_twoSqrt2_yTower_zero (by simpa using hind)
  · exact ⟨1, by simp, by simpa using hind⟩
  · exact ⟨2, by simp, by simpa using hind⟩
  · exact ⟨3, by simp, by simpa using hind⟩

/-- Positive 5-element window `{1, 2, 3, 4, 5}` (`k = 0`, `d = 1` in `ap6`):
at least one of `yTower 1, yTower 2, yTower 3, yTower 4, yTower 5` is algebraically
independent of `2 ^ √2` over `ℚ`. -/
theorem yTower_pos_five_exists_algIndep_twoSqrt2 :
    ∃ k ∈ ({1, 2, 3, 4, 5} : Finset ℤ),
      AlgebraicIndependent ℚ ![(2 : ℝ) ^ Real.sqrt 2, yTower k] := by
  obtain ⟨m, hm, hind⟩ := exists_algIndep_twoSqrt2_yTower_ap6 0 1 one_ne_zero
  rw [Finset.mem_range] at hm
  interval_cases m
  · exfalso
    exact not_algIndep_twoSqrt2_yTower_zero (by simpa using hind)
  · exact ⟨1, by simp, by simpa using hind⟩
  · exact ⟨2, by simp, by simpa using hind⟩
  · exact ⟨3, by simp, by simpa using hind⟩
  · exact ⟨4, by simp, by simpa using hind⟩
  · exact ⟨5, by simp, by simpa using hind⟩

/-- The 6-element generating set `{2^√2, yTower (-1), yTower 1, yTower 2, yTower 3, yTower 4}`. -/
noncomputable def yTowerFiveWithBase : Set ℝ :=
  {(2 : ℝ) ^ Real.sqrt 2, yTower (-1), yTower 1, yTower 2, yTower 3, yTower 4}

/-- **Unconditional `trdeg ≥ 2` (Subalgebra Form) on `yTowerFiveWithBase`:**
`2 ≤ trdeg_ℚ ℚ[2^√2, yTower (-1), yTower 1, yTower 2, yTower 3, yTower 4]`. -/
theorem two_le_trdeg_yTowerFiveWithBase :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (Algebra.adjoin ℚ yTowerFiveWithBase) := by
  obtain ⟨k, hk, hind⟩ := yTower_five_exists_algIndep_twoSqrt2
  have h0 : (2 : ℝ) ^ Real.sqrt 2 ∈ yTowerFiveWithBase := by simp [yTowerFiveWithBase]
  have h1 : yTower k ∈ yTowerFiveWithBase := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp [yTowerFiveWithBase]
  exact PiTower.PiTowerTrdegTwo.two_le_trdeg_adjoin_of_pair h0 h1 hind

/-- **Unconditional `trdeg ≥ 2` (Field Form) on `yTowerFiveWithBase`:**
`2 ≤ trdeg_ℚ ℚ(2^√2, yTower (-1), yTower 1, yTower 2, yTower 3, yTower 4)`. -/
theorem two_le_trdeg_field_yTowerFiveWithBase :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ yTowerFiveWithBase) := by
  obtain ⟨k, hk, hind⟩ := yTower_five_exists_algIndep_twoSqrt2
  have h0 : (2 : ℝ) ^ Real.sqrt 2 ∈ yTowerFiveWithBase := by simp [yTowerFiveWithBase]
  have h1 : yTower k ∈ yTowerFiveWithBase := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp [yTowerFiveWithBase]
  exact PiTower.PiTowerTrdegTwo.two_le_trdeg_field_adjoin_of_pair h0 h1 hind

/-- **Unconditional `trdeg ≥ 2` for the Full `yTower` Family with Base `2 ^ √2`:**
`2 ≤ trdeg_ℚ ℚ(2^√2, {yTower k | k ∈ ℤ})`. -/
theorem two_le_trdeg_field_twoSqrt2_and_yTower_range :
    (2 : Cardinal) ≤
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ (insert ((2 : ℝ) ^ Real.sqrt 2) (Set.range yTower))) := by
  obtain ⟨k, _, hind⟩ := yTower_five_exists_algIndep_twoSqrt2
  exact PiTower.PiTowerTrdegTwo.two_le_trdeg_field_adjoin_of_pair
    (Set.mem_insert _ _) (Set.mem_insert_of_mem _ ⟨k, rfl⟩) hind

/-- The **pure** 5-element `yTower` set `{yTower (-1), yTower 1, yTower 2, yTower 3, yTower 4}`
(containing NO `2^√2` and NO `log 2`). -/
noncomputable def yTowerPureFiveSet : Set ℝ :=
  {yTower (-1), yTower 1, yTower 2, yTower 3, yTower 4}

/-- **Unconditional Pure-`yTower` vs. Wave-2 Triple Dichotomy
(`yTower_pure_five_trdeg_two_or_triple_algIndep_base`):**
Combining Six Exponentials (`exists_transcendental_yTower_triple 1`) with `PiTowerTrdegTwo` at
arbitrary `θ := v`, EITHER:
1. One of the **three** Wave-2 values `yTower (-1), yTower 1, yTower 2` is ALREADY algebraically
   independent of `2 ^ √2` over `ℚ` (giving `2 ≤ trdeg_ℚ ℚ(2^√2, y_{-1}, y_1, y_2)`), OR
2. Two elements of the **pure** 5-element set `{yTower (-1), yTower 1, yTower 2, yTower 3, yTower 4}`
   are algebraically independent over `ℚ`, so the pure `yTower` subfield
   `ℚ(yTower (-1), yTower 1, yTower 2, yTower 3, yTower 4)` (without `2 ^ √2`) satisfies
   `2 ≤ trdeg_ℚ ℚ(y_{-1}, y_1, y_2, y_3, y_4)`! -/
theorem yTower_pure_five_trdeg_two_or_triple_algIndep_base :
    (∃ k ∈ ({-1, 1, 2} : Finset ℤ),
      AlgebraicIndependent ℚ ![(2 : ℝ) ^ Real.sqrt 2, yTower k]) ∨
    ((2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ yTowerPureFiveSet) ∧
      ∃ j ∈ ({-1, 1, 2} : Finset ℤ), ∃ k ∈ ({-1, 1, 2, 3, 4} : Finset ℤ),
        AlgebraicIndependent ℚ ![yTower j, yTower k]) := by
  have hex3 : ∃ j ∈ ({-1, 1, 2} : Finset ℤ), Transcendental ℚ (yTower j) := by
    rcases exists_transcendental_yTower_triple 1 one_ne_zero with h | h | h
    · exact ⟨-1, by simp, h⟩
    · exact ⟨1, by simp, h⟩
    · exact ⟨2, by simp, by simpa using h⟩
  obtain ⟨j, hj, htr_j⟩ := hex3
  have htr_jC : Transcendental ℚ ((yTower j : ℝ) : ℂ) :=
    (transcendental_algebraMap_iff (R := ℚ) (S := ℝ) (A := ℂ) (algebraMap ℝ ℂ).injective).mpr htr_j
  let θ : ℂ := ((yTower j : ℝ) : ℂ)
  by_cases hα_alg : IsAlgebraic ℚ⟮θ⟯ (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ)
  · -- `2^√2` is algebraic over `ℚ(yTower j)`: feed `θ = yTower j` directly into `ga_gm_trdeg_two_four_three`!
    right
    let a : Fin 4 → ℤ := ![-1, 0, 1, 2]
    let b : Fin 3 → ℤ := ![0, 1, 2]
    have ha : Function.Injective a := by intro i₁ i₂ h; fin_cases i₁ <;> fin_cases i₂ <;> simp_all [a]
    have hb : Function.Injective b := by intro j₁ j₂ h; fin_cases j₁ <;> fin_cases j₂ <;> simp_all [b]
    have hnot := yTower_sumset_four_three_not_all_algebraic_over ha hb θ
    have hex5 : ∃ k ∈ ({-1, 1, 2, 3, 4} : Finset ℤ),
        Transcendental ℚ⟮θ⟯ ((yTower k : ℝ) : ℂ) := by
      by_contra hcon
      push Not at hcon
      refine hnot ⟨hα_alg, fun i₁ j₁ => ?_⟩
      have h0_alg : IsAlgebraic ℚ⟮θ⟯ ((yTower 0 : ℝ) : ℂ) := by
        rw [yTower_zero]
        exact PiTower.CoupledPiTowerTrdegTwo.isAlgebraic_ofReal_natCast θ 2
      have hmem_alg : ∀ k : ℤ, k ∈ ({-1, 1, 2, 3, 4} : Finset ℤ) →
          IsAlgebraic ℚ⟮θ⟯ ((yTower k : ℝ) : ℂ) := fun k hk => not_not.mp (hcon k hk)
      have hij : a i₁ + b j₁ ∈ ({0, -1, 1, 2, 3, 4} : Finset ℤ) := by
        revert i₁ j₁; decide
      simp only [Finset.mem_insert, Finset.mem_singleton] at hij
      rcases hij with h | h | h | h | h | h
      · rw [h]; exact h0_alg
      · rw [h]; exact hmem_alg (-1) (by decide)
      · rw [h]; exact hmem_alg 1 (by decide)
      · rw [h]; exact hmem_alg 2 (by decide)
      · rw [h]; exact hmem_alg 3 (by decide)
      · rw [h]; exact hmem_alg 4 (by decide)
    obtain ⟨k, hk, htr_k⟩ := hex5
    have hind_jk : AlgebraicIndependent ℚ ![yTower j, yTower k] :=
      PiTower.CoupledPiTowerTrdegTwo.algebraicIndependent_real_pair htr_jC htr_k
    have hj_mem : yTower j ∈ yTowerPureFiveSet := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;> simp [yTowerPureFiveSet]
    have hk_mem : yTower k ∈ yTowerPureFiveSet := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp [yTowerPureFiveSet]
    exact ⟨PiTower.PiTowerTrdegTwo.two_le_trdeg_field_adjoin_of_pair hj_mem hk_mem hind_jk,
      j, hj, k, hk, hind_jk⟩
  · -- `2^√2` is transcendental over `ℚ(yTower j)`: `![yTower j, 2^√2]` (hence swapped) is alg-indep!
    left
    have hind_jα : AlgebraicIndependent ℚ ![yTower j, (2 : ℝ) ^ Real.sqrt 2] :=
      PiTower.CoupledPiTowerTrdegTwo.algebraicIndependent_real_pair htr_jC hα_alg
    have hswap := hind_jα.comp (Equiv.swap (0 : Fin 2) 1) (Equiv.injective _)
    refine ⟨j, hj, ?_⟩
    convert hswap using 1
    funext i
    fin_cases i <;> rfl

/-- **Coupled `3 × 2` Engine (`CoupledPiTowerTrdegTwo`) on the Wave-2 Triple `{y_{-1}, y_1, y_2}`:**
Using derivatives (`ga2_gm2_trdeg_two_three_two` on `x = ((2^√2)⁻¹, 1, 2^√2)` and
`y = (log 2, 2^√2 * log 2)`), for NO complex `θ : ℂ` are `2 ^ √2`, `log 2`, `yTower (-1)`,
`yTower 1`, and `yTower 2` all algebraic over `ℚ⟮θ⟯`. -/
theorem coupled_yTower_triple_not_all_algebraic_over (θ : ℂ) :
    ¬ (IsAlgebraic ℚ⟮θ⟯ (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) ∧
      IsAlgebraic ℚ⟮θ⟯ ((Real.log 2 : ℝ) : ℂ) ∧
      IsAlgebraic ℚ⟮θ⟯ ((yTower (-1) : ℝ) : ℂ) ∧
      IsAlgebraic ℚ⟮θ⟯ ((yTower 1 : ℝ) : ℂ) ∧
      IsAlgebraic ℚ⟮θ⟯ ((yTower 2 : ℝ) : ℂ)) := by
  rintro ⟨hα, hlog, hm1, hp1, hp2⟩
  let a : Fin 3 → ℤ := ![-1, 0, 1]
  let b : Fin 2 → ℤ := ![0, 1]
  have ha : Function.Injective a := by intro i₁ i₂ h; fin_cases i₁ <;> fin_cases i₂ <;> simp_all [a]
  have hb : Function.Injective b := by intro j₁ j₂ h; fin_cases j₁ <;> fin_cases j₂ <;> simp_all [b]
  let x : Fin 3 → ℂ := fun i => (((((2 : ℝ) ^ Real.sqrt 2) ^ (a i) : ℝ)) : ℂ)
  let y : Fin 2 → ℂ := fun j => (((((2 : ℝ) ^ Real.sqrt 2) ^ (b j) * Real.log 2 : ℝ)) : ℂ)
  have hlog2_ne : ((Real.log 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne'
  have hx : LinearIndependent ℚ x := by
    have h1 := linearIndependent_mul_zpow_of_transcendental transcendental_twoSqrt2_C one_ne_zero ha
    convert h1 using 1; funext i; simp only [x, Complex.ofReal_zpow, one_mul]
  have hy : LinearIndependent ℚ y := by
    have h1 := linearIndependent_mul_zpow_of_transcendental transcendental_twoSqrt2_C hlog2_ne hb
    convert h1 using 1; funext j; simp only [y, Complex.ofReal_mul, Complex.ofReal_zpow, mul_comm]
  have h0_alg : IsAlgebraic ℚ⟮θ⟯ ((yTower 0 : ℝ) : ℂ) := by
    rw [yTower_zero]
    exact PiTower.CoupledPiTowerTrdegTwo.isAlgebraic_ofReal_natCast θ 2
  refine PiTower.CoupledPiTowerTrdegTwo.ga2_gm2_trdeg_two_three_two hx hy θ
    ⟨fun i => ?_, fun j => ?_, fun i j => ?_⟩
  · dsimp only [x]; rw [Complex.ofReal_zpow]; exact isAlgebraic_zpow_over hα (a i)
  · dsimp only [y]; rw [Complex.ofReal_mul, Complex.ofReal_zpow]
    exact (isAlgebraic_zpow_over hα (b j)).mul hlog
  · dsimp only [x, y]
    rw [cexp_yTower_grid' (a i) (b j)]
    have hij : a i + b j ∈ ({-1, 0, 1, 2} : Finset ℤ) := by
      revert i j; decide
    simp only [Finset.mem_insert, Finset.mem_singleton] at hij
    rcases hij with h | h | h | h
    · rw [h]; exact hm1
    · rw [h]; exact h0_alg
    · rw [h]; exact hp1
    · rw [h]; exact hp2

/-- Coupled `trdeg ≥ 2` corollary on the 5-element set `{2^√2, log 2, yTower (-1), yTower 1, yTower 2}`:
at least one of `{log 2, yTower (-1), yTower 1, yTower 2}` is algebraically independent of `2 ^ √2`,
and `2 ≤ trdeg_ℚ ℚ(2^√2, log 2, yTower (-1), yTower 1, yTower 2)`. -/
theorem two_le_trdeg_field_coupled_yTower_triple :
    (∃ u ∈ ({Real.log 2, yTower (-1), yTower 1, yTower 2} : Finset ℝ),
      AlgebraicIndependent ℚ ![(2 : ℝ) ^ Real.sqrt 2, u]) ∧
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({(2 : ℝ) ^ Real.sqrt 2, Real.log 2, yTower (-1), yTower 1, yTower 2} : Set ℝ)) := by
  let θ : ℂ := (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ)
  have hnot : ¬ ∀ u ∈ ({Real.log 2, yTower (-1), yTower 1, yTower 2} : Finset ℝ),
      IsAlgebraic ℚ⟮θ⟯ ((u : ℝ) : ℂ) := by
    intro hall
    exact coupled_yTower_triple_not_all_algebraic_over θ
      ⟨PiTower.CoupledPiTowerTrdegTwo.isAlgebraic_gen θ,
        hall (Real.log 2) (by simp),
        hall (yTower (-1)) (by simp),
        hall (yTower 1) (by simp),
        hall (yTower 2) (by simp)⟩
  have hex := PiTower.CoupledPiTowerTrdegTwo.exists_algebraicIndependent_of_not_forall
    transcendental_twoSqrt2_C hnot
  refine ⟨hex, ?_⟩
  exact (PiTower.CoupledPiTowerTrdegTwo.two_le_trdeg_of_finset_pair (by simp)
    (by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> simp) hex).2

/-! ## Section 4: Sharp Strong Four-Exponentials & Five-Exponentials Analysis vs. Lock-1 Decoy `u = log_2 6` -/

/-- **Waldschmidt's Strong Four Exponentials Conjecture** (*DALAG* Conjecture 1.13, algebraic-shift form):
for any two `ℚ̄`-linearly independent pairs `x, y : Fin 2 → ℂ` and any four algebraic numbers
`β : Fin 2 → Fin 2 → ℂ`, at least one of `Complex.exp (x i * y j - β i j)` is transcendental over `ℚ`. -/
def StrongFourExponentialsConjecture : Prop :=
  ∀ (x y : Fin 2 → ℂ) (β : Fin 2 → Fin 2 → ℂ),
    LinearIndependent ↥(algebraicClosure ℚ ℂ) x →
    LinearIndependent ↥(algebraicClosure ℚ ℂ) y →
    (∀ i j, IsAlgebraic ℚ (β i j)) →
    ∃ (i j : Fin 2), Transcendental ℚ (Complex.exp (x i * y j - β i j))

/-- **Waldschmidt–Roy Full Strong Four Exponentials Conjecture** (`span_{ℚ̄}({1} ∪ ℒ)` form):
for any two `ℚ̄`-linearly independent pairs `x, y : Fin 2 → ℂ`, not all four products `x i * y j`
lie in `qbarSpanLogs ℂ complexExpUnit`. -/
def StrongFourExponentialsFullConjecture : Prop :=
  PiTower.MoonshotFourExpAndTowerReductions.StrongFourExponentialsFullProp

/-- **Waldschmidt's Five Exponentials Theorem / Conjecture** (Waldschmidt 1988, *DALAG* Cor. 2.2,
unproved in `PiTower.Verified` so carried as an explicit `Prop` hypothesis):
for any `ℚ`-linearly independent pairs `(x₁, x₂)` and `(y₁, y₂)` in `ℂ` and any nonzero algebraic
`γ : ℂ`, at least one of `exp(x₁ y₁), exp(x₁ y₂), exp(x₂ y₁), exp(x₂ y₂), exp(γ x₂ / x₁)` is
transcendental over `ℚ`. -/
def FiveExponentialsConjecture : Prop :=
  ∀ x₁ x₂ y₁ y₂ γ : ℂ,
    LinearIndependent ℚ ![x₁, x₂] →
    LinearIndependent ℚ ![y₁, y₂] →
    IsAlgebraic ℚ γ → γ ≠ 0 →
    Transcendental ℚ (Complex.exp (x₁ * y₁)) ∨
    Transcendental ℚ (Complex.exp (x₁ * y₂)) ∨
    Transcendental ℚ (Complex.exp (x₂ * y₁)) ∨
    Transcendental ℚ (Complex.exp (x₂ * y₂)) ∨
    Transcendental ℚ (Complex.exp (γ * x₂ / x₁))

/-- `FiveExponentialsConjecture` matches `PiTower.FiveExponentialsTheorem.FiveExponentialsStatement`. -/
theorem fiveExponentialsConjecture_iff_statement :
    FiveExponentialsConjecture ↔ PiTower.FiveExponentialsTheorem.FiveExponentialsStatement :=
  Iff.rfl

/-- `StrongFourExponentialsConjecture` matches `StrongFourExponentialsProp` on `(ℂ, exp)`. -/
theorem strongFourExponentialsConjecture_iff_prop :
    StrongFourExponentialsConjecture ↔
      PiTower.MoonshotFourExpAndTowerReductions.StrongFourExponentialsProp := by
  constructor <;> intro h x y β hx hy hβ
  · obtain ⟨i, j, htr⟩ := h x y β hx hy hβ
    exact ⟨i, j, by simpa [PiTower.BarrierSchanuelDefectAndEulerGs.complexExpUnit] using htr⟩
  · obtain ⟨i, j, htr⟩ := h x y β hx hy hβ
    exact ⟨i, j, by simpa [PiTower.BarrierSchanuelDefectAndEulerGs.complexExpUnit] using htr⟩

/-- `StrongFourExponentialsFullConjecture` implies `StrongFourExponentialsConjecture`. -/
theorem strongFourExponentials_of_full (h : StrongFourExponentialsFullConjecture) :
    StrongFourExponentialsConjecture :=
  strongFourExponentialsConjecture_iff_prop.mpr
    (PiTower.MoonshotFourExpAndTowerReductions.strongFourExponentials_of_full h)

/-- Helper: `ℚ̄`-linear independence of `![c, w * c]` for `c ≠ 0` and `Transcendental ℚ w`. -/
private theorem qbar_linIndep_mul_pair_of_transcendental {c w : ℂ}
    (hc : c ≠ 0) (hw : Transcendental ℚ w) :
    LinearIndependent ↥(algebraicClosure ℚ ℂ) ![c, w * c] := by
  have hbase := PiTower.MoonshotFourExpAndTowerReductions.qbar_linIndep_one_pair_of_transcendental hw
  rw [Fintype.linearIndependent_iff] at hbase ⊢
  intro g hg
  apply hbase g
  have hmul : ((g 0 : ℂ) * 1 + (g 1 : ℂ) * w) * c = 0 := by
    have h1 : (g 0 : ℂ) * c + (g 1 : ℂ) * (w * c) = 0 := by
      simpa [Fin.sum_univ_two, Algebra.smul_def] using hg
    linear_combination h1
  have h0 : (g 0 : ℂ) * 1 + (g 1 : ℂ) * w = 0 := (mul_eq_zero.mp hmul).resolve_right hc
  simpa [Fin.sum_univ_two, Algebra.smul_def] using h0

/-- Parameterized conjugate tower `yTowerOf u k = 2 ^ (u ^ k)` for any base exponent `u : ℝ`. -/
noncomputable def yTowerOf (u : ℝ) (k : ℤ) : ℝ :=
  (2 : ℝ) ^ (u ^ k)

/-- `yTowerOf (2 ^ √2) k = yTower k`. -/
theorem yTowerOf_twoSqrt2 (k : ℤ) : yTowerOf ((2 : ℝ) ^ Real.sqrt 2) k = yTower k :=
  rfl

/-- **Positive Strong-4E Upgrade on `(yPlus, yMinus)` (`strongFourExp_implies_shifted_yTowerOf_transcendental`):**
For ANY positive real `u > 0` with `Transcendental ℚ u` and ANY algebraic numbers `β₁, β₂ : ℂ`,
`StrongFourExponentialsConjecture` on the reciprocal grid `x = ![1, u]`, `y = ![log 2, u⁻¹ * log 2]`
(with `β 0 0 = 0`, `β 1 1 = 0`, `β 1 0 = β₁`, `β 0 1 = β₂`) implies that at least one of
`Complex.exp (u * log 2 - β₁)` and `Complex.exp (u⁻¹ * log 2 - β₂)` is transcendental over `ℚ`. -/
theorem strongFourExp_implies_shifted_yTowerOf_transcendental
    (hS4 : StrongFourExponentialsConjecture) {u : ℝ} (hu_pos : 0 < u) (hu_tr : Transcendental ℚ u)
    {β₁ β₂ : ℂ} (hβ₁ : IsAlgebraic ℚ β₁) (hβ₂ : IsAlgebraic ℚ β₂) :
    Transcendental ℚ (Complex.exp (((u * Real.log 2 : ℝ) : ℂ) - β₁)) ∨
    Transcendental ℚ (Complex.exp (((u⁻¹ * Real.log 2 : ℝ) : ℂ) - β₂)) := by
  have huC_tr : Transcendental ℚ (u : ℂ) :=
    (transcendental_algebraMap_iff (R := ℚ) (S := ℝ) (A := ℂ) (algebraMap ℝ ℂ).injective).mpr hu_tr
  have huinv_tr : Transcendental ℚ ((u⁻¹ : ℝ) : ℂ) := by
    intro halg
    apply huC_tr
    have hinv : (((u⁻¹ : ℝ) : ℂ))⁻¹ = (u : ℂ) := by rw [Complex.ofReal_inv, inv_inv]
    rw [← hinv]
    exact halg.inv
  let x : Fin 2 → ℂ := ![(1 : ℂ), (u : ℂ)]
  let y : Fin 2 → ℂ := ![((Real.log 2 : ℝ) : ℂ), ((u⁻¹ * Real.log 2 : ℝ) : ℂ)]
  let β : Fin 2 → Fin 2 → ℂ := fun i j =>
    match i, j with
    | 0, 0 => 0
    | 0, 1 => β₂
    | 1, 0 => β₁
    | 1, 1 => 0
  have hx : LinearIndependent ↥(algebraicClosure ℚ ℂ) x :=
    PiTower.MoonshotFourExpAndTowerReductions.qbar_linIndep_one_pair_of_transcendental huC_tr
  have hy : LinearIndependent ↥(algebraicClosure ℚ ℂ) y := by
    have hlog2_ne : ((Real.log 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne'
    have h1 := qbar_linIndep_mul_pair_of_transcendental hlog2_ne huinv_tr
    convert h1 using 1
    funext j; fin_cases j <;> simp [y]
  have hβ : ∀ i j, IsAlgebraic ℚ (β i j) := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [β, isAlgebraic_zero, hβ₁, hβ₂]
  obtain ⟨i, j, htr⟩ := hS4 x y β hx hy hβ
  have hexp2_alg : IsAlgebraic ℚ (Complex.exp ((Real.log 2 : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (2 : ℚ))
  fin_cases i <;> fin_cases j
  · exfalso
    change Transcendental ℚ (Complex.exp (x 0 * y 0 - β 0 0)) at htr
    simp only [x, y, β, Matrix.cons_val_zero, one_mul, sub_zero] at htr
    exact htr hexp2_alg
  · right
    change Transcendental ℚ (Complex.exp (x 0 * y 1 - β 0 1)) at htr
    simpa [x, y, β] using htr
  · left
    change Transcendental ℚ (Complex.exp (x 1 * y 0 - β 1 0)) at htr
    have harg : x 1 * y 0 - β 1 0 = ((u * Real.log 2 : ℝ) : ℂ) - β₁ := by
      simp [x, y, β]
    rwa [harg] at htr
  · exfalso
    change Transcendental ℚ (Complex.exp (x 1 * y 1 - β 1 1)) at htr
    have harg : x 1 * y 1 - β 1 1 = ((Real.log 2 : ℝ) : ℂ) := by
      simp only [x, y, β, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
      rw [← Complex.ofReal_mul]
      congr 1
      rw [← mul_assoc, mul_inv_cancel₀ hu_pos.ne', one_mul]
    rw [harg] at htr
    exact htr hexp2_alg

/-- Specialized to `u = 2 ^ √2`: Strong 4E upgrades `Transcendental ℚ yPlus ∨ Transcendental ℚ yMinus`
to arbitrary algebraic shifts `exp(log yPlus - β₁)` vs. `exp(log yMinus - β₂)`. -/
theorem strongFourExp_implies_shifted_yPlus_or_yMinus_transcendental
    (hS4 : StrongFourExponentialsConjecture)
    {β₁ β₂ : ℂ} (hβ₁ : IsAlgebraic ℚ β₁) (hβ₂ : IsAlgebraic ℚ β₂) :
    Transcendental ℚ (Complex.exp (((Real.log yPlus : ℝ) : ℂ) - β₁)) ∨
    Transcendental ℚ (Complex.exp (((Real.log yMinus : ℝ) : ℂ) - β₂)) := by
  have hlogP : Real.log yPlus = (2 : ℝ) ^ Real.sqrt 2 * Real.log 2 := by
    rw [← yTower_one_eq_yPlus, log_yTower 1, zpow_one]
  have hlogM : Real.log yMinus = ((2 : ℝ) ^ Real.sqrt 2)⁻¹ * Real.log 2 := by
    rw [← yTower_neg_one_eq_yMinus, log_yTower (-1), zpow_neg_one]
  rw [hlogP, hlogM]
  exact strongFourExp_implies_shifted_yTowerOf_transcendental hS4 twoSqrt2_pos
    PiTower.transcendental_two_rpow_sqrt_two hβ₁ hβ₂

/-- **What `FiveExponentialsConjecture` Gives on the Reciprocal Grid (`fiveExp_implies_yPlus_or_yMinus_or_exp_gamma_twoSqrt2`):**
On `x = (1, 2^√2)` and `y = (log 2, 2^(-√2) * log 2)`, `FiveExponentialsConjecture` yields ONLY a
3-way disjunction containing the extra 5th slot `exp(γ * 2^√2)` for nonzero algebraic `γ : ℂ`. -/
theorem fiveExp_implies_yPlus_or_yMinus_or_exp_gamma_twoSqrt2
    (h5E : FiveExponentialsConjecture) {γ : ℂ} (hγ : IsAlgebraic ℚ γ) (hγ0 : γ ≠ 0) :
    Transcendental ℚ yPlus ∨
    Transcendental ℚ yMinus ∨
    Transcendental ℚ (Complex.exp (γ * (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ))) := by
  let t : ℝ := (2 : ℝ) ^ Real.sqrt 2
  have ht_ne : t ≠ 0 := twoSqrt2_pos.ne'
  have hx : LinearIndependent ℚ ![(1 : ℂ), (t : ℂ)] :=
    PiTower.FiveExponentialsTheorem.linIndep_one_of_not_rat (by
      rintro ⟨q, hq⟩
      exact transcendental_twoSqrt2_C (hq ▸ isAlgebraic_algebraMap (R := ℚ) (A := ℂ) q))
  have ht_inv_irr : Irrational (t⁻¹) := by
    have ht_inv_tr : Transcendental ℚ (t⁻¹) := by
      intro halg
      exact PiTower.transcendental_two_rpow_sqrt_two (by simpa [t] using halg.inv)
    exact ht_inv_tr.irrational
  have hy : LinearIndependent ℚ ![((Real.log 2 : ℝ) : ℂ), ((t⁻¹ * Real.log 2 : ℝ) : ℂ)] :=
    PiTower.FiveExponentialsTheorem.linIndep_ofReal_mul_of_irrational
      (Real.log_pos (by norm_num)).ne' ht_inv_irr
  have hexp2_alg : IsAlgebraic ℚ (Complex.exp ((Real.log 2 : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (2 : ℚ))
  rcases h5E 1 (t : ℂ) ((Real.log 2 : ℝ) : ℂ) ((t⁻¹ * Real.log 2 : ℝ) : ℂ) γ hx hy hγ hγ0 with
    h | h | h | h | h
  · rw [one_mul] at h; exact absurd hexp2_alg h
  · right; left
    rw [one_mul, show ((t⁻¹ * Real.log 2 : ℝ) : ℂ) =
      ((((2 : ℝ) ^ Real.sqrt 2) ^ (-1 : ℤ) * Real.log 2 : ℝ) : ℂ) *
        ((((2 : ℝ) ^ Real.sqrt 2) ^ (0 : ℤ) : ℝ) : ℂ) by
      simp [t], cexp_yTower_grid (-1) 0, add_zero, yTower_neg_one_eq_yMinus] at h
    exact PiTower.transcendental_real_of_ofReal h
  · left
    rw [show (t : ℂ) * ((Real.log 2 : ℝ) : ℂ) =
      ((((2 : ℝ) ^ Real.sqrt 2) ^ (1 : ℤ) * Real.log 2 : ℝ) : ℂ) *
        ((((2 : ℝ) ^ Real.sqrt 2) ^ (0 : ℤ) : ℝ) : ℂ) by
      simp [t], cexp_yTower_grid 1 0, add_zero, yTower_one_eq_yPlus] at h
    exact PiTower.transcendental_real_of_ofReal h
  · exfalso
    have harg : (t : ℂ) * ((t⁻¹ * Real.log 2 : ℝ) : ℂ) = ((Real.log 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1
      rw [← mul_assoc, mul_inv_cancel₀ ht_ne, one_mul]
    rw [harg] at h
    exact h hexp2_alg
  · right; right
    simpa [t, div_one] using h

/-! ### The Lock-1 Decoy `uDecoy = log 6 / log 2` (`yPlus = 6 ∈ ℤ`) & Exact Obstruction Proofs -/

/-- **The Lock-1 Decoy Exponent (`uDecoy = log_2 6`):**
`uDecoy = Real.log 6 / Real.log 2` (`≈ 2.5849625...`), where `2 ^ uDecoy = 6 ∈ ℤ`. -/
noncomputable def uDecoy : ℝ :=
  Real.log 6 / Real.log 2

/-- Strict positivity `0 < uDecoy`. -/
theorem uDecoy_pos : 0 < uDecoy :=
  div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

/-- Strict lower bound `1 < uDecoy`. -/
theorem one_lt_uDecoy : 1 < uDecoy := by
  unfold uDecoy
  rw [one_lt_div (Real.log_pos (by norm_num))]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- **Exact Integer Collapse at `uDecoy` (`yTowerOf_uDecoy_one`):**
`yTowerOf uDecoy 1 = 2 ^ (log 6 / log 2) = 6 ∈ ℤ`. -/
theorem yTowerOf_uDecoy_one : yTowerOf uDecoy 1 = 6 := by
  unfold yTowerOf uDecoy
  rw [zpow_one, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne', Real.exp_log (by norm_num)]

/-- `yTowerOf uDecoy 1 = 6` is algebraic over `ℚ`, hence NOT transcendental over `ℚ`. -/
theorem not_transcendental_yPlus_uDecoy : ¬ Transcendental ℚ (yTowerOf uDecoy 1) := by
  rw [yTowerOf_uDecoy_one]
  intro htr
  exact htr (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (6 : ℚ)))

/-- **Unconditional Irrationality of `uDecoy = log 6 / log 2`:**
If `log 6 / log 2 = m / n`, then `6 ^ n = 2 ^ m`, impossible since `3 ∣ 6 ^ n` (`n > 0`) while `¬ 3 ∣ 2 ^ m`. -/
theorem irrational_uDecoy : Irrational uDecoy := by
  rintro ⟨q, hq⟩
  have hq_pos_R : (0 : ℝ) < (q : ℝ) := by rw [hq]; exact uDecoy_pos
  have hq_pos : (0 : ℚ) < q := Rat.cast_pos.mp hq_pos_R
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  let m : ℕ := q.num.toNat
  let n : ℕ := q.den
  have hm_pos : 0 < m := Int.lt_toNat.mpr hnum_pos
  have hn_pos : 0 < n := q.pos
  have hm_cast : (m : ℝ) = (q.num : ℝ) := by
    have h1 : (m : ℤ) = q.num := Int.toNat_of_nonneg hnum_pos.le
    exact_mod_cast h1
  have hq_div : (q : ℝ) = (m : ℝ) / (n : ℝ) := by
    rw [hm_cast, ← Rat.cast_def]
  have hlog_eq : (n : ℝ) * Real.log 6 = (m : ℝ) * Real.log 2 := by
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have h1 : Real.log 6 / Real.log 2 = (m : ℝ) / (n : ℝ) := by
      rw [← hq_div, hq]; rfl
    field_simp [hlog2_ne, hn_ne] at h1
    linarith
  have hexp_eq : (6 : ℝ) ^ n = (2 : ℝ) ^ m := by
    have h1 := congrArg Real.exp hlog_eq
    rw [Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 6),
      Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h1
    exact h1
  have hnat_eq : 6 ^ n = 2 ^ m := by exact_mod_cast hexp_eq
  have hdvd6 : 3 ∣ 6 ^ n := dvd_pow (by decide : 3 ∣ 6) hn_pos.ne'
  rw [hnat_eq] at hdvd6
  have hdvd2 : 3 ∣ 2 := (by decide : Nat.Prime 3).dvd_of_dvd_pow hdvd6
  omega

/-- **Unconditional Transcendence of `uDecoy = log 6 / log 2` (`transcendental_uDecoy`):**
By `PiTower.gelfond_schneider_real`, if `uDecoy` were algebraic over `ℚ`, then `2 ^ uDecoy = 6`
would be transcendental over `ℚ`, contradiction! -/
theorem transcendental_uDecoy : Transcendental ℚ uDecoy := by
  intro halg
  have h2_alg : IsAlgebraic ℚ (2 : ℝ) := by
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ))
  have htr := PiTower.gelfond_schneider_real 2 uDecoy (by norm_num) (by norm_num)
    h2_alg halg irrational_uDecoy
  have h2u : (2 : ℝ) ^ uDecoy = yTowerOf uDecoy 1 := by simp [yTowerOf]
  rw [h2u] at htr
  exact not_transcendental_yPlus_uDecoy htr

/-- **Unconditional Six-Exponentials Payoff at `uDecoy` (`exists_transcendental_uDecoy_minus_or_double`):**
Because `uDecoy` is unconditionally transcendental over `ℚ` and `yTowerOf uDecoy 1 = 6 ∈ ℤ`,
Six Exponentials (`t1_4a`) proves **unconditionally** that at least one of
`yTowerOf uDecoy (-1) = 2 ^ (log 2 / log 6)` and `yTowerOf uDecoy 2 = 2 ^ ((log 6 / log 2)^2)`
is transcendental over `ℚ`! -/
theorem exists_transcendental_uDecoy_minus_or_double :
    Transcendental ℚ (yTowerOf uDecoy (-1)) ∨ Transcendental ℚ (yTowerOf uDecoy 2) := by
  have huC_tr : Transcendental ℚ (uDecoy : ℂ) :=
    (transcendental_algebraMap_iff (R := ℚ) (S := ℝ) (A := ℂ) (algebraMap ℝ ℂ).injective).mpr
      transcendental_uDecoy
  let a : Fin 2 → ℤ := ![0, -1]
  let b : Fin 3 → ℤ := ![0, 1, 2]
  have ha : Function.Injective a := by intro i₁ i₂ h; fin_cases i₁ <;> fin_cases i₂ <;> simp_all [a]
  have hb : Function.Injective b := by intro j₁ j₂ h; fin_cases j₁ <;> fin_cases j₂ <;> simp_all [b]
  let x : Fin 2 → ℂ := fun i => (((uDecoy ^ (a i) * Real.log 2 : ℝ)) : ℂ)
  let y : Fin 3 → ℂ := fun j => (((uDecoy ^ (b j) : ℝ)) : ℂ)
  have hlog2_ne : ((Real.log 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne'
  have hx : LinearIndependent ℚ x := by
    have h1 := linearIndependent_mul_zpow_of_transcendental huC_tr hlog2_ne ha
    convert h1 using 1; funext i; simp only [x, Complex.ofReal_mul, Complex.ofReal_zpow, mul_comm]
  have hy : LinearIndependent ℚ y := by
    have h1 := linearIndependent_mul_zpow_of_transcendental huC_tr one_ne_zero hb
    convert h1 using 1; funext j; simp only [y, Complex.ofReal_zpow, one_mul]
  obtain ⟨i, j, htr⟩ := PiTower.SixExponentials.t1_4a x y hx hy
  have hgrid : ∀ p q : ℤ,
      Complex.exp ((((uDecoy ^ p * Real.log 2 : ℝ)) : ℂ) * (((uDecoy ^ q : ℝ)) : ℂ)) =
        ((yTowerOf uDecoy (p + q) : ℝ) : ℂ) := by
    intro p q
    unfold yTowerOf
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    rw [zpow_add₀ uDecoy_pos.ne' p q]
    ring
  change Transcendental ℚ (Complex.exp (x i * y j)) at htr
  rw [show x i * y j =
    (((uDecoy ^ (a i) * Real.log 2 : ℝ)) : ℂ) * (((uDecoy ^ (b j) : ℝ)) : ℂ) from rfl,
    hgrid (a i) (b j)] at htr
  have hreal := PiTower.transcendental_real_of_ofReal htr
  have h0_not : ¬ Transcendental ℚ (yTowerOf uDecoy 0) := by
    intro h0
    rw [show yTowerOf uDecoy 0 = 2 by unfold yTowerOf; rw [zpow_zero, Real.rpow_one]] at h0
    exact h0 (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ)))
  have hij_all : ∀ (i' : Fin 2) (j' : Fin 3), a i' + b j' ∈ ({0, 1, -1, 2} : Finset ℤ) := by
    decide
  have hij := hij_all i j
  simp only [Finset.mem_insert, Finset.mem_singleton] at hij
  rcases hij with h | h | h | h
  · rw [h] at hreal; exact absurd hreal h0_not
  · rw [h] at hreal; exact absurd hreal not_transcendental_yPlus_uDecoy
  · rw [h] at hreal; exact Or.inl hreal
  · rw [h] at hreal; exact Or.inr hreal

/-- **Exact Decoy Refutation of Generic `Transcendental ℚ u` Upgrades (`uDecoy_blocks_generic_yPlus_upgrade`):**
NO conjecture true on `(ℂ, exp)` (including Strong 4E, 5E, and full Schanuel) can imply
`∀ u > 0, Transcendental ℚ u → Transcendental ℚ (yTowerOf u 1)`, because `u = uDecoy` satisfies
`1 < uDecoy` and `Transcendental ℚ uDecoy` while `yTowerOf uDecoy 1 = 6 ∈ ℤ`! -/
theorem uDecoy_blocks_generic_yPlus_upgrade :
    (1 < uDecoy ∧ Transcendental ℚ uDecoy ∧ yTowerOf uDecoy 1 = 6) ∧
    ¬ (∀ u : ℝ, 0 < u → Transcendental ℚ u → Transcendental ℚ (yTowerOf u 1)) := by
  refine ⟨⟨one_lt_uDecoy, transcendental_uDecoy, yTowerOf_uDecoy_one⟩, ?_⟩
  intro hall
  exact not_transcendental_yPlus_uDecoy (hall uDecoy uDecoy_pos transcendental_uDecoy)

/-- General helper: under `StrongFourExponentialsConjecture`, if `u` is transcendental over `ℚ`
and `(2 : ℝ) ^ u` is algebraic over `ℚ`, then for EVERY nonzero algebraic `γ : ℂ`,
`Complex.exp (γ * u)` is transcendental over `ℚ` (via `x = ![1, u]`, `y = ![log 2, γ]`,
`β = ![![0, γ], ![0, 0]]`). -/
theorem strongFourExp_and_alg_yPlusOf_forces_exp_gamma_transcendental
    (hS4 : StrongFourExponentialsConjecture) {u : ℝ} (hu_tr : Transcendental ℚ u)
    (hyPlus_alg : IsAlgebraic ℚ (yTowerOf u 1))
    {γ : ℂ} (hγ : IsAlgebraic ℚ γ) (hγ0 : γ ≠ 0) :
    Transcendental ℚ (Complex.exp (γ * (u : ℂ))) := by
  have huC_tr : Transcendental ℚ (u : ℂ) :=
    (transcendental_algebraMap_iff (R := ℚ) (S := ℝ) (A := ℂ) (algebraMap ℝ ℂ).injective).mpr hu_tr
  let x : Fin 2 → ℂ := ![(1 : ℂ), (u : ℂ)]
  let y : Fin 2 → ℂ := ![((Real.log 2 : ℝ) : ℂ), γ]
  let β : Fin 2 → Fin 2 → ℂ := fun i j =>
    match i, j with
    | 0, 1 => γ
    | _, _ => 0
  have hx : LinearIndependent ↥(algebraicClosure ℚ ℂ) x :=
    PiTower.MoonshotFourExpAndTowerReductions.qbar_linIndep_one_pair_of_transcendental huC_tr
  have hlog_div_tr : Transcendental ℚ (((Real.log 2 : ℝ) : ℂ) * γ⁻¹) := by
    intro halg
    apply PiTower.CoupledPiTowerTrdegTwo.transcendental_log_two_complex
    rw [← inv_mul_cancel_right₀ hγ0 ((Real.log 2 : ℝ) : ℂ)]
    exact halg.mul hγ
  have hy : LinearIndependent ↥(algebraicClosure ℚ ℂ) y := by
    have hpair := qbar_linIndep_mul_pair_of_transcendental hγ0 hlog_div_tr
    have hswap := hpair.comp (Equiv.swap (0 : Fin 2) 1) (Equiv.injective _)
    have heq_vec : y = (![γ, ((Real.log 2 : ℝ) : ℂ) * γ⁻¹ * γ] : Fin 2 → ℂ) ∘ Equiv.swap 0 1 := by
      funext j
      fin_cases j
      · change ((Real.log 2 : ℝ) : ℂ) = ((Real.log 2 : ℝ) : ℂ) * γ⁻¹ * γ
        exact (inv_mul_cancel_right₀ hγ0 _).symm
      · rfl
    rwa [heq_vec]
  have hβ : ∀ i j, IsAlgebraic ℚ (β i j) := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [β, isAlgebraic_zero, hγ]
  obtain ⟨i, j, htr⟩ := hS4 x y β hx hy hβ
  fin_cases i <;> fin_cases j
  · exfalso
    change Transcendental ℚ (Complex.exp (x 0 * y 0 - β 0 0)) at htr
    simp only [x, y, β, Matrix.cons_val_zero, one_mul, sub_zero] at htr
    rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)] at htr
    exact htr (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (2 : ℚ)))
  · exfalso
    change Transcendental ℚ (Complex.exp (x 0 * y 1 - β 0 1)) at htr
    simp only [x, y, β, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, sub_self,
      Complex.exp_zero] at htr
    exact htr isAlgebraic_one
  · exfalso
    change Transcendental ℚ (Complex.exp (x 1 * y 0 - β 1 0)) at htr
    have harg : x 1 * y 0 - β 1 0 = ((Real.log 2 * u : ℝ) : ℂ) := by
      simp only [x, y, β, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero,
        ← Complex.ofReal_mul, mul_comm]
    rw [harg, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at htr
    have hyC : IsAlgebraic ℚ (((2 : ℝ) ^ u : ℝ) : ℂ) := by
      have hy1 : (2 : ℝ) ^ u = yTowerOf u 1 := by simp [yTowerOf]
      rw [hy1]
      exact (isAlgebraic_algebraMap_iff (R := ℚ) (S := ℝ) (A := ℂ)
        (algebraMap ℝ ℂ).injective).mpr hyPlus_alg
    exact htr hyC
  · change Transcendental ℚ (Complex.exp (x 1 * y 1 - β 1 1)) at htr
    have harg : x 1 * y 1 - β 1 1 = γ * (u : ℂ) := by
      simp only [x, y, β, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, mul_comm]
    rwa [harg] at htr

/-- **How Strong 4E & 5E Survive at `uDecoy = log 6 / log 2` Without Refuting `yPlus = 6 ∈ ℤ`
(`strongFourExp_consistent_at_uDecoy`):**
Under `StrongFourExponentialsConjecture` (hence also `StrongFourExponentialsFullConjecture`), at
`u = uDecoy`:
1. `yTowerOf uDecoy 1 = 6` (`∈ ℤ`, NOT transcendental);
2. For EVERY algebraic `β : ℂ`, `Complex.exp (uDecoy⁻¹ * log 2 - β)` is transcendental over `ℚ`
   (in particular `β = 0` gives `Transcendental ℚ (yTowerOf uDecoy (-1))` — routing the Strong-4E
   conclusion exclusively into `yMinus`!);
3. For EVERY nonzero algebraic `γ : ℂ`, the 5th exponential `Complex.exp (γ * uDecoy)` in
   `FiveExponentialsConjecture` is ALSO transcendental! -/
theorem strongFourExp_consistent_at_uDecoy
    (hS4 : StrongFourExponentialsConjecture) :
    yTowerOf uDecoy 1 = 6 ∧
    Transcendental ℚ (yTowerOf uDecoy (-1)) ∧
    (∀ β : ℂ, IsAlgebraic ℚ β →
      Transcendental ℚ (Complex.exp (((uDecoy⁻¹ * Real.log 2 : ℝ) : ℂ) - β))) ∧
    (∀ γ : ℂ, IsAlgebraic ℚ γ → γ ≠ 0 →
      Transcendental ℚ (Complex.exp (γ * (uDecoy : ℂ)))) := by
  have hshift : ∀ β : ℂ, IsAlgebraic ℚ β →
      Transcendental ℚ (Complex.exp (((uDecoy⁻¹ * Real.log 2 : ℝ) : ℂ) - β)) := by
    intro β hβ
    rcases strongFourExp_implies_shifted_yTowerOf_transcendental hS4 uDecoy_pos
      transcendental_uDecoy isAlgebraic_zero hβ with hleft | hright
    · exfalso
      have harg : ((uDecoy * Real.log 2 : ℝ) : ℂ) - 0 = ((Real.log 6 : ℝ) : ℂ) := by
        rw [sub_zero]; congr 1
        unfold uDecoy
        exact div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne'
      rw [harg, ← Complex.ofReal_exp, Real.exp_log (by norm_num)] at hleft
      exact hleft (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (6 : ℚ)))
    · exact hright
  have hyMinus : Transcendental ℚ (yTowerOf uDecoy (-1)) := by
    have h0 := hshift 0 isAlgebraic_zero
    rw [sub_zero, ← Complex.ofReal_exp] at h0
    have heq : Real.exp (uDecoy⁻¹ * Real.log 2) = yTowerOf uDecoy (-1) := by
      unfold yTowerOf
      rw [zpow_neg_one, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    rw [heq] at h0
    exact PiTower.transcendental_real_of_ofReal h0
  have hyPlus_alg : IsAlgebraic ℚ (yTowerOf uDecoy 1) := by
    rw [yTowerOf_uDecoy_one]
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (6 : ℚ))
  exact ⟨yTowerOf_uDecoy_one, hyMinus, hshift,
    fun _ hγ hγ0 => strongFourExp_and_alg_yPlusOf_forces_exp_gamma_transcendental hS4
      transcendental_uDecoy hyPlus_alg hγ hγ0⟩

/-- **Exact Consequence on `(yPlus, yMinus)` Under `IsAlgebraic ℚ yPlus` (`strongFourExp_and_yPlus_alg_forces_fifth_slot_transcendental`):**
Even on the true target `u = 2 ^ √2`, assuming `IsAlgebraic ℚ yPlus` (in particular `yPlus = q ∈ ℚ`)
and `StrongFourExponentialsConjecture` does NOT produce a contradiction: instead it forces
`Transcendental ℚ yMinus` AND forces the 5th slot `Complex.exp (γ * 2^√2)` of
`FiveExponentialsConjecture` to be transcendental for EVERY nonzero algebraic `γ : ℂ`! -/
theorem strongFourExp_and_yPlus_alg_forces_fifth_slot_transcendental
    (hS4 : StrongFourExponentialsConjecture) (hyPlus_alg : IsAlgebraic ℚ yPlus) :
    Transcendental ℚ yMinus ∧
    (∀ γ : ℂ, IsAlgebraic ℚ γ → γ ≠ 0 →
      Transcendental ℚ (Complex.exp (γ * (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ)))) := by
  have hyMinus : Transcendental ℚ yMinus := by
    rcases strongFourExp_implies_shifted_yPlus_or_yMinus_transcendental hS4
      isAlgebraic_zero isAlgebraic_zero with hP | hM
    · exfalso
      rw [sub_zero, ← Complex.ofReal_exp,
        Real.exp_log (by rw [← yTower_one_eq_yPlus]; exact yTower_pos 1)] at hP
      exact hP ((isAlgebraic_algebraMap_iff (R := ℚ) (S := ℝ) (A := ℂ)
        (algebraMap ℝ ℂ).injective).mpr hyPlus_alg)
    · rw [sub_zero, ← Complex.ofReal_exp,
        Real.exp_log (by rw [← yTower_neg_one_eq_yMinus]; exact yTower_pos (-1))] at hM
      exact PiTower.transcendental_real_of_ofReal hM
  have hy1_alg : IsAlgebraic ℚ (yTowerOf ((2 : ℝ) ^ Real.sqrt 2) 1) := by
    rwa [yTowerOf_twoSqrt2, yTower_one_eq_yPlus]
  exact ⟨hyMinus, fun _ hγ hγ0 =>
    strongFourExp_and_alg_yPlusOf_forces_exp_gamma_transcendental hS4
      PiTower.transcendental_two_rpow_sqrt_two hy1_alg hγ hγ0⟩

/-- Rational-value specialization (`yPlus = q` for `q : ℚ`) under `StrongFourExponentialsFullConjecture`. -/
theorem strongFourExpFull_and_yPlus_rat_forces_fifth_slot_transcendental
    (hS4F : StrongFourExponentialsFullConjecture) {q : ℚ} (hq : yPlus = (q : ℝ)) :
    Transcendental ℚ yMinus ∧
    (∀ γ : ℂ, IsAlgebraic ℚ γ → γ ≠ 0 →
      Transcendental ℚ (Complex.exp (γ * (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ)))) := by
  refine strongFourExp_and_yPlus_alg_forces_fifth_slot_transcendental
    (strongFourExponentials_of_full hS4F) ?_
  rw [hq]
  exact isAlgebraic_algebraMap (R := ℚ) (A := ℝ) q

/-- **Unconditional Vacuity of `√2`-Slope Grids in `FiveExponentialsConjecture` (`fiveExp_sqrt2_slope_vacuous`):**
Whenever `x = ![x₁, √2 * x₁]` (`x₁ ≠ 0`) is used in `FiveExponentialsConjecture` to bring `√2`
into the grid, the 5th exponential `exp(γ * x₂ / x₁) = exp(γ * √2)` is **unconditionally
transcendental** by Hermite–Lindemann for every nonzero algebraic `γ`, making 5E vacuous on `yPlus`. -/
theorem fiveExp_sqrt2_slope_vacuous {x₁ y₁ y₂ γ : ℂ} (hx₁ : x₁ ≠ 0)
    (hγ : IsAlgebraic ℚ γ) (hγ0 : γ ≠ 0) :
    let x₂ : ℂ := ((Real.sqrt 2 : ℝ) : ℂ) * x₁
    Transcendental ℚ (Complex.exp (γ * x₂ / x₁)) ∧
    (Transcendental ℚ (Complex.exp (x₁ * y₁)) ∨
      Transcendental ℚ (Complex.exp (x₁ * y₂)) ∨
      Transcendental ℚ (Complex.exp (x₂ * y₁)) ∨
      Transcendental ℚ (Complex.exp (x₂ * y₂)) ∨
      Transcendental ℚ (Complex.exp (γ * x₂ / x₁))) := by
  intro x₂
  have hslope : γ * x₂ / x₁ = γ * ((Real.sqrt 2 : ℝ) : ℂ) := by
    dsimp only [x₂]
    field_simp [hx₁]
  have hsqrt_alg : IsAlgebraic ℚ ((Real.sqrt 2 : ℝ) : ℂ) :=
    PiTower.FiveExponentialsTheorem.isAlgebraic_sqrt_two_complex
  have hsqrt_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have htr5 : Transcendental ℚ (Complex.exp (γ * x₂ / x₁)) := by
    rw [hslope]
    exact PiTower.transcendental_exp_of_isAlgebraic_ne_zero (hγ.mul hsqrt_alg)
      (mul_ne_zero hγ0 hsqrt_ne)
  exact ⟨htr5, Or.inr (Or.inr (Or.inr (Or.inr htr5)))⟩

/-- **Unconditional Vacuity of `√2 * log 2` Column in `FiveExponentialsConjecture` (`fiveExp_sqrt2_col_vacuous`):**
Placing `x = ![1, 2^√2]` and `y = ![log 2, √2 * log 2]` into `FiveExponentialsConjecture` puts
`yPlus` in `(1, 0)`, yet slot `(0, 1)` is `exp(1 * √2 * log 2) = 2^√2`, unconditionally
transcendental by Gelfond–Schneider — so 5E is unconditionally vacuous on `yPlus` here too! -/
theorem fiveExp_sqrt2_col_vacuous (γ : ℂ) :
    let x₁ : ℂ := 1
    let x₂ : ℂ := (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ)
    let y₁ : ℂ := ((Real.log 2 : ℝ) : ℂ)
    let y₂ : ℂ := ((Real.sqrt 2 * Real.log 2 : ℝ) : ℂ)
    Complex.exp (x₂ * y₁) = ((yPlus : ℝ) : ℂ) ∧
    Transcendental ℚ (Complex.exp (x₁ * y₂)) ∧
    (Transcendental ℚ (Complex.exp (x₁ * y₁)) ∨
      Transcendental ℚ (Complex.exp (x₁ * y₂)) ∨
      Transcendental ℚ (Complex.exp (x₂ * y₁)) ∨
      Transcendental ℚ (Complex.exp (x₂ * y₂)) ∨
      Transcendental ℚ (Complex.exp (γ * x₂ / x₁))) := by
  intro x₁ x₂ y₁ y₂
  have h21 : Complex.exp (x₂ * y₁) = ((yPlus : ℝ) : ℂ) := by
    dsimp only [x₂, y₁, yPlus]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) ((2 : ℝ) ^ Real.sqrt 2), mul_comm]
  have h12 : Complex.exp (x₁ * y₂) = (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) := by
    dsimp only [x₁, y₂]
    rw [one_mul, ← Complex.ofReal_exp, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  have htr12 : Transcendental ℚ (Complex.exp (x₁ * y₂)) := by
    rw [h12]
    exact transcendental_twoSqrt2_C
  exact ⟨h21, htr12, Or.inr (Or.inl htr12)⟩

end PiTower.Staging.W3B1TwoSqrt2Trdeg2
