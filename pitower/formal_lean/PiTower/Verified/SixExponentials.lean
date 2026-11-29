import Mathlib.NumberTheory.NumberField.House
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import PiTower.Verified.Defs
import PiTower.Verified.PiTranscendental
import PiTower.Verified.MinimalHypotheses
import PiTower.Verified.SchneiderEngine
import PiTower.Verified.FrozenRound3

/-!
# Track I Silver: Clean-Room Six Exponentials Theorem & `π`-Power-Tower Disjunctions
(`PiTower.Verified.SixExponentials`)

Clean-room Lean 4 proof of Lang–Ramachandra's Six Exponentials Theorem (Lang 1966;
Ramachandra 1967/68; Waldschmidt 2000 Ch. 2) using `PiTower.SchneiderEngine`:
- `t1_4a : PiTower.FrozenRound3.T_T1_4a`: if `x : Fin 2 → ℂ` and `y : Fin 3 → ℂ` are each
  `ℚ`-linearly independent, then at least one of the six numbers `Complex.exp (x i * y j)`
  is transcendental over `ℚ`.
- `t1_4b : PiTower.FrozenRound3.T_T1_4b`: for every nonzero real `a`, at least one of
  `π ^ (a * π)`, `π ^ (a * π ^ 2)`, `π ^ (a * π ^ 3)`, `π ^ (a * π ^ 4)` is transcendental over `ℚ`.
-/

namespace PiTower.SixExponentials

open scoped Polynomial NumberField
open Complex Filter Metric Set PiTower.SchneiderEngine

/-! ## Section 1: Grid Injectivity & Non-Vanishing of Pure Exponential Sums -/

/-- From `ℚ`-linear independence of `x : Fin 2 → ℂ`, the `ℕ²`-frequency map
`(k₀, k₁) ↦ k₀ * x 0 + k₁ * x 1` is injective. -/
private theorem linComb2_nat_injective {x : Fin 2 → ℂ} (hx : LinearIndependent ℚ x) :
    Function.Injective (fun k : ℕ × ℕ => (k.1 : ℂ) * x 0 + (k.2 : ℂ) * x 1) := by
  rintro ⟨k₁, l₁⟩ ⟨k₂, l₂⟩ hEq
  rw [Fintype.linearIndependent_iff] at hx
  have hg := hx ![(k₁ : ℚ) - (k₂ : ℚ), (l₁ : ℚ) - (l₂ : ℚ)] (by
    simp only [Fin.sum_univ_two, Rat.smul_def, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    linear_combination hEq)
  have hk : (k₁ : ℚ) - (k₂ : ℚ) = 0 := hg 0
  have hl : (l₁ : ℚ) - (l₂ : ℚ) = 0 := hg 1
  have hk' : k₁ = k₂ := Nat.cast_injective (sub_eq_zero.mp hk)
  have hl' : l₁ = l₂ := Nat.cast_injective (sub_eq_zero.mp hl)
  subst hk' hl'
  rfl

/-- From `ℚ`-linear independence of `y : Fin 3 → ℂ`, the 3D grid map
`(n₀, n₁, n₂) ↦ n₀ * y 0 + n₁ * y 1 + n₂ * y 2` is injective. -/
private theorem linComb3_nat_injective {y : Fin 3 → ℂ} (hy : LinearIndependent ℚ y) :
    Function.Injective
      (fun n : ℕ × ℕ × ℕ => (n.1 : ℂ) * y 0 + (n.2.1 : ℂ) * y 1 + (n.2.2 : ℂ) * y 2) := by
  rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ hEq
  rw [Fintype.linearIndependent_iff] at hy
  have hg := hy ![(a₁ : ℚ) - (a₂ : ℚ), (b₁ : ℚ) - (b₂ : ℚ), (c₁ : ℚ) - (c₂ : ℚ)] (by
    simp only [Fin.sum_univ_three, Rat.smul_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    push_cast
    linear_combination hEq)
  have ha : a₁ = a₂ := Nat.cast_injective (sub_eq_zero.mp (hg 0))
  have hb : b₁ = b₂ := Nat.cast_injective (sub_eq_zero.mp (hg 1))
  have hc : c₁ = c₂ := Nat.cast_injective (sub_eq_zero.mp (hg 2))
  subst ha hb hc
  rfl

/-- Linear independence of complex exponential functions with pairwise distinct frequencies
via induction on the support and differentiation. -/
private theorem exp_sum_eq_zero_forall_imp {ι : Type*} [DecidableEq ι] :
    ∀ (S : Finset ι) (ω : ι → ℂ) (_hω : ∀ a ∈ S, ∀ b ∈ S, ω a = ω b → a = b)
      (c : ι → ℂ) (_hzero : ∀ z : ℂ, ∑ p ∈ S, c p * Complex.exp (ω p * z) = 0),
      ∀ p ∈ S, c p = 0 := by
  intro S
  induction S using Finset.induction with
  | empty =>
    intro _ _ _ _ p hp
    exact absurd hp (Finset.notMem_empty p)
  | insert a T ha ih =>
    intro ω hω c hzero
    -- Shift frequencies by `-ω a` so the `a`-term becomes constant `c a`.
    let g : ℂ → ℂ := fun z => c a + ∑ p ∈ T, c p * Complex.exp ((ω p - ω a) * z)
    have hg_zero : ∀ z : ℂ, g z = 0 := by
      intro z
      have h1 : (∑ p ∈ insert a T, c p * Complex.exp (ω p * z)) * Complex.exp (-(ω a * z)) = 0 := by
        rw [hzero z, zero_mul]
      rw [Finset.sum_insert ha, add_mul, Finset.sum_mul] at h1
      have ha_term : c a * Complex.exp (ω a * z) * Complex.exp (-(ω a * z)) = c a := by
        rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
      have hT_term : ∑ p ∈ T, c p * Complex.exp (ω p * z) * Complex.exp (-(ω a * z)) =
          ∑ p ∈ T, c p * Complex.exp ((ω p - ω a) * z) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [mul_assoc, ← Complex.exp_add]
        congr 2
        ring
      rw [ha_term, hT_term] at h1
      exact h1
    -- Differentiate `g = 0` term-by-term to eliminate `c a`.
    have hderiv_zero :
        ∀ z : ℂ, ∑ p ∈ T, (c p * (ω p - ω a)) * Complex.exp ((ω p - ω a) * z) = 0 := by
      intro z
      have hterm_deriv : ∀ p ∈ T,
          HasDerivAt (fun w : ℂ => c p * Complex.exp ((ω p - ω a) * w))
            ((c p * (ω p - ω a)) * Complex.exp ((ω p - ω a) * z)) z := by
        intro p _
        have hlin : HasDerivAt (fun w : ℂ => (ω p - ω a) * w) (ω p - ω a) z := by
          simpa using (hasDerivAt_id z).const_mul (ω p - ω a)
        have hexp : HasDerivAt (fun w : ℂ => Complex.exp ((ω p - ω a) * w))
            (Complex.exp ((ω p - ω a) * z) * (ω p - ω a)) z := hlin.cexp
        have hmul := hexp.const_mul (c p)
        convert hmul using 1
        ring
      have hsum_deriv : HasDerivAt (fun w : ℂ => ∑ p ∈ T, c p * Complex.exp ((ω p - ω a) * w))
          (∑ p ∈ T, (c p * (ω p - ω a)) * Complex.exp ((ω p - ω a) * z)) z := by
        have hfun_eq : (fun w : ℂ => ∑ p ∈ T, c p * Complex.exp ((ω p - ω a) * w)) =
            ∑ p ∈ T, (fun w : ℂ => c p * Complex.exp ((ω p - ω a) * w)) := by
          funext w
          simp [Finset.sum_apply]
        rw [hfun_eq]
        exact HasDerivAt.sum hterm_deriv
      have hg_deriv : HasDerivAt g
          (∑ p ∈ T, (c p * (ω p - ω a)) * Complex.exp ((ω p - ω a) * z)) z :=
        hsum_deriv.const_add (c a)
      have hg_const : HasDerivAt g 0 z := by
        have h0 : g = fun _ => (0 : ℂ) := funext hg_zero
        rw [h0]
        exact hasDerivAt_const z (0 : ℂ)
      exact hg_deriv.unique hg_const
    have hω_shift : ∀ p ∈ T, ∀ q ∈ T, ω p - ω a = ω q - ω a → p = q := by
      intro p hp q hq heq
      have h1 : ω p = ω q := sub_left_inj.mp heq
      exact hω p (Finset.mem_insert_of_mem hp) q (Finset.mem_insert_of_mem hq) h1
    have hT_zero : ∀ p ∈ T, c p = 0 := by
      intro p hp
      have hprod := ih (fun q => ω q - ω a) hω_shift (fun q => c q * (ω q - ω a)) hderiv_zero p hp
      have hne : ω p - ω a ≠ 0 := by
        intro hsub
        have heq : ω p = ω a := sub_eq_zero.mp hsub
        have hpa : p = a := hω p (Finset.mem_insert_of_mem hp) a (Finset.mem_insert_self a T) heq
        exact ha (hpa ▸ hp)
      exact (mul_eq_zero.mp hprod).resolve_right hne
    have hca : c a = 0 := by
      have h0 := hg_zero 0
      dsimp only [g] at h0
      have hsum0 : ∑ p ∈ T, c p * Complex.exp ((ω p - ω a) * 0) = 0 :=
        Finset.sum_eq_zero fun p hp => by rw [hT_zero p hp, zero_mul]
      rw [hsum0, add_zero] at h0
      exact h0
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hpT
    · exact hca
    · exact hT_zero p hpT

/-- A nonzero exponential sum `∑_{k₀, k₁ < L} c_{k₀,k₁} exp((k₀ x₀ + k₁ x₁) z)` with
`ℚ`-linearly independent `x` cannot vanish identically on `ℂ`. -/
private theorem exp_sum_ne_zero_somewhere {L : ℕ} {x : Fin 2 → ℂ} (hx : LinearIndependent ℚ x)
    (c : Fin L × Fin L → ℂ) (hc_ne : ∃ k : Fin L × Fin L, c k ≠ 0) :
    ∃ z₀ : ℂ,
      (∑ k : Fin L × Fin L,
        c k * Complex.exp (((k.1.1 : ℂ) * x 0 + (k.2.1 : ℂ) * x 1) * z₀)) ≠ 0 := by
  by_contra hall
  push Not at hall
  have hω_inj : ∀ a ∈ (Finset.univ : Finset (Fin L × Fin L)),
      ∀ b ∈ (Finset.univ : Finset (Fin L × Fin L)),
      (a.1.1 : ℂ) * x 0 + (a.2.1 : ℂ) * x 1 = (b.1.1 : ℂ) * x 0 + (b.2.1 : ℂ) * x 1 → a = b := by
    intro a _ b _ heq
    have hpair := linComb2_nat_injective hx (a₁ := (a.1.1, a.2.1)) (a₂ := (b.1.1, b.2.1)) heq
    rcases Prod.mk.inj hpair with ⟨h1, h2⟩
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have hall0 := exp_sum_eq_zero_forall_imp Finset.univ
    (fun k : Fin L × Fin L => (k.1.1 : ℂ) * x 0 + (k.2.1 : ℂ) * x 1) hω_inj c hall
  rcases hc_ne with ⟨k, hk⟩
  exact hk (hall0 k (Finset.mem_univ k))

/-- A nonzero exponential sum with `ℚ`-linearly independent `x : Fin 2 → ℂ` must be nonzero at
some 3D grid point `n₀ y₀ + n₁ y₁ + n₂ y₂` whenever `y : Fin 3 → ℂ` is `ℚ`-linearly independent. -/
private theorem exp_sum_ne_zero_on_grid3 {L : ℕ} {x : Fin 2 → ℂ} {y : Fin 3 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    (c : Fin L × Fin L → ℂ) (hc_ne : ∃ k : Fin L × Fin L, c k ≠ 0) :
    ∃ n₀ n₁ n₂ : ℕ,
      (∑ k : Fin L × Fin L,
        c k * Complex.exp (((k.1.1 : ℂ) * x 0 + (k.2.1 : ℂ) * x 1) *
          ((n₀ : ℂ) * y 0 + (n₁ : ℂ) * y 1 + (n₂ : ℂ) * y 2))) ≠ 0 := by
  classical
  let f : ℂ → ℂ := fun z =>
    ∑ k : Fin L × Fin L, c k * Complex.exp (((k.1.1 : ℂ) * x 0 + (k.2.1 : ℂ) * x 1) * z)
  by_contra hall
  push Not at hall
  obtain ⟨z₀, hz₀_ne⟩ := exp_sum_ne_zero_somewhere hx c hc_ne
  have hf_diff : Differentiable ℂ f := by
    unfold f
    fun_prop
  let C_c : ℝ := ∑ k : Fin L × Fin L, ‖c k‖
  have hC_c_nn : 0 ≤ C_c := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let C_x : ℝ := (L : ℝ) * (‖x 0‖ + ‖x 1‖)
  have hC_x_nn : 0 ≤ C_x := by dsimp only [C_x]; positivity
  let B_y : ℝ := 1 + ‖y 0‖ + ‖y 1‖ + ‖y 2‖ + ‖z₀‖
  have hBy_ge1 : 1 ≤ B_y := by
    dsimp only [B_y]
    linarith [norm_nonneg (y 0), norm_nonneg (y 1), norm_nonneg (y 2), norm_nonneg z₀]
  have hBy_pos : 0 < B_y := lt_of_lt_of_le zero_lt_one hBy_ge1
  have hbound_M : ∀ M : ℕ, 1 ≤ M →
      ‖f z₀‖ ≤ C_c * Real.exp (C_x * (5 * B_y * (M : ℝ))) * ((1 / 2 : ℝ) ^ (M * (M * M))) := by
    intro M hM1
    let g : ℕ × ℕ × ℕ → ℂ := fun n => (n.1 : ℂ) * y 0 + (n.2.1 : ℂ) * y 1 + (n.2.2 : ℂ) * y 2
    let S : Finset ℂ := (Finset.range M ×ˢ (Finset.range M ×ˢ Finset.range M)).image g
    have hS_card : S.card = M * (M * M) := by
      rw [Finset.card_image_of_injective _ (linComb3_nat_injective hy), Finset.card_product,
        Finset.card_product, Finset.card_range]
    let r : ℝ := B_y * (M : ℝ)
    let R : ℝ := 5 * r
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM1
    have hr_pos : 0 < r := mul_pos hBy_pos hM_pos
    have hS_zero : ∀ w ∈ S, f w = 0 := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨⟨n₀, n₁, n₂⟩, _, rfl⟩
      exact hall n₀ n₁ n₂
    have hS_norm : ∀ w ∈ S, ‖w‖ ≤ r := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨⟨n₀, n₁, n₂⟩, hn, rfl⟩
      rcases Finset.mem_product.mp hn with ⟨hn₀, hn₁₂⟩
      rcases Finset.mem_product.mp hn₁₂ with ⟨hn₁, hn₂⟩
      have h0 : (n₀ : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Finset.mem_range.mp hn₀).le
      have h1 : (n₁ : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Finset.mem_range.mp hn₁).le
      have h2 : (n₂ : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Finset.mem_range.mp hn₂).le
      calc ‖(n₀ : ℂ) * y 0 + (n₁ : ℂ) * y 1 + (n₂ : ℂ) * y 2‖
          ≤ ‖(n₀ : ℂ) * y 0 + (n₁ : ℂ) * y 1‖ + ‖(n₂ : ℂ) * y 2‖ := norm_add_le _ _
        _ ≤ ‖(n₀ : ℂ) * y 0‖ + ‖(n₁ : ℂ) * y 1‖ + ‖(n₂ : ℂ) * y 2‖ := by
            linarith [norm_add_le ((n₀ : ℂ) * y 0) ((n₁ : ℂ) * y 1)]
        _ = (n₀ : ℝ) * ‖y 0‖ + (n₁ : ℝ) * ‖y 1‖ + (n₂ : ℝ) * ‖y 2‖ := by
            simp only [norm_mul, Complex.norm_natCast]
        _ ≤ (M : ℝ) * ‖y 0‖ + (M : ℝ) * ‖y 1‖ + (M : ℝ) * ‖y 2‖ := by gcongr
        _ ≤ B_y * (M : ℝ) := by dsimp only [B_y]; nlinarith [norm_nonneg z₀]
    have hz₀_le : ‖z₀‖ ≤ r := by
      dsimp only [r, B_y]
      nlinarith [norm_nonneg (y 0), norm_nonneg (y 1), norm_nonneg (y 2), norm_nonneg z₀]
    have hcircle : ∀ w : ℂ, ‖w‖ = R → ‖f w‖ ≤ C_c * Real.exp (C_x * R) := by
      intro w hw
      have hterm : ∀ k : Fin L × Fin L,
          ‖c k * Complex.exp (((k.1.1 : ℂ) * x 0 + (k.2.1 : ℂ) * x 1) * w)‖ ≤
          ‖c k‖ * Real.exp (C_x * R) := by
        intro k
        rw [norm_mul, Complex.norm_exp]
        have hre_le : (((k.1.1 : ℂ) * x 0 + (k.2.1 : ℂ) * x 1) * w).re ≤ C_x * R := by
          have hk0 : (k.1.1 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr k.1.2.le
          have hk1 : (k.2.1 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr k.2.2.le
          calc (((k.1.1 : ℂ) * x 0 + (k.2.1 : ℂ) * x 1) * w).re
              ≤ ‖((k.1.1 : ℂ) * x 0 + (k.2.1 : ℂ) * x 1) * w‖ := Complex.re_le_norm _
            _ = ‖(k.1.1 : ℂ) * x 0 + (k.2.1 : ℂ) * x 1‖ * R := by rw [norm_mul, hw]
            _ ≤ ((k.1.1 : ℝ) * ‖x 0‖ + (k.2.1 : ℝ) * ‖x 1‖) * R := by
                gcongr
                calc ‖(k.1.1 : ℂ) * x 0 + (k.2.1 : ℂ) * x 1‖
                    ≤ ‖(k.1.1 : ℂ) * x 0‖ + ‖(k.2.1 : ℂ) * x 1‖ := norm_add_le _ _
                  _ = (k.1.1 : ℝ) * ‖x 0‖ + (k.2.1 : ℝ) * ‖x 1‖ := by
                      simp only [norm_mul, Complex.norm_natCast]
            _ ≤ ((L : ℝ) * ‖x 0‖ + (L : ℝ) * ‖x 1‖) * R := by gcongr
            _ = C_x * R := by dsimp only [C_x]; ring
        gcongr
      calc ‖f w‖
          ≤ ∑ k : Fin L × Fin L,
              ‖c k * Complex.exp (((k.1.1 : ℂ) * x 0 + (k.2.1 : ℂ) * x 1) * w)‖ := norm_sum_le _ _
        _ ≤ ∑ k : Fin L × Fin L, ‖c k‖ * Real.exp (C_x * R) :=
            Finset.sum_le_sum fun k _ => hterm k
        _ = C_c * Real.exp (C_x * R) := by rw [← Finset.sum_mul]
    have hsch := schwarz_interpolation_bound hf_diff S hS_zero hr_pos.le
      (by dsimp only [R]; linarith) (by positivity) hS_norm hz₀_le hcircle
    have hratio : (2 * r) / (R - r) = 1 / 2 := by
      dsimp only [R]
      field_simp [hr_pos.ne']
      ring
    rw [hS_card, hratio] at hsch
    simpa [R, r, mul_assoc] using hsch
  have hfz₀_pos : 0 < ‖f z₀‖ := norm_pos_iff.mpr hz₀_ne
  let A₀ : ℝ := C_x * (5 * B_y) + C_c + 1
  have hA₀_pos : 0 < A₀ := by dsimp only [A₀]; positivity
  let M : ℕ := max 1 (Nat.floor ((A₀ + |Real.log ‖f z₀‖| + 1) / Real.log 2) + 1)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM_gt : (A₀ + |Real.log ‖f z₀‖| + 1) / Real.log 2 < (M : ℝ) := by
    have h1 : (A₀ + |Real.log ‖f z₀‖| + 1) / Real.log 2 <
        (Nat.floor ((A₀ + |Real.log ‖f z₀‖| + 1) / Real.log 2) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h2 : ((Nat.floor ((A₀ + |Real.log ‖f z₀‖| + 1) / Real.log 2) + 1 : ℕ) : ℝ) ≤ (M : ℝ) :=
      Nat.cast_le.mpr (le_max_right _ _)
    push_cast at h2
    linarith
  have hM_log2 : A₀ + |Real.log ‖f z₀‖| + 1 < (M : ℝ) * Real.log 2 :=
    (div_lt_iff₀ hlog2_pos).mp hM_gt
  have hbm := hbound_M M hM1
  have hC_le : C_c ≤ Real.exp C_c := (Real.add_one_le_exp C_c).trans' (by linarith)
  have hhalf_eq : ((1 / 2 : ℝ) ^ (M * (M * M))) =
      Real.exp (-((M : ℝ) * ((M : ℝ) * (M : ℝ)) * Real.log 2)) := by
    rw [one_div, inv_pow, Real.exp_neg]
    congr 1
    conv_lhs => rw [← Real.exp_log (show (0 : ℝ) < 2 by norm_num)]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hprod_le :
      C_c * Real.exp (C_x * (5 * B_y * (M : ℝ))) * ((1 / 2 : ℝ) ^ (M * (M * M))) ≤
      Real.exp (C_c + C_x * (5 * B_y * (M : ℝ)) -
        (M : ℝ) * ((M : ℝ) * (M : ℝ)) * Real.log 2) := by
    rw [hhalf_eq]
    have h1 : C_c * Real.exp (C_x * (5 * B_y * (M : ℝ))) *
        Real.exp (-((M : ℝ) * ((M : ℝ) * (M : ℝ)) * Real.log 2)) ≤
        Real.exp C_c * Real.exp (C_x * (5 * B_y * (M : ℝ))) *
        Real.exp (-((M : ℝ) * ((M : ℝ) * (M : ℝ)) * Real.log 2)) := by gcongr
    refine h1.trans ?_
    rw [← Real.exp_add, ← Real.exp_add]
    exact le_of_eq (congrArg Real.exp (by ring))
  have hexp_lt :
      Real.exp (C_c + C_x * (5 * B_y * (M : ℝ)) -
        (M : ℝ) * ((M : ℝ) * (M : ℝ)) * Real.log 2) < ‖f z₀‖ := by
    rw [← Real.exp_log hfz₀_pos, Real.exp_lt_exp]
    have h1 : C_c + C_x * (5 * B_y * (M : ℝ)) ≤ A₀ * (M : ℝ) := by
      dsimp only [A₀]
      nlinarith only [hC_c_nn, hM_ge1]
    have h2 : -|Real.log ‖f z₀‖| ≤ Real.log ‖f z₀‖ := neg_abs_le _
    have hM2_ge_M : (M : ℝ) ≤ (M : ℝ) * (M : ℝ) := by nlinarith only [hM_ge1]
    have hM3_ge : (M : ℝ) * ((M : ℝ) * Real.log 2) ≤
        (M : ℝ) * ((M : ℝ) * (M : ℝ)) * Real.log 2 := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hM2_ge_M hM_pos.le) hlog2_pos.le
    have hstep1 : (M : ℝ) * (A₀ + |Real.log ‖f z₀‖| + 1) < (M : ℝ) * ((M : ℝ) * Real.log 2) :=
      mul_lt_mul_of_pos_left hM_log2 hM_pos
    have hstep2 : A₀ * (M : ℝ) + |Real.log ‖f z₀‖| < (M : ℝ) * (A₀ + |Real.log ‖f z₀‖| + 1) := by
      nlinarith only [hM_ge1, hM_pos, abs_nonneg (Real.log ‖f z₀‖)]
    linarith
  linarith

/-! ## Section 2: Asymptotic Contradiction Helper for Six Exponentials -/

/-- Pure real-analytic asymptotic contradiction closing the Six Exponentials proof. -/
private theorem six_exp_asymptotic_contradiction
    {d t M : ℕ} {H₀ C_K B_x B_y : ℝ}
    (ht_ge2 : 2 ≤ t) (hM_ge : t ^ 2 ≤ M)
    (hH₀_ge1 : 1 ≤ H₀) (hC_K_ge1 : 1 ≤ C_K) (hBx_nn : 0 ≤ B_x) (hBy_ge1 : 1 ≤ B_y)
    (hC_lt :
      (d : ℝ) * (2 * Real.log C_K + 20 + 24 * Real.log H₀) + 10 * B_x * B_y + 1 <
      Real.log (2 * (t : ℝ)))
    (hcomb :
      let M₀ : ℕ := t ^ 2
      let L : ℕ := 2 * t ^ 3
      let q : ℕ := L * L
      let P_bd : ℝ := C_K ^ 2 * (q : ℝ) * H₀ ^ (6 * L * M₀)
      let R : ℝ := (4 * (t : ℝ) + 1) * (B_y * (M : ℝ))
      (1 : ℝ) ≤
        ((q : ℝ) * P_bd * H₀ ^ (6 * L * M)) ^ d *
          Real.exp ((L : ℝ) * B_x * R) *
          (1 / (2 * (t : ℝ))) ^ (M * (M * M))) :
    False := by
  let M₀ : ℕ := t ^ 2
  let L : ℕ := 2 * t ^ 3
  let q : ℕ := L * L
  let P_bd : ℝ := C_K ^ 2 * (q : ℝ) * H₀ ^ (6 * L * M₀)
  let R : ℝ := (4 * (t : ℝ) + 1) * (B_y * (M : ℝ))
  let M3 : ℝ := (M : ℝ) * ((M : ℝ) * (M : ℝ))
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_ge2_R : (2 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.mpr ht_ge2
  have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by linarith
  have hM₀_pos : 0 < M₀ := pow_pos (by omega) 2
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hL_pos hL_pos)
  have hM_pos_N : 0 < M := lt_of_lt_of_le hM₀_pos hM_ge
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos_N
  have hM_ge_t2 : (t : ℝ) ^ 2 ≤ (M : ℝ) := by exact_mod_cast hM_ge
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by nlinarith only [ht_ge1, hM_ge_t2]
  have hM3_pos : 0 < M3 := by dsimp only [M3]; positivity
  have hM3_ge1 : 1 ≤ M3 := by dsimp only [M3]; nlinarith only [hM_ge1]
  have hC_K_pos : 0 < C_K := lt_of_lt_of_le zero_lt_one hC_K_ge1
  have hH₀_pos : 0 < H₀ := lt_of_lt_of_le zero_lt_one hH₀_ge1
  have hlogCK_nn : 0 ≤ Real.log C_K := Real.log_nonneg hC_K_ge1
  have hlogH₀_nn : 0 ≤ Real.log H₀ := Real.log_nonneg hH₀_ge1
  have hP_pos : 0 < P_bd := by dsimp only [P_bd]; positivity
  have hbase_pos : 0 < (q : ℝ) * P_bd * H₀ ^ (6 * L * M) := by positivity
  have hrhs_pos :
      0 < ((q : ℝ) * P_bd * H₀ ^ (6 * L * M)) ^ d *
            Real.exp ((L : ℝ) * B_x * R) *
            (1 / (2 * (t : ℝ))) ^ (M * (M * M)) := by positivity
  -- Take `Real.log` of `1 ≤ RHS`.
  have hlog_nonneg :
      0 ≤ Real.log (((q : ℝ) * P_bd * H₀ ^ (6 * L * M)) ^ d *
            Real.exp ((L : ℝ) * B_x * R) *
            (1 / (2 * (t : ℝ))) ^ (M * (M * M))) := by
    rw [← Real.log_one]
    exact Real.log_le_log zero_lt_one hcomb
  have hlog_expand :
      Real.log (((q : ℝ) * P_bd * H₀ ^ (6 * L * M)) ^ d *
            Real.exp ((L : ℝ) * B_x * R) *
            (1 / (2 * (t : ℝ))) ^ (M * (M * M))) =
      (d : ℝ) * (2 * Real.log C_K + 2 * Real.log (q : ℝ) +
          ((6 * L * M₀ : ℕ) : ℝ) * Real.log H₀ + ((6 * L * M : ℕ) : ℝ) * Real.log H₀) +
        (L : ℝ) * B_x * R - M3 * Real.log (2 * (t : ℝ)) := by
    have hinv_ne : (1 / (2 * (t : ℝ))) ^ (M * (M * M)) ≠ 0 := by positivity
    rw [Real.log_mul (by positivity) hinv_ne,
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_pow, Real.log_exp, Real.log_pow, one_div, Real.log_inv]
    have hlog_base :
        Real.log ((q : ℝ) * P_bd * H₀ ^ (6 * L * M)) =
        2 * Real.log C_K + 2 * Real.log (q : ℝ) +
          ((6 * L * M₀ : ℕ) : ℝ) * Real.log H₀ + ((6 * L * M : ℕ) : ℝ) * Real.log H₀ := by
      dsimp only [P_bd]
      rw [Real.log_mul (by positivity) (pow_pos hH₀_pos _).ne',
        Real.log_mul hq_pos.ne' (by positivity),
        Real.log_mul (by positivity) (pow_pos hH₀_pos _).ne',
        Real.log_mul (pow_pos hC_K_pos 2).ne' hq_pos.ne',
        Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast
      ring
    rw [hlog_base]
    have hM3_cast : ((M * (M * M) : ℕ) : ℝ) = M3 := by dsimp only [M3]; push_cast; rfl
    rw [hM3_cast]
    ring
  rw [hlog_expand] at hlog_nonneg
  -- Bound each positive term by a constant multiple of `M3`.
  have ht_le_M : (t : ℝ) ≤ (M : ℝ) := by nlinarith only [ht_ge1, hM_ge_t2]
  have ht_le_M3 : (t : ℝ) ≤ M3 := by
    dsimp only [M3]
    nlinarith only [ht_le_M, hM_ge1]
  have ht4_le_M2 : (t : ℝ) ^ 4 ≤ (M : ℝ) * (M : ℝ) := by
    have h1 : (t : ℝ) ^ 4 = ((t : ℝ) ^ 2) * ((t : ℝ) ^ 2) := by ring
    rw [h1]
    nlinarith only [hM_ge_t2, ht_pos]
  have ht4M_le_M3 : (t : ℝ) ^ 4 * (M : ℝ) ≤ M3 := by
    dsimp only [M3]
    nlinarith only [ht4_le_M2, hM_pos]
  have ht3M_le_M3 : (t : ℝ) ^ 3 * (M : ℝ) ≤ M3 := by
    have h34 : (t : ℝ) ^ 3 ≤ (t : ℝ) ^ 4 := by
      have : (t : ℝ) ^ 3 * 1 ≤ (t : ℝ) ^ 3 * (t : ℝ) :=
        mul_le_mul_of_nonneg_left ht_ge1 (pow_nonneg ht_pos.le 3)
      linarith [show (t : ℝ) ^ 3 * (t : ℝ) = (t : ℝ) ^ 4 by ring]
    nlinarith only [h34, ht4M_le_M3, hM_pos]
  have ht5_le_M3 : (t : ℝ) ^ 5 ≤ M3 := by
    have h5 : (t : ℝ) ^ 5 = (t : ℝ) ^ 3 * (t : ℝ) ^ 2 := by ring
    rw [h5]
    have h1 : (t : ℝ) ^ 3 * (t : ℝ) ^ 2 ≤ (t : ℝ) ^ 3 * (M : ℝ) :=
      mul_le_mul_of_nonneg_left hM_ge_t2 (pow_nonneg ht_pos.le 3)
    linarith
  have hlogq_le : 2 * Real.log (q : ℝ) ≤ 20 * M3 := by
    have hq_eq : (q : ℝ) = 4 * (t : ℝ) ^ 6 := by
      dsimp only [q, L]
      push_cast
      ring
    rw [hq_eq, Real.log_mul (by norm_num) (pow_pos ht_pos 6).ne', Real.log_pow]
    have hlog4 : Real.log (4 : ℝ) ≤ 4 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have hlogt : Real.log (t : ℝ) ≤ (t : ℝ) := (Real.log_le_sub_one_of_pos ht_pos).trans (by linarith)
    push_cast
    nlinarith only [hlog4, hlogt, ht_le_M3, hM3_ge1]
  have hLM₀_le : ((6 * L * M₀ : ℕ) : ℝ) * Real.log H₀ ≤ (12 * Real.log H₀) * M3 := by
    have heq : ((6 * L * M₀ : ℕ) : ℝ) = 12 * (t : ℝ) ^ 5 := by
      dsimp only [L, M₀]
      push_cast
      ring
    rw [heq]
    nlinarith only [ht5_le_M3, hlogH₀_nn]
  have hLM_le : ((6 * L * M : ℕ) : ℝ) * Real.log H₀ ≤ (12 * Real.log H₀) * M3 := by
    have heq : ((6 * L * M : ℕ) : ℝ) = 12 * ((t : ℝ) ^ 3 * (M : ℝ)) := by
      dsimp only [L]
      push_cast
      ring
    rw [heq]
    nlinarith only [ht3M_le_M3, hlogH₀_nn]
  have hLR_le : (L : ℝ) * B_x * R ≤ (10 * B_x * B_y) * M3 := by
    have h41 : 4 * (t : ℝ) + 1 ≤ 5 * (t : ℝ) := by linarith
    have hL_cast : (L : ℝ) = 2 * (t : ℝ) ^ 3 := by dsimp only [L]; push_cast; ring
    have hstep1 : (L : ℝ) * R ≤ 10 * B_y * M3 := by
      dsimp only [R]
      rw [hL_cast]
      have h1 : 2 * (t : ℝ) ^ 3 * ((4 * (t : ℝ) + 1) * (B_y * (M : ℝ))) ≤
          2 * (t : ℝ) ^ 3 * ((5 * (t : ℝ)) * (B_y * (M : ℝ))) := by
        gcongr
      have h2 : 2 * (t : ℝ) ^ 3 * ((5 * (t : ℝ)) * (B_y * (M : ℝ))) =
          10 * B_y * ((t : ℝ) ^ 4 * (M : ℝ)) := by ring
      rw [h2] at h1
      have h3 : 10 * B_y * ((t : ℝ) ^ 4 * (M : ℝ)) ≤ 10 * B_y * M3 := by
        have : 0 ≤ 10 * B_y := by linarith
        exact mul_le_mul_of_nonneg_left ht4M_le_M3 this
      linarith
    calc (L : ℝ) * B_x * R = B_x * ((L : ℝ) * R) := by ring
      _ ≤ B_x * (10 * B_y * M3) := mul_le_mul_of_nonneg_left hstep1 hBx_nn
      _ = (10 * B_x * B_y) * M3 := by ring
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hterm_d :
      (d : ℝ) * (2 * Real.log C_K + 2 * Real.log (q : ℝ) +
          ((6 * L * M₀ : ℕ) : ℝ) * Real.log H₀ + ((6 * L * M : ℕ) : ℝ) * Real.log H₀) ≤
      ((d : ℝ) * (2 * Real.log C_K + 20 + 24 * Real.log H₀)) * M3 := by
    have hinner :
        2 * Real.log C_K + 2 * Real.log (q : ℝ) +
          ((6 * L * M₀ : ℕ) : ℝ) * Real.log H₀ + ((6 * L * M : ℕ) : ℝ) * Real.log H₀ ≤
        (2 * Real.log C_K + 20 + 24 * Real.log H₀) * M3 := by
      have hCK_le : 2 * Real.log C_K ≤ (2 * Real.log C_K) * M3 := by
        nlinarith only [hlogCK_nn, hM3_ge1]
      linarith
    calc _ ≤ (d : ℝ) * ((2 * Real.log C_K + 20 + 24 * Real.log H₀) * M3) :=
          mul_le_mul_of_nonneg_left hinner hd_nn
      _ = ((d : ℝ) * (2 * Real.log C_K + 20 + 24 * Real.log H₀)) * M3 := by ring
  have hfinal_lt :
      ((d : ℝ) * (2 * Real.log C_K + 20 + 24 * Real.log H₀) + 10 * B_x * B_y) * M3 <
      Real.log (2 * (t : ℝ)) * M3 := by
    have hlt1 : (d : ℝ) * (2 * Real.log C_K + 20 + 24 * Real.log H₀) + 10 * B_x * B_y <
        Real.log (2 * (t : ℝ)) := by linarith
    exact mul_lt_mul_of_pos_right hlt1 hM3_pos
  linarith

/-! ## Section 3: Main Silver Theorems (`T1.4a` and `T1.4b`) -/

/-- **T1.4a (Silver — Six Exponentials Theorem, Lang 1966 / Ramachandra 1967/68):**
If `x : Fin 2 → ℂ` and `y : Fin 3 → ℂ` are each `ℚ`-linearly independent, then at least one
of the six exponentials `Complex.exp (x i * y j)` is transcendental over `ℚ`. -/
theorem t1_4a : PiTower.FrozenRound3.T_T1_4a := by
  unfold PiTower.FrozenRound3.T_T1_4a
  classical
  intro x y hx hy
  by_contra hall_alg
  push Not at hall_alg
  have hα : ∀ (i : Fin 2) (j : Fin 3), IsAlgebraic ℚ (Complex.exp (x i * y j)) := by
    intro i j
    have hnot := hall_alg i j
    unfold Transcendental at hnot
    exact not_not.mp hnot
  let α : Fin 2 → Fin 3 → ℂ := fun i j => Complex.exp (x i * y j)
  -- Step 1: Adjoin the 6 algebraic values `α i j` to form a number field `K ⊆ ℂ`.
  let S_gen : Set ℂ := {α 0 0, α 0 1, α 0 2, α 1 0, α 1 1, α 1 2}
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ S_gen
  have hfin_K : FiniteDimensional ℚ K := by
    refine IntermediateField.finiteDimensional_adjoin (S := S_gen) ?_
    rintro z (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact (hα 0 0).isIntegral
    · exact (hα 0 1).isIntegral
    · exact (hα 0 2).isIntegral
    · exact (hα 1 0).isIntegral
    · exact (hα 1 1).isIntegral
    · exact (hα 1 2).isIntegral
  have : FiniteDimensional ℚ K := hfin_K
  have : NumberField K := NumberField.mk
  let ι_C : K →+* ℂ := K.val.toRingHom
  have hα_mem_K : ∀ (i : Fin 2) (j : Fin 3), α i j ∈ K := by
    intro i j
    refine IntermediateField.subset_adjoin ℚ S_gen ?_
    fin_cases i <;> fin_cases j <;> simp [S_gen]
  let αK : Fin 2 → Fin 3 → K := fun i j => ⟨α i j, hα_mem_K i j⟩
  -- Clear all 6 denominators simultaneously with a single positive integer `q₀ ≥ 1`.
  obtain ⟨q00, hq00, hint00⟩ := exists_pos_nat_mul_isIntegral (αK 0 0) (hα 0 0)
  obtain ⟨q01, hq01, hint01⟩ := exists_pos_nat_mul_isIntegral (αK 0 1) (hα 0 1)
  obtain ⟨q02, hq02, hint02⟩ := exists_pos_nat_mul_isIntegral (αK 0 2) (hα 0 2)
  obtain ⟨q10, hq10, hint10⟩ := exists_pos_nat_mul_isIntegral (αK 1 0) (hα 1 0)
  obtain ⟨q11, hq11, hint11⟩ := exists_pos_nat_mul_isIntegral (αK 1 1) (hα 1 1)
  obtain ⟨q12, hq12, hint12⟩ := exists_pos_nat_mul_isIntegral (αK 1 2) (hα 1 2)
  let q₀ : ℕ := q00 * q01 * q02 * q10 * q11 * q12
  have hq₀_ge1 : 1 ≤ q₀ := by
    dsimp only [q₀]
    have : 0 < q00 * q01 * q02 * q10 * q11 * q12 := by positivity
    omega
  have hmul_int : ∀ (i : Fin 2) (j : Fin 3), IsIntegral ℤ ((q₀ : K) * αK i j) := by
    intro i j
    fin_cases i <;> fin_cases j
    · change IsIntegral ℤ ((q₀ : K) * αK 0 0)
      have heq : (q₀ : K) * αK 0 0 =
          ((q01 * q02 * q10 * q11 * q12 : ℕ) : K) * ((q00 : K) * αK 0 0) := by
        dsimp only [q₀]; push_cast; ring
      rw [heq]; exact IsIntegral.mul (isIntegral_natCast _) hint00
    · change IsIntegral ℤ ((q₀ : K) * αK 0 1)
      have heq : (q₀ : K) * αK 0 1 =
          ((q00 * q02 * q10 * q11 * q12 : ℕ) : K) * ((q01 : K) * αK 0 1) := by
        dsimp only [q₀]; push_cast; ring
      rw [heq]; exact IsIntegral.mul (isIntegral_natCast _) hint01
    · change IsIntegral ℤ ((q₀ : K) * αK 0 2)
      have heq : (q₀ : K) * αK 0 2 =
          ((q00 * q01 * q10 * q11 * q12 : ℕ) : K) * ((q02 : K) * αK 0 2) := by
        dsimp only [q₀]; push_cast; ring
      rw [heq]; exact IsIntegral.mul (isIntegral_natCast _) hint02
    · change IsIntegral ℤ ((q₀ : K) * αK 1 0)
      have heq : (q₀ : K) * αK 1 0 =
          ((q00 * q01 * q02 * q11 * q12 : ℕ) : K) * ((q10 : K) * αK 1 0) := by
        dsimp only [q₀]; push_cast; ring
      rw [heq]; exact IsIntegral.mul (isIntegral_natCast _) hint10
    · change IsIntegral ℤ ((q₀ : K) * αK 1 1)
      have heq : (q₀ : K) * αK 1 1 =
          ((q00 * q01 * q02 * q10 * q12 : ℕ) : K) * ((q11 : K) * αK 1 1) := by
        dsimp only [q₀]; push_cast; ring
      rw [heq]; exact IsIntegral.mul (isIntegral_natCast _) hint11
    · change IsIntegral ℤ ((q₀ : K) * αK 1 2)
      have heq : (q₀ : K) * αK 1 2 =
          ((q00 * q01 * q02 * q10 * q11 : ℕ) : K) * ((q12 : K) * αK 1 2) := by
        dsimp only [q₀]; push_cast; ring
      rw [heq]; exact IsIntegral.mul (isIntegral_natCast _) hint12
  let β_int : Fin 2 → Fin 3 → 𝓞 K := fun i j => ⟨(q₀ : K) * αK i j, hmul_int i j⟩
  have hβ_val : ∀ (i : Fin 2) (j : Fin 3),
      ι_C ((algebraMap (𝓞 K) K) (β_int i j)) = (q₀ : ℂ) * α i j := by
    intro i j
    change (((q₀ : K) * αK i j : K) : ℂ) = (q₀ : ℂ) * α i j
    simp [αK]
  -- Fixed constants depending only on `(K, x, y, q₀, β_int)`.
  obtain ⟨C_K, hC_K_ge1, hSiegel⟩ := exists_siegel_const_numberField K
  let d : ℕ := Module.finrank ℚ K
  have hd_pos : 0 < d := Module.finrank_pos
  let H₀ : ℝ := max 1 (max (q₀ : ℝ)
    (max (NumberField.house (β_int 0 0 : K))
      (max (NumberField.house (β_int 0 1 : K))
        (max (NumberField.house (β_int 0 2 : K))
          (max (NumberField.house (β_int 1 0 : K))
            (max (NumberField.house (β_int 1 1 : K))
              (NumberField.house (β_int 1 2 : K))))))))
  have hH₀_ge1 : 1 ≤ H₀ := le_max_left _ _
  have hq₀_le : (q₀ : ℝ) ≤ H₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hhouse_β_le : ∀ (i : Fin 2) (j : Fin 3), NumberField.house (β_int i j : K) ≤ H₀ := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [H₀, le_max_iff]
    · right; right; left; exact le_rfl
    · right; right; right; left; exact le_rfl
    · right; right; right; right; left; exact le_rfl
    · right; right; right; right; right; left; exact le_rfl
    · right; right; right; right; right; right; left; exact le_rfl
    · right; right; right; right; right; right; right; exact le_rfl
  let B_x : ℝ := ‖x 0‖ + ‖x 1‖
  have hBx_nn : 0 ≤ B_x := by dsimp only [B_x]; positivity
  let B_y : ℝ := 1 + ‖y 0‖ + ‖y 1‖ + ‖y 2‖
  have hBy_ge1 : 1 ≤ B_y := by
    dsimp only [B_y]; linarith [norm_nonneg (y 0), norm_nonneg (y 1), norm_nonneg (y 2)]
  -- Step 2: Choose large integer parameter `t ≥ 2` defeating the global constant `C_total`.
  let C_total : ℝ :=
    (d : ℝ) * (2 * Real.log C_K + 20 + 24 * Real.log H₀) + 10 * B_x * B_y + 1
  let t : ℕ := max 2 (Nat.floor (Real.exp C_total) + 1)
  have ht_ge2 : 2 ≤ t := le_max_left _ _
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hC_lt_log2t : C_total < Real.log (2 * (t : ℝ)) := by
    have h1 : Real.exp C_total < (Nat.floor (Real.exp C_total) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h2 : ((Nat.floor (Real.exp C_total) + 1 : ℕ) : ℝ) ≤ (t : ℝ) :=
      Nat.cast_le.mpr (le_max_right _ _)
    push_cast at h2
    have h3 : Real.exp C_total < 2 * (t : ℝ) := by linarith
    have h4 := Real.log_lt_log (Real.exp_pos C_total) h3
    rwa [Real.log_exp] at h4
  let M₀ : ℕ := t ^ 2
  let L : ℕ := 2 * t ^ 3
  let q : ℕ := L * L
  have hM₀_pos : 0 < M₀ := pow_pos (by omega) 2
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hq_pos : 0 < q := Nat.mul_pos hL_pos hL_pos
  -- Step 3: Cleared monomial family in `𝓞 K`, its house bound, and its evaluation identity in `ℂ`.
  let monom : ℕ → ℕ → ℕ → ℕ → (Fin L × Fin L) → 𝓞 K := fun M_bd n₀ n₁ n₂ k =>
    (q₀ : 𝓞 K) ^ (6 * L * M_bd - (k.1.1 + k.2.1) * (n₀ + n₁ + n₂)) *
    β_int 0 0 ^ (k.1.1 * n₀) * β_int 0 1 ^ (k.1.1 * n₁) * β_int 0 2 ^ (k.1.1 * n₂) *
    β_int 1 0 ^ (k.2.1 * n₀) * β_int 1 1 ^ (k.2.1 * n₁) * β_int 1 2 ^ (k.2.1 * n₂)
  have hdeg_le : ∀ (M_bd n₀ n₁ n₂ : ℕ) (k : Fin L × Fin L),
      n₀ ≤ M_bd → n₁ ≤ M_bd → n₂ ≤ M_bd →
      (k.1.1 + k.2.1) * (n₀ + n₁ + n₂) ≤ 6 * L * M_bd := by
    intro M_bd n₀ n₁ n₂ k h0 h1 h2
    have hk0 : k.1.1 ≤ L := k.1.2.le
    have hk1 : k.2.1 ≤ L := k.2.2.le
    have hsumk : k.1.1 + k.2.1 ≤ 2 * L := by omega
    have hsumn : n₀ + n₁ + n₂ ≤ 3 * M_bd := by omega
    calc (k.1.1 + k.2.1) * (n₀ + n₁ + n₂)
        ≤ (2 * L) * (3 * M_bd) := Nat.mul_le_mul hsumk hsumn
      _ = 6 * L * M_bd := by ring
  have hhouse_monom : ∀ (M_bd n₀ n₁ n₂ : ℕ) (k : Fin L × Fin L),
      n₀ ≤ M_bd → n₁ ≤ M_bd → n₂ ≤ M_bd →
      NumberField.house ((algebraMap (𝓞 K) K) (monom M_bd n₀ n₁ n₂ k)) ≤
        H₀ ^ (6 * L * M_bd) := by
    intro M_bd n₀ n₁ n₂ k h0 h1 h2
    have hd_le := hdeg_le M_bd n₀ n₁ n₂ k h0 h1 h2
    have hhouse_q₀ : NumberField.house (q₀ : K) = (q₀ : ℝ) := by
      simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q₀)] using
        NumberField.house_intCast (K := K) (q₀ : ℤ)
    dsimp only [monom]
    simp only [map_mul, map_pow, map_natCast]
    have hnn : ∀ u : K, 0 ≤ NumberField.house u := NumberField.house_nonneg
    have hsplit : NumberField.house
        ((q₀ : K) ^ (6 * L * M_bd - (k.1.1 + k.2.1) * (n₀ + n₁ + n₂)) *
          (β_int 0 0 : K) ^ (k.1.1 * n₀) * (β_int 0 1 : K) ^ (k.1.1 * n₁) *
          (β_int 0 2 : K) ^ (k.1.1 * n₂) * (β_int 1 0 : K) ^ (k.2.1 * n₀) *
          (β_int 1 1 : K) ^ (k.2.1 * n₁) * (β_int 1 2 : K) ^ (k.2.1 * n₂)) ≤
        NumberField.house ((q₀ : K) ^ (6 * L * M_bd - (k.1.1 + k.2.1) * (n₀ + n₁ + n₂))) *
          NumberField.house ((β_int 0 0 : K) ^ (k.1.1 * n₀)) *
          NumberField.house ((β_int 0 1 : K) ^ (k.1.1 * n₁)) *
          NumberField.house ((β_int 0 2 : K) ^ (k.1.1 * n₂)) *
          NumberField.house ((β_int 1 0 : K) ^ (k.2.1 * n₀)) *
          NumberField.house ((β_int 1 1 : K) ^ (k.2.1 * n₁)) *
          NumberField.house ((β_int 1 2 : K) ^ (k.2.1 * n₂)) := by
      have s1 := NumberField.house_mul_le
        ((q₀ : K) ^ (6 * L * M_bd - (k.1.1 + k.2.1) * (n₀ + n₁ + n₂)) *
          (β_int 0 0 : K) ^ (k.1.1 * n₀) * (β_int 0 1 : K) ^ (k.1.1 * n₁) *
          (β_int 0 2 : K) ^ (k.1.1 * n₂) * (β_int 1 0 : K) ^ (k.2.1 * n₀) *
          (β_int 1 1 : K) ^ (k.2.1 * n₁))
        ((β_int 1 2 : K) ^ (k.2.1 * n₂))
      have s2 := NumberField.house_mul_le
        ((q₀ : K) ^ (6 * L * M_bd - (k.1.1 + k.2.1) * (n₀ + n₁ + n₂)) *
          (β_int 0 0 : K) ^ (k.1.1 * n₀) * (β_int 0 1 : K) ^ (k.1.1 * n₁) *
          (β_int 0 2 : K) ^ (k.1.1 * n₂) * (β_int 1 0 : K) ^ (k.2.1 * n₀))
        ((β_int 1 1 : K) ^ (k.2.1 * n₁))
      have s3 := NumberField.house_mul_le
        ((q₀ : K) ^ (6 * L * M_bd - (k.1.1 + k.2.1) * (n₀ + n₁ + n₂)) *
          (β_int 0 0 : K) ^ (k.1.1 * n₀) * (β_int 0 1 : K) ^ (k.1.1 * n₁) *
          (β_int 0 2 : K) ^ (k.1.1 * n₂))
        ((β_int 1 0 : K) ^ (k.2.1 * n₀))
      have s4 := NumberField.house_mul_le
        ((q₀ : K) ^ (6 * L * M_bd - (k.1.1 + k.2.1) * (n₀ + n₁ + n₂)) *
          (β_int 0 0 : K) ^ (k.1.1 * n₀) * (β_int 0 1 : K) ^ (k.1.1 * n₁))
        ((β_int 0 2 : K) ^ (k.1.1 * n₂))
      have s5 := NumberField.house_mul_le
        ((q₀ : K) ^ (6 * L * M_bd - (k.1.1 + k.2.1) * (n₀ + n₁ + n₂)) *
          (β_int 0 0 : K) ^ (k.1.1 * n₀))
        ((β_int 0 1 : K) ^ (k.1.1 * n₁))
      have s6 := NumberField.house_mul_le
        ((q₀ : K) ^ (6 * L * M_bd - (k.1.1 + k.2.1) * (n₀ + n₁ + n₂)))
        ((β_int 0 0 : K) ^ (k.1.1 * n₀))
      calc _ ≤ _ := s1
        _ ≤ _ := mul_le_mul_of_nonneg_right s2 (hnn _)
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right s3 (hnn _)) (hnn _)
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right s4 (hnn _)) (hnn _)) (hnn _)
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right s5 (hnn _))
              (hnn _)) (hnn _)) (hnn _)
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right s6 (hnn _)) (hnn _)) (hnn _)) (hnn _)) (hnn _)
    refine hsplit.trans ?_
    simp only [NumberField.house_pow, hhouse_q₀]
    have b0 : (q₀ : ℝ) ^ (6 * L * M_bd - (k.1.1 + k.2.1) * (n₀ + n₁ + n₂)) ≤
        H₀ ^ (6 * L * M_bd - (k.1.1 + k.2.1) * (n₀ + n₁ + n₂)) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hq₀_le _
    have b00 : NumberField.house (β_int 0 0 : K) ^ (k.1.1 * n₀) ≤ H₀ ^ (k.1.1 * n₀) :=
      pow_le_pow_left₀ (hnn _) (hhouse_β_le 0 0) _
    have b01 : NumberField.house (β_int 0 1 : K) ^ (k.1.1 * n₁) ≤ H₀ ^ (k.1.1 * n₁) :=
      pow_le_pow_left₀ (hnn _) (hhouse_β_le 0 1) _
    have b02 : NumberField.house (β_int 0 2 : K) ^ (k.1.1 * n₂) ≤ H₀ ^ (k.1.1 * n₂) :=
      pow_le_pow_left₀ (hnn _) (hhouse_β_le 0 2) _
    have b10 : NumberField.house (β_int 1 0 : K) ^ (k.2.1 * n₀) ≤ H₀ ^ (k.2.1 * n₀) :=
      pow_le_pow_left₀ (hnn _) (hhouse_β_le 1 0) _
    have b11 : NumberField.house (β_int 1 1 : K) ^ (k.2.1 * n₁) ≤ H₀ ^ (k.2.1 * n₁) :=
      pow_le_pow_left₀ (hnn _) (hhouse_β_le 1 1) _
    have b12 : NumberField.house (β_int 1 2 : K) ^ (k.2.1 * n₂) ≤ H₀ ^ (k.2.1 * n₂) :=
      pow_le_pow_left₀ (hnn _) (hhouse_β_le 1 2) _
    have hmul_le :
        (q₀ : ℝ) ^ (6 * L * M_bd - (k.1.1 + k.2.1) * (n₀ + n₁ + n₂)) *
          NumberField.house (β_int 0 0 : K) ^ (k.1.1 * n₀) *
          NumberField.house (β_int 0 1 : K) ^ (k.1.1 * n₁) *
          NumberField.house (β_int 0 2 : K) ^ (k.1.1 * n₂) *
          NumberField.house (β_int 1 0 : K) ^ (k.2.1 * n₀) *
          NumberField.house (β_int 1 1 : K) ^ (k.2.1 * n₁) *
          NumberField.house (β_int 1 2 : K) ^ (k.2.1 * n₂) ≤
        H₀ ^ (6 * L * M_bd - (k.1.1 + k.2.1) * (n₀ + n₁ + n₂)) *
          H₀ ^ (k.1.1 * n₀) * H₀ ^ (k.1.1 * n₁) * H₀ ^ (k.1.1 * n₂) *
          H₀ ^ (k.2.1 * n₀) * H₀ ^ (k.2.1 * n₁) * H₀ ^ (k.2.1 * n₂) := by
      have hpnn : ∀ (u : K) (e : ℕ), 0 ≤ NumberField.house u ^ e := fun u e => pow_nonneg (hnn u) e
      have hHnn : ∀ e : ℕ, 0 ≤ H₀ ^ e := fun e => pow_nonneg (by linarith only [hH₀_ge1]) e
      exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul b0 b00
        (hpnn _ _) (hHnn _)) b01
        (hpnn _ _) (mul_nonneg (hHnn _) (hHnn _))) b02
        (hpnn _ _) (mul_nonneg (mul_nonneg (hHnn _) (hHnn _)) (hHnn _))) b10
        (hpnn _ _) (mul_nonneg (mul_nonneg (mul_nonneg (hHnn _) (hHnn _)) (hHnn _)) (hHnn _))) b11
        (hpnn _ _) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hHnn _) (hHnn _)) (hHnn _))
          (hHnn _)) (hHnn _))) b12
        (hpnn _ _) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hHnn _) (hHnn _))
          (hHnn _)) (hHnn _)) (hHnn _)) (hHnn _))
    refine hmul_le.trans (le_of_eq ?_)
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    have hsum_eq :
        k.1.1 * n₀ + k.1.1 * n₁ + k.1.1 * n₂ + k.2.1 * n₀ + k.2.1 * n₁ + k.2.1 * n₂ =
        (k.1.1 + k.2.1) * (n₀ + n₁ + n₂) := by ring
    omega
  have heval_monom : ∀ (M_bd n₀ n₁ n₂ : ℕ) (k : Fin L × Fin L),
      n₀ ≤ M_bd → n₁ ≤ M_bd → n₂ ≤ M_bd →
      ι_C ((algebraMap (𝓞 K) K) (monom M_bd n₀ n₁ n₂ k)) =
        (q₀ : ℂ) ^ (6 * L * M_bd) *
          Complex.exp (((k.1.1 : ℂ) * x 0 + (k.2.1 : ℂ) * x 1) *
            ((n₀ : ℂ) * y 0 + (n₁ : ℂ) * y 1 + (n₂ : ℂ) * y 2)) := by
    intro M_bd n₀ n₁ n₂ k h0 h1 h2
    have hd_le := hdeg_le M_bd n₀ n₁ n₂ k h0 h1 h2
    dsimp only [monom]
    simp only [map_mul, map_pow, map_natCast, hβ_val, mul_pow]
    have hq_exp :
        (q₀ : ℂ) ^ (6 * L * M_bd - (k.1.1 + k.2.1) * (n₀ + n₁ + n₂)) *
          (q₀ : ℂ) ^ (k.1.1 * n₀) * (q₀ : ℂ) ^ (k.1.1 * n₁) * (q₀ : ℂ) ^ (k.1.1 * n₂) *
          (q₀ : ℂ) ^ (k.2.1 * n₀) * (q₀ : ℂ) ^ (k.2.1 * n₁) * (q₀ : ℂ) ^ (k.2.1 * n₂) =
        (q₀ : ℂ) ^ (6 * L * M_bd) := by
      rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
      congr 1
      have hsum_eq :
          k.1.1 * n₀ + k.1.1 * n₁ + k.1.1 * n₂ + k.2.1 * n₀ + k.2.1 * n₁ + k.2.1 * n₂ =
          (k.1.1 + k.2.1) * (n₀ + n₁ + n₂) := by ring
      omega
    have hα_exp :
        α 0 0 ^ (k.1.1 * n₀) * α 0 1 ^ (k.1.1 * n₁) * α 0 2 ^ (k.1.1 * n₂) *
          α 1 0 ^ (k.2.1 * n₀) * α 1 1 ^ (k.2.1 * n₁) * α 1 2 ^ (k.2.1 * n₂) =
        Complex.exp (((k.1.1 : ℂ) * x 0 + (k.2.1 : ℂ) * x 1) *
          ((n₀ : ℂ) * y 0 + (n₁ : ℂ) * y 1 + (n₂ : ℂ) * y 2)) := by
      dsimp only [α]
      simp only [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc (q₀ : ℂ) ^ (6 * L * M_bd - (k.1.1 + k.2.1) * (n₀ + n₁ + n₂)) *
            ((q₀ : ℂ) ^ (k.1.1 * n₀) * α 0 0 ^ (k.1.1 * n₀)) *
            ((q₀ : ℂ) ^ (k.1.1 * n₁) * α 0 1 ^ (k.1.1 * n₁)) *
            ((q₀ : ℂ) ^ (k.1.1 * n₂) * α 0 2 ^ (k.1.1 * n₂)) *
            ((q₀ : ℂ) ^ (k.2.1 * n₀) * α 1 0 ^ (k.2.1 * n₀)) *
            ((q₀ : ℂ) ^ (k.2.1 * n₁) * α 1 1 ^ (k.2.1 * n₁)) *
            ((q₀ : ℂ) ^ (k.2.1 * n₂) * α 1 2 ^ (k.2.1 * n₂))
        = ((q₀ : ℂ) ^ (6 * L * M_bd - (k.1.1 + k.2.1) * (n₀ + n₁ + n₂)) *
            (q₀ : ℂ) ^ (k.1.1 * n₀) * (q₀ : ℂ) ^ (k.1.1 * n₁) * (q₀ : ℂ) ^ (k.1.1 * n₂) *
            (q₀ : ℂ) ^ (k.2.1 * n₀) * (q₀ : ℂ) ^ (k.2.1 * n₁) * (q₀ : ℂ) ^ (k.2.1 * n₂)) *
          (α 0 0 ^ (k.1.1 * n₀) * α 0 1 ^ (k.1.1 * n₁) * α 0 2 ^ (k.1.1 * n₂) *
            α 1 0 ^ (k.2.1 * n₀) * α 1 1 ^ (k.2.1 * n₁) * α 1 2 ^ (k.2.1 * n₂)) := by ring
      _ = (q₀ : ℂ) ^ (6 * L * M_bd) *
            Complex.exp (((k.1.1 : ℂ) * x 0 + (k.2.1 : ℂ) * x 1) *
              ((n₀ : ℂ) * y 0 + (n₁ : ℂ) * y 1 + (n₂ : ℂ) * y 2)) := by
          rw [hq_exp, hα_exp]
  -- Step 4: Solve the homogeneous Siegel linear system over `𝓞 K` on `(Fin M₀)³`.
  let a : Matrix (Fin M₀ × Fin M₀ × Fin M₀) (Fin L × Fin L) (𝓞 K) :=
    fun n k => monom M₀ n.1.1 n.2.1.1 n.2.2.1 k
  have ha_ne : a ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 (⟨0, hM₀_pos⟩, ⟨0, hM₀_pos⟩, ⟨0, hM₀_pos⟩))
      (⟨0, hL_pos⟩, ⟨0, hL_pos⟩)
    have hval := congrArg (algebraMap (𝓞 K) K) h00
    simp only [a, monom, Matrix.zero_apply, map_zero, map_pow, map_natCast,
      add_zero, mul_zero, Nat.sub_zero, pow_zero, mul_one] at hval
    have hq₀_ne : (q₀ : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact pow_ne_zero _ hq₀_ne hval
  let p_eq : ℕ := M₀ * (M₀ * M₀)
  have hp_pos : 0 < p_eq := Nat.mul_pos hM₀_pos (Nat.mul_pos hM₀_pos hM₀_pos)
  have hpq : p_eq < q := by
    have hp_val : p_eq = t ^ 6 := by dsimp only [p_eq, M₀]; ring
    have hq_val : q = 4 * t ^ 6 := by dsimp only [q, L]; ring
    have ht6_pos : 0 < t ^ 6 := pow_pos (by omega) 6
    omega
  let A_bd : ℝ := H₀ ^ (6 * L * M₀)
  have hA_ge1 : 1 ≤ A_bd := one_le_pow₀ hH₀_ge1
  have habs_a : ∀ n k, NumberField.house ((algebraMap (𝓞 K) K) (a n k)) ≤ A_bd :=
    fun n k => hhouse_monom M₀ n.1.1 n.2.1.1 n.2.2.1 k n.1.2.le n.2.1.2.le n.2.2.2.le
  obtain ⟨ξ, hξ_ne, hξ_mul, hξ_bd⟩ := hSiegel a ha_ne hp_pos hpq
    (by simp [p_eq]) (by simp [q]) hA_ge1 habs_a
  let P_bd : ℝ := C_K ^ 2 * (q : ℝ) * A_bd
  have hP_ge1 : 1 ≤ P_bd := by
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq_pos
    have h1 : 1 ≤ C_K ^ 2 := one_le_pow₀ hC_K_ge1
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 hq_ge1) hA_ge1
  have hξ_house : ∀ k, NumberField.house ((algebraMap (𝓞 K) K) (ξ k)) ≤ P_bd := by
    intro k
    have hexp_le1 : (p_eq : ℝ) / ((q : ℝ) - (p_eq : ℝ)) ≤ 1 := by
      have hp_val : (p_eq : ℝ) = (t : ℝ) ^ 6 := by dsimp only [p_eq, M₀]; push_cast; ring
      have hq_val : (q : ℝ) = 4 * (t : ℝ) ^ 6 := by dsimp only [q, L]; push_cast; ring
      have ht6_pos : (0 : ℝ) < (t : ℝ) ^ 6 := pow_pos ht_pos 6
      rw [hp_val, hq_val, div_le_one (by linarith)]
      linarith
    have hbase_ge1 : 1 ≤ C_K * (q : ℝ) * A_bd := by
      have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq_pos
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC_K_ge1 hq_ge1) hA_ge1
    calc NumberField.house ((algebraMap (𝓞 K) K) (ξ k))
        ≤ C_K * (C_K * (q : ℝ) * A_bd) ^ ((p_eq : ℝ) / ((q : ℝ) - (p_eq : ℝ))) := hξ_bd k
      _ ≤ C_K * (C_K * (q : ℝ) * A_bd) ^ (1 : ℝ) := by
          gcongr
      _ = P_bd := by rw [Real.rpow_one]; dsimp only [P_bd]; ring
  -- Step 5: Define the auxiliary exponential sum `f` and locate the minimal non-vanishing radius `M ≥ M₀`.
  let coeff : Fin L × Fin L → ℂ := fun k => ι_C ((algebraMap (𝓞 K) K) (ξ k))
  let f : ℂ → ℂ := fun z =>
    ∑ k : Fin L × Fin L, coeff k * Complex.exp (((k.1.1 : ℂ) * x 0 + (k.2.1 : ℂ) * x 1) * z)
  have hf_diff : Differentiable ℂ f := by
    unfold f
    fun_prop
  have hcoeff_ne : ∃ k : Fin L × Fin L, coeff k ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hξ_ne
    funext k
    simpa [coeff, ι_C] using hall k
  have heval_sum : ∀ (M_bd n₀ n₁ n₂ : ℕ), n₀ ≤ M_bd → n₁ ≤ M_bd → n₂ ≤ M_bd →
      ι_C ((algebraMap (𝓞 K) K) (∑ k : Fin L × Fin L, ξ k * monom M_bd n₀ n₁ n₂ k)) =
      (q₀ : ℂ) ^ (6 * L * M_bd) * f ((n₀ : ℂ) * y 0 + (n₁ : ℂ) * y 1 + (n₂ : ℂ) * y 2) := by
    intro M_bd n₀ n₁ n₂ h0 h1 h2
    simp only [map_sum, map_mul, f, coeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [heval_monom M_bd n₀ n₁ n₂ k h0 h1 h2]
    ring
  have hf_zero_M₀ : ∀ n₀ n₁ n₂ : ℕ, n₀ < M₀ → n₁ < M₀ → n₂ < M₀ →
      f ((n₀ : ℂ) * y 0 + (n₁ : ℂ) * y 1 + (n₂ : ℂ) * y 2) = 0 := by
    intro n₀ n₁ n₂ h0 h1 h2
    have hmul0 := congrFun hξ_mul (⟨n₀, h0⟩, ⟨n₁, h1⟩, ⟨n₂, h2⟩)
    simp only [Pi.zero_apply] at hmul0
    have hsum0 : (∑ k : Fin L × Fin L, ξ k * monom M₀ n₀ n₁ n₂ k) = 0 := by
      rw [← hmul0]
      change ∑ k : Fin L × Fin L, ξ k * monom M₀ n₀ n₁ n₂ k =
        ∑ k : Fin L × Fin L, monom M₀ n₀ n₁ n₂ k * ξ k
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hval := heval_sum M₀ n₀ n₁ n₂ h0.le h1.le h2.le
    rw [hsum0, map_zero, map_zero] at hval
    have hq_ne : (q₀ : ℂ) ^ (6 * L * M₀) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
    exact (mul_eq_zero.mp hval.symm).resolve_left hq_ne
  have hex_M : ∃ M : ℕ, ∃ n₀ ≤ M, ∃ n₁ ≤ M, ∃ n₂ ≤ M,
      f ((n₀ : ℂ) * y 0 + (n₁ : ℂ) * y 1 + (n₂ : ℂ) * y 2) ≠ 0 := by
    obtain ⟨n₀, n₁, n₂, hne⟩ := exp_sum_ne_zero_on_grid3 hx hy coeff hcoeff_ne
    exact ⟨max n₀ (max n₁ n₂), n₀, le_max_left _ _, n₁,
      (le_max_left _ _).trans (le_max_right _ _), n₂,
      (le_max_right _ _).trans (le_max_right _ _), hne⟩
  let M : ℕ := Nat.find hex_M
  obtain ⟨n₀s, hn₀s, n₁s, hn₁s, n₂s, hn₂s, hfz_star_ne⟩ := Nat.find_spec hex_M
  have hM_ge_M₀ : M₀ ≤ M := by
    by_contra hlt
    push Not at hlt
    exact hfz_star_ne (hf_zero_M₀ n₀s n₁s n₂s (lt_of_le_of_lt hn₀s hlt)
      (lt_of_le_of_lt hn₁s hlt) (lt_of_le_of_lt hn₂s hlt))
  have hM_pos : 0 < M := lt_of_lt_of_le hM₀_pos hM_ge_M₀
  have hM_ge1 : 1 ≤ M := hM_pos
  have hf_zero_M : ∀ n₀ n₁ n₂ : ℕ, n₀ < M → n₁ < M → n₂ < M →
      f ((n₀ : ℂ) * y 0 + (n₁ : ℂ) * y 1 + (n₂ : ℂ) * y 2) = 0 := by
    intro n₀ n₁ n₂ h0 h1 h2
    by_contra hne
    exact Nat.find_min hex_M (Nat.sub_lt hM_pos Nat.one_pos)
      ⟨n₀, by omega, n₁, by omega, n₂, by omega, hne⟩
  -- Step 6: Build the nonzero algebraic integer `η : 𝓞 K` at `(n₀s, n₁s, n₂s)` and bound `house η`.
  let η : 𝓞 K := ∑ k : Fin L × Fin L, ξ k * monom M n₀s n₁s n₂s k
  let z_star : ℂ := (n₀s : ℂ) * y 0 + (n₁s : ℂ) * y 1 + (n₂s : ℂ) * y 2
  have hη_val : ι_C ((algebraMap (𝓞 K) K) η) = (q₀ : ℂ) ^ (6 * L * M) * f z_star :=
    heval_sum M n₀s n₁s n₂s hn₀s hn₁s hn₂s
  have hη_K_ne : ((algebraMap (𝓞 K) K) η) ≠ 0 := by
    intro h0
    have h1 := congrArg ι_C h0
    rw [map_zero, hη_val] at h1
    have hq_ne : (q₀ : ℂ) ^ (6 * L * M) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
    exact hfz_star_ne ((mul_eq_zero.mp h1).resolve_left hq_ne)
  have hhouse_η :
      NumberField.house ((algebraMap (𝓞 K) K) η) ≤ (q : ℝ) * P_bd * H₀ ^ (6 * L * M) := by
    dsimp only [η]
    rw [map_sum]
    calc NumberField.house (∑ k : Fin L × Fin L, (algebraMap (𝓞 K) K) (ξ k * monom M n₀s n₁s n₂s k))
        ≤ ∑ k : Fin L × Fin L,
            NumberField.house ((algebraMap (𝓞 K) K) (ξ k * monom M n₀s n₁s n₂s k)) :=
          NumberField.house_sum_le_sum_house _ _
      _ ≤ ∑ _k : Fin L × Fin L, P_bd * H₀ ^ (6 * L * M) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [map_mul]
          refine (NumberField.house_mul_le _ _).trans ?_
          exact mul_le_mul (hξ_house k) (hhouse_monom M n₀s n₁s n₂s k hn₀s hn₁s hn₂s)
            (NumberField.house_nonneg _) (by linarith)
      _ = (q : ℝ) * P_bd * H₀ ^ (6 * L * M) := by
          simp [q, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  -- Step 7: Analytic upper bound on `‖f z_star‖` via Schwarz interpolation on `M³` zeros.
  let g3 : ℕ × ℕ × ℕ → ℂ := fun n => (n.1 : ℂ) * y 0 + (n.2.1 : ℂ) * y 1 + (n.2.2 : ℂ) * y 2
  let S : Finset ℂ := (Finset.range M ×ˢ (Finset.range M ×ˢ Finset.range M)).image g3
  have hS_card : S.card = M * (M * M) := by
    rw [Finset.card_image_of_injective _ (linComb3_nat_injective hy), Finset.card_product,
      Finset.card_product, Finset.card_range]
  let r : ℝ := B_y * (M : ℝ)
  let R : ℝ := (4 * (t : ℝ) + 1) * r
  have hM_pos_R : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hr_pos : 0 < r := mul_pos (lt_of_lt_of_le zero_lt_one hBy_ge1) hM_pos_R
  have hr_lt_R : r < R := lt_mul_of_one_lt_left hr_pos (by linarith only [ht_ge1])
  have hS_zero : ∀ w ∈ S, f w = 0 := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨⟨n₀, n₁, n₂⟩, hn, rfl⟩
    rcases Finset.mem_product.mp hn with ⟨hn₀, hn₁₂⟩
    rcases Finset.mem_product.mp hn₁₂ with ⟨hn₁, hn₂⟩
    exact hf_zero_M n₀ n₁ n₂ (Finset.mem_range.mp hn₀)
      (Finset.mem_range.mp hn₁) (Finset.mem_range.mp hn₂)
  have hS_norm : ∀ w ∈ S, ‖w‖ ≤ r := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨⟨n₀, n₁, n₂⟩, hn, rfl⟩
    rcases Finset.mem_product.mp hn with ⟨hn₀, hn₁₂⟩
    rcases Finset.mem_product.mp hn₁₂ with ⟨hn₁, hn₂⟩
    have h0 : (n₀ : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Finset.mem_range.mp hn₀).le
    have h1 : (n₁ : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Finset.mem_range.mp hn₁).le
    have h2 : (n₂ : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Finset.mem_range.mp hn₂).le
    calc ‖(n₀ : ℂ) * y 0 + (n₁ : ℂ) * y 1 + (n₂ : ℂ) * y 2‖
        ≤ ‖(n₀ : ℂ) * y 0 + (n₁ : ℂ) * y 1‖ + ‖(n₂ : ℂ) * y 2‖ := norm_add_le _ _
      _ ≤ ‖(n₀ : ℂ) * y 0‖ + ‖(n₁ : ℂ) * y 1‖ + ‖(n₂ : ℂ) * y 2‖ := by
          linarith [norm_add_le ((n₀ : ℂ) * y 0) ((n₁ : ℂ) * y 1)]
      _ = (n₀ : ℝ) * ‖y 0‖ + (n₁ : ℝ) * ‖y 1‖ + (n₂ : ℝ) * ‖y 2‖ := by
          simp only [norm_mul, Complex.norm_natCast]
      _ ≤ (M : ℝ) * ‖y 0‖ + (M : ℝ) * ‖y 1‖ + (M : ℝ) * ‖y 2‖ := by gcongr
      _ ≤ B_y * (M : ℝ) := by dsimp only [B_y]; nlinarith only [hM_pos_R]
  have hz_star_norm : ‖z_star‖ ≤ r := by
    have h0 : (n₀s : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hn₀s
    have h1 : (n₁s : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hn₁s
    have h2 : (n₂s : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hn₂s
    calc ‖z_star‖
        ≤ ‖(n₀s : ℂ) * y 0 + (n₁s : ℂ) * y 1‖ + ‖(n₂s : ℂ) * y 2‖ := norm_add_le _ _
      _ ≤ ‖(n₀s : ℂ) * y 0‖ + ‖(n₁s : ℂ) * y 1‖ + ‖(n₂s : ℂ) * y 2‖ := by
          linarith [norm_add_le ((n₀s : ℂ) * y 0) ((n₁s : ℂ) * y 1)]
      _ = (n₀s : ℝ) * ‖y 0‖ + (n₁s : ℝ) * ‖y 1‖ + (n₂s : ℝ) * ‖y 2‖ := by
          simp only [norm_mul, Complex.norm_natCast]
      _ ≤ (M : ℝ) * ‖y 0‖ + (M : ℝ) * ‖y 1‖ + (M : ℝ) * ‖y 2‖ := by gcongr
      _ ≤ B_y * (M : ℝ) := by dsimp only [B_y]; nlinarith only [hM_pos_R]
  have hcircle : ∀ w : ℂ, ‖w‖ = R → ‖f w‖ ≤ (q : ℝ) * P_bd * Real.exp ((L : ℝ) * B_x * R) := by
    intro w hw
    have hcoeff_bd : ∀ k, ‖coeff k‖ ≤ P_bd := fun k =>
      (NumberField.norm_embedding_le_house ((algebraMap (𝓞 K) K) (ξ k)) ι_C).trans (hξ_house k)
    have hterm : ∀ k : Fin L × Fin L,
        ‖coeff k * Complex.exp (((k.1.1 : ℂ) * x 0 + (k.2.1 : ℂ) * x 1) * w)‖ ≤
        P_bd * Real.exp ((L : ℝ) * B_x * R) := by
      intro k
      rw [norm_mul, Complex.norm_exp]
      have hre_le : (((k.1.1 : ℂ) * x 0 + (k.2.1 : ℂ) * x 1) * w).re ≤ (L : ℝ) * B_x * R := by
        have hk0 : (k.1.1 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr k.1.2.le
        have hk1 : (k.2.1 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr k.2.2.le
        calc (((k.1.1 : ℂ) * x 0 + (k.2.1 : ℂ) * x 1) * w).re
            ≤ ‖((k.1.1 : ℂ) * x 0 + (k.2.1 : ℂ) * x 1) * w‖ := Complex.re_le_norm _
          _ = ‖(k.1.1 : ℂ) * x 0 + (k.2.1 : ℂ) * x 1‖ * R := by rw [norm_mul, hw]
          _ ≤ ((k.1.1 : ℝ) * ‖x 0‖ + (k.2.1 : ℝ) * ‖x 1‖) * R := by
              gcongr
              calc ‖(k.1.1 : ℂ) * x 0 + (k.2.1 : ℂ) * x 1‖
                  ≤ ‖(k.1.1 : ℂ) * x 0‖ + ‖(k.2.1 : ℂ) * x 1‖ := norm_add_le _ _
                _ = (k.1.1 : ℝ) * ‖x 0‖ + (k.2.1 : ℝ) * ‖x 1‖ := by
                    simp only [norm_mul, Complex.norm_natCast]
          _ ≤ ((L : ℝ) * ‖x 0‖ + (L : ℝ) * ‖x 1‖) * R := by gcongr
          _ = (L : ℝ) * B_x * R := by dsimp only [B_x]; ring
      exact mul_le_mul (hcoeff_bd k) (Real.exp_le_exp.mpr hre_le)
        (Real.exp_pos _).le (by linarith only [hP_ge1])
    calc ‖f w‖
        ≤ ∑ k : Fin L × Fin L,
            ‖coeff k * Complex.exp (((k.1.1 : ℂ) * x 0 + (k.2.1 : ℂ) * x 1) * w)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _k : Fin L × Fin L, P_bd * Real.exp ((L : ℝ) * B_x * R) :=
          Finset.sum_le_sum fun k _ => hterm k
      _ = (q : ℝ) * P_bd * Real.exp ((L : ℝ) * B_x * R) := by
          simp [q, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hsch := schwarz_interpolation_bound hf_diff S hS_zero hr_pos.le
    hr_lt_R (by positivity) hS_norm hz_star_norm hcircle
  have hratio : (2 * r) / (R - r) = 1 / (2 * (t : ℝ)) := by
    dsimp only [R]
    field_simp [hr_pos.ne', ht_pos.ne']
    ring
  rw [hS_card, hratio] at hsch
  have hnorm_η :
      ‖ι_C ((algebraMap (𝓞 K) K) η)‖ ≤
      ((q : ℝ) * P_bd * H₀ ^ (6 * L * M)) *
        Real.exp ((L : ℝ) * B_x * R) *
        (1 / (2 * (t : ℝ))) ^ (M * (M * M)) := by
    rw [hη_val, norm_mul, norm_pow, Complex.norm_natCast]
    have hqpow : (q₀ : ℝ) ^ (6 * L * M) ≤ H₀ ^ (6 * L * M) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hq₀_le _
    calc (q₀ : ℝ) ^ (6 * L * M) * ‖f z_star‖
        ≤ H₀ ^ (6 * L * M) *
            ((q : ℝ) * P_bd * Real.exp ((L : ℝ) * B_x * R) *
              (1 / (2 * (t : ℝ))) ^ (M * (M * M))) :=
          mul_le_mul hqpow hsch (norm_nonneg _) (by positivity)
      _ = ((q : ℝ) * P_bd * H₀ ^ (6 * L * M)) *
            Real.exp ((L : ℝ) * B_x * R) *
            (1 / (2 * (t : ℝ))) ^ (M * (M * M)) := by ring
  -- Step 8: Combine Liouville norm lower bound with analytic & house upper bounds.
  have hliouville :
      (1 : ℝ) ≤ ‖ι_C ((algebraMap (𝓞 K) K) η)‖ *
        NumberField.house ((algebraMap (𝓞 K) K) η) ^ (d - 1) :=
    (one_le_norm_algebraNorm_of_ne_zero η hη_K_ne).trans
      (NumberField.norm_norm_le_norm_mul_house_pow ((algebraMap (𝓞 K) K) η) ι_C)
  have hcomb :
      (1 : ℝ) ≤
      ((q : ℝ) * P_bd * H₀ ^ (6 * L * M)) ^ d *
        Real.exp ((L : ℝ) * B_x * R) *
        (1 / (2 * (t : ℝ))) ^ (M * (M * M)) := by
    refine hliouville.trans ?_
    have hmul := mul_le_mul hnorm_η
      (pow_le_pow_left₀ (NumberField.house_nonneg _) hhouse_η (d - 1))
      (pow_nonneg (NumberField.house_nonneg _) _) (by positivity)
    refine hmul.trans (le_of_eq ?_)
    have hd_eq : ((q : ℝ) * P_bd * H₀ ^ (6 * L * M)) *
        ((q : ℝ) * P_bd * H₀ ^ (6 * L * M)) ^ (d - 1) =
        ((q : ℝ) * P_bd * H₀ ^ (6 * L * M)) ^ d := by
      rw [← pow_succ', Nat.sub_add_cancel hd_pos]
    calc ((q : ℝ) * P_bd * H₀ ^ (6 * L * M)) * Real.exp ((L : ℝ) * B_x * R) *
            (1 / (2 * (t : ℝ))) ^ (M * (M * M)) *
            ((q : ℝ) * P_bd * H₀ ^ (6 * L * M)) ^ (d - 1)
        = (((q : ℝ) * P_bd * H₀ ^ (6 * L * M)) *
            ((q : ℝ) * P_bd * H₀ ^ (6 * L * M)) ^ (d - 1)) *
            Real.exp ((L : ℝ) * B_x * R) *
            (1 / (2 * (t : ℝ))) ^ (M * (M * M)) := by ring
      _ = ((q : ℝ) * P_bd * H₀ ^ (6 * L * M)) ^ d *
            Real.exp ((L : ℝ) * B_x * R) *
            (1 / (2 * (t : ℝ))) ^ (M * (M * M)) := by rw [hd_eq]
  exact six_exp_asymptotic_contradiction ht_ge2 hM_ge_M₀ hH₀_ge1 hC_K_ge1
    hBx_nn hBy_ge1 hC_lt_log2t hcomb

/-- **T1.4b (Silver):** For every nonzero real `a`, at least one of
`π ^ (a * π)`, `π ^ (a * π ^ 2)`, `π ^ (a * π ^ 3)`, `π ^ (a * π ^ 4)` is transcendental over `ℚ`. -/
theorem t1_4b : PiTower.FrozenRound3.T_T1_4b := by
  unfold PiTower.FrozenRound3.T_T1_4b
  intro a ha_ne
  let x : Fin 2 → ℂ :=
    ![((a * Real.log Real.pi : ℝ) : ℂ), ((a * Real.pi * Real.log Real.pi : ℝ) : ℂ)]
  let y : Fin 3 → ℂ :=
    ![(Real.pi : ℂ), ((Real.pi ^ (2 : ℕ) : ℝ) : ℂ), ((Real.pi ^ (3 : ℕ) : ℝ) : ℂ)]
  have hlogpi_ne : Real.log Real.pi ≠ 0 := (Real.log_pos PiTower.one_lt_pi).ne'
  have hx : LinearIndependent ℚ x := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum_C : ((g 0 : ℝ) * (a * Real.log Real.pi) +
        (g 1 : ℝ) * (a * Real.pi * Real.log Real.pi) : ℝ) = (0 : ℂ) := by
      simpa [x, Fin.sum_univ_two, Rat.smul_def] using hg
    have hsum_R : ((g 0 : ℝ) + (g 1 : ℝ) * Real.pi) * (a * Real.log Real.pi) = 0 := by
      have h1 := Complex.ofReal_eq_zero.mp hsum_C
      linarith
    have hlin : (g 0 : ℝ) + (g 1 : ℝ) * Real.pi = 0 :=
      (mul_eq_zero.mp hsum_R).resolve_right (mul_ne_zero ha_ne hlogpi_ne)
    have hg1 : g 1 = 0 := by
      by_contra hg1_ne
      apply PiTower.transcendental_pi
      have hpi_eq : Real.pi = ((-(g 0 / g 1) : ℚ) : ℝ) := by
        have hg1_R : (g 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hg1_ne
        push_cast
        field_simp [hg1_R]
        linarith
      rw [hpi_eq]
      simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (-(g 0 / g 1)))
    have hg0 : g 0 = 0 := by
      rw [hg1, Rat.cast_zero, zero_mul, add_zero] at hlin
      exact Rat.cast_eq_zero.mp hlin
    intro i
    fin_cases i
    · exact hg0
    · exact hg1
  have hy : LinearIndependent ℚ y := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum_C : (((g 0 : ℝ) * Real.pi + (g 1 : ℝ) * Real.pi ^ (2 : ℕ) +
        (g 2 : ℝ) * Real.pi ^ (3 : ℕ) : ℝ) : ℂ) = 0 := by
      simpa [y, Fin.sum_univ_three, Rat.smul_def, add_assoc] using hg
    have hsum_R : ((g 0 : ℝ) + (g 1 : ℝ) * Real.pi + (g 2 : ℝ) * Real.pi ^ (2 : ℕ)) *
        Real.pi = 0 := by
      have h1 := Complex.ofReal_eq_zero.mp hsum_C
      linarith
    have hquad : (g 0 : ℝ) + (g 1 : ℝ) * Real.pi + (g 2 : ℝ) * Real.pi ^ (2 : ℕ) = 0 :=
      (mul_eq_zero.mp hsum_R).resolve_right Real.pi_ne_zero
    let P : ℚ[X] := Polynomial.C (g 0) + Polynomial.C (g 1) * Polynomial.X +
      Polynomial.C (g 2) * Polynomial.X ^ 2
    have hP_eval : Polynomial.aeval Real.pi P = 0 := by
      simpa [P, eq_ratCast] using hquad
    have hP_zero : P = 0 := by
      by_contra hP_ne
      exact PiTower.transcendental_pi ⟨P, hP_ne, hP_eval⟩
    have hg0 : g 0 = 0 := by
      have hc := congrArg (fun p : ℚ[X] => p.coeff 0) hP_zero
      simp [P, Polynomial.coeff_X_pow] at hc
      exact hc
    have hg1 : g 1 = 0 := by
      have hc := congrArg (fun p : ℚ[X] => p.coeff 1) hP_zero
      simp [P, Polynomial.coeff_X_pow] at hc
      exact hc
    have hg2 : g 2 = 0 := by
      have hc := congrArg (fun p : ℚ[X] => p.coeff 2) hP_zero
      simp [P, Polynomial.coeff_X_pow] at hc
      exact hc
    intro i
    fin_cases i
    · exact hg0
    · exact hg1
    · exact hg2
  obtain ⟨i, j, htrans⟩ := t1_4a x y hx hy
  have hexp_rpow : ∀ t : ℝ,
      Complex.exp (((Real.log Real.pi * t : ℝ) : ℂ)) = ((Real.pi ^ t : ℝ) : ℂ) := by
    intro t
    rw [← Complex.ofReal_exp, ← Real.rpow_def_of_pos Real.pi_pos]
  fin_cases i <;> fin_cases j
  · left
    change Transcendental ℚ (Complex.exp (x 0 * y 0)) at htrans
    have harg : x 0 * y 0 = ((Real.log Real.pi * (a * Real.pi) : ℝ) : ℂ) := by
      simp only [x, y, Matrix.cons_val_zero]; push_cast; ring
    rw [harg, hexp_rpow] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans
  · right; left
    change Transcendental ℚ (Complex.exp (x 0 * y 1)) at htrans
    have harg : x 0 * y 1 = ((Real.log Real.pi * (a * Real.pi ^ (2 : ℕ)) : ℝ) : ℂ) := by
      simp only [x, y, Matrix.cons_val_zero, Matrix.cons_val_one]; push_cast; ring
    rw [harg, hexp_rpow] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans
  · right; right; left
    change Transcendental ℚ (Complex.exp (x 0 * y 2)) at htrans
    have harg : x 0 * y 2 = ((Real.log Real.pi * (a * Real.pi ^ (3 : ℕ)) : ℝ) : ℂ) := by
      simp only [x, y, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]; push_cast; ring
    rw [harg, hexp_rpow] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans
  · right; left
    change Transcendental ℚ (Complex.exp (x 1 * y 0)) at htrans
    have harg : x 1 * y 0 = ((Real.log Real.pi * (a * Real.pi ^ (2 : ℕ)) : ℝ) : ℂ) := by
      simp only [x, y, Matrix.cons_val_zero, Matrix.cons_val_one]; push_cast; ring
    rw [harg, hexp_rpow] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans
  · right; right; left
    change Transcendental ℚ (Complex.exp (x 1 * y 1)) at htrans
    have harg : x 1 * y 1 = ((Real.log Real.pi * (a * Real.pi ^ (3 : ℕ)) : ℝ) : ℂ) := by
      simp only [x, y, Matrix.cons_val_one]; push_cast; ring
    rw [harg, hexp_rpow] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans
  · right; right; right
    change Transcendental ℚ (Complex.exp (x 1 * y 2)) at htrans
    have harg : x 1 * y 2 = ((Real.log Real.pi * (a * Real.pi ^ (4 : ℕ)) : ℝ) : ℂ) := by
      simp only [x, y, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]; push_cast; ring
    rw [harg, hexp_rpow] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans

end PiTower.SixExponentials
