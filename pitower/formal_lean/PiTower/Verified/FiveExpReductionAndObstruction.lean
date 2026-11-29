import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Constructions
import PiTower.Verified.FrozenRound5
import PiTower.Verified.FiveExponentialsTheorem

/-!
# Five Exponentials: dependent reduction, character-kernel algebra, conditional corollaries

Round 5 task R5.17a. Three parts.

**Part 1 (reduction of `T_R5_five_exponentials`).**
- `t_r5_five_exponentials_iff_fiveExponentialsStatement`: the frozen target and
  `FiveExponentialsTheorem.FiveExponentialsStatement` are the same `Prop` (`Iff.rfl`).
- `fiveExp_dependent_case` (unconditional, Hermite–Lindemann): if `y₁, y₂, γ/x₁` are
  `ℚ`-dependent then `e^{x₁y₁}` or `e^{x₁y₂}` is transcendental. Core form:
  `transcendental_exp_of_dependent` (`γ ∈ span_ℚ {Y₁, Y₂}` algebraic nonzero).
- `t_r5_five_exponentials_iff_normalized`: the frozen target is equivalent to
  `NormalizedFiveExpProp` (`x = (1, β)`, `β` transcendental, `y₁, y₂, γ` `ℚ`-independent).
  The algebraic-slope case is `FiveExponentialsTheorem.fiveExponentials_of_algebraic_slope`
  (Hermite–Lindemann on `e^{γβ}`); no Gelfond–Schneider step is needed.

**Part 2 (Stage-2 linear algebra, unconditional).**
- `fiveExpCharForm β γ y χ : (Fin 3 → ℚ) →ₗ[ℚ] ℂ`,
  `s ↦ (χ₀y₀ + χ₁y₁)(s₀ + s₁β) + χ₂γ(s₂β)`.
  `finrank_ker_fiveExpCharForm_le_one`: kernel dimension `≤ 1` when `β ∉ ℚ`, `y₀, y₁`
  `ℚ`-independent and `(χ₀, χ₁) ≠ (0, 0)` (independence of `γ` from `y` is not used).
- Lattice restriction `fiveExpLatticeForm` (`k ↦ (k₀, k₁, k₁)`):
  `finrank_ker_fiveExpLatticeForm_le_one` needs no hypothesis on `β`;
  `mem_ker_fiveExpLatticeForm_pure`: for `χ = (0, 0, χ₂)` the kernel is `{k₁ = 0}`.
- `o3_charKernel_can_be_nonzero`: the lattice kernel can be a nonzero line even with `β ∉ ℚ`
  and `y₀, y₁, γ` independent, so the bound `≤ 1` cannot be improved to `= 0`.
- `o3_fiveExp_torsion_obstruction`: at `β = π`, `γ = i`, `(e^{iπk})² = 1` for all `k : ℤ`.
- One-variable vanishing-order facts (not a zero estimate):
  `analyticOrderAt_exp_mul_sub_one_pow` (`(e^{ct} - 1)^r` has order `r` at `0`, `c ≠ 0`),
  `analyticOrderAt_charPow_sub_one_pow` (`(e^{-γt})^m - 1)^r`, `m ≥ 1`), and
  `le_degree_of_iteratedDeriv_charPow_eq_zero` (order `≥ T` forces `T ≤ r ≤ m r`).

**Part 3 (conditional on `T_R5_five_exponentials`, `restatement (conditional)`).**
- `pi_scaled_three_value_of_fiveExp`: `∀ a ≠ 0`, one of `π^{aπ}, π^{aπ²}, π^{aπ³}`.
- `algebraic_rpow_pi_two_value_of_fiveExp`, `nat_pow_pi_two_value_of_fiveExp`,
  `two_pow_pi_two_value_of_fiveExp`: for algebraic `b > 0`, `b ≠ 1`, one of `b^π, b^{π²}`
  (grid `{b, b^π, b^π, b^{π²}}`, fifth number `e^{iπ} = -1`). Briefed three-value forms
  `nat_pow_pi_powers_of_fiveExp`, `two_pow_pi_powers_of_fiveExp` are weakenings.
- `tet4_pi_coupled_three_value_of_fiveExp`: under `^4π = N` AND the explicit hypothesis
  `Irrational (^3π / π²)` (this is `ℚ`-independence of `y = (π log π, log N / π)`; not known),
  one of `π^π, π^{π²}, N^{1/π}`.
- `tet4_pi_coupled_four_value_of_fiveExp`: hypothesis-free variant, one of
  `π^π, π^{π²}, N^{1/π}, N^π` (if `^3π/π² = q ∈ ℚ` then `^3π/π = qπ` is irrational).
-/

namespace PiTower.FiveExpReductionAndObstruction

open Complex

/-! ## Part 1: Reduction of the frozen target -/

theorem t_r5_five_exponentials_iff_fiveExponentialsStatement :
    PiTower.FrozenRound5.T_R5_five_exponentials ↔
      PiTower.FiveExponentialsTheorem.FiveExponentialsStatement :=
  Iff.rfl

theorem isAlgebraic_zpow_complex {z : ℂ} (hz : IsAlgebraic ℚ z) (n : ℤ) :
    IsAlgebraic ℚ (z ^ n) := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast]; exact hz.pow k
  · rw [zpow_neg, zpow_natCast]; exact (hz.pow k).inv

theorem isAlgebraic_exp_ratCast_mul {Y : ℂ} (hY : IsAlgebraic ℚ (Complex.exp Y)) (q : ℚ) :
    IsAlgebraic ℚ (Complex.exp ((q : ℂ) * Y)) := by
  refine IsAlgebraic.of_pow q.den_pos ?_
  rw [← Complex.exp_nat_mul]
  have hq : ((q.den : ℕ) : ℂ) * ((q : ℂ) * Y) = ((q.num : ℤ) : ℂ) * Y := by
    have h := Rat.den_mul_eq_num q
    have h' : ((q.den : ℕ) : ℂ) * (q : ℂ) = ((q.num : ℤ) : ℂ) := by exact_mod_cast h
    rw [← mul_assoc, h']
  rw [hq, Complex.exp_int_mul]
  exact isAlgebraic_zpow_complex hY _

theorem exists_rat_combination_of_not_linIndep {Y₁ Y₂ γ : ℂ}
    (hY : LinearIndependent ℚ ![Y₁, Y₂]) (hdep : ¬ LinearIndependent ℚ ![Y₁, Y₂, γ]) :
    ∃ q₁ q₂ : ℚ, γ = (q₁ : ℂ) * Y₁ + (q₂ : ℂ) * Y₂ := by
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨g, hg, i, hi⟩ := hdep
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Rat.smul_def] at hg
  by_cases h2 : g 2 = 0
  · exfalso
    rw [Fintype.linearIndependent_iff] at hY
    have hz := hY ![g 0, g 1] (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Rat.smul_def]
      simpa [h2] using hg)
    have h0 : g 0 = 0 := by simpa using hz 0
    have h1 : g 1 = 0 := by simpa using hz 1
    fin_cases i <;> simp_all
  · refine ⟨-(g 0 / g 2), -(g 1 / g 2), ?_⟩
    have h2' : ((g 2 : ℚ) : ℂ) ≠ 0 := by exact_mod_cast h2
    push_cast
    field_simp
    linear_combination hg

/-- Core dependent-rank lemma: if `γ ∈ span_ℚ {Y₁, Y₂}` is algebraic and nonzero, then
`e^{Y₁}` or `e^{Y₂}` is transcendental (Hermite–Lindemann). -/
theorem transcendental_exp_of_dependent {Y₁ Y₂ γ : ℂ}
    (hY : LinearIndependent ℚ ![Y₁, Y₂]) (hγ : IsAlgebraic ℚ γ) (hγ0 : γ ≠ 0)
    (hdep : ¬ LinearIndependent ℚ ![Y₁, Y₂, γ]) :
    Transcendental ℚ (Complex.exp Y₁) ∨ Transcendental ℚ (Complex.exp Y₂) := by
  obtain ⟨q₁, q₂, hq⟩ := exists_rat_combination_of_not_linIndep hY hdep
  by_contra h
  rw [not_or] at h
  have h1 := isAlgebraic_exp_ratCast_mul (of_not_not h.1) q₁
  have h2 := isAlgebraic_exp_ratCast_mul (of_not_not h.2) q₂
  have hexp : IsAlgebraic ℚ (Complex.exp γ) := by
    rw [hq, Complex.exp_add]; exact h1.mul h2
  exact PiTower.transcendental_exp_of_isAlgebraic_ne_zero hγ hγ0 hexp

theorem linIndep_mul_left {n : ℕ} {c : ℂ} (hc : c ≠ 0) {v : Fin n → ℂ}
    (hv : LinearIndependent ℚ v) : LinearIndependent ℚ (fun i => c * v i) := by
  have hker : LinearMap.ker (LinearMap.mulLeft ℚ c) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro a b hab
    exact mul_left_cancel₀ hc hab
  exact hv.map' (LinearMap.mulLeft ℚ c) hker

theorem linIndep_pair_mul_left {c y₁ y₂ : ℂ} (hc : c ≠ 0)
    (hy : LinearIndependent ℚ ![y₁, y₂]) : LinearIndependent ℚ ![c * y₁, c * y₂] := by
  have h := linIndep_mul_left hc hy
  convert h using 1
  ext i; fin_cases i <;> rfl

theorem linIndep_triple_of_scaled {c y₁ y₂ w : ℂ} (hc : c ≠ 0)
    (h : LinearIndependent ℚ ![c * y₁, c * y₂, w]) :
    LinearIndependent ℚ ![y₁, y₂, w / c] := by
  have h' := linIndep_mul_left (inv_ne_zero hc) h
  convert h' using 1
  ext i; fin_cases i <;> simp [hc, div_eq_inv_mul]

theorem linIndep_pair_of_triple {a b c : ℂ} (h : LinearIndependent ℚ ![a, b, c]) :
    LinearIndependent ℚ ![a, b] := by
  have h' := h.comp (![0, 1] : Fin 2 → Fin 3) (by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
  convert h' using 1
  ext i; fin_cases i <;> rfl

/-- **Unconditional dependent-rank case** (Hermite–Lindemann): if `y₁, y₂, γ/x₁` are
`ℚ`-dependent, then `e^{x₁y₁}` or `e^{x₁y₂}` is transcendental. -/
theorem fiveExp_dependent_case {x₁ x₂ y₁ y₂ γ : ℂ}
    (hx : LinearIndependent ℚ ![x₁, x₂]) (hy : LinearIndependent ℚ ![y₁, y₂])
    (hγ : IsAlgebraic ℚ γ) (hγ0 : γ ≠ 0)
    (hdep : ¬ LinearIndependent ℚ ![y₁, y₂, γ / x₁]) :
    Transcendental ℚ (Complex.exp (x₁ * y₁)) ∨ Transcendental ℚ (Complex.exp (x₁ * y₂)) := by
  have hx₁ := PiTower.FiveExponentialsTheorem.ne_zero_left_of_linIndep hx
  refine transcendental_exp_of_dependent (linIndep_pair_mul_left hx₁ hy) hγ hγ0 ?_
  intro h
  exact hdep (linIndep_triple_of_scaled hx₁ h)

/-- The normalized independent-slope form (`x = (1, β)`, transcendental `β`,
`ℚ`-independent `y₁, y₂, γ`). -/
def NormalizedFiveExpProp : Prop :=
  ∀ β y₁ y₂ γ : ℂ, Transcendental ℚ β → LinearIndependent ℚ ![y₁, y₂, γ] →
    IsAlgebraic ℚ γ → γ ≠ 0 →
    Transcendental ℚ (Complex.exp y₁) ∨ Transcendental ℚ (Complex.exp y₂) ∨
      Transcendental ℚ (Complex.exp (β * y₁)) ∨ Transcendental ℚ (Complex.exp (β * y₂)) ∨
      Transcendental ℚ (Complex.exp (γ * β))

theorem not_rat_of_transcendental {β : ℂ} (hβ : Transcendental ℚ β) :
    ¬ ∃ q : ℚ, β = (q : ℂ) := by
  rintro ⟨q, rfl⟩
  exact hβ (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) q)

theorem t_r5_five_exponentials_iff_normalized :
    PiTower.FrozenRound5.T_R5_five_exponentials ↔ NormalizedFiveExpProp := by
  constructor
  · intro h β y₁ y₂ γ hβ hyγ hγ hγ0
    have h5 := h 1 β y₁ y₂ γ
      (PiTower.FiveExponentialsTheorem.linIndep_one_of_not_rat (not_rat_of_transcendental hβ))
      (linIndep_pair_of_triple hyγ) hγ hγ0
    simpa only [one_mul, div_one] using h5
  · intro h x₁ x₂ y₁ y₂ γ hx hy hγ hγ0
    have hx₁ := PiTower.FiveExponentialsTheorem.ne_zero_left_of_linIndep hx
    by_cases hs : IsAlgebraic ℚ (x₂ / x₁)
    · exact PiTower.FiveExponentialsTheorem.fiveExponentials_of_algebraic_slope hx hs hγ hγ0
    by_cases hind : LinearIndependent ℚ ![y₁, y₂, γ / x₁]
    · have hind' : LinearIndependent ℚ ![x₁ * y₁, x₁ * y₂, γ] := by
        have h' := linIndep_mul_left hx₁ hind
        convert h' using 1
        ext i; fin_cases i <;> simp [hx₁, mul_div_cancel₀]
      have h5 := h (x₂ / x₁) (x₁ * y₁) (x₁ * y₂) γ hs hind' hγ hγ0
      have e₁ : x₂ / x₁ * (x₁ * y₁) = x₂ * y₁ := by field_simp
      have e₂ : x₂ / x₁ * (x₁ * y₂) = x₂ * y₂ := by field_simp
      have e₃ : γ * (x₂ / x₁) = γ * x₂ / x₁ := by ring
      rw [e₁, e₂, e₃] at h5
      exact h5
    · rcases fiveExp_dependent_case hx hy hγ hγ0 hind with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')

/-! ## Part 2: Character-kernel rank bound -/

/-- The coefficient `χ₀ y₀ + χ₁ y₁` of a character on the two `y`-coordinates. -/
noncomputable def charCoeff (y : Fin 2 → ℂ) (χ : Fin 3 → ℤ) : ℂ :=
  (χ 0 : ℂ) * y 0 + (χ 1 : ℂ) * y 1

/-- Pull-back of the character `χ` on `𝔾_m³` to exponent combinations `s = (s₀, s₁, s₂)`:
`s ↦ (χ₀ y₀ + χ₁ y₁)(s₀ + s₁ β) + χ₂ γ (s₂ β)`. -/
noncomputable def fiveExpCharForm (β γ : ℂ) (y : Fin 2 → ℂ) (χ : Fin 3 → ℤ) :
    (Fin 3 → ℚ) →ₗ[ℚ] ℂ :=
  (LinearMap.proj 0 : (Fin 3 → ℚ) →ₗ[ℚ] ℚ).smulRight (charCoeff y χ) +
    (LinearMap.proj 1 : (Fin 3 → ℚ) →ₗ[ℚ] ℚ).smulRight (charCoeff y χ * β) +
    (LinearMap.proj 2 : (Fin 3 → ℚ) →ₗ[ℚ] ℚ).smulRight ((χ 2 : ℂ) * γ * β)

theorem fiveExpCharForm_apply (β γ : ℂ) (y : Fin 2 → ℂ) (χ : Fin 3 → ℤ) (s : Fin 3 → ℚ) :
    fiveExpCharForm β γ y χ s =
      charCoeff y χ * ((s 0 : ℂ) + (s 1 : ℂ) * β) + (χ 2 : ℂ) * γ * ((s 2 : ℂ) * β) := by
  simp only [fiveExpCharForm, LinearMap.add_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply, Rat.smul_def]
  ring

theorem charCoeff_ne_zero {y : Fin 2 → ℂ} (hy : LinearIndependent ℚ y) {χ : Fin 3 → ℤ}
    (hχ : χ 0 ≠ 0 ∨ χ 1 ≠ 0) : charCoeff y χ ≠ 0 := by
  intro h
  rw [Fintype.linearIndependent_iff] at hy
  have hz := hy ![(χ 0 : ℚ), (χ 1 : ℚ)] (by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Rat.smul_def]
    simpa [charCoeff] using h)
  have h0 : (χ 0 : ℚ) = 0 := by simpa using hz 0
  have h1 : (χ 1 : ℚ) = 0 := by simpa using hz 1
  rcases hχ with h' | h'
  · exact h' (by exact_mod_cast h0)
  · exact h' (by exact_mod_cast h1)

/-- On the kernel of `fiveExpCharForm`, the coordinate `s₂` determines `s`, when `β ∉ ℚ` and
`χ₀ y₀ + χ₁ y₁ ≠ 0`. -/
theorem eq_zero_of_mem_ker_of_coord_two {β γ : ℂ} {y : Fin 2 → ℂ} {χ : Fin 3 → ℤ}
    (hβ : ¬ ∃ q : ℚ, β = (q : ℂ)) (hu : charCoeff y χ ≠ 0) {s : Fin 3 → ℚ}
    (hs : fiveExpCharForm β γ y χ s = 0) (h2 : s 2 = 0) : s = 0 := by
  rw [fiveExpCharForm_apply, h2] at hs
  simp only [Rat.cast_zero, zero_mul, mul_zero, add_zero, mul_eq_zero, hu, false_or] at hs
  have h1 : s 1 = 0 := by
    by_contra h1
    refine hβ ⟨-(s 0 / s 1), ?_⟩
    have h1' : ((s 1 : ℚ) : ℂ) ≠ 0 := by exact_mod_cast h1
    push_cast
    field_simp
    linear_combination hs
  have h0 : s 0 = 0 := by
    rw [h1] at hs; simpa using hs
  ext i; fin_cases i <;> simp [h0, h1, h2]

/-- **Character-kernel rank bound.** For `β ∉ ℚ`, `ℚ`-independent `y₀, y₁` and a character with
`(χ₀, χ₁) ≠ (0, 0)`, the kernel of `fiveExpCharForm` has `ℚ`-dimension at most `1`. -/
theorem finrank_ker_fiveExpCharForm_le_one {β γ : ℂ} {y : Fin 2 → ℂ} {χ : Fin 3 → ℤ}
    (hβ : ¬ ∃ q : ℚ, β = (q : ℂ)) (hy : LinearIndependent ℚ y) (hχ : χ 0 ≠ 0 ∨ χ 1 ≠ 0) :
    Module.finrank ℚ (LinearMap.ker (fiveExpCharForm β γ y χ)) ≤ 1 := by
  have hu := charCoeff_ne_zero hy hχ
  let f : LinearMap.ker (fiveExpCharForm β γ y χ) →ₗ[ℚ] ℚ :=
    (LinearMap.proj 2 : (Fin 3 → ℚ) →ₗ[ℚ] ℚ).comp (LinearMap.ker _).subtype
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro s hs
    have := eq_zero_of_mem_ker_of_coord_two hβ hu (LinearMap.mem_ker.mp s.2) hs
    exact Subtype.ext this
  have := LinearMap.finrank_le_finrank_of_injective hf
  simpa using this

/-- Restriction to the integer-lattice directions `k ↦ (k₀, k₁, k₁)`:
`k ↦ (χ₀ y₀ + χ₁ y₁)(k₀ + k₁ β) + χ₂ γ k₁ β`. -/
noncomputable def latticeEmbed : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
  LinearMap.pi ![LinearMap.proj 0, LinearMap.proj 1, LinearMap.proj 1]

noncomputable def fiveExpLatticeForm (β γ : ℂ) (y : Fin 2 → ℂ) (χ : Fin 3 → ℤ) :
    (Fin 2 → ℚ) →ₗ[ℚ] ℂ :=
  (fiveExpCharForm β γ y χ).comp latticeEmbed

theorem fiveExpLatticeForm_apply (β γ : ℂ) (y : Fin 2 → ℂ) (χ : Fin 3 → ℤ) (k : Fin 2 → ℚ) :
    fiveExpLatticeForm β γ y χ k =
      charCoeff y χ * ((k 0 : ℂ) + (k 1 : ℂ) * β) + (χ 2 : ℂ) * γ * ((k 1 : ℂ) * β) := by
  simp [fiveExpLatticeForm, latticeEmbed, fiveExpCharForm_apply]

/-- On the lattice restriction, the rank bound needs no hypothesis on `β` at all. -/
theorem finrank_ker_fiveExpLatticeForm_le_one {β γ : ℂ} {y : Fin 2 → ℂ} {χ : Fin 3 → ℤ}
    (hy : LinearIndependent ℚ y) (hχ : χ 0 ≠ 0 ∨ χ 1 ≠ 0) :
    Module.finrank ℚ (LinearMap.ker (fiveExpLatticeForm β γ y χ)) ≤ 1 := by
  have hu := charCoeff_ne_zero hy hχ
  let f : LinearMap.ker (fiveExpLatticeForm β γ y χ) →ₗ[ℚ] ℚ :=
    (LinearMap.proj 1 : (Fin 2 → ℚ) →ₗ[ℚ] ℚ).comp (LinearMap.ker _).subtype
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro k hk
    have hk' := LinearMap.mem_ker.mp k.2
    have h1 : (k : Fin 2 → ℚ) 1 = 0 := hk
    rw [fiveExpLatticeForm_apply, h1] at hk'
    simp only [Rat.cast_zero, zero_mul, add_zero, mul_zero, mul_eq_zero, hu, false_or] at hk'
    have h0 : (k : Fin 2 → ℚ) 0 = 0 := by exact_mod_cast hk'
    apply Subtype.ext
    ext i; fin_cases i <;> simp [h0, h1]
  have := LinearMap.finrank_le_finrank_of_injective hf
  simpa using this

/-- **Pure `Y₃`-character.** For `χ = (0, 0, χ₂)` with `χ₂ ≠ 0`, `γ ≠ 0`, `β ≠ 0`, the lattice
kernel is exactly the line `{k₁ = 0}` (in particular it is nonzero). -/
theorem mem_ker_fiveExpLatticeForm_pure {β γ : ℂ} {y : Fin 2 → ℂ} {χ : Fin 3 → ℤ}
    (h0 : χ 0 = 0) (h1 : χ 1 = 0) (h2 : χ 2 ≠ 0) (hγ : γ ≠ 0) (hβ : β ≠ 0) (k : Fin 2 → ℚ) :
    k ∈ LinearMap.ker (fiveExpLatticeForm β γ y χ) ↔ k 1 = 0 := by
  rw [LinearMap.mem_ker, fiveExpLatticeForm_apply]
  have h2' : ((χ 2 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast h2
  simp only [charCoeff, h0, h1, Int.cast_zero, zero_mul, add_zero, zero_add]
  simp [h2', hγ, hβ]

theorem ker_fiveExpLatticeForm_pure_ne_bot {β γ : ℂ} {y : Fin 2 → ℂ} {χ : Fin 3 → ℤ}
    (h0 : χ 0 = 0) (h1 : χ 1 = 0) (h2 : χ 2 ≠ 0) (hγ : γ ≠ 0) (hβ : β ≠ 0) :
    LinearMap.ker (fiveExpLatticeForm β γ y χ) ≠ ⊥ := by
  intro h
  have hm : (![1, 0] : Fin 2 → ℚ) ∈ LinearMap.ker (fiveExpLatticeForm β γ y χ) :=
    (mem_ker_fiveExpLatticeForm_pure h0 h1 h2 hγ hβ _).mpr (by simp)
  rw [h, Submodule.mem_bot] at hm
  have := congrFun hm 0
  simp at this

/-! ## Part 2b: Torsion obstruction and vanishing order -/

/-- **O3 torsion obstruction** at the payoff instance `β = π`, `γ = i`: the character `Y₃²`
equals `1` at every lattice point `e^{γ β k} = e^{iπk} = (-1)^k`, while `Y₃` itself does not
(`e^{iπ} = -1 ≠ 1`). So `Y₃² - 1` vanishes on the whole orbit with no derivative used. -/
theorem o3_fiveExp_torsion_obstruction :
    (∀ k : ℤ, Complex.exp (Complex.I * ((Real.pi : ℂ) * k)) ^ 2 = 1) ∧
      Complex.exp (Complex.I * (Real.pi : ℂ)) ≠ 1 := by
  refine ⟨fun k => ?_, ?_⟩
  · rw [← Complex.exp_nat_mul]
    have : ((2 : ℕ) : ℂ) * (Complex.I * ((Real.pi : ℂ) * k)) = k * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  · rw [mul_comm, Complex.exp_pi_mul_I]
    norm_num

/-- `t ↦ e^{c t} - 1` has a simple zero at `0` when `c ≠ 0`. -/
theorem analyticOrderAt_exp_mul_sub_one {c : ℂ} (hc : c ≠ 0) :
    analyticOrderAt (fun t : ℂ => Complex.exp (c * t) - 1) 0 = 1 := by
  have ha : AnalyticAt ℂ (fun t : ℂ => Complex.exp (c * t) - 1) 0 := by fun_prop
  refine ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp) ?_
  have hd : HasDerivAt (fun t : ℂ => Complex.exp (c * t) - 1) (Complex.exp (c * 0) * c) 0 := by
    have h1 : HasDerivAt (fun t : ℂ => c * t) c 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul c
    exact (h1.cexp).sub_const 1
  rw [hd.deriv]
  simpa using hc

/-- **Vanishing order of a power of a `Y₃`-character factor.** For `c ≠ 0`, the function
`t ↦ (e^{c t} - 1)^r` vanishes at `0` to order exactly `r`. -/
theorem analyticOrderAt_exp_mul_sub_one_pow {c : ℂ} (hc : c ≠ 0) (r : ℕ) :
    analyticOrderAt (fun t : ℂ => (Complex.exp (c * t) - 1) ^ r) 0 = r := by
  have ha : AnalyticAt ℂ (fun t : ℂ => Complex.exp (c * t) - 1) 0 := by fun_prop
  have h := analyticOrderAt_pow ha r
  rw [analyticOrderAt_exp_mul_sub_one hc] at h
  have hfun : (fun t : ℂ => (Complex.exp (c * t) - 1) ^ r) =
      (fun t : ℂ => Complex.exp (c * t) - 1) ^ r := by
    funext t; simp
  rw [hfun, h]
  simp

/-- Along `D_W` the character `Y₃^m` restricts to `t ↦ e^{-γ t}` raised to `m`; the factor
`(Y₃^m - 1)^r` has vanishing order exactly `r` at `t = 0` when `m ≥ 1`, `γ ≠ 0`. -/
theorem analyticOrderAt_charPow_sub_one_pow {γ : ℂ} (hγ : γ ≠ 0) {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    analyticOrderAt (fun t : ℂ => (Complex.exp (-γ * t) ^ m - 1) ^ r) 0 = r := by
  have hfun : (fun t : ℂ => (Complex.exp (-γ * t) ^ m - 1) ^ r) =
      (fun t : ℂ => (Complex.exp (-((m : ℂ) * γ) * t) - 1) ^ r) := by
    funext t
    rw [← Complex.exp_nat_mul]
    congr 3
    ring
  rw [hfun]
  refine analyticOrderAt_exp_mul_sub_one_pow ?_ r
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  simpa using mul_ne_zero hm' hγ

/-- **Order `T` forces `Y₃`-degree at least `T`.** If all derivatives of order `< T` of
`t ↦ (Y₃^m - 1)^r` vanish at `0` (with `m ≥ 1`, `γ ≠ 0`), then `T ≤ r ≤ m r`. -/
theorem le_degree_of_iteratedDeriv_charPow_eq_zero {γ : ℂ} (hγ : γ ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    (r T : ℕ)
    (hT : ∀ i < T, iteratedDeriv i (fun t : ℂ => (Complex.exp (-γ * t) ^ m - 1) ^ r) 0 = 0) :
    T ≤ r ∧ T ≤ m * r := by
  have ha : AnalyticAt ℂ (fun t : ℂ => (Complex.exp (-γ * t) ^ m - 1) ^ r) 0 := by fun_prop
  have h := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).mpr hT
  rw [analyticOrderAt_charPow_sub_one_pow hγ hm r] at h
  have hTr : T ≤ r := by exact_mod_cast h
  exact ⟨hTr, le_trans hTr (Nat.le_mul_of_pos_left r hm)⟩

/-- Witness that `fiveExpLatticeForm`-type kernels can be nonzero (the briefed "kernel is
trivial" claim is false): for `y = (1, i)`, `γ = √2`, `χ = (1, 0, 1)`, `β = 1 - √2`
(irrational), the nonzero point `k = (1, 1)` lies in the kernel of `fiveExpLatticeForm`
(`1·(1 + β) + √2·β = 0`). -/
theorem o3_charKernel_can_be_nonzero :
    LinearIndependent ℚ ![(1 : ℂ), Complex.I, ((Real.sqrt 2 : ℝ) : ℂ)] ∧
      (¬ ∃ q : ℚ, ((1 - Real.sqrt 2 : ℝ) : ℂ) = (q : ℂ)) ∧
      (![1, 1] : Fin 2 → ℚ) ∈ LinearMap.ker (fiveExpLatticeForm ((1 - Real.sqrt 2 : ℝ) : ℂ)
        ((Real.sqrt 2 : ℝ) : ℂ) ![1, Complex.I] ![1, 0, 1]) ∧
      (![1, 1] : Fin 2 → ℚ) ≠ 0 := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Rat.smul_def] at hg
    have him := congrArg Complex.im hg
    have hre := congrArg Complex.re hg
    simp at him hre
    have hre' : (g 0 : ℝ) + (g 2 : ℝ) * Real.sqrt 2 = 0 := by linarith
    have h2 : g 2 = 0 := by
      by_contra h2
      have hirr := (irrational_sqrt_two.ratCast_mul h2)
      refine hirr.ne_rat (-(g 0)) ?_
      push_cast; linarith
    have h0 : g 0 = 0 := by
      rw [h2] at hre'; simpa using hre'
    intro i; fin_cases i
    · exact h0
    · exact_mod_cast him
    · exact h2
  · rintro ⟨q, hq⟩
    have hr : (1 - Real.sqrt 2 : ℝ) = q := by exact_mod_cast hq
    exact irrational_sqrt_two.ne_rat (1 - q) (by push_cast; linarith)
  · have hc : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by exact_mod_cast hs
    rw [LinearMap.mem_ker, fiveExpLatticeForm_apply]
    simp only [charCoeff]
    push_cast
    simp
    linear_combination (-1 : ℂ) * hc
  · intro h
    have := congrFun h 0
    simp at this

/-! ## Part 3: Conditional corollaries -/

/-- Real `(1, π) × (u, r u)` grid with `γ = i` (fifth number `e^{iπ} = -1`). -/
theorem real_pi_grid_of_fiveExp (h5E : PiTower.FrozenRound5.T_R5_five_exponentials)
    {u r : ℝ} (hu : u ≠ 0) (hr : Irrational r) :
    Transcendental ℚ (Real.exp u) ∨ Transcendental ℚ (Real.exp (r * u)) ∨
      Transcendental ℚ (Real.exp (Real.pi * u)) ∨
      Transcendental ℚ (Real.exp (Real.pi * (r * u))) := by
  have hx : LinearIndependent ℚ ![((1 : ℝ) : ℂ), ((Real.pi * 1 : ℝ) : ℂ)] :=
    PiTower.FiveExponentialsTheorem.linIndep_ofReal_mul_of_irrational one_ne_zero irrational_pi
  have hy : LinearIndependent ℚ ![((u : ℝ) : ℂ), ((r * u : ℝ) : ℂ)] :=
    PiTower.FiveExponentialsTheorem.linIndep_ofReal_mul_of_irrational hu hr
  have hI : IsAlgebraic ℚ Complex.I := by
    refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
    · exact Polynomial.X_pow_add_C_ne_zero (by norm_num) 1
    · simp
  have h5 := h5E _ _ _ _ Complex.I hx hy hI Complex.I_ne_zero
  have e₁₁ : ((1 : ℝ) : ℂ) * ((u : ℝ) : ℂ) = ((u : ℝ) : ℂ) := by push_cast; ring
  have e₁₂ : ((1 : ℝ) : ℂ) * ((r * u : ℝ) : ℂ) = ((r * u : ℝ) : ℂ) := by push_cast; ring
  have e₂₁ : ((Real.pi * 1 : ℝ) : ℂ) * ((u : ℝ) : ℂ) = ((Real.pi * u : ℝ) : ℂ) := by
    push_cast; ring
  have e₂₂ : ((Real.pi * 1 : ℝ) : ℂ) * ((r * u : ℝ) : ℂ) =
      ((Real.pi * (r * u) : ℝ) : ℂ) := by push_cast; ring
  have e₅ : Complex.I * ((Real.pi * 1 : ℝ) : ℂ) / ((1 : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I := by
    push_cast; ring
  rw [e₁₁, e₁₂, e₂₁, e₂₂, e₅, Complex.exp_pi_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
    ← Complex.ofReal_exp, ← Complex.ofReal_exp] at h5
  rcases h5 with h | h | h | h | h
  · exact Or.inl (PiTower.FiveExponentialsTheorem.transcendental_real_of_ofReal h)
  · exact Or.inr (Or.inl (PiTower.FiveExponentialsTheorem.transcendental_real_of_ofReal h))
  · exact Or.inr (Or.inr (Or.inl (PiTower.FiveExponentialsTheorem.transcendental_real_of_ofReal h)))
  · exact Or.inr (Or.inr (Or.inr (PiTower.FiveExponentialsTheorem.transcendental_real_of_ofReal h)))
  · exact absurd (isAlgebraic_one.neg) h

theorem exp_eq_rpow_of_eq {b : ℝ} (hb : 0 < b) {x : ℝ} (e : ℝ) (h : x = Real.log b * e) :
    Real.exp x = b ^ e := by
  rw [Real.rpow_def_of_pos hb, h]

/-- **`O2`-uniform scaled pure-`π` 3-value disjunction** (`restatement (conditional)`):
for every real `a ≠ 0`, one of `π^{aπ}, π^{aπ²}, π^{aπ³}` is transcendental. -/
theorem pi_scaled_three_value_of_fiveExp (h5E : PiTower.FrozenRound5.T_R5_five_exponentials)
    (a : ℝ) (ha : a ≠ 0) :
    Transcendental ℚ (Real.pi ^ (a * Real.pi)) ∨ Transcendental ℚ (Real.pi ^ (a * Real.pi ^ 2)) ∨
      Transcendental ℚ (Real.pi ^ (a * Real.pi ^ 3)) := by
  set L := Real.log Real.pi with hL
  have hL0 : L ≠ 0 := (Real.log_pos (by linarith [Real.pi_gt_three])).ne'
  have hu : a * Real.pi * L ≠ 0 := mul_ne_zero (mul_ne_zero ha Real.pi_pos.ne') hL0
  have h := real_pi_grid_of_fiveExp h5E hu irrational_pi
  rw [exp_eq_rpow_of_eq Real.pi_pos (a * Real.pi) (by rw [← hL]; ring),
    exp_eq_rpow_of_eq Real.pi_pos (a * Real.pi ^ 2) (by rw [← hL]; ring),
    exp_eq_rpow_of_eq Real.pi_pos (a * Real.pi ^ 3) (by rw [← hL]; ring)] at h
  rcases h with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- **Two-value disjunction for algebraic bases** (`restatement (conditional)`): for every real
algebraic `b > 0`, `b ≠ 1`, one of `b^π, b^{π²}` is transcendental
(`x = (1, π)`, `y = (log b, π log b)`, `γ = i`; the grid is `{b, b^π, b^π, b^{π²}}`). -/
theorem algebraic_rpow_pi_two_value_of_fiveExp
    (h5E : PiTower.FrozenRound5.T_R5_five_exponentials)
    {b : ℝ} (hb : 0 < b) (hb1 : b ≠ 1) (hba : IsAlgebraic ℚ b) :
    Transcendental ℚ (b ^ Real.pi) ∨ Transcendental ℚ (b ^ (Real.pi ^ 2)) := by
  have hL0 : Real.log b ≠ 0 := by
    intro h
    rcases Real.log_eq_zero.mp h with h | h | h
    · exact hb.ne' h
    · exact hb1 h
    · linarith
  have h := real_pi_grid_of_fiveExp h5E hL0 irrational_pi
  rw [Real.exp_log hb,
    exp_eq_rpow_of_eq hb Real.pi (by ring),
    exp_eq_rpow_of_eq hb (Real.pi ^ 2) (by ring)] at h
  rcases h with h | h | h | h
  · exact absurd hba h
  · exact Or.inl h
  · exact Or.inl h
  · exact Or.inr h

theorem isAlgebraic_natCast_real (n : ℕ) : IsAlgebraic ℚ (n : ℝ) := by
  simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (n : ℚ)

/-- `O2`-uniform over all integer bases `b ≥ 2`: one of `b^π, b^{π²}` is transcendental. -/
theorem nat_pow_pi_two_value_of_fiveExp (h5E : PiTower.FrozenRound5.T_R5_five_exponentials)
    (b : ℕ) (hb : 2 ≤ b) :
    Transcendental ℚ ((b : ℝ) ^ Real.pi) ∨ Transcendental ℚ ((b : ℝ) ^ (Real.pi ^ 2)) := by
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  exact algebraic_rpow_pi_two_value_of_fiveExp h5E (by linarith) (by intro h; linarith)
    (isAlgebraic_natCast_real b)

theorem two_pow_pi_two_value_of_fiveExp (h5E : PiTower.FrozenRound5.T_R5_five_exponentials) :
    Transcendental ℚ ((2 : ℝ) ^ Real.pi) ∨ Transcendental ℚ ((2 : ℝ) ^ (Real.pi ^ 2)) := by
  simpa using nat_pow_pi_two_value_of_fiveExp h5E 2 le_rfl

/-- Briefed three-value form (a weakening of `nat_pow_pi_two_value_of_fiveExp`). -/
theorem nat_pow_pi_powers_of_fiveExp (h5E : PiTower.FrozenRound5.T_R5_five_exponentials)
    (b : ℕ) (hb : 2 ≤ b) :
    Transcendental ℚ ((b : ℝ) ^ Real.pi) ∨ Transcendental ℚ ((b : ℝ) ^ (Real.pi ^ 2)) ∨
      Transcendental ℚ ((b : ℝ) ^ (Real.pi ^ 3)) := by
  rcases nat_pow_pi_two_value_of_fiveExp h5E b hb with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

/-- Briefed three-value form for `b = 2`. -/
theorem two_pow_pi_powers_of_fiveExp (h5E : PiTower.FrozenRound5.T_R5_five_exponentials) :
    Transcendental ℚ ((2 : ℝ) ^ Real.pi) ∨ Transcendental ℚ ((2 : ℝ) ^ (Real.pi ^ 2)) ∨
      Transcendental ℚ ((2 : ℝ) ^ (Real.pi ^ 3)) := by
  simpa using nat_pow_pi_powers_of_fiveExp h5E 2 le_rfl

theorem tetration_pi_four_eq : PiTower.FrozenRound5.tetration Real.pi 4 =
    Real.pi ^ PiTower.FrozenRound5.tetration Real.pi 3 := rfl

theorem tetration_pi_three_pos : 0 < PiTower.FrozenRound5.tetration Real.pi 3 :=
  Real.rpow_pos_of_pos Real.pi_pos _

/-- **Coupled `^4 π = N` corollary under an explicit irrationality hypothesis**
(`restatement (conditional)`): `x = (1, π)`, `y = (π log π, log N / π)`, `γ = i`.
The hypothesis `Irrational (^3 π / π²)` is exactly `ℚ`-independence of `y`; it is not known. -/
theorem tet4_pi_coupled_three_value_of_fiveExp
    (h5E : PiTower.FrozenRound5.T_R5_five_exponentials) (N : ℕ)
    (hN : PiTower.FrozenRound5.tetration Real.pi 4 = (N : ℝ))
    (hirr : Irrational (PiTower.FrozenRound5.tetration Real.pi 3 / Real.pi ^ 2)) :
    Transcendental ℚ (Real.pi ^ Real.pi) ∨ Transcendental ℚ (Real.pi ^ (Real.pi ^ 2)) ∨
      Transcendental ℚ ((N : ℝ) ^ (Real.pi⁻¹)) := by
  set t3 := PiTower.FrozenRound5.tetration Real.pi 3 with ht3
  set L := Real.log Real.pi with hL
  have hL0 : L ≠ 0 := (Real.log_pos (by linarith [Real.pi_gt_three])).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hNe : (N : ℝ) = Real.pi ^ t3 := by rw [← hN, tetration_pi_four_eq]
  have hNinv : (N : ℝ) ^ (Real.pi⁻¹) = Real.pi ^ (t3 * Real.pi⁻¹) := by
    rw [hNe, ← Real.rpow_mul Real.pi_pos.le]
  have hu : Real.pi * L ≠ 0 := mul_ne_zero hpi hL0
  have h := real_pi_grid_of_fiveExp h5E hu hirr
  rw [exp_eq_rpow_of_eq Real.pi_pos Real.pi (by rw [← hL]; ring),
    exp_eq_rpow_of_eq Real.pi_pos (t3 * Real.pi⁻¹) (by rw [← hL]; field_simp),
    exp_eq_rpow_of_eq Real.pi_pos (Real.pi ^ 2) (by rw [← hL]; ring),
    exp_eq_rpow_of_eq Real.pi_pos t3 (by rw [← hL]; field_simp), ← hNinv, ← hNe] at h
  rcases h with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)
  · exact absurd (isAlgebraic_natCast_real N) h

/-- **Hypothesis-free coupled `^4 π = N` corollary** (`restatement (conditional)` on
`T_R5_five_exponentials` only): one of `π^π, π^{π²}, N^{1/π}, N^π` is transcendental.
Either `^3π/π²` is irrational (grid `y = (π log π, log N / π)`) or it is a rational `q ≠ 0`, and
then `^3π/π = qπ` is irrational (grid `y = (π log π, log N)`). -/
theorem tet4_pi_coupled_four_value_of_fiveExp
    (h5E : PiTower.FrozenRound5.T_R5_five_exponentials) (N : ℕ)
    (hN : PiTower.FrozenRound5.tetration Real.pi 4 = (N : ℝ)) :
    Transcendental ℚ (Real.pi ^ Real.pi) ∨ Transcendental ℚ (Real.pi ^ (Real.pi ^ 2)) ∨
      Transcendental ℚ ((N : ℝ) ^ (Real.pi⁻¹)) ∨ Transcendental ℚ ((N : ℝ) ^ Real.pi) := by
  by_cases hirr : Irrational (PiTower.FrozenRound5.tetration Real.pi 3 / Real.pi ^ 2)
  · rcases tet4_pi_coupled_three_value_of_fiveExp h5E N hN hirr with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  set t3 := PiTower.FrozenRound5.tetration Real.pi 3 with ht3
  obtain ⟨q, hq⟩ : t3 / Real.pi ^ 2 ∈ Set.range ((↑) : ℚ → ℝ) := by
    unfold Irrational at hirr; push Not at hirr; exact hirr
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hq0 : q ≠ 0 := by
    rintro rfl
    have : t3 / Real.pi ^ 2 = 0 := by rw [← hq]; simp
    rcases div_eq_zero_iff.mp this with h | h
    · exact tetration_pi_three_pos.ne' h
    · exact pow_ne_zero 2 hpi h
  have hr : Irrational (t3 / Real.pi) := by
    have : t3 / Real.pi = (q : ℝ) * Real.pi := by
      rw [hq]; field_simp
    rw [this]; exact irrational_pi.ratCast_mul hq0
  set L := Real.log Real.pi with hL
  have hL0 : L ≠ 0 := (Real.log_pos (by linarith [Real.pi_gt_three])).ne'
  have hNe : (N : ℝ) = Real.pi ^ t3 := by rw [← hN, tetration_pi_four_eq]
  have hNpi : (N : ℝ) ^ Real.pi = Real.pi ^ (t3 * Real.pi) := by
    rw [hNe, ← Real.rpow_mul Real.pi_pos.le]
  have hu : Real.pi * L ≠ 0 := mul_ne_zero hpi hL0
  have h := real_pi_grid_of_fiveExp h5E hu hr
  rw [exp_eq_rpow_of_eq Real.pi_pos Real.pi (by rw [← hL]; ring),
    exp_eq_rpow_of_eq Real.pi_pos t3 (by rw [← hL]; field_simp),
    exp_eq_rpow_of_eq Real.pi_pos (Real.pi ^ 2) (by rw [← hL]; ring),
    exp_eq_rpow_of_eq Real.pi_pos (t3 * Real.pi) (by rw [← hL]; field_simp), ← hNpi,
    ← hNe] at h
  rcases h with h | h | h | h
  · exact Or.inl h
  · exact absurd (isAlgebraic_natCast_real N) h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr h))

end PiTower.FiveExpReductionAndObstruction
