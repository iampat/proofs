import PiTower.Verified.FrozenRound4
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-!
# Track IV Bronze: abstract `(AIL) ⇒ (Baker) ∧ (4E) ∧ (6E)` (`PiTower.AbstractExpImplications`)

Clean-room formalization of Lemmas 1.6(c), 1.7–1.8 of `EXPONENTIAL_FIELD_BARRIER.md` over an
arbitrary algebraically closed field `F` of characteristic `0` with exponential `E : F → Fˣ`.

* (Baker): algebraic independence over `ℚ` persists to `ℚ̄ = algebraicClosure ℚ F`
  (`AlgebraicIndependent.extendScalars`), and a `ℚ̄`-linear relation `c₀ + Σ cᵢ λᵢ = 0` is a
  polynomial relation of degree `≤ 1`.
* (4E): with `a = x₀y₀, b = x₀y₁, c = x₁y₀, d = x₁y₁` (so `ad = bc`), the singular-`2 × 2`
  argument of Lemma 1.7 is carried out by explicit elimination: (AIL) forces `c ∈ span_ℚ(a, b)`,
  then `d ∈ span_ℚ(a, b)`, and finally a non-zero quadratic relation between the `ℚ`-independent
  `a, b`, contradicting (AIL).
* (6E): (4E) applied to the first two `y`'s.
-/

namespace PiTower.AbstractExpImplications

open PiTower.FrozenRound4 MvPolynomial

variable {F : Type} [Field F] [CharZero F]

/-- (AIL), contrapositive: a non-zero polynomial relation among logarithms of algebraic numbers
forces a `ℚ`-linear dependence. -/
theorem not_linInd_of_poly {E : F → Fˣ} (hAIL : SatisfiesAIL F E) {n : ℕ} (z : Fin n → F)
    (hz : ∀ i, IsAlgebraic ℚ ((E (z i) : Fˣ) : F)) (p : MvPolynomial (Fin n) ℚ) (hp : p ≠ 0)
    (h : aeval z p = 0) : ¬ LinearIndependent ℚ z := by
  intro hli
  exact hp ((algebraicIndependent_iff.1 (hAIL z hli hz)) p h)

/-- Explicit form of a `ℚ`-linear dependence among three elements. -/
theorem rel3 {a b c : F} (h : ¬ LinearIndependent ℚ ![a, b, c]) :
    ∃ g₀ g₁ g₂ : ℚ, (g₀ : F) * a + (g₁ : F) * b + (g₂ : F) * c = 0 ∧
      (g₀ ≠ 0 ∨ g₁ ≠ 0 ∨ g₂ ≠ 0) := by
  rw [Fintype.not_linearIndependent_iff] at h
  obtain ⟨g, hg, i, hi⟩ := h
  refine ⟨g 0, g 1, g 2, ?_, ?_⟩
  · simpa [Fin.sum_univ_three, Rat.smul_def] using hg
  · fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)

/-- Explicit form of a `ℚ`-linear dependence among four elements. -/
theorem rel4 {a b c d : F} (h : ¬ LinearIndependent ℚ ![a, b, c, d]) :
    ∃ g₀ g₁ g₂ g₃ : ℚ, (g₀ : F) * a + (g₁ : F) * b + (g₂ : F) * c + (g₃ : F) * d = 0 ∧
      (g₀ ≠ 0 ∨ g₁ ≠ 0 ∨ g₂ ≠ 0 ∨ g₃ ≠ 0) := by
  rw [Fintype.not_linearIndependent_iff] at h
  obtain ⟨g, hg, i, hi⟩ := h
  refine ⟨g 0, g 1, g 2, g 3, ?_, ?_⟩
  · simpa [Fin.sum_univ_four, Rat.smul_def] using hg
  · fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr (Or.inl hi))
    · exact Or.inr (Or.inr (Or.inr hi))

/-- Explicit form of `ℚ`-linear independence of a pair. -/
theorem pair_of_linInd {x : Fin 2 → F} (hx : LinearIndependent ℚ x) :
    ∀ s t : ℚ, (s : F) * x 0 + (t : F) * x 1 = 0 → s = 0 ∧ t = 0 := by
  intro s t h
  have := Fintype.linearIndependent_iff.1 hx ![s, t] (by simpa [Fin.sum_univ_two, Rat.smul_def])
  exact ⟨this 0, this 1⟩

theorem linInd_pair {a b : F} (h : ∀ s t : ℚ, (s : F) * a + (t : F) * b = 0 → s = 0 ∧ t = 0) :
    LinearIndependent ℚ ![a, b] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hg' : (g 0 : F) * a + (g 1 : F) * b = 0 := by
    simpa [Fin.sum_univ_two, Rat.smul_def] using hg
  obtain ⟨h0, h1⟩ := h _ _ hg'
  fin_cases i
  · exact h0
  · exact h1

/-- **Lemma 1.6(c).** (AIL) implies (Baker). -/
theorem baker_of_ail {E : F → Fˣ} (hAIL : SatisfiesAIL F E) : SatisfiesBaker F E := by
  intro n lam hli halg
  have hQ : AlgebraicIndependent ℚ lam := hAIL lam hli halg
  have hQbar : AlgebraicIndependent ↥(algebraicClosure ℚ F) lam :=
    hQ.extendScalars ↥(algebraicClosure ℚ F)
  rw [Fintype.linearIndependent_iff]
  intro c hc
  set p : MvPolynomial (Fin n) ↥(algebraicClosure ℚ F) :=
    C (c 0) + ∑ i : Fin n, C (c i.succ) * X i with hp
  have hpe : aeval lam p = 0 := by
    rw [Fin.sum_univ_succ] at hc
    simp only [Fin.cons_zero, Fin.cons_succ, Algebra.smul_def, mul_one] at hc
    simpa [hp, map_add, map_sum, map_mul, aeval_X, aeval_C] using hc
  have hp0 : p = 0 := (algebraicIndependent_iff.1 hQbar) p hpe
  have hc0 : c 0 = 0 := by
    have := congrArg (MvPolynomial.eval (0 : Fin n → ↥(algebraicClosure ℚ F))) hp0
    simpa [hp] using this
  intro i
  refine Fin.cases hc0 (fun j => ?_) i
  have := congrArg (MvPolynomial.eval (Pi.single j (1 : ↥(algebraicClosure ℚ F)))) hp0
  simpa [hp, hc0, Pi.single_apply] using this

/-- **Lemma 1.8 (with Lemma 1.7).** (AIL) implies (4E). -/
theorem fourExp_of_ail {E : F → Fˣ} (hAIL : SatisfiesAIL F E) : SatisfiesFourExp F E := by
  intro x y hx hy
  by_contra hall
  push Not at hall
  have alg : ∀ i j, IsAlgebraic ℚ ((E (x i * y j) : Fˣ) : F) := fun i j => by
    have := hall i j
    unfold Transcendental at this
    exact not_not.1 this
  have hxp := pair_of_linInd hx
  have hyp := pair_of_linInd hy
  have hx0 : x 0 ≠ 0 := hx.ne_zero 0
  have hy0 : y 0 ≠ 0 := hy.ne_zero 0
  set a := x 0 * y 0 with ha
  set b := x 0 * y 1 with hb
  set c := x 1 * y 0 with hc
  set d := x 1 * y 1 with hd
  have had : a * d = b * c := by simp only [ha, hb, hc, hd]; ring
  -- `a, b` are `ℚ`-independent
  have hab : ∀ s t : ℚ, (s : F) * a + (t : F) * b = 0 → s = 0 ∧ t = 0 := by
    intro s t h
    have h' : x 0 * ((s : F) * y 0 + (t : F) * y 1) = 0 := by
      rw [← h]; simp only [ha, hb]; ring
    exact hyp s t ((mul_eq_zero.1 h').resolve_left hx0)
  have habLI : LinearIndependent ℚ ![a, b] := linInd_pair hab
  -- Step 1: `c ∈ span_ℚ(a, b)`, as an explicit relation with `g₂ ≠ 0`.
  have step1 : ∃ g₀ g₁ g₂ : ℚ, (g₀ : F) * a + (g₁ : F) * b + (g₂ : F) * c = 0 ∧
      (g₀ ≠ 0 ∨ g₁ ≠ 0 ∨ g₂ ≠ 0) := by
    have h4 : ¬ LinearIndependent ℚ ![a, b, c, d] := by
      refine not_linInd_of_poly hAIL ![a, b, c, d] ?_ (X 0 * X 3 - X 1 * X 2) ?_ ?_
      · intro i; fin_cases i
        · exact alg 0 0
        · exact alg 0 1
        · exact alg 1 0
        · exact alg 1 1
      · intro h
        have := congrArg (MvPolynomial.eval ![(1 : ℚ), 0, 0, 1]) h
        simp at this
      · simp [had]
    obtain ⟨g₀, g₁, g₂, g₃, hg, hne⟩ := rel4 h4
    by_cases hg₃ : g₃ = 0
    · refine ⟨g₀, g₁, g₂, by simpa [hg₃] using hg, ?_⟩
      rcases hne with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact absurd hg₃ h
    · apply rel3
      refine not_linInd_of_poly hAIL ![a, b, c] ?_
        (X 0 * (C g₀ * X 0 + C g₁ * X 1 + C g₂ * X 2) + C g₃ * X 1 * X 2) ?_ ?_
      · intro i; fin_cases i
        · exact alg 0 0
        · exact alg 0 1
        · exact alg 1 0
      · intro h
        have := congrArg (MvPolynomial.eval ![(0 : ℚ), 1, 1]) h
        simp at this
        exact hg₃ this
      · simp only [map_add, map_mul, aeval_X, aeval_C, eq_ratCast]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        linear_combination a * hg - (g₃ : F) * had
  obtain ⟨g₀, g₁, g₂, hg, hne⟩ := step1
  have hg₂ : g₂ ≠ 0 := by
    intro h0
    have := hab g₀ g₁ (by simpa [h0] using hg)
    rcases hne with h | h | h
    · exact h this.1
    · exact h this.2
    · exact h h0
  have hg₁ : g₁ ≠ 0 := by
    intro h1
    have h' : y 0 * ((g₀ : F) * x 0 + (g₂ : F) * x 1) = 0 := by
      rw [← hg]; simp only [ha, hb, hc, h1]; push_cast; ring
    exact hg₂ (hxp g₀ g₂ ((mul_eq_zero.1 h').resolve_left hy0)).2
  -- Step 2: `d ∈ span_ℚ(a, b)`.
  have h3 : ¬ LinearIndependent ℚ ![a, b, d] := by
    refine not_linInd_of_poly hAIL ![a, b, d] ?_
      (C g₂ * X 0 * X 2 + X 1 * (C g₀ * X 0 + C g₁ * X 1)) ?_ ?_
    · intro i; fin_cases i
      · exact alg 0 0
      · exact alg 0 1
      · exact alg 1 1
    · intro h
      have := congrArg (MvPolynomial.eval ![(1 : ℚ), 0, 1]) h
      simp at this
      exact hg₂ this
    · simp only [map_add, map_mul, aeval_X, aeval_C, eq_ratCast]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      linear_combination b * hg + (g₂ : F) * had
  obtain ⟨h₀, h₁, h₂, hh, hne'⟩ := rel3 h3
  have hh₂ : h₂ ≠ 0 := by
    intro h0
    have := hab h₀ h₁ (by simpa [h0] using hh)
    rcases hne' with h | h | h
    · exact h this.1
    · exact h this.2
    · exact h h0
  -- Step 3: a non-zero quadratic relation between the independent `a, b`.
  refine not_linInd_of_poly hAIL ![a, b] ?_
    (C (-(g₂ * h₀)) * X 0 ^ 2 + C (h₂ * g₀ - g₂ * h₁) * X 0 * X 1 + C (h₂ * g₁) * X 1 ^ 2)
    ?_ ?_ habLI
  · intro i; fin_cases i
    · exact alg 0 0
    · exact alg 0 1
  · intro h
    have := congrArg (MvPolynomial.eval ![(0 : ℚ), 1]) h
    simp at this
    rcases this with h | h
    · exact hh₂ h
    · exact hg₁ h
  · simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, eq_ratCast]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    linear_combination -(g₂ : F) * a * hh + (h₂ : F) * b * hg + (g₂ : F) * (h₂ : F) * had

/-- **Lemma 1.8, second half.** (4E) implies (6E). -/
theorem sixExp_of_fourExp {E : F → Fˣ} (h4 : SatisfiesFourExp F E) : SatisfiesSixExp F E := by
  intro x y hx hy
  let f : Fin 2 → Fin 3 := ![0, 1]
  have hf : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [f]
  obtain ⟨i, j, hij⟩ := h4 x (y ∘ f) hx (hy.comp f hf)
  exact ⟨i, f j, hij⟩

/-- **R4.1a.** In every algebraically closed characteristic-zero E-field,
`(AIL) ⇒ (Baker) ∧ (4E) ∧ (6E)`. -/
theorem r4_1a : PiTower.FrozenRound4.T_R4_1a := by
  intro F _ _ _ E _ hAIL
  exact ⟨baker_of_ail hAIL, fourExp_of_ail hAIL, sixExp_of_fourExp (fourExp_of_ail hAIL)⟩

end PiTower.AbstractExpImplications
