import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Exponential
import PiTower.Verified.Defs
import PiTower.Verified.PiTranscendental
import PiTower.Verified.LogTranscendence
import PiTower.Verified.ConsecutiveExclusion
import PiTower.Verified.SchanuelImpliesTet4
import PiTower.Verified.ConditionalReductions

/-!
# Rung 6: Minimal Conditional Hypothesis Lattice (`PiTower.Verified.MinimalHypotheses`)

Tightens the Round 1 conditional reductions into a minimal hypothesis lattice for
`tetration Real.pi 4 ∉ ℤ`:

1. **Linear-Independence Downgrade (Downgrade #1):**
   - `algIndep_tet3_implies_linIndep_one_pi_tet2_tet3`: shows that `ℚ`-linear independence of
     `![1, Real.pi, tetration Real.pi 2, tetration Real.pi 3]` is strictly weaker than
     multivariate algebraic independence of `![Real.pi, tetration Real.pi 2, tetration Real.pi 3]`.
   - `linIndep_tet3_and_step5_implies_transcendental_tet4` and
     `linIndep_tet3_and_step5_implies_not_int_tet4`: proves that `ℚ`-linear independence of
     `![1, Real.pi, tetration Real.pi 2, tetration Real.pi 3]` together with the single `n = 5`
     pointwise Schanuel bound `SchanuelAtPiTower 4` already implies `Transcendental ℚ (tetration Real.pi 4)`
     and `¬ ∃ N : ℤ, tetration Real.pi 4 = (N : ℝ)`.

2. **Two-Element `(π, ^5 π)` Collapse (Downgrade #2):**
   - `tet4_not_int_of_tet5_not_mem_adjoin_pi`: `tetration Real.pi 5 ∉ ℚ[π]` rules out
     `tetration Real.pi 4 ∈ ℤ`.
   - `tet4_not_rat_of_algIndep_pi_tet5`: `AlgebraicIndependent ℚ ![Real.pi, tetration Real.pi 5]`
     rules out `tetration Real.pi 4 ∈ ℚ` (and hence `∈ ℤ`).

3. **2-Tuple and 3-Tuple Schanuel Consequences under `tetration Real.pi 4 = N` (Downgrade #3):**
   - Unconditionally proves `ℚ`-linear independence of
     `![Complex.I * Real.pi, Real.log Real.pi, tetration Real.pi 3 * Real.log Real.pi]`
     and `![Complex.I * Real.pi, Real.log (N : ℝ)]` whenever `tetration Real.pi 4 = (N : ℝ)`.
   - Deduces under pointwise 3-tuple Schanuel that
     `AlgebraicIndependent ℚ ![Real.pi, Real.log Real.pi, tetration Real.pi 3]`,
     and under pointwise 2-tuple Schanuel that
     `AlgebraicIndependent ℚ ![Real.pi, tetration Real.pi 3 * Real.log Real.pi]`.

4. **Euler-Period & Prime-Power Splitting Bridges (Downgrade #4):**
   - `tet4_int_implies_exp_two_pi_I_mul_eq_one` and `tet4_int_implies_sin_pi_mul_eq_zero`.
   - `tet4_pi_eq_pow_iff_div_log` and prime-power linear-form exclusion.
-/

namespace PiTower

open scoped Cardinal

/-! ## Helpers: Real Descent & Pointwise Schanuel Predicate -/

/-- Pointwise Schanuel inequality restricted to a single complex tuple `z : Fin n → ℂ`. -/
def SchanuelAt {n : ℕ} (z : Fin n → ℂ) : Prop :=
  LinearIndependent ℚ z →
  (n : Cardinal) ≤
    Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

/-- Universal `SchanuelConjecture` implies `SchanuelAt z` for every tuple `z`. -/
theorem schanuel_implies_schanuelAt (hS : SchanuelConjecture) {n : ℕ} (z : Fin n → ℂ) :
    SchanuelAt z :=
  fun hlin => hS n z hlin

/-- Descend algebraic independence over `ℚ` from complex-coerced real tuples to `ℝ`. -/
theorem algIndep_real_of_ofReal {m : ℕ} {v : Fin m → ℝ}
    (hind : AlgebraicIndependent ℚ (fun i : Fin m => ((v i : ℝ) : ℂ))) :
    AlgebraicIndependent ℚ v := by
  rw [algebraicIndependent_iff] at hind ⊢
  intro P hP_eval
  apply hind P
  have hcomp : ∀ Q : MvPolynomial (Fin m) ℚ,
      MvPolynomial.aeval (fun i : Fin m => ((v i : ℝ) : ℂ)) Q =
      ((MvPolynomial.aeval v Q : ℝ) : ℂ) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp]
  rw [hcomp P, hP_eval, Complex.ofReal_zero]

/-- Descend transcendence over `ℚ` from `(x : ℂ)` to `x : ℝ`. -/
theorem transcendental_real_of_ofReal {x : ℝ}
    (htrans : Transcendental ℚ ((x : ℝ) : ℂ)) :
    Transcendental ℚ x := by
  intro halg
  apply htrans
  rcases halg with ⟨p, hp, hpeval⟩
  refine ⟨p, hp, ?_⟩
  have hcomp : Polynomial.aeval ((x : ℝ) : ℂ) p = ((Polynomial.aeval x p : ℝ) : ℂ) := by
    simpa using (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℚ ℝ ℂ) x p)
  rw [hcomp, hpeval, Complex.ofReal_zero]

/-! ## Section 1: Downgrade #1 — `LinearIndependent` vs `AlgebraicIndependent` -/

/-- Algebraic independence of `![π, ^2 π, ^3 π]` over `ℚ` implies `ℚ`-linear independence
of `![1, π, ^2 π, ^3 π]`. -/
theorem algIndep_tet3_implies_linIndep_one_pi_tet2_tet3
    (hind : AlgebraicIndependent ℚ ![Real.pi, tetration Real.pi 2, tetration Real.pi 3]) :
    LinearIndependent ℚ ![1, Real.pi, tetration Real.pi 2, tetration Real.pi 3] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : (g 0 : ℝ) + (g 1 : ℝ) * Real.pi + (g 2 : ℝ) * tetration Real.pi 2 +
      (g 3 : ℝ) * tetration Real.pi 3 = 0 := by
    simpa [Fin.sum_univ_four, Rat.smul_def, add_assoc] using hg
  let P : MvPolynomial (Fin 3) ℚ :=
    MvPolynomial.C (g 0) +
      MvPolynomial.C (g 1) * MvPolynomial.X 0 +
      MvPolynomial.C (g 2) * MvPolynomial.X 1 +
      MvPolynomial.C (g 3) * MvPolynomial.X 2
  have hP_eval : MvPolynomial.aeval ![Real.pi, tetration Real.pi 2, tetration Real.pi 3] P = 0 := by
    simp only [P, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    simpa [eq_ratCast] using hsum
  have hP_zero : P = 0 := (algebraicIndependent_iff.mp hind) P hP_eval
  have hg0 : g 0 = 0 := by
    have hc := congrArg (fun p : MvPolynomial (Fin 3) ℚ => p.coeff 0) hP_zero
    simp [P, MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X] at hc
    exact hc
  have hg1 : g 1 = 0 := by
    have hc := congrArg (fun p : MvPolynomial (Fin 3) ℚ => p.coeff (Finsupp.single 0 1)) hP_zero
    have h0 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 0 1 := by
      intro h; have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) h; simp at this
    have h10 : Finsupp.single (1 : Fin 3) (1 : ℕ) ≠ Finsupp.single 0 1 := by
      intro h; have := congrArg (fun f : Fin 3 →₀ ℕ => f 1) h; simp at this
    have h20 : Finsupp.single (2 : Fin 3) (1 : ℕ) ≠ Finsupp.single 0 1 := by
      intro h; have := congrArg (fun f : Fin 3 →₀ ℕ => f 2) h; simp at this
    simp [P, MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
      h0, h10, h20] at hc
    exact hc
  have hg2 : g 2 = 0 := by
    have hc := congrArg (fun p : MvPolynomial (Fin 3) ℚ => p.coeff (Finsupp.single 1 1)) hP_zero
    have h0 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 1 1 := by
      intro h; have := congrArg (fun f : Fin 3 →₀ ℕ => f 1) h; simp at this
    have h01 : Finsupp.single (0 : Fin 3) (1 : ℕ) ≠ Finsupp.single 1 1 := by
      intro h; have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) h; simp at this
    have h21 : Finsupp.single (2 : Fin 3) (1 : ℕ) ≠ Finsupp.single 1 1 := by
      intro h; have := congrArg (fun f : Fin 3 →₀ ℕ => f 2) h; simp at this
    simp [P, MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
      h0, h01, h21] at hc
    exact hc
  have hg3 : g 3 = 0 := by
    have hc := congrArg (fun p : MvPolynomial (Fin 3) ℚ => p.coeff (Finsupp.single 2 1)) hP_zero
    have h0 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 2 1 := by
      intro h; have := congrArg (fun f : Fin 3 →₀ ℕ => f 2) h; simp at this
    have h02 : Finsupp.single (0 : Fin 3) (1 : ℕ) ≠ Finsupp.single 2 1 := by
      intro h; have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) h; simp at this
    have h12 : Finsupp.single (1 : Fin 3) (1 : ℕ) ≠ Finsupp.single 2 1 := by
      intro h; have := congrArg (fun f : Fin 3 →₀ ℕ => f 1) h; simp at this
    simp [P, MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
      h0, h02, h12] at hc
    exact hc
  intro i
  fin_cases i
  · exact hg0
  · exact hg1
  · exact hg2
  · exact hg3

/-- `ℚ`-linear independence of `![1, π, ^2 π, ^3 π]` alone suffices for `ℚ`-linear independence
of the 5-element Schanuel exponent tuple `piTowerExponents 4`. -/
theorem linearIndependent_piTowerExponents_four_of_linIndep_tet3
    (hlin : LinearIndependent ℚ ![1, Real.pi, tetration Real.pi 2, tetration Real.pi 3]) :
    LinearIndependent ℚ (piTowerExponents 4) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : (g 0 : ℂ) * (Complex.I * (Real.pi : ℂ)) +
      (∑ j : Fin 4, (g j.succ : ℂ) * ((tetration Real.pi j.1 : ℝ) : ℂ)) *
        ((Real.log Real.pi : ℝ) : ℂ) = 0 := by
    rw [Fin.sum_univ_succ] at hg
    simp only [piTowerExponents, piSchanuelExponents_zero, piSchanuelExponents_succ,
      Rat.smul_def] at hg
    rw [Finset.sum_mul]
    simpa [mul_assoc] using hg
  have hreal_sum_im :
      ((∑ j : Fin 4, (g j.succ : ℂ) * ((tetration Real.pi j.1 : ℝ) : ℂ)) *
        ((Real.log Real.pi : ℝ) : ℂ)).im = 0 := by
    have hcast : (∑ j : Fin 4, (g j.succ : ℂ) * ((tetration Real.pi j.1 : ℝ) : ℂ)) *
        ((Real.log Real.pi : ℝ) : ℂ) =
        (((∑ j : Fin 4, (g j.succ : ℝ) * tetration Real.pi j.1) *
          Real.log Real.pi : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.ofReal_im]
  have him := congrArg Complex.im hsum
  rw [Complex.add_im, hreal_sum_im, add_zero, Complex.zero_im] at him
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.ratCast_re, Complex.ratCast_im, zero_mul, add_zero, mul_zero, one_mul] at him
  have hg0 : g 0 = 0 := by
    have h1 : (g 0 : ℝ) = 0 := (mul_eq_zero.mp (by linarith)).resolve_right Real.pi_ne_zero
    exact_mod_cast h1
  rw [hg0, Rat.cast_zero, zero_mul, zero_add] at hsum
  have hlin_C : ∑ j : Fin 4, (g j.succ : ℂ) * ((tetration Real.pi j.1 : ℝ) : ℂ) = 0 :=
    (mul_eq_zero.mp hsum).resolve_right (Complex.ofReal_ne_zero.mpr log_pi_ne_zero)
  have hlin_R : ∑ j : Fin 4, (g j.succ : ℝ) * tetration Real.pi j.1 = 0 := by
    have hcast : ((∑ j : Fin 4, (g j.succ : ℝ) * tetration Real.pi j.1 : ℝ) : ℂ) = 0 := by
      push_cast
      exact hlin_C
    exact Complex.ofReal_eq_zero.mp hcast
  have hlin_vec :
      ∑ j : Fin 4, (g j.succ) • (![1, Real.pi, tetration Real.pi 2, tetration Real.pi 3] j) = 0 := by
    have hfun : ∀ j : Fin 4,
        ![1, Real.pi, tetration Real.pi 2, tetration Real.pi 3] j = tetration Real.pi j.1 := by
      intro j
      fin_cases j <;> simp
    simp_rw [hfun, Rat.smul_def]
    exact hlin_R
  have hsucc : ∀ j : Fin 4, g j.succ = 0 := Fintype.linearIndependent_iff.mp hlin _ hlin_vec
  intro i
  refine Fin.cases hg0 hsucc i

/-- Minimal Step-5 Lift (Algebraic Independence of `piTowerFamily 4`):
assuming ONLY `LinearIndependent ℚ ![1, π, ^2 π, ^3 π]` and `SchanuelAtPiTower 4`. -/
theorem linIndep_tet3_and_step5_implies_algIndep_piTowerFamily_four
    (hlin : LinearIndependent ℚ ![1, Real.pi, tetration Real.pi 2, tetration Real.pi 3])
    (hS4 : SchanuelAtPiTower 4) :
    AlgebraicIndependent ℚ (piTowerFamily 4) := by
  have hexp := linearIndependent_piTowerExponents_four_of_linIndep_tet3 hlin
  have htr := hS4 hexp
  have hmono : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        (Set.range (piSchanuelExponents 4) ∪ Set.range (Complex.exp ∘ piSchanuelExponents 4))) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (insert Complex.I (Set.range (piTowerFamily 4)))) :=
    trdeg_le_of_injective
      (IntermediateField.inclusion (schanuelField_le_adjoin_I_piTowerFamily 4 (by decide)))
      (IntermediateField.inclusion_injective _)
  have hle : ((5 : ℕ) : Cardinal) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range (piTowerFamily 4))) :=
    htr.trans (hmono.trans (trdeg_adjoin_insert_I_le _))
  exact algIndep_of_card_le_trdeg_adjoin (piTowerFamily 4) hle

/-- Downgrade #1 main theorem (1): `LinearIndependent ℚ ![1, π, ^2 π, ^3 π]` and the single
`n = 5` Schanuel bound `SchanuelAtPiTower 4` imply `Transcendental ℚ (tetration Real.pi 4)`. -/
theorem linIndep_tet3_and_step5_implies_transcendental_tet4
    (hlin : LinearIndependent ℚ ![1, Real.pi, tetration Real.pi 2, tetration Real.pi 3])
    (hS4 : SchanuelAtPiTower 4) :
    Transcendental ℚ (tetration Real.pi 4) := by
  have hind4 := linIndep_tet3_and_step5_implies_algIndep_piTowerFamily_four hlin hS4
  have htrans_C : Transcendental ℚ ((tetration Real.pi 4 : ℝ) : ℂ) :=
    hind4.transcendental ⟨4, by decide⟩
  exact transcendental_real_of_ofReal htrans_C

/-- Downgrade #1 main theorem (2): `LinearIndependent ℚ ![1, π, ^2 π, ^3 π]` and
`SchanuelAtPiTower 4` imply `tetration Real.pi 4` is not an integer. -/
theorem linIndep_tet3_and_step5_implies_not_int_tet4
    (hlin : LinearIndependent ℚ ![1, Real.pi, tetration Real.pi 2, tetration Real.pi 3])
    (hS4 : SchanuelAtPiTower 4) :
    ¬ ∃ N : ℤ, tetration Real.pi 4 = (N : ℝ) := by
  rintro ⟨N, hN⟩
  apply linIndep_tet3_and_step5_implies_transcendental_tet4 hlin hS4
  rw [hN]
  simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (N : ℚ))

/-! ## Section 2: Downgrade #2 — 2-Element `(π, ^5 π)` Collapse -/

/-- If `tetration Real.pi 5 ∉ ℚ[π]`, then `tetration Real.pi 4` cannot be an integer
(since `tetration Real.pi 4 = N ≥ 4` would force `tetration Real.pi 5 = π ^ N ∈ ℚ[π]`). -/
theorem tet4_not_int_of_tet5_not_mem_adjoin_pi
    (hnot : ¬ (tetration Real.pi 5 ∈ Algebra.adjoin ℚ ({Real.pi} : Set ℝ))) :
    ¬ ∃ N : ℤ, tetration Real.pi 4 = (N : ℝ) := by
  rintro ⟨N, hN⟩
  apply hnot
  have hN_gt3 : (3 : ℤ) < N := tet4_pi_eq_int_gt_three N hN
  have hN_cast : (N : ℝ) = ((N.toNat : ℕ) : ℝ) := by
    have : (N.toNat : ℤ) = N := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this.symm
  have htet5 : tetration Real.pi 5 = Real.pi ^ N.toNat := by
    rw [tetration_succ, hN, hN_cast, Real.rpow_natCast]
  rw [htet5]
  exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton Real.pi)) N.toNat

/-- Two-element collapse: algebraic independence of just the pair `![π, ^5 π]` over `ℚ`
excludes `tetration Real.pi 4` from `ℚ`. -/
theorem tet4_not_rat_of_algIndep_pi_tet5
    (hind : AlgebraicIndependent ℚ ![Real.pi, tetration Real.pi 5]) :
    ¬ ∃ q : ℚ, tetration Real.pi 4 = (q : ℝ) := by
  rintro ⟨q, hq⟩
  have hgt1 : (1 : ℝ) < (q : ℝ) := by
    rw [← hq]
    exact one_lt_tetration_pi (by decide)
  have hq_pos : (0 : ℚ) < q := by exact_mod_cast (zero_lt_one.trans hgt1)
  have hnum_pos : (0 : ℤ) < q.num := Rat.num_pos.mpr hq_pos
  let p : ℕ := q.num.toNat
  let d : ℕ := q.den
  have hd_pos : 0 < d := q.pos
  have hq_cast : (q : ℝ) = (p : ℝ) / (d : ℝ) := by
    rw [Rat.cast_def]
    have hp_eq : (q.num : ℝ) = (p : ℝ) := by
      have : (q.num : ℤ) = (p : ℤ) := (Int.toNat_of_nonneg hnum_pos.le).symm
      exact_mod_cast this
    rw [hp_eq]
  have hpow_eq : (tetration Real.pi 5) ^ d = Real.pi ^ p := by
    rw [tetration_succ, hq, hq_cast]
    rw [← Real.rpow_natCast (Real.pi ^ ((p : ℝ) / (d : ℝ))) d]
    rw [← Real.rpow_mul Real.pi_pos.le]
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    rw [div_mul_cancel₀ _ hd_ne, Real.rpow_natCast]
  let P : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1 ^ d - MvPolynomial.X 0 ^ p
  have hP_eval : MvPolynomial.aeval ![Real.pi, tetration Real.pi 5] P = 0 := by
    simp only [P, map_sub, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      hpow_eq, sub_self]
  have hP_zero : P = 0 := (algebraicIndependent_iff.mp hind) P hP_eval
  have hP_eq : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ d = MvPolynomial.X 0 ^ p :=
    sub_eq_zero.mp hP_zero
  have hc := congrArg (fun r : MvPolynomial (Fin 2) ℚ => r.coeff (Finsupp.single 1 d)) hP_eq
  have hne : Finsupp.single (0 : Fin 2) p ≠ Finsupp.single (1 : Fin 2) d := by
    intro heq
    have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
    simp at h1
    omega
  have hX1 : ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ d).coeff (Finsupp.single 1 d) = 1 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
    simp
  have hX0 : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ p).coeff (Finsupp.single 1 d) = 0 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
    simp [hne]
  rw [hX1, hX0] at hc
  exact one_ne_zero hc

/-- Corollary: `AlgebraicIndependent ℚ ![π, ^5 π]` implies `tetration Real.pi 4` is not an integer. -/
theorem tet4_not_int_of_algIndep_pi_tet5
    (hind : AlgebraicIndependent ℚ ![Real.pi, tetration Real.pi 5]) :
    ¬ ∃ N : ℤ, tetration Real.pi 4 = (N : ℝ) := by
  rintro ⟨N, hN⟩
  exact tet4_not_rat_of_algIndep_pi_tet5 hind ⟨(N : ℚ), by simpa using hN⟩

/-! ## Section 3: Downgrade #3 — 2-Tuple & 3-Tuple Schanuel Consequences under `^4 π = N` -/

/-- The 3-element Schanuel exponent tuple `![I * π, log π, (^3 π) * log π]`. -/
noncomputable def piTet4ThreeTuple : Fin 3 → ℂ :=
  ![Complex.I * (Real.pi : ℂ),
    ((Real.log Real.pi : ℝ) : ℂ),
    ((tetration Real.pi 3 * Real.log Real.pi : ℝ) : ℂ)]

/-- The 2-element Schanuel exponent tuple `![I * π, log N]`. -/
noncomputable def piLogIntTwoTuple (N : ℤ) : Fin 2 → ℂ :=
  ![Complex.I * (Real.pi : ℂ), ((Real.log (N : ℝ) : ℝ) : ℂ)]

/-- Unconditional 3-tuple linear independence under the counter-assumption `tetration Real.pi 4 = N`:
uses `tet4_int_implies_irrational_tet3` from `ConditionalReductions.lean`. -/
theorem linIndep_three_tuple_of_tet4_int {N : ℤ} (hN : tetration Real.pi 4 = (N : ℝ)) :
    LinearIndependent ℚ piTet4ThreeTuple := by
  have hirr : Irrational (tetration Real.pi 3) := tet4_int_implies_irrational_tet3 ⟨N, hN⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : (g 0 : ℂ) * (Complex.I * (Real.pi : ℂ)) +
      (g 1 : ℂ) * ((Real.log Real.pi : ℝ) : ℂ) +
      (g 2 : ℂ) * ((tetration Real.pi 3 * Real.log Real.pi : ℝ) : ℂ) = 0 := by
    simpa [piTet4ThreeTuple, Fin.sum_univ_three, Rat.smul_def, add_assoc] using hg
  have him := congrArg Complex.im hsum
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.ratCast_re, Complex.ratCast_im, zero_mul, add_zero, mul_zero,
    one_mul, Complex.zero_im] at him
  have hg0 : g 0 = 0 := by
    have h1 : (g 0 : ℝ) = 0 := (mul_eq_zero.mp (by linarith)).resolve_right Real.pi_ne_zero
    exact_mod_cast h1
  have hre := congrArg Complex.re hsum
  simp only [hg0, Rat.cast_zero, zero_mul, zero_add, Complex.add_re, Complex.mul_re,
    Complex.ratCast_re, Complex.ratCast_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.zero_re] at hre
  have hfac : ((g 1 : ℝ) + (g 2 : ℝ) * tetration Real.pi 3) * Real.log Real.pi = 0 := by
    linarith
  have hlin : (g 1 : ℝ) + (g 2 : ℝ) * tetration Real.pi 3 = 0 :=
    (mul_eq_zero.mp hfac).resolve_right log_pi_ne_zero
  have hg2 : g 2 = 0 := by
    by_contra hg2_ne
    have hg2_R : (g 2 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hg2_ne
    apply hirr
    refine ⟨-(g 1 / g 2), ?_⟩
    push_cast
    field_simp [hg2_R]
    linarith
  have hg1 : g 1 = 0 := by
    simpa [hg2] using hlin
  intro i
  fin_cases i
  · exact hg0
  · exact hg1
  · exact hg2

/-- Unconditional 2-tuple linear independence of `![I * π, log N]` for every integer `N ≥ 2`. -/
theorem linIndep_two_tuple_of_int_ge_two {N : ℤ} (hN : 2 ≤ N) :
    LinearIndependent ℚ (piLogIntTwoTuple N) := by
  have hlog_ne : Real.log (N : ℝ) ≠ 0 := by
    have hgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show (1 : ℤ) < N by omega)
    exact (Real.log_pos hgt1).ne'
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : (g 0 : ℂ) * (Complex.I * (Real.pi : ℂ)) +
      (g 1 : ℂ) * ((Real.log (N : ℝ) : ℝ) : ℂ) = 0 := by
    simpa [piLogIntTwoTuple, Fin.sum_univ_two, Rat.smul_def] using hg
  have him := congrArg Complex.im hsum
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.ratCast_re, Complex.ratCast_im, zero_mul, add_zero, mul_zero,
    one_mul, Complex.zero_im] at him
  have hg0 : g 0 = 0 := by
    have h1 : (g 0 : ℝ) = 0 := (mul_eq_zero.mp (by linarith)).resolve_right Real.pi_ne_zero
    exact_mod_cast h1
  have hre := congrArg Complex.re hsum
  simp only [hg0, Rat.cast_zero, zero_mul, zero_add, Complex.mul_re, Complex.ratCast_re,
    Complex.ratCast_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.zero_re] at hre
  have hg1 : g 1 = 0 := by
    have h1 : (g 1 : ℝ) = 0 := (mul_eq_zero.mp hre).resolve_right hlog_ne
    exact_mod_cast h1
  intro i
  fin_cases i
  · exact hg0
  · exact hg1

/-- Under 3-tuple Schanuel on `piTet4ThreeTuple` and `tetration Real.pi 4 = N`,
the three real numbers `![π, log π, ^3 π]` are algebraically independent over `ℚ`. -/
theorem schanuel3_and_tet4_int_implies_algIndep_pi_log_pi_tet3 {N : ℤ}
    (hN : tetration Real.pi 4 = (N : ℝ))
    (hS3 : SchanuelAt piTet4ThreeTuple) :
    AlgebraicIndependent ℚ ![Real.pi, Real.log Real.pi, tetration Real.pi 3] := by
  have hlin := linIndep_three_tuple_of_tet4_int hN
  have htr := hS3 hlin
  let v : Fin 3 → ℝ := ![Real.pi, Real.log Real.pi, tetration Real.pi 3]
  let vC : Fin 3 → ℂ := fun i => ((v i : ℝ) : ℂ)
  let L := IntermediateField.adjoin ℚ (insert Complex.I (Set.range vC))
  have hI : Complex.I ∈ L := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)
  have hpi : (Real.pi : ℂ) ∈ L :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨0, rfl⟩)
  have hlog : ((Real.log Real.pi : ℝ) : ℂ) ∈ L :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨1, rfl⟩)
  have htet3 : ((tetration Real.pi 3 : ℝ) : ℂ) ∈ L :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨2, rfl⟩)
  have hsub :
      IntermediateField.adjoin ℚ
          (Set.range piTet4ThreeTuple ∪ Set.range (Complex.exp ∘ piTet4ThreeTuple)) ≤ L := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact L.mul_mem hI hpi
      · exact hlog
      · simpa [piTet4ThreeTuple, Complex.ofReal_mul] using L.mul_mem htet3 hlog
    · simp only [Function.comp_apply]
      fin_cases i
      · change Complex.exp (Complex.I * (Real.pi : ℂ)) ∈ L
        rw [mul_comm, Complex.exp_pi_mul_I]
        exact L.neg_mem L.one_mem
      · change Complex.exp ((Real.log Real.pi : ℝ) : ℂ) ∈ L
        rw [← Complex.ofReal_exp, Real.exp_log Real.pi_pos]
        exact hpi
      · change Complex.exp ((tetration Real.pi 3 * Real.log Real.pi : ℝ) : ℂ) ∈ L
        rw [← Complex.ofReal_exp, ← tetration_exp_log Real.pi_pos 3, hN]
        have hN_cast : ((N : ℝ) : ℂ) = algebraMap ℚ ℂ (N : ℚ) := by simp
        rw [hN_cast]
        exact L.algebraMap_mem (N : ℚ)
  have hmono :
      Algebra.trdeg ℚ
          (IntermediateField.adjoin ℚ
            (Set.range piTet4ThreeTuple ∪ Set.range (Complex.exp ∘ piTet4ThreeTuple))) ≤
        Algebra.trdeg ℚ L :=
    trdeg_le_of_injective (IntermediateField.inclusion hsub) (IntermediateField.inclusion_injective _)
  have hle : ((3 : ℕ) : Cardinal) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range vC)) :=
    htr.trans (hmono.trans (trdeg_adjoin_insert_I_le _))
  exact algIndep_real_of_ofReal (algIndep_of_card_le_trdeg_adjoin vC hle)

/-- Under 2-tuple Schanuel on `![I * π, log N]` and `tetration Real.pi 4 = N`,
the pair `![π, (^3 π) * log π]` is algebraically independent over `ℚ`. -/
theorem schanuel2_and_tet4_int_implies_algIndep_pi_tet3_mul_log_pi {N : ℤ}
    (hN : tetration Real.pi 4 = (N : ℝ))
    (hS2 : SchanuelAt (piLogIntTwoTuple N)) :
    AlgebraicIndependent ℚ ![Real.pi, tetration Real.pi 3 * Real.log Real.pi] := by
  have hN_gt3 : (3 : ℤ) < N := tet4_pi_eq_int_gt_three N hN
  have hlin := linIndep_two_tuple_of_int_ge_two (N := N) (by omega)
  have htr := hS2 hlin
  have hlog_eq : tetration Real.pi 3 * Real.log Real.pi = Real.log (N : ℝ) :=
    (tet4_pi_eq_int_iff_log N (by omega)).mp hN
  let v : Fin 2 → ℝ := ![Real.pi, tetration Real.pi 3 * Real.log Real.pi]
  let vC : Fin 2 → ℂ := fun i => ((v i : ℝ) : ℂ)
  let L := IntermediateField.adjoin ℚ (insert Complex.I (Set.range vC))
  have hI : Complex.I ∈ L := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)
  have hpi : (Real.pi : ℂ) ∈ L :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨0, rfl⟩)
  have hlogN : ((Real.log (N : ℝ) : ℝ) : ℂ) ∈ L := by
    rw [← hlog_eq]
    exact IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨1, rfl⟩)
  have hsub :
      IntermediateField.adjoin ℚ
          (Set.range (piLogIntTwoTuple N) ∪ Set.range (Complex.exp ∘ piLogIntTwoTuple N)) ≤ L := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact L.mul_mem hI hpi
      · exact hlogN
    · simp only [Function.comp_apply]
      fin_cases i
      · change Complex.exp (Complex.I * (Real.pi : ℂ)) ∈ L
        rw [mul_comm, Complex.exp_pi_mul_I]
        exact L.neg_mem L.one_mem
      · change Complex.exp ((Real.log (N : ℝ) : ℝ) : ℂ) ∈ L
        have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show (0 : ℤ) < N by omega)
        rw [← Complex.ofReal_exp, Real.exp_log hN_pos]
        have hN_cast : ((N : ℝ) : ℂ) = algebraMap ℚ ℂ (N : ℚ) := by simp
        rw [hN_cast]
        exact L.algebraMap_mem (N : ℚ)
  have hmono :
      Algebra.trdeg ℚ
          (IntermediateField.adjoin ℚ
            (Set.range (piLogIntTwoTuple N) ∪ Set.range (Complex.exp ∘ piLogIntTwoTuple N))) ≤
        Algebra.trdeg ℚ L :=
    trdeg_le_of_injective (IntermediateField.inclusion hsub) (IntermediateField.inclusion_injective _)
  have hle : ((2 : ℕ) : Cardinal) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range vC)) :=
    htr.trans (hmono.trans (trdeg_adjoin_insert_I_le _))
  exact algIndep_real_of_ofReal (algIndep_of_card_le_trdeg_adjoin vC hle)

/-! ## Section 4: Downgrade #4 — Euler-Period & Prime-Power Splitting -/

/-- If `tetration Real.pi 4` is an integer, then `exp (2 * π * I * ^4 π) = 1`. -/
theorem tet4_int_implies_exp_two_pi_I_mul_eq_one
    (h : ∃ N : ℤ, tetration Real.pi 4 = (N : ℝ)) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((tetration Real.pi 4 : ℝ) : ℂ)) = 1 := by
  rcases h with ⟨N, hN⟩
  rw [hN]
  simpa [mul_comm, mul_assoc, mul_left_comm] using Complex.exp_int_mul_two_pi_mul_I N

/-- If `tetration Real.pi 4` is an integer, then `sin (π * ^4 π) = 0`. -/
theorem tet4_int_implies_sin_pi_mul_eq_zero
    (h : ∃ N : ℤ, tetration Real.pi 4 = (N : ℝ)) :
    Real.sin (Real.pi * tetration Real.pi 4) = 0 := by
  rcases h with ⟨N, hN⟩
  rw [hN, mul_comm]
  exact Real.sin_int_mul_pi N

/-- Prime-power splitting equivalence: for `m ≥ 1` and `k ≥ 1`,
`tetration Real.pi 4 = m ^ k ↔ (^3 π / k) * log π = log m`. -/
theorem tet4_pi_eq_pow_iff_div_log {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    tetration Real.pi 4 = (m : ℝ) ^ k ↔
      (tetration Real.pi 3 / (k : ℝ)) * Real.log Real.pi = Real.log (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [tetration_succ_eq_iff_mul_log_eq Real.pi_pos (pow_pos hm_pos k) 3, Real.log_pow]
  constructor
  · intro h
    rw [div_mul_eq_mul_div, div_eq_iff hk_ne]
    linarith
  · intro h
    have hmul := congrArg (fun t : ℝ => t * (k : ℝ)) h
    have h1 : (tetration Real.pi 3 / (k : ℝ)) * Real.log Real.pi * (k : ℝ) =
        tetration Real.pi 3 * Real.log Real.pi := by
      field_simp [hk_ne]
    linarith

/-- Prime-power linear-form exclusion bridge: if `p / q` approximates `tetration Real.pi 3 / k`
tightly enough relative to a Baker-type lower bound on `|q * log m - p * log π|`,
then `tetration Real.pi 4 ≠ m ^ k`. -/
theorem linear_form_logs_excludes_tet4_pow {m k : ℕ} {p q : ℤ} {ε : ℝ}
    (hm : 1 ≤ m) (hk : 1 ≤ k)
    (happrox : |(q : ℝ) * (tetration Real.pi 3 / (k : ℝ)) - (p : ℝ)| * Real.log Real.pi < ε)
    (hlower : ε ≤ |(q : ℝ) * Real.log (m : ℝ) - (p : ℝ) * Real.log Real.pi|) :
    tetration Real.pi 4 ≠ (m : ℝ) ^ k := by
  intro hEq
  have hlog : (tetration Real.pi 3 / (k : ℝ)) * Real.log Real.pi = Real.log (m : ℝ) :=
    (tet4_pi_eq_pow_iff_div_log hm hk).mp hEq
  have hlog_pos : 0 < Real.log Real.pi := Real.log_pos one_lt_pi
  have hid : (q : ℝ) * Real.log (m : ℝ) - (p : ℝ) * Real.log Real.pi =
      ((q : ℝ) * (tetration Real.pi 3 / (k : ℝ)) - (p : ℝ)) * Real.log Real.pi := by
    rw [← hlog]
    ring
  rw [hid, abs_mul, abs_of_pos hlog_pos] at hlower
  linarith

end PiTower
