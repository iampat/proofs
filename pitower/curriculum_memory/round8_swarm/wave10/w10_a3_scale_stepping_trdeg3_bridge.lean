import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Algebraic
import PiTower.Verified.Round8BivariateGelfondResultant
import PiTower.Verified.PiTowerTrdegTwo
import PiTower.Verified.HermiteLindemann

/-!
# Round 8 Wave 10 (`w10_a3_scale_stepping_trdeg3_bridge`): General Scale-Stepping Bivariate-to-Univariate `trdeg ≥ 3` Elimination Bridge

Unconditional Lean 4 formalization of the scale-stepping bivariate-to-univariate elimination
engine (`PiTower.Staging.W10A3ScaleSteppingTrdeg3`), built directly atop
`PiTower.Round8BivariateGelfondResultant`:

1. **Part 1 — Polynomial Transcendence Measure Predicate:**
   - `HasPolyTranscendenceMeasure α A B` (matching `W10-A1`'s `elementary_e_transcendence_measure`
     signature character-for-character),
   - `HasPolyTranscendenceMeasureExp α A B` and `HasPolyTranscendenceMeasureNonzero α A B`,
   - `hasPolyTranscendenceMeasureExp_iff_transcendental_and_measure` and
     `hasPolyTranscendenceMeasureExp_exp_one_iff`.

2. **Part 2 — Main Scale-Stepping Contradiction Theorem:**
   - `bivarWeight`, prime-power divisibility size bound `mul_bivarSize_le_bivarWeight_of_pow_dvd`,
     and maximal-exponent factorization `exists_pow_mul_not_dvd`.
   - Quantitative resultant degree, height, and `sylvEvalConst` bounds in terms of `bivarSize Q`.
   - `scale_stepping_false_of_poly_measure` (and `_nat` / `_exp` variants):
     given `AlgebraicIndependent ℚ ![α, β]`, `HasPolyTranscendenceMeasure α A B`, `1 ≤ σ`,
     `2 * (A + 1) * σ < E`, and a bivariate auxiliary sequence `P_m ≠ 0` of degree/log-norm
     `≤ O(m ^ σ)` and evaluation `≤ exp(-c₃ * m ^ E)`, derives `False` unconditionally via the
     last-good-scale `M` trick and single Sylvester resultant `resY Q G`.

3. **Part 3 — Subfield `3 ≤ Algebra.trdeg ℚ K` Wrapper:**
   - `three_le_trdeg_or_exists_algIndep_bivar_basis` and
     `three_le_trdeg_of_poly_measure_and_bivar_engine` (plus `Exp` and `Complex.exp 1` forms).

4. **Part 4 — O3 Controls:**
   - `transcendental_of_hasPolyTranscendenceMeasureExp`,
     `o3_not_hasPolyTranscendenceMeasureExp_two` (witnessed by `X - 2`),
     `o3_hasPolyTranscendenceMeasure_two_due_to_log_zero` (showing why `Real.log 0 = 0`
     separates the `log` form from the `exp` form on algebraic numbers),
     and `o3_exponent_condition_tight`.
-/

namespace PiTower.Staging.W10A3ScaleSteppingTrdeg3

open scoped Cardinal Polynomial BigOperators Real
open Polynomial Complex Finset
open PiTower.Round8BivariateGelfondResultant

noncomputable section

/-! ## Part 1: Polynomial Transcendence Measure Predicates -/

/-- Polynomial transcendence measure of order `(A, B)` for `α : ℂ` (log form). -/
def HasPolyTranscendenceMeasure (α : ℂ) (A B : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (R : Polynomial ℤ), R ≠ 0 → 1 ≤ R.natDegree →
      let d : ℝ := (R.natDegree : ℝ);
      let H : ℝ := (PiTower.Round8BivariateGelfondResultant.polyNorm R : ℝ);
      -C * d ^ A * (Real.log (d * Real.log (H + 2) + 100)) ^ B * (Real.log (H + 2) + d)
        ≤ Real.log ‖Polynomial.aeval α R‖

/-- Polynomial transcendence measure of order `(A, B)` for `α : ℂ` (exponential lower-bound form,
which rules out `Polynomial.aeval α R = 0` directly without needing `Transcendental ℚ α`). -/
def HasPolyTranscendenceMeasureExp (α : ℂ) (A B : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (R : Polynomial ℤ), R ≠ 0 → 1 ≤ R.natDegree →
      let d : ℝ := (R.natDegree : ℝ);
      let H : ℝ := (PiTower.Round8BivariateGelfondResultant.polyNorm R : ℝ);
      Real.exp (-C * d ^ A * (Real.log (d * Real.log (H + 2) + 100)) ^ B * (Real.log (H + 2) + d))
        ≤ ‖Polynomial.aeval α R‖

/-- Non-vanishing explicit form of `HasPolyTranscendenceMeasure`. -/
def HasPolyTranscendenceMeasureNonzero (α : ℂ) (A B : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (R : Polynomial ℤ), R ≠ 0 → 1 ≤ R.natDegree →
      let d : ℝ := (R.natDegree : ℝ);
      let H : ℝ := (PiTower.Round8BivariateGelfondResultant.polyNorm R : ℝ);
      Polynomial.aeval α R ≠ 0 ∧
        -C * d ^ A * (Real.log (d * Real.log (H + 2) + 100)) ^ B * (Real.log (H + 2) + d)
          ≤ Real.log ‖Polynomial.aeval α R‖

private lemma isAlgebraic_rat_of_int_root {α : ℂ} {R : Polynomial ℤ} (hR : R ≠ 0)
    (heval : Polynomial.aeval α R = 0) : IsAlgebraic ℚ α := by
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  refine ⟨R.map (Int.castRingHom ℚ), (Polynomial.map_eq_zero_iff hinj).not.mpr hR, ?_⟩
  rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, Polynomial.aeval_map_algebraMap]
  exact heval

private lemma exists_nonzero_int_poly_eval_zero_of_isAlgebraic {α : ℂ} (hα : IsAlgebraic ℚ α) :
    ∃ R : Polynomial ℤ, R ≠ 0 ∧ 1 ≤ R.natDegree ∧ Polynomial.aeval α R = 0 := by
  rcases hα with ⟨p, hp_ne, hp_eval⟩
  let D : ℕ := ∏ i ∈ p.support, (p.coeff i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => (p.coeff i).pos
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let q : Polynomial ℤ :=
    ∑ i ∈ p.support, C ((p.coeff i).num * ((D / (p.coeff i).den : ℕ) : ℤ)) * X ^ i
  have hq_map : q.map (Int.castRingHom ℚ) = C (D : ℚ) * p := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    have hq_coeff : q.coeff k =
        if k ∈ p.support then (p.coeff k).num * ((D / (p.coeff k).den : ℕ) : ℤ) else 0 := by
      have hsum : q.coeff k =
          ∑ i ∈ p.support,
            (C ((p.coeff i).num * ((D / (p.coeff i).den : ℕ) : ℤ)) * X ^ i).coeff k :=
        map_sum (Polynomial.lcoeff ℤ k) _ _
      rw [hsum]
      simp_rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs with hk
      · rw [Finset.sum_eq_single k]
        · simp
        · intro b _ hbk; simp [Ne.symm hbk]
        · intro h; exact absurd hk h
      · refine Finset.sum_eq_zero fun b hb => ?_
        have hne : k ≠ b := fun h => hk (h ▸ hb)
        simp [hne]
    rw [hq_coeff]
    split_ifs with hk
    · have hdvd : (p.coeff k).den ∣ D := Finset.dvd_prod_of_mem _ hk
      have hden_ne : ((p.coeff k).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (p.coeff k).pos.ne'
      have hmulD : ((D / (p.coeff k).den : ℕ) : ℚ) * ((p.coeff k).den : ℚ) = (D : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hrat : (p.coeff k) = ((p.coeff k).num : ℚ) / ((p.coeff k).den : ℚ) :=
        (Rat.num_div_den (p.coeff k)).symm
      change (((p.coeff k).num * ((D / (p.coeff k).den : ℕ) : ℤ) : ℤ) : ℚ) = (D : ℚ) * p.coeff k
      rw [Int.cast_mul, Int.cast_natCast]
      conv_rhs => rw [hrat]
      field_simp [hden_ne]
      rw [mul_assoc, hmulD]
    · have hp0 : p.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
      simp [hp0]
  have hq_ne : q ≠ 0 := by
    intro h0
    have hCp : C (D : ℚ) * p = 0 := by rw [← hq_map, h0, Polynomial.map_zero]
    have hC_ne : C (D : ℚ) ≠ 0 := Polynomial.C_ne_zero.mpr hD_ne
    exact hp_ne ((mul_eq_zero.mp hCp).resolve_left hC_ne)
  have hq_eval : Polynomial.aeval α q = 0 := by
    have h1 : Polynomial.aeval α (q.map (Int.castRingHom ℚ)) = Polynomial.aeval α q := by
      rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, Polynomial.aeval_map_algebraMap]
    rw [← h1, hq_map, map_mul, hp_eval, mul_zero]
  refine ⟨X * q, mul_ne_zero Polynomial.X_ne_zero hq_ne, ?_, ?_⟩
  · rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hq_ne, Polynomial.natDegree_X]
    omega
  · rw [map_mul, hq_eval, mul_zero]

/-- `HasPolyTranscendenceMeasureExp` implies `Transcendental ℚ α`. -/
theorem transcendental_of_hasPolyTranscendenceMeasureExp {α : ℂ} {A B : ℕ}
    (h : HasPolyTranscendenceMeasureExp α A B) : Transcendental ℚ α := by
  intro halg
  obtain ⟨C, _, hC⟩ := h
  obtain ⟨R, hR_ne, hR_deg, hR_eval⟩ := exists_nonzero_int_poly_eval_zero_of_isAlgebraic halg
  have hbd := hC R hR_ne hR_deg
  rw [hR_eval, norm_zero] at hbd
  linarith [Real.exp_pos (-C * (R.natDegree : ℝ) ^ A *
    (Real.log ((R.natDegree : ℝ) * Real.log ((polyNorm R : ℝ) + 2) + 100)) ^ B *
    (Real.log ((polyNorm R : ℝ) + 2) + (R.natDegree : ℝ)))]

/-- `HasPolyTranscendenceMeasureNonzero` implies `Transcendental ℚ α`. -/
theorem transcendental_of_hasPolyTranscendenceMeasureNonzero {α : ℂ} {A B : ℕ}
    (h : HasPolyTranscendenceMeasureNonzero α A B) : Transcendental ℚ α := by
  intro halg
  obtain ⟨C, _, hC⟩ := h
  obtain ⟨R, hR_ne, hR_deg, hR_eval⟩ := exists_nonzero_int_poly_eval_zero_of_isAlgebraic halg
  exact (hC R hR_ne hR_deg).1 hR_eval

/-- Equivalence between `HasPolyTranscendenceMeasureExp` and
`Transcendental ℚ α ∧ HasPolyTranscendenceMeasure α A B`. -/
theorem hasPolyTranscendenceMeasureExp_iff_transcendental_and_measure
    {α : ℂ} {A B : ℕ} :
    HasPolyTranscendenceMeasureExp α A B ↔
      Transcendental ℚ α ∧ HasPolyTranscendenceMeasure α A B := by
  constructor
  · intro hexp
    have htr := transcendental_of_hasPolyTranscendenceMeasureExp hexp
    refine ⟨htr, ?_⟩
    obtain ⟨C, hC_pos, hC⟩ := hexp
    refine ⟨C, hC_pos, fun R hR_ne hR_deg => ?_⟩
    have hev : Polynomial.aeval α R ≠ 0 :=
      PiTower.PiTowerTrdegTwo.aeval_ne_zero_of_transcendental htr hR_ne
    have hpos : 0 < ‖Polynomial.aeval α R‖ := norm_pos_iff.mpr hev
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) (hC R hR_ne hR_deg)
  · rintro ⟨htr, C, hC_pos, hC⟩
    refine ⟨C, hC_pos, fun R hR_ne hR_deg => ?_⟩
    have hev : Polynomial.aeval α R ≠ 0 :=
      PiTower.PiTowerTrdegTwo.aeval_ne_zero_of_transcendental htr hR_ne
    have hpos : 0 < ‖Polynomial.aeval α R‖ := norm_pos_iff.mpr hev
    have hle := Real.exp_le_exp.mpr (hC R hR_ne hR_deg)
    rwa [Real.exp_log hpos] at hle

/-- Equivalence between `HasPolyTranscendenceMeasureExp` and `HasPolyTranscendenceMeasureNonzero`. -/
theorem hasPolyTranscendenceMeasureExp_iff_nonzero {α : ℂ} {A B : ℕ} :
    HasPolyTranscendenceMeasureExp α A B ↔ HasPolyTranscendenceMeasureNonzero α A B := by
  rw [hasPolyTranscendenceMeasureExp_iff_transcendental_and_measure]
  constructor
  · rintro ⟨htr, C, hC_pos, hC⟩
    exact ⟨C, hC_pos, fun R hR_ne hR_deg =>
      ⟨PiTower.PiTowerTrdegTwo.aeval_ne_zero_of_transcendental htr hR_ne, hC R hR_ne hR_deg⟩⟩
  · intro hnz
    refine ⟨transcendental_of_hasPolyTranscendenceMeasureNonzero hnz, ?_⟩
    obtain ⟨C, hC_pos, hC⟩ := hnz
    exact ⟨C, hC_pos, fun R hR_ne hR_deg => (hC R hR_ne hR_deg).2⟩

/-- For `α = Complex.exp 1` (unconditionally transcendental by Hermite–Lindemann),
`HasPolyTranscendenceMeasureExp` and `HasPolyTranscendenceMeasure` are equivalent. -/
theorem hasPolyTranscendenceMeasureExp_exp_one_iff {A B : ℕ} :
    HasPolyTranscendenceMeasureExp (Complex.exp 1) A B ↔
      HasPolyTranscendenceMeasure (Complex.exp 1) A B := by
  have he : Transcendental ℚ (Complex.exp 1) :=
    PiTower.transcendental_exp_of_isAlgebraic_ne_zero isAlgebraic_one one_ne_zero
  rw [hasPolyTranscendenceMeasureExp_iff_transcendental_and_measure]
  exact and_iff_right he

/-! ## Part 2: Bivariate Weight, Divisibility, Resultant Bounds & Scale-Stepping Contradiction -/

section ScaleStepping

/-- Non-vanishing of bivariate integer polynomials at algebraically independent `(α, β)`. -/
theorem bivarEval_ne_zero_of_algIndep {α β : ℂ} (hind : AlgebraicIndependent ℚ ![α, β])
    {P : Polynomial (Polynomial ℤ)} (hP : P ≠ 0) : bivarEval α β P ≠ 0 := by
  have hα : Transcendental ℚ α := hind.transcendental 0
  let e : Option Unit → Fin 2 := fun o => o.elim 1 (fun _ => 0)
  have he_inj : Function.Injective e := by
    intro a b hab
    cases a <;> cases b <;> simp [e] at hab ⊢
  have hopt : AlgebraicIndependent ℚ (fun o : Option Unit => o.elim β (fun _ => α)) := by
    convert hind.comp e he_inj using 1
    funext o
    cases o <;> rfl
  have hα_ind : AlgebraicIndependent ℚ (fun _ : Unit => α) :=
    algebraicIndependent_unique_type_iff.mpr hα
  have hβ_tr : Transcendental (Algebra.adjoin ℚ (Set.range (fun _ : Unit => α))) β :=
    (hα_ind.option_iff_transcendental β).mp hopt
  let A := Algebra.adjoin ℚ (Set.range (fun _ : Unit => α))
  let αA : A := ⟨α, Algebra.subset_adjoin ⟨(), rfl⟩⟩
  let PA : Polynomial A := P.map (Polynomial.aeval αA).toRingHom
  have hPA_ne : PA ≠ 0 := by
    obtain ⟨j, hj⟩ := Polynomial.support_nonempty.mpr hP
    have hcoeff_ne : P.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
    intro h0
    have hc0 := congrArg (fun q : Polynomial A => q.coeff j) h0
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hc0
    have hcC : ((Polynomial.aeval αA (P.coeff j) : A) : ℂ) = 0 := by
      simpa using congrArg Subtype.val hc0
    have hcoe : ((Polynomial.aeval αA (P.coeff j) : A) : ℂ) = Polynomial.aeval α (P.coeff j) := by
      have hhom : A.val.toRingHom.comp (Polynomial.aeval αA).toRingHom =
          (Polynomial.aeval (R := ℤ) α).toRingHom := by
        refine Polynomial.ringHom_ext' ?_ ?_
        · ext n; simp
        · simp [αA]
      exact RingHom.congr_fun hhom (P.coeff j)
    rw [hcoe] at hcC
    exact PiTower.PiTowerTrdegTwo.aeval_ne_zero_of_transcendental hα hcoeff_ne hcC
  have heval_eq : Polynomial.aeval β PA = bivarEval α β P := by
    have hhom : (Polynomial.aeval β).toRingHom.comp
        (Polynomial.mapRingHom (Polynomial.aeval αA).toRingHom) = bivarEvalHom α β := by
      refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext' ?_ ?_) ?_
      · ext n; simp [bivarEvalHom]
      · simp [bivarEvalHom, evalIntHom, αA]
      · simp [bivarEvalHom]
    exact RingHom.congr_fun hhom P
  intro h0
  rw [← heval_eq] at h0
  exact hβ_tr ⟨PA, hPA_ne, h0⟩

/-- A nonzero constant integer polynomial evaluates to norm at least `1`. -/
theorem one_le_norm_aeval_of_natDegree_eq_zero (α : ℂ) {R : Polynomial ℤ}
    (hR : R ≠ 0) (hd0 : R.natDegree = 0) : (1 : ℝ) ≤ ‖Polynomial.aeval α R‖ := by
  have hC : R = Polynomial.C (R.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
  have hc0 : R.coeff 0 ≠ 0 := by
    intro hz
    exact hR (by rw [hC, hz, Polynomial.C_0])
  rw [hC, Polynomial.aeval_C]
  change (1 : ℝ) ≤ ‖((R.coeff 0 : ℤ) : ℂ)‖
  rw [Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs hc0

/-- Any nonzero `R : Polynomial ℤ` with `‖aeval α R‖ < 1` must satisfy `1 ≤ R.natDegree`. -/
theorem one_le_natDegree_of_norm_aeval_lt_one {α : ℂ} {R : Polynomial ℤ}
    (hR : R ≠ 0) (hlt : ‖Polynomial.aeval α R‖ < 1) : 1 ≤ R.natDegree := by
  by_contra h0
  have hd0 : R.natDegree = 0 := by omega
  have hge := one_le_norm_aeval_of_natDegree_eq_zero α hR hd0
  linarith

/-- Any nonzero `P : Polynomial (Polynomial ℤ)` with `‖bivarEval α β P‖ < 1` must satisfy
`1 ≤ degX P + degY P`. -/
theorem one_le_degX_add_degY_of_norm_bivarEval_lt_one {α β : ℂ}
    {P : Polynomial (Polynomial ℤ)} (hP : P ≠ 0) (hlt : ‖bivarEval α β P‖ < 1) :
    1 ≤ degX P + degY P := by
  by_contra h0
  have hY0 : P.natDegree = 0 := by unfold degY at h0; omega
  have hX0 : degX P = 0 := by omega
  obtain ⟨r, hr⟩ := Polynomial.natDegree_eq_zero.mp hY0
  have hr_ne : r ≠ 0 := fun hz => hP (by rw [← hr, hz, Polynomial.C_0])
  have hr_deg : r.natDegree = 0 := by
    have := degX_C r
    rw [hr, hX0] at this
    exact this.symm
  have hev : bivarEval α β P = Polynomial.aeval α r := by
    rw [← hr, bivarEval_C, evalIntHom_apply]
  have hge := one_le_norm_aeval_of_natDegree_eq_zero α hr_ne hr_deg
  rw [← hev] at hge
  linarith

/-- Gel'fond weighted bivariate size `(1 + log 4) * (degX P + degY P) + log (bivarNorm P)`. -/
def bivarWeight (P : Polynomial (Polynomial ℤ)) : ℝ :=
  (1 + Real.log 4) * (degX P + degY P : ℝ) + Real.log (bivarNorm P : ℝ)

theorem bivarSize_le_bivarWeight (P : Polynomial (Polynomial ℤ)) :
    bivarSize P ≤ bivarWeight P := by
  unfold bivarSize bivarWeight
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hd : (0 : ℝ) ≤ (degX P + degY P : ℝ) := by positivity
  nlinarith

theorem bivarWeight_nonneg_of_ne_zero {P : Polynomial (Polynomial ℤ)} (hP : P ≠ 0) :
    0 ≤ bivarWeight P := by
  unfold bivarWeight
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hb1 : (1 : ℝ) ≤ (bivarNorm P : ℝ) := by exact_mod_cast one_le_bivarNorm_of_ne_zero hP
  have hlogb : 0 ≤ Real.log (bivarNorm P : ℝ) := Real.log_nonneg hb1
  have hd : (0 : ℝ) ≤ (degX P + degY P : ℝ) := by positivity
  nlinarith

/-- Prime-power divisibility size bound: if `P ≠ 0`, `Q ≠ 0`, and `Q ^ a ∣ P`, then
`(a : ℝ) * bivarSize Q ≤ bivarWeight P`. -/
theorem mul_bivarSize_le_bivarWeight_of_pow_dvd {Q P : Polynomial (Polynomial ℤ)}
    (hP : P ≠ 0) (hQ : Q ≠ 0) {a : ℕ} (hdvd : Q ^ a ∣ P) :
    (a : ℝ) * bivarSize Q ≤ bivarWeight P := by
  rcases hdvd with ⟨G, hPG⟩
  have hG : G ≠ 0 := right_ne_zero_of_mul (hPG ▸ hP)
  have hQa : Q ^ a ≠ 0 := pow_ne_zero a hQ
  have hpow_degX : ∀ k : ℕ, degX (Q ^ k) = k * degX Q := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', degX_mul hQ (pow_ne_zero k hQ), ih]
      ring
  have hdegX : a * degX Q ≤ degX P := by
    rw [hPG, degX_mul hQa hG, hpow_degX]
    omega
  have hdegY : a * degY Q ≤ degY P := by
    rw [hPG, degY_mul hQa hG]
    unfold degY
    rw [Polynomial.natDegree_pow]
    omega
  have hnorm_pow := bivar_gelfond_pow_dvd_bound hP ⟨G, hPG⟩
  have hQb_pos : 0 < (bivarNorm Q : ℝ) := by
    have := one_le_bivarNorm_of_ne_zero hQ
    positivity
  have hPb_pos : 0 < (bivarNorm P : ℝ) := by
    have := one_le_bivarNorm_of_ne_zero hP
    positivity
  have hlog_pow : (a : ℝ) * Real.log (bivarNorm Q : ℝ) ≤
      (degX P + degY P : ℝ) * Real.log 4 + Real.log (bivarNorm P : ℝ) := by
    have hlog := Real.log_le_log (pow_pos hQb_pos a) hnorm_pow
    rw [Real.log_pow, Real.log_mul (by positivity) hPb_pos.ne', Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have hdeg_real : (a : ℝ) * (degX Q + degY Q : ℝ) ≤ (degX P + degY P : ℝ) := by
    exact_mod_cast Nat.add_le_add hdegX hdegY |>.trans_eq' (by ring)
  unfold bivarSize bivarWeight
  linarith

/-- Single-factor divisibility size bound: if `P ≠ 0`, `A ≠ 0`, and `A ∣ P`, then
`bivarSize A ≤ bivarWeight P`. -/
theorem bivarSize_le_bivarWeight_of_dvd {A P : Polynomial (Polynomial ℤ)}
    (hP : P ≠ 0) (hA : A ≠ 0) (hdvd : A ∣ P) :
    bivarSize A ≤ bivarWeight P := by
  have h1 := mul_bivarSize_le_bivarWeight_of_pow_dvd hP hA (a := 1) (by simpa using hdvd)
  simpa using h1

/-- Exact maximal-exponent factorization `P = Q ^ a * G` with `G ≠ 0` and `¬ Q ∣ G`,
for any `Q` with `1 ≤ degX Q + degY Q` and `P ≠ 0`. -/
theorem exists_pow_mul_not_dvd {Q P : Polynomial (Polynomial ℤ)}
    (hQ_deg : 1 ≤ degX Q + degY Q) (hP : P ≠ 0) :
    ∃ (a : ℕ) (G : Polynomial (Polynomial ℤ)),
      P = Q ^ a * G ∧ G ≠ 0 ∧ ¬ Q ∣ G := by
  have hmain : ∀ n : ℕ, ∀ P : Polynomial (Polynomial ℤ),
      degX P + degY P ≤ n → P ≠ 0 →
      ∃ (a : ℕ) (G : Polynomial (Polynomial ℤ)), P = Q ^ a * G ∧ G ≠ 0 ∧ ¬ Q ∣ G := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro P hn hP0
      by_cases hQ_dvd : Q ∣ P
      · rcases hQ_dvd with ⟨B, rfl⟩
        have hQ0 : Q ≠ 0 := left_ne_zero_of_mul hP0
        have hB0 : B ≠ 0 := right_ne_zero_of_mul hP0
        have hsum_deg : degX (Q * B) + degY (Q * B) =
            (degX Q + degY Q) + (degX B + degY B) := by
          rw [degX_mul hQ0 hB0, degY_mul hQ0 hB0]
          ring
        have hBn : degX B + degY B ≤ n - 1 := by omega
        have hn_lt : n - 1 < n := by omega
        obtain ⟨a', G, hBG, hG0, hndvd⟩ := ih (n - 1) hn_lt B hBn hB0
        refine ⟨a' + 1, G, ?_, hG0, hndvd⟩
        rw [hBG, pow_succ']
        ring
      · exact ⟨0, P, by simp, hP0, hQ_dvd⟩
  exact hmain (degX P + degY P) P le_rfl hP

private lemma factorial_le_pow_add_one (n : ℕ) :
    (n.factorial : ℝ) ≤ ((n : ℝ) + 1) ^ n := by
  have hnat : n.factorial ≤ (n + 1) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.factorial_succ, pow_succ']
      have hpow : (n + 1) ^ n ≤ (n + 2) ^ n := Nat.pow_le_pow_left (by omega) n
      exact Nat.mul_le_mul_left (n + 1) (ih.trans hpow) |>.trans
        (Nat.mul_le_mul_right ((n + 2) ^ n) (by omega))
  exact_mod_cast hnat

private lemma factor_bivar_deg_add_one_mul_norm_le_exp {P : Polynomial (Polynomial ℤ)}
    (hP : P ≠ 0) :
    ((degX P : ℝ) + 1) * (bivarNorm P : ℝ) ≤ Real.exp (bivarSize P) := by
  have hb_pos : 0 < (bivarNorm P : ℝ) := by
    have := one_le_bivarNorm_of_ne_zero hP
    positivity
  have hx : (degX P : ℝ) + 1 ≤ Real.exp (degX P : ℝ) := Real.add_one_le_exp (degX P : ℝ)
  have hbn : (bivarNorm P : ℝ) = Real.exp (Real.log (bivarNorm P : ℝ)) :=
    (Real.exp_log hb_pos).symm
  have h1 : ((degX P : ℝ) + 1) * (bivarNorm P : ℝ) ≤
      Real.exp ((degX P : ℝ) + Real.log (bivarNorm P : ℝ)) := by
    rw [Real.exp_add, ← hbn]
    exact mul_le_mul_of_nonneg_right hx hb_pos.le
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  unfold bivarSize
  linarith [Nat.cast_nonneg (α := ℝ) (degY P)]

private lemma pow_le_exp_mul_of_le_exp {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ Real.exp y)
    {k : ℕ} {B : ℝ} (hk : (k : ℝ) ≤ B) (hy0 : 0 ≤ y) :
    x ^ k ≤ Real.exp (y * B) := by
  have h1 : x ^ k ≤ (Real.exp y) ^ k := pow_le_pow_left₀ hx0 hxy k
  have h2 : (Real.exp y) ^ k = Real.exp ((k : ℝ) * y) := by
    rw [← Real.exp_nat_mul]
  have h3 : Real.exp ((k : ℝ) * y) ≤ Real.exp (y * B) := by
    refine Real.exp_le_exp.mpr ?_
    rw [mul_comm (k : ℝ) y]
    exact mul_le_mul_of_nonneg_left hk hy0
  exact h1.trans (h2.symm ▸ h3)

private lemma degX_add_degY_le_bivarSize {P : Polynomial (Polynomial ℤ)} (hP : P ≠ 0) :
    (degX P : ℝ) + (degY P : ℝ) ≤ bivarSize P := by
  have hb : 0 ≤ Real.log (bivarNorm P : ℝ) :=
    Real.log_nonneg (by exact_mod_cast one_le_bivarNorm_of_ne_zero hP)
  have heq : bivarSize P = (degX P : ℝ) + (degY P : ℝ) + Real.log (bivarNorm P : ℝ) := by
    unfold bivarSize; rfl
  linarith only [hb, heq]

private lemma degX_le_bivarSize {P : Polynomial (Polynomial ℤ)} (hP : P ≠ 0) :
    (degX P : ℝ) ≤ bivarSize P := by
  linarith only [degX_add_degY_le_bivarSize hP, Nat.cast_nonneg (α := ℝ) (degY P)]

private lemma degY_le_bivarSize {P : Polynomial (Polynomial ℤ)} (hP : P ≠ 0) :
    (degY P : ℝ) ≤ bivarSize P := by
  linarith only [degX_add_degY_le_bivarSize hP, Nat.cast_nonneg (α := ℝ) (degX P)]

private lemma log_bivarNorm_le_bivarSize (P : Polynomial (Polynomial ℤ)) :
    Real.log (bivarNorm P : ℝ) ≤ bivarSize P := by
  have heq : bivarSize P = (degX P : ℝ) + (degY P : ℝ) + Real.log (bivarNorm P : ℝ) := by
    unfold bivarSize; rfl
  linarith only [heq, Nat.cast_nonneg (α := ℝ) (degX P), Nat.cast_nonneg (α := ℝ) (degY P)]

/-- Degree bound for `resY Q G` in terms of `w = bivarSize Q` and `S ≥ max bivarSize(Q) bivarSize(G)`. -/
theorem natDegree_resY_le_mul_bivarSize {Q G : Polynomial (Polynomial ℤ)}
    (hQ : Q ≠ 0) (hG : G ≠ 0) {S : ℝ} (hGS : bivarSize G ≤ S) :
    ((resY Q G).natDegree : ℝ) ≤ S * bivarSize Q := by
  have h1 : ((resY Q G).natDegree : ℝ) ≤
      (degX Q : ℝ) * (degY G : ℝ) + (degX G : ℝ) * (degY Q : ℝ) := by
    exact_mod_cast natDegree_resY_le Q G
  have hGx : (degX G : ℝ) ≤ S := (degX_le_bivarSize hG).trans hGS
  have hGy : (degY G : ℝ) ≤ S := (degY_le_bivarSize hG).trans hGS
  have hQsum : (degX Q : ℝ) + (degY Q : ℝ) ≤ bivarSize Q := degX_add_degY_le_bivarSize hQ
  have hS0 : 0 ≤ S := (Nat.cast_nonneg (α := ℝ) (degX G)).trans hGx
  calc ((resY Q G).natDegree : ℝ)
      ≤ (degX Q : ℝ) * (degY G : ℝ) + (degX G : ℝ) * (degY Q : ℝ) := h1
    _ ≤ (degX Q : ℝ) * S + S * (degY Q : ℝ) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left hGy (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_right hGx (Nat.cast_nonneg _))
    _ = S * ((degX Q : ℝ) + (degY Q : ℝ)) := by ring
    _ ≤ S * bivarSize Q := mul_le_mul_of_nonneg_left hQsum hS0

private lemma resY_coeff_height_exp_bound {Q G : Polynomial (Polynomial ℤ)}
    (hQ : Q ≠ 0) (hG : G ≠ 0) (hw1 : 1 ≤ bivarSize Q)
    {S : ℝ} (hS1 : 1 ≤ S) (hQS : bivarSize Q ≤ S) (hGS : bivarSize G ≤ S) :
    ((degY Q + degY G).factorial : ℝ) *
      (((degX Q : ℝ) + 1) * (bivarNorm Q : ℝ)) ^ degY G *
      (((degX G : ℝ) + 1) * (bivarNorm G : ℝ)) ^ degY Q ≤
      Real.exp ((2 * S * Real.log (3 * S) + 2 * S) * bivarSize Q) := by
  set w := bivarSize Q
  have hw0 : 0 ≤ w := by linarith only [hw1]
  have hS0 : 0 ≤ S := by linarith only [hS1]
  have hQy : (degY Q : ℝ) ≤ w := degY_le_bivarSize hQ
  have hGy : (degY G : ℝ) ≤ S := (degY_le_bivarSize hG).trans hGS
  have hbase_fac : ((degY Q + degY G : ℕ) : ℝ) + 1 ≤ 3 * S := by
    push_cast
    linarith only [hQy, hGy, hQS, hS1]
  have hsum_k : ((degY Q + degY G : ℕ) : ℝ) ≤ 2 * S * w := by
    push_cast
    have h1 : (degY Q : ℝ) + (degY G : ℝ) ≤ w + S := add_le_add hQy hGy
    have h2 : w + S ≤ 2 * S := by linarith only [hQS]
    have h3 : 2 * S ≤ 2 * S * w := le_mul_of_one_le_right (by linarith only [hS0]) hw1
    linarith only [h1, h2, h3]
  have h3S : 0 < 3 * S := by linarith only [hS1]
  have hlog3S : 0 ≤ Real.log (3 * S) := Real.log_nonneg (by linarith only [hS1])
  have hfac : ((degY Q + degY G).factorial : ℝ) ≤ Real.exp (2 * S * Real.log (3 * S) * w) := by
    have h1 := factorial_le_pow_add_one (degY Q + degY G)
    have h2 : ((degY Q + degY G : ℕ) : ℝ) + 1 ≤ Real.exp (Real.log (3 * S)) := by
      rw [Real.exp_log h3S]
      exact hbase_fac
    have h3 := pow_le_exp_mul_of_le_exp (by positivity) h2 hsum_k hlog3S
    refine h1.trans (h3.trans (Real.exp_le_exp.mpr (le_of_eq (by ring))))
  have hpowQ : (((degX Q : ℝ) + 1) * (bivarNorm Q : ℝ)) ^ degY G ≤ Real.exp (S * w) := by
    have h1 := pow_le_exp_mul_of_le_exp (by positivity)
      (factor_bivar_deg_add_one_mul_norm_le_exp hQ) hGy hw0
    exact h1.trans (Real.exp_le_exp.mpr (le_of_eq (by ring)))
  have hpowG : (((degX G : ℝ) + 1) * (bivarNorm G : ℝ)) ^ degY Q ≤ Real.exp (S * w) := by
    have hS_le : Real.exp (bivarSize G) ≤ Real.exp S := Real.exp_le_exp.mpr hGS
    have h1 := pow_le_exp_mul_of_le_exp (by positivity)
      ((factor_bivar_deg_add_one_mul_norm_le_exp hG).trans hS_le) hQy hS0
    exact h1.trans (Real.exp_le_exp.mpr (le_of_eq rfl))
  calc ((degY Q + degY G).factorial : ℝ) *
        (((degX Q : ℝ) + 1) * (bivarNorm Q : ℝ)) ^ degY G *
        (((degX G : ℝ) + 1) * (bivarNorm G : ℝ)) ^ degY Q
      ≤ Real.exp (2 * S * Real.log (3 * S) * w) * Real.exp (S * w) * Real.exp (S * w) := by
        refine mul_le_mul (mul_le_mul hfac hpowQ (by positivity) (by positivity)) hpowG
          (by positivity) (by positivity)
    _ = Real.exp ((2 * S * Real.log (3 * S) + 2 * S) * w) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring

/-- Height bound `polyNorm (resY Q G) + 2 ≤ exp ((2 * S * log (3 * S) + 2 * S + 2) * bivarSize Q)`. -/
theorem polyNorm_resY_add_two_le_exp {Q G : Polynomial (Polynomial ℤ)}
    (hQ : Q ≠ 0) (hG : G ≠ 0) (hw1 : 1 ≤ bivarSize Q)
    (hres : resY Q G ≠ 0)
    {S : ℝ} (hS1 : 1 ≤ S) (hQS : bivarSize Q ≤ S) (hGS : bivarSize G ≤ S) :
    (polyNorm (resY Q G) : ℝ) + 2 ≤
      Real.exp ((2 * S * Real.log (3 * S) + 2 * S + 2) * bivarSize Q) := by
  have h1 : (1 : ℝ) ≤ (polyNorm (resY Q G) : ℝ) := by
    exact_mod_cast one_le_polyNorm_of_ne_zero hres
  have hnorm : (polyNorm (resY Q G) : ℝ) ≤
      Real.exp ((2 * S * Real.log (3 * S) + 2 * S) * bivarSize Q) :=
    (by exact_mod_cast polyNorm_resY_le Q G : (polyNorm (resY Q G) : ℝ) ≤ _).trans
      (resY_coeff_height_exp_bound hQ hG hw1 hS1 hQS hGS)
  have h3_le_exp2 : (3 : ℝ) ≤ Real.exp 2 := by
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
      calc (4 : ℝ) = 2 * 2 := by norm_num
        _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul hexp1 hexp1 (by positivity) (by positivity)
        _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
    linarith
  have hexp2w : (3 : ℝ) ≤ Real.exp (2 * bivarSize Q) :=
    h3_le_exp2.trans (Real.exp_le_exp.mpr (by linarith))
  calc (polyNorm (resY Q G) : ℝ) + 2
      ≤ 3 * (polyNorm (resY Q G) : ℝ) := by linarith
    _ ≤ Real.exp (2 * bivarSize Q) * Real.exp ((2 * S * Real.log (3 * S) + 2 * S) * bivarSize Q) :=
        mul_le_mul hexp2w hnorm (by positivity) (by positivity)
    _ = Real.exp ((2 * S * Real.log (3 * S) + 2 * S + 2) * bivarSize Q) := by
        rw [← Real.exp_add]
        congr 1
        ring

/-- Evaluation constant bound for `sylvEvalConst Q G α β`. -/
theorem sylvEvalConst_le_exp {Q G : Polynomial (Polynomial ℤ)}
    (hQ : Q ≠ 0) (hG : G ≠ 0) (hw1 : 1 ≤ bivarSize Q)
    {S : ℝ} (hS1 : 1 ≤ S) (hQS : bivarSize Q ≤ S) (hGS : bivarSize G ≤ S) (α β : ℂ) :
    sylvEvalConst Q G α β ≤
      Real.exp ((2 * S * Real.log (3 * S) +
        (5 + Real.log (max 1 ‖α‖) + Real.log (max 1 ‖β‖)) * S) * bivarSize Q) := by
  set w := bivarSize Q
  have hS0 : 0 ≤ S := by linarith only [hS1]
  have hw0 : 0 ≤ w := by linarith only [hw1]
  have hQx : (degX Q : ℝ) ≤ w := degX_le_bivarSize hQ
  have hQy : (degY Q : ℝ) ≤ w := degY_le_bivarSize hQ
  have hGx : (degX G : ℝ) ≤ S := (degX_le_bivarSize hG).trans hGS
  have hGy : (degY G : ℝ) ≤ S := (degY_le_bivarSize hG).trans hGS
  have hmaxα1 : (1 : ℝ) ≤ max 1 ‖α‖ := le_max_left 1 ‖α‖
  have hmaxβ1 : (1 : ℝ) ≤ max 1 ‖β‖ := le_max_left 1 ‖β‖
  have hlogα : 0 ≤ Real.log (max 1 ‖α‖) := Real.log_nonneg hmaxα1
  have hlogβ : 0 ≤ Real.log (max 1 ‖β‖) := Real.log_nonneg hmaxβ1
  have hsumQ : (degX Q : ℝ) + (degY Q : ℝ) ≤ w := degX_add_degY_le_bivarSize hQ
  have hdXU_le : ((degX Q * (degY G - 1) + degX G * degY Q : ℕ) : ℝ) ≤ S * w := by
    have hnat : degX Q * (degY G - 1) + degX G * degY Q ≤ degX Q * degY G + degX G * degY Q := by
      gcongr; omega
    have hr : ((degX Q * (degY G - 1) + degX G * degY Q : ℕ) : ℝ) ≤
        (degX Q : ℝ) * (degY G : ℝ) + (degX G : ℝ) * (degY Q : ℝ) := by
      exact_mod_cast hnat
    calc ((degX Q * (degY G - 1) + degX G * degY Q : ℕ) : ℝ)
        ≤ (degX Q : ℝ) * (degY G : ℝ) + (degX G : ℝ) * (degY Q : ℝ) := hr
      _ ≤ (degX Q : ℝ) * S + S * (degY Q : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left hGy (Nat.cast_nonneg _))
            (mul_le_mul_of_nonneg_right hGx (Nat.cast_nonneg _))
      _ = S * ((degX Q : ℝ) + (degY Q : ℝ)) := by ring
      _ ≤ S * w := mul_le_mul_of_nonneg_left hsumQ hS0
  have hdXV_le : ((degX Q * degY G + degX G * (degY Q - 1) : ℕ) : ℝ) ≤ S * w := by
    have hnat : degX Q * degY G + degX G * (degY Q - 1) ≤ degX Q * degY G + degX G * degY Q := by
      gcongr; omega
    have hr : ((degX Q * degY G + degX G * (degY Q - 1) : ℕ) : ℝ) ≤
        (degX Q : ℝ) * (degY G : ℝ) + (degX G : ℝ) * (degY Q : ℝ) := by
      exact_mod_cast hnat
    calc ((degX Q * degY G + degX G * (degY Q - 1) : ℕ) : ℝ)
        ≤ (degX Q : ℝ) * (degY G : ℝ) + (degX G : ℝ) * (degY Q : ℝ) := hr
      _ ≤ (degX Q : ℝ) * S + S * (degY Q : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left hGy (Nat.cast_nonneg _))
            (mul_le_mul_of_nonneg_right hGx (Nat.cast_nonneg _))
      _ = S * ((degX Q : ℝ) + (degY Q : ℝ)) := by ring
      _ ≤ S * w := mul_le_mul_of_nonneg_left hsumQ hS0
  have hQ_base1 : (1 : ℝ) ≤ ((degX Q : ℝ) + 1) * (bivarNorm Q : ℝ) := by
    have := one_le_bivarNorm_of_ne_zero hQ
    have hbn1 : (1 : ℝ) ≤ (bivarNorm Q : ℝ) := by exact_mod_cast this
    have hdx1 : (1 : ℝ) ≤ (degX Q : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (degX Q)]
    exact one_le_mul_of_one_le_of_one_le hdx1 hbn1
  have hG_base1 : (1 : ℝ) ≤ ((degX G : ℝ) + 1) * (bivarNorm G : ℝ) := by
    have := one_le_bivarNorm_of_ne_zero hG
    have hbn1 : (1 : ℝ) ≤ (bivarNorm G : ℝ) := by exact_mod_cast this
    have hdx1 : (1 : ℝ) ≤ (degX G : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (degX G)]
    exact one_le_mul_of_one_le_of_one_le hdx1 hbn1
  have hbUV_bd := resY_coeff_height_exp_bound hQ hG hw1 hS1 hQS hGS
  have hbU_le : ((degY Q + degY G).factorial : ℝ) *
      (((degX Q : ℝ) + 1) * (bivarNorm Q : ℝ)) ^ (degY G - 1) *
      (((degX G : ℝ) + 1) * (bivarNorm G : ℝ)) ^ degY Q ≤
      Real.exp ((2 * S * Real.log (3 * S) + 2 * S) * w) := by
    have hpow : (((degX Q : ℝ) + 1) * (bivarNorm Q : ℝ)) ^ (degY G - 1) ≤
        (((degX Q : ℝ) + 1) * (bivarNorm Q : ℝ)) ^ degY G :=
      pow_le_pow_right₀ hQ_base1 (by omega)
    calc _ ≤ ((degY Q + degY G).factorial : ℝ) *
          (((degX Q : ℝ) + 1) * (bivarNorm Q : ℝ)) ^ degY G *
          (((degX G : ℝ) + 1) * (bivarNorm G : ℝ)) ^ degY Q := by
          gcongr
      _ ≤ Real.exp ((2 * S * Real.log (3 * S) + 2 * S) * w) := hbUV_bd
  have hbV_le : ((degY Q + degY G).factorial : ℝ) *
      (((degX Q : ℝ) + 1) * (bivarNorm Q : ℝ)) ^ degY G *
      (((degX G : ℝ) + 1) * (bivarNorm G : ℝ)) ^ (degY Q - 1) ≤
      Real.exp ((2 * S * Real.log (3 * S) + 2 * S) * w) := by
    have hpow : (((degX G : ℝ) + 1) * (bivarNorm G : ℝ)) ^ (degY Q - 1) ≤
        (((degX G : ℝ) + 1) * (bivarNorm G : ℝ)) ^ degY Q :=
      pow_le_pow_right₀ hG_base1 (by omega)
    calc _ ≤ ((degY Q + degY G).factorial : ℝ) *
          (((degX Q : ℝ) + 1) * (bivarNorm Q : ℝ)) ^ degY G *
          (((degX G : ℝ) + 1) * (bivarNorm G : ℝ)) ^ degY Q := by
          gcongr
      _ ≤ Real.exp ((2 * S * Real.log (3 * S) + 2 * S) * w) := hbUV_bd
  have hα_exp : max 1 ‖α‖ = Real.exp (Real.log (max 1 ‖α‖)) :=
    (Real.exp_log (lt_of_lt_of_le zero_lt_one hmaxα1)).symm
  have hβ_exp : max 1 ‖β‖ = Real.exp (Real.log (max 1 ‖β‖)) :=
    (Real.exp_log (lt_of_lt_of_le zero_lt_one hmaxβ1)).symm
  have hαU : max 1 ‖α‖ ^ (degX Q * (degY G - 1) + degX G * degY Q) ≤
      Real.exp (Real.log (max 1 ‖α‖) * S * w) := by
    have h1 := pow_le_exp_mul_of_le_exp (by positivity) (le_of_eq hα_exp) hdXU_le hlogα
    exact h1.trans (Real.exp_le_exp.mpr (le_of_eq (by ring)))
  have hαV : max 1 ‖α‖ ^ (degX Q * degY G + degX G * (degY Q - 1)) ≤
      Real.exp (Real.log (max 1 ‖α‖) * S * w) := by
    have h1 := pow_le_exp_mul_of_le_exp (by positivity) (le_of_eq hα_exp) hdXV_le hlogα
    exact h1.trans (Real.exp_le_exp.mpr (le_of_eq (by ring)))
  have hβU : max 1 ‖β‖ ^ (degY G - 1) ≤ Real.exp (Real.log (max 1 ‖β‖) * S * w) := by
    have hd : ((degY G - 1 : ℕ) : ℝ) ≤ S * w := by
      have hnat : ((degY G - 1 : ℕ) : ℝ) ≤ S :=
        (by exact_mod_cast (Nat.sub_le (degY G) 1) : ((degY G - 1 : ℕ) : ℝ) ≤ (degY G : ℝ)).trans hGy
      exact hnat.trans (le_mul_of_one_le_right hS0 hw1)
    have h1 := pow_le_exp_mul_of_le_exp (by positivity) (le_of_eq hβ_exp) hd hlogβ
    exact h1.trans (Real.exp_le_exp.mpr (le_of_eq (by ring)))
  have hβV : max 1 ‖β‖ ^ (degY Q - 1) ≤ Real.exp (Real.log (max 1 ‖β‖) * S * w) := by
    have hd : ((degY Q - 1 : ℕ) : ℝ) ≤ S * w := by
      have hnat : ((degY Q - 1 : ℕ) : ℝ) ≤ w :=
        (by exact_mod_cast (Nat.sub_le (degY Q) 1) : ((degY Q - 1 : ℕ) : ℝ) ≤ (degY Q : ℝ)).trans hQy
      exact hnat.trans (le_mul_of_one_le_left hw0 hS1)
    have h1 := pow_le_exp_mul_of_le_exp (by positivity) (le_of_eq hβ_exp) hd hlogβ
    exact h1.trans (Real.exp_le_exp.mpr (le_of_eq (by ring)))
  have hdXU1 : ((degX Q * (degY G - 1) + degX G * degY Q : ℕ) : ℝ) + 1 ≤ Real.exp (S * w) := by
    linarith only [hdXU_le, Real.add_one_le_exp (S * w)]
  have hdXV1 : ((degX Q * degY G + degX G * (degY Q - 1) : ℕ) : ℝ) + 1 ≤ Real.exp (S * w) := by
    linarith only [hdXV_le, Real.add_one_le_exp (S * w)]
  have hdegG_exp : (degY G : ℝ) ≤ Real.exp (S * w) := by
    have h1 : (degY G : ℝ) ≤ S * w := hGy.trans (le_mul_of_one_le_right hS0 hw1)
    exact h1.trans (by linarith [Real.add_one_le_exp (S * w)])
  have hdegQ_exp : (degY Q : ℝ) ≤ Real.exp (S * w) := by
    have h1 : (degY Q : ℝ) ≤ S * w := hQy.trans (le_mul_of_one_le_left hw0 hS1)
    exact h1.trans (by linarith [Real.add_one_le_exp (S * w)])
  set E_base : ℝ := 2 * S * Real.log (3 * S) +
    (4 + Real.log (max 1 ‖α‖) + Real.log (max 1 ‖β‖)) * S
  have htermU : (((degX Q * (degY G - 1) + degX G * degY Q : ℕ) : ℝ) + 1) * (degY G : ℝ) *
      (((degY Q + degY G).factorial : ℝ) *
        (((degX Q : ℝ) + 1) * (bivarNorm Q : ℝ)) ^ (degY G - 1) *
        (((degX G : ℝ) + 1) * (bivarNorm G : ℝ)) ^ degY Q) *
      max 1 ‖α‖ ^ (degX Q * (degY G - 1) + degX G * degY Q) * max 1 ‖β‖ ^ (degY G - 1) ≤
      Real.exp (E_base * w) := by
    have hprod := mul_le_mul
      (mul_le_mul
        (mul_le_mul (mul_le_mul hdXU1 hdegG_exp (Nat.cast_nonneg _) (by positivity))
          hbU_le (by positivity) (by positivity))
        hαU (by positivity) (by positivity))
      hβU (by positivity) (by positivity)
    refine hprod.trans ?_
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr (le_of_eq ?_)
    dsimp [E_base]
    ring
  have htermV : (((degX Q * degY G + degX G * (degY Q - 1) : ℕ) : ℝ) + 1) * (degY Q : ℝ) *
      (((degY Q + degY G).factorial : ℝ) *
        (((degX Q : ℝ) + 1) * (bivarNorm Q : ℝ)) ^ degY G *
        (((degX G : ℝ) + 1) * (bivarNorm G : ℝ)) ^ (degY Q - 1)) *
      max 1 ‖α‖ ^ (degX Q * degY G + degX G * (degY Q - 1)) * max 1 ‖β‖ ^ (degY Q - 1) ≤
      Real.exp (E_base * w) := by
    have hprod := mul_le_mul
      (mul_le_mul
        (mul_le_mul (mul_le_mul hdXV1 hdegQ_exp (Nat.cast_nonneg _) (by positivity))
          hbV_le (by positivity) (by positivity))
        hαV (by positivity) (by positivity))
      hβV (by positivity) (by positivity)
    refine hprod.trans ?_
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr (le_of_eq ?_)
    dsimp [E_base]
    ring
  have h2_le_exp : (2 : ℝ) ≤ Real.exp (S * w) := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
    exact h1.trans (Real.exp_le_exp.mpr (one_le_mul_of_one_le_of_one_le hS1 hw1))
  calc sylvEvalConst Q G α β
      ≤ Real.exp (E_base * w) + Real.exp (E_base * w) := by
        unfold sylvEvalConst
        exact add_le_add (by simpa using htermU) (by simpa using htermV)
    _ = 2 * Real.exp (E_base * w) := by ring
    _ ≤ Real.exp (S * w) * Real.exp (E_base * w) :=
        mul_le_mul_of_nonneg_right h2_le_exp (by positivity)
    _ = Real.exp ((2 * S * Real.log (3 * S) +
        (5 + Real.log (max 1 ‖α‖) + Real.log (max 1 ‖β‖)) * S) * w) := by
        rw [← Real.exp_add]
        congr 1
        dsimp [E_base]
        ring

/-- Elementary power-log dominance lemma: for any `p : ℕ`, `K ≥ 0`, and
`x ≥ max 1 (max K ((K * (2 * ((p + 1 : ℕ) : ℝ)) ^ p) ^ 2))`, we have `K * (Real.log x) ^ p ≤ x`. -/
theorem log_pow_mul_le_self (p : ℕ) {K x : ℝ} (hK : 0 ≤ K) (hx1 : 1 ≤ x)
    (hxK : K ≤ x) (hxsq : (K * (2 * ((p + 1 : ℕ) : ℝ)) ^ p) ^ 2 ≤ x) :
    K * (Real.log x) ^ p ≤ x := by
  by_cases hp : p = 0
  · subst hp
    simpa using hxK
  · have hp1 : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr hp
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
    set t : ℝ := Real.log x / (2 * (p : ℝ))
    have ht0 : 0 ≤ t := div_nonneg hlog0 (by positivity)
    have htexp : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have hpow : t ^ p ≤ Real.exp (Real.log x / 2) := by
      calc t ^ p ≤ (Real.exp t) ^ p := pow_le_pow_left₀ ht0 htexp p
        _ = Real.exp ((p : ℝ) * t) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (Real.log x / 2) := by
            congr 1
            dsimp [t]
            field_simp [hp_pos.ne']
    have hlogp : (Real.log x) ^ p ≤ (2 * (p : ℝ)) ^ p * Real.exp (Real.log x / 2) := by
      have h2p : (0 : ℝ) < (2 * (p : ℝ)) ^ p := by positivity
      have hdiv : (Real.log x) ^ p / (2 * (p : ℝ)) ^ p = t ^ p := by
        dsimp [t]
        rw [div_pow]
      rw [← hdiv] at hpow
      exact (div_le_iff₀ h2p).mp hpow |>.trans_eq (mul_comm _ _)
    have h2p_mono : (2 * (p : ℝ)) ^ p ≤ (2 * ((p + 1 : ℕ) : ℝ)) ^ p := by
      refine pow_le_pow_left₀ (by positivity) ?_ p
      push_cast
      linarith
    have hx_eq : (Real.exp (Real.log x / 2)) ^ 2 = x := by
      rw [← Real.exp_nat_mul]
      have hmul : ((2 : ℕ) : ℝ) * (Real.log x / 2) = Real.log x := by push_cast; ring
      rw [hmul, Real.exp_log (lt_of_lt_of_le zero_lt_one hx1)]
    have hK_le : K * (2 * ((p + 1 : ℕ) : ℝ)) ^ p ≤ Real.exp (Real.log x / 2) := by
      have hsq : (K * (2 * ((p + 1 : ℕ) : ℝ)) ^ p) ^ 2 ≤ (Real.exp (Real.log x / 2)) ^ 2 := by
        rw [hx_eq]
        exact hxsq
      exact le_of_sq_le_sq hsq (Real.exp_pos _).le
    calc K * (Real.log x) ^ p
        ≤ K * ((2 * (p : ℝ)) ^ p * Real.exp (Real.log x / 2)) :=
          mul_le_mul_of_nonneg_left hlogp hK
      _ ≤ K * ((2 * ((p + 1 : ℕ) : ℝ)) ^ p * Real.exp (Real.log x / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2p_mono (Real.exp_pos _).le) hK
      _ = (K * (2 * ((p + 1 : ℕ) : ℝ)) ^ p) * Real.exp (Real.log x / 2) := by ring
      _ ≤ Real.exp (Real.log x / 2) * Real.exp (Real.log x / 2) :=
          mul_le_mul_of_nonneg_right hK_le (Real.exp_pos _).le
      _ = x := by rw [← sq, hx_eq]

private lemma step_ratio_half_le_of_double_le {M k : ℕ} (hM : 1 ≤ M) (hk : 2 * k ≤ M) :
    (1 / 2 : ℝ) * ((M + 1 : ℕ) : ℝ) ^ k ≤ (M : ℝ) ^ k := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hratio : ((M + 1 : ℕ) : ℝ) / (M : ℝ) = 1 + 1 / (M : ℝ) := by
    push_cast
    field_simp [hMpos.ne']
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num]
      linarith only [Real.exp_one_lt_d9]
    exact le_of_sq_le_sq hsq.le (by positivity)
  have hdiv_le : ((M + 1 : ℕ) : ℝ) ^ k / (M : ℝ) ^ k ≤ 2 := by
    rw [← div_pow, hratio]
    have h1 : 1 + 1 / (M : ℝ) ≤ Real.exp (1 / (M : ℝ)) := by
      linarith only [Real.add_one_le_exp (1 / (M : ℝ))]
    have h2 : (1 + 1 / (M : ℝ)) ^ k ≤ (Real.exp (1 / (M : ℝ))) ^ k :=
      pow_le_pow_left₀ (by positivity) h1 k
    have h3 : (Real.exp (1 / (M : ℝ))) ^ k = Real.exp ((k : ℝ) / (M : ℝ)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have hk_le : (k : ℝ) / (M : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hMpos (by norm_num)]
      exact_mod_cast (by omega : k * 2 ≤ 1 * M)
    exact h2.trans ((h3.symm ▸ Real.exp_le_exp.mpr hk_le).trans hexp_half)
  have hMpow_pos : (0 : ℝ) < (M : ℝ) ^ k := pow_pos hMpos k
  have hmul := (div_le_iff₀ hMpow_pos).mp hdiv_le
  linarith only [hmul]

private theorem scale_stepping_extract_univariate
    {α β : ℂ} (hind : AlgebraicIndependent ℚ ![α, β])
    {σ E M_start : ℕ} (hσ : 1 ≤ σ) (hσE : σ < E)
    {C₁ C₂ c₃ : ℝ} (_hC₁ : 0 < C₁) (_hC₂ : 0 < C₂) (hc₃ : 0 < c₃)
    (hseq : ∀ m : ℕ, M_start ≤ m →
      ∃ P : Polynomial (Polynomial ℤ), P ≠ 0 ∧
        (degX P : ℝ) ≤ C₁ * (m : ℝ) ^ σ ∧
        (degY P : ℝ) ≤ C₁ * (m : ℝ) ^ σ ∧
        Real.log (bivarNorm P : ℝ) ≤ C₂ * (m : ℝ) ^ σ ∧
        ‖bivarEval α β P‖ ≤ Real.exp (-c₃ * (m : ℝ) ^ E))
    {m₀ : ℕ} (hm₀_start : M_start ≤ m₀) (hm₀_2E : 2 * E ≤ m₀) (hm₀_1 : 1 ≤ m₀) :
    let K₁ : ℝ := max 1 ((1 + Real.log 4) * (2 * C₁) + C₂)
    ∃ (N : ℕ) (R : Polynomial ℤ) (w : ℝ),
      m₀ ≤ N ∧ R ≠ 0 ∧
      (1 : ℝ) ≤ w ∧ w ≤ K₁ * (N : ℝ) ^ σ ∧
      (R.natDegree : ℝ) ≤ (K₁ * (N : ℝ) ^ σ) * w ∧
      (polyNorm R : ℝ) + 2 ≤
        Real.exp ((2 * (K₁ * (N : ℝ) ^ σ) * Real.log (3 * (K₁ * (N : ℝ) ^ σ)) +
          2 * (K₁ * (N : ℝ) ^ σ) + 2) * w) ∧
      ‖Polynomial.aeval α R‖ ≤
        Real.exp ((2 * (K₁ * (N : ℝ) ^ σ) * Real.log (3 * (K₁ * (N : ℝ) ^ σ)) +
          (5 + Real.log (max 1 ‖α‖) + Real.log (max 1 ‖β‖)) * (K₁ * (N : ℝ) ^ σ)) * w -
          (c₃ / (12 * K₁)) * (N : ℝ) ^ (E - σ) * w) := by
  intro K₁
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hK₁_ge1 : 1 ≤ K₁ := le_max_left 1 _
  have hK₀_le : (1 + Real.log 4) * (2 * C₁) + C₂ ≤ K₁ := le_max_right 1 _
  have hK₁_pos : 0 < K₁ := lt_of_lt_of_le zero_lt_one hK₁_ge1
  have hweight_bound : ∀ (n : ℕ) (P : Polynomial (Polynomial ℤ)),
      (degX P : ℝ) ≤ C₁ * (n : ℝ) ^ σ → (degY P : ℝ) ≤ C₁ * (n : ℝ) ^ σ →
      Real.log (bivarNorm P : ℝ) ≤ C₂ * (n : ℝ) ^ σ →
      bivarWeight P ≤ K₁ * (n : ℝ) ^ σ := by
    intro n P hx hy hlog
    unfold bivarWeight
    have hn0 : (0 : ℝ) ≤ (n : ℝ) ^ σ := by positivity
    have hxy : (degX P + degY P : ℝ) ≤ 2 * C₁ * (n : ℝ) ^ σ := by
      linarith only [hx, hy]
    calc (1 + Real.log 4) * (degX P + degY P : ℝ) + Real.log (bivarNorm P : ℝ)
        ≤ (1 + Real.log 4) * (2 * C₁ * (n : ℝ) ^ σ) + C₂ * (n : ℝ) ^ σ := by
          exact add_le_add (mul_le_mul_of_nonneg_left hxy (by positivity)) hlog
      _ = ((1 + Real.log 4) * (2 * C₁) + C₂) * (n : ℝ) ^ σ := by ring
      _ ≤ K₁ * (n : ℝ) ^ σ := mul_le_mul_of_nonneg_right hK₀_le hn0
  obtain ⟨P₀, hP₀_ne, hP₀_dx, hP₀_dy, hP₀_log, hP₀_eval⟩ := hseq m₀ hm₀_start
  have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast hm₀_1
  have hP₀_lt1 : ‖bivarEval α β P₀‖ < 1 := by
    refine hP₀_eval.trans_lt ?_
    rw [Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (by linarith only [hc₃]) (pow_pos hm₀_pos E)
  have hP₀_deg : 1 ≤ degX P₀ + degY P₀ :=
    one_le_degX_add_degY_of_norm_bivarEval_lt_one hP₀_ne hP₀_lt1
  have hP₀_ev_ne : bivarEval α β P₀ ≠ 0 := bivarEval_ne_zero_of_algIndep hind hP₀_ne
  obtain ⟨Q, e, hQ_irr, he1, hQ_deg, hQ_dvd_e, _, _, _, _, hW₀_pos, hQ_log_bd, _, _⟩ :=
    exists_irreducible_factor_pow_bound α β hP₀_ne hP₀_deg hP₀_ev_ne hP₀_lt1.le
  have hQ_ne : Q ≠ 0 := hQ_irr.ne_zero
  have hQ_ev_ne : bivarEval α β Q ≠ 0 := bivarEval_ne_zero_of_algIndep hind hQ_ne
  have hQ_dvd : Q ∣ P₀ := (dvd_pow_self Q (by omega)).trans hQ_dvd_e
  set w := bivarSize Q
  have hw1 : (1 : ℝ) ≤ w := one_le_bivarSize_of_pos_deg hQ_ne hQ_deg
  have hW₀_le : (1 + Real.log 4) * (degX P₀ + degY P₀ : ℝ) + Real.log (bivarNorm P₀ : ℝ) ≤
      K₁ * (m₀ : ℝ) ^ σ :=
    hweight_bound m₀ P₀ hP₀_dx hP₀_dy hP₀_log
  have hw_m₀ : w ≤ K₁ * (m₀ : ℝ) ^ σ :=
    (bivarSize_le_bivarWeight_of_dvd hP₀_ne hQ_ne hQ_dvd).trans hW₀_le
  have hP₀_log_le : Real.log ‖bivarEval α β P₀‖ ≤ -c₃ * (m₀ : ℝ) ^ E := by
    have hpos : 0 < ‖bivarEval α β P₀‖ := norm_pos_iff.mpr hP₀_ev_ne
    simpa [Real.log_exp] using Real.log_le_log hpos hP₀_eval
  have hQ_log_m₀ : Real.log ‖bivarEval α β Q‖ ≤ -(c₃ / K₁) * (m₀ : ℝ) ^ (E - σ) * w := by
    set W₀ : ℝ := (1 + Real.log 4) * (degX P₀ + degY P₀ : ℝ) + Real.log (bivarNorm P₀ : ℝ)
    have hm₀_σ_pos : 0 < K₁ * (m₀ : ℝ) ^ σ := by positivity
    have hinv : (K₁ * (m₀ : ℝ) ^ σ)⁻¹ ≤ W₀⁻¹ := inv_anti₀ hW₀_pos hW₀_le
    have hdiv_le : w / (K₁ * (m₀ : ℝ) ^ σ) ≤ w / W₀ := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hinv (by linarith)
    have hP₀_nonpos : Real.log ‖bivarEval α β P₀‖ ≤ 0 :=
      le_trans hP₀_log_le (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hc₃]) (by positivity))
    have h1 : (w / W₀) * Real.log ‖bivarEval α β P₀‖ ≤
        (w / (K₁ * (m₀ : ℝ) ^ σ)) * (-c₃ * (m₀ : ℝ) ^ E) := by
      calc (w / W₀) * Real.log ‖bivarEval α β P₀‖
          ≤ (w / (K₁ * (m₀ : ℝ) ^ σ)) * Real.log ‖bivarEval α β P₀‖ :=
            mul_le_mul_of_nonpos_right hdiv_le hP₀_nonpos
        _ ≤ (w / (K₁ * (m₀ : ℝ) ^ σ)) * (-c₃ * (m₀ : ℝ) ^ E) :=
            mul_le_mul_of_nonneg_left hP₀_log_le (div_nonneg (by linarith only [hw1]) hm₀_σ_pos.le)
    have hpow_sub : (m₀ : ℝ) ^ E / (m₀ : ℝ) ^ σ = (m₀ : ℝ) ^ (E - σ) := by
      rw [div_eq_mul_inv, ← pow_sub₀ (m₀ : ℝ) hm₀_pos.ne' hσE.le]
    have h2 : (w / (K₁ * (m₀ : ℝ) ^ σ)) * (-c₃ * (m₀ : ℝ) ^ E) =
        -(c₃ / K₁) * (m₀ : ℝ) ^ (E - σ) * w := by
      calc (w / (K₁ * (m₀ : ℝ) ^ σ)) * (-c₃ * (m₀ : ℝ) ^ E)
          = -(c₃ / K₁) * ((m₀ : ℝ) ^ E / (m₀ : ℝ) ^ σ) * w := by ring
        _ = -(c₃ / K₁) * (m₀ : ℝ) ^ (E - σ) * w := by rw [hpow_sub]
    exact hQ_log_bd.trans (h1.trans_eq h2)
  by_cases hdegY0 : degY Q = 0
  · -- Degenerate Case: `Q` is constant in `Y`, i.e., `Q = C R` for `R : Polynomial ℤ`.
    obtain ⟨R, hQR⟩ := Polynomial.natDegree_eq_zero.mp hdegY0
    have hR_ne : R ≠ 0 := fun hz => hQ_ne (by rw [← hQR, hz, Polynomial.C_0])
    have hQR' : Q = Polynomial.C R := hQR.symm
    have hS1 : 1 ≤ K₁ * (m₀ : ℝ) ^ σ := hw1.trans hw_m₀
    have hR_deg : (R.natDegree : ℝ) ≤ (K₁ * (m₀ : ℝ) ^ σ) * w := by
      have hRx : (R.natDegree : ℝ) = (degX Q : ℝ) := by
        rw [hQR', degX_C]
      have hQx : (degX Q : ℝ) ≤ w := degX_le_bivarSize hQ_ne
      calc (R.natDegree : ℝ) = (degX Q : ℝ) := hRx
        _ ≤ w := hQx
        _ ≤ (K₁ * (m₀ : ℝ) ^ σ) * w := le_mul_of_one_le_left (by linarith only [hw1]) hS1
    have hR_norm : (polyNorm R : ℝ) + 2 ≤
        Real.exp ((2 * (K₁ * (m₀ : ℝ) ^ σ) * Real.log (3 * (K₁ * (m₀ : ℝ) ^ σ)) +
          2 * (K₁ * (m₀ : ℝ) ^ σ) + 2) * w) := by
      have hRb : (polyNorm R : ℝ) = (bivarNorm Q : ℝ) := by rw [hQR', bivarNorm_C]
      have hR1 : (1 : ℝ) ≤ (polyNorm R : ℝ) := by
        exact_mod_cast one_le_polyNorm_of_ne_zero hR_ne
      have hlogR : Real.log (polyNorm R : ℝ) ≤ w := by
        rw [hRb]
        exact log_bivarNorm_le_bivarSize Q
      have hR_exp : (polyNorm R : ℝ) ≤ Real.exp w := by
        calc (polyNorm R : ℝ) = Real.exp (Real.log (polyNorm R : ℝ)) :=
              (Real.exp_log (by linarith only [hR1])).symm
          _ ≤ Real.exp w := Real.exp_le_exp.mpr hlogR
      have h3_exp : (3 : ℝ) ≤ Real.exp (2 * w) := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
        have h2 : (4 : ℝ) ≤ Real.exp 2 := by
          calc (4 : ℝ) = 2 * 2 := by norm_num
            _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul h1 h1 (by positivity) (by positivity)
            _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
        exact (by norm_num : (3 : ℝ) ≤ 4).trans (h2.trans (Real.exp_le_exp.mpr (by linarith only [hw1])))
      have h3S : 0 ≤ 2 * (K₁ * (m₀ : ℝ) ^ σ) * Real.log (3 * (K₁ * (m₀ : ℝ) ^ σ)) := by
        have hlog3 : 0 ≤ Real.log (3 * (K₁ * (m₀ : ℝ) ^ σ)) := Real.log_nonneg (by linarith only [hS1])
        exact mul_nonneg (by linarith only [hS1]) hlog3
      have hcoef : 3 ≤ 2 * (K₁ * (m₀ : ℝ) ^ σ) * Real.log (3 * (K₁ * (m₀ : ℝ) ^ σ)) +
          2 * (K₁ * (m₀ : ℝ) ^ σ) + 2 := by
        linarith only [h3S, hS1]
      calc (polyNorm R : ℝ) + 2
          ≤ 3 * (polyNorm R : ℝ) := by linarith only [hR1]
        _ ≤ Real.exp (2 * w) * Real.exp w := mul_le_mul h3_exp hR_exp (by positivity) (by positivity)
        _ = Real.exp (3 * w) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp ((2 * (K₁ * (m₀ : ℝ) ^ σ) * Real.log (3 * (K₁ * (m₀ : ℝ) ^ σ)) +
              2 * (K₁ * (m₀ : ℝ) ^ σ) + 2) * w) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcoef (by linarith only [hw1]))
    have hR_eval : ‖Polynomial.aeval α R‖ ≤
        Real.exp ((2 * (K₁ * (m₀ : ℝ) ^ σ) * Real.log (3 * (K₁ * (m₀ : ℝ) ^ σ)) +
          (5 + Real.log (max 1 ‖α‖) + Real.log (max 1 ‖β‖)) * (K₁ * (m₀ : ℝ) ^ σ)) * w -
          (c₃ / (12 * K₁)) * (m₀ : ℝ) ^ (E - σ) * w) := by
      have hev_eq : Polynomial.aeval α R = bivarEval α β Q := by
        rw [hQR', bivarEval_C, evalIntHom_apply]
      rw [hev_eq]
      have hQ_pos : 0 < ‖bivarEval α β Q‖ := norm_pos_iff.mpr hQ_ev_ne
      have hstep_le : -(c₃ / K₁) * (m₀ : ℝ) ^ (E - σ) * w ≤
          -(c₃ / (12 * K₁)) * (m₀ : ℝ) ^ (E - σ) * w := by
        have hcoeff : c₃ / (12 * K₁) ≤ c₃ / K₁ := by
          rw [div_le_div_iff₀ (by positivity) hK₁_pos]
          nlinarith only [hc₃, hK₁_pos]
        have hpow_nonneg : 0 ≤ (m₀ : ℝ) ^ (E - σ) * w := by positivity
        have hmul := mul_le_mul_of_nonneg_right hcoeff hpow_nonneg
        linarith only [hmul]
      have hpos_pref : 0 ≤ (2 * (K₁ * (m₀ : ℝ) ^ σ) * Real.log (3 * (K₁ * (m₀ : ℝ) ^ σ)) +
          (5 + Real.log (max 1 ‖α‖) + Real.log (max 1 ‖β‖)) * (K₁ * (m₀ : ℝ) ^ σ)) * w := by
        have hlog3 : 0 ≤ Real.log (3 * (K₁ * (m₀ : ℝ) ^ σ)) := Real.log_nonneg (by linarith only [hS1])
        have hlogα : 0 ≤ Real.log (max 1 ‖α‖) := Real.log_nonneg (le_max_left 1 ‖α‖)
        have hlogβ : 0 ≤ Real.log (max 1 ‖β‖) := Real.log_nonneg (le_max_left 1 ‖β‖)
        have h1 : 0 ≤ 2 * (K₁ * (m₀ : ℝ) ^ σ) * Real.log (3 * (K₁ * (m₀ : ℝ) ^ σ)) :=
          mul_nonneg (by linarith only [hS1]) hlog3
        have h2 : 0 ≤ (5 + Real.log (max 1 ‖α‖) + Real.log (max 1 ‖β‖)) * (K₁ * (m₀ : ℝ) ^ σ) :=
          mul_nonneg (by linarith only [hlogα, hlogβ]) (by linarith only [hS1])
        exact mul_nonneg (add_nonneg h1 h2) (by linarith only [hw1])
      calc ‖bivarEval α β Q‖
          = Real.exp (Real.log ‖bivarEval α β Q‖) := (Real.exp_log hQ_pos).symm
        _ ≤ Real.exp (-(c₃ / (12 * K₁)) * (m₀ : ℝ) ^ (E - σ) * w) :=
            Real.exp_le_exp.mpr (hQ_log_m₀.trans hstep_le)
        _ ≤ Real.exp ((2 * (K₁ * (m₀ : ℝ) ^ σ) * Real.log (3 * (K₁ * (m₀ : ℝ) ^ σ)) +
              (5 + Real.log (max 1 ‖α‖) + Real.log (max 1 ‖β‖)) * (K₁ * (m₀ : ℝ) ^ σ)) * w -
              (c₃ / (12 * K₁)) * (m₀ : ℝ) ^ (E - σ) * w) := by
            refine Real.exp_le_exp.mpr ?_
            linarith only [hpos_pref]
    exact ⟨m₀, R, w, le_rfl, hR_ne, hw1, hw_m₀, hR_deg, hR_norm, hR_eval⟩
  · -- Main Case: `1 ≤ degY Q`, so we take the last good scale `M ≥ m₀` and form `resY Q G`.
    have hdegY1 : 1 ≤ degY Q := Nat.one_le_iff_ne_zero.mpr hdegY0
    let good : ℕ → Prop := fun n =>
      m₀ ≤ n ∧ Real.log ‖bivarEval α β Q‖ ≤ -(c₃ / (6 * K₁)) * (n : ℝ) ^ (E - σ) * w
    let L_Q : ℝ := Real.log ‖bivarEval α β Q‖
    let n_bound : ℕ := max (m₀ + 1) (⌈-(6 * K₁ / c₃) * L_Q⌉₊ + 2)
    let S_good : Finset ℕ := (Finset.range n_bound).filter good
    have hm₀_good : good m₀ := by
      refine ⟨le_rfl, hQ_log_m₀.trans ?_⟩
      have hc : c₃ / (6 * K₁) ≤ c₃ / K₁ := by
        rw [div_le_div_iff₀ (by positivity) hK₁_pos]
        nlinarith only [hc₃, hK₁_pos]
      have hpow0 : 0 ≤ (m₀ : ℝ) ^ (E - σ) * w := by positivity
      have hmul := mul_le_mul_of_nonneg_right hc hpow0
      linarith only [hmul]
    have hm₀_mem : m₀ ∈ S_good := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by dsimp [n_bound]; omega, hm₀_good⟩
    have hS_ne : S_good.Nonempty := ⟨m₀, hm₀_mem⟩
    let M : ℕ := S_good.max' hS_ne
    have hM_mem : M ∈ S_good := Finset.max'_mem S_good hS_ne
    have hM_good : good M := (Finset.mem_filter.mp hM_mem).2
    have hM_ge : m₀ ≤ M := hM_good.1
    have hnot_good_succ : ¬ good (M + 1) := by
      intro hsucc
      have hlt_bound : M + 1 < n_bound := by
        by_contra hge
        have hle_n : n_bound ≤ M + 1 := not_lt.mp hge
        have hM1_1 : 1 ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ M + 1)
        have hEσ1 : 1 ≤ E - σ := by omega
        have hpow_ge : ((M + 1 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ (E - σ) := by
          calc ((M + 1 : ℕ) : ℝ) = ((M + 1 : ℕ) : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ ((M + 1 : ℕ) : ℝ) ^ (E - σ) := pow_le_pow_right₀ hM1_1 hEσ1
        have hceil : -(6 * K₁ / c₃) * L_Q < ((M + 1 : ℕ) : ℝ) := by
          have h1 : -(6 * K₁ / c₃) * L_Q ≤ (⌈-(6 * K₁ / c₃) * L_Q⌉₊ : ℝ) := Nat.le_ceil _
          have h2 : (⌈-(6 * K₁ / c₃) * L_Q⌉₊ : ℝ) + 1 < (n_bound : ℝ) := by
            exact_mod_cast (by dsimp [n_bound]; omega : ⌈-(6 * K₁ / c₃) * L_Q⌉₊ + 1 < n_bound)
          have h3 : (n_bound : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast hle_n
          linarith
        have hlt_LQ : -(c₃ / (6 * K₁)) * ((M + 1 : ℕ) : ℝ) < L_Q := by
          have hc_pos : 0 < c₃ / (6 * K₁) := by positivity
          have hmul := mul_lt_mul_of_pos_left hceil hc_pos
          have heq : (c₃ / (6 * K₁)) * (-(6 * K₁ / c₃) * L_Q) = -L_Q := by
            field_simp [hc₃.ne', hK₁_pos.ne']
          linarith
        have hpow_neg : -(c₃ / (6 * K₁)) * ((M + 1 : ℕ) : ℝ) ^ (E - σ) * w ≤
            -(c₃ / (6 * K₁)) * ((M + 1 : ℕ) : ℝ) := by
          have h1 : ((M + 1 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ (E - σ) * w := by
            calc ((M + 1 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ (E - σ) := hpow_ge
              _ ≤ ((M + 1 : ℕ) : ℝ) ^ (E - σ) * w :=
                  le_mul_of_one_le_right (by positivity) hw1
          have hc_pos : 0 ≤ c₃ / (6 * K₁) := by positivity
          nlinarith
        have hgood_eval : L_Q ≤ -(c₃ / (6 * K₁)) * ((M + 1 : ℕ) : ℝ) ^ (E - σ) * w :=
          hsucc.2
        linarith
      have hM1_mem : M + 1 ∈ S_good := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_bound, hsucc⟩
      have hle_M : M + 1 ≤ M := Finset.le_max' S_good (M + 1) hM1_mem
      omega
    let N : ℕ := M + 1
    have hN_ge_m₀ : m₀ ≤ N := by dsimp [N]; omega
    have hN_start : M_start ≤ N := hm₀_start.trans hN_ge_m₀
    have hQ_gt_succ : -(c₃ / (6 * K₁)) * (N : ℝ) ^ (E - σ) * w < Real.log ‖bivarEval α β Q‖ := by
      by_contra hle
      exact hnot_good_succ ⟨hN_ge_m₀, not_lt.mp hle⟩
    obtain ⟨PN, hPN_ne, hPN_dx, hPN_dy, hPN_log, hPN_eval⟩ := hseq N hN_start
    obtain ⟨a, G, hPNG, hG_ne, hQ_ndvd⟩ := exists_pow_mul_not_dvd hQ_deg hPN_ne
    have hWN_le : bivarWeight PN ≤ K₁ * (N : ℝ) ^ σ :=
      hweight_bound N PN hPN_dx hPN_dy hPN_log
    have hQa_w : (a : ℝ) * w ≤ K₁ * (N : ℝ) ^ σ :=
      (mul_bivarSize_le_bivarWeight_of_pow_dvd hPN_ne hQ_ne ⟨G, hPNG⟩).trans hWN_le
    have hG_S : bivarSize G ≤ K₁ * (N : ℝ) ^ σ :=
      (bivarSize_le_bivarWeight_of_dvd hPN_ne hG_ne ⟨Q ^ a, by rw [hPNG, mul_comm]⟩).trans hWN_le
    have hw_N : w ≤ K₁ * (N : ℝ) ^ σ := by
      have hm₀_le_N : (m₀ : ℝ) ^ σ ≤ (N : ℝ) ^ σ :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hN_ge_m₀) σ
      exact hw_m₀.trans (mul_le_mul_of_nonneg_left hm₀_le_N hK₁_pos.le)
    have hS1 : 1 ≤ K₁ * (N : ℝ) ^ σ := hw1.trans hw_N
    have ha_logQ : -(c₃ / 6) * (N : ℝ) ^ E ≤ (a : ℝ) * Real.log ‖bivarEval α β Q‖ := by
      have h1 : -(c₃ / (6 * K₁)) * (N : ℝ) ^ (E - σ) * ((a : ℝ) * w) ≤
          (a : ℝ) * Real.log ‖bivarEval α β Q‖ := by
        have hlt : -(c₃ / (6 * K₁)) * (N : ℝ) ^ (E - σ) * w ≤ Real.log ‖bivarEval α β Q‖ :=
          hQ_gt_succ.le
        calc -(c₃ / (6 * K₁)) * (N : ℝ) ^ (E - σ) * ((a : ℝ) * w)
            = (a : ℝ) * (-(c₃ / (6 * K₁)) * (N : ℝ) ^ (E - σ) * w) := by ring
          _ ≤ (a : ℝ) * Real.log ‖bivarEval α β Q‖ :=
              mul_le_mul_of_nonneg_left hlt (Nat.cast_nonneg a)
      have hneg_pref : -(c₃ / (6 * K₁)) * (N : ℝ) ^ (E - σ) ≤ 0 := by
        have : 0 ≤ (c₃ / (6 * K₁)) * (N : ℝ) ^ (E - σ) := by positivity
        linarith
      have h2 : -(c₃ / (6 * K₁)) * (N : ℝ) ^ (E - σ) * (K₁ * (N : ℝ) ^ σ) ≤
          -(c₃ / (6 * K₁)) * (N : ℝ) ^ (E - σ) * ((a : ℝ) * w) :=
        mul_le_mul_of_nonpos_left hQa_w hneg_pref
      have hpow_E : (N : ℝ) ^ (E - σ) * (N : ℝ) ^ σ = (N : ℝ) ^ E := by
        rw [← pow_add, Nat.sub_add_cancel hσE.le]
      have h3 : -(c₃ / (6 * K₁)) * (N : ℝ) ^ (E - σ) * (K₁ * (N : ℝ) ^ σ) =
          -(c₃ / 6) * (N : ℝ) ^ E := by
        calc -(c₃ / (6 * K₁)) * (N : ℝ) ^ (E - σ) * (K₁ * (N : ℝ) ^ σ)
            = -(c₃ / 6) * ((N : ℝ) ^ (E - σ) * (N : ℝ) ^ σ) * (K₁ / K₁) := by ring
          _ = -(c₃ / 6) * (N : ℝ) ^ E := by
              rw [hpow_E, div_self hK₁_pos.ne', mul_one]
      exact (h3 ▸ h2).trans h1
    have hG_ev_ne : bivarEval α β G ≠ 0 := bivarEval_ne_zero_of_algIndep hind hG_ne
    have hPN_ev_ne : bivarEval α β PN ≠ 0 := bivarEval_ne_zero_of_algIndep hind hPN_ne
    have hlogG_E : Real.log ‖bivarEval α β G‖ ≤ -(5 * c₃ / 6) * (N : ℝ) ^ E := by
      have hev_prod : ‖bivarEval α β PN‖ = ‖bivarEval α β Q‖ ^ a * ‖bivarEval α β G‖ := by
        rw [hPNG, bivarEval_mul, bivarEval_pow, norm_mul, norm_pow]
      have hQ_pos : 0 < ‖bivarEval α β Q‖ := norm_pos_iff.mpr hQ_ev_ne
      have hG_pos : 0 < ‖bivarEval α β G‖ := norm_pos_iff.mpr hG_ev_ne
      have hPN_pos : 0 < ‖bivarEval α β PN‖ := norm_pos_iff.mpr hPN_ev_ne
      have hlog_eq : Real.log ‖bivarEval α β PN‖ =
          (a : ℝ) * Real.log ‖bivarEval α β Q‖ + Real.log ‖bivarEval α β G‖ := by
        rw [hev_prod, Real.log_mul (pow_pos hQ_pos a).ne' hG_pos.ne', Real.log_pow]
      have hlogPN : Real.log ‖bivarEval α β PN‖ ≤ -c₃ * (N : ℝ) ^ E := by
        simpa [Real.log_exp] using Real.log_le_log hPN_pos hPN_eval
      linarith only [hlog_eq, hlogPN, ha_logQ]
    have hlogG_w : Real.log ‖bivarEval α β G‖ ≤ -(c₃ / (12 * K₁)) * (N : ℝ) ^ (E - σ) * w := by
      have hpow_E : (N : ℝ) ^ E = (N : ℝ) ^ (E - σ) * (N : ℝ) ^ σ := by
        rw [← pow_add, Nat.sub_add_cancel hσE.le]
      have hneg : -(5 * c₃ / 6) * (N : ℝ) ^ E =
          -(5 * c₃ / (6 * K₁)) * (N : ℝ) ^ (E - σ) * (K₁ * (N : ℝ) ^ σ) := by
        rw [hpow_E]
        field_simp [hK₁_pos.ne']
      have hnonpos : -(5 * c₃ / (6 * K₁)) * (N : ℝ) ^ (E - σ) ≤ 0 := by
        have hpos : 0 ≤ (5 * c₃ / (6 * K₁)) * (N : ℝ) ^ (E - σ) := by positivity
        linarith only [hpos]
      have h1 : -(5 * c₃ / (6 * K₁)) * (N : ℝ) ^ (E - σ) * (K₁ * (N : ℝ) ^ σ) ≤
          -(5 * c₃ / (6 * K₁)) * (N : ℝ) ^ (E - σ) * w :=
        mul_le_mul_of_nonpos_left hw_N hnonpos
      have hc : c₃ / (12 * K₁) ≤ 5 * c₃ / (6 * K₁) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hc₃, hK₁_pos]
      have h2 : -(5 * c₃ / (6 * K₁)) * (N : ℝ) ^ (E - σ) * w ≤
          -(c₃ / (12 * K₁)) * (N : ℝ) ^ (E - σ) * w := by
        have hpw : 0 ≤ (N : ℝ) ^ (E - σ) * w := by positivity
        have hmul := mul_le_mul_of_nonneg_right hc hpw
        linarith only [hmul]
      exact hlogG_E.trans ((hneg ▸ h1).trans h2)
    have hlogQ_w : Real.log ‖bivarEval α β Q‖ ≤ -(c₃ / (12 * K₁)) * (N : ℝ) ^ (E - σ) * w := by
      have hM1 : 1 ≤ M := by omega
      have h2Eσ : 2 * (E - σ) ≤ M := by omega
      have hratio := step_ratio_half_le_of_double_le hM1 h2Eσ
      change (1 / 2 : ℝ) * (N : ℝ) ^ (E - σ) ≤ (M : ℝ) ^ (E - σ) at hratio
      have h1 : Real.log ‖bivarEval α β Q‖ ≤ -((c₃ / (6 * K₁)) * (M : ℝ) ^ (E - σ)) * w := by
        simpa [neg_mul] using hM_good.2
      have h2 : -((c₃ / (6 * K₁)) * (M : ℝ) ^ (E - σ)) * w ≤
          -((c₃ / (6 * K₁)) * ((1 / 2 : ℝ) * (N : ℝ) ^ (E - σ))) * w := by
        have hc0 : 0 ≤ c₃ / (6 * K₁) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hratio hc0
        have hmulw := mul_le_mul_of_nonneg_right (neg_le_neg hmul) (by linarith only [hw1])
        exact hmulw
      have h3 : -((c₃ / (6 * K₁)) * ((1 / 2 : ℝ) * (N : ℝ) ^ (E - σ))) * w =
          -(c₃ / (12 * K₁)) * (N : ℝ) ^ (E - σ) * w := by ring
      exact h1.trans (h2.trans_eq h3)
    have hmax_le : max ‖bivarEval α β Q‖ ‖bivarEval α β G‖ ≤
        Real.exp (-(c₃ / (12 * K₁)) * (N : ℝ) ^ (E - σ) * w) := by
      refine max_le ?_ ?_
      · have hpos : 0 < ‖bivarEval α β Q‖ := norm_pos_iff.mpr hQ_ev_ne
        calc ‖bivarEval α β Q‖ = Real.exp (Real.log ‖bivarEval α β Q‖) := (Real.exp_log hpos).symm
          _ ≤ Real.exp (-(c₃ / (12 * K₁)) * (N : ℝ) ^ (E - σ) * w) := Real.exp_le_exp.mpr hlogQ_w
      · have hpos : 0 < ‖bivarEval α β G‖ := norm_pos_iff.mpr hG_ev_ne
        calc ‖bivarEval α β G‖ = Real.exp (Real.log ‖bivarEval α β G‖) := (Real.exp_log hpos).symm
          _ ≤ Real.exp (-(c₃ / (12 * K₁)) * (N : ℝ) ^ (E - σ) * w) := Real.exp_le_exp.mpr hlogG_w
    let R : Polynomial ℤ := resY Q G
    have hR_ne : R ≠ 0 := resY_ne_zero_of_irreducible_not_dvd hQ_irr hdegY1 hQ_ndvd
    have hR_deg : (R.natDegree : ℝ) ≤ (K₁ * (N : ℝ) ^ σ) * w :=
      natDegree_resY_le_mul_bivarSize hQ_ne hG_ne hG_S
    have hR_norm : (polyNorm R : ℝ) + 2 ≤
        Real.exp ((2 * (K₁ * (N : ℝ) ^ σ) * Real.log (3 * (K₁ * (N : ℝ) ^ σ)) +
          2 * (K₁ * (N : ℝ) ^ σ) + 2) * w) :=
      polyNorm_resY_add_two_le_exp hQ_ne hG_ne hw1 hR_ne hS1 hw_N hG_S
    have hR_eval : ‖Polynomial.aeval α R‖ ≤
        Real.exp ((2 * (K₁ * (N : ℝ) ^ σ) * Real.log (3 * (K₁ * (N : ℝ) ^ σ)) +
          (5 + Real.log (max 1 ‖α‖) + Real.log (max 1 ‖β‖)) * (K₁ * (N : ℝ) ^ σ)) * w -
          (c₃ / (12 * K₁)) * (N : ℝ) ^ (E - σ) * w) := by
      have hpos_deg : 0 < degY Q + degY G := by omega
      have h1 := abs_eval_resY_le Q G hpos_deg α β
      have h2 := sylvEvalConst_le_exp hQ_ne hG_ne hw1 hS1 hw_N hG_S α β
      calc ‖Polynomial.aeval α R‖
          ≤ sylvEvalConst Q G α β * max ‖bivarEval α β Q‖ ‖bivarEval α β G‖ := h1
        _ ≤ Real.exp ((2 * (K₁ * (N : ℝ) ^ σ) * Real.log (3 * (K₁ * (N : ℝ) ^ σ)) +
              (5 + Real.log (max 1 ‖α‖) + Real.log (max 1 ‖β‖)) * (K₁ * (N : ℝ) ^ σ)) * w) *
            Real.exp (-(c₃ / (12 * K₁)) * (N : ℝ) ^ (E - σ) * w) :=
            mul_le_mul h2 hmax_le (by positivity) (by positivity)
        _ = Real.exp ((2 * (K₁ * (N : ℝ) ^ σ) * Real.log (3 * (K₁ * (N : ℝ) ^ σ)) +
              (5 + Real.log (max 1 ‖α‖) + Real.log (max 1 ‖β‖)) * (K₁ * (N : ℝ) ^ σ)) * w -
              (c₃ / (12 * K₁)) * (N : ℝ) ^ (E - σ) * w) := by
            rw [← Real.exp_add]
            congr 1
            ring
    exact ⟨N, R, w, hN_ge_m₀, hR_ne, hw1, hw_N, hR_deg, hR_norm, hR_eval⟩

/-- **Main Scale-Stepping Contradiction Theorem:**
given `AlgebraicIndependent ℚ ![α, β]`, `HasPolyTranscendenceMeasure α A B`, `1 ≤ σ`,
`2 * (A + 1) * σ < E`, and a bivariate auxiliary polynomial sequence `P_m ≠ 0` of degree and
log-norm `≤ O(m ^ σ)` with evaluation `‖bivarEval α β P_m‖ ≤ exp (-c₃ * m ^ E)`,
derive `False`. -/
theorem scale_stepping_false_of_poly_measure
    {α β : ℂ} (hind : AlgebraicIndependent ℚ ![α, β])
    {A B σ E : ℕ} (hmeas : HasPolyTranscendenceMeasure α A B)
    (hσ : 1 ≤ σ) (hE : 2 * (A + 1) * σ < E)
    {C₁ C₂ c₃ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hc₃ : 0 < c₃) (M_start : ℕ)
    (hseq : ∀ m : ℕ, M_start ≤ m →
      ∃ P : Polynomial (Polynomial ℤ), P ≠ 0 ∧
        (degX P : ℝ) ≤ C₁ * (m : ℝ) ^ σ ∧
        (degY P : ℝ) ≤ C₁ * (m : ℝ) ^ σ ∧
        Real.log (bivarNorm P : ℝ) ≤ C₂ * (m : ℝ) ^ σ ∧
        ‖bivarEval α β P‖ ≤ Real.exp (-c₃ * (m : ℝ) ^ E)) :
    False := by
  obtain ⟨C_meas, hC_meas_pos, hC_meas⟩ := hmeas
  have hα : Transcendental ℚ α := hind.transcendental 0
  have hσE : σ < E := by
    have h1 : 2 * 1 * σ ≤ 2 * (A + 1) * σ := by nlinarith
    omega
  obtain ⟨K₁, hK₁_eq⟩ : ∃ K₁ : ℝ, K₁ = max 1 ((1 + Real.log 4) * (2 * C₁) + C₂) := ⟨_, rfl⟩
  have hK₁_ge1 : 1 ≤ K₁ := by rw [hK₁_eq]; exact le_max_left 1 _
  have hK₁_pos : 0 < K₁ := lt_of_lt_of_le zero_lt_one hK₁_ge1
  obtain ⟨c_step, hc_step_eq⟩ : ∃ c_step : ℝ, c_step = c₃ / (12 * K₁) := ⟨_, rfl⟩
  have hc_step : 0 < c_step := by rw [hc_step_eq]; positivity
  obtain ⟨C_log, hC_log_eq⟩ : ∃ C_log : ℝ, C_log = Real.log (3 * K₁ + 1) + (σ : ℝ) := ⟨_, rfl⟩
  have hC_log_ge1 : 1 ≤ C_log := by
    have h1 : Real.exp 1 ≤ 3 * K₁ + 1 := by
      have hlt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      linarith only [hlt, hK₁_ge1]
    have hlog1 : 1 ≤ Real.log (3 * K₁ + 1) := by
      nth_rw 1 [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) h1
    have hσ0 : (0 : ℝ) ≤ (σ : ℝ) := Nat.cast_nonneg _
    rw [hC_log_eq]
    linarith only [hlog1, hσ0]
  obtain ⟨C_H, hC_H_eq⟩ : ∃ C_H : ℝ, C_H = 2 * C_log + 4 := ⟨_, rfl⟩
  have hC_H_pos : 0 < C_H := by rw [hC_H_eq]; linarith only [hC_log_ge1]
  obtain ⟨C_B, hC_B_eq⟩ :
      ∃ C_B : ℝ, C_B = max 0 (Real.log ((C_H + 100) * K₁ ^ 5)) + 5 * (σ : ℝ) := ⟨_, rfl⟩
  have hC_B_ge1 : 1 ≤ C_B := by
    have h0 : 0 ≤ max 0 (Real.log ((C_H + 100) * K₁ ^ 5)) := le_max_left _ _
    have hσ5 : (5 : ℝ) ≤ 5 * (σ : ℝ) := by
      have : (1 : ℝ) ≤ (σ : ℝ) := by exact_mod_cast hσ
      linarith only [this]
    rw [hC_B_eq]
    linarith only [h0, hσ5]
  obtain ⟨C_tot, hC_tot_eq⟩ :
      ∃ C_tot : ℝ, C_tot = C_meas * C_B ^ B * (2 * C_H * K₁ ^ (2 * A + 1)) := ⟨_, rfl⟩
  have hC_tot_pos : 0 < C_tot := by rw [hC_tot_eq]; positivity
  obtain ⟨C_sylv, hC_sylv_eq⟩ :
      ∃ C_sylv : ℝ, C_sylv = 2 * C_log + (5 + Real.log (max 1 ‖α‖) + Real.log (max 1 ‖β‖)) :=
    ⟨_, rfl⟩
  have hlogα : 0 ≤ Real.log (max 1 ‖α‖) := Real.log_nonneg (le_max_left 1 ‖α‖)
  have hlogβ : 0 ≤ Real.log (max 1 ‖β‖) := Real.log_nonneg (le_max_left 1 ‖β‖)
  have hC_sylv_pos : 0 < C_sylv := by rw [hC_sylv_eq]; linarith only [hC_log_ge1, hlogα, hlogβ]
  obtain ⟨K_dom, hK_dom_eq⟩ : ∃ K_dom : ℝ, K_dom = (C_sylv * K₁ + C_tot) / c_step + 1 := ⟨_, rfl⟩
  have hK_dom_pos : 0 < K_dom := by rw [hK_dom_eq]; positivity
  obtain ⟨m₀, hm₀_eq⟩ : ∃ m₀ : ℕ,
      m₀ = max M_start (max (2 * E) (max 3
        (max (⌈K_dom⌉₊ + 1) (⌈(K_dom * (2 * ((B + 2 : ℕ) : ℝ)) ^ (B + 1)) ^ 2⌉₊ + 1)))) :=
    ⟨_, rfl⟩
  have hm₀_start : M_start ≤ m₀ := by rw [hm₀_eq]; exact le_max_left _ _
  have hm₀_2E : 2 * E ≤ m₀ := by rw [hm₀_eq]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hm₀_3 : 3 ≤ m₀ := by
    rw [hm₀_eq]; exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hm₀_K : ⌈K_dom⌉₊ + 1 ≤ m₀ := by
    rw [hm₀_eq]
    exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hm₀_sq : ⌈(K_dom * (2 * ((B + 2 : ℕ) : ℝ)) ^ (B + 1)) ^ 2⌉₊ + 1 ≤ m₀ := by
    rw [hm₀_eq]
    exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hm₀_1 : 1 ≤ m₀ := by omega
  obtain ⟨N, R, w, hN_m₀, hR_ne, hw1, hw_N, hR_deg, hR_norm, hR_eval⟩ :=
    scale_stepping_extract_univariate hind hσ hσE hC₁ hC₂ hc₃ hseq hm₀_start hm₀_2E hm₀_1
  rw [← hK₁_eq] at hw_N hR_deg hR_norm hR_eval
  obtain ⟨S, hS_eq⟩ : ∃ S : ℝ, S = K₁ * (N : ℝ) ^ σ := ⟨_, rfl⟩
  rw [← hS_eq] at hw_N hR_deg hR_norm hR_eval
  have hN_3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm₀_3.trans hN_m₀
  have hN_1 : (1 : ℝ) ≤ (N : ℝ) := by linarith only [hN_3]
  have hS1 : 1 ≤ S := hw1.trans hw_N
  have hlogN_ge1 : 1 ≤ Real.log (N : ℝ) := by
    have he3 : Real.exp 1 ≤ (N : ℝ) := by
      have hlt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      linarith only [hlt, hN_3]
    nth_rw 1 [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) he3
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith only [hlogN_ge1]
  have hlog3S_le : Real.log (3 * S) ≤ C_log * Real.log (N : ℝ) := by
    have h1 : 3 * S ≤ (3 * K₁ + 1) * (N : ℝ) ^ σ := by
      rw [hS_eq]
      have : 0 ≤ (N : ℝ) ^ σ := by positivity
      linarith only [this]
    have h3S_pos : 0 < 3 * S := by linarith only [hS1]
    have hlog : Real.log (3 * S) ≤ Real.log ((3 * K₁ + 1) * (N : ℝ) ^ σ) :=
      Real.log_le_log h3S_pos h1
    have hrhs_eq : Real.log ((3 * K₁ + 1) * (N : ℝ) ^ σ) =
        Real.log (3 * K₁ + 1) + (σ : ℝ) * Real.log (N : ℝ) := by
      rw [Real.log_mul (by linarith only [hK₁_ge1]) (by positivity), Real.log_pow]
    rw [hrhs_eq] at hlog
    have h2 : Real.log (3 * K₁ + 1) ≤ Real.log (3 * K₁ + 1) * Real.log (N : ℝ) := by
      have hpos : 0 ≤ Real.log (3 * K₁ + 1) := Real.log_nonneg (by linarith only [hK₁_ge1])
      exact le_mul_of_one_le_right hpos hlogN_ge1
    rw [hC_log_eq]
    linarith only [hlog, h2]
  have hsylv_exp_le : (2 * S * Real.log (3 * S) +
      (5 + Real.log (max 1 ‖α‖) + Real.log (max 1 ‖β‖)) * S) ≤
      C_sylv * S * Real.log (N : ℝ) := by
    have h1 : 2 * S * Real.log (3 * S) ≤ 2 * S * (C_log * Real.log (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog3S_le (by linarith only [hS1])
    have h2 : (5 + Real.log (max 1 ‖α‖) + Real.log (max 1 ‖β‖)) * S ≤
        (5 + Real.log (max 1 ‖α‖) + Real.log (max 1 ‖β‖)) * S * Real.log (N : ℝ) := by
      have hpos : 0 ≤ (5 + Real.log (max 1 ‖α‖) + Real.log (max 1 ‖β‖)) * S := by positivity
      exact le_mul_of_one_le_right hpos hlogN_ge1
    rw [hC_sylv_eq]
    linarith only [h1, h2]
  have hMlog_le : (2 * S * Real.log (3 * S) + 2 * S + 2) ≤ C_H * S * Real.log (N : ℝ) := by
    have h1 : 2 * S * Real.log (3 * S) ≤ 2 * S * (C_log * Real.log (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog3S_le (by linarith only [hS1])
    have h2 : 2 * S + 2 ≤ 4 * S * Real.log (N : ℝ) := by
      have h3 : 2 * S + 2 ≤ 4 * S := by linarith only [hS1]
      exact h3.trans (le_mul_of_one_le_right (by linarith only [hS1]) hlogN_ge1)
    rw [hC_H_eq]
    linarith only [h1, h2]
  have hR_eval' : ‖Polynomial.aeval α R‖ ≤
      Real.exp ((C_sylv * S * Real.log (N : ℝ) - c_step * (N : ℝ) ^ (E - σ)) * w) := by
    refine hR_eval.trans (Real.exp_le_exp.mpr ?_)
    have hw0 : 0 ≤ w := by linarith only [hw1]
    have h1 := mul_le_mul_of_nonneg_right hsylv_exp_le hw0
    rw [← hc_step_eq]
    linarith only [h1]
  have hdom_N : K_dom * (Real.log (N : ℝ)) ^ (B + 1) ≤ (N : ℝ) := by
    have hK_le_N : K_dom ≤ (N : ℝ) := by
      have h1 : K_dom ≤ (⌈K_dom⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈K_dom⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : ⌈K_dom⌉₊ ≤ N)
      linarith only [h1, h2]
    have hsq_le_N : (K_dom * (2 * ((B + 2 : ℕ) : ℝ)) ^ (B + 1)) ^ 2 ≤ (N : ℝ) := by
      have h1 : (K_dom * (2 * ((B + 2 : ℕ) : ℝ)) ^ (B + 1)) ^ 2 ≤
          (⌈(K_dom * (2 * ((B + 2 : ℕ) : ℝ)) ^ (B + 1)) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈(K_dom * (2 * ((B + 2 : ℕ) : ℝ)) ^ (B + 1)) ^ 2⌉₊ : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (by omega : ⌈(K_dom * (2 * ((B + 2 : ℕ) : ℝ)) ^ (B + 1)) ^ 2⌉₊ ≤ N)
      linarith only [h1, h2]
    exact log_pow_mul_le_self (B + 1) hK_dom_pos.le hN_1 hK_le_N hsq_le_N
  have hEσ_ge : (2 * A + 1) * σ + 1 ≤ E - σ := by
    have h1 : (2 * A + 1) * σ + σ = 2 * (A + 1) * σ := by ring
    omega
  have hpow_Eσ : (N : ℝ) ^ ((2 * A + 1) * σ) * (N : ℝ) ≤ (N : ℝ) ^ (E - σ) := by
    calc (N : ℝ) ^ ((2 * A + 1) * σ) * (N : ℝ)
        = (N : ℝ) ^ ((2 * A + 1) * σ + 1) := by rw [pow_succ]
      _ ≤ (N : ℝ) ^ (E - σ) := pow_le_pow_right₀ hN_1 hEσ_ge
  have hdom_strict : (C_sylv * K₁ + C_tot) * (N : ℝ) ^ ((2 * A + 1) * σ) * (Real.log (N : ℝ)) ^ (B + 1) <
      c_step * (N : ℝ) ^ (E - σ) := by
    have hlog_pos : 0 < (Real.log (N : ℝ)) ^ (B + 1) := pow_pos hlogN_pos (B + 1)
    have hpow_pos : 0 < (N : ℝ) ^ ((2 * A + 1) * σ) := by positivity
    have hK_lt : (C_sylv * K₁ + C_tot) / c_step < K_dom := by rw [hK_dom_eq]; linarith only
    have h1 : ((C_sylv * K₁ + C_tot) * (Real.log (N : ℝ)) ^ (B + 1)) / c_step < (N : ℝ) := by
      have hmul := mul_lt_mul_of_pos_right hK_lt hlog_pos
      rw [div_mul_eq_mul_div] at hmul
      linarith only [hmul, hdom_N]
    have h2 : (C_sylv * K₁ + C_tot) * (Real.log (N : ℝ)) ^ (B + 1) < c_step * (N : ℝ) := by
      have hlt := (div_lt_iff₀ hc_step).mp h1
      linarith only [hlt]
    calc (C_sylv * K₁ + C_tot) * (N : ℝ) ^ ((2 * A + 1) * σ) * (Real.log (N : ℝ)) ^ (B + 1)
        = (N : ℝ) ^ ((2 * A + 1) * σ) * ((C_sylv * K₁ + C_tot) * (Real.log (N : ℝ)) ^ (B + 1)) := by
          ring
      _ < (N : ℝ) ^ ((2 * A + 1) * σ) * (c_step * (N : ℝ)) :=
          mul_lt_mul_of_pos_left h2 hpow_pos
      _ = c_step * ((N : ℝ) ^ ((2 * A + 1) * σ) * (N : ℝ)) := by ring
      _ ≤ c_step * (N : ℝ) ^ (E - σ) := mul_le_mul_of_nonneg_left hpow_Eσ hc_step.le
  have hsylv_lt : C_sylv * S * Real.log (N : ℝ) < c_step * (N : ℝ) ^ (E - σ) := by
    have hσ_le : σ ≤ (2 * A + 1) * σ := Nat.le_mul_of_pos_left σ (by omega)
    have hpow_le : (N : ℝ) ^ σ ≤ (N : ℝ) ^ ((2 * A + 1) * σ) := pow_le_pow_right₀ hN_1 hσ_le
    have hlog_le : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ (B + 1) := by
      calc Real.log (N : ℝ) = (Real.log (N : ℝ)) ^ 1 := (pow_one _).symm
        _ ≤ (Real.log (N : ℝ)) ^ (B + 1) := pow_le_pow_right₀ hlogN_ge1 (by omega)
    have h1 : C_sylv * S * Real.log (N : ℝ) =
        (C_sylv * K₁) * (N : ℝ) ^ σ * Real.log (N : ℝ) := by rw [hS_eq]; ring
    have h2 : (C_sylv * K₁) * (N : ℝ) ^ σ * Real.log (N : ℝ) ≤
        (C_sylv * K₁ + C_tot) * (N : ℝ) ^ ((2 * A + 1) * σ) * (Real.log (N : ℝ)) ^ (B + 1) := by
      have hK_le : C_sylv * K₁ ≤ C_sylv * K₁ + C_tot := by linarith only [hC_tot_pos]
      exact mul_le_mul (mul_le_mul hK_le hpow_le (by positivity) (by positivity))
        hlog_le hlogN_pos.le (by positivity)
    linarith only [h1, h2, hdom_strict]
  have hR_lt1 : ‖Polynomial.aeval α R‖ < 1 := by
    refine hR_eval'.trans_lt ?_
    rw [Real.exp_lt_one_iff]
    have hsub_neg : C_sylv * S * Real.log (N : ℝ) - c_step * (N : ℝ) ^ (E - σ) < 0 := by
      linarith only [hsylv_lt]
    exact mul_neg_of_neg_of_pos hsub_neg (by linarith only [hw1])
  have hR_deg1 : 1 ≤ R.natDegree := one_le_natDegree_of_norm_aeval_lt_one hR_ne hR_lt1
  have hR_ev_ne : Polynomial.aeval α R ≠ 0 :=
    PiTower.PiTowerTrdegTwo.aeval_ne_zero_of_transcendental hα hR_ne
  have hR_ev_pos : 0 < ‖Polynomial.aeval α R‖ := norm_pos_iff.mpr hR_ev_ne
  have hlogR_upper : Real.log ‖Polynomial.aeval α R‖ ≤
      (C_sylv * S * Real.log (N : ℝ) - c_step * (N : ℝ) ^ (E - σ)) * w := by
    simpa [Real.log_exp] using Real.log_le_log hR_ev_pos hR_eval'
  have hmeas_R := hC_meas R hR_ne hR_deg1
  obtain ⟨d, hd_eq⟩ : ∃ d : ℝ, d = (R.natDegree : ℝ) := ⟨_, rfl⟩
  obtain ⟨H, hH_eq⟩ : ∃ H : ℝ, H = (polyNorm R : ℝ) := ⟨_, rfl⟩
  have hd_ge1 : (1 : ℝ) ≤ d := by rw [hd_eq]; exact_mod_cast hR_deg1
  have hH_ge1 : (1 : ℝ) ≤ H := by rw [hH_eq]; exact_mod_cast one_le_polyNorm_of_ne_zero hR_ne
  have hlogH2_nonneg : 0 ≤ Real.log (H + 2) := Real.log_nonneg (by linarith only [hH_ge1])
  have hlogH2_le : Real.log (H + 2) ≤ C_H * S * Real.log (N : ℝ) * w := by
    have h1 : Real.log (H + 2) ≤ (2 * S * Real.log (3 * S) + 2 * S + 2) * w := by
      rw [hH_eq]
      simpa [Real.log_exp] using Real.log_le_log (by positivity) hR_norm
    exact h1.trans (mul_le_mul_of_nonneg_right hMlog_le (by linarith only [hw1]))
  have hd_le_Sw : d ≤ S * w := by rw [hd_eq]; exact hR_deg
  have hsum_le : Real.log (H + 2) + d ≤ 2 * C_H * S * Real.log (N : ℝ) * w := by
    have hd_le_CH : d ≤ C_H * S * Real.log (N : ℝ) * w := by
      have h1 : 1 ≤ C_H := by rw [hC_H_eq]; linarith only [hC_log_ge1]
      calc d ≤ S * w := hd_le_Sw
        _ = 1 * S * 1 * w := by ring
        _ ≤ C_H * S * Real.log (N : ℝ) * w := by
            have hS0 : 0 ≤ S := by linarith only [hS1]
            have hw0 : 0 ≤ w := by linarith only [hw1]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_right h1 hS0) hlogN_ge1 zero_le_one (by positivity))
              hw0
    linarith only [hlogH2_le, hd_le_CH]
  have hdA_sum_le : d ^ A * (Real.log (H + 2) + d) ≤
      2 * C_H * K₁ ^ (2 * A + 1) * (N : ℝ) ^ ((2 * A + 1) * σ) * Real.log (N : ℝ) * w := by
    have h1 : d ^ A ≤ (S * w) ^ A := pow_le_pow_left₀ (by linarith only [hd_ge1]) hd_le_Sw A
    have h2 : (S * w) ^ A = S ^ A * w ^ A := mul_pow S w A
    have hwA : w ^ A ≤ S ^ A := pow_le_pow_left₀ (by linarith only [hw1]) hw_N A
    have h3 : d ^ A ≤ S ^ (2 * A) := by
      calc d ^ A ≤ S ^ A * w ^ A := h1.trans_eq h2
        _ ≤ S ^ A * S ^ A := mul_le_mul_of_nonneg_left hwA (by positivity)
        _ = S ^ (2 * A) := by rw [← pow_add]; congr 1; ring
    have h4 : d ^ A * (Real.log (H + 2) + d) ≤
        S ^ (2 * A) * (2 * C_H * S * Real.log (N : ℝ) * w) :=
      mul_le_mul h3 hsum_le (by linarith only [hlogH2_nonneg, hd_ge1]) (by positivity)
    have hS_pow : S ^ (2 * A + 1) = K₁ ^ (2 * A + 1) * (N : ℝ) ^ ((2 * A + 1) * σ) := by
      rw [hS_eq, mul_pow, ← pow_mul]
      congr 1
      ring_nf
    calc d ^ A * (Real.log (H + 2) + d)
        ≤ S ^ (2 * A) * (2 * C_H * S * Real.log (N : ℝ) * w) := h4
      _ = 2 * C_H * S ^ (2 * A + 1) * Real.log (N : ℝ) * w := by rw [pow_succ]; ring
      _ = 2 * C_H * K₁ ^ (2 * A + 1) * (N : ℝ) ^ ((2 * A + 1) * σ) * Real.log (N : ℝ) * w := by
          rw [hS_pow]; ring
  have hlogN_le_S : Real.log (N : ℝ) ≤ (N : ℝ) ^ σ := by
    have hadd := Real.add_one_le_exp (Real.log (N : ℝ))
    rw [Real.exp_log (by linarith only [hN_1])] at hadd
    have h1 : Real.log (N : ℝ) ≤ (N : ℝ) := by linarith only [hadd]
    have h2 : (N : ℝ) ≤ (N : ℝ) ^ σ := by
      calc (N : ℝ) = (N : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (N : ℝ) ^ σ := pow_le_pow_right₀ hN_1 hσ
    exact h1.trans h2
  have hlog_inner_le : Real.log (d * Real.log (H + 2) + 100) ≤ C_B * Real.log (N : ℝ) := by
    have hlogH2_S3 : Real.log (H + 2) ≤ C_H * S ^ 3 := by
      calc Real.log (H + 2) ≤ C_H * S * Real.log (N : ℝ) * w := hlogH2_le
        _ ≤ C_H * S * (N : ℝ) ^ σ * S := by gcongr
        _ ≤ C_H * S * S * S := by
            have hN_S : (N : ℝ) ^ σ ≤ S := by
              rw [hS_eq]; exact le_mul_of_one_le_left (by positivity) hK₁_ge1
            gcongr
        _ = C_H * S ^ 3 := by ring
    have hinner_le : d * Real.log (H + 2) + 100 ≤ (C_H + 100) * S ^ 5 := by
      have hd_S2 : d ≤ S ^ 2 := by
        calc d ≤ S * w := hd_le_Sw
          _ ≤ S * S := mul_le_mul_of_nonneg_left hw_N (by linarith only [hS1])
          _ = S ^ 2 := by ring
      have h100 : (100 : ℝ) ≤ 100 * S ^ 5 := le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hS1)
      have hmul : d * Real.log (H + 2) ≤ S ^ 2 * (C_H * S ^ 3) :=
        mul_le_mul hd_S2 hlogH2_S3 hlogH2_nonneg (by positivity)
      calc d * Real.log (H + 2) + 100
          ≤ C_H * S ^ 5 + 100 * S ^ 5 := by linarith only [hmul, h100]
        _ = (C_H + 100) * S ^ 5 := by ring
    have hS5 : S ^ 5 = K₁ ^ 5 * (N : ℝ) ^ (5 * σ) := by
      rw [hS_eq, mul_pow, ← pow_mul, mul_comm σ 5]
    have hlog : Real.log (d * Real.log (H + 2) + 100) ≤ Real.log ((C_H + 100) * S ^ 5) :=
      Real.log_le_log (by positivity) hinner_le
    rw [hS5, ← mul_assoc, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
    have hmax0 : Real.log ((C_H + 100) * K₁ ^ 5) ≤
        max 0 (Real.log ((C_H + 100) * K₁ ^ 5)) * Real.log (N : ℝ) :=
      (le_max_right _ _).trans (le_mul_of_one_le_right (le_max_left _ _) hlogN_ge1)
    rw [hC_B_eq]
    push_cast at hlog
    linarith only [hlog, hmax0]
  have hlogB_le : (Real.log (d * Real.log (H + 2) + 100)) ^ B ≤ C_B ^ B * (Real.log (N : ℝ)) ^ B := by
    have hlog_nonneg : 0 ≤ Real.log (d * Real.log (H + 2) + 100) := by
      refine Real.log_nonneg ?_
      have : 0 ≤ d * Real.log (H + 2) := mul_nonneg (by linarith only [hd_ge1]) hlogH2_nonneg
      linarith only [this]
    calc (Real.log (d * Real.log (H + 2) + 100)) ^ B
        ≤ (C_B * Real.log (N : ℝ)) ^ B := pow_le_pow_left₀ hlog_nonneg hlog_inner_le B
      _ = C_B ^ B * (Real.log (N : ℝ)) ^ B := mul_pow _ _ B
  have hlower_bound : -C_tot * (N : ℝ) ^ ((2 * A + 1) * σ) * (Real.log (N : ℝ)) ^ (B + 1) * w ≤
      Real.log ‖Polynomial.aeval α R‖ := by
    have hprod_le : C_meas * d ^ A * (Real.log (d * Real.log (H + 2) + 100)) ^ B * (Real.log (H + 2) + d) ≤
        C_tot * (N : ℝ) ^ ((2 * A + 1) * σ) * (Real.log (N : ℝ)) ^ (B + 1) * w := by
      have h1 : C_meas * d ^ A * (Real.log (d * Real.log (H + 2) + 100)) ^ B * (Real.log (H + 2) + d) =
          C_meas * (Real.log (d * Real.log (H + 2) + 100)) ^ B * (d ^ A * (Real.log (H + 2) + d)) := by
        ring
      have h2 : C_meas * (Real.log (d * Real.log (H + 2) + 100)) ^ B * (d ^ A * (Real.log (H + 2) + d)) ≤
          C_meas * (C_B ^ B * (Real.log (N : ℝ)) ^ B) *
            (2 * C_H * K₁ ^ (2 * A + 1) * (N : ℝ) ^ ((2 * A + 1) * σ) * Real.log (N : ℝ) * w) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hlogB_le hC_meas_pos.le) hdA_sum_le
          (mul_nonneg (by positivity) (by linarith only [hlogH2_nonneg, hd_ge1])) (by positivity)
      have h3 : C_meas * (C_B ^ B * (Real.log (N : ℝ)) ^ B) *
            (2 * C_H * K₁ ^ (2 * A + 1) * (N : ℝ) ^ ((2 * A + 1) * σ) * Real.log (N : ℝ) * w) =
          C_tot * (N : ℝ) ^ ((2 * A + 1) * σ) * (Real.log (N : ℝ)) ^ (B + 1) * w := by
        rw [hC_tot_eq, pow_succ]
        ring
      exact (h1 ▸ h2).trans_eq h3
    change -C_meas * (R.natDegree : ℝ) ^ A *
        (Real.log ((R.natDegree : ℝ) * Real.log ((polyNorm R : ℝ) + 2) + 100)) ^ B *
        (Real.log ((polyNorm R : ℝ) + 2) + (R.natDegree : ℝ)) ≤
      Real.log ‖Polynomial.aeval α R‖ at hmeas_R
    rw [← hd_eq, ← hH_eq] at hmeas_R
    linarith only [hprod_le, hmeas_R]
  have hcomb : (c_step * (N : ℝ) ^ (E - σ) - C_sylv * S * Real.log (N : ℝ)) * w ≤
      C_tot * (N : ℝ) ^ ((2 * A + 1) * σ) * (Real.log (N : ℝ)) ^ (B + 1) * w := by
    linarith only [hlogR_upper, hlower_bound]
  have hw_pos : 0 < w := by linarith only [hw1]
  have hdiv_w : c_step * (N : ℝ) ^ (E - σ) - C_sylv * S * Real.log (N : ℝ) ≤
      C_tot * (N : ℝ) ^ ((2 * A + 1) * σ) * (Real.log (N : ℝ)) ^ (B + 1) := by
    by_contra hlt
    have hgt : C_tot * (N : ℝ) ^ ((2 * A + 1) * σ) * (Real.log (N : ℝ)) ^ (B + 1) <
        c_step * (N : ℝ) ^ (E - σ) - C_sylv * S * Real.log (N : ℝ) := not_le.mp hlt
    have hmul := mul_lt_mul_of_pos_right hgt hw_pos
    linarith only [hmul, hcomb]
  have hσ_le : σ ≤ (2 * A + 1) * σ := Nat.le_mul_of_pos_left σ (by omega)
  have hpow_le : (N : ℝ) ^ σ ≤ (N : ℝ) ^ ((2 * A + 1) * σ) := pow_le_pow_right₀ hN_1 hσ_le
  have hlog_le : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ (B + 1) := by
    calc Real.log (N : ℝ) = (Real.log (N : ℝ)) ^ 1 := (pow_one _).symm
      _ ≤ (Real.log (N : ℝ)) ^ (B + 1) := pow_le_pow_right₀ hlogN_ge1 (by omega)
  have hsylv_le : C_sylv * S * Real.log (N : ℝ) ≤
      (C_sylv * K₁) * (N : ℝ) ^ ((2 * A + 1) * σ) * (Real.log (N : ℝ)) ^ (B + 1) := by
    have heq : C_sylv * S * Real.log (N : ℝ) = (C_sylv * K₁) * (N : ℝ) ^ σ * Real.log (N : ℝ) := by
      rw [hS_eq]; ring
    rw [heq]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hlog_le
      hlogN_pos.le (by positivity)
  linarith only [hdiv_w, hsylv_le, hdom_strict]

/-- Natural-number degree constant variant of `scale_stepping_false_of_poly_measure`. -/
theorem scale_stepping_false_of_poly_measure_nat
    {α β : ℂ} (hind : AlgebraicIndependent ℚ ![α, β])
    {A B σ E : ℕ} (hmeas : HasPolyTranscendenceMeasure α A B)
    (hσ : 1 ≤ σ) (hE : 2 * (A + 1) * σ < E)
    {C₁ : ℕ} {C₂ c₃ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hc₃ : 0 < c₃) (M_start : ℕ)
    (hseq : ∀ m : ℕ, M_start ≤ m →
      ∃ P : Polynomial (Polynomial ℤ), P ≠ 0 ∧
        degX P ≤ C₁ * m ^ σ ∧
        degY P ≤ C₁ * m ^ σ ∧
        Real.log (bivarNorm P : ℝ) ≤ C₂ * (m : ℝ) ^ σ ∧
        ‖bivarEval α β P‖ ≤ Real.exp (-c₃ * (m : ℝ) ^ E)) :
    False := by
  refine scale_stepping_false_of_poly_measure hind hmeas hσ hE
    (by exact_mod_cast hC₁ : (0 : ℝ) < (C₁ : ℝ)) hC₂ hc₃ M_start fun m hm => ?_
  obtain ⟨P, hPne, hdx, hdy, hlog, heval⟩ := hseq m hm
  refine ⟨P, hPne, ?_, ?_, hlog, heval⟩
  · exact_mod_cast hdx
  · exact_mod_cast hdy

/-- Exponential-measure variant of `scale_stepping_false_of_poly_measure`. -/
theorem scale_stepping_false_of_poly_measure_exp
    {α β : ℂ} (hind : AlgebraicIndependent ℚ ![α, β])
    {A B σ E : ℕ} (hmeas : HasPolyTranscendenceMeasureExp α A B)
    (hσ : 1 ≤ σ) (hE : 2 * (A + 1) * σ < E)
    {C₁ C₂ c₃ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hc₃ : 0 < c₃) (M_start : ℕ)
    (hseq : ∀ m : ℕ, M_start ≤ m →
      ∃ P : Polynomial (Polynomial ℤ), P ≠ 0 ∧
        (degX P : ℝ) ≤ C₁ * (m : ℝ) ^ σ ∧
        (degY P : ℝ) ≤ C₁ * (m : ℝ) ^ σ ∧
        Real.log (bivarNorm P : ℝ) ≤ C₂ * (m : ℝ) ^ σ ∧
        ‖bivarEval α β P‖ ≤ Real.exp (-c₃ * (m : ℝ) ^ E)) :
    False :=
  scale_stepping_false_of_poly_measure hind
    (hasPolyTranscendenceMeasureExp_iff_transcendental_and_measure.mp hmeas).2
    hσ hE hC₁ hC₂ hc₃ M_start hseq

end ScaleStepping

/-! ## Part 3: Subfield `3 ≤ Algebra.trdeg ℚ K` Elimination Wrapper -/

section TrdegThreeBridge

/-- If `K : IntermediateField ℚ ℂ` contains a transcendental `α` and satisfies `2 ≤ Algebra.trdeg ℚ K`,
then either `3 ≤ Algebra.trdeg ℚ K` or there exists `β ∈ K` with `AlgebraicIndependent ℚ ![α, β]`
such that every element of `K` is algebraic over `ℚ(α, β)`. -/
theorem three_le_trdeg_or_exists_algIndep_bivar_basis
    (K : IntermediateField ℚ ℂ) {α : ℂ} (hαK : α ∈ K) (hα : Transcendental ℚ α)
    (htr2 : (2 : Cardinal) ≤ Algebra.trdeg ℚ K) :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ K ∨
      ∃ β ∈ K, AlgebraicIndependent ℚ ![α, β] ∧
        ∀ z ∈ K, IsAlgebraic (IntermediateField.adjoin ℚ ({α, β} : Set ℂ)) z := by
  by_cases htr3 : (3 : Cardinal) ≤ Algebra.trdeg ℚ K
  · exact Or.inl htr3
  right
  let αK : K := ⟨α, hαK⟩
  have hαK_tr : Transcendental ℚ αK := by
    intro ⟨p, hp_ne, hp_eval⟩
    apply hα
    refine ⟨p, hp_ne, ?_⟩
    have hmap := Polynomial.aeval_algHom_apply K.val αK p
    simpa [αK, hp_eval] using hmap
  have hα_ind : AlgebraicIndepOn ℚ id ({αK} : Set K) :=
    algebraicIndependent_unique_type_iff.mpr hαK_tr
  obtain ⟨t, ht_sub, ht_basis⟩ := exists_isTranscendenceBasis_superset hα_ind
  have ht_card : #t = Algebra.trdeg ℚ K := ht_basis.cardinalMk_eq_trdeg
  have hαt : αK ∈ t := ht_sub (Set.mem_singleton αK)
  have hnot_sub : ¬ t ⊆ ({αK} : Set K) := by
    intro hsub
    have hle1 : #t ≤ #({αK} : Set K) := Cardinal.mk_le_mk_of_subset hsub
    rw [Cardinal.mk_singleton, ht_card] at hle1
    have : (2 : Cardinal) ≤ 1 := htr2.trans hle1
    norm_num at this
  obtain ⟨βK, hβt, hβα_mem⟩ := Set.not_subset.mp hnot_sub
  have hβα : βK ≠ αK := by simpa [Set.mem_singleton_iff] using hβα_mem
  have ht_eq : t = {αK, βK} := by
    apply Set.Subset.antisymm
    · intro γK hγt
      by_contra hnot
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
      let f : Fin 3 → t := ![⟨αK, hαt⟩, ⟨βK, hβt⟩, ⟨γK, hγt⟩]
      have hf_inj : Function.Injective f := by
        intro i j hij
        have hij' := congrArg Subtype.val hij
        fin_cases i <;> fin_cases j <;> dsimp [f] at hij'
        · rfl
        · exact absurd hij'.symm hβα
        · exact absurd hij'.symm hnot.1
        · exact absurd hij' hβα
        · rfl
        · exact absurd hij'.symm hnot.2
        · exact absurd hij' hnot.1
        · exact absurd hij' hnot.2
        · rfl
      have h3 : (3 : Cardinal) ≤ #t := by
        simpa using Cardinal.mk_le_of_injective hf_inj
      rw [ht_card] at h3
      exact htr3 h3
    · intro x hx
      rcases hx with rfl | rfl
      · exact hαt
      · exact hβt
  let β : ℂ := βK.1
  have hβK_mem : β ∈ K := βK.2
  have hindK : AlgebraicIndependent ℚ ![αK, βK] := by
    let g : Fin 2 → t := ![⟨αK, hαt⟩, ⟨βK, hβt⟩]
    have hg_inj : Function.Injective g := by
      intro i j hij
      have hij' := congrArg Subtype.val hij
      fin_cases i <;> fin_cases j <;> dsimp [g] at hij'
      · rfl
      · exact absurd hij' hβα.symm
      · exact absurd hij' hβα
      · rfl
    have hcomp := ht_basis.1.comp g hg_inj
    convert hcomp using 1
    funext i
    fin_cases i <;> rfl
  have hind : AlgebraicIndependent ℚ ![α, β] := by
    rw [← AlgHom.algebraicIndependent_iff K.val Subtype.val_injective] at hindK
    convert hindK using 1
    funext i
    fin_cases i <;> rfl
  refine ⟨β, hβK_mem, hind, fun z hzK => ?_⟩
  let L_K : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range ((↑) : t → K))
  let L_C : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({α, β} : Set ℂ)
  have halg_K : Algebra.IsAlgebraic L_K K := ht_basis.isAlgebraic_field
  have hsub_LC : L_K ≤ L_C.comap K.val := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨x, rfl⟩
    have hx : (x : K) ∈ ({αK, βK} : Set K) := ht_eq ▸ x.2
    rcases hx with hxa | hxb
    · change (x.1 : ℂ) ∈ L_C
      rw [hxa]
      exact IntermediateField.subset_adjoin ℚ _ (by simp [αK])
    · change (x.1 : ℂ) ∈ L_C
      rw [hxb]
      exact IntermediateField.subset_adjoin ℚ _ (by simp [β])
  let φ : L_K →+* L_C :=
    { toFun := fun u => ⟨K.val u.1, hsub_LC u.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  obtain ⟨p, hp_ne, hp_eval⟩ := halg_K.isAlgebraic ⟨z, hzK⟩
  refine ⟨p.map φ, Polynomial.map_ne_zero hp_ne, ?_⟩
  have hhom : (algebraMap L_C ℂ).comp φ = K.val.toRingHom.comp (algebraMap L_K K) := by
    ext u
    rfl
  have hcomp : Polynomial.aeval z (p.map φ) = K.val (Polynomial.aeval (⟨z, hzK⟩ : K) p) := by
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map, hhom]
    exact (Polynomial.hom_eval₂ p (algebraMap L_K K) K.val.toRingHom ⟨z, hzK⟩).symm
  rw [hcomp, hp_eval, map_zero]

/-- **Main `trdeg ≥ 3` Elimination Theorem (Log Measure Form):**
if `K : IntermediateField ℚ ℂ` contains a transcendental `α` satisfying
`HasPolyTranscendenceMeasure α A B`, satisfies `2 ≤ Algebra.trdeg ℚ K`, and admits a
bivariate `P_m` auxiliary sequence (with `1 ≤ σ` and `2 * (A + 1) * σ < E`) whenever `β ∈ K`
is algebraically independent of `α` and `K` is algebraic over `ℚ(α, β)`, then
`3 ≤ Algebra.trdeg ℚ K`. -/
theorem three_le_trdeg_of_poly_measure_and_bivar_engine
    (K : IntermediateField ℚ ℂ) {α : ℂ} (hαK : α ∈ K) (hα : Transcendental ℚ α)
    (htr2 : (2 : Cardinal) ≤ Algebra.trdeg ℚ K)
    {A B σ E : ℕ} (hmeas : HasPolyTranscendenceMeasure α A B)
    (hσ : 1 ≤ σ) (hE : 2 * (A + 1) * σ < E)
    (hbivar : ∀ β ∈ K, AlgebraicIndependent ℚ ![α, β] →
      (∀ z ∈ K, IsAlgebraic (IntermediateField.adjoin ℚ ({α, β} : Set ℂ)) z) →
      ∃ (C₁ C₂ c₃ : ℝ) (M_start : ℕ),
        0 < C₁ ∧ 0 < C₂ ∧ 0 < c₃ ∧
        ∀ m : ℕ, M_start ≤ m →
          ∃ P : Polynomial (Polynomial ℤ), P ≠ 0 ∧
            (degX P : ℝ) ≤ C₁ * (m : ℝ) ^ σ ∧
            (degY P : ℝ) ≤ C₁ * (m : ℝ) ^ σ ∧
            Real.log (bivarNorm P : ℝ) ≤ C₂ * (m : ℝ) ^ σ ∧
            ‖bivarEval α β P‖ ≤ Real.exp (-c₃ * (m : ℝ) ^ E)) :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ K := by
  rcases three_le_trdeg_or_exists_algIndep_bivar_basis K hαK hα htr2 with htr3 | ⟨β, hβK, hind, halg⟩
  · exact htr3
  · exfalso
    obtain ⟨C₁, C₂, c₃, M_start, hC₁, hC₂, hc₃, hseq⟩ := hbivar β hβK hind halg
    exact scale_stepping_false_of_poly_measure hind hmeas hσ hE hC₁ hC₂ hc₃ M_start hseq

/-- **Main `trdeg ≥ 3` Elimination Theorem (Exponential Measure Form):**
same as `three_le_trdeg_of_poly_measure_and_bivar_engine`, deriving `Transcendental ℚ α`
automatically from `HasPolyTranscendenceMeasureExp α A B`. -/
theorem three_le_trdeg_of_poly_measure_exp_and_bivar_engine
    (K : IntermediateField ℚ ℂ) {α : ℂ} (hαK : α ∈ K)
    (htr2 : (2 : Cardinal) ≤ Algebra.trdeg ℚ K)
    {A B σ E : ℕ} (hmeas : HasPolyTranscendenceMeasureExp α A B)
    (hσ : 1 ≤ σ) (hE : 2 * (A + 1) * σ < E)
    (hbivar : ∀ β ∈ K, AlgebraicIndependent ℚ ![α, β] →
      (∀ z ∈ K, IsAlgebraic (IntermediateField.adjoin ℚ ({α, β} : Set ℂ)) z) →
      ∃ (C₁ C₂ c₃ : ℝ) (M_start : ℕ),
        0 < C₁ ∧ 0 < C₂ ∧ 0 < c₃ ∧
        ∀ m : ℕ, M_start ≤ m →
          ∃ P : Polynomial (Polynomial ℤ), P ≠ 0 ∧
            (degX P : ℝ) ≤ C₁ * (m : ℝ) ^ σ ∧
            (degY P : ℝ) ≤ C₁ * (m : ℝ) ^ σ ∧
            Real.log (bivarNorm P : ℝ) ≤ C₂ * (m : ℝ) ^ σ ∧
            ‖bivarEval α β P‖ ≤ Real.exp (-c₃ * (m : ℝ) ^ E)) :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ K :=
  three_le_trdeg_of_poly_measure_and_bivar_engine K hαK
    (transcendental_of_hasPolyTranscendenceMeasureExp hmeas) htr2
    (hasPolyTranscendenceMeasureExp_iff_transcendental_and_measure.mp hmeas).2
    hσ hE hbivar

/-- **Direct `α = Complex.exp 1` `trdeg ≥ 3` Elimination Wrapper:**
combines `HasPolyTranscendenceMeasure (Complex.exp 1) A B` (such as `W10-A1`'s
`elementary_e_transcendence_measure` with `A = 5, B = 4`) and a `25 × 24` (or general `2(A+1)σ < E`)
bivariate engine directly into `3 ≤ Algebra.trdeg ℚ K`. -/
theorem three_le_trdeg_of_exp_one_measure_and_bivar_engine
    (K : IntermediateField ℚ ℂ) (heK : Complex.exp 1 ∈ K)
    (htr2 : (2 : Cardinal) ≤ Algebra.trdeg ℚ K)
    {A B σ E : ℕ} (hmeas : HasPolyTranscendenceMeasure (Complex.exp 1) A B)
    (hσ : 1 ≤ σ) (hE : 2 * (A + 1) * σ < E)
    (hbivar : ∀ β ∈ K, AlgebraicIndependent ℚ ![Complex.exp 1, β] →
      (∀ z ∈ K, IsAlgebraic (IntermediateField.adjoin ℚ ({Complex.exp 1, β} : Set ℂ)) z) →
      ∃ (C₁ : ℕ) (C₂ c₃ : ℝ) (M_start : ℕ),
        0 < C₁ ∧ 0 < C₂ ∧ 0 < c₃ ∧
        ∀ m : ℕ, M_start ≤ m →
          ∃ P : Polynomial (Polynomial ℤ), P ≠ 0 ∧
            degX P ≤ C₁ * m ^ σ ∧
            degY P ≤ C₁ * m ^ σ ∧
            Real.log (bivarNorm P : ℝ) ≤ C₂ * (m : ℝ) ^ σ ∧
            ‖bivarEval (Complex.exp 1) β P‖ ≤ Real.exp (-c₃ * (m : ℝ) ^ E)) :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ K := by
  have he : Transcendental ℚ (Complex.exp 1) :=
    PiTower.transcendental_exp_of_isAlgebraic_ne_zero isAlgebraic_one one_ne_zero
  refine three_le_trdeg_of_poly_measure_and_bivar_engine K heK he htr2 hmeas hσ hE fun β hβ hind halg => ?_
  obtain ⟨C₁, C₂, c₃, M_start, hC₁, hC₂, hc₃, hseq⟩ := hbivar β hβ hind halg
  refine ⟨(C₁ : ℝ), C₂, c₃, M_start, by exact_mod_cast hC₁, hC₂, hc₃, fun m hm => ?_⟩
  obtain ⟨P, hPne, hdx, hdy, hlog, heval⟩ := hseq m hm
  exact ⟨P, hPne, by exact_mod_cast hdx, by exact_mod_cast hdy, hlog, heval⟩

end TrdegThreeBridge

/-! ## Part 4: O3 Controls & Exponent Margins -/

section O3Controls

/-- **O3 Control 1:** Any algebraic number such as `α = 2` fails `HasPolyTranscendenceMeasureExp 2 A B`
(witnessed by `R = X - 2 : Polynomial ℤ`). -/
theorem o3_not_hasPolyTranscendenceMeasureExp_two (A B : ℕ) :
    ¬ HasPolyTranscendenceMeasureExp (2 : ℂ) A B := by
  intro hexp
  have halg : IsAlgebraic ℚ (2 : ℂ) := by
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (2 : ℚ))
  exact transcendental_of_hasPolyTranscendenceMeasureExp hexp halg

/-- **O3 Control 2 (Why `HasPolyTranscendenceMeasureExp` or `Transcendental ℚ α` is needed for
unconditional O3 rejection):** in Lean's `Real.log`, `Real.log 0 = 0`, so the bare `Real.log`
predicate `HasPolyTranscendenceMeasure (2 : ℂ) A B` actually holds for `α = 2` with `C = 1`. -/
theorem o3_hasPolyTranscendenceMeasure_two_due_to_log_zero (A B : ℕ) :
    HasPolyTranscendenceMeasure (2 : ℂ) A B := by
  have hev_int : ∀ Q : Polynomial ℤ, Polynomial.aeval (2 : ℂ) Q = ((Q.eval 2 : ℤ) : ℂ) := by
    intro Q
    rw [Polynomial.aeval_def]
    induction Q using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.eval₂_add, Polynomial.eval_add, Int.cast_add]
      rw [hp, hq]
    | monomial n a =>
      simp [Polynomial.eval_monomial]
  refine ⟨1, one_pos, fun R hR_ne hdeg => ?_⟩
  dsimp only
  obtain ⟨d, hd_eq⟩ : ∃ d : ℝ, d = (R.natDegree : ℝ) := ⟨_, rfl⟩
  obtain ⟨H, hH_eq⟩ : ∃ H : ℝ, H = (polyNorm R : ℝ) := ⟨_, rfl⟩
  have hd1 : (1 : ℝ) ≤ d := by rw [hd_eq]; exact_mod_cast hdeg
  have hH1 : (1 : ℝ) ≤ H := by rw [hH_eq]; exact_mod_cast one_le_polyNorm_of_ne_zero hR_ne
  have hlogH2 : 1 ≤ Real.log (H + 2) := by
    have h1 : Real.exp 1 ≤ H + 2 := by
      have hlt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      linarith only [hlt, hH1]
    nth_rw 1 [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) h1
  have hlog_in : 0 ≤ Real.log (d * Real.log (H + 2) + 100) := by
    refine Real.log_nonneg ?_
    have : 0 ≤ d * Real.log (H + 2) := mul_nonneg (by linarith only [hd1]) (by linarith only [hlogH2])
    linarith only [this]
  have hlhs : -1 * d ^ A * (Real.log (d * Real.log (H + 2) + 100)) ^ B * (Real.log (H + 2) + d) ≤ 0 := by
    have hpos : 0 ≤ 1 * d ^ A * (Real.log (d * Real.log (H + 2) + 100)) ^ B * (Real.log (H + 2) + d) :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_one (pow_nonneg (by linarith only [hd1]) A))
        (pow_nonneg hlog_in B)) (by linarith only [hlogH2, hd1])
    linarith only [hpos]
  have hrhs : 0 ≤ Real.log ‖Polynomial.aeval (2 : ℂ) R‖ := by
    rw [hev_int R, Complex.norm_intCast]
    by_cases h0 : R.eval 2 = 0
    · simp [h0]
    · refine Real.log_nonneg ?_
      exact_mod_cast Int.one_le_abs h0
  rw [← hd_eq, ← hH_eq]
  exact hlhs.trans hrhs

/-- **O3 Control 3:** Verify that the sharp exponent margin `2 * (A + 1) * σ < E` holds for
`(5, 49, 600)`, `(3, 33, 272)`, and `(2, 25, 156)`, and fails for the `9 × 8` gap `(5, 17, 72)`. -/
theorem o3_exponent_condition_tight :
    2 * (5 + 1) * 49 < 600 ∧
    2 * (3 + 1) * 33 < 272 ∧
    2 * (2 + 1) * 25 < 156 ∧
    ¬ (2 * (5 + 1) * 17 < 72) := by
  omega

end O3Controls

end

end PiTower.Staging.W10A3ScaleSteppingTrdeg3
