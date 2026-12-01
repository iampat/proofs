import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import PiTower.Verified.AsymmetricGelfondAndBarrierLw
import PiTower.Verified.GeometricGridGelfondQuartic
import PiTower.Verified.HermiteLindemann
import PiTower.Verified.PiTowerTrdegTwo
import PiTower.Verified.PiTranscendental
import PiTower.Verified.Round8GelfondCubicBoundary
import PiTower.Verified.SiegelAndSubharmonicBounds
import PiTower.Verified.SylvesterResultantAndGelfond
import PiTower.Verified.TijdemanZeroEstimate

/-
# Brownawell-Waldschmidt `2 x 2` Multiplicity Engine (`exp (exp 1)` or `exp (exp 1 ^ 2)`)

Formalization of:
1. Four-element transcendence disjunctions for `exp (exp 1 ^ (k + 1))` and
   `Real.pi ^ (Real.pi ^ (k + 1))` (`k : Fin 4`) via `Round8GelfondCubicBoundary.ga_gm3_trdeg_two_three_three`.
2. Brownawell-Waldschmidt (1973) `2 x 2` multiplicity engine at `theta = exp 1` over
   `K = Q(exp(e), exp(e^2))`, using degree-0 multiplication tables over `Z` and asymmetric
   Gel'fond closure to prove `Transcendental Q (Real.exp (Real.exp 1))` or
   `Transcendental Q (Real.exp (Real.exp 1 ^ 2))`.
3. O3 controls for algebraic base specialization (`theta = 2`, `lambda = log 2`) and degree blowup
   without the degree-0 algebraic-row property.
-/

namespace PiTower.Staging.W16A1BrownawellWaldschmidtExpExp

open scoped Polynomial
open Filter IntermediateField Polynomial
open PiTower.PiTowerTrdegTwo
open PiTower.SylvesterResultantAndGelfond
open PiTower.AsymmetricGelfondAndBarrierLw

/- ## Section 1: Four-Element Tower Disjunctions -/

private theorem isAlgebraic_ofReal {r : ℝ} (hr : IsAlgebraic ℚ r) : IsAlgebraic ℚ (r : ℂ) := by
  by_contra h
  exact (transcendental_algebraMap_iff (R := ℚ) (S := ℝ) (A := ℂ)
    (algebraMap ℝ ℂ).injective).mp h hr

/-- At least one of `exp(e), exp(e^2), exp(e^3), exp(e^4)` is transcendental over `ℚ`. -/
theorem exists_fin4_transcendental_exp_exp_pow :
    ∃ k : Fin 4, Transcendental ℚ (Real.exp (Real.exp 1 ^ ((k : ℕ) + 1))) := by
  by_contra h
  push Not at h
  have hθ : Transcendental ℚ (Complex.exp 1) :=
    PiTower.GeometricGridGelfondQuartic.transcendental_exp_one_complex
  let x : Fin 3 → ℂ := fun i => Complex.exp 1 ^ (i : ℕ)
  have hx : LinearIndependent ℚ x := linearIndependent_pow_of_transcendental hθ 3
  refine PiTower.Round8GelfondCubicBoundary.ga_gm3_trdeg_two_three_three hx hx (Complex.exp 1)
    ⟨fun i => (PiTower.GeometricGridGelfondQuartic.isAlgebraic_adjoin_simple_gen
        (Complex.exp 1)).pow (i : ℕ), fun i j => ?_⟩
  rw [show x i * x j = Complex.exp 1 ^ ((i : ℕ) + (j : ℕ)) by simp [x, pow_add]]
  rcases Nat.eq_zero_or_pos ((i : ℕ) + (j : ℕ)) with h0 | hpos
  · rw [h0, pow_zero]
    exact PiTower.GeometricGridGelfondQuartic.isAlgebraic_adjoin_simple_gen (Complex.exp 1)
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hlt : k < 4 := by have hi := i.isLt; have hj := j.isLt; omega
    have hcast : Complex.exp (Complex.exp 1 ^ (k + 1)) =
        ((Real.exp (Real.exp 1 ^ (k + 1)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp, Complex.ofReal_pow, Complex.ofReal_exp, Complex.ofReal_one]
    rw [hk, hcast]
    exact IsAlgebraic.tower_top _ (isAlgebraic_ofReal (not_not.mp (h ⟨k, hlt⟩)))

/-- At least one of `π^π, π^(π^2), π^(π^3), π^(π^4)` is transcendental over `ℚ`. -/
theorem exists_fin4_transcendental_pi_pow_pi_pow :
    ∃ k : Fin 4, Transcendental ℚ (Real.pi ^ (Real.pi ^ ((k : ℕ) + 1))) := by
  by_contra h
  push Not at h
  let x : Fin 3 → ℂ := fun i => (Real.pi : ℂ) ^ (i : ℕ)
  let y : Fin 3 → ℂ := fun j => (Real.pi : ℂ) ^ (j : ℕ) * (Real.log Real.pi : ℂ)
  have hx : LinearIndependent ℚ x := linearIndependent_pow_of_transcendental transcendental_pi_complex 3
  have hy : LinearIndependent ℚ y := by
    have hlog : (Real.log Real.pi : ℂ) ≠ 0 := by exact_mod_cast log_pi_ne_zero
    rw [Fintype.linearIndependent_iff] at hx ⊢
    intro c hc
    apply hx c
    have h0 : (∑ j, c j • x j) * (Real.log Real.pi : ℂ) = 0 := by
      rw [Finset.sum_mul, ← hc]
      exact Finset.sum_congr rfl fun j _ => by simp [x, y, Rat.smul_def, mul_assoc]
    exact (mul_eq_zero.mp h0).resolve_right hlog
  refine PiTower.Round8GelfondCubicBoundary.ga_gm3_trdeg_two_three_three hx hy (Real.pi : ℂ)
    ⟨fun i => (PiTower.GeometricGridGelfondQuartic.isAlgebraic_adjoin_simple_gen
        (Real.pi : ℂ)).pow (i : ℕ), fun i j => ?_⟩
  have hcexp : Complex.exp (x i * y j) =
      ((Real.pi ^ (Real.pi ^ ((i : ℕ) + (j : ℕ))) : ℝ) : ℂ) := by
    rw [Real.rpow_def_of_pos Real.pi_pos, Complex.ofReal_exp]
    congr 1
    simp only [x, y]
    push_cast
    rw [← mul_assoc, ← pow_add]
    ring
  rw [hcexp]
  rcases Nat.eq_zero_or_pos ((i : ℕ) + (j : ℕ)) with h0 | hpos
  · rw [h0, pow_zero, Real.rpow_one]
    exact PiTower.GeometricGridGelfondQuartic.isAlgebraic_adjoin_simple_gen (Real.pi : ℂ)
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hlt : k < 4 := by have hi := i.isLt; have hj := j.isLt; omega
    rw [hk]
    exact IsAlgebraic.tower_top _ (isAlgebraic_ofReal (not_not.mp (h ⟨k, hlt⟩)))

/- ## Section 2: Degree-Zero Algebraic Package Over `Q(alpha_1, alpha_2)` -/

private def expExpBound (L1 S1 S2 : ℕ) : ℕ := 2 * L1 * S1 + L1 * S2

private theorem exists_deg0_package {θ : ℂ} (hθ : Transcendental ℚ θ)
    {α₁ α₂ : ℂ} (hα₁ : IsAlgebraic ℚ α₁) (hα₂ : IsAlgebraic ℚ α₂) :
    ∃ (D : ℕ) (β : Fin D → ℂ) (b₀ h : ℕ), 1 ≤ D ∧ 1 ≤ b₀ ∧ b₀ ≤ h ∧
      (∀ q : Fin D → ℤ[X], ∑ i, aeval θ (q i) * β i = 0 → ∀ i, q i = 0) ∧
      Rep θ β (C (b₀ : ℤ)) 1 0 h α₁ ∧ Rep θ β (C (b₀ : ℤ)) 1 0 h α₂ := by
  classical
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({α₁, α₂} : Set ℂ)
  have hInt : ∀ x ∈ ({α₁, α₂} : Set ℂ), IsIntegral ℚ x := by
    rintro x (rfl | rfl); exact hα₁.isIntegral; exact hα₂.isIntegral
  have _ : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin hInt
  have _ : Algebra.IsAlgebraic ℚ K := IntermediateField.isAlgebraic_adjoin hInt
  let D : ℕ := Module.finrank ℚ K
  have hD : 1 ≤ D := Module.finrank_pos
  let bs := Module.finBasis ℚ K
  let β : Fin D → ℂ := fun i => ((bs i : K) : ℂ)
  have hβ : ∀ q : Fin D → ℤ[X], ∑ i, aeval θ (q i) * β i = 0 → ∀ i, q i = 0 := by
    intro q hq i₀
    by_contra hqi
    let N : ℕ := Finset.univ.sup fun i => (q i).natDegree
    let cK : ℕ → K := fun n => ∑ i : Fin D, ((q i).coeff n : ℚ) • bs i
    let P : K[X] := ∑ n ∈ Finset.range (N + 1), C (cK n) * X ^ n
    have hPne : P ≠ 0 := by
      intro hP0
      have hlt : (q i₀).natDegree < N + 1 :=
        Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (q i).natDegree) (Finset.mem_univ i₀))
      have hc0 : cK (q i₀).natDegree = 0 := by
        have h1 := congrArg (fun f : K[X] => f.coeff (q i₀).natDegree) hP0
        simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
          Polynomial.coeff_zero] at h1
        rw [Finset.sum_eq_single (q i₀).natDegree] at h1
        · simpa using h1
        · intro n _ hn; exact ite_eq_right_iff.mpr fun h => absurd h.symm hn
        · intro hn; exact absurd (Finset.mem_range.mpr hlt) hn
      have hli := Fintype.linearIndependent_iff.mp bs.linearIndependent
        (fun i => ((q i).coeff (q i₀).natDegree : ℚ)) hc0 i₀
      exact Polynomial.leadingCoeff_ne_zero.mpr hqi (by exact_mod_cast hli)
    have hPeval : Polynomial.aeval θ P = 0 := by
      have hsum : Polynomial.aeval θ P =
          ∑ n ∈ Finset.range (N + 1), ∑ i : Fin D, (((q i).coeff n : ℤ) : ℂ) * θ ^ n * β i := by
        simp only [P, map_sum, map_mul, map_pow, aeval_C, aeval_X]
        refine Finset.sum_congr rfl fun n _ => ?_
        simp only [cK, map_sum, Rat.smul_def, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        change (((q i).coeff n : ℚ) : ℂ) * β i * θ ^ n = (((q i).coeff n : ℤ) : ℂ) * θ ^ n * β i
        push_cast; ring
      rw [hsum, Finset.sum_comm]
      have hmatch : ∑ i : Fin D, ∑ n ∈ Finset.range (N + 1),
            (((q i).coeff n : ℤ) : ℂ) * θ ^ n * β i = ∑ i : Fin D, aeval θ (q i) * β i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_mul]
        have hlt : (q i).natDegree < N + 1 :=
          Nat.lt_succ_of_le (Finset.le_sup (f := fun j => (q j).natDegree) (Finset.mem_univ i))
        have haev : aeval θ (q i) = ∑ n ∈ Finset.range (N + 1), (((q i).coeff n : ℤ) : ℂ) * θ ^ n := by
          rw [Polynomial.aeval_eq_sum_range' hlt]
          exact Finset.sum_congr rfl fun n _ => by simp [zsmul_eq_mul]
        rw [haev]
      rw [hmatch, hq]
    have hKθ : IsAlgebraic K θ := ⟨P, hPne, hPeval⟩
    exact hθ (hKθ.restrictScalars ℚ)
  let g : Fin 2 → ℂ := ![α₁, α₂]
  have hgK : ∀ a : Fin 2, g a ∈ K := fun a =>
    IntermediateField.subset_adjoin _ _ (by fin_cases a <;> simp [g])
  let r : Fin 2 → Fin D → Fin D → ℚ := fun a i j => bs.repr (⟨g a, hgK a⟩ * bs j) i
  let b₀ : ℕ := ∏ t : Fin 2 × Fin D × Fin D, (r t.1 t.2.1 t.2.2).den
  have hb₀ : 1 ≤ b₀ := Finset.prod_pos fun (t : Fin 2 × Fin D × Fin D) _ => (r t.1 t.2.1 t.2.2).den_pos
  let mInt : Fin 2 → Fin D → Fin D → ℤ := fun a i j =>
    (r a i j).num * ((∏ t ∈ (Finset.univ.erase (a, i, j) : Finset (Fin 2 × Fin D × Fin D)),
      (r t.1 t.2.1 t.2.2).den : ℕ) : ℤ)
  have hmInt : ∀ a i j, ((mInt a i j : ℤ) : ℂ) = (b₀ : ℂ) * (r a i j : ℂ) := fun a i j => by
    have hsplit : b₀ = (r a i j).den *
        ∏ t ∈ (Finset.univ.erase (a, i, j) : Finset (Fin 2 × Fin D × Fin D)),
          (r t.1 t.2.1 t.2.2).den :=
      (Finset.mul_prod_erase Finset.univ
        (fun t : Fin 2 × Fin D × Fin D => (r t.1 t.2.1 t.2.2).den) (Finset.mem_univ (a, i, j))).symm
    have hq : (mInt a i j : ℚ) = (b₀ : ℚ) * r a i j := by
      have hnum : ((r a i j).num : ℚ) = r a i j * ((r a i j).den : ℚ) := by rw [Rat.mul_den_eq_num]
      dsimp [mInt]; rw [hsplit]; push_cast; rw [hnum]; ring
    exact_mod_cast hq
  let h : ℕ := max b₀ (Finset.univ.sup fun t : Fin 2 × Fin D × Fin D => (mInt t.1 t.2.1 t.2.2).natAbs)
  have hrep_g : ∀ a : Fin 2, Rep θ β (C (b₀ : ℤ)) 1 0 h (g a) := fun a => by
    refine ⟨Matrix.of fun i j => C (mInt a i j), fun i j => by simp, fun i j => ?_, fun j => ?_⟩
    · rw [Matrix.of_apply, polyLen_C]
      exact (Finset.le_sup (f := fun t : Fin 2 × Fin D × Fin D => (mInt t.1 t.2.1 t.2.2).natAbs)
        (Finset.mem_univ (a, i, j))).trans (le_max_right _ _)
    · have hcoord : g a * β j = ∑ i : Fin D, (r a i j : ℂ) * β i := by
        have h1 := congrArg (fun z : K => (z : ℂ)) (bs.sum_repr (⟨g a, hgK a⟩ * bs j))
        simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, Rat.smul_def] at h1
        rw [← h1]; rfl
      calc (aeval θ (C (b₀ : ℤ))) ^ 1 * g a * β j
          = (b₀ : ℂ) * (g a * β j) := by simp; ring
        _ = ∑ i : Fin D, (b₀ : ℂ) * (r a i j : ℂ) * β i := by
            rw [hcoord, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i : Fin D, aeval θ ((Matrix.of fun i j => C (mInt a i j)) i j) * β i :=
            Finset.sum_congr rfl fun i _ => by rw [Matrix.of_apply, aeval_C, eq_intCast, hmInt]
  exact ⟨D, β, b₀, h, hD, hb₀, le_max_left _ _, hβ, hrep_g 0, hrep_g 1⟩

private theorem rep_alpha_prod {θ : ℂ} {D : ℕ} {β : Fin D → ℂ} {b₀ h : ℕ}
    (hD : 1 ≤ D) (hb₀h : b₀ ≤ h)
    {α₁ α₂ : ℂ} (hr₁ : Rep θ β (C (b₀ : ℤ)) 1 0 h α₁) (hr₂ : Rep θ β (C (b₀ : ℤ)) 1 0 h α₂)
    {e₁ e₂ E : ℕ} (he : e₁ + e₂ ≤ E) :
    Rep θ β (C (b₀ : ℤ)) E 0 (D * (D * h) ^ E) (α₁ ^ e₁ * α₂ ^ e₂) := by
  have h1 := hr₁.pow e₁
  have h2 := hr₂.pow e₂
  rw [mul_one, mul_zero] at h1 h2
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le he
  have hpad := (h1.mul h2).pad k
  rw [zero_add, ← hk, Polynomial.natDegree_C, mul_zero, zero_add] at hpad
  refine hpad.mono le_rfl ?_
  have hblen : polyLen (C (b₀ : ℤ)) ≤ D * h := by
    rw [polyLen_C, Int.natAbs_natCast]; exact hb₀h.trans (Nat.le_mul_of_pos_left h hD)
  calc polyLen (C (b₀ : ℤ)) ^ k * (D * ((D * h) ^ e₁ * (D * h) ^ e₂))
      ≤ (D * h) ^ k * (D * ((D * h) ^ e₁ * (D * h) ^ e₂)) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hblen k)
    _ = D * ((D * h) ^ e₁ * (D * h) ^ e₂ * (D * h) ^ k) := by ring
    _ = D * (D * h) ^ E := by rw [← pow_add, ← pow_add, ← hk]

/- ## Section 3: Leibniz Differentiation and `derivPolyBW` -/

private theorem choose_le_two_pow (t j : ℕ) : t.choose j ≤ 2 ^ t := by
  by_cases hj : j ≤ t
  · calc t.choose j ≤ ∑ i ∈ Finset.range (t + 1), t.choose i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
      _ = 2 ^ t := Nat.sum_range_choose t
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hj)]; exact Nat.zero_le _

private theorem factorial_le_pow_self (n : ℕ) (hn : 1 ≤ n) : n.factorial ≤ n ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
    · simp
    · rw [Nat.factorial_succ, pow_succ']
      exact Nat.mul_le_mul_left _ ((ih hk).trans (Nat.pow_le_pow_left (Nat.le_succ k) k))

private theorem iteratedDeriv_pow_eq (n : ℕ) : ∀ (j : ℕ) (z : ℂ),
    iteratedDeriv j (fun w : ℂ => w ^ n) z = (n.descFactorial j : ℂ) * z ^ (n - j) := by
  intro j
  induction j with
  | zero => intro z; simp
  | succ j ih =>
    intro z
    rw [iteratedDeriv_succ, show iteratedDeriv j (fun w : ℂ => w ^ n) =
      fun w => (n.descFactorial j : ℂ) * w ^ (n - j) from funext ih]
    by_cases hj : j < n
    · refine (((by simpa using hasDerivAt_pow (n - j) z :
          HasDerivAt (fun w : ℂ => w ^ (n - j)) _ z).const_mul (n.descFactorial j : ℂ)).congr_deriv ?_).deriv
      rw [show n - j - 1 = n - (j + 1) by omega, Nat.descFactorial_succ, Nat.cast_mul]; ring
    · simp only [show n - j = 0 by omega, pow_zero, mul_one,
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : n < j + 1), Nat.cast_zero, zero_mul]
      exact (hasDerivAt_const z _).deriv

private theorem iteratedDeriv_exp_mul (ω : ℂ) : ∀ (k : ℕ) (z : ℂ),
    iteratedDeriv k (fun w : ℂ => Complex.exp (ω * w)) z = ω ^ k * Complex.exp (ω * z) := by
  intro k
  induction k with
  | zero => intro z; simp
  | succ k ih =>
    intro z
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun w : ℂ => Complex.exp (ω * w)) =
      fun w => ω ^ k * Complex.exp (ω * w) from funext ih]
    have hd : HasDerivAt (fun w : ℂ => ω ^ k * Complex.exp (ω * w))
        (ω ^ k * (Complex.exp (ω * z) * ω)) z :=
      (((hasDerivAt_id z).const_mul ω).congr_deriv (by simp)).cexp.const_mul (ω ^ k)
    rw [hd.deriv, pow_succ']; ring

private theorem iteratedDeriv_pow_mul_exp (n : ℕ) (ω : ℂ) (t : ℕ) (z : ℂ) :
    iteratedDeriv t (fun w : ℂ => w ^ n * Complex.exp (ω * w)) z =
      ∑ j ∈ Finset.range (t + 1),
        (t.choose j : ℂ) * (n.descFactorial j : ℂ) * z ^ (n - j) * ω ^ (t - j) * Complex.exp (ω * z) := by
  have h1 : ContDiffAt ℂ t (fun w : ℂ => w ^ n) z := (analyticAt_id.pow n).contDiffAt.of_le le_top
  have h2 : ContDiffAt ℂ t (fun w : ℂ => Complex.exp (ω * w)) z :=
    ((analyticAt_const.mul analyticAt_id).cexp).contDiffAt.of_le le_top
  change iteratedDeriv t ((fun w : ℂ => w ^ n) * (fun w : ℂ => Complex.exp (ω * w))) z = _
  rw [iteratedDeriv_mul h1 h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedDeriv_pow_eq, iteratedDeriv_exp_mul]; ring

private noncomputable def derivPolyBW (t s₁ s₂ l μ₁ μ₂ : ℕ) : ℤ[X] :=
  (∑ j ∈ Finset.range (t + 1),
    C ((t.choose j * l.descFactorial j : ℕ) : ℤ) *
      (C (s₁ : ℤ) * X + C (s₂ : ℤ)) ^ (l - j) *
      (C (μ₂ : ℤ) * X + C (μ₁ : ℤ)) ^ (t - j)) * X ^ (μ₁ * s₂)

private theorem natDegree_C_mul_X_add_C_le (a b : ℤ) : (C a * X + C b).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (Polynomial.natDegree_mul_le).trans (by
      rw [Polynomial.natDegree_C, zero_add]; exact Polynomial.natDegree_X_le)
  · rw [Polynomial.natDegree_C]; exact Nat.zero_le 1

private theorem natDegree_derivPolyBW_le {t s₁ s₂ l μ₁ μ₂ T L0 L1 S2 : ℕ}
    (ht : t ≤ T) (hl : l ≤ L0) (hμ₁ : μ₁ ≤ L1) (hs₂ : s₂ ≤ S2) :
    (derivPolyBW t s₁ s₂ l μ₁ μ₂).natDegree ≤ L0 + T + L1 * S2 := by
  unfold derivPolyBW
  have hx : (X ^ (μ₁ * s₂) : ℤ[X]).natDegree ≤ L1 * S2 := by
    rw [Polynomial.natDegree_X_pow]; exact Nat.mul_le_mul hμ₁ hs₂
  refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add ?_ hx)
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  have hc : (C ((t.choose j * l.descFactorial j : ℕ) : ℤ)).natDegree = 0 := Polynomial.natDegree_C _
  have h1 : ((C (s₁ : ℤ) * X + C (s₂ : ℤ)) ^ (l - j)).natDegree ≤ L0 :=
    (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ (natDegree_C_mul_X_add_C_le _ _))).trans
      (by omega)
  have h2 : ((C (μ₂ : ℤ) * X + C (μ₁ : ℤ)) ^ (t - j)).natDegree ≤ T :=
    (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ (natDegree_C_mul_X_add_C_le _ _))).trans
      (by omega)
  calc (C ((t.choose j * l.descFactorial j : ℕ) : ℤ) *
          (C (s₁ : ℤ) * X + C (s₂ : ℤ)) ^ (l - j) *
          (C (μ₂ : ℤ) * X + C (μ₁ : ℤ)) ^ (t - j)).natDegree
      ≤ (C ((t.choose j * l.descFactorial j : ℕ) : ℤ) *
          (C (s₁ : ℤ) * X + C (s₂ : ℤ)) ^ (l - j)).natDegree +
          ((C (μ₂ : ℤ) * X + C (μ₁ : ℤ)) ^ (t - j)).natDegree := Polynomial.natDegree_mul_le
    _ ≤ ((C ((t.choose j * l.descFactorial j : ℕ) : ℤ)).natDegree +
          ((C (s₁ : ℤ) * X + C (s₂ : ℤ)) ^ (l - j)).natDegree) + T :=
        Nat.add_le_add Polynomial.natDegree_mul_le h2
    _ ≤ L0 + T := by rw [hc, zero_add]; exact Nat.add_le_add_right h1 T

private theorem polyLen_derivPolyBW_le {t s₁ s₂ l μ₁ μ₂ T L0 L1 S1 S2 : ℕ}
    (hL0 : 1 ≤ L0) (hL1 : 1 ≤ L1) (hS : 1 ≤ S1 + S2) (ht : t ≤ T) (hl : l ≤ L0)
    (hμ₁ : μ₁ ≤ L1) (hμ₂ : μ₂ ≤ L1) (hs₁ : s₁ ≤ S1) (hs₂ : s₂ ≤ S2) :
    polyLen (derivPolyBW t s₁ s₂ l μ₁ μ₂) ≤
      (T + 1) * 2 ^ T * L0 ^ L0 * (S1 + S2) ^ L0 * (2 * L1) ^ T := by
  unfold derivPolyBW; refine (polyLen_mul_le _ _).trans ?_
  rw [show polyLen (X ^ (μ₁ * s₂) : ℤ[X]) = 1 by simpa using polyLen_C_mul_X_pow 1 (μ₁ * s₂), mul_one]
  refine (polyLen_sum_le _ _).trans ?_
  have hzlen : polyLen (C (s₁ : ℤ) * X + C (s₂ : ℤ)) ≤ S1 + S2 := by
    refine (polyLen_add_le _ _).trans ?_
    rw [show C (s₁ : ℤ) * X = C (s₁ : ℤ) * X ^ 1 by simp, polyLen_C_mul_X_pow, polyLen_C]
    simp only [Int.natAbs_natCast]; exact Nat.add_le_add hs₁ hs₂
  have hwlen : polyLen (C (μ₂ : ℤ) * X + C (μ₁ : ℤ)) ≤ 2 * L1 := by
    refine (polyLen_add_le _ _).trans ?_
    rw [show C (μ₂ : ℤ) * X = C (μ₂ : ℤ) * X ^ 1 by simp, polyLen_C_mul_X_pow, polyLen_C]
    simp only [Int.natAbs_natCast]; omega
  have hterm : ∀ j ∈ Finset.range (t + 1),
      polyLen (C ((t.choose j * l.descFactorial j : ℕ) : ℤ) *
        (C (s₁ : ℤ) * X + C (s₂ : ℤ)) ^ (l - j) * (C (μ₂ : ℤ) * X + C (μ₁ : ℤ)) ^ (t - j)) ≤
      2 ^ T * L0 ^ L0 * (S1 + S2) ^ L0 * (2 * L1) ^ T := fun j _ => by
    refine (polyLen_mul_le _ _).trans (Nat.mul_le_mul ((polyLen_mul_le _ _).trans ?_) ?_)
    · have hc : polyLen (C ((t.choose j * l.descFactorial j : ℕ) : ℤ)) ≤ 2 ^ T * L0 ^ L0 := by
        rw [polyLen_C, Int.natAbs_natCast]
        have hch : t.choose j ≤ 2 ^ T := (choose_le_two_pow t j).trans (Nat.pow_le_pow_right (by norm_num) ht)
        have hdf : l.descFactorial j ≤ L0 ^ L0 := by
          by_cases hjl : j ≤ l
          · exact (Nat.descFactorial_le_pow l j).trans ((Nat.pow_le_pow_left hl j).trans (Nat.pow_le_pow_right hL0 (hjl.trans hl)))
          · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hjl)]; exact Nat.zero_le _
        exact Nat.mul_le_mul hch hdf
      exact Nat.mul_le_mul hc ((polyLen_pow_le _ _).trans ((Nat.pow_le_pow_left hzlen _).trans (Nat.pow_le_pow_right hS (by omega))))
    · exact (polyLen_pow_le _ _).trans ((Nat.pow_le_pow_left hwlen _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  calc ∑ j ∈ Finset.range (t + 1), _ ≤ ∑ _j ∈ Finset.range (t + 1), 2 ^ T * L0 ^ L0 * (S1 + S2) ^ L0 * (2 * L1) ^ T := Finset.sum_le_sum hterm
    _ = (t + 1) * (2 ^ T * L0 ^ L0 * (S1 + S2) ^ L0 * (2 * L1) ^ T) := by simp
    _ ≤ (T + 1) * (2 ^ T * L0 ^ L0 * (S1 + S2) ^ L0 * (2 * L1) ^ T) := Nat.mul_le_mul_right _ (Nat.succ_le_succ ht)
    _ = (T + 1) * 2 ^ T * L0 ^ L0 * (S1 + S2) ^ L0 * (2 * L1) ^ T := by ring

private theorem aeval_derivPolyBW_mul_exp (t s₁ s₂ l μ₁ μ₂ : ℕ) :
    let θ := Complex.exp 1
    let α₁ := Complex.exp θ
    let α₂ := Complex.exp (θ ^ 2)
    aeval θ (derivPolyBW t s₁ s₂ l μ₁ μ₂) * (α₁ ^ (μ₁ * s₁ + μ₂ * s₂) * α₂ ^ (μ₂ * s₁)) =
      iteratedDeriv t (fun w : ℂ => w ^ l * Complex.exp (((μ₁ : ℂ) + (μ₂ : ℂ) * θ) * w))
        ((s₁ : ℂ) * θ + (s₂ : ℂ)) := by
  intro θ α₁ α₂
  have hexp : Complex.exp (((μ₁ : ℂ) + (μ₂ : ℂ) * θ) * ((s₁ : ℂ) * θ + (s₂ : ℂ))) =
      θ ^ (μ₁ * s₂) * (α₁ ^ (μ₁ * s₁ + μ₂ * s₂) * α₂ ^ (μ₂ * s₁)) := by
    have h1 : θ ^ (μ₁ * s₂) = Complex.exp (((μ₁ * s₂ : ℕ) : ℂ) * 1) := by
      dsimp [θ]; rw [← Complex.exp_nat_mul, mul_one]
    have h2 : α₁ ^ (μ₁ * s₁ + μ₂ * s₂) = Complex.exp (((μ₁ * s₁ + μ₂ * s₂ : ℕ) : ℂ) * θ) := by
      dsimp [α₁]; rw [← Complex.exp_nat_mul]
    have h3 : α₂ ^ (μ₂ * s₁) = Complex.exp (((μ₂ * s₁ : ℕ) : ℂ) * θ ^ 2) := by
      dsimp [α₂]; rw [← Complex.exp_nat_mul]
    rw [h1, h2, h3, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [iteratedDeriv_pow_mul_exp, hexp]
  unfold derivPolyBW
  simp only [map_mul, map_pow, map_sum, map_add, aeval_X, map_natCast]
  rw [Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by push_cast; ring

private def wordLenBW (D h L0 L1 S1 S2 T : ℕ) : ℕ :=
  (T + 1) * 2 ^ T * L0 ^ L0 * (S1 + S2) ^ L0 * (2 * L1) ^ T * (D * (D * h) ^ expExpBound L1 S1 S2)

private theorem rep_deriv_monomial_bw {D b₀ h : ℕ} {β : Fin D → ℂ}
    (hD : 1 ≤ D) (hb₀h : b₀ ≤ h)
    (hr₁ : Rep (Complex.exp 1) β (C (b₀ : ℤ)) 1 0 h (Complex.exp (Complex.exp 1)))
    (hr₂ : Rep (Complex.exp 1) β (C (b₀ : ℤ)) 1 0 h (Complex.exp (Complex.exp 1 ^ 2)))
    {L0 L1 S1 S2 T t s₁ s₂ l μ₁ μ₂ : ℕ}
    (hL0 : 1 ≤ L0) (hL1 : 1 ≤ L1) (hS : 1 ≤ S1 + S2)
    (ht : t ≤ T) (hl : l ≤ L0) (hμ₁ : μ₁ ≤ L1) (hμ₂ : μ₂ ≤ L1)
    (hs₁ : s₁ ≤ S1) (hs₂ : s₂ ≤ S2) :
    Rep (Complex.exp 1) β (C (b₀ : ℤ)) (expExpBound L1 S1 S2) (L0 + T + L1 * S2)
      (wordLenBW D h L0 L1 S1 S2 T)
      (iteratedDeriv t (fun w : ℂ => w ^ l * Complex.exp (((μ₁ : ℂ) + (μ₂ : ℂ) * Complex.exp 1) * w))
        ((s₁ : ℂ) * Complex.exp 1 + (s₂ : ℂ))) := by
  have he : μ₁ * s₁ + μ₂ * s₂ + μ₂ * s₁ ≤ expExpBound L1 S1 S2 := by
    unfold expExpBound
    have h1 := Nat.mul_le_mul hμ₁ hs₁
    have h2 := Nat.mul_le_mul hμ₂ hs₂
    have h3 := Nat.mul_le_mul hμ₂ hs₁
    linarith [h1, h2, h3]
  have hmul := (rep_alpha_prod hD hb₀h hr₁ hr₂ he).poly_mul (derivPolyBW t s₁ s₂ l μ₁ μ₂)
  rw [aeval_derivPolyBW_mul_exp, Nat.add_zero] at hmul
  exact hmul.mono (natDegree_derivPolyBW_le ht hl hμ₁ hs₂)
    (Nat.mul_le_mul_right _ (polyLen_derivPolyBW_le hL0 hL1 hS ht hl hμ₁ hμ₂ hs₁ hs₂))

/- ## Section 4: Auxiliary Function, Siegel Step, Tijdeman Estimate, Schwarz-Cauchy Step -/

private def freqBW (θ : ℂ) (μ : ℕ × ℕ) : ℂ := (μ.1 : ℂ) + (μ.2 : ℂ) * θ

private def gridPtBW (θ : ℂ) (s₁ s₂ : ℕ) : ℂ := (s₁ : ℂ) * θ + (s₂ : ℂ)

private noncomputable def auxCoeffBW (θ : ℂ) {L0 L1 : ℕ}
    (p : Fin (L0 + 1) × (Fin (L1 + 1) × Fin (L1 + 1)) → ℤ[X])
    (μ : Fin (L1 + 1) × Fin (L1 + 1)) : ℂ[X] :=
  ∑ l : Fin (L0 + 1), C (aeval θ (p (l, μ))) * X ^ (l : ℕ)

private noncomputable def auxFunBW (θ : ℂ) {L0 L1 : ℕ}
    (p : Fin (L0 + 1) × (Fin (L1 + 1) × Fin (L1 + 1)) → ℤ[X]) (z : ℂ) : ℂ :=
  ∑ μ : Fin (L1 + 1) × Fin (L1 + 1), (auxCoeffBW θ p μ).eval z * Complex.exp (freqBW θ (μ.1, μ.2) * z)

private theorem differentiable_auxFunBW (θ : ℂ) {L0 L1 : ℕ}
    (p : Fin (L0 + 1) × (Fin (L1 + 1) × Fin (L1 + 1)) → ℤ[X]) : Differentiable ℂ (auxFunBW θ p) := by
  unfold auxFunBW; refine Differentiable.fun_sum fun μ _ => by fun_prop

private theorem natDegree_auxCoeffBW_le (θ : ℂ) {L0 L1 : ℕ}
    (p : Fin (L0 + 1) × (Fin (L1 + 1) × Fin (L1 + 1)) → ℤ[X])
    (μ : Fin (L1 + 1) × Fin (L1 + 1)) : (auxCoeffBW θ p μ).natDegree ≤ L0 :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp l.isLt)

private theorem coeff_auxCoeffBW (θ : ℂ) {L0 L1 : ℕ}
    (p : Fin (L0 + 1) × (Fin (L1 + 1) × Fin (L1 + 1)) → ℤ[X])
    (μ : Fin (L1 + 1) × Fin (L1 + 1)) (l : Fin (L0 + 1)) :
    (auxCoeffBW θ p μ).coeff (l : ℕ) = aeval θ (p (l, μ)) := by
  simp only [auxCoeffBW, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single l]
  · simp
  · intro l' _ hl'; simp [show ¬ ((l : ℕ) = (l' : ℕ)) from fun h => hl' (Fin.ext h.symm)]
  · intro hl; exact absurd (Finset.mem_univ l) hl

private theorem iteratedDeriv_finset_sum_entire {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, Differentiable ℂ (f i)) :
    ∀ t (z : ℂ), iteratedDeriv t (fun w => ∑ i ∈ s, f i w) z = ∑ i ∈ s, iteratedDeriv t (f i) z := by
  classical
  intro t; induction t with
  | zero => intro z; simp
  | succ t ih =>
    intro z
    rw [iteratedDeriv_succ, show iteratedDeriv t (fun w => ∑ i ∈ s, f i w) =
      fun w => ∑ i ∈ s, iteratedDeriv t (f i) w from funext ih]
    rw [deriv_fun_sum fun i hi =>
      PiTower.TijdemanZeroEstimate.differentiable_iteratedDeriv_of_differentiable (hf i hi) t z]
    exact Finset.sum_congr rfl fun i _ => (congrFun (iteratedDeriv_succ (n := t) (f := f i)) z).symm

private theorem iteratedDeriv_const_mul_entire (c : ℂ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    ∀ t (z : ℂ), iteratedDeriv t (fun w => c * f w) z = c * iteratedDeriv t f z := by
  intro t; induction t with
  | zero => intro z; simp
  | succ t ih =>
    intro z
    rw [iteratedDeriv_succ, show iteratedDeriv t (fun w => c * f w) = fun w => c * iteratedDeriv t f w
      from funext ih]
    rw [deriv_const_mul c (PiTower.TijdemanZeroEstimate.differentiable_iteratedDeriv_of_differentiable hf t z),
      ← iteratedDeriv_succ]

private theorem iteratedDeriv_auxFunBW (θ : ℂ) {L0 L1 : ℕ}
    (p : Fin (L0 + 1) × (Fin (L1 + 1) × Fin (L1 + 1)) → ℤ[X]) (t : ℕ) (z : ℂ) :
    iteratedDeriv t (auxFunBW θ p) z =
      ∑ lam : Fin (L0 + 1) × (Fin (L1 + 1) × Fin (L1 + 1)),
        aeval θ (p lam) *
          iteratedDeriv t (fun w : ℂ => w ^ (lam.1 : ℕ) * Complex.exp (freqBW θ (lam.2.1, lam.2.2) * w)) z := by
  have hterm_eq : auxFunBW θ p = fun w =>
      ∑ lam : Fin (L0 + 1) × (Fin (L1 + 1) × Fin (L1 + 1)),
        aeval θ (p lam) * (w ^ (lam.1 : ℕ) * Complex.exp (freqBW θ (lam.2.1, lam.2.2) * w)) := by
    funext w
    unfold auxFunBW auxCoeffBW
    conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [hterm_eq, iteratedDeriv_finset_sum_entire Finset.univ
    (fun lam w => aeval θ (p lam) * (w ^ (lam.1 : ℕ) * Complex.exp (freqBW θ (lam.2.1, lam.2.2) * w)))
    (fun lam _ => by fun_prop)]
  exact Finset.sum_congr rfl fun lam _ =>
    iteratedDeriv_const_mul_entire (aeval θ (p lam)) (by fun_prop) t z

private theorem norm_exp_one_le_three : ‖Complex.exp 1‖ ≤ 3 := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos 1)]
  linarith [Real.exp_one_lt_d9]

private theorem norm_freqBW_le {L1 : ℕ} (μ : Fin (L1 + 1) × Fin (L1 + 1)) :
    ‖freqBW (Complex.exp 1) (μ.1, μ.2)‖ ≤ 4 * (L1 : ℝ) := by
  unfold freqBW
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  have h1 : ((μ.1 : ℕ) : ℝ) ≤ L1 := by exact_mod_cast Nat.lt_succ_iff.mp μ.1.isLt
  have h2 : ((μ.2 : ℕ) : ℝ) ≤ L1 := by exact_mod_cast Nat.lt_succ_iff.mp μ.2.isLt
  nlinarith [norm_exp_one_le_three]

private theorem norm_gridPtBW_le {s₁ s₂ S1 S2 : ℕ} (hs₁ : s₁ ≤ S1) (hs₂ : s₂ ≤ S2) :
    ‖gridPtBW (Complex.exp 1) s₁ s₂‖ ≤ 3 * (S1 : ℝ) + (S2 : ℝ) := by
  unfold gridPtBW
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  have h1 : (s₁ : ℝ) ≤ S1 := by exact_mod_cast hs₁
  have h2 : (s₂ : ℝ) ≤ S2 := by exact_mod_cast hs₂
  nlinarith [norm_exp_one_le_three]

private theorem norm_auxFunBW_le {L0 L1 : ℕ}
    {p : Fin (L0 + 1) × (Fin (L1 + 1) × Fin (L1 + 1)) → ℤ[X]} {Pmax : ℝ}
    (hp : ∀ lam, ‖aeval (Complex.exp 1) (p lam)‖ ≤ Pmax) {Rm : ℝ} (hRm : 1 ≤ Rm)
    {z : ℂ} (hz : ‖z‖ ≤ Rm) :
    ‖auxFunBW (Complex.exp 1) p z‖ ≤
      (((L0 + 1) * (L1 + 1) ^ 2 : ℕ) : ℝ) * Pmax * Rm ^ L0 * Real.exp (4 * (L1 : ℝ) * Rm) := by
  have hRm0 : 0 ≤ Rm := zero_le_one.trans hRm
  have hPmax0 : 0 ≤ Pmax := (norm_nonneg _).trans (hp ⟨0, 0, 0⟩)
  unfold auxFunBW
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ μ : Fin (L1 + 1) × Fin (L1 + 1),
      ‖(auxCoeffBW (Complex.exp 1) p μ).eval z *
          Complex.exp (freqBW (Complex.exp 1) (μ.1, μ.2) * z)‖ ≤
        ((L0 + 1 : ℕ) : ℝ) * Pmax * Rm ^ L0 * Real.exp (4 * (L1 : ℝ) * Rm) := fun μ => by
    rw [norm_mul]
    have hcoeff : ‖(auxCoeffBW (Complex.exp 1) p μ).eval z‖ ≤ ((L0 + 1 : ℕ) : ℝ) * Pmax * Rm ^ L0 := by
      simp only [auxCoeffBW, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ l : Fin (L0 + 1), ‖aeval (Complex.exp 1) (p (l, μ)) * z ^ (l : ℕ)‖
          ≤ ∑ _l : Fin (L0 + 1), Pmax * Rm ^ L0 := Finset.sum_le_sum fun l _ => by
              rw [norm_mul, norm_pow]
              exact mul_le_mul (hp (l, μ)) ((pow_le_pow_left₀ (norm_nonneg _) hz _).trans
                (pow_le_pow_right₀ hRm (Nat.lt_succ_iff.mp l.isLt))) (by positivity) hPmax0
        _ = ((L0 + 1 : ℕ) : ℝ) * Pmax * Rm ^ L0 := by simp [mul_assoc]
    have hexp : ‖Complex.exp (freqBW (Complex.exp 1) (μ.1, μ.2) * z)‖ ≤ Real.exp (4 * (L1 : ℝ) * Rm) := by
      refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
      rw [norm_mul]; exact mul_le_mul (norm_freqBW_le μ) hz (norm_nonneg _) (by positivity)
    exact mul_le_mul hcoeff hexp (norm_nonneg _) (by positivity)
  calc ∑ μ : Fin (L1 + 1) × Fin (L1 + 1), _
      ≤ ∑ _μ : Fin (L1 + 1) × Fin (L1 + 1),
          ((L0 + 1 : ℕ) : ℝ) * Pmax * Rm ^ L0 * Real.exp (4 * (L1 : ℝ) * Rm) :=
        Finset.sum_le_sum fun μ _ => hterm μ
    _ = (((L0 + 1) * (L1 + 1) ^ 2 : ℕ) : ℝ) * Pmax * Rm ^ L0 * Real.exp (4 * (L1 : ℝ) * Rm) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

private theorem linear_nat_pair_inj {θ : ℂ} (hθ : Transcendental ℚ θ) {a b a' b' : ℕ}
    (h : (a : ℂ) + (b : ℂ) * θ = (a' : ℂ) + (b' : ℂ) * θ) : a = a' ∧ b = b' := by
  let q : ℤ[X] := C ((b : ℤ) - (b' : ℤ)) * X + C ((a : ℤ) - (a' : ℤ))
  have hq0 : aeval θ q = 0 := by
    dsimp [q]; rw [map_add, map_mul, aeval_C, aeval_C, aeval_X, eq_intCast, eq_intCast]
    push_cast; linear_combination h
  have hq : q = 0 := by by_contra hne; exact aeval_ne_zero_of_transcendental hθ hne hq0
  have hb : (b : ℤ) = (b' : ℤ) := by
    have h1 := congrArg (fun f : ℤ[X] => f.coeff 1) hq
    simp only [q, Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
      Nat.one_ne_zero, ↓reduceIte, add_zero, Polynomial.coeff_zero] at h1
    omega
  have ha : (a : ℤ) = (a' : ℤ) := by
    have h0 := congrArg (fun f : ℤ[X] => f.coeff 0) hq
    simp only [q, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero,
      mul_zero, zero_add, Polynomial.coeff_C_zero, Polynomial.coeff_zero] at h0
    omega
  exact ⟨by omega, by omega⟩

private theorem freqBW_injective {θ : ℂ} (hθ : Transcendental ℚ θ) {L1 : ℕ} :
    Function.Injective (fun μ : Fin (L1 + 1) × Fin (L1 + 1) => freqBW θ (μ.1, μ.2)) := fun _ _ h =>
  let ⟨h1, h2⟩ := linear_nat_pair_inj hθ h; Prod.ext (Fin.ext h1) (Fin.ext h2)

private theorem gridPtBW_injective {θ : ℂ} (hθ : Transcendental ℚ θ) {S1 S2 : ℕ} :
    Function.Injective (fun s : Fin S1 × Fin S2 => gridPtBW θ s.1 s.2) := fun s s' h =>
  let ⟨h2, h1⟩ := linear_nat_pair_inj hθ (by unfold gridPtBW at h; linear_combination h)
  Prod.ext (Fin.ext h1) (Fin.ext h2)

private theorem siegel_step_bw {θ : ℂ} {D : ℕ} {β : Fin D → ℂ} {b : ℤ[X]}
    {L0 L1 S1 S2 T0 E d B : ℕ}
    (hw : ∀ (t : Fin T0) (s : Fin S1 × Fin S2)
        (lam : Fin (L0 + 1) × (Fin (L1 + 1) × Fin (L1 + 1))),
      Rep θ β b E d B (iteratedDeriv (t : ℕ)
        (fun w : ℂ => w ^ (lam.1 : ℕ) * Complex.exp (freqBW θ (lam.2.1, lam.2.2) * w))
        (gridPtBW θ s.1 s.2)))
    (hS1 : 1 ≤ S1) (hS2 : 1 ≤ S2) (hT0 : 1 ≤ T0) (hD : 1 ≤ D) (hB : 1 ≤ B)
    (hcount : 2 * (S1 * S2 * T0 * D ^ 2 * (2 * d + 1)) ≤ (L0 + 1) * (L1 + 1) ^ 2 * (d + 1)) :
    ∃ p : Fin (L0 + 1) × (Fin (L1 + 1) × Fin (L1 + 1)) → ℤ[X],
      (∃ lam, p lam ≠ 0) ∧ (∀ lam, (p lam).natDegree ≤ d) ∧
      (∀ lam, polyLen (p lam) ≤ (d + 1) * ((L0 + 1) * (L1 + 1) ^ 2 * (d + 1) * B)) ∧
      ∀ (t : Fin T0) (s : Fin S1 × Fin S2) (j : Fin D),
        (aeval θ b) ^ E * iteratedDeriv (t : ℕ) (auxFunBW θ p) (gridPtBW θ s.1 s.2) * β j = 0 := by
  classical
  choose Q hQd hQl hQ using hw
  let A : ((Fin T0 × (Fin S1 × Fin S2)) × Fin D × Fin D × Fin (2 * d + 1)) →
      ((Fin (L0 + 1) × (Fin (L1 + 1) × Fin (L1 + 1))) × Fin (d + 1)) → ℤ := fun r c =>
    if (c.2 : ℕ) ≤ (r.2.2.2 : ℕ) then
      (Q r.1.1 r.1.2 c.1 r.2.1 r.2.2.1).coeff ((r.2.2.2 : ℕ) - (c.2 : ℕ)) else 0
  have hcardι : Fintype.card ((Fin T0 × (Fin S1 × Fin S2)) × Fin D × Fin D × Fin (2 * d + 1)) =
      S1 * S2 * T0 * D ^ 2 * (2 * d + 1) := by simp [Fintype.card_fin]; ring
  have hcardκ : Fintype.card ((Fin (L0 + 1) × (Fin (L1 + 1) × Fin (L1 + 1))) × Fin (d + 1)) =
      (L0 + 1) * (L1 + 1) ^ 2 * (d + 1) := by simp [Fintype.card_fin]; ring
  have hA : ∀ r c, |A r c| ≤ (B : ℤ) := fun r c => by
    simp only [A]; split_ifs
    · rw [Int.abs_eq_natAbs]; exact_mod_cast (natAbs_coeff_le_polyLen _ _).trans (hQl r.1.1 r.1.2 c.1 r.2.1 r.2.2.1)
    · simp
  have hK1 : 1 ≤ Fintype.card ((Fin (L0 + 1) × (Fin (L1 + 1) × Fin (L1 + 1))) × Fin (d + 1)) * B := by
    rw [hcardκ]; exact Nat.mul_pos (by positivity) hB
  have hM0 : Fintype.card ((Fin T0 × (Fin S1 × Fin S2)) × Fin D × Fin D × Fin (2 * d + 1)) ≠ 0 := by
    rw [hcardι]; exact ne_of_gt (by positivity)
  have hMN2 : 2 * Fintype.card ((Fin T0 × (Fin S1 × Fin S2)) × Fin D × Fin D × Fin (2 * d + 1)) ≤
      Fintype.card ((Fin (L0 + 1) × (Fin (L1 + 1) × Fin (L1 + 1))) × Fin (d + 1)) := by
    rw [hcardι, hcardκ]; exact hcount
  have hcard :
      (Fintype.card ((Fin (L0 + 1) × (Fin (L1 + 1) × Fin (L1 + 1))) × Fin (d + 1)) * B *
          (Fintype.card ((Fin (L0 + 1) × (Fin (L1 + 1) × Fin (L1 + 1))) × Fin (d + 1)) * B) + 1) ^
        Fintype.card ((Fin T0 × (Fin S1 × Fin S2)) × Fin D × Fin D × Fin (2 * d + 1)) <
      (Fintype.card ((Fin (L0 + 1) × (Fin (L1 + 1) × Fin (L1 + 1))) × Fin (d + 1)) * B + 1) ^
        Fintype.card ((Fin (L0 + 1) × (Fin (L1 + 1) × Fin (L1 + 1))) × Fin (d + 1)) :=
    PiTower.SiegelAndSubharmonicBounds.siegel_height_criterion hK1 (by omega)
      ((Nat.pow_lt_pow_left (Nat.lt_succ_self _) hM0).trans_le (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))
  obtain ⟨c, ⟨c0, hc0⟩, hcH, hcz⟩ := PiTower.SiegelAndSubharmonicBounds.siegel_pigeonhole_int A B _ hA hcard
  rw [hcardκ] at hcH
  let p : Fin (L0 + 1) × (Fin (L1 + 1) × Fin (L1 + 1)) → ℤ[X] :=
    fun lam => ∑ k : Fin (d + 1), C (c (lam, k)) * X ^ (k : ℕ)
  have hpcoeff : ∀ lam (k : Fin (d + 1)), (p lam).coeff (k : ℕ) = c (lam, k) := fun lam k => by
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single k (fun _ _ hk' => by simp [show ¬ ((k : ℕ) = (_ : ℕ)) from fun h => hk' (Fin.ext h.symm)])
      (fun hk => absurd (Finset.mem_univ k) hk)]
    simp
  refine ⟨p, ⟨c0.1, fun h0 => ?_⟩, fun lam => ?_, fun lam => ?_, fun t s j => ?_⟩
  · have h1 := hpcoeff c0.1 c0.2; rw [h0, Polynomial.coeff_zero] at h1; exact hc0 h1.symm
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp k.isLt)
  · refine (polyLen_sum_le _ _).trans ?_
    calc ∑ k : Fin (d + 1), polyLen (C (c (lam, k)) * X ^ (k : ℕ))
        ≤ ∑ _k : Fin (d + 1), (L0 + 1) * (L1 + 1) ^ 2 * (d + 1) * B := Finset.sum_le_sum fun k _ => by
            rw [polyLen_C_mul_X_pow]; exact Int.ofNat_le.mp (by simpa [Int.natCast_natAbs] using hcH (lam, k))
      _ = (d + 1) * ((L0 + 1) * (L1 + 1) ^ 2 * (d + 1) * B) := by simp
  · have hpoly : ∀ i : Fin D, ∑ lam, p lam * Q t s lam i j = 0 := fun i => by
      ext n; rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero]
      simp_rw [show ∀ lam, (p lam * Q t s lam i j).coeff n = ∑ k : Fin (d + 1), c (lam, k) *
          (if (k : ℕ) ≤ n then (Q t s lam i j).coeff (n - (k : ℕ)) else 0) from fun lam => by
        simp only [p, Finset.sum_mul, Polynomial.finsetSum_coeff, mul_assoc,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']]
      by_cases hn : n < 2 * d + 1
      · have h1 := hcz ((t, s), i, j, ⟨n, hn⟩); rw [Fintype.sum_prod_type] at h1
        exact Eq.trans (Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun k _ => mul_comm _ _) h1
      · refine Finset.sum_eq_zero fun lam _ => Finset.sum_eq_zero fun k _ => ?_
        have hk : (k : ℕ) ≤ d := Nat.lt_succ_iff.mp k.isLt
        have hdeg : (Q t s lam i j).natDegree < n - (k : ℕ) := lt_of_le_of_lt (hQd t s lam i j) (by omega)
        simp only [show (k : ℕ) ≤ n by omega, ↓reduceIte, Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
    rw [iteratedDeriv_auxFunBW]
    calc (aeval θ b) ^ E * (∑ lam, aeval θ (p lam) * iteratedDeriv (t : ℕ)
            (fun w : ℂ => w ^ (lam.1 : ℕ) * Complex.exp (freqBW θ (lam.2.1, lam.2.2) * w)) (gridPtBW θ s.1 s.2)) * β j
        = ∑ lam, aeval θ (p lam) * ((aeval θ b) ^ E * iteratedDeriv (t : ℕ)
            (fun w : ℂ => w ^ (lam.1 : ℕ) * Complex.exp (freqBW θ (lam.2.1, lam.2.2) * w)) (gridPtBW θ s.1 s.2) * β j) := by
          rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ lam, aeval θ (p lam) * ∑ i, aeval θ (Q t s lam i j) * β i :=
          Finset.sum_congr rfl fun lam _ => by rw [hQ t s lam j]
      _ = ∑ i, aeval θ (∑ lam, p lam * Q t s lam i j) * β i := by
          simp_rw [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by simp [hpoly]

private theorem exists_deriv_grid_ne_zero_bw {L0 L1 S1 S2 T1 : ℕ}
    {p : Fin (L0 + 1) × (Fin (L1 + 1) × Fin (L1 + 1)) → ℤ[X]} (hp : ∃ lam, p lam ≠ 0)
    (htij : (5 / 2 : ℝ) * (((L1 + 1) ^ 2 * (L0 + 1) : ℕ) : ℝ) +
        9 * (3 * (S1 : ℝ) + (S2 : ℝ)) * (4 * (L1 : ℝ)) < ((S1 * S2 * T1 : ℕ) : ℝ)) :
    ∃ (t : Fin T1) (s : Fin S1 × Fin S2),
      iteratedDeriv (t : ℕ) (auxFunBW (Complex.exp 1) p) (gridPtBW (Complex.exp 1) s.1 s.2) ≠ 0 := by
  classical
  by_contra hall; push Not at hall
  have hθ : Transcendental ℚ (Complex.exp 1) := PiTower.GeometricGridGelfondQuartic.transcendental_exp_one_complex
  have hne : ∃ z : ℂ, (∑ μ : Fin (L1 + 1) × Fin (L1 + 1),
      (auxCoeffBW (Complex.exp 1) p μ).eval z * Complex.exp (freqBW (Complex.exp 1) (μ.1, μ.2) * z)) ≠ 0 := by
    by_contra hz; push Not at hz; obtain ⟨lam, hlam⟩ := hp
    have hzero := PiTower.TijdemanZeroEstimate.expPoly_eq_zero_forall_imp Finset.univ
      (auxCoeffBW (Complex.exp 1) p) (fun μ => freqBW (Complex.exp 1) (μ.1, μ.2))
      (fun _ _ _ _ hEq => freqBW_injective hθ hEq) hz lam.2 (Finset.mem_univ _)
    have hc := coeff_auxCoeffBW (Complex.exp 1) p lam.2 lam.1
    rw [hzero, Polynomial.coeff_zero] at hc; exact aeval_ne_zero_of_transcendental hθ hlam hc.symm
  let Z : Finset ℂ := Finset.univ.image (fun s : Fin S1 × Fin S2 => gridPtBW (Complex.exp 1) s.1 s.2)
  have hZcard : Z.card = S1 * S2 := by
    rw [Finset.card_image_of_injective _ (gridPtBW_injective hθ), Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  have hbound := PiTower.TijdemanZeroEstimate.tijdeman_fintype_mult_zero_count_bound
    (auxCoeffBW (Complex.exp 1) p) (fun μ => freqBW (Complex.exp 1) (μ.1, μ.2))
    (fun _ => L0) (fun μ => natDegree_auxCoeffBW_le (Complex.exp 1) p μ) hne
    (by positivity : (0 : ℝ) ≤ 3 * (S1 : ℝ) + (S2 : ℝ)) (fun μ => norm_freqBW_le μ) Z (fun _ => T1)
    (fun c hc => by obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hc; exact norm_gridPtBW_le s.1.isLt.le s.2.isLt.le)
    (fun c hc j hj => by obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hc; exact hall ⟨j, hj⟩ s)
  have hrat := PiTower.TijdemanZeroEstimate.rat_bound_of_log_bound
    (by positivity : (0 : ℝ) ≤ 3 * (S1 : ℝ) + (S2 : ℝ)) (by positivity) hbound
  rw [Finset.sum_const, smul_eq_mul, hZcard,
    show (∑ _μ : Fin (L1 + 1) × Fin (L1 + 1), (L0 + 1)) = (L1 + 1) ^ 2 * (L0 + 1) by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]; ring] at hrat
  push_cast at hrat htij; linarith

private theorem schwarz_cauchy_bound_bw {L0 L1 S1 S2 T0 T1 m : ℕ}
    {p : Fin (L0 + 1) × (Fin (L1 + 1) × Fin (L1 + 1)) → ℤ[X]}
    (hzero : ∀ (t : Fin T0) (s : Fin S1 × Fin S2),
      iteratedDeriv (t : ℕ) (auxFunBW (Complex.exp 1) p) (gridPtBW (Complex.exp 1) s.1 s.2) = 0)
    {Bc : ℝ} (hBc : 0 ≤ Bc)
    (hcirc : ∀ w : ℂ, ‖w‖ = ((2 * m + 3) * (3 * S1 + S2 + 1) : ℕ) → ‖auxFunBW (Complex.exp 1) p w‖ ≤ Bc)
    (t : Fin T1) (s : Fin S1 × Fin S2) :
    ‖iteratedDeriv (t : ℕ) (auxFunBW (Complex.exp 1) p) (gridPtBW (Complex.exp 1) s.1 s.2)‖ *
        ((m : ℝ) + 1) ^ (S1 * S2 * T0) ≤ (T1.factorial : ℝ) * Bc := by
  classical
  have hθ : Transcendental ℚ (Complex.exp 1) := PiTower.GeometricGridGelfondQuartic.transcendental_exp_one_complex
  let rRad : ℝ := ((3 * S1 + S2 + 1 : ℕ) : ℝ); let R : ℝ := ((2 * m + 3) * (3 * S1 + S2 + 1) : ℕ)
  have hrpos : 0 < rRad := by dsimp [rRad]; positivity
  have hRm : rRad < R := by
    rw [show R = (2 * (m : ℝ) + 3) * rRad by dsimp [R, rRad]; push_cast; ring]
    exact lt_mul_of_one_lt_left hrpos (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  let Z : Finset ℂ := Finset.univ.image (fun s' : Fin S1 × Fin S2 => gridPtBW (Complex.exp 1) s'.1 s'.2)
  have hZcard : Z.card = S1 * S2 := by
    rw [Finset.card_image_of_injective _ (gridPtBW_injective hθ), Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  have hsphere : ∀ w ∈ Metric.sphere (gridPtBW (Complex.exp 1) s.1 s.2) 1,
      ‖auxFunBW (Complex.exp 1) p w‖ ≤ Bc * (1 / ((m : ℝ) + 1)) ^ (S1 * S2 * T0) := fun w hw => by
    have hdist : ‖w - gridPtBW (Complex.exp 1) s.1 s.2‖ = 1 := by simpa [Metric.mem_sphere, Complex.dist_eq] using hw
    have hw_norm : ‖w‖ ≤ rRad := by
      have htri := norm_add_le (w - gridPtBW (Complex.exp 1) s.1 s.2) (gridPtBW (Complex.exp 1) s.1 s.2)
      rw [sub_add_cancel] at htri; have hs_le := norm_gridPtBW_le s.1.isLt.le s.2.isLt.le; dsimp [rRad]; push_cast; linarith
    have hsch := PiTower.TijdemanZeroEstimate.schwarz_interpolation_bound_mult
      (differentiable_auxFunBW (Complex.exp 1) p) Z (fun _ => T0)
      (fun c hc j hj => by obtain ⟨s', _, rfl⟩ := Finset.mem_image.mp hc; exact hzero ⟨j, hj⟩ s')
      hrpos.le hRm hBc
      (fun c hc => by obtain ⟨s', _, rfl⟩ := Finset.mem_image.mp hc
                      have := norm_gridPtBW_le s'.1.isLt.le s'.2.isLt.le; dsimp [rRad]; push_cast; linarith)
      hw_norm hcirc
    have hratio : (2 * rRad) / (R - rRad) = 1 / ((m : ℝ) + 1) := by
      have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      rw [show R - rRad = 2 * ((m : ℝ) + 1) * rRad by dsimp [R, rRad]; push_cast; ring]
      field_simp [hrpos.ne', hmpos.ne']
    rwa [hratio, Finset.sum_const, smul_eq_mul, hZcard] at hsch
  have hcauchy : ‖iteratedDeriv (t : ℕ) (auxFunBW (Complex.exp 1) p) (gridPtBW (Complex.exp 1) s.1 s.2)‖ ≤
      ((t : ℕ).factorial : ℝ) * (Bc * (1 / ((m : ℝ) + 1)) ^ (S1 * S2 * T0)) := by
    simpa using Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (t : ℕ) one_pos
      (differentiable_auxFunBW (Complex.exp 1) p).differentiableOn.diffContOnCl hsphere
  have htfac : ((t : ℕ).factorial : ℝ) ≤ (T1.factorial : ℝ) := by exact_mod_cast Nat.factorial_le t.isLt.le
  have h1 : ‖iteratedDeriv (t : ℕ) (auxFunBW (Complex.exp 1) p) (gridPtBW (Complex.exp 1) s.1 s.2)‖ ≤
      (T1.factorial : ℝ) * Bc * (1 / ((m : ℝ) + 1)) ^ (S1 * S2 * T0) := by
    have hnn : 0 ≤ Bc * (1 / ((m : ℝ) + 1)) ^ (S1 * S2 * T0) := by positivity
    exact hcauchy.trans (by nlinarith)
  calc _ ≤ ((T1.factorial : ℝ) * Bc * (1 / ((m : ℝ) + 1)) ^ (S1 * S2 * T0)) * ((m : ℝ) + 1) ^ (S1 * S2 * T0) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (T1.factorial : ℝ) * Bc := by
        rw [mul_assoc, ← mul_pow, show (1 / ((m : ℝ) + 1)) * ((m : ℝ) + 1) = 1 by field_simp, one_pow, mul_one]

private def finalNatBW (D b₀ h ρn L0 L1 S1 S2 T0 T1 m : ℕ) : ℕ :=
  let δ := L0 + T0 + L1 * S2
  let δ₁ := L0 + T1 + L1 * S2
  let Lp := (δ + 1) * ((L0 + 1) * (L1 + 1) ^ 2 * (δ + 1) * wordLenBW D h L0 L1 S1 S2 T0)
  let Hξ := (L0 + 1) * (L1 + 1) ^ 2 * (Lp * wordLenBW D h L0 L1 S1 S2 T1)
  b₀ ^ expExpBound L1 S1 S2 *
    (T1.factorial * ((L0 + 1) * (L1 + 1) ^ 2 * (Lp * 3 ^ δ) *
      ((2 * m + 3) * (3 * S1 + S2 + 1)) ^ L0 *
      3 ^ (4 * L1 * ((2 * m + 3) * (3 * S1 + S2 + 1))))) *
    (D.factorial * Hξ ^ D * 3 ^ (D * (δ + δ₁)) * ρn)

private theorem core_step_bw {D b₀ h ρn : ℕ} {β : Fin D → ℂ}
    (hD : 1 ≤ D) (hb₀ : 1 ≤ b₀) (hb₀h : b₀ ≤ h) (hh : 1 ≤ h)
    (hβ : ∀ q : Fin D → ℤ[X], ∑ i, aeval (Complex.exp 1) (q i) * β i = 0 → ∀ i, q i = 0)
    (k0 : Fin D) (hρ : ∑ j, ‖β j‖ ≤ (ρn : ℝ) * ‖β k0‖)
    (hr₁ : Rep (Complex.exp 1) β (C (b₀ : ℤ)) 1 0 h (Complex.exp (Complex.exp 1)))
    (hr₂ : Rep (Complex.exp 1) β (C (b₀ : ℤ)) 1 0 h (Complex.exp (Complex.exp 1 ^ 2)))
    {L0 L1 S1 S2 T0 T1 m : ℕ} (hL0 : 1 ≤ L0) (hL1 : 1 ≤ L1) (hS1 : 1 ≤ S1) (hS2 : 1 ≤ S2) (hT0 : 1 ≤ T0)
    (hcount : 2 * (S1 * S2 * T0 * D ^ 2 * (2 * (L0 + T0 + L1 * S2) + 1)) ≤
      (L0 + 1) * (L1 + 1) ^ 2 * (L0 + T0 + L1 * S2 + 1))
    (htij : (5 / 2 : ℝ) * (((L1 + 1) ^ 2 * (L0 + 1) : ℕ) : ℝ) +
      9 * (3 * (S1 : ℝ) + (S2 : ℝ)) * (4 * (L1 : ℝ)) < ((S1 * S2 * T1 : ℕ) : ℝ)) :
    ∃ P : ℤ[X], P ≠ 0 ∧
      P.natDegree ≤ D * ((L0 + T0 + L1 * S2) + (L0 + T1 + L1 * S2)) ∧
      polyLen P ≤ D.factorial * ((L0 + 1) * (L1 + 1) ^ 2 *
        ((L0 + T0 + L1 * S2 + 1) * ((L0 + 1) * (L1 + 1) ^ 2 * (L0 + T0 + L1 * S2 + 1) *
          wordLenBW D h L0 L1 S1 S2 T0) * wordLenBW D h L0 L1 S1 S2 T1)) ^ D ∧
      ‖aeval (Complex.exp 1) P‖ * ((m : ℝ) + 1) ^ (S1 * S2 * T0) ≤
        (finalNatBW D b₀ h ρn L0 L1 S1 S2 T0 T1 m : ℝ) := by
  classical
  set θ := Complex.exp 1; set δ := L0 + T0 + L1 * S2; set δ₁ := L0 + T1 + L1 * S2; set E := expExpBound L1 S1 S2
  have hθ : Transcendental ℚ θ := PiTower.GeometricGridGelfondQuartic.transcendental_exp_one_complex
  have hbne : (C (b₀ : ℤ) : ℤ[X]) ≠ 0 := Polynomial.C_ne_zero.mpr (Int.ofNat_ne_zero.mpr (by omega))
  have hbθ : aeval θ (C (b₀ : ℤ)) ≠ 0 := aeval_ne_zero_of_transcendental hθ hbne
  have hβk : β k0 ≠ 0 := beta_ne_zero hβ k0
  have hDh : 0 < (D * h) ^ E := Nat.pow_pos (Nat.mul_pos hD hh)
  have hS : 1 ≤ S1 + S2 := by omega
  have hB0 : 1 ≤ wordLenBW D h L0 L1 S1 S2 T0 := by
    unfold wordLenBW; exact Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (Nat.mul_pos hD hDh))
  have hB1 : 1 ≤ wordLenBW D h L0 L1 S1 S2 T1 := by
    unfold wordLenBW; exact Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (Nat.mul_pos hD hDh))
  have hw0 : ∀ (t : Fin T0) (s : Fin S1 × Fin S2)
      (lam : Fin (L0 + 1) × (Fin (L1 + 1) × Fin (L1 + 1))),
      Rep θ β (C (b₀ : ℤ)) E δ (wordLenBW D h L0 L1 S1 S2 T0)
        (iteratedDeriv (t : ℕ) (fun w : ℂ => w ^ (lam.1 : ℕ) * Complex.exp (freqBW θ (lam.2.1, lam.2.2) * w))
          (gridPtBW θ s.1 s.2)) := fun t s lam => by
    simpa [freqBW, gridPtBW, θ] using rep_deriv_monomial_bw hD hb₀h hr₁ hr₂ hL0 hL1 hS
      t.isLt.le (Nat.lt_succ_iff.mp lam.1.isLt) (Nat.lt_succ_iff.mp lam.2.1.isLt)
      (Nat.lt_succ_iff.mp lam.2.2.isLt) s.1.isLt.le s.2.isLt.le
  obtain ⟨p, hpne, hpdeg, hplen, hpzero⟩ := siegel_step_bw hw0 hS1 hS2 hT0 hD hB0 hcount
  have hzero : ∀ (t : Fin T0) (s : Fin S1 × Fin S2), iteratedDeriv (t : ℕ) (auxFunBW θ p) (gridPtBW θ s.1 s.2) = 0 :=
    fun t s => (mul_eq_zero.mp ((mul_eq_zero.mp (hpzero t s k0)).resolve_right hβk)).resolve_left (pow_ne_zero _ hbθ)
  obtain ⟨t₁, s₁, hs₁⟩ := exists_deriv_grid_ne_zero_bw hpne htij
  set Lp : ℕ := (δ + 1) * ((L0 + 1) * (L1 + 1) ^ 2 * (δ + 1) * wordLenBW D h L0 L1 S1 S2 T0)
  have hpnorm : ∀ lam, ‖aeval θ (p lam)‖ ≤ (Lp : ℝ) * (3 : ℝ) ^ δ := fun lam =>
    (norm_aeval_le_polyLen θ (p lam) (by norm_num) norm_exp_one_le_three (hpdeg lam)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hplen lam) (by positivity))
  set Rm : ℝ := (((2 * m + 3) * (3 * S1 + S2 + 1) : ℕ) : ℝ)
  have hRm : 1 ≤ Rm := by
    have : 1 ≤ (2 * m + 3) * (3 * S1 + S2 + 1) := Nat.mul_pos (by omega) (by omega)
    dsimp [Rm]; exact_mod_cast this
  set Bc : ℝ := (((L0 + 1) * (L1 + 1) ^ 2 : ℕ) : ℝ) * ((Lp : ℝ) * (3 : ℝ) ^ δ) * Rm ^ L0 * Real.exp (4 * (L1 : ℝ) * Rm)
  have hsch := schwarz_cauchy_bound_bw hzero (by dsimp [Bc, Rm]; positivity)
    (fun w hw => norm_auxFunBW_le hpnorm hRm (le_of_eq hw)) t₁ s₁
  set ξ : ℂ := iteratedDeriv (t₁ : ℕ) (auxFunBW θ p) (gridPtBW θ s₁.1 s₁.2)
  have hξrep : Rep θ β (C (b₀ : ℤ)) E (δ + δ₁)
      ((L0 + 1) * (L1 + 1) ^ 2 * (Lp * wordLenBW D h L0 L1 S1 S2 T1)) ξ := by
    dsimp [ξ]; rw [iteratedDeriv_auxFunBW]
    have h1 := rep_sum (θ := θ) (β := β) (b := C (b₀ : ℤ))
      (Finset.univ : Finset (Fin (L0 + 1) × (Fin (L1 + 1) × Fin (L1 + 1))))
      (fun lam => aeval θ (p lam) * iteratedDeriv (t₁ : ℕ)
        (fun w : ℂ => w ^ (lam.1 : ℕ) * Complex.exp (freqBW θ (lam.2.1, lam.2.2) * w)) (gridPtBW θ s₁.1 s₁.2))
      (T := E) (d := δ + δ₁) (h := Lp * wordLenBW D h L0 L1 S1 S2 T1) (fun lam _ => by
        have hm_rep : Rep θ β (C (b₀ : ℤ)) E δ₁ (wordLenBW D h L0 L1 S1 S2 T1)
            (iteratedDeriv (t₁ : ℕ) (fun w : ℂ => w ^ (lam.1 : ℕ) * Complex.exp (freqBW θ (lam.2.1, lam.2.2) * w))
              (gridPtBW θ s₁.1 s₁.2)) := by
          simpa [freqBW, gridPtBW, θ] using rep_deriv_monomial_bw hD hb₀h hr₁ hr₂ hL0 hL1 hS
            t₁.isLt.le (Nat.lt_succ_iff.mp lam.1.isLt) (Nat.lt_succ_iff.mp lam.2.1.isLt)
            (Nat.lt_succ_iff.mp lam.2.2.isLt) s₁.1.isLt.le s₁.2.isLt.le
        exact (hm_rep.poly_mul (p lam)).mono (Nat.add_le_add_right (hpdeg lam) _) (Nat.mul_le_mul_right _ (hplen lam)))
    rwa [show (Finset.univ : Finset (Fin (L0 + 1) × (Fin (L1 + 1) × Fin (L1 + 1)))).card =
      (L0 + 1) * (L1 + 1) ^ 2 by simp [Fintype.card_prod, Fintype.card_fin]; ring] at h1
  have hLp1 : 1 ≤ Lp := Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (by positivity) hB0))
  have hhF : 1 ≤ (L0 + 1) * (L1 + 1) ^ 2 * (Lp * wordLenBW D h L0 L1 S1 S2 T1) :=
    Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (Nat.mul_pos hLp1 hB1))
  obtain ⟨P, hPne, hPdeg, hPlen, hPnorm⟩ :=
    norm_step hθ hbne hβ hhF hs₁ hξrep (by norm_num) norm_exp_one_le_three k0
  refine ⟨P, hPne, hPdeg, hPlen, ?_⟩
  set C_norm : ℝ := (((D.factorial * ((L0 + 1) * (L1 + 1) ^ 2 * (Lp * wordLenBW D h L0 L1 S1 S2 T1)) ^ D : ℕ) : ℝ) *
    (3 : ℝ) ^ (D * (δ + δ₁)) * (ρn : ℝ))
  have h2 : ‖aeval θ P‖ ≤ ‖aeval θ (C (b₀ : ℤ))‖ ^ E * ‖ξ‖ * C_norm :=
    le_of_mul_le_mul_right (hPnorm.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hρ (by positivity)) (by positivity)) (by dsimp [C_norm]; ring))) (norm_pos_iff.mpr hβk)
  have hbnorm : ‖aeval θ (C (b₀ : ℤ))‖ = (b₀ : ℝ) := by simp
  have hexp3 : Real.exp (4 * (L1 : ℝ) * Rm) ≤ ((3 ^ (4 * L1 * ((2 * m + 3) * (3 * S1 + S2 + 1))) : ℕ) : ℝ) := by
    have h3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    rw [show 4 * (L1 : ℝ) * Rm = ((4 * L1 * ((2 * m + 3) * (3 * S1 + S2 + 1)) : ℕ) : ℝ) * 1 by
      dsimp [Rm]; push_cast; ring, Real.exp_nat_mul]
    push_cast; exact pow_le_pow_left₀ (Real.exp_pos 1).le h3 _
  have hBc_le : Bc ≤ (((((L0 + 1) * (L1 + 1) ^ 2 * (Lp * 3 ^ δ) * ((2 * m + 3) * (3 * S1 + S2 + 1)) ^ L0 *
      3 ^ (4 * L1 * ((2 * m + 3) * (3 * S1 + S2 + 1)))) : ℕ)) : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hexp3 (by positivity :
      0 ≤ (((L0 + 1) * (L1 + 1) ^ 2 : ℕ) : ℝ) * ((Lp : ℝ) * (3 : ℝ) ^ δ) * Rm ^ L0)
    refine hmul.trans_eq ?_; dsimp [Rm]; push_cast; ring
  calc ‖aeval θ P‖ * ((m : ℝ) + 1) ^ (S1 * S2 * T0)
      ≤ ‖aeval θ (C (b₀ : ℤ))‖ ^ E * (‖ξ‖ * ((m : ℝ) + 1) ^ (S1 * S2 * T0)) * C_norm := by
        linarith only [mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ ((m : ℝ) + 1) ^ (S1 * S2 * T0))]
    _ ≤ (b₀ : ℝ) ^ E * ((T1.factorial : ℝ) * Bc) * C_norm := by
        rw [hbnorm]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsch (by positivity)) (by positivity)
    _ ≤ (finalNatBW D b₀ h ρn L0 L1 S1 S2 T0 T1 m : ℝ) := by
        have hstep : (b₀ : ℝ) ^ E * ((T1.factorial : ℝ) * Bc) * C_norm ≤
            (b₀ : ℝ) ^ E * ((T1.factorial : ℝ) * (((((L0 + 1) * (L1 + 1) ^ 2 * (Lp * 3 ^ δ) *
              ((2 * m + 3) * (3 * S1 + S2 + 1)) ^ L0 *
              3 ^ (4 * L1 * ((2 * m + 3) * (3 * S1 + S2 + 1)))) : ℕ)) : ℝ)) * C_norm := by gcongr
        refine hstep.trans_eq ?_; dsimp only [finalNatBW, δ, δ₁, E, Lp, C_norm]; push_cast; ring

/- ## Section 5: Integer Schedule, `EBNm` Bookkeeping, and `core_seq_bw` -/

private def EBNm (l p : ℕ) (f : ℕ → ℕ) : Prop := ∃ W : ℕ, ∀ u : ℕ, 1 ≤ u → f u ≤ W ^ ((l * u) ^ p)
private theorem ebnm_const {l p : ℕ} (hl : 1 ≤ l) (c : ℕ) : EBNm l p (fun _ => c) :=
  ⟨c + 1, fun u hu => (Nat.le_succ c).trans (Nat.le_self_pow (by positivity) (c + 1))⟩
private theorem ebnm_mul {l p : ℕ} {f g : ℕ → ℕ} (hf : EBNm l p f) (hg : EBNm l p g) :
    EBNm l p (fun u => f u * g u) := by
  obtain ⟨W, hW⟩ := hf; obtain ⟨V, hV⟩ := hg
  exact ⟨W * V, fun u hu => by rw [mul_pow]; exact Nat.mul_le_mul (hW u hu) (hV u hu)⟩
private theorem ebnm_pow {l p : ℕ} {f : ℕ → ℕ} (hf : EBNm l p f) (k : ℕ) : EBNm l p (fun u => f u ^ k) := by
  obtain ⟨W, hW⟩ := hf
  exact ⟨W ^ k, fun u hu => by rw [← pow_mul, mul_comm, pow_mul]; exact Nat.pow_le_pow_left (hW u hu) k⟩
private theorem ebnm_const_pow {l p : ℕ} (c : ℕ) {e : ℕ → ℕ} (k : ℕ)
    (he : ∀ u, 1 ≤ u → e u ≤ k * (l * u) ^ p) : EBNm l p (fun u => c ^ e u) :=
  ⟨(c + 1) ^ k, fun u hu => by
    rw [← pow_mul]; exact (Nat.pow_le_pow_left (Nat.le_succ c) _).trans (Nat.pow_le_pow_right (Nat.succ_pos c) (he u hu))⟩
private theorem ebnm_poly {l p : ℕ} (hl : 1 ≤ l) (hp : 1 ≤ p) {f : ℕ → ℕ} (c k : ℕ)
    (hf : ∀ u, 1 ≤ u → f u ≤ c * (l * u) ^ k) : EBNm l p f :=
  ⟨(c + 1) * 2 ^ k, fun u hu => by
    rw [mul_pow]; have hm1 : 1 ≤ l * u := Nat.mul_pos hl hu
    have h1 : (l * u) ^ k ≤ (2 ^ k) ^ ((l * u) ^ p) :=
      calc (l * u) ^ k ≤ (2 ^ (l * u)) ^ k := Nat.pow_le_pow_left Nat.lt_two_pow_self.le k
        _ ≤ (2 ^ ((l * u) ^ p)) ^ k :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) (Nat.le_self_pow (by omega) _)) k
        _ = (2 ^ k) ^ ((l * u) ^ p) := by rw [← pow_mul, mul_comm, pow_mul]
    exact (hf u hu).trans (Nat.mul_le_mul ((Nat.le_succ c).trans (Nat.le_self_pow (by positivity) _)) h1)⟩
private theorem ebnm_of_le {l p q : ℕ} (hl : 1 ≤ l) (hpq : p ≤ q) {f : ℕ → ℕ} (hf : EBNm l p f) : EBNm l q f := by
  obtain ⟨W, hW⟩ := hf
  exact ⟨W + 1, fun u hu => (hW u hu).trans ((Nat.pow_le_pow_left (Nat.le_succ W) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos W) (Nat.pow_le_pow_right (Nat.mul_pos hl hu) hpq)))⟩
private theorem ebnm3_m_add_one_pow_sq (l a : ℕ) : EBNm l 3 (fun u => (l * u + 1) ^ (a * (l * u) ^ 2)) :=
  ⟨2 ^ a, fun u _ => (Nat.pow_le_pow_left (Nat.succ_le_of_lt Nat.lt_two_pow_self) _).trans
    (le_of_eq (by rw [← pow_mul, ← pow_mul, show l * u * (a * (l * u) ^ 2) = a * (l * u) ^ 3 by ring]))⟩

private theorem ebnm3_poly_pow_sq {l : ℕ} (hl : 1 ≤ l) {f e : ℕ → ℕ} (c k a : ℕ)
    (hf : ∀ u, 1 ≤ u → f u ≤ c * (l * u) ^ k) (he : ∀ u, 1 ≤ u → e u ≤ a * (l * u) ^ 2) :
    EBNm l 3 (fun u => f u ^ e u) :=
  ⟨(c + 1) ^ a * 2 ^ (k * a), fun u hu => by
    have hm1 : 1 ≤ l * u := Nat.mul_pos hl hu
    have hbase : f u ≤ (c + 1) * (l * u) ^ k := (hf u hu).trans (Nat.mul_le_mul_right _ (Nat.le_succ c))
    have hm23 : (l * u) ^ 2 ≤ (l * u) ^ 3 := Nat.pow_le_pow_right hm1 (by norm_num)
    calc f u ^ e u ≤ ((c + 1) * (l * u) ^ k) ^ e u := Nat.pow_le_pow_left hbase _
      _ ≤ ((c + 1) * (l * u) ^ k) ^ (a * (l * u) ^ 2) := Nat.pow_le_pow_right (by positivity) (he u hu)
      _ = (c + 1) ^ (a * (l * u) ^ 2) * (l * u) ^ (k * (a * (l * u) ^ 2)) := by rw [mul_pow, ← pow_mul]
      _ ≤ (c + 1) ^ (a * (l * u) ^ 3) * (2 ^ (l * u)) ^ (k * (a * (l * u) ^ 2)) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.succ_pos c) (Nat.mul_le_mul_left _ hm23))
            (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
      _ = ((c + 1) ^ a * 2 ^ (k * a)) ^ ((l * u) ^ 3) := by
          rw [mul_pow ((c + 1) ^ a) (2 ^ (k * a)) ((l * u) ^ 3),
            ← pow_mul (c + 1) a ((l * u) ^ 3), ← pow_mul 2 (l * u) _, ← pow_mul 2 (k * a) _,
            show l * u * (k * (a * (l * u) ^ 2)) = k * a * (l * u) ^ 3 by ring]⟩

private theorem count_ok_bw (D c1 u : ℕ) :
    let c := c1 ^ 2; let l := 2 * D * c1; let m := l * u
    2 * (c * l * m * u * m ^ 2 * D ^ 2 * (2 * (m ^ 2 + m ^ 2 + l * m * u) + 1)) ≤
      (m ^ 2 + 1) * (l * m + 1) ^ 2 * (m ^ 2 + m ^ 2 + l * m * u + 1) := by
  intro c l m
  have h1 : 2 * (c * l * m * u * m ^ 2 * D ^ 2 * (2 * (m ^ 2 + m ^ 2 + l * m * u) + 1)) +
      2 * (c * m ^ 4 * D ^ 2) = m ^ 2 * (l * m) ^ 2 * (m ^ 2 + m ^ 2 + l * m * u + 1) := by
    dsimp [m, c, l]; ring
  calc _ ≤ m ^ 2 * (l * m) ^ 2 * (m ^ 2 + m ^ 2 + l * m * u + 1) := Nat.le.intro h1
    _ ≤ (m ^ 2 + 1) * (l * m + 1) ^ 2 * (m ^ 2 + m ^ 2 + l * m * u + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_left (Nat.le_succ _) 2))

private theorem tijdeman_ok_bw (D c1 u : ℕ) (hD : 1 ≤ D) (hc1 : 1 ≤ c1) (hu : 1 ≤ u) :
    let c := c1 ^ 2; let l := 2 * D * c1; let m := l * u; let M0 := 80 * D ^ 2 + 145
    (5 / 2 : ℝ) * (((l * m + 1) ^ 2 * (m ^ 2 + 1) : ℕ) : ℝ) +
        9 * (3 * ((c * l * m : ℕ) : ℝ) + (u : ℝ)) * (4 * ((l * m : ℕ) : ℝ)) <
      (((c * l * m) * u * (M0 * m ^ 2) : ℕ) : ℝ) := by
  intro c l m M0
  have hl1 : 1 ≤ l := by dsimp [l]; nlinarith [Nat.mul_pos hD hc1]
  have hm1 : 1 ≤ m := Nat.mul_pos hl1 hu; have hc1' : 1 ≤ c := Nat.one_le_pow 2 c1 hc1
  have hL0 : m ^ 2 + 1 ≤ 2 * m ^ 2 := by nlinarith [Nat.one_le_pow 2 m hm1]
  have hL1 : (l * m + 1) ^ 2 ≤ 4 * l ^ 2 * m ^ 2 :=
    (Nat.pow_le_pow_left (by nlinarith [Nat.mul_pos hl1 hm1] : l * m + 1 ≤ 2 * (l * m)) 2).trans (le_of_eq (by ring))
  have hl2c : l ^ 2 = 4 * D ^ 2 * c := by dsimp [l, c]; ring
  have hl2m2 : l ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (by dsimp [m]; exact Nat.le_mul_of_pos_right l hu) 2
  have huS1 : u ≤ c * l * m :=
    (Nat.le_mul_of_pos_left u hl1).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos hc1' hl1))
  have hnat : 5 * ((l * m + 1) ^ 2 * (m ^ 2 + 1)) + 18 * (3 * (c * l * m) + u) * (4 * (l * m)) <
      2 * (c * l * m * u * (M0 * m ^ 2)) := by
    have hA : 5 * ((l * m + 1) ^ 2 * (m ^ 2 + 1)) ≤ 160 * D ^ 2 * c * m ^ 4 :=
      calc _ ≤ 5 * (4 * l ^ 2 * m ^ 2 * (2 * m ^ 2)) := Nat.mul_le_mul_left 5 (Nat.mul_le_mul hL1 hL0)
        _ = 160 * D ^ 2 * c * m ^ 4 := by rw [hl2c]; ring
    have hB : 18 * (3 * (c * l * m) + u) * (4 * (l * m)) ≤ 288 * c * m ^ 4 :=
      calc _ ≤ 18 * (4 * (c * l * m)) * (4 * (l * m)) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
        _ = 288 * c * (l ^ 2 * m ^ 2) := by ring
        _ ≤ 288 * c * (m ^ 2 * m ^ 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hl2m2)
        _ = 288 * c * m ^ 4 := by ring
    have hcm4 : 0 < c * m ^ 4 := by positivity
    calc _ ≤ (160 * D ^ 2 + 288) * c * m ^ 4 := by linarith only [hA, hB]
      _ < (160 * D ^ 2 + 290) * c * m ^ 4 := by nlinarith
      _ = 2 * (c * l * m * u * (M0 * m ^ 2)) := by dsimp [M0, m]; ring
  have hreal : (5 : ℝ) * (((l * m + 1) ^ 2 * (m ^ 2 + 1) : ℕ) : ℝ) +
      18 * (3 * ((c * l * m : ℕ) : ℝ) + (u : ℝ)) * (4 * ((l * m : ℕ) : ℝ)) <
      2 * (((c * l * m) * u * (M0 * m ^ 2) : ℕ) : ℝ) := by exact_mod_cast hnat
  linarith

private theorem wordLenBW_sched_le (D h c1 A_T : ℕ) (hD : 1 ≤ D) (hc1 : 1 ≤ c1) :
    let c := c1 ^ 2; let l := 2 * D * c1
    ∃ W : ℕ, ∀ u : ℕ, 1 ≤ u →
      let m := l * u
      wordLenBW D h (m ^ 2) (l * m) (c * l * m) u (A_T * m ^ 2) ≤
        (m + 1) ^ ((A_T + 3) * m ^ 2) * W ^ (m ^ 2) := by
  intro c l
  let W : ℕ := (A_T + 1) * 4 * 2 ^ A_T * (c * l + 1) * (2 * l) ^ A_T * (D + 1) * (D * h) ^ (2 * c * l ^ 2 + 1)
  refine ⟨W, fun u hu => ?_⟩; intro m
  have hl1 : 1 ≤ l := by dsimp [l]; exact Nat.mul_pos (Nat.mul_pos (by norm_num) hD) hc1
  have hm1 : 1 ≤ m := Nat.mul_pos hl1 hu; have hm2 : m ^ 2 ≠ 0 := by positivity
  have hT_fac : A_T * m ^ 2 + 1 ≤ ((A_T + 1) * 4) ^ (m ^ 2) := by
    have hm_sq : m ^ 2 ≤ 4 ^ (m ^ 2) :=
      calc m ^ 2 ≤ (2 ^ m) ^ 2 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2
        _ = (2 ^ 2) ^ m := by rw [← pow_mul, mul_comm, pow_mul]
        _ ≤ 4 ^ (m ^ 2) := by norm_num; exact Nat.pow_le_pow_right (by norm_num) (Nat.le_self_pow (by norm_num) m)
    exact (by nlinarith [Nat.one_le_pow 2 m hm1] : A_T * m ^ 2 + 1 ≤ (A_T + 1) * m ^ 2).trans
      ((Nat.mul_le_mul (Nat.le_self_pow hm2 (A_T + 1)) hm_sq).trans (le_of_eq (mul_pow _ _ _).symm))
  have hm2_pow : (m ^ 2) ^ (m ^ 2) ≤ (m + 1) ^ (2 * m ^ 2) :=
    (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.le_succ m) 2) _).trans (le_of_eq (by rw [← pow_mul]))
  have hS_pow : (c * l * m + u) ^ (m ^ 2) ≤ (c * l + 1) ^ (m ^ 2) * (m + 1) ^ (m ^ 2) :=
    calc (c * l * m + u) ^ (m ^ 2) ≤ ((c * l + 1) * m) ^ (m ^ 2) :=
          Nat.pow_le_pow_left (by rw [add_mul, one_mul]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_left u hl1) _) _
      _ = (c * l + 1) ^ (m ^ 2) * m ^ (m ^ 2) := mul_pow _ _ _
      _ ≤ (c * l + 1) ^ (m ^ 2) * (m + 1) ^ (m ^ 2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ m) _)
  have hL1_pow : (2 * (l * m)) ^ (A_T * m ^ 2) ≤ ((2 * l) ^ A_T) ^ (m ^ 2) * (m + 1) ^ (A_T * m ^ 2) := by
    rw [show 2 * (l * m) = (2 * l) * m by ring, mul_pow, pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ m) _)
  have hDh_pow : D * (D * h) ^ expExpBound (l * m) (c * l * m) u ≤
      ((D + 1) * (D * h) ^ (2 * c * l ^ 2 + 1)) ^ (m ^ 2) := by
    rw [show expExpBound (l * m) (c * l * m) u = (2 * c * l ^ 2 + 1) * m ^ 2 by unfold expExpBound; dsimp [m]; ring,
      pow_mul (D * h) _ (m ^ 2), mul_pow (D + 1) _ (m ^ 2)]
    exact Nat.mul_le_mul_right _ ((Nat.le_succ D).trans (Nat.le_self_pow hm2 (D + 1)))
  unfold wordLenBW
  calc _ ≤ ((A_T + 1) * 4) ^ (m ^ 2) * (2 ^ A_T) ^ (m ^ 2) * (m + 1) ^ (2 * m ^ 2) *
          ((c * l + 1) ^ (m ^ 2) * (m + 1) ^ (m ^ 2)) * (((2 * l) ^ A_T) ^ (m ^ 2) * (m + 1) ^ (A_T * m ^ 2)) *
          ((D + 1) * (D * h) ^ (2 * c * l ^ 2 + 1)) ^ (m ^ 2) := by rw [← pow_mul 2 A_T (m ^ 2)]; gcongr
    _ = ((m + 1) ^ (2 * m ^ 2) * (m + 1) ^ (m ^ 2) * (m + 1) ^ (A_T * m ^ 2)) *
          ((((A_T + 1) * 4) ^ (m ^ 2) * (2 ^ A_T) ^ (m ^ 2) * (c * l + 1) ^ (m ^ 2) *
            ((2 * l) ^ A_T) ^ (m ^ 2)) * ((D + 1) * (D * h) ^ (2 * c * l ^ 2 + 1)) ^ (m ^ 2)) := by ring
    _ = (m + 1) ^ ((A_T + 3) * m ^ 2) * W ^ (m ^ 2) := by
        rw [← pow_add, ← pow_add, show 2 * m ^ 2 + m ^ 2 + A_T * m ^ 2 = (A_T + 3) * m ^ 2 by ring]
        simp only [W, mul_pow]; ring

private theorem lenBound_sched_bw (D h c1 : ℕ) (hD : 1 ≤ D) (hc1 : 1 ≤ c1) :
    let c := c1 ^ 2; let l := 2 * D * c1; let M0 := 80 * D ^ 2 + 145
    ∃ W_len : ℕ, ∀ u : ℕ, 1 ≤ u →
      let m := l * u
      D.factorial * ((m ^ 2 + 1) * (l * m + 1) ^ 2 *
        ((m ^ 2 + m ^ 2 + l * m * u + 1) * ((m ^ 2 + 1) * (l * m + 1) ^ 2 * (m ^ 2 + m ^ 2 + l * m * u + 1) *
          wordLenBW D h (m ^ 2) (l * m) (c * l * m) u (m ^ 2)) *
          wordLenBW D h (m ^ 2) (l * m) (c * l * m) u (M0 * m ^ 2))) ^ D ≤
        (m + 1) ^ (D * (M0 + 7) * m ^ 2) * W_len ^ (m ^ 2) := by
  intro c l M0
  have hl1 : 1 ≤ l := by dsimp [l]; exact Nat.mul_pos (Nat.mul_pos (by norm_num) hD) hc1
  obtain ⟨W0, hW0⟩ := wordLenBW_sched_le D h c1 1 hD hc1
  obtain ⟨W1, hW1⟩ := wordLenBW_sched_le D h c1 M0 hD hc1
  have hL0 : EBNm l 2 (fun u => (l * u) ^ 2 + 1) :=
    ebnm_poly hl1 (by norm_num) 2 2 fun u hu => by nlinarith [Nat.one_le_pow 2 (l * u) (Nat.mul_pos hl1 hu)]
  have hL1 : EBNm l 2 (fun u => l * (l * u) + 1) :=
    ebnm_poly hl1 (by norm_num) (l + 1) 1 fun u hu => by nlinarith [Nat.mul_pos hl1 hu]
  have hδ : EBNm l 2 (fun u => (l * u) ^ 2 + (l * u) ^ 2 + l * (l * u) * u + 1) :=
    ebnm_poly hl1 (by norm_num) 4 2 fun u hu => by
      have hm : l * (l * u) * u = (l * u) ^ 2 := by ring
      rw [hm]; nlinarith [Nat.one_le_pow 2 (l * u) (Nat.mul_pos hl1 hu)]
  obtain ⟨Wp, hWp⟩ := ebnm_mul (ebnm_mul hL0 (ebnm_pow hL1 2))
    (ebnm_mul hδ (ebnm_mul (ebnm_mul hL0 (ebnm_pow hL1 2)) hδ))
  refine ⟨(D.factorial + 1) * (Wp * W0 * W1) ^ D, fun u hu => ?_⟩; intro m
  have hm2 : m ^ 2 ≠ 0 := by have := Nat.mul_pos hl1 hu; positivity
  have hw0 : wordLenBW D h (m ^ 2) (l * m) (c * l * m) u (m ^ 2) ≤ (m + 1) ^ (4 * m ^ 2) * W0 ^ (m ^ 2) := by
    simpa only [one_mul, show 1 + 3 = 4 by norm_num] using hW0 u hu
  have hw1 := hW1 u hu
  have hwp : (m ^ 2 + 1) * (l * m + 1) ^ 2 * ((m ^ 2 + m ^ 2 + l * m * u + 1) *
      ((m ^ 2 + 1) * (l * m + 1) ^ 2 * (m ^ 2 + m ^ 2 + l * m * u + 1))) ≤ Wp ^ (m ^ 2) := by
    simpa [m] using hWp u hu
  have hinner : (m ^ 2 + 1) * (l * m + 1) ^ 2 *
      ((m ^ 2 + m ^ 2 + l * m * u + 1) * ((m ^ 2 + 1) * (l * m + 1) ^ 2 * (m ^ 2 + m ^ 2 + l * m * u + 1) *
        wordLenBW D h (m ^ 2) (l * m) (c * l * m) u (m ^ 2)) *
        wordLenBW D h (m ^ 2) (l * m) (c * l * m) u (M0 * m ^ 2)) ≤
      (m + 1) ^ ((M0 + 7) * m ^ 2) * (Wp * W0 * W1) ^ (m ^ 2) :=
    calc _ = ((m ^ 2 + 1) * (l * m + 1) ^ 2 * ((m ^ 2 + m ^ 2 + l * m * u + 1) *
            ((m ^ 2 + 1) * (l * m + 1) ^ 2 * (m ^ 2 + m ^ 2 + l * m * u + 1)))) *
          (wordLenBW D h (m ^ 2) (l * m) (c * l * m) u (m ^ 2) *
            wordLenBW D h (m ^ 2) (l * m) (c * l * m) u (M0 * m ^ 2)) := by ring
      _ ≤ Wp ^ (m ^ 2) * (((m + 1) ^ (4 * m ^ 2) * W0 ^ (m ^ 2)) *
            ((m + 1) ^ ((M0 + 3) * m ^ 2) * W1 ^ (m ^ 2))) := Nat.mul_le_mul hwp (Nat.mul_le_mul hw0 hw1)
      _ = ((m + 1) ^ (4 * m ^ 2) * (m + 1) ^ ((M0 + 3) * m ^ 2)) *
            (Wp ^ (m ^ 2) * W0 ^ (m ^ 2) * W1 ^ (m ^ 2)) := by ring
      _ = (m + 1) ^ ((M0 + 7) * m ^ 2) * (Wp * W0 * W1) ^ (m ^ 2) := by
          rw [← pow_add, show 4 * m ^ 2 + (M0 + 3) * m ^ 2 = (M0 + 7) * m ^ 2 by ring, ← mul_pow, ← mul_pow]
  calc D.factorial * _ ^ D
      ≤ (D.factorial + 1) ^ (m ^ 2) * ((m + 1) ^ ((M0 + 7) * m ^ 2) * (Wp * W0 * W1) ^ (m ^ 2)) ^ D :=
        Nat.mul_le_mul ((Nat.le_succ _).trans (Nat.le_self_pow hm2 _)) (Nat.pow_le_pow_left hinner D)
    _ = (m + 1) ^ (D * (M0 + 7) * m ^ 2) * ((D.factorial + 1) * (Wp * W0 * W1) ^ D) ^ (m ^ 2) := by
        rw [mul_pow ((m + 1) ^ _) ((Wp * W0 * W1) ^ _) D,
          mul_pow (D.factorial + 1) ((Wp * W0 * W1) ^ D) (m ^ 2),
          ← pow_mul (m + 1) _ D, ← pow_mul (Wp * W0 * W1) _ D, ← pow_mul (Wp * W0 * W1) D _,
          show (M0 + 7) * m ^ 2 * D = D * (M0 + 7) * m ^ 2 by dsimp [m]; ring,
          show m ^ 2 * D = D * m ^ 2 by dsimp [m]; ring]; ring

private theorem ebn3_finalNatBW (D b₀ h ρn c1 : ℕ) (hD : 1 ≤ D) (hc1 : 1 ≤ c1) :
    let c := c1 ^ 2; let l := 2 * D * c1; let M0 := 80 * D ^ 2 + 145
    EBNm l 3 (fun u => let m := l * u; finalNatBW D b₀ h ρn (m ^ 2) (l * m) (c * l * m) u (m ^ 2) (M0 * m ^ 2) m) := by
  intro c l M0
  have hl1 : 1 ≤ l := by dsimp [l]; exact Nat.mul_pos (Nat.mul_pos (by norm_num) hD) hc1
  have hM0 : 1 ≤ M0 := by dsimp [M0]; omega
  have hE3 : ∀ u, 1 ≤ u → expExpBound (l * (l * u)) (c * l * (l * u)) u ≤ (2 * c * l ^ 2 + 1) * (l * u) ^ 3 :=
    fun u hu => by
      unfold expExpBound
      calc 2 * (l * (l * u)) * (c * l * (l * u)) + l * (l * u) * u = (2 * c * l ^ 2 + 1) * (l * u) ^ 2 := by ring
        _ ≤ (2 * c * l ^ 2 + 1) * (l * u) ^ 3 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.mul_pos hl1 hu) (by norm_num))
  have hδ3 : ∀ u, 1 ≤ u → (l * u) ^ 2 + (l * u) ^ 2 + l * (l * u) * u ≤ 3 * (l * u) ^ 3 := fun u hu => by
    have hm23 := Nat.pow_le_pow_right (Nat.mul_pos hl1 hu) (by norm_num : 2 ≤ 3)
    rw [show l * (l * u) * u = (l * u) ^ 2 by ring]; linarith
  have hL0 : EBNm l 3 (fun u => (l * u) ^ 2 + 1) := ebnm_of_le (p := 2) hl1 (by norm_num)
    (ebnm_poly hl1 (by norm_num) 2 2 fun u hu => by nlinarith [Nat.one_le_pow 2 (l * u) (Nat.mul_pos hl1 hu)])
  have hL1 : EBNm l 3 (fun u => l * (l * u) + 1) := ebnm_of_le (p := 2) hl1 (by norm_num)
    (ebnm_poly hl1 (by norm_num) (l + 1) 1 fun u hu => by nlinarith [Nat.mul_pos hl1 hu])
  have hδp : EBNm l 3 (fun u => (l * u) ^ 2 + (l * u) ^ 2 + l * (l * u) * u + 1) :=
    ebnm_of_le (p := 2) hl1 (by norm_num) (ebnm_poly hl1 (by norm_num) 4 2 fun u hu => by
      rw [show l * (l * u) * u = (l * u) ^ 2 by ring]; nlinarith [Nat.one_le_pow 2 (l * u) (Nat.mul_pos hl1 hu)])
  have hw_ebn : ∀ A_T : ℕ,
      EBNm l 3 (fun u => wordLenBW D h ((l * u) ^ 2) (l * (l * u)) (c * l * (l * u)) u (A_T * (l * u) ^ 2)) :=
    fun A_T => by
      obtain ⟨W, hW⟩ := wordLenBW_sched_le D h c1 A_T hD hc1
      obtain ⟨W', hW'⟩ := ebnm_mul (ebnm3_m_add_one_pow_sq l (A_T + 3))
        (ebnm_of_le (p := 2) hl1 (by norm_num) (ebnm_const_pow W 1 fun u _ => by rw [one_mul]))
      exact ⟨W', fun u hu => (hW u hu).trans (hW' u hu)⟩
  have hLp : EBNm l 3 (fun u => ((l * u) ^ 2 + (l * u) ^ 2 + l * (l * u) * u + 1) *
      (((l * u) ^ 2 + 1) * (l * (l * u) + 1) ^ 2 * ((l * u) ^ 2 + (l * u) ^ 2 + l * (l * u) * u + 1) *
        wordLenBW D h ((l * u) ^ 2) (l * (l * u)) (c * l * (l * u)) u ((l * u) ^ 2))) := by
    have h1 := hw_ebn 1; simp only [one_mul] at h1
    exact ebnm_mul hδp (ebnm_mul (ebnm_mul (ebnm_mul hL0 (ebnm_pow hL1 2)) hδp) h1)
  have hTfac : EBNm l 3 (fun u => (M0 * (l * u) ^ 2).factorial) := by
    obtain ⟨W, hW⟩ := ebnm3_poly_pow_sq hl1 M0 2 M0 (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    exact ⟨W, fun u hu => (factorial_le_pow_self _ (Nat.mul_pos hM0
      (Nat.one_le_pow 2 _ (Nat.mul_pos hl1 hu)))).trans (hW u hu)⟩
  have hrad : ∀ u, 1 ≤ u → (2 * (l * u) + 3) * (3 * (c * l * (l * u)) + u + 1) ≤ (5 * (3 * c * l + 2)) * (l * u) ^ 2 :=
    fun u hu => by
      have hm1 : 1 ≤ l * u := Nat.mul_pos hl1 hu; have hu_le : u ≤ l * u := Nat.le_mul_of_pos_left u hl1
      calc (2 * (l * u) + 3) * (3 * (c * l * (l * u)) + u + 1)
          ≤ (5 * (l * u)) * ((3 * c * l + 2) * (l * u)) := Nat.mul_le_mul (by omega) (by nlinarith)
        _ = (5 * (3 * c * l + 2)) * (l * u) ^ 2 := by ring
  have hRadPow : EBNm l 3 (fun u => ((2 * (l * u) + 3) * (3 * (c * l * (l * u)) + u + 1)) ^ ((l * u) ^ 2)) :=
    ebnm3_poly_pow_sq hl1 (5 * (3 * c * l + 2)) 2 1 hrad (fun _ _ => by simp)
  have hRadExp : EBNm l 3 (fun u =>
      3 ^ (4 * (l * (l * u)) * ((2 * (l * u) + 3) * (3 * (c * l * (l * u)) + u + 1)))) :=
    ebnm_const_pow 3 (20 * l * (3 * c * l + 2)) fun u hu => by
      calc 4 * (l * (l * u)) * ((2 * (l * u) + 3) * (3 * (c * l * (l * u)) + u + 1))
          ≤ 4 * (l * (l * u)) * ((5 * (3 * c * l + 2)) * (l * u) ^ 2) := Nat.mul_le_mul_left _ (hrad u hu)
        _ = 20 * l * (3 * c * l + 2) * (l * u) ^ 3 := by ring
  have hHξ : EBNm l 3 (fun u => ((l * u) ^ 2 + 1) * (l * (l * u) + 1) ^ 2 *
      ((((l * u) ^ 2 + (l * u) ^ 2 + l * (l * u) * u + 1) *
        (((l * u) ^ 2 + 1) * (l * (l * u) + 1) ^ 2 * ((l * u) ^ 2 + (l * u) ^ 2 + l * (l * u) * u + 1) *
          wordLenBW D h ((l * u) ^ 2) (l * (l * u)) (c * l * (l * u)) u ((l * u) ^ 2))) *
        wordLenBW D h ((l * u) ^ 2) (l * (l * u)) (c * l * (l * u)) u (M0 * (l * u) ^ 2))) :=
    ebnm_mul (ebnm_mul hL0 (ebnm_pow hL1 2)) (ebnm_mul hLp (hw_ebn M0))
  unfold finalNatBW
  refine ebnm_mul (ebnm_mul (ebnm_const_pow b₀ (2 * c * l ^ 2 + 1) hE3)
    (ebnm_mul hTfac (ebnm_mul (ebnm_mul (ebnm_mul (ebnm_mul hL0 (ebnm_pow hL1 2))
      (ebnm_mul hLp (ebnm_const_pow 3 3 hδ3))) hRadPow) hRadExp)))
    (ebnm_mul (ebnm_mul (ebnm_mul (ebnm_const hl1 D.factorial) (ebnm_pow hHξ D))
      (ebnm_const_pow 3 (D * (3 + (M0 + 2))) fun u hu => by
        have hm23 := Nat.pow_le_pow_right (Nat.mul_pos hl1 hu) (by norm_num : 2 ≤ 3)
        rw [show D * ((l * u) ^ 2 + (l * u) ^ 2 + l * (l * u) * u +
            ((l * u) ^ 2 + M0 * (l * u) ^ 2 + l * (l * u) * u)) = D * (3 + (M0 + 2)) * (l * u) ^ 2 by
          rw [show l * (l * u) * u = (l * u) ^ 2 by ring]; ring]
        exact Nat.mul_le_mul_left _ hm23)) (ebnm_const hl1 ρn))

private theorem core_seq_bw {D b₀ h : ℕ} {β : Fin D → ℂ}
    (hD : 1 ≤ D) (hb₀ : 1 ≤ b₀) (hb₀h : b₀ ≤ h)
    (hβ : ∀ q : Fin D → ℤ[X], ∑ i, aeval (Complex.exp 1) (q i) * β i = 0 → ∀ i, q i = 0)
    (hr₁ : Rep (Complex.exp 1) β (C (b₀ : ℤ)) 1 0 h (Complex.exp (Complex.exp 1)))
    (hr₂ : Rep (Complex.exp 1) β (C (b₀ : ℤ)) 1 0 h (Complex.exp (Complex.exp 1 ^ 2))) :
    ∃ A_deg A_log : ℕ, 1 ≤ A_deg ∧ 1 ≤ A_log ∧ ∀ c1 : ℕ, 1 ≤ c1 →
      ∃ W_len W' : ℕ, ∀ u : ℕ, 1 ≤ u →
        let m := 2 * D * c1 * u
        ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ A_deg * m ^ 2 ∧
          polyLen P ≤ (m + 1) ^ (A_log * m ^ 2) * W_len ^ (m ^ 2) ∧
          ‖aeval (Complex.exp 1) P‖ * ((m : ℝ) + 1) ^ (c1 ^ 2 * m ^ 4) ≤ (W' : ℝ) ^ (m ^ 3) := by
  have hh1 : 1 ≤ h := hb₀.trans hb₀h
  obtain ⟨k0, -⟩ : ∃ k0 : Fin D, True := ⟨⟨0, hD⟩, trivial⟩
  set ρn : ℕ := ⌈(∑ j, ‖β j‖) / ‖β k0‖⌉₊
  have hρ : ∑ j, ‖β j‖ ≤ (ρn : ℝ) * ‖β k0‖ := (div_le_iff₀ (norm_pos_iff.mpr (beta_ne_zero hβ k0))).mp (Nat.le_ceil _)
  set M0 : ℕ := 80 * D ^ 2 + 145
  refine ⟨D * (M0 + 5), D * (M0 + 7), by dsimp [M0]; nlinarith, by dsimp [M0]; nlinarith, fun c1 hc1 => ?_⟩
  obtain ⟨W_len, hW_len⟩ := lenBound_sched_bw D h c1 hD hc1; obtain ⟨W', hW'⟩ := ebn3_finalNatBW D b₀ h ρn c1 hD hc1
  refine ⟨W_len, W', fun u hu => ?_⟩; intro m; set c := c1 ^ 2; set l := 2 * D * c1
  have hl1 : 1 ≤ l := by dsimp [l]; exact Nat.mul_pos (Nat.mul_pos (by norm_num) hD) hc1
  have hm1 : 1 ≤ m := by dsimp [m]; exact Nat.mul_pos hl1 hu
  have hL0 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm1
  have hS1 : 1 ≤ c * l * m := Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow 2 c1 hc1) hl1) hm1
  obtain ⟨P, hPne, hPdeg, hPlen, hPnorm⟩ := core_step_bw hD hb₀ hb₀h hh1 hβ k0 hρ hr₁ hr₂
    hL0 (Nat.mul_pos hl1 hm1) hS1 hu hL0 (count_ok_bw D c1 u) (tijdeman_ok_bw D c1 u hD hc1 hu)
  have hm_eq : m = l * u := by dsimp [m, l]
  have hL1S2 : l * m * u = m ^ 2 := by rw [hm_eq]; ring
  have hS1S2T0 : c * l * m * u * m ^ 2 = c1 ^ 2 * m ^ 4 := by dsimp [c]; rw [hm_eq]; ring
  refine ⟨P, hPne, ?_, hPlen.trans (hW_len u hu), ?_⟩
  · exact hPdeg.trans (le_of_eq (by rw [hL1S2]; ring))
  · rw [hS1S2T0] at hPnorm; exact hPnorm.trans (by exact_mod_cast hW' u hu)

/- ## Section 6: Asymmetric Gel'fond Closure and Main Theorems -/

private theorem gelfond_contradiction_bw {θ : ℂ} (hθ : Transcendental ℚ θ)
    {D A_deg A_log : ℕ} (hD : 1 ≤ D) (hA_deg1 : 1 ≤ A_deg) (hA_log1 : 1 ≤ A_log)
    (h : ∀ c1 : ℕ, 1 ≤ c1 → ∃ W_len W' : ℕ, ∀ u : ℕ, 1 ≤ u →
      let m := 2 * D * c1 * u
      ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ A_deg * m ^ 2 ∧
        polyLen P ≤ (m + 1) ^ (A_log * m ^ 2) * W_len ^ (m ^ 2) ∧
        ‖aeval θ P‖ * ((m : ℝ) + 1) ^ (c1 ^ 2 * m ^ 4) ≤ (W' : ℝ) ^ (m ^ 3)) : False := by
  set K : ℝ := 16 * gelfondConst θ + 1
  have hα : 0 < gelfondConst θ := gelfondConst_pos θ
  set c1 : ℕ := ⌈K * (A_deg : ℝ) * (A_log : ℝ)⌉₊ + 2
  have hc1 : 1 ≤ c1 := (by omega)
  have hc1R : (1 : ℝ) ≤ (c1 : ℝ) := (by exact_mod_cast hc1)
  have hc1_beat : K * (A_deg : ℝ) * (A_log : ℝ) + 1 ≤ (c1 : ℝ) ^ 2 := by
    have h1 : K * (A_deg : ℝ) * (A_log : ℝ) + 1 ≤ (c1 : ℝ) := by
      dsimp [c1]; push_cast; linarith [Nat.le_ceil (K * (A_deg : ℝ) * (A_log : ℝ))]
    exact h1.trans (by nlinarith)
  obtain ⟨W_len, W', hseq⟩ := h c1 hc1
  set l : ℕ := 2 * D * c1
  have hl : 1 ≤ l := (by dsimp [l]; nlinarith)
  have hlR : (1 : ℝ) ≤ (l : ℝ) := (by exact_mod_cast hl)
  set B2 : ℝ := (3 / 2 : ℝ) * (A_deg : ℝ) + Real.log ((W_len : ℝ) + 1) + 1
  have hlogW : 0 ≤ Real.log ((W_len : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg W_len : (0 : ℝ) ≤ W_len)])
  have hB2_pos : 1 ≤ B2 := by have : (1 : ℝ) ≤ (A_deg : ℝ) := (by exact_mod_cast hA_deg1); dsimp [B2]; linarith
  let P_seq : ℕ → ℤ[X] := fun u => if hu : 1 ≤ u then (hseq u hu).choose else 1
  have hP_spec : ∀ u (hu : 1 ≤ u), P_seq u ≠ 0 ∧ (P_seq u).natDegree ≤ A_deg * (l * u) ^ 2 ∧
      polyLen (P_seq u) ≤ (l * u + 1) ^ (A_log * (l * u) ^ 2) * W_len ^ ((l * u) ^ 2) ∧
      ‖aeval θ (P_seq u)‖ * (((l * u : ℕ) : ℝ) + 1) ^ (c1 ^ 2 * (l * u) ^ 4) ≤ (W' : ℝ) ^ ((l * u) ^ 3) :=
    fun u hu => by simpa [P_seq, hu, l] using (hseq u hu).choose_spec
  let δ : ℕ → ℝ := fun u => (A_deg : ℝ) * ((l : ℝ) * (u : ℝ)) ^ 2
  let τ : ℕ → ℝ := fun u => (A_log : ℝ) * ((l : ℝ) * (u : ℝ)) ^ 2 * Real.log ((l : ℝ) * (u : ℝ) + 1) +
    B2 * ((l : ℝ) * (u : ℝ)) ^ 2
  set E0 : ℝ := Real.log ((W' : ℝ) + 1) + K * (A_deg : ℝ) * B2
  set U0 : ℕ := ⌈Real.exp E0⌉₊ + 2
  have hU0_ge1 : 1 ≤ U0 := (by omega)
  have hδ_pos : ∀ u ≥ U0, 0 < δ u := fun u hu => by
    have : (1 : ℝ) ≤ (u : ℝ) := (by exact_mod_cast (hU0_ge1.trans hu))
    have : (1 : ℝ) ≤ (A_deg : ℝ) := (by exact_mod_cast hA_deg1); dsimp [δ]; positivity
  have hτ_pos : ∀ u ≥ U0, 0 < τ u := fun u hu => by
    have : (1 : ℝ) ≤ (u : ℝ) := (by exact_mod_cast (hU0_ge1.trans hu))
    have : 0 ≤ Real.log ((l : ℝ) * (u : ℝ) + 1) := Real.log_nonneg (by nlinarith)
    have : (1 : ℝ) ≤ (A_log : ℝ) := (by exact_mod_cast hA_log1); dsimp [τ]; positivity
  have hδ_mono : ∀ u ≥ U0, δ u ≤ δ (u + 1) := fun u _ => by
    have : (u : ℝ) ≤ ((u + 1 : ℕ) : ℝ) := (by push_cast; linarith)
    dsimp [δ]; gcongr
  have hτ_mono : ∀ u ≥ U0, τ u ≤ τ (u + 1) := fun u _ => by
    have : (u : ℝ) ≤ ((u + 1 : ℕ) : ℝ) := (by push_cast; linarith)
    have hlog1 : 0 ≤ Real.log ((l : ℝ) * (u : ℝ) + 1) := Real.log_nonneg (by nlinarith [(Nat.cast_nonneg u : (0 : ℝ) ≤ u)])
    have hlog2 : 0 ≤ Real.log ((l : ℝ) * ((u + 1 : ℕ) : ℝ) + 1) := Real.log_nonneg (by nlinarith [(Nat.cast_nonneg u : (0 : ℝ) ≤ u)])
    have hlog_le : Real.log ((l : ℝ) * (u : ℝ) + 1) ≤ Real.log ((l : ℝ) * ((u + 1 : ℕ) : ℝ) + 1) :=
      Real.log_le_log (by nlinarith [(Nat.cast_nonneg u : (0 : ℝ) ≤ u)]) (by gcongr)
    dsimp [τ]; gcongr
  have hstep2 : ∀ u ≥ U0, ((l : ℝ) * ((u + 1 : ℕ) : ℝ)) ^ 2 ≤ 4 * ((l : ℝ) * (u : ℝ)) ^ 2 := fun u hu => by
    have huR : (1 : ℝ) ≤ (u : ℝ) := (by exact_mod_cast (hU0_ge1.trans hu))
    exact (pow_le_pow_left₀ (by positivity) (by push_cast; nlinarith : (l : ℝ) * ((u + 1 : ℕ) : ℝ) ≤ 2 * ((l : ℝ) * (u : ℝ))) 2).trans
      (le_of_eq (by ring))
  have hδ_step : ∀ u ≥ U0, δ (u + 1) ≤ 8 * δ u := fun u hu => by
    have hpow2 := hstep2 u hu
    have : 0 ≤ (A_deg : ℝ) * ((l : ℝ) * (u : ℝ)) ^ 2 := (by positivity)
    dsimp [δ]; nlinarith
  have hτ_step : ∀ u ≥ U0, τ (u + 1) ≤ 8 * τ u := fun u hu => by
    have huR : (1 : ℝ) ≤ (u : ℝ) := (by exact_mod_cast (hU0_ge1.trans hu))
    have hpow2 := hstep2 u hu
    have hlog2 : 0 ≤ Real.log ((l : ℝ) * ((u + 1 : ℕ) : ℝ) + 1) := Real.log_nonneg (by push_cast; nlinarith)
    have hlog_step : Real.log ((l : ℝ) * ((u + 1 : ℕ) : ℝ) + 1) ≤ 2 * Real.log ((l : ℝ) * (u : ℝ) + 1) :=
      (Real.log_le_log (by push_cast; nlinarith) (by push_cast; nlinarith :
        (l : ℝ) * ((u + 1 : ℕ) : ℝ) + 1 ≤ ((l : ℝ) * (u : ℝ) + 1) ^ 2)).trans (by rw [Real.log_pow]; norm_num)
    have h1 : (A_log : ℝ) * ((l : ℝ) * ((u + 1 : ℕ) : ℝ)) ^ 2 * Real.log ((l : ℝ) * ((u + 1 : ℕ) : ℝ) + 1) ≤
        8 * ((A_log : ℝ) * ((l : ℝ) * (u : ℝ)) ^ 2 * Real.log ((l : ℝ) * (u : ℝ) + 1)) :=
      (mul_le_mul (mul_le_mul_of_nonneg_left hpow2 (by positivity)) hlog_step hlog2 (by positivity)).trans (le_of_eq (by ring))
    have h2 : B2 * ((l : ℝ) * ((u + 1 : ℕ) : ℝ)) ^ 2 ≤ 8 * (B2 * ((l : ℝ) * (u : ℝ)) ^ 2) := by
      have : 0 ≤ B2 * ((l : ℝ) * (u : ℝ)) ^ 2 := (by positivity); nlinarith
    dsimp [τ]; linarith
  have hτ_top : Tendsto τ atTop atTop := tendsto_atTop_mono (fun u : ℕ => by
    by_cases hu0 : u = 0
    · subst hu0; simp [τ]
    · have hu1 : (1 : ℝ) ≤ (u : ℝ) := (by exact_mod_cast Nat.pos_of_ne_zero hu0)
      have hm1 : (1 : ℝ) ≤ (l : ℝ) * (u : ℝ) := (by nlinarith)
      have hlog1 : 0 ≤ Real.log ((l : ℝ) * (u : ℝ) + 1) := Real.log_nonneg (by linarith)
      have h1 : (u : ℝ) ≤ ((l : ℝ) * (u : ℝ)) ^ 2 := (by nlinarith : (u : ℝ) ≤ (l : ℝ) * (u : ℝ)).trans (le_self_pow₀ hm1 (by norm_num))
      have h2 : ((l : ℝ) * (u : ℝ)) ^ 2 ≤ B2 * ((l : ℝ) * (u : ℝ)) ^ 2 := le_mul_of_one_le_left (by positivity) hB2_pos
      have h3 : 0 ≤ (A_log : ℝ) * ((l : ℝ) * (u : ℝ)) ^ 2 * Real.log ((l : ℝ) * (u : ℝ) + 1) := (by positivity)
      dsimp [τ]; linarith) tendsto_natCast_atTop_atTop
  have hP_size : ∀ u ≥ U0, polySizeInt (P_seq u) ≤ τ u := fun u hu => by
    obtain ⟨hPne, hPdegU, hPlenU, -⟩ := hP_spec u (hU0_ge1.trans hu)
    have hsz := PiTower.Round8GelfondCubicBoundary.polySizeInt_le_three_halves_deg_add_log_polyLen hPne
    have hdegR : ((P_seq u).natDegree : ℝ) ≤ (A_deg : ℝ) * ((l : ℝ) * (u : ℝ)) ^ 2 := by
      have hc : ((P_seq u).natDegree : ℝ) ≤ ((A_deg * (l * u) ^ 2 : ℕ) : ℝ) := (by exact_mod_cast hPdegU)
      push_cast at hc; exact hc
    have hlenR : (polyLen (P_seq u) : ℝ) ≤ ((l : ℝ) * (u : ℝ) + 1) ^ (A_log * (l * u) ^ 2) * ((W_len : ℝ) + 1) ^ ((l * u) ^ 2) := by
      have hc : (polyLen (P_seq u) : ℝ) ≤ (((l * u + 1) ^ (A_log * (l * u) ^ 2) * W_len ^ ((l * u) ^ 2) : ℕ) : ℝ) :=
        (by exact_mod_cast hPlenU)
      push_cast at hc; exact hc.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _) (by positivity))
    have hlen_pos : 0 < (polyLen (P_seq u) : ℝ) := by
      linarith [(one_le_polySupNormInt_of_ne_zero hPne).trans (polySupNormInt_le_polyLen _)]
    have hlog_len : Real.log (polyLen (P_seq u) : ℝ) ≤ (A_log : ℝ) * ((l : ℝ) * (u : ℝ)) ^ 2 * Real.log ((l : ℝ) * (u : ℝ) + 1) +
        ((l : ℝ) * (u : ℝ)) ^ 2 * Real.log ((W_len : ℝ) + 1) := by
      refine (Real.log_le_log hlen_pos hlenR).trans (le_of_eq ?_)
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
    have hm2_nn : 0 ≤ ((l : ℝ) * (u : ℝ)) ^ 2 := (by positivity)
    dsimp [τ, B2] at *; nlinarith
  have hP_eval : ∀ u ≥ U0, ‖aeval θ (P_seq u)‖ ≤ Real.exp (-K * δ u * τ u) := fun u hu => by
    obtain ⟨-, -, -, hnorm⟩ := hP_spec u (hU0_ge1.trans hu)
    have hu1 : (1 : ℝ) ≤ (u : ℝ) := (by exact_mod_cast (hU0_ge1.trans hu))
    have hm1 : (1 : ℝ) ≤ (l : ℝ) * (u : ℝ) := (by nlinarith)
    have hlu_ge_exp : Real.exp E0 ≤ (l : ℝ) * (u : ℝ) + 1 := by
      have h1 : (U0 : ℝ) ≤ (u : ℝ) := (by exact_mod_cast hu)
      have h2 : Real.exp E0 ≤ ⌈Real.exp E0⌉₊ := Nat.le_ceil _
      have h3 : (u : ℝ) ≤ (l : ℝ) * (u : ℝ) := (by nlinarith)
      dsimp [U0] at h1; push_cast at h1; linarith
    have hlogm : E0 ≤ Real.log ((l : ℝ) * (u : ℝ) + 1) := (Real.log_exp E0).symm.le.trans (Real.log_le_log (Real.exp_pos _) hlu_ge_exp)
    have hlogm_nn : 0 ≤ Real.log ((l : ℝ) * (u : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hW'_pos : 0 < (W' : ℝ) + 1 := by linarith [(Nat.cast_nonneg W' : (0 : ℝ) ≤ W')]
    have hm1_pos : 0 < (l : ℝ) * (u : ℝ) + 1 := (by linarith)
    have hdiv : ‖aeval θ (P_seq u)‖ ≤ ((W' : ℝ) + 1) ^ ((l * u) ^ 3) / ((l : ℝ) * (u : ℝ) + 1) ^ (c1 ^ 2 * (l * u) ^ 4) := by
      have hnorm' : ‖aeval θ (P_seq u)‖ * ((l : ℝ) * (u : ℝ) + 1) ^ (c1 ^ 2 * (l * u) ^ 4) ≤ (W' : ℝ) ^ ((l * u) ^ 3) := by
        simpa [Nat.cast_mul] using hnorm
      exact (le_div_iff₀ (by positivity)).mpr (hnorm'.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _))
    have hexp_eq : ((W' : ℝ) + 1) ^ ((l * u) ^ 3) / ((l : ℝ) * (u : ℝ) + 1) ^ (c1 ^ 2 * (l * u) ^ 4) =
        Real.exp (((l : ℝ) * (u : ℝ)) ^ 3 * Real.log ((W' : ℝ) + 1) -
          (c1 : ℝ) ^ 2 * ((l : ℝ) * (u : ℝ)) ^ 4 * Real.log ((l : ℝ) * (u : ℝ) + 1)) := by
      conv_lhs => rw [← Real.exp_log hW'_pos, ← Real.exp_log hm1_pos, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_sub]
      push_cast; ring_nf
    have hm34 : ((l : ℝ) * (u : ℝ)) ^ 3 ≤ ((l : ℝ) * (u : ℝ)) ^ 4 := pow_le_pow_right₀ hm1 (by norm_num)
    have hm4_nn : 0 ≤ ((l : ℝ) * (u : ℝ)) ^ 4 := (by positivity)
    have h1 := mul_le_mul_of_nonneg_right hm34 (Real.log_nonneg (by linarith : (1 : ℝ) ≤ (W' : ℝ) + 1))
    have h2 := mul_le_mul_of_nonneg_left hlogm hm4_nn
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1_beat hm4_nn) hlogm_nn
    exact (hdiv.trans (le_of_eq hexp_eq)).trans (Real.exp_le_exp.mpr (by dsimp [δ, τ, E0] at *; linarith))
  exact hθ (gelfond_criterion_asymmetric_eventually (by norm_num : (1 : ℝ) ≤ 8) (by dsimp [K]; linarith)
    hδ_pos hτ_pos hδ_mono hτ_mono hδ_step hτ_step hτ_top (fun u hu => (hP_spec u (hU0_ge1.trans hu)).1)
    (fun u hu => by have hc : ((P_seq u).natDegree : ℝ) ≤ ((A_deg * (l * u) ^ 2 : ℕ) : ℝ) := (by exact_mod_cast (hP_spec u (hU0_ge1.trans hu)).2.1); push_cast at hc; exact hc) hP_size hP_eval).2

/-- Brownawell-Waldschmidt (1973) engine theorem over `ℂ`: `exp(e)` and `exp(e^2)` cannot both be
algebraic over `ℚ`. -/
theorem not_both_isAlgebraic_exp_exp_one_and_sq :
    ¬ (IsAlgebraic ℚ (Complex.exp (Complex.exp 1)) ∧ IsAlgebraic ℚ (Complex.exp (Complex.exp 1 ^ 2))) := by
  rintro ⟨h1, h2⟩
  have hθ : Transcendental ℚ (Complex.exp 1) := PiTower.GeometricGridGelfondQuartic.transcendental_exp_one_complex
  obtain ⟨D, β, b₀, h, hD, hb₀, hb₀h, hβ, hr₁, hr₂⟩ := exists_deg0_package hθ h1 h2
  obtain ⟨A_deg, A_log, hAd, hAl, hseq⟩ := core_seq_bw hD hb₀ hb₀h hβ hr₁ hr₂
  exact gelfond_contradiction_bw hθ hD hAd hAl hseq

/-- At least one of `Real.exp (Real.exp 1)` and `Real.exp (Real.exp 1 ^ 2)` is transcendental over `ℚ`. -/
theorem transcendental_exp_exp_one_or_exp_exp_one_sq :
    Transcendental ℚ (Real.exp (Real.exp 1)) ∨ Transcendental ℚ (Real.exp (Real.exp 1 ^ 2)) := by
  by_contra h
  rw [not_or] at h
  have h1 : IsAlgebraic ℚ (Complex.exp (Complex.exp 1)) := by
    have hr := isAlgebraic_ofReal (not_not.mp h.1)
    rwa [Complex.ofReal_exp, Complex.ofReal_exp, Complex.ofReal_one] at hr
  have h2 : IsAlgebraic ℚ (Complex.exp (Complex.exp 1 ^ 2)) := by
    have hr := isAlgebraic_ofReal (not_not.mp h.2)
    rwa [Complex.ofReal_exp, Complex.ofReal_pow, Complex.ofReal_exp, Complex.ofReal_one] at hr
  exact not_both_isAlgebraic_exp_exp_one_and_sq ⟨h1, h2⟩

/- ## Section 7: O3 Hypothesis-Necessity Controls -/

/-- O3 algebraic-base control: at `theta = 2` and `lambda = Real.log 2`, both `exp(lambda) = 2`
and `exp(theta * lambda) = 4` are algebraic over `ℚ`, so transcendence of `theta` is required. -/
theorem o3_algebraic_base_collapse_log_two :
    IsAlgebraic ℚ (Real.exp (Real.log 2)) ∧ IsAlgebraic ℚ (Real.exp (2 * Real.log 2)) := by
  have h1 : Real.exp (Real.log 2) = ((2 : ℕ) : ℝ) := by rw [Real.exp_log (by norm_num)]; norm_num
  have h2 : Real.exp (2 * Real.log 2) = ((4 : ℕ) : ℝ) := by
    rw [show (2 : ℝ) * Real.log 2 = ((2 : ℕ) : ℝ) * Real.log 2 by norm_num,
      Real.exp_nat_mul, Real.exp_log (by norm_num)]; norm_num
  rw [h1, h2]
  exact ⟨isAlgebraic_natCast 2, isAlgebraic_natCast 4⟩

/-- O3 degree-zero row control: without the `theta`-degree-zero algebraic-row property (if `exp(e)`
carried `theta`-degree `d_E >= 1`), the `theta`-degree picks up `L1 * S1 = C * c^2 * m^2` with
`C = 4 * D^2`, growing arbitrarily large relative to `m^2` as `c1` grows instead of staying `O(m^2)`. -/
theorem o3_deg_blowup_without_deg_zero_row (D c1 u dE : ℕ) (hdE : 1 ≤ dE) :
    let C := 4 * D ^ 2; let c := c1 ^ 2; let l := 2 * D * c1; let m := l * u
    let L1 := l * m; let S1 := c * l * m
    L1 * S1 = C * c ^ 2 * m ^ 2 ∧ C * c ^ 2 * m ^ 2 ≤ dE * (L1 * S1) ∧
    (1 ≤ D → 1 ≤ u → ∀ B : ℕ, ∃ c1' : ℕ, 1 ≤ c1' ∧
      let c' := c1' ^ 2; let l' := 2 * D * c1'; let m' := l' * u
      B * m' ^ 2 < dE * ((l' * m') * (c' * l' * m'))) := by
  intro C c l m L1 S1
  have hid : L1 * S1 = C * c ^ 2 * m ^ 2 := by dsimp [L1, S1, C, c, l]; ring
  refine ⟨hid, hid ▸ Nat.le_mul_of_pos_left _ hdE, fun hD hu B => ?_⟩
  refine ⟨B + 1, by omega, ?_⟩
  intro c' l' m'
  have hid' : (l' * m') * (c' * l' * m') = (4 * D ^ 2 * c' ^ 2) * m' ^ 2 := by dsimp [c', l']; ring
  have hm2 : 1 ≤ m' ^ 2 := Nat.one_le_pow 2 _ (Nat.mul_pos (Nat.mul_pos (by nlinarith) (by omega)) hu)
  have hc'4 : B < 4 * D ^ 2 * (B + 1) ^ 4 := by
    have hD2 : 1 ≤ D ^ 2 := Nat.one_le_pow 2 D hD
    have hB1 : B < (B + 1) ^ 4 := (Nat.lt_succ_self B).trans_le (Nat.le_self_pow (by norm_num) (B + 1))
    nlinarith
  calc B * m' ^ 2 < (4 * D ^ 2 * c' ^ 2) * m' ^ 2 := by
        dsimp [c']; exact Nat.mul_lt_mul_of_pos_right (by nlinarith [hc'4]) hm2
    _ = (l' * m') * (c' * l' * m') := hid'.symm
    _ ≤ dE * ((l' * m') * (c' * l' * m')) := Nat.le_mul_of_pos_left _ hdE

end PiTower.Staging.W16A1BrownawellWaldschmidtExpExp