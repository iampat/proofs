import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import PiTower.Verified.AsymmetricGelfondAndBarrierLw
import PiTower.Verified.BarrierModelsSatisfyAil
import PiTower.Verified.BarrierSchanuelDefectAndEulerGs
import PiTower.Verified.CoupledPiTowerTrdegTwo
import PiTower.Verified.ExponentialFieldBarrier
import PiTower.Verified.FrozenRound4
import PiTower.Verified.GelfondSchneider
import PiTower.Verified.MoonshotFourExpAndTowerReductions
import PiTower.Verified.PiTowerTrdegTwo
import PiTower.Verified.RationalTowerBarrier
import PiTower.Verified.SixExponentials

/-!
# Round 8 Wave 5 (`w5_b2_quad_conjugate_and_func_indep`): Functional Algebraic Independence of `(z, 2^z, 2^(2^z), 2^(2^(-z)))`, Uniform `(a, √d)` Conjugate-Tower Transcendence, and Exact Lock-1 Rank-3 Minimality for `2^(2^√2)`

Track B (`two_pow_two_sqrt2_irrational`), Niche `N6_recombination`.

Establishes four kernel-checked packages in `PiTower.Staging.W5B2QuadConjugate`:

1. **Section 1 — Unconditional Functional Algebraic Independence of `(z, 2^z, 2^(2^z), 2^(2^(-z)))`:**
   - Proves `algIndep_complex_conjugate_tower_four` for arbitrary nonzero complex rate `L ≠ 0`
     via complex periodicity along `2π i / L` combined with the identity theorem for entire
     functions (`AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero`) at `v = u⁻¹ → 0`.
   - Deduces `algIndep_real_conjugate_tower_four_base` for every real base `a > 1`, and
     `algIndep_real_conjugate_tower_four` certifying that
     `![(fun z : ℝ => z), (fun z : ℝ => (2 : ℝ) ^ z), (fun z : ℝ => (2 : ℝ) ^ ((2 : ℝ) ^ z)), (fun z : ℝ => (2 : ℝ) ^ ((2 : ℝ) ^ (-z)))]`
     is algebraically independent over `ℝ`.

2. **Section 2 — Uniform Six Exponentials & `trdeg ≥ 2` on `quadConjugateTower a d`:**
   - Defines `quadConjugateTower (a d : ℕ) (k : ℤ) : ℝ := (a : ℝ) ^ (((a : ℝ) ^ Real.sqrt (d : ℝ)) ^ k)`.
   - Proves `transcendental_base_rpow_sqrt`, `exists_transcendental_quadConjugate_triple`,
     `exists_algIndep_base_quadConjugate_five`, and `two_le_trdeg_quadConjugate_five_with_base`
     unconditionally for every `a ≥ 2` and `d : ℕ` with `Irrational (Real.sqrt (d : ℝ))`
     (equivalently `¬ IsSquare d`).
   - Specializes to `(a, d) = (2, 2)`, `(2, 3)`, and `(3, 2)`.

3. **Section 3 — Exact Classical Lock-1 Barrier & `n = 3` Schanuel Minimality for `2^(2^√2)`:**
   - Proves `expFieldSchanuelLe_three_refutes_quad_tower`: in every characteristic-zero exponential
     field `(K, E)` with `E 0 = 1`, `ExpFieldSchanuelLe K E 3` refutes `a^(a^√d)` being algebraic.
   - Proves `classical_conjectures_lock1_barrier_quad_tower_uniform` and its concrete specialization
     `classical_conjectures_lock1_barrier_two_pow_two_sqrt2_eq_six`: there exists a countable
     algebraically closed characteristic-zero exponential field `(K, E)` with surjective `E`,
     cyclic kernel `τ ℤ`, `E ℓ = 2`, `α ^ 2 = 2`, `E (α * ℓ) = γ`, and `E (γ * ℓ) = 6`
     simultaneously satisfying `ExpFieldSchanuelLe K E 2`, `SatisfiesStrongFourExpFull K E`,
     and `SatisfiesSchanuelDefectSubspace K E 1` (plus `4E`, `5E`, `6E`, `AIL`, `GS`, `Baker`,
     `HL`, `LW`), while violating `ExpFieldSchanuelLe K E 3`.
   - Packages both directions in `schanuel_rank_three_exact_minimality_two_pow_two_sqrt2`.

4. **Section 4 — O3 Controls (`d = 4`, `a = 1`, and `(2^z, 2^(-z))`):**
   - Verifies that `d = 4` (`√4 = 2 ∈ ℚ`) makes `quadConjugateTower 2 4 k` rational (and an integer)
     for every `k ≥ 0` (`quadConjugateTower 2 4 0 = 2`, `quadConjugateTower 2 4 1 = 16`,
     `quadConjugateTower 2 4 2 = 65536`), and algebraic over `ℚ` for all `k : ℤ`.
-/

namespace PiTower.Staging.W5B2QuadConjugate

open scoped Cardinal Polynomial
open Filter Topology IntermediateField
open PiTower.FrozenRound4
open PiTower.ExponentialFieldBarrier
open PiTower.BarrierModelsSatisfyAil
open PiTower.AsymmetricGelfondAndBarrierLw
open PiTower.BarrierSchanuelDefectAndEulerGs
open PiTower.MoonshotFourExpAndTowerReductions
open PiTower.RationalTowerBarrier

/-! ## Section 1: Unconditional Functional Algebraic Independence of `(z, 2^z, 2^(2^z), 2^(2^(-z)))` -/

/-- Pointwise evaluation of `MvPolynomial.aeval` in a function algebra `X → R`. -/
private theorem aeval_fun_apply_ring {R ι X : Type*} [CommRing R]
    (f : ι → X → R) (P : MvPolynomial ι R) (x : X) :
    (MvPolynomial.aeval f P) x = MvPolynomial.eval (fun i => f i x) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.eval_C]
    rfl
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp [map_mul, hp]

/-- Evaluating a multivariate polynomial with entire complex component functions yields an entire
complex function. -/
private theorem differentiable_mvPoly_eval {ι : Type*} {F : ι → ℂ → ℂ}
    (hF : ∀ i : ι, Differentiable ℂ (F i)) (P : MvPolynomial ι ℂ) :
    Differentiable ℂ (fun z : ℂ => MvPolynomial.eval (fun i => F i z) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp
  | add p q hp hq =>
    simp only [map_add]
    exact hp.fun_add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (hF i)

/-- Identity theorem helper: an entire function `f : ℂ → ℂ` that vanishes along a sequence of
nonzero complex points tending to `0` vanishes identically on `ℂ`. -/
private theorem entire_eq_zero_of_seq_tendsto_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (a : ℕ → ℂ) (hne : ∀ n : ℕ, a n ≠ 0) (htend : Tendsto a atTop (nhds 0))
    (hzero : ∀ n : ℕ, f (a n) = 0) : ∀ z : ℂ, f z = 0 := by
  have han : AnalyticOnNhd ℂ f Set.univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr hf
  have hwithin : Tendsto a atTop (nhdsWithin (0 : ℂ) ({0}ᶜ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨htend, Eventually.of_forall hne⟩
  have hfreq : ∃ᶠ z in nhdsWithin (0 : ℂ) ({0}ᶜ), f z = 0 := by
    rw [Filter.Frequently]
    intro hnot
    obtain ⟨n, hn⟩ := (hwithin.eventually hnot).exists
    exact hn (hzero n)
  intro z
  exact han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ 0) hfreq (Set.mem_univ z)

/-- A univariate complex polynomial that vanishes along an arithmetic progression `z₀ + k * τ`
with `τ ≠ 0` is identically zero. -/
private theorem poly_eq_zero_of_arith_prog {p : ℂ[X]} (z₀ : ℂ) {τ : ℂ} (hτ : τ ≠ 0)
    (heval : ∀ k : ℕ, p.eval (z₀ + (k : ℂ) * τ) = 0) : p = 0 := by
  let pts : Fin (p.natDegree + 1) → ℂ := fun n => z₀ + (n.1 : ℂ) * τ
  have hinj : Function.Injective pts := by
    intro a b hab
    dsimp only [pts] at hab
    have hmul : (a.1 : ℂ) * τ = (b.1 : ℂ) * τ := add_left_cancel hab
    have hnatC : (a.1 : ℂ) = (b.1 : ℂ) := mul_right_cancel₀ hτ hmul
    ext
    exact Nat.cast_injective hnatC
  exact Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hinj
    (fun n => heval n.1) (by simp)

/-- Abstract polynomial-over-`MvPolynomial` coefficient extraction along an arithmetic progression:
if `(Q.map (MvPolynomial.eval s₀)).eval (z₀ + k * τ) = 0` for all `k : ℕ` (`τ ≠ 0`), then
`MvPolynomial.eval s₀ (Q.coeff m) = 0` for every `m : ℕ`. -/
private theorem poly_mvEval_coeff_eq_zero_of_arith_prog
    {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {ι : Type*} (Q : Polynomial (MvPolynomial ι R))
    (s₀ : ι → R) (z₀ : R) {τ : R} (hτ : τ ≠ 0)
    (heval : ∀ k : ℕ,
      Polynomial.eval (z₀ + (k : R) * τ) (Polynomial.map (MvPolynomial.eval s₀) Q) = 0)
    (m : ℕ) :
    MvPolynomial.eval s₀ (Q.coeff m) = 0 := by
  let p := Polynomial.map (MvPolynomial.eval s₀) Q
  let pts : Fin (p.natDegree + 1) → R := fun n => z₀ + (n.1 : R) * τ
  have hinj : Function.Injective pts := by
    intro a b hab
    dsimp only [pts] at hab
    have hmul : (a.1 : R) * τ = (b.1 : R) * τ := add_left_cancel hab
    have hnatR : (a.1 : R) = (b.1 : R) := mul_right_cancel₀ hτ hmul
    ext
    exact Nat.cast_injective hnatR
  have hp0 : p = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hinj
      (fun n => heval n.1) (by simp)
  have hc := congrArg (fun q => q.coeff m) hp0
  rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hc
  exact hc

/-- Abstract `finSuccEquiv` coefficient evaluation extraction along an arithmetic progression,
proved over an abstract characteristic-zero domain `R` so `Complex` instances are never unfolded. -/
private theorem mvPoly_finSucc_coeff_eval_eq_zero_of_arith_prog
    {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {n : ℕ} (P : MvPolynomial (Fin (n + 1)) R)
    (s₀ : Fin n → R) (z₀ : R) {τ : R} (hτ : τ ≠ 0)
    (heval : ∀ k : ℕ, MvPolynomial.eval (Fin.cons (z₀ + (k : R) * τ) s₀) P = 0)
    (m : ℕ) :
    MvPolynomial.eval s₀ ((MvPolynomial.finSuccEquiv R n P).coeff m) = 0 := by
  refine poly_mvEval_coeff_eq_zero_of_arith_prog (MvPolynomial.finSuccEquiv R n P)
    s₀ z₀ hτ (fun k => ?_) m
  have hk := heval k
  rw [MvPolynomial.eval_eq_eval_mv_eval'] at hk
  exact hk

/-- Abstract `finSuccEquiv` zero criterion: if all coefficients of `finSuccEquiv R n P` vanish,
then `P = 0`. -/
private theorem mvPoly_finSucc_eq_zero_of_coeff_zero
    {R : Type*} [CommSemiring R] {n : ℕ} (P : MvPolynomial (Fin (n + 1)) R)
    (hcoeff : ∀ m : ℕ, (MvPolynomial.finSuccEquiv R n P).coeff m = 0) :
    P = 0 := by
  let Q := MvPolynomial.finSuccEquiv R n P
  have hQ_lead : Q.leadingCoeff = 0 := by
    rw [← Polynomial.coeff_natDegree]
    exact hcoeff Q.natDegree
  have hQ0 : Q = 0 := Polynomial.leadingCoeff_eq_zero.mp hQ_lead
  exact (MvPolynomial.finSuccEquiv R n).injective (hQ0.trans (map_zero _).symm)

/-- Periodicity of `Complex.exp (L * z)` and `Complex.exp (-L * z)` along `z + k * (2π i / L)`. -/
private theorem cexp_mul_add_period {L : ℂ} (hL : L ≠ 0) (z : ℂ) (k : ℕ) :
    let τ : ℂ := (2 * (Real.pi : ℂ) * Complex.I) / L
    Complex.exp (L * (z + (k : ℂ) * τ)) = Complex.exp (L * z) ∧
      Complex.exp (-L * (z + (k : ℂ) * τ)) = Complex.exp (-L * z) := by
  intro τ
  have hLτ : L * τ = 2 * (Real.pi : ℂ) * Complex.I := mul_div_cancel₀ _ hL
  have hpos_arg : L * (z + (k : ℂ) * τ) =
      L * z + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    calc L * (z + (k : ℂ) * τ)
        = L * z + (k : ℂ) * (L * τ) := by ring
      _ = L * z + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by rw [hLτ]
  have hpos : Complex.exp (L * (z + (k : ℂ) * τ)) = Complex.exp (L * z) := by
    rw [hpos_arg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
  refine ⟨hpos, ?_⟩
  have hneg1 : -L * (z + (k : ℂ) * τ) = -(L * (z + (k : ℂ) * τ)) := by ring
  have hneg2 : -L * z = -(L * z) := by ring
  rw [hneg1, hneg2, Complex.exp_neg, Complex.exp_neg, hpos]

/-- Helper: evaluation of a finite sum of univariate complex polynomials. -/
private theorem poly_eval_finset_sum {α : Type*} (s : Finset α) (f : α → ℂ[X]) (z : ℂ) :
    (∑ a ∈ s, f a).eval z = ∑ a ∈ s, (f a).eval z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Polynomial.eval_add, ih, Finset.sum_insert hat]

/-- Helper: `n`-th coefficient of a finite sum of univariate complex polynomials. -/
private theorem poly_coeff_finset_sum {α : Type*} (s : Finset α) (f : α → ℂ[X]) (n : ℕ) :
    (∑ a ∈ s, f a).coeff n = ∑ a ∈ s, (f a).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Polynomial.coeff_add, ih, Finset.sum_insert hat]

/-- Base univariate step: if `A : MvPolynomial (Fin 1) ℂ` vanishes at `[w]` for all `w ≠ 0`,
then `A = 0`. -/
private theorem mvPoly_fin1_eq_zero_of_eval_ne_zero (A : MvPolynomial (Fin 1) ℂ)
    (hA : ∀ w : ℂ, w ≠ 0 → MvPolynomial.eval ![w] A = 0) : A = 0 := by
  refine mvPoly_finSucc_eq_zero_of_coeff_zero A fun m => ?_
  have hev0 : MvPolynomial.eval (![] : Fin 0 → ℂ)
      ((MvPolynomial.finSuccEquiv ℂ 0 A).coeff m) = 0 := by
    refine mvPoly_finSucc_coeff_eval_eq_zero_of_arith_prog A (![] : Fin 0 → ℂ)
      1 one_ne_zero (fun k => ?_) m
    let w : ℂ := (1 : ℂ) + (k : ℂ) * 1
    have hw_ne : w ≠ 0 := by
      have hre : w.re = 1 + (k : ℝ) := by simp [w]
      intro h0
      rw [h0, Complex.zero_re] at hre
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hcons : Fin.cons w (![] : Fin 0 → ℂ) = ![w] := by
      ext i; fin_cases i; rfl
    rw [hcons]
    exact hA w hw_ne
  have hconst : (MvPolynomial.finSuccEquiv ℂ 0 A).coeff m =
      MvPolynomial.C ((MvPolynomial.finSuccEquiv ℂ 0 A).coeff m).constantCoeff := by
    apply MvPolynomial.ext
    intro d
    rw [Subsingleton.elim d 0, MvPolynomial.coeff_C]
    simp [MvPolynomial.constantCoeff]
  rw [hconst, MvPolynomial.eval_C] at hev0
  rw [hconst, hev0, map_zero]

/-- Core bivariate reciprocal-exponential step: if `S : MvPolynomial (Fin 2) ℂ` satisfies
`S(u_k, exp(L * u_k⁻¹)) = 0` along `u_k = z₀ + k * τ` (`τ = 2π i / L`, `∀ k, u_k ≠ 0`),
then `S = 0`. -/
private theorem mvPoly_fin2_eq_zero_of_inv_exp_seq {L : ℂ} (hL : L ≠ 0)
    (S : MvPolynomial (Fin 2) ℂ) (z₀ : ℂ)
    (hu_ne : ∀ k : ℕ, z₀ + (k : ℂ) * ((2 * (Real.pi : ℂ) * Complex.I) / L) ≠ 0)
    (hS : ∀ k : ℕ,
      let u := z₀ + (k : ℂ) * ((2 * (Real.pi : ℂ) * Complex.I) / L)
      MvPolynomial.eval ![u, Complex.exp (L * u⁻¹)] S = 0) :
    S = 0 := by
  let τ : ℂ := (2 * (Real.pi : ℂ) * Complex.I) / L
  have h2pi_ne : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hτ_ne : τ ≠ 0 := div_ne_zero h2pi_ne hL
  let U : Polynomial (MvPolynomial (Fin 1) ℂ) := MvPolynomial.finSuccEquiv ℂ 1 S
  let D : ℕ := U.natDegree
  -- Reversed entire function `h(v) = ∑_{j=0}^D v^(D - j) * (U.coeff j)(exp(L * v))`
  let h : ℂ → ℂ := fun v =>
    ∑ j ∈ Finset.range (D + 1),
      v ^ (D - j) * MvPolynomial.eval ![Complex.exp (L * v)] (U.coeff j)
  have hh_diff : Differentiable ℂ h := by
    refine Differentiable.fun_sum fun j _ => ?_
    refine (differentiable_id.pow (D - j)).mul ?_
    refine differentiable_mvPoly_eval ?_ (U.coeff j)
    intro i
    fin_cases i
    exact (differentiable_id.const_mul L).cexp
  -- For `v ≠ 0`, `h(v) = v^D * S(v⁻¹, exp(L * v))`.
  have hh_eq : ∀ v : ℂ, v ≠ 0 →
      h v = v ^ D * MvPolynomial.eval ![v⁻¹, Complex.exp (L * v)] S := by
    intro v hv
    have hcons : ![v⁻¹, Complex.exp (L * v)] = Fin.cons v⁻¹ ![Complex.exp (L * v)] := by
      ext i; fin_cases i <;> rfl
    rw [hcons, MvPolynomial.eval_eq_eval_mv_eval', Polynomial.eval_map,
      Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjD : j ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : v ^ D * (v⁻¹) ^ j = v ^ (D - j) := by
      have hsplit : D = (D - j) + j := (Nat.sub_add_cancel hjD).symm
      conv_lhs => rw [hsplit, pow_add]
      rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hv, one_pow, mul_one]
    calc v ^ (D - j) * MvPolynomial.eval ![Complex.exp (L * v)] (U.coeff j)
        = (v ^ D * (v⁻¹) ^ j) * MvPolynomial.eval ![Complex.exp (L * v)] (U.coeff j) := by
          rw [hpow]
      _ = v ^ D * (MvPolynomial.eval ![Complex.exp (L * v)] (U.coeff j) * (v⁻¹) ^ j) := by ring
  -- Sequence `v_k = (z₀ + k * τ)⁻¹ → 0` with `v_k ≠ 0` and `h(v_k) = 0`.
  let vSeq : ℕ → ℂ := fun k => (z₀ + (k : ℂ) * τ)⁻¹
  have hv_ne : ∀ k : ℕ, vSeq k ≠ 0 := fun k => inv_ne_zero (hu_ne k)
  have hv_zero : ∀ k : ℕ, h (vSeq k) = 0 := by
    intro k
    rw [hh_eq (vSeq k) (hv_ne k)]
    dsimp only [vSeq]
    rw [inv_inv]
    have hk0 : MvPolynomial.eval ![z₀ + (k : ℂ) * τ, Complex.exp (L * (z₀ + (k : ℂ) * τ)⁻¹)] S = 0 :=
      hS k
    rw [hk0, mul_zero]
  have hv_tend : Tendsto vSeq atTop (nhds 0) := by
    have hτ_pos : 0 < ‖τ‖ := norm_pos_iff.mpr hτ_ne
    have hinv_nat : Tendsto (fun k : ℕ => ((k : ℝ) * ‖τ‖ - ‖z₀‖)⁻¹) atTop (nhds 0) := by
      refine tendsto_inv_atTop_zero.comp ?_
      exact tendsto_atTop_add_const_right atTop (-‖z₀‖)
        (Tendsto.atTop_mul_const hτ_pos tendsto_natCast_atTop_atTop)
    refine squeeze_zero_norm' ?_ hinv_nat
    have hlarge : ∀ᶠ k : ℕ in atTop, ‖z₀‖ + 1 ≤ (k : ℝ) * ‖τ‖ :=
      (Tendsto.atTop_mul_const hτ_pos tendsto_natCast_atTop_atTop).eventually_ge_atTop (‖z₀‖ + 1)
    filter_upwards [hlarge] with k hk
    have hpos_sub : 0 < (k : ℝ) * ‖τ‖ - ‖z₀‖ := by linarith
    have hlow : (k : ℝ) * ‖τ‖ - ‖z₀‖ ≤ ‖z₀ + (k : ℂ) * τ‖ := by
      have htri : ‖(k : ℂ) * τ‖ - ‖z₀‖ ≤ ‖(k : ℂ) * τ + z₀‖ := by
        have h1 := norm_sub_norm_le ((k : ℂ) * τ) (-z₀)
        simpa [sub_neg_eq_add] using h1
      have hknorm : ‖(k : ℂ) * τ‖ = (k : ℝ) * ‖τ‖ := by
        rw [norm_mul, Complex.norm_natCast]
      rw [← hknorm, add_comm]
      exact htri
    rw [norm_inv]
    exact inv_anti₀ hpos_sub hlow
  -- By the identity theorem on `ℂ`, `h(v) = 0` for all `v : ℂ`.
  have hh_all : ∀ v : ℂ, h v = 0 :=
    entire_eq_zero_of_seq_tendsto_zero hh_diff vSeq hv_ne hv_tend hv_zero
  -- Now fix any `w ≠ 0`, pick `v` with `exp(L * v) = w`, and shift `v ↦ v + k * τ`!
  have hU_coeff : ∀ j : ℕ, j ≤ D → U.coeff j = 0 := by
    intro j hjD
    apply mvPoly_fin1_eq_zero_of_eval_ne_zero
    intro w hw
    let v₀ : ℂ := Complex.log w / L
    have hexp_v₀ : Complex.exp (L * v₀) = w := by
      dsimp only [v₀]
      rw [mul_div_cancel₀ _ hL, Complex.exp_log hw]
    let p : ℂ[X] := ∑ i ∈ Finset.range (D + 1),
      Polynomial.C (MvPolynomial.eval ![w] (U.coeff i)) * Polynomial.X ^ (D - i)
    have hp_eval : ∀ k : ℕ, p.eval (v₀ + (k : ℂ) * τ) = 0 := by
      intro k
      have hper := (cexp_mul_add_period hL v₀ k).1
      rw [hexp_v₀] at hper
      have hper' : Complex.exp (L * (v₀ + (k : ℂ) * τ)) = w := hper
      have hvk := hh_all (v₀ + (k : ℂ) * τ)
      dsimp only [h] at hvk
      rw [poly_eval_finset_sum]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans hvk
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        hper', mul_comm]
    have hp0 : p = 0 := poly_eq_zero_of_arith_prog v₀ hτ_ne hp_eval
    have hc := congrArg (fun q : ℂ[X] => q.coeff (D - j)) hp0
    rw [Polynomial.coeff_zero, poly_coeff_finset_sum] at hc
    rw [Finset.sum_eq_single j] at hc
    · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one] at hc
      exact hc
    · intro i hi hij
      have hiD : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub_ne : D - j ≠ D - i := by omega
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hsub_ne, ↓reduceIte, mul_zero]
    · intro hj_not
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hjD)) hj_not
  have hU_lead : U.leadingCoeff = 0 := by
    rw [← Polynomial.coeff_natDegree]
    exact hU_coeff D le_rfl
  have hU0 : U = 0 := Polynomial.leadingCoeff_eq_zero.mp hU_lead
  exact (MvPolynomial.finSuccEquiv ℂ 1).injective (hU0.trans (map_zero _).symm)

/-- Trivariate step on `ℂ \ {0}`: any polynomial `R : MvPolynomial (Fin 3) ℂ` vanishing on
`![u, exp(L * u), exp(L * u⁻¹)]` for all `u ≠ 0` is identically zero. -/
private theorem mvPoly_fin3_eq_zero_of_conjugate_exp {L : ℂ} (hL : L ≠ 0)
    (R : MvPolynomial (Fin 3) ℂ)
    (hR : ∀ u : ℂ, u ≠ 0 →
      MvPolynomial.eval ![u, Complex.exp (L * u), Complex.exp (L * u⁻¹)] R = 0) :
    R = 0 := by
  let R' : MvPolynomial (Fin 3) ℂ := MvPolynomial.rename (Equiv.swap (0 : Fin 3) 1) R
  have hR' : ∀ u : ℂ, u ≠ 0 →
      MvPolynomial.eval ![Complex.exp (L * u), u, Complex.exp (L * u⁻¹)] R' = 0 := by
    intro u hu
    dsimp only [R']
    rw [MvPolynomial.eval_rename]
    have hfun : (![Complex.exp (L * u), u, Complex.exp (L * u⁻¹)] ∘
        (Equiv.swap (0 : Fin 3) 1 : Fin 3 → Fin 3)) =
        ![u, Complex.exp (L * u), Complex.exp (L * u⁻¹)] := by
      ext i; fin_cases i <;> rfl
    rw [hfun]
    exact hR u hu
  let Q' : Polynomial (MvPolynomial (Fin 2) ℂ) := MvPolynomial.finSuccEquiv ℂ 2 R'
  let τ : ℂ := (2 * (Real.pi : ℂ) * Complex.I) / L
  -- For every nonzero complex `ζ`, pick `z₀` with `exp(L * z₀) = ζ` (shifted if needed so `z₀ + k * τ ≠ 0`).
  have hQ'_eval : ∀ ζ : ℂ, ζ ≠ 0 → Polynomial.eval (MvPolynomial.C ζ) Q' = 0 := by
    intro ζ hζ
    -- Choose `z₀` with `exp(L * z₀) = ζ` and `z₀ + k * τ ≠ 0` for all `k : ℕ`.
    -- Specifically, if `z₁ = log ζ / L`, let `w₁ = z₁ / τ`; shift `z₁` by `τ * 0` if `w₁.im ≠ 0`,
    -- or choose `z₁ - τ` so `z₁ - τ + k * τ` avoids `0`? Even simpler: `z₁ + (1/2) * τ` changes sign,
    -- whereas adding `(m : ℂ) * τ` shifts `w₁` to `w₁ + m`, and if `m = ⌈|w₁.re|⌉₊ + 1`, then
    -- `(z₁ + m * τ) + k * τ = (w₁ + m + k) * τ` has real part of `w₁ + m + k` strictly `≥ 1 > 0`!
    let z₁ : ℂ := Complex.log ζ / L
    have hexp_z₁ : Complex.exp (L * z₁) = ζ := by
      dsimp only [z₁]
      rw [mul_div_cancel₀ _ hL, Complex.exp_log hζ]
    have h2pi_ne : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hτ_ne : τ ≠ 0 := div_ne_zero h2pi_ne hL
    let M : ℕ := ⌈‖z₁ / τ‖⌉₊ + 1
    let z₀ : ℂ := z₁ + (M : ℂ) * τ
    have hexp_z₀ : Complex.exp (L * z₀) = ζ := by
      rw [(cexp_mul_add_period hL z₁ M).1, hexp_z₁]
    have hu_ne : ∀ k : ℕ, z₀ + (k : ℂ) * τ ≠ 0 := by
      intro k hk0
      have hdiv : z₁ / τ + (M : ℂ) + (k : ℂ) = 0 := by
        have h1 : (z₁ / τ + (M : ℂ) + (k : ℂ)) * τ = 0 := by
          calc (z₁ / τ + (M : ℂ) + (k : ℂ)) * τ
              = (z₁ / τ) * τ + (M : ℂ) * τ + (k : ℂ) * τ := by ring
            _ = z₁ + (M : ℂ) * τ + (k : ℂ) * τ := by rw [div_mul_cancel₀ _ hτ_ne]
            _ = z₀ + (k : ℂ) * τ := rfl
            _ = 0 := hk0
        exact (mul_eq_zero.mp h1).resolve_right hτ_ne
      have hre := congrArg Complex.re hdiv
      simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
      have hle : |(z₁ / τ).re| ≤ ‖z₁ / τ‖ := Complex.abs_re_le_norm (z₁ / τ)
      have hM_ge : ‖z₁ / τ‖ + 1 ≤ (M : ℝ) := by
        dsimp only [M]
        push_cast
        linarith [Nat.le_ceil ‖z₁ / τ‖]
      have habs := neg_le_of_abs_le hle
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    apply mvPoly_fin2_eq_zero_of_inv_exp_seq hL (Polynomial.eval (MvPolynomial.C ζ) Q') z₀ hu_ne
    intro k
    let u := z₀ + (k : ℂ) * τ
    have hexp_u : Complex.exp (L * u) = ζ := by
      rw [(cexp_mul_add_period hL z₀ k).1, hexp_z₀]
    have hhom := Polynomial.hom_eval₂ Q' (RingHom.id (MvPolynomial (Fin 2) ℂ))
      (MvPolynomial.eval ![u, Complex.exp (L * u⁻¹)]) (MvPolynomial.C ζ)
    simp only [RingHom.comp_id, MvPolynomial.eval_C] at hhom
    change (MvPolynomial.eval ![u, Complex.exp (L * u⁻¹)])
      (Polynomial.eval₂ (RingHom.id _) (MvPolynomial.C ζ) Q') = 0
    rw [hhom, ← Polynomial.eval_map, ← MvPolynomial.eval_eq_eval_mv_eval', ← hexp_u]
    have hcons : Fin.cons (Complex.exp (L * u)) ![u, Complex.exp (L * u⁻¹)] =
        ![Complex.exp (L * u), u, Complex.exp (L * u⁻¹)] := by
      ext i; fin_cases i <;> rfl
    rw [hcons]
    exact hR' u (hu_ne k)
  -- Since `Q'(C ζ) = 0` for all `ζ = 1 + n` (`n : Fin (Q'.natDegree + 1)`), `Q' = 0`.
  let pts : Fin (Q'.natDegree + 1) → MvPolynomial (Fin 2) ℂ :=
    fun n => MvPolynomial.C ((1 : ℂ) + (n.1 : ℂ))
  have hpts_inj : Function.Injective pts := by
    intro a b hab
    have hC : (1 : ℂ) + (a.1 : ℂ) = (1 : ℂ) + (b.1 : ℂ) :=
      MvPolynomial.C_injective (Fin 2) ℂ hab
    have hnat : (a.1 : ℂ) = (b.1 : ℂ) := add_left_cancel hC
    ext
    exact Nat.cast_injective hnat
  have hpts_ne : ∀ n : Fin (Q'.natDegree + 1), (1 : ℂ) + (n.1 : ℂ) ≠ 0 := by
    intro n h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.natCast_re, Complex.zero_re] at hre
    have hn0 : (0 : ℝ) ≤ (n.1 : ℝ) := Nat.cast_nonneg n.1
    linarith
  have hQ'0 : Q' = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q' hpts_inj
      (fun n => hQ'_eval _ (hpts_ne n)) (by simp)
  have hR'0 : R' = 0 :=
    (MvPolynomial.finSuccEquiv ℂ 2).injective (hQ'0.trans (map_zero _).symm)
  have hswap_id :
      ((Equiv.swap (0 : Fin 3) 1 : Fin 3 → Fin 3) ∘
        (Equiv.swap (0 : Fin 3) 1 : Fin 3 → Fin 3)) = id := by
    ext i; fin_cases i <;> rfl
  have hswap_inv : MvPolynomial.rename (Equiv.swap (0 : Fin 3) 1) R' = R := by
    dsimp only [R']
    rw [MvPolynomial.rename_rename, hswap_id, MvPolynomial.rename_id_apply]
  rw [← hswap_inv, hR'0, map_zero]

/-- Four-variable complex vanishing step on `ℂ`: any `P : MvPolynomial (Fin 4) ℂ` vanishing on
`![z, exp(L z), exp(L exp(L z)), exp(L exp(-L z))]` for all `z : ℂ` is identically zero. -/
private theorem mvPoly_fin4_eq_zero_of_conjugate_exp {L : ℂ} (hL : L ≠ 0)
    (P : MvPolynomial (Fin 4) ℂ)
    (hP_eval : ∀ z : ℂ,
      MvPolynomial.eval
        ![z, Complex.exp (L * z), Complex.exp (L * Complex.exp (L * z)),
          Complex.exp (L * Complex.exp (-L * z))] P = 0) :
    P = 0 := by
  let τ : ℂ := (2 * (Real.pi : ℂ) * Complex.I) / L
  have h2pi_ne : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hτ_ne : τ ≠ 0 := div_ne_zero h2pi_ne hL
  -- Peel off `X 0 = z` by shifting `z ↦ z + k * τ` via the abstract `CommRing` helper.
  refine mvPoly_finSucc_eq_zero_of_coeff_zero P fun m => ?_
  refine mvPoly_fin3_eq_zero_of_conjugate_exp hL
    ((MvPolynomial.finSuccEquiv ℂ 3 P).coeff m) fun u hu => ?_
  let z₀ : ℂ := Complex.log u / L
  have hexp_pos : Complex.exp (L * z₀) = u := by
    dsimp only [z₀]
    rw [mul_div_cancel₀ _ hL, Complex.exp_log hu]
  have hexp_neg : Complex.exp (-L * z₀) = u⁻¹ := by
    have hneg : -L * z₀ = -(L * z₀) := by ring
    rw [hneg, Complex.exp_neg, hexp_pos]
  let s₀ : Fin 3 → ℂ := ![u, Complex.exp (L * u), Complex.exp (L * u⁻¹)]
  refine mvPoly_finSucc_coeff_eval_eq_zero_of_arith_prog P s₀ z₀ hτ_ne (fun k => ?_) m
  obtain ⟨hp1, hn1⟩ := cexp_mul_add_period hL z₀ k
  rw [hexp_pos] at hp1
  rw [hexp_neg] at hn1
  have hp1' : Complex.exp (L * (z₀ + (k : ℂ) * τ)) = u := hp1
  have hn1' : Complex.exp (-L * (z₀ + (k : ℂ) * τ)) = u⁻¹ := hn1
  have hev := hP_eval (z₀ + (k : ℂ) * τ)
  rw [hp1', hn1'] at hev
  exact hev

/-- **Complex Entire Functional Algebraic Independence (`algIndep_complex_conjugate_tower_four`):**
For every nonzero rate `L : ℂ` (`L ≠ 0`), the 4 entire functions
`(z, exp(L z), exp(L exp(L z)), exp(L exp(-L z)))` on `ℂ` are algebraically independent over `ℂ`. -/
theorem algIndep_complex_conjugate_tower_four {L : ℂ} (hL : L ≠ 0) :
    AlgebraicIndependent ℂ
      (![(fun z : ℂ => z),
        (fun z : ℂ => Complex.exp (L * z)),
        (fun z : ℂ => Complex.exp (L * Complex.exp (L * z))),
        (fun z : ℂ => Complex.exp (L * Complex.exp (-L * z)))] : Fin 4 → ℂ → ℂ) := by
  rw [algebraicIndependent_iff]
  intro P hP
  apply mvPoly_fin4_eq_zero_of_conjugate_exp hL P
  intro z
  have hz := congrFun hP z
  rw [Pi.zero_apply, aeval_fun_apply_ring] at hz
  have hfun : (fun i : Fin 4 =>
      (![(fun w : ℂ => w),
        (fun w : ℂ => Complex.exp (L * w)),
        (fun w : ℂ => Complex.exp (L * Complex.exp (L * w))),
        (fun w : ℂ => Complex.exp (L * Complex.exp (-L * w)))] : Fin 4 → ℂ → ℂ) i z) =
      ![z, Complex.exp (L * z), Complex.exp (L * Complex.exp (L * z)),
        Complex.exp (L * Complex.exp (-L * z))] := by
    ext i; fin_cases i <;> rfl
  rw [hfun] at hz
  exact hz

/-- Helper: compatibility of `MvPolynomial.eval` with `Complex.ofReal` (`algebraMap ℝ ℂ`). -/
private theorem mvPoly_eval_map_ofReal {ι : Type*} (g : ι → ℝ) (P : MvPolynomial ι ℝ) :
    MvPolynomial.eval (fun i => ((g i : ℝ) : ℂ)) (MvPolynomial.map (algebraMap ℝ ℂ) P) =
      ((MvPolynomial.eval g P : ℝ) : ℂ) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

/-- **Uniform Real Functional Algebraic Independence (`algIndep_real_conjugate_tower_four_base`):**
For every real base `a > 1`, the 4 real functions
`![(fun z : ℝ => z), (fun z : ℝ => a ^ z), (fun z : ℝ => a ^ (a ^ z)), (fun z : ℝ => a ^ (a ^ (-z)))]`
are algebraically independent over `ℝ`. -/
theorem algIndep_real_conjugate_tower_four_base {a : ℝ} (ha : 1 < a) :
    AlgebraicIndependent ℝ
      (![(fun z : ℝ => z),
        (fun z : ℝ => a ^ z),
        (fun z : ℝ => a ^ (a ^ z)),
        (fun z : ℝ => a ^ (a ^ (-z)))] : Fin 4 → ℝ → ℝ) := by
  have ha_pos : 0 < a := zero_lt_one.trans ha
  have hloga_pos : 0 < Real.log a := Real.log_pos ha
  let L : ℂ := ((Real.log a : ℝ) : ℂ)
  have hL : L ≠ 0 := Complex.ofReal_ne_zero.mpr hloga_pos.ne'
  rw [algebraicIndependent_iff]
  intro P hP
  let P_ℂ : MvPolynomial (Fin 4) ℂ := MvPolynomial.map (algebraMap ℝ ℂ) P
  let F : Fin 4 → ℂ → ℂ :=
    ![(fun z : ℂ => z),
      (fun z : ℂ => Complex.exp (L * z)),
      (fun z : ℂ => Complex.exp (L * Complex.exp (L * z))),
      (fun z : ℂ => Complex.exp (L * Complex.exp (-L * z)))]
  have hF_diff : ∀ i : Fin 4, Differentiable ℂ (F i) := by
    intro i
    fin_cases i
    · exact differentiable_id
    · exact (differentiable_id.const_mul L).cexp
    · exact ((differentiable_id.const_mul L).cexp.const_mul L).cexp
    · exact ((differentiable_id.const_mul (-L)).cexp.const_mul L).cexp
  let f : ℂ → ℂ := fun z => MvPolynomial.eval (fun i => F i z) P_ℂ
  have hf_diff : Differentiable ℂ f := differentiable_mvPoly_eval hF_diff P_ℂ
  -- On `ℝ`, `F i (x : ℂ)` coincides with the coercion of the real tuple at `x`.
  have hf_real_zero : ∀ x : ℝ, f (x : ℂ) = 0 := by
    intro x
    have hx := congrFun hP x
    rw [aeval_fun_apply_ring] at hx
    have hrpow : ∀ y : ℝ, Complex.exp (L * (y : ℂ)) = ((a ^ y : ℝ) : ℂ) := by
      intro y
      dsimp only [L]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos ha_pos]
    let gReal : Fin 4 → ℝ :=
      fun i =>
        (![(fun z : ℝ => z), (fun z : ℝ => a ^ z),
          (fun z : ℝ => a ^ (a ^ z)), (fun z : ℝ => a ^ (a ^ (-z)))] : Fin 4 → ℝ → ℝ) i x
    have hvec : (fun i : Fin 4 => F i (x : ℂ)) = fun i : Fin 4 => ((gReal i : ℝ) : ℂ) := by
      ext i
      fin_cases i
      · rfl
      · exact hrpow x
      · change Complex.exp (L * Complex.exp (L * (x : ℂ))) = ((a ^ (a ^ x) : ℝ) : ℂ)
        rw [hrpow x, hrpow (a ^ x)]
      · change Complex.exp (L * Complex.exp (-L * (x : ℂ))) = ((a ^ (a ^ (-x)) : ℝ) : ℂ)
        have hneg : -L * (x : ℂ) = L * ((-x : ℝ) : ℂ) := by push_cast; ring
        rw [hneg, hrpow (-x), hrpow (a ^ (-x))]
    dsimp only [f, P_ℂ]
    rw [hvec, mvPoly_eval_map_ofReal gReal P]
    have hx' : MvPolynomial.eval gReal P = 0 := hx
    rw [hx', Complex.ofReal_zero]
  -- Apply the identity theorem along `x_n = ((n : ℝ) + 1)⁻¹ → 0` to extend `f = 0` to all of `ℂ`.
  let aSeq : ℕ → ℂ := fun n => ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
  have ha_ne : ∀ n : ℕ, aSeq n ≠ 0 := by
    intro n
    dsimp only [aSeq]
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity))
  have ha_tend : Tendsto aSeq atTop (nhds 0) := by
    have hreal : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    exact ((Complex.continuous_ofReal.tendsto 0).comp hreal)
  have hf_all : ∀ z : ℂ, f z = 0 :=
    entire_eq_zero_of_seq_tendsto_zero hf_diff aSeq ha_ne ha_tend
      (fun n => hf_real_zero (((n : ℝ) + 1)⁻¹))
  have hPC_zero : P_ℂ = 0 := by
    apply mvPoly_fin4_eq_zero_of_conjugate_exp hL P_ℂ
    intro z
    have hfun : (fun i : Fin 4 => F i z) =
        ![z, Complex.exp (L * z), Complex.exp (L * Complex.exp (L * z)),
          Complex.exp (L * Complex.exp (-L * z))] := by
      ext i; fin_cases i <;> rfl
    rw [← hfun]
    exact hf_all z
  exact MvPolynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
    (hPC_zero.trans (map_zero _).symm)

/-- **Goal 1 (`algIndep_real_conjugate_tower_four`):**
The 4 real functions `(z, 2^z, 2^(2^z), 2^(2^(-z)))` on `ℝ` are unconditionally algebraically
independent over `ℝ`. -/
theorem algIndep_real_conjugate_tower_four :
    AlgebraicIndependent ℝ
      ![(fun z : ℝ => z),
        (fun z : ℝ => (2 : ℝ) ^ z),
        (fun z : ℝ => (2 : ℝ) ^ ((2 : ℝ) ^ z)),
        (fun z : ℝ => (2 : ℝ) ^ ((2 : ℝ) ^ (-z)))] :=
  algIndep_real_conjugate_tower_four_base (by norm_num : (1 : ℝ) < 2)

/-! ## Section 2: Uniform Six Exponentials & `PiTowerTrdegTwo` on `quadConjugateTower a d` -/

/-- Uniform `ℤ`-indexed quadratic conjugate tower
`quadConjugateTower a d k = a ^ ((a ^ √d) ^ k)`. -/
noncomputable def quadConjugateTower (a d : ℕ) (k : ℤ) : ℝ :=
  (a : ℝ) ^ (((a : ℝ) ^ Real.sqrt (d : ℝ)) ^ k)

/-- `quadConjugateTower a d 0 = a`. -/
theorem quadConjugateTower_zero (a d : ℕ) :
    quadConjugateTower a d 0 = (a : ℝ) := by
  unfold quadConjugateTower
  rw [zpow_zero, Real.rpow_one]

/-- `quadConjugateTower a d 1 = a ^ (a ^ √d)`. -/
theorem quadConjugateTower_one (a d : ℕ) :
    quadConjugateTower a d 1 = (a : ℝ) ^ ((a : ℝ) ^ Real.sqrt (d : ℝ)) := by
  unfold quadConjugateTower
  rw [zpow_one]

/-- `quadConjugateTower a d (-1) = a ^ (a ^ (-√d))`. -/
theorem quadConjugateTower_neg_one (a d : ℕ) :
    quadConjugateTower a d (-1) = (a : ℝ) ^ ((a : ℝ) ^ (-Real.sqrt (d : ℝ))) := by
  unfold quadConjugateTower
  rw [zpow_neg_one, ← Real.rpow_neg (Nat.cast_nonneg a)]

/-- Equivalent linear-exponent form `quadConjugateTower a d k = a ^ (a ^ (k * √d))` for `0 < a`. -/
theorem quadConjugateTower_eq_rpow_mul_sqrt {a : ℕ} (_ha : 0 < a) (d : ℕ) (k : ℤ) :
    quadConjugateTower a d k = (a : ℝ) ^ ((a : ℝ) ^ ((k : ℝ) * Real.sqrt (d : ℝ))) := by
  unfold quadConjugateTower
  congr 1
  rw [mul_comm, Real.rpow_mul (Nat.cast_nonneg a), Real.rpow_intCast]

/-- `quadConjugateTower a d 0 = a` is algebraic over `ℚ`. -/
theorem isAlgebraic_quadConjugateTower_zero (a d : ℕ) :
    IsAlgebraic ℚ (quadConjugateTower a d 0) := by
  rw [quadConjugateTower_zero]
  simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (a : ℚ))

/-- `quadConjugateTower a d 0` is not transcendental over `ℚ`. -/
theorem not_transcendental_quadConjugateTower_zero (a d : ℕ) :
    ¬ Transcendental ℚ (quadConjugateTower a d 0) :=
  fun h => h (isAlgebraic_quadConjugateTower_zero a d)

/-- **Goal 2A (`transcendental_base_rpow_sqrt`):**
For every integer base `a ≥ 2` and every `d : ℕ` with `Irrational (Real.sqrt (d : ℝ))`,
`(a : ℝ) ^ Real.sqrt (d : ℝ)` is unconditionally transcendental over `ℚ` by Gelfond–Schneider. -/
theorem transcendental_base_rpow_sqrt {a d : ℕ} (ha : 2 ≤ a)
    (hd : Irrational (Real.sqrt (d : ℝ))) :
    Transcendental ℚ ((a : ℝ) ^ Real.sqrt (d : ℝ)) := by
  have ha_gt1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (lt_of_lt_of_le one_lt_two ha)
  have ha_pos : (0 : ℝ) < (a : ℝ) := zero_lt_one.trans ha_gt1
  have ha_alg : IsAlgebraic ℚ (a : ℝ) := by
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (a : ℚ))
  have hsqrt_alg : IsAlgebraic ℚ (Real.sqrt (d : ℝ)) := by
    refine IsAlgebraic.of_pow (n := 2) two_pos ?_
    rw [Real.sq_sqrt (Nat.cast_nonneg d)]
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (d : ℚ))
  exact PiTower.gelfond_schneider_real (a : ℝ) (Real.sqrt (d : ℝ))
    ha_pos ha_gt1.ne' ha_alg hsqrt_alg hd

/-- Equivalent non-square formulation of `transcendental_base_rpow_sqrt`. -/
theorem transcendental_base_rpow_sqrt_of_not_isSquare {a d : ℕ} (ha : 2 ≤ a)
    (hd : ¬ IsSquare d) :
    Transcendental ℚ ((a : ℝ) ^ Real.sqrt (d : ℝ)) :=
  transcendental_base_rpow_sqrt ha (irrational_sqrt_natCast_iff.mpr hd)

/-- Complex lift of `transcendental_base_rpow_sqrt`. -/
theorem transcendental_base_rpow_sqrt_C {a d : ℕ} (ha : 2 ≤ a)
    (hd : Irrational (Real.sqrt (d : ℝ))) :
    Transcendental ℚ (((a : ℝ) ^ Real.sqrt (d : ℝ) : ℝ) : ℂ) := by
  intro halg
  apply transcendental_base_rpow_sqrt ha hd
  rcases halg with ⟨p, hp, hpeval⟩
  refine ⟨p, hp, ?_⟩
  have hcomp : Polynomial.aeval (((a : ℝ) ^ Real.sqrt (d : ℝ) : ℝ) : ℂ) p =
      ((Polynomial.aeval ((a : ℝ) ^ Real.sqrt (d : ℝ)) p : ℝ) : ℂ) := by
    simpa using (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℚ ℝ ℂ)
      ((a : ℝ) ^ Real.sqrt (d : ℝ)) p)
  rw [hcomp] at hpeval
  exact Complex.ofReal_eq_zero.mp hpeval

/-- General `zpow` `ℚ`-linear independence in `ℂ` for any transcendental `t : ℂ`, nonzero `c : ℂ`,
and injective index map `s : Fin n → ℤ`. -/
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

/-- Complex exponential evaluation on the `(a, d)` conjugate-tower grid (`0 < a`). -/
theorem cexp_quadConjugate_grid {a : ℕ} (ha : 0 < a) (d : ℕ) (u v : ℤ) :
    Complex.exp (((((a : ℝ) ^ Real.sqrt (d : ℝ)) ^ u * Real.log (a : ℝ) : ℝ) : ℂ) *
      ((((a : ℝ) ^ Real.sqrt (d : ℝ)) ^ v : ℝ) : ℂ)) =
      ((quadConjugateTower a d (u + v) : ℝ) : ℂ) := by
  have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hα_pos : 0 < (a : ℝ) ^ Real.sqrt (d : ℝ) := Real.rpow_pos_of_pos haR _
  unfold quadConjugateTower
  rw [← Complex.ofReal_mul, ← Complex.ofReal_exp]
  congr 1
  rw [Real.rpow_def_of_pos haR (((a : ℝ) ^ Real.sqrt (d : ℝ)) ^ (u + v)),
    zpow_add₀ hα_pos.ne' u v]
  ring

/-- Commuted complex exponential evaluation on the `(a, d)` conjugate-tower grid (`0 < a`). -/
theorem cexp_quadConjugate_grid' {a : ℕ} (ha : 0 < a) (d : ℕ) (u v : ℤ) :
    Complex.exp (((((a : ℝ) ^ Real.sqrt (d : ℝ)) ^ u : ℝ) : ℂ) *
      ((((a : ℝ) ^ Real.sqrt (d : ℝ)) ^ v * Real.log (a : ℝ) : ℝ) : ℂ)) =
      ((quadConjugateTower a d (u + v) : ℝ) : ℂ) := by
  rw [mul_comm, cexp_quadConjugate_grid ha d v u, add_comm]

/-- Uniform `2 × 3` sumset Six Exponentials theorem on `quadConjugateTower a d`. -/
theorem exists_transcendental_quadConjugate_sumset_fin {a d : ℕ} (ha : 2 ≤ a)
    (hd : Irrational (Real.sqrt (d : ℝ)))
    {u : Fin 2 → ℤ} {v : Fin 3 → ℤ}
    (hu : Function.Injective u) (hv : Function.Injective v) :
    ∃ (i : Fin 2) (j : Fin 3), Transcendental ℚ (quadConjugateTower a d (u i + v j)) := by
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_two ha
  have ha_gt1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (lt_of_lt_of_le one_lt_two ha)
  have hloga_ne : ((Real.log (a : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos ha_gt1).ne'
  have htrC := transcendental_base_rpow_sqrt_C ha hd
  let x : Fin 2 → ℂ := fun i => (((((a : ℝ) ^ Real.sqrt (d : ℝ)) ^ (u i) * Real.log (a : ℝ) : ℝ)) : ℂ)
  let y : Fin 3 → ℂ := fun j => (((((a : ℝ) ^ Real.sqrt (d : ℝ)) ^ (v j) : ℝ)) : ℂ)
  have hx : LinearIndependent ℚ x := by
    have h1 := linearIndependent_mul_zpow_of_transcendental htrC hloga_ne hu
    convert h1 using 1
    funext i
    simp only [x, Complex.ofReal_mul, Complex.ofReal_zpow, mul_comm]
  have hy : LinearIndependent ℚ y := by
    have h1 := linearIndependent_mul_zpow_of_transcendental htrC one_ne_zero hv
    convert h1 using 1
    funext j
    simp only [y, Complex.ofReal_zpow, one_mul]
  obtain ⟨i, j, htr⟩ := PiTower.SixExponentials.t1_4a x y hx hy
  refine ⟨i, j, ?_⟩
  change Transcendental ℚ (Complex.exp (x i * y j)) at htr
  rw [show x i * y j =
      ((((a : ℝ) ^ Real.sqrt (d : ℝ)) ^ (u i) * Real.log (a : ℝ) : ℝ) : ℂ) *
        ((((a : ℝ) ^ Real.sqrt (d : ℝ)) ^ (v j) : ℝ) : ℂ) from rfl,
    cexp_quadConjugate_grid ha_pos d (u i) (v j)] at htr
  exact PiTower.transcendental_real_of_ofReal htr

/-- **Goal 2B (`exists_transcendental_quadConjugate_triple`):**
For every integer base `a ≥ 2`, every `d : ℕ` with `Irrational (Real.sqrt (d : ℝ))`, and every
nonzero `m : ℤ`, at least one of `quadConjugateTower a d (-m)`, `quadConjugateTower a d m`,
`quadConjugateTower a d (2 * m)` is unconditionally transcendental over `ℚ`. -/
theorem exists_transcendental_quadConjugate_triple {a d : ℕ} (ha : 2 ≤ a)
    (hd : Irrational (Real.sqrt (d : ℝ))) :
    ∀ m : ℤ, m ≠ 0 →
      Transcendental ℚ (quadConjugateTower a d (-m)) ∨
      Transcendental ℚ (quadConjugateTower a d m) ∨
      Transcendental ℚ (quadConjugateTower a d (2 * m)) := by
  intro m hm
  let u : Fin 2 → ℤ := ![0, -m]
  let v : Fin 3 → ℤ := ![0, m, 2 * m]
  have hu : Function.Injective u := by
    intro i₁ i₂ h
    fin_cases i₁ <;> fin_cases i₂ <;> simp_all [u]
  have hv : Function.Injective v := by
    intro j₁ j₂ h
    fin_cases j₁ <;> fin_cases j₂ <;> simp_all [v]
  obtain ⟨i, j, htr⟩ := exists_transcendental_quadConjugate_sumset_fin ha hd hu hv
  fin_cases i <;> fin_cases j
  · exfalso
    exact not_transcendental_quadConjugateTower_zero a d (by simpa [u, v] using htr)
  · exact Or.inr (Or.inl (by simpa [u, v] using htr))
  · exact Or.inr (Or.inr (by simpa [u, v] using htr))
  · exact Or.inl (by simpa [u, v] using htr)
  · exfalso
    change Transcendental ℚ (quadConjugateTower a d (u 1 + v 1)) at htr
    have h0 : u 1 + v 1 = 0 := by simp [u, v]
    rw [h0] at htr
    exact not_transcendental_quadConjugateTower_zero a d htr
  · change Transcendental ℚ (quadConjugateTower a d (u 1 + v 2)) at htr
    have hm_eq : u 1 + v 2 = m := by dsimp [u, v]; ring
    rw [hm_eq] at htr
    exact Or.inr (Or.inl htr)

/-- Helper: integer powers of an element algebraic over a field extension `F` remain algebraic over `F`. -/
private theorem isAlgebraic_zpow_over {F : Type*} [Field F] [Algebra F ℂ]
    {z : ℂ} (hz : IsAlgebraic F z) (k : ℤ) :
    IsAlgebraic F (z ^ k) := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast]
    exact hz.pow n
  · rw [zpow_neg, zpow_natCast]
    exact (hz.pow n).inv

/-- Uniform `4 × 3` Gel'fond–Waldschmidt `trdeg ≥ 2` sumset engine on `quadConjugateTower a d`. -/
theorem quadConjugate_sumset_four_three_not_all_algebraic_over {a d : ℕ} (ha : 2 ≤ a)
    (hd : Irrational (Real.sqrt (d : ℝ)))
    {u : Fin 4 → ℤ} {v : Fin 3 → ℤ}
    (hu : Function.Injective u) (hv : Function.Injective v) (θ : ℂ) :
    ¬ (IsAlgebraic ℚ⟮θ⟯ (((a : ℝ) ^ Real.sqrt (d : ℝ) : ℝ) : ℂ) ∧
      ∀ (i : Fin 4) (j : Fin 3),
        IsAlgebraic ℚ⟮θ⟯ ((quadConjugateTower a d (u i + v j) : ℝ) : ℂ)) := by
  rintro ⟨hα, hY⟩
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_two ha
  have ha_gt1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (lt_of_lt_of_le one_lt_two ha)
  have hloga_ne : ((Real.log (a : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos ha_gt1).ne'
  have htrC := transcendental_base_rpow_sqrt_C ha hd
  let x : Fin 4 → ℂ := fun i => (((((a : ℝ) ^ Real.sqrt (d : ℝ)) ^ (u i) : ℝ)) : ℂ)
  let y : Fin 3 → ℂ := fun j => (((((a : ℝ) ^ Real.sqrt (d : ℝ)) ^ (v j) * Real.log (a : ℝ) : ℝ)) : ℂ)
  have hx : LinearIndependent ℚ x := by
    have h1 := linearIndependent_mul_zpow_of_transcendental htrC one_ne_zero hu
    convert h1 using 1
    funext i
    simp only [x, Complex.ofReal_zpow, one_mul]
  have hy : LinearIndependent ℚ y := by
    have h1 := linearIndependent_mul_zpow_of_transcendental htrC hloga_ne hv
    convert h1 using 1
    funext j
    simp only [y, Complex.ofReal_mul, Complex.ofReal_zpow, mul_comm]
  refine PiTower.PiTowerTrdegTwo.ga_gm_trdeg_two_four_three hx hy θ ⟨fun i => ?_, fun i j => ?_⟩
  · dsimp only [x]
    rw [Complex.ofReal_zpow]
    exact isAlgebraic_zpow_over hα (u i)
  · dsimp only [x, y]
    rw [cexp_quadConjugate_grid' ha_pos d (u i) (v j)]
    exact hY i j

/-- Uniform zero-collapsed 5-element algebraic-independence witness over `ℚ`:
for every `a ≥ 2`, `Irrational (Real.sqrt d)`, and `m ≠ 0`, at least one of
`quadConjugateTower a d (-m)`, `m`, `2*m`, `3*m`, `4*m` is algebraically independent of `a ^ √d`. -/
theorem exists_algIndep_base_quadConjugate_five_scaled {a d : ℕ} (ha : 2 ≤ a)
    (hd : Irrational (Real.sqrt (d : ℝ))) (m : ℤ) (hm : m ≠ 0) :
    ∃ s ∈ ({-m, m, 2 * m, 3 * m, 4 * m} : Finset ℤ),
      AlgebraicIndependent ℚ ![(a : ℝ) ^ Real.sqrt (d : ℝ), quadConjugateTower a d s] := by
  let u : Fin 4 → ℤ := fun i => (i : ℤ) * m
  let v : Fin 3 → ℤ := fun j => -m + (j : ℤ) * m
  have hu : Function.Injective u := by
    intro i₁ i₂ h
    dsimp only [u] at h
    have h1 : (i₁ : ℤ) = (i₂ : ℤ) := mul_right_cancel₀ hm h
    exact Fin.ext (by exact_mod_cast h1)
  have hv : Function.Injective v := by
    intro j₁ j₂ h
    dsimp only [v] at h
    have h1 : (j₁ : ℤ) = (j₂ : ℤ) := mul_right_cancel₀ hm (add_left_cancel h)
    exact Fin.ext (by exact_mod_cast h1)
  let θ : ℂ := (((a : ℝ) ^ Real.sqrt (d : ℝ) : ℝ) : ℂ)
  have hθ_alg : IsAlgebraic ℚ⟮θ⟯ θ := PiTower.CoupledPiTowerTrdegTwo.isAlgebraic_gen θ
  have htrC := transcendental_base_rpow_sqrt_C ha hd
  have hex : ∃ (i : Fin 4) (j : Fin 3),
      AlgebraicIndependent ℚ ![(a : ℝ) ^ Real.sqrt (d : ℝ), quadConjugateTower a d (u i + v j)] := by
    by_contra hcon
    push Not at hcon
    refine quadConjugate_sumset_four_three_not_all_algebraic_over ha hd hu hv θ ⟨hθ_alg, fun i j => ?_⟩
    by_contra htr
    exact hcon i j (PiTower.CoupledPiTowerTrdegTwo.algebraicIndependent_real_pair htrC htr)
  obtain ⟨i, j, hind⟩ := hex
  have hnot0 : ¬ AlgebraicIndependent ℚ ![(a : ℝ) ^ Real.sqrt (d : ℝ), quadConjugateTower a d 0] :=
    fun h0 => not_transcendental_quadConjugateTower_zero a d (h0.transcendental 1)
  let idx : ℕ := (i : ℕ) + (j : ℕ)
  have hidx_lt : idx < 6 := by
    have hi := i.isLt
    have hj := j.isLt
    omega
  have hsum_eq : u i + v j = -m + (idx : ℤ) * m := by
    dsimp only [u, v, idx]
    push_cast
    ring
  rw [hsum_eq] at hind
  interval_cases idx
  · exact ⟨-m, by simp, by simpa using hind⟩
  · exfalso
    have h0 : -m + ((1 : ℕ) : ℤ) * m = 0 := by ring
    rw [h0] at hind
    exact hnot0 hind
  · refine ⟨m, by simp, ?_⟩
    have heq : -m + ((2 : ℕ) : ℤ) * m = m := by ring
    rwa [heq] at hind
  · refine ⟨2 * m, by simp, ?_⟩
    have heq : -m + ((3 : ℕ) : ℤ) * m = 2 * m := by ring
    rwa [heq] at hind
  · refine ⟨3 * m, by simp, ?_⟩
    have heq : -m + ((4 : ℕ) : ℤ) * m = 3 * m := by ring
    rwa [heq] at hind
  · refine ⟨4 * m, by simp, ?_⟩
    have heq : -m + ((5 : ℕ) : ℤ) * m = 4 * m := by ring
    rwa [heq] at hind

/-- Unit-step (`m = 1`) 5-element algebraic-independence witness over `ℚ`. -/
theorem exists_algIndep_base_quadConjugate_five {a d : ℕ} (ha : 2 ≤ a)
    (hd : Irrational (Real.sqrt (d : ℝ))) :
    ∃ k ∈ ({-1, 1, 2, 3, 4} : Finset ℤ),
      AlgebraicIndependent ℚ ![(a : ℝ) ^ Real.sqrt (d : ℝ), quadConjugateTower a d k] := by
  simpa using exists_algIndep_base_quadConjugate_five_scaled ha hd 1 one_ne_zero

/-- **Goal 2C (`two_le_trdeg_quadConjugate_five_with_base`):**
For every integer base `a ≥ 2` and every `d : ℕ` with `Irrational (Real.sqrt (d : ℝ))`,
`2 ≤ Algebra.trdeg ℚ ℚ(a^√d, quadConjugateTower a d (-1), quadConjugateTower a d 1, quadConjugateTower a d 2, quadConjugateTower a d 3, quadConjugateTower a d 4)`. -/
theorem two_le_trdeg_quadConjugate_five_with_base {a d : ℕ} (ha : 2 ≤ a)
    (hd : Irrational (Real.sqrt (d : ℝ))) :
    (2 : Cardinal) ≤
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          {(a : ℝ) ^ Real.sqrt (d : ℝ),
           quadConjugateTower a d (-1),
           quadConjugateTower a d 1,
           quadConjugateTower a d 2,
           quadConjugateTower a d 3,
           quadConjugateTower a d 4}) := by
  obtain ⟨k, hk, hind⟩ := exists_algIndep_base_quadConjugate_five ha hd
  let S : Set ℝ :=
    {(a : ℝ) ^ Real.sqrt (d : ℝ),
     quadConjugateTower a d (-1),
     quadConjugateTower a d 1,
     quadConjugateTower a d 2,
     quadConjugateTower a d 3,
     quadConjugateTower a d 4}
  have h0 : (a : ℝ) ^ Real.sqrt (d : ℝ) ∈ S := by simp [S]
  have h1 : quadConjugateTower a d k ∈ S := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp [S]
  exact PiTower.PiTowerTrdegTwo.two_le_trdeg_field_adjoin_of_pair h0 h1 hind

/-! ### Clean Specializations to `(a, d) = (2, 2)`, `(2, 3)`, and `(3, 2)` -/

/-- Irrationality of `Real.sqrt (3 : ℝ)` from primality of `3`. -/
theorem irrational_sqrt_three : Irrational (Real.sqrt ((3 : ℕ) : ℝ)) :=
  (by decide : Nat.Prime 3).irrational_sqrt

/-- Specialization `(a, d) = (2, 2)`: transcendence of `2 ^ √2`, triple disjunction, and `trdeg ≥ 2`. -/
theorem quadConjugate_package_two_two :
    Transcendental ℚ ((2 : ℝ) ^ Real.sqrt ((2 : ℕ) : ℝ)) ∧
    (∀ m : ℤ, m ≠ 0 →
      Transcendental ℚ (quadConjugateTower 2 2 (-m)) ∨
      Transcendental ℚ (quadConjugateTower 2 2 m) ∨
      Transcendental ℚ (quadConjugateTower 2 2 (2 * m))) ∧
    (2 : Cardinal) ≤
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          {(2 : ℝ) ^ Real.sqrt ((2 : ℕ) : ℝ),
           quadConjugateTower 2 2 (-1),
           quadConjugateTower 2 2 1,
           quadConjugateTower 2 2 2,
           quadConjugateTower 2 2 3,
           quadConjugateTower 2 2 4}) :=
  ⟨transcendental_base_rpow_sqrt (by decide) Nat.prime_two.irrational_sqrt,
   exists_transcendental_quadConjugate_triple (by decide) Nat.prime_two.irrational_sqrt,
   two_le_trdeg_quadConjugate_five_with_base (by decide) Nat.prime_two.irrational_sqrt⟩

/-- Specialization `(a, d) = (2, 3)` (`2^(2^√3)`): transcendence of `2 ^ √3`, triple disjunction,
and `trdeg ≥ 2`. -/
theorem quadConjugate_package_two_three :
    Transcendental ℚ ((2 : ℝ) ^ Real.sqrt ((3 : ℕ) : ℝ)) ∧
    (∀ m : ℤ, m ≠ 0 →
      Transcendental ℚ (quadConjugateTower 2 3 (-m)) ∨
      Transcendental ℚ (quadConjugateTower 2 3 m) ∨
      Transcendental ℚ (quadConjugateTower 2 3 (2 * m))) ∧
    (2 : Cardinal) ≤
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          {(2 : ℝ) ^ Real.sqrt ((3 : ℕ) : ℝ),
           quadConjugateTower 2 3 (-1),
           quadConjugateTower 2 3 1,
           quadConjugateTower 2 3 2,
           quadConjugateTower 2 3 3,
           quadConjugateTower 2 3 4}) :=
  ⟨transcendental_base_rpow_sqrt (by decide) irrational_sqrt_three,
   exists_transcendental_quadConjugate_triple (by decide) irrational_sqrt_three,
   two_le_trdeg_quadConjugate_five_with_base (by decide) irrational_sqrt_three⟩

/-- Specialization `(a, d) = (3, 2)` (`3^(3^√2)`): transcendence of `3 ^ √2`, triple disjunction,
and `trdeg ≥ 2`. -/
theorem quadConjugate_package_three_two :
    Transcendental ℚ ((3 : ℝ) ^ Real.sqrt ((2 : ℕ) : ℝ)) ∧
    (∀ m : ℤ, m ≠ 0 →
      Transcendental ℚ (quadConjugateTower 3 2 (-m)) ∨
      Transcendental ℚ (quadConjugateTower 3 2 m) ∨
      Transcendental ℚ (quadConjugateTower 3 2 (2 * m))) ∧
    (2 : Cardinal) ≤
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          {(3 : ℝ) ^ Real.sqrt ((2 : ℕ) : ℝ),
           quadConjugateTower 3 2 (-1),
           quadConjugateTower 3 2 1,
           quadConjugateTower 3 2 2,
           quadConjugateTower 3 2 3,
           quadConjugateTower 3 2 4}) :=
  ⟨transcendental_base_rpow_sqrt (by decide) Nat.prime_two.irrational_sqrt,
   exists_transcendental_quadConjugate_triple (by decide) Nat.prime_two.irrational_sqrt,
   two_le_trdeg_quadConjugate_five_with_base (by decide) Nat.prime_two.irrational_sqrt⟩

/-! ## Section 3: Exact Classical Lock-1 Barrier for `2^(2^√2)` (`n = 3` Schanuel Minimality) -/

/-- Zero-defect Schanuel up to tuple size `k` in an abstract exponential field `(K, E)`:
for every `n ≤ k` and every `ℚ`-linearly independent `n`-tuple `lam : Fin n → K`,
`n ≤ trdeg_ℚ ℚ(lam ∪ E(lam))`. -/
def ExpFieldSchanuelLe (K : Type) [Field K] [CharZero K] (E : K → Kˣ) (k : ℕ) : Prop :=
  ∀ (n : ℕ), n ≤ k → ∀ (lam : Fin n → K), LinearIndependent ℚ lam →
    (n : Cardinal) ≤
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          (Set.range lam ∪ Set.range (fun i => ((E (lam i) : Kˣ) : K))))

/-- Monotonicity of `ExpFieldSchanuelLe K E k` in the rank bound `k`. -/
theorem expFieldSchanuelLe_antitone {K : Type} [Field K] [CharZero K] {E : K → Kˣ}
    {m k : ℕ} (hmk : m ≤ k) (h : ExpFieldSchanuelLe K E k) : ExpFieldSchanuelLe K E m :=
  fun n hnm => h n (hnm.trans hmk)

/-- **Abstract Rank-3 Schanuel Refutation (`expFieldSchanuelLe_three_refutes_quad_tower`):**
In ANY characteristic-zero exponential field `(K, E)` with `E 0 = 1`, `ExpFieldSchanuelLe K E 3`
refutes `E ℓ = a`, `E (α * ℓ) = γ`, and `IsAlgebraic ℚ (E (γ * ℓ))` for every integer `a ≥ 2`
and every algebraic irrational `α` (`IsAlgebraic ℚ α`, `¬ ∃ q : ℚ, (q : K) = α`). -/
theorem expFieldSchanuelLe_three_refutes_quad_tower
    {K : Type} [Field K] [CharZero K] {E : K → Kˣ} (h0 : E 0 = 1)
    {a : ℕ} (ha : 2 ≤ a) {ℓ α γ : K}
    (hEℓ : ((E ℓ : Kˣ) : K) = (a : K))
    (hα_alg : IsAlgebraic ℚ α)
    (hα_irr : ¬ ∃ q : ℚ, (q : K) = α)
    (hEα : ((E (α * ℓ) : Kˣ) : K) = γ)
    (hEγ_alg : IsAlgebraic ℚ ((E (γ * ℓ) : Kˣ) : K)) :
    ¬ ExpFieldSchanuelLe K E 3 := by
  intro hS3
  have hS2 : ExpFieldSchanuelLe K E 2 := expFieldSchanuelLe_antitone (by decide : 2 ≤ 3) hS3
  have hℓ_ne : ℓ ≠ 0 := by
    rintro rfl
    rw [h0, Units.val_one] at hEℓ
    have ha1 : a = 1 := by exact_mod_cast hEℓ.symm
    omega
  -- Step 1: `![ℓ, α * ℓ]` is `ℚ`-linearly independent, so `ExpFieldSchanuelLe K E 2` forces `Transcendental ℚ γ`.
  let u2 : Fin 2 → K := ![ℓ, α * ℓ]
  have hli2 : LinearIndependent ℚ u2 := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : ((c 0 : K) + (c 1 : K) * α) * ℓ = 0 := by
      have h1 : (c 0 : K) * ℓ + (c 1 : K) * (α * ℓ) = 0 := by
        simpa [u2, Fin.sum_univ_two, Rat.smul_def] using hc
      linear_combination h1
    have hlin : (c 0 : K) + (c 1 : K) * α = 0 := (mul_eq_zero.mp hsum).resolve_right hℓ_ne
    have hc1 : c 1 = 0 := by
      by_contra hne
      apply hα_irr
      refine ⟨-(c 0 / c 1), ?_⟩
      have hc1K : (c 1 : K) ≠ 0 := Rat.cast_ne_zero.mpr hne
      push_cast
      field_simp [hc1K]
      linear_combination -hlin
    have hc0 : c 0 = 0 := by
      rw [hc1, Rat.cast_zero, zero_mul, add_zero] at hlin
      exact Rat.cast_eq_zero.mp hlin
    intro idx; fin_cases idx
    · exact hc0
    · exact hc1
  have hγ_tr : Transcendental ℚ γ := by
    intro hγ_alg
    let g1 : Fin 1 → K := ![ℓ]
    let G1 : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range g1)
    have hℓ_G1 : ℓ ∈ G1 := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
    have hmem1 : ∀ z ∈ G1, IsAlgebraic ↥G1 z := fun z hz =>
      isAlgebraic_algebraMap (R := ↥G1) (A := K) ⟨z, hz⟩
    have halg2 : ∀ x ∈ Set.range u2 ∪ Set.range (fun i => ((E (u2 i) : Kˣ) : K)),
        IsAlgebraic ↥G1 x := by
      rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · fin_cases i
        · exact hmem1 _ hℓ_G1
        · exact (hα_alg.tower_top ↥G1).mul (hmem1 _ hℓ_G1)
      · fin_cases i
        · change IsAlgebraic ↥G1 ((E ℓ : Kˣ) : K)
          rw [hEℓ]; exact hmem1 _ (G1.natCast_mem a)
        · change IsAlgebraic ↥G1 ((E (α * ℓ) : Kˣ) : K)
          rw [hEα]; exact hγ_alg.tower_top ↥G1
    have hcard1 : #(Set.range g1) ≤ ((1 : ℕ) : Cardinal) := by simp
    have h2_le := (hS2 2 le_rfl u2 hli2).trans
      ((trdeg_adjoin_le_of_forall_isAlgebraic G1 halg2).trans
        ((trdeg_adjoin_le_card (K := ℚ) (E := K) (Set.range g1)).trans hcard1))
    have hbad : (2 : ℕ) ≤ 1 := by exact_mod_cast h2_le
    omega
  -- Step 2: `Transcendental ℚ γ` forces `![ℓ, α * ℓ, γ * ℓ]` to be `ℚ`-linearly independent.
  let u3 : Fin 3 → K := ![ℓ, α * ℓ, γ * ℓ]
  have hli3 : LinearIndependent ℚ u3 := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : ((c 0 : K) + (c 1 : K) * α + (c 2 : K) * γ) * ℓ = 0 := by
      have h1 : (c 0 : K) * ℓ + (c 1 : K) * (α * ℓ) + (c 2 : K) * (γ * ℓ) = 0 := by
        simpa [u3, Fin.sum_univ_three, Rat.smul_def, add_assoc] using hc
      linear_combination h1
    have hlin : (c 0 : K) + (c 1 : K) * α + (c 2 : K) * γ = 0 :=
      (mul_eq_zero.mp hsum).resolve_right hℓ_ne
    have hc2 : c 2 = 0 := by
      by_contra hne
      apply hγ_tr
      have hc2K : (c 2 : K) ≠ 0 := Rat.cast_ne_zero.mpr hne
      have hγ_eq : γ = -(((c 0 : K) + (c 1 : K) * α) * (c 2 : K)⁻¹) := by
        field_simp [hc2K]
        linear_combination hlin
      rw [hγ_eq]
      have ha0 : IsAlgebraic ℚ (c 0 : K) := by
        simpa using (isAlgebraic_algebraMap (R := ℚ) (A := K) (c 0))
      have ha1 : IsAlgebraic ℚ (c 1 : K) := by
        simpa using (isAlgebraic_algebraMap (R := ℚ) (A := K) (c 1))
      have ha2 : IsAlgebraic ℚ (c 2 : K) := by
        simpa using (isAlgebraic_algebraMap (R := ℚ) (A := K) (c 2))
      exact ((ha0.add (ha1.mul hα_alg)).mul ha2.inv).neg
    rw [hc2, Rat.cast_zero, zero_mul, add_zero] at hlin
    have hc1 : c 1 = 0 := by
      by_contra hne
      apply hα_irr
      refine ⟨-(c 0 / c 1), ?_⟩
      have hc1K : (c 1 : K) ≠ 0 := Rat.cast_ne_zero.mpr hne
      push_cast
      field_simp [hc1K]
      linear_combination -hlin
    have hc0 : c 0 = 0 := by
      rw [hc1, Rat.cast_zero, zero_mul, add_zero] at hlin
      exact Rat.cast_eq_zero.mp hlin
    intro idx; fin_cases idx
    · exact hc0
    · exact hc1
    · exact hc2
  -- Step 3: All 6 elements of `u3 ∪ E(u3)` are algebraic over `ℚ(ℓ, γ)`, so `trdeg ≤ 2 < 3`.
  let g2 : Fin 2 → K := ![ℓ, γ]
  let G2 : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range g2)
  have hℓ_G2 : ℓ ∈ G2 := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
  have hγ_G2 : γ ∈ G2 := IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩
  have hmem2 : ∀ z ∈ G2, IsAlgebraic ↥G2 z := fun z hz =>
    isAlgebraic_algebraMap (R := ↥G2) (A := K) ⟨z, hz⟩
  have halg3 : ∀ x ∈ Set.range u3 ∪ Set.range (fun i => ((E (u3 i) : Kˣ) : K)),
      IsAlgebraic ↥G2 x := by
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact hmem2 _ hℓ_G2
      · exact (hα_alg.tower_top ↥G2).mul (hmem2 _ hℓ_G2)
      · exact hmem2 _ (G2.mul_mem hγ_G2 hℓ_G2)
    · fin_cases i
      · change IsAlgebraic ↥G2 ((E ℓ : Kˣ) : K)
        rw [hEℓ]; exact hmem2 _ (G2.natCast_mem a)
      · change IsAlgebraic ↥G2 ((E (α * ℓ) : Kˣ) : K)
        rw [hEα]; exact hmem2 _ hγ_G2
      · exact hEγ_alg.tower_top ↥G2
  have hcard2 : #(Set.range g2) ≤ ((2 : ℕ) : Cardinal) := by
    simpa using (Cardinal.mk_range_le (f := g2))
  have h3_le := (hS3 3 le_rfl u3 hli3).trans
    ((trdeg_adjoin_le_of_forall_isAlgebraic G2 halg3).trans
      ((trdeg_adjoin_le_card (K := ℚ) (E := K) (Set.range g2)).trans hcard2))
  have hbad : (3 : ℕ) ≤ 2 := by exact_mod_cast h3_le
  omega

/-- Multiplicative independence of `a ≥ 2` and `N ≥ 2` whenever a prime `p` divides `N.toNat`
without dividing `a`. -/
private theorem nat_zpow_mul_zpow_eq_one {a : ℕ} (ha : 2 ≤ a) {N : ℤ} (hN : 2 ≤ N)
    {p : ℕ} (hp : Nat.Prime p) (hna : ¬ p ∣ a) (hdvd : p ∣ N.toNat)
    {e₁ e₂ : ℤ} (h : (a : ℂ) ^ e₁ * (N : ℂ) ^ e₂ = 1) : e₁ = 0 ∧ e₂ = 0 := by
  let M : ℕ := N.toNat
  have hM_ge2 : 2 ≤ M := by dsimp [M]; omega
  have hMN : (M : ℂ) = (N : ℂ) := by
    have hZ : (M : ℤ) = N := Int.toNat_of_nonneg (by omega)
    exact_mod_cast hZ
  rw [← hMN] at h
  have ha_ne : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have zpow_split : ∀ {x : ℂ} (_ : x ≠ 0) (u : ℤ), x ^ u = x ^ u.toNat / x ^ (-u).toNat := by
    intro x hx u
    have hu : (u.toNat : ℤ) - ((-u).toNat : ℤ) = u := by omega
    conv_lhs => rw [← hu]
    rw [zpow_sub₀ hx, zpow_natCast, zpow_natCast]
  rw [zpow_split ha_ne e₁, zpow_split hM_ne e₂] at h
  have hd1 : (a : ℂ) ^ (-e₁).toNat ≠ 0 := pow_ne_zero _ ha_ne
  have hd2 : (M : ℂ) ^ (-e₂).toNat ≠ 0 := pow_ne_zero _ hM_ne
  have hclearC : (a : ℂ) ^ e₁.toNat * (M : ℂ) ^ e₂.toNat =
      (a : ℂ) ^ (-e₁).toNat * (M : ℂ) ^ (-e₂).toNat := by
    have hmul := congrArg (fun u => u * ((a : ℂ) ^ (-e₁).toNat * (M : ℂ) ^ (-e₂).toNat)) h
    field_simp [hd1, hd2] at hmul
    linear_combination hmul
  have hclearN : a ^ e₁.toNat * M ^ e₂.toNat = a ^ (-e₁).toNat * M ^ (-e₂).toNat := by
    exact_mod_cast hclearC
  have hv_eq := congrArg (fun n : ℕ => n.factorization p) hclearN
  have ha_pos_ne : ∀ n : ℕ, a ^ n ≠ 0 := fun n => pow_ne_zero n (by omega)
  have hM_pos_ne : ∀ n : ℕ, M ^ n ≠ 0 := fun n => pow_ne_zero n (by omega)
  rw [Nat.factorization_mul (ha_pos_ne _) (hM_pos_ne _),
    Nat.factorization_mul (ha_pos_ne _) (hM_pos_ne _)] at hv_eq
  simp only [Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_eq_zero_of_not_dvd hna, mul_zero, zero_add] at hv_eq
  have hvp_pos : 0 < M.factorization p := hp.factorization_pos_of_dvd (by omega) hdvd
  have he₂_eq : e₂.toNat = (-e₂).toNat := Nat.eq_of_mul_eq_mul_right hvp_pos hv_eq
  have he₂ : e₂ = 0 := by omega
  subst he₂
  simp only [Int.toNat_zero, neg_zero, pow_zero, mul_one] at hclearN
  have he₁_eq : e₁.toNat = (-e₁).toNat := Nat.pow_right_injective ha hclearN
  exact ⟨by omega, rfl⟩

/-- Bundled 4-point quadratic-tower configuration inside `ℂ` (`y_C = ![τ, ℓ, √d · ℓ, γ · ℓ]`
with `E₀ = ![1, a, γ, N]` and cyclic kernel `τ ℤ`), reusing `RatConfig`'s ambient field `Ω_sub`
and `rat_trdeg_of_lift` from `PiTower.RationalTowerBarrier`. -/
private structure QuadTowerConfig (a d : ℕ) (N : ℤ) where
  rc : RatConfig (3 / 2) 2
  αC : ℂ
  hα_sq : αC ^ (2 : ℕ) = (d : ℂ)
  hα_ne : αC ≠ 0
  hα_B₀ : αC ∈ rc.B₀
  hα_irr : ∀ c : ℚ, (c : ℂ) ≠ αC
  D₀ : Submodule ℚ ℂ
  hD₀_le : ∀ x ∈ D₀, x ∈ rc.Ω_sub
  y_C : Fin 4 → ℂ
  hy_eq : y_C = ![rc.gen 1, rc.gen 0, αC * rc.gen 0, rc.gen 2 * rc.gen 0]
  hy_ind : LinearIndependent ℚ y_C
  hD₀_eq : D₀ = Submodule.span ℚ (Set.range y_C)
  E₀ : D₀ → ℂˣ
  hE₀_zero : E₀ 0 = 1
  hE₀_add : ∀ u v : D₀, E₀ (u + v) = E₀ u * E₀ v
  hE₀_mem : ∀ u : D₀, ((E₀ u : ℂˣ) : ℂ) ∈ rc.Ω_sub
  hE₀_y : ∀ j : Fin 4,
    ((E₀ ⟨y_C j, by rw [hD₀_eq]; exact Submodule.subset_span ⟨j, rfl⟩⟩ : ℂˣ) : ℂ) =
      ![1, (a : ℂ), rc.gen 2, (N : ℂ)] j
  hE₀_ker : ∀ u : D₀, E₀ u = 1 ↔ ∃ k : ℤ, (u : ℂ) = (k : ℂ) * rc.gen 1
  hE₀_roots : ∀ ζ : ℂˣ, IsOfFinOrder ζ → ∃ u : D₀, E₀ u = ζ

/-- Construction of `QuadTowerConfig a d N` whenever `a ≥ 2`, `Irrational (Real.sqrt d)`,
`N ≥ 2`, and some prime `p` divides `N.toNat` without dividing `a`. -/
private noncomputable def buildQuadTowerConfig {a d : ℕ} (ha : 2 ≤ a)
    (hd : Irrational (Real.sqrt (d : ℝ))) {N : ℤ} (hN : 2 ≤ N)
    (hprime : ∃ p : ℕ, Nat.Prime p ∧ ¬ p ∣ a ∧ p ∣ N.toNat) :
    QuadTowerConfig a d N := by
  classical
  have h32_nonint : ¬ ∃ m : ℤ, ((3 : ℚ) / 2) = (m : ℚ) := by
    rintro ⟨m, hm⟩
    have h1 : (3 : ℤ) = 2 * m := by
      have hq : (3 : ℚ) = 2 * (m : ℚ) := by linarith
      exact_mod_cast hq
    omega
  let rc : RatConfig (3 / 2) 2 := buildRatConfig (3 / 2) (by norm_num) h32_nonint 2 le_rfl
  let αC : ℂ := ((Real.sqrt (d : ℝ) : ℝ) : ℂ)
  have hα_sq : αC ^ (2 : ℕ) = (d : ℂ) := by
    dsimp only [αC]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg d), Complex.ofReal_natCast]
  have hα_irr : ∀ c : ℚ, (c : ℂ) ≠ αC := by
    intro c hc
    apply hd
    refine ⟨c, Complex.ofReal_injective ?_⟩
    rw [Complex.ofReal_ratCast]
    exact hc
  have hα_ne : αC ≠ 0 := by
    intro h0
    exact hα_irr 0 (by simpa using h0.symm)
  have hα_B₀ : αC ∈ rc.B₀ := by
    rw [rc.hB₀_eq]
    refine algCl_relAlgClosed ⊥ αC ?_
    refine IsAlgebraic.of_pow (n := 2) two_pos ?_
    rw [hα_sq]
    exact isAlgebraic_algebraMap (R := ↥(algCl (⊥ : IntermediateField ℚ ℂ))) (A := ℂ)
      (d : ↥(algCl (⊥ : IntermediateField ℚ ℂ)))
  have hα_mem : αC ∈ rc.Ω_sub := rc.hB₀_le hα_B₀
  have hgen_ne : ∀ i : Fin 4, rc.gen i ≠ 0 := by
    intro i h0
    apply rc.hgen_ind.transcendental i
    rw [h0]; exact isAlgebraic_zero
  let y_C : Fin 4 → ℂ := ![rc.gen 1, rc.gen 0, αC * rc.gen 0, rc.gen 2 * rc.gen 0]
  have hy_mem : ∀ j : Fin 4, y_C j ∈ rc.Ω_sub := by
    intro j
    fin_cases j
    · exact rc.hgen_mem 1
    · exact rc.hgen_mem 0
    · exact rc.Ω_sub.mul_mem hα_mem (rc.hgen_mem 0)
    · exact rc.Ω_sub.mul_mem (rc.hgen_mem 2) (rc.hgen_mem 0)
  have hy_ind : LinearIndependent ℚ y_C := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : (c 0 : ℂ) * rc.gen 1 + (c 1 : ℂ) * rc.gen 0 + (c 2 : ℂ) * (αC * rc.gen 0) +
        (c 3 : ℂ) * (rc.gen 2 * rc.gen 0) = 0 := by
      simpa [y_C, Fin.sum_univ_four, Rat.smul_def, add_assoc] using hc
    have hc12_mem : (c 1 : ℂ) + (c 2 : ℂ) * αC ∈ rc.B₀ :=
      rc.B₀.add_mem (by simpa [Rat.cast_def] using rc.B₀.algebraMap_mem (c 1))
        (rc.B₀.mul_mem (by simpa [Rat.cast_def] using rc.B₀.algebraMap_mem (c 2)) hα_B₀)
    let b0 : ↥rc.B₀ := algebraMap ℚ ↥rc.B₀ (c 0)
    let b12 : ↥rc.B₀ := ⟨(c 1 : ℂ) + (c 2 : ℂ) * αC, hc12_mem⟩
    let b3 : ↥rc.B₀ := algebraMap ℚ ↥rc.B₀ (c 3)
    let P : MvPolynomial (Fin 4) ↥rc.B₀ :=
      MvPolynomial.C b0 * MvPolynomial.X 1 + MvPolynomial.C b12 * MvPolynomial.X 0 +
        MvPolynomial.C b3 * MvPolynomial.X 2 * MvPolynomial.X 0
    have hP_eval : MvPolynomial.aeval rc.gen P = 0 := by
      simp only [P, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
      change ((c 0 : ℚ) : ℂ) * rc.gen 1 + ((c 1 : ℂ) + (c 2 : ℂ) * αC) * rc.gen 0 +
        ((c 3 : ℚ) : ℂ) * rc.gen 2 * rc.gen 0 = 0
      linear_combination hsum
    have hP0 : P = 0 := (algebraicIndependent_iff.mp rc.hgen_ind) P hP_eval
    have hev : ∀ v : Fin 4 → ↥rc.B₀, b0 * v 1 + b12 * v 0 + b3 * v 2 * v 0 = 0 := by
      intro v
      have h := congrArg (MvPolynomial.eval v) hP0
      simpa [P] using h
    have hc0 : c 0 = 0 := by
      have h := hev ![0, 1, 0, 0]
      simp at h
      have h' := congrArg Subtype.val h
      simpa [b0] using h'
    have hc12 : (c 1 : ℂ) + (c 2 : ℂ) * αC = 0 := by
      have h := hev ![1, 0, 0, 0]
      simp at h
      exact congrArg Subtype.val h
    have hc3 : c 3 = 0 := by
      have h := hev ![1, 0, 1, 0]
      simp [hc0, b0] at h
      have h' := congrArg Subtype.val h
      have h'' : ((c 1 : ℂ) + (c 2 : ℂ) * αC) + ((b3 : ↥rc.B₀) : ℂ) = 0 := h'
      rw [hc12, zero_add] at h''
      simpa [b3] using h''
    have hc2 : c 2 = 0 := by
      by_contra h2
      apply hα_irr (-(c 1) / c 2)
      have h2C : (c 2 : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr h2
      push_cast; field_simp; linear_combination -hc12
    have hc1 : c 1 = 0 := by
      rw [hc2] at hc12
      simpa using hc12
    intro j
    fin_cases j
    · exact hc0
    · exact hc1
    · exact hc2
    · exact hc3
  let D₀ : Submodule ℚ ℂ := Submodule.span ℚ (Set.range y_C)
  have hD₀_le : ∀ x ∈ D₀, x ∈ rc.Ω_sub := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j, rfl⟩; exact hy_mem j
    · exact rc.Ω_sub.zero_mem
    · intro x₁ x₂ _ _ hx₁ hx₂; exact rc.Ω_sub.add_mem hx₁ hx₂
    · intro q x₁ _ hx₁
      rw [Rat.smul_def]
      exact rc.Ω_sub.mul_mem (rc.Ω_sub.algebraMap_mem q) hx₁
  let bD₀ : Module.Basis (Fin 4) ℚ D₀ := Module.Basis.span hy_ind
  have hbD₀ : ∀ j : Fin 4, (bD₀ j : ℂ) = y_C j := fun j =>
    congrArg Subtype.val (Module.Basis.span_apply hy_ind j)
  let E_coord : (Fin 4 → ℚ) → ℂˣ := fun q =>
    qRootUnit (2 * q 0) * qPowUnit (a : ℂ) (q 1) * qPowUnit (rc.gen 2) (q 2) *
      qPowUnit (N : ℂ) (q 3)
  let E₀ : D₀ → ℂˣ := fun u => E_coord (bD₀.repr u)
  have hE₀_val : ∀ u : D₀, ((E₀ u : ℂˣ) : ℂ) =
      qRoot (2 * bD₀.repr u 0) * qPow (a : ℂ) (bD₀.repr u 1) * qPow (rc.gen 2) (bD₀.repr u 2) *
        qPow (N : ℂ) (bD₀.repr u 3) := fun _ => rfl
  have hE₀_zero : E₀ 0 = 1 := by
    apply Units.ext
    rw [hE₀_val]
    simp [qRoot_zero, qPow_zero]
  have hE₀_add : ∀ u v : D₀, E₀ (u + v) = E₀ u * E₀ v := by
    intro u v
    apply Units.ext
    change ((E₀ (u + v) : ℂˣ) : ℂ) = ((E₀ u : ℂˣ) : ℂ) * ((E₀ v : ℂˣ) : ℂ)
    rw [hE₀_val (u + v), hE₀_val u, hE₀_val v]
    simp only [map_add, Finsupp.add_apply, mul_add, qRoot_add, qPow_add]
    ring
  have ha_ne_C : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_ne_C : (N : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have ha_mem : (a : ℂ) ∈ rc.Ω_sub := rc.Ω_sub.natCast_mem a
  have hN_mem : (N : ℂ) ∈ rc.Ω_sub := rc.Ω_sub.intCast_mem N
  have hE₀_mem : ∀ u : D₀, ((E₀ u : ℂˣ) : ℂ) ∈ rc.Ω_sub := by
    intro u
    rw [hE₀_val]
    exact rc.Ω_sub.mul_mem (rc.Ω_sub.mul_mem (rc.Ω_sub.mul_mem
      (qRoot_mem_of_relAlgClosed rc.hΩ_algCl _)
      (qPow_mem_of_relAlgClosed rc.hΩ_algCl ha_mem ha_ne_C _))
      (qPow_mem_of_relAlgClosed rc.hΩ_algCl (rc.hgen_mem 2) (hgen_ne 2) _))
      (qPow_mem_of_relAlgClosed rc.hΩ_algCl hN_mem hN_ne_C _)
  have hqRoot2 : qRoot 2 = 1 := (qRoot_eq_one_iff 2).mpr ⟨1, by norm_num⟩
  have hE₀_y : ∀ j : Fin 4,
      ((E₀ ⟨y_C j, Submodule.subset_span ⟨j, rfl⟩⟩ : ℂˣ) : ℂ) =
        ![1, (a : ℂ), rc.gen 2, (N : ℂ)] j := by
    intro j
    have hrepr : bD₀.repr ⟨y_C j, Submodule.subset_span ⟨j, rfl⟩⟩ = Finsupp.single j 1 := by
      have hbj : (⟨y_C j, Submodule.subset_span ⟨j, rfl⟩⟩ : D₀) = bD₀ j :=
        (Module.Basis.span_apply hy_ind j).symm
      rw [hbj, bD₀.repr_self]
    rw [hE₀_val, hrepr]
    fin_cases j <;>
      simp [qRoot_zero, qPow_zero, qPow_one ha_ne_C, qPow_one (hgen_ne 2),
        qPow_one hN_ne_C, hqRoot2]
  have hE₀_ker : ∀ u : D₀, E₀ u = 1 ↔ ∃ k : ℤ, (u : ℂ) = (k : ℂ) * rc.gen 1 := by
    obtain ⟨p, hp, hna, hdvd⟩ := hprime
    intro u
    let q : Fin 4 → ℚ := bD₀.repr u
    have hu_sum : (u : ℂ) = ∑ j : Fin 4, (q j : ℂ) * y_C j := by
      have h1 := congrArg (fun x : D₀ => (x : ℂ)) (bD₀.sum_repr u).symm
      rw [Submodule.coe_sum] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      change q j • (bD₀ j : ℂ) = (q j : ℂ) * y_C j
      rw [Rat.smul_def, hbD₀ j]
    constructor
    · intro h1
      have h1C : ((E₀ u : ℂˣ) : ℂ) = 1 := congrArg (fun w : ℂˣ => (w : ℂ)) h1
      let m : ℕ := ∏ j : Fin 4, (q j).den
      have hm_pos : 0 < m := Finset.prod_pos fun j _ => (q j).pos
      have hex_int : ∀ j : Fin 4, ∃ e : ℤ, (e : ℚ) = (m : ℚ) * q j := by
        intro j
        have hdvd_m : (q j).den ∣ m :=
          Finset.dvd_prod_of_mem (fun j' => (q j').den) (Finset.mem_univ j)
        rcases hdvd_m with ⟨c, hc⟩
        refine ⟨(c : ℤ) * (q j).num, ?_⟩
        rw [hc]
        have hq := Rat.mul_den_eq_num (q j)
        push_cast
        linear_combination (c : ℚ) * hq.symm
      choose e he using hex_int
      have hpow_m : (a : ℂ) ^ (e 1) * rc.gen 2 ^ (e 2) * (N : ℂ) ^ (e 3) = 1 := by
        have hpow := congrArg (fun z : ℂ => z ^ m) h1C
        simp only [one_pow] at hpow
        have hroot_m : qRoot (2 * q 0) ^ m = 1 := by
          dsimp only [qRoot]
          rw [← Complex.exp_nat_mul]
          have harg : (m : ℂ) * (((2 * q 0 : ℚ) : ℂ) * (Real.pi : ℂ) * Complex.I) =
              (e 0 : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
            have h0 : (e 0 : ℂ) = (m : ℂ) * (q 0 : ℂ) := by exact_mod_cast he 0
            push_cast
            linear_combination (2 * (Real.pi : ℂ) * Complex.I) * h0.symm
          rw [harg, Complex.exp_int_mul_two_pi_mul_I]
        have hqpow_m : ∀ {w : ℂ} (_hw : w ≠ 0) (j : Fin 4), qPow w (q j) ^ m = w ^ (e j) := by
          intro w hw j
          dsimp only [qPow]
          rw [← Complex.exp_nat_mul]
          have harg : (m : ℂ) * ((q j : ℂ) * Complex.log w) = (e j : ℂ) * Complex.log w := by
            have hj : (e j : ℂ) = (m : ℂ) * (q j : ℂ) := by exact_mod_cast he j
            linear_combination Complex.log w * hj.symm
          rw [harg, Complex.exp_int_mul, Complex.exp_log hw]
        rw [hE₀_val] at hpow
        simp only [mul_pow] at hpow
        change qRoot (2 * q 0) ^ m * qPow (a : ℂ) (q 1) ^ m * qPow (rc.gen 2) (q 2) ^ m *
          qPow (N : ℂ) (q 3) ^ m = 1 at hpow
        rw [hroot_m, hqpow_m ha_ne_C 1, hqpow_m (hgen_ne 2) 2, hqpow_m hN_ne_C 3, one_mul] at hpow
        exact hpow
      have hc_mem : (a : ℂ) ^ (e 1) * (N : ℂ) ^ (e 3) ∈ rc.B₀ :=
        rc.B₀.mul_mem (zpow_mem (rc.B₀.natCast_mem a) _) (zpow_mem (rc.B₀.intCast_mem N) _)
      have hc_ne : (a : ℂ) ^ (e 1) * (N : ℂ) ^ (e 3) ≠ 0 :=
        mul_ne_zero (zpow_ne_zero _ ha_ne_C) (zpow_ne_zero _ hN_ne_C)
      have he2 : e 2 = 0 :=
        zpow_exp_eq_zero_of_transcendental (rc.hgen_ind.transcendental 2) hc_mem hc_ne
          (by linear_combination hpow_m)
      have haN : (a : ℂ) ^ (e 1) * (N : ℂ) ^ (e 3) = 1 := by
        rw [he2, zpow_zero, mul_one] at hpow_m
        exact hpow_m
      obtain ⟨he1, he3⟩ := nat_zpow_mul_zpow_eq_one ha hN hp hna hdvd haN
      have hq_zero : ∀ j : Fin 4, e j = 0 → q j = 0 := by
        intro j hej
        have hmq := he j
        rw [hej, Int.cast_zero] at hmq
        exact (mul_eq_zero.mp hmq.symm).resolve_left (Nat.cast_ne_zero.mpr hm_pos.ne')
      have hq1 : q 1 = 0 := hq_zero 1 he1
      have hq2 : q 2 = 0 := hq_zero 2 he2
      have hq3 : q 3 = 0 := hq_zero 3 he3
      have hroot1 : qRoot (2 * q 0) = 1 := by
        rw [hE₀_val] at h1C
        change qRoot (2 * q 0) * qPow (a : ℂ) (q 1) * qPow (rc.gen 2) (q 2) *
          qPow (N : ℂ) (q 3) = 1 at h1C
        rw [hq1, hq2, hq3] at h1C
        simpa [qPow_zero] using h1C
      rcases (qRoot_eq_one_iff (2 * q 0)).mp hroot1 with ⟨k, hk⟩
      have hq0 : q 0 = k := by linarith
      refine ⟨k, ?_⟩
      rw [hu_sum, Fin.sum_univ_four, hq1, hq2, hq3, hq0]
      simp [y_C]
    · rintro ⟨k, hk⟩
      have hu_eq : u = (k : ℚ) • bD₀ 0 := by
        apply Subtype.ext
        rw [hk]
        change (k : ℂ) * rc.gen 1 = (k : ℚ) • (bD₀ 0 : ℂ)
        rw [Rat.smul_def, hbD₀ 0]
        simp [y_C]
      have hrepr : bD₀.repr u = (k : ℚ) • Finsupp.single 0 1 := by
        rw [hu_eq, map_smul, bD₀.repr_self]
      apply Units.ext
      rw [hE₀_val, hrepr]
      have hroot1 : qRoot (2 * (k : ℚ)) = 1 := (qRoot_eq_one_iff _).mpr ⟨k, rfl⟩
      simp [hroot1, qPow_zero]
  have hE₀_roots : ∀ ζ : ℂˣ, IsOfFinOrder ζ → ∃ u : D₀, E₀ u = ζ := by
    intro ζ hζ
    rcases exists_qRootUnit_of_isOfFinOrder hζ with ⟨q0, hq0⟩
    refine ⟨(q0 / 2) • bD₀ 0, ?_⟩
    apply Units.ext
    have hrepr : bD₀.repr ((q0 / 2) • bD₀ 0) = (q0 / 2) • Finsupp.single 0 1 := by
      rw [map_smul, bD₀.repr_self]
    rw [hE₀_val, hrepr]
    have hq0C := congrArg (fun w : ℂˣ => (w : ℂ)) hq0
    simp only [qRootUnit, Units.val_mk0] at hq0C
    have h2 : 2 * (q0 / 2) = q0 := by ring
    simp [qPow_zero, h2, hq0C]
  exact
    { rc := rc
      αC := αC
      hα_sq := hα_sq
      hα_ne := hα_ne
      hα_B₀ := hα_B₀
      hα_irr := hα_irr
      D₀ := D₀
      hD₀_le := hD₀_le
      y_C := y_C
      hy_eq := rfl
      hy_ind := hy_ind
      hD₀_eq := rfl
      E₀ := E₀
      hE₀_zero := hE₀_zero
      hE₀_add := hE₀_add
      hE₀_mem := hE₀_mem
      hE₀_y := hE₀_y
      hE₀_ker := hE₀_ker
      hE₀_roots := hE₀_roots }

private noncomputable def QuadTowerConfig.D₀_in_Ω {a d : ℕ} {N : ℤ}
    (cfg : QuadTowerConfig a d N) : Submodule ℚ ↥cfg.rc.Ω_sub :=
  cfg.D₀.comap (Submodule.subtype (cfg.rc.Ω_sub.toSubmodule))

private noncomputable def QuadTowerConfig.E₀_in_Ω {a d : ℕ} {N : ℤ}
    (cfg : QuadTowerConfig a d N) : cfg.D₀_in_Ω → (↥cfg.rc.Ω_sub)ˣ := fun u =>
  Units.mk0 ⟨(cfg.E₀ ⟨u.1.1, u.2⟩ : ℂ), cfg.hE₀_mem ⟨u.1.1, u.2⟩⟩
    (fun h0 => (cfg.E₀ ⟨u.1.1, u.2⟩).ne_zero (congrArg Subtype.val h0))

private theorem QuadTowerConfig.y_mem {a d : ℕ} {N : ℤ}
    (cfg : QuadTowerConfig a d N) (j : Fin 4) : cfg.y_C j ∈ cfg.D₀ := by
  rw [cfg.hD₀_eq]; exact Submodule.subset_span ⟨j, rfl⟩

/-- Seed predimension non-negativity on every subspace `W ≤ D₀` missing at least one of
`ℓ, α ℓ, γ ℓ`, proved via `PiTower.RationalTowerBarrier.rat_trdeg_of_lift`. -/
private theorem QuadTowerConfig.predim_of_not_T {a d : ℕ} {N : ℤ}
    (cfg : QuadTowerConfig a d N) (ha : 2 ≤ a) (hN : 2 ≤ N) :
    ∀ W : Submodule ℚ ↥cfg.rc.Ω_sub, ∀ hW : W ≤ cfg.D₀_in_Ω,
      (∃ j : Fin 4, j ≠ 0 ∧ ∀ w ∈ W, (w : ℂ) ≠ cfg.y_C j) →
      PiTower.FrozenRound4.ZilberPredimNonnegOverQBar cfg.E₀_in_Ω W hW := by
  classical
  intro W hW hT
  let Ω := ↥cfg.rc.Ω_sub
  let bD₀_C : Module.Basis (Fin 4) ℚ cfg.D₀ :=
    (Module.Basis.span cfg.hy_ind).map (LinearEquiv.ofEq _ _ cfg.hD₀_eq.symm)
  have hbD₀_C_apply : ∀ j : Fin 4, (bD₀_C j : ℂ) = cfg.y_C j := by
    intro j
    simp [bD₀_C, Module.Basis.span_apply]
  have : Algebra.IsAlgebraic ℚ ↥cfg.rc.B₀_in_Ω := cfg.rc.B₀_in_Ω_isAlgebraic
  let genΩ : Fin 4 → Ω := fun i => ⟨cfg.rc.gen i, cfg.rc.hgen_mem i⟩
  let B := ↥cfg.rc.B₀_in_Ω
  have hgenΩ_ind : AlgebraicIndependent B genΩ := cfg.rc.genΩ_ind
  let φ : Frac4 B →ₐ[B] Ω :=
    IsFractionRing.liftAlgHom (algebraicIndependent_iff_injective_aeval.mp hgenΩ_ind)
  have hφ_X : ∀ i : Fin 4, φ (algebraMap (MvPolynomial (Fin 4) B) (Frac4 B) (MvPolynomial.X i)) = genΩ i := by
    intro i
    dsimp only [φ]
    rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    exact MvPolynomial.aeval_X genΩ i
  unfold PiTower.FrozenRound4.ZilberPredimNonnegOverQBar
  rw [trdeg_adjoin_algCl_eq, ← trdeg_adjoin_of_isAlgebraic_base cfg.rc.B₀_in_Ω]
  have : FiniteDimensional ℚ cfg.D₀ := Module.Finite.of_basis bD₀_C
  have hD_fin : Module.finrank ℚ cfg.D₀ = 4 := by
    rw [Module.finrank_eq_card_basis bD₀_C, Fintype.card_fin]
  have : FiniteDimensional ℚ W := by
    have hfd : FiniteDimensional ℚ cfg.D₀_in_Ω := by
      let eD : cfg.D₀_in_Ω ≃ₗ[ℚ] cfg.D₀ :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun x => ⟨⟨x.1, cfg.hD₀_le x.1 x.2⟩, x.2⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl,
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      exact eD.symm.finiteDimensional
    exact Submodule.finiteDimensional_of_le hW
  let emb : Ω →ₗ[ℚ] ℂ := Submodule.subtype cfg.rc.Ω_sub.toSubmodule
  have hemb_inj : Function.Injective emb := Subtype.val_injective
  let W_C : Submodule ℚ ℂ := W.map emb
  have hWC_fin : Module.finrank ℚ W_C = Module.finrank ℚ W :=
    (Submodule.equivMapOfInjective emb hemb_inj W).finrank_eq.symm
  have hWC_le : W_C ≤ cfg.D₀ := by
    rintro _ ⟨w, hw, rfl⟩
    exact hW hw
  obtain ⟨j₀, hj₀, hj₀W⟩ := hT
  have hy_notin : cfg.y_C j₀ ∉ W_C := by
    rintro ⟨w, hw, hwe⟩
    exact hj₀W w hw hwe
  have hk : Module.finrank ℚ W < 4 := by
    by_contra hk4
    have hle : Module.finrank ℚ W_C ≤ Module.finrank ℚ cfg.D₀ := Submodule.finrank_mono hWC_le
    have hWC_eq : W_C = cfg.D₀ := Submodule.eq_of_le_of_finrank_eq hWC_le (by omega)
    exact hy_notin (hWC_eq ▸ cfg.y_mem j₀)
  let k : ℕ := Module.finrank ℚ W
  rw [← Module.finrank_eq_rank ℚ W]
  let vB : Module.Basis (Fin k) ℚ W := Module.finBasis ℚ W
  let q : Fin k → Fin 4 → ℚ := fun s j => bD₀_C.repr ⟨(vB s : Ω).1, hW (vB s).2⟩ j
  have hq_ind : LinearIndependent ℚ q := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum0 : ∑ s : Fin k, c s • vB s = 0 := by
      apply Subtype.ext; apply Subtype.ext
      have hrepr0 : bD₀_C.repr ⟨((∑ s : Fin k, c s • vB s : W) : Ω).1,
          hW (∑ s : Fin k, c s • vB s).2⟩ = 0 := by
        ext j
        have hlin : (⟨((∑ s : Fin k, c s • vB s : W) : Ω).1,
            hW (∑ s : Fin k, c s • vB s).2⟩ : cfg.D₀) =
            ∑ s : Fin k, c s • (⟨(vB s : Ω).1, hW (vB s).2⟩ : cfg.D₀) := by
          apply Subtype.ext; simp
        rw [hlin, map_sum]
        simpa [q, Finset.sum_apply, Rat.smul_def] using congrFun hc j
      have hd0 := bD₀_C.repr.injective (hrepr0.trans (map_zero bD₀_C.repr).symm)
      exact congrArg (fun x : cfg.D₀ => (x : ℂ)) hd0
    exact (Fintype.linearIndependent_iff.mp vB.linearIndependent) c hsum0
  have hv_sum : ∀ s : Fin k, ((vB s : Ω) : ℂ) = ∑ j : Fin 4, (q s j : ℂ) * cfg.y_C j := by
    intro s
    have h1 := congrArg (fun x : cfg.D₀ => (x : ℂ))
      (bD₀_C.sum_repr ⟨(vB s : Ω).1, hW (vB s).2⟩).symm
    rw [Submodule.coe_sum] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    change q s j • (bD₀_C j : ℂ) = (q s j : ℂ) * cfg.y_C j
    rw [Rat.smul_def, hbD₀_C_apply j]
  have hT' : k = 3 → ∃ s, q s 0 ≠ 0 := by
    intro hk3
    by_contra hall
    push Not at hall
    let T_C : Submodule ℚ ℂ := Submodule.span ℚ (Set.range fun i : Fin 3 => cfg.y_C i.succ)
    have hWT : W_C ≤ T_C := by
      rintro _ ⟨w, hw, rfl⟩
      have hw_sum : (⟨w, hw⟩ : W) = ∑ s, vB.repr ⟨w, hw⟩ s • vB s := (vB.sum_repr _).symm
      have hwC : emb w = ∑ s, vB.repr ⟨w, hw⟩ s • ((vB s : Ω) : ℂ) := by
        have h1 := congrArg (fun u : W => ((u : Ω) : ℂ)) hw_sum
        simp only [Submodule.coe_sum, Submodule.coe_smul] at h1
        change ((w : Ω) : ℂ) = _
        rw [h1]
        change cfg.rc.Ω_sub.val (∑ s, vB.repr ⟨w, hw⟩ s • (vB s : Ω)) = _
        rw [map_sum]
        rfl
      rw [hwC]
      refine Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ ?_
      rw [hv_sum s, Fin.sum_univ_four, hall s, Rat.cast_zero, zero_mul, zero_add]
      refine T_C.add_mem (T_C.add_mem ?_ ?_) ?_
      · exact T_C.smul_of_tower_mem (q s 1) (Submodule.subset_span ⟨0, rfl⟩) |>
          fun h => by simpa [Rat.smul_def] using h
      · exact T_C.smul_of_tower_mem (q s 2) (Submodule.subset_span ⟨1, rfl⟩) |>
          fun h => by simpa [Rat.smul_def] using h
      · exact T_C.smul_of_tower_mem (q s 3) (Submodule.subset_span ⟨2, rfl⟩) |>
          fun h => by simpa [Rat.smul_def] using h
    have : FiniteDimensional ℚ T_C := FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
    have hT_fin : Module.finrank ℚ T_C = 3 := by
      have hli : LinearIndependent ℚ (fun i : Fin 3 => cfg.y_C i.succ) :=
        cfg.hy_ind.comp _ (Fin.succ_injective _)
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hWT_eq : W_C = T_C :=
      Submodule.eq_of_le_of_finrank_eq hWT (by rw [hWC_fin, hT_fin]; exact hk3)
    apply hy_notin
    rw [hWT_eq]
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hj₀
    exact Submodule.subset_span ⟨i, rfl⟩
  let m : ℕ := ∏ s : Fin k, ∏ j : Fin 4, (q s j).den
  have hm_pos : 0 < m :=
    Finset.prod_pos fun s _ => Finset.prod_pos fun j _ => (q s j).pos
  have hex_e : ∀ s j, ∃ z : ℤ, (z : ℚ) = (m : ℚ) * q s j := by
    intro s j
    have hdvd : (q s j).den ∣ m :=
      dvd_trans (Finset.dvd_prod_of_mem (fun j' => (q s j').den) (Finset.mem_univ j))
        (Finset.dvd_prod_of_mem (fun s' => ∏ j' : Fin 4, (q s' j').den) (Finset.mem_univ s))
    rcases hdvd with ⟨c, hc⟩
    refine ⟨(c : ℤ) * (q s j).num, ?_⟩
    rw [hc]
    have hqj := Rat.mul_den_eq_num (q s j)
    push_cast
    linear_combination (c : ℚ) * hqj.symm
  choose e he using hex_e
  let αB : B := ⟨⟨cfg.αC, cfg.rc.hB₀_le cfg.hα_B₀⟩, cfg.hα_B₀⟩
  have hαB : ∀ c : ℚ, (c : B) ≠ αB := by
    intro c h
    apply cfg.hα_irr c
    have h1 := congrArg (fun x : B => ((x : Ω) : ℂ)) h
    rw [← map_ratCast (cfg.rc.Ω_sub.val.toRingHom.comp cfg.rc.B₀_in_Ω.val.toRingHom) c]
    exact h1
  have haB_ne : (a : B) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNB_ne : (N : B) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  let c : Fin k → B := fun s => (a : B) ^ (e s 1) * (N : B) ^ (e s 3)
  have hc : ∀ s, c s ≠ 0 := fun s =>
    mul_ne_zero (zpow_ne_zero _ haB_ne) (zpow_ne_zero _ hNB_ne)
  have hc_val : ∀ s, (((c s : B) : Ω) : ℂ) = (a : ℂ) ^ (e s 1) * (N : ℂ) ^ (e s 3) := by
    intro s
    let f : B →+* ℂ := cfg.rc.Ω_sub.val.toRingHom.comp cfg.rc.B₀_in_Ω.val.toRingHom
    change f ((a : B) ^ (e s 1) * (N : B) ^ (e s 3)) = _
    rw [map_mul, map_zpow₀, map_zpow₀, map_natCast, map_intCast]
  let L_W : IntermediateField B Ω :=
    IntermediateField.adjoin B (PiTower.FrozenRound4.expGraphSet cfg.E₀_in_Ω W hW)
  have hy_vals : cfg.y_C 0 = cfg.rc.gen 1 ∧ cfg.y_C 1 = cfg.rc.gen 0 ∧
      cfg.y_C 2 = cfg.αC * cfg.rc.gen 0 ∧ cfg.y_C 3 = cfg.rc.gen 2 * cfg.rc.gen 0 := by
    rw [cfg.hy_eq]
    exact ⟨rfl, rfl, rfl, rfl⟩
  refine rat_trdeg_of_lift hαB hk q hq_ind hT' m hm_pos e he c hc φ L_W ?_ ?_
  · intro s
    have hEq : φ ((e s 0 : Frac4 B) *
            algebraMap (MvPolynomial (Fin 4) B) (Frac4 B) (MvPolynomial.X 1) +
         (e s 1 : Frac4 B) *
            algebraMap (MvPolynomial (Fin 4) B) (Frac4 B) (MvPolynomial.X 0) +
         (e s 2 : Frac4 B) *
            algebraMap B (Frac4 B) αB *
            algebraMap (MvPolynomial (Fin 4) B) (Frac4 B) (MvPolynomial.X 0) +
         (e s 3 : Frac4 B) *
            algebraMap (MvPolynomial (Fin 4) B) (Frac4 B) (MvPolynomial.X 2) *
            algebraMap (MvPolynomial (Fin 4) B) (Frac4 B) (MvPolynomial.X 0)) =
        (m : Ω) * (vB s : Ω) := by
      apply Subtype.ext
      change cfg.rc.Ω_sub.val (φ _) = cfg.rc.Ω_sub.val ((m : Ω) * (vB s : Ω))
      simp only [map_add, map_mul, map_intCast, map_natCast, hφ_X, AlgHom.commutes]
      change (e s 0 : ℂ) * cfg.rc.gen 1 + (e s 1 : ℂ) * cfg.rc.gen 0 +
        (e s 2 : ℂ) * cfg.αC * cfg.rc.gen 0 + (e s 3 : ℂ) * cfg.rc.gen 2 * cfg.rc.gen 0 =
        (m : ℂ) * ((vB s : Ω) : ℂ)
      rw [hv_sum, Fin.sum_univ_four]
      have heC : ∀ j : Fin 4, (e s j : ℂ) = (m : ℂ) * (q s j : ℂ) := by
        intro j; exact_mod_cast he s j
      rcases hy_vals with ⟨hy0, hy1, hy2, hy3⟩
      rw [hy0, hy1, hy2, hy3, heC 0, heC 1, heC 2, heC 3]
      ring
    rw [hEq]
    exact L_W.mul_mem (L_W.natCast_mem m)
      (IntermediateField.subset_adjoin B _ (Or.inl (vB s).2))
  · intro s
    have hEq : φ (algebraMap B (Frac4 B) (c s) *
         (algebraMap (MvPolynomial (Fin 4) B) (Frac4 B)
            (MvPolynomial.X 2)) ^ (e s 2)) =
        ((cfg.E₀_in_Ω ⟨(vB s : Ω), hW (vB s).2⟩ : Ωˣ) : Ω) ^ m := by
      apply Subtype.ext
      have hE_eq : (((cfg.E₀_in_Ω ⟨(vB s : Ω), hW (vB s).2⟩ : Ωˣ) : Ω) : ℂ) ^ m =
          (a : ℂ) ^ (e s 1) * cfg.rc.gen 2 ^ (e s 2) * (N : ℂ) ^ (e s 3) := by
        have hv_sum' : (⟨(vB s : Ω).1, hW (vB s).2⟩ : cfg.D₀) =
            ∑ j : Fin 4, q s j • bD₀_C j := (bD₀_C.sum_repr _).symm
        have hE_zsmul : ∀ (u : cfg.D₀) (z : ℤ), cfg.E₀ (z • u) = cfg.E₀ u ^ z := by
          intro u z
          have hnat : ∀ n : ℕ, cfg.E₀ (n • u) = cfg.E₀ u ^ n := by
            intro n; induction n with
            | zero => simp [cfg.hE₀_zero]
            | succ n ih => rw [succ_nsmul, cfg.hE₀_add, ih, pow_succ]
          have hneg : ∀ v : cfg.D₀, cfg.E₀ (-v) = (cfg.E₀ v)⁻¹ := by
            intro v
            apply eq_inv_of_mul_eq_one_left
            rw [← cfg.hE₀_add, neg_add_cancel, cfg.hE₀_zero]
          cases z with
          | ofNat n => simpa [Int.ofNat_eq_natCast, zpow_natCast] using hnat n
          | negSucc n => rw [negSucc_zsmul, hneg, hnat (n + 1), zpow_negSucc]
        have hE_nsmul : ∀ (u : cfg.D₀) (n : ℕ), cfg.E₀ (n • u) = cfg.E₀ u ^ n := by
          intro u n; simpa using hE_zsmul u (n : ℤ)
        have hmd : m • (⟨(vB s : Ω).1, hW (vB s).2⟩ : cfg.D₀) =
            ∑ j : Fin 4, e s j • bD₀_C j := by
          rw [hv_sum', Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Int.cast_smul_eq_zsmul ℚ (e s j), he s j, ← Nat.cast_smul_eq_nsmul ℚ m,
            smul_smul]
        have hE_sum : ∀ S : Finset (Fin 4), ∀ f : Fin 4 → cfg.D₀,
            cfg.E₀ (∑ j ∈ S, f j) = ∏ j ∈ S, cfg.E₀ (f j) := by
          intro S f
          induction S using Finset.induction with
          | empty => simp [cfg.hE₀_zero]
          | insert j S hj ih =>
            rw [Finset.sum_insert hj, cfg.hE₀_add, Finset.prod_insert hj, ih]
        have hunit_eq : cfg.E₀ ⟨(vB s : Ω).1, hW (vB s).2⟩ ^ m =
            ∏ j : Fin 4, cfg.E₀ (bD₀_C j) ^ (e s j) := by
          rw [← hE_nsmul, hmd, hE_sum]
          exact Finset.prod_congr rfl fun j _ => hE_zsmul (bD₀_C j) (e s j)
        have hC_eq := congrArg (fun u : ℂˣ => (u : ℂ)) hunit_eq
        have hb_val : ∀ j : Fin 4, ((cfg.E₀ (bD₀_C j) : ℂˣ) : ℂ) =
            ![1, (a : ℂ), cfg.rc.gen 2, (N : ℂ)] j := by
          intro j
          have hEqj : bD₀_C j = ⟨cfg.y_C j, cfg.y_mem j⟩ := by
            apply Subtype.ext; exact hbD₀_C_apply j
          rw [hEqj]
          exact cfg.hE₀_y j
        simp only [Fin.prod_univ_four, Units.val_pow_eq_pow_val, Units.val_mul,
          Units.val_zpow_eq_zpow_val, hb_val] at hC_eq
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, one_zpow, one_mul] at hC_eq
        have hval : (((cfg.E₀_in_Ω ⟨(vB s : Ω), hW (vB s).2⟩ : Ωˣ) : Ω) : ℂ) =
            ((cfg.E₀ ⟨(vB s : Ω).1, hW (vB s).2⟩ : ℂˣ) : ℂ) := rfl
        rw [hval, hC_eq]
      have hφ_G : (φ (algebraMap B (Frac4 B) (c s) *
         (algebraMap (MvPolynomial (Fin 4) B) (Frac4 B)
            (MvPolynomial.X 2)) ^ (e s 2)) : ℂ) =
          (a : ℂ) ^ (e s 1) * (N : ℂ) ^ (e s 3) * cfg.rc.gen 2 ^ (e s 2) := by
        change cfg.rc.Ω_sub.val (φ _) = _
        simp only [map_mul, map_zpow₀, AlgHom.commutes, hφ_X]
        rw [← hc_val s]
        rfl
      change (φ _ : ℂ) = cfg.rc.Ω_sub.val (((cfg.E₀_in_Ω ⟨(vB s : Ω), hW (vB s).2⟩ : Ωˣ) : Ω) ^ m)
      rw [hφ_G, map_pow cfg.rc.Ω_sub.val]
      change _ = (((cfg.E₀_in_Ω ⟨(vB s : Ω), hW (vB s).2⟩ : Ωˣ) : Ω) : ℂ) ^ m
      rw [hE_eq]
      exact mul_right_comm ((a : ℂ) ^ (e s 1)) ((N : ℂ) ^ (e s 3)) (cfg.rc.gen 2 ^ (e s 2))
    rw [hEq]
    exact L_W.pow_mem (IntermediateField.subset_adjoin B _ (Or.inr ⟨vB s, rfl⟩)) m

private noncomputable def QuadTowerConfig.toPartialExpSubfield {a d : ℕ} {N : ℤ}
    (cfg : QuadTowerConfig a d N) : PartialExpSubfield where
  F := cfg.rc.Ω_sub
  hF_count := cfg.rc.hΩ_count
  hF_algCl := cfg.rc.hΩ_algCl
  D := cfg.D₀
  hD_le := cfg.hD₀_le
  E := cfg.E₀
  hE_zero := cfg.hE₀_zero
  hE_add := cfg.hE₀_add
  hE_mem := cfg.hE₀_mem
  hE_roots := cfg.hE₀_roots

/-- **Uniform Classical Lock-1 Barrier for `a^(a^√d) = N`
(`classical_conjectures_lock1_barrier_quad_tower_uniform`):**
For every integer base `a ≥ 2`, `d : ℕ` with `Irrational (Real.sqrt (d : ℝ))`, and `N ≥ 2`
admitting a prime divisor `p ∣ N.toNat` with `¬ p ∣ a`, there exists a countable algebraically
closed characteristic-zero exponential field `(K, E)` with surjective `E`, cyclic kernel `τ ℤ`,
`α ^ 2 = d` (`α` algebraic irrational), `γ` transcendental, and
`E ℓ = a`, `E (α * ℓ) = γ`, `E (γ * ℓ) = N` that simultaneously satisfies:
- `ExpFieldSchanuelLe K E 2`,
- `SatisfiesStrongFourExpFull K E` and `SatisfiesStrongFourExp K E`,
- `SatisfiesFourExp K E`, `SatisfiesFiveExp K E`, `SatisfiesSixExp K E`,
- `SatisfiesAIL K E`, `SatisfiesGelfondSchneider K E`, `SatisfiesBaker K E`, `SatisfiesHermiteLindemann K E`,
- `SatisfiesLWOverQBar K E` and `SatisfiesLW K E`,
- `SatisfiesSchanuelDefectSubspace K E 1` and `SatisfiesSchanuelDefect K E 1`,
while violating `ExpFieldSchanuelLe K E 3` and `SatisfiesSchanuelDefectSubspace K E 0`. -/
theorem classical_conjectures_lock1_barrier_quad_tower_uniform
    {a d : ℕ} (ha : 2 ≤ a) (hd : Irrational (Real.sqrt (d : ℝ)))
    {N : ℤ} (hN : 2 ≤ N)
    (hprime : ∃ p : ℕ, Nat.Prime p ∧ ¬ p ∣ a ∧ p ∣ N.toNat) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (τ ℓ α γ : K),
      E 0 = 1 ∧ (∀ x y : K, E (x + y) = E x * E y) ∧ Function.Surjective E ∧
      Transcendental ℚ τ ∧ α ^ (2 : ℕ) = (d : K) ∧
      IsAlgebraic ℚ α ∧ ¬ (∃ q : ℚ, (q : K) = α) ∧ Transcendental ℚ γ ∧
      ((E ℓ : Kˣ) : K) = (a : K) ∧ ((E (α * ℓ) : Kˣ) : K) = γ ∧
      ((E (γ * ℓ) : Kˣ) : K) = (N : K) ∧
      (∀ z : K, E z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ) ∧
      ExpFieldSchanuelLe K E 2 ∧
      SatisfiesStrongFourExpFull K E ∧ SatisfiesStrongFourExp K E ∧
      SatisfiesFourExp K E ∧ SatisfiesFiveExp K E ∧ SatisfiesSixExp K E ∧
      SatisfiesAIL K E ∧ SatisfiesGelfondSchneider K E ∧
      SatisfiesBaker K E ∧ SatisfiesHermiteLindemann K E ∧
      SatisfiesLWOverQBar K E ∧ SatisfiesLW K E ∧
      SatisfiesSchanuelDefectSubspace K E 1 ∧ SatisfiesSchanuelDefect K E 1 ∧
      ¬ ExpFieldSchanuelLe K E 3 ∧ ¬ SatisfiesSchanuelDefectSubspace K E 0 := by
  classical
  let cfg := buildQuadTowerConfig ha hd hN hprime
  let P₀ := cfg.toPartialExpSubfield
  let K_sub := elaField P₀
  let K := ↥K_sub
  have : IsAlgClosed K := isAlgClosed_elaField P₀
  have : Countable K := countable_elaField P₀
  let E : K → Kˣ := elaExp P₀
  have h0 : E 0 = 1 := elaExp_zero P₀
  have hadd : ∀ x y : K, E (x + y) = E x * E y := elaExp_add P₀
  have hsurj : Function.Surjective E := elaExp_surjective P₀
  have hΩ_le_K : cfg.rc.Ω_sub ≤ K_sub := elaChain_F_le_elaField P₀ 0
  let τ : K := ⟨cfg.rc.gen 1, hΩ_le_K (cfg.rc.hgen_mem 1)⟩
  let ℓ : K := ⟨cfg.rc.gen 0, hΩ_le_K (cfg.rc.hgen_mem 0)⟩
  let γ : K := ⟨cfg.rc.gen 2, hΩ_le_K (cfg.rc.hgen_mem 2)⟩
  let α : K := ⟨cfg.αC, hΩ_le_K (cfg.rc.hB₀_le cfg.hα_B₀)⟩
  let tK : Fin 3 → K := ![ℓ, α * ℓ, γ * ℓ]
  let T : Submodule ℚ K := Submodule.span ℚ (Set.range tK)
  let t : Fin 3 → T := fun j => ⟨tK j, Submodule.subset_span ⟨j, rfl⟩⟩
  let emb : K →ₗ[ℚ] ℂ := Submodule.subtype K_sub.toSubmodule
  have hemb_inj : Function.Injective emb := Subtype.val_injective
  have htK_C : ∀ j : Fin 3, ((tK j : K) : ℂ) = cfg.y_C j.succ := by
    intro j
    fin_cases j <;> simp [tK, ℓ, α, γ, cfg.hy_eq] <;> rfl
  have hy_stage : ∀ j : Fin 4, cfg.y_C j ∈ (elaChain P₀ 0).D := fun j => cfg.y_mem j
  have hyK : ∀ j : Fin 4, cfg.y_C j ∈ K_sub := fun j =>
    hΩ_le_K (cfg.hD₀_le _ (cfg.y_mem j))
  have hE_y : ∀ j : Fin 4,
      ((E ⟨cfg.y_C j, hyK j⟩ : Kˣ) : ℂ) = ![1, (a : ℂ), cfg.rc.gen 2, (N : ℂ)] j := by
    intro j
    change ((elaExpC P₀ ⟨cfg.y_C j, hyK j⟩ : ℂˣ) : ℂ) = _
    rw [elaExpC_eq_stage P₀ _ 0 (hy_stage j)]
    exact cfg.hE₀_y j
  have hy_vals : cfg.y_C 0 = cfg.rc.gen 1 ∧ cfg.y_C 1 = cfg.rc.gen 0 ∧
      cfg.y_C 2 = cfg.αC * cfg.rc.gen 0 ∧ cfg.y_C 3 = cfg.rc.gen 2 * cfg.rc.gen 0 := by
    rw [cfg.hy_eq]
    exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨hy0, hy1, hy2, hy3⟩ := hy_vals
  have hτ : Transcendental ℚ τ := by
    intro halg
    apply cfg.rc.hgen_ind.transcendental 1
    rcases halg with ⟨q, hq, hqeval⟩
    refine ⟨q.map (algebraMap ℚ ↥cfg.rc.B₀), Polynomial.map_ne_zero hq, ?_⟩
    have hcomp : Polynomial.aeval (cfg.rc.gen 1) (q.map (algebraMap ℚ ↥cfg.rc.B₀)) =
        ((Polynomial.aeval τ q : K) : ℂ) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.aeval_def]
      exact (Polynomial.hom_eval₂ q (algebraMap ℚ K) K_sub.val.toRingHom τ).symm
    rw [hcomp, hqeval]; rfl
  have hα_sq : α ^ (2 : ℕ) = (d : K) := by
    apply Subtype.ext
    change K_sub.val (α ^ (2 : ℕ)) = K_sub.val (d : K)
    rw [map_pow, map_natCast]
    exact cfg.hα_sq
  have hα_alg : IsAlgebraic ℚ α :=
    IsAlgebraic.of_pow (n := 2) two_pos (by
      rw [hα_sq]
      simpa using (isAlgebraic_algebraMap (R := ℚ) (A := K) (d : ℚ)))
  have hα_irr : ¬ (∃ q : ℚ, (q : K) = α) := by
    rintro ⟨q, hq⟩
    apply cfg.hα_irr q
    have h1 := congrArg (fun z : K => (z : ℂ)) hq
    rw [← map_ratCast K_sub.val q]
    exact h1
  have hγ : Transcendental ℚ γ := by
    intro halg
    apply cfg.rc.hgen_ind.transcendental 2
    rcases halg with ⟨q, hq, hqeval⟩
    refine ⟨q.map (algebraMap ℚ ↥cfg.rc.B₀), Polynomial.map_ne_zero hq, ?_⟩
    have hcomp : Polynomial.aeval (cfg.rc.gen 2) (q.map (algebraMap ℚ ↥cfg.rc.B₀)) =
        ((Polynomial.aeval γ q : K) : ℂ) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.aeval_def]
      exact (Polynomial.hom_eval₂ q (algebraMap ℚ K) K_sub.val.toRingHom γ).symm
    rw [hcomp, hqeval]; rfl
  have hEℓ : ((E ℓ : Kˣ) : K) = (a : K) := by
    apply Subtype.ext
    have hℓ : ℓ = ⟨cfg.y_C 1, hyK 1⟩ := Subtype.ext hy1.symm
    rw [hℓ, hE_y 1]
    change (a : ℂ) = K_sub.val (a : K)
    rw [map_natCast]
  have hEαℓ : ((E (α * ℓ) : Kˣ) : K) = γ := by
    apply Subtype.ext
    have hαℓ : α * ℓ = ⟨cfg.y_C 2, hyK 2⟩ := by
      apply Subtype.ext; change K_sub.val (α * ℓ) = _; rw [map_mul]; exact hy2.symm
    rw [hαℓ, hE_y 2]
    rfl
  have hEγℓ : ((E (γ * ℓ) : Kˣ) : K) = (N : K) := by
    apply Subtype.ext
    have hγℓ : γ * ℓ = ⟨cfg.y_C 3, hyK 3⟩ := by
      apply Subtype.ext; change K_sub.val (γ * ℓ) = _; rw [map_mul]; exact hy3.symm
    rw [hγℓ, hE_y 3]
    change (N : ℂ) = K_sub.val (N : K)
    rw [map_intCast]
  have hker : ∀ z : K, E z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ := by
    intro z
    rw [elaExp_ker P₀ z]
    constructor
    · rintro ⟨hzD₀, hE0⟩
      rcases (cfg.hE₀_ker ⟨z.1, hzD₀⟩).mp hE0 with ⟨k, hk⟩
      refine ⟨k, Subtype.ext ?_⟩
      change (z : ℂ) = K_sub.val ((k : K) * τ)
      simp only [map_mul, map_intCast]
      exact hk
    · rintro ⟨k, hk⟩
      have hkC : (z : ℂ) = (k : ℂ) * cfg.rc.gen 1 := by
        have h1 : (z : ℂ) = K_sub.val ((k : K) * τ) := congrArg (fun w : K => (w : ℂ)) hk
        simp only [map_mul, map_intCast] at h1
        exact h1
      have hzD₀ : z.1 ∈ cfg.D₀ := by
        have hmem : (k : ℚ) • cfg.y_C 0 ∈ cfg.D₀ := cfg.D₀.smul_mem _ (cfg.y_mem 0)
        have hEq : (k : ℚ) • cfg.y_C 0 = (z : ℂ) := by
          rw [hkC, Rat.smul_def, hy0]
          push_cast; ring
        exact hEq ▸ hmem
      exact ⟨hzD₀, (cfg.hE₀_ker ⟨z.1, hzD₀⟩).mpr ⟨k, hkC⟩⟩
  have htK_li : LinearIndependent ℚ tK := by
    have hC : LinearIndependent ℚ (fun j : Fin 3 => cfg.y_C j.succ) :=
      cfg.hy_ind.comp _ (Fin.succ_injective _)
    apply LinearIndependent.of_comp emb
    convert hC using 1
    funext j
    exact htK_C j
  have hli : LinearIndependent ℚ t := LinearIndependent.of_comp T.subtype htK_li
  have hspan : T = Submodule.span ℚ (Set.range fun j : Fin 3 => (t j : K)) := rfl
  have hpred : ∀ V : Submodule ℚ K, FiniteDimensional ℚ V → ¬ T ≤ V →
      PiTower.FrozenRound4.ZilberPredimNonnegOverQBar (D := ⊤) (fun x => E x.1) V le_top := by
    intro V hV_fd hnot_T
    unfold PiTower.FrozenRound4.ZilberPredimNonnegOverQBar
    rw [trdeg_adjoin_algCl_eq, ← Module.finrank_eq_rank ℚ V]
    let V_C : Submodule ℚ ℂ := V.map emb
    have hV_fin_eq : Module.finrank ℚ V_C = Module.finrank ℚ V :=
      (Submodule.equivMapOfInjective emb hemb_inj V).finrank_eq.symm
    have hV_C_fd : FiniteDimensional ℚ V_C :=
      (Submodule.equivMapOfInjective emb hemb_inj V).finiteDimensional
    let bV := Module.finBasis ℚ V_C
    have hex_stage : ∀ i : Fin (Module.finrank ℚ V_C),
        ∃ n : ℕ, (bV i : ℂ) ∈ (elaChain P₀ n).D := by
      intro i
      rcases (bV i).2 with ⟨u, _, hu_eq⟩
      obtain ⟨s, hs⟩ := (mem_elaField_iff P₀ u.1).mp u.2
      obtain ⟨n, hn⟩ := elaChain_mem_D_eventually P₀ s hs
      exact ⟨n, hu_eq ▸ hn⟩
    choose n_of hn_of using hex_stage
    let M : ℕ := Finset.univ.sup n_of
    have hVM : V_C ≤ (elaChain P₀ M).D := by
      intro w hw
      have hw_sum : (⟨w, hw⟩ : V_C) = ∑ i, bV.repr ⟨w, hw⟩ i • bV i := (bV.sum_repr _).symm
      have hwC : w = ∑ i, bV.repr ⟨w, hw⟩ i • (bV i : ℂ) := by
        have h1 := congrArg (fun u : V_C => (u : ℂ)) hw_sum
        rw [Submodule.coe_sum] at h1
        exact h1
      rw [hwC]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      exact (elaChain_extends P₀ (Finset.le_sup (f := n_of) (Finset.mem_univ i))).hD (hn_of i)
    have hS3 := S3_relative_predim_chain (elaChain P₀) (elaChain_isFreeStep P₀) M V_C hV_C_fd hVM
    let W_C : Submodule ℚ ℂ := V_C ⊓ P₀.D
    let W_Ω : Submodule ℚ ↥cfg.rc.Ω_sub := W_C.comap (Submodule.subtype cfg.rc.Ω_sub.toSubmodule)
    have hW_le : W_Ω ≤ cfg.D₀_in_Ω := fun _ hx => hx.2
    have hW_T : ∃ j : Fin 4, j ≠ 0 ∧ ∀ w ∈ W_Ω, (w : ℂ) ≠ cfg.y_C j := by
      by_contra hcon
      push Not at hcon
      apply hnot_T
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      obtain ⟨w, hw, hwe⟩ := hcon i.succ (Fin.succ_ne_zero i)
      rcases hw.1 with ⟨v, hvV, hvw⟩
      have hv_eq : v = tK i := by
        apply Subtype.ext
        rw [htK_C i]
        exact hvw.trans hwe
      exact hv_eq ▸ hvV
    have hT1b := cfg.predim_of_not_T ha hN W_Ω hW_le hW_T
    unfold PiTower.FrozenRound4.ZilberPredimNonnegOverQBar at hT1b
    rw [trdeg_adjoin_algCl_eq] at hT1b
    let eW : W_Ω ≃ₗ[ℚ] W_C :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, cfg.hD₀_le x.1 x.2.2⟩, x.2⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hW_C_fd : FiniteDimensional ℚ W_C := Submodule.finiteDimensional_of_le inf_le_left
    have hW_Ω_fd : FiniteDimensional ℚ W_Ω := eW.symm.finiteDimensional
    have hW_fin_eq : Module.finrank ℚ W_Ω = Module.finrank ℚ W_C := eW.finrank_eq
    let L₀_C : IntermediateField ℚ ℂ :=
      IntermediateField.adjoin ℚ (expGraphSetC P₀ W_C inf_le_right)
    let L₀_Ω : IntermediateField ℚ ↥cfg.rc.Ω_sub :=
      IntermediateField.adjoin ℚ (PiTower.FrozenRound4.expGraphSet cfg.E₀_in_Ω W_Ω hW_le)
    have htr_L0 : Algebra.trdeg ℚ ↥L₀_Ω ≤ Algebra.trdeg ℚ ↥L₀_C := by
      have hmap_le : L₀_Ω.map cfg.rc.Ω_sub.val ≤ L₀_C := by
        rintro _ ⟨u, hu, rfl⟩
        have hsub : L₀_Ω ≤ L₀_C.comap cfg.rc.Ω_sub.val := by
          rw [IntermediateField.adjoin_le_iff]
          rintro z (hz | ⟨x, rfl⟩)
          · exact IntermediateField.subset_adjoin ℚ _ (Or.inl hz)
          · exact IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨⟨x.1.1, x.2⟩, rfl⟩)
        exact hsub hu
      let ψ : ↥L₀_Ω →ₐ[ℚ] ↥L₀_C :=
        (IntermediateField.inclusion hmap_le).comp (L₀_Ω.equivMap cfg.rc.Ω_sub.val).toAlgHom
      exact trdeg_le_of_injective ψ
        ((IntermediateField.inclusion_injective hmap_le).comp
          (L₀_Ω.equivMap cfg.rc.Ω_sub.val).injective)
    have hW_C_le_trL0 : (Module.finrank ℚ W_C : Cardinal) ≤ Algebra.trdeg ℚ ↥L₀_C := by
      rw [← hW_fin_eq, Module.finrank_eq_rank ℚ W_Ω]
      exact hT1b.trans htr_L0
    have hL0_le_P0 : L₀_C ≤ P₀.F := by
      rw [IntermediateField.adjoin_le_iff]
      rintro w (hw | ⟨x, rfl⟩)
      · exact P₀.hD_le w hw.2
      · exact P₀.hE_mem ⟨x.1, x.2.2⟩
    let S_V_C : Set ℂ := expGraphSetC (elaChain P₀ M) V_C hVM
    have hL0_le_LV : L₀_C ≤ IntermediateField.adjoin ℚ S_V_C := by
      rw [IntermediateField.adjoin_le_iff]
      rintro w (hw | ⟨x, rfl⟩)
      · exact IntermediateField.subset_adjoin ℚ S_V_C (Or.inl hw.1)
      · refine IntermediateField.subset_adjoin ℚ S_V_C (Or.inr ⟨⟨x.1, x.2.1⟩, ?_⟩)
        exact congrArg (fun u : ℂˣ => (u : ℂ))
          ((elaChain_extends P₀ (Nat.zero_le M)).hE x.1 x.2.2)
    have hadd_base := trdeg_add_base_le hL0_le_P0 S_V_C hL0_le_LV
    let L_V_C : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ S_V_C
    let L_V_K : IntermediateField ℚ K :=
      IntermediateField.adjoin ℚ (PiTower.FrozenRound4.expGraphSet (D := ⊤) (fun x => E x.1) V le_top)
    have htr_LV : Algebra.trdeg ℚ ↥L_V_C ≤ Algebra.trdeg ℚ ↥L_V_K := by
      have hsub : L_V_C ≤ L_V_K.map K_sub.val := by
        rw [IntermediateField.adjoin_le_iff]
        rintro w (⟨v, hvV, rfl⟩ | ⟨⟨w', ⟨v, hvV, hvw⟩⟩, rfl⟩)
        · exact ⟨v, IntermediateField.subset_adjoin ℚ _ (Or.inl hvV), rfl⟩
        · refine ⟨((E v : Kˣ) : K),
            IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨⟨v, hvV⟩, rfl⟩), ?_⟩
          change ((elaExpC P₀ v : ℂˣ) : ℂ) = _
          have hvM : v.1 ∈ (elaChain P₀ M).D := hVM ⟨v, hvV, rfl⟩
          rw [elaExpC_eq_stage P₀ v M hvM]
          congr 2
          exact Subtype.ext hvw
      let ψ : ↥L_V_C →ₐ[ℚ] ↥L_V_K :=
        (L_V_K.equivMap K_sub.val).symm.toAlgHom.comp (IntermediateField.inclusion hsub)
      exact trdeg_le_of_injective ψ
        ((L_V_K.equivMap K_sub.val).symm.injective.comp
          (IntermediateField.inclusion_injective hsub))
    calc (Module.finrank ℚ V : Cardinal)
        = (Module.finrank ℚ V_C : Cardinal) := by rw [hV_fin_eq]
      _ ≤ Algebra.trdeg ↥P₀.F (IntermediateField.adjoin ↥P₀.F S_V_C) +
            (Module.finrank ℚ W_C : Cardinal) := hS3
      _ ≤ Algebra.trdeg ↥P₀.F (IntermediateField.adjoin ↥P₀.F S_V_C) +
            Algebra.trdeg ℚ ↥L₀_C := by gcongr
      _ = Algebra.trdeg ℚ ↥L₀_C +
            Algebra.trdeg ↥P₀.F (IntermediateField.adjoin ↥P₀.F S_V_C) := add_comm _ _
      _ ≤ Algebra.trdeg ℚ ↥L_V_C := hadd_base
      _ ≤ Algebra.trdeg ℚ ↥L_V_K := htr_LV
  -- Derive the complete suite from `hpred`.
  have hrank : Module.finrank ℚ T = 3 := finrank_span_eq_of_linearIndependent_subtype hli hspan
  have : FiniteDimensional ℚ T := Module.finite_of_finrank_pos (by omega)
  have hUp2 : SatisfiesSchanuelPredimUpTo K E 2 :=
    satisfiesSchanuelPredimUpTo_of_predim_avoiding_subspace E T (by omega) hpred
  have hSle2 : ExpFieldSchanuelLe K E 2 := schanuelTuple_of_predimUpTo h0 hadd hUp2
  have hT_ne : T ≠ ⊥ := ne_bot_of_linearIndependent_subtype hli
  have hS1 : SatisfiesSchanuelDefectSubspace K E 1 :=
    satisfiesSchanuelDefectSubspace_one_of_predim_avoiding E T hT_ne hpred
  have hT1 : SatisfiesSchanuelDefect K E 1 :=
    satisfiesSchanuelDefect_of_satisfiesSchanuelDefectSubspace h0 hadd hS1
  let g : Fin 2 → K := ![ℓ, γ]
  let G : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range g)
  have hℓG : ℓ ∈ G := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
  have hγG : γ ∈ G := IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩
  have hmemAlg : ∀ z ∈ G, IsAlgebraic ↥G z := fun z hz =>
    isAlgebraic_algebraMap (R := ↥G) (A := K) ⟨z, hz⟩
  have hαG : IsAlgebraic ↥G α := hα_alg.tower_top ↥G
  have halg_t : ∀ x ∈ Set.range tK ∪ Set.range (fun i => ((E (tK i) : Kˣ) : K)),
      IsAlgebraic ↥G x := by
    rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · fin_cases j
      · exact hmemAlg _ hℓG
      · exact hαG.mul (hmemAlg _ hℓG)
      · exact hmemAlg _ (G.mul_mem hγG hℓG)
    · fin_cases j
      · change IsAlgebraic ↥G ((E ℓ : Kˣ) : K); rw [hEℓ]; exact hmemAlg _ (G.natCast_mem a)
      · change IsAlgebraic ↥G ((E (α * ℓ) : Kˣ) : K); rw [hEαℓ]; exact hmemAlg _ hγG
      · change IsAlgebraic ↥G ((E (γ * ℓ) : Kˣ) : K); rw [hEγℓ]; exact hmemAlg _ (G.intCast_mem N)
  have hT0 : ¬ SatisfiesSchanuelDefect K E 0 :=
    not_satisfiesSchanuelDefect_of_isAlgebraic E 0 tK htK_li g halg_t (by norm_num)
  have hnot_Sub0 : ¬ SatisfiesSchanuelDefectSubspace K E 0 := fun hSub0 =>
    hT0 (satisfiesSchanuelDefect_of_satisfiesSchanuelDefectSubspace h0 hadd hSub0)
  have hℓ0 : ℓ ≠ 0 := by
    intro hℓ_eq
    rw [hℓ_eq, h0, Units.val_one] at hEℓ
    have ha1 : a = 1 := by exact_mod_cast hEℓ.symm
    omega
  have hanchor : ∃ d₁ ∈ T, Transcendental ℚ d₁ := by
    by_cases hℓ_alg : IsAlgebraic ℚ ℓ
    · exact ⟨t 2, (t 2).2, by
        change Transcendental ℚ (γ * ℓ)
        rw [mul_comm]
        exact transcendental_mul_of_isAlgebraic hℓ_alg hℓ0 hγ⟩
    · exact ⟨t 0, (t 0).2, hℓ_alg⟩
  have hLWQ : SatisfiesLWOverQBar K E :=
    satisfiesLWOverQBar_of_predim_avoiding_subspace E h0 hadd T hanchor hpred
  have hLW : SatisfiesLW K E := satisfiesLW_of_satisfiesLWOverQBar hLWQ
  have hAIL : SatisfiesAIL K E :=
    satisfiesAIL_of_predim_avoiding_subspace E h0 hadd T
      ⟨t 1, (t 1).2, by change Transcendental ℚ ((E (α * ℓ) : Kˣ) : K); rw [hEαℓ]; exact hγ⟩ hpred
  obtain ⟨_, hHL, hGS, hBaker, h4, h5, h6⟩ := fullSuite_of_satisfiesAIL hadd hAIL
  have hS4F : SatisfiesStrongFourExpFull K E := strongFourExpFull_of_ail h0 hadd hAIL
  have hS4 : SatisfiesStrongFourExp K E := satisfiesStrongFourExp_of_full hS4F
  have hEN_alg : IsAlgebraic ℚ ((E (γ * ℓ) : Kˣ) : K) := by
    rw [hEγℓ]
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := K) (N : ℚ))
  have hnot_Sle3 : ¬ ExpFieldSchanuelLe K E 3 :=
    expFieldSchanuelLe_three_refutes_quad_tower h0 ha hEℓ hα_alg hα_irr hEαℓ hEN_alg
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance,
    E, τ, ℓ, α, γ, h0, hadd, hsurj, hτ, hα_sq, hα_alg, hα_irr, hγ, hEℓ, hEαℓ, hEγℓ, hker,
    hSle2, hS4F, hS4, h4, h5, h6, hAIL, hGS, hBaker, hHL, hLWQ, hLW, hS1, hT1,
    hnot_Sle3, hnot_Sub0⟩

/-- **Goal 3A (`classical_conjectures_lock1_barrier_two_pow_two_sqrt2_eq_six`):**
In a countable algebraically closed characteristic-zero exponential field `(K, E)` with surjective
`E` and cyclic kernel `τ ℤ`, `ExpFieldSchanuelLe K E 2`, `SatisfiesStrongFourExpFull K E`, and
`SatisfiesSchanuelDefectSubspace K E 1` (together with `4E`, `5E`, `6E`, `AIL`, `GS`, `Baker`,
`HL`, `LW`) are simultaneously consistent with `2^(2^√2) = 6 ∈ ℤ`
(`E ℓ = 2`, `α ^ 2 = 2`, `E (α * ℓ) = γ`, `E (γ * ℓ) = 6`), while `ExpFieldSchanuelLe K E 3` fails. -/
theorem classical_conjectures_lock1_barrier_two_pow_two_sqrt2_eq_six :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (τ ℓ α γ : K),
      E 0 = 1 ∧ (∀ x y : K, E (x + y) = E x * E y) ∧ Function.Surjective E ∧
      Transcendental ℚ τ ∧ α ^ (2 : ℕ) = (2 : K) ∧
      IsAlgebraic ℚ α ∧ ¬ (∃ q : ℚ, (q : K) = α) ∧ Transcendental ℚ γ ∧
      ((E ℓ : Kˣ) : K) = (2 : K) ∧ ((E (α * ℓ) : Kˣ) : K) = γ ∧
      ((E (γ * ℓ) : Kˣ) : K) = (6 : K) ∧
      (∀ z : K, E z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ) ∧
      ExpFieldSchanuelLe K E 2 ∧
      SatisfiesStrongFourExpFull K E ∧ SatisfiesStrongFourExp K E ∧
      SatisfiesFourExp K E ∧ SatisfiesFiveExp K E ∧ SatisfiesSixExp K E ∧
      SatisfiesAIL K E ∧ SatisfiesGelfondSchneider K E ∧
      SatisfiesBaker K E ∧ SatisfiesHermiteLindemann K E ∧
      SatisfiesLWOverQBar K E ∧ SatisfiesLW K E ∧
      SatisfiesSchanuelDefectSubspace K E 1 ∧ SatisfiesSchanuelDefect K E 1 ∧
      ¬ ExpFieldSchanuelLe K E 3 ∧ ¬ SatisfiesSchanuelDefectSubspace K E 0 := by
  have hprime : ∃ p : ℕ, Nat.Prime p ∧ ¬ p ∣ 2 ∧ p ∣ (6 : ℤ).toNat :=
    ⟨3, by decide, by decide, by decide⟩
  simpa using
    classical_conjectures_lock1_barrier_quad_tower_uniform
      (a := 2) (d := 2) (N := 6) le_rfl Nat.prime_two.irrational_sqrt (by decide) hprime

/-- **Goal 3B (`schanuel_rank_three_exact_minimality_two_pow_two_sqrt2`):**
Packages exact `n = 3` Schanuel minimality for `2^(2^√2)`:
1. Consistency at `n ≤ 2`: `ExpFieldSchanuelLe K E 2`, `SatisfiesStrongFourExpFull K E`, and
   `SatisfiesSchanuelDefectSubspace K E 1` hold simultaneously with `2^(2^√2) = 6` in a countable
   algebraically closed exponential field `(K, E)`.
2. Refutation at `n = 3`: in every exponential field `(K, E)` (`E 0 = 1`), `ExpFieldSchanuelLe K E 3`
   refutes `E ℓ = 2`, `α ^ 2 = 2` (`α ∉ ℚ`), `E (α * ℓ) = γ`, `E (γ * ℓ) = 6`; and on `(ℝ, exp)`,
   `RealSchanuelProp 3` implies `Transcendental ℚ ((2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2))`
   (hence `(2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) ≠ 6`). -/
theorem schanuel_rank_three_exact_minimality_two_pow_two_sqrt2 :
    (∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (ℓ α γ : K),
      E 0 = 1 ∧ (∀ x y : K, E (x + y) = E x * E y) ∧ Function.Surjective E ∧
      α ^ (2 : ℕ) = (2 : K) ∧ ¬ (∃ q : ℚ, (q : K) = α) ∧ Transcendental ℚ γ ∧
      ((E ℓ : Kˣ) : K) = (2 : K) ∧ ((E (α * ℓ) : Kˣ) : K) = γ ∧
      ((E (γ * ℓ) : Kˣ) : K) = (6 : K) ∧
      ExpFieldSchanuelLe K E 2 ∧ SatisfiesStrongFourExpFull K E ∧
      SatisfiesSchanuelDefectSubspace K E 1 ∧ ¬ ExpFieldSchanuelLe K E 3) ∧
    (∀ (K : Type) [Field K] [CharZero K] (E : K → Kˣ) (ℓ α γ : K),
      E 0 = 1 → α ^ (2 : ℕ) = (2 : K) → ¬ (∃ q : ℚ, (q : K) = α) →
      ((E ℓ : Kˣ) : K) = (2 : K) → ((E (α * ℓ) : Kˣ) : K) = γ →
      ((E (γ * ℓ) : Kˣ) : K) = (6 : K) → ¬ ExpFieldSchanuelLe K E 3) ∧
    (RealSchanuelProp 3 →
      Transcendental ℚ ((2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2)) ∧
      (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) ≠ 6) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨K, i1, i2, i3, i4, E, _τ, ℓ, α, γ, h0, hadd, hsurj, _hτ, hα_sq, _hα_alg, hα_irr,
      hγ, hEℓ, hEα, hEγ, _hker, hSle2, hS4F, _, _, _, _, _, _, _, _, _, _, hSub1, _, hnot3, _⟩ :=
      classical_conjectures_lock1_barrier_two_pow_two_sqrt2_eq_six
    exact ⟨K, i1, i2, i3, i4, E, ℓ, α, γ, h0, hadd, hsurj, hα_sq, hα_irr, hγ, hEℓ, hEα, hEγ,
      hSle2, hS4F, hSub1, hnot3⟩
  · intro K _ _ E ℓ α γ h0 hα_sq hα_irr hEℓ hEα hEγ
    have hα_alg : IsAlgebraic ℚ α :=
      IsAlgebraic.of_pow (n := 2) two_pos (by
        rw [hα_sq]
        simpa using (isAlgebraic_algebraMap (R := ℚ) (A := K) (2 : ℚ)))
    have hE6_alg : IsAlgebraic ℚ ((E (γ * ℓ) : Kˣ) : K) := by
      rw [hEγ]
      simpa using (isAlgebraic_algebraMap (R := ℚ) (A := K) (6 : ℚ))
    exact expFieldSchanuelLe_three_refutes_quad_tower h0 (a := 2) le_rfl hEℓ hα_alg hα_irr hEα hE6_alg
  · intro hS3
    have htr : Transcendental ℚ ((2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2)) :=
      realSchanuelAt3_implies_transcendental_two_tower_sqrt2 (hS3 twoTowerSqrt2Exponents)
    refine ⟨htr, fun h6 => htr ?_⟩
    rw [h6]
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (6 : ℚ))

/-! ## Section 4: O3 Controls (`d = 4` Square Collapse, `a = 1`, and `(2^z, 2^(-z))` Relation) -/

/-- Exact evaluation `Real.sqrt (4 : ℝ) = 2` and failure of irrationality at `d = 4`. -/
theorem o3_sqrt_four_eq_two :
    Real.sqrt ((4 : ℕ) : ℝ) = 2 ∧ ¬ Irrational (Real.sqrt ((4 : ℕ) : ℝ)) := by
  have hsq : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨hsq, ?_⟩
  rw [hsq]
  intro hirr
  exact hirr ⟨2, by norm_num⟩

/-- Base identity `((2 : ℕ) : ℝ) ^ Real.sqrt 4 = 4`. -/
theorem o3_two_rpow_sqrt_four : ((2 : ℕ) : ℝ) ^ Real.sqrt ((4 : ℕ) : ℝ) = 4 := by
  rw [o3_sqrt_four_eq_two.1]
  norm_num

/-- **Goal 4A (`o3_quadConjugateTower_two_four_evals`):**
At the square control `d = 4` (`√4 = 2 ∈ ℚ`), `quadConjugateTower 2 4 0 = 2`,
`quadConjugateTower 2 4 1 = 16` (`2^4 = 16`), and `quadConjugateTower 2 4 2 = 65536`
(`2^16 = 65536`). -/
theorem o3_quadConjugateTower_two_four_evals :
    quadConjugateTower 2 4 0 = 2 ∧
    quadConjugateTower 2 4 1 = 16 ∧
    quadConjugateTower 2 4 2 = 65536 := by
  refine ⟨quadConjugateTower_zero 2 4, ?_, ?_⟩
  · unfold quadConjugateTower
    rw [o3_two_rpow_sqrt_four, zpow_one, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    norm_num
  · unfold quadConjugateTower
    rw [o3_two_rpow_sqrt_four, show ((4 : ℝ) ^ (2 : ℤ)) = ((16 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    norm_num

/-- **Goal 4B (`o3_quadConjugateTower_two_four_rational_nonneg`):**
At `d = 4`, for every integer `k ≥ 0`, `quadConjugateTower 2 4 k` equals the natural integer
`2 ^ (4 ^ k.toNat)`, and in particular is rational (`∃ q : ℚ, quadConjugateTower 2 4 k = (q : ℝ)`). -/
theorem o3_quadConjugateTower_two_four_rational_nonneg :
    ∀ k : ℤ, 0 ≤ k →
      quadConjugateTower 2 4 k = ((2 ^ (4 ^ k.toNat) : ℕ) : ℝ) ∧
      ∃ q : ℚ, quadConjugateTower 2 4 k = (q : ℝ) := by
  intro k hk
  have hk_eq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk
  have hval : quadConjugateTower 2 4 k = ((2 ^ (4 ^ k.toNat) : ℕ) : ℝ) := by
    unfold quadConjugateTower
    rw [o3_two_rpow_sqrt_four, ← hk_eq, zpow_natCast,
      show (4 : ℝ) ^ k.toNat = ((4 ^ k.toNat : ℕ) : ℝ) by push_cast; rfl,
      Real.rpow_natCast]
    push_cast
    rfl
  exact ⟨hval, ⟨(2 ^ (4 ^ k.toNat) : ℕ), by exact_mod_cast hval⟩⟩

/-- **Goal 4C (`o3_quadConjugateTower_two_four_all_isAlgebraic`):**
At `d = 4`, `quadConjugateTower 2 4 k` is algebraic over `ℚ` for ALL `k : ℤ` (including `k < 0`,
where `quadConjugateTower 2 4 (-n) = 2 ^ (1 / 4^n)` is a `4^n`-th root of `2`), confirming that
`Irrational (Real.sqrt d)` is strictly necessary in Goal 2. -/
theorem o3_quadConjugateTower_two_four_all_isAlgebraic :
    ∀ k : ℤ, IsAlgebraic ℚ (quadConjugateTower 2 4 k) := by
  intro k
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · obtain ⟨_, q, hq⟩ := o3_quadConjugateTower_two_four_rational_nonneg (n : ℤ) (Nat.cast_nonneg n)
    rw [hq]
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) q)
  · have hm_pos : 0 < 4 ^ n := pow_pos (by decide : 0 < 4) n
    refine IsAlgebraic.of_pow hm_pos ?_
    unfold quadConjugateTower
    rw [o3_two_rpow_sqrt_four, zpow_neg, zpow_natCast,
      ← Real.rpow_natCast _ (4 ^ n), ← Real.rpow_mul (Nat.cast_nonneg 2)]
    have h4_ne : (4 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have hmul : ((4 : ℝ) ^ n)⁻¹ * ((4 ^ n : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, inv_mul_cancel₀ h4_ne]
    rw [hmul, Real.rpow_one]
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ))

/-- O3 functional contrast: `(2^z, 2^(-z))` IS algebraically dependent over `ℝ` (`X 0 * X 1 - 1 = 0`),
whereas `(z, 2^z, 2^(2^z), 2^(2^(-z)))` is algebraically independent (`algIndep_real_conjugate_tower_four`). -/
theorem o3_conjugate_rpow_pair_algDep :
    ¬ AlgebraicIndependent ℝ ![(fun z : ℝ => (2 : ℝ) ^ z), (fun z : ℝ => (2 : ℝ) ^ (-z))] := by
  intro hind
  let P : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 * MvPolynomial.X 1 - 1
  have hP_eval : MvPolynomial.aeval
      ![(fun z : ℝ => (2 : ℝ) ^ z), (fun z : ℝ => (2 : ℝ) ^ (-z))] P = 0 := by
    ext z
    rw [Pi.zero_apply, aeval_fun_apply_ring]
    simp only [P, map_sub, map_mul, map_one, MvPolynomial.eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero, sub_self]
  have hP0 : P = 0 := (algebraicIndependent_iff.mp hind) P hP_eval
  have hc := congrArg MvPolynomial.constantCoeff hP0
  simp [P] at hc

end PiTower.Staging.W5B2QuadConjugate
