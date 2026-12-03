import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Matrix.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PiTower.Verified.Round8BesselEFunAndCorollaries
import PiTower.Verified.Round8BesselRatioIrrationalityExponent
import PiTower.Verified.Round8EFunAlgebra
import PiTower.Verified.Round8SiegelShidlovskiiAndBessel

/-
# Algebraic Independence of `(exp(α), J_0(α), J_1(α))` via Siegel–Shidlovskii

Proves triple algebraic independence over `ℚ` of `(Complex.exp α, Complex.besselJ 0 α, Complex.besselJ 1 α)`
for every nonzero algebraic `α : ℂ`, along with the real specialization and the `(exp α, J_0 α)` pair.
Also provides isolated O3 hypothesis-necessity controls for `siegel_shidlovskii_alg_indep` separating
`α ≠ 0` from `T(α) ≠ 0`.
-/

noncomputable section

namespace PiTower.Staging.W29E1ExpBesselTripleAlgIndep

open scoped Polynomial PowerSeries
open PiTower.Round8EFunAlgebra (evalC IsEFunQ isEFunQ_coe evalC_mul evalC_coe)
open PiTower.Round8BesselEFunAndCorollaries
  (bG bA2 bessel_pair_ode isEFunQ_bG evalC_bG_zero evalC_bG_one bG_algIndep)
open PiTower.Round8BesselRatioIrrationalityExponent (besselJ_nat_real_eq)
open PiTower.Round8SiegelShidlovskiiAndBessel (siegel_shidlovskii_alg_indep)

/- ### Exponential power series as a strict `E`-function -/

/-- The exponential formal power series `PowerSeries.exp ℚ` is a strict `E`-function over `ℚ`. -/
theorem isEFunQ_exp : IsEFunQ (PowerSeries.exp ℚ) := by
  refine ⟨1, fun n => ⟨1, one_pos, by simp, fun k _ => ?_⟩⟩
  refine ⟨1, ?_, by simp⟩
  rw [PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply, one_div,
    Nat.cast_one, one_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)),
    Int.cast_one]

/-- Complex evaluation of `PowerSeries.exp ℚ` at `z : ℂ` equals `Complex.exp z`. -/
theorem evalC_exp (z : ℂ) : evalC (PowerSeries.exp ℚ) z = Complex.exp z := by
  unfold evalC
  rw [Complex.exp_eq_exp_ℂ, ← (NormedSpace.expSeries_div_hasSum_exp z).tsum_eq]
  refine tsum_congr fun k => ?_
  rw [PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply]
  simp [div_eq_mul_inv, mul_comm]

/- ### Embedding `ℚ[z, Y_0, Y_1]` into `ℚ⟦X⟧` and translation maps -/

private def expBesselTuple : Fin 3 → ℚ⟦X⟧
  | 0 => PowerSeries.exp ℚ
  | 1 => bG 0
  | 2 => bG 1

private def phi : MvPolynomial (Fin 3) ℚ →+* ℚ⟦X⟧ :=
  MvPolynomial.eval₂Hom (PowerSeries.C (R := ℚ)) fun i : Fin 3 =>
    match i with
    | 0 => PowerSeries.X
    | 1 => bG 0
    | 2 => bG 1

private def polyToR : ℚ[X] →+* MvPolynomial (Fin 3) ℚ :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)

private def rToMv2 : MvPolynomial (Fin 3) ℚ →+* MvPolynomial (Fin 2) ℚ[X] :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp Polynomial.C) fun i : Fin 3 =>
    match i with
    | 0 => MvPolynomial.C Polynomial.X
    | 1 => MvPolynomial.X 0
    | 2 => MvPolynomial.X 1

private def mv2ToR : MvPolynomial (Fin 2) ℚ[X] →+* MvPolynomial (Fin 3) ℚ :=
  MvPolynomial.eval₂Hom polyToR fun i : Fin 2 =>
    match i with
    | 0 => MvPolynomial.X 1
    | 1 => MvPolynomial.X 2

private lemma mv2ToR_polyToR (p : ℚ[X]) : mv2ToR (MvPolynomial.C p) = polyToR p := by
  simp [mv2ToR]

private lemma mv2ToR_rToMv2 (r : MvPolynomial (Fin 3) ℚ) : mv2ToR (rToMv2 r) = r := by
  induction r using MvPolynomial.induction_on with
  | C a =>
    simp [rToMv2, mv2ToR, polyToR]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp]
    fin_cases i
    · simp [rToMv2, mv2ToR, polyToR]
    · simp [rToMv2, mv2ToR]
    · simp [rToMv2, mv2ToR]

private lemma algebraMap_poly_coe (p : ℚ[X]) : algebraMap ℚ[X] ℚ⟦X⟧ p = (p : ℚ⟦X⟧) := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.smul_def, mul_one]
  rfl

private lemma aeval_bG_rToMv2 (r : MvPolynomial (Fin 3) ℚ) :
    MvPolynomial.aeval bG (rToMv2 r) = phi r := by
  induction r using MvPolynomial.induction_on with
  | C a =>
    simp [rToMv2, phi, algebraMap_poly_coe, Polynomial.coe_C]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    fin_cases i
    · simp [rToMv2, phi, algebraMap_poly_coe, Polynomial.coe_X]
    · simp [rToMv2, phi]
    · simp [rToMv2, phi]

private lemma phi_injective : Function.Injective phi := by
  intro r₁ r₂ h
  have h0 : phi (r₁ - r₂) = 0 := by rw [map_sub, h, sub_self]
  rw [← aeval_bG_rToMv2] at h0
  have hr : rToMv2 (r₁ - r₂) = 0 := (algebraicIndependent_iff.mp bG_algIndep) _ h0
  have hsub : r₁ - r₂ = 0 := by
    calc
      r₁ - r₂ = mv2ToR (rToMv2 (r₁ - r₂)) := (mv2ToR_rToMv2 (r₁ - r₂)).symm
      _ = mv2ToR 0 := by rw [hr]
      _ = 0 := map_zero _
  exact sub_eq_zero.mp hsub

private def mv3ToPolyR : MvPolynomial (Fin 3) ℚ[X] →+* Polynomial (MvPolynomial (Fin 3) ℚ) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp polyToR) fun i : Fin 3 =>
    match i with
    | 0 => Polynomial.X
    | 1 => Polynomial.C (MvPolynomial.X 1)
    | 2 => Polynomial.C (MvPolynomial.X 2)

private def polyRToMv3 : Polynomial (MvPolynomial (Fin 3) ℚ) →+* MvPolynomial (Fin 3) ℚ[X] :=
  Polynomial.eval₂RingHom
    (MvPolynomial.eval₂Hom (MvPolynomial.C.comp Polynomial.C) fun i : Fin 3 =>
      match i with
      | 0 => MvPolynomial.C Polynomial.X
      | 1 => MvPolynomial.X 1
      | 2 => MvPolynomial.X 2)
    (MvPolynomial.X 0)

private lemma polyRToMv3_C_polyToR (p : ℚ[X]) :
    polyRToMv3 (Polynomial.C (polyToR p)) = MvPolynomial.C p := by
  induction p using Polynomial.induction_on with
  | C a =>
    simp [polyToR, polyRToMv3]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | monomial n a ih =>
    rw [show Polynomial.C a * Polynomial.X ^ (n + 1) =
        (Polynomial.C a * Polynomial.X ^ n) * Polynomial.X by ring,
      map_mul, map_mul, map_mul, ih]
    simp [polyToR, polyRToMv3]

private lemma polyRToMv3_mv3ToPolyR (Q : MvPolynomial (Fin 3) ℚ[X]) :
    polyRToMv3 (mv3ToPolyR Q) = Q := by
  induction Q using MvPolynomial.induction_on with
  | C p =>
    simp only [mv3ToPolyR, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
    exact polyRToMv3_C_polyToR p
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp]
    fin_cases i
    · simp [mv3ToPolyR, polyRToMv3]
    · simp [mv3ToPolyR, polyRToMv3]
    · simp [mv3ToPolyR, polyRToMv3]

private lemma phi_polyToR (p : ℚ[X]) : phi (polyToR p) = (p : ℚ⟦X⟧) := by
  induction p using Polynomial.induction_on with
  | C a =>
    simp [polyToR, phi, Polynomial.coe_C]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, Polynomial.coe_add]
  | monomial n a ih =>
    rw [show Polynomial.C a * Polynomial.X ^ (n + 1) =
        (Polynomial.C a * Polynomial.X ^ n) * Polynomial.X by ring,
      map_mul, map_mul, Polynomial.coe_mul, ih]
    simp [polyToR, phi, Polynomial.coe_X]

private lemma eval₂_phi_mv3ToPolyR (Q : MvPolynomial (Fin 3) ℚ[X]) :
    Polynomial.eval₂ phi (PowerSeries.exp ℚ) (mv3ToPolyR Q) =
      MvPolynomial.aeval expBesselTuple Q := by
  induction Q using MvPolynomial.induction_on with
  | C p =>
    simp only [mv3ToPolyR, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Polynomial.eval₂_C,
      MvPolynomial.aeval_C, algebraMap_poly_coe]
    exact phi_polyToR p
  | add p q hp hq =>
    rw [map_add, Polynomial.eval₂_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval₂_mul, map_mul, hp]
    fin_cases i
    · simp [mv3ToPolyR, expBesselTuple]
    · simp [mv3ToPolyR, phi, expBesselTuple]
    · simp [mv3ToPolyR, phi, expBesselTuple]

/- ### Differential operator `delta` on `R = MvPolynomial (Fin 3) ℚ` and `Dpoly` on `R[X]` -/

private def delta (f : MvPolynomial (Fin 3) ℚ) : MvPolynomial (Fin 3) ℚ :=
  MvPolynomial.X 0 * MvPolynomial.pderiv 0 f +
    MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.pderiv 1 f -
    (MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 2) * MvPolynomial.pderiv 2 f

private lemma delta_zero : delta 0 = 0 := by
  simp [delta]

private lemma delta_C (a : ℚ) : delta (MvPolynomial.C a) = 0 := by
  simp [delta]

private lemma delta_add (f g : MvPolynomial (Fin 3) ℚ) :
    delta (f + g) = delta f + delta g := by
  simp only [delta, map_add]
  ring

private lemma delta_sub (f g : MvPolynomial (Fin 3) ℚ) :
    delta (f - g) = delta f - delta g := by
  simp only [delta, map_sub]
  ring

private lemma delta_mul (f g : MvPolynomial (Fin 3) ℚ) :
    delta (f * g) = delta f * g + f * delta g := by
  simp only [delta, MvPolynomial.pderiv_mul]
  ring

private lemma powerSeries_derivative_mul (f g : ℚ⟦X⟧) :
    PowerSeries.derivative (f * g) =
      f * PowerSeries.derivative g + g * PowerSeries.derivative f := by
  simp [smul_eq_mul]

private lemma phi_delta (f : MvPolynomial (Fin 3) ℚ) :
    phi (delta f) = PowerSeries.X * PowerSeries.derivative (phi f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [delta_C, map_zero]
    simp [phi]
  | add p q hp hq =>
    rw [delta_add, map_add, map_add, map_add, mul_add, hp, hq]
  | mul_X p i hp =>
    rw [delta_mul, map_add, map_mul, map_mul, map_mul, powerSeries_derivative_mul]
    have hx : phi (delta (MvPolynomial.X i)) = PowerSeries.X * PowerSeries.derivative (phi (MvPolynomial.X i)) := by
      fin_cases i
      · simp [delta, phi]
      · have h0 : PowerSeries.derivative (bG 0) = bG 1 := rfl
        simp [delta, phi, h0]
      · have hode := bessel_pair_ode 1
        simp only [Fin.isValue, Pi.zero_apply, Polynomial.coe_zero, zero_add,
          Fin.sum_univ_two, bA2, Matrix.of_apply] at hode
        norm_num at hode
        have hode' : PowerSeries.X * PowerSeries.derivative (bG 1) =
            -(PowerSeries.X * bG 0 + bG 1) := by
          linear_combination hode
        simp [delta, phi, hode']
    rw [hp, hx]
    ring

private def Dpoly (P : Polynomial (MvPolynomial (Fin 3) ℚ)) :
    Polynomial (MvPolynomial (Fin 3) ℚ) :=
  P.sum fun k c =>
    Polynomial.monomial k (delta c + (k : MvPolynomial (Fin 3) ℚ) * MvPolynomial.X 0 * c)

private lemma Dpoly_coeff (P : Polynomial (MvPolynomial (Fin 3) ℚ)) (k : ℕ) :
    (Dpoly P).coeff k = delta (P.coeff k) + (k : MvPolynomial (Fin 3) ℚ) * MvPolynomial.X 0 * P.coeff k := by
  classical
  unfold Dpoly
  rw [Polynomial.coeff_sum, Polynomial.sum_def]
  by_cases hk : k ∈ P.support
  · rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hm
      simp [Polynomial.coeff_monomial, hm]
    · intro h
      exact absurd hk h
  · have hc0 : P.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
    rw [hc0, delta_zero, mul_zero, add_zero]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hne : m ≠ k := fun h => hk (h ▸ hm)
    simp [Polynomial.coeff_monomial, hne]

private lemma derivative_exp_pow (k : ℕ) :
    PowerSeries.derivative ((PowerSeries.exp ℚ) ^ k) = (k : ℚ⟦X⟧) * (PowerSeries.exp ℚ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, powerSeries_derivative_mul, PowerSeries.derivative_exp, ih]
    push_cast
    ring

private lemma eval₂_phi_Dpoly (P : Polynomial (MvPolynomial (Fin 3) ℚ)) :
    Polynomial.eval₂ phi (PowerSeries.exp ℚ) (Dpoly P) =
      PowerSeries.X * PowerSeries.derivative (Polynomial.eval₂ phi (PowerSeries.exp ℚ) P) := by
  unfold Dpoly
  rw [Polynomial.eval₂_sum, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Polynomial.sum_def,
    map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.eval₂_monomial, map_add, map_mul, map_mul, map_natCast, phi_delta,
    powerSeries_derivative_mul, derivative_exp_pow]
  have hX : phi (MvPolynomial.X 0) = PowerSeries.X := by simp [phi]
  rw [hX]
  ring

/- ### Minimal-degree polynomial relation implies logarithmic derivative factorization -/

private lemma exists_log_deriv_factorization
    (hdep : ∃ P₀ : Polynomial (MvPolynomial (Fin 3) ℚ),
      P₀ ≠ 0 ∧ Polynomial.eval₂ phi (PowerSeries.exp ℚ) P₀ = 0) :
    ∃ (d : ℕ) (A B U V : MvPolynomial (Fin 3) ℚ),
      1 ≤ d ∧ A ≠ 0 ∧ B ≠ 0 ∧
      delta A = U * A ∧ delta B = V * B ∧
      U - V = (d : MvPolynomial (Fin 3) ℚ) * MvPolynomial.X 0 := by
  classical
  let S_pred : ℕ → Prop := fun n =>
    ∃ P : Polynomial (MvPolynomial (Fin 3) ℚ),
      P.natDegree = n ∧ P ≠ 0 ∧ Polynomial.eval₂ phi (PowerSeries.exp ℚ) P = 0
  obtain ⟨P₀, hP₀_ne, hP₀_ev⟩ := hdep
  have hex : ∃ n, S_pred n := ⟨P₀.natDegree, P₀, rfl, hP₀_ne, hP₀_ev⟩
  let d : ℕ := Nat.find hex
  obtain ⟨P, hdeg, hP_ne, hP_ev⟩ := Nat.find_spec hex
  have hmin : ∀ P' : Polynomial (MvPolynomial (Fin 3) ℚ),
      P' ≠ 0 → Polynomial.eval₂ phi (PowerSeries.exp ℚ) P' = 0 → d ≤ P'.natDegree :=
    fun P' h1 h2 => Nat.find_min' hex ⟨P', rfl, h1, h2⟩
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have hd_eq : P.natDegree = 0 := by
      have : d = 0 := by omega
      exact hdeg.trans this
    have hPC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd_eq
    have hev0 : phi (P.coeff 0) = 0 := by
      have h1 := hP_ev
      rw [hPC, Polynomial.eval₂_C] at h1
      exact h1
    have hc0 : P.coeff 0 = 0 := phi_injective (by rw [hev0, map_zero])
    exact hP_ne (by rw [hPC, hc0, Polynomial.C_0])
  have hE_ne : PowerSeries.exp ℚ ≠ 0 := by
    intro h0
    have hc0 := congrArg (PowerSeries.coeff 0) h0
    rw [PowerSeries.coeff_exp, map_zero] at hc0
    norm_num at hc0
  have ha_ne : P.coeff 0 ≠ 0 := by
    intro ha0
    obtain ⟨P₁, hP₁⟩ := Polynomial.X_dvd_iff.mpr ha0
    have hP₁_ne : P₁ ≠ 0 := by
      intro h0
      apply hP_ne
      rw [hP₁, h0, mul_zero]
    have hev₁ : Polynomial.eval₂ phi (PowerSeries.exp ℚ) P₁ = 0 := by
      have h1 : PowerSeries.exp ℚ * Polynomial.eval₂ phi (PowerSeries.exp ℚ) P₁ = 0 := by
        calc
          PowerSeries.exp ℚ * Polynomial.eval₂ phi (PowerSeries.exp ℚ) P₁
              = Polynomial.eval₂ phi (PowerSeries.exp ℚ) (Polynomial.X * P₁) := by
                rw [Polynomial.eval₂_mul, Polynomial.eval₂_X]
          _ = Polynomial.eval₂ phi (PowerSeries.exp ℚ) P := by rw [← hP₁]
          _ = 0 := hP_ev
      exact (mul_eq_zero.mp h1).resolve_left hE_ne
    have hdeg₁ : P.natDegree = 1 + P₁.natDegree := by
      rw [hP₁, Polynomial.natDegree_mul Polynomial.X_ne_zero hP₁_ne, Polynomial.natDegree_X]
    have hd_le := hmin P₁ hP₁_ne hev₁
    omega
  let L : MvPolynomial (Fin 3) ℚ := P.coeff d
  let a : MvPolynomial (Fin 3) ℚ := P.coeff 0
  have hL_ne : L ≠ 0 := by
    change P.coeff d ≠ 0
    rw [show d = P.natDegree from hdeg.symm]
    exact Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  let Q : Polynomial (MvPolynomial (Fin 3) ℚ) :=
    Polynomial.C L * Dpoly P -
      Polynomial.C (delta L + (d : MvPolynomial (Fin 3) ℚ) * MvPolynomial.X 0 * L) * P
  have hQ_ev : Polynomial.eval₂ phi (PowerSeries.exp ℚ) Q = 0 := by
    simp only [Q, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      eval₂_phi_Dpoly, hP_ev, map_zero, mul_zero, sub_zero]
  have hQ_coeff : ∀ k : ℕ, d ≤ k → Q.coeff k = 0 := by
    intro k hk
    simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Dpoly_coeff]
    rcases eq_or_lt_of_le hk with rfl | hgt
    · change L * (delta L + (d : MvPolynomial (Fin 3) ℚ) * MvPolynomial.X 0 * L) -
          (delta L + (d : MvPolynomial (Fin 3) ℚ) * MvPolynomial.X 0 * L) * L = 0
      ring
    · have hpk : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hpk, delta_zero, mul_zero, add_zero, mul_zero, mul_zero, sub_zero]
  have hQ_zero : Q = 0 := by
    by_contra hQ_ne
    have hdegQ : Q.natDegree ≤ d - 1 :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => hQ_coeff N (by omega)
    have hd_le := hmin Q hQ_ne hQ_ev
    omega
  have hQ0 : L * delta a - a * delta L =
      (d : MvPolynomial (Fin 3) ℚ) * MvPolynomial.X 0 * a * L := by
    have hc := congrArg (fun F : Polynomial (MvPolynomial (Fin 3) ℚ) => F.coeff 0) hQ_zero
    simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Dpoly_coeff, Nat.cast_zero,
      zero_mul, add_zero, Polynomial.coeff_zero] at hc
    change L * delta a - (delta L + (d : MvPolynomial (Fin 3) ℚ) * MvPolynomial.X 0 * L) * a = 0 at hc
    linear_combination hc
  let gcdInst : GCDMonoid (MvPolynomial (Fin 3) ℚ) := UniqueFactorizationMonoid.toGCDMonoid _
  obtain ⟨A, B, ha_eq, hL_eq, hunit⟩ := extract_gcd a L
  set g : MvPolynomial (Fin 3) ℚ := GCDMonoid.gcd a L
  have hg_ne : g ≠ 0 := by
    intro h0
    apply ha_ne
    change a = 0
    rw [ha_eq, h0, zero_mul]
  have hA_ne : A ≠ 0 := by
    intro h0
    apply ha_ne
    change a = 0
    rw [ha_eq, h0, mul_zero]
  have hB_ne : B ≠ 0 := by
    intro h0
    apply hL_ne
    rw [hL_eq, h0, mul_zero]
  have hAB_eq : B * delta A - A * delta B =
      (d : MvPolynomial (Fin 3) ℚ) * MvPolynomial.X 0 * A * B := by
    have hmain : g ^ 2 * (B * delta A - A * delta B) =
        g ^ 2 * ((d : MvPolynomial (Fin 3) ℚ) * MvPolynomial.X 0 * A * B) := by
      calc
        g ^ 2 * (B * delta A - A * delta B)
            = (g * B) * delta (g * A) - (g * A) * delta (g * B) := by
              rw [delta_mul, delta_mul]
              ring
        _ = L * delta a - a * delta L := by rw [← ha_eq, ← hL_eq]
        _ = (d : MvPolynomial (Fin 3) ℚ) * MvPolynomial.X 0 * (g * A) * (g * B) := by
              rw [hQ0, ha_eq, hL_eq]
        _ = g ^ 2 * ((d : MvPolynomial (Fin 3) ℚ) * MvPolynomial.X 0 * A * B) := by ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hg_ne) hmain
  have hcop : IsRelPrime A B := fun c hcA hcB => isUnit_of_dvd_unit (dvd_gcd hcA hcB) hunit
  have hAdvd : A ∣ delta A := by
    apply hcop.dvd_of_dvd_mul_left
    refine ⟨delta B + (d : MvPolynomial (Fin 3) ℚ) * MvPolynomial.X 0 * B, ?_⟩
    linear_combination hAB_eq
  have hBdvd : B ∣ delta B := by
    apply hcop.symm.dvd_of_dvd_mul_left
    refine ⟨delta A - (d : MvPolynomial (Fin 3) ℚ) * MvPolynomial.X 0 * A, ?_⟩
    linear_combination -hAB_eq
  obtain ⟨U, hU⟩ := hAdvd
  obtain ⟨V, hV⟩ := hBdvd
  have hU' : delta A = U * A := by rw [hU, mul_comm]
  have hV' : delta B = V * B := by rw [hV, mul_comm]
  have hUV : U - V = (d : MvPolynomial (Fin 3) ℚ) * MvPolynomial.X 0 := by
    have hmain : (A * B) * (U - V) =
        (A * B) * ((d : MvPolynomial (Fin 3) ℚ) * MvPolynomial.X 0) := by
      calc
        (A * B) * (U - V) = B * (U * A) - A * (V * B) := by ring
        _ = B * delta A - A * delta B := by rw [← hU', ← hV']
        _ = (d : MvPolynomial (Fin 3) ℚ) * MvPolynomial.X 0 * A * B := hAB_eq
        _ = (A * B) * ((d : MvPolynomial (Fin 3) ℚ) * MvPolynomial.X 0) := by ring
    exact mul_left_cancel₀ (mul_ne_zero hA_ne hB_ne) hmain
  exact ⟨d, A, B, U, V, hd_pos, hA_ne, hB_ne, hU', hV', hUV⟩

/- ### Polynomial-in-`z` decomposition and rotation eigenvalue contradiction -/

private def Lrot (g : MvPolynomial (Fin 2) ℚ) : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.X 1 * MvPolynomial.pderiv 0 g - MvPolynomial.X 0 * MvPolynomial.pderiv 1 g

private def Ly1 (g : MvPolynomial (Fin 2) ℚ) : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.X 1 * MvPolynomial.pderiv 1 g

private lemma Lrot_zero : Lrot 0 = 0 := by simp [Lrot]

private lemma Lrot_one : Lrot 1 = 0 := by simp [Lrot]

private lemma Lrot_add (f g : MvPolynomial (Fin 2) ℚ) : Lrot (f + g) = Lrot f + Lrot g := by
  simp only [Lrot, map_add]
  ring

private lemma Lrot_mul (f g : MvPolynomial (Fin 2) ℚ) :
    Lrot (f * g) = Lrot f * g + f * Lrot g := by
  simp only [Lrot, MvPolynomial.pderiv_mul]
  ring

private lemma Ly1_zero : Ly1 0 = 0 := by simp [Ly1]

private lemma Ly1_one : Ly1 1 = 0 := by simp [Ly1]

private lemma Ly1_add (f g : MvPolynomial (Fin 2) ℚ) : Ly1 (f + g) = Ly1 f + Ly1 g := by
  simp only [Ly1, map_add]
  ring

private lemma Ly1_mul (f g : MvPolynomial (Fin 2) ℚ) :
    Ly1 (f * g) = Ly1 f * g + f * Ly1 g := by
  simp only [Ly1, MvPolynomial.pderiv_mul]
  ring

private def mapCoeffs (L : MvPolynomial (Fin 2) ℚ → MvPolynomial (Fin 2) ℚ)
    (F : Polynomial (MvPolynomial (Fin 2) ℚ)) : Polynomial (MvPolynomial (Fin 2) ℚ) :=
  F.sum fun k g => Polynomial.monomial k (L g)

private lemma mapCoeffs_coeff (L : MvPolynomial (Fin 2) ℚ → MvPolynomial (Fin 2) ℚ) (hL0 : L 0 = 0)
    (F : Polynomial (MvPolynomial (Fin 2) ℚ)) (k : ℕ) :
    (mapCoeffs L F).coeff k = L (F.coeff k) := by
  classical
  unfold mapCoeffs
  rw [Polynomial.coeff_sum, Polynomial.sum_def]
  by_cases hk : k ∈ F.support
  · rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hm
      simp [Polynomial.coeff_monomial, hm]
    · intro h
      exact absurd hk h
  · have hc0 : F.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
    rw [hc0, hL0]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hne : m ≠ k := fun h => hk (h ▸ hm)
    simp [Polynomial.coeff_monomial, hne]

private lemma mapCoeffs_C (L : MvPolynomial (Fin 2) ℚ → MvPolynomial (Fin 2) ℚ) (hL0 : L 0 = 0)
    (g : MvPolynomial (Fin 2) ℚ) :
    mapCoeffs L (Polynomial.C g) = Polynomial.C (L g) := by
  ext k
  rw [mapCoeffs_coeff L hL0, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs <;> simp [hL0]

private lemma mapCoeffs_X (L : MvPolynomial (Fin 2) ℚ → MvPolynomial (Fin 2) ℚ)
    (hL0 : L 0 = 0) (hL1 : L 1 = 0) :
    mapCoeffs L Polynomial.X = 0 := by
  ext k
  rw [mapCoeffs_coeff L hL0, Polynomial.coeff_X, Polynomial.coeff_zero]
  split_ifs <;> simp [hL0, hL1]

private lemma mapCoeffs_add (L : MvPolynomial (Fin 2) ℚ → MvPolynomial (Fin 2) ℚ)
    (hL0 : L 0 = 0) (hLadd : ∀ a b, L (a + b) = L a + L b)
    (F G : Polynomial (MvPolynomial (Fin 2) ℚ)) :
    mapCoeffs L (F + G) = mapCoeffs L F + mapCoeffs L G := by
  ext k
  simp [mapCoeffs_coeff L hL0, hLadd]

private lemma mapCoeffs_C_mul (L : MvPolynomial (Fin 2) ℚ → MvPolynomial (Fin 2) ℚ)
    (hL0 : L 0 = 0) (hLmul : ∀ a b, L (a * b) = L a * b + a * L b)
    (g : MvPolynomial (Fin 2) ℚ) (F : Polynomial (MvPolynomial (Fin 2) ℚ)) :
    mapCoeffs L (Polynomial.C g * F) = Polynomial.C (L g) * F + Polynomial.C g * mapCoeffs L F := by
  ext k
  simp [mapCoeffs_coeff L hL0, hLmul]

private lemma mapCoeffs_mul_X (L : MvPolynomial (Fin 2) ℚ → MvPolynomial (Fin 2) ℚ)
    (hL0 : L 0 = 0) (F : Polynomial (MvPolynomial (Fin 2) ℚ)) :
    mapCoeffs L (F * Polynomial.X) = mapCoeffs L F * Polynomial.X := by
  ext k
  cases k with
  | zero => simp [mapCoeffs_coeff L hL0, hL0]
  | succ k => simp [mapCoeffs_coeff L hL0]

private lemma mapCoeffs_mul (L : MvPolynomial (Fin 2) ℚ → MvPolynomial (Fin 2) ℚ)
    (hL0 : L 0 = 0) (hLadd : ∀ a b, L (a + b) = L a + L b)
    (hLmul : ∀ a b, L (a * b) = L a * b + a * L b)
    (F G : Polynomial (MvPolynomial (Fin 2) ℚ)) :
    mapCoeffs L (F * G) = mapCoeffs L F * G + F * mapCoeffs L G := by
  induction F using Polynomial.induction_on with
  | C a =>
    rw [mapCoeffs_C_mul L hL0 hLmul, mapCoeffs_C L hL0]
  | add F₁ F₂ h₁ h₂ =>
    rw [add_mul, mapCoeffs_add L hL0 hLadd, h₁, h₂, mapCoeffs_add L hL0 hLadd]
    ring
  | monomial n a h =>
    rw [show Polynomial.C a * Polynomial.X ^ (n + 1) * G =
        (Polynomial.C a * Polynomial.X ^ n * G) * Polynomial.X by ring,
      mapCoeffs_mul_X L hL0, h,
      show Polynomial.C a * Polynomial.X ^ (n + 1) =
        (Polynomial.C a * Polynomial.X ^ n) * Polynomial.X by ring,
      mapCoeffs_mul_X L hL0]
    ring

private def deltaPoly (F : Polynomial (MvPolynomial (Fin 2) ℚ)) :
    Polynomial (MvPolynomial (Fin 2) ℚ) :=
  Polynomial.X * Polynomial.derivative F + Polynomial.X * mapCoeffs Lrot F - mapCoeffs Ly1 F

private lemma deltaPoly_add (F G : Polynomial (MvPolynomial (Fin 2) ℚ)) :
    deltaPoly (F + G) = deltaPoly F + deltaPoly G := by
  simp only [deltaPoly, map_add, mapCoeffs_add Lrot Lrot_zero Lrot_add,
    mapCoeffs_add Ly1 Ly1_zero Ly1_add]
  ring

private lemma deltaPoly_mul (F G : Polynomial (MvPolynomial (Fin 2) ℚ)) :
    deltaPoly (F * G) = deltaPoly F * G + F * deltaPoly G := by
  simp only [deltaPoly, Polynomial.derivative_mul,
    mapCoeffs_mul Lrot Lrot_zero Lrot_add Lrot_mul,
    mapCoeffs_mul Ly1 Ly1_zero Ly1_add Ly1_mul]
  ring

private lemma finSucc_X0 :
    MvPolynomial.finSuccEquiv ℚ 2 (MvPolynomial.X 0) = Polynomial.X :=
  MvPolynomial.finSuccEquiv_X_zero

private lemma finSucc_X1 :
    MvPolynomial.finSuccEquiv ℚ 2 (MvPolynomial.X 1) = Polynomial.C (MvPolynomial.X 0) :=
  MvPolynomial.finSuccEquiv_X_succ (j := 0)

private lemma finSucc_X2 :
    MvPolynomial.finSuccEquiv ℚ 2 (MvPolynomial.X 2) = Polynomial.C (MvPolynomial.X 1) :=
  MvPolynomial.finSuccEquiv_X_succ (j := 1)

private lemma finSucc_delta (f : MvPolynomial (Fin 3) ℚ) :
    MvPolynomial.finSuccEquiv ℚ 2 (delta f) = deltaPoly (MvPolynomial.finSuccEquiv ℚ 2 f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [delta_C, map_zero, MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C,
      RingHom.comp_apply]
    simp [deltaPoly, mapCoeffs_C Lrot Lrot_zero, mapCoeffs_C Ly1 Ly1_zero, Lrot, Ly1]
  | add p q hp hq =>
    rw [delta_add, map_add, map_add, deltaPoly_add, hp, hq]
  | mul_X p i hp =>
    rw [delta_mul, map_add, map_mul, map_mul, map_mul, deltaPoly_mul, hp]
    have hX : MvPolynomial.finSuccEquiv ℚ 2 (delta (MvPolynomial.X i)) =
        deltaPoly (MvPolynomial.finSuccEquiv ℚ 2 (MvPolynomial.X i)) := by
      fin_cases i
      · change MvPolynomial.finSuccEquiv ℚ 2 (delta (MvPolynomial.X 0)) =
          deltaPoly (MvPolynomial.finSuccEquiv ℚ 2 (MvPolynomial.X 0))
        simp [delta, finSucc_X0, deltaPoly,
          mapCoeffs_X Lrot Lrot_zero Lrot_one, mapCoeffs_X Ly1 Ly1_zero Ly1_one]
      · change MvPolynomial.finSuccEquiv ℚ 2 (delta (MvPolynomial.X 1)) =
          deltaPoly (MvPolynomial.finSuccEquiv ℚ 2 (MvPolynomial.X 1))
        have hdel1 : delta (MvPolynomial.X (1 : Fin 3)) = MvPolynomial.X 0 * MvPolynomial.X 2 := by
          simp [delta]
        rw [hdel1, map_mul, finSucc_X0, finSucc_X1, finSucc_X2]
        have hLrot0 : Lrot (MvPolynomial.X 0) = MvPolynomial.X 1 := by
          simp [Lrot]
        have hLy10 : Ly1 (MvPolynomial.X 0) = 0 := by
          simp [Ly1]
        simp [deltaPoly, mapCoeffs_C Lrot Lrot_zero, mapCoeffs_C Ly1 Ly1_zero, hLrot0, hLy10]
      · change MvPolynomial.finSuccEquiv ℚ 2 (delta (MvPolynomial.X 2)) =
          deltaPoly (MvPolynomial.finSuccEquiv ℚ 2 (MvPolynomial.X 2))
        have hdel2 : delta (MvPolynomial.X (2 : Fin 3)) =
            -(MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 2) := by
          simp [delta]
        rw [hdel2, map_neg, map_add, map_mul, finSucc_X0, finSucc_X1, finSucc_X2]
        have hLrot1 : Lrot (MvPolynomial.X 1) = -MvPolynomial.X 0 := by
          simp [Lrot]
        have hLy11 : Ly1 (MvPolynomial.X 1) = MvPolynomial.X 1 := by
          simp [Ly1]
        simp only [deltaPoly, Polynomial.derivative_C, mul_zero, zero_add,
          mapCoeffs_C Lrot Lrot_zero, mapCoeffs_C Ly1 Ly1_zero, hLrot1, hLy11, Polynomial.C_neg]
        ring
    rw [hX]

private lemma deltaPoly_natDegree_le (F : Polynomial (MvPolynomial (Fin 2) ℚ)) :
    (deltaPoly F).natDegree ≤ F.natDegree + 1 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  have hF1 : F.coeff (k + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hFk : F.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  simp [deltaPoly, Polynomial.coeff_X_mul, Polynomial.coeff_derivative,
    mapCoeffs_coeff Lrot Lrot_zero, mapCoeffs_coeff Ly1 Ly1_zero,
    hF1, hFk, Lrot_zero, Ly1_zero]

private lemma deltaPoly_coeff_natDegree_succ (F : Polynomial (MvPolynomial (Fin 2) ℚ)) :
    (deltaPoly F).coeff (F.natDegree + 1) = Lrot (F.coeff F.natDegree) := by
  have hF1 : F.coeff (F.natDegree + 1) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)
  simp [deltaPoly, Polynomial.coeff_X_mul, Polynomial.coeff_derivative,
    mapCoeffs_coeff Lrot Lrot_zero, mapCoeffs_coeff Ly1 Ly1_zero, hF1, Ly1_zero]

private lemma totalDegree_X_mul_pderiv_le (i j : Fin 2) (g : MvPolynomial (Fin 2) ℚ) :
    (MvPolynomial.X i * MvPolynomial.pderiv j g).totalDegree ≤ g.totalDegree := by
  classical
  unfold MvPolynomial.totalDegree
  refine Finset.sup_le fun m hm => ?_
  have hcoeff : (MvPolynomial.X i * MvPolynomial.pderiv j g).coeff m ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_X_mul'] at hcoeff
  split_ifs at hcoeff with hi
  · rw [MvPolynomial.coeff_pderiv] at hcoeff
    have hgcoeff : g.coeff ((m - Finsupp.single i 1) + Finsupp.single j 1) ≠ 0 :=
      left_ne_zero_of_mul hcoeff
    have hmem : (m - Finsupp.single i 1) + Finsupp.single j 1 ∈ g.support :=
      MvPolynomial.mem_support_iff.mpr hgcoeff
    have hle := MvPolynomial.le_totalDegree hmem
    have h1 : 1 ≤ m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have hsum_eq : m.sum (fun _ e => e) =
        ((m - Finsupp.single i 1) + Finsupp.single j 1).sum (fun _ e => e) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      fin_cases i <;> fin_cases j <;> simp at h1 ⊢ <;> omega
    exact hsum_eq ▸ hle
  · exact absurd rfl hcoeff

private lemma totalDegree_Lrot_le (g : MvPolynomial (Fin 2) ℚ) :
    (Lrot g).totalDegree ≤ g.totalDegree :=
  (MvPolynomial.totalDegree_sub _ _).trans
    (max_le (totalDegree_X_mul_pderiv_le 1 0 g) (totalDegree_X_mul_pderiv_le 0 1 g))

private def LrotC (f : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.X 1 * MvPolynomial.pderiv 0 f - MvPolynomial.X 0 * MvPolynomial.pderiv 1 f

private def DW (f : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C Complex.I *
    (MvPolynomial.X 0 * MvPolynomial.pderiv 0 f - MvPolynomial.X 1 * MvPolynomial.pderiv 1 f)

private def psi : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.aeval fun i : Fin 2 =>
    if i = 0 then MvPolynomial.X 0 + MvPolynomial.X 1
    else MvPolynomial.C Complex.I * (MvPolynomial.X 0 - MvPolynomial.X 1)

private def psiInv : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.aeval fun i : Fin 2 =>
    if i = 0 then MvPolynomial.C ((2 : ℂ)⁻¹) * (MvPolynomial.X 0 - MvPolynomial.C Complex.I * MvPolynomial.X 1)
    else MvPolynomial.C ((2 : ℂ)⁻¹) * (MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1)

private lemma psiInv_psi_X (i : Fin 2) : psiInv (psi (MvPolynomial.X i)) = MvPolynomial.X i := by
  fin_cases i
  · change psiInv (psi (MvPolynomial.X (0 : Fin 2))) = MvPolynomial.X (0 : Fin 2)
    have hpsi : psi (MvPolynomial.X (0 : Fin 2)) = MvPolynomial.X 0 + MvPolynomial.X 1 := by
      simp [psi]
    have htwo : (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ = 1 := by norm_num
    rw [hpsi, map_add]
    have h0 : psiInv (MvPolynomial.X (0 : Fin 2)) =
        MvPolynomial.C ((2 : ℂ)⁻¹) * (MvPolynomial.X 0 - MvPolynomial.C Complex.I * MvPolynomial.X 1) := by
      simp [psiInv]
    have h1 : psiInv (MvPolynomial.X (1 : Fin 2)) =
        MvPolynomial.C ((2 : ℂ)⁻¹) * (MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1) := by
      simp [psiInv]
    rw [h0, h1]
    calc
      (MvPolynomial.C ((2 : ℂ)⁻¹) * (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C Complex.I * MvPolynomial.X 1) +
          MvPolynomial.C ((2 : ℂ)⁻¹) * (MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1) :
            MvPolynomial (Fin 2) ℂ)
          = MvPolynomial.C ((2 : ℂ)⁻¹ + (2 : ℂ)⁻¹) * MvPolynomial.X 0 := by rw [map_add]; ring
      _ = MvPolynomial.X 0 := by rw [htwo, map_one, one_mul]
  · change psiInv (psi (MvPolynomial.X (1 : Fin 2))) = MvPolynomial.X (1 : Fin 2)
    have hpsi : psi (MvPolynomial.X (1 : Fin 2)) =
        MvPolynomial.C Complex.I * (MvPolynomial.X 0 - MvPolynomial.X 1) := by
      simp [psi]
    have hpsiC : psiInv (MvPolynomial.C Complex.I) = MvPolynomial.C Complex.I := by simp [psiInv]
    have h0 : psiInv (MvPolynomial.X (0 : Fin 2)) =
        MvPolynomial.C ((2 : ℂ)⁻¹) * (MvPolynomial.X 0 - MvPolynomial.C Complex.I * MvPolynomial.X 1) := by
      simp [psiInv]
    have h1 : psiInv (MvPolynomial.X (1 : Fin 2)) =
        MvPolynomial.C ((2 : ℂ)⁻¹) * (MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1) := by
      simp [psiInv]
    have hc : Complex.I * ((2 : ℂ)⁻¹ * (-Complex.I) - (2 : ℂ)⁻¹ * Complex.I) = 1 := by
      calc Complex.I * ((2 : ℂ)⁻¹ * (-Complex.I) - (2 : ℂ)⁻¹ * Complex.I)
          = -(Complex.I ^ 2) * ((2 : ℂ)⁻¹ + (2 : ℂ)⁻¹) := by ring
        _ = 1 := by rw [Complex.I_sq]; norm_num
    rw [hpsi, map_mul, hpsiC, map_sub, h0, h1]
    calc
      (MvPolynomial.C Complex.I * (MvPolynomial.C ((2 : ℂ)⁻¹) *
          (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C Complex.I * MvPolynomial.X 1) -
          MvPolynomial.C ((2 : ℂ)⁻¹) * (MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1)) :
            MvPolynomial (Fin 2) ℂ)
          = MvPolynomial.C (Complex.I * ((2 : ℂ)⁻¹ * (-Complex.I) - (2 : ℂ)⁻¹ * Complex.I)) *
              MvPolynomial.X 1 := by
            simp only [map_mul, map_sub, map_neg]
            ring
      _ = MvPolynomial.X 1 := by rw [hc, map_one, one_mul]

private lemma psiInv_psi (f : MvPolynomial (Fin 2) ℂ) : psiInv (psi f) = f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp [psi, psiInv]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, psiInv_psi_X]

private lemma DW_add (f g : MvPolynomial (Fin 2) ℂ) : DW (f + g) = DW f + DW g := by
  simp only [DW, map_add]
  ring

private lemma DW_mul (f g : MvPolynomial (Fin 2) ℂ) : DW (f * g) = DW f * g + f * DW g := by
  simp only [DW, MvPolynomial.pderiv_mul]
  ring

private lemma LrotC_add (f g : MvPolynomial (Fin 2) ℂ) : LrotC (f + g) = LrotC f + LrotC g := by
  simp only [LrotC, map_add]
  ring

private lemma LrotC_mul (f g : MvPolynomial (Fin 2) ℂ) :
    LrotC (f * g) = LrotC f * g + f * LrotC g := by
  simp only [LrotC, MvPolynomial.pderiv_mul]
  ring

private lemma DW_psi (f : MvPolynomial (Fin 2) ℂ) : DW (psi f) = psi (LrotC f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp [psi, DW, LrotC]
  | add p q hp hq =>
    rw [map_add, DW_add, LrotC_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, DW_mul, LrotC_mul, map_add, map_mul, map_mul, hp]
    have hX : DW (psi (MvPolynomial.X i)) = psi (LrotC (MvPolynomial.X i)) := by
      fin_cases i
      · change DW (psi (MvPolynomial.X 0)) = psi (LrotC (MvPolynomial.X 0))
        simp [psi, DW, LrotC]
      · change DW (psi (MvPolynomial.X 1)) = psi (LrotC (MvPolynomial.X 1))
        have hpsi : psi (MvPolynomial.X 1) = MvPolynomial.C Complex.I * (MvPolynomial.X 0 - MvPolynomial.X 1) := by
          simp [psi]
        have hLrot : LrotC (MvPolynomial.X 1) = -MvPolynomial.X 0 := by
          simp [LrotC]
        have hpsi0 : psi (MvPolynomial.X 0) = MvPolynomial.X 0 + MvPolynomial.X 1 := by simp [psi]
        rw [hpsi, hLrot, map_neg, hpsi0]
        have hdw : DW (MvPolynomial.C Complex.I * (MvPolynomial.X 0 - MvPolynomial.X 1)) =
            MvPolynomial.C (Complex.I ^ 2) * (MvPolynomial.X 0 + MvPolynomial.X 1) := by
          simp only [DW, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add,
            map_sub, MvPolynomial.pderiv_X_self,
            MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
            MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
            sub_zero, zero_sub, mul_one, map_pow]
          ring
        rw [hdw, Complex.I_sq, map_neg, map_one, neg_one_mul]
    rw [hX]

private lemma coeff_X_mul_pderiv_self (h : MvPolynomial (Fin 2) ℂ) (s : Fin 2) (t : Fin 2 →₀ ℕ) :
    (MvPolynomial.X s * MvPolynomial.pderiv s h).coeff t = h.coeff t * (t s : ℂ) := by
  classical
  rw [MvPolynomial.coeff_X_mul']
  split_ifs with hs
  · rw [MvPolynomial.coeff_pderiv]
    have hts : 1 ≤ t s := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hs)
    have hsub_add : (t - Finsupp.single s 1) + Finsupp.single s 1 = t := by
      ext j
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hj : s = j
      · subst hj
        simp only [↓reduceIte]
        omega
      · simp [hj]
    have hcoeff_s : (((t - Finsupp.single s (1 : ℕ) : Fin 2 →₀ ℕ) s : ℕ) : ℂ) + 1 = (t s : ℂ) := by
      simp only [Finsupp.tsub_apply, Finsupp.single_apply, ↓reduceIte]
      have : ((t s - 1 : ℕ) : ℂ) + 1 = (t s : ℂ) := by exact_mod_cast Nat.sub_add_cancel hts
      exact this
    rw [hsub_add, hcoeff_s]
  · have ht0 : t s = 0 := Finsupp.notMem_support_iff.mp hs
    simp [ht0]

private lemma Lrot_eigenvalue_zero (g : MvPolynomial (Fin 2) ℚ) (hg : g ≠ 0) (c : ℚ)
    (heig : Lrot g = MvPolynomial.C c * g) : c = 0 := by
  let gc : MvPolynomial (Fin 2) ℂ := MvPolynomial.map (algebraMap ℚ ℂ) g
  have hgc_ne : gc ≠ 0 := by
    intro h0
    apply hg
    exact MvPolynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
      (by show gc = (MvPolynomial.map (algebraMap ℚ ℂ)) 0; rw [h0, map_zero])
  have hLrot_map : LrotC gc = MvPolynomial.map (algebraMap ℚ ℂ) (Lrot g) := by
    simp [LrotC, Lrot, gc, MvPolynomial.pderiv_map]
  have heigC : LrotC gc = MvPolynomial.C (c : ℂ) * gc := by
    rw [hLrot_map, heig, map_mul, MvPolynomial.map_C]
    rfl
  let h : MvPolynomial (Fin 2) ℂ := psi gc
  have hh_ne : h ≠ 0 := by
    intro h0
    apply hgc_ne
    calc
      gc = psiInv (psi gc) := (psiInv_psi gc).symm
      _ = psiInv h := rfl
      _ = psiInv 0 := by rw [h0]
      _ = 0 := map_zero _
  have hDW : DW h = MvPolynomial.C (c : ℂ) * h := by
    calc
      DW h = psi (LrotC gc) := DW_psi gc
      _ = psi (MvPolynomial.C (c : ℂ) * gc) := by rw [heigC]
      _ = MvPolynomial.C (c : ℂ) * h := by simp [h]
  obtain ⟨t, ht⟩ := MvPolynomial.support_nonempty.mpr hh_ne
  have ht0 : h.coeff t ≠ 0 := MvPolynomial.mem_support_iff.mp ht
  have hcoeff := congrArg (fun p : MvPolynomial (Fin 2) ℂ => p.coeff t) hDW
  simp only [DW, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sub,
    coeff_X_mul_pderiv_self] at hcoeff
  have hmul : Complex.I * ((t 0 : ℂ) - (t 1 : ℂ)) * h.coeff t = (c : ℂ) * h.coeff t := by
    linear_combination hcoeff
  have hval : Complex.I * ((t 0 : ℂ) - (t 1 : ℂ)) = (c : ℂ) :=
    mul_right_cancel₀ ht0 hmul
  have hre := congrArg Complex.re hval
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, Complex.sub_im,
    Complex.natCast_im, sub_self, mul_zero, Complex.ratCast_re] at hre
  exact Rat.cast_eq_zero.mp hre.symm

private lemma delta_eq_mul_imp_finSucc_coeff_one_zero (A U : MvPolynomial (Fin 3) ℚ) (hA : A ≠ 0)
    (h : delta A = U * A) : (MvPolynomial.finSuccEquiv ℚ 2 U).coeff 1 = 0 := by
  by_cases hU : U = 0
  · subst hU
    simp
  · let e : MvPolynomial (Fin 3) ℚ ≃ₐ[ℚ] Polynomial (MvPolynomial (Fin 2) ℚ) :=
      MvPolynomial.finSuccEquiv ℚ 2
    have heA : e A ≠ 0 := fun h0 => hA (e.injective (by rw [h0, map_zero]))
    have heU : e U ≠ 0 := fun h0 => hU (e.injective (by rw [h0, map_zero]))
    have he_eq : e U * e A = deltaPoly (e A) := by
      rw [← map_mul, ← h]
      exact finSucc_delta A
    have hdeg_le : (e U).natDegree ≤ 1 := by
      have h1 : (e U * e A).natDegree = (e U).natDegree + (e A).natDegree :=
        Polynomial.natDegree_mul heU heA
      have h2 := deltaPoly_natDegree_le (e A)
      rw [← he_eq, h1] at h2
      omega
    have hcoeff : (e U).coeff 1 * (e A).coeff (e A).natDegree =
        Lrot ((e A).coeff (e A).natDegree) := by
      have hc := congrArg (fun F : Polynomial (MvPolynomial (Fin 2) ℚ) =>
        F.coeff ((e A).natDegree + 1)) he_eq
      rw [deltaPoly_coeff_natDegree_succ] at hc
      have hmul : (e U * e A).coeff ((e A).natDegree + 1) =
          (e U).coeff 1 * (e A).coeff (e A).natDegree := by
        rw [Polynomial.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => (e U).coeff i * (e A).coeff j) ((e A).natDegree + 1)]
        have hsing : ∀ j ∈ Finset.range ((e A).natDegree + 1 + 1),
            j ≠ 1 → (e U).coeff j * (e A).coeff ((e A).natDegree + 1 - j) = 0 := by
          intro j _ hj
          rcases Nat.lt_trichotomy j 1 with hj0 | rfl | hj1
          · have hj_eq : j = 0 := by omega
            subst hj_eq
            have hA0 : (e A).coeff ((e A).natDegree + 1 - 0) = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            rw [hA0, mul_zero]
          · exact absurd rfl hj
          · have hU0 : (e U).coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            rw [hU0, zero_mul]
        rw [Finset.sum_eq_single 1]
        · simp
        · intro j hj1 hj2
          exact hsing j hj1 hj2
        · intro h1mem
          exact absurd (Finset.mem_range.mpr (by omega)) h1mem
      rwa [hmul] at hc
    set u₁ : MvPolynomial (Fin 2) ℚ := (e U).coeff 1
    set aₘ : MvPolynomial (Fin 2) ℚ := (e A).coeff (e A).natDegree
    have haₘ_ne : aₘ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr heA
    by_cases hu₁ : u₁ = 0
    · exact hu₁
    · have htot : u₁.totalDegree + aₘ.totalDegree ≤ aₘ.totalDegree := by
        calc
          u₁.totalDegree + aₘ.totalDegree = (u₁ * aₘ).totalDegree :=
            (MvPolynomial.totalDegree_mul_of_isDomain hu₁ haₘ_ne).symm
          _ = (Lrot aₘ).totalDegree := by rw [hcoeff]
          _ ≤ aₘ.totalDegree := totalDegree_Lrot_le aₘ
      have hu₁_deg : u₁.totalDegree = 0 := by omega
      have hu₁_C : u₁ = MvPolynomial.C (u₁.coeff 0) :=
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hu₁_deg
      have heig : Lrot aₘ = MvPolynomial.C (u₁.coeff 0) * aₘ := by
        rw [← hu₁_C, hcoeff]
      have hc0 := Lrot_eigenvalue_zero aₘ haₘ_ne (u₁.coeff 0) heig
      rw [hu₁_C, hc0, map_zero]

/-- Functional algebraic independence over `ℚ[X]` of `(PowerSeries.exp ℚ, bG 0, bG 1)`. -/
theorem exp_bessel_triple_algIndep_fun :
    AlgebraicIndependent ℚ[X] fun i : Fin 3 =>
      match i with
      | 0 => PowerSeries.exp ℚ
      | 1 => bG 0
      | 2 => bG 1 := by
  change AlgebraicIndependent ℚ[X] expBesselTuple
  rw [algebraicIndependent_iff]
  intro Q hQ
  by_contra hQ_ne
  let P₀ : Polynomial (MvPolynomial (Fin 3) ℚ) := mv3ToPolyR Q
  have hP₀_ne : P₀ ≠ 0 := by
    intro h0
    apply hQ_ne
    have h1 := congrArg polyRToMv3 h0
    rwa [polyRToMv3_mv3ToPolyR, map_zero] at h1
  have hP₀_ev : Polynomial.eval₂ phi (PowerSeries.exp ℚ) P₀ = 0 := by
    rw [eval₂_phi_mv3ToPolyR]
    exact hQ
  obtain ⟨d, A, B, U, V, hd_pos, hA_ne, hB_ne, hU, hV, hUV⟩ :=
    exists_log_deriv_factorization ⟨P₀, hP₀_ne, hP₀_ev⟩
  have heU := delta_eq_mul_imp_finSucc_coeff_one_zero A U hA_ne hU
  have heV := delta_eq_mul_imp_finSucc_coeff_one_zero B V hB_ne hV
  have hdiff := congrArg (fun r : MvPolynomial (Fin 3) ℚ =>
    (MvPolynomial.finSuccEquiv ℚ 2 r).coeff 1) hUV
  rw [map_sub, Polynomial.coeff_sub, heU, heV, sub_zero, map_mul, map_natCast,
    MvPolynomial.finSuccEquiv_X_zero, Polynomial.coeff_mul_X] at hdiff
  have hcoeff0 : ((d : Polynomial (MvPolynomial (Fin 2) ℚ)).coeff 0) = MvPolynomial.C (d : ℚ) := by
    simp
  rw [hcoeff0] at hdiff
  have hd_eq : (d : ℚ) = 0 := by
    have := congrArg (fun g : MvPolynomial (Fin 2) ℚ => g.coeff 0) hdiff.symm
    simpa using this
  have hd_nat : d = 0 := Nat.cast_eq_zero.mp hd_eq
  omega

/- ### Siegel–Shidlovskii triple algebraic independence and corollaries -/

private def expBesselA : Matrix (Fin 3) (Fin 3) ℚ[X] :=
  Matrix.of fun i j =>
    if i = 0 ∧ j = 0 then Polynomial.X
    else if i = 1 ∧ j = 2 then Polynomial.X
    else if i = 2 ∧ j = 1 then -Polynomial.X
    else if i = 2 ∧ j = 2 then -1
    else 0

private lemma isEFunQ_expBesselTuple (i : Fin 3) : IsEFunQ (expBesselTuple i) := by
  fin_cases i
  · exact isEFunQ_exp
  · exact isEFunQ_bG 0
  · exact isEFunQ_bG 1

private lemma expBessel_ode (i : Fin 3) :
    ((Polynomial.X : ℚ[X]) : ℚ⟦X⟧) * PowerSeries.derivative (expBesselTuple i) =
      (((0 : Fin 3 → ℚ[X]) i : ℚ[X]) : ℚ⟦X⟧) +
        ∑ j, (expBesselA i j : ℚ⟦X⟧) * expBesselTuple j := by
  fin_cases i
  · simp [expBesselTuple, expBesselA, Fin.sum_univ_three, Polynomial.coe_X,
      PowerSeries.derivative_exp]
  · have h := bessel_pair_ode 0
    simp only [Fin.isValue, Pi.zero_apply, Polynomial.coe_zero, zero_add,
      Fin.sum_univ_two, bA2, Matrix.of_apply] at h
    norm_num at h
    simpa [expBesselTuple, expBesselA, Fin.sum_univ_three] using h
  · have h := bessel_pair_ode 1
    simp only [Fin.isValue, Pi.zero_apply, Polynomial.coe_zero, zero_add,
      Fin.sum_univ_two, bA2, Matrix.of_apply] at h
    norm_num at h
    simpa [expBesselTuple, expBesselA, Fin.sum_univ_three] using h

private lemma algebraicIndependent_neg_third {x y z : ℂ}
    (h : AlgebraicIndependent ℚ
      (Matrix.vecCons x (Matrix.vecCons y (Matrix.vecCons (-z) Matrix.vecEmpty)))) :
    AlgebraicIndependent ℚ
      (Matrix.vecCons x (Matrix.vecCons y (Matrix.vecCons z Matrix.vecEmpty))) := by
  let f : Fin 3 → MvPolynomial (Fin 3) ℚ := fun i =>
    match i with
    | 0 => MvPolynomial.X 0
    | 1 => MvPolynomial.X 1
    | 2 => -MvPolynomial.X 2
  let v := Matrix.vecCons x (Matrix.vecCons y (Matrix.vecCons (-z) Matrix.vecEmpty))
  have hcomp : (fun i : Fin 3 => MvPolynomial.aeval v (f i)) =
      Matrix.vecCons x (Matrix.vecCons y (Matrix.vecCons z Matrix.vecEmpty)) := by
    ext i
    fin_cases i <;> simp [f, v]
  rw [← hcomp]
  apply h.aeval_of_algebraicIndependent
  rw [algebraicIndependent_iff]
  intro P hP
  let g : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ := MvPolynomial.aeval f
  have hgg : ∀ Q : MvPolynomial (Fin 3) ℚ, g (g Q) = Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp [g]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, hp]
      fin_cases i <;> simp [g, f]
  have hres := congrArg g hP
  rwa [hgg, map_zero] at hres

/-- For every nonzero algebraic `α : ℂ`, the numbers `exp α`, `J_0 α`, and `J_1 α` are
algebraically independent over `ℚ`. -/
theorem algIndep_exp_besselJ_zero_one (α : ℂ) (hα0 : α ≠ 0) (hα : IsAlgebraic ℚ α) :
    AlgebraicIndependent ℚ
      (Matrix.vecCons (Complex.exp α)
        (Matrix.vecCons (Complex.besselJ 0 α)
          (Matrix.vecCons (Complex.besselJ 1 α) Matrix.vecEmpty))) := by
  have h := siegel_shidlovskii_alg_indep expBesselTuple isEFunQ_expBesselTuple
    Polynomial.X expBesselA 0 expBessel_ode exp_bessel_triple_algIndep_fun α hα hα0
    (by simpa using hα0)
  have hev : (fun i : Fin 3 => evalC (expBesselTuple i) α) =
      Matrix.vecCons (Complex.exp α)
        (Matrix.vecCons (Complex.besselJ 0 α)
          (Matrix.vecCons (-Complex.besselJ 1 α) Matrix.vecEmpty)) := by
    ext i
    fin_cases i
    · exact evalC_exp α
    · exact evalC_bG_zero α
    · exact evalC_bG_one α
  rw [hev] at h
  exact algebraicIndependent_neg_third h

/-- Real specialization: for every nonzero real algebraic `x : ℝ`, the real numbers `Real.exp x`,
`(Complex.besselJ 0 (x : ℂ)).re`, and `(Complex.besselJ 1 (x : ℂ)).re` are algebraically
independent over `ℚ`. -/
theorem algIndep_exp_besselJ_zero_one_real (x : ℝ) (hx0 : x ≠ 0) (hx : IsAlgebraic ℚ x) :
    AlgebraicIndependent ℚ
      (Matrix.vecCons (Real.exp x)
        (Matrix.vecCons (Complex.besselJ 0 (x : ℂ)).re
          (Matrix.vecCons (Complex.besselJ 1 (x : ℂ)).re Matrix.vecEmpty))) := by
  have hC := algIndep_exp_besselJ_zero_one (x : ℂ) (Complex.ofReal_ne_zero.mpr hx0)
    (hx.algebraMap (A := ℂ))
  have him0 : (Complex.besselJ 0 (x : ℂ)).im = 0 := by
    have h := besselJ_nat_real_eq 0 x
    simp only [Nat.cast_zero, pow_zero, one_mul] at h
    rw [h, Complex.ofReal_im]
  have him1 : (Complex.besselJ 1 (x : ℂ)).im = 0 := by
    have h := besselJ_nat_real_eq 1 x
    simp only [Nat.cast_one, pow_one] at h
    rw [h, Complex.ofReal_im]
  have hcomp : Complex.ofRealHom ∘
      Matrix.vecCons (Real.exp x)
        (Matrix.vecCons (Complex.besselJ 0 (x : ℂ)).re
          (Matrix.vecCons (Complex.besselJ 1 (x : ℂ)).re Matrix.vecEmpty)) =
      Matrix.vecCons (Complex.exp (x : ℂ))
        (Matrix.vecCons (Complex.besselJ 0 (x : ℂ))
          (Matrix.vecCons (Complex.besselJ 1 (x : ℂ)) Matrix.vecEmpty)) := by
    ext i
    fin_cases i
    · exact Complex.ofReal_exp x
    · simp [Complex.ext_iff, him0]
    · simp [Complex.ext_iff, him1]
  refine AlgebraicIndependent.of_ringHom_of_comp_eq (RingHom.id ℚ) Complex.ofRealHom
    (by rwa [hcomp]) Function.injective_id (by ext q; simp)

/-- For every nonzero algebraic `α : ℂ`, `exp α` and `J_0 α` are algebraically independent over `ℚ`. -/
theorem algIndep_exp_besselJ_zero (α : ℂ) (hα0 : α ≠ 0) (hα : IsAlgebraic ℚ α) :
    AlgebraicIndependent ℚ
      (Matrix.vecCons (Complex.exp α)
        (Matrix.vecCons (Complex.besselJ 0 α) Matrix.vecEmpty)) := by
  have h := (algIndep_exp_besselJ_zero_one α hα0 hα).comp Fin.castSucc
    (Fin.castSucc_injective 2)
  have hcomp :
      Matrix.vecCons (Complex.exp α)
          (Matrix.vecCons (Complex.besselJ 0 α)
            (Matrix.vecCons (Complex.besselJ 1 α) Matrix.vecEmpty)) ∘ Fin.castSucc =
        Matrix.vecCons (Complex.exp α)
          (Matrix.vecCons (Complex.besselJ 0 α) Matrix.vecEmpty) := by
    ext i
    fin_cases i <;> rfl
  rwa [hcomp] at h

/- ### Isolated O3 hypothesis-necessity controls for `siegel_shidlovskii_alg_indep` -/

private lemma algIndep_exp_singleton :
    AlgebraicIndependent ℚ[X] (Matrix.vecCons (PowerSeries.exp ℚ) Matrix.vecEmpty) := by
  have h := exp_bessel_triple_algIndep_fun.comp (fun _ : Fin 1 => (0 : Fin 3))
    (fun _ _ _ => Subsingleton.elim _ _)
  have hcomp : (fun i : Fin 3 =>
      match i with
      | 0 => PowerSeries.exp ℚ
      | 1 => bG 0
      | 2 => bG 1) ∘ (fun _ : Fin 1 => (0 : Fin 3)) =
      Matrix.vecCons (PowerSeries.exp ℚ) Matrix.vecEmpty := by
    ext i
    fin_cases i
    rfl
  rwa [hcomp] at h

/-- Isolated O3 sharpness control for `α ≠ 0` in `siegel_shidlovskii_alg_indep`: for
`f = (PowerSeries.exp ℚ)`, `T = 1`, `A = 1`, `b = 0`, at `α = 0` all remaining hypotheses
including `T(α) ≠ 0` hold while algebraic independence of the values fails. -/
theorem o3_siegel_shidlovskii_needs_alpha_ne_zero :
    let f : Fin 1 → ℚ⟦X⟧ := Matrix.vecCons (PowerSeries.exp ℚ) Matrix.vecEmpty
    let T : ℚ[X] := 1
    let A : Matrix (Fin 1) (Fin 1) ℚ[X] := Matrix.of fun _ _ => 1
    let b : Fin 1 → ℚ[X] := 0
    (∀ i, IsEFunQ (f i)) ∧
    (∀ i, (T : ℚ⟦X⟧) * PowerSeries.derivative (f i) =
      (b i : ℚ⟦X⟧) + ∑ j, (A i j : ℚ⟦X⟧) * f j) ∧
    AlgebraicIndependent ℚ[X] f ∧
    IsAlgebraic ℚ (0 : ℂ) ∧
    Polynomial.aeval (0 : ℂ) T ≠ 0 ∧
    ¬ AlgebraicIndependent ℚ (fun i => evalC (f i) 0) := by
  refine ⟨fun i => ?_, fun i => ?_, algIndep_exp_singleton, isAlgebraic_zero, by simp, ?_⟩
  · fin_cases i
    exact isEFunQ_exp
  · fin_cases i
    simp [PowerSeries.derivative_exp]
  · intro hind
    have htr := hind.transcendental (0 : Fin 1)
    have hval : evalC ((Matrix.vecCons (PowerSeries.exp ℚ) Matrix.vecEmpty) 0) 0 = 1 := by
      simp [evalC_exp]
    rw [hval] at htr
    exact htr isAlgebraic_one

/-- Isolated O3 sharpness control for `T(α) ≠ 0` in `siegel_shidlovskii_alg_indep`: for
`f = ((X - 1) * PowerSeries.exp ℚ)`, `T = X - 1`, `A = X`, `b = 0`, at `α = 1` all remaining
hypotheses including `α ≠ 0` hold while algebraic independence of the values fails. -/
theorem o3_siegel_shidlovskii_needs_T_ne_zero :
    let f : Fin 1 → ℚ⟦X⟧ :=
      Matrix.vecCons (((Polynomial.X - 1 : ℚ[X]) : ℚ⟦X⟧) * PowerSeries.exp ℚ) Matrix.vecEmpty
    let T : ℚ[X] := Polynomial.X - 1
    let A : Matrix (Fin 1) (Fin 1) ℚ[X] := Matrix.of fun _ _ => Polynomial.X
    let b : Fin 1 → ℚ[X] := 0
    (∀ i, IsEFunQ (f i)) ∧
    (∀ i, (T : ℚ⟦X⟧) * PowerSeries.derivative (f i) =
      (b i : ℚ⟦X⟧) + ∑ j, (A i j : ℚ⟦X⟧) * f j) ∧
    AlgebraicIndependent ℚ[X] f ∧
    IsAlgebraic ℚ (1 : ℂ) ∧
    (1 : ℂ) ≠ 0 ∧
    ¬ AlgebraicIndependent ℚ (fun i => evalC (f i) 1) := by
  refine ⟨fun i => ?_, fun i => ?_, ?_, isAlgebraic_one, one_ne_zero, ?_⟩
  · fin_cases i
    exact (isEFunQ_coe _).mul isEFunQ_exp
  · fin_cases i
    change ((Polynomial.X - 1 : ℚ[X]) : ℚ⟦X⟧) *
        PowerSeries.derivative (((Polynomial.X - 1 : ℚ[X]) : ℚ⟦X⟧) * PowerSeries.exp ℚ) =
      ((0 : Fin 1 → ℚ[X]) 0 : ℚ⟦X⟧) +
        ∑ j : Fin 1, (((Matrix.of fun _ _ => Polynomial.X) 0 j : ℚ[X]) : ℚ⟦X⟧) *
          (Matrix.vecCons (((Polynomial.X - 1 : ℚ[X]) : ℚ⟦X⟧) * PowerSeries.exp ℚ)
            Matrix.vecEmpty j)
    simp only [Fin.sum_univ_one, Matrix.of_apply, Pi.zero_apply, Polynomial.coe_zero, zero_add,
      Matrix.vecCons, Fin.cons_zero]
    rw [Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_one,
      powerSeries_derivative_mul, PowerSeries.derivative_exp]
    have hderiv : PowerSeries.derivative (PowerSeries.X - (1 : ℚ⟦X⟧)) = 1 := by simp
    rw [hderiv]
    ring
  · rw [algebraicIndependent_iff]
    let f₀ : Fin 1 → ℚ⟦X⟧ := Matrix.vecCons (PowerSeries.exp ℚ) Matrix.vecEmpty
    let f₁ : Fin 1 → ℚ⟦X⟧ :=
      Matrix.vecCons (((Polynomial.X - 1 : ℚ[X]) : ℚ⟦X⟧) * PowerSeries.exp ℚ) Matrix.vecEmpty
    let φ : MvPolynomial (Fin 1) ℚ[X] →ₐ[ℚ[X]] MvPolynomial (Fin 1) ℚ[X] :=
      MvPolynomial.aeval fun _ : Fin 1 =>
        MvPolynomial.C (Polynomial.X - 1 : ℚ[X]) * MvPolynomial.X 0
    have haeval : ∀ Q : MvPolynomial (Fin 1) ℚ[X],
        MvPolynomial.aeval f₀ (φ Q) = MvPolynomial.aeval f₁ Q := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C a => simp [φ]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i hp =>
        fin_cases i
        change MvPolynomial.aeval f₀ (φ (p * MvPolynomial.X 0)) =
          MvPolynomial.aeval f₁ (p * MvPolynomial.X 0)
        rw [map_mul, map_mul, map_mul, hp]
        simp only [φ, MvPolynomial.aeval_X, map_mul, MvPolynomial.aeval_C, algebraMap_poly_coe,
          f₀, f₁, Matrix.vecCons, Fin.cons_zero]
    have hcoeff : ∀ (Q : MvPolynomial (Fin 1) ℚ[X]) (t : Fin 1 →₀ ℕ),
        (φ Q).coeff t = (Polynomial.X - 1 : ℚ[X]) ^ t 0 * Q.coeff t := by
      intro Q t
      induction Q using MvPolynomial.induction_on' with
      | monomial u a =>
        have hφ_mon : φ (MvPolynomial.monomial u a) =
            MvPolynomial.monomial u ((Polynomial.X - 1 : ℚ[X]) ^ u 0 * a) := by
          have hC : φ (MvPolynomial.C a) = MvPolynomial.C a := by simp [φ]
          rw [MvPolynomial.monomial_eq, map_mul, hC, map_finsuppProd]
          simp only [Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fin.prod_univ_one,
            map_pow, MvPolynomial.aeval_X, φ]
          rw [mul_pow, ← MvPolynomial.C_pow, MvPolynomial.monomial_eq,
            Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fin.prod_univ_one, map_mul]
          ring
        rw [hφ_mon, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
        split_ifs with htu
        · subst htu
          rfl
        · rw [mul_zero]
      | add p q hp hq =>
        simp [map_add, hp, hq, mul_add]
    intro P hP
    have hφ0 : φ P = 0 :=
      (algebraicIndependent_iff.mp algIndep_exp_singleton) (φ P) ((haeval P).trans hP)
    refine MvPolynomial.ext _ _ fun t => ?_
    have ht := congrArg (fun R : MvPolynomial (Fin 1) ℚ[X] => R.coeff t) hφ0
    rw [hcoeff P t, AddMonoidAlgebra.coeff_zero] at ht
    have hX1 : (Polynomial.X - 1 : ℚ[X]) ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : ℚ[X] => p.coeff 0) h0
      norm_num at hc
    rw [AddMonoidAlgebra.coeff_zero]
    exact (mul_eq_zero.mp ht).resolve_left (pow_ne_zero (t 0) hX1)
  · intro hind
    have htr := hind.transcendental (0 : Fin 1)
    have hval : evalC
        ((Matrix.vecCons (((Polynomial.X - 1 : ℚ[X]) : ℚ⟦X⟧) * PowerSeries.exp ℚ)
          Matrix.vecEmpty) 0) 1 = 0 := by
      change evalC (((Polynomial.X - 1 : ℚ[X]) : ℚ⟦X⟧) * PowerSeries.exp ℚ) 1 = 0
      rw [evalC_mul (isEFunQ_coe _) isEFunQ_exp 1, evalC_coe, evalC_exp]
      simp
    rw [hval] at htr
    exact htr isAlgebraic_zero

end PiTower.Staging.W29E1ExpBesselTripleAlgIndep
