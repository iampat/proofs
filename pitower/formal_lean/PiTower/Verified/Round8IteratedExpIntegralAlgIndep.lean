import Mathlib.Algebra.Field.Subfield.Defs
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.NumberTheory.Chebyshev
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PiTower.Verified.Round8EFunAlgebra
import PiTower.Verified.Round8SiegelShidlovskiiAndBessel

/-
# Generalized Exponential-Integral E-Functions of Arbitrary Transcendence Degree

Proves unconditional algebraic independence over `ℚ` of `{iterEin k α : k ≤ m}` for every
`m : ℕ` and every nonzero algebraic `α : ℂ` (with real specialization and `x = 1`), via
Chebyshev LCM E-function bounds (`Mathlib.NumberTheory.Chebyshev`), an algebraic
Ostrowski–Kolchin differential-field tower proof of `iterEinPS_algIndep`, and
`PiTower.Round8SiegelShidlovskiiAndBessel.siegel_shidlovskii_alg_indep`.
-/

noncomputable section

namespace PiTower.Round8IteratedExpIntegralAlgIndep

open scoped Polynomial PowerSeries
open PiTower.Round8EFunAlgebra (evalC IsEFunQ)
open PiTower.Round8SiegelShidlovskiiAndBessel (siegel_shidlovskii_alg_indep)

/- ### Section 1: Public Definitions -/

/-- Formal power series `φ_k(X)` for the `k`-th generalized exponential-integral E-function over `ℚ`:
`iterEinPS 0 = exp(X)` and `iterEinPS (k + 1) = ∑_{n ≥ 1} X^n / (n^(k + 1) * n.factorial)`
(note `φ_1(z) = -Ein(-z) = ∫_0^z (e^t - 1)/t dt`, with all positive series signs). -/
def iterEinPS : ℕ → ℚ⟦X⟧
  | 0 => PowerSeries.exp ℚ
  | k + 1 =>
      PowerSeries.mk fun n =>
        if n = 0 then 0 else 1 / ((n : ℚ) ^ (k + 1) * (n.factorial : ℚ))

/-- Complex evaluation `iterEinC k z = φ_k(z)` of the `k`-th generalized exponential-integral E-function (`φ_1(z) = -Ein(-z)`):
`iterEinC 0 z = exp z` and `iterEinC (k + 1) z = ∑' n, z^(n+1) / ((n+1)^(k+1) * (n+1).factorial)`. -/
def iterEinC : ℕ → ℂ → ℂ
  | 0, z => Complex.exp z
  | k + 1, z =>
      ∑' n : ℕ, z ^ (n + 1) / (((n + 1 : ℕ) : ℂ) ^ (k + 1) * (((n + 1).factorial : ℕ) : ℂ))

/-- Real evaluation `iterEinR k x = φ_k(x)` of the `k`-th generalized exponential-integral E-function (`φ_1(x) = -Ein(-x) = Ei(x) - γ - log x` for `x > 0`):
`iterEinR 0 x = exp x` and `iterEinR (k + 1) x = ∑' n, x^(n+1) / ((n+1)^(k+1) * (n+1).factorial)`. -/
def iterEinR : ℕ → ℝ → ℝ
  | 0, x => Real.exp x
  | k + 1, x =>
      ∑' n : ℕ, x ^ (n + 1) / (((n + 1 : ℕ) : ℝ) ^ (k + 1) * (((n + 1).factorial : ℕ) : ℝ))

/-- Inhomogeneous vector `b` for the linear ODE system `X * y' = b + A * y` of `iterEinPS`:
`b 1 = -1` and `b i = 0` for `i ≠ 1`. -/
def iterEinB (m : ℕ) (i : Fin (m + 1)) : ℚ[X] :=
  if i.1 = 1 then -1 else 0

/-- Companion matrix `A` for the linear ODE system `X * y' = b + A * y` of `iterEinPS`:
`A 0 0 = X`, `A (k + 1) k = 1`, and all other entries `0`. -/
def iterEinA (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ[X] :=
  Matrix.of fun i j =>
    if i.1 = 0 ∧ j.1 = 0 then Polynomial.X
    else if 1 ≤ i.1 ∧ j.1 + 1 = i.1 then 1
    else 0

/- ### Section 2: E-Function Growth, Complex/Real Evaluation, and ODE System -/

private lemma lcmUpto_le_300_pow (n : ℕ) : Nat.lcmUpto n ≤ 300 ^ n := by
  have hpos : (0 : ℝ) < (Nat.lcmUpto n : ℝ) := by exact_mod_cast Nat.lcmUpto_pos n
  have hlog : Real.log (Nat.lcmUpto n : ℝ) ≤ (Real.log 4 + 4) * (n : ℝ) := by
    rw [← Chebyshev.psi_eq_log_lcmUpto n]
    exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)
  have hexp1 : Real.exp 1 ≤ 272 / 100 := le_trans Real.exp_one_lt_d9.le (by norm_num)
  have hexp4 : Real.exp 4 ≤ (272 / 100) ^ 4 := by
    have h4 : (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 := by norm_num
    rw [h4, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le hexp1 4
  have hbase : Real.exp (Real.log 4 + 4) ≤ 300 := by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hpow : (Nat.lcmUpto n : ℝ) ≤ (300 : ℝ) ^ n := by
    rw [← Real.exp_log hpos]
    calc Real.exp (Real.log (Nat.lcmUpto n : ℝ))
        ≤ Real.exp ((Real.log 4 + 4) * (n : ℝ)) := Real.exp_le_exp.mpr hlog
      _ = (Real.exp (Real.log 4 + 4)) ^ n := by rw [mul_comm, Real.exp_nat_mul]
      _ ≤ (300 : ℝ) ^ n := pow_le_pow_left₀ (Real.exp_pos _).le hbase n
  exact_mod_cast hpow

private lemma dvd_lcmUpto_of_mem {j n : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) : j ∣ Nat.lcmUpto n := by
  unfold Nat.lcmUpto
  exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hj1, hjn⟩)

private lemma coeff_iterEinPS_zero (n : ℕ) :
    PowerSeries.coeff n (iterEinPS 0) = 1 / (n.factorial : ℚ) :=
  PowerSeries.coeff_exp n

/-- Every `iterEinPS k` is a strict rational `E`-function in the sense of `IsEFunQ`. -/
theorem isEFunQ_iterEinPS (k : ℕ) : IsEFunQ (iterEinPS k) := by
  refine ⟨300 ^ k, fun n => ?_⟩
  refine ⟨(Nat.lcmUpto n) ^ k, pow_pos (Nat.lcmUpto_pos n) k, ?_, fun j hj => ?_⟩
  · have h1 : (Nat.lcmUpto n) ^ k ≤ (300 ^ n) ^ k := Nat.pow_le_pow_left (lcmUpto_le_300_pow n) k
    have h2 : (300 ^ n) ^ k = (300 ^ k) ^ n := by rw [← pow_mul, ← pow_mul, mul_comm]
    have h3 : (300 ^ k) ^ n ≤ (300 ^ k) ^ (n + 1) :=
      Nat.pow_le_pow_right (pow_pos (by norm_num) k) (Nat.le_succ n)
    exact h1.trans (h2.symm ▸ h3)
  · cases k with
    | zero =>
      refine ⟨1, ?_, by simp⟩
      rw [coeff_iterEinPS_zero, pow_zero, Nat.cast_one, one_mul, Int.cast_one]
      exact mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
    | succ k' =>
      by_cases hj0 : j = 0
      · subst hj0; refine ⟨0, ?_, by simp⟩; simp [iterEinPS]
      · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
        obtain ⟨q, hq⟩ := dvd_lcmUpto_of_mem hj1 hj
        have hq_le : q ≤ Nat.lcmUpto n := by
          calc q = 1 * q := (one_mul q).symm
            _ ≤ j * q := Nat.mul_le_mul_right q hj1
            _ = Nat.lcmUpto n := hq.symm
        refine ⟨((q ^ (k' + 1) : ℕ) : ℤ), ?_, ?_⟩
        · have hj_ne : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hj0
          have hf_ne : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
          have hlcm : (Nat.lcmUpto n : ℚ) = (j : ℚ) * (q : ℚ) := by exact_mod_cast hq
          simp only [iterEinPS, PowerSeries.coeff_mk, hj0, ↓reduceIte]
          push_cast; rw [hlcm, mul_pow]; field_simp [hj_ne, hf_ne]
        · rw [Int.abs_natCast]
          have hq1 : q ^ (k' + 1) ≤ (Nat.lcmUpto n) ^ (k' + 1) := Nat.pow_le_pow_left hq_le _
          have hq2 : (Nat.lcmUpto n) ^ (k' + 1) ≤ (300 ^ n) ^ (k' + 1) :=
            Nat.pow_le_pow_left (lcmUpto_le_300_pow n) _
          have hq3 : (300 ^ n) ^ (k' + 1) ≤ (300 ^ (k' + 1)) ^ (n + 1) := by
            rw [← pow_mul, ← pow_mul, mul_comm n (k' + 1)]
            exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (Nat.le_succ n))
          exact_mod_cast hq1.trans (hq2.trans hq3)

/-- Evaluating `iterEinPS k` at `z : ℂ` via `evalC` coincides with `iterEinC k z`. -/
theorem evalC_iterEinPS (k : ℕ) (z : ℂ) : evalC (iterEinPS k) z = iterEinC k z := by
  cases k with
  | zero =>
    unfold evalC
    rw [iterEinC, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    refine tsum_congr fun n => ?_
    rw [coeff_iterEinPS_zero]; push_cast; ring
  | succ k' =>
    unfold evalC
    rw [((isEFunQ_iterEinPS (k' + 1)).summable z).of_norm.tsum_eq_zero_add]
    simp only [iterEinPS, PowerSeries.coeff_mk, ↓reduceIte, Rat.cast_zero, zero_mul, zero_add,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, iterEinC]
    refine tsum_congr fun n => ?_
    push_cast; ring

/-- The complex iterated exponential integral restricts to the real one on `ℝ ⊆ ℂ`. -/
theorem iterEinC_ofReal (k : ℕ) (x : ℝ) : iterEinC k (x : ℂ) = (iterEinR k x : ℂ) := by
  cases k with
  | zero => simp [iterEinC, iterEinR, Complex.ofReal_exp]
  | succ k' =>
    simp only [iterEinC, iterEinR, Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    push_cast; rfl

private lemma derivative_iterEinPS_zero : PowerSeries.derivative (iterEinPS 0) = iterEinPS 0 := by
  simpa [iterEinPS] using PowerSeries.derivative_exp ℚ

private lemma X_mul_derivative_iterEinPS_one :
    (PowerSeries.X : ℚ⟦X⟧) * PowerSeries.derivative (iterEinPS 1) = iterEinPS 0 - 1 := by
  ext n
  cases n with
  | zero => simp [iterEinPS, PowerSeries.coeff_zero_X_mul]
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, map_sub, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero m), sub_zero, coeff_iterEinPS_zero]
    simp only [iterEinPS, PowerSeries.coeff_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, Nat.factorial_succ]
    have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
    have hmf : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    push_cast; field_simp [hm1, hmf]

private lemma X_mul_derivative_iterEinPS_succ_succ (k : ℕ) :
    (PowerSeries.X : ℚ⟦X⟧) * PowerSeries.derivative (iterEinPS (k + 2)) = iterEinPS (k + 1) := by
  ext n
  cases n with
  | zero => simp [iterEinPS, PowerSeries.coeff_zero_X_mul]
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    simp only [iterEinPS, PowerSeries.coeff_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte]
    have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
    have hmf : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [Nat.factorial_succ, pow_succ' _ (k + 1)]
    push_cast; field_simp [hm1, hmf]

private lemma iterEinB_coe (m : ℕ) (i : Fin (m + 1)) :
    (iterEinB m i : ℚ⟦X⟧) = if i.1 = 1 then -1 else 0 := by
  dsimp only [iterEinB]; split_ifs <;> simp

private lemma iterEinA_coe (m : ℕ) (i j : Fin (m + 1)) :
    (iterEinA m i j : ℚ⟦X⟧) =
      if i.1 = 0 ∧ j.1 = 0 then (PowerSeries.X : ℚ⟦X⟧)
      else if 1 ≤ i.1 ∧ j.1 + 1 = i.1 then 1
      else 0 := by
  dsimp only [iterEinA, Matrix.of_apply]
  split_ifs <;> simp [Polynomial.coe_X]

/-- The tuple `i ↦ iterEinPS i.1` (`Fin (m + 1)`) solves the linear ODE system
`X * f' = iterEinB m + iterEinA m * f`. -/
theorem iterEinPS_ode (m : ℕ) (i : Fin (m + 1)) :
    ((Polynomial.X : ℚ[X]) : ℚ⟦X⟧) * PowerSeries.derivative (iterEinPS i.1) =
      (iterEinB m i : ℚ⟦X⟧) + ∑ j : Fin (m + 1), (iterEinA m i j : ℚ⟦X⟧) * iterEinPS j.1 := by
  rcases i with ⟨_ | _ | k, hi⟩
  · let j₀ : Fin (m + 1) := ⟨0, Nat.succ_pos m⟩
    have hsum : ∑ j : Fin (m + 1), (iterEinA m ⟨0, hi⟩ j : ℚ⟦X⟧) * iterEinPS j.1 =
        ((Polynomial.X : ℚ[X]) : ℚ⟦X⟧) * iterEinPS 0 := by
      rw [Finset.sum_eq_single j₀]
      · rw [iterEinA_coe, ite_eq_left ⟨rfl, rfl⟩, Polynomial.coe_X]
      · intro j _ hne
        have hj0 : ¬ ((0 : ℕ) = 0 ∧ j.1 = 0) := fun h => hne (Fin.ext h.2)
        have h1 : ¬ (1 ≤ (0 : ℕ) ∧ j.1 + 1 = 0) := by omega
        rw [iterEinA_coe, ite_eq_right hj0, ite_eq_right h1, zero_mul]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    rw [iterEinB_coe, ite_eq_right (by omega : (0 : ℕ) ≠ 1), zero_add, hsum,
      derivative_iterEinPS_zero]
  · let j₀ : Fin (m + 1) := ⟨0, Nat.succ_pos m⟩
    have hsum : ∑ j : Fin (m + 1), (iterEinA m ⟨1, hi⟩ j : ℚ⟦X⟧) * iterEinPS j.1 = iterEinPS 0 := by
      rw [Finset.sum_eq_single j₀]
      · rw [iterEinA_coe, ite_eq_right (by simp), ite_eq_left (by simp [j₀]), one_mul]
      · intro j _ hne
        have h1 : ¬ (1 ≤ (1 : ℕ) ∧ j.1 + 1 = 1) := fun h => hne (Fin.ext (by dsimp [j₀]; omega))
        rw [iterEinA_coe, ite_eq_right (by simp), ite_eq_right h1, zero_mul]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    rw [iterEinB_coe, ite_eq_left rfl, Polynomial.coe_X, X_mul_derivative_iterEinPS_one, hsum]
    ring
  · let jk : Fin (m + 1) := ⟨k + 1, by omega⟩
    have hsum : ∑ j : Fin (m + 1), (iterEinA m ⟨k + 2, hi⟩ j : ℚ⟦X⟧) * iterEinPS j.1 =
        iterEinPS (k + 1) := by
      rw [Finset.sum_eq_single jk]
      · rw [iterEinA_coe, ite_eq_right (by simp), ite_eq_left (by simp [jk]), one_mul]
      · intro j _ hne
        have hjk : ¬ (1 ≤ k + 2 ∧ j.1 + 1 = k + 2) := fun h => hne (Fin.ext (by dsimp [jk]; omega))
        rw [iterEinA_coe, ite_eq_right (by simp), ite_eq_right hjk, zero_mul]
      · intro h; exact absurd (Finset.mem_univ jk) h
    rw [iterEinB_coe, ite_eq_right (by omega : k + 2 ≠ 1), zero_add, Polynomial.coe_X,
      X_mul_derivative_iterEinPS_succ_succ, hsum]

/- ### Section 3: Differential Algebra Engine in `Frac(ℚ⟦X⟧)` -/

private abbrev PSFrac := FractionRing ℚ⟦X⟧

private def psDerivHom : ℚ⟦X⟧ →+ ℚ⟦X⟧ where
  toFun := PowerSeries.derivative
  map_zero' := map_zero _
  map_add' := map_add _

private lemma psDeriv_mul (a b : ℚ⟦X⟧) :
    psDerivHom (a * b) = psDerivHom a * b + a * psDerivHom b := by
  dsimp [psDerivHom]; rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_comm]; ring

private def fracDerivAux (a : ℚ⟦X⟧) (b : nonZeroDivisors ℚ⟦X⟧) : PSFrac :=
  (algebraMap ℚ⟦X⟧ PSFrac (psDerivHom a) * algebraMap ℚ⟦X⟧ PSFrac (b : ℚ⟦X⟧) -
    algebraMap ℚ⟦X⟧ PSFrac a * algebraMap ℚ⟦X⟧ PSFrac (psDerivHom (b : ℚ⟦X⟧))) /
    (algebraMap ℚ⟦X⟧ PSFrac (b : ℚ⟦X⟧)) ^ 2

private lemma fracDerivAux_wellDef {a c : ℚ⟦X⟧} {b e : nonZeroDivisors ℚ⟦X⟧}
    (h : Localization.r (nonZeroDivisors ℚ⟦X⟧) (a, b) (c, e)) :
    fracDerivAux a b = fracDerivAux c e := by
  rw [Localization.r_iff_exists] at h; obtain ⟨u, hu⟩ := h
  have h1 : a * (e : ℚ⟦X⟧) = c * (b : ℚ⟦X⟧) :=
    mul_left_cancel₀ (mem_nonZeroDivisors_iff_ne_zero.mp u.2) (by dsimp at hu; linear_combination hu)
  have hd1 := congrArg psDerivHom h1; rw [psDeriv_mul, psDeriv_mul] at hd1
  have hd2 := congrArg (algebraMap ℚ⟦X⟧ PSFrac) hd1
  have h2 := congrArg (algebraMap ℚ⟦X⟧ PSFrac) h1
  simp only [map_add, map_mul] at hd2 h2
  have hb0 : algebraMap ℚ⟦X⟧ PSFrac (b : ℚ⟦X⟧) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
  have he0 : algebraMap ℚ⟦X⟧ PSFrac (e : ℚ⟦X⟧) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors e.2
  dsimp [fracDerivAux]
  rw [div_eq_div_iff (pow_ne_zero 2 hb0) (pow_ne_zero 2 he0)]
  linear_combination
    (algebraMap ℚ⟦X⟧ PSFrac (b : ℚ⟦X⟧) * algebraMap ℚ⟦X⟧ PSFrac (e : ℚ⟦X⟧)) * hd2 -
    (algebraMap ℚ⟦X⟧ PSFrac (psDerivHom (b : ℚ⟦X⟧)) * algebraMap ℚ⟦X⟧ PSFrac (e : ℚ⟦X⟧) +
     algebraMap ℚ⟦X⟧ PSFrac (b : ℚ⟦X⟧) * algebraMap ℚ⟦X⟧ PSFrac (psDerivHom (e : ℚ⟦X⟧))) * h2

private def fracD_fun (x : PSFrac) : PSFrac :=
  Localization.liftOn x fracDerivAux (fun h => fracDerivAux_wellDef h)

private lemma fracD_mk (a : ℚ⟦X⟧) (b : nonZeroDivisors ℚ⟦X⟧) :
    fracD_fun (Localization.mk a b) = fracDerivAux a b :=
  Localization.liftOn_mk _ _ _ _

private lemma fracD_add_aux (x y : PSFrac) : fracD_fun (x + y) = fracD_fun x + fracD_fun y := by
  induction x using Localization.induction_on with
  | H p =>
    induction y using Localization.induction_on with
    | H q =>
      rcases p with ⟨a, b⟩; rcases q with ⟨c, e⟩
      rw [Localization.add_mk, fracD_mk, fracD_mk, fracD_mk]
      dsimp [fracDerivAux]; simp only [map_add, map_mul, psDeriv_mul]
      have hb0 : algebraMap ℚ⟦X⟧ PSFrac (b : ℚ⟦X⟧) ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
      have he0 : algebraMap ℚ⟦X⟧ PSFrac (e : ℚ⟦X⟧) ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors e.2
      rw [div_add_div _ _ (pow_ne_zero 2 hb0) (pow_ne_zero 2 he0),
        div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero hb0 he0))
          (mul_ne_zero (pow_ne_zero 2 hb0) (pow_ne_zero 2 he0))]
      ring

private def fracD : PSFrac →+ PSFrac where
  toFun := fracD_fun
  map_zero' := by rw [← Localization.mk_zero 1, fracD_mk]; simp [fracDerivAux]
  map_add' := fracD_add_aux

private lemma fracD_algebraMap (f : ℚ⟦X⟧) :
    fracD (algebraMap ℚ⟦X⟧ PSFrac f) = algebraMap ℚ⟦X⟧ PSFrac (PowerSeries.derivative f) := by
  change fracD_fun (algebraMap ℚ⟦X⟧ PSFrac f) = _
  rw [← Localization.mk_one_eq_algebraMap, fracD_mk]
  dsimp [fracDerivAux, psDerivHom]; simp

private lemma fracD_mul (x y : PSFrac) : fracD (x * y) = fracD x * y + x * fracD y := by
  change fracD_fun (x * y) = fracD_fun x * y + x * fracD_fun y
  induction x using Localization.induction_on with
  | H p =>
    induction y using Localization.induction_on with
    | H q =>
      rcases p with ⟨a, b⟩; rcases q with ⟨c, e⟩
      rw [Localization.mk_mul, fracD_mk, fracD_mk, fracD_mk, Localization.mk_eq_mk']
      change fracDerivAux (a * c) (b * e) =
        fracDerivAux a b * IsLocalization.mk' PSFrac c e +
          IsLocalization.mk' PSFrac a b * fracDerivAux c e
      rw [IsFractionRing.mk'_eq_div, IsFractionRing.mk'_eq_div]
      dsimp [fracDerivAux]; simp only [map_add, map_mul, psDeriv_mul]
      have hb0 : algebraMap ℚ⟦X⟧ PSFrac (b : ℚ⟦X⟧) ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
      have he0 : algebraMap ℚ⟦X⟧ PSFrac (e : ℚ⟦X⟧) ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors e.2
      field_simp; ring

private lemma fracD_div (x y : PSFrac) :
    fracD (x / y) = (fracD x * y - x * fracD y) / y ^ 2 := by
  by_cases hy : y = 0
  · subst hy; simp
  · have h := congrArg fracD (div_mul_cancel₀ x hy); rw [fracD_mul] at h
    have hmul := congrArg (· * y) h
    rw [add_mul, mul_assoc (x / y), mul_comm (fracD y) y, ← mul_assoc (x / y),
      div_mul_cancel₀ x hy] at hmul
    rw [eq_div_iff (pow_ne_zero 2 hy)]; linear_combination hmul

private lemma fracD_rat (q : ℚ) : fracD (algebraMap ℚ PSFrac q) = 0 := by
  have h1 : algebraMap ℚ PSFrac q = algebraMap ℚ⟦X⟧ PSFrac (PowerSeries.C q) := by
    change algebraMap ℚ PSFrac q = algebraMap ℚ⟦X⟧ PSFrac (algebraMap ℚ ℚ⟦X⟧ q)
    rw [← IsScalarTower.algebraMap_apply ℚ ℚ⟦X⟧ PSFrac]
  rw [h1, fracD_algebraMap, PowerSeries.derivative_C, map_zero]

private def adjoinOne (K : Subfield PSFrac) (u : PSFrac) : Subfield PSFrac where
  carrier := { x : PSFrac | ∃ P Q : K[X], Polynomial.aeval u Q ≠ 0 ∧
    x = Polynomial.aeval u P / Polynomial.aeval u Q }
  mul_mem' := by
    rintro _ _ ⟨P₁, Q₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hQ₂, rfl⟩
    exact ⟨P₁ * P₂, Q₁ * Q₂, by rw [map_mul]; exact mul_ne_zero hQ₁ hQ₂,
      by rw [map_mul, map_mul, div_mul_div_comm]⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨P₁, Q₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hQ₂, rfl⟩
    refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, by rw [map_mul]; exact mul_ne_zero hQ₁ hQ₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hQ₁ hQ₂]; ring
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  neg_mem' := by rintro _ ⟨P, Q, hQ, rfl⟩; exact ⟨-P, Q, hQ, by rw [map_neg, neg_div]⟩
  inv_mem' := by
    rintro _ ⟨P, Q, _hQ, rfl⟩
    by_cases hP : Polynomial.aeval u P = 0
    · refine ⟨0, 1, by simp, ?_⟩; simp [hP]
    · exact ⟨Q, P, hP, by rw [inv_div]⟩

private lemma sub_adjoinOne (K : Subfield PSFrac) (u : PSFrac) : K ≤ adjoinOne K u := by
  intro x hx
  refine ⟨Polynomial.C ⟨x, hx⟩, 1, by simp, ?_⟩
  rw [Polynomial.aeval_C, map_one, div_one]; rfl

private lemma mem_adjoinOne_self (K : Subfield PSFrac) (u : PSFrac) : u ∈ adjoinOne K u :=
  ⟨Polynomial.X, 1, by simp, by simp⟩

private def dSub (K : Subfield PSFrac) (hK : ∀ x ∈ K, fracD x ∈ K) : K →+ K where
  toFun a := ⟨fracD a.1, hK a.1 a.2⟩
  map_zero' := Subtype.ext (map_zero fracD)
  map_add' a b := Subtype.ext (map_add fracD a.1 b.1)

private def mapCoeffD {K : Type*} [CommRing K] (d : K →+ K) (P : K[X]) : K[X] :=
  ∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.C (d (P.coeff i)) * Polynomial.X ^ i

private lemma coeff_mapCoeffD {K : Type*} [CommRing K] (d : K →+ K) (P : K[X]) (j : ℕ) :
    (mapCoeffD d P).coeff j = d (P.coeff j) := by
  rw [mapCoeffD, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [not_lt] at h; rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le h), map_zero]

private def polyD {K : Type*} [CommRing K] (d : K →+ K) (u' : K[X]) (P : K[X]) : K[X] :=
  mapCoeffD d P + Polynomial.derivative P * u'

private lemma coeff_polyD {K : Type*} [CommRing K] (d : K →+ K) (u' P : K[X]) (j : ℕ) :
    (polyD d u' P).coeff j = d (P.coeff j) + (Polynomial.derivative P * u').coeff j := by
  rw [polyD, Polynomial.coeff_add, coeff_mapCoeffD]

private lemma polyD_add {K : Type*} [CommRing K] (d : K →+ K) (u' P Q : K[X]) :
    polyD d u' (P + Q) = polyD d u' P + polyD d u' Q := by
  rw [AddMonoidAlgebra.ext_iff, Finsupp.ext_iff]; intro j; simp [polyD, coeff_mapCoeffD, add_mul]; ring

private lemma polyD_mul {K : Type*} [CommRing K] (d : K →+ K)
    (hleib : ∀ a b : K, d (a * b) = d a * b + a * d b) (u' P Q : K[X]) :
    polyD d u' (P * Q) = polyD d u' P * Q + P * polyD d u' Q := by
  have hmap : mapCoeffD d (P * Q) = mapCoeffD d P * Q + P * mapCoeffD d Q := by
    rw [AddMonoidAlgebra.ext_iff, Finsupp.ext_iff]; intro j
    simp only [coeff_mapCoeffD, Polynomial.coeff_add, Polynomial.coeff_mul, map_sum, hleib,
      Finset.sum_add_distrib]
  dsimp [polyD]; rw [hmap, Polynomial.derivative_mul]; ring

private lemma polyD_C {K : Type*} [CommRing K] (d : K →+ K) (u' : K[X]) (a : K) :
    polyD d u' (Polynomial.C a) = Polynomial.C (d a) := by
  have hmap : mapCoeffD d (Polynomial.C a) = Polynomial.C (d a) := by
    rw [AddMonoidAlgebra.ext_iff, Finsupp.ext_iff]; intro j
    rw [coeff_mapCoeffD, Polynomial.coeff_C, Polynomial.coeff_C]; split_ifs <;> simp
  dsimp [polyD]; rw [hmap, Polynomial.derivative_C, zero_mul, add_zero]

private lemma polyD_X {K : Type*} [CommRing K] (d : K →+ K) (hd1 : d 1 = 0) (u' : K[X]) :
    polyD d u' Polynomial.X = u' := by
  have hmap : mapCoeffD d Polynomial.X = 0 := by
    rw [AddMonoidAlgebra.ext_iff, Finsupp.ext_iff]; intro j
    rw [coeff_mapCoeffD, Polynomial.coeff_X, Polynomial.coeff_zero]; split_ifs <;> simp [hd1]
  dsimp [polyD]; rw [hmap, Polynomial.derivative_X, one_mul, zero_add]

private lemma apply_aeval_polyD (K : Subfield PSFrac) (hK : ∀ x ∈ K, fracD x ∈ K)
    (u : PSFrac) (u' : K[X]) (hu : fracD u = Polynomial.aeval u u') (P : K[X]) :
    fracD (Polynomial.aeval u P) = Polynomial.aeval u (polyD (dSub K hK) u' P) := by
  have hleibK : ∀ a b : K, dSub K hK (a * b) = dSub K hK a * b + a * dSub K hK b :=
    fun a b => Subtype.ext (fracD_mul a.1 b.1)
  have hd1 : dSub K hK 1 = 0 := Subtype.ext (by change fracD 1 = 0; simpa using fracD_rat 1)
  induction P using Polynomial.induction_on with
  | C a => rw [polyD_C, Polynomial.aeval_C, Polynomial.aeval_C]; rfl
  | add p q hp hq => rw [map_add, map_add, polyD_add, map_add, hp, hq]
  | monomial n a ih =>
    rw [show Polynomial.C a * Polynomial.X ^ (n + 1) =
        (Polynomial.C a * Polynomial.X ^ n) * Polynomial.X by ring,
      map_mul, fracD_mul, ih,
      polyD_mul _ hleibK u' (Polynomial.C a * Polynomial.X ^ n) Polynomial.X,
      polyD_X _ hd1, map_add, map_mul, map_mul, Polynomial.aeval_X, hu]
    simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]

private lemma adjoinOne_closed_D (K : Subfield PSFrac) (hK : ∀ x ∈ K, fracD x ∈ K)
    (u : PSFrac) (u' : K[X]) (hu : fracD u = Polynomial.aeval u u') :
    ∀ x ∈ adjoinOne K u, fracD x ∈ adjoinOne K u := by
  rintro _ ⟨P, Q, hQu, rfl⟩
  rw [fracD_div, apply_aeval_polyD K hK u u' hu P, apply_aeval_polyD K hK u u' hu Q]
  exact ⟨polyD (dSub K hK) u' P * Q - P * polyD (dSub K hK) u' Q, Q ^ 2,
    by rw [map_pow]; exact pow_ne_zero 2 hQu, by rw [map_sub, map_mul, map_mul, map_pow]⟩

private lemma monic_normalize {K : Type*} [Field K] {Q : K[X]} (hQ : Q ≠ 0) :
    (Polynomial.C Q.leadingCoeff⁻¹ * Q).Monic ∧
      (Polynomial.C Q.leadingCoeff⁻¹ * Q).natDegree = Q.natDegree := by
  have hlc : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
  refine ⟨?_, Polynomial.natDegree_C_mul (inv_ne_zero hlc)⟩
  rw [Polynomial.Monic.def, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    inv_mul_cancel₀ hlc]

private lemma transcendental_of_no_monic_annihilator {K : Subfield PSFrac} {u : PSFrac}
    (hno : ∀ Q : K[X], Q.Monic → 0 < Q.natDegree → Polynomial.aeval u Q = 0 →
      (∀ R : K[X], (R = 0 ∨ R.natDegree < Q.natDegree) → Polynomial.aeval u R = 0 → R = 0) →
      False) :
    ∀ A : K[X], Polynomial.aeval u A = 0 → A = 0 := by
  classical
  intro A hA; by_contra hAne
  have hex : ∃ d : ℕ, ∃ P : K[X], P ≠ 0 ∧ P.natDegree = d ∧ Polynomial.aeval u P = 0 :=
    ⟨A.natDegree, A, hAne, rfl, hA⟩
  obtain ⟨P, hPne, hPdeg, hPu⟩ := Nat.find_spec hex
  let Q : K[X] := Polynomial.C P.leadingCoeff⁻¹ * P
  obtain ⟨hQmon, hQdeg⟩ := monic_normalize hPne
  have hQu : Polynomial.aeval u Q = 0 := by simp [Q, hPu]
  have hpos : 0 < Q.natDegree := by
    by_contra hle
    have hQ1 : Q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hQmon (Nat.eq_zero_of_not_pos hle)
    rw [hQ1, map_one] at hQu; exact one_ne_zero hQu
  refine hno Q hQmon hpos hQu (fun R hR hRu => ?_)
  by_contra hRne
  rcases hR with rfl | hlt
  · exact hRne rfl
  · rw [hQdeg, hPdeg] at hlt; exact Nat.find_min hex hlt ⟨R, hRne, rfl, hRu⟩

private lemma exists_min_monic_rep {K : Subfield PSFrac} {u : PSFrac}
    (htr : ∀ A : K[X], Polynomial.aeval u A = 0 → A = 0)
    {f : PSFrac} (hf : f ∈ adjoinOne K u) :
    ∃ P Q : K[X], Q.Monic ∧ f = Polynomial.aeval u P / Polynomial.aeval u Q ∧
      ∀ S R : K[X], P * R = S * Q → (R = 0 ∨ R.natDegree < Q.natDegree) → R = 0 := by
  classical
  rcases hf with ⟨P₀, Q₀, hQ₀u, hf₀⟩
  have hQ₀ne : Q₀ ≠ 0 := fun h => hQ₀u (by simp [h])
  have hex : ∃ d : ℕ, ∃ P Q : K[X], Q ≠ 0 ∧ Q.natDegree = d ∧
      f = Polynomial.aeval u P / Polynomial.aeval u Q := ⟨Q₀.natDegree, P₀, Q₀, hQ₀ne, rfl, hf₀⟩
  obtain ⟨P₁, Q₁, hQ₁ne, hQ₁deg, hf₁⟩ := Nat.find_spec hex
  let c : K := Q₁.leadingCoeff⁻¹
  let P : K[X] := Polynomial.C c * P₁
  let Q : K[X] := Polynomial.C c * Q₁
  obtain ⟨hQmon, hQdeg⟩ := monic_normalize hQ₁ne
  have hc0 : (Polynomial.aeval u (Polynomial.C c) : PSFrac) ≠ 0 := fun h0 =>
    Polynomial.C_ne_zero.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQ₁ne)) (htr _ h0)
  have hfPQ : f = Polynomial.aeval u P / Polynomial.aeval u Q := by
    dsimp [P, Q]; rw [map_mul, map_mul, mul_div_mul_left _ _ hc0, ← hf₁]
  refine ⟨P, Q, hQmon, hfPQ, fun S R hPR hR => ?_⟩
  by_contra hRne
  rcases hR with rfl | hlt
  · exact hRne rfl
  · have hQu : Polynomial.aeval u Q ≠ 0 := fun h => hQmon.ne_zero (htr Q h)
    have hRu : Polynomial.aeval u R ≠ 0 := fun h => hRne (htr R h)
    have heval : Polynomial.aeval u P * Polynomial.aeval u R =
        Polynomial.aeval u S * Polynomial.aeval u Q := by rw [← map_mul, ← map_mul, hPR]
    rw [hQdeg, hQ₁deg] at hlt
    exact Nat.find_min hex hlt ⟨S, R, hRne, rfl, by rw [hfPQ, div_eq_div_iff hQu hRu]; exact heval⟩

private lemma poly_deriv_eq_of_frac_deriv (K : Subfield PSFrac) (hK : ∀ x ∈ K, fracD x ∈ K)
    {u : PSFrac} (htr : ∀ A : K[X], Polynomial.aeval u A = 0 → A = 0)
    (u' : K[X]) (hu : fracD u = Polynomial.aeval u u')
    {P Q H : K[X]} (hQ : Q ≠ 0)
    (hf : fracD (Polynomial.aeval u P / Polynomial.aeval u Q) = Polynomial.aeval u H) :
    polyD (dSub K hK) u' P * Q - P * polyD (dSub K hK) u' Q = H * Q ^ 2 := by
  have hQu : Polynomial.aeval u Q ≠ 0 := fun h => hQ (htr Q h)
  rw [fracD_div, apply_aeval_polyD K hK u u' hu P, apply_aeval_polyD K hK u u' hu Q,
    div_eq_iff (pow_ne_zero 2 hQu)] at hf
  rw [← map_pow, ← map_mul, ← map_mul, ← map_mul, ← map_sub, ← sub_eq_zero, ← map_sub] at hf
  exact sub_eq_zero.mp (htr _ hf)

/- ### Section 4: Rational Function Base `KX = ℚ(X)` -/

private def ratFun : ℚ[X] →+* PSFrac where
  toFun p := algebraMap ℚ⟦X⟧ PSFrac (p : ℚ⟦X⟧)
  map_one' := by simp
  map_mul' p q := by simp
  map_zero' := by simp
  map_add' p q := by simp

private lemma coe_rat_poly_inj : Function.Injective (fun p : ℚ[X] => (p : ℚ⟦X⟧)) := by
  intro p q hpq; rw [AddMonoidAlgebra.ext_iff, Finsupp.ext_iff]; intro n
  simpa [Polynomial.coeff_coe] using congrArg (PowerSeries.coeff n) hpq

private lemma ratFun_inj : Function.Injective ratFun :=
  (IsFractionRing.injective ℚ⟦X⟧ PSFrac).comp coe_rat_poly_inj

private lemma ratFun_ne_zero {p : ℚ[X]} (hp : p ≠ 0) : ratFun p ≠ 0 :=
  fun h0 => hp (ratFun_inj (by rw [h0, map_zero]))

private lemma ratFun_C (q : ℚ) : ratFun (Polynomial.C q) = algebraMap ℚ PSFrac q := by
  dsimp [ratFun]; rw [Polynomial.coe_C]
  change algebraMap ℚ⟦X⟧ PSFrac (algebraMap ℚ ℚ⟦X⟧ q) = algebraMap ℚ PSFrac q
  rw [← IsScalarTower.algebraMap_apply ℚ ℚ⟦X⟧ PSFrac]

private def XL : PSFrac := ratFun Polynomial.X

private lemma XL_ne_zero : XL ≠ 0 := ratFun_ne_zero Polynomial.X_ne_zero

private lemma fracD_ratFun (p : ℚ[X]) : fracD (ratFun p) = ratFun (Polynomial.derivative p) := by
  dsimp [ratFun]; rw [fracD_algebraMap]; congr 1; ext n
  simp [Polynomial.coeff_coe, PowerSeries.coeff_derivative, Polynomial.coeff_derivative]

private noncomputable def KX : Subfield PSFrac where
  carrier := { x : PSFrac | ∃ a b : ℚ[X], b ≠ 0 ∧ x = ratFun a / ratFun b }
  mul_mem' := by
    rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
    exact ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, by rw [map_mul, map_mul, div_mul_div_comm]⟩
  one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
    refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_mul,
      div_add_div _ _ (ratFun_ne_zero hb₁) (ratFun_ne_zero hb₂)]
    ring
  zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
  neg_mem' := by rintro _ ⟨a, b, hb, rfl⟩; exact ⟨-a, b, hb, by rw [map_neg, neg_div]⟩
  inv_mem' := by
    rintro _ ⟨a, b, _hb, rfl⟩
    by_cases ha : a = 0
    · refine ⟨0, 1, one_ne_zero, ?_⟩; simp [ha]
    · exact ⟨b, a, ha, by rw [inv_div]⟩

private lemma rat_mem_KX (q : ℚ) : algebraMap ℚ PSFrac q ∈ KX :=
  ⟨Polynomial.C q, 1, one_ne_zero, by simp [ratFun_C]⟩

private lemma XL_mem_KX : XL ∈ KX := ⟨Polynomial.X, 1, one_ne_zero, by simp [XL]⟩

private lemma ratPoly_mem_KX (p : ℚ[X]) : ratFun p ∈ KX := ⟨p, 1, one_ne_zero, by simp⟩

private lemma KX_closed_D : ∀ x ∈ KX, fracD x ∈ KX := by
  rintro _ ⟨a, b, hb, rfl⟩
  rw [fracD_div, fracD_ratFun, fracD_ratFun]
  exact ⟨Polynomial.derivative a * b - a * Polynomial.derivative b, b ^ 2, pow_ne_zero 2 hb,
    by rw [map_sub, map_mul, map_mul, map_pow]⟩

private lemma exists_min_ratFrac {r : PSFrac} (hr : r ∈ KX) :
    ∃ a b : ℚ[X], b.Monic ∧ r = ratFun a / ratFun b ∧
      ∀ S R : ℚ[X], a * R = S * b → (R = 0 ∨ R.natDegree < b.natDegree) → R = 0 := by
  classical
  rcases hr with ⟨a₀, b₀, hb₀, hr₀⟩
  have hex : ∃ d : ℕ, ∃ a b : ℚ[X], b ≠ 0 ∧ b.natDegree = d ∧ r = ratFun a / ratFun b :=
    ⟨b₀.natDegree, a₀, b₀, hb₀, rfl, hr₀⟩
  obtain ⟨a₁, b₁, hb₁, hb₁deg, hr₁⟩ := Nat.find_spec hex
  let c : ℚ := b₁.leadingCoeff⁻¹
  let a : ℚ[X] := Polynomial.C c * a₁
  let b : ℚ[X] := Polynomial.C c * b₁
  obtain ⟨hb_mon, hb_deg⟩ := monic_normalize hb₁
  have hc0 : ratFun (Polynomial.C c) ≠ 0 :=
    ratFun_ne_zero (Polynomial.C_ne_zero.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hb₁)))
  have hr_ab : r = ratFun a / ratFun b := by
    dsimp [a, b]; rw [map_mul, map_mul, mul_div_mul_left _ _ hc0, ← hr₁]
  refine ⟨a, b, hb_mon, hr_ab, fun S R hRS hR => ?_⟩
  by_contra hRne
  rcases hR with rfl | hlt
  · exact hRne rfl
  · have hb_ne : ratFun b ≠ 0 := ratFun_ne_zero hb_mon.ne_zero
    have hR_ne : ratFun R ≠ 0 := ratFun_ne_zero hRne
    have hmul : ratFun a * ratFun R = ratFun S * ratFun b := by rw [← map_mul, ← map_mul, hRS]
    rw [hb_deg, hb₁deg] at hlt
    exact Nat.find_min hex hlt ⟨S, R, hRne, rfl, by rw [hr_ab, div_eq_div_iff hb_ne hR_ne]; exact hmul⟩

private lemma ratFrac_deriv_eq_rat_mul (q : ℚ) {r : PSFrac} (hr : r ∈ KX) (hr0 : r ≠ 0)
    (hdr : fracD r = algebraMap ℚ PSFrac q * r) : q = 0 := by
  rcases hr with ⟨a, b, hb0, rfl⟩
  have ha0 : a ≠ 0 := fun h => hr0 (by simp [h])
  rw [fracD_div, fracD_ratFun, fracD_ratFun, ← ratFun_C q,
    div_eq_iff (pow_ne_zero 2 (ratFun_ne_zero hb0))] at hdr
  have h1 : Polynomial.derivative a * b - a * Polynomial.derivative b = Polynomial.C q * a * b := by
    apply ratFun_inj; simp only [map_sub, map_mul]; rw [hdr]; field_simp [ratFun_ne_zero hb0]
  by_contra hq0
  have hLHS : (Polynomial.derivative a * b - a * Polynomial.derivative b).natDegree <
      a.natDegree + b.natDegree := by
    rcases Nat.eq_zero_or_pos a.natDegree with ha_d | ha_p <;>
      rcases Nat.eq_zero_or_pos b.natDegree with hb_d | hb_p
    · exfalso
      have haC := Polynomial.eq_C_of_natDegree_eq_zero ha_d
      have hbC := Polynomial.eq_C_of_natDegree_eq_zero hb_d
      rw [haC, hbC, Polynomial.derivative_C, Polynomial.derivative_C, zero_mul, mul_zero,
        sub_zero] at h1
      have hC0 : Polynomial.C (q * a.coeff 0 * b.coeff 0) = 0 := by simpa [map_mul] using h1.symm
      rw [Polynomial.C_eq_zero] at hC0
      rcases mul_eq_zero.mp hC0 with hqa | hb_c
      · rcases mul_eq_zero.mp hqa with hq' | ha_c
        · exact hq0 hq'
        · exact ha0 (by rw [haC, ha_c, map_zero])
      · exact hb0 (by rw [hbC, hb_c, map_zero])
    · rw [ha_d, zero_add, Polynomial.eq_C_of_natDegree_eq_zero ha_d, Polynomial.derivative_C,
        zero_mul, zero_sub, Polynomial.natDegree_neg]
      have hdm := Polynomial.natDegree_mul_le (p := Polynomial.C (a.coeff 0)) (q := Polynomial.derivative b)
      have hdl := Polynomial.natDegree_derivative_lt hb_p.ne'
      simp only [Polynomial.natDegree_C, zero_add] at hdm; omega
    · rw [hb_d, add_zero, Polynomial.eq_C_of_natDegree_eq_zero hb_d, Polynomial.derivative_C,
        mul_zero, sub_zero]
      have hdm := Polynomial.natDegree_mul_le (p := Polynomial.derivative a) (q := Polynomial.C (b.coeff 0))
      have hdl := Polynomial.natDegree_derivative_lt ha_p.ne'
      simp only [Polynomial.natDegree_C, add_zero] at hdm; omega
    · have hda := Polynomial.natDegree_derivative_lt ha_p.ne'
      have hdb := Polynomial.natDegree_derivative_lt hb_p.ne'
      have hm1 := Polynomial.natDegree_mul_le (p := Polynomial.derivative a) (q := b)
      have hm2 := Polynomial.natDegree_mul_le (p := a) (q := Polynomial.derivative b)
      have hsub := Polynomial.natDegree_sub_le (Polynomial.derivative a * b) (a * Polynomial.derivative b)
      omega
  have hRHS : (Polynomial.C q * a * b).natDegree = a.natDegree + b.natDegree := by
    rw [mul_assoc, Polynomial.natDegree_C_mul hq0, Polynomial.natDegree_mul ha0 hb0]
  rw [h1, hRHS] at hLHS; exact lt_irrefl _ hLHS

private lemma ratFunc_const {r : PSFrac} (hr : r ∈ KX) (hdr : fracD r = 0) :
    ∃ q : ℚ, r = algebraMap ℚ PSFrac q := by
  obtain ⟨a, b, hb_mon, rfl, hmin⟩ := exists_min_ratFrac hr
  rw [fracD_div, fracD_ratFun, fracD_ratFun, div_eq_zero_iff] at hdr
  have hnum : Polynomial.derivative a * b - a * Polynomial.derivative b = 0 := by
    apply ratFun_inj; rw [map_sub, map_mul, map_mul, map_zero]
    rcases hdr with h0 | hpow
    · exact h0
    · exact absurd hpow (pow_ne_zero 2 (ratFun_ne_zero hb_mon.ne_zero))
  have hdb_deg : Polynomial.derivative b = 0 ∨ (Polynomial.derivative b).natDegree < b.natDegree := by
    by_cases hbd : b.natDegree = 0
    · left; rw [Polynomial.eq_C_of_natDegree_eq_zero hbd, Polynomial.derivative_C]
    · right; exact Polynomial.natDegree_derivative_lt hbd
  have hdb0 : Polynomial.derivative b = 0 := hmin _ _ (sub_eq_zero.mp hnum).symm hdb_deg
  have hb1 : b = 1 :=
    Polynomial.eq_one_of_monic_natDegree_zero hb_mon (Polynomial.derivative_eq_zero.mp hdb0)
  rw [hb1, mul_one, Polynomial.derivative_one, mul_zero, sub_zero] at hnum
  have ha0 : a.natDegree = 0 := Polynomial.derivative_eq_zero.mp hnum
  let q : ℚ := a.coeff 0
  refine ⟨q, ?_⟩
  rw [hb1, map_one, div_one]
  conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero ha0]
  exact ratFun_C q

private lemma coeff_X_mul_derivative (p : ℚ[X]) (j : ℕ) :
    (Polynomial.X * Polynomial.derivative p).coeff j = (j : ℚ) * p.coeff j := by
  cases j with
  | zero => simp
  | succ k => rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]; push_cast; ring

private lemma poly_eq_X_pow_of_X_mul_deriv {b : ℚ[X]} (hb : b.Monic)
    (h : Polynomial.X * Polynomial.derivative b = Polynomial.C (b.natDegree : ℚ) * b) :
    b = Polynomial.X ^ b.natDegree := by
  rw [AddMonoidAlgebra.ext_iff, Finsupp.ext_iff]; intro j; rw [Polynomial.coeff_X_pow]
  split_ifs with hjd
  · subst hjd; exact hb.leadingCoeff
  · have hj := congrArg (fun p : ℚ[X] => p.coeff j) h
    rw [coeff_X_mul_derivative, Polynomial.coeff_C_mul] at hj
    have hne : (j : ℚ) - (b.natDegree : ℚ) ≠ 0 := fun h0 => hjd (by exact_mod_cast sub_eq_zero.mp h0)
    exact (mul_eq_zero.mp (by linear_combination hj :
      ((j : ℚ) - (b.natDegree : ℚ)) * b.coeff j = 0)).resolve_left hne

private lemma eq_zero_of_X_mul_deriv_sub_add {a : ℚ[X]} {d : ℕ} {δ c : ℚ}
    (h : Polynomial.X * Polynomial.derivative a - Polynomial.C (d : ℚ) * a +
      Polynomial.C δ * (Polynomial.X * a) = Polynomial.C c * Polynomial.X ^ d) :
    c = 0 := by
  have hlt : ∀ j < d, a.coeff j = 0 := by
    intro j
    induction j with
    | zero =>
      intro hd0
      have h0 := congrArg (fun p : ℚ[X] => p.coeff 0) h
      rw [Polynomial.coeff_add, Polynomial.coeff_sub, coeff_X_mul_derivative,
        Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero, mul_zero,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hd0.ne, mul_zero,
        Nat.cast_zero, zero_mul, zero_sub, add_zero] at h0
      exact (mul_eq_zero.mp (neg_eq_zero.mp h0)).resolve_left (Nat.cast_ne_zero.mpr hd0.ne')
    | succ k ih =>
      intro hkd
      have hk : a.coeff k = 0 := ih (Nat.lt_of_succ_lt hkd)
      have hk1 := congrArg (fun p : ℚ[X] => p.coeff (k + 1)) h
      rw [Polynomial.coeff_add, Polynomial.coeff_sub, coeff_X_mul_derivative,
        Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, hk, mul_zero,
        add_zero, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right hkd.ne, mul_zero] at hk1
      have hne : ((k + 1 : ℕ) : ℚ) - (d : ℚ) ≠ 0 := by
        intro h0; have : k + 1 = d := by exact_mod_cast sub_eq_zero.mp h0
        omega
      exact (mul_eq_zero.mp (by linear_combination hk1 :
        (((k + 1 : ℕ) : ℚ) - (d : ℚ)) * a.coeff (k + 1) = 0)).resolve_left hne
  have hd := congrArg (fun p : ℚ[X] => p.coeff d) h
  rw [Polynomial.coeff_add, Polynomial.coeff_sub, coeff_X_mul_derivative,
    Polynomial.coeff_C_mul, sub_self, zero_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one] at hd
  cases d with
  | zero => rw [Polynomial.coeff_X_mul_zero, mul_zero] at hd; exact hd.symm
  | succ k => rw [Polynomial.coeff_X_mul, hlt k (Nat.lt_succ_self k), mul_zero] at hd; exact hd.symm

private lemma ratFunc_nonintegrable (δ c : ℚ) {r : PSFrac} (hr : r ∈ KX)
    (hdr : fracD r + algebraMap ℚ PSFrac δ * r = algebraMap ℚ PSFrac c / XL) : c = 0 := by
  obtain ⟨a, b, hb_mon, rfl, hmin⟩ := exists_min_ratFrac hr
  have hb_ne : b ≠ 0 := hb_mon.ne_zero
  rw [fracD_div, fracD_ratFun, fracD_ratFun, ← ratFun_C δ, ← ratFun_C c, XL] at hdr
  have hmul := congrArg (· * (ratFun b ^ 2 * ratFun Polynomial.X)) hdr
  field_simp [ratFun_ne_zero hb_ne, ratFun_ne_zero Polynomial.X_ne_zero] at hmul
  have h_eq : Polynomial.X * (Polynomial.derivative a * b - a * Polynomial.derivative b) +
      Polynomial.C δ * (Polynomial.X * a * b) = Polynomial.C c * b ^ 2 := by
    apply ratFun_inj; simp only [map_add, map_sub, map_mul, map_pow]; linear_combination hmul
  have hb_dvd_Xdb : b ∣ Polynomial.X * Polynomial.derivative b := by
    by_cases hb0deg : b.natDegree = 0
    · rw [Polynomial.eq_one_of_monic_natDegree_zero hb_mon hb0deg]; exact one_dvd _
    · have hb1 : b ≠ 1 := fun h1 => hb0deg (by rw [h1, Polynomial.natDegree_one])
      have h1 : b ∣ Polynomial.X * a * Polynomial.derivative b :=
        ⟨Polynomial.X * Polynomial.derivative a + Polynomial.C δ * (Polynomial.X * a) -
            Polynomial.C c * b, by linear_combination -h_eq⟩
      rcases h1 with ⟨T, hT⟩
      let q := Polynomial.X * Polynomial.derivative b /ₘ b
      let rem := Polynomial.X * Polynomial.derivative b %ₘ b
      have hdiv_mod : rem + b * q = Polynomial.X * Polynomial.derivative b :=
        Polynomial.modByMonic_add_div _ _
      have hrem_deg : rem = 0 ∨ rem.natDegree < b.natDegree := by
        by_cases hz : rem = 0
        · exact Or.inl hz
        · exact Or.inr (Polynomial.natDegree_modByMonic_lt _ hb_mon hb1)
      have hrem0 : rem = 0 :=
        hmin (T - a * q) rem (by linear_combination a * hdiv_mod + hT) hrem_deg
      exact ⟨q, by linear_combination -hdiv_mod + hrem0⟩
  have hb_eq_Xpow : b = Polynomial.X ^ b.natDegree := by
    rcases hb_dvd_Xdb with ⟨m, hm⟩
    have hm_deg : m.natDegree = 0 := by
      by_cases hdb : Polynomial.derivative b = 0
      · rw [hdb, mul_zero] at hm; simp [(mul_eq_zero.mp hm.symm).resolve_left hb_ne]
      · have hbd0 : b.natDegree ≠ 0 := fun h0 =>
          hdb (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C])
        have h1 := Polynomial.natDegree_derivative_lt hbd0
        have h2 : (Polynomial.X * Polynomial.derivative b).natDegree =
            (Polynomial.derivative b).natDegree + 1 := by
          rw [mul_comm, Polynomial.natDegree_mul_X hdb]
        have h3 : (b * m).natDegree = b.natDegree + m.natDegree :=
          Polynomial.natDegree_mul hb_ne fun hm0 => by
            rw [hm0, mul_zero] at hm; exact hdb ((mul_eq_zero.mp hm).resolve_left Polynomial.X_ne_zero)
        have hhm := congrArg Polynomial.natDegree hm
        omega
    let mc : ℚ := m.coeff 0
    have hmC : m = Polynomial.C mc := Polynomial.eq_C_of_natDegree_eq_zero hm_deg
    have hcoeff_eq : Polynomial.X * Polynomial.derivative b = Polynomial.C mc * b := by
      rw [hm, hmC, mul_comm]
    have hm0 : mc = (b.natDegree : ℚ) := by
      cases hbd : b.natDegree with
      | zero =>
        rw [Polynomial.eq_one_of_monic_natDegree_zero hb_mon hbd, Polynomial.derivative_one,
          mul_zero, mul_one] at hcoeff_eq
        have h0 := congrArg (fun p : ℚ[X] => p.coeff 0) hcoeff_eq
        simp only [Polynomial.coeff_zero, Polynomial.coeff_C_zero] at h0
        rw [Nat.cast_zero]; exact h0.symm
      | succ k =>
        have h1 := congrArg Polynomial.leadingCoeff hcoeff_eq
        have hdb_ne : Polynomial.derivative b ≠ 0 := mt Polynomial.derivative_eq_zero.mp (by omega)
        have hm0_ne : mc ≠ 0 := fun h0 => by
          rw [h0, map_zero, zero_mul] at hcoeff_eq
          exact hdb_ne ((mul_eq_zero.mp hcoeff_eq).resolve_left Polynomial.X_ne_zero)
        rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, one_mul,
          Polynomial.leadingCoeff_derivative, hb_mon.leadingCoeff, one_mul,
          Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hb_mon.leadingCoeff,
          mul_one] at h1
        simpa [hbd] using h1.symm
    rw [hm0] at hcoeff_eq
    exact poly_eq_X_pow_of_X_mul_deriv hb_mon hcoeff_eq
  rcases Nat.eq_zero_or_pos b.natDegree with hbd0 | hbdp
  · have hb1 : b = 1 := Polynomial.eq_one_of_monic_natDegree_zero hb_mon hbd0
    rw [hb1, Polynomial.derivative_one, mul_one, mul_zero, sub_zero, one_pow, mul_one] at h_eq
    exact eq_zero_of_X_mul_deriv_sub_add (by simpa using h_eq :
      Polynomial.X * Polynomial.derivative a - Polynomial.C (0 : ℚ) * a +
        Polynomial.C δ * (Polynomial.X * a) = Polynomial.C c * Polynomial.X ^ 0)
  · obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero hbdp.ne'
    have hX_split : (Polynomial.X : ℚ[X]) * Polynomial.X ^ (b.natDegree - 1) =
        Polynomial.X ^ b.natDegree := by
      rw [hd', Nat.succ_sub_one, ← pow_succ']
    rw [hb_eq_Xpow, Polynomial.derivative_X_pow, Polynomial.C_eq_natCast] at h_eq
    have hX_d : Polynomial.X * (a * ((b.natDegree : ℚ[X]) * Polynomial.X ^ (b.natDegree - 1))) =
        a * ((b.natDegree : ℚ[X]) * Polynomial.X ^ b.natDegree) := by
      calc Polynomial.X * (a * ((b.natDegree : ℚ[X]) * Polynomial.X ^ (b.natDegree - 1)))
          = a * ((b.natDegree : ℚ[X]) * (Polynomial.X * Polynomial.X ^ (b.natDegree - 1))) := by ring
        _ = a * ((b.natDegree : ℚ[X]) * Polynomial.X ^ b.natDegree) := by rw [hX_split]
    have hred : Polynomial.X ^ b.natDegree * (Polynomial.X * Polynomial.derivative a -
        Polynomial.C (b.natDegree : ℚ) * a + Polynomial.C δ * (Polynomial.X * a)) =
        Polynomial.X ^ b.natDegree * (Polynomial.C c * Polynomial.X ^ b.natDegree) := by
      calc Polynomial.X ^ b.natDegree * (Polynomial.X * Polynomial.derivative a -
            Polynomial.C (b.natDegree : ℚ) * a + Polynomial.C δ * (Polynomial.X * a))
          = Polynomial.X * (Polynomial.derivative a * Polynomial.X ^ b.natDegree) -
              a * ((b.natDegree : ℚ[X]) * Polynomial.X ^ b.natDegree) +
            Polynomial.C δ * (Polynomial.X * a * Polynomial.X ^ b.natDegree) := by
              rw [Polynomial.C_eq_natCast]; ring
        _ = Polynomial.X * (Polynomial.derivative a * Polynomial.X ^ b.natDegree -
              a * ((b.natDegree : ℚ[X]) * Polynomial.X ^ (b.natDegree - 1))) +
            Polynomial.C δ * (Polynomial.X * a * Polynomial.X ^ b.natDegree) := by
              rw [← hX_d]; ring
        _ = Polynomial.C c * (Polynomial.X ^ b.natDegree) ^ 2 := h_eq
        _ = Polynomial.X ^ b.natDegree * (Polynomial.C c * Polynomial.X ^ b.natDegree) := by ring
    exact eq_zero_of_X_mul_deriv_sub_add
      (mul_left_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) hred)

/- ### Section 5: Inductive Ostrowski–Kolchin Tower and `iterEinPS_algIndep` -/

private def EL (k : ℕ) : PSFrac := algebraMap ℚ⟦X⟧ PSFrac (iterEinPS k)

private def gL : ℕ → PSFrac
  | 0 => (EL 0 - 1) / XL
  | k + 1 => EL (k + 1) / XL

private noncomputable def Ktower : ℕ → Subfield PSFrac
  | 0 => adjoinOne KX (EL 0)
  | m + 1 => adjoinOne (Ktower m) (EL (m + 1))

private def Kbase : ℕ → Subfield PSFrac
  | 0 => KX
  | k + 1 => Ktower k

private lemma fracD_EL_zero : fracD (EL 0) = EL 0 := by
  rw [EL, fracD_algebraMap, derivative_iterEinPS_zero]

private lemma fracD_EL_succ (k : ℕ) : fracD (EL (k + 1)) = gL k := by
  have hXL : algebraMap ℚ⟦X⟧ PSFrac PowerSeries.X = XL :=
    congrArg (algebraMap ℚ⟦X⟧ PSFrac) Polynomial.coe_X.symm
  cases k with
  | zero =>
    have h1 := congrArg (algebraMap ℚ⟦X⟧ PSFrac) X_mul_derivative_iterEinPS_one
    rw [map_mul, map_sub, map_one, hXL, ← fracD_algebraMap] at h1
    change XL * fracD (EL 1) = EL 0 - 1 at h1
    rw [gL, eq_div_iff XL_ne_zero, mul_comm, h1]
  | succ k' =>
    have h1 := congrArg (algebraMap ℚ⟦X⟧ PSFrac) (X_mul_derivative_iterEinPS_succ_succ k')
    rw [map_mul, hXL, ← fracD_algebraMap] at h1
    change XL * fracD (EL (k' + 2)) = EL (k' + 1) at h1
    rw [gL, eq_div_iff XL_ne_zero, mul_comm, h1]

private lemma XL_mem_Ktower : ∀ m : ℕ, XL ∈ Ktower m
  | 0 => sub_adjoinOne KX (EL 0) XL_mem_KX
  | m + 1 => sub_adjoinOne (Ktower m) (EL (m + 1)) (XL_mem_Ktower m)

private lemma rat_mem_Ktower (m : ℕ) (q : ℚ) : algebraMap ℚ PSFrac q ∈ Ktower m := by
  induction m with
  | zero => exact sub_adjoinOne KX (EL 0) (rat_mem_KX q)
  | succ m ih => exact sub_adjoinOne (Ktower m) (EL (m + 1)) ih

private lemma EL_mem_Ktower : ∀ m : ℕ, EL m ∈ Ktower m
  | 0 => mem_adjoinOne_self KX (EL 0)
  | m + 1 => mem_adjoinOne_self (Ktower m) (EL (m + 1))

private lemma EL_mem_Ktower_of_le : ∀ {k m : ℕ}, k ≤ m → EL k ∈ Ktower m
  | k, 0, h => by have hk := Nat.eq_zero_of_le_zero h; subst hk; exact EL_mem_Ktower 0
  | k, m + 1, h => by
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact EL_mem_Ktower (m + 1)
    · exact sub_adjoinOne (Ktower m) (EL (m + 1)) (EL_mem_Ktower_of_le (Nat.lt_succ_iff.mp hlt))

private lemma gL_mem_Ktower : ∀ m : ℕ, gL m ∈ Ktower m
  | 0 => div_mem (sub_mem (EL_mem_Ktower 0) (one_mem _)) (XL_mem_Ktower 0)
  | k + 1 => div_mem (EL_mem_Ktower (k + 1)) (XL_mem_Ktower (k + 1))

private lemma Ktower_closed_D : ∀ m : ℕ, ∀ x ∈ Ktower m, fracD x ∈ Ktower m
  | 0 => adjoinOne_closed_D KX KX_closed_D (EL 0) Polynomial.X (by simpa using fracD_EL_zero)
  | m + 1 => adjoinOne_closed_D (Ktower m) (Ktower_closed_D m) (EL (m + 1))
      (Polynomial.C ⟨gL m, gL_mem_Ktower m⟩) (by rw [Polynomial.aeval_C]; exact fracD_EL_succ m)

private lemma coeff_polyD_X {K : Subfield PSFrac} (hK : ∀ x ∈ K, fracD x ∈ K)
    (P : K[X]) (j : ℕ) :
    (polyD (dSub K hK) Polynomial.X P).coeff j = dSub K hK (P.coeff j) + (j : K) * P.coeff j := by
  rw [coeff_polyD, mul_comm]
  cases j with
  | zero => simp
  | succ k => rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]; push_cast; ring

private lemma polyD_X_sub_natDegree_lt {K : Subfield PSFrac} (hK : ∀ x ∈ K, fracD x ∈ K)
    {Q : K[X]} (hQ : Q.Monic) :
    (polyD (dSub K hK) Polynomial.X Q - Polynomial.C (Q.natDegree : K) * Q) = 0 ∨
      (polyD (dSub K hK) Polynomial.X Q - Polynomial.C (Q.natDegree : K) * Q).natDegree <
        Q.natDegree := by
  let R := polyD (dSub K hK) Polynomial.X Q - Polynomial.C (Q.natDegree : K) * Q
  by_cases hR : R = 0
  · exact Or.inl hR
  · right; refine (Polynomial.natDegree_lt_iff_degree_lt hR).mpr ?_
    rw [Polynomial.degree_lt_iff_coeff_zero]; intro m hm; dsimp only [R]
    rw [Polynomial.coeff_sub, coeff_polyD_X, Polynomial.coeff_C_mul]
    rcases eq_or_lt_of_le hm with rfl | hlt
    · rw [hQ.coeff_natDegree]
      have hd1 : dSub K hK 1 = 0 := Subtype.ext (by change fracD 1 = 0; simpa using fracD_rat 1)
      rw [hd1, zero_add, mul_one, sub_self]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, map_zero, mul_zero, add_zero,
        mul_zero, sub_zero]

private lemma EL_zero_transcendental_over_KX :
    ∀ A : KX[X], Polynomial.aeval (EL 0) A = 0 → A = 0 := by
  refine transcendental_of_no_monic_annihilator (fun Q hQmon hpos hQu hmin => ?_)
  let R := polyD (dSub KX KX_closed_D) Polynomial.X Q - Polynomial.C (Q.natDegree : KX) * Q
  have hRu : Polynomial.aeval (EL 0) R = 0 := by
    dsimp only [R]
    rw [map_sub, map_mul, Polynomial.aeval_C,
      ← apply_aeval_polyD KX KX_closed_D (EL 0) Polynomial.X (by simpa using fracD_EL_zero) Q,
      hQu, map_zero, mul_zero, sub_zero]
  have hR0 : R = 0 := hmin R (polyD_X_sub_natDegree_lt KX_closed_D hQmon) hRu
  have hc0_eq := congrArg (fun P : KX[X] => P.coeff 0) hR0
  dsimp only [R] at hc0_eq
  rw [Polynomial.coeff_sub, coeff_polyD_X, Polynomial.coeff_C_mul, Polynomial.coeff_zero,
    Nat.cast_zero, zero_mul, add_zero] at hc0_eq
  have hc0_ne : Q.coeff 0 ≠ 0 := by
    intro hc0; obtain ⟨S, hS⟩ := Polynomial.X_dvd_iff.mpr hc0
    have hSu : Polynomial.aeval (EL 0) S = 0 := by
      have h1 := congrArg (Polynomial.aeval (EL 0)) hS; rw [hQu, map_mul, Polynomial.aeval_X] at h1
      have hEL0 : EL 0 ≠ 0 := fun h0 => by
        have := (IsFractionRing.injective ℚ⟦X⟧ PSFrac) (by simpa [EL] using h0)
        have hcoeff := congrArg (PowerSeries.coeff 0) this; simp [iterEinPS] at hcoeff
      exact (mul_eq_zero.mp h1.symm).resolve_left hEL0
    have hSdeg : S = 0 ∨ S.natDegree < Q.natDegree := by
      by_cases hS0 : S = 0
      · exact Or.inl hS0
      · right; have hdeg := congrArg Polynomial.natDegree hS; rw [Polynomial.natDegree_X_mul hS0] at hdeg; omega
    have hS_zero := hmin S hSdeg hSu
    rw [hS_zero, mul_zero] at hS; exact hQmon.ne_zero hS
  have hd_eq : fracD (Q.coeff 0).1 = algebraMap ℚ PSFrac (Q.natDegree : ℚ) * (Q.coeff 0).1 := by
    have hsub := congrArg Subtype.val (sub_eq_zero.mp hc0_eq); simpa [dSub] using hsub
  have hq0 : (Q.natDegree : ℚ) = 0 :=
    ratFrac_deriv_eq_rat_mul (Q.natDegree : ℚ) (Q.coeff 0).2 (Subtype.coe_ne_coe.mpr hc0_ne) hd_eq
  exact hpos.ne' (by exact_mod_cast hq0)

private lemma K0_laurent_equation {f : PSFrac} (hf : f ∈ Ktower 0) {H : KX[X]}
    (hDf : fracD f = Polynomial.aeval (EL 0) H) :
    ∃ (P : KX[X]) (d : ℕ), f = Polynomial.aeval (EL 0) P / (EL 0) ^ d ∧
      polyD (dSub KX KX_closed_D) Polynomial.X P - Polynomial.C (d : KX) * P =
        H * Polynomial.X ^ d := by
  obtain ⟨P, Q, hQmon, hfPQ, hmin⟩ := exists_min_monic_rep EL_zero_transcendental_over_KX hf
  have hpoly := poly_deriv_eq_of_frac_deriv KX KX_closed_D EL_zero_transcendental_over_KX
    Polynomial.X (by simpa using fracD_EL_zero) hQmon.ne_zero (by rw [← hfPQ, hDf])
  set d := Q.natDegree
  let R := polyD (dSub KX KX_closed_D) Polynomial.X Q - Polynomial.C (d : KX) * Q
  have hPR : P * R = (polyD (dSub KX KX_closed_D) Polynomial.X P -
      Polynomial.C (d : KX) * P - H * Q) * Q := by dsimp only [R]; linear_combination -hpoly
  have hR0 : R = 0 := hmin _ _ hPR (polyD_X_sub_natDegree_lt KX_closed_D hQmon)
  have hQ_Xpow : Q = Polynomial.X ^ d := by
    rw [AddMonoidAlgebra.ext_iff, Finsupp.ext_iff]; intro j; rw [Polynomial.coeff_X_pow]
    split_ifs with hjd
    · subst hjd; exact hQmon.leadingCoeff
    · have hj := congrArg (fun S : KX[X] => S.coeff j) hR0; dsimp only [R] at hj
      rw [Polynomial.coeff_sub, coeff_polyD_X, Polynomial.coeff_C_mul, Polynomial.coeff_zero] at hj
      rcases eq_or_ne (Q.coeff j) 0 with h0 | hjne
      · exact h0
      · exfalso
        have hd_eq : fracD (Q.coeff j).1 =
            algebraMap ℚ PSFrac (((d : ℤ) - (j : ℤ) : ℤ) : ℚ) * (Q.coeff j).1 := by
          have hsub := congrArg Subtype.val (sub_eq_zero.mp hj)
          change fracD (Q.coeff j).1 + (j : PSFrac) * (Q.coeff j).1 = (d : PSFrac) * (Q.coeff j).1 at hsub
          rw [map_intCast, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]; linear_combination hsub
        have hq0 := ratFrac_deriv_eq_rat_mul (((d : ℤ) - (j : ℤ) : ℤ) : ℚ)
          (Q.coeff j).2 (Subtype.coe_ne_coe.mpr hjne) hd_eq
        have hsubZ : (d : ℤ) - (j : ℤ) = 0 := by exact_mod_cast hq0
        exact hjd (by omega)
  rw [hQ_Xpow] at hfPQ hPR
  refine ⟨P, d, by simpa using hfPQ, ?_⟩
  have hQ_ne : (Polynomial.X : KX[X]) ^ d ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  have hmul : (polyD (dSub KX KX_closed_D) Polynomial.X P -
      Polynomial.C (d : KX) * P - H * Polynomial.X ^ d) * Polynomial.X ^ d = 0 := by
    rw [← hPR, hR0, mul_zero]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hQ_ne)

private lemma K0_const_and_nonint :
    (∀ f : PSFrac, f ∈ Ktower 0 → fracD f = 0 → ∃ q : ℚ, f = algebraMap ℚ PSFrac q) ∧
    (∀ (l₀ l₁ : ℚ) (f : PSFrac), f ∈ Ktower 0 →
      fracD f = algebraMap ℚ PSFrac l₀ * (1 / XL) + algebraMap ℚ PSFrac l₁ * gL 0 →
      l₀ = 0 ∧ l₁ = 0) := by
  have hsub : ∀ (l₀ l₁ : ℚ) (f : PSFrac), f ∈ Ktower 0 →
      fracD f = algebraMap ℚ PSFrac l₀ * (1 / XL) + algebraMap ℚ PSFrac l₁ * gL 0 →
      l₀ = 0 ∧ l₁ = 0 := by
    intro l₀ l₁ f hf hDf
    let h₀ : KX := ⟨algebraMap ℚ PSFrac (l₀ - l₁) / XL, div_mem (rat_mem_KX (l₀ - l₁)) XL_mem_KX⟩
    let h₁ : KX := ⟨algebraMap ℚ PSFrac l₁ / XL, div_mem (rat_mem_KX l₁) XL_mem_KX⟩
    let H : KX[X] := Polynomial.C h₀ + Polynomial.C h₁ * Polynomial.X
    have hDf' : fracD f = Polynomial.aeval (EL 0) H := by
      rw [hDf]; dsimp only [H, h₀, h₁]; simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, gL]
      change algebraMap ℚ PSFrac l₀ * (1 / XL) + algebraMap ℚ PSFrac l₁ * ((EL 0 - 1) / XL) =
        algebraMap ℚ PSFrac (l₀ - l₁) / XL + algebraMap ℚ PSFrac l₁ / XL * EL 0
      rw [map_sub]; ring
    obtain ⟨P, d, _, hPeq⟩ := K0_laurent_equation hf hDf'
    have h1 := congrArg (fun S : KX[X] => S.coeff (d + 1)) hPeq
    rw [Polynomial.coeff_sub, coeff_polyD_X, Polynomial.coeff_C_mul] at h1
    have hR1 : (H * Polynomial.X ^ d).coeff (d + 1) = h₁ := by
      rw [add_comm d 1, Polynomial.coeff_mul_X_pow', ite_eq_left (Nat.le_add_left d 1),
        show 1 + d - d = 1 by omega]
      simp [H]
    rw [hR1] at h1
    have hd_r1 : fracD (P.coeff (d + 1)).1 + algebraMap ℚ PSFrac 1 * (P.coeff (d + 1)).1 =
        algebraMap ℚ PSFrac l₁ / XL := by
      have hval := congrArg Subtype.val h1
      change fracD (P.coeff (d + 1)).1 + ((d + 1 : ℕ) : PSFrac) * (P.coeff (d + 1)).1 -
          (d : PSFrac) * (P.coeff (d + 1)).1 = algebraMap ℚ PSFrac l₁ / XL at hval
      rw [map_one]; push_cast at hval ⊢; linear_combination hval
    have hl₁ : l₁ = 0 := ratFunc_nonintegrable 1 l₁ (P.coeff (d + 1)).2 hd_r1
    have h0 := congrArg (fun S : KX[X] => S.coeff d) hPeq
    rw [Polynomial.coeff_sub, coeff_polyD_X, Polynomial.coeff_C_mul,
      Polynomial.coeff_mul_X_pow', ite_eq_left le_rfl, Nat.sub_self] at h0
    have hH0 : H.coeff 0 = h₀ := by simp [H]
    rw [hH0] at h0
    have hd_r0 : fracD (P.coeff d).1 + algebraMap ℚ PSFrac 0 * (P.coeff d).1 =
        algebraMap ℚ PSFrac (l₀ - l₁) / XL := by
      have hval := congrArg Subtype.val h0
      change fracD (P.coeff d).1 + (d : PSFrac) * (P.coeff d).1 -
          (d : PSFrac) * (P.coeff d).1 = algebraMap ℚ PSFrac (l₀ - l₁) / XL at hval
      rw [map_zero, zero_mul, add_zero]; linear_combination hval
    have hl₀₁ : l₀ - l₁ = 0 := ratFunc_nonintegrable 0 (l₀ - l₁) (P.coeff d).2 hd_r0
    exact ⟨by linarith, hl₁⟩
  refine ⟨fun f hf hDf => ?_, hsub⟩
  obtain ⟨P, d, hfP, hPeq⟩ := K0_laurent_equation hf (by simpa using hDf : fracD f = Polynomial.aeval (EL 0) (0 : KX[X]))
  rw [zero_mul] at hPeq
  have hcoeff_zero : ∀ j : ℕ, j ≠ d → P.coeff j = 0 := by
    intro j hjd; by_contra hjne
    have hj := congrArg (fun S : KX[X] => S.coeff j) hPeq
    rw [Polynomial.coeff_sub, coeff_polyD_X, Polynomial.coeff_C_mul, Polynomial.coeff_zero] at hj
    have hd_eq : fracD (P.coeff j).1 =
        algebraMap ℚ PSFrac (((d : ℤ) - (j : ℤ) : ℤ) : ℚ) * (P.coeff j).1 := by
      have hval := congrArg Subtype.val (sub_eq_zero.mp hj)
      change fracD (P.coeff j).1 + (j : PSFrac) * (P.coeff j).1 = (d : PSFrac) * (P.coeff j).1 at hval
      rw [map_intCast, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]; linear_combination hval
    have hq0 := ratFrac_deriv_eq_rat_mul (((d : ℤ) - (j : ℤ) : ℤ) : ℚ)
      (P.coeff j).2 (Subtype.coe_ne_coe.mpr hjne) hd_eq
    have hsubZ : (d : ℤ) - (j : ℤ) = 0 := by exact_mod_cast hq0
    exact hjd (by omega)
  have hPd : P = Polynomial.C (P.coeff d) * Polynomial.X ^ d := by
    rw [AddMonoidAlgebra.ext_iff, Finsupp.ext_iff]; intro j; rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with hjd
    · subst hjd; rfl
    · exact hcoeff_zero j hjd
  have hPd_deriv := congrArg (fun S : KX[X] => S.coeff d) hPeq
  rw [Polynomial.coeff_sub, coeff_polyD_X, Polynomial.coeff_C_mul, Polynomial.coeff_zero] at hPd_deriv
  have hval : fracD (P.coeff d).1 = 0 := by
    have hv := congrArg Subtype.val (sub_eq_zero.mp hPd_deriv)
    change fracD (P.coeff d).1 + (d : PSFrac) * (P.coeff d).1 = (d : PSFrac) * (P.coeff d).1 at hv
    linear_combination hv
  obtain ⟨q, hq⟩ := ratFunc_const (P.coeff d).2 hval
  refine ⟨q, ?_⟩
  rw [hfP, hPd, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
  have hEL0 : EL 0 ≠ 0 := fun h0 => by
    have := (IsFractionRing.injective ℚ⟦X⟧ PSFrac) (by simpa [EL] using h0)
    have hcoeff := congrArg (PowerSeries.coeff 0) this; simp [iterEinPS] at hcoeff
  rw [mul_div_cancel_right₀ _ (pow_ne_zero d hEL0)]; exact hq

private lemma coeff_polyD_C {K : Type*} [CommRing K] (d : K →+ K) (g : K) (P : K[X]) (j : ℕ) :
    (polyD d (Polynomial.C g) P).coeff j =
      d (P.coeff j) + ((j + 1 : ℕ) : K) * P.coeff (j + 1) * g := by
  rw [coeff_polyD, mul_comm (Polynomial.derivative P), Polynomial.coeff_C_mul,
    Polynomial.coeff_derivative]
  push_cast; ring

private lemma polyD_C_natDegree_lt {K : Type*} [Field K] (d : K →+ K) (hd1 : d 1 = 0)
    (g : K) {Q : K[X]} (hQ : Q.Monic) :
    polyD d (Polynomial.C g) Q = 0 ∨ (polyD d (Polynomial.C g) Q).natDegree < Q.natDegree := by
  by_cases h0 : polyD d (Polynomial.C g) Q = 0
  · exact Or.inl h0
  · right; refine (Polynomial.natDegree_lt_iff_degree_lt h0).mpr ?_
    rw [Polynomial.degree_lt_iff_coeff_zero]; intro m hm; rw [coeff_polyD_C]
    rcases eq_or_lt_of_le hm with rfl | hlt
    · rw [hQ.coeff_natDegree, hd1, Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)]; ring
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt,
        Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_lt hlt), map_zero]; ring

private lemma step_transcendental {K : Subfield PSFrac} (hK : ∀ x ∈ K, fracD x ∈ K)
    {g u : PSFrac} (hg : g ∈ K) (hu : fracD u = g)
    (hno_int : ∀ (q : ℚ) (a : PSFrac), a ∈ K → fracD a = algebraMap ℚ PSFrac q * g → q = 0) :
    ∀ A : K[X], Polynomial.aeval u A = 0 → A = 0 := by
  refine transcendental_of_no_monic_annihilator (fun Q hQmon hpos hQu hmin => ?_)
  have hd1 : dSub K hK 1 = 0 := Subtype.ext (by change fracD 1 = 0; simpa using fracD_rat 1)
  let R := polyD (dSub K hK) (Polynomial.C ⟨g, hg⟩) Q
  have hRu : Polynomial.aeval u R = 0 := by
    dsimp only [R]
    rw [← apply_aeval_polyD K hK u (Polynomial.C ⟨g, hg⟩) (by rw [Polynomial.aeval_C]; exact hu) Q,
      hQu, map_zero]
  have hR0 : R = 0 := hmin R (polyD_C_natDegree_lt (dSub K hK) hd1 ⟨g, hg⟩ hQmon) hRu
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hc := congrArg (fun S : K[X] => S.coeff r) hR0; dsimp only [R] at hc
  rw [coeff_polyD_C, show r + 1 = Q.natDegree by omega, hQmon.coeff_natDegree, mul_one,
    Polynomial.coeff_zero] at hc
  have hd_eq : fracD (Q.coeff r).1 = algebraMap ℚ PSFrac (-((Q.natDegree : ℕ) : ℚ)) * g := by
    have hval := congrArg Subtype.val hc
    change fracD (Q.coeff r).1 + (Q.natDegree : PSFrac) * g = 0 at hval
    rw [map_neg, map_natCast]; linear_combination hval
  have hq0 := hno_int (-((Q.natDegree : ℕ) : ℚ)) (Q.coeff r).1 (Q.coeff r).2 hd_eq
  have : Q.natDegree = 0 := by exact_mod_cast neg_eq_zero.mp hq0
  omega

private lemma step_poly_linear {K : Subfield PSFrac} (hK : ∀ x ∈ K, fracD x ∈ K)
    (hXL : XL ∈ K) (hrat : ∀ q : ℚ, algebraMap ℚ PSFrac q ∈ K)
    (hconst : ∀ f : PSFrac, f ∈ K → fracD f = 0 → ∃ q : ℚ, f = algebraMap ℚ PSFrac q)
    {g u : PSFrac} (hg : g ∈ K) (hu : fracD u = g)
    (hno_int2 : ∀ (q₀ q₁ : ℚ) (a : PSFrac), a ∈ K →
      fracD a = algebraMap ℚ PSFrac q₀ * (1 / XL) + algebraMap ℚ PSFrac q₁ * g →
      q₀ = 0 ∧ q₁ = 0)
    {f : PSFrac} (hf : f ∈ adjoinOne K u) (l₀ l₁ : ℚ)
    (hDf : fracD f = algebraMap ℚ PSFrac l₀ * (1 / XL) + algebraMap ℚ PSFrac l₁ * (u / XL)) :
    ∃ a₀ a₁ : K, f = a₀.1 + a₁.1 * u ∧
      fracD a₁.1 = algebraMap ℚ PSFrac l₁ * (1 / XL) ∧
      fracD a₀.1 + a₁.1 * g = algebraMap ℚ PSFrac l₀ * (1 / XL) := by
  have hno_int : ∀ (q : ℚ) (a : PSFrac), a ∈ K → fracD a = algebraMap ℚ PSFrac q * g → q = 0 :=
    fun q a ha hda => (hno_int2 0 q a ha (by simpa using hda)).2
  have htr := step_transcendental hK hg hu hno_int
  have hd1 : dSub K hK 1 = 0 := Subtype.ext (by change fracD 1 = 0; simpa using fracD_rat 1)
  obtain ⟨P, Q, hQmon, hfPQ, hmin⟩ := exists_min_monic_rep htr hf
  let h₀ : K := ⟨algebraMap ℚ PSFrac l₀ * (1 / XL), mul_mem (hrat l₀) (div_mem (one_mem K) hXL)⟩
  let h₁ : K := ⟨algebraMap ℚ PSFrac l₁ * (1 / XL), mul_mem (hrat l₁) (div_mem (one_mem K) hXL)⟩
  let H : K[X] := Polynomial.C h₀ + Polynomial.C h₁ * Polynomial.X
  have hDf' : fracD (Polynomial.aeval u P / Polynomial.aeval u Q) = Polynomial.aeval u H := by
    rw [← hfPQ, hDf]; dsimp only [H, h₀, h₁]; simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    change algebraMap ℚ PSFrac l₀ * (1 / XL) + algebraMap ℚ PSFrac l₁ * (u / XL) =
      algebraMap ℚ PSFrac l₀ * (1 / XL) + algebraMap ℚ PSFrac l₁ * (1 / XL) * u
    ring
  have hpoly := poly_deriv_eq_of_frac_deriv K hK htr (Polynomial.C ⟨g, hg⟩)
    (by rw [Polynomial.aeval_C]; exact hu) hQmon.ne_zero hDf'
  let R := polyD (dSub K hK) (Polynomial.C ⟨g, hg⟩) Q
  have hPR : P * R = (polyD (dSub K hK) (Polynomial.C ⟨g, hg⟩) P - H * Q) * Q := by
    dsimp only [R]; linear_combination -hpoly
  have hR0 : R = 0 := hmin _ R hPR (polyD_C_natDegree_lt (dSub K hK) hd1 ⟨g, hg⟩ hQmon)
  have hQ0deg : Q.natDegree = 0 := by
    by_contra hpos_ne
    have hpos : 0 < Q.natDegree := Nat.pos_of_ne_zero hpos_ne
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hc := congrArg (fun S : K[X] => S.coeff r) hR0; dsimp only [R] at hc
    rw [coeff_polyD_C, show r + 1 = Q.natDegree by omega, hQmon.coeff_natDegree, mul_one,
      Polynomial.coeff_zero] at hc
    have hd_eq : fracD (Q.coeff r).1 = algebraMap ℚ PSFrac (-((Q.natDegree : ℕ) : ℚ)) * g := by
      have hval := congrArg Subtype.val hc
      change fracD (Q.coeff r).1 + (Q.natDegree : PSFrac) * g = 0 at hval
      rw [map_neg, map_natCast]; linear_combination hval
    have hq0 := hno_int (-((Q.natDegree : ℕ) : ℚ)) (Q.coeff r).1 (Q.coeff r).2 hd_eq
    have : Q.natDegree = 0 := by exact_mod_cast neg_eq_zero.mp hq0
    exact hpos_ne this
  have hQ1 : Q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hQmon hQ0deg
  rw [hQ1, map_one, div_one] at hfPQ
  rw [hQ1, hR0, mul_zero, mul_one, mul_one] at hPR
  have hPeq : polyD (dSub K hK) (Polynomial.C ⟨g, hg⟩) P = H := sub_eq_zero.mp hPR.symm
  have hP_deg_le : P.natDegree ≤ 1 := by
    by_contra hgt
    have hge : 2 ≤ P.natDegree := by omega
    set d := P.natDegree
    have hd_top := congrArg (fun S : K[X] => S.coeff d) hPeq
    rw [coeff_polyD_C, Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self d),
      mul_zero, zero_mul, add_zero] at hd_top
    have hHd : H.coeff d = 0 := by
      dsimp only [H]; rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
        ite_eq_right (by omega : d ≠ 0), ite_eq_right (by omega : d ≠ 1), add_zero]
    rw [hHd] at hd_top
    obtain ⟨q, hq⟩ := hconst (P.coeff d).1 (P.coeff d).2 (congrArg Subtype.val hd_top)
    have hq_ne : q ≠ 0 := fun hq0 => by
      have hPne : P ≠ 0 := fun h0 => by
        have : P.natDegree = 0 := by rw [h0, Polynomial.natDegree_zero]
        omega
      exact Polynomial.leadingCoeff_ne_zero.mpr hPne
        (Subtype.ext (by change (P.coeff d).1 = 0; rw [hq, hq0, map_zero]))
    have hd_pred := congrArg (fun S : K[X] => S.coeff (d - 1)) hPeq
    rw [coeff_polyD_C, show d - 1 + 1 = d by omega] at hd_pred
    have hH_pred : (H.coeff (d - 1)).1 =
        algebraMap ℚ PSFrac (if d = 2 then l₁ else 0) * (1 / XL) := by
      rcases eq_or_lt_of_le hge with hd2 | hdgt
      · dsimp only [H]; rw [← hd2, show (2 : ℕ) - 1 = 1 by rfl, ite_eq_left rfl]; simp [h₀, h₁]
      · dsimp only [H]
        rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
          ite_eq_right (by omega : d - 1 ≠ 0), ite_eq_right (by omega : d - 1 ≠ 1), add_zero,
          ite_eq_right (by omega : d ≠ 2)]
        simp
    have hd_pred_val : fracD (P.coeff (d - 1)).1 =
        algebraMap ℚ PSFrac (if d = 2 then l₁ else 0) * (1 / XL) +
          algebraMap ℚ PSFrac (-((d : ℚ) * q)) * g := by
      have hv := congrArg Subtype.val hd_pred
      change fracD (P.coeff (d - 1)).1 + (d : PSFrac) * (P.coeff d).1 * g = (H.coeff (d - 1)).1 at hv
      rw [hH_pred, hq] at hv
      rw [map_neg, map_mul, map_natCast]; linear_combination hv
    have hzero2 := hno_int2 (if d = 2 then l₁ else 0) (-((d : ℚ) * q))
      (P.coeff (d - 1)).1 (P.coeff (d - 1)).2 hd_pred_val
    exact hq_ne ((mul_eq_zero.mp (neg_eq_zero.mp hzero2.2)).resolve_left (Nat.cast_ne_zero.mpr (by omega)))
  refine ⟨P.coeff 0, P.coeff 1, ?_, ?_, ?_⟩
  · have hPsum : P = Polynomial.C (P.coeff 0) + Polynomial.C (P.coeff 1) * Polynomial.X := by
      rw [AddMonoidAlgebra.ext_iff, Finsupp.ext_iff]; intro j; rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
      rcases j with _ | _ | k
      · simp
      · simp
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k + 2)]; simp
    conv_lhs => rw [hfPQ, hPsum]
    simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]; rfl
  · have h1 := congrArg (fun S : K[X] => S.coeff 1) hPeq
    rw [coeff_polyD_C, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < 2),
      mul_zero, zero_mul, add_zero] at h1
    have hH1 : H.coeff 1 = h₁ := by simp [H]
    rw [hH1] at h1; exact congrArg Subtype.val h1
  · have h0 := congrArg (fun S : K[X] => S.coeff 0) hPeq
    rw [coeff_polyD_C, Nat.zero_add, Nat.cast_one, one_mul] at h0
    have hH0 : H.coeff 0 = h₀ := by simp [H]
    rw [hH0] at h0; exact congrArg Subtype.val h0

private lemma Ktower_invariant : ∀ m : ℕ,
    (∀ f : PSFrac, f ∈ Ktower m → fracD f = 0 → ∃ q : ℚ, f = algebraMap ℚ PSFrac q) ∧
    (∀ (l₀ l₁ : ℚ) (f : PSFrac), f ∈ Ktower m →
      fracD f = algebraMap ℚ PSFrac l₀ * (1 / XL) + algebraMap ℚ PSFrac l₁ * gL m →
      l₀ = 0 ∧ l₁ = 0)
  | 0 => K0_const_and_nonint
  | m + 1 => by
    obtain ⟨ih_const, ih_nonint⟩ := Ktower_invariant m
    have hKm := Ktower_closed_D m; have hXLm := XL_mem_Ktower m
    have hratm := rat_mem_Ktower m; have hgm := gL_mem_Ktower m
    have hEm1 : fracD (EL (m + 1)) = gL m := fracD_EL_succ m
    refine ⟨fun f hf hDf => ?_, fun l₀ l₁ f hf hDf => ?_⟩
    · obtain ⟨a₀, a₁, hf_eq, ha₁, ha₀⟩ := step_poly_linear hKm hXLm hratm ih_const hgm hEm1 ih_nonint
        hf 0 0 (by simpa using hDf)
      rw [map_zero, zero_mul] at ha₁ ha₀
      obtain ⟨q₁, hq₁⟩ := ih_const a₁.1 a₁.2 ha₁
      have ha₀' : fracD a₀.1 = algebraMap ℚ PSFrac 0 * (1 / XL) +
          algebraMap ℚ PSFrac (-q₁) * gL m := by
        rw [map_zero, zero_mul, zero_add, map_neg]; linear_combination ha₀ - hq₁ * gL m
      have hq₁0 : q₁ = 0 := neg_eq_zero.mp (ih_nonint 0 (-q₁) a₀.1 a₀.2 ha₀').2
      have ha₁_zero : a₁.1 = 0 := by rw [hq₁, hq₁0, map_zero]
      obtain ⟨q₀, hq₀⟩ := ih_const a₀.1 a₀.2 (by linear_combination ha₀ - ha₁_zero * gL m)
      exact ⟨q₀, by rw [hf_eq, ha₁_zero, zero_mul, add_zero, hq₀]⟩
    · obtain ⟨a₀, a₁, _, ha₁, ha₀⟩ := step_poly_linear hKm hXLm hratm ih_const hgm hEm1 ih_nonint
        hf l₀ l₁ (by simpa [gL] using hDf)
      have hl₁ : l₁ = 0 := (ih_nonint l₁ 0 a₁.1 a₁.2 (by simpa using ha₁)).1
      obtain ⟨q₁, hq₁⟩ := ih_const a₁.1 a₁.2 (by rw [ha₁, hl₁, map_zero, zero_mul])
      have ha₀' : fracD a₀.1 = algebraMap ℚ PSFrac l₀ * (1 / XL) +
          algebraMap ℚ PSFrac (-q₁) * gL m := by rw [map_neg]; linear_combination ha₀ - hq₁ * gL m
      exact ⟨(ih_nonint l₀ (-q₁) a₀.1 a₀.2 ha₀').1, hl₁⟩

private lemma EL_succ_transcendental (m : ℕ) :
    ∀ A : (Ktower m)[X], Polynomial.aeval (EL (m + 1)) A = 0 → A = 0 := by
  obtain ⟨_, ih_nonint⟩ := Ktower_invariant m
  exact step_transcendental (Ktower_closed_D m) (gL_mem_Ktower m) (fracD_EL_succ m)
    fun q a ha hda => (ih_nonint 0 q a ha (by simpa using hda)).2

private lemma poly_in_Ktower (m : ℕ) (p : ℚ[X]) : ratFun p ∈ Ktower m := by
  induction m with
  | zero => exact sub_adjoinOne KX (EL 0) (ratPoly_mem_KX p)
  | succ m ih => exact sub_adjoinOne (Ktower m) (EL (m + 1)) ih

private def toLastPoly (n : ℕ) :
    MvPolynomial (Fin (n + 1)) ℚ[X] →+* Polynomial (MvPolynomial (Fin n) ℚ[X]) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C) fun i =>
    if h : i.1 < n then Polynomial.C (MvPolynomial.X ⟨i.1, h⟩) else Polynomial.X

private def fromLastPoly (n : ℕ) :
    Polynomial (MvPolynomial (Fin n) ℚ[X]) →+* MvPolynomial (Fin (n + 1)) ℚ[X] :=
  Polynomial.eval₂RingHom
    (MvPolynomial.eval₂Hom MvPolynomial.C fun i => MvPolynomial.X ⟨i.1, by omega⟩)
    (MvPolynomial.X ⟨n, Nat.lt_succ_self n⟩)

private lemma fromLastPoly_toLastPoly (n : ℕ) (P : MvPolynomial (Fin (n + 1)) ℚ[X]) :
    fromLastPoly n (toLastPoly n P) = P := by
  induction P using MvPolynomial.induction_on with
  | C p =>
    rw [toLastPoly, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
      fromLastPoly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, MvPolynomial.eval₂Hom_C]
  | add p q hp hq =>
    rw [RingHom.map_add, RingHom.map_add, hp, hq]
  | mul_X p i hp =>
    have hX : fromLastPoly n (toLastPoly n (MvPolynomial.X i)) = MvPolynomial.X i := by
      dsimp only [toLastPoly, fromLastPoly]
      rw [MvPolynomial.eval₂Hom_X']
      split_ifs with h
      · rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, MvPolynomial.eval₂Hom_X']
      · have hin : i.1 = n := by have := i.2; omega
        rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        exact congrArg MvPolynomial.X (Fin.ext hin.symm)
    rw [RingHom.map_mul, RingHom.map_mul, hp, hX]

private lemma aeval_iterEinPS_lift (n : ℕ) (Q : MvPolynomial (Fin n) ℚ[X]) :
    algebraMap ℚ⟦X⟧ PSFrac (MvPolynomial.aeval (fun i : Fin n => iterEinPS i.1) Q) ∈ Kbase n := by
  induction Q using MvPolynomial.induction_on with
  | C p =>
    rw [MvPolynomial.aeval_C]
    have hcoe : algebraMap ℚ[X] ℚ⟦X⟧ p = (p : ℚ⟦X⟧) := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.smul_def, mul_one]; rfl
    rw [hcoe]
    cases n with
    | zero => exact ratPoly_mem_KX p
    | succ k => exact poly_in_Ktower k p
  | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X]
    refine mul_mem hp ?_
    cases n with
    | zero => exact Fin.elim0 i
    | succ k => exact EL_mem_Ktower_of_le (Nat.lt_succ_iff.mp i.2)

private def evalLiftHom (n : ℕ) : MvPolynomial (Fin n) ℚ[X] →+* Kbase n where
  toFun Q := ⟨algebraMap ℚ⟦X⟧ PSFrac (MvPolynomial.aeval (fun i : Fin n => iterEinPS i.1) Q),
    aeval_iterEinPS_lift n Q⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' _ _ := Subtype.ext (by simp)

private lemma aeval_toLastPoly (n : ℕ) (P : MvPolynomial (Fin (n + 1)) ℚ[X]) :
    Polynomial.aeval (EL n) ((toLastPoly n P).map (evalLiftHom n)) =
      algebraMap ℚ⟦X⟧ PSFrac (MvPolynomial.aeval (fun i : Fin (n + 1) => iterEinPS i.1) P) := by
  induction P using MvPolynomial.induction_on with
  | C p =>
    dsimp only [toLastPoly]
    rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Polynomial.map_C, Polynomial.aeval_C,
      MvPolynomial.aeval_C]
    change (evalLiftHom n (MvPolynomial.C p)).1 = _
    simp [evalLiftHom]
  | add p q hp hq => rw [map_add, Polynomial.map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p i hp =>
    have hX : Polynomial.aeval (EL n) ((toLastPoly n (MvPolynomial.X i)).map (evalLiftHom n)) =
        algebraMap ℚ⟦X⟧ PSFrac
          (MvPolynomial.aeval (fun j : Fin (n + 1) => iterEinPS j.1)
            (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℚ[X])) := by
      dsimp only [toLastPoly]
      rw [MvPolynomial.eval₂Hom_X', MvPolynomial.aeval_X]
      split_ifs with h
      · rw [Polynomial.map_C, Polynomial.aeval_C]
        change (evalLiftHom n (MvPolynomial.X ⟨i.1, h⟩)).1 = _
        simp [evalLiftHom]
      · have hin : i.1 = n := by have := i.2; omega
        rw [Polynomial.map_X, Polynomial.aeval_X, hin, EL]
    calc Polynomial.aeval (EL n) ((toLastPoly n (p * MvPolynomial.X i)).map (evalLiftHom n))
        = Polynomial.aeval (EL n) ((toLastPoly n p * toLastPoly n (MvPolynomial.X i)).map (evalLiftHom n)) := by
            rw [RingHom.map_mul]
      _ = Polynomial.aeval (EL n) ((toLastPoly n p).map (evalLiftHom n)) *
            Polynomial.aeval (EL n) ((toLastPoly n (MvPolynomial.X i)).map (evalLiftHom n)) := by
            rw [Polynomial.map_mul, map_mul]
      _ = algebraMap ℚ⟦X⟧ PSFrac (MvPolynomial.aeval (fun i : Fin (n + 1) => iterEinPS i.1) p) *
            algebraMap ℚ⟦X⟧ PSFrac
              (MvPolynomial.aeval (fun j : Fin (n + 1) => iterEinPS j.1)
                (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℚ[X])) := by
            rw [hp, hX]
      _ = algebraMap ℚ⟦X⟧ PSFrac
            (MvPolynomial.aeval (fun i : Fin (n + 1) => iterEinPS i.1) (p * MvPolynomial.X i)) := by
            rw [← RingHom.map_mul, ← map_mul]

private lemma aeval_poly_iterEinPS_zero :
    ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℚ[X]),
      MvPolynomial.aeval (fun i : Fin n => iterEinPS i.1) P = 0 → P = 0
  | 0, P, hP => by
    have hC : P = MvPolynomial.C (P.coeff 0) := MvPolynomial.eq_C_of_isEmpty P
    rw [hC, MvPolynomial.aeval_C] at hP
    have hcoe : algebraMap ℚ[X] ℚ⟦X⟧ (P.coeff 0) = ((P.coeff 0 : ℚ[X]) : ℚ⟦X⟧) := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.smul_def, mul_one]; rfl
    rw [hcoe] at hP
    have h0 : P.coeff 0 = 0 := coe_rat_poly_inj hP
    rw [hC, h0, map_zero]
  | n + 1, P, hP => by
    let S := toLastPoly n P
    let T : (Kbase n)[X] := S.map (evalLiftHom n)
    have hT : Polynomial.aeval (EL n) T = 0 := by
      rw [show T = (toLastPoly n P).map (evalLiftHom n) from rfl, aeval_toLastPoly, hP, map_zero]
    have hT0 : T = 0 := by
      cases n with
      | zero => exact EL_zero_transcendental_over_KX T hT
      | succ k => exact EL_succ_transcendental k T hT
    have hS0 : S = 0 := by
      rw [AddMonoidAlgebra.ext_iff, Finsupp.ext_iff]; intro j
      have hj := congrArg (fun R : (Kbase n)[X] => R.coeff j) hT0
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hj
      have hj' := Subtype.ext_iff.mp hj
      change algebraMap ℚ⟦X⟧ PSFrac
          (MvPolynomial.aeval (fun i : Fin n => iterEinPS i.1) (S.coeff j)) = 0 at hj'
      have hps0 : MvPolynomial.aeval (fun i : Fin n => iterEinPS i.1) (S.coeff j) = 0 :=
        (IsFractionRing.injective ℚ⟦X⟧ PSFrac) (by rw [hj', map_zero])
      exact aeval_poly_iterEinPS_zero n (S.coeff j) hps0
    rw [← fromLastPoly_toLastPoly n P]
    change fromLastPoly n S = 0
    rw [hS0, map_zero]

/-- For every `m : ℕ`, the iterated exponential-integral power series
`iterEinPS 0, ..., iterEinPS m` are algebraically independent over `ℚ[X]`. -/
theorem iterEinPS_algIndep (m : ℕ) :
    AlgebraicIndependent ℚ[X] (fun i : Fin (m + 1) => iterEinPS i.1) := by
  rw [algebraicIndependent_iff]
  exact aeval_poly_iterEinPS_zero (m + 1)

/- ### Section 6: Siegel–Shidlovskii Theorems and O3 Sharpness Control -/

/-- **Generalized Exponential-Integral E-Functions via Siegel–Shidlovskii (Complex).**
For every `m : ℕ` and every nonzero algebraic `α : ℂ`, the `m + 1` complex values
`iterEinC 0 α, ..., iterEinC m α` are algebraically independent over `ℚ`. -/
theorem algIndep_iterEin (m : ℕ) (α : ℂ) (hα0 : α ≠ 0) (hα : IsAlgebraic ℚ α) :
    AlgebraicIndependent ℚ (fun i : Fin (m + 1) => iterEinC i.1 α) := by
  have h := siegel_shidlovskii_alg_indep
    (fun i : Fin (m + 1) => iterEinPS i.1)
    (fun i => isEFunQ_iterEinPS i.1)
    Polynomial.X
    (iterEinA m)
    (iterEinB m)
    (iterEinPS_ode m)
    (iterEinPS_algIndep m)
    α hα hα0 (by simpa using hα0)
  have heq : (fun i : Fin (m + 1) => evalC (iterEinPS i.1) α) =
      (fun i : Fin (m + 1) => iterEinC i.1 α) := by
    funext i; exact evalC_iterEinPS i.1 α
  rwa [heq] at h

/-- **Generalized Exponential-Integral E-Functions via Siegel–Shidlovskii (Real).**
For every `m : ℕ` and every nonzero real algebraic `x : ℝ`, the `m + 1` real values
`iterEinR 0 x, ..., iterEinR m x` are algebraically independent over `ℚ`. -/
theorem algIndep_iterEin_real (m : ℕ) (x : ℝ) (hx0 : x ≠ 0) (hx : IsAlgebraic ℚ x) :
    AlgebraicIndependent ℚ (fun i : Fin (m + 1) => iterEinR i.1 x) := by
  have hC : AlgebraicIndependent ℚ (fun i : Fin (m + 1) => iterEinC i.1 (x : ℂ)) :=
    algIndep_iterEin m (x : ℂ) (Complex.ofReal_ne_zero.mpr hx0) (hx.algebraMap (A := ℂ))
  have hcomp : Complex.ofRealHom ∘ (fun i : Fin (m + 1) => iterEinR i.1 x) =
      (fun i : Fin (m + 1) => iterEinC i.1 (x : ℂ)) := by
    funext i; exact (iterEinC_ofReal i.1 x).symm
  refine AlgebraicIndependent.of_ringHom_of_comp_eq (RingHom.id ℚ) Complex.ofRealHom
    (by rwa [hcomp]) Function.injective_id (by ext q; simp)

/-- Every individual value `iterEinC k α` (`k : ℕ`, nonzero algebraic `α : ℂ`) is transcendental over `ℚ`. -/
theorem transcendental_iterEinC (k : ℕ) (α : ℂ) (hα0 : α ≠ 0) (hα : IsAlgebraic ℚ α) :
    Transcendental ℚ (iterEinC k α) :=
  (algIndep_iterEin k α hα0 hα).transcendental ⟨k, Nat.lt_succ_self k⟩

/-- Every individual real value `iterEinR k x` (`k : ℕ`, nonzero algebraic `x : ℝ`) is transcendental over `ℚ`. -/
theorem transcendental_iterEinR (k : ℕ) (x : ℝ) (hx0 : x ≠ 0) (hx : IsAlgebraic ℚ x) :
    Transcendental ℚ (iterEinR k x) :=
  (algIndep_iterEin_real k x hx0 hx).transcendental ⟨k, Nat.lt_succ_self k⟩

/-- In particular, for every `m : ℕ`, the real values `{iterEinR k 1 : k ≤ m}` at `x = 1`
(`e`, `φ_1(1) = Ei(1) - γ`, `φ_2(1) = ∑_{n ≥ 1} 1 / (n^2 * n.factorial)`, ...) are algebraically independent over `ℚ`. -/
theorem algIndep_iterEin_at_one (m : ℕ) :
    AlgebraicIndependent ℚ (fun i : Fin (m + 1) => iterEinR i.1 1) :=
  algIndep_iterEin_real m 1 one_ne_zero isAlgebraic_one

/-- O3 sharpness control: at `α = 0`, `iterEinC 0 0 = 1` is rational, so the family
`i ↦ iterEinC i.1 0` is not algebraically independent over `ℚ` for any `m : ℕ`. -/
theorem o3_iterEin_zero_not_algIndep (m : ℕ) :
    ¬ AlgebraicIndependent ℚ (fun i : Fin (m + 1) => iterEinC i.1 0) := by
  intro h
  have htr : Transcendental ℚ (iterEinC 0 0) := h.transcendental ⟨0, Nat.succ_pos m⟩
  have h1 : iterEinC 0 0 = 1 := by simp [iterEinC]
  rw [h1] at htr
  exact htr isAlgebraic_one

end PiTower.Round8IteratedExpIntegralAlgIndep
