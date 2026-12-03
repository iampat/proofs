import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Chebyshev
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Algebra.InfiniteSum.Real
import PiTower.Verified.Round8SiegelShidlovskiiAndBessel
/- Algebraic independence of `exp`, `-Ein(-·)`, `Si`, and `Cin` (Library mode, bearing `none`). -/

namespace PiTower.Round8ExpEinSiCinAlgIndep
noncomputable section
open scoped Polynomial PowerSeries
open PiTower.Round8EFunAlgebra (evalC IsEFunQ)
open PiTower.Round8ShidlovskiiLemma (Rform)

/- S1 -/

/-- Power series of `-Ein(-z) = sum_{k >= 1} z^k / (k * k.factorial)`. -/
def einPS : ℚ⟦X⟧ := PowerSeries.mk fun k => if k = 0 then 0 else 1 / ((k : ℚ) * (k.factorial : ℚ))
/-- Power series of `-Ein(z) = sum_{k >= 1} (-1)^k * z^k / (k * k.factorial)`. -/
def einNegPS : ℚ⟦X⟧ := PowerSeries.mk fun k => if k = 0 then 0 else (-1 : ℚ) ^ k / ((k : ℚ) * (k.factorial : ℚ))
/-- `einC z = -Ein(-z)` (DLMF 6.2.3: `Ein z = integral_0^z (1 - exp(-t)) / t dt`). -/
def einC (z : ℂ) : ℂ := ∑' k : ℕ, z ^ (k + 1) / (((k + 1 : ℕ) : ℂ) * (((k + 1).factorial : ℕ) : ℂ))
/-- Complex sine integral `Si(z)`. -/
def siC (z : ℂ) : ℂ := ∑' k : ℕ, (-1 : ℂ) ^ k * z ^ (2 * k + 1) / (((2 * k + 1 : ℕ) : ℂ) * (((2 * k + 1).factorial : ℕ) : ℂ))
/-- Complex cosine integral `Cin(z)`. -/
def cinC (z : ℂ) : ℂ := ∑' k : ℕ, (-1 : ℂ) ^ k * z ^ (2 * k + 2) / (((2 * k + 2 : ℕ) : ℂ) * (((2 * k + 2).factorial : ℕ) : ℂ))
/-- `einR x = -Ein(-x) = Ei(x) - gamma - log x` for `x > 0`. -/
def einR (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, if t = 0 then 1 else (Real.exp t - 1) / t
/-- Real sine integral `Si(x)`. -/
def siR (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, if t = 0 then 1 else Real.sin t / t
/-- Real cosine integral `Cin(x)`. -/
def cinR (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, if t = 0 then 0 else (1 - Real.cos t) / t

/- S2 -/
section S2
open PowerSeries PiTower.Round8EFunAlgebra
private def eQ (a : ℚ) : ℚ⟦X⟧ := mk fun k => a ^ k / (k.factorial : ℚ)
private lemma eQ0 : eQ 0 = 1 := by ext k; cases k <;> simp [eQ, coeff_one]
private lemma eQ1 : eQ 1 = exp ℚ := by ext k; simp [eQ, coeff_exp]
private lemma eQA (a b : ℚ) : eQ (a + b) = eQ a * eQ b := by
  ext k; rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (eQ a) * coeff j (eQ b))]
  simp only [eQ, coeff_mk]; rw [add_pow, Finset.sum_div]; refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hch : (k.factorial : ℚ) = (k.choose i : ℚ) * (i.factorial : ℚ) * ((k - i).factorial : ℚ) := by exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hik).symm
  rw [hch]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i), Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i)), Nat.cast_ne_zero.mpr (Nat.choose_pos hik).ne']
private lemma eQN (n : ℕ) : eQ (n : ℚ) = (exp ℚ) ^ n := by
  induction n with | zero => simp [eQ0] | succ n ih => rw [Nat.cast_succ, eQA, pow_succ, ih, eQ1]
private lemma dEQ (a : ℚ) : derivative (eQ a) = C a * eQ a := by
  ext k; rw [coeff_derivative, coeff_C_mul]; simp only [eQ, coeff_mk, Nat.factorial_succ, pow_succ']
  push_cast; field_simp [(by positivity : ((k : ℚ) + 1) ≠ 0), Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
private lemma xDE (s : ℤ) (f : ℚ⟦X⟧)
    (hf : ∀ k, coeff k f = if k = 0 then 0 else ((s ^ k : ℤ) : ℚ) / ((k : ℚ) * (k.factorial : ℚ))) :
    (X : ℚ⟦X⟧) * derivative f = eQ (s : ℚ) - 1 := by
  ext k; cases k with
  | zero => simp [eQ]
  | succ k =>
    rw [coeff_succ_X_mul, coeff_derivative, map_sub, coeff_one, hf (k + 1)]
    simp only [eQ, coeff_mk, Nat.succ_ne_zero, ↓reduceIte, Nat.factorial_succ]
    push_cast; field_simp [(by positivity : ((k : ℚ) + 1) ≠ 0), Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]; ring
private lemma xDP : (X : ℚ⟦X⟧) * derivative einPS = eQ 1 - 1 := xDE 1 einPS (fun k => by simp [einPS])
private lemma xDN : (X : ℚ⟦X⟧) * derivative einNegPS = eQ (-1) - 1 := xDE (-1) einNegPS (fun k => by simp [einNegPS])
private lemma efEZ (a : ℤ) : IsEFunQ (eQ (a : ℚ)) := by
  refine ⟨a.natAbs + 1, fun n => ⟨1, one_pos, Nat.one_le_pow _ _ (Nat.succ_pos _), fun k hk => ⟨a ^ k, ?_, ?_⟩⟩⟩
  · simp only [eQ, coeff_mk, Nat.cast_one, one_mul]; push_cast; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
  · rw [abs_pow]
    have hpow : |a| ^ k ≤ ((a.natAbs : ℤ) + 1) ^ k := pow_le_pow_left₀ (abs_nonneg a) (by rw [Int.abs_eq_natAbs]; exact Int.le_add_one le_rfl) k
    exact_mod_cast hpow.trans (pow_le_pow_right₀ (by omega) (by omega))
private lemma ePw {f : ℚ⟦X⟧} (hf : IsEFunQ f) (k : ℕ) : IsEFunQ (f ^ k) := by
  induction k with | zero => rw [pow_zero]; exact isEFunQ_one | succ k ih => rw [pow_succ]; exact ih.mul hf
private lemma vPw {f : ℚ⟦X⟧} (hf : IsEFunQ f) (k : ℕ) (z : ℂ) : evalC (f ^ k) z = evalC f z ^ k := by
  induction k with | zero => simp [evalC_one] | succ k ih => rw [pow_succ, pow_succ, evalC_mul (ePw hf k) hf z, ih]
private lemma lBd (n : ℕ) : n.lcmUpto ≤ 300 ^ n := by
  have hlog : Real.log (n.lcmUpto : ℝ) ≤ (Real.log 4 + 4) * (n : ℝ) := by rw [← Chebyshev.psi_eq_log_lcmUpto]; exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)
  have hexp : Real.exp (Real.log 4 + 4) ≤ (300 : ℝ) := by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4), show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    have h4 : Real.exp 1 ^ 4 ≤ (2.72 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_nonneg 1) (by linarith [Real.exp_one_lt_d9.le]) 4
    norm_num at h4 ⊢; linarith
  exact_mod_cast calc (n.lcmUpto : ℝ) = Real.exp (Real.log (n.lcmUpto : ℝ)) := (Real.exp_log (by exact_mod_cast Nat.lcmUpto_pos n)).symm
    _ ≤ Real.exp ((n : ℝ) * (Real.log 4 + 4)) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (Real.log 4 + 4) ^ n := Real.exp_nat_mul _ n
    _ ≤ (300 : ℝ) ^ n := pow_le_pow_left₀ (Real.exp_nonneg _) hexp n
private lemma eSg (s : ℤ) (hs : |s| = 1) (f : ℚ⟦X⟧)
    (hf : ∀ k : ℕ, coeff k f = if k = 0 then 0 else ((s ^ k : ℤ) : ℚ) / ((k : ℚ) * (k.factorial : ℚ))) : IsEFunQ f := by
  refine ⟨300, fun n => ⟨n.lcmUpto, Nat.lcmUpto_pos n, (lBd n).trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)), fun k hk => ?_⟩⟩
  by_cases hk0 : k = 0
  · subst hk0; exact ⟨0, by simp [hf 0], by simp⟩
  · obtain ⟨q, hq⟩ : k ∣ n.lcmUpto := Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hk0, hk⟩)
    refine ⟨s ^ k * (q : ℤ), ?_, ?_⟩
    · simp only [hf k, hk0, ↓reduceIte]; rw [(by exact_mod_cast hq : (n.lcmUpto : ℚ) = (k : ℚ) * (q : ℚ))]
      push_cast; field_simp [Nat.cast_ne_zero.mpr hk0, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
    · have hq_le : q ≤ n.lcmUpto := (one_mul q).symm.trans_le ((Nat.mul_le_mul_right q (Nat.pos_of_ne_zero hk0)).trans hq.symm.le)
      rw [abs_mul, abs_pow, hs, one_pow, one_mul, Int.abs_natCast]
      exact_mod_cast hq_le.trans ((lBd n).trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)))

/-- `einPS` is a strict rational `E`-function. -/
theorem isEFunQ_einPS : IsEFunQ einPS := eSg 1 (by decide) einPS (fun k => by simp [einPS])

/-- `einNegPS` is a strict rational `E`-function. -/
theorem isEFunQ_einNegPS : IsEFunQ einNegPS := eSg (-1) (by decide) einNegPS (fun k => by simp [einNegPS])
private lemma evEZ (a : ℤ) (z : ℂ) : evalC (eQ (a : ℚ)) z = Complex.exp ((a : ℂ) * z) := by
  unfold evalC; rw [Complex.exp_eq_exp_ℂ, ← (NormedSpace.expSeries_div_hasSum_exp ((a : ℂ) * z)).tsum_eq]
  exact tsum_congr fun k => by simp only [eQ, coeff_mk]; push_cast; rw [mul_pow]; ring

/-- `evalC einPS z = einC z`. -/
theorem evalC_einPS (z : ℂ) : evalC einPS z = einC z := by
  unfold evalC einC; rw [(isEFunQ_einPS.summable z).of_norm.tsum_eq_zero_add]
  simp only [einPS, coeff_mk, ↓reduceIte, Rat.cast_zero, zero_mul, zero_add, Nat.succ_ne_zero]; exact tsum_congr fun k => by push_cast; ring

/-- `evalC einNegPS z = einC (-z)`. -/
theorem evalC_einNegPS (z : ℂ) : evalC einNegPS z = einC (-z) := by
  unfold evalC einC; rw [(isEFunQ_einNegPS.summable z).of_norm.tsum_eq_zero_add]
  simp only [einNegPS, coeff_mk, ↓reduceIte, Rat.cast_zero, zero_mul, zero_add, Nat.succ_ne_zero]; exact tsum_congr fun k => by push_cast; rw [neg_pow z (k + 1)]; ring
end S2

/- S3 -/
section
open Complex (I I_sq norm_natCast)
private lemma sEN (z : ℂ) :
    Summable fun k : ℕ => ‖z ^ (k + 1) / (((k + 1 : ℕ) : ℂ) * (((k + 1).factorial : ℕ) : ℂ))‖ := by
  refine ((Real.summable_pow_div_factorial ‖z‖).mul_left ‖z‖).of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
  rw [norm_div, norm_pow, norm_mul, norm_natCast, norm_natCast]
  have hden : (k.factorial : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (((k + 1).factorial : ℕ) : ℝ) := by
    exact_mod_cast (Nat.factorial_le (Nat.le_succ k)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))
  calc ‖z‖ ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (((k + 1).factorial : ℕ) : ℝ))
      ≤ ‖z‖ ^ (k + 1) / (k.factorial : ℝ) := div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg z) _) (by exact_mod_cast Nat.factorial_pos k) hden
    _ = ‖z‖ * (‖z‖ ^ k / (k.factorial : ℝ)) := by rw [pow_succ']; ring

/-- `einC (I * z) = I * siC z - cinC z`. -/
theorem einC_mul_I (z : ℂ) : einC (I * z) = I * siC z - cinC z := by
  let f : ℕ → ℂ := fun n => (I * z) ^ (n + 1) / (((n + 1 : ℕ) : ℂ) * (((n + 1).factorial : ℕ) : ℂ))
  have hf : Summable f := (sEN (I * z)).of_norm
  have hsplit := tsum_even_add_odd (hf.comp_injective fun _ _ h => by omega) (hf.comp_injective fun _ _ h => by omega)
  have hev : (∑' k, f (2 * k)) = I * siC z := by
    unfold siC; rw [← tsum_mul_left]; exact tsum_congr fun k => by dsimp only [f]; rw [mul_pow, pow_succ', pow_mul I 2 k, I_sq]; ring
  have hodd : (∑' k, f (2 * k + 1)) = -cinC z := by
    unfold cinC; rw [← tsum_neg]; exact tsum_congr fun k => by
      dsimp only [f]; rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, mul_pow, pow_mul I 2 (k + 1), I_sq, pow_succ']; ring
  change ∑' n, f n = I * siC z - cinC z; rw [← hsplit, hev, hodd, sub_eq_add_neg]

/-- `einC (-(I * z)) = -(I * siC z) - cinC z`. -/
theorem einC_neg_mul_I (z : ℂ) : einC (-(I * z)) = -(I * siC z) - cinC z := by
  have hsi : siC (-z) = -siC z := by
    unfold siC; rw [← tsum_neg]; exact tsum_congr fun k => by
      rw [neg_pow z (2 * k + 1), show (-1 : ℂ) ^ (2 * k + 1) = -1 by rw [pow_succ', pow_mul]; norm_num]; ring
  have hcin : cinC (-z) = cinC z := by
    unfold cinC; exact tsum_congr fun k => by
      rw [neg_pow z (2 * k + 2), show (-1 : ℂ) ^ (2 * k + 2) = 1 by rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul]; norm_num]; ring
  rw [show -(I * z) = I * (-z) by ring, einC_mul_I (-z), hsi, hcin]; ring
end
section
open Real Metric
private lemma rIS (f : ℝ → ℝ) (c : ℕ → ℝ) (p : ℕ → ℕ) (hp : ∀ k, 1 ≤ p k)
    (x : ℝ) (u : ℕ → ℝ) (hu : Summable u) (hint : ∀ t, (∑' k, c k * t ^ (p k - 1)) = f t)
    (hbnd : ∀ (k : ℕ) (y : ℝ), |y| < |x| + 1 → ‖c k * y ^ (p k - 1)‖ ≤ u k) :
    (∫ t in (0 : ℝ)..x, f t) = ∑' k, c k * x ^ (p k) / (p k : ℝ) := by
  let R := |x| + 1
  have hbnd' : ∀ k, ∀ y ∈ ball (0 : ℝ) R, ‖c k * y ^ (p k - 1)‖ ≤ u k := fun k y hy =>
    hbnd k y (by simpa [mem_ball, dist_zero_right, norm_eq_abs] using hy)
  have huIcc : Set.uIcc (0 : ℝ) x ⊆ ball (0 : ℝ) R := fun t ht => by
    rw [mem_ball, dist_zero_right, norm_eq_abs]
    rcases Set.mem_uIcc.mp ht with ⟨h0t, hx⟩ | ⟨hx, h0t⟩
    · rw [abs_of_nonneg h0t]; exact hx.trans_lt (lt_of_le_of_lt (le_abs_self x) (lt_add_one |x|))
    · rw [abs_of_nonpos h0t]; exact (neg_le_neg hx).trans_lt (lt_of_le_of_lt (neg_le_abs x) (lt_add_one |x|))
  have hcont_ball : ContinuousOn (fun y : ℝ => ∑' k, c k * y ^ (p k - 1)) (ball (0 : ℝ) R) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_tsum (fun k => continuous_const.mul (continuous_subtype_val.pow (p k - 1))) hu (fun k y => hbnd' k y.1 y.2)
  have hcont : ContinuousOn f (Set.uIcc 0 x) := by
    rw [show f = fun t => ∑' k, c k * t ^ (p k - 1) from funext fun t => (hint t).symm]; exact hcont_ball.mono huIcc
  have hg0 : Summable (fun k => c k * (0 : ℝ) ^ (p k) / (p k : ℝ)) := summable_of_ne_finset_zero (s := ∅) fun k _ => by simp [Nat.pos_iff_ne_zero.mp (hp k)]
  have hderiv : ∀ t ∈ Set.uIcc 0 x, HasDerivAt (fun z => ∑' k, c k * z ^ (p k) / (p k : ℝ)) (f t) t := fun t ht => by
    have hts := hasDerivAt_tsum_of_isPreconnected hu isOpen_ball isPreconnected_ball
      (fun k y _ => (((hasDerivAt_pow (p k) y).const_mul (c k)).div_const (p k : ℝ)).congr_deriv (by
        field_simp [Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (hp k))])) hbnd' (by simpa [mem_ball] using (by positivity : 0 < R)) hg0 (huIcc ht)
    rwa [hint t] at hts
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable, show (∑' k, c k * (0 : ℝ) ^ (p k) / (p k : ℝ)) = 0 by simp [Nat.pos_iff_ne_zero.mp (hp _)], sub_zero]
private lemma eEq (t : ℝ) : (∑' k : ℕ, (1 / ((k + 1).factorial : ℝ)) * t ^ k) = if t = 0 then 1 else (exp t - 1) / t := by
  by_cases ht : t = 0
  · subst ht; simp only [↓reduceIte]; rw [tsum_eq_single 0] <;> [norm_num; (intro k hk; simp [hk])]
  · simp only [ht, ↓reduceIte]
    have hsum : HasSum (fun n : ℕ => t ^ n / (n.factorial : ℝ)) (exp t) := by rw [exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp t
    have hsplit := hsum.tsum_eq; rw [hsum.summable.tsum_eq_zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hsplit
    have hmul : t⁻¹ * (∑' k : ℕ, t ^ (k + 1) / (((k + 1).factorial : ℕ) : ℝ)) = (exp t - 1) / t := by
      rw [show (∑' k : ℕ, t ^ (k + 1) / (((k + 1).factorial : ℕ) : ℝ)) = exp t - 1 by linarith]; ring
    rw [← hmul, ← tsum_mul_left]; exact tsum_congr fun k => by rw [pow_succ']; field_simp [ht]
private lemma sEq (t : ℝ) : (∑' k : ℕ, ((-1 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ)) * t ^ (2 * k)) = if t = 0 then 1 else sin t / t := by
  by_cases ht : t = 0
  · subst ht; simp only [↓reduceIte]; rw [tsum_eq_single 0] <;> [norm_num; (intro k hk; simp [hk])]
  · simp only [ht, ↓reduceIte]
    have hmul : t⁻¹ * (∑' k : ℕ, (-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) = sin t / t := by rw [(hasSum_sin t).tsum_eq]; ring
    rw [← hmul, ← tsum_mul_left]; exact tsum_congr fun k => by rw [pow_succ']; field_simp [ht]
private lemma cEq (t : ℝ) : (∑' k : ℕ, ((-1 : ℝ) ^ k / ((2 * k + 2).factorial : ℝ)) * t ^ (2 * k + 1)) = if t = 0 then 0 else (1 - cos t) / t := by
  by_cases ht : t = 0
  · subst ht; simp
  · simp only [ht, ↓reduceIte]
    have hsum := hasSum_cos t; have hcos := hsum.tsum_eq; rw [hsum.summable.tsum_eq_zero_add] at hcos
    simp only [pow_zero, mul_zero, Nat.factorial_zero, Nat.cast_one, one_mul, div_one] at hcos
    have hneg : ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * t ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ) =
        -(∑' k : ℕ, (-1 : ℝ) ^ k * t ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ)) := by
      rw [← tsum_neg]; exact tsum_congr fun k => by rw [pow_succ', show 2 * (k + 1) = 2 * k + 2 by omega]; ring
    have hmul : t⁻¹ * (∑' k : ℕ, (-1 : ℝ) ^ k * t ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ)) = (1 - cos t) / t := by
      rw [show ∑' k : ℕ, (-1 : ℝ) ^ k * t ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ) = 1 - cos t by linarith]; ring
    rw [← hmul, ← tsum_mul_left]; exact tsum_congr fun k => by rw [pow_succ']; field_simp [ht]; ring
private lemma fBd {d k m : ℕ} (hk : k ≤ d) {R y s : ℝ} (hR : 0 < R) (hy : |y| < R) (hs : |s| = 1) :
    ‖(s ^ k / (d.factorial : ℝ)) * y ^ m‖ ≤ R ^ m / (k.factorial : ℝ) := by
  rw [norm_mul, norm_div, norm_pow, norm_eq_abs, hs, one_pow, norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < (d.factorial : ℝ)), norm_pow, norm_eq_abs, one_div_mul_eq_div]
  exact div_le_div₀ (pow_nonneg hR.le m) (pow_le_pow_left₀ (abs_nonneg y) hy.le m) (by exact_mod_cast Nat.factorial_pos k) (by exact_mod_cast Nat.factorial_le hk)

/-- `einC (x : ℂ) = (einR x : ℂ)`. -/
theorem einC_ofReal_eq_einR (x : ℝ) : einC (x : ℂ) = (einR x : ℂ) := by
  rw [show einR x = ∑' k : ℕ, (1 / ((k + 1).factorial : ℝ)) * x ^ (k + 1) / ((k + 1 : ℕ) : ℝ) from
    rIS _ _ (fun k => k + 1) (fun _ => Nat.le_add_left 1 _) x _ (summable_pow_div_factorial _) eEq fun k y hy => by
      rw [Nat.add_sub_cancel]; simpa using fBd (Nat.le_succ k) (by positivity : 0 < |x| + 1) hy (by norm_num : |(1 : ℝ)| = 1), Complex.ofReal_tsum]
  unfold einC; exact tsum_congr fun k => by push_cast; field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k), Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))]

/-- `siC (x : ℂ) = (siR x : ℂ)`. -/
theorem siC_ofReal_eq_siR (x : ℝ) : siC (x : ℂ) = (siR x : ℂ) := by
  rw [show siR x = ∑' k : ℕ, ((-1 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ)) * x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) from
    rIS _ _ (fun k => 2 * k + 1) (fun _ => Nat.le_add_left 1 _) x _ (summable_pow_div_factorial _) sEq fun k y hy => by
      rw [Nat.add_sub_cancel, ← pow_mul]; exact fBd (by omega) (by positivity : 0 < |x| + 1) hy (by norm_num), Complex.ofReal_tsum]
  unfold siC; exact tsum_congr fun k => by push_cast; field_simp [Nat.cast_ne_zero.mpr (by omega : 2 * k + 1 ≠ 0), Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k + 1))]

/-- `cinC (x : ℂ) = (cinR x : ℂ)`. -/
theorem cinC_ofReal_eq_cinR (x : ℝ) : cinC (x : ℂ) = (cinR x : ℂ) := by
  let R := |x| + 1
  rw [show cinR x = ∑' k : ℕ, ((-1 : ℝ) ^ k / ((2 * k + 2).factorial : ℝ)) * x ^ (2 * k + 2) / ((2 * k + 2 : ℕ) : ℝ) from
    rIS _ _ (fun k => 2 * k + 2) (fun _ => by omega) x (fun k => R * ((R ^ 2) ^ k / (k.factorial : ℝ)))
      ((summable_pow_div_factorial (R ^ 2)).mul_left R) cEq fun k y hy => by
        have hRpow : R * ((R ^ 2) ^ k / (k.factorial : ℝ)) = R ^ (2 * k + 1) / (k.factorial : ℝ) := by rw [← pow_mul, pow_succ']; ring
        rw [show 2 * k + 2 - 1 = 2 * k + 1 by omega, hRpow]; exact fBd (by omega) (by positivity) hy (by norm_num), Complex.ofReal_tsum]
  unfold cinC; exact tsum_congr fun k => by push_cast; field_simp [Nat.cast_ne_zero.mpr (by omega : 2 * k + 2 ≠ 0), Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k + 2))]
end

/- S4 -/
private lemma cPI : Function.Injective (fun p : ℚ[X] => (p : ℚ⟦X⟧)) := fun p q hp => by ext n; simpa only [Polynomial.coeff_coe] using congrArg (PowerSeries.coeff n) hp
private lemma dCP (p : ℚ[X]) : PowerSeries.derivative (p : ℚ⟦X⟧) = (Polynomial.derivative p : ℚ⟦X⟧) := by ext n; simp [PowerSeries.coeff_derivative, Polynomial.coeff_derivative]
private def pD (a : ℚ) (p : ℚ[X]) : ℚ[X] := Polynomial.derivative p + Polynomial.C a * p
private lemma iC (a : ℚ) (p : ℚ[X]) :
    ∀ k : ℕ, (PowerSeries.derivative)^[k] ((p : ℚ⟦X⟧) * eQ a) = (((pD a)^[k] p : ℚ[X]) : ℚ⟦X⟧) * eQ a
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', iC a p k, PowerSeries.derivative.leibniz, dCP, dEQ, smul_eq_mul, smul_eq_mul, ← Polynomial.coe_C]
    rw [show ↑((pD a)^[k] p) * (↑(Polynomial.C a) * eQ a) + eQ a * ↑(Polynomial.derivative ((pD a)^[k] p)) =
      (↑(Polynomial.derivative ((pD a)^[k] p)) + ↑(Polynomial.C a * (pD a)^[k] p)) * eQ a by rw [Polynomial.coe_mul]; ring, ← Polynomial.coe_add, Function.iterate_succ_apply']; rfl
private lemma pD0 {a : ℚ} (ha : a ≠ 0) {p : ℚ[X]} (hp : p ≠ 0) : pD a p ≠ 0 := fun h0 => by
  have hc := congrArg (fun r : ℚ[X] => r.coeff p.natDegree) h0
  have hd : (Polynomial.derivative p).coeff p.natDegree = 0 := by
    by_cases hdeg : p.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.derivative_C, Polynomial.coeff_zero]
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (Polynomial.natDegree_derivative_lt hdeg)
  simp only [pD, Polynomial.coeff_add, hd, zero_add, Polynomial.coeff_C_mul, Polynomial.coeff_zero] at hc
  exact absurd hc (mul_ne_zero ha (Polynomial.leadingCoeff_ne_zero.mpr hp))
private lemma iDO {a : ℚ} (ha : a ≠ 0) {p : ℚ[X]} (hp : p ≠ 0) : ∀ k : ℕ, (pD a)^[k] p ≠ 0
  | 0 => hp | k + 1 => by rw [Function.iterate_succ_apply']; exact pD0 ha (iDO ha hp k)
section
open Finset
private lemma eIA : ∀ (n : ℕ) (S : Finset ℚ), S.card = n → ∀ (c : ℚ → ℚ[X]), (∑ a ∈ S, (c a : ℚ⟦X⟧) * eQ a) = 0 → ∀ a ∈ S, c a = 0
  | 0, S, hcard, _, _ => fun a ha => by rw [card_eq_zero.mp hcard] at ha; exact absurd ha (notMem_empty a)
  | n + 1, S, hcard, c, hsum => by
    classical
    obtain ⟨a₀, ha₀⟩ := card_pos.mp (by omega : 0 < S.card)
    let S' := S.erase a₀; have ha₀' : a₀ ∉ S' := notMem_erase a₀ S
    have hcard' : S'.card = n := by have h := card_erase_add_one ha₀; change S'.card + 1 = S.card at h; omega
    have hS : S = insert a₀ S' := (insert_erase ha₀).symm; rw [hS] at hsum
    have hmul : (c a₀ : ℚ⟦X⟧) + ∑ b ∈ S'.image (· + -a₀), (c (b + a₀) : ℚ⟦X⟧) * eQ b = 0 := by
      have h1 := congrArg (· * eQ (-a₀)) hsum
      rw [zero_mul, sum_insert ha₀', add_mul, mul_assoc, ← eQA, add_neg_cancel, eQ0, mul_one, sum_mul] at h1
      rw [← h1]; congr 1; rw [sum_image (fun _ _ _ _ h => by linarith)]; exact sum_congr rfl fun a _ => by rw [mul_assoc, ← eQA, show a + -a₀ + a₀ = a by ring]
    let D : Module.End ℚ ℚ⟦X⟧ := PowerSeries.derivative.toLinearMap; let k : ℕ := (c a₀).natDegree + 1
    have hk0 : (D ^ k) (c a₀ : ℚ⟦X⟧) = 0 := by
      rw [pow_apply_eq_iterate]; have h' := iC 0 (c a₀) k
      rw [eQ0, mul_one] at h'; change D^[k] (c a₀ : ℚ⟦X⟧) = _ at h'
      have hpop : pD 0 = Polynomial.derivative := by ext p j; simp [pD]
      rw [h', hpop, Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self _), Polynomial.coe_zero, zero_mul]
    have hder := congrArg (D ^ k) hmul; rw [map_zero, map_add, map_sum, hk0, zero_add] at hder
    have hsum' : ∑ b ∈ S'.image (· + -a₀), (((pD b)^[k] (c (b + a₀)) : ℚ[X]) : ℚ⟦X⟧) * eQ b = 0 := by
      rw [← hder]; exact sum_congr rfl fun b _ => by rw [pow_apply_eq_iterate]; exact (iC b _ k).symm
    have hcS' : ∀ a ∈ S', c a = 0 := fun a ha => by
      have hres := eIA n (S'.image (· + -a₀)) (by rw [card_image_of_injective S' (fun _ _ h => by linarith), hcard'])
        (fun b => (pD b)^[k] (c (b + a₀))) hsum' (a + -a₀) (mem_image_of_mem _ ha)
      rw [show a + -a₀ + a₀ = a by ring] at hres
      exact by_contradiction fun hca => iDO (fun heq => ha₀' (by convert ha; linarith)) hca k hres
    intro a ha; rw [hS] at ha; rcases mem_insert.mp ha with rfl | haS'
    · have h0 : (c a : ℚ⟦X⟧) * eQ a = 0 := by rw [sum_insert ha₀', sum_eq_zero (fun x hx => by rw [hcS' x hx, Polynomial.coe_zero, zero_mul]), add_zero] at hsum; exact hsum
      have h1 := congrArg (· * eQ (-a)) h0; rw [mul_assoc, ← eQA, add_neg_cancel, eQ0, mul_one, zero_mul] at h1; exact cPI h1
    · exact hcS' a haS'
end
private lemma eInd (S : Finset ℚ) (c : ℚ → ℚ[X]) (hsum : (∑ a ∈ S, (c a : ℚ⟦X⟧) * eQ a) = 0) : ∀ a ∈ S, c a = 0 :=
  eIA S.card S rfl c hsum
private abbrev L := FractionRing ℚ⟦X⟧
section
open Localization PowerSeries
private def dL : L → L := fun x =>
  liftOn x (fun a b => mk (derivative a * b.1 - a * derivative b.1) (b * b))
    (fun {a c} {b d} hr => by
      rw [mk_eq_mk_iff, r_iff_exists]; rw [r_iff_exists] at hr; obtain ⟨u, hu⟩ := hr
      have hbd : d.1 * a = b.1 * c := mul_left_cancel₀ (nonZeroDivisors.coe_ne_zero u) hu
      have hder := congrArg derivative hbd
      rw [derivative.leibniz, derivative.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hder
      refine ⟨1, ?_⟩; simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul]
      linear_combination (b.1 * d.1) * hder - (derivative b.1 * d.1 + b.1 * derivative d.1) * (sub_eq_zero.mpr hbd))
private lemma dMk (a : ℚ⟦X⟧) (b : nonZeroDivisors ℚ⟦X⟧) :
    dL (mk a b) = mk (derivative a * b.1 - a * derivative b.1) (b * b) := liftOn_mk _ _ a b
private lemma dLA (f : ℚ⟦X⟧) : dL (algebraMap ℚ⟦X⟧ L f) = algebraMap ℚ⟦X⟧ L (derivative f) := by
  rw [← mk_one_eq_algebraMap, dMk, ← mk_one_eq_algebraMap]; simp only [OneMemClass.coe_one, mul_one, Derivation.map_one_eq_zero, mul_zero, sub_zero]
private lemma dL0 : dL 0 = 0 := by rw [← map_zero (algebraMap ℚ⟦X⟧ L), dLA, map_zero, map_zero]
private lemma dL1 : dL 1 = 0 := by rw [← map_one (algebraMap ℚ⟦X⟧ L), dLA, Derivation.map_one_eq_zero, map_zero]
private lemma dAd (x y : L) : dL (x + y) = dL x + dL y := by
  refine induction_on₂ x y fun ⟨a, b⟩ ⟨c, d⟩ => ?_
  change dL (mk a b + mk c d) = dL (mk a b) + dL (mk c d)
  rw [add_mk, dMk, dMk, dMk, add_mk, mk_eq_mk_iff, r_iff_exists]
  refine ⟨1, ?_⟩; simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, map_add, derivative.leibniz, smul_eq_mul]; ring
private lemma dLM (x y : L) : dL (x * y) = dL x * y + x * dL y := by
  refine induction_on₂ x y fun ⟨a, b⟩ ⟨c, d⟩ => ?_
  change dL (mk a b * mk c d) = dL (mk a b) * mk c d + mk a b * dL (mk c d)
  rw [mk_mul, dMk, dMk, dMk, mk_mul, mk_mul, add_mk, mk_eq_mk_iff, r_iff_exists]
  refine ⟨1, ?_⟩; simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, derivative.leibniz, smul_eq_mul]; ring
end
private lemma dLD (x y : L) : dL (x / y) = (dL x * y - x * dL y) / y ^ 2 := by
  by_cases hy : y = 0; · subst hy; simp [dL0]
  · have h := congrArg (· * y) (dLM (x / y) y)
    rw [div_mul_cancel₀ _ hy, add_mul, mul_right_comm (x / y) (dL y) y, div_mul_cancel₀ _ hy] at h
    rw [eq_div_iff (pow_ne_zero 2 hy)]; linear_combination -h
private lemma dLP (x : L) : ∀ n : ℕ, dL (x ^ n) = (n : L) * x ^ (n - 1) * dL x
  | 0 => by simp [dL1]
  | n + 1 => by rw [pow_succ', dLM, dLP x n, Nat.add_sub_cancel]; cases n with | zero => simp | succ m => push_cast; rw [pow_succ]; ring
private def xL : L := algebraMap ℚ⟦X⟧ L PowerSeries.X
private def eL : L := algebraMap ℚ⟦X⟧ L (PowerSeries.exp ℚ)
private def uP : L := algebraMap ℚ⟦X⟧ L einPS
private def uM : L := algebraMap ℚ⟦X⟧ L einNegPS
private lemma xL0 : xL ≠ 0 := fun h => by
  have h0 : (PowerSeries.X : ℚ⟦X⟧) = 0 := IsFractionRing.injective ℚ⟦X⟧ L (by simp [xL] at h)
  simpa using congrArg (PowerSeries.coeff 1) h0
private lemma eL0 : eL ≠ 0 := fun h => by
  rw [eL, ← map_zero (algebraMap ℚ⟦X⟧ L)] at h
  simpa [PowerSeries.coeff_exp] using congrArg (PowerSeries.coeff 0) (IsFractionRing.injective ℚ⟦X⟧ L h)
private lemma dLeL : dL eL = eL := by rw [eL, dLA, PowerSeries.derivative_exp]
private lemma dLuP : dL uP = (eL - 1) / xL := by
  have h := congrArg (algebraMap ℚ⟦X⟧ L) xDP
  rw [map_mul, map_sub, map_one, eQ1, ← dLA] at h
  change xL * dL uP = eL - 1 at h; rw [eq_div_iff xL0, mul_comm, h]
private lemma dLuM : dL uM = (eL⁻¹ - 1) / xL := by
  have he : algebraMap ℚ⟦X⟧ L (eQ (-1)) = eL⁻¹ := eq_inv_of_mul_eq_one_left <| by
    rw [eL, ← eQ1, ← map_mul, ← eQA, neg_add_cancel, eQ0, map_one]
  have h := congrArg (algebraMap ℚ⟦X⟧ L) xDN
  rw [map_mul, map_sub, map_one, he, ← dLA] at h
  change xL * dL uM = eL⁻¹ - 1 at h; rw [eq_div_iff xL0, mul_comm, h]
section S4
open IntermediateField
open Polynomial hiding notMem_support_iff coe_zero coe_one coe_add coe_mul coe_sub
private abbrev F₀ : Subfield L := (adjoin ℚ {xL}).toSubfield
private abbrev K₀ : Subfield L := (adjoin (↥F₀) {eL}).toSubfield
private lemma aeX (p : ℚ[X]) : aeval xL p = algebraMap ℚ⟦X⟧ L (p : ℚ⟦X⟧) := by
  induction p using Polynomial.induction_on with
  | C a => rw [aeval_C, coe_C, IsScalarTower.algebraMap_apply ℚ ℚ⟦X⟧ L]; rfl
  | add p q hp hq => simp only [map_add, Polynomial.coe_add, hp, hq]
  | monomial n a ih => rw [pow_succ, ← mul_assoc, map_mul, ih, aeval_X, xL, ← map_mul, ← coe_X, ← Polynomial.coe_mul]
private lemma aXI {p : ℚ[X]} (hp : aeval xL p = 0) : p = 0 := by
  rw [aeX, ← map_zero (algebraMap ℚ⟦X⟧ L)] at hp; exact cPI (IsFractionRing.injective ℚ⟦X⟧ L hp)
private lemma aMm {K : Type*} [Field K] [Algebra K L] (α : L) (P : K[X]) :
    aeval α P ∈ adjoin K {α} := (mem_adjoin_simple_iff K _).mpr ⟨P, 1, by simp⟩
private lemma xMF : xL ∈ F₀ := mem_adjoin_simple_self ℚ xL
private lemma cPF (p : ℚ[X]) : algebraMap ℚ⟦X⟧ L (p : ℚ⟦X⟧) ∈ F₀ := by rw [← aeX]; exact aMm xL p
private lemma fDL : ∀ x ∈ F₀, dL x ∈ F₀ := fun x hx => by
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff ℚ x).mp hx
  rw [hrs, dLD, aeX, aeX, dLA, dLA, dCP, dCP, ← aeX, ← aeX, ← aeX, ← aeX]
  exact F₀.div_mem (F₀.sub_mem (F₀.mul_mem (aMm xL _) (aMm xL _)) (F₀.mul_mem (aMm xL _) (aMm xL _))) (F₀.pow_mem (aMm xL _) 2)
private def dPC (P : (↥F₀)[X]) : (↥F₀)[X] := ∑ k ∈ P.support, monomial k ⟨dL (P.coeff k : L), fDL _ (P.coeff k).2⟩
private lemma cDC (P : (↥F₀)[X]) (k : ℕ) : ((dPC P).coeff k : L) = dL (P.coeff k : L) := by
  classical
  unfold dPC; rw [← lcoeff_apply, map_sum]; simp only [lcoeff_apply, coeff_monomial_apply]; rw [Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · rw [mem_support_iff, not_not] at hk; rw [hk, ZeroMemClass.coe_zero, dL0]
private lemma dCC (c : ↥F₀) : dPC (C c) = C ⟨dL c.1, fDL _ c.2⟩ := by
  ext k; rw [cDC]; cases k with | zero => rw [coeff_C_zero, coeff_C_zero] | succ _ => rw [coeff_C_succ, coeff_C_succ, ZeroMemClass.coe_zero, dL0]
private lemma dPA (P Q : (↥F₀)[X]) : dPC (P + Q) = dPC P + dPC Q := by ext k; simp only [coeff_add, Subfield.coe_add, cDC, dAd]
private lemma dCX (P : (↥F₀)[X]) : dPC (P * X) = dPC P * X := by
  ext k; rw [cDC]; cases k with | zero => rw [mul_coeff_zero, mul_coeff_zero, coeff_X_zero, mul_zero, mul_zero, ZeroMemClass.coe_zero, dL0] | succ _ => rw [coeff_mul_X, coeff_mul_X, cDC]
private lemma dAP (P : (↥F₀)[X]) : dL (aeval eL P) = aeval eL (dPC P) + aeval eL (derivative P) * dL eL := by
  induction P using Polynomial.induction_on with
  | C c => rw [aeval_C, dCC, derivative_C, map_zero, zero_mul, add_zero, aeval_C]; rfl
  | add P Q hP hQ => simp only [map_add, dAd, dPA, hP, hQ]; ring
  | monomial n c ih =>
    rw [pow_succ, ← mul_assoc, map_mul, dLM, ih, aeval_X, dCX]; simp only [derivative_mul, derivative_X, mul_one, map_add, map_mul, aeval_X]; ring
section S4a
open Finset hiding coe_zero coe_one coe_add coe_mul coe_sub coe_div
section
open EuclideanDomain (gcdA gcdB gcd_eq_gcd_ab)
private lemma aCp {K : Type*} [Field K] [Algebra K L] (α : L) (hinj : ∀ P : K[X], aeval α P = 0 → P = 0)
    {x : L} (hx : x ∈ adjoin K {α}) : ∃ P Q : K[X], Q.Monic ∧ IsCoprime P Q ∧ x = aeval α P / aeval α Q := by
  classical
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff K x).mp hx
  by_cases hs0 : s = 0
  · exact ⟨0, 1, monic_one, isCoprime_zero_left.mpr isUnit_one, by simp [hrs, hs0]⟩
  · let g := EuclideanDomain.gcd r s
    have hg0 : g ≠ 0 := fun hg => hs0 (zero_dvd_iff.mp (hg ▸ EuclideanDomain.gcd_dvd_right r s))
    obtain ⟨P₀, hPr⟩ := EuclideanDomain.gcd_dvd_left r s; obtain ⟨Q₀, hQr⟩ := EuclideanDomain.gcd_dvd_right r s
    have hPr' : r = g * P₀ := hPr; have hQr' : s = g * Q₀ := hQr
    have hcop : IsCoprime P₀ Q₀ := ⟨gcdA r s, gcdB r s, mul_left_cancel₀ hg0 <| by
      calc g * (gcdA r s * P₀ + gcdB r s * Q₀) = (g * P₀) * gcdA r s + (g * Q₀) * gcdB r s := by ring
        _ = r * gcdA r s + s * gcdB r s := by rw [← hPr', ← hQr']
        _ = g * 1 := by rw [mul_one]; exact (gcd_eq_gcd_ab r s).symm⟩
    have hQ0 : Q₀ ≠ 0 := fun hq => hs0 (by rw [hQr', hq, mul_zero])
    let c : K := Q₀.leadingCoeff⁻¹; have hc : c ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hQ0)
    refine ⟨C c * P₀, C c * Q₀, by rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hQ0)], ?_, ?_⟩
    · obtain ⟨u, v, huv⟩ := hcop; exact ⟨C c⁻¹ * u, C c⁻¹ * v, by rw [show (C c⁻¹ * u) * (C c * P₀) + (C c⁻¹ * v) * (C c * Q₀) = C (c⁻¹ * c) * (u * P₀ + v * Q₀) by rw [C_mul]; ring, inv_mul_cancel₀ hc, map_one, huv, mul_one]⟩
    · have haeg : aeval α g ≠ 0 := fun h => hg0 (hinj g h); have haec : aeval α (C c) ≠ 0 := fun h => hc (C_eq_zero.mp (hinj _ h))
      rw [hrs, show aeval α r / aeval α s = aeval α P₀ / aeval α Q₀ by rw [hPr', hQr', map_mul, map_mul, mul_div_mul_left _ _ haeg], map_mul, map_mul, mul_div_mul_left _ _ haec]
end
private lemma aEI {P : (↥F₀)[X]} (hP : aeval eL P = 0) : P = 0 := by
  classical
  have hrep : ∀ k, ∃ r s : ℚ[X], s ≠ 0 ∧ (P.coeff k : L) = aeval xL r / aeval xL s :=
    fun k => let ⟨r, s, hs, _, hrs⟩ := aCp xL (fun _ => aXI) (P.coeff k).2; ⟨r, s, hs.ne_zero, hrs⟩
  choose r s hs hrs using hrep; let D : ℚ[X] := ∏ k ∈ P.support, s k
  have hprod : ∑ k ∈ P.support, aeval xL (r k * ∏ j ∈ P.support.erase k, s j) * eL ^ k = 0 := by
    have h1 := congrArg (aeval xL D * ·) hP; rw [mul_zero] at h1; conv_lhs at h1 => arg 2; rw [P.as_sum_support, map_sum]
    rw [mul_sum] at h1; rw [← h1]; refine sum_congr rfl fun k hk => ?_
    have hsk : aeval xL (s k) ≠ 0 := fun h => hs k (aXI h)
    rw [aeval_monomial]; change aeval xL (r k * ∏ j ∈ P.support.erase k, s j) * eL ^ k = aeval xL D * ((P.coeff k : L) * eL ^ k)
    have hDk : D = s k * ∏ j ∈ P.support.erase k, s j := (mul_prod_erase P.support s hk).symm
    rw [hrs k, hDk, map_mul, map_mul]; field_simp [hsk]
  have hser : ∑ k ∈ P.support, ((r k * ∏ j ∈ P.support.erase k, s j : ℚ[X]) : ℚ⟦X⟧) * eQ (k : ℚ) = 0 := by
    apply IsFractionRing.injective ℚ⟦X⟧ L; rw [map_sum, map_zero, ← hprod]
    exact sum_congr rfl fun k _ => by rw [map_mul, ← aeX, eQN, map_pow]; rfl
  have hzero := eInd (P.support.image (fun k : ℕ => (k : ℚ)))
    (fun q => if h : ∃ k : ℕ, (k : ℚ) = q then r h.choose * ∏ j ∈ P.support.erase h.choose, s j else 0)
    (by rw [← hser, sum_image (fun _ _ _ _ h => Nat.cast_injective h)]
        exact sum_congr rfl fun k _ => by have hex : ∃ k' : ℕ, (k' : ℚ) = (k : ℚ) := ⟨k, rfl⟩; simp only [hex, ↓reduceDIte, Nat.cast_injective hex.choose_spec])
  ext k; by_cases hk : k ∈ P.support
  · have hq := hzero (k : ℚ) (mem_image_of_mem _ hk)
    have hex : ∃ k' : ℕ, (k' : ℚ) = (k : ℚ) := ⟨k, rfl⟩; simp only [hex, ↓reduceDIte, Nat.cast_injective hex.choose_spec] at hq
    rw [hrs k, (mul_eq_zero.mp hq).resolve_right (prod_ne_zero_iff.mpr fun j _ => hs j), map_zero, zero_div, coeff_zero, ZeroMemClass.coe_zero]
  · rw [Polynomial.notMem_support_iff.mp hk, coeff_zero]
private lemma fDf {p q : ℚ[X]} (hq : aeval xL q ≠ 0) {y : L} (hy : dL (aeval xL p / aeval xL q) = y) :
    aeval xL (derivative p * q - p * derivative q) = y * aeval xL q ^ 2 := by
  rw [dLD, aeX, aeX, dLA, dLA, dCP, dCP,
    ← aeX, ← aeX, ← aeX, ← aeX] at hy
  have h1 := congrArg (· * aeval xL q ^ 2) hy; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hq)] at h1; simpa only [map_sub, map_mul] using h1
private lemma rD0 {p : ℚ[X]} (hp : derivative p = 0) : p.natDegree = 0 := by
  by_contra hdeg; have h1 := congrArg (·.coeff (p.natDegree - 1)) hp; rw [coeff_derivative, coeff_zero] at h1
  have hkQ : ((p.natDegree - 1 : ℕ) : ℚ) + 1 = (p.natDegree : ℚ) := by exact_mod_cast (by omega : p.natDegree - 1 + 1 = p.natDegree)
  rw [show p.natDegree - 1 + 1 = p.natDegree by omega, hkQ] at h1
  exact absurd ((mul_eq_zero.mp h1).resolve_right (Nat.cast_ne_zero.mpr hdeg)) (leadingCoeff_ne_zero.mpr fun hp0 => hdeg (by rw [hp0]; simp))
private lemma fEg {r : L} (hr : r ∈ F₀) (m : ℤ) (heig : dL r = (m : L) * r) :
    (m = 0 → ∃ q : ℚ, r = algebraMap ℚ L q) ∧ (m ≠ 0 → r = 0) := by
  obtain ⟨p, q, hq, hcop, hrs⟩ := aCp xL (fun _ => aXI) hr
  have hq0 : aeval xL q ≠ 0 := fun h => hq.ne_zero (aXI h); have hdiff := fDf hq0 (hrs ▸ heig)
  have heq : derivative p * q - p * derivative q = C (m : ℚ) * p * q := by
    apply sub_eq_zero.mp; apply aXI; simp only [map_sub, hdiff, map_mul, aeval_C, eq_ratCast, Rat.cast_intCast]; field_simp [hq0]; ring
  have hqdq : q ∣ derivative q := hcop.symm.dvd_of_dvd_mul_left ⟨derivative p - C (m : ℚ) * p, by linear_combination -heq⟩
  have hq1 : q = 1 := hq.natDegree_eq_zero.mp <| by
    by_cases hdeg : q.natDegree = 0
    · exact hdeg
    · exact rD0 (eq_zero_of_dvd_of_natDegree_lt hqdq (natDegree_derivative_lt hdeg))
  rw [hq1, derivative_one, mul_zero, sub_zero, mul_one, mul_one] at heq
  refine ⟨fun hm0 => ⟨p.coeff 0, ?_⟩, fun hmne => ?_⟩
  · subst hm0; rw [Int.cast_zero, map_zero, zero_mul] at heq; rw [hrs, hq1, map_one, div_one]
    conv_lhs => rw [eq_C_of_natDegree_eq_zero (rD0 heq)]; rw [aeval_C]
  · have hp0 : p = 0 := by
      by_contra hpne; have hdeg_pos : p.natDegree ≠ 0 := fun hz => by
        have hc0 := congrArg (·.coeff 0) heq; rw [eq_C_of_natDegree_eq_zero hz, derivative_C, coeff_zero, coeff_C_mul, coeff_C_zero] at hc0
        exact hpne (by rw [eq_C_of_natDegree_eq_zero hz, (mul_eq_zero.mp hc0.symm).resolve_left (Int.cast_ne_zero.mpr hmne), map_zero])
      have hlt := natDegree_derivative_lt hdeg_pos; rw [heq, natDegree_C_mul (Int.cast_ne_zero.mpr hmne : (m : ℚ) ≠ 0)] at hlt; omega
    rw [hrs, hp0, map_zero, zero_div]
private lemma fNE {r : L} (hr : r ∈ F₀) {m : ℤ} (hm : m ≠ 0) (heig : dL r = (m : L) * r) : r = 0 := (fEg hr m heig).2 hm
private lemma fD0 {r : L} (hr : r ∈ F₀) (hdr : dL r = 0) : ∃ q : ℚ, r = algebraMap ℚ L q := (fEg hr 0 (by simpa using hdr)).1 rfl
private lemma fX {K : Type*} [Field K] {Q : K[X]} (hQ : Q.Monic) :
    ∃ (k : ℕ) (R : K[X]), Q = X ^ k * R ∧ R.Monic ∧ R.coeff 0 ≠ 0 := by
  obtain ⟨R, hQfac, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd Q hQ.ne_zero 0; simp only [map_zero, sub_zero] at hQfac hndvd
  have hRm : R.Monic := by have hlc := hQ.leadingCoeff; rw [hQfac, leadingCoeff_mul, (monic_X_pow _).leadingCoeff, one_mul] at hlc; exact hlc
  exact ⟨Q.rootMultiplicity 0, R, hQfac, hRm, fun h0 => hndvd (by rw [← sub_zero X, ← map_zero C, dvd_iff_isRoot, IsRoot.def, ← coeff_zero_eq_eval_zero]; exact h0)⟩
private lemma fNP {r : L} (hr : r ∈ F₀) (ε c : ℚ) (heq : dL r + (ε : L) * r = (c : L) / xL) : c = 0 := by
  obtain ⟨p, q, hq, hcop, hrs⟩ := aCp xL (fun _ => aXI) hr
  have hq0 : aeval xL q ≠ 0 := fun h => hq.ne_zero (aXI h)
  have hpoly : X * (derivative p * q - p * derivative q + C ε * p * q) = C c * q ^ 2 := by
    apply sub_eq_zero.mp; apply aXI; rw [hrs] at heq
    have hdiff := fDf hq0 (rfl : dL (aeval xL p / aeval xL q) = _)
    have heq' : dL (aeval xL p / aeval xL q) * aeval xL q ^ 2 + (ε : L) * aeval xL p * aeval xL q = (c : L) / xL * aeval xL q ^ 2 := by
      have h1 := congrArg (· * aeval xL q ^ 2) heq; rw [add_mul] at h1; field_simp [hq0] at h1 ⊢; linear_combination h1
    rw [← hdiff] at heq'; have hc2 := congrArg (· * xL) heq'
    simp only [map_sub, map_mul, map_add, map_pow, aeval_X, aeval_C, eq_ratCast] at hc2 ⊢; field_simp [xL0] at hc2 ⊢; linear_combination hc2
  obtain ⟨k, q₀, hqfac, -, hq₀0⟩ := fX hq
  cases k with
  | zero =>
    rw [pow_zero, one_mul] at hqfac; subst hqfac; have hev := congrArg (eval 0) hpoly; simp only [eval_mul, eval_X, eval_C, eval_pow, zero_mul] at hev
    exact (mul_eq_zero.mp hev.symm).resolve_right (pow_ne_zero 2 (by rwa [← coeff_zero_eq_eval_zero]))
  | succ k' =>
    have hq₀0' : q₀.eval 0 ≠ 0 := by rwa [← coeff_zero_eq_eval_zero]
    have hp0 : p.eval 0 ≠ 0 := fun h0 => by
      obtain ⟨u, v, huv⟩ := hcop
      have hXp : X ∣ p := by rw [← sub_zero X, ← map_zero C, dvd_iff_isRoot]; exact h0
      have hXq : X ∣ q := ⟨X ^ k' * q₀, by rw [hqfac, pow_succ', mul_assoc]⟩
      exact not_isUnit_X (isUnit_of_dvd_one (huv ▸ dvd_add (dvd_mul_of_dvd_right hXp u) (dvd_mul_of_dvd_right hXq v)))
    have hq_der : derivative q = C ((k' + 1 : ℕ) : ℚ) * X ^ k' * q₀ + X ^ (k' + 1) * derivative q₀ := by
      conv_lhs => rw [hqfac]
      rw [derivative_mul, derivative_pow, derivative_X, mul_one, C_eq_natCast, Nat.add_sub_cancel]
    have hmul_Xk : X ^ (k' + 1) * (X * derivative p * q₀ - p * (C ((k' + 1 : ℕ) : ℚ) * q₀ + X * derivative q₀) + X * C ε * p * q₀) = X ^ (k' + 1) * (C c * X ^ (k' + 1) * q₀ ^ 2) := by
      have h1 := hpoly; rw [hq_der, hqfac] at h1
      have hXk : X * (C ((k' + 1 : ℕ) : ℚ) * X ^ k' * q₀) - C ((k' + 1 : ℕ) : ℚ) * X ^ (k' + 1) * q₀ = 0 := by rw [pow_succ' X k']; ring
      linear_combination h1 + p * hXk
    have hev := congrArg (eval 0) (mul_left_cancel₀ (pow_ne_zero (k' + 1) X_ne_zero) hmul_Xk)
    simp only [eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_pow, zero_mul, zero_pow (Nat.succ_ne_zero k'), mul_zero, add_zero, zero_sub] at hev
    exact absurd hev (neg_ne_zero.mpr (mul_ne_zero hp0 (mul_ne_zero (by positivity) hq₀0')))
end S4a
private lemma cA (K : Subfield L) (c : ↥K) : algebraMap (↥K) L c = (c : L) := rfl
private lemma cN (K : Subfield L) (n : ℕ) : ((n : ↥K) : L) = (n : L) := map_natCast K.subtype n
private lemma cR (K : Subfield L) (q : ℚ) : ((q : ↥K) : L) = (q : L) := map_ratCast K.subtype q
private instance : CharZero L := ⟨fun m n h => Nat.cast_injective (R := ℚ) <| by
  have h1 : (m : ℚ⟦X⟧) = (n : ℚ⟦X⟧) := IsFractionRing.injective ℚ⟦X⟧ L (by rw [map_natCast, map_natCast]; exact h)
  have h2 := congrArg (PowerSeries.coeff 0) h1
  rw [← map_natCast (PowerSeries.C : ℚ →+* ℚ⟦X⟧) m, ← map_natCast (PowerSeries.C : ℚ →+* ℚ⟦X⟧) n,
    PowerSeries.coeff_C, PowerSeries.coeff_C] at h2
  simpa only [↓reduceIte] using h2⟩
section S4b
open Finset hiding coe_zero coe_one coe_add coe_mul coe_sub coe_div
open ZeroMemClass (coe_zero)
open OneMemClass (coe_one)
open Subfield (coe_add coe_mul coe_sub coe_div)
open Finsupp (single single_apply support_smul notMem_support_iff)
private lemma cX {K : Type*} [Field K] {R : K[X]} (hR0 : R.coeff 0 ≠ 0) : IsCoprime X R := by
  obtain ⟨Q₀, hQ₀⟩ : X ∣ (R - C (R.coeff 0)) := by
    rw [← sub_zero X, ← map_zero C, dvd_iff_isRoot, IsRoot.def, eval_sub, eval_C, ← coeff_zero_eq_eval_zero, sub_self]
  refine ⟨-(C (R.coeff 0)⁻¹ * Q₀), C (R.coeff 0)⁻¹, ?_⟩
  calc -(C (R.coeff 0)⁻¹ * Q₀) * X + C (R.coeff 0)⁻¹ * R = C (R.coeff 0)⁻¹ * (R - X * Q₀) := by ring
    _ = C (R.coeff 0)⁻¹ * C (R.coeff 0) := by rw [← hQ₀]; ring
    _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hR0, map_one]
private def dPE (P : (↥F₀)[X]) : (↥F₀)[X] := dPC P + X * derivative P
private lemma cDE (P : (↥F₀)[X]) (k : ℕ) : ((dPE P).coeff k : L) = dL (P.coeff k : L) + (k : L) * (P.coeff k : L) := by
  dsimp only [dPE]; rw [coeff_add, coe_add, cDC]
  cases k with
  | zero => rw [mul_coeff_zero, coeff_X_zero, zero_mul, coe_zero, Nat.cast_zero, zero_mul, add_zero]
  | succ k => rw [coeff_X_mul, coeff_derivative, coe_mul, coe_add, cN, coe_one]; push_cast; ring
private lemma dAE (P : (↥F₀)[X]) : dL (aeval eL P) = aeval eL (dPE P) := by
  rw [dAP, dLeL, dPE, map_add, map_mul, aeval_X, mul_comm]
private lemma kDL : ∀ x ∈ K₀, dL x ∈ K₀ := fun x hx => by
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff (↥F₀) x).mp hx; rw [hrs, dLD, dAE, dAE]
  exact K₀.div_mem (K₀.sub_mem (K₀.mul_mem (aMm eL _) (aMm eL s))
    (K₀.mul_mem (aMm eL r) (aMm eL _))) (K₀.pow_mem (aMm eL s) 2)
private lemma dPM (P Q : (↥F₀)[X]) : dPE (P * Q) = dPE P * Q + P * dPE Q := by
  apply sub_eq_zero.mp; apply aEI; simp only [map_sub, map_add, map_mul, ← dAE, dLM]; ring
private lemma dP1 : dPE (1 : (↥F₀)[X]) = 0 := by
  dsimp only [dPE]; rw [derivative_one, mul_zero, add_zero, ← map_one C, dCC]
  have h0 : (⟨dL ((1 : ↥F₀) : L), fDL _ (1 : ↥F₀).2⟩ : ↥F₀) = 0 := Subtype.ext (by change dL ((1 : ↥F₀) : L) = 0; rw [coe_one, dL1])
  rw [h0, map_zero]
private lemma dPX (k : ℕ) (R : (↥F₀)[X]) : dPE (X ^ k * R) = X ^ k * (dPE R + C (k : ↥F₀) * R) := by
  have hXk : dPE (X ^ k : (↥F₀)[X]) = C (k : ↥F₀) * X ^ k := by
    ext j; rw [cDE, coeff_C_mul, coe_mul, coeff_X_pow]
    split_ifs with hj
    · subst hj; rw [coe_one, dL1, cN]; ring
    · rw [coe_zero, dL0]; ring
  rw [dPM, hXk]; ring
private lemma dPD {R : (↥F₀)[X]} (hRm : R.Monic) (hR0 : R.coeff 0 ≠ 0) (hdvd : R ∣ dPE R) : R = 1 := by
  by_contra hR1; have hdeg_pos : 1 ≤ R.natDegree := Nat.pos_of_ne_zero fun hz => hR1 (hRm.natDegree_eq_zero.mp hz)
  let D : (↥F₀)[X] := dPE R - C (R.natDegree : ↥F₀) * R
  have hDdeg : D.natDegree ≤ R.natDegree - 1 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => Subtype.ext ?_
    dsimp only [D]; rw [coeff_sub, coe_sub, cDE, coeff_C_mul, coe_mul, cN, coe_zero]
    rcases eq_or_lt_of_le (by omega : R.natDegree ≤ k) with rfl | hgt
    · rw [hRm.coeff_natDegree, coe_one, dL1]; ring
    · rw [coeff_eq_zero_of_natDegree_lt hgt, coe_zero, dL0]; ring
  have hD0 := eq_zero_of_dvd_of_natDegree_lt (dvd_sub hdvd (dvd_mul_left R _)) (hDdeg.trans_lt (Nat.sub_lt hdeg_pos Nat.one_pos))
  have hc0 := congrArg (fun p : (↥F₀)[X] => (p.coeff 0 : L)) hD0
  rw [coeff_sub, coe_sub, cDE, coeff_C_mul, coe_mul, cN, coeff_zero, coe_zero] at hc0
  exact hR0 (Subtype.ext (fNE (R.coeff 0).2 (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hdeg_pos)) (by push_cast at hc0 ⊢; linear_combination hc0)))
private lemma kDf {g : L} (hg : g ∈ K₀) (S : (↥F₀)[X]) (hdg : eL * dL g = aeval eL S) :
    ∃ (k : ℕ) (P : (↥F₀)[X]), g = aeval eL P / eL ^ k ∧ X * (dPE P - C (k : ↥F₀) * P) = S * X ^ k := by
  obtain ⟨P, Q, hQ, hcop, hgPQ⟩ := aCp eL (fun _ => aEI) hg
  have hQ0 : aeval eL Q ≠ 0 := fun h => hQ.ne_zero (aEI h)
  have hpoly : X * (dPE P * Q - P * dPE Q) = S * Q ^ 2 := by
    apply sub_eq_zero.mp; apply aEI
    have h1 := congrArg (· * aeval eL Q ^ 2) (hgPQ ▸ hdg); rw [dLD, dAE, dAE] at h1
    simp only [map_sub, map_mul, map_pow, aeval_X]; field_simp [hQ0] at h1 ⊢; linear_combination h1
  obtain ⟨k, R, rfl, hRm, hR0⟩ := fX hQ; rw [dPX] at hpoly
  have hpoly' : X * (dPE P * R - P * (dPE R + C (k : ↥F₀) * R)) = S * X ^ k * R ^ 2 :=
    mul_left_cancel₀ (pow_ne_zero k X_ne_zero) (by linear_combination hpoly)
  have hR1 : R = 1 := dPD hRm hR0 <|
    ((cX hR0).mul_left hcop.of_mul_right_right).symm.dvd_of_dvd_mul_left
      ⟨X * (dPE P - C (k : ↥F₀) * P) - S * X ^ k * R, by linear_combination -hpoly'⟩
  rw [hR1, dP1, zero_add, mul_one, mul_one, one_pow, mul_one] at hpoly'
  exact ⟨k, P, by rw [hgPQ, hR1, mul_one, map_pow, aeval_X], by linear_combination hpoly'⟩
private lemma kD0 {g : L} (hg : g ∈ K₀) (hdg : dL g = 0) : ∃ q : ℚ, g = algebraMap ℚ L q := by
  obtain ⟨k, P, hgP, hmain⟩ := kDf hg 0 (by rw [hdg, mul_zero, map_zero]); rw [zero_mul] at hmain
  have hderP : dPE P = C (k : ↥F₀) * P := sub_eq_zero.mp (mul_left_cancel₀ X_ne_zero (by rw [mul_zero]; exact hmain))
  have hPc : ∀ j : ℕ, j ≠ k → (P.coeff j : L) = 0 := fun j hj => by
    have hc := congrArg (fun p : (↥F₀)[X] => (p.coeff j : L)) hderP; rw [cDE, coeff_C_mul, coe_mul, cN] at hc
    exact fNE (P.coeff j).2 (sub_ne_zero.mpr (by omega : (k : ℤ) ≠ j)) (by push_cast; linear_combination hc)
  have hPk_const : dL (P.coeff k : L) = 0 := by
    have hc := congrArg (fun p : (↥F₀)[X] => (p.coeff k : L)) hderP; rw [cDE, coeff_C_mul, coe_mul, cN] at hc; linear_combination hc
  obtain ⟨q, hq⟩ := fD0 (P.coeff k).2 hPk_const
  have hPeq : P = C (P.coeff k) * X ^ k := by
    ext j; rw [coeff_C_mul_X_pow]; split_ifs with hj
    · subst hj; rfl
    · rw [coe_zero]; exact hPc j hj
  exact ⟨q, by rw [hgP, hPeq, map_mul, map_pow, aeval_C, cA, aeval_X, mul_div_cancel_right₀ _ (pow_ne_zero k eL0), hq]; simp only [eq_ratCast]⟩
private lemma kNE (c₁ c₂ : ℚ) {g : L} (hg : g ∈ K₀)
    (hdg : dL g = (c₁ : L) * ((eL - 1) / xL) + (c₂ : L) * ((eL⁻¹ - 1) / xL)) : c₁ = 0 ∧ c₂ = 0 := by
  let xF₀ : ↥F₀ := ⟨xL, xMF⟩
  let S : (↥F₀)[X] := C ((c₁ : ↥F₀) / xF₀) * X ^ 2 - C (((c₁ + c₂ : ℚ) : ↥F₀) / xF₀) * X + C ((c₂ : ↥F₀) / xF₀)
  have hxF₀ : (xF₀ : L) = xL := rfl
  obtain ⟨k, P, _, hmain⟩ := kDf hg S <| by
    dsimp only [S]; simp only [hdg, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C,
      cA, coe_div, cR, hxF₀]; rw [Rat.cast_add]; field_simp [xL0, eL0]; ring
  have hS2 : (S.coeff 2 : L) = (c₁ : L) / xL := by
    dsimp only [S]; rw [coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C_of_ne_zero (by decide)]
    simp only [↓reduceIte, OfNat.ofNat_ne_one, sub_zero, add_zero, coe_div, cR, hxF₀]
  have hS0 : (S.coeff 0 : L) = (c₂ : L) / xL := by
    dsimp only [S]; rw [coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C_zero]
    simp only [OfNat.zero_ne_ofNat, ↓reduceIte, zero_ne_one, sub_zero, zero_add, coe_div, cR, hxF₀]
  refine ⟨?_, ?_⟩
  · have hc := congrArg (fun p : (↥F₀)[X] => (p.coeff (k + 2) : L)) hmain
    rw [add_comm k 2, coeff_mul_X_pow, add_comm 2 k, hS2, coeff_X_mul, coeff_sub, coe_sub, cDE, coeff_C_mul, coe_mul, cN] at hc
    exact fNP (P.coeff (k + 1)).2 1 c₁ (by push_cast at hc ⊢; linear_combination hc)
  · have hck := congrArg (fun p : (↥F₀)[X] => (p.coeff k : L)) hmain
    have hSk0 : (S * X ^ k).coeff k = S.coeff 0 := by simpa using coeff_mul_X_pow S k 0
    rw [hSk0, hS0] at hck
    cases k with
    | zero =>
      rw [mul_coeff_zero, coeff_X_zero, zero_mul, coe_zero] at hck
      have h2 := congrArg (· * xL) hck; rw [zero_mul, div_mul_cancel₀ _ xL0] at h2
      by_contra hc2; exact Rat.cast_ne_zero.mpr hc2 h2.symm
    | succ k' =>
      rw [coeff_X_mul, coeff_sub, coe_sub, cDE, coeff_C_mul, coe_mul, cN] at hck
      exact fNP (P.coeff k').2 (-1) c₂ (by push_cast at hck ⊢; linear_combination hck)
private lemma dPK : dL uP ∈ K₀ := by
  let xF₀ : ↥F₀ := ⟨xL, xMF⟩; rw [dLuP]
  exact K₀.div_mem (K₀.sub_mem (mem_adjoin_simple_self (↥F₀) eL) K₀.one_mem) (IntermediateField.algebraMap_mem (adjoin (↥F₀) {eL}) xF₀)
private lemma dMK : dL uM ∈ K₀ := by
  let xF₀ : ↥F₀ := ⟨xL, xMF⟩; rw [dLuM]
  exact K₀.div_mem (K₀.sub_mem (K₀.inv_mem (mem_adjoin_simple_self (↥F₀) eL)) K₀.one_mem) (IntermediateField.algebraMap_mem (adjoin (↥F₀) {eL}) xF₀)
private abbrev UP := (ℕ × ℕ) →₀ ↥K₀
private def eU (f : UP) : L := f.sum fun t c => (c : L) * uP ^ t.1 * uM ^ t.2
private lemma e0z : eU 0 = 0 := Finsupp.sum_zero_index
private lemma eU1 (t : ℕ × ℕ) (c : ↥K₀) : eU (single t c) = (c : L) * uP ^ t.1 * uM ^ t.2 := Finsupp.sum_single_index (by simp)
private lemma eUA (f g : UP) : eU (f + g) = eU f + eU g := Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [coe_add]; ring)
private lemma eUS (a : ↥K₀) (f : UP) : eU (a • f) = (a : L) * eU f := by
  rw [eU, Finsupp.sum_smul_index' (fun _ => by simp), eU, Finsupp.mul_sum]
  exact sum_congr rfl fun _ _ => by dsimp only; rw [smul_eq_mul, coe_mul]; ring
private lemma eUFs {ι : Type*} (s : Finset ι) (F : ι → UP) : eU (∑ i ∈ s, F i) = ∑ i ∈ s, eU (F i) := by
  classical
  induction s using Finset.induction_on with | empty => rw [sum_empty, sum_empty, e0z] | insert a s ha ih => rw [sum_insert ha, sum_insert ha, eUA, ih]
private lemma dLS {ι : Type*} (s : Finset ι) (F : ι → L) : dL (∑ i ∈ s, F i) = ∑ i ∈ s, dL (F i) := by
  classical
  induction s using Finset.induction_on with | empty => rw [sum_empty, sum_empty, dL0] | insert a s ha ih => rw [sum_insert ha, sum_insert ha, dAd, ih]
private lemma fSA {α β M : Type*} [AddCommMonoid M] (s : Finset α) (F : α → β →₀ M) (b : β) : (∑ a ∈ s, F a) b = ∑ a ∈ s, F a b := by
  classical
  induction s using Finset.induction_on with | empty => rw [sum_empty, sum_empty, Finsupp.zero_apply] | insert a s ha ih => rw [sum_insert ha, sum_insert ha, Finsupp.add_apply, ih]
private def dT (t : ℕ × ℕ) (c : ↥K₀) : UP :=
  single t ⟨dL c.1, kDL c.1 c.2⟩ +
    (if 1 ≤ t.1 then single (t.1 - 1, t.2) (c * (t.1 : ↥K₀) * ⟨dL uP, dPK⟩) else 0) +
    (if 1 ≤ t.2 then single (t.1, t.2 - 1) (c * (t.2 : ↥K₀) * ⟨dL uM, dMK⟩) else 0)
private def dU (f : UP) : UP := f.sum dT
private lemma eDU (f : UP) : eU (dU f) = dL (eU f) := by
  rw [dU, Finsupp.sum, eUFs, eU, Finsupp.sum, dLS]
  refine sum_congr rfl fun t _ => ?_; dsimp only [dT]; rw [eUA, eUA, eU1]
  have h1 : eU (if 1 ≤ t.1 then single (t.1 - 1, t.2) (f t * (t.1 : ↥K₀) * ⟨dL uP, dPK⟩) else 0) =
      (f t : L) * (t.1 : L) * uP ^ (t.1 - 1) * dL uP * uM ^ t.2 := by
    split_ifs with ht
    · rw [eU1, coe_mul, coe_mul, cN]; ring
    · rw [e0z, show t.1 = 0 by omega, Nat.cast_zero, mul_zero, zero_mul, zero_mul, zero_mul]
  have h2 : eU (if 1 ≤ t.2 then single (t.1, t.2 - 1) (f t * (t.2 : ↥K₀) * ⟨dL uM, dMK⟩) else 0) =
      (f t : L) * uP ^ t.1 * ((t.2 : L) * uM ^ (t.2 - 1) * dL uM) := by
    split_ifs with ht
    · rw [eU1, coe_mul, coe_mul, cN]; ring
    · rw [e0z, show t.2 = 0 by omega, Nat.cast_zero, zero_mul, zero_mul, mul_zero]
  rw [h1, h2, dLM, dLM, dLP, dLP]; ring
private lemma dPk (f : UP) (s a₀ : ℕ × ℕ) (G : (ℕ × ℕ) → L) (hG0 : f a₀ = 0 → G a₀ = 0)
    (T : (ℕ × ℕ) → UP) (hT : ∀ t, K₀.subtype (T t s) = if t = a₀ then G t else 0) :
    (∑ t ∈ f.support, K₀.subtype (T t s)) = G a₀ := by
  classical
  rw [sum_congr rfl fun t _ => hT t]
  by_cases ha : a₀ ∈ f.support
  · rw [sum_eq_single a₀ (fun _ _ h => by simp [h]) (fun h => absurd ha h)]; simp
  · rw [sum_eq_zero fun t ht => by have hne : t ≠ a₀ := fun he => ha (he ▸ ht); simp [hne], hG0 (notMem_support_iff.mp ha)]
private lemma iSC {p : Prop} [Decidable p] (q s : ℕ × ℕ) (c : ↥K₀) :
    ((if p then single q c else 0) s : L) = if p ∧ q = s then (c : L) else 0 := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte, true_and, single_apply]; split_ifs <;> simp [coe_zero]
  · simp only [hp, ↓reduceIte, false_and]; rfl
private lemma pFst (u v a b : ℕ) : (1 ≤ u ∧ (u - 1, v) = (a, b)) ↔ (u, v) = (a + 1, b) := by simp only [Prod.mk.injEq]; omega
private lemma pSnd (u v a b : ℕ) : (1 ≤ v ∧ (u, v - 1) = (a, b)) ↔ (u, v) = (a, b + 1) := by simp only [Prod.mk.injEq]; omega
private lemma dAp (f : UP) (s : ℕ × ℕ) :
    ((dU f s : ↥K₀) : L) = dL (f s : L) + (f (s.1 + 1, s.2) : L) * ((s.1 + 1 : ℕ) : L) * dL uP +
      (f (s.1, s.2 + 1) : L) * ((s.2 + 1 : ℕ) : L) * dL uM := by
  classical
  rcases s with ⟨s1, s2⟩; rw [dU, Finsupp.sum, fSA, ← K₀.subtype_apply, map_sum]
  simp only [dT, Finsupp.add_apply, map_add, sum_add_distrib]
  rw [dPk f (s1, s2) (s1, s2) (fun t => dL (f t : L)) (fun h => by rw [h, coe_zero, dL0]) _
        (fun t => by rw [K₀.subtype_apply, single_apply]; split_ifs <;> rfl),
      dPk f (s1, s2) (s1 + 1, s2) (fun t => (f t : L) * (t.1 : L) * dL uP) (fun h => by rw [h, coe_zero, zero_mul, zero_mul]) _
        (fun ⟨t1, t2⟩ => by simp only [K₀.subtype_apply, iSC, pFst]; split_ifs <;> first | rw [coe_mul, coe_mul, cN] | rfl),
      dPk f (s1, s2) (s1, s2 + 1) (fun t => (f t : L) * (t.2 : L) * dL uM) (fun h => by rw [h, coe_zero, zero_mul, zero_mul]) _
        (fun ⟨t1, t2⟩ => by simp only [K₀.subtype_apply, iSC, pSnd]; split_ifs <;> first | rw [coe_mul, coe_mul, cN] | rfl)]
private lemma eU0 :
    ∀ (M k : ℕ) (f : UP), (∀ t ∈ f.support, t.1 + t.2 ≤ M) →
      (f.support.filter fun t => t.1 + t.2 = M).card ≤ k → eU f = 0 → f = 0
  | 0, _, f, hdeg, _, hev => by
    have hdeg0 : ∀ t ∈ f.support, t = (0, 0) := fun t ht => Prod.ext (by have := hdeg t ht; omega) (by have := hdeg t ht; omega)
    have ht0 : eU f = (f (0, 0) : L) := by
      unfold eU Finsupp.sum; by_cases h0 : (0, 0) ∈ f.support
      · rw [sum_eq_single (0, 0) (fun t ht hne => absurd (hdeg0 t ht) hne) (fun h => absurd h0 h)]; simp only [pow_zero, mul_one]
      · rw [sum_eq_zero fun t ht => absurd (hdeg0 t ht) (fun _ => h0 (hdeg0 t ht ▸ ht)), notMem_support_iff.mp h0, coe_zero]
    have hf0 : f (0, 0) = 0 := Subtype.ext (by rw [← ht0, hev]; rfl)
    ext t; by_cases ht : t ∈ f.support
    · rw [hdeg0 t ht, hf0]; rfl
    · rw [notMem_support_iff.mp ht, Finsupp.zero_apply]
  | M' + 1, 0, f, hdeg, _, hev => eU0 M' f.support.card f (fun t ht => by
      have : t.1 + t.2 ≠ M' + 1 := fun heq => by have : 0 < (f.support.filter fun t => t.1 + t.2 = M' + 1).card := card_pos.mpr ⟨t, mem_filter.mpr ⟨ht, heq⟩⟩; omega
      have := hdeg t ht; omega) (card_le_card (filter_subset _ _)) hev
  | M' + 1, k' + 1, f, hdeg, _, hev => by
    let top := fun h : UP => h.support.filter fun t => t.1 + t.2 = M' + 1
    by_cases hne : (top f).Nonempty
    · exfalso; obtain ⟨t₀, ht₀⟩ := hne
      have ht₀mem := (mem_filter.mp ht₀).1; have ht₀deg := (mem_filter.mp ht₀).2
      let f₁ : UP := (f t₀)⁻¹ • f
      have hf₁t₀ : f₁ t₀ = 1 := by rw [Finsupp.smul_apply, smul_eq_mul, inv_mul_cancel₀ (Finsupp.mem_support_iff.mp ht₀mem)]
      have hf₁deg : ∀ t ∈ f₁.support, t.1 + t.2 ≤ M' + 1 := fun t ht => hdeg t (support_smul ht)
      have hf₁0 : ∀ a b : ℕ, M' + 1 < a + b → f₁ (a, b) = 0 := fun a b hab => notMem_support_iff.mp fun hm => by have := hf₁deg _ hm; dsimp at this; omega
      let g := dU f₁
      have hder_top : ∀ s : ℕ × ℕ, M' + 1 ≤ s.1 + s.2 → (g s : L) = dL (f₁ s : L) := fun s hs => by
        dsimp only [g]; rw [dAp, hf₁0 (s.1 + 1) s.2 (by omega), hf₁0 s.1 (s.2 + 1) (by omega)]; simp
      have hg_deg : ∀ s ∈ g.support, s.1 + s.2 ≤ M' + 1 := fun s hs => by
        by_contra hlt; exact Finsupp.mem_support_iff.mp hs (Subtype.ext <| by rw [hder_top s (by omega), hf₁0 s.1 s.2 (by omega), coe_zero, dL0])
      have hg_sub : top g ⊆ (top f).erase t₀ := fun s hs => by
        rcases mem_filter.mp hs with ⟨hgs, hsdeg⟩; refine mem_erase.mpr ⟨?_, mem_filter.mpr ⟨?_, hsdeg⟩⟩
        · intro hst; rw [hst] at hgs; exact Finsupp.mem_support_iff.mp hgs (Subtype.ext <| by rw [hder_top t₀ (by omega), hf₁t₀, coe_one, dL1, coe_zero])
        · by_contra hsnf; exact Finsupp.mem_support_iff.mp hgs (Subtype.ext <| by rw [hder_top s (by omega), Finsupp.smul_apply, notMem_support_iff.mp hsnf, smul_zero, coe_zero, dL0])
      have hg0 : g = 0 := eU0 (M' + 1) k' g hg_deg (by have h1 := card_le_card hg_sub; rw [card_erase_of_mem ht₀] at h1; dsimp only [top] at h1 ⊢; omega)
        (by rw [show g = dU f₁ from rfl, eDU, eUS, hev, mul_zero, dL0])
      have htop_const : ∀ s : ℕ × ℕ, s.1 + s.2 = M' + 1 → ∃ q : ℚ, (f₁ s : L) = (q : L) := fun s hs => by
        have hgs0 : (g s : L) = 0 := by rw [hg0, Finsupp.zero_apply, coe_zero]
        rw [hder_top s (by omega)] at hgs0; obtain ⟨q, hq⟩ := kD0 (f₁ s).2 hgs0; exact ⟨q, by rw [hq, eq_ratCast]⟩
      have hstep : ∀ (a b : ℚ) (s : ℕ × ℕ), dL (f₁ s : L) + (a : L) * ((eL - 1) / xL) + (b : L) * ((eL⁻¹ - 1) / xL) = 0 → a = 0 ∧ b = 0 :=
        fun a b s hs => let h := kNE (-a) (-b) (f₁ s).2 (by rw [Rat.cast_neg, Rat.cast_neg]; linear_combination hs); ⟨neg_eq_zero.mp h.1, neg_eq_zero.mp h.2⟩
      have hgs_zero : ∀ s : ℕ × ℕ, dL (f₁ s : L) + (f₁ (s.1 + 1, s.2) : L) * ((s.1 + 1 : ℕ) : L) * ((eL - 1) / xL) +
          (f₁ (s.1, s.2 + 1) : L) * ((s.2 + 1 : ℕ) : L) * ((eL⁻¹ - 1) / xL) = 0 := fun s => by
        have h : (g s : L) = 0 := by rw [hg0, Finsupp.zero_apply, coe_zero]
        dsimp only [g] at h; rwa [dAp, dLuP, dLuM] at h
      by_cases ht₁ : 1 ≤ t₀.1
      · let s : ℕ × ℕ := (t₀.1 - 1, t₀.2); obtain ⟨c₂, hc₂⟩ := htop_const (s.1, s.2 + 1) (by dsimp [s]; omega)
        have hgs := hgs_zero s; rw [show (s.1 + 1, s.2) = t₀ from Prod.ext (Nat.sub_add_cancel ht₁) rfl, hf₁t₀, coe_one, one_mul, hc₂] at hgs
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero s.1) (hstep ((s.1 + 1 : ℕ) : ℚ) (c₂ * ((s.2 + 1 : ℕ) : ℚ)) s (by push_cast; exact hgs)).1
      · have ht₂ : 1 ≤ t₀.2 := by omega
        let s : ℕ × ℕ := (t₀.1, t₀.2 - 1); obtain ⟨c₁, hc₁⟩ := htop_const (s.1 + 1, s.2) (by dsimp [s]; omega)
        have hgs := hgs_zero s; rw [show (s.1, s.2 + 1) = t₀ from Prod.ext rfl (Nat.sub_add_cancel ht₂), hf₁t₀, coe_one, one_mul, hc₁] at hgs
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero s.2) (hstep (c₁ * ((s.1 + 1 : ℕ) : ℚ)) ((s.2 + 1 : ℕ) : ℚ) s (by push_cast; exact hgs)).2
    · exact eU0 M' f.support.card f (fun t ht => by
        have : t.1 + t.2 ≠ M' + 1 := fun heq => hne ⟨t, mem_filter.mpr ⟨ht, heq⟩⟩; have := hdeg t ht; omega) (card_le_card (filter_subset _ _)) hev
private lemma eUZ (f : UP) (h : eU f = 0) : f = 0 :=
  eU0 (f.support.sup fun t => t.1 + t.2) f.support.card f (fun _ ht => le_sup (f := fun t : ℕ × ℕ => t.1 + t.2) ht) (card_le_card (filter_subset _ _)) h
private lemma pCS {ι : Type*} (s : Finset ι) (g : ι → ℚ[X]) : ((∑ i ∈ s, g i : ℚ[X]) : ℚ⟦X⟧) = ∑ i ∈ s, (g i : ℚ⟦X⟧) := by
  classical
  induction s using Finset.induction_on with | empty => rw [sum_empty, sum_empty, Polynomial.coe_zero] | insert a s ha ih => rw [sum_insert ha, sum_insert ha, Polynomial.coe_add, ih]
private lemma tIn (S : Finset (ℕ × ℕ × ℕ)) (c : ℕ × ℕ × ℕ → ℚ[X])
    (h : (∑ t ∈ S, (c t : ℚ⟦X⟧) * (PowerSeries.exp ℚ) ^ t.1 * einPS ^ t.2.1 * einNegPS ^ t.2.2) = 0) : ∀ t ∈ S, c t = 0 := by
  classical
  let mkK₀ : ℕ × ℕ × ℕ → ↥K₀ := fun t => ⟨algebraMap ℚ⟦X⟧ L (c t : ℚ⟦X⟧) * eL ^ t.1,
    K₀.mul_mem (IntermediateField.algebraMap_mem (adjoin (↥F₀) {eL}) ⟨_, cPF (c t)⟩) (K₀.pow_mem (mem_adjoin_simple_self (↥F₀) eL) t.1)⟩
  let f : UP := ∑ t ∈ S, single (t.2.1, t.2.2) (mkK₀ t)
  have hf0 : f = 0 := eUZ f <| by
    have h1 := congrArg (algebraMap ℚ⟦X⟧ L) h; rw [map_sum, map_zero] at h1; rw [eUFs, ← h1]
    exact sum_congr rfl fun t _ => by rw [eU1]; dsimp only [mkK₀]; simp only [map_mul, map_pow]; rfl
  intro t₀ ht₀; let S_e := S.filter fun t => (t.2.1, t.2.2) = (t₀.2.1, t₀.2.2)
  have hfp : ∑ t ∈ S_e, (c t : ℚ⟦X⟧) * (PowerSeries.exp ℚ) ^ t.1 = 0 := by
    apply IsFractionRing.injective ℚ⟦X⟧ L
    have hcon := congrArg (fun g : UP => (g (t₀.2.1, t₀.2.2) : L)) hf0
    rw [show f = ∑ t ∈ S, single (t.2.1, t.2.2) (mkK₀ t) from rfl, fSA, ← K₀.subtype_apply, map_sum, Finsupp.zero_apply, coe_zero] at hcon
    rw [map_sum, map_zero, ← hcon, sum_filter]
    refine sum_congr rfl fun t _ => ?_; rw [K₀.subtype_apply, single_apply]; split_ifs
    · dsimp only [mkK₀]; simp only [map_mul, map_pow]; rfl
    · rw [coe_zero]
  let d : ℚ → ℚ[X] := fun a => ∑ t ∈ S_e.filter (fun t => (t.1 : ℚ) = a), c t
  have hexp : ∑ a ∈ S_e.image (fun t => (t.1 : ℚ)), (d a : ℚ⟦X⟧) * eQ a = 0 := by
    rw [← hfp]; refine (sum_congr rfl fun a _ => ?_).trans (sum_fiberwise_of_maps_to (fun t ht => mem_image_of_mem _ ht) _)
    rw [show d a = ∑ t ∈ S_e.filter (fun t => (t.1 : ℚ) = a), c t from rfl, pCS, sum_mul]; exact sum_congr rfl fun t ht => by rw [← (mem_filter.mp ht).2, eQN]
  have hd0 := eInd _ d hexp (t₀.1 : ℚ) (mem_image_of_mem _ (mem_filter.mpr ⟨ht₀, rfl⟩))
  have hsingle : d (t₀.1 : ℚ) = c t₀ := sum_eq_single_of_mem t₀ (mem_filter.mpr ⟨mem_filter.mpr ⟨ht₀, rfl⟩, rfl⟩)
    (fun t ht hne => absurd (by rcases t with ⟨a, b, e⟩; simp only [S_e, mem_filter] at ht; have hp := Prod.ext_iff.mp ht.1.2; exact Prod.ext (Nat.cast_injective ht.2) (Prod.ext hp.1 hp.2)) hne)
  rwa [hsingle] at hd0
end S4b
end S4

/- S5 -/
private abbrev vec2 {α : Type*} (a b : α) : Fin 2 → α := Matrix.vecCons a (Matrix.vecCons b Matrix.vecEmpty)
private abbrev v3 {α : Type*} (a b c : α) : Fin 3 → α := Matrix.vecCons a (Matrix.vecCons b (Matrix.vecCons c Matrix.vecEmpty))
section S5
open Finset MvPolynomial PiTower.Round8EFunAlgebra PiTower.Round8MonomialSystemAndCount PiTower.Round8SiegelShidlovskiiAndBessel
private abbrev LI (N : ℕ) := {t : ℤ × ℕ × ℕ // t.1.natAbs + t.2.1 + t.2.2 ≤ N}
private lemma f3 (k : ℕ) : Finite {v : Fin 3 → ℕ // ∑ i, v i ≤ k} :=
  Finite.of_equiv {v : Fin 3 → Fin (k + 1) // ∑ i, (v i : ℕ) ≤ k}
    { toFun := fun v => ⟨fun i => (v.1 i : ℕ), v.2⟩
      invFun := fun v => ⟨fun i => ⟨v.1 i, Nat.lt_succ_of_le ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans v.2)⟩, v.2⟩
      left_inv := fun _ => Subtype.ext (funext fun _ => Fin.ext rfl)
      right_inv := fun _ => Subtype.ext (funext fun _ => rfl) }
private def lEq (k : ℕ) : LI (k + 1) ≃ {v : Fin 3 → ℕ // ∑ i, v i ≤ k + 1} ⊕ {v : Fin 3 → ℕ // ∑ i, v i ≤ k} where
  toFun t := if ha : 0 ≤ t.1.1 then
      Sum.inl ⟨v3 t.1.1.toNat t.1.2.1 t.1.2.2, by have := t.2; rw [Fin.sum_univ_three]; change t.1.1.toNat + t.1.2.1 + t.1.2.2 ≤ k + 1; omega⟩
    else Sum.inr ⟨v3 (t.1.1.natAbs - 1) t.1.2.1 t.1.2.2, by have := t.2; rw [Fin.sum_univ_three]; change (t.1.1.natAbs - 1) + t.1.2.1 + t.1.2.2 ≤ k; omega⟩
  invFun
    | Sum.inl v => ⟨((v.1 0 : ℤ), v.1 1, v.1 2), by have h := v.2; rw [Fin.sum_univ_three] at h; dsimp only; omega⟩
    | Sum.inr v => ⟨(-((v.1 0 + 1 : ℕ) : ℤ), v.1 1, v.1 2), by have h := v.2; rw [Fin.sum_univ_three] at h; dsimp only; omega⟩
  left_inv t := by
    rcases t with ⟨⟨a, b, c⟩, h⟩; dsimp only; apply Subtype.ext; split_ifs with ha <;> exact Prod.ext (by dsimp [v3]; omega) (Prod.ext rfl rfl)
  right_inv x := by
    rcases x with ⟨v, hv⟩ | ⟨v, hv⟩ <;> dsimp only <;> split_ifs with ha
    · congr 1; apply Subtype.ext; ext i; fin_cases i <;> first | (change (v 0 : ℤ).toNat = v 0; omega) | rfl
    · omega
    · omega
    · congr 1; apply Subtype.ext; ext i; fin_cases i <;> first | (change (-((v 0 + 1 : ℕ) : ℤ)).natAbs - 1 = v 0; omega) | rfl
private lemma finL (k : ℕ) : Finite (LI (k + 1)) := by
  have := f3 (k + 1); have := f3 k; exact Finite.of_equiv _ (lEq k).symm
private lemma cL (k : ℕ) : Nat.card (LI (k + 1)) = (k + 4).choose 3 + (k + 3).choose 3 := by
  have := f3 (k + 1); have := f3 k
  rw [Nat.card_congr (lEq k), Nat.card_sum, nat_card_monomials_le 3 (k + 1), nat_card_monomials_le 3 k]
private lemma ch2 (n : ℕ) : 2 * (n + 2).choose 2 = (n + 2) * (n + 1) := by
  induction n with | zero => decide | succ n ih => rw [show n + 1 + 2 = (n + 2) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]; ring
private lemma ch3 (n : ℕ) : 6 * (n + 3).choose 3 = (n + 3) * (n + 2) * (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih => rw [show n + 1 + 3 = (n + 3) + 1 by omega, Nat.choose_succ_succ, mul_add, ih, show 6 * (n + 3).choose 2 = 3 * (2 * ((n + 1) + 2).choose 2) by ring, ch2]; ring
private lemma c6 (k : ℕ) : 6 * Nat.card (LI (k + 1)) = (k + 3) * (k + 2) * (2 * k + 5) := by
  rw [cL, mul_add, show k + 4 = (k + 1) + 3 by omega, ch3 (k + 1), ch3 k]; ring
private lemma lBt (d D : ℕ) (hd : 1 ≤ d) (h : Nat.card (LI (10 * d * D + 10 + D + 1)) ≤
      d * (Nat.card (LI (10 * d * D + 10 + D + 1)) - Nat.card (LI (10 * d * D + 10 + 1)))) : False := by
  let k := 10 * d * D + 10; let n := k + 2; let w := 10 * (d * D); let m₁ := Nat.card (LI (k + D + 1)); let m₂ := Nat.card (LI (k + 1))
  have hm₁ : 6 * m₁ = (n + D + 1) * (n + D) * (2 * (n + D) + 1) := by change 6 * Nat.card (LI (k + D + 1)) = _; rw [c6 (k + D)]; dsimp [n]; ring
  have hm₂ : 6 * m₂ = (n + 1) * n * (2 * n + 1) := by change 6 * Nat.card (LI (k + 1)) = _; rw [c6 k]; dsimp [n]; ring
  have h6 : 6 * m₁ ≤ d * (6 * m₁ - 6 * m₂) := by have h1 := Nat.mul_le_mul_left 6 h; rwa [mul_left_comm 6 d _, Nat.mul_sub_left_distrib] at h1
  have hsub : 6 * m₁ - 6 * m₂ = D * (6 * n ^ 2 + 6 * n * D + 2 * D ^ 2 + 6 * n + 3 * D + 1) := by
    have : 6 * m₁ = 6 * m₂ + D * (6 * n ^ 2 + 6 * n * D + 2 * D ^ 2 + 6 * n + 3 * D + 1) := by rw [hm₁, hm₂]; ring
    omega
  have hw : w ≤ n := by dsimp [w, n, k]; linarith
  have hD : D ≤ n := by have := Nat.mul_le_mul_right D hd; omega
  have hn10 : 10 ≤ n := by dsimp [n, k]; omega
  have hdiff : 10 * (d * (6 * m₁ - 6 * m₂)) ≤ 17 * n ^ 3 := by
    have h1 := (Nat.mul_le_mul_right (n ^ 2) hw).trans_eq (by ring : n * n ^ 2 = n ^ 3)
    have h2 := (Nat.mul_le_mul (Nat.mul_le_mul_right n hw) hD).trans_eq (by ring : n * n * n = n ^ 3)
    have h3 := (Nat.mul_le_mul hw (Nat.pow_le_pow_left hD 2)).trans_eq (by ring : n * n ^ 2 = n ^ 3)
    have h4 := (Nat.mul_le_mul (by omega : 6 ≤ n) (Nat.mul_le_mul_right n hw)).trans_eq (by ring : n * (n * n) = n ^ 3)
    have h5 := (Nat.mul_le_mul (by omega : 3 ≤ n) (Nat.mul_le_mul hw hD)).trans_eq (by ring : n * (n * n) = n ^ 3)
    have h7 : w ≤ n ^ 3 := by nlinarith
    rw [hsub, show 10 * (d * (D * (6 * n ^ 2 + 6 * n * D + 2 * D ^ 2 + 6 * n + 3 * D + 1))) = 6 * (w * n ^ 2) + 6 * (w * n * D) + 2 * (w * D ^ 2) + 6 * (w * n) + 3 * (w * D) + w by dsimp [w]; ring]; linarith
  have hlow : 20 * n ^ 3 ≤ 10 * (6 * m₁) := by rw [hm₁]; nlinarith
  have : 0 < n ^ 3 := by positivity
  linarith [Nat.mul_le_mul_left 10 h6]
private def lF {N M : ℕ} (e : Fin M ≃ LI N) (μ : Fin M) : ℚ⟦X⟧ :=
  eQ ((e μ).1.1 : ℚ) * einPS ^ (e μ).1.2.1 * einNegPS ^ (e μ).1.2.2
private lemma lEf {N M : ℕ} (e : Fin M ≃ LI N) (μ : Fin M) : IsEFunQ (lF e μ) :=
  ((efEZ _).mul (ePw isEFunQ_einPS _)).mul (ePw isEFunQ_einNegPS _)
private lemma lEv {N M : ℕ} (e : Fin M ≃ LI N) (μ : Fin M) (z : ℂ) :
    evalC (lF e μ) z = Complex.exp (((e μ).1.1 : ℂ) * z) * einC z ^ (e μ).1.2.1 * einC (-z) ^ (e μ).1.2.2 := by
  have h1 := efEZ (e μ).1.1; have h2 := ePw isEFunQ_einPS (e μ).1.2.1; have h3 := ePw isEFunQ_einNegPS (e μ).1.2.2
  rw [lF, evalC_mul (h1.mul h2) h3 z, evalC_mul h1 h2 z, evEZ, vPw isEFunQ_einPS, vPw isEFunQ_einNegPS, evalC_einPS, evalC_einNegPS]
private lemma dPow (f : ℚ⟦X⟧) : ∀ n : ℕ, PowerSeries.derivative (f ^ n) = (n : ℚ⟦X⟧) * f ^ (n - 1) * PowerSeries.derivative f
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ', PowerSeries.derivative.leibniz, dPow f n, smul_eq_mul, smul_eq_mul, Nat.add_sub_cancel]
    cases n with | zero => simp | succ m => push_cast; rw [pow_succ]; ring
private def lM {N M : ℕ} (e : Fin M ≃ LI N) (i j : Fin M) : ℚ[X] :=
  let (a, b, c) := (e i).1
  (if (e j).1 = (a, b, c) then Polynomial.C (a : ℚ) * Polynomial.X else 0) +
  (if 1 ≤ b ∧ (e j).1 = (a + 1, b - 1, c) then Polynomial.C (b : ℚ) else 0) +
  (if 1 ≤ b ∧ (e j).1 = (a, b - 1, c) then -Polynomial.C (b : ℚ) else 0) +
  (if 1 ≤ c ∧ (e j).1 = (a - 1, b, c - 1) then Polynomial.C (c : ℚ) else 0) +
  (if 1 ≤ c ∧ (e j).1 = (a, b, c - 1) then -Polynomial.C (c : ℚ) else 0)
private lemma sIL {N M : ℕ} (e : Fin M ≃ LI N) (p : Prop) [Decidable p]
    (t : ℤ × ℕ × ℕ) (ht : p → t.1.natAbs + t.2.1 + t.2.2 ≤ N) (c : ℚ[X]) :
    (∑ j : Fin M, ((if p ∧ (e j).1 = t then c else 0 : ℚ[X]) : ℚ⟦X⟧) * lF e j) =
      if p then (c : ℚ⟦X⟧) * (eQ (t.1 : ℚ) * einPS ^ t.2.1 * einNegPS ^ t.2.2) else 0 := by
  classical
  split_ifs with hp
  · let j₀ := e.symm ⟨t, ht hp⟩; have hj₀ : (e j₀).1 = t := congrArg Subtype.val (e.apply_symm_apply _)
    rw [sum_eq_single j₀]
    · simp [hp, hj₀, lF]
    · intro j _ hne; have hne' : (e j).1 ≠ t := fun h => hne (e.injective (Subtype.ext (h.trans hj₀.symm))); simp [hne']
    · intro hnot; exact absurd (mem_univ j₀) hnot
  · refine sum_eq_zero fun j _ => ?_; simp [hp]
private lemma lSt (s a : ℤ) (n : ℕ) (B C : ℚ⟦X⟧) :
    (if 1 ≤ n then ((Polynomial.C (n : ℚ) : ℚ[X]) : ℚ⟦X⟧) * (eQ ((a + s : ℤ) : ℚ) * B * C) else 0) +
      (if 1 ≤ n then ((-Polynomial.C (n : ℚ) : ℚ[X]) : ℚ⟦X⟧) * (eQ (a : ℚ) * B * C) else 0) =
    (n : ℚ⟦X⟧) * eQ (a : ℚ) * B * C * (eQ (s : ℚ) - 1) := by
  have hcnat : ((Polynomial.C (n : ℚ) : ℚ[X]) : ℚ⟦X⟧) = (n : ℚ⟦X⟧) := by rw [Polynomial.coe_C, ← map_natCast (PowerSeries.C : ℚ →+* ℚ⟦X⟧)]
  rw [Int.cast_add, eQA]; by_cases hn : 1 ≤ n
  · simp only [hn, ↓reduceIte, Polynomial.coe_neg, hcnat]; ring
  · simp [show n = 0 by omega]
private lemma lOde {N M : ℕ} (e : Fin M ≃ LI N) (i : Fin M) :
    ((Polynomial.X : ℚ[X]) : ℚ⟦X⟧) * PowerSeries.derivative (lF e i) = ∑ j, (lM e i j : ℚ⟦X⟧) * lF e j := by
  rcases h_e : (e i).1 with ⟨a, b, c⟩
  have hdeg : a.natAbs + b + c ≤ N := by have h := (e i).2; rw [h_e] at h; exact h
  have ht1 := sIL e True (a, b, c) (fun _ => hdeg) (Polynomial.C (a : ℚ) * Polynomial.X)
  simp only [true_and, ite_true] at ht1
  have ht2 := sIL e (1 ≤ b) (a + 1, b - 1, c) (fun hb => by dsimp; omega) (Polynomial.C (b : ℚ))
  have ht3 := sIL e (1 ≤ b) (a, b - 1, c) (fun hb => by dsimp; omega) (-Polynomial.C (b : ℚ))
  have ht4 := sIL e (1 ≤ c) (a - 1, b, c - 1) (fun hc => by dsimp; omega) (Polynomial.C (c : ℚ))
  have ht5 := sIL e (1 ≤ c) (a, b, c - 1) (fun hc => by dsimp; omega) (-Polynomial.C (c : ℚ))
  dsimp only at ht2 ht3 ht4 ht5
  simp only [lM, h_e, Polynomial.coe_add, add_mul, sum_add_distrib, ht1, ht2, ht3, ht4, ht5]
  have hassoc : ∀ x y₁ y₂ z₁ z₂ : ℚ⟦X⟧, x + y₁ + y₂ + z₁ + z₂ = x + (y₁ + y₂) + (z₁ + z₂) := fun _ _ _ _ _ => by ring
  rw [hassoc, sub_eq_add_neg a 1, lSt 1 a b, lSt (-1) a c, Int.cast_neg, Int.cast_one, ← xDP, ← xDN, lF, h_e]
  simp only [PowerSeries.derivative.leibniz, dEQ, dPow, smul_eq_mul, Polynomial.coe_X, Polynomial.coe_mul, Polynomial.coe_C]; ring
private lemma lRI {N M : ℕ} (e : Fin M ≃ LI N) (g : Fin M → ℚ[X]) (hg : Rform (lF e) g = 0) : g = 0 := by
  let φ : Fin M → ℕ × ℕ × ℕ := fun μ => (((e μ).1.1 + (N : ℤ)).toNat, (e μ).1.2.1, (e μ).1.2.2)
  have hφ : Function.Injective φ := fun μ₁ μ₂ h => e.injective <| Subtype.ext <| by
    have := (e μ₁).2; have := (e μ₂).2
    exact Prod.ext (by have hm := congrArg Prod.fst h; dsimp [φ] at hm; omega)
      (Prod.ext (congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) h) (congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) h))
  have hmul : ∑ μ : Fin M, (g μ : ℚ⟦X⟧) * (PowerSeries.exp ℚ) ^ (φ μ).1 * einPS ^ (φ μ).2.1 * einNegPS ^ (φ μ).2.2 = 0 := by
    have h1 := congrArg (· * eQ (N : ℚ)) hg; rw [zero_mul, Rform, sum_mul] at h1; rw [← h1]
    refine sum_congr rfl fun μ _ => ?_
    have haN : (((e μ).1.1 + (N : ℤ) : ℤ) : ℚ) = ((φ μ).1 : ℚ) := by
      have := (e μ).2; dsimp [φ]; exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ (e μ).1.1 + (N : ℤ))).symm
    have hexp : eQ ((e μ).1.1 : ℚ) * eQ (N : ℚ) = (PowerSeries.exp ℚ) ^ (φ μ).1 := by rw [← eQA, ← Int.cast_natCast N, ← Int.cast_add, haN, eQN]
    dsimp [lF]; rw [← hexp]; ring
  let c : ℕ × ℕ × ℕ → ℚ[X] := fun t => ∑ μ ∈ univ.filter (fun μ => φ μ = t), g μ
  have hsum : ∑ t ∈ univ.image φ, (c t : ℚ⟦X⟧) * (PowerSeries.exp ℚ) ^ t.1 * einPS ^ t.2.1 * einNegPS ^ t.2.2 = 0 := by
    rw [← hmul]; refine (sum_congr rfl fun t _ => ?_).trans (sum_fiberwise_of_maps_to (fun μ _ => mem_image_of_mem φ (mem_univ μ)) _)
    dsimp [c]; rw [pCS, sum_mul, sum_mul, sum_mul]; exact sum_congr rfl fun μ hμ => by rw [(mem_filter.mp hμ).2]
  have hc0 := tIn _ c hsum
  funext μ; have hμc := hc0 (φ μ) (mem_image_of_mem φ (mem_univ μ))
  rwa [show c (φ μ) = g μ from sum_eq_single_of_mem μ (mem_filter.mpr ⟨mem_univ μ, rfl⟩) (fun μ' hμ' hne => absurd (hφ (mem_filter.mp hμ').2) hne)] at hμc
private def shE (S : ℕ) (t : ℤ × ℕ × ℕ) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm (v3 (t.1 + (S : ℤ)).toNat t.2.1 t.2.2)
private lemma sEI {S N : ℕ} (hNS : N ≤ S) {t₁ t₂ : LI N} (h : shE S t₁.1 = shE S t₂.1) : t₁ = t₂ := by
  have h0 := congrArg (fun f : Fin 3 →₀ ℕ => f 0) h; have h1 := congrArg (fun f : Fin 3 →₀ ℕ => f 1) h; have h2 := congrArg (fun f : Fin 3 →₀ ℕ => f 2) h
  have := t₁.2; have := t₂.2; exact Subtype.ext (Prod.ext (by dsimp [shE] at h0; omega) (Prod.ext h1 h2))
private lemma sEA {k D : ℕ} (t₂ : LI (k + 1)) (s : Fin 3 →₀ ℕ) (hs : s 0 + s 1 + s 2 ≤ D) :
    ∃ t₁ : LI (k + D + 1), shE (k + D + 1) t₁.1 = shE (k + D + 1) t₂.1 + s := by
  have := t₂.2; refine ⟨⟨(t₂.1.1 + (s 0 : ℤ), t₂.1.2.1 + s 1, t₂.1.2.2 + s 2), by dsimp; omega⟩, Finsupp.ext fun i => ?_⟩
  fin_cases i <;> first | (change (t₂.1.1 + (s 0 : ℤ) + ((k + D + 1 : ℕ) : ℤ)).toNat = (t₂.1.1 + ((k + D + 1 : ℕ) : ℤ)).toNat + s 0; omega) | rfl

/-- `ℚ`-algebraic independence of `(exp α, einC α, einC (-α))`. -/
theorem algIndep_exp_ein_pair (α : ℂ) (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0) :
    AlgebraicIndependent ℚ (Matrix.vecCons (Complex.exp α) (Matrix.vecCons (einC α) (Matrix.vecCons (einC (-α)) Matrix.vecEmpty))) := by
  classical
  let w : Fin 3 → ℂ := v3 (Complex.exp α) (einC α) (einC (-α))
  rw [algebraicIndependent_iff]; intro P hP0; by_contra hPne
  let d := (minpoly ℚ α).natDegree; have hd : 1 ≤ d := minpoly.natDegree_pos hα.isIntegral
  let D := P.totalDegree; let k := 10 * d * D + 10; let N₁ := k + D + 1; let N₂ := k + 1
  let M₁ := Nat.card (LI N₁); let M₂ := Nat.card (LI N₂)
  let e₁ : Fin M₁ ≃ LI N₁ := (@Finite.equivFinOfCardEq (LI N₁) (finL (k + D)) M₁ rfl).symm
  let e₂ : Fin M₂ ≃ LI N₂ := (@Finite.equivFinOfCardEq (LI N₂) (finL k) M₂ rfl).symm
  let K := IntermediateField.adjoin ℚ {α}
  let t₁ : Fin M₁ → (Fin 3 →₀ ℕ) := fun μ => shE N₁ (e₁ μ).1; let t₂ : Fin M₂ → (Fin 3 →₀ ℕ) := fun μ₂ => shE N₁ (e₂ μ₂).1
  have ht₁ : Function.Injective t₁ := fun _ _ h => e₁.injective (sEI le_rfl h)
  have ht₂ : Function.Injective t₂ := fun _ _ h => e₂.injective (sEI (by omega : N₂ ≤ N₁) h)
  let Q : Fin M₂ → MvPolynomial (Fin 3) ℚ := fun μ₂ => P * monomial (t₂ μ₂) 1
  let b : Fin M₂ → Fin M₁ → K := fun μ₂ μ => algebraMap ℚ K ((Q μ₂).coeff (t₁ μ))
  have hmul : ∀ μ₂ u, (Q μ₂).coeff u ≠ 0 → ∃ μ, t₁ μ = u := fun μ₂ u hu => by
    dsimp [Q] at hu; rw [coeff_mul_monomial'] at hu; split_ifs at hu with hle
    · have hdeg := le_totalDegree (mem_support_iff.mpr (by simpa using hu)); rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at hdeg
      obtain ⟨t, ht⟩ := sEA (e₂ μ₂) (u - t₂ μ₂) (hdeg.trans (le_refl D))
      exact ⟨e₁.symm t, by dsimp [t₁]; rw [e₁.apply_symm_apply, ht, add_tsub_cancel_of_le hle]⟩
    · exact absurd rfl hu
  have hb : LinearIndependent K b := by
    rw [Fintype.linearIndependent_iff]; intro lam hlam
    let PK := MvPolynomial.map (algebraMap ℚ K) P
    have hPK : PK ≠ 0 := fun h => hPne (map_injective _ (algebraMap ℚ K).injective (by dsimp [PK] at h; rw [h, map_zero]))
    let R := ∑ μ₂, monomial (t₂ μ₂) (lam μ₂)
    have hall : ∀ u, (PK * R).coeff u = 0 := fun u => by
      dsimp [R]; rw [mul_sum, coeff_sum]
      by_cases hu : ∃ μ, t₁ μ = u
      · obtain ⟨μ, rfl⟩ := hu; have h1 := congrFun hlam μ; rw [Finset.sum_apply, Pi.zero_apply] at h1; rw [← h1]
        refine sum_congr rfl fun μ₂ _ => ?_; dsimp [Q, b]; rw [coeff_mul_monomial', coeff_mul_monomial', mul_one, coeff_map]
        by_cases hle : t₂ μ₂ ≤ t₁ μ <;> simp [hle, mul_comm]
      · refine sum_eq_zero fun μ₂ _ => ?_; rw [coeff_mul_monomial']; split_ifs with hle
        · have h0 : P.coeff (u - t₂ μ₂) = 0 := by by_contra hne; exact hu (hmul μ₂ u (by simp [Q, coeff_mul_monomial', hle, hne]))
          rw [coeff_map, h0, map_zero, zero_mul]
        · rfl
    have hR0 : R = 0 := (mul_eq_zero.mp (MvPolynomial.ext _ _ fun u => by simp [hall u])).resolve_left hPK
    intro μ₂; have hc : R.coeff (t₂ μ₂) = 0 := by rw [hR0]; simp
    rw [show R = ∑ μ₂, monomial (t₂ μ₂) (lam μ₂) from rfl, coeff_sum, sum_eq_single μ₂ (fun μ₂' _ hne => by simp [coeff_monomial, ht₂.ne hne]) (fun hnot => absurd (mem_univ μ₂) hnot)] at hc; simpa using hc
  have hev : ∀ μ, evalC (lF e₁ μ) α = Complex.exp (-(N₁ : ℂ) * α) * ∏ i : Fin 3, w i ^ (t₁ μ i) := fun μ => by
    rw [lEv, Fin.prod_univ_three]
    have hpow : Complex.exp (((e₁ μ).1.1 : ℂ) * α) = Complex.exp (-(N₁ : ℂ) * α) * w 0 ^ (t₁ μ 0) := by
      have h0 : w 0 ^ (t₁ μ 0) = Complex.exp (((t₁ μ 0 : ℤ) : ℂ) * α) := by simp [w, v3, ← Complex.exp_nat_mul, mul_comm]
      have := (e₁ μ).2; have hc : ((t₁ μ 0 : ℤ) : ℂ) = ((e₁ μ).1.1 : ℂ) + (N₁ : ℂ) := by exact_mod_cast (by dsimp [t₁, shE]; omega : (t₁ μ 0 : ℤ) = (e₁ μ).1.1 + N₁)
      rw [h0, ← Complex.exp_add, show -(N₁ : ℂ) * α + ((t₁ μ 0 : ℤ) : ℂ) * α = ((e₁ μ).1.1 : ℂ) * α by rw [hc]; ring]
    rw [hpow, show w 1 ^ (t₁ μ 1) = einC α ^ (e₁ μ).1.2.1 from rfl, show w 2 ^ (t₁ μ 2) = einC (-α) ^ (e₁ μ).1.2.2 from rfl]; ring
  have hrel : ∀ μ₂, ∑ μ, algebraMap K ℂ (b μ₂ μ) * evalC (lF e₁ μ) α = 0 := fun μ₂ => by
    have h1 : ∀ μ, algebraMap K ℂ (b μ₂ μ) * evalC (lF e₁ μ) α = Complex.exp (-(N₁ : ℂ) * α) * (algebraMap ℚ ℂ ((Q μ₂).coeff (t₁ μ)) * ∏ i, w i ^ (t₁ μ i)) := fun μ => by rw [hev, ← IsScalarTower.algebraMap_apply ℚ K ℂ]; ring
    simp_rw [h1, ← mul_sum]; rw [show (∑ μ, algebraMap ℚ ℂ ((Q μ₂).coeff (t₁ μ)) * ∏ i, w i ^ (t₁ μ i)) = aeval w (Q μ₂) by
      rw [aeval_def, eval₂_eq', show ∑ μ, algebraMap ℚ ℂ ((Q μ₂).coeff (t₁ μ)) * ∏ i, w i ^ (t₁ μ i) = ∑ u ∈ univ.image t₁, algebraMap ℚ ℂ ((Q μ₂).coeff u) * ∏ i, w i ^ u i from by rw [sum_image fun _ _ _ _ h => ht₁ h]]
      exact (sum_subset (fun u hu => let ⟨μ, hm⟩ := hmul μ₂ u (mem_support_iff.mp hu); hm ▸ mem_image_of_mem t₁ (mem_univ μ)) (fun u _ hu => by rw [notMem_support_iff.mp hu, map_zero, zero_mul])).symm]
    rw [show Q μ₂ = P * monomial (t₂ μ₂) 1 from rfl, map_mul, show aeval w P = 0 from hP0, zero_mul, mul_zero]
  let μ₀ := e₁.symm ⟨(0, 0, 0), Nat.zero_le _⟩
  exact lBt d D hd <| siegel_shidlovskii_relation_count (lF e₁) (lEf e₁) Polynomial.X (lM e₁) (lOde e₁) (lRI e₁)
    α hα hα0 (by rw [Polynomial.aeval_X]; exact hα0) μ₀ (by rw [lEv, show (e₁ μ₀).1 = (0, 0, 0) from congrArg Subtype.val (e₁.apply_symm_apply _)]; simp) M₂ b hb hrel
end S5

/- S6 -/
section S6
open MvPolynomial
open Complex (I I_sq I_ne_zero ofReal_ne_zero exp_ne_zero exp_neg exp_mul_I cos_neg sin_neg)
private abbrev MV3 := MvPolynomial (Fin 3) ℚ
private abbrev G3 := MV3 × MV3
private lemma aR {x : ℝ} (hx : IsAlgebraic ℚ x) : IsAlgebraic ℚ (x : ℂ) :=
  let ⟨p, hp, hpx⟩ := hx
  ⟨p, hp, by rw [Polynomial.aeval_def, show algebraMap ℚ ℂ = Complex.ofRealHom.comp (algebraMap ℚ ℝ) from RingHom.ext fun q => by simp, show (x : ℂ) = Complex.ofRealHom x from rfl, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hpx, map_zero]⟩
private lemma aIM {z : ℂ} (hz : IsAlgebraic ℚ z) : IsAlgebraic ℚ (I * z) := by
  have hI : IsAlgebraic ℚ I := ⟨Polynomial.X ^ 2 + 1, fun h => by have hc := congrArg (Polynomial.eval 0) h; simp at hc, by simp⟩
  exact isAlgebraic_iff_isIntegral.mpr (hI.isIntegral.mul hz.isIntegral)
private lemma iR {ι : Type*} {f : ι → ℝ} (h : AlgebraicIndependent ℚ (fun i => (f i : ℂ))) : AlgebraicIndependent ℚ f :=
  algebraicIndependent_iff.mpr fun p hp => algebraicIndependent_iff.mp h p <| by
    rw [aeval_def, show algebraMap ℚ ℂ = Complex.ofRealHom.comp (algebraMap ℚ ℝ) from RingHom.ext fun q => by simp,
      show (fun i => (f i : ℂ)) = fun i => Complex.ofRealHom (f i) from rfl, ← hom_eval₂, ← aeval_def, hp, map_zero]
private lemma iC2 {A : Type*} [CommRing A] [Algebra ℚ A] {w : Fin 3 → A} (h : AlgebraicIndependent ℚ w)
    (a b : Fin 3) (hab : a ≠ b) : AlgebraicIndependent ℚ (Matrix.vecCons (w a) (Matrix.vecCons (w b) Matrix.vecEmpty)) := by
  convert h.comp (vec2 a b) (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [vec2]) using 1; ext i; fin_cases i <;> rfl
private lemma iR3 (f : Fin 3 → ℝ) (g : Fin 3 → ℂ) (hg : AlgebraicIndependent ℚ g) (h : ∀ i, g i = (f i : ℂ)) :
    AlgebraicIndependent ℚ (Matrix.vecCons (f 0) (Matrix.vecCons (f 1) (Matrix.vecCons (f 2) Matrix.vecEmpty))) :=
  iR <| by convert hg using 1; ext i; fin_cases i <;> exact (h _).symm
private def eG (v : Fin 3 → ℂ) (p : G3) : ℂ := aeval v p.1 + I * aeval v p.2
private def gM (p q : G3) : G3 := (p.1 * q.1 - p.2 * q.2, p.1 * q.2 + p.2 * q.1)
private lemma eGM (v : Fin 3 → ℂ) (p q : G3) : eG v (gM p q) = eG v p * eG v q := by
  dsimp only [eG, gM]; simp only [map_sub, map_add, map_mul]; linear_combination -(aeval v p.2 * aeval v q.2) * I_sq
private def gP (p : G3) : ℕ → G3 | 0 => (1, 0) | n + 1 => gM (gP p n) p
private lemma eGP (v : Fin 3 → ℂ) (p : G3) : ∀ n, eG v (gP p n) = eG v p ^ n
  | 0 => by simp [eG, gP]
  | n + 1 => by rw [gP, eGM, eGP v p n, pow_succ]
private def wT (c : Bool) (v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  v3 (if c then (v 0 + (v 0)⁻¹) / 2 else (v 0 - (v 0)⁻¹) / (2 * I)) ((v 1 - v 2) / (2 * I)) (-(v 1 + v 2) / 2)
private lemma iTr (isCos : Bool) (z : ℂ) (hz : IsAlgebraic ℚ z) (hz0 : z ≠ 0) :
    AlgebraicIndependent ℚ (v3 (if isCos then Complex.cos z else Complex.sin z) (siC z) (cinC z)) := by
  classical
  rw [algebraicIndependent_iff]; intro P hP0
  let D := P.totalDegree
  let gDen : G3 := (0, 2 * X 0)
  let gT : G3 := if isCos then (0, X 0 ^ 2 + 1) else (X 0 ^ 2 - 1, 0)
  let gSi : G3 := (X 0 * (X 1 - X 2), 0); let gCin : G3 := (0, -(X 0 * (X 1 + X 2)))
  let tm : (Fin 3 →₀ ℕ) → G3 := fun m => gM (C (P.coeff m), 0)
    (gM (gP gDen (D - (m 0 + m 1 + m 2))) (gM (gP gT (m 0)) (gM (gP gSi (m 1)) (gP gCin (m 2)))))
  let Q₁ : MV3 := ∑ m ∈ P.support, (tm m).1; let Q₂ : MV3 := ∑ m ∈ P.support, (tm m).2
  have hEvQ : ∀ v : Fin 3 → ℂ, v 0 ≠ 0 → aeval v Q₁ + I * aeval v Q₂ = (2 * I * v 0) ^ D * aeval (wT isCos v) P := by
    intro v hv0; let u := 2 * I * v 0
    have hDen : eG v gDen = u := by simp [eG, gDen, u]; ring
    have hT : eG v gT = u * wT isCos v 0 := by cases isCos <;> simp [eG, gT, wT, v3, u] <;> field_simp [hv0]
    have hSi : eG v gSi = u * wT isCos v 1 := by simp [eG, gSi, wT, v3, u]; field_simp
    have hCin : eG v gCin = u * wT isCos v 2 := by simp [eG, gCin, wT, v3, u]; ring
    have hsum : aeval v Q₁ + I * aeval v Q₂ = ∑ m ∈ P.support, eG v (tm m) := by
      dsimp only [Q₁, Q₂]; rw [map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; rfl
    rw [hsum, aeval_def, eval₂_eq', Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm => ?_
    have hdeg := le_totalDegree hm; rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at hdeg
    have hdeg' : D - (m 0 + m 1 + m 2) + m 0 + m 1 + m 2 = D := by omega
    dsimp only [tm]; rw [eGM, eGM, eGM, eGM, eGP, eGP, eGP, eGP, hDen, hT, hSi, hCin]
    have hC : eG v (C (P.coeff m), 0) = algebraMap ℚ ℂ (P.coeff m) := by simp [eG]
    rw [hC, Fin.prod_univ_three, mul_pow u (wT isCos v 0), mul_pow u (wT isCos v 1), mul_pow u (wT isCos v 2)]
    rw [show algebraMap ℚ ℂ (P.coeff m) * (u ^ (D - (m 0 + m 1 + m 2)) * (u ^ m 0 * wT isCos v 0 ^ m 0 * (u ^ m 1 * wT isCos v 1 ^ m 1 * (u ^ m 2 * wT isCos v 2 ^ m 2)))) =
      u ^ (D - (m 0 + m 1 + m 2) + m 0 + m 1 + m 2) * (algebraMap ℚ ℂ (P.coeff m) * (wT isCos v 0 ^ m 0 * wT isCos v 1 ^ m 1 * wT isCos v 2 ^ m 2)) by simp only [pow_add]; ring, hdeg']
  let v := v3 (Complex.exp (I * z)) (einC (I * z)) (einC (-(I * z)))
  have hQ0 : aeval v Q₁ + I * aeval v Q₂ = 0 := by
    have hw : wT isCos v = v3 (if isCos then Complex.cos z else Complex.sin z) (siC z) (cinC z) := by
      ext i; fin_cases i
      · cases isCos <;> simp [wT, v, v3] <;> rw [← exp_neg, show I * z = z * I by ring, show -(z * I) = (-z) * I by ring, exp_mul_I, exp_mul_I, cos_neg, sin_neg]
        · field_simp [I_ne_zero]; ring
        · ring
      · simp [wT, v, v3, einC_mul_I, einC_neg_mul_I]; field_simp [I_ne_zero]; ring
      · simp [wT, v, v3, einC_mul_I, einC_neg_mul_I]
    rw [hEvQ v (exp_ne_zero _), hw, hP0, mul_zero]
  have hQsq0 : aeval v (Q₁ ^ 2 + Q₂ ^ 2) = 0 := by
    simp only [map_add, map_pow]; linear_combination (aeval v Q₁ - I * aeval v Q₂) * hQ0 + (aeval v Q₂) ^ 2 * I_sq
  have hQsq : Q₁ ^ 2 + Q₂ ^ 2 = 0 := algebraicIndependent_iff.mp (algIndep_exp_ein_pair (I * z) (aIM hz) (mul_ne_zero I_ne_zero hz0)) (Q₁ ^ 2 + Q₂ ^ 2) hQsq0
  have hQ12 : Q₁ = 0 ∧ Q₂ = 0 := by
    have hpt : ∀ r : Fin 3 → ℚ, eval r Q₁ = 0 ∧ eval r Q₂ = 0 := fun r => by
      have hr := congrArg (eval r) hQsq; simp only [map_add, map_pow, map_zero] at hr; exact ⟨by nlinarith, by nlinarith⟩
    exact ⟨MvPolynomial.funext fun r => (hpt r).1, MvPolynomial.funext fun r => (hpt r).2⟩
  let S : Fin 3 → Set ℚ := v3 {q | ∃ n : ℕ, 1 ≤ n ∧ q = ((n : ℚ) + (n : ℚ)⁻¹) / 2} Set.univ Set.univ
  refine funext_set S (fun i => by
    fin_cases i
    · refine Set.infinite_of_injective_forall_mem (fun m n (h : (((m + 1 : ℕ) : ℚ) + ((m + 1 : ℕ) : ℚ)⁻¹) / 2 = (((n + 1 : ℕ) : ℚ) + ((n + 1 : ℕ) : ℚ)⁻¹) / 2) => ?_) (fun n => ⟨n + 1, Nat.succ_pos n, rfl⟩)
      let a : ℚ := (m + 1 : ℕ); let b : ℚ := (n + 1 : ℕ)
      have ha0 : a ≠ 0 := by positivity
      have hb0 : b ≠ 0 := by positivity
      have h1 := congrArg (· * (2 * a * b)) h; field_simp at h1
      rcases mul_eq_zero.mp (by linear_combination h1 : (a - b) * (a * b - 1) = 0) with hd | hm1
      · exact Nat.succ.inj (Nat.cast_injective (sub_eq_zero.mp hd))
      · have hmn : (m + 1) * (n + 1) = 1 := by exact_mod_cast (by simpa [a, b] using sub_eq_zero.mp hm1 : ((m + 1 : ℕ) : ℚ) * ((n + 1 : ℕ) : ℚ) = 1)
        nlinarith
    · exact Set.infinite_univ
    · exact Set.infinite_univ) fun x hx => by
    obtain ⟨n, hn, hxn⟩ := hx 0 trivial
    let e' : ℂ := if isCos then (n : ℂ) else I * (n : ℂ)
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have he' : e' ≠ 0 := by cases isCos <;> simp [e', hn0]
    let v₀ := v3 e' (I * (x 1 : ℂ) - (x 2 : ℂ)) (-(I * (x 1 : ℂ)) - (x 2 : ℂ))
    have hw₀ : wT isCos v₀ = fun i => (x i : ℂ) := by
      ext i; fin_cases i
      · cases isCos with
        | false => simp [wT, v₀, v3, e', hxn]; field_simp [I_ne_zero, hn0]
        | true => simp [wT, v₀, v3, e', hxn]
      · simp [wT, v₀, v3]; field_simp [I_ne_zero]; ring
      · simp [wT, v₀, v3]
    have hmul0 : (2 * I * e') ^ D * aeval (fun i => (x i : ℂ)) P = 0 := by
      have h := hEvQ v₀ he'; rw [hw₀, hQ12.1, hQ12.2, map_zero, mul_zero, add_zero] at h; exact h.symm
    have hPℂ : aeval (fun i => (x i : ℂ)) P = 0 := (mul_eq_zero.mp hmul0).resolve_left (pow_ne_zero D (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) he'))
    exact (algebraMap ℚ ℂ).injective <| by
      change algebraMap ℚ ℂ (P.eval₂ (RingHom.id ℚ) x) = algebraMap ℚ ℂ 0; rw [hom_eval₂, map_zero]; simpa [aeval_def] using hPℂ

/-- `ℚ`-algebraic independence of `(exp α, einC α)`. -/
theorem algIndep_exp_ein (α : ℂ) (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0) :
    AlgebraicIndependent ℚ (Matrix.vecCons (Complex.exp α) (Matrix.vecCons (einC α) Matrix.vecEmpty)) :=
  iC2 (algIndep_exp_ein_pair α hα hα0) 0 1 (by decide)

/-- `ℚ`-algebraic independence of `(exp x, einR x)`. -/
theorem algIndep_exp_ein_real (x : ℝ) (hx : IsAlgebraic ℚ x) (hx0 : x ≠ 0) :
    AlgebraicIndependent ℚ (Matrix.vecCons (Real.exp x) (Matrix.vecCons (einR x) Matrix.vecEmpty)) :=
  iR <| by convert algIndep_exp_ein (x : ℂ) (aR hx) (ofReal_ne_zero.mpr hx0) using 1; ext i; fin_cases i <;> simp [einC_ofReal_eq_einR]

/-- Transcendence of `einC α`. -/
theorem transcendental_einC (α : ℂ) (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0) : Transcendental ℚ (einC α) :=
  (algIndep_exp_ein α hα hα0).transcendental 1

/-- Transcendence of `einR x`. -/
theorem transcendental_einR (x : ℝ) (hx : IsAlgebraic ℚ x) (hx0 : x ≠ 0) : Transcendental ℚ (einR x) :=
  (algIndep_exp_ein_real x hx hx0).transcendental 1

/-- `ℚ`-algebraic independence of `(cos α, siC α, cinC α)`. -/
theorem algIndep_cos_si_cin (α : ℂ) (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0) :
    AlgebraicIndependent ℚ (Matrix.vecCons (Complex.cos α) (Matrix.vecCons (siC α) (Matrix.vecCons (cinC α) Matrix.vecEmpty))) :=
  iTr true α hα hα0

/-- `ℚ`-algebraic independence of `(sin α, siC α, cinC α)`. -/
theorem algIndep_sin_si_cin (α : ℂ) (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0) :
    AlgebraicIndependent ℚ (Matrix.vecCons (Complex.sin α) (Matrix.vecCons (siC α) (Matrix.vecCons (cinC α) Matrix.vecEmpty))) :=
  iTr false α hα hα0

/-- `ℚ`-algebraic independence of `(siC α, cinC α)`. -/
theorem algIndep_si_cin (α : ℂ) (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0) :
    AlgebraicIndependent ℚ (Matrix.vecCons (siC α) (Matrix.vecCons (cinC α) Matrix.vecEmpty)) :=
  iC2 (algIndep_cos_si_cin α hα hα0) 1 2 (by decide)

/-- Transcendence of `siC α`. -/
theorem transcendental_siC (α : ℂ) (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0) : Transcendental ℚ (siC α) :=
  (algIndep_si_cin α hα hα0).transcendental 0

/-- Transcendence of `cinC α`. -/
theorem transcendental_cinC (α : ℂ) (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0) : Transcendental ℚ (cinC α) :=
  (algIndep_si_cin α hα hα0).transcendental 1

/-- `ℚ`-algebraic independence of `(cos x, siR x, cinR x)`. -/
theorem algIndep_cos_si_cin_real (x : ℝ) (hx : IsAlgebraic ℚ x) (hx0 : x ≠ 0) :
    AlgebraicIndependent ℚ (Matrix.vecCons (Real.cos x) (Matrix.vecCons (siR x) (Matrix.vecCons (cinR x) Matrix.vecEmpty))) :=
  iR3 (v3 (Real.cos x) (siR x) (cinR x)) _ (algIndep_cos_si_cin x (aR hx) (ofReal_ne_zero.mpr hx0)) fun i => by
    fin_cases i <;> simp [v3, siC_ofReal_eq_siR, cinC_ofReal_eq_cinR]

/-- `ℚ`-algebraic independence of `(sin x, siR x, cinR x)`. -/
theorem algIndep_sin_si_cin_real (x : ℝ) (hx : IsAlgebraic ℚ x) (hx0 : x ≠ 0) :
    AlgebraicIndependent ℚ (Matrix.vecCons (Real.sin x) (Matrix.vecCons (siR x) (Matrix.vecCons (cinR x) Matrix.vecEmpty))) :=
  iR3 (v3 (Real.sin x) (siR x) (cinR x)) _ (algIndep_sin_si_cin x (aR hx) (ofReal_ne_zero.mpr hx0)) fun i => by
    fin_cases i <;> simp [v3, siC_ofReal_eq_siR, cinC_ofReal_eq_cinR]

/-- `ℚ`-algebraic independence of `(siR x, cinR x)`. -/
theorem algIndep_si_cin_real (x : ℝ) (hx : IsAlgebraic ℚ x) (hx0 : x ≠ 0) :
    AlgebraicIndependent ℚ (Matrix.vecCons (siR x) (Matrix.vecCons (cinR x) Matrix.vecEmpty)) :=
  iC2 (algIndep_cos_si_cin_real x hx hx0) 1 2 (by decide)

/-- Transcendence of `siR x`. -/
theorem transcendental_siR (x : ℝ) (hx : IsAlgebraic ℚ x) (hx0 : x ≠ 0) : Transcendental ℚ (siR x) :=
  (algIndep_si_cin_real x hx hx0).transcendental 0

/-- Transcendence of `cinR x`. -/
theorem transcendental_cinR (x : ℝ) (hx : IsAlgebraic ℚ x) (hx0 : x ≠ 0) : Transcendental ℚ (cinR x) :=
  (algIndep_si_cin_real x hx hx0).transcendental 1

/-- O3 control at zero for `einC`, `siC`, `cinC`, `(exp 0, einC 0)`. -/
theorem o3_ein_si_cin_zero_algebraic :
    einC 0 = 0 ∧ siC 0 = 0 ∧ cinC 0 = 0 ∧
      ¬ AlgebraicIndependent ℚ (Matrix.vecCons (Complex.exp 0) (Matrix.vecCons (einC 0) Matrix.vecEmpty)) :=
  ⟨by unfold einC; simp, by unfold siC; simp, by unfold cinC; simp,
    fun h => MvPolynomial.X_ne_zero (1 : Fin 2) (algebraicIndependent_iff.mp h (X 1) (by simp [einC]))⟩
end S6
end
end PiTower.Round8ExpEinSiCinAlgIndep
