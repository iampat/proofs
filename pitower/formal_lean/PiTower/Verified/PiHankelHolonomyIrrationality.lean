import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Substitution
import PiTower.Verified.PsdGramAndChebyshevHankel

/-!
# Holonomy-Native Hankel Proof of the Irrationality of `π`
(`PiTower.Verified.PiHankelHolonomyIrrationality`)

Clean-room Lean 4 module. It proves the arithmetic hypothesis
`PiTower.PsdGramAndChebyshevHankel.PiMomentIntegrality` unconditionally and deduces
`Irrational Real.pi` through `irrational_of_piMomentIntegrality` (PSD Gram / shifted Chebyshev
Hankel determinant bound with row clearing). No theorem here uses `irrational_pi`,
`transcendental_pi`, the series `hasSum_zeta_two`, or the prime number theorem (checked by a
transitive constant-closure scan); the only `lcm` bound used is the elementary
`lcm(1..k) ≤ C (149/50)^k` of `ChebyshevSubThreeLcm`.

Moments `I_k = ∫_0^1 w u^k` with `w = √2/(t² + √2 t + 1)` and `u = √2 t/(t² + √2 t + 1)`.

1. **Power-series arithmetic over `ℚ`.** `A0 = ∑ choose(2m, m) X^m` with
   `(1 - 4X) A0² = 1` (`A0_sq`), `J = (1 + X)⁻¹`, `y = X² J² / 2`, and
   `S = J · A0(y)` (`PowerSeries.subst`), so that `(1 + 2X - X²) S² = 1` (`P_S_sq`) by pushing
   `A0_sq` through the substitution algebra map. Differentiating gives the holonomic ODE
   `P S' + (1 - X) S = 0` (`ode_S`). With `T' = S`, `T(0) = 0` and `D = -S T`,
   `P D' + (1 - X) D = -1` (`ode_D`). Both coefficient sequences `s_k`, `d_k` satisfy
   `(k + 2) a_(k+2) + (2k + 3) a_(k+1) - (k + 1) a_k = 0` (`s_rec`, `d_rec`).
2. **Denominators.** `2^⌊k/2⌋ s_k ∈ ℤ` (`two_pow_mul_s`, from the explicit expansion of
   `A0(y)`: only `y^j` with `2j ≤ k` contribute, each carrying `2^(-j)`), hence
   `piDen k · s_k / 4 ∈ ℤ` (`piDen_mul_gamma`) and `piDen k · d_k ∈ ℤ` (`piDen_mul_delta`,
   termwise over the Cauchy product, `m ∣ lcm(1..k)`).
3. **Analysis.** Three fundamental-theorem-of-calculus computations on `[0, 1]`:
   `(arctan((t² + √2 t)/(1 + √2 t)))' = w` gives `I_0 = π/4`; `(-(√2 t + 2)/(t² + √2 t + 1))' =
   w u + w` gives `I_1 + I_0 = 1`; and `F_n = u^(n+1) (t² - 1)/(t² + √2 t + 1)`, vanishing at
   both ends, gives the same three-term recurrence for `I_k` (`piMoment_rec`).
4. **Main results.** `piMoment_eq`: `I_k = π γ_k - δ_k` with `γ_k = s_k / 4`, `δ_k = d_k`;
   `piMomentIntegrality : PiMomentIntegrality`; `holonomy_hankel_not_rat_pi : Irrational π`.
5. **O3 witnesses.** `o3_piMoment_values` (`I_0, …, I_5` exactly; `γ_4 = 17/8`, `δ_4 = 20/3`),
   `o3_pi_enclosure` (`160/51 < π < 1744/555` from `I_4, I_5 > 0`, no library bound on `π`),
   and `o3_dyadic_factor_needed` (`γ_12 = 93109/64` is not cleared by `4 · lcm(1..12) = 110880`,
   so the factor `2^((k+1)/2)` in `piDen` is needed).
-/

namespace PiTower.PiHankelHolonomyIrrationality

open PowerSeries Finset
open PiTower.PsdGramAndChebyshevHankel

/-! ## Section 1: Power-series arithmetic (`S`, `D`, recurrences, dyadic and `lcm` clearing) -/


/-- The integers inside `ℚ`, as a subring. -/
def intQ : Subring ℚ := (Int.castRingHom ℚ).range

theorem mem_intQ {x : ℚ} : x ∈ intQ ↔ ∃ z : ℤ, x = z := by
  simp only [intQ, RingHom.mem_range, eq_comm, eq_intCast]

theorem natCast_mem_intQ (m : ℕ) : (m : ℚ) ∈ intQ := mem_intQ.mpr ⟨m, by simp⟩

theorem two_pow_mem_intQ (m : ℕ) : (2 : ℚ) ^ m ∈ intQ :=
  intQ.pow_mem (by exact_mod_cast natCast_mem_intQ 2) m

/-- A power series over `ℚ` with integer coefficients. -/
def IntCoeffs (F : ℚ⟦X⟧) : Prop := ∀ n, coeff n F ∈ intQ

theorem IntCoeffs.mul {F G : ℚ⟦X⟧} (hF : IntCoeffs F) (hG : IntCoeffs G) : IntCoeffs (F * G) :=
  fun n => by
    rw [coeff_mul]
    exact intQ.sum_mem fun p _ => intQ.mul_mem (hF p.1) (hG p.2)

theorem IntCoeffs.one : IntCoeffs 1 := fun n => by
  rw [coeff_one]; split_ifs
  · exact intQ.one_mem
  · exact intQ.zero_mem

theorem IntCoeffs.pow {F : ℚ⟦X⟧} (hF : IntCoeffs F) (m : ℕ) : IntCoeffs (F ^ m) := by
  induction m with
  | zero => simpa using IntCoeffs.one
  | succ m ih => rw [pow_succ]; exact ih.mul hF

/-! ### The central binomial series `A0 = (1 - 4X)^(-1/2)` -/

/-- `A0 = ∑ choose(2m, m) X^m`. -/
noncomputable def A0 : ℚ⟦X⟧ := mk fun m => (((2 * m).choose m : ℕ) : ℚ)

theorem coeff_X_mul' (F : ℚ⟦X⟧) (n : ℕ) :
    coeff (n + 1) (X * F) = coeff n F := coeff_succ_X_mul n F

theorem ode_A0 : (1 - 4 * X) * d⁄dX A0 = 2 * A0 := by
  ext n
  have h4 : (4 : ℚ⟦X⟧) = C 4 := (map_ofNat C 4).symm
  have h2 : (2 : ℚ⟦X⟧) = C 2 := (map_ofNat C 2).symm
  rw [sub_mul, one_mul, mul_assoc, h4, h2, map_sub, coeff_C_mul, coeff_C_mul]
  cases n with
  | zero => simp [coeff_derivative, A0]
  | succ m =>
    rw [coeff_X_mul', coeff_derivative, coeff_derivative]
    simp only [A0, coeff_mk]
    have hcb : ((m + 1 + 1 : ℕ) : ℚ) * (((2 * (m + 1 + 1)).choose (m + 1 + 1) : ℕ) : ℚ) =
        2 * ((2 * (m + 1) + 1 : ℕ) : ℚ) * (((2 * (m + 1)).choose (m + 1) : ℕ) : ℚ) := by
      have := PiTower.ArcsinDenominatorAndS6.succ_mul_centralBinom (m + 1)
      rw [show 2 * (m + 1) + 2 = 2 * (m + 1 + 1) by ring] at this
      exact_mod_cast this
    push_cast at hcb ⊢
    linear_combination hcb

theorem A0_sq : (1 - 4 * X) * A0 ^ 2 = 1 := by
  apply derivative.ext
  · have hd : d⁄dX (1 - 4 * X : ℚ⟦X⟧) = -4 := by
      have h4 : (4 : ℚ⟦X⟧) = C 4 := (map_ofNat C 4).symm
      rw [map_sub, derivative_one, h4, Derivation.leibniz, derivative_C, derivative_X]
      simp
    rw [Derivation.leibniz, hd, Derivation.leibniz_pow, derivative_one]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    linear_combination (2 * A0) * ode_A0
  · simp [A0]

/-! ### `J = (1 + X)⁻¹` and the substitution `y = X² J² / 2` -/

noncomputable def J : ℚ⟦X⟧ := mk fun n => (-1 : ℚ) ^ n

theorem one_add_X_mul_J : (1 + X) * J = 1 := by
  ext n
  rw [add_mul, one_mul, map_add]
  cases n with
  | zero => simp [J]
  | succ m =>
    rw [coeff_X_mul']
    simp [J, coeff_one, pow_succ]

theorem J_int : IntCoeffs J := fun n => by
  simp only [J, coeff_mk]
  exact intQ.pow_mem (intQ.neg_mem intQ.one_mem) n

noncomputable def y : ℚ⟦X⟧ := C (1 / 2) * X ^ 2 * J ^ 2

theorem hasSubst_y : HasSubst y := HasSubst.of_constantCoeff_zero' (by simp [y])

/-- `V = A0(y)`. -/
noncomputable def V : ℚ⟦X⟧ := A0.subst y

/-- `S = (1 + X)⁻¹ A0(X² / (2 (1 + X)²)) = (1 + 2X - X²)^(-1/2)`. -/
noncomputable def S : ℚ⟦X⟧ := J * V

theorem V_sq : (1 - 4 * y) * V ^ 2 = 1 := by
  have h := congrArg (substAlgHom (R := ℚ) hasSubst_y) A0_sq
  rw [map_mul, map_sub, map_one, map_mul, map_pow, map_ofNat, coe_substAlgHom,
    subst_X hasSubst_y] at h
  exact h

/-- The quadratic `P = 1 + 2X - X²`. -/
noncomputable def P : ℚ⟦X⟧ := 1 + 2 * X - X ^ 2

theorem P_S_sq : P * S ^ 2 = 1 := by
  have hC : (4 : ℚ⟦X⟧) * C (1 / 2) = 2 := by
    rw [show (4 : ℚ⟦X⟧) = C 4 from (map_ofNat C 4).symm, ← map_mul]
    norm_num
    exact map_ofNat C 2
  have hJ := one_add_X_mul_J
  have hV := V_sq
  unfold P S
  unfold y at hV
  linear_combination V ^ 2 * ((1 + X) * J + 1) * hJ + hV + V ^ 2 * X ^ 2 * J ^ 2 * hC

theorem derivative_P : d⁄dX P = 2 - 2 * X := by
  have h2 : (2 : ℚ⟦X⟧) = C 2 := (map_ofNat C 2).symm
  unfold P
  rw [map_sub, map_add, derivative_one, h2, Derivation.leibniz, derivative_C, derivative_X,
    derivative_X_sq]
  simp

/-- Holonomic ODE `P S' + (1 - X) S = 0`. -/
theorem ode_S : P * d⁄dX S + (1 - X) * S = 0 := by
  have h := congrArg (d⁄dX) P_S_sq
  rw [Derivation.leibniz, Derivation.leibniz_pow, derivative_one, derivative_P] at h
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h
  have hS := P_S_sq
  have hC : C (1 / 2 : ℚ) * 2 = 1 := by
    rw [show (2 : ℚ⟦X⟧) = C 2 from (map_ofNat C 2).symm, ← map_mul]; norm_num
  linear_combination (C (1 / 2 : ℚ) * P * S) * h - (P * d⁄dX S + (1 - X) * S) * hS
    - (P * d⁄dX S + (1 - X) * S) * P * S ^ 2 * hC

/-! ### Coefficient recurrences -/

/-- Generic coefficient extraction from `P F' + (1 - X) F = C c`. -/
theorem coeff_rec_of_ode {F : ℚ⟦X⟧} {c : ℚ} (h : P * d⁄dX F + (1 - X) * F = C c) :
    coeff 1 F + coeff 0 F = c ∧ ∀ n : ℕ, ((n : ℚ) + 2) * coeff (n + 2) F +
      (2 * n + 3) * coeff (n + 1) F - (n + 1) * coeff n F = 0 := by
  have h2 : (2 : ℚ⟦X⟧) = C 2 := (map_ofNat C 2).symm
  have e : P * d⁄dX F + (1 - X) * F =
      d⁄dX F + C 2 * (X * d⁄dX F) - X * (X * d⁄dX F) + F - X * F := by
    unfold P; rw [← h2]; ring
  rw [e] at h
  constructor
  · have h0 := congrArg (coeff 0) h
    simp only [map_add, map_sub, coeff_C_mul, coeff_zero_X_mul, coeff_derivative, coeff_C,
      ite_true] at h0
    push_cast at h0
    linear_combination h0
  · intro n
    have h1 := congrArg (coeff (n + 1)) h
    simp only [map_add, map_sub, coeff_C_mul, coeff_X_mul', coeff_derivative, coeff_C,
      Nat.succ_ne_zero, ite_false] at h1
    cases n with
    | zero =>
      simp only [coeff_zero_X_mul] at h1
      push_cast at h1 ⊢
      linear_combination h1
    | succ m =>
      simp only [coeff_X_mul', coeff_derivative] at h1
      push_cast at h1 ⊢
      linear_combination h1

/-- Coefficients of `S`. -/
noncomputable def s (n : ℕ) : ℚ := coeff n S

theorem s_rec (n : ℕ) :
    ((n : ℚ) + 2) * s (n + 2) + (2 * n + 3) * s (n + 1) - (n + 1) * s n = 0 :=
  (coeff_rec_of_ode (c := 0) (by rw [map_zero]; exact ode_S)).2 n

theorem s_one_add_s_zero : s 1 + s 0 = 0 :=
  (coeff_rec_of_ode (c := 0) (by rw [map_zero]; exact ode_S)).1

/-- `T = ∫ S`, coefficients `t_0 = 0`, `t_(m+1) = s_m / (m + 1)`. -/
noncomputable def tcoef : ℕ → ℚ
  | 0 => 0
  | m + 1 => s m / (m + 1)

noncomputable def T : ℚ⟦X⟧ := mk tcoef

theorem derivative_T : d⁄dX T = S := by
  ext n
  rw [coeff_derivative]
  simp only [T, coeff_mk, tcoef]
  have : ((n : ℚ) + 1) ≠ 0 := by positivity
  rw [s]; field_simp

/-- `D = -S T`, the `δ`-generating series. -/
noncomputable def D : ℚ⟦X⟧ := -(S * T)

theorem ode_D : P * d⁄dX D + (1 - X) * D = C (-1) := by
  have hS := ode_S
  have hSq := P_S_sq
  unfold D
  rw [map_neg, Derivation.leibniz, derivative_T, map_neg, map_one]
  simp only [smul_eq_mul]
  linear_combination (-T) * hS - hSq

noncomputable def d (n : ℕ) : ℚ := coeff n D

theorem d_rec (n : ℕ) :
    ((n : ℚ) + 2) * d (n + 2) + (2 * n + 3) * d (n + 1) - (n + 1) * d n = 0 :=
  (coeff_rec_of_ode ode_D).2 n

theorem d_one_add_d_zero : d 1 + d 0 = -1 := (coeff_rec_of_ode ode_D).1

/-! ### Coefficients of `V = A0(y)` and dyadic integrality -/

theorem y_pow (k : ℕ) : y ^ k = C ((1 / 2 : ℚ) ^ k) * (X ^ (2 * k) * J ^ (2 * k)) := by
  unfold y
  rw [map_pow, pow_mul, pow_mul, mul_pow, mul_pow, mul_assoc]

theorem coeff_y_pow (k n : ℕ) : coeff n (y ^ k) =
    (1 / 2 : ℚ) ^ k * (if 2 * k ≤ n then coeff (n - 2 * k) (J ^ (2 * k)) else 0) := by
  rw [y_pow, coeff_C_mul, coeff_X_pow_mul']

theorem coeff_V (n : ℕ) : coeff n V =
    ∑ k ∈ range (n / 2 + 1), coeff k A0 * coeff n (y ^ k) := by
  rw [V, coeff_subst' hasSubst_y]
  rw [finsum_eq_sum_of_support_subset (s := range (n / 2 + 1))]
  · rfl
  · intro k hk
    rw [Function.mem_support] at hk
    simp only [coe_range, Set.mem_Iio]
    by_contra hlt
    apply hk
    rw [smul_eq_mul, coeff_y_pow]
    simp [show ¬ 2 * k ≤ n by omega]

theorem two_pow_mul_coeff_V (n : ℕ) : (2 : ℚ) ^ (n / 2) * coeff n V ∈ intQ := by
  rw [coeff_V, mul_sum]
  refine intQ.sum_mem fun k hk => ?_
  have hk' : k ≤ n / 2 := by simp at hk; omega
  rw [coeff_y_pow]
  simp only [show 2 * k ≤ n by omega, ↓reduceIte]
  have e : (2 : ℚ) ^ (n / 2) * (coeff k A0 * ((1 / 2 : ℚ) ^ k * coeff (n - 2 * k) (J ^ (2 * k)))) =
      (2 : ℚ) ^ (n / 2 - k) * coeff k A0 * coeff (n - 2 * k) (J ^ (2 * k)) := by
    rw [show (2 : ℚ) ^ (n / 2) = 2 ^ (n / 2 - k) * 2 ^ k by rw [← pow_add]; congr 1; omega,
      one_div, inv_pow]
    field_simp
  rw [e]
  refine intQ.mul_mem (intQ.mul_mem (two_pow_mem_intQ _) ?_) (J_int.pow _ _)
  simp only [A0, coeff_mk]
  exact natCast_mem_intQ _

theorem two_pow_mul_s (n : ℕ) : (2 : ℚ) ^ (n / 2) * s n ∈ intQ := by
  rw [s, S, coeff_mul, mul_sum]
  refine intQ.sum_mem fun p hp => ?_
  have hp' := mem_antidiagonal.mp hp
  have e : (2 : ℚ) ^ (n / 2) * (coeff p.1 J * coeff p.2 V) =
      (2 : ℚ) ^ (n / 2 - p.2 / 2) * coeff p.1 J * ((2 : ℚ) ^ (p.2 / 2) * coeff p.2 V) := by
    rw [show (2 : ℚ) ^ (n / 2) = 2 ^ (n / 2 - p.2 / 2) * 2 ^ (p.2 / 2) by
      rw [← pow_add]; congr 1; omega]
    ring
  rw [e]
  exact intQ.mul_mem (intQ.mul_mem (two_pow_mem_intQ _) (J_int _)) (two_pow_mul_coeff_V _)


open PiTower.PsdGramAndChebyshevHankel PiTower.ArcsinDenominatorAndS6 in
/-- `piDen k · s_k / 4 ∈ ℤ`. -/
theorem piDen_mul_gamma (k : ℕ) : (piDen k : ℚ) * (s k / 4) ∈ intQ := by
  have e : (piDen k : ℚ) * (s k / 4) =
      (2 : ℚ) ^ ((k + 1) / 2 - k / 2) * (lcmUpto k : ℚ) * ((2 : ℚ) ^ (k / 2) * s k) := by
    simp only [piDen]
    push_cast
    rw [show (2 : ℚ) ^ ((k + 1) / 2) = 2 ^ ((k + 1) / 2 - k / 2) * 2 ^ (k / 2) by
      rw [← pow_add]; congr 1; omega]
    ring
  rw [e]
  exact intQ.mul_mem (intQ.mul_mem (two_pow_mem_intQ _) (natCast_mem_intQ _)) (two_pow_mul_s k)

open PiTower.PsdGramAndChebyshevHankel PiTower.ArcsinDenominatorAndS6 in
/-- `piDen k · δ_k ∈ ℤ`. -/
theorem piDen_mul_delta (k : ℕ) : (piDen k : ℚ) * d k ∈ intQ := by
  rw [d, D, map_neg, mul_neg, coeff_mul, mul_sum]
  refine intQ.neg_mem (intQ.sum_mem fun p hp => ?_)
  have hp' := mem_antidiagonal.mp hp
  obtain ⟨i, m⟩ := p
  simp only at hp' ⊢
  cases m with
  | zero => simp [T, tcoef]
  | succ m =>
    obtain ⟨q, hq⟩ := dvd_lcmUpto_of_le (show 1 ≤ m + 1 by omega) (show m + 1 ≤ k by omega)
    have hm : ((m : ℚ) + 1) ≠ 0 := by positivity
    have e : (piDen k : ℚ) * (coeff i S * coeff (m + 1) T) =
        4 * (2 : ℚ) ^ ((k + 1) / 2 - i / 2 - m / 2) * (q : ℚ) *
          ((2 : ℚ) ^ (i / 2) * s i) * ((2 : ℚ) ^ (m / 2) * s m) := by
      simp only [piDen, T, coeff_mk, tcoef]
      push_cast
      rw [hq, show (2 : ℚ) ^ ((k + 1) / 2) =
          2 ^ ((k + 1) / 2 - i / 2 - m / 2) * 2 ^ (i / 2) * 2 ^ (m / 2) by
        rw [← pow_add, ← pow_add]; congr 1; omega]
      push_cast
      simp only [s]
      field_simp
    rw [e]
    exact intQ.mul_mem (intQ.mul_mem (intQ.mul_mem (intQ.mul_mem
      (by exact_mod_cast natCast_mem_intQ 4) (two_pow_mem_intQ _)) (natCast_mem_intQ _))
      (two_pow_mul_s i)) (two_pow_mul_s m)


/-! ## Section 2: Analytic side (three FTC computations on `[0, 1]`) -/

theorem hasDerivAt_piQuad (t : ℝ) : HasDerivAt piQuad (2 * t + Real.sqrt 2) t := by
  have h := ((hasDerivAt_pow 2 t).add ((hasDerivAt_id t).const_mul (Real.sqrt 2))).add_const 1
  convert h using 1
  · funext x; simp [piQuad]
  · simp

noncomputable def piMapDeriv (t : ℝ) : ℝ :=
  (Real.sqrt 2 * piQuad t - Real.sqrt 2 * t * (2 * t + Real.sqrt 2)) / piQuad t ^ 2

theorem hasDerivAt_piMap (t : ℝ) : HasDerivAt piMap (piMapDeriv t) t := by
  have h := ((hasDerivAt_id t).const_mul (Real.sqrt 2)).div (hasDerivAt_piQuad t)
    (piQuad_pos t).ne'
  have e : piMap = (fun y => Real.sqrt 2 * id y) / piQuad := by funext y; simp [piMap]
  rw [e]
  convert h using 1
  simp [piMapDeriv]

/-- `g t = (t² - 1) / (t² + √2 t + 1)`. -/
noncomputable def gfun (t : ℝ) : ℝ := (t ^ 2 - 1) / piQuad t

noncomputable def gDeriv (t : ℝ) : ℝ :=
  (2 * t * piQuad t - (t ^ 2 - 1) * (2 * t + Real.sqrt 2)) / piQuad t ^ 2

theorem hasDerivAt_gfun (t : ℝ) : HasDerivAt gfun (gDeriv t) t := by
  have h := ((hasDerivAt_pow 2 t).sub_const 1).div (hasDerivAt_piQuad t) (piQuad_pos t).ne'
  have e : gfun = (fun y => y ^ 2 - 1) / piQuad := by funext y; simp [gfun]
  rw [e]
  convert h using 1
  simp [gDeriv]

theorem identA (t : ℝ) :
    piMapDeriv t * gfun t = piWeight t * (piMap t ^ 2 + 2 * piMap t - 1) := by
  have hq := (piQuad_pos t).ne'
  simp only [piMapDeriv, gfun, piWeight, piMap]
  field_simp
  simp only [piQuad]
  ring_nf
  simp only [sqrt_two_sq']
  ring

theorem identB (t : ℝ) :
    piMap t * gDeriv t = piWeight t * (piMap t ^ 2 + piMap t) := by
  have hq := (piQuad_pos t).ne'
  simp only [gDeriv, piWeight, piMap]
  field_simp
  simp only [piQuad]
  ring_nf
  simp only [sqrt_two_sq']
  ring


/-- The moments `I k = ∫_0^1 piWeight · piMap^k`. -/
noncomputable def piMoment (k : ℕ) : ℝ := ∫ t in (0 : ℝ)..1, piWeight t * piMap t ^ k

theorem continuous_moment (k : ℕ) : Continuous fun t => piWeight t * piMap t ^ k :=
  continuous_piWeight.mul (continuous_piMap.pow k)

theorem intervalIntegrable_moment (k : ℕ) :
    IntervalIntegrable (fun t => piWeight t * piMap t ^ k) MeasureTheory.volume 0 1 :=
  (continuous_moment k).intervalIntegrable 0 1

/-- `F_n t = piMap t^(n+1) (t² - 1) / (t² + √2 t + 1)`, vanishing at `t = 0` and `t = 1`. -/
noncomputable def Ffun (n : ℕ) (t : ℝ) : ℝ := piMap t ^ (n + 1) * gfun t

theorem hasDerivAt_Ffun (n : ℕ) (t : ℝ) : HasDerivAt (Ffun n)
    (((n : ℝ) + 2) * (piWeight t * piMap t ^ (n + 2)) +
      (2 * n + 3) * (piWeight t * piMap t ^ (n + 1)) - (n + 1) * (piWeight t * piMap t ^ n)) t := by
  have h := ((hasDerivAt_piMap t).pow (n + 1)).mul (hasDerivAt_gfun t)
  have hA := identA t
  have hB := identB t
  show HasDerivAt (fun x => piMap x ^ (n + 1) * gfun x) _ t
  convert h using 1
  simp only [Nat.add_sub_cancel, Pi.pow_apply]
  push_cast
  linear_combination (-((n : ℝ) + 1) * piMap t ^ n) * hA - piMap t ^ n * hB

theorem piMoment_rec (n : ℕ) :
    ((n : ℝ) + 2) * piMoment (n + 2) + (2 * n + 3) * piMoment (n + 1) - (n + 1) * piMoment n = 0 := by
  have hint : IntervalIntegrable (fun t => ((n : ℝ) + 2) * (piWeight t * piMap t ^ (n + 2)) +
      (2 * n + 3) * (piWeight t * piMap t ^ (n + 1)) - (n + 1) * (piWeight t * piMap t ^ n))
      MeasureTheory.volume 0 1 :=
    (((continuous_const.mul (continuous_moment _)).add (continuous_const.mul
      (continuous_moment _))).sub (continuous_const.mul (continuous_moment _))).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun t _ => hasDerivAt_Ffun n t) hint
  have hF1 : Ffun n 1 = 0 := by simp [Ffun, gfun]
  have hF0 : Ffun n 0 = 0 := by simp [Ffun, piMap]
  rw [hF1, hF0, sub_zero, intervalIntegral.integral_sub, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hftc
  · simpa only [piMoment] using hftc
  · exact (intervalIntegrable_moment _).const_mul _
  · exact (intervalIntegrable_moment _).const_mul _
  · exact ((intervalIntegrable_moment _).const_mul _).add ((intervalIntegrable_moment _).const_mul _)
  · exact (intervalIntegrable_moment _).const_mul _

/-- `h t = (t² + √2 t) / (1 + √2 t)`, with `(arctan ∘ h)' = piWeight` on `t ≥ 0`. -/
noncomputable def hfun (t : ℝ) : ℝ := (t ^ 2 + Real.sqrt 2 * t) / (1 + Real.sqrt 2 * t)

theorem hasDerivAt_arctan_hfun {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun x => Real.arctan (hfun x)) (piWeight t) t := by
  have hden : 0 < 1 + Real.sqrt 2 * t := by positivity
  have h1 := ((hasDerivAt_pow 2 t).add ((hasDerivAt_id t).const_mul (Real.sqrt 2))).div
    (((hasDerivAt_id t).const_mul (Real.sqrt 2)).const_add 1) hden.ne'
  have e : hfun = ((fun x => x ^ 2) + fun y => Real.sqrt 2 * id y) /
      (fun y => 1 + Real.sqrt 2 * id y) := by funext y; simp [hfun]
  rw [e]
  convert h1.arctan using 1
  have hq := (piQuad_pos t).ne'
  have h1sq : 1 + ((t ^ 2 + Real.sqrt 2 * t) / (1 + Real.sqrt 2 * t)) ^ 2 =
      piQuad t ^ 2 / (1 + Real.sqrt 2 * t) ^ 2 := by
    field_simp
    simp only [piQuad]
    ring_nf
    simp only [sqrt_two_sq']
    ring
  simp only [Pi.add_apply, Pi.div_apply, id]
  rw [h1sq]
  simp only [piWeight]
  field_simp
  simp only [piQuad]
  ring_nf
  simp only [sqrt_two_sq']
  ring

theorem piMoment_zero : piMoment 0 = Real.pi / 4 := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun x => Real.arctan (hfun x)) (f' := piWeight)
    (fun t ht => hasDerivAt_arctan_hfun (by
      rw [Set.uIcc_of_le zero_le_one] at ht; exact ht.1))
    (continuous_piWeight.intervalIntegrable 0 1)
  have h1 : hfun 1 = 1 := by
    have : (1 : ℝ) + Real.sqrt 2 ≠ 0 := by positivity
    simp [hfun, this]
  have h0 : hfun 0 = 0 := by simp [hfun]
  simp only [h1, h0, Real.arctan_one, Real.arctan_zero, sub_zero] at hftc
  simpa only [piMoment, pow_zero, mul_one] using hftc

/-- `F t = -(√2 t + 2) / (t² + √2 t + 1)`, with `F' = piWeight · (piMap + 1)`. -/
noncomputable def F1fun (t : ℝ) : ℝ := -(Real.sqrt 2 * t + 2) / piQuad t

theorem hasDerivAt_F1fun (t : ℝ) :
    HasDerivAt F1fun (piWeight t * piMap t ^ 1 + piWeight t * piMap t ^ 0) t := by
  have h := (((hasDerivAt_id t).const_mul (Real.sqrt 2)).add_const 2).neg.div
    (hasDerivAt_piQuad t) (piQuad_pos t).ne'
  have e : F1fun = (fun y => -(Real.sqrt 2 * id y + 2)) / piQuad := by
    funext y; simp [F1fun]
  rw [e]
  convert h using 1
  have hq := (piQuad_pos t).ne'
  simp only [piWeight, piMap, pow_one, pow_zero, mul_one, id, Pi.neg_apply]
  field_simp
  simp only [piQuad]
  ring_nf
  simp only [sqrt_two_sq']
  ring

theorem piMoment_one_add_zero : piMoment 1 + piMoment 0 = 1 := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun t _ => hasDerivAt_F1fun t)
    ((intervalIntegrable_moment 1).add (intervalIntegrable_moment 0))
  rw [intervalIntegral.integral_add (intervalIntegrable_moment 1) (intervalIntegrable_moment 0)]
    at hftc
  have h1 : F1fun 1 = -1 := by
    have : Real.sqrt 2 + 2 ≠ 0 := by positivity
    simp only [F1fun, piQuad]
    field_simp
    ring
  have h0 : F1fun 0 = -2 := by simp [F1fun, piQuad]
  rw [h1, h0] at hftc
  simp only [piMoment]
  linarith


/-! ## Section 3: Closed forms `I k = π γ_k - δ_k` and `PiMomentIntegrality` -/

theorem s_zero : s 0 = 1 := by
  rw [s, S, coeff_mul]
  simp [coeff_V, J, A0]

theorem s_one : s 1 = -1 := by linear_combination s_one_add_s_zero - s_zero

theorem d_zero : d 0 = 0 := by
  rw [d, D, map_neg, coeff_mul]
  simp [T, tcoef]

theorem d_one : d 1 = -1 := by linear_combination d_one_add_d_zero - d_zero

/-- `γ_k = s_k / 4`, the coefficient of `π`. -/
noncomputable def gammaSeq (k : ℕ) : ℝ := ((s k / 4 : ℚ) : ℝ)

/-- `δ_k = [X^k] (-S T)`, the rational part. -/
noncomputable def deltaSeq (k : ℕ) : ℝ := ((d k : ℚ) : ℝ)

/-- **Closed form of every moment:** `∫_0^1 piWeight · piMap^k = π γ_k - δ_k` (two-step induction
on the shared three-term recurrence). -/
theorem piMoment_eq (k : ℕ) : piMoment k = Real.pi * gammaSeq k - deltaSeq k := by
  suffices h : ∀ n, piMoment n = Real.pi * gammaSeq n - deltaSeq n ∧
      piMoment (n + 1) = Real.pi * gammaSeq (n + 1) - deltaSeq (n + 1) from (h k).1
  intro n
  induction n with
  | zero =>
    have h01 := piMoment_one_add_zero
    have h0 := piMoment_zero
    simp only [zero_add, gammaSeq, deltaSeq, s_zero, s_one, d_zero, d_one]
    push_cast
    constructor
    · rw [h0]; ring
    · linear_combination h01 - h0
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have hI := piMoment_rec n
    have hs : ((n : ℝ) + 2) * (s (n + 2) : ℝ) + (2 * n + 3) * (s (n + 1) : ℝ) -
        (n + 1) * (s n : ℝ) = 0 := by exact_mod_cast s_rec n
    have hd : ((n : ℝ) + 2) * (d (n + 2) : ℝ) + (2 * n + 3) * (d (n + 1) : ℝ) -
        (n + 1) * (d n : ℝ) = 0 := by exact_mod_cast d_rec n
    obtain ⟨h0, h1⟩ := ih
    simp only [gammaSeq, deltaSeq] at h0 h1 ⊢
    push_cast at h0 h1 ⊢
    have hn : ((n : ℝ) + 2) ≠ 0 := by positivity
    apply mul_left_cancel₀ hn
    linear_combination hI - (Real.pi / 4) * hs + hd - (2 * (n : ℝ) + 3) * h1 + ((n : ℝ) + 1) * h0

/-- **`PiMomentIntegrality`, proved unconditionally.** -/
theorem piMomentIntegrality : PiMomentIntegrality := by
  refine ⟨gammaSeq, deltaSeq, fun k => piMoment_eq k, fun k => ?_, fun k => ?_⟩
  · obtain ⟨z, hz⟩ := mem_intQ.mp (piDen_mul_gamma k)
    refine ⟨z, ?_⟩
    have := congrArg (fun x : ℚ => (x : ℝ)) hz
    push_cast at this
    simpa [gammaSeq] using this
  · obtain ⟨z, hz⟩ := mem_intQ.mp (piDen_mul_delta k)
    refine ⟨z, ?_⟩
    have := congrArg (fun x : ℚ => (x : ℝ)) hz
    push_cast at this
    simpa [deltaSeq] using this

/-- **Holonomy-native irrationality of `π`** (no `irrational_pi`, no `ζ(2)` series, no prime
number theorem; the Chebyshev-type bound `lcm(1..k) ≤ C (149/50)^k` is elementary). -/
theorem holonomy_hankel_not_rat_pi : Irrational Real.pi :=
  irrational_of_piMomentIntegrality piMomentIntegrality

/-! ## Section 4: O3 concrete and hypothesis-necessity witnesses -/

theorem s_two : s 2 = 2 := by
  have h := s_rec 0; norm_num [s_zero, s_one] at h; linarith
theorem s_three : s 3 = -4 := by
  have h := s_rec 1; norm_num [s_one, s_two] at h; linarith
theorem s_four : s 4 = 17 / 2 := by
  have h := s_rec 2; norm_num [s_two, s_three] at h; linarith
theorem s_five : s 5 = -37 / 2 := by
  have h := s_rec 3; norm_num [s_three, s_four] at h; linarith
theorem s_six : s 6 = 41 := by
  have h := s_rec 4; norm_num [s_four, s_five] at h; linarith
theorem s_seven : s 7 = -92 := by
  have h := s_rec 5; norm_num [s_five, s_six] at h; linarith
theorem s_eight : s 8 = 1667 / 8 := by
  have h := s_rec 6; norm_num [s_six, s_seven] at h; linarith
theorem s_nine : s 9 = -3803 / 8 := by
  have h := s_rec 7; norm_num [s_seven, s_eight] at h; linarith
theorem s_ten : s 10 = 4363 / 4 := by
  have h := s_rec 8; norm_num [s_eight, s_nine] at h; linarith
theorem s_eleven : s 11 = -5029 / 2 := by
  have h := s_rec 9; norm_num [s_nine, s_ten] at h; linarith
theorem s_twelve : s 12 = 93109 / 16 := by
  have h := s_rec 10; norm_num [s_ten, s_eleven] at h; linarith

theorem d_two : d 2 = 3 / 2 := by
  have h := d_rec 0; norm_num [d_zero, d_one] at h; linarith
theorem d_three : d 3 = -19 / 6 := by
  have h := d_rec 1; norm_num [d_one, d_two] at h; linarith
theorem d_four : d 4 = 20 / 3 := by
  have h := d_rec 2; norm_num [d_two, d_three] at h; linarith
theorem d_five : d 5 = -218 / 15 := by
  have h := d_rec 3; norm_num [d_three, d_four] at h; linarith

/-- **O3 (concrete moments):** `I_0 = π/4`, `I_1 = 1 - π/4`, `I_2 = π/2 - 3/2`,
`I_3 = 19/6 - π`, `I_4 = 17π/8 - 20/3` (`γ_4 = 17/8`, `δ_4 = 20/3`). -/
theorem o3_piMoment_values :
    piMoment 0 = Real.pi / 4 ∧ piMoment 1 = 1 - Real.pi / 4 ∧
      piMoment 2 = Real.pi / 2 - 3 / 2 ∧ piMoment 3 = 19 / 6 - Real.pi ∧
      piMoment 4 = 17 / 8 * Real.pi - 20 / 3 ∧ piMoment 5 = 218 / 15 - 37 / 8 * Real.pi := by
  simp only [piMoment_eq, gammaSeq, deltaSeq, s_zero, s_one, s_two, s_three, s_four, s_five,
    d_zero, d_one, d_two, d_three, d_four, d_five]
  push_cast
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem piMap_pos {t : ℝ} (ht : 0 < t) : 0 < piMap t :=
  div_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) ht) (piQuad_pos t)

theorem piMoment_pos (k : ℕ) : 0 < piMoment k :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (intervalIntegrable_moment k)
    (fun t ht => mul_pos (piWeight_pos t) (pow_pos (piMap_pos ht.1) k)) zero_lt_one

/-- **O3 (non-vacuity / rational enclosure):** positivity of the moments `I_4, I_5` alone gives
`160/51 < π < 1744/555` (`3.1372… < π < 3.1423…`), without any library bound on `π`. -/
theorem o3_pi_enclosure : (160 : ℝ) / 51 < Real.pi ∧ Real.pi < 1744 / 555 := by
  obtain ⟨-, -, -, -, h4, h5⟩ := o3_piMoment_values
  have p4 := piMoment_pos 4
  have p5 := piMoment_pos 5
  constructor <;> linarith

theorem lcmUpto_twelve : PiTower.ArcsinDenominatorAndS6.lcmUpto 12 = 27720 := by decide

/-- **O3 (the dyadic factor `2^((k+1)/2)` in `piDen` is needed):** `γ_12 = 93109/64`, and
`4 · lcm(1..12) = 110880 = 2^5 · 3465` does not clear it, while `piDen 12` does. -/
theorem o3_dyadic_factor_needed :
    s 12 / 4 = 93109 / 64 ∧
      (¬ ∃ z : ℤ, ((4 * PiTower.ArcsinDenominatorAndS6.lcmUpto 12 : ℕ) : ℚ) * (s 12 / 4) = z) ∧
      ∃ z : ℤ, ((PiTower.PsdGramAndChebyshevHankel.piDen 12 : ℕ) : ℚ) * (s 12 / 4) = z := by
  refine ⟨by rw [s_twelve]; norm_num, ?_, ?_⟩
  · rintro ⟨z, hz⟩
    rw [lcmUpto_twelve, s_twelve] at hz
    norm_num at hz
    have h2 : (2 * z : ℚ) = 322622685 := by linarith
    have h3 : 2 * z = 322622685 := by exact_mod_cast h2
    omega
  · obtain ⟨z, hz⟩ := mem_intQ.mp (piDen_mul_gamma 12)
    exact ⟨z, hz⟩

end PiTower.PiHankelHolonomyIrrationality
