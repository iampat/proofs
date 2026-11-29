import Mathlib.NumberTheory.LSeries.WeakPNT
import PiTower.Verified.EffectivePiAndLogTwoMeasures
import PiTower.Verified.RiemannZetaThreeAndDstepMeasure

/-!
# Classical (Ineffective) Apéry, Beukers & Alladi–Robinson Irrationality Measures via Mathlib's
Weak Prime Number Theorem (`PiTower.Verified.WeakPntClassicalMeasures`)

Wave-6 module `R5.8b`. Every earlier `PiTower` irrationality measure for `ζ(3)`, `ζ(2)`, `π²`,
`π` and `log 2` is **effective and PNT-free**: it bounds `lcm(1, …, n)` by the explicit
Chebyshev-type estimate `lcmUpto n ≤ chebSubThreeConst * (149 / 50) ^ n`
(`ChebyshevSubThreeLcm`, `chebSubThreeConst = 2^12 * 3^7`), which costs the exponent
`log (149 / 50) ≈ 1.0919 > 1` in every linear form.

This module instead feeds Mathlib's **weak Prime Number Theorem**
`Nat.tendsto_log_lcmUpto_div_atTop` (`log (lcmUpto n) / n → 1`, deduced in
`Mathlib.NumberTheory.LSeries.WeakPNT` from the Wiener–Ikehara Tauberian theorem) into the
already-proved linear forms and `2 × 2` determinant non-vanishing theorems, and recovers the
**classical exponents exactly**:

| constant | classical exponent `1 + σ / τ` | numerical value | this module |
|---|---|---|---|
| `ζ(3)` | `1 + (4 log(1+√2) + 3) / (4 log(1+√2) − 3)` (Apéry 1978) | `13.41782…` | `¬ LiouvilleWith p` for every `p` above it; `p = 1342/100`, `27/2` |
| `ζ(2)`, `π²` | `1 + (5 log φ + 2) / (5 log φ − 2)` (Beukers 1979) | `11.85078…` | every `p` above it; `p = 1186/100`, `12` |
| `π` | `2 · (1 + (5 log φ + 2) / (5 log φ − 2))` | `23.70156…` | `p = 2372/100`, `24` |
| `log 2` | `1 + (2 log(1+√2) + 1) / (2 log(1+√2) − 1)` (Alladi–Robinson 1980) | `4.62210…` | every `p` above it; `p = 463/100`, `47/10` |

## Effectivity (O5)

The bounds here are **ineffective**. `exists_lcmUpto_le_exp` produces, for each `δ > 0`, some
constant `C_δ` with `lcmUpto n ≤ C_δ * exp ((1 + δ) * n)` for all `n`, but `C_δ` comes from a
`Tendsto` statement and is not computed. The resulting denominator bounds `B` are therefore not
explicit. The earlier module `EffectivePiAndLogTwoMeasures` stays PNT-free with the explicit
constant `2^12 * 3^7`; nothing in that module (or any other existing module) imports this one.

None of the results depends on `Real.irrational_pi`, on any `transcendental_pi`, or on
Lindemann–Weierstrass (checked by a transitive constant-closure walk; Mathlib's weak PNT uses
`Real.pi` only through Fourier analysis).

## Contents

1. `lcmUpto_eq_nat_lcmUpto`: the project's `ArcsinDenominatorAndS6.lcmUpto` is Mathlib's
   `Nat.lcmUpto`.
2. `exists_lcmUpto_le_exp`: global bound `lcmUpto n ≤ C_δ * exp ((1 + δ) * n)` for all `n`.
3. `lcm_weighted_measure_le`, `measure_of_lcm_forms`: a measure engine for linear forms
   `q_n θ − p_n` whose denominators carry the factor `lcmUpto n ^ k`, wrapping
   `IrrationalityMeasureCertificate.cmf_irrationality_measure_le`.
4. Instances for `ζ(3)`, `ζ(2)`, `log 2`, the limit `δ → 0` (`exists_delta_window`), and the
   `LiouvilleWith` corollaries, including Mathlib's `riemannZeta 3`, `riemannZeta 2`, `π²`, `π`.
5. O3 witnesses: the weak-PNT limit exponents are strictly below the `149 / 50` exponents
   (because `1 < log (149 / 50)`), the `π` doubling ceiling `23 < 2 · 11.85…` (squaring this
   Beukers-form `ζ(2)` measure cannot give `μ(π) < 23`, even with the full weak PNT; other
   constructions do better), and failure of the window condition for large `δ`.
-/

namespace PiTower.WeakPntClassicalMeasures

open Filter Topology

/-! ## Section 1: `lcmUpto` bridge and the global weak-PNT bound -/

/-- The project's `lcm(1, …, n)` is Mathlib's `Nat.lcmUpto`. -/
theorem lcmUpto_eq_nat_lcmUpto (n : ℕ) :
    PiTower.ArcsinDenominatorAndS6.lcmUpto n = Nat.lcmUpto n := by
  unfold PiTower.ArcsinDenominatorAndS6.lcmUpto Nat.lcmUpto
  rfl

/-- **Weak PNT, global form.** For every `δ > 0` there is `C ≥ 1` with
`lcmUpto n ≤ C * exp ((1 + δ) * n)` for **all** `n : ℕ`. The constant is ineffective: it comes
from `Nat.tendsto_log_lcmUpto_div_atTop` (Wiener–Ikehara). -/
theorem exists_lcmUpto_le_exp (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ,
      (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ≤ C * Real.exp ((1 + δ) * n) := by
  have hev : ∀ᶠ n : ℕ in atTop, Real.log (Nat.lcmUpto n) / n < 1 + δ :=
    Nat.tendsto_log_lcmUpto_div_atTop.eventually (gt_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev.and (eventually_ge_atTop 1))
  refine ⟨max 1 (Nat.lcmUpto N : ℝ), le_max_left _ _, fun n => ?_⟩
  rw [lcmUpto_eq_nat_lcmUpto]
  have hexp1 : 1 ≤ Real.exp ((1 + δ) * n) := Real.one_le_exp (by positivity)
  rcases le_or_gt N n with hn | hn
  · obtain ⟨h1, h2⟩ := hN n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast h2
    have hlog : Real.log (Nat.lcmUpto n) < (1 + δ) * n := by
      rwa [div_lt_iff₀ hnpos] at h1
    have hpos : (0 : ℝ) < Nat.lcmUpto n := by exact_mod_cast Nat.lcmUpto_pos n
    have hlt : (Nat.lcmUpto n : ℝ) < Real.exp ((1 + δ) * n) :=
      calc (Nat.lcmUpto n : ℝ) = Real.exp (Real.log (Nat.lcmUpto n)) := (Real.exp_log hpos).symm
        _ < Real.exp ((1 + δ) * n) := Real.exp_lt_exp.mpr hlog
    calc (Nat.lcmUpto n : ℝ) ≤ Real.exp ((1 + δ) * n) := hlt.le
      _ ≤ max 1 (Nat.lcmUpto N : ℝ) * Real.exp ((1 + δ) * n) :=
        le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left _ _)
  · have hle : (Nat.lcmUpto n : ℝ) ≤ Nat.lcmUpto N := by
      exact_mod_cast Nat.le_of_dvd (Nat.lcmUpto_pos N) (Nat.lcmUpto_dvd_lcmUpto hn.le)
    calc (Nat.lcmUpto n : ℝ) ≤ Nat.lcmUpto N := hle
      _ ≤ max 1 (Nat.lcmUpto N : ℝ) := le_max_right _ _
      _ ≤ max 1 (Nat.lcmUpto N : ℝ) * Real.exp ((1 + δ) * n) :=
        le_mul_of_one_le_right (by positivity) hexp1

/-! ## Section 2: Measure engine for `lcmUpto`-weighted linear forms -/

/-- `(x ^ j) ^ n = exp ((j * log x) * n)` for `x > 0`. -/
theorem pow_pow_eq_exp {x : ℝ} (hx : 0 < x) (j n : ℕ) :
    (x ^ j) ^ n = Real.exp ((j * Real.log x) * n) := by
  rw [← pow_mul, show ((j : ℝ) * Real.log x) * n = ((j * n : ℕ) : ℝ) * Real.log x by
    push_cast; ring, Real.exp_nat_mul, Real.exp_log hx]

/-- **`lcmUpto ^ k`-weighted measure engine.** Let `lcmUpto n ≤ C * exp (λ n)` for all `n`.
If `|q_n| ≤ c_q * lcmUpto n ^ k * exp (α n)`, `|q_n θ − p_n| ≤ c_r * lcmUpto n ^ k * exp (−β n)`,
`k λ < β`, `0 < α + k λ`, and the consecutive matrices `[[p_n, q_n], [p_{n+1}, q_{n+1}]]` are
nonsingular, then `θ` has irrationality measure at most `1 + (α + k λ) / (β − k λ)`. -/
theorem lcm_weighted_measure_le (θ : ℝ) (p q : ℕ → ℤ) (k : ℕ) (α β c_q c_r lam C : ℝ)
    (hσ : 0 < α + k * lam) (hτ : k * lam < β) (hC : 1 ≤ C) (hcq : 1 ≤ c_q) (hcr : 0 < c_r)
    (hL : ∀ n : ℕ, (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ≤ C * Real.exp (lam * n))
    (hq : ∀ n : ℕ, |(q n : ℝ)| ≤
      c_q * (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ k * Real.exp (α * n))
    (hr : ∀ n : ℕ, |(q n : ℝ) * θ - (p n : ℝ)| ≤
      c_r * (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ k * Real.exp (-β * n))
    (hdet : ∀ n : ℕ,
      (!![p n, q n; p (n + 1), q (n + 1)] : Matrix (Fin 2) (Fin 2) ℤ).det ≠ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ (a : ℤ) (b : ℕ), 0 < b →
      |θ - (a : ℝ) / (b : ℝ)| < (b : ℝ) ^ (-(1 + (α + k * lam) / (β - k * lam) + ε)) →
        (b : ℝ) ≤ B := by
  have hτ' : 0 < β - k * lam := by linarith
  have hCk : (1 : ℝ) ≤ C ^ k := one_le_pow₀ hC
  have hLk : ∀ n : ℕ, (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ k ≤
      C ^ k * Real.exp (k * lam * n) := by
    intro n
    calc (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ k ≤ (C * Real.exp (lam * n)) ^ k :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (hL n) k
      _ = C ^ k * Real.exp (k * lam * n) := by
          rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
  have hq' : ∀ m : ℕ, |(q m : ℝ)| ≤ c_q * C ^ k * Real.exp ((α + k * lam) * m) := by
    intro m
    calc |(q m : ℝ)|
        ≤ c_q * (PiTower.ArcsinDenominatorAndS6.lcmUpto m : ℝ) ^ k * Real.exp (α * m) := hq m
      _ ≤ c_q * (C ^ k * Real.exp (k * lam * m)) * Real.exp (α * m) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hLk m) (by linarith)) (Real.exp_pos _).le
      _ = c_q * C ^ k * Real.exp ((α + k * lam) * m) := by
          rw [show (α + k * lam) * (m : ℝ) = k * lam * m + α * m by ring, Real.exp_add]; ring
  have hr' : ∀ m : ℕ, |(q m : ℝ) * θ - (p m : ℝ)| ≤
      c_r * C ^ k * Real.exp (-(β - k * lam) * m) := by
    intro m
    calc |(q m : ℝ) * θ - (p m : ℝ)|
        ≤ c_r * (PiTower.ArcsinDenominatorAndS6.lcmUpto m : ℝ) ^ k * Real.exp (-β * m) := hr m
      _ ≤ c_r * (C ^ k * Real.exp (k * lam * m)) * Real.exp (-β * m) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hLk m) hcr.le) (Real.exp_pos _).le
      _ = c_r * C ^ k * Real.exp (-(β - k * lam) * m) := by
          rw [show -(β - k * lam) * (m : ℝ) = k * lam * m + -β * m by ring, Real.exp_add]; ring
  have hexpσ : 1 ≤ Real.exp (α + k * lam) := Real.one_le_exp hσ.le
  refine PiTower.IrrationalityMeasureCertificate.cmf_irrationality_measure_le θ
    (fun n => !![p n, q n; p (n + 1), q (n + 1)]) (α + k * lam) (β - k * lam)
    (c_q * C ^ k * Real.exp (α + k * lam)) (c_r * C ^ k) hσ hτ'
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hcq hCk) hexpσ)
    (by positivity) hdet ?_ ?_ ε hε
  · intro n i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
      calc |(q n : ℝ)| ≤ c_q * C ^ k * Real.exp ((α + k * lam) * n) := hq' n
        _ ≤ c_q * C ^ k * Real.exp ((α + k * lam) * n) * Real.exp (α + k * lam) :=
          le_mul_of_one_le_right (by positivity) hexpσ
        _ = c_q * C ^ k * Real.exp (α + k * lam) * Real.exp ((α + k * lam) * n) := by ring
    · simp only [Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      calc |(q (n + 1) : ℝ)| ≤ c_q * C ^ k * Real.exp ((α + k * lam) * ((n + 1 : ℕ) : ℝ)) :=
            hq' (n + 1)
        _ = c_q * C ^ k * Real.exp (α + k * lam) * Real.exp ((α + k * lam) * n) := by
          rw [mul_assoc (c_q * C ^ k), ← Real.exp_add]; push_cast; ring_nf
  · intro n i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
      exact hr' n
    · simp only [Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
      have hle : Real.exp (-(β - k * lam) * ((n + 1 : ℕ) : ℝ)) ≤
          Real.exp (-(β - k * lam) * n) := by
        apply Real.exp_le_exp.mpr
        push_cast
        nlinarith
      exact (hr' (n + 1)).trans (mul_le_mul_of_nonneg_left hle (by positivity))

/-- **Base-`ρ` form of the engine.** If `lcmUpto n ≤ C * exp (λ n)`, `|q_n| ≤ lcmUpto n ^ k * ρ ^ n`
and `|q_n θ − p_n| ≤ c_r * lcmUpto n ^ k * (ρ⁻¹) ^ n` with `1 < ρ` and `k λ < log ρ`, then
`θ` has irrationality measure at most `1 + (log ρ + k λ) / (log ρ − k λ)`. -/
theorem measure_of_lcm_forms (θ : ℝ) (p q : ℕ → ℤ) (k : ℕ) (ρ c_r lam C : ℝ)
    (hρ : 1 < ρ) (hcr : 0 < c_r) (hC : 1 ≤ C) (hlam : 0 < lam) (hτ : k * lam < Real.log ρ)
    (hL : ∀ n : ℕ, (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ≤ C * Real.exp (lam * n))
    (hq : ∀ n : ℕ, |(q n : ℝ)| ≤ (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ k * ρ ^ n)
    (hr : ∀ n : ℕ, |(q n : ℝ) * θ - (p n : ℝ)| ≤
      c_r * (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ k * (ρ⁻¹) ^ n)
    (hdet : ∀ n : ℕ,
      (!![p n, q n; p (n + 1), q (n + 1)] : Matrix (Fin 2) (Fin 2) ℤ).det ≠ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ (a : ℤ) (b : ℕ), 0 < b →
      |θ - (a : ℝ) / (b : ℝ)| <
        (b : ℝ) ^ (-(1 + (Real.log ρ + k * lam) / (Real.log ρ - k * lam) + ε)) →
        (b : ℝ) ≤ B := by
  have hρ0 : 0 < ρ := by linarith
  have hlogρ : 0 < Real.log ρ := Real.log_pos hρ
  have hkl : 0 ≤ (k : ℝ) * lam := mul_nonneg (Nat.cast_nonneg _) hlam.le
  have hρn : ∀ n : ℕ, ρ ^ n = Real.exp (Real.log ρ * n) := fun n => by
    rw [Real.exp_mul, Real.exp_log hρ0, Real.rpow_natCast]
  have hρinv : ∀ n : ℕ, (ρ⁻¹) ^ n = Real.exp (-Real.log ρ * n) := fun n => by
    rw [inv_pow, hρn, neg_mul, Real.exp_neg]
  refine lcm_weighted_measure_le θ p q k (Real.log ρ) (Real.log ρ) 1 c_r lam C (by linarith)
    hτ hC le_rfl hcr hL (fun n => ?_) (fun n => ?_) hdet ε hε
  · rw [one_mul, ← hρn]; exact hq n
  · rw [← hρinv]; exact hr n

/-! ## Section 3: The limit `δ → 0` -/

/-- **Window lemma.** If `0 ≤ k < A` and `1 + (A + k) / (A − k) < p`, then some `δ > 0` keeps
`k (1 + δ) < A` and `1 + (A + k (1 + δ)) / (A − k (1 + δ)) < p`. -/
theorem exists_delta_window (A k p : ℝ) (hkA : k < A)
    (hp : 1 + (A + k) / (A - k) < p) :
    ∃ δ : ℝ, 0 < δ ∧ k * (1 + δ) < A ∧ 1 + (A + k * (1 + δ)) / (A - k * (1 + δ)) < p := by
  have hcont : ContinuousAt (fun δ : ℝ => 1 + (A + k * (1 + δ)) / (A - k * (1 + δ))) 0 := by
    have hne : A - k * (1 + 0) ≠ 0 := by simp; linarith
    exact continuousAt_const.add
      ((continuousAt_const.add (continuousAt_const.mul (continuousAt_const.add continuousAt_id))).div
        (continuousAt_const.sub (continuousAt_const.mul (continuousAt_const.add continuousAt_id)))
        hne)
  have hcont2 : ContinuousAt (fun δ : ℝ => k * (1 + δ)) 0 :=
    continuousAt_const.mul (continuousAt_const.add continuousAt_id)
  have h1 : ∀ᶠ δ in 𝓝 (0 : ℝ), 1 + (A + k * (1 + δ)) / (A - k * (1 + δ)) < p :=
    hcont.eventually (gt_mem_nhds (by simpa using hp))
  have h2 : ∀ᶠ δ in 𝓝 (0 : ℝ), k * (1 + δ) < A :=
    hcont2.eventually (gt_mem_nhds (by simpa using hkA))
  obtain ⟨δ, ⟨hδ1, hδ2⟩, hδ0⟩ :=
    ((h1.and h2).filter_mono nhdsWithin_le_nhds |>.and self_mem_nhdsWithin).exists
      (f := 𝓝[>] (0 : ℝ))
  exact ⟨δ, hδ0, hδ2, hδ1⟩

/-! ## Section 4: Certified constants -/

/-- `1 < 1 + √2`. -/
theorem one_lt_silver : (1 : ℝ) < 1 + Real.sqrt 2 := by
  have := Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)
  linarith

/-- `1 < (1 + √5) / 2`. -/
theorem one_lt_phi : (1 : ℝ) < (1 + Real.sqrt 5) / 2 := by
  linarith [PiTower.BeukersZetaTwoIrrationality.sqrt_five_gt_two]

/-- Sharpened enclosure `0.88136 < log (1 + √2)` (true value `0.881373…`). -/
theorem log_silver_gt : (88136 : ℝ) / 100000 < Real.log (1 + Real.sqrt 2) := by
  obtain ⟨s1, _⟩ := PiTower.IrrationalityMeasureCertificate.sqrt_two_mem
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  have := (PiTower.IrrationalityMeasureCertificate.exp_mem_of_bound (88136 / 100000)
    (by rw [abs_le]; constructor <;> norm_num) 12 (by norm_num)).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at this
  linarith

/-- `log φ` enclosure in the `(1 + √5) / 2` spelling used by `BeukersZetaTwoIrrationality`. -/
theorem log_phi_mem :
    (48121 : ℝ) / 100000 < Real.log ((1 + Real.sqrt 5) / 2) ∧
      Real.log ((1 + Real.sqrt 5) / 2) < 48122 / 100000 :=
  PiTower.IrrationalityMeasureCertificate.log_goldenRatio_mem

/-- `1 < log (149 / 50)`, since `exp 1 < 2.7182818286 < 2.98`. -/
theorem one_lt_log_149_div_50 : 1 < Real.log ((149 : ℝ) / 50) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  linarith [Real.exp_one_lt_d9]

/-- Apéry's classical exponent `1 + (4 log(1+√2) + 3) / (4 log(1+√2) − 3) ≈ 13.41782`. -/
noncomputable def aperyExponent : ℝ :=
  1 + (4 * Real.log (1 + Real.sqrt 2) + 3) / (4 * Real.log (1 + Real.sqrt 2) - 3)

/-- Beukers' classical `ζ(2)` exponent `1 + (5 log φ + 2) / (5 log φ − 2) ≈ 11.85078`. -/
noncomputable def beukersExponent : ℝ :=
  1 + (5 * Real.log ((1 + Real.sqrt 5) / 2) + 2) / (5 * Real.log ((1 + Real.sqrt 5) / 2) - 2)

/-- Alladi–Robinson's classical `log 2` exponent
`1 + (2 log(1+√2) + 1) / (2 log(1+√2) − 1) ≈ 4.62210`. -/
noncomputable def logTwoExponent : ℝ :=
  1 + (2 * Real.log (1 + Real.sqrt 2) + 1) / (2 * Real.log (1 + Real.sqrt 2) - 1)

theorem aperyExponent_lt_1342_div_100 : aperyExponent < (1342 : ℝ) / 100 := by
  have h1 := log_silver_gt
  have hτ : 0 < 4 * Real.log (1 + Real.sqrt 2) - 3 := by linarith
  have : (4 * Real.log (1 + Real.sqrt 2) + 3) / (4 * Real.log (1 + Real.sqrt 2) - 3) <
      1242 / 100 := by
    rw [div_lt_iff₀ hτ]; linarith
  unfold aperyExponent; linarith

theorem aperyExponent_lt_27_div_2 : aperyExponent < (27 : ℝ) / 2 := by
  linarith [aperyExponent_lt_1342_div_100]

theorem beukersExponent_lt_1186_div_100 : beukersExponent < (1186 : ℝ) / 100 := by
  have h1 := log_phi_mem.1
  have hτ : 0 < 5 * Real.log ((1 + Real.sqrt 5) / 2) - 2 := by linarith
  have : (5 * Real.log ((1 + Real.sqrt 5) / 2) + 2) / (5 * Real.log ((1 + Real.sqrt 5) / 2) - 2) <
      1086 / 100 := by
    rw [div_lt_iff₀ hτ]; linarith
  unfold beukersExponent; linarith

theorem one_lt_beukersExponent : 1 < beukersExponent := by
  have h1 := log_phi_mem.1
  have hτ : 0 < 5 * Real.log ((1 + Real.sqrt 5) / 2) - 2 := by linarith
  unfold beukersExponent
  have : 0 < (5 * Real.log ((1 + Real.sqrt 5) / 2) + 2) /
      (5 * Real.log ((1 + Real.sqrt 5) / 2) - 2) := div_pos (by linarith) hτ
  linarith

theorem beukersExponent_lt_12 : beukersExponent < 12 := by
  linarith [beukersExponent_lt_1186_div_100]

theorem logTwoExponent_lt_463_div_100 : logTwoExponent < (463 : ℝ) / 100 := by
  have h1 := log_silver_gt
  have hτ : 0 < 2 * Real.log (1 + Real.sqrt 2) - 1 := by linarith
  have : (2 * Real.log (1 + Real.sqrt 2) + 1) / (2 * Real.log (1 + Real.sqrt 2) - 1) <
      363 / 100 := by
    rw [div_lt_iff₀ hτ]; linarith
  unfold logTwoExponent; linarith

theorem logTwoExponent_lt_47_div_10 : logTwoExponent < (47 : ℝ) / 10 := by
  linarith [logTwoExponent_lt_463_div_100]

/-! ## Section 5: Apéry `ζ(3)` (1978) -/

section ZetaThree

open PiTower.BeukersZetaThreeIrrationality

/-- **Weak-PNT measure for `ζ(3)` at window `δ`.** For `δ > 0` with `3 (1 + δ) < 4 log(1+√2)`,
`μ(ζ(3)) ≤ 1 + (4 log(1+√2) + 3 (1 + δ)) / (4 log(1+√2) − 3 (1 + δ))` (ineffective). -/
theorem zetaThree_measure_le (δ : ℝ) (hδ : 0 < δ)
    (hw : 3 * (1 + δ) < 4 * Real.log (1 + Real.sqrt 2)) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ (a : ℤ) (b : ℕ), 0 < b →
      |zetaThree - (a : ℝ) / (b : ℝ)| <
        (b : ℝ) ^ (-(1 + (4 * Real.log (1 + Real.sqrt 2) + 3 * (1 + δ)) /
          (4 * Real.log (1 + Real.sqrt 2) - 3 * (1 + δ)) + ε)) →
        (b : ℝ) ≤ B := by
  obtain ⟨C, hC, hL⟩ := exists_lcmUpto_le_exp δ hδ
  have hρ : (1 : ℝ) < (1 + Real.sqrt 2) ^ 4 := one_lt_pow₀ one_lt_silver (by norm_num)
  have hlogρ : Real.log ((1 + Real.sqrt 2) ^ 4) = 4 * Real.log (1 + Real.sqrt 2) := by
    rw [Real.log_pow]; norm_num
  have hinv : ((1 + Real.sqrt 2) ^ 4)⁻¹ = (Real.sqrt 2 - 1) ^ 4 := by
    rw [← inv_pow, ← eq_inv_of_mul_eq_one_left silverInv_mul_silver]
  have hq : ∀ n : ℕ, |(beukersZeta3Denom n : ℝ)| ≤
      (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 3 * ((1 + Real.sqrt 2) ^ 4) ^ n := by
    intro n
    rw [abs_of_pos (by exact_mod_cast beukersZeta3Denom_pos n)]
    unfold beukersZeta3Denom
    push_cast
    exact mul_le_mul_of_nonneg_left (aperyZeta3A_cast_le_silver_pow_four n) (by positivity)
  have hr : ∀ n : ℕ, |(beukersZeta3Denom n : ℝ) * zetaThree - (beukersZeta3Numer n : ℝ)| ≤
      zetaThree * (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 3 *
        (((1 + Real.sqrt 2) ^ 4)⁻¹) ^ n := by
    intro n
    rw [hinv, beukers_zeta3_linear_form_abs_eq]
    have hint := beukersZeta3Integral_le_silverInv_pow n
    rw [beukersZeta3Integral_zero] at hint
    calc (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 3 * (beukersZeta3Integral n / 2)
        ≤ (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 3 *
            (zetaThree * ((Real.sqrt 2 - 1) ^ 4) ^ n) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have h := measure_of_lcm_forms zetaThree beukersZeta3Numer beukersZeta3Denom 3
    ((1 + Real.sqrt 2) ^ 4) zetaThree (1 + δ) C hρ zetaThree_pos hC (by linarith)
    (by rw [hlogρ]; push_cast; linarith) hL hq hr
    (fun n => beukersZeta3Matrix_det_ne_zero n) ε hε
  rw [hlogρ] at h
  simpa only [Nat.cast_ofNat] using h

/-- **Apéry's classical exponent for `ζ(3)`:** `¬ LiouvilleWith p ζ(3)` for every
`p > 1 + (4 log(1+√2) + 3) / (4 log(1+√2) − 3) ≈ 13.41782` (ineffective, via weak PNT). -/
theorem not_liouvilleWith_zetaThree_of_gt {p : ℝ} (hp : aperyExponent < p) :
    ¬ LiouvilleWith p zetaThree := by
  have hL := log_silver_gt
  obtain ⟨δ, hδ, hw, hlt⟩ :=
    exists_delta_window (4 * Real.log (1 + Real.sqrt 2)) 3 p (by linarith) hp
  exact PiTower.EffectivePiAndLogTwoMeasures.not_liouvilleWith_of_measure_le hlt
    (zetaThree_measure_le δ hδ hw)

theorem not_liouvilleWith_1342_div_100_zetaThree :
    ¬ LiouvilleWith ((1342 : ℝ) / 100) zetaThree :=
  not_liouvilleWith_zetaThree_of_gt aperyExponent_lt_1342_div_100

theorem not_liouvilleWith_27_div_2_zetaThree : ¬ LiouvilleWith ((27 : ℝ) / 2) zetaThree :=
  not_liouvilleWith_zetaThree_of_gt aperyExponent_lt_27_div_2

/-- Mathlib's `riemannZeta 3`: `¬ LiouvilleWith p (riemannZeta 3).re` for `p > aperyExponent`. -/
theorem not_liouvilleWith_re_riemannZeta_three_of_gt {p : ℝ} (hp : aperyExponent < p) :
    ¬ LiouvilleWith p (riemannZeta 3).re := by
  rw [PiTower.RiemannZetaThreeAndDstepMeasure.re_riemannZeta_three_eq_zetaThree]
  exact not_liouvilleWith_zetaThree_of_gt hp

theorem not_liouvilleWith_1342_div_100_re_riemannZeta_three :
    ¬ LiouvilleWith ((1342 : ℝ) / 100) (riemannZeta 3).re :=
  not_liouvilleWith_re_riemannZeta_three_of_gt aperyExponent_lt_1342_div_100

theorem not_liouvilleWith_27_div_2_re_riemannZeta_three :
    ¬ LiouvilleWith ((27 : ℝ) / 2) (riemannZeta 3).re :=
  not_liouvilleWith_re_riemannZeta_three_of_gt aperyExponent_lt_27_div_2

end ZetaThree

/-! ## Section 6: Beukers `ζ(2)`, `π²`, `π` (1979) -/

section ZetaTwo

open PiTower.BeukersZetaTwoIrrationality

/-- **Weak-PNT measure for `ζ(2)` at window `δ`.** For `δ > 0` with `2 (1 + δ) < 5 log φ`,
`μ(ζ(2)) ≤ 1 + (5 log φ + 2 (1 + δ)) / (5 log φ − 2 (1 + δ))` (ineffective). -/
theorem zetaTwo_measure_le (δ : ℝ) (hδ : 0 < δ)
    (hw : 2 * (1 + δ) < 5 * Real.log ((1 + Real.sqrt 5) / 2)) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ (a : ℤ) (b : ℕ), 0 < b →
      |zetaTwo - (a : ℝ) / (b : ℝ)| <
        (b : ℝ) ^ (-(1 + (5 * Real.log ((1 + Real.sqrt 5) / 2) + 2 * (1 + δ)) /
          (5 * Real.log ((1 + Real.sqrt 5) / 2) - 2 * (1 + δ)) + ε)) →
        (b : ℝ) ≤ B := by
  obtain ⟨C, hC, hL⟩ := exists_lcmUpto_le_exp δ hδ
  have hρ : (1 : ℝ) < ((1 + Real.sqrt 5) / 2) ^ 5 := one_lt_pow₀ one_lt_phi (by norm_num)
  have hlogρ : Real.log (((1 + Real.sqrt 5) / 2) ^ 5) =
      5 * Real.log ((1 + Real.sqrt 5) / 2) := by
    rw [Real.log_pow]; norm_num
  have hinv : (((1 + Real.sqrt 5) / 2) ^ 5)⁻¹ = ((Real.sqrt 5 - 1) / 2) ^ 5 := by
    rw [← inv_pow, ← eq_inv_of_mul_eq_one_left phiInv_mul_phi]
  have hq : ∀ n : ℕ, |(beukersZeta2Denom n : ℝ)| ≤
      (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 2 * (((1 + Real.sqrt 5) / 2) ^ 5) ^ n := by
    intro n
    rw [abs_of_pos (by exact_mod_cast beukersZeta2Denom_pos n)]
    unfold beukersZeta2Denom
    push_cast
    exact mul_le_mul_of_nonneg_left (aperyZeta2B_cast_le_phi_pow_five n) (by positivity)
  have hr : ∀ n : ℕ, |(beukersZeta2Denom n : ℝ) * zetaTwo - (beukersZeta2Numer n : ℝ)| ≤
      zetaTwo * (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 2 *
        ((((1 + Real.sqrt 5) / 2) ^ 5)⁻¹) ^ n := by
    intro n
    rw [hinv, beukers_linear_form_abs_eq]
    have hint := beukersZeta2Integral_le_phiInv_pow n
    rw [beukersZeta2Integral_zero] at hint
    calc (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 2 * beukersZeta2Integral n
        ≤ (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 2 *
            (zetaTwo * (((Real.sqrt 5 - 1) / 2) ^ 5) ^ n) :=
          mul_le_mul_of_nonneg_left hint (by positivity)
      _ = _ := by ring
  have h := measure_of_lcm_forms zetaTwo beukersZeta2Numer beukersZeta2Denom 2
    (((1 + Real.sqrt 5) / 2) ^ 5) zetaTwo (1 + δ) C hρ zetaTwo_pos hC (by linarith)
    (by rw [hlogρ]; push_cast; linarith) hL hq hr
    (fun n => beukersMatrix_det_ne_zero n) ε hε
  rw [hlogρ] at h
  simpa only [Nat.cast_ofNat] using h

/-- **Beukers' classical exponent for `ζ(2)`:** `¬ LiouvilleWith p ζ(2)` for every
`p > 1 + (5 log φ + 2) / (5 log φ − 2) ≈ 11.85078` (ineffective, via weak PNT). -/
theorem not_liouvilleWith_zetaTwo_of_gt {p : ℝ} (hp : beukersExponent < p) :
    ¬ LiouvilleWith p zetaTwo := by
  have hL := log_phi_mem.1
  obtain ⟨δ, hδ, hw, hlt⟩ :=
    exists_delta_window (5 * Real.log ((1 + Real.sqrt 5) / 2)) 2 p (by linarith) hp
  exact PiTower.EffectivePiAndLogTwoMeasures.not_liouvilleWith_of_measure_le hlt
    (zetaTwo_measure_le δ hδ hw)

theorem not_liouvilleWith_1186_div_100_zetaTwo :
    ¬ LiouvilleWith ((1186 : ℝ) / 100) zetaTwo :=
  not_liouvilleWith_zetaTwo_of_gt beukersExponent_lt_1186_div_100

theorem not_liouvilleWith_12_zetaTwo : ¬ LiouvilleWith (12 : ℝ) zetaTwo :=
  not_liouvilleWith_zetaTwo_of_gt beukersExponent_lt_12

/-- Mathlib's `riemannZeta 2`: `¬ LiouvilleWith p (riemannZeta 2).re` for `p > beukersExponent`. -/
theorem not_liouvilleWith_re_riemannZeta_two_of_gt {p : ℝ} (hp : beukersExponent < p) :
    ¬ LiouvilleWith p (riemannZeta 2).re := by
  rw [PiTower.RiemannZetaThreeAndDstepMeasure.re_riemannZeta_two_eq_zetaTwo]
  exact not_liouvilleWith_zetaTwo_of_gt hp

theorem not_liouvilleWith_12_re_riemannZeta_two :
    ¬ LiouvilleWith (12 : ℝ) (riemannZeta 2).re :=
  not_liouvilleWith_re_riemannZeta_two_of_gt beukersExponent_lt_12

/-- `¬ LiouvilleWith p (π ^ 2)` for every `p > beukersExponent`, from `π² = 6 ζ(2)`. -/
theorem not_liouvilleWith_pi_sq_of_gt {p : ℝ} (hp : beukersExponent < p) :
    ¬ LiouvilleWith p (Real.pi ^ 2) := by
  have heq : Real.pi ^ 2 = ((6 : ℚ) : ℝ) * zetaTwo := by
    rw [zetaTwo_eq_pi_sq_div_six]
    push_cast
    ring
  rw [heq, LiouvilleWith.rat_mul_iff (by norm_num : (6 : ℚ) ≠ 0)]
  exact not_liouvilleWith_zetaTwo_of_gt hp

theorem not_liouvilleWith_1186_div_100_pi_sq :
    ¬ LiouvilleWith ((1186 : ℝ) / 100) (Real.pi ^ 2) :=
  not_liouvilleWith_pi_sq_of_gt beukersExponent_lt_1186_div_100

theorem not_liouvilleWith_12_pi_sq : ¬ LiouvilleWith (12 : ℝ) (Real.pi ^ 2) :=
  not_liouvilleWith_pi_sq_of_gt beukersExponent_lt_12

/-- `¬ LiouvilleWith p π` for every `p > 2 * beukersExponent ≈ 23.70156`, by the square
transfer `RiemannZetaThreeAndDstepMeasure.not_liouvilleWith_of_sq`. -/
theorem not_liouvilleWith_pi_of_gt {p : ℝ} (hp : 2 * beukersExponent < p) :
    ¬ LiouvilleWith p Real.pi := by
  have hE : 1 < beukersExponent := one_lt_beukersExponent
  have h := PiTower.RiemannZetaThreeAndDstepMeasure.not_liouvilleWith_of_sq (p := p / 2)
    (by linarith) Real.pi_ne_zero (not_liouvilleWith_pi_sq_of_gt (by linarith))
  rwa [mul_div_cancel₀ p (two_ne_zero)] at h

theorem not_liouvilleWith_2372_div_100_pi : ¬ LiouvilleWith ((2372 : ℝ) / 100) Real.pi :=
  not_liouvilleWith_pi_of_gt (by linarith [beukersExponent_lt_1186_div_100])

/-- **`μ(π) < 24`** (ineffective, weak PNT; no `irrational_pi`, `transcendental_pi`, Lindemann). -/
theorem not_liouvilleWith_24_pi : ¬ LiouvilleWith (24 : ℝ) Real.pi :=
  not_liouvilleWith_pi_of_gt (by linarith [beukersExponent_lt_12])

end ZetaTwo

/-! ## Section 7: Alladi–Robinson `log 2` (1980) -/

section LogTwo

open PiTower.BeukersZetaThreeIrrationality PiTower.EffectivePiAndLogTwoMeasures

/-- **Weak-PNT measure for `log 2` at window `δ`.** For `δ > 0` with `1 + δ < 2 log(1+√2)`,
`μ(log 2) ≤ 1 + (2 log(1+√2) + (1 + δ)) / (2 log(1+√2) − (1 + δ))` (ineffective). -/
theorem logTwo_measure_le (δ : ℝ) (hδ : 0 < δ)
    (hw : 1 * (1 + δ) < 2 * Real.log (1 + Real.sqrt 2)) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ (a : ℤ) (b : ℕ), 0 < b →
      |Real.log 2 - (a : ℝ) / (b : ℝ)| <
        (b : ℝ) ^ (-(1 + (2 * Real.log (1 + Real.sqrt 2) + 1 * (1 + δ)) /
          (2 * Real.log (1 + Real.sqrt 2) - 1 * (1 + δ)) + ε)) →
        (b : ℝ) ≤ B := by
  obtain ⟨C, hC, hL⟩ := exists_lcmUpto_le_exp δ hδ
  have hρ : (1 : ℝ) < (1 + Real.sqrt 2) ^ 2 := one_lt_pow₀ one_lt_silver (by norm_num)
  have hlogρ : Real.log ((1 + Real.sqrt 2) ^ 2) = 2 * Real.log (1 + Real.sqrt 2) := by
    rw [Real.log_pow]; norm_num
  have hinv : ((1 + Real.sqrt 2) ^ 2)⁻¹ = (Real.sqrt 2 - 1) ^ 2 := by
    rw [← inv_pow, ← eq_inv_of_mul_eq_one_left silverInv_mul_silver]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq : ∀ n : ℕ, |(logTwoDenom n : ℝ)| ≤
      (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 1 * ((1 + Real.sqrt 2) ^ 2) ^ n := by
    intro n
    rw [abs_of_pos (by exact_mod_cast logTwoDenom_pos n), pow_one]
    unfold logTwoDenom
    push_cast
    exact mul_le_mul_of_nonneg_left (delannoyCentral_cast_le_silver_sq_pow n) (by positivity)
  have hr : ∀ n : ℕ, |(logTwoDenom n : ℝ) * Real.log 2 - (logTwoNumer n : ℝ)| ≤
      Real.log 2 * (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 1 *
        (((1 + Real.sqrt 2) ^ 2)⁻¹) ^ n := by
    intro n
    rw [hinv, abs_of_pos (logTwo_linear_form_pos n), logTwo_linear_form_eq, pow_one]
    calc (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) * logTwoIntegral n
        ≤ (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) *
            (Real.log 2 * ((Real.sqrt 2 - 1) ^ 2) ^ n) :=
          mul_le_mul_of_nonneg_left (logTwoIntegral_le_silverInv_sq_pow n) (by positivity)
      _ = _ := by ring
  have h := measure_of_lcm_forms (Real.log 2) logTwoNumer logTwoDenom 1
    ((1 + Real.sqrt 2) ^ 2) (Real.log 2) (1 + δ) C hρ hlog2 hC (by linarith)
    (by rw [hlogρ]; push_cast; linarith) hL hq hr
    (fun n => logTwoMatrix_det_ne_zero n) ε hε
  rw [hlogρ] at h
  simpa only [Nat.cast_one] using h

/-- **Alladi–Robinson's classical exponent for `log 2`:** `¬ LiouvilleWith p (log 2)` for every
`p > 1 + (2 log(1+√2) + 1) / (2 log(1+√2) − 1) ≈ 4.62210` (ineffective, via weak PNT). -/
theorem not_liouvilleWith_log_two_of_gt {p : ℝ} (hp : logTwoExponent < p) :
    ¬ LiouvilleWith p (Real.log 2) := by
  have hL := log_silver_gt
  have hp' : 1 + (2 * Real.log (1 + Real.sqrt 2) + 1) / (2 * Real.log (1 + Real.sqrt 2) - 1)
      < p := hp
  obtain ⟨δ, hδ, hw, hlt⟩ :=
    exists_delta_window (2 * Real.log (1 + Real.sqrt 2)) 1 p (by linarith) hp'
  exact PiTower.EffectivePiAndLogTwoMeasures.not_liouvilleWith_of_measure_le hlt
    (logTwo_measure_le δ hδ hw)

theorem not_liouvilleWith_463_div_100_log_two :
    ¬ LiouvilleWith ((463 : ℝ) / 100) (Real.log 2) :=
  not_liouvilleWith_log_two_of_gt logTwoExponent_lt_463_div_100

theorem not_liouvilleWith_47_div_10_log_two : ¬ LiouvilleWith ((47 : ℝ) / 10) (Real.log 2) :=
  not_liouvilleWith_log_two_of_gt logTwoExponent_lt_47_div_10

end LogTwo

/-! ## Section 8: O3 witnesses -/

/-- **O3 (improvement is strict, `ζ(3)`).** The weak-PNT limit exponent is strictly below the
PNT-free `149 / 50` exponent `1 + beukersZeta3Sigma / beukersZeta3Tau`, because
`1 < log (149 / 50)`. -/
theorem O3_aperyExponent_lt_cheb :
    aperyExponent < 1 + PiTower.BeukersZetaThreeIrrationality.beukersZeta3Sigma /
      PiTower.BeukersZetaThreeIrrationality.beukersZeta3Tau := by
  have hx := one_lt_log_149_div_50
  have hL := log_silver_gt
  have hτc := PiTower.BeukersZetaThreeIrrationality.beukersZeta3Tau_pos
  unfold PiTower.BeukersZetaThreeIrrationality.beukersZeta3Tau at hτc
  unfold aperyExponent PiTower.BeukersZetaThreeIrrationality.beukersZeta3Sigma
    PiTower.BeukersZetaThreeIrrationality.beukersZeta3Tau
  have hτ0 : 0 < 4 * Real.log (1 + Real.sqrt 2) - 3 := by linarith
  have : (4 * Real.log (1 + Real.sqrt 2) + 3) / (4 * Real.log (1 + Real.sqrt 2) - 3) <
      (4 * Real.log (1 + Real.sqrt 2) + 3 * Real.log ((149 : ℝ) / 50)) /
        (4 * Real.log (1 + Real.sqrt 2) - 3 * Real.log ((149 : ℝ) / 50)) := by
    rw [div_lt_div_iff₀ hτ0 hτc]
    nlinarith [mul_pos (by linarith : (0 : ℝ) < Real.log (1 + Real.sqrt 2))
      (by linarith : (0 : ℝ) < Real.log ((149 : ℝ) / 50) - 1)]
  linarith

/-- **O3 (improvement is strict, `ζ(2)`).** -/
theorem O3_beukersExponent_lt_cheb :
    beukersExponent < 1 + PiTower.BeukersZetaTwoIrrationality.beukersSigma /
      PiTower.BeukersZetaTwoIrrationality.beukersTau := by
  have hx := one_lt_log_149_div_50
  have hL := log_phi_mem.1
  have hτc := PiTower.BeukersZetaTwoIrrationality.beukersTau_pos
  unfold PiTower.BeukersZetaTwoIrrationality.beukersTau at hτc
  unfold beukersExponent PiTower.BeukersZetaTwoIrrationality.beukersSigma
    PiTower.BeukersZetaTwoIrrationality.beukersTau
  have hτ0 : 0 < 5 * Real.log ((1 + Real.sqrt 5) / 2) - 2 := by linarith
  have : (5 * Real.log ((1 + Real.sqrt 5) / 2) + 2) / (5 * Real.log ((1 + Real.sqrt 5) / 2) - 2) <
      (5 * Real.log ((1 + Real.sqrt 5) / 2) + 2 * Real.log ((149 : ℝ) / 50)) /
        (5 * Real.log ((1 + Real.sqrt 5) / 2) - 2 * Real.log ((149 : ℝ) / 50)) := by
    rw [div_lt_div_iff₀ hτ0 hτc]
    nlinarith [mul_pos (by linarith : (0 : ℝ) < Real.log ((1 + Real.sqrt 5) / 2))
      (by linarith : (0 : ℝ) < Real.log ((149 : ℝ) / 50) - 1)]
  linarith

/-- **O3 (improvement is strict, `log 2`).** -/
theorem O3_logTwoExponent_lt_cheb :
    logTwoExponent < 1 + PiTower.EffectivePiAndLogTwoMeasures.logTwoSigma /
      PiTower.EffectivePiAndLogTwoMeasures.logTwoTau := by
  have hx := one_lt_log_149_div_50
  have hL := log_silver_gt
  have hτc := PiTower.EffectivePiAndLogTwoMeasures.logTwoTau_pos
  unfold PiTower.EffectivePiAndLogTwoMeasures.logTwoTau at hτc
  unfold logTwoExponent PiTower.EffectivePiAndLogTwoMeasures.logTwoSigma
    PiTower.EffectivePiAndLogTwoMeasures.logTwoTau
  have hτ0 : 0 < 2 * Real.log (1 + Real.sqrt 2) - 1 := by linarith
  have : (2 * Real.log (1 + Real.sqrt 2) + 1) / (2 * Real.log (1 + Real.sqrt 2) - 1) <
      (2 * Real.log (1 + Real.sqrt 2) + Real.log ((149 : ℝ) / 50)) /
        (2 * Real.log (1 + Real.sqrt 2) - Real.log ((149 : ℝ) / 50)) := by
    rw [div_lt_div_iff₀ hτ0 hτc]
    nlinarith [mul_pos (by linarith : (0 : ℝ) < Real.log (1 + Real.sqrt 2))
      (by linarith : (0 : ℝ) < Real.log ((149 : ℝ) / 50) - 1)]
  linarith

/-- **O3 (`π` doubling ceiling).** `23 < 2 * beukersExponent`: the limit of this route (the
Beukers-form `ζ(2)` measure with the full weak PNT, then squaring) stays above `23`. This is a
statement about this method only; other `ζ(2)` / `π²` / `π` constructions give smaller exponents. -/
theorem O3_pi_doubling_ceiling_gt_23 : (23 : ℝ) < 2 * beukersExponent := by
  have h2 := log_phi_mem.2
  have h1 := log_phi_mem.1
  have hτ : 0 < 5 * Real.log ((1 + Real.sqrt 5) / 2) - 2 := by linarith
  have : (21 : ℝ) / 2 < (5 * Real.log ((1 + Real.sqrt 5) / 2) + 2) /
      (5 * Real.log ((1 + Real.sqrt 5) / 2) - 2) := by
    rw [lt_div_iff₀ hτ]; linarith
  unfold beukersExponent; linarith

/-- **O3 (the stated bounds are near-sharp for this method).** The limit exponents lie in
`(13.41, 13.42)`, `(11.84, 11.86)` and `(4.62, 4.63)`. -/
theorem O3_limit_exponents_lower :
    (1341 : ℝ) / 100 < aperyExponent ∧ (1184 : ℝ) / 100 < beukersExponent ∧
      (462 : ℝ) / 100 < logTwoExponent := by
  obtain ⟨s1, s2⟩ := PiTower.IrrationalityMeasureCertificate.log_one_add_sqrt_two_mem
  obtain ⟨p1, p2⟩ := log_phi_mem
  have hτ3 : 0 < 4 * Real.log (1 + Real.sqrt 2) - 3 := by linarith
  have hτ2 : 0 < 5 * Real.log ((1 + Real.sqrt 5) / 2) - 2 := by linarith
  have hτ1 : 0 < 2 * Real.log (1 + Real.sqrt 2) - 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have : (1241 : ℝ) / 100 < (4 * Real.log (1 + Real.sqrt 2) + 3) /
        (4 * Real.log (1 + Real.sqrt 2) - 3) := by rw [lt_div_iff₀ hτ3]; linarith
    unfold aperyExponent; linarith
  · have : (1084 : ℝ) / 100 < (5 * Real.log ((1 + Real.sqrt 5) / 2) + 2) /
        (5 * Real.log ((1 + Real.sqrt 5) / 2) - 2) := by rw [lt_div_iff₀ hτ2]; linarith
    unfold beukersExponent; linarith
  · have : (362 : ℝ) / 100 < (2 * Real.log (1 + Real.sqrt 2) + 1) /
        (2 * Real.log (1 + Real.sqrt 2) - 1) := by rw [lt_div_iff₀ hτ1]; linarith
    unfold logTwoExponent; linarith

/-- **O3 (window hypothesis is necessary).** At `δ = 1` the `ζ(3)` window `3 (1 + δ) < 4 log(1+√2)`
fails (`6 > 3.53`), so `zetaThree_measure_le` cannot be applied for large `δ`. -/
theorem O3_zetaThree_window_fails_at_one :
    ¬ (3 * (1 + (1 : ℝ)) < 4 * Real.log (1 + Real.sqrt 2)) := by
  have := PiTower.IrrationalityMeasureCertificate.log_one_add_sqrt_two_mem.2
  intro h; linarith

end PiTower.WeakPntClassicalMeasures
