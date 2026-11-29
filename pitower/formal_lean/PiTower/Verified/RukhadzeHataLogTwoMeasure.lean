import Mathlib.Data.Nat.Choose.Lucas
import PiTower.Verified.EffectivePiAndLogTwoMeasures
import PiTower.Verified.IrrationalityMeasureCertificate
import PiTower.Verified.RiemannZetaThreeAndDstepMeasure
import PiTower.Verified.WeakPntSzzbAndPrimeWindow

/-!
# Derivative-Legendre `(5, 5, 4)` Forms, Lucas Prime Windows & `μ(log 2) < 41/10`
(`PiTower.Verified.RukhadzeHataLogTwoMeasure`)

Round 5 task `R5.16b`. Proves `¬ LiouvilleWith (41 / 10) (Real.log 2)` and the sharper
`¬ LiouvilleWith (81 / 20) (Real.log 2)` with a derivative-Legendre construction of the type used
by Rukhadze (1987) and Hata (1990), sieved by ten prime windows and Mathlib's weak PNT.

## The construction

* `P_n(x) = (1 / (4n)!) (d/dx)^(4n) (x^(5n) (1 - x)^(5n)) = ∑_k (-1)^k c_k x^(n+k)`,
  `c_k = C(5n, k) C(5n + k, 4n)` (`rhPoly`, `rhCoeff`, `factorial_mul_rhPoly`).
* `4n`-fold integration by parts (`integral_rhPoly_div_one_add`):
  `∫_0^1 P_n(x) / (1 + x) dx = I_n := ∫_0^1 x^(5n) (1 - x)^(5n) / (1 + x)^(4n + 1) dx > 0`.
* Hence `I_n = (-1)^n (S_n log 2 - r_n)` with `S_n = ∑_k c_k ∈ ℕ` and
  `lcm(1, …, 6n) r_n ∈ ℤ` (`lcm_linear_form`).

## Arithmetic: one Lucas criterion, ten windows

`prime_dvd_rhCoeff`: if `2 (5n mod p) < 4n mod p`, then `p ∣ c_k` for **every** `k` (Lucas: either
`5n mod p < k mod p`, so `p ∣ C(5n, k)`, or `(5n + k) mod p < 4n mod p`, so `p ∣ C(5n + k, 4n)`).
The criterion holds on the ten windows `p ∈ (α_i n, 5n / j_i]`
(`α = 4, 2, 3/2, 6/5, 2/3, 4/5, 3/5, 2/5, 6/11, 4/9`, `j = 1, 2, 3, 4, 7, 6, 8, 12, 9, 11`) of total
weight `10309/5544 ≈ 1.8595` (`window_prime_cond`, `win_weight_sum`). The product `W_n` of all
window primes divides every `c_k` and `lcm(1, …, 6n)`, so
`Q_n = (lcm(1, …, 6n) / W_n) S_n` and `P_n = ∑_k (c_k / W_n) Z_{n+k}` are integers with
`Q_n log 2 - P_n = (-1)^n (lcm / W_n) I_n` (`rh_linear_form_eq`). No `p² > 6n` condition is used.

## Analysis

* `x^5 (1 - x)^5 ≤ M (1 + x)^4` on `[0, 1]` with `M = 4231/20000000` by an exact
  square-times-Bernstein certificate (`rhKer_num_le`), so `I_n ≤ log 2 · M^n`.
* `I_n ≥ m^n / 20000` with `m = 0.4314^5 · 0.5685^5 / 1.4315^4` (`rhInt_ge`).
* `S_n ≤ ((1 + w)^5 (2 + w)^5 / w^4)^n ≤ 7731^n` at `w = 14/15` (`rhSum_le`), the saddle value
  `e^{8.95289…}` being the true growth rate.

## Measure engine

The consecutive-determinant engines in `IrrationalityMeasureCertificate` need
`det [[p_n, q_n], [p_{n+1}, q_{n+1}]] ≠ 0`, which positivity of `I_n` does not give.
`lower_bound_engine` replaces it by the lower bound `|Q_n θ - P_n| / Q_n ≥ c e^{-κ n}` (in which the
`lcm` factor cancels): the case `a Q_n = b P_n` is then handled directly. With
`exists_lcmUpto_div_primeWindows_le_exp` (weak PNT, ineffective constant) at `lcm` exponent
`E = 172/41` (resp. `336/81`) the exponent is `(log 7731 - log m) / (-log M - E) ≈ 4.0824`
(resp. `4.0379`), certified by `7731^10 M^41 e^172 < m^10` (resp. `7731^20 M^81 e^336 < m^20`).

## O3 witnesses

* `o3_window_free_exponent_gt`: with no windows (`Λ = 6`) the exponent exceeds `41/10` for every
  admissible pair of constants (true value `≈ 7.08`; PNT-free `lcm ≤ C (149/50)^n` gives `≈ 9.12`).
* `o3_log_three_scheme_diverges`: the `log 3` analogue (`1 / (1 + 2x)`, extra `2^(6n)`
  denominators) does not converge for any `lcm` exponent `Λ ≥ 3`.
* `o3_three_not_dvd_rhCoeff_one_zero`: the sieve is selective (`3 ∤ c_{1,0} = 5`).

## Effectivity and dependencies (O5)

The `41/10` and `81/20` measures are **ineffective** (weak PNT through
`Mathlib.NumberTheory.LSeries.WeakPNT`). Everything in Sections 1–4 and the engine are PNT-free.
No result uses `Real.irrational_pi`, Lindemann–Weierstrass, `PiTranscendental`, `hasSum_zeta_two`,
`HermiteLindemann` or `LogTranscendence`.

Known records (not reproduced here): Rukhadze 1987 `μ(log 2) ≤ 3.8914`, Marcovecchio 2009
`≤ 3.5746`. This module claims only the weaker `μ(log 2) ≤ 81/20`.
-/

namespace PiTower.RukhadzeHataLogTwoMeasure

open Finset Filter MeasureTheory
open PiTower.ArcsinDenominatorAndS6
open PiTower.WeakPntSzzbAndPrimeWindow
open PiTower.BeukersZetaTwoIrrationality PiTower.BeukersZetaThreeIrrationality
open PiTower.EffectivePiAndLogTwoMeasures

/-! ## Section 1: Lucas divisibility and the ten prime windows -/

/-- **Lucas, sufficient direction.** If `N % p < K % p` then the prime `p` divides `C(N, K)`. -/
theorem prime_dvd_choose_of_mod_lt {p N K : ℕ} (hp : p.Prime) (h : N % p < K % p) :
    p ∣ N.choose K := by
  have := Fact.mk hp
  have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := N) (k := K) (p := p)
  rw [Nat.choose_eq_zero_of_lt h, zero_mul] at hmod
  exact Nat.modEq_zero_iff_dvd.mp hmod

/-- The coefficient `C(5n, k) * C(5n + k, 4n)` of `x ^ (n + k)` (up to the sign `(-1)^k`) in
`(1 / (4n)!) (d/dx)^(4n) (x^(5n) (1 - x)^(5n))`. -/
def rhCoeff (n k : ℕ) : ℕ :=
  (5 * n).choose k * (5 * n + k).choose (4 * n)

/-- **One Lucas criterion for every window.** If `2 * (5n % p) < 4n % p`, the prime `p` divides
every coefficient `rhCoeff n k`. -/
theorem prime_dvd_rhCoeff {p n : ℕ} (hp : p.Prime) (h : 2 * (5 * n % p) < 4 * n % p) (k : ℕ) :
    p ∣ rhCoeff n k := by
  unfold rhCoeff
  rcases lt_or_ge (5 * n % p) (k % p) with hk | hk
  · exact Dvd.dvd.mul_right (prime_dvd_choose_of_mod_lt hp hk) _
  · refine Dvd.dvd.mul_left (prime_dvd_choose_of_mod_lt hp ?_) _
    have hlt : 4 * n % p < p := Nat.mod_lt _ hp.pos
    have hsum : (5 * n + k) % p = 5 * n % p + k % p := by
      rw [Nat.add_mod]
      exact Nat.mod_eq_of_lt (by omega)
    omega

/-- `N % p = N - j * p` when `j * p ≤ N < (j + 1) * p`. -/
theorem mod_eq_sub_of_bounds {N p j : ℕ} (h1 : j * p ≤ N) (h2 : N < (j + 1) * p) :
    N % p = N - j * p := by
  have hp : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · subst h; simp at h2
    · exact h
  have hdiv : N / p = j := Nat.div_eq_of_lt_le h1 h2
  have hmd := Nat.mod_add_div N p
  rw [hdiv, mul_comm] at hmd
  omega

/-- Window criterion from explicit quotients `⌊5n / p⌋ = j` and `⌊4n / p⌋ = i`. -/
theorem window_cond {n p j i : ℕ} (h1 : j * p ≤ 5 * n) (h2 : 5 * n < (j + 1) * p)
    (h3 : i * p ≤ 4 * n) (h4 : 4 * n < (i + 1) * p) (h5 : 2 * (5 * n - j * p) < 4 * n - i * p) :
    2 * (5 * n % p) < 4 * n % p := by
  rw [mod_eq_sub_of_bounds h1 h2, mod_eq_sub_of_bounds h3 h4]
  exact h5

/-- Membership in a rational window `(a / b, c / d]` gives natural-number inequalities. -/
theorem window_mem_bounds {a b c d n p : ℕ} (hb : 0 < b) (hd : 0 < d)
    (hp : p ∈ primeWindowSet ((a : ℝ) / b) ((c : ℝ) / d) n) :
    p.Prime ∧ a * n < b * p ∧ d * p ≤ c * n := by
  simp only [primeWindowSet, Finset.mem_filter, Finset.mem_Ioc] at hp
  obtain ⟨⟨h1, h2⟩, hpr⟩ := hp
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1' : (a : ℝ) / b * n < p := (Nat.floor_lt (by positivity)).mp h1
  have h2' : (p : ℝ) ≤ (c : ℝ) / d * n := (Nat.le_floor_iff (by positivity)).mp h2
  refine ⟨hpr, ?_, ?_⟩
  · have h : (a : ℝ) * n < b * p := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hb'] at h1'
      linarith
    exact_mod_cast h
  · have h : (d : ℝ) * p ≤ c * n := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hd'] at h2'
      linarith
    exact_mod_cast h

/-- Numerators of the window left ends `α_i = winA i / winB i`. -/
def winA : Fin 10 → ℕ := ![4, 2, 3, 6, 2, 4, 3, 2, 6, 4]
/-- Denominators of the window left ends. -/
def winB : Fin 10 → ℕ := ![1, 1, 2, 5, 3, 5, 5, 5, 11, 9]
/-- Window right ends are `β_i = 5 / winJ i`, where `winJ i = ⌊5n / p⌋` on the window. -/
def winJ : Fin 10 → ℕ := ![1, 2, 3, 4, 7, 6, 8, 12, 9, 11]

/-- Left end `α_i` of the `i`-th window (scaled by `n`). -/
noncomputable def winα (i : Fin 10) : ℝ := (winA i : ℝ) / (winB i : ℝ)
/-- Right end `β_i = 5 / winJ i` of the `i`-th window (scaled by `n`). -/
noncomputable def winβ (i : Fin 10) : ℝ := ((5 : ℕ) : ℝ) / (winJ i : ℝ)

theorem winB_pos (i : Fin 10) : 0 < winB i := by
  fin_cases i <;> simp [winB]

theorem winJ_pos (i : Fin 10) : 0 < winJ i := by
  fin_cases i <;> simp [winJ]

/-- Every prime in every window satisfies the Lucas criterion `2 (5n % p) < 4n % p`. -/
theorem window_prime_cond (i : Fin 10) {n p : ℕ} (hp : p ∈ primeWindowSet (winα i) (winβ i) n) :
    p.Prime ∧ 2 * (5 * n % p) < 4 * n % p := by
  obtain ⟨hpr, hlo, hhi⟩ := window_mem_bounds (winB_pos i) (winJ_pos i) hp
  refine ⟨hpr, ?_⟩
  fin_cases i <;> simp only [winA, winB, winJ, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one] at hlo hhi ⊢
  · exact window_cond (j := 1) (i := 0) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact window_cond (j := 2) (i := 1) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact window_cond (j := 3) (i := 2) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact window_cond (j := 4) (i := 3) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact window_cond (j := 7) (i := 5) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact window_cond (j := 6) (i := 4) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact window_cond (j := 8) (i := 6) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact window_cond (j := 12) (i := 9) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact window_cond (j := 9) (i := 7) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact window_cond (j := 11) (i := 8) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem win_bounds : ∀ i ∈ (Finset.univ : Finset (Fin 10)),
    0 ≤ winα i ∧ winα i ≤ winβ i ∧ winβ i ≤ ((6 : ℕ) : ℝ) := by
  intro i _
  fin_cases i <;> simp [winα, winβ, winA, winB, winJ] <;> norm_num

theorem win_disjoint : ∀ i ∈ (Finset.univ : Finset (Fin 10)), ∀ j ∈ (Finset.univ : Finset (Fin 10)),
    i ≠ j → winβ i ≤ winα j ∨ winβ j ≤ winα i := by
  intro i _ j _ hij
  fin_cases i <;> fin_cases j <;> simp [winα, winβ, winA, winB, winJ] at hij ⊢ <;> norm_num

/-- Total window weight `∑ (β_i - α_i) = 10309 / 5544 ≈ 1.8595`. -/
theorem win_weight_sum :
    ∑ i : Fin 10, (winβ i - winα i) = (10309 : ℝ) / 5544 := by
  simp [Fin.sum_univ_succ, winα, winβ, winA, winB, winJ]
  norm_num

/-- The product of all window primes. -/
noncomputable def winProd (n : ℕ) : ℕ :=
  ∏ i : Fin 10, primeWindowProd (winα i) (winβ i) n

theorem winProd_pos (n : ℕ) : 0 < winProd n :=
  Finset.prod_pos fun i _ => primeWindowProd_pos (winα i) (winβ i) n

theorem winProd_dvd_lcmUpto (n : ℕ) : winProd n ∣ lcmUpto (6 * n) :=
  prod_primeWindowProd_dvd_lcmUpto Finset.univ winα winβ 6 win_bounds win_disjoint n

/-- **Window sieve.** The product of all window primes divides every coefficient. -/
theorem winProd_dvd_rhCoeff (n k : ℕ) : winProd n ∣ rhCoeff n k := by
  have hpw : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 10)) : Set (Fin 10))
      (fun i => primeWindowSet (winα i) (winβ i) n) := by
    intro i hi j hj hij
    exact disjoint_primeWindowSet (win_disjoint i (by simp) j (by simp) hij) n
  have hprod_eq : winProd n =
      ∏ p ∈ (Finset.univ : Finset (Fin 10)).biUnion
        (fun i => primeWindowSet (winα i) (winβ i) n), p := by
    unfold winProd primeWindowProd
    exact (Finset.prod_biUnion hpw).symm
  rw [hprod_eq]
  refine Finset.prod_primes_dvd _ (fun p hp => ?_) (fun p hp => ?_)
  · obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hp
    exact Nat.prime_iff.mp (window_prime_cond i hpi).1
  · obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hpr, hc⟩ := window_prime_cond i hpi
    exact prime_dvd_rhCoeff hpr hc k

/-! ## Section 2: Rodrigues formula and `4n`-fold integration by parts -/

/-- The Rukhadze–Hata polynomial
`P_n(x) = (1 / (4n)!) (d/dx)^(4n) (x^(5n) (1 - x)^(5n)) = ∑_k (-1)^k C(5n,k) C(5n+k,4n) x^(n+k)`. -/
noncomputable def rhPoly (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (5 * n + 1), (-1 : ℝ) ^ k * (rhCoeff n k : ℝ) * x ^ (n + k)

/-- **Rodrigues identity.** `(4n)! * P_n(x) = (d/dx)^(4n) (x^(5n) (1 - x)^(5n))`. -/
theorem factorial_mul_rhPoly (n : ℕ) (x : ℝ) :
    ((4 * n).factorial : ℝ) * rhPoly n x = iteratedDeriv (4 * n) (beukersPoly (5 * n)) x := by
  have hfun : beukersPoly (5 * n) = fun t : ℝ => ∑ k ∈ Finset.range (5 * n + 1),
      (-1 : ℝ) ^ k * ((5 * n).choose k : ℝ) * t ^ (5 * n + k) := by
    funext t
    exact beukersPoly_expand (5 * n) t
  rw [hfun, rhPoly, Finset.mul_sum, iteratedDeriv_fun_sum (fun k _ => by fun_prop)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow]
  have hsub : 5 * n + k - 4 * n = n + k := by omega
  rw [hsub]
  have hdesc : (5 * n + k).descFactorial (4 * n) =
      (4 * n).factorial * (5 * n + k).choose (4 * n) :=
    Nat.descFactorial_eq_factorial_mul_choose _ _
  have hdescR : ((5 * n + k).descFactorial (4 * n) : ℝ) =
      ((4 * n).factorial : ℝ) * ((5 * n + k).choose (4 * n) : ℝ) := by
    exact_mod_cast hdesc
  rw [hdescR]
  unfold rhCoeff
  push_cast
  ring

/-- `m`-fold integration by parts for `iteratedDeriv J (beukersPoly N) * (1 + t)⁻¹` on `[0, 1]`,
`m ≤ J ≤ N`. -/
theorem ibp_beukersPoly_one_add_step (N J : ℕ) (hJ : J ≤ N) :
    ∀ m : ℕ, m ≤ J →
      ∫ t in (0 : ℝ)..1, iteratedDeriv J (beukersPoly N) t * affineInvKernelDeriv 1 1 0 t =
        (-1 : ℝ) ^ m *
          ∫ t in (0 : ℝ)..1,
            iteratedDeriv (J - m) (beukersPoly N) t * affineInvKernelDeriv 1 1 m t := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have hm_le : m ≤ J := Nat.le_of_succ_le hm
    have hsub_lt : J - (m + 1) < N := by omega
    have hsub_succ : J - m = (J - (m + 1)) + 1 := by omega
    rw [ih hm_le]
    let u : ℝ → ℝ := iteratedDeriv (J - (m + 1)) (beukersPoly N)
    let u' : ℝ → ℝ := iteratedDeriv (J - m) (beukersPoly N)
    have hu_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (u' t) t := by
      intro t _
      have hcd : ContDiff ℝ (J - (m + 1) + 1) (beukersPoly N) :=
        beukersPoly_contDiff N (J - (m + 1) + 1)
      have hdiff : DifferentiableAt ℝ u t :=
        (hcd.differentiable_iteratedDeriv' (J - (m + 1))).differentiableAt
      have hd : HasDerivAt u (deriv u t) t := hdiff.hasDerivAt
      have hdu : deriv u t = u' t := by
        simp only [u, u', hsub_succ, iteratedDeriv_succ]
      rwa [hdu] at hd
    have hv_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (affineInvKernelDeriv 1 1 m) (affineInvKernelDeriv 1 1 (m + 1) t) t := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have hpos : 0 < (1 : ℝ) + 1 * t := by nlinarith [ht.1]
      exact hasDerivAt_affineInvKernelDeriv 1 1 m hpos.ne'
    have hu'_int : IntervalIntegrable u' volume 0 1 := by
      have hcd : ContDiff ℝ (J - m) (beukersPoly N) := beukersPoly_contDiff N (J - m)
      exact (hcd.continuous_iteratedDeriv' (J - m)).intervalIntegrable 0 1
    have hv'_int : IntervalIntegrable (affineInvKernelDeriv 1 1 (m + 1)) volume 0 1 :=
      (continuousOn_affineInvKernelDeriv (by norm_num) (by norm_num) (m + 1)).intervalIntegrable
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hv_deriv hu_deriv hv'_int hu'_int
    have hu1 : u 1 = 0 := iteratedDeriv_beukersPoly_one hsub_lt
    have hu0 : u 0 = 0 := iteratedDeriv_beukersPoly_zero hsub_lt
    have hcomm1 : ∫ t in (0 : ℝ)..1, u' t * affineInvKernelDeriv 1 1 m t =
        ∫ t in (0 : ℝ)..1, affineInvKernelDeriv 1 1 m t * u' t :=
      intervalIntegral.integral_congr fun t _ => mul_comm _ _
    have hcomm2 : ∫ t in (0 : ℝ)..1, affineInvKernelDeriv 1 1 (m + 1) t * u t =
        ∫ t in (0 : ℝ)..1, u t * affineInvKernelDeriv 1 1 (m + 1) t :=
      intervalIntegral.integral_congr fun t _ => mul_comm _ _
    rw [hcomm1, hibp, hu1, hu0, mul_zero, mul_zero, sub_zero, zero_sub, hcomm2, pow_succ]
    ring

/-- The Rukhadze–Hata integral `I_n = ∫_0^1 x^(5n) (1 - x)^(5n) / (1 + x)^(4n + 1) dx`. -/
noncomputable def rhInt (n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x ^ (5 * n) * (1 - x) ^ (5 * n) / (1 + x) ^ (4 * n + 1)

/-- **Integration by parts identity.** `∫_0^1 P_n(x) / (1 + x) dx = I_n`. -/
theorem integral_rhPoly_div_one_add (n : ℕ) :
    ∫ x in (0 : ℝ)..1, rhPoly n x / (1 + x) = rhInt n := by
  have hibp := ibp_beukersPoly_one_add_step (5 * n) (4 * n) (by omega) (4 * n) le_rfl
  simp only [Nat.sub_self, iteratedDeriv_zero] at hibp
  have hfac_ne : ((4 * n).factorial : ℝ) ≠ 0 := by positivity
  have hlhs : ∫ t in (0 : ℝ)..1,
        iteratedDeriv (4 * n) (beukersPoly (5 * n)) t * affineInvKernelDeriv 1 1 0 t =
      ((4 * n).factorial : ℝ) * ∫ t in (0 : ℝ)..1, rhPoly n t / (1 + t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [affineInvKernelDeriv]
    rw [← factorial_mul_rhPoly]
    simp only [Nat.factorial_zero, pow_zero, zero_add, pow_one, Nat.cast_one, mul_one, one_mul]
    ring
  have hrhs : (-1 : ℝ) ^ (4 * n) *
        ∫ t in (0 : ℝ)..1, beukersPoly (5 * n) t * affineInvKernelDeriv 1 1 (4 * n) t =
      ((4 * n).factorial : ℝ) * rhInt n := by
    unfold rhInt
    rw [← intervalIntegral.integral_const_mul ((-1 : ℝ) ^ (4 * n)),
      ← intervalIntegral.integral_const_mul ((4 * n).factorial : ℝ)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [beukersPoly, affineInvKernelDeriv, one_pow, mul_one, one_mul]
    have hsign : (-1 : ℝ) ^ (4 * n) * (-1 : ℝ) ^ (4 * n) = 1 := by
      rw [← mul_pow]; norm_num
    calc (-1 : ℝ) ^ (4 * n) * (t ^ (5 * n) * (1 - t) ^ (5 * n) *
            ((-1 : ℝ) ^ (4 * n) * ((4 * n).factorial : ℝ) / (1 + t) ^ (4 * n + 1)))
        = ((-1 : ℝ) ^ (4 * n) * (-1 : ℝ) ^ (4 * n)) * (((4 * n).factorial : ℝ) *
            (t ^ (5 * n) * (1 - t) ^ (5 * n) / (1 + t) ^ (4 * n + 1))) := by ring
      _ = ((4 * n).factorial : ℝ) *
            (t ^ (5 * n) * (1 - t) ^ (5 * n) / (1 + t) ^ (4 * n + 1)) := by
            rw [hsign, one_mul]
  rw [hlhs, hrhs] at hibp
  exact mul_left_cancel₀ hfac_ne hibp

/-! ## Section 3: The exact window-sieved linear form in `log 2` -/

/-- Expansion of `∫_0^1 P_n(x) / (1 + x) dx` into monomial integrals. -/
theorem integral_rhPoly_div_eq_sum (n : ℕ) :
    ∫ x in (0 : ℝ)..1, rhPoly n x / (1 + x) =
      ∑ k ∈ Finset.range (5 * n + 1),
        (-1 : ℝ) ^ k * (rhCoeff n k : ℝ) * ∫ x in (0 : ℝ)..1, x ^ (n + k) / (1 + x) := by
  have hexpand : (fun x : ℝ => rhPoly n x / (1 + x)) = (fun x : ℝ =>
      ∑ k ∈ Finset.range (5 * n + 1),
        (-1 : ℝ) ^ k * (rhCoeff n k : ℝ) * (x ^ (n + k) / (1 + x))) := by
    funext x
    rw [rhPoly, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hexpand, intervalIntegral_finset_sum _ fun k _ =>
    ((continuousOn_pow_div_one_add (n + k)).const_mul _).intervalIntegrable]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact intervalIntegral.integral_const_mul _ _

/-- `S_n = ∑_k C(5n, k) C(5n + k, 4n) = (-1)^n P_n(-1)`. -/
def rhSum (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (5 * n + 1), rhCoeff n k

/-- **Cleared linear form.** With `L = lcm(1, …, 6n)` and `Z_j = L ∑_{m<j} (-1)^m / (m + 1)`,
`L S_n log 2 - ∑_k c_k Z_{n+k} = (-1)^n L I_n`. -/
theorem lcm_linear_form (n : ℕ) :
    (lcmUpto (6 * n) : ℝ) * (rhSum n : ℝ) * Real.log 2 -
        ∑ k ∈ Finset.range (5 * n + 1),
          (rhCoeff n k : ℝ) * (clearedLogTwoMonomialRatPart (6 * n) (n + k) : ℝ) =
      (-1 : ℝ) ^ n * ((lcmUpto (6 * n) : ℝ) * rhInt n) := by
  have hL : (lcmUpto (6 * n) : ℝ) * (rhSum n : ℝ) * Real.log 2 -
        ∑ k ∈ Finset.range (5 * n + 1),
          (rhCoeff n k : ℝ) * (clearedLogTwoMonomialRatPart (6 * n) (n + k) : ℝ) =
      ∑ k ∈ Finset.range (5 * n + 1),
        ((lcmUpto (6 * n) : ℝ) * (rhCoeff n k : ℝ) * Real.log 2 -
          (rhCoeff n k : ℝ) * (clearedLogTwoMonomialRatPart (6 * n) (n + k) : ℝ)) := by
    unfold rhSum
    rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  rw [hL, ← integral_rhPoly_div_one_add, integral_rhPoly_div_eq_sum, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : n + k ≤ 6 * n := by
    have := Finset.mem_range.mp hk
    omega
  have hclear := lcmUpto_mul_monomial_log2_integral hkn
  have hsign : (-1 : ℝ) ^ n * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ (n + k)) = 1 := by
    rw [← pow_add, ← pow_add]
    exact Even.neg_one_pow ⟨n + k, by ring⟩
  calc (lcmUpto (6 * n) : ℝ) * (rhCoeff n k : ℝ) * Real.log 2 -
        (rhCoeff n k : ℝ) * (clearedLogTwoMonomialRatPart (6 * n) (n + k) : ℝ)
      = ((-1 : ℝ) ^ n * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ (n + k))) *
          ((rhCoeff n k : ℝ) * ((lcmUpto (6 * n) : ℝ) * Real.log 2 -
            (clearedLogTwoMonomialRatPart (6 * n) (n + k) : ℝ))) := by
        rw [hsign]; ring
    _ = (-1 : ℝ) ^ n * ((lcmUpto (6 * n) : ℝ) *
          ((-1 : ℝ) ^ k * (rhCoeff n k : ℝ) * ∫ x in (0 : ℝ)..1, x ^ (n + k) / (1 + x))) := by
        have h := hclear
        rw [show (lcmUpto (6 * n) : ℝ) *
            ((-1 : ℝ) ^ k * (rhCoeff n k : ℝ) * ∫ x in (0 : ℝ)..1, x ^ (n + k) / (1 + x)) =
            (-1 : ℝ) ^ k * (rhCoeff n k : ℝ) *
              ((lcmUpto (6 * n) : ℝ) * ∫ x in (0 : ℝ)..1, x ^ (n + k) / (1 + x)) by ring, h]
        ring

/-- The window-sieved scale `A_n = lcm(1, …, 6n) / W_n` (an exact quotient). -/
noncomputable def rhScale (n : ℕ) : ℕ :=
  lcmUpto (6 * n) / winProd n

/-- The integer denominator `Q_n = A_n * S_n`. -/
noncomputable def rhDenom (n : ℕ) : ℕ :=
  rhScale n * rhSum n

/-- The integer numerator `P_n = ∑_k (c_k / W_n) * Z_{n+k}`. -/
noncomputable def rhNumer (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (5 * n + 1),
    ((rhCoeff n k / winProd n : ℕ) : ℤ) * clearedLogTwoMonomialRatPart (6 * n) (n + k)

theorem rhScale_pos (n : ℕ) : 0 < rhScale n := by
  have hL : 0 < lcmUpto (6 * n) := PiTower.HolonomyCauchyAndVandermonde.lcmUpto_pos _
  exact Nat.div_pos (Nat.le_of_dvd hL (winProd_dvd_lcmUpto n)) (winProd_pos n)

/-- **Exact window-sieved linear form.** `Q_n log 2 - P_n = (-1)^n A_n I_n`. -/
theorem rh_linear_form_eq (n : ℕ) :
    (rhDenom n : ℝ) * Real.log 2 - (rhNumer n : ℝ) = (-1 : ℝ) ^ n * ((rhScale n : ℝ) * rhInt n) := by
  have hW : (winProd n : ℝ) ≠ 0 := by exact_mod_cast (winProd_pos n).ne'
  have hA : (rhScale n : ℝ) * (winProd n : ℝ) = (lcmUpto (6 * n) : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel (winProd_dvd_lcmUpto n)
  have hC : ∀ k, ((rhCoeff n k / winProd n : ℕ) : ℝ) * (winProd n : ℝ) = (rhCoeff n k : ℝ) :=
    fun k => by exact_mod_cast Nat.div_mul_cancel (winProd_dvd_rhCoeff n k)
  refine mul_left_cancel₀ hW ?_
  have h1 : (winProd n : ℝ) * ((rhDenom n : ℝ) * Real.log 2 - (rhNumer n : ℝ)) =
      (lcmUpto (6 * n) : ℝ) * (rhSum n : ℝ) * Real.log 2 -
        ∑ k ∈ Finset.range (5 * n + 1),
          (rhCoeff n k : ℝ) * (clearedLogTwoMonomialRatPart (6 * n) (n + k) : ℝ) := by
    unfold rhDenom rhNumer
    rw [Nat.cast_mul, Int.cast_sum, mul_sub, Finset.mul_sum]
    have e1 : (winProd n : ℝ) * ((rhScale n : ℝ) * (rhSum n : ℝ) * Real.log 2) =
        (lcmUpto (6 * n) : ℝ) * (rhSum n : ℝ) * Real.log 2 := by
      rw [← hA]; ring
    have e2 : ∀ k ∈ Finset.range (5 * n + 1), (winProd n : ℝ) *
        ((((rhCoeff n k / winProd n : ℕ) : ℤ) * clearedLogTwoMonomialRatPart (6 * n) (n + k) :
          ℤ) : ℝ) = (rhCoeff n k : ℝ) * (clearedLogTwoMonomialRatPart (6 * n) (n + k) : ℝ) := by
      intro k _
      rw [Int.cast_mul, Int.cast_natCast, ← hC k]
      ring
    rw [e1, Finset.sum_congr rfl e2]
  rw [h1, lcm_linear_form, ← hA]
  ring

/-! ## Section 4: Analytic and combinatorial bounds -/

/-- Kernel `x^5 (1 - x)^5 / (1 + x)^4`, maximal at `x₀ = (√201 - 9) / 12 ≈ 0.4314539`. -/
noncomputable def rhKer (x : ℝ) : ℝ := x ^ 5 * (1 - x) ^ 5 / (1 + x) ^ 4

/-- Upper constant `M = 4231 / 20000000 > max_{[0,1]} rhKer ≈ 2.1153925e-4`. -/
noncomputable def rhKerUpper : ℝ := 4231 / 20000000

/-- **Polynomial certificate.** `x^5 (1 - x)^5 ≤ M (1 + x)^4` on `[0, 1]`, via
`M (1 + x)^4 - x^5 (1 - x)^5 = (x - 8629/20000)^2 G(x) + R(x)` with `G` in nonnegative Bernstein
form and `R` linear and positive on `[0, 1]`. -/
theorem rhKer_num_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ^ 5 * (1 - x) ^ 5 ≤ rhKerUpper * (1 + x) ^ 4 := by
  set y : ℝ := 1 - x with hy
  have hy0 : 0 ≤ y := by rw [hy]; linarith
  have hG : 0 ≤
      (29086201635543541943505529369449 / 25600000000000000000000000000000000 : ℝ) * x ^ 0 * y ^ 8 +
      (60486809731334867669086589549449 / 3200000000000000000000000000000000 : ℝ) * x ^ 1 * y ^ 7 +
      (938905743903681038880878248106143 / 6400000000000000000000000000000000 : ℝ) * x ^ 2 * y ^ 6 +
      (2281307990250363154090355069366143 / 3200000000000000000000000000000000 : ℝ) * x ^ 3 * y ^ 5 +
      (6319296531626248364206036590626143 / 2560000000000000000000000000000000 : ℝ) * x ^ 4 * y ^ 4 +
      (3964687933018905094121922811886143 / 3200000000000000000000000000000000 : ℝ) * x ^ 5 * y ^ 3 +
      (2839358635439012248732013733146143 / 6400000000000000000000000000000000 : ℝ) * x ^ 6 * y ^ 2 +
      (318913308488965601847187050629449 / 3200000000000000000000000000000000 : ℝ) * x ^ 7 * y ^ 1 +
      (268059296647749407372972810809449 / 25600000000000000000000000000000000 : ℝ) * x ^ 8 * y ^ 0 := by
    positivity
  have hR : 0 ≤ (523868163815027018136001635871092191 /
      10240000000000000000000000000000000000000000 : ℝ) -
      (713457151584291531367710292731 / 51200000000000000000000000000000000000 : ℝ) * x := by
    nlinarith
  have hsq : 0 ≤ (x - 8629 / 20000) ^ 2 := sq_nonneg _
  have key : rhKerUpper * (1 + x) ^ 4 - x ^ 5 * y ^ 5 =
      (x - 8629 / 20000) ^ 2 * (
      (29086201635543541943505529369449 / 25600000000000000000000000000000000 : ℝ) * x ^ 0 * y ^ 8 +
      (60486809731334867669086589549449 / 3200000000000000000000000000000000 : ℝ) * x ^ 1 * y ^ 7 +
      (938905743903681038880878248106143 / 6400000000000000000000000000000000 : ℝ) * x ^ 2 * y ^ 6 +
      (2281307990250363154090355069366143 / 3200000000000000000000000000000000 : ℝ) * x ^ 3 * y ^ 5 +
      (6319296531626248364206036590626143 / 2560000000000000000000000000000000 : ℝ) * x ^ 4 * y ^ 4 +
      (3964687933018905094121922811886143 / 3200000000000000000000000000000000 : ℝ) * x ^ 5 * y ^ 3 +
      (2839358635439012248732013733146143 / 6400000000000000000000000000000000 : ℝ) * x ^ 6 * y ^ 2 +
      (318913308488965601847187050629449 / 3200000000000000000000000000000000 : ℝ) * x ^ 7 * y ^ 1 +
      (268059296647749407372972810809449 / 25600000000000000000000000000000000 : ℝ) * x ^ 8 * y ^ 0) +
      ((523868163815027018136001635871092191 /
        10240000000000000000000000000000000000000000 : ℝ) -
      (713457151584291531367710292731 / 51200000000000000000000000000000000000 : ℝ) * x) := by
    rw [hy, rhKerUpper]
    ring
  nlinarith [mul_nonneg hsq hG]

theorem rhKerUpper_pos : 0 < rhKerUpper := by
  unfold rhKerUpper; norm_num

/-- The integrand of `rhInt` is continuous on `[0, 1]`. -/
theorem continuousOn_rhIntegrand (n : ℕ) :
    ContinuousOn (fun x : ℝ => x ^ (5 * n) * (1 - x) ^ (5 * n) / (1 + x) ^ (4 * n + 1))
      (Set.uIcc 0 1) := by
  have hnum : Continuous (fun x : ℝ => x ^ (5 * n) * (1 - x) ^ (5 * n)) := by fun_prop
  have hden : Continuous (fun x : ℝ => (1 + x) ^ (4 * n + 1)) := by fun_prop
  refine hnum.continuousOn.div hden.continuousOn fun x hx => ?_
  have h0 : (0 : ℝ) ≤ x := by
    rcases Set.mem_uIcc.mp hx with h | h
    · exact h.1
    · linarith [h.1, h.2]
  exact pow_ne_zero _ (by linarith)

theorem intervalIntegrable_rhIntegrand (n : ℕ) :
    IntervalIntegrable (fun x : ℝ => x ^ (5 * n) * (1 - x) ^ (5 * n) / (1 + x) ^ (4 * n + 1))
      volume 0 1 :=
  (continuousOn_rhIntegrand n).intervalIntegrable

/-- Factorization of the integrand: `x^(5n) (1-x)^(5n) / (1+x)^(4n+1) = rhKer(x)^n / (1+x)`. -/
theorem rhIntegrand_eq {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ (5 * n) * (1 - x) ^ (5 * n) / (1 + x) ^ (4 * n + 1) = rhKer x ^ n / (1 + x) := by
  have h1 : (1 + x) ≠ 0 := by linarith
  unfold rhKer
  rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, pow_succ]
  rw [mul_comm 5 n, mul_comm 4 n]
  field_simp

/-- **Upper bound.** `I_n ≤ log 2 * M^n`. -/
theorem rhInt_le (n : ℕ) : rhInt n ≤ Real.log 2 * rhKerUpper ^ n := by
  unfold rhInt
  rw [mul_comm (Real.log 2), ← integral_one_div_one_add, ← intervalIntegral.integral_const_mul]
  have hint0 : IntervalIntegrable (fun x : ℝ => rhKerUpper ^ n * (1 / (1 + x))) volume 0 1 := by
    have h0 : IntervalIntegrable (fun x : ℝ => 1 / (1 + x)) volume 0 1 := by
      simpa using intervalIntegrable_logTwoIntegrand 0
    exact h0.const_mul _
  refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    (intervalIntegrable_rhIntegrand n) hint0 fun x hx => ?_
  have hx0 := hx.1
  have hx1 := hx.2
  have hpos : 0 < 1 + x := by linarith
  rw [rhIntegrand_eq hx0]
  have hk0 : 0 ≤ rhKer x := by
    unfold rhKer
    have : 0 ≤ 1 - x := by linarith
    positivity
  have hk : rhKer x ≤ rhKerUpper := by
    unfold rhKer
    rw [div_le_iff₀ (by positivity)]
    exact rhKer_num_le hx0 hx1
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk0 hk n) (by positivity)

/-- Lower constant `m = u^5 (1 - v)^5 / (1 + v)^4` on `[u, v] = [0.4314, 0.4315]`. -/
noncomputable def rhKerLower : ℝ :=
  (4314 / 10000 : ℝ) ^ 5 * (5685 / 10000 : ℝ) ^ 5 / (14315 / 10000 : ℝ) ^ 4

theorem rhKerLower_pos : 0 < rhKerLower := by
  unfold rhKerLower; positivity

theorem rhKerLower_le_upper : rhKerLower ≤ rhKerUpper := by
  unfold rhKerLower rhKerUpper; norm_num

/-- **Lower bound.** `I_n ≥ m^n / 20000` (restriction to `[0.4314, 0.4315]`). -/
theorem rhInt_ge (n : ℕ) : (1 / 20000 : ℝ) * rhKerLower ^ n ≤ rhInt n := by
  unfold rhInt
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  let midIoc : Set ℝ := Set.Ioc (4314 / 10000 : ℝ) (4315 / 10000)
  have hsub : midIoc ⊆ Set.Ioc (0 : ℝ) 1 := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hint_on : IntegrableOn
      (fun x : ℝ => x ^ (5 * n) * (1 - x) ^ (5 * n) / (1 + x) ^ (4 * n + 1))
      (Set.Ioc (0 : ℝ) 1) :=
    (intervalIntegrable_rhIntegrand n).1
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)]
      (fun x : ℝ => x ^ (5 * n) * (1 - x) ^ (5 * n) / (1 + x) ^ (4 * n + 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have h0 : 0 ≤ x := hx.1.le
    have h1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    have h2 : 0 < 1 + x := by linarith [hx.1]
    positivity
  have hmono1 : ∫ x in midIoc, x ^ (5 * n) * (1 - x) ^ (5 * n) / (1 + x) ^ (4 * n + 1) ≤
      ∫ x in Set.Ioc (0 : ℝ) 1, x ^ (5 * n) * (1 - x) ^ (5 * n) / (1 + x) ^ (4 * n + 1) :=
    setIntegral_mono_set hint_on hnonneg (Eventually.of_forall hsub)
  have hconst_int : IntegrableOn (fun _ : ℝ => (1 / 2 : ℝ) * rhKerLower ^ n) midIoc := by
    refine integrableOn_const ?_
    simp only [midIoc, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have hmono2 : ∫ _x in midIoc, (1 / 2 : ℝ) * rhKerLower ^ n ≤
      ∫ x in midIoc, x ^ (5 * n) * (1 - x) ^ (5 * n) / (1 + x) ^ (4 * n + 1) := by
    refine setIntegral_mono_on hconst_int (hint_on.mono_set hsub) measurableSet_Ioc
      fun x hx => ?_
    rcases hx with ⟨hx0, hx1⟩
    have hxpos : 0 ≤ x := by linarith
    rw [rhIntegrand_eq hxpos]
    have hpos : 0 < 1 + x := by linarith
    have hk : rhKerLower ≤ rhKer x := by
      unfold rhKerLower rhKer
      have ha : (4314 / 10000 : ℝ) ^ 5 ≤ x ^ 5 := pow_le_pow_left₀ (by norm_num) hx0.le 5
      have hb : (5685 / 10000 : ℝ) ^ 5 ≤ (1 - x) ^ 5 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 5
      have hc : (1 + x) ^ 4 ≤ (14315 / 10000 : ℝ) ^ 4 := pow_le_pow_left₀ hpos.le (by linarith) 4
      have hnum : (4314 / 10000 : ℝ) ^ 5 * (5685 / 10000 : ℝ) ^ 5 ≤ x ^ 5 * (1 - x) ^ 5 :=
        mul_le_mul ha hb (by positivity) (by positivity)
      calc (4314 / 10000 : ℝ) ^ 5 * (5685 / 10000 : ℝ) ^ 5 / (14315 / 10000 : ℝ) ^ 4
          ≤ x ^ 5 * (1 - x) ^ 5 / (14315 / 10000 : ℝ) ^ 4 :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ x ^ 5 * (1 - x) ^ 5 / (1 + x) ^ 4 := by
            have h1x : 0 ≤ 1 - x := by linarith
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) hc
    have hpow : rhKerLower ^ n ≤ rhKer x ^ n := pow_le_pow_left₀ rhKerLower_pos.le hk n
    have hinv : (1 / 2 : ℝ) ≤ 1 / (1 + x) := by
      rw [div_le_div_iff₀ (by norm_num) hpos]; linarith
    calc (1 / 2 : ℝ) * rhKerLower ^ n = rhKerLower ^ n * (1 / 2) := by ring
      _ ≤ rhKer x ^ n * (1 / (1 + x)) :=
          mul_le_mul hpow hinv (by norm_num) (pow_nonneg (le_trans rhKerLower_pos.le hk) n)
      _ = rhKer x ^ n / (1 + x) := by ring
  have hconst_eval : ∫ _x in midIoc, (1 / 2 : ℝ) * rhKerLower ^ n =
      (1 / 20000 : ℝ) * rhKerLower ^ n := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def]
    simp only [midIoc, Real.volume_Ioc]
    norm_num
    ring
  linarith

theorem rhInt_pos (n : ℕ) : 0 < rhInt n :=
  lt_of_lt_of_le (by have := rhKerLower_pos; positivity) (rhInt_ge n)

/-- `C(N, K) * w^K ≤ (1 + w)^N` for `w ≥ 0`. -/
theorem choose_mul_pow_le (N K : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    (N.choose K : ℝ) * w ^ K ≤ (1 + w) ^ N := by
  rcases le_or_gt K N with hKN | hKN
  · have hpow := add_pow w (1 : ℝ) N
    rw [add_comm] at hpow
    have hmem : K ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    have hsingle : w ^ K * (1 : ℝ) ^ (N - K) * (N.choose K : ℝ) ≤
        ∑ m ∈ Finset.range (N + 1), w ^ m * (1 : ℝ) ^ (N - m) * (N.choose m : ℝ) :=
      Finset.single_le_sum (f := fun m => w ^ m * (1 : ℝ) ^ (N - m) * (N.choose m : ℝ))
        (fun m _ => by positivity) hmem
    rw [← hpow, one_pow, mul_one] at hsingle
    linarith
  · rw [Nat.choose_eq_zero_of_lt hKN, Nat.cast_zero, zero_mul]
    positivity

/-- **Saddle-point growth bound, any weight.** `S_n ≤ ((1 + w)^5 (2 + w)^5 / w^4)^n` for `w > 0`. -/
theorem rhSum_le_base (n : ℕ) {w : ℝ} (hw0 : 0 < w) :
    (rhSum n : ℝ) ≤ ((1 + w) ^ 5 * (2 + w) ^ 5 / w ^ 4) ^ n := by
  have hterm : ∀ k : ℕ, (rhCoeff n k : ℝ) ≤
      ((1 + w) ^ (5 * n) / w ^ (4 * n)) * ((5 * n).choose k : ℝ) * (1 + w) ^ k := by
    intro k
    have h := choose_mul_pow_le (5 * n + k) (4 * n) hw0.le
    have h' : ((5 * n + k).choose (4 * n) : ℝ) ≤ (1 + w) ^ (5 * n + k) / w ^ (4 * n) := by
      rw [le_div_iff₀ (pow_pos hw0 _)]; exact h
    unfold rhCoeff
    rw [Nat.cast_mul]
    calc ((5 * n).choose k : ℝ) * ((5 * n + k).choose (4 * n) : ℝ)
        ≤ ((5 * n).choose k : ℝ) * ((1 + w) ^ (5 * n + k) / w ^ (4 * n)) :=
          mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg _)
      _ = ((1 + w) ^ (5 * n) / w ^ (4 * n)) * ((5 * n).choose k : ℝ) * (1 + w) ^ k := by
          rw [pow_add]; ring
  have hbinom : ∑ k ∈ Finset.range (5 * n + 1), ((5 * n).choose k : ℝ) * (1 + w) ^ k =
      (2 + w) ^ (5 * n) := by
    have := add_pow (1 + w) (1 : ℝ) (5 * n)
    rw [show (1 + w) + 1 = 2 + w by ring] at this
    rw [this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one, mul_comm]
  unfold rhSum
  rw [Nat.cast_sum]
  calc ∑ k ∈ Finset.range (5 * n + 1), (rhCoeff n k : ℝ)
      ≤ ∑ k ∈ Finset.range (5 * n + 1),
          ((1 + w) ^ (5 * n) / w ^ (4 * n)) * ((5 * n).choose k : ℝ) * (1 + w) ^ k :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = ((1 + w) ^ (5 * n) / w ^ (4 * n)) * (2 + w) ^ (5 * n) := by
        rw [← hbinom, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
    _ = ((1 + w) ^ 5 * (2 + w) ^ 5 / w ^ 4) ^ n := by
        rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
        ring

/-- **Saddle-point growth bound.** `S_n ≤ 7731^n` (weight `w = 14/15`; exact base
`(29/15)^5 (44/15)^5 / (14/15)^4 ≈ 7730.25`). -/
theorem rhSum_le (n : ℕ) : (rhSum n : ℝ) ≤ (7731 : ℝ) ^ n := by
  refine (rhSum_le_base n (w := 14 / 15) (by norm_num)).trans ?_
  exact pow_le_pow_left₀ (by positivity) (by norm_num) n

theorem one_le_rhSum (n : ℕ) : 1 ≤ rhSum n := by
  unfold rhSum
  have h0 : 0 ∈ Finset.range (5 * n + 1) := Finset.mem_range.mpr (by omega)
  have hle : rhCoeff n 0 ≤ ∑ k ∈ Finset.range (5 * n + 1), rhCoeff n k :=
    Finset.single_le_sum (fun k _ => Nat.zero_le _) h0
  have hpos : 1 ≤ rhCoeff n 0 := by
    unfold rhCoeff
    simp only [Nat.choose_zero_right, one_mul, add_zero]
    exact Nat.choose_pos (by omega)
  omega

/-! ## Section 5: A determinant-free two-case measure engine -/

/-- **Two-case measure engine (no determinant condition).** Let `Q_n ≥ 1`, `P_n ∈ ℤ` with
`Q_n ≤ C₁ e^{σ n}`, `|Q_n θ - P_n| ≤ C₂ e^{-τ n}` and the *lower* bound
`|Q_n θ - P_n| / Q_n ≥ c₃ e^{-κ n}`. Then `|θ - a / b| ≥ c b^{-max(1 + σ/τ, κ/τ)}` for all
`b ≥ 1`. (Case `a Q_n ≠ b P_n`: the classical estimate; case `a Q_n = b P_n`: the lower bound.) -/
theorem lower_bound_engine (θ : ℝ) (Q : ℕ → ℕ) (P : ℕ → ℤ) (σ τ κ C₁ C₂ c₃ : ℝ)
    (hτ : 0 < τ) (hσ : 0 ≤ σ) (hκ : 0 ≤ κ) (hC₁ : 0 < C₁) (hC₂ : 1 ≤ C₂) (hc₃ : 0 < c₃)
    (hQ1 : ∀ n : ℕ, 1 ≤ Q n)
    (hQ : ∀ n : ℕ, (Q n : ℝ) ≤ C₁ * Real.exp (σ * n))
    (hL : ∀ n : ℕ, |(Q n : ℝ) * θ - P n| ≤ C₂ * Real.exp (-τ * n))
    (hLow : ∀ n : ℕ, c₃ * Real.exp (-κ * n) ≤ |(Q n : ℝ) * θ - P n| / Q n) :
    ∃ c : ℝ, 0 < c ∧ ∀ (a : ℤ) (b : ℕ), 0 < b →
      c * (b : ℝ) ^ (-max (1 + σ / τ) (κ / τ)) ≤ |θ - a / b| := by
  have hC₂pos : 0 < C₂ := by linarith
  set D : ℝ := 2 * C₂ * Real.exp τ with hD
  have hDpos : 0 < D := by positivity
  set c₁ : ℝ := 1 / (2 * C₁ * D ^ (σ / τ)) with hc₁def
  set c₂ : ℝ := c₃ / D ^ (κ / τ) with hc₂def
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun a b hb => ?_⟩
  set μ := max (1 + σ / τ) (κ / τ) with hμ
  have hB1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hB0 : (0 : ℝ) < b := by linarith
  set B : ℝ := (b : ℝ) with hBdef
  have hlog0 : 0 ≤ Real.log (2 * B * C₂) := Real.log_nonneg (by nlinarith)
  set n : ℕ := ⌊Real.log (2 * B * C₂) / τ⌋₊ + 1 with hn
  have hn_gt : Real.log (2 * B * C₂) / τ < n := by
    rw [hn]; push_cast; exact Nat.lt_floor_add_one _
  have hn_le : (n : ℝ) ≤ Real.log (2 * B * C₂) / τ + 1 := by
    rw [hn]; push_cast; linarith [Nat.floor_le (div_nonneg hlog0 hτ.le)]
  set X : ℝ := Real.exp (τ * n) with hX
  have hXpos : 0 < X := Real.exp_pos _
  have hX_gt : 2 * B * C₂ < X := by
    have h : Real.log (2 * B * C₂) < τ * n := by
      rw [div_lt_iff₀ hτ] at hn_gt; linarith
    calc 2 * B * C₂ = Real.exp (Real.log (2 * B * C₂)) := (Real.exp_log (by positivity)).symm
      _ < X := Real.exp_lt_exp.mpr h
  have hX_le : X ≤ B * D := by
    have h : τ * n ≤ Real.log (2 * B * C₂) + τ := by
      have h' := mul_le_mul_of_nonneg_left hn_le hτ.le
      rw [mul_add, mul_div_cancel₀ _ hτ.ne', mul_one] at h'
      linarith
    calc X ≤ Real.exp (Real.log (2 * B * C₂) + τ) := Real.exp_le_exp.mpr h
      _ = B * D := by rw [Real.exp_add, Real.exp_log (by positivity), hD]; ring
  have hLn : |(Q n : ℝ) * θ - P n| < 1 / (2 * B) := by
    have h2 : C₂ * Real.exp (-τ * n) = C₂ / X := by
      rw [neg_mul, Real.exp_neg, hX, div_eq_mul_inv]
    calc |(Q n : ℝ) * θ - P n| ≤ C₂ / X := h2 ▸ hL n
      _ < C₂ / (2 * B * C₂) := div_lt_div_of_pos_left hC₂pos (by positivity) hX_gt
      _ = 1 / (2 * B) := by field_simp
  have hXrpow : ∀ s : ℝ, X ^ (s / τ) = Real.exp (s * n) := by
    intro s
    rw [Real.rpow_def_of_pos hXpos, hX, Real.log_exp]
    congr 1
    field_simp
  have hQpos : (0 : ℝ) < Q n := by
    have h := hQ1 n
    exact_mod_cast (show 0 < Q n by omega)
  have hQn : (Q n : ℝ) ≤ C₁ * (B ^ (σ / τ) * D ^ (σ / τ)) := by
    calc (Q n : ℝ) ≤ C₁ * Real.exp (σ * n) := hQ n
      _ = C₁ * X ^ (σ / τ) := by rw [hXrpow]
      _ ≤ C₁ * (B * D) ^ (σ / τ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hXpos.le hX_le (div_nonneg hσ hτ.le)) hC₁.le
      _ = C₁ * (B ^ (σ / τ) * D ^ (σ / τ)) := by rw [Real.mul_rpow hB0.le hDpos.le]
  have hμ1 : B ^ (-μ) ≤ B ^ (-(1 + σ / τ)) :=
    Real.rpow_le_rpow_of_exponent_le hB1 (neg_le_neg (le_max_left _ _))
  have hμ2 : B ^ (-μ) ≤ B ^ (-(κ / τ)) :=
    Real.rpow_le_rpow_of_exponent_le hB1 (neg_le_neg (le_max_right _ _))
  have hBμ : 0 ≤ B ^ (-μ) := Real.rpow_nonneg hB0.le _
  by_cases hcase : (a : ℤ) * (Q n : ℤ) = (b : ℤ) * P n
  · -- Case `a / b = P_n / Q_n`: use the lower bound on the linear form.
    have hcaseR : (a : ℝ) * (Q n : ℝ) = (P n : ℝ) * B := by
      have h := congrArg (fun z : ℤ => (z : ℝ)) hcase
      push_cast at h
      rw [h, hBdef]; ring
    have hratio : (a : ℝ) / B = (P n : ℝ) / (Q n : ℝ) := by
      rw [div_eq_div_iff hB0.ne' hQpos.ne']; exact hcaseR
    have hdist : |θ - a / B| = |(Q n : ℝ) * θ - P n| / Q n := by
      rw [hratio, show θ - (P n : ℝ) / (Q n : ℝ) = ((Q n : ℝ) * θ - P n) / Q n by
        field_simp, abs_div, abs_of_pos hQpos]
    have hκs : 0 ≤ κ / τ := div_nonneg hκ hτ.le
    have hXs : X ^ (κ / τ) ≤ (B * D) ^ (κ / τ) := Real.rpow_le_rpow hXpos.le hX_le hκs
    have hXs0 : 0 < X ^ (κ / τ) := Real.rpow_pos_of_pos hXpos _
    calc min c₁ c₂ * B ^ (-μ) ≤ c₂ * B ^ (-(κ / τ)) :=
          mul_le_mul (min_le_right _ _) hμ2 hBμ hc₂.le
      _ = c₃ / (B * D) ^ (κ / τ) := by
          rw [Real.rpow_neg hB0.le, Real.mul_rpow hB0.le hDpos.le, hc₂def]
          field_simp
      _ ≤ c₃ / X ^ (κ / τ) := div_le_div_of_nonneg_left hc₃.le hXs0 hXs
      _ = c₃ * Real.exp (-κ * n) := by
          rw [hXrpow, neg_mul, Real.exp_neg, div_eq_mul_inv]
      _ ≤ |(Q n : ℝ) * θ - P n| / Q n := hLow n
      _ = |θ - a / B| := hdist.symm
  · -- Case `a Q_n ≠ b P_n`: the integer `a Q_n - b P_n` has absolute value at least `1`.
    have hz : (a : ℤ) * (Q n : ℤ) - (b : ℤ) * P n ≠ 0 := sub_ne_zero.mpr hcase
    have hone : (1 : ℝ) ≤ |(a : ℝ) * Q n - B * P n| := by
      have h := Int.one_le_abs hz
      have h' : ((1 : ℤ) : ℝ) ≤ ((|(a : ℤ) * (Q n : ℤ) - (b : ℤ) * P n| : ℤ) : ℝ) := by
        exact_mod_cast h
      push_cast at h'
      exact h'
    have hid : (a : ℝ) * Q n - B * P n =
        B * ((Q n : ℝ) * θ - P n) - (Q n : ℝ) * (B * θ - a) := by ring
    have hineq : 1 ≤ B * |(Q n : ℝ) * θ - P n| + (Q n : ℝ) * |B * θ - a| := by
      calc (1 : ℝ) ≤ |(a : ℝ) * Q n - B * P n| := hone
        _ = |B * ((Q n : ℝ) * θ - P n) - (Q n : ℝ) * (B * θ - a)| := by rw [hid]
        _ ≤ |B * ((Q n : ℝ) * θ - P n)| + |(Q n : ℝ) * (B * θ - a)| := abs_sub _ _
        _ = B * |(Q n : ℝ) * θ - P n| + (Q n : ℝ) * |B * θ - a| := by
          rw [abs_mul, abs_mul, abs_of_pos hB0, abs_of_pos hQpos]
    have hBL : B * |(Q n : ℝ) * θ - P n| < 1 / 2 := by
      calc B * |(Q n : ℝ) * θ - P n| < B * (1 / (2 * B)) := mul_lt_mul_of_pos_left hLn hB0
        _ = 1 / 2 := by field_simp
    have hBθ : |B * θ - a| = B * |θ - a / B| := by
      rw [show B * θ - a = B * (θ - a / B) by field_simp, abs_mul, abs_of_pos hB0]
    have hkey : 1 / 2 < (Q n : ℝ) * B * |θ - a / B| := by
      rw [hBθ] at hineq
      nlinarith
    have hdist : 1 / (2 * B * Q n) < |θ - a / B| := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have hden : 2 * B * (Q n : ℝ) ≤ 2 * B * (C₁ * (B ^ (σ / τ) * D ^ (σ / τ))) :=
      mul_le_mul_of_nonneg_left hQn (by positivity)
    calc min c₁ c₂ * B ^ (-μ) ≤ c₁ * B ^ (-(1 + σ / τ)) :=
          mul_le_mul (min_le_left _ _) hμ1 hBμ hc₁.le
      _ = 1 / (2 * B * (C₁ * (B ^ (σ / τ) * D ^ (σ / τ)))) := by
          rw [Real.rpow_neg hB0.le, Real.rpow_add hB0, Real.rpow_one, hc₁def]
          field_simp
      _ ≤ 1 / (2 * B * Q n) := one_div_le_one_div_of_le (by positivity) hden
      _ ≤ |θ - a / B| := hdist.le

/-! ## Section 6: `μ(log 2) < 41/10` -/

/-- **General Rukhadze–Hata measure.** For every `E > 6 - 10309/5544` (the window-sieved `lcm`
exponent `Λ = 22955/5544 ≈ 4.1405`, plus slack) with `τ = -log M - E > 0`, and every
`p > (log 7731 - log m) / τ`, `log 2` is not Liouville with exponent `p`. -/
theorem rh_not_liouvilleWith_of_lt (E p : ℝ) (hE : 6 - 10309 / 5544 < E)
    (hτ : 0 < -Real.log rhKerUpper - E)
    (hp : (Real.log 7731 - Real.log rhKerLower) / (-Real.log rhKerUpper - E) < p) :
    ¬ LiouvilleWith p (Real.log 2) := by
  obtain ⟨C, hC, hA⟩ := exists_lcmUpto_div_primeWindows_le_exp Finset.univ winα winβ 6
    win_bounds win_disjoint (E - (6 - 10309 / 5544)) (by linarith)
  have hexp : ((6 : ℕ) : ℝ) - ∑ i ∈ (Finset.univ : Finset (Fin 10)), (winβ i - winα i) +
      (E - (6 - 10309 / 5544)) = E := by
    rw [win_weight_sum]; push_cast; ring
  have hA' : ∀ n : ℕ, (rhScale n : ℝ) ≤ C * Real.exp (E * n) := by
    intro n
    have h := hA n
    rw [hexp] at h
    exact h
  set τ : ℝ := -Real.log rhKerUpper - E with hτdef
  set σ : ℝ := Real.log 7731 + E with hσdef
  set κ : ℝ := Real.log 7731 - Real.log rhKerLower with hκdef
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2' : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hE0 : 0 ≤ E := by linarith
  have hlogρ : 0 < Real.log 7731 := Real.log_pos (by norm_num)
  have hlogm : Real.log rhKerLower < 0 :=
    Real.log_neg rhKerLower_pos (by unfold rhKerLower; norm_num)
  have hlogmM : Real.log rhKerLower ≤ Real.log rhKerUpper :=
    Real.log_le_log rhKerLower_pos rhKerLower_le_upper
  have hσ0 : 0 ≤ σ := by linarith
  have hκ0 : 0 ≤ κ := by linarith
  have hscale_pos : ∀ n : ℕ, (0 : ℝ) < rhScale n := fun n => by exact_mod_cast rhScale_pos n
  have hsum_pos : ∀ n : ℕ, (0 : ℝ) < rhSum n := fun n => by
    have := one_le_rhSum n; exact_mod_cast (show 0 < rhSum n by omega)
  have hQ1 : ∀ n : ℕ, 1 ≤ rhDenom n := fun n => by
    unfold rhDenom
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (rhScale_pos n).ne'
      (by have := one_le_rhSum n; omega))
  have habs : ∀ n : ℕ, |(rhDenom n : ℝ) * Real.log 2 - (rhNumer n : ℝ)| =
      (rhScale n : ℝ) * rhInt n := by
    intro n
    rw [rh_linear_form_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (mul_pos (hscale_pos n) (rhInt_pos n))]
  have hρn : ∀ n : ℕ, (7731 : ℝ) ^ n = Real.exp (Real.log 7731 * n) := fun n =>
    (PiTower.IrrationalityMeasureCertificate.exp_log_mul 7731 (by norm_num) n).symm
  have hMn : ∀ n : ℕ, rhKerUpper ^ n = Real.exp (Real.log rhKerUpper * n) := fun n =>
    (PiTower.IrrationalityMeasureCertificate.exp_log_mul _ rhKerUpper_pos n).symm
  have hmn : ∀ n : ℕ, rhKerLower ^ n = Real.exp (Real.log rhKerLower * n) := fun n =>
    (PiTower.IrrationalityMeasureCertificate.exp_log_mul _ rhKerLower_pos n).symm
  have hQ : ∀ n : ℕ, (rhDenom n : ℝ) ≤ C * Real.exp (σ * n) := by
    intro n
    unfold rhDenom
    rw [Nat.cast_mul]
    calc (rhScale n : ℝ) * (rhSum n : ℝ) ≤ (C * Real.exp (E * n)) * (7731 : ℝ) ^ n :=
          mul_le_mul (hA' n) (rhSum_le n) (hsum_pos n).le (by positivity)
      _ = C * Real.exp (σ * n) := by
          rw [hρn, mul_assoc, ← Real.exp_add, hσdef]; ring_nf
  have hL : ∀ n : ℕ, |(rhDenom n : ℝ) * Real.log 2 - (rhNumer n : ℝ)| ≤ C * Real.exp (-τ * n) := by
    intro n
    rw [habs]
    calc (rhScale n : ℝ) * rhInt n ≤ (C * Real.exp (E * n)) * (Real.log 2 * rhKerUpper ^ n) :=
          mul_le_mul (hA' n) (rhInt_le n) (rhInt_pos n).le (by positivity)
      _ ≤ (C * Real.exp (E * n)) * (1 * rhKerUpper ^ n) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hlog2'.le (pow_nonneg rhKerUpper_pos.le n))
            (by positivity)
      _ = C * Real.exp (-τ * n) := by
          rw [one_mul, hMn, mul_assoc, ← Real.exp_add, hτdef]; ring_nf
  have hLow : ∀ n : ℕ, (1 / 20000 : ℝ) * Real.exp (-κ * n) ≤
      |(rhDenom n : ℝ) * Real.log 2 - (rhNumer n : ℝ)| / (rhDenom n : ℝ) := by
    intro n
    rw [habs]
    unfold rhDenom
    rw [Nat.cast_mul, mul_div_mul_left _ _ (hscale_pos n).ne']
    rw [le_div_iff₀ (hsum_pos n)]
    calc (1 / 20000 : ℝ) * Real.exp (-κ * n) * (rhSum n : ℝ)
        ≤ (1 / 20000 : ℝ) * Real.exp (-κ * n) * (7731 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left (rhSum_le n) (by positivity)
      _ = (1 / 20000 : ℝ) * rhKerLower ^ n := by
          rw [hρn, hmn, mul_assoc, ← Real.exp_add, hκdef]; ring_nf
      _ ≤ rhInt n := rhInt_ge n
  obtain ⟨c, hc, hlow⟩ := lower_bound_engine (Real.log 2) rhDenom rhNumer σ τ κ C C (1 / 20000)
    hτ hσ0 hκ0 (by linarith) hC (by norm_num) hQ1 hQ hL hLow
  have hmax : max (1 + σ / τ) (κ / τ) < p := by
    refine max_lt ?_ hp
    have h1 : 1 + σ / τ = (Real.log 7731 - Real.log rhKerUpper) / τ := by
      field_simp; rw [hσdef, hτdef]; ring
    rw [h1]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (by linarith) hτ.le) hp
  exact PiTower.RiemannZetaThreeAndDstepMeasure.not_liouvilleWith_of_lower_bound (B₀ := 1) hmax hc
    (fun a b hb _ _ => hlow a b hb)

/-- `(exp 1)^K < (27183 / 10000)^K` for `K ≠ 0`. -/
theorem exp_one_pow_lt (K : ℕ) (hK : K ≠ 0) : Real.exp 1 ^ K < (27183 / 10000 : ℝ) ^ K :=
  pow_lt_pow_left₀ (Real.exp_one_lt_d9.trans (by norm_num)) (Real.exp_pos 1).le hK

set_option maxRecDepth 20000 in
/-- Certified inequality for the `41/10` exponent: `7731^10 * M^41 * e^172 < m^10`. -/
theorem rh_certificate_41_div_10 :
    (7731 : ℝ) ^ 10 * rhKerUpper ^ 41 * Real.exp 172 < rhKerLower ^ 10 := by
  have h : Real.exp 172 = Real.exp 1 ^ 172 := by
    rw [← Real.exp_nat_mul]; norm_num
  have he : Real.exp 172 < (27183 / 10000 : ℝ) ^ 172 := by
    rw [h]; exact exp_one_pow_lt 172 (by norm_num)
  have hrat : (7731 : ℝ) ^ 10 * rhKerUpper ^ 41 * (27183 / 10000 : ℝ) ^ 172 < rhKerLower ^ 10 := by
    unfold rhKerUpper rhKerLower; norm_num
  calc (7731 : ℝ) ^ 10 * rhKerUpper ^ 41 * Real.exp 172
      < (7731 : ℝ) ^ 10 * rhKerUpper ^ 41 * (27183 / 10000 : ℝ) ^ 172 :=
        mul_lt_mul_of_pos_left he (by have := rhKerUpper_pos; positivity)
    _ < rhKerLower ^ 10 := hrat

set_option maxRecDepth 20000 in
/-- Certified inequality for the `81/20` exponent: `7731^20 * M^81 * e^336 < m^20`. -/
theorem rh_certificate_81_div_20 :
    (7731 : ℝ) ^ 20 * rhKerUpper ^ 81 * Real.exp 336 < rhKerLower ^ 20 := by
  have h : Real.exp 336 = Real.exp 1 ^ 336 := by
    rw [← Real.exp_nat_mul]; norm_num
  have he : Real.exp 336 < (27183 / 10000 : ℝ) ^ 336 := by
    rw [h]; exact exp_one_pow_lt 336 (by norm_num)
  have hrat : (7731 : ℝ) ^ 20 * rhKerUpper ^ 81 * (27183 / 10000 : ℝ) ^ 336 < rhKerLower ^ 20 := by
    rw [show (336 : ℕ) = 168 * 2 from rfl, pow_mul]
    unfold rhKerUpper rhKerLower; norm_num
  calc (7731 : ℝ) ^ 20 * rhKerUpper ^ 81 * Real.exp 336
      < (7731 : ℝ) ^ 20 * rhKerUpper ^ 81 * (27183 / 10000 : ℝ) ^ 336 :=
        mul_lt_mul_of_pos_left he (by have := rhKerUpper_pos; positivity)
    _ < rhKerLower ^ 20 := hrat

/-- Turning a certificate `ρ^b M^a e^K < m^b` into the measure `μ < a / b`. -/
theorem rh_not_liouvilleWith_of_certificate (a b : ℕ) (K : ℝ) (hb : 0 < b)
    (hK : 6 - 10309 / 5544 < K / a)
    (hcert : (7731 : ℝ) ^ b * rhKerUpper ^ a * Real.exp K < rhKerLower ^ b) :
    ¬ LiouvilleWith ((a : ℝ) / b) (Real.log 2) := by
  have ha : (0 : ℝ) < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; simp at hK; norm_num at hK
    · exact_mod_cast h
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hlogρ : 0 < Real.log 7731 := Real.log_pos (by norm_num)
  have hlogm : Real.log rhKerLower < 0 :=
    Real.log_neg rhKerLower_pos (by unfold rhKerLower; norm_num)
  have hlog := Real.log_lt_log (by have := rhKerUpper_pos; positivity) hcert
  rw [Real.log_mul (by have := rhKerUpper_pos; positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (by have := rhKerUpper_pos; positivity), Real.log_exp,
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  -- `b log ρ + a log M + K < b log m`
  have hτ : 0 < -Real.log rhKerUpper - K / a := by
    have h1 : (a : ℝ) * (-Real.log rhKerUpper - K / a) =
        -(a * Real.log rhKerUpper) - K := by field_simp
    have h2 : 0 < (a : ℝ) * (-Real.log rhKerUpper - K / a) := by
      rw [h1]; nlinarith
    exact pos_of_mul_pos_right h2 ha.le
  refine rh_not_liouvilleWith_of_lt (K / a) ((a : ℝ) / b) hK hτ ?_
  rw [div_lt_div_iff₀ hτ hbR]
  have h1 : (a : ℝ) * (-Real.log rhKerUpper - K / a) =
      -(a * Real.log rhKerUpper) - K := by field_simp
  nlinarith

/-- **Headline.** `μ(log 2) ≤ 41/10`: `¬ LiouvilleWith (41/10) (log 2)` (Rukhadze–Hata
`(5, 5, 4)` derivative-Legendre forms + ten Lucas prime windows + weak PNT). -/
theorem not_liouvilleWith_41_div_10_log_two : ¬ LiouvilleWith ((41 : ℝ) / 10) (Real.log 2) := by
  have h := rh_not_liouvilleWith_of_certificate 41 10 172 (by norm_num) (by norm_num)
    rh_certificate_41_div_10
  norm_num at h ⊢
  exact h

set_option maxRecDepth 20000 in
/-- **Sharper corollary.** `¬ LiouvilleWith (81/20) (log 2)` (`81/20 = 4.05`). -/
theorem not_liouvilleWith_81_div_20_log_two : ¬ LiouvilleWith ((81 : ℝ) / 20) (Real.log 2) := by
  have h := rh_not_liouvilleWith_of_certificate 81 20 336 (by norm_num) (by norm_num)
    rh_certificate_81_div_20
  norm_num at h ⊢
  exact h

/-! ## Section 7: O3 witnesses -/

/-- `S_1 = ∑_{k ≤ 5} C(5, k) C(5 + k, 4) = 1970`. -/
theorem rhSum_one : rhSum 1 = 1970 := by
  decide

/-- **O3 (sieve is selective).** Not every prime divides every coefficient: `3 ∤ c_{1,0} = 5`
(`p = 3 = 3n` lies in no window), so the window hypothesis in `prime_dvd_rhCoeff` is needed. -/
theorem o3_three_not_dvd_rhCoeff_one_zero : ¬ 3 ∣ rhCoeff 1 0 := by
  decide

/-- **O3(a) (windows are necessary).** Without prime windows (`lcm` exponent `Λ = 6`), the same
`(5, 5, 4)` scheme gives an exponent above `41/10` for *every* admissible pair of constants:
any growth base `ρ'` with `S_n ≤ ρ'^n` and any kernel bound `M' ≥ max rhKer` (both only through
`S_1 = 1970 ≤ ρ'` and `rhKer (8629/20000) ≤ M'`). -/
theorem o3_window_free_exponent_gt (ρ' M' : ℝ)
    (hρ : ∀ n : ℕ, (rhSum n : ℝ) ≤ ρ' ^ n)
    (hM : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → rhKer x ≤ M')
    (hτ : 0 < -Real.log M' - 6) :
    (41 : ℝ) / 10 < (Real.log ρ' - Real.log M') / (-Real.log M' - 6) := by
  have h1 : (1970 : ℝ) ≤ ρ' := by
    have h := hρ 1
    rw [rhSum_one, pow_one] at h
    exact_mod_cast h
  have hk : rhKer (8629 / 20000) ≤ M' := hM _ (by norm_num) (by norm_num)
  have he9 : Real.exp (-9) < rhKer (8629 / 20000) := by
    have h9 : (27182 / 10000 : ℝ) ^ 9 < Real.exp 9 := by
      have h : Real.exp 9 = Real.exp 1 ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h]
      exact pow_lt_pow_left₀ (lt_trans (by norm_num) Real.exp_one_gt_d9) (by norm_num) (by norm_num)
    rw [Real.exp_neg]
    calc (Real.exp 9)⁻¹ < ((27182 / 10000 : ℝ) ^ 9)⁻¹ := inv_strictAnti₀ (by positivity) h9
      _ < rhKer (8629 / 20000) := by unfold rhKer; norm_num
  have hlogM : -9 < Real.log M' := by
    have h := Real.log_lt_log (Real.exp_pos _) (he9.trans_le hk)
    rwa [Real.log_exp] at h
  have hlogρ : 4 < Real.log ρ' := by
    have h4 : Real.exp 4 < 1970 := by
      have h : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h]
      calc Real.exp 1 ^ 4 < (27183 / 10000 : ℝ) ^ 4 := exp_one_pow_lt 4 (by norm_num)
        _ < 1970 := by norm_num
    have h := Real.log_lt_log (Real.exp_pos 4) (h4.trans_le h1)
    rwa [Real.log_exp] at h
  rw [lt_div_iff₀ hτ]
  linarith

/-- **O3(b) (`log 3` analogue diverges).** For `log 3 = ∫_0^1 2 dx / (1 + 2x)`, the same
`(5, 5, 4)` construction has kernel `2^4 x^5 (1 - x)^5 / (1 + 2x)^4` and an extra denominator
`2^(6n)`. At `x = 393/1000` the kernel already exceeds `2^{-6} e^{-3}`, so for every window-sieved
`lcm` exponent `Λ ≥ 3` (ours is `22955/5544 ≈ 4.14`) the linear forms do not tend to zero. -/
theorem o3_log_three_scheme_diverges (Λ : ℝ) (hΛ : 3 ≤ Λ) :
    1 < (2 : ℝ) ^ 6 * Real.exp Λ *
      ((2 : ℝ) ^ 4 * (393 / 1000 : ℝ) ^ 5 * (607 / 1000 : ℝ) ^ 5 / (1 + 2 * (393 / 1000 : ℝ)) ^ 4) := by
  have h3 : (27182 / 10000 : ℝ) ^ 3 < Real.exp Λ := by
    have h : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    calc (27182 / 10000 : ℝ) ^ 3 < Real.exp 1 ^ 3 :=
          pow_lt_pow_left₀ (lt_trans (by norm_num) Real.exp_one_gt_d9) (by norm_num) (by norm_num)
      _ = Real.exp 3 := h.symm
      _ ≤ Real.exp Λ := Real.exp_le_exp.mpr hΛ
  have hpos : (0 : ℝ) < (2 : ℝ) ^ 4 * (393 / 1000 : ℝ) ^ 5 * (607 / 1000 : ℝ) ^ 5 /
      (1 + 2 * (393 / 1000 : ℝ)) ^ 4 := by positivity
  calc (1 : ℝ) < (2 : ℝ) ^ 6 * (27182 / 10000 : ℝ) ^ 3 *
        ((2 : ℝ) ^ 4 * (393 / 1000 : ℝ) ^ 5 * (607 / 1000 : ℝ) ^ 5 /
          (1 + 2 * (393 / 1000 : ℝ)) ^ 4) := by norm_num
    _ < (2 : ℝ) ^ 6 * Real.exp Λ *
        ((2 : ℝ) ^ 4 * (393 / 1000 : ℝ) ^ 5 * (607 / 1000 : ℝ) ^ 5 /
          (1 + 2 * (393 / 1000 : ℝ)) ^ 4) := by
        gcongr

/-- O3(b) at the window-sieved exponent actually used here, `Λ = 6 - 10309/5544`. -/
theorem o3_log_three_scheme_diverges_at_our_windows :
    1 < (2 : ℝ) ^ 6 * Real.exp (6 - 10309 / 5544) *
      ((2 : ℝ) ^ 4 * (393 / 1000 : ℝ) ^ 5 * (607 / 1000 : ℝ) ^ 5 / (1 + 2 * (393 / 1000 : ℝ)) ^ 4) :=
  o3_log_three_scheme_diverges _ (by norm_num)

end PiTower.RukhadzeHataLogTwoMeasure
