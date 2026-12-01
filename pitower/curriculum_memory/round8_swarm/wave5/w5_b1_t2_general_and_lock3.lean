import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import PiTower.Verified.AsymmetricGelfondAndBarrierLw
import PiTower.Verified.BarrierModelsSatisfyAil
import PiTower.Verified.BarrierSchanuelDefectAndEulerGs
import PiTower.Verified.Defs
import PiTower.Verified.ExponentialFieldBarrier
import PiTower.Verified.FrozenRound4
import PiTower.Verified.FunctionalTowerAndModularDenom
import PiTower.Verified.GelfondSchneider
import PiTower.Verified.GelfondSchneiderCorollaries
import PiTower.Verified.MoonshotFourExpAndTowerReductions
import PiTower.Verified.MoonshotSuperRootDichotomyAndBounds
import PiTower.Verified.PiTowerTrdegTwo
import PiTower.Verified.SixExponentials

/-!
# Round 8 Wave 5 (`w5_b1_t2_general_and_lock3`): General `^4 r = N` Self-Tower Duality, Functional Transcendence of `^4 x`, and Formal Lock-3 Non-Transfer Obstruction

Track B (`t2_irrational`), Niche `N5_hybrid_transcendence`.

## Summary of Formalized Results (`PiTower.Staging.W5B1T2GeneralLock3`)

1. **General `^4 r = N` Self-Tower Duality & Unconditional Transcendence Consequences (Section 1):**
   - `rat_rpow_ne_nat_pow_of_den_ne_one`: for every `r : ℚ` (`1 < r`, `r.den ≠ 1`) and `N : ℕ`
     (`2 ≤ N`), `(r : ℝ)` and `(N : ℝ)` are multiplicatively independent over `ℤ` (and
     `(r : ℝ) ^ (q : ℝ) ≠ (N : ℝ) ^ k` for all `q : ℚ`, `k ≥ 1`), hence
     `Real.log (N : ℝ) / Real.log (r : ℝ)` is unconditionally irrational and transcendental over `ℚ`
     by Gelfond-Schneider.
   - `tet4_eq_nat_implies_N_rpow_rpow_eq_tet3_rpow_tet3`: for every `N ≥ 2` and non-integer rational
     `r > 1`, `PiTower.tetration (r : ℝ) 4 = (N : ℝ)` implies both
     `(N : ℝ) ^ ((r : ℝ) ^ (r : ℝ)) = (PiTower.tetration (r : ℝ) 3) ^ (PiTower.tetration (r : ℝ) 3)`
     and `Transcendental ℚ ((PiTower.tetration (r : ℝ) 3) ^ (PiTower.tetration (r : ℝ) 3))`.
   - `tet4_eq_nat_implies_transcendental_N_rpow_tet3_pair`: for every `N ≥ 2` and non-integer
     rational `r > 1`, `PiTower.tetration (r : ℝ) 4 = (N : ℝ)` implies
     `Transcendental ℚ ((N : ℝ) ^ (PiTower.tetration (r : ℝ) 3)) ∨ Transcendental ℚ ((N : ℝ) ^ ((PiTower.tetration (r : ℝ) 3) ^ 2))`
     via `SixExponentials`.

2. **Unconditional Functional Transcendence of `x ↦ PiTower.tetration x 4` over `ℝ(x, x^x, ^3 x)` (Section 2):**
   - Proves super-polynomial asymptotic growth on `(1, ∞)` as `x → +∞`:
     `^2 x / x ^ M → +∞` (`tendsto_tet2_div_id_pow_atTop`),
     `^3 x / (^2 x) ^ M → +∞` (`tendsto_tet3_div_tet2_pow_atTop`), and
     `^4 x / (^3 x) ^ M → +∞` (`tendsto_tet4_div_tet3_pow_atTop`).
   - Uses these growth rates in an inductive real asymptotic elimination proof to establish
     `mvPoly_tetration_four_eq_zero_of_eq_zero_on_Ioi`, `algIndep_tetration_four_Ioi`,
     `algIndep_tetration_four_real` (`AlgebraicIndependent ℝ ![id, fun x => tetration x 2, fun x => tetration x 3, fun x => tetration x 4]`),
     and `transcendental_tet4_over_adjoin_tet123_Ioi`.

3. **Formal Lock-3 (`p`-adic vs Archimedean Exponential Non-Transfer) Obstruction for `t_2` (Section 3):**
   - `lock3_abstract_two_field_transfer_iff`: given any two characteristic-zero exponential fields
     `(K₁, E₁)` and `(K₂, E₂)` sharing an algebraic base `QBar` and any `QBar`-fixing field
     embedding `σ : K₁ →ₐ[QBar] K₂` matching `E(ℓ₁) = r`, `E(ℓ₂) = N`, and `E|_{QBar}`, the
     double-logarithm identity `E(β * ℓ₁) = ℓ₂ / ℓ₁` transfers along `σ` if and only if `σ`
     intertwines `E₁` and `E₂` at the transcendental element `β * ℓ₁`.
   - `lock3_same_field_non_transfer_general_nat` and `lock3_same_field_non_transfer_t2` (plus
     two-field form `lock3_two_exp_fields_sharing_qbar_non_transfer_t2`): constructs on a single
     countable algebraically closed characteristic-zero field `K` two surjective exponential
     homomorphisms `E₁, E₂ : K → Kˣ` with cyclic kernels that agree identically on
     `algebraicClosure ℚ K` and on `ℓ₁, ℓ₂, (r : K) * ℓ₁` (`Eᵢ ℓ₁ = r`, `Eᵢ ℓ₂ = 2`,
     `Eᵢ (r * ℓ₁) = β ∈ ℚ̄ \ ℚ`), such that `E₁ (β * ℓ₁) = ℓ₂ / ℓ₁` and `^4_{E₁} r = 2` hold while
     `E₂ (β * ℓ₁) ≠ ℓ₂ / ℓ₁` and `^4_{E₂} r ≠ 2`.

4. **O3 Controls (Section 4):**
   - `o3_control_r_two_N_65536_fails_mulIndep`: at `r = 2, N = 65536`, multiplicative independence
     fails (`log 65536 / log 2 = 16 ∈ ℚ`), certifying necessity of `r.den ≠ 1`.
   - `o3_control_superRoot4_nat_duality`: for every `N ≥ 2`, `^4 (superRoot4 N) = N` satisfies the
     self-tower duality `(N : ℝ) ^ ((superRoot4 N) ^ (superRoot4 N)) = (^3 (superRoot4 N)) ^ (^3 (superRoot4 N))`
     at the true real fourth super-root `superRoot4 N`.
   - `o3_control_lock3_transfers_when_exp_preserved`: confirms that when `σ` does preserve `E` at
     `β * ℓ₁`, both `E₂ (β₂ * σ ℓ₁) = σ ℓ₂ / σ ℓ₁` and `^4_{E₂} r = N` transfer across `σ`.
-/

namespace PiTower.Staging.W5B1T2GeneralLock3

open Filter Topology
open scoped Cardinal Polynomial
open IntermediateField
open PiTower.FrozenRound4
open PiTower.BarrierModelsSatisfyAil
open PiTower.AsymmetricGelfondAndBarrierLw
open PiTower.BarrierSchanuelDefectAndEulerGs
open PiTower.MoonshotFourExpAndTowerReductions
open PiTower.MoonshotSuperRootDichotomyAndBounds

/-! ## Section 1: General `^4 r = N` Self-Tower Duality & Unconditional Transcendence Consequences -/

/-- General logarithmic ratio `θ_N(r) = log N / log r` for `N : ℕ` and `r : ℚ`. -/
noncomputable def logRatioNat (N : ℕ) (r : ℚ) : ℝ :=
  Real.log (N : ℝ) / Real.log (r : ℝ)

/-- A rational number `r` has denominator `≠ 1` if and only if it is not an integer. -/
theorem rat_den_ne_one_iff_not_int (r : ℚ) :
    r.den ≠ 1 ↔ ¬ ∃ m : ℤ, r = (m : ℚ) := by
  constructor
  · rintro hne ⟨m, rfl⟩
    exact hne (Rat.den_intCast m)
  · intro hno h1
    apply hno
    refine ⟨r.num, ?_⟩
    have hmul := Rat.mul_den_eq_num r
    rw [h1, Nat.cast_one, mul_one] at hmul
    exact hmul

/-- Positive natural powers of any rational `r` with `r.den ≠ 1` never equal a natural number. -/
theorem rat_pow_ne_natCast_of_den_ne_one {r : ℚ} (hden : r.den ≠ 1) {m : ℕ} (hm : 1 ≤ m)
    (M : ℕ) : (r : ℝ) ^ m ≠ (M : ℝ) := by
  intro heq
  have hrat : r ^ m = (((M : ℤ) : ℚ)) := by
    have hR : ((r ^ m : ℚ) : ℝ) = ((((M : ℤ) : ℚ)) : ℝ) := by
      push_cast
      exact heq
    exact_mod_cast hR
  have hden_one : (r ^ m).den = 1 := by rw [hrat, Rat.den_intCast]
  rw [Rat.den_pow] at hden_one
  have hge2 : 2 ≤ r.den := by
    have := r.pos
    omega
  have hm_ne0 : m ≠ 0 := by omega
  have hpow_ge2 : 2 ≤ r.den ^ m := le_trans hge2 (Nat.le_self_pow hm_ne0 _)
  omega

private theorem zpow_pos_pos_impossible {r : ℚ} (hr : 1 < r) (hden : r.den ≠ 1) {N : ℕ}
    (hN : 2 ≤ N) {a b : ℤ} (ha : 0 < a)
    (hrel : (r : ℝ) ^ a * (N : ℝ) ^ b = 1) : False := by
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) := zero_lt_one.trans hrR
  have hN1 : (1 : ℝ) < (N : ℝ) := by
    have : 1 < N := by omega
    exact_mod_cast this
  have hN0 : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans hN1
  have hlogr : 0 < Real.log (r : ℝ) := Real.log_pos hrR
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hlog_eq : (a : ℝ) * Real.log (r : ℝ) + (b : ℝ) * Real.log (N : ℝ) = 0 := by
    have h := congrArg Real.log hrel
    rw [Real.log_mul (zpow_pos hr0 a).ne' (zpow_pos hN0 b).ne', Real.log_zpow, Real.log_zpow,
      Real.log_one] at h
    exact h
  have hb_neg : b < 0 := by
    by_contra hb_nonneg
    push Not at hb_nonneg
    have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    have hbR : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_nonneg
    have h1 : 0 < (a : ℝ) * Real.log (r : ℝ) := mul_pos haR hlogr
    have h2 : 0 ≤ (b : ℝ) * Real.log (N : ℝ) := mul_nonneg hbR hlogN.le
    linarith
  let m : ℕ := a.toNat
  let k : ℕ := (-b).toNat
  have hm_pos : 1 ≤ m := by omega
  have hm_eq : (m : ℤ) = a := Int.toNat_of_nonneg ha.le
  have hk_eq : (k : ℤ) = -b := Int.toNat_of_nonneg (by omega)
  have hb_eq : b = -(k : ℤ) := by omega
  rw [← hm_eq, hb_eq, zpow_natCast, zpow_neg, zpow_natCast] at hrel
  have hNk_ne : ((N : ℝ) ^ k) ≠ 0 := pow_ne_zero k hN0.ne'
  have hpow_eq : (r : ℝ) ^ m = ((N ^ k : ℕ) : ℝ) := by
    have h1 : (r : ℝ) ^ m = (N : ℝ) ^ k := (mul_inv_eq_one₀ hNk_ne).mp hrel
    simpa [Nat.cast_pow] using h1
  exact rat_pow_ne_natCast_of_den_ne_one hden hm_pos (N ^ k) hpow_eq

/-- Multiplicative independence over `ℤ` of `(r : ℝ)` and `(N : ℝ)` for every `r : ℚ` with
`1 < r`, `r.den ≠ 1`, and every `N : ℕ` with `2 ≤ N`. -/
theorem mulIndep_zpow_rat_nat_of_den_ne_one {r : ℚ} (hr : 1 < r) (hden : r.den ≠ 1)
    {N : ℕ} (hN : 2 ≤ N) (a b : ℤ) (hrel : (r : ℝ) ^ a * (N : ℝ) ^ b = 1) :
    a = 0 ∧ b = 0 := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by
    have : 1 < N := by omega
    exact_mod_cast this
  rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
  · exfalso
    have hrel_inv : (r : ℝ) ^ (-a) * (N : ℝ) ^ (-b) = 1 := by
      rw [zpow_neg, zpow_neg, ← mul_inv, hrel, inv_one]
    exact zpow_pos_pos_impossible hr hden hN (neg_pos.mpr ha_neg) hrel_inv
  · refine ⟨rfl, ?_⟩
    rw [zpow_zero, one_mul] at hrel
    have hlog := congrArg Real.log hrel
    rw [Real.log_zpow, Real.log_one] at hlog
    have hbR : (b : ℝ) = 0 := (mul_eq_zero.mp hlog).resolve_right (Real.log_pos hN1).ne'
    exact_mod_cast hbR
  · exact False.elim (zpow_pos_pos_impossible hr hden hN ha_pos hrel)

/-- Unconditional irrationality of `Real.log (N : ℝ) / Real.log (r : ℝ)` for every `r : ℚ` with
`1 < r`, `r.den ≠ 1`, and every `N : ℕ` with `2 ≤ N`. -/
theorem irrational_log_nat_div_log_rat {r : ℚ} (hr : 1 < r) (hden : r.den ≠ 1)
    {N : ℕ} (hN : 2 ≤ N) :
    Irrational (Real.log (N : ℝ) / Real.log (r : ℝ)) := by
  rintro ⟨q, hq⟩
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) := zero_lt_one.trans hrR
  have hN1 : (1 : ℝ) < (N : ℝ) := by
    have : 1 < N := by omega
    exact_mod_cast this
  have hN0 : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans hN1
  have hlogr_ne : Real.log (r : ℝ) ≠ 0 := (Real.log_pos hrR).ne'
  have hmul_q : (q : ℝ) * Real.log (r : ℝ) = Real.log (N : ℝ) := by
    rw [hq]
    exact div_mul_cancel₀ (Real.log (N : ℝ)) hlogr_ne
  have hden_mul : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
    exact_mod_cast Rat.den_mul_eq_num q
  let dZ : ℤ := -(q.den : ℤ)
  have hlin :
      (q.num : ℝ) * Real.log (r : ℝ) + (dZ : ℝ) * Real.log (N : ℝ) = 0 := by
    dsimp [dZ]
    calc (q.num : ℝ) * Real.log (r : ℝ) + ((-(q.den : ℤ) : ℤ) : ℝ) * Real.log (N : ℝ)
        = ((q.den : ℝ) * (q : ℝ)) * Real.log (r : ℝ) - (q.den : ℝ) * Real.log (N : ℝ) := by
          rw [hden_mul]
          push_cast
          ring
      _ = (q.den : ℝ) * ((q : ℝ) * Real.log (r : ℝ)) - (q.den : ℝ) * Real.log (N : ℝ) := by ring
      _ = 0 := by rw [hmul_q, sub_self]
  have hexp : (r : ℝ) ^ q.num * (N : ℝ) ^ dZ = 1 := by
    have h := congrArg Real.exp hlin
    rw [Real.exp_add, Real.exp_zero] at h
    have hl : Real.exp ((q.num : ℝ) * Real.log (r : ℝ)) = (r : ℝ) ^ q.num := by
      rw [← Real.rpow_intCast, Real.rpow_def_of_pos hr0, mul_comm]
    have hr' : Real.exp ((dZ : ℝ) * Real.log (N : ℝ)) = (N : ℝ) ^ dZ := by
      rw [← Real.rpow_intCast, Real.rpow_def_of_pos hN0, mul_comm]
    rwa [hl, hr'] at h
  have hzero := (mulIndep_zpow_rat_nat_of_den_ne_one hr hden hN q.num dZ hexp).2
  have hden_zero : q.den = 0 := by
    dsimp [dZ] at hzero
    omega
  exact q.den_ne_zero hden_zero

/-- Fundamental base-change identity `(r : ℝ) ^ (Real.log (N : ℝ) / Real.log (r : ℝ)) = (N : ℝ)`
for `1 < r` and `1 ≤ N`. -/
theorem rpow_log_nat_div_log_rat {r : ℚ} (hr : 1 < r) {N : ℕ} (hN : 1 ≤ N) :
    (r : ℝ) ^ (Real.log (N : ℝ) / Real.log (r : ℝ)) = (N : ℝ) := by
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) := zero_lt_one.trans hrR
  have hN0 : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  rw [Real.rpow_def_of_pos hr0, mul_div_cancel₀ _ (Real.log_pos hrR).ne', Real.exp_log hN0]

/-- Unconditional transcendence over `ℚ` of `Real.log (N : ℝ) / Real.log (r : ℝ)` for every
`r : ℚ` with `1 < r`, `r.den ≠ 1`, and every `N : ℕ` with `2 ≤ N` (by Gelfond-Schneider). -/
theorem transcendental_log_nat_div_log_rat {r : ℚ} (hr : 1 < r) (hden : r.den ≠ 1)
    {N : ℕ} (hN : 2 ≤ N) :
    Transcendental ℚ (Real.log (N : ℝ) / Real.log (r : ℝ)) := by
  intro halg
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) := zero_lt_one.trans hrR
  have hr_alg : IsAlgebraic ℚ (r : ℝ) := by
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) r)
  have hgs := PiTower.gelfond_schneider_real (r : ℝ)
    (Real.log (N : ℝ) / Real.log (r : ℝ)) hr0 hrR.ne' hr_alg halg
    (irrational_log_nat_div_log_rat hr hden hN)
  rw [rpow_log_nat_div_log_rat hr (by omega)] at hgs
  exact hgs (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (N : ℚ)))

/-- **Goal 1.1 (`rat_rpow_ne_nat_pow_of_den_ne_one`):**
For any rational `r > 1` with `r.den ≠ 1` and any `N : ℕ` with `2 ≤ N`:
1. `(r : ℝ) ^ (q : ℝ) ≠ (N : ℝ) ^ k` for all `q : ℚ` and `k ≥ 1`;
2. `(r : ℝ)` and `(N : ℝ)` are multiplicatively independent over `ℤ`;
3. `Real.log (N : ℝ) / Real.log (r : ℝ)` is unconditionally irrational and transcendental over `ℚ`. -/
theorem rat_rpow_ne_nat_pow_of_den_ne_one {r : ℚ} (hr : 1 < r) (hden : r.den ≠ 1)
    {N : ℕ} (hN : 2 ≤ N) :
    (∀ (q : ℚ) (k : ℕ), 1 ≤ k → (r : ℝ) ^ (q : ℝ) ≠ (N : ℝ) ^ k) ∧
      (∀ a b : ℤ, (r : ℝ) ^ a * (N : ℝ) ^ b = 1 → a = 0 ∧ b = 0) ∧
      Irrational (Real.log (N : ℝ) / Real.log (r : ℝ)) ∧
      Transcendental ℚ (Real.log (N : ℝ) / Real.log (r : ℝ)) := by
  have hirr := irrational_log_nat_div_log_rat hr hden hN
  refine ⟨?_, mulIndep_zpow_rat_nat_of_den_ne_one hr hden hN, hirr,
    transcendental_log_nat_div_log_rat hr hden hN⟩
  intro q k hk heq
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) := zero_lt_one.trans hrR
  have hlogr_ne : Real.log (r : ℝ) ≠ 0 := (Real.log_pos hrR).ne'
  have hk_ne : (k : ℝ) ≠ 0 := by
    have : 0 < k := by omega
    exact_mod_cast this.ne'
  have hlog := congrArg Real.log heq
  rw [Real.log_rpow hr0, Real.log_pow] at hlog
  apply hirr
  refine ⟨q / (k : ℚ), ?_⟩
  push_cast
  field_simp [hlogr_ne, hk_ne]
  linarith

/-- General real equivalence on `(1, ∞)`: `^4 r = y ↔ ^3 r = log y / log r` for `y > 0`. -/
theorem tet4_eq_real_iff_tet3_eq_log_div_log {r y : ℝ} (hr : 1 < r) (hy : 0 < y) :
    PiTower.tetration r 4 = y ↔ PiTower.tetration r 3 = Real.log y / Real.log r := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hlogr_pos : 0 < Real.log r := Real.log_pos hr
  constructor
  · intro h4
    have hlog := congrArg Real.log h4
    rw [PiTower.tetration_exp_log hr0 3, Real.log_exp] at hlog
    exact (eq_div_iff hlogr_pos.ne').mpr hlog
  · intro hdiv
    have hmul : PiTower.tetration r 3 * Real.log r = Real.log y :=
      (eq_div_iff hlogr_pos.ne').mp hdiv
    rw [PiTower.tetration_exp_log hr0 3, hmul, Real.exp_log hy]

/-- General real self-tower duality: for any `r > 1` and `y : ℝ`,
`PiTower.tetration r 4 = y → y ^ (r ^ r) = (PiTower.tetration r 3) ^ (PiTower.tetration r 3)`. -/
theorem tet4_eq_real_implies_self_tower_duality {r y : ℝ} (hr : 1 < r)
    (h4 : PiTower.tetration r 4 = y) :
    y ^ (r ^ r) = (PiTower.tetration r 3) ^ (PiTower.tetration r 3) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hstep : r ^ PiTower.tetration r 3 = y := by
    rwa [← PiTower.tetration_succ r 3]
  calc y ^ (r ^ r)
      = (r ^ PiTower.tetration r 3) ^ (r ^ r) := by rw [← hstep]
    _ = r ^ (PiTower.tetration r 3 * (r ^ r)) := (Real.rpow_mul hr0.le _ _).symm
    _ = r ^ ((r ^ r) * PiTower.tetration r 3) := by rw [mul_comm]
    _ = (r ^ (r ^ r)) ^ PiTower.tetration r 3 := Real.rpow_mul hr0.le _ _
    _ = (PiTower.tetration r 3) ^ (PiTower.tetration r 3) := by rw [PiTower.tetration_three]

/-- General integer-power shift identity under `^4 r = y`:
`∀ k : ℤ, y ^ ((^3 r) ^ k) = r ^ ((^3 r) ^ (k + 1))`. -/
theorem tet4_eq_real_implies_rpow_tet3_zpow {r y : ℝ} (hr : 1 < r)
    (h4 : PiTower.tetration r 4 = y) :
    ∀ k : ℤ,
      y ^ ((PiTower.tetration r 3) ^ k) = r ^ ((PiTower.tetration r 3) ^ (k + 1)) := by
  intro k
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hu_pos : 0 < PiTower.tetration r 3 := PiTower.tetration_pos hr0 3
  have hstep : r ^ PiTower.tetration r 3 = y := by
    rwa [← PiTower.tetration_succ r 3]
  calc y ^ ((PiTower.tetration r 3) ^ k)
      = (r ^ PiTower.tetration r 3) ^ ((PiTower.tetration r 3) ^ k) := by rw [← hstep]
    _ = r ^ (PiTower.tetration r 3 * (PiTower.tetration r 3) ^ k) :=
        (Real.rpow_mul hr0.le _ _).symm
    _ = r ^ ((PiTower.tetration r 3) ^ k * PiTower.tetration r 3) := by rw [mul_comm]
    _ = r ^ ((PiTower.tetration r 3) ^ (k + 1)) := by
        rw [← zpow_add_one₀ hu_pos.ne' k]

/-- Natural-exponent shift identity under `^4 r = y`:
`∀ k : ℕ, y ^ ((^3 r) ^ k) = r ^ ((^3 r) ^ (k + 1))`. -/
theorem tet4_eq_real_implies_rpow_tet3_pow {r y : ℝ} (hr : 1 < r)
    (h4 : PiTower.tetration r 4 = y) :
    ∀ k : ℕ,
      y ^ ((PiTower.tetration r 3) ^ k) = r ^ ((PiTower.tetration r 3) ^ (k + 1)) := by
  intro k
  have h := tet4_eq_real_implies_rpow_tet3_zpow hr h4 (k : ℤ)
  have hcast : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by push_cast; rfl
  rw [hcast, zpow_natCast, zpow_natCast] at h
  exact h

/-- Unconditional Gelfond-Schneider transcendence of `(N : ℝ) ^ ((r : ℝ) ^ (r : ℝ))` for every
`N : ℕ` (`2 ≤ N`) and positive non-integer rational `r` (`r.den ≠ 1`). -/
theorem transcendental_nat_rpow_rat_rpow_self {N : ℕ} (hN : 2 ≤ N) {r : ℚ} (hr : 0 < r)
    (hden : r.den ≠ 1) :
    Transcendental ℚ ((N : ℝ) ^ ((r : ℝ) ^ (r : ℝ))) := by
  have hnonint : ¬ ∃ m : ℤ, r = (m : ℚ) := (rat_den_ne_one_iff_not_int r).mp hden
  have hirr : Irrational ((r : ℝ) ^ (r : ℝ)) :=
    PiTower.GelfondSchneiderCorollaries.t1_1a r hr hnonint
  have halg : IsAlgebraic ℚ ((r : ℝ) ^ (r : ℝ)) :=
    PiTower.GelfondSchneiderCorollaries.isAlgebraic_rat_rpow_self hr
  have hN_alg : IsAlgebraic ℚ (N : ℝ) := by
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (N : ℚ))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hN_ne1 : (N : ℝ) ≠ 1 := by
    have : N ≠ 1 := by omega
    exact_mod_cast this
  exact PiTower.gelfond_schneider_real (N : ℝ) ((r : ℝ) ^ (r : ℝ)) hN_pos hN_ne1 hN_alg halg hirr

/-- **Goal 1.2 (`tet4_eq_nat_implies_N_rpow_rpow_eq_tet3_rpow_tet3`):**
For every `N ≥ 2` and every rational `r > 1` with `r.den ≠ 1`, `PiTower.tetration (r : ℝ) 4 = (N : ℝ)`
implies both the exact self-tower duality
`(N : ℝ) ^ ((r : ℝ) ^ (r : ℝ)) = (PiTower.tetration (r : ℝ) 3) ^ (PiTower.tetration (r : ℝ) 3)`
and unconditional transcendence `Transcendental ℚ ((PiTower.tetration (r : ℝ) 3) ^ (PiTower.tetration (r : ℝ) 3))`. -/
theorem tet4_eq_nat_implies_N_rpow_rpow_eq_tet3_rpow_tet3
    {N : ℕ} (hN : 2 ≤ N) {r : ℚ} (hr : 1 < r) (hden : r.den ≠ 1)
    (h4 : PiTower.tetration (r : ℝ) 4 = (N : ℝ)) :
    (N : ℝ) ^ ((r : ℝ) ^ (r : ℝ)) =
        (PiTower.tetration (r : ℝ) 3) ^ (PiTower.tetration (r : ℝ) 3) ∧
      Transcendental ℚ ((PiTower.tetration (r : ℝ) 3) ^ (PiTower.tetration (r : ℝ) 3)) := by
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hdual := tet4_eq_real_implies_self_tower_duality hrR h4
  have htr := transcendental_nat_rpow_rat_rpow_self hN (zero_lt_one.trans hr) hden
  exact ⟨hdual, hdual ▸ htr⟩

private theorem transcendental_logRatioNat_C {N : ℕ} (hN : 2 ≤ N) {r : ℚ} (hr : 1 < r)
    (hden : r.den ≠ 1) :
    Transcendental ℚ ((logRatioNat N r : ℝ) : ℂ) := by
  intro halg
  apply transcendental_log_nat_div_log_rat hr hden hN
  rcases halg with ⟨p, hp, hpeval⟩
  refine ⟨p, hp, ?_⟩
  have hcomp : Polynomial.aeval ((logRatioNat N r : ℝ) : ℂ) p =
      ((Polynomial.aeval (logRatioNat N r) p : ℝ) : ℂ) := by
    simpa using (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℚ ℝ ℂ) (logRatioNat N r) p)
  rw [hcomp] at hpeval
  exact Complex.ofReal_eq_zero.mp hpeval

/-- Column pair `![log r, log N]` in `ℂ` for Six Exponentials. -/
noncomputable def colLogRatNat (N : ℕ) (r : ℚ) : Fin 2 → ℂ :=
  ![((Real.log (r : ℝ) : ℝ) : ℂ), ((Real.log (N : ℝ) : ℝ) : ℂ)]

/-- Row triple `![1, θ_N, θ_N^2]` in `ℂ` (`θ_N = logRatioNat N r`). -/
noncomputable def rowLogRatioNatSq (N : ℕ) (r : ℚ) : Fin 3 → ℂ :=
  ![(1 : ℂ), ((logRatioNat N r : ℝ) : ℂ), ((logRatioNat N r ^ (2 : ℕ) : ℝ) : ℂ)]

theorem linIndep_colLogRatNat {N : ℕ} (hN : 2 ≤ N) {r : ℚ} (hr : 1 < r) (hden : r.den ≠ 1) :
    LinearIndependent ℚ (colLogRatNat N r) := by
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hlogr_ne : Real.log (r : ℝ) ≠ 0 := (Real.log_pos hrR).ne'
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsumC : (((g 0 : ℝ) * Real.log (r : ℝ) + (g 1 : ℝ) * Real.log (N : ℝ) : ℝ) : ℂ) = 0 := by
    simpa [colLogRatNat, Fin.sum_univ_two, Rat.smul_def] using hg
  have hsum : (g 0 : ℝ) * Real.log (r : ℝ) + (g 1 : ℝ) * Real.log (N : ℝ) = 0 :=
    Complex.ofReal_eq_zero.mp hsumC
  have hg1 : g 1 = 0 := by
    by_contra h1
    apply irrational_log_nat_div_log_rat hr hden hN
    refine ⟨-(g 0 / g 1), ?_⟩
    have h1R : (g 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr h1
    push_cast
    field_simp [h1R, hlogr_ne]
    linarith
  have hg0 : g 0 = 0 := by
    rw [hg1, Rat.cast_zero, zero_mul, add_zero] at hsum
    exact Rat.cast_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_right hlogr_ne)
  intro i; fin_cases i
  · exact hg0
  · exact hg1

theorem linIndep_rowLogRatioNatSq {N : ℕ} (hN : 2 ≤ N) {r : ℚ} (hr : 1 < r)
    (hden : r.den ≠ 1) :
    LinearIndependent ℚ (rowLogRatioNatSq N r) := by
  have h3 := PiTower.PiTowerTrdegTwo.linearIndependent_pow_of_transcendental
    (transcendental_logRatioNat_C hN hr hden) 3
  convert h3 using 1
  ext j
  fin_cases j
  · simp [rowLogRatioNatSq]
  · simp [rowLogRatioNatSq]
  · simp [rowLogRatioNatSq, Complex.ofReal_pow]

private theorem cexp_logNat_mul_eq_nat_rpow {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    Complex.exp (((Real.log (N : ℝ) * t : ℝ) : ℂ)) = (((N : ℝ) ^ t : ℝ) : ℂ) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  rw [← Complex.ofReal_exp, ← Real.rpow_def_of_pos hN0]

private theorem not_transcendental_ratCast_C (q : ℚ) : ¬ Transcendental ℚ (q : ℂ) := by
  intro htr
  exact htr (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) q))

/-- Unconditional 2-value Six-Exponentials collapse for `θ_N = log N / log r`:
for every `N ≥ 2` and non-integer rational `r > 1`, at least one of `(N : ℝ) ^ θ_N` and
`(N : ℝ) ^ (θ_N ^ 2)` is transcendental over `ℚ`. -/
theorem exists_transcendental_nat_rpow_logRatioNat_pair {N : ℕ} (hN : 2 ≤ N) {r : ℚ}
    (hr : 1 < r) (hden : r.den ≠ 1) :
    Transcendental ℚ ((N : ℝ) ^ logRatioNat N r) ∨
      Transcendental ℚ ((N : ℝ) ^ (logRatioNat N r ^ 2)) := by
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) := zero_lt_one.trans hrR
  have hN0 : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hmul : logRatioNat N r * Real.log (r : ℝ) = Real.log (N : ℝ) :=
    div_mul_cancel₀ (Real.log (N : ℝ)) (Real.log_pos hrR).ne'
  obtain ⟨i, j, htrans⟩ := PiTower.SixExponentials.t1_4a (colLogRatNat N r)
    (rowLogRatioNatSq N r) (linIndep_colLogRatNat hN hr hden)
    (linIndep_rowLogRatioNatSq hN hr hden)
  fin_cases i <;> fin_cases j
  · exfalso
    change Transcendental ℚ (Complex.exp (colLogRatNat N r 0 * rowLogRatioNatSq N r 0)) at htrans
    have hval : Complex.exp (colLogRatNat N r 0 * rowLogRatioNatSq N r 0) = (r : ℂ) := by
      simp only [colLogRatNat, rowLogRatioNatSq, Matrix.cons_val_zero, mul_one,
        ← Complex.ofReal_exp, Real.exp_log hr0]
      norm_cast
    rw [hval] at htrans
    exact not_transcendental_ratCast_C r htrans
  · exfalso
    change Transcendental ℚ (Complex.exp (colLogRatNat N r 0 * rowLogRatioNatSq N r 1)) at htrans
    have hval : Complex.exp (colLogRatNat N r 0 * rowLogRatioNatSq N r 1) = ((N : ℚ) : ℂ) := by
      have harg : colLogRatNat N r 0 * rowLogRatioNatSq N r 1 = ((Real.log (N : ℝ) : ℝ) : ℂ) := by
        simp only [colLogRatNat, rowLogRatioNatSq, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [← Complex.ofReal_mul, mul_comm, hmul]
      rw [harg, ← Complex.ofReal_exp, Real.exp_log hN0]
      norm_cast
    rw [hval] at htrans
    exact not_transcendental_ratCast_C (N : ℚ) htrans
  · left
    change Transcendental ℚ (Complex.exp (colLogRatNat N r 0 * rowLogRatioNatSq N r 2)) at htrans
    have harg : colLogRatNat N r 0 * rowLogRatioNatSq N r 2 =
        ((Real.log (N : ℝ) * logRatioNat N r : ℝ) : ℂ) := by
      simp only [colLogRatNat, rowLogRatioNatSq, Matrix.cons_val_zero, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [← Complex.ofReal_mul]
      congr 1
      calc Real.log (r : ℝ) * logRatioNat N r ^ 2
          = (logRatioNat N r * Real.log (r : ℝ)) * logRatioNat N r := by ring
        _ = Real.log (N : ℝ) * logRatioNat N r := by rw [hmul]
    rw [harg, cexp_logNat_mul_eq_nat_rpow (by omega)] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans
  · exfalso
    change Transcendental ℚ (Complex.exp (colLogRatNat N r 1 * rowLogRatioNatSq N r 0)) at htrans
    have hval : Complex.exp (colLogRatNat N r 1 * rowLogRatioNatSq N r 0) = ((N : ℚ) : ℂ) := by
      simp only [colLogRatNat, rowLogRatioNatSq, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_one, ← Complex.ofReal_exp, Real.exp_log hN0]
      norm_cast
    rw [hval] at htrans
    exact not_transcendental_ratCast_C (N : ℚ) htrans
  · left
    change Transcendental ℚ (Complex.exp (colLogRatNat N r 1 * rowLogRatioNatSq N r 1)) at htrans
    have harg : colLogRatNat N r 1 * rowLogRatioNatSq N r 1 =
        ((Real.log (N : ℝ) * logRatioNat N r : ℝ) : ℂ) := by
      change ((Real.log (N : ℝ) : ℝ) : ℂ) * ((logRatioNat N r : ℝ) : ℂ) = _
      rw [← Complex.ofReal_mul]
    rw [harg, cexp_logNat_mul_eq_nat_rpow (by omega)] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans
  · right
    change Transcendental ℚ (Complex.exp (colLogRatNat N r 1 * rowLogRatioNatSq N r 2)) at htrans
    have harg : colLogRatNat N r 1 * rowLogRatioNatSq N r 2 =
        ((Real.log (N : ℝ) * (logRatioNat N r ^ 2) : ℝ) : ℂ) := by
      change ((Real.log (N : ℝ) : ℝ) : ℂ) * ((logRatioNat N r ^ 2 : ℝ) : ℂ) = _
      rw [← Complex.ofReal_mul]
    rw [harg, cexp_logNat_mul_eq_nat_rpow (by omega)] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans

/-- **Goal 1.3 (`tet4_eq_nat_implies_transcendental_N_rpow_tet3_pair`):**
For every `N ≥ 2` and non-integer rational `r > 1` (`r.den ≠ 1`),
`PiTower.tetration (r : ℝ) 4 = (N : ℝ)` implies
`Transcendental ℚ ((N : ℝ) ^ (PiTower.tetration (r : ℝ) 3)) ∨ Transcendental ℚ ((N : ℝ) ^ ((PiTower.tetration (r : ℝ) 3) ^ 2))`. -/
theorem tet4_eq_nat_implies_transcendental_N_rpow_tet3_pair
    {N : ℕ} (hN : 2 ≤ N) {r : ℚ} (hr : 1 < r) (hden : r.den ≠ 1)
    (h4 : PiTower.tetration (r : ℝ) 4 = (N : ℝ)) :
    Transcendental ℚ ((N : ℝ) ^ (PiTower.tetration (r : ℝ) 3)) ∨
      Transcendental ℚ ((N : ℝ) ^ ((PiTower.tetration (r : ℝ) 3) ^ 2)) := by
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hN0 : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have htet3 : PiTower.tetration (r : ℝ) 3 = logRatioNat N r :=
    (tet4_eq_real_iff_tet3_eq_log_div_log hrR hN0).mp h4
  rw [htet3]
  exact exists_transcendental_nat_rpow_logRatioNat_pair hN hr hden

/-! ## Section 2: Unconditional Functional Transcendence of `x ↦ PiTower.tetration x 4` over `ℝ(x, x^x, ^3 x)` -/

/-- Super-polynomial growth of consecutive real tetration rungs:
for every `m ≥ 1` and `M : ℕ`, `^(m + 1) x / (^m x) ^ M → +∞` as `x → +∞`. -/
theorem tendsto_tetration_succ_div_pow_atTop (m : ℕ) (hm : 1 ≤ m) (M : ℕ) :
    Tendsto (fun x : ℝ => PiTower.tetration x (m + 1) / (PiTower.tetration x m) ^ M)
      atTop atTop := by
  have hzero := PiTower.FunctionalTowerAndModularDenom.tendsto_tetration_pow_div_succ m hm (M + 1)
  have hlt1 : ∀ᶠ x in atTop,
      (PiTower.tetration x m) ^ (M + 1) / PiTower.tetration x (m + 1) < 1 :=
    hzero.eventually (gt_mem_nhds zero_lt_one)
  refine tendsto_atTop_mono' atTop ?_
    (PiTower.FunctionalTowerAndModularDenom.tendsto_tetration_atTop m hm)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hlt1] with x hx1 hsmall
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have htm_pos : 0 < PiTower.tetration x m := PiTower.tetration_pos hx0 m
  have hts_pos : 0 < PiTower.tetration x (m + 1) := PiTower.tetration_pos hx0 (m + 1)
  have hpow_pos : 0 < (PiTower.tetration x m) ^ M := pow_pos htm_pos M
  have hle : (PiTower.tetration x m) ^ (M + 1) ≤ PiTower.tetration x (m + 1) :=
    ((div_lt_one hts_pos).mp hsmall).le
  rw [le_div_iff₀ hpow_pos, ← pow_succ']
  exact hle

/-- Asymptotic rung 1 (`^2 x / x ^ M → +∞` as `x → +∞`). -/
theorem tendsto_tet2_div_id_pow_atTop (M : ℕ) :
    Tendsto (fun x : ℝ => PiTower.tetration x 2 / x ^ M) atTop atTop := by
  simpa [PiTower.tetration_one] using tendsto_tetration_succ_div_pow_atTop 1 le_rfl M

/-- Asymptotic rung 2 (`^3 x / (^2 x) ^ M → +∞` as `x → +∞`). -/
theorem tendsto_tet3_div_tet2_pow_atTop (M : ℕ) :
    Tendsto (fun x : ℝ => PiTower.tetration x 3 / (PiTower.tetration x 2) ^ M) atTop atTop :=
  tendsto_tetration_succ_div_pow_atTop 2 (by decide) M

/-- Asymptotic rung 3 (`^4 x / (^3 x) ^ M → +∞` as `x → +∞`). -/
theorem tendsto_tet4_div_tet3_pow_atTop (M : ℕ) :
    Tendsto (fun x : ℝ => PiTower.tetration x 4 / (PiTower.tetration x 3) ^ M) atTop atTop :=
  tendsto_tetration_succ_div_pow_atTop 3 (by decide) M

/-- Real asymptotic polynomial non-degeneracy predicate as `x → +∞`:
any multivariate polynomial over `ℝ` whose evaluation along `s` tends to `0` at `+∞` is `0`. -/
def RealTendstoZeroImpliesZero {r : ℕ} (s : Fin r → ℝ → ℝ) : Prop :=
  ∀ q : MvPolynomial (Fin r) ℝ,
    Tendsto (fun x => MvPolynomial.eval (fun i => s i x) q) atTop (nhds 0) → q = 0

private theorem realTendstoZeroImpliesZero_fin_zero (s : Fin 0 → ℝ → ℝ) :
    RealTendstoZeroImpliesZero s := by
  intro q hq
  have hqC : q = MvPolynomial.C (MvPolynomial.constantCoeff q) := by
    ext m
    rw [Subsingleton.elim m 0, MvPolynomial.coeff_C]
    simp [MvPolynomial.constantCoeff]
  rw [hqC] at hq ⊢
  simp only [MvPolynomial.eval_C] at hq
  have h0 : MvPolynomial.constantCoeff q = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hq
  simp [h0]

private theorem mvPoly_real_eventually_abs_le {r : ℕ} (s : Fin r → ℝ → ℝ) (B : ℝ → ℝ)
    (hB1 : ∀ᶠ x in atTop, 1 ≤ B x)
    (hs : ∀ i : Fin r, ∀ᶠ x in atTop, |s i x| ≤ B x)
    (q : MvPolynomial (Fin r) ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d : ℕ,
      ∀ᶠ x in atTop, |MvPolynomial.eval (fun i => s i x) q| ≤ C * (B x) ^ d := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    refine ⟨|a|, abs_nonneg a, 0, Eventually.of_forall fun _ => ?_⟩
    simp
  | add p q hp hq =>
    rcases hp with ⟨Cp, hCp, dp, hp⟩
    rcases hq with ⟨Cq, hCq, dq, hq⟩
    refine ⟨Cp + Cq, add_nonneg hCp hCq, dp + dq, ?_⟩
    filter_upwards [hB1, hp, hq] with x hx1 hpx hqx
    have hpow_p : (B x) ^ dp ≤ (B x) ^ (dp + dq) :=
      pow_le_pow_right₀ hx1 (Nat.le_add_right dp dq)
    have hpow_q : (B x) ^ dq ≤ (B x) ^ (dp + dq) :=
      pow_le_pow_right₀ hx1 (Nat.le_add_left dq dp)
    calc |MvPolynomial.eval (fun i => s i x) (p + q)|
        ≤ |MvPolynomial.eval (fun i => s i x) p| +
            |MvPolynomial.eval (fun i => s i x) q| := by
          rw [map_add]; exact abs_add_le _ _
      _ ≤ Cp * (B x) ^ dp + Cq * (B x) ^ dq := add_le_add hpx hqx
      _ ≤ Cp * (B x) ^ (dp + dq) + Cq * (B x) ^ (dp + dq) :=
          add_le_add (mul_le_mul_of_nonneg_left hpow_p hCp)
            (mul_le_mul_of_nonneg_left hpow_q hCq)
      _ = (Cp + Cq) * (B x) ^ (dp + dq) := by ring
  | mul_X p i hp =>
    rcases hp with ⟨Cp, hCp, dp, hp⟩
    refine ⟨Cp, hCp, dp + 1, ?_⟩
    filter_upwards [hB1, hp, hs i] with x hx1 hpx hsix
    have hB0 : 0 ≤ B x := by linarith
    calc |MvPolynomial.eval (fun i => s i x) (p * MvPolynomial.X i)|
        = |MvPolynomial.eval (fun i => s i x) p| * |s i x| := by
          rw [map_mul, MvPolynomial.eval_X, abs_mul]
      _ ≤ (Cp * (B x) ^ dp) * B x :=
          mul_le_mul hpx hsix (abs_nonneg _) (mul_nonneg hCp (pow_nonneg hB0 dp))
      _ = Cp * (B x) ^ (dp + 1) := by rw [pow_succ]; ring

private theorem tendsto_finset_sum_real_zero {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → ℝ → ℝ) (hf : ∀ a ∈ s, Tendsto (f a) atTop (nhds 0)) :
    Tendsto (fun x => ∑ a ∈ s, f a x) atTop (nhds 0) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private theorem realTendstoZeroImpliesZero_cons {r : ℕ} (y : ℝ → ℝ) (s : Fin r → ℝ → ℝ)
    (hs_ind : RealTendstoZeroImpliesZero s)
    (hy1 : ∀ᶠ x in atTop, 1 ≤ y x)
    (hdom : ∀ q : MvPolynomial (Fin r) ℝ,
      Tendsto (fun x => MvPolynomial.eval (fun i => s i x) q / y x) atTop (nhds 0)) :
    RealTendstoZeroImpliesZero (Fin.cons (α := fun _ => ℝ → ℝ) y s) := by
  intro P hP
  let ys : Fin (r + 1) → ℝ → ℝ := Fin.cons (α := fun _ => ℝ → ℝ) y s
  let Q : Polynomial (MvPolynomial (Fin r) ℝ) := MvPolynomial.finSuccEquiv ℝ r P
  let D : ℕ := Q.natDegree
  have hP_div : Tendsto (fun x => MvPolynomial.eval (fun i => ys i x) P / (y x) ^ D)
      atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_zero_iff_norm_tendsto_zero.mp hP)
    filter_upwards [hy1] with x hx1
    have hy0 : 0 ≤ y x := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg hy0]
    exact div_le_self (abs_nonneg _) (one_le_pow₀ hx1)
  have hlow : ∀ m ∈ Finset.range D,
      Tendsto (fun x => MvPolynomial.eval (fun i => s i x) (Q.coeff m) * (y x) ^ m / (y x) ^ D)
        atTop (nhds 0) := by
    intro m hm
    have hmD : m + 1 ≤ D := Finset.mem_range.mp hm
    refine squeeze_zero_norm' ?_ (tendsto_zero_iff_norm_tendsto_zero.mp (hdom (Q.coeff m)))
    filter_upwards [hy1] with x hx1
    have hypos : 0 < y x := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_pow,
      abs_of_pos hypos, abs_div, abs_of_pos hypos]
    have hpow_le : y x * (y x) ^ m ≤ (y x) ^ D := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ hx1 hmD
    calc |MvPolynomial.eval (fun i => s i x) (Q.coeff m)| * (y x) ^ m / (y x) ^ D
        ≤ |MvPolynomial.eval (fun i => s i x) (Q.coeff m)| * (y x) ^ m / (y x * (y x) ^ m) :=
          div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (pow_nonneg hypos.le m))
            (mul_pos hypos (pow_pos hypos m)) hpow_le
      _ = |MvPolynomial.eval (fun i => s i x) (Q.coeff m)| / y x :=
          mul_div_mul_right _ _ (ne_of_gt (pow_pos hypos m))
  have hsum_low :
      Tendsto (fun x => (∑ m ∈ Finset.range D,
        MvPolynomial.eval (fun i => s i x) (Q.coeff m) * (y x) ^ m) / (y x) ^ D)
        atTop (nhds 0) := by
    have hsum := tendsto_finset_sum_real_zero (Finset.range D) _ hlow
    refine hsum.congr' (Eventually.of_forall fun _ => ?_)
    simp [div_eq_mul_inv, Finset.sum_mul]
  have hlead_tendsto :
      Tendsto (fun x => MvPolynomial.eval (fun i => s i x) (Q.coeff D)) atTop (nhds 0) := by
    have hsub := hP_div.sub hsum_low
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [hy1] with x hx1
    have hy_ne : y x ≠ 0 := by linarith
    have hypow_ne : (y x) ^ D ≠ 0 := pow_ne_zero D hy_ne
    have hcons : (fun i => ys i x) = Fin.cons (y x) (fun i => s i x) := by
      ext i; refine Fin.cases rfl (fun _ => rfl) i
    have heval : MvPolynomial.eval (fun i => ys i x) P =
        (∑ m ∈ Finset.range D, MvPolynomial.eval (fun i => s i x) (Q.coeff m) * (y x) ^ m) +
          MvPolynomial.eval (fun i => s i x) (Q.coeff D) * (y x) ^ D := by
      rw [hcons, MvPolynomial.eval_eq_eval_mv_eval', Polynomial.eval_map,
        Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ]
    rw [heval, add_div, mul_div_cancel_right₀ _ hypow_ne, add_sub_cancel_left]
  have hlead_zero : Q.coeff D = 0 := hs_ind (Q.coeff D) hlead_tendsto
  have hQ_zero : Q = 0 := Polynomial.leadingCoeff_eq_zero.mp hlead_zero
  exact (MvPolynomial.finSuccEquiv ℝ r).injective (by simpa [Q] using hQ_zero)

/-- Descending `h`-tuple of real tetration functions `i ↦ PiTower.tetration x (h - i)`
(placing `^h x` at index `0` and `x = ^1 x` at index `h - 1`). -/
noncomputable def realTetDesc (h : ℕ) : Fin h → ℝ → ℝ :=
  fun i x => PiTower.tetration x (h - i.1)

/-- Using `tendsto_tetration_succ_div_pow_atTop` at each rung, `realTetDesc h` satisfies
`RealTendstoZeroImpliesZero` for every height `h : ℕ`. -/
theorem realTendstoZeroImpliesZero_realTetDesc (h : ℕ) :
    RealTendstoZeroImpliesZero (realTetDesc h) := by
  induction h with
  | zero => exact realTendstoZeroImpliesZero_fin_zero _
  | succ m ih =>
    have hcons_eq : realTetDesc (m + 1) =
        Fin.cons (α := fun _ => ℝ → ℝ)
          (fun x => PiTower.tetration x (m + 1)) (realTetDesc m) := by
      ext i x
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [realTetDesc]
      · simp only [Fin.cons_succ, realTetDesc, Fin.val_succ]
        have hsub : m + 1 - (j.1 + 1) = m - j.1 := by omega
        rw [hsub]
    rw [hcons_eq]
    refine realTendstoZeroImpliesZero_cons _ _ ih ?_ ?_
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx1
      rw [← tetration_r4_eq_defs]
      exact PiTower.RealSuperRootBarrier.one_le_tetration_of_one_le hx1.le (m + 1)
    · intro q
      cases m with
      | zero =>
        have hqC : q = MvPolynomial.C (MvPolynomial.constantCoeff q) := by
          ext u
          rw [Subsingleton.elim u 0, MvPolynomial.coeff_C]
          simp [MvPolynomial.constantCoeff]
        rw [hqC]
        simp only [MvPolynomial.eval_C, Nat.zero_add, PiTower.tetration_one]
        simpa [div_eq_mul_inv] using
          tendsto_inv_atTop_zero.const_mul (MvPolynomial.constantCoeff q)
      | succ k =>
        let B : ℝ → ℝ := fun x => PiTower.tetration x (k + 1)
        have hB_top : Tendsto B atTop atTop :=
          PiTower.FunctionalTowerAndModularDenom.tendsto_tetration_atTop (k + 1) (Nat.succ_pos k)
        have hB1 : ∀ᶠ x in atTop, 1 ≤ B x := hB_top.eventually_ge_atTop 1
        obtain ⟨C, hC0, d, hbound⟩ := mvPoly_real_eventually_abs_le
          (realTetDesc (k + 1)) B hB1
          (fun i => by
            filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx1
            have hx0 : 0 < x := zero_lt_one.trans hx1
            have hnonneg : 0 ≤ PiTower.tetration x (k + 1 - i.1) :=
              PiTower.tetration_nonneg hx0 _
            simp only [realTetDesc, abs_of_nonneg hnonneg, B]
            exact (PiTower.tetration_strictMono_nat hx1).monotone (Nat.sub_le (k + 1) i.1))
          q
        have hgrow := tendsto_tetration_succ_div_pow_atTop (k + 1) (Nat.succ_pos k) (d + 1)
        have hge1 : ∀ᶠ x in atTop,
            1 ≤ PiTower.tetration x (k + 2) / (B x) ^ (d + 1) :=
          hgrow.eventually_ge_atTop 1
        have hinv0 : Tendsto (fun x => C * (B x)⁻¹) atTop (nhds 0) := by
          simpa using (tendsto_inv_atTop_zero.comp hB_top).const_mul C
        refine squeeze_zero_norm' ?_ hinv0
        filter_upwards [eventually_gt_atTop (1 : ℝ), hB1, hbound, hge1] with x hx1 hBx1 hbx hgx1
        have hx0 : 0 < x := zero_lt_one.trans hx1
        have hy_pos : 0 < PiTower.tetration x (k + 2) := PiTower.tetration_pos hx0 (k + 2)
        have hB_pos : 0 < B x := by linarith
        have hpow_pos : 0 < (B x) ^ (d + 1) := pow_pos hB_pos (d + 1)
        have hpow_le : (B x) ^ (d + 1) ≤ PiTower.tetration x (k + 2) := by
          simpa using (le_div_iff₀ hpow_pos).mp hgx1
        have hdiv_le : (B x) ^ d / PiTower.tetration x (k + 2) ≤ (B x)⁻¹ := by
          rw [div_le_iff₀ hy_pos]
          calc (B x) ^ d = (B x)⁻¹ * (B x * (B x) ^ d) := by
                rw [← mul_assoc, inv_mul_cancel₀ hB_pos.ne', one_mul]
            _ = (B x)⁻¹ * (B x) ^ (d + 1) := by rw [pow_succ']
            _ ≤ (B x)⁻¹ * PiTower.tetration x (k + 2) :=
                mul_le_mul_of_nonneg_left hpow_le (inv_nonneg.mpr hB_pos.le)
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hy_pos]
        calc |MvPolynomial.eval (fun i => realTetDesc (k + 1) i x) q| /
              PiTower.tetration x (k + 2)
            ≤ (C * (B x) ^ d) / PiTower.tetration x (k + 2) :=
              div_le_div_of_nonneg_right hbx hy_pos.le
          _ = C * ((B x) ^ d / PiTower.tetration x (k + 2)) := mul_div_assoc _ _ _
          _ ≤ C * (B x)⁻¹ := mul_le_mul_of_nonneg_left hdiv_le hC0

private theorem aeval_fun_real_apply {ι X : Type*} (f : ι → X → ℝ) (P : MvPolynomial ι ℝ) (x : X) :
    (MvPolynomial.aeval f P) x = MvPolynomial.eval (fun i => f i x) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.eval_C]
    rfl
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp [map_mul, hp]

/-- The 4-tuple `(x, x^x, ^3 x, ^4 x)` on `Set.Ioi (1 : ℝ)`. -/
noncomputable def tetrationFourIoi : Fin 4 → Set.Ioi (1 : ℝ) → ℝ :=
  ![fun x => (x : ℝ),
    fun x => PiTower.tetration (x : ℝ) 2,
    fun x => PiTower.tetration (x : ℝ) 3,
    fun x => PiTower.tetration (x : ℝ) 4]

/-- **Goal 2.1 (`mvPoly_tetration_four_eq_zero_of_eq_zero_on_Ioi`):**
No nontrivial polynomial `P ∈ ℝ[X_0, X_1, X_2, X_3]` vanishes on
`(x, x^x, ^3 x, ^4 x)` for all `x > 1`. -/
theorem mvPoly_tetration_four_eq_zero_of_eq_zero_on_Ioi (P : MvPolynomial (Fin 4) ℝ)
    (hP : ∀ x : ℝ, 1 < x →
      MvPolynomial.eval
        ![x, PiTower.tetration x 2, PiTower.tetration x 3, PiTower.tetration x 4] P = 0) :
    P = 0 := by
  let rev4 : Fin 4 → Fin 4 := ![3, 2, 1, 0]
  have hrev_inv : Function.LeftInverse rev4 rev4 := by
    intro i; fin_cases i <;> decide
  let P' : MvPolynomial (Fin 4) ℝ := MvPolynomial.rename rev4 P
  have hP'_zero : P' = 0 := by
    apply realTendstoZeroImpliesZero_realTetDesc 4 P'
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx1
    symm
    rw [MvPolynomial.eval_rename]
    have hvec : ((fun i : Fin 4 => realTetDesc 4 i x) ∘ rev4) =
        ![x, PiTower.tetration x 2, PiTower.tetration x 3, PiTower.tetration x 4] := by
      ext i
      fin_cases i <;> simp [rev4, realTetDesc]
    rw [hvec]
    exact hP x hx1
  have hinj : Function.Injective (MvPolynomial.rename rev4 :
      MvPolynomial (Fin 4) ℝ →ₐ[ℝ] MvPolynomial (Fin 4) ℝ) :=
    MvPolynomial.rename_injective rev4 hrev_inv.injective
  exact hinj (by simpa [P'] using hP'_zero)

/-- **Goal 2.2 (`algIndep_tetration_four_Ioi`):**
On `(1, ∞)`, the four functions `(x, x^x, ^3 x, ^4 x)` are algebraically independent over `ℝ`. -/
theorem algIndep_tetration_four_Ioi :
    AlgebraicIndependent ℝ tetrationFourIoi := by
  rw [algebraicIndependent_iff]
  intro P hP
  apply mvPoly_tetration_four_eq_zero_of_eq_zero_on_Ioi P
  intro x hx
  have hPx := congrFun hP ⟨x, hx⟩
  rw [aeval_fun_real_apply, Pi.zero_apply] at hPx
  have hvec : (fun i : Fin 4 => tetrationFourIoi i ⟨x, hx⟩) =
      ![x, PiTower.tetration x 2, PiTower.tetration x 3, PiTower.tetration x 4] := by
    ext i; fin_cases i <;> rfl
  rwa [hvec] at hPx

/-- **Goal 2.3 (`algIndep_tetration_four_real`):**
`![id, fun x => PiTower.tetration x 2, fun x => PiTower.tetration x 3, fun x => PiTower.tetration x 4]`
are algebraically independent over `ℝ`. -/
theorem algIndep_tetration_four_real :
    AlgebraicIndependent ℝ
      (![(id : ℝ → ℝ),
         fun x : ℝ => PiTower.tetration x 2,
         fun x : ℝ => PiTower.tetration x 3,
         fun x : ℝ => PiTower.tetration x 4] : Fin 4 → ℝ → ℝ) := by
  rw [algebraicIndependent_iff]
  intro P hP
  apply mvPoly_tetration_four_eq_zero_of_eq_zero_on_Ioi P
  intro x _
  have hPx := congrFun hP x
  rw [aeval_fun_real_apply, Pi.zero_apply] at hPx
  have hvec :
      (fun i : Fin 4 =>
        (![(id : ℝ → ℝ),
           fun y : ℝ => PiTower.tetration y 2,
           fun y : ℝ => PiTower.tetration y 3,
           fun y : ℝ => PiTower.tetration y 4] : Fin 4 → ℝ → ℝ) i x) =
      ![x, PiTower.tetration x 2, PiTower.tetration x 3, PiTower.tetration x 4] := by
    ext i; fin_cases i <;> rfl
  rwa [hvec] at hPx

/-- Functional transcendence of `x ↦ PiTower.tetration x 4` over the `ℝ`-subalgebra generated by
`{x, x^x, ^3 x}` on `(1, ∞)`. -/
theorem transcendental_tet4_over_adjoin_tet123_Ioi :
    Transcendental
      (Algebra.adjoin ℝ
        (Set.range
          (![fun x : Set.Ioi (1 : ℝ) => (x : ℝ),
             fun x : Set.Ioi (1 : ℝ) => PiTower.tetration (x : ℝ) 2,
             fun x : Set.Ioi (1 : ℝ) => PiTower.tetration (x : ℝ) 3] :
            Fin 3 → Set.Ioi (1 : ℝ) → ℝ)))
      (fun x : Set.Ioi (1 : ℝ) => PiTower.tetration (x : ℝ) 4) := by
  classical
  let f3 : Fin 3 → Set.Ioi (1 : ℝ) → ℝ :=
    ![fun x => (x : ℝ),
      fun x => PiTower.tetration (x : ℝ) 2,
      fun x => PiTower.tetration (x : ℝ) 3]
  let f4 : Set.Ioi (1 : ℝ) → ℝ := fun x => PiTower.tetration (x : ℝ) 4
  let A := Algebra.adjoin ℝ (Set.range f3)
  let ev3 : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] (Set.Ioi (1 : ℝ) → ℝ) := MvPolynomial.aeval f3
  rintro ⟨Q, hQ_ne, hQ_eval⟩
  have hsurj : ∀ a : ↥A, ∃ q : MvPolynomial (Fin 3) ℝ, ev3 q = (a : _) := by
    intro ⟨a, ha⟩
    have hmem : a ∈ ev3.range := by
      dsimp [ev3]
      rwa [MvPolynomial.aeval_range]
    rcases hmem with ⟨q, hq⟩
    exact ⟨q, hq⟩
  choose liftPoly hliftPoly using hsurj
  let D : ℕ := Q.natDegree
  let P0 : Polynomial (MvPolynomial (Fin 3) ℝ) :=
    ∑ k ∈ Finset.range (D + 1), Polynomial.C (liftPoly (Q.coeff k)) * Polynomial.X ^ k
  have hP0_coeff : ∀ k ≤ D, P0.coeff k = liftPoly (Q.coeff k) := by
    intro k hk
    simp only [P0, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      simp [hb.symm]
    · intro hk_not
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hk_not
  have hP0_ne : P0 ≠ 0 := by
    intro h0
    have hlead : Q.coeff D ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
    have hcD := hP0_coeff D le_rfl
    rw [h0, Polynomial.coeff_zero] at hcD
    have hval := hliftPoly (Q.coeff D)
    rw [← hcD, map_zero] at hval
    exact hlead (Subtype.ext hval.symm)
  let P4 : MvPolynomial (Fin 4) ℝ := (MvPolynomial.finSuccEquiv ℝ 3).symm P0
  have hP4_ne : P4 ≠ 0 := fun h0 =>
    hP0_ne (by simpa [P4] using congrArg (MvPolynomial.finSuccEquiv ℝ 3) h0)
  let g4 : Fin 4 → Set.Ioi (1 : ℝ) → ℝ :=
    Fin.cons (α := fun _ => Set.Ioi (1 : ℝ) → ℝ) f4 f3
  have hcons_ind : AlgebraicIndependent ℝ g4 := by
    let σ : Fin 4 → Fin 4 := ![3, 0, 1, 2]
    have hσ : Function.Injective σ := by
      intro a b hab; fin_cases a <;> fin_cases b <;> revert hab <;> decide
    have hcomp := algIndep_tetration_four_Ioi.comp σ hσ
    have heq : tetrationFourIoi ∘ σ = g4 := by
      ext i x; fin_cases i <;> rfl
    rwa [heq] at hcomp
  apply hP4_ne
  apply (algebraicIndependent_iff.mp hcons_ind) P4
  ext x
  rw [aeval_fun_real_apply, Pi.zero_apply]
  have hcons_x : (fun i : Fin 4 => g4 i x) = Fin.cons (f4 x) (fun j => f3 j x) := by
    ext i; refine Fin.cases rfl (fun _ => rfl) i
  rw [hcons_x, MvPolynomial.eval_eq_eval_mv_eval']
  have h1 : MvPolynomial.finSuccEquiv ℝ 3 P4 = P0 :=
    (MvPolynomial.finSuccEquiv ℝ 3).apply_symm_apply P0
  rw [h1]
  let g : MvPolynomial (Fin 3) ℝ →+* ℝ := MvPolynomial.eval (fun j => f3 j x)
  have hmap : P0.map g =
      ∑ k ∈ Finset.range (D + 1), Polynomial.C (g (liftPoly (Q.coeff k))) * Polynomial.X ^ k := by
    simp only [P0, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X]
  have heval_sum : ∀ s : Finset ℕ,
      Polynomial.eval (f4 x)
        (∑ k ∈ s, Polynomial.C (g (liftPoly (Q.coeff k))) * Polynomial.X ^ k) =
        ∑ k ∈ s, g (liftPoly (Q.coeff k)) * (f4 x) ^ k := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, ih]
  change Polynomial.eval (f4 x) (P0.map g) = 0
  rw [hmap, heval_sum]
  have hQ_sum : Q = ∑ k ∈ Finset.range (D + 1), Polynomial.C (Q.coeff k) * Polynomial.X ^ k :=
    Polynomial.as_sum_range_C_mul_X_pow Q
  have hQ_aeval :
      (∑ k ∈ Finset.range (D + 1),
        algebraMap ↥A (Set.Ioi (1 : ℝ) → ℝ) (Q.coeff k) * f4 ^ k) = 0 := by
    have h : Polynomial.aeval f4 Q = 0 := hQ_eval
    conv_lhs at h => rw [hQ_sum]
    simpa only [map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X] using h
  have hsum_x :
      (∑ k ∈ Finset.range (D + 1), (Q.coeff k : Set.Ioi (1 : ℝ) → ℝ) x * (f4 x) ^ k) = 0 := by
    have hx := congrFun hQ_aeval x
    simp only [Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, Pi.zero_apply] at hx
    exact hx
  rw [← hsum_x]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  have hlk := congrFun (hliftPoly (Q.coeff k)) x
  dsimp [ev3, g] at hlk ⊢
  rw [aeval_fun_real_apply] at hlk
  exact hlk

/-! ## Section 3: Formal Lock-3 (`p`-adic vs Archimedean Exponential Non-Transfer) Obstruction for `t_2` -/

/-- General transcendence-basis criterion: if `IntermediateField.adjoin B (Set.range f)` for
`f : Fin m → K` has transcendence degree at least `m` over `B`, then `AlgebraicIndependent B f`. -/
theorem algIndep_of_card_le_trdeg_adjoin {B K : Type} [Field B] [Field K] [Algebra B K]
    {m : ℕ} (f : Fin m → K)
    (hle : (m : Cardinal) ≤ Algebra.trdeg B (IntermediateField.adjoin B (Set.range f))) :
    AlgebraicIndependent B f := by
  let F := IntermediateField.adjoin B (Set.range f)
  let fF : Fin m → F := fun i => ⟨f i, IntermediateField.subset_adjoin B _ ⟨i, rfl⟩⟩
  have hrange : (IntermediateField.adjoin B (Set.range fF) : IntermediateField B F) = ⊤ := by
    ext ⟨x, hx⟩
    simp only [IntermediateField.mem_top, iff_true]
    have hsub : F ≤ (IntermediateField.adjoin B (Set.range fF)).map F.val := by
      rw [IntermediateField.adjoin_le_iff]
      rintro y ⟨i, rfl⟩
      exact ⟨fF i, IntermediateField.subset_adjoin B _ ⟨i, rfl⟩, rfl⟩
    obtain ⟨⟨y, hy⟩, hy_mem, hy_eq⟩ := hsub hx
    have hxy : (⟨y, hy⟩ : F) = ⟨x, hx⟩ := Subtype.ext hy_eq
    rwa [← hxy]
  have _halg : Algebra.IsAlgebraic (Algebra.adjoin B (Set.range fF)) F := by
    constructor
    intro x
    have hx_mem : x ∈ IntermediateField.adjoin B (Set.range fF) := by
      rw [hrange]; trivial
    rw [IntermediateField.mem_adjoin_iff_div] at hx_mem
    rcases hx_mem with ⟨a, ha, b, hb, rfl⟩
    by_cases hb0 : b = 0
    · simp [hb0, isAlgebraic_zero]
    · have ha_alg : IsAlgebraic (Algebra.adjoin B (Set.range fF)) a :=
        isAlgebraic_algebraMap (R := Algebra.adjoin B (Set.range fF)) (A := F) ⟨a, ha⟩
      have hbinv_alg : IsAlgebraic (Algebra.adjoin B (Set.range fF)) b⁻¹ := by
        refine ⟨Polynomial.C ⟨b, hb⟩ * Polynomial.X - 1, ?_, ?_⟩
        · intro h0
          have h1 := congrArg (fun p : Polynomial (Algebra.adjoin B (Set.range fF)) => p.coeff 0) h0
          simp at h1
        · simp [hb0]
      simpa [div_eq_mul_inv] using ha_alg.mul hbinv_alg
  have hle' : #(Fin m) ≤ Algebra.trdeg B F := by simpa using hle
  have hbasis : IsTranscendenceBasis B fF :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite B fF hle'
  exact hbasis.1.map' (f := F.val) F.val.injective

/-- Zero-defect Schanuel up to tuple size `k` in a characteristic-zero exponential field `(K, E)`. -/
def ExpFieldSchanuelLe (K : Type) [Field K] [CharZero K] (E : K → Kˣ) (k : ℕ) : Prop :=
  ∀ (n : ℕ), n ≤ k → ∀ (lam : Fin n → K), LinearIndependent ℚ lam →
    (n : Cardinal) ≤
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          (Set.range lam ∪ Set.range (fun i => ((E (lam i) : Kˣ) : K))))

/-- **Goal 3.1 (`lock3_abstract_two_field_transfer_iff`):**
Abstract two-field Lock-3 transfer theorem over a shared algebraic base `QBar`:
Given any two characteristic-zero exponential fields `(K₁, E₁)` and `(K₂, E₂)` over `QBar` and any
`QBar`-fixing field embedding `σ : K₁ →ₐ[QBar] K₂` (matching `E(ℓ₁) = r`, `E(ℓ₂) = N`, and
commuting with `E` on `QBar`), if `E₁(β₁ * ℓ₁) = ℓ₂ / ℓ₁` holds in `(K₁, E₁)`, then the
corresponding identity `E₂(β₂ * σ ℓ₁) = σ ℓ₂ / σ ℓ₁` holds in `(K₂, E₂)` **if and only if**
`σ` preserves the exponential map at the transcendental argument `β₁ * ℓ₁`. -/
theorem lock3_abstract_two_field_transfer_iff
    {QBar K₁ K₂ : Type*} [Field QBar] [CharZero QBar]
    [Field K₁] [CharZero K₁] [Field K₂] [CharZero K₂]
    [Algebra QBar K₁] [Algebra QBar K₂]
    (σ : K₁ →ₐ[QBar] K₂)
    (E₁ : K₁ → K₁ˣ) (E₂ : K₂ → K₂ˣ)
    {β₀ : QBar} {ℓ₁ ℓ₂ : K₁} (_hℓ₁ : ℓ₁ ≠ 0)
    (_hQBar : ∀ α : QBar,
      ((E₂ (algebraMap QBar K₂ α) : K₂ˣ) : K₂) =
        σ ((E₁ (algebraMap QBar K₁ α) : K₁ˣ) : K₁))
    (hid₁ : ((E₁ (algebraMap QBar K₁ β₀ * ℓ₁) : K₁ˣ) : K₁) = ℓ₂ / ℓ₁) :
    (((E₂ (algebraMap QBar K₂ β₀ * σ ℓ₁) : K₂ˣ) : K₂) = σ ℓ₂ / σ ℓ₁) ↔
      (((E₂ (σ (algebraMap QBar K₁ β₀ * ℓ₁)) : K₂ˣ) : K₂) =
        σ ((E₁ (algebraMap QBar K₁ β₀ * ℓ₁) : K₁ˣ) : K₁)) := by
  have harg : σ (algebraMap QBar K₁ β₀ * ℓ₁) = algebraMap QBar K₂ β₀ * σ ℓ₁ := by
    rw [map_mul, AlgHom.commutes]
  have hval : σ ((E₁ (algebraMap QBar K₁ β₀ * ℓ₁) : K₁ˣ) : K₁) = σ ℓ₂ / σ ℓ₁ := by
    rw [hid₁, map_div₀]
  rw [harg, hval]

/-- The `ℚ`-subspace `algebraicClosure ℚ K` inside `K`. -/
def qbarSubmodule (K : Type*) [Field K] [CharZero K] : Submodule ℚ K where
  carrier := (algebraicClosure ℚ K : Set K)
  add_mem' ha hb := (algebraicClosure ℚ K).add_mem ha hb
  zero_mem' := (algebraicClosure ℚ K).zero_mem
  smul_mem' q x hx := by
    rw [Rat.smul_def]
    exact (algebraicClosure ℚ K).mul_mem (SubfieldClass.ratCast_mem _ q) hx

/-- The fixed `ℚ`-subspace `ℚ̄ + ℚ · ℓ₁ + ℚ · ℓ₂` on which `E₁` and `E₂` agree identically. -/
def lock3FixedSubspace (K : Type*) [Field K] [CharZero K] (ℓ₁ ℓ₂ : K) : Submodule ℚ K :=
  qbarSubmodule K ⊔ Submodule.span ℚ ({ℓ₁} : Set K) ⊔ Submodule.span ℚ ({ℓ₂} : Set K)

private theorem algIndep_qbar_pair_of_schanuelLe_two
    {K : Type} [Field K] [CharZero K] {E : K → Kˣ} (h0 : E 0 = 1)
    {r : ℚ} (hr : 1 < r) {lam β γ : K}
    (hElam : ((E lam : Kˣ) : K) = (r : K))
    (hβ_alg : IsAlgebraic ℚ β)
    (hβ_irr : ¬ ∃ q : ℚ, (q : K) = β)
    (hEβ : ((E (β * lam) : Kˣ) : K) = γ)
    (hS2 : ExpFieldSchanuelLe K E 2) :
    AlgebraicIndependent ℚ (![lam, γ] : Fin 2 → K) ∧
      AlgebraicIndependent ↥(algebraicClosure ℚ K) (![lam, γ] : Fin 2 → K) := by
  have hlam_ne : lam ≠ 0 := by
    rintro rfl
    rw [h0, Units.val_one] at hElam
    have hr1 : r = 1 := by exact_mod_cast hElam.symm
    linarith
  let u2 : Fin 2 → K := ![lam, β * lam]
  have hli2 : LinearIndependent ℚ u2 := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : ((c 0 : K) + (c 1 : K) * β) * lam = 0 := by
      have h1 : (c 0 : K) * lam + (c 1 : K) * (β * lam) = 0 := by
        simpa [u2, Fin.sum_univ_two, Rat.smul_def] using hc
      linear_combination h1
    have hlin : (c 0 : K) + (c 1 : K) * β = 0 := (mul_eq_zero.mp hsum).resolve_right hlam_ne
    have hc1 : c 1 = 0 := by
      by_contra hne
      apply hβ_irr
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
  let g2 : Fin 2 → K := ![lam, γ]
  let G2 : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range g2)
  have hlam_G2 : lam ∈ G2 := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
  have hγ_G2 : γ ∈ G2 := IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩
  have hmem2 : ∀ z ∈ G2, IsAlgebraic ↥G2 z := fun z hz =>
    isAlgebraic_algebraMap (R := ↥G2) (A := K) ⟨z, hz⟩
  have halg2 : ∀ x ∈ Set.range u2 ∪ Set.range (fun i => ((E (u2 i) : Kˣ) : K)),
      IsAlgebraic ↥G2 x := by
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact hmem2 _ hlam_G2
      · exact (hβ_alg.tower_top ↥G2).mul (hmem2 _ hlam_G2)
    · fin_cases i
      · change IsAlgebraic ↥G2 ((E lam : Kˣ) : K)
        rw [hElam]; exact hmem2 _ (SubfieldClass.ratCast_mem G2 r)
      · change IsAlgebraic ↥G2 ((E (β * lam) : Kˣ) : K)
        rw [hEβ]; exact hmem2 _ hγ_G2
  have htr_ge2 : (2 : Cardinal) ≤ Algebra.trdeg ℚ G2 :=
    (hS2 2 le_rfl u2 hli2).trans (trdeg_adjoin_le_of_forall_isAlgebraic G2 halg2)
  have hindQ : AlgebraicIndependent ℚ g2 :=
    algIndep_of_card_le_trdeg_adjoin g2 htr_ge2
  have htr_algCl :
      (2 : Cardinal) ≤
        Algebra.trdeg ↥(algebraicClosure ℚ K)
          (IntermediateField.adjoin (E := K) ↥(algebraicClosure ℚ K) (Set.range g2)) := by
    rw [PiTower.ExponentialFieldBarrier.trdeg_adjoin_algCl_eq (F := K) (Set.range g2)]
    exact htr_ge2
  exact ⟨hindQ, algIndep_of_card_le_trdeg_adjoin g2 htr_algCl⟩

private theorem beta_mul_lam_not_mem_lock3FixedSubspace
    {K : Type} [Field K] [CharZero K] {lam β γ : K}
    (hind : AlgebraicIndependent ↥(algebraicClosure ℚ K) (![lam, γ] : Fin 2 → K))
    (hβ_alg : IsAlgebraic ℚ β)
    (hβ_irr : ¬ ∃ q : ℚ, (q : K) = β) :
    β * lam ∉ lock3FixedSubspace K lam (γ * lam) := by
  intro hmem
  unfold lock3FixedSubspace at hmem
  obtain ⟨u, hu, w₂, hw₂, huw₂⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨α, hα, w₁, hw₁, hαw₁⟩ := Submodule.mem_sup.mp hu
  obtain ⟨q₁, rfl⟩ := Submodule.mem_span_singleton.mp hw₁
  obtain ⟨q₂, rfl⟩ := Submodule.mem_span_singleton.mp hw₂
  let F : IntermediateField ℚ K := algebraicClosure ℚ K
  have hαF : α ∈ F := hα
  have hβF : β ∈ F := (mem_algebraicClosure_iff (F := ℚ) (E := K)).mpr hβ_alg
  have hq₁F : (q₁ : K) ∈ F := SubfieldClass.ratCast_mem F q₁
  have hq₂F : (q₂ : K) ∈ F := SubfieldClass.ratCast_mem F q₂
  let c₀ : ↥F := ⟨α, hαF⟩
  let c₁ : ↥F := ⟨(q₁ : K) - β, F.sub_mem hq₁F hβF⟩
  let c₂ : ↥F := ⟨(q₂ : K), hq₂F⟩
  let P : MvPolynomial (Fin 2) ↥F :=
    MvPolynomial.C c₀ + MvPolynomial.C c₁ * MvPolynomial.X 0 +
      MvPolynomial.C c₂ * (MvPolynomial.X 0 * MvPolynomial.X 1)
  have heval : MvPolynomial.aeval (![lam, γ] : Fin 2 → K) P = 0 := by
    simp only [P, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    change α + ((q₁ : K) - β) * lam + (q₂ : K) * (lam * γ) = 0
    rw [← hαw₁] at huw₂
    have hrel : α + (q₁ : K) * lam + (q₂ : K) * (γ * lam) = β * lam := by
      simpa [Rat.smul_def, add_assoc] using huw₂
    linear_combination hrel
  have hP0 : P = 0 := (algebraicIndependent_iff.mp hind) P heval
  have hev00 : MvPolynomial.eval (![0, 0] : Fin 2 → ↥F) P = 0 := by rw [hP0, map_zero]
  simp only [P, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero] at hev00
  have hev10 : MvPolynomial.eval (![1, 0] : Fin 2 → ↥F) P = 0 := by rw [hP0, map_zero]
  simp only [P, hev00, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, zero_add, add_zero] at hev10
  have hsub0 : (q₁ : K) - β = 0 := congrArg Subtype.val hev10
  exact hβ_irr ⟨q₁, sub_eq_zero.mp hsub0⟩

private theorem exists_rat_linear_functional_vanishing_on_subspace
    {V : Type*} [AddCommGroup V] [Module ℚ V] (W : Submodule ℚ V) {v₀ : V} (hv₀ : v₀ ∉ W) :
    ∃ f : V →ₗ[ℚ] ℚ, (∀ w ∈ W, f w = 0) ∧ f v₀ = 1 := by
  let π : V →ₗ[ℚ] V ⧸ W := W.mkQ
  let u : V ⧸ W := π v₀
  have hu : u ≠ 0 := by
    intro h0
    exact hv₀ ((Submodule.Quotient.mk_eq_zero W).mp h0)
  let L : Submodule ℚ (V ⧸ W) := Submodule.span ℚ ({u} : Set (V ⧸ W))
  obtain ⟨C, hLC⟩ := Submodule.exists_isCompl L
  let pL : (V ⧸ W) →ₗ[ℚ] ↥L := L.projectionOnto C hLC
  let e : ℚ ≃ₗ[ℚ] ↥L := LinearEquiv.toSpanNonzeroSingleton ℚ (V ⧸ W) u hu
  let f : V →ₗ[ℚ] ℚ := e.symm.toLinearMap.comp (pL.comp π)
  refine ⟨f, ?_, ?_⟩
  · intro w hw
    have hπw : π w = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hw
    simp [f, hπw]
  · have hpL : pL u = ⟨u, Submodule.mem_span_singleton_self u⟩ :=
      Submodule.projectionOnto_apply_left hLC ⟨u, Submodule.mem_span_singleton_self u⟩
    have he1 : e 1 = ⟨u, Submodule.mem_span_singleton_self u⟩ :=
      LinearEquiv.toSpanNonzeroSingleton_one ℚ (V ⧸ W) u hu
    simp [f, u, hpL, ← he1]

private theorem exp_hom_nat_mul {K : Type*} [Field K] {E : K → Kˣ} (h0 : E 0 = 1)
    (hadd : ∀ a b : K, E (a + b) = E a * E b) (n : ℕ) (z : K) :
    ((E ((n : K) * z) : Kˣ) : K) = ((E z : Kˣ) : K) ^ n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have hsplit : ((n + 1 : ℕ) : K) * z = (n : K) * z + z := by push_cast; ring
    rw [hsplit, hadd, Units.val_mul, ih, pow_succ]

/-- **Goal 3.2 (`lock3_same_field_non_transfer_general_nat`):**
For every `N : ℕ` (`2 ≤ N`) and non-integer rational `r > 1` (`r.den ≠ 1`), there exists a
countable algebraically closed characteristic-zero field `K`, two surjective exponential
homomorphisms `E₁, E₂ : K → Kˣ` with cyclic kernels, logarithms `ℓ₁, ℓ₂ : K` (`ℓ₁ ≠ 0`), and
an algebraic irrational `β ∈ algebraicClosure ℚ K` (`β ∉ ℚ`) such that:
1. `(K, E₁)` satisfies the classical transcendence suite (`HermiteLindemann`, `GelfondSchneider`,
   `Baker`, `SixExponentials`, `StrongFourExpFull`, `AIL`, `ExpFieldSchanuelLe K E₁ 2`);
2. `E₁` and `E₂` agree identically on all of `algebraicClosure ℚ K` (`ℚ̄`), and also agree at
   `ℓ₁`, `ℓ₂`, and `(r : K) * ℓ₁`, with `Eᵢ ℓ₁ = r`, `Eᵢ ℓ₂ = N`, and `Eᵢ ((r : K) * ℓ₁) = β`;
3. `β * ℓ₁` is transcendental over `ℚ`, and in `(K, E₁)` both `E₁ (β * ℓ₁) = ℓ₂ / ℓ₁` and
   `^4_{E₁} r = N` hold (`E₁ (E₁ (β * ℓ₁) * ℓ₁) = N`);
4. In `(K, E₂)` (on the exact same field `K` fixing `ℚ̄`), both `E₂ (β * ℓ₁) ≠ ℓ₂ / ℓ₁` and
   `^4_{E₂} r ≠ N` (`E₂ (E₂ (β * ℓ₁) * ℓ₁) ≠ N`) hold. -/
theorem lock3_same_field_non_transfer_general_nat
    {N : ℕ} (hN : 2 ≤ N) {r : ℚ} (hr : 1 < r) (hden : r.den ≠ 1) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E₁ E₂ : K → Kˣ) (τ₁ τ₂ ℓ₁ ℓ₂ β : K),
      E₁ 0 = 1 ∧ (∀ a b : K, E₁ (a + b) = E₁ a * E₁ b) ∧ Function.Surjective E₁ ∧
      E₂ 0 = 1 ∧ (∀ a b : K, E₂ (a + b) = E₂ a * E₂ b) ∧ Function.Surjective E₂ ∧
      (∀ z : K, E₁ z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ₁) ∧
      (∀ z : K, E₂ z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ₂) ∧
      SatisfiesStrongFourExpFull K E₁ ∧ SatisfiesSixExp K E₁ ∧
      SatisfiesGelfondSchneider K E₁ ∧ SatisfiesHermiteLindemann K E₁ ∧
      ExpFieldSchanuelLe K E₁ 2 ∧
      ℓ₁ ≠ 0 ∧ β ∈ algebraicClosure ℚ K ∧ ¬ (∃ q : ℚ, (q : K) = β) ∧
      Transcendental ℚ ℓ₁ ∧ Transcendental ℚ (β * ℓ₁) ∧
      (∀ x ∈ algebraicClosure ℚ K, E₁ x = E₂ x) ∧
      ((E₁ ℓ₁ : Kˣ) : K) = (r : K) ∧ ((E₂ ℓ₁ : Kˣ) : K) = (r : K) ∧
      ((E₁ ℓ₂ : Kˣ) : K) = (N : K) ∧ ((E₂ ℓ₂ : Kˣ) : K) = (N : K) ∧
      ((E₁ ((r : K) * ℓ₁) : Kˣ) : K) = β ∧ ((E₂ ((r : K) * ℓ₁) : Kˣ) : K) = β ∧
      ((E₁ (β * ℓ₁) : Kˣ) : K) = ℓ₂ / ℓ₁ ∧
      ((E₁ (((E₁ (β * ℓ₁) : Kˣ) : K) * ℓ₁) : Kˣ) : K) = (N : K) ∧
      ((E₂ (β * ℓ₁) : Kˣ) : K) ≠ ℓ₂ / ℓ₁ ∧
      ((E₂ (((E₂ (β * ℓ₁) : Kˣ) : K) * ℓ₁) : Kˣ) : K) ≠ (N : K) := by
  have hnint : ¬ ∃ m : ℤ, r = (m : ℚ) := (rat_den_ne_one_iff_not_int r).mp hden
  have hNZ : (2 : ℤ) ≤ (N : ℤ) := by omega
  obtain ⟨K, i1, i2, i3, i4, E₁, τ₁, lam, β, γ, h0, hadd, hsurj, _hτ, hβ, hβirr, hγ,
    hE1, hE2, hE3, hE4Z, hker, hS4F, _hS4, _h4, _h5, h6, _hLWQ, _hLW, hAIL, _hT1, _hT0, hUp2⟩ :=
    lock1_strongFourExp_insufficient_for_tet4_rat r hr hnint (N : ℤ) hNZ
  obtain ⟨_, hHL, hGS, _, _, _, _⟩ := fullSuite_of_satisfiesAIL hadd hAIL
  have hSle2 : ExpFieldSchanuelLe K E₁ 2 := hUp2
  have hE4 : ((E₁ (γ * lam) : Kˣ) : K) = (N : K) := by simpa using hE4Z
  let ℓ₁ : K := lam
  let ℓ₂ : K := γ * lam
  have hℓ₁_ne : ℓ₁ ≠ 0 := by
    rintro hzero
    dsimp [ℓ₁] at hzero
    rw [hzero, h0, Units.val_one] at hE1
    have hr1 : r = 1 := by exact_mod_cast hE1.symm
    linarith
  have hβ_ne : β ≠ 0 := by
    intro h0β
    exact hβirr ⟨0, by simp [h0β]⟩
  obtain ⟨hindQ, hindQBar⟩ :=
    algIndep_qbar_pair_of_schanuelLe_two h0 hr hE1 hβ hβirr hE3 hSle2
  have hℓ₁_tr : Transcendental ℚ ℓ₁ := hindQ.transcendental 0
  have hβℓ₁_tr : Transcendental ℚ (β * ℓ₁) := by
    intro halg_prod
    apply hℓ₁_tr
    have hℓ₁_eq : ℓ₁ = β⁻¹ * (β * ℓ₁) := by
      rw [← mul_assoc, inv_mul_cancel₀ hβ_ne, one_mul]
    rw [hℓ₁_eq]
    exact hβ.inv.mul halg_prod
  have hnot_mem : β * ℓ₁ ∉ lock3FixedSubspace K ℓ₁ ℓ₂ :=
    beta_mul_lam_not_mem_lock3FixedSubspace hindQBar hβ hβirr
  obtain ⟨f, hf_zero, hf_one⟩ :=
    exists_rat_linear_functional_vanishing_on_subspace (lock3FixedSubspace K ℓ₁ ℓ₂) hnot_mem
  have hℓ₁_mem : ℓ₁ ∈ lock3FixedSubspace K ℓ₁ ℓ₂ :=
    Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self ℓ₁))
  have hℓ₂_mem : ℓ₂ ∈ lock3FixedSubspace K ℓ₁ ℓ₂ :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self ℓ₂)
  have hf_ℓ₁ : f ℓ₁ = 0 := hf_zero ℓ₁ hℓ₁_mem
  have hf_ℓ₂ : f ℓ₂ = 0 := hf_zero ℓ₂ hℓ₂_mem
  let φ : K → K := fun x => x + (f x : K) * ℓ₁
  let ψ : K → K := fun x => x - (f x : K) * ℓ₁
  have hφ_zero : φ 0 = 0 := by simp [φ]
  have hφ_add : ∀ a b : K, φ (a + b) = φ a + φ b := by
    intro a b
    simp only [φ, map_add, Rat.cast_add]
    ring
  have hf_mul_ℓ₁ : ∀ q : ℚ, f ((q : K) * ℓ₁) = 0 := by
    intro q
    have hsmul : (q : K) * ℓ₁ = q • ℓ₁ := (Rat.smul_def q ℓ₁).symm
    rw [hsmul, f.map_smul, hf_ℓ₁, smul_zero]
  have hψ_φ : ∀ x : K, ψ (φ x) = x := by
    intro x
    have hfx : f (φ x) = f x := by
      dsimp [φ]
      rw [map_add, hf_mul_ℓ₁ (f x), add_zero]
    dsimp [ψ]
    rw [hfx]
    dsimp [φ]
    ring
  have hφ_ψ : ∀ x : K, φ (ψ x) = x := by
    intro x
    have hfx : f (ψ x) = f x := by
      dsimp [ψ]
      rw [map_sub, hf_mul_ℓ₁ (f x), sub_zero]
    dsimp [φ]
    rw [hfx]
    dsimp [ψ]
    ring
  let E₂ : K → Kˣ := fun x => E₁ (φ x)
  let τ₂ : K := ψ τ₁
  have hE₂_zero : E₂ 0 = 1 := by simp [E₂, hφ_zero, h0]
  have hE₂_add : ∀ a b : K, E₂ (a + b) = E₂ a * E₂ b := by
    intro a b
    simp [E₂, hφ_add, hadd]
  have hE₂_surj : Function.Surjective E₂ := by
    intro u
    obtain ⟨z, hz⟩ := hsurj u
    exact ⟨ψ z, by simp [E₂, hφ_ψ, hz]⟩
  have hψ_int_mul : ∀ (k : ℤ) (z : K), ψ ((k : K) * z) = (k : K) * ψ z := by
    intro k z
    have hsmul : (k : K) * z = (k : ℚ) • z := by
      rw [Rat.smul_def, Rat.cast_intCast]
    have hf_kz : f ((k : K) * z) = (k : ℚ) * f z := by
      rw [hsmul, f.map_smul, smul_eq_mul]
    dsimp [ψ]
    rw [hf_kz, Rat.cast_mul, Rat.cast_intCast]
    ring
  have hφ_int_mul : ∀ (k : ℤ) (z : K), φ ((k : K) * z) = (k : K) * φ z := by
    intro k z
    have hsmul : (k : K) * z = (k : ℚ) • z := by
      rw [Rat.smul_def, Rat.cast_intCast]
    have hf_kz : f ((k : K) * z) = (k : ℚ) * f z := by
      rw [hsmul, f.map_smul, smul_eq_mul]
    dsimp [φ]
    rw [hf_kz, Rat.cast_mul, Rat.cast_intCast]
    ring
  have hE₂_ker : ∀ z : K, E₂ z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ₂ := by
    intro z
    simp only [E₂, hker]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have h1 := congrArg ψ hk
      rwa [hψ_φ, hψ_int_mul] at h1
    · rintro ⟨k, rfl⟩
      refine ⟨k, ?_⟩
      rw [hφ_int_mul, hφ_ψ]
  have hagree_qbar : ∀ x ∈ algebraicClosure ℚ K, E₁ x = E₂ x := by
    intro x hx
    have hx_mem : x ∈ lock3FixedSubspace K ℓ₁ ℓ₂ :=
      Submodule.mem_sup_left (Submodule.mem_sup_left hx)
    simp [E₂, φ, hf_zero x hx_mem]
  have hE₂_ℓ₁ : ((E₂ ℓ₁ : Kˣ) : K) = (r : K) := by
    simp [E₂, φ, hf_ℓ₁, ℓ₁, hE1]
  have hE₂_ℓ₂ : ((E₂ ℓ₂ : Kˣ) : K) = (N : K) := by
    simp [E₂, φ, hf_ℓ₂, ℓ₂, hE4]
  have hE₂_rℓ₁ : ((E₂ ((r : K) * ℓ₁) : Kˣ) : K) = β := by
    simp [E₂, φ, hf_mul_ℓ₁ r, ℓ₁, hE2]
  have hdiv_eq_γ : ℓ₂ / ℓ₁ = γ := mul_div_cancel_right₀ γ hℓ₁_ne
  have hid₁ : ((E₁ (β * ℓ₁) : Kˣ) : K) = ℓ₂ / ℓ₁ := by
    rw [hdiv_eq_γ]
    exact hE3
  have htet4_E₁ : ((E₁ (((E₁ (β * ℓ₁) : Kˣ) : K) * ℓ₁) : Kˣ) : K) = (N : K) := by
    rw [hE3]
    exact hE4
  have hγ₂_eq : ((E₂ (β * ℓ₁) : Kˣ) : K) = γ * (r : K) := by
    have hφ_β : φ (β * ℓ₁) = β * ℓ₁ + ℓ₁ := by
      simp [φ, hf_one]
    rw [show E₂ (β * ℓ₁) = E₁ (φ (β * ℓ₁)) from rfl, hφ_β, hadd, Units.val_mul, hE3, hE1]
  have hid₂_ne : ((E₂ (β * ℓ₁) : Kˣ) : K) ≠ ℓ₂ / ℓ₁ := by
    rw [hγ₂_eq, hdiv_eq_γ]
    intro heq
    have hγ_ne : γ ≠ 0 := by
      intro h0γ
      exact hγ (h0γ ▸ isAlgebraic_zero)
    have hr1 : (r : K) = 1 := mul_left_cancel₀ hγ_ne (heq.trans (mul_one γ).symm)
    have hr1Q : r = 1 := by exact_mod_cast hr1
    linarith
  have htet4_E₂_ne : ((E₂ (((E₂ (β * ℓ₁) : Kˣ) : K) * ℓ₁) : Kˣ) : K) ≠ (N : K) := by
    rw [hγ₂_eq]
    have hmul_ℓ₂ : (γ * (r : K)) * ℓ₁ = (r : K) * ℓ₂ := by
      dsimp [ℓ₂]; ring
    have hf_rℓ₂ : f ((r : K) * ℓ₂) = 0 := by
      have hsmul : (r : K) * ℓ₂ = r • ℓ₂ := (Rat.smul_def r ℓ₂).symm
      rw [hsmul, f.map_smul, hf_ℓ₂, smul_zero]
    have hE₂_val : ((E₂ ((γ * (r : K)) * ℓ₁) : Kˣ) : K) = ((E₁ ((r : K) * ℓ₂) : Kˣ) : K) := by
      rw [hmul_ℓ₂]
      simp [E₂, φ, hf_rℓ₂]
    rw [hE₂_val]
    intro hbad
    let a : ℕ := r.num.toNat
    let b : ℕ := r.den
    have hb_pos : 0 < b := r.pos
    have hr0 : (0 : ℚ) < r := zero_lt_one.trans hr
    have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr0
    have hrb_eq_a : (b : K) * (r : K) = (a : K) := by
      have hQ : (b : ℚ) * r = (a : ℚ) := by
        have h1 : r * (b : ℚ) = (r.num : ℚ) := Rat.mul_den_eq_num r
        have h2 : (a : ℤ) = r.num := Int.toNat_of_nonneg hnum_pos.le
        calc (b : ℚ) * r = r * (b : ℚ) := mul_comm _ _
          _ = (r.num : ℚ) := h1
          _ = (a : ℚ) := by exact_mod_cast h2.symm
      exact_mod_cast hQ
    have hba : b < a := by
      have hQ : (b : ℚ) < (a : ℚ) := by
        calc (b : ℚ) = (b : ℚ) * 1 := (mul_one _).symm
          _ < (b : ℚ) * r := mul_lt_mul_of_pos_left hr (Nat.cast_pos.mpr hb_pos)
          _ = (a : ℚ) := by
            have h1 : r * (b : ℚ) = (r.num : ℚ) := Rat.mul_den_eq_num r
            have h2 : (a : ℤ) = r.num := Int.toNat_of_nonneg hnum_pos.le
            calc (b : ℚ) * r = r * (b : ℚ) := mul_comm _ _
              _ = (r.num : ℚ) := h1
              _ = (a : ℚ) := by exact_mod_cast h2.symm
      exact_mod_cast hQ
    have harg_eq : (b : K) * ((r : K) * ℓ₂) = (a : K) * ℓ₂ := by
      calc (b : K) * ((r : K) * ℓ₂) = ((b : K) * (r : K)) * ℓ₂ := by ring
        _ = (a : K) * ℓ₂ := by rw [hrb_eq_a]
    have hpow_b : ((E₁ ((b : K) * ((r : K) * ℓ₂)) : Kˣ) : K) = (N : K) ^ b := by
      rw [exp_hom_nat_mul h0 hadd b ((r : K) * ℓ₂), hbad]
    have hpow_a : ((E₁ ((a : K) * ℓ₂) : Kˣ) : K) = (N : K) ^ a := by
      rw [exp_hom_nat_mul h0 hadd a ℓ₂, hE4]
    rw [harg_eq] at hpow_b
    have hNpow_K : ((N ^ b : ℕ) : K) = ((N ^ a : ℕ) : K) := by
      push_cast
      exact hpow_b.symm.trans hpow_a
    have hNpow : N ^ b = N ^ a := Nat.cast_injective hNpow_K
    have hlt_pow : N ^ b < N ^ a := Nat.pow_lt_pow_right (by omega : 1 < N) hba
    omega
  exact ⟨K, i1, i2, i3, i4, E₁, E₂, τ₁, τ₂, ℓ₁, ℓ₂, β,
    h0, hadd, hsurj, hE₂_zero, hE₂_add, hE₂_surj, hker, hE₂_ker,
    hS4F, h6, hGS, hHL, hSle2,
    hℓ₁_ne, (mem_algebraicClosure_iff (F := ℚ) (E := K)).mpr hβ, hβirr,
    hℓ₁_tr, hβℓ₁_tr, hagree_qbar,
    hE1, hE₂_ℓ₁, hE4, hE₂_ℓ₂, hE2, hE₂_rℓ₁,
    hid₁, htet4_E₁, hid₂_ne, htet4_E₂_ne⟩

/-- **Goal 3.3 (`lock3_same_field_non_transfer_t2`):**
Lock-3 separation theorem specialized to `t_2` (`N = 2`): for every non-integer rational `r > 1`,
there exist two surjective exponential structures `(K, E₁)` and `(K, E₂)` on the same countable
algebraically closed characteristic-zero field `K` agreeing identically on `algebraicClosure ℚ K`
and matching `E(ℓ₁) = r`, `E(ℓ₂) = 2`, `E(r * ℓ₁) = β ∈ ℚ̄ \ ℚ`, such that `E₁(β * ℓ₁) = ℓ₂ / ℓ₁`
and `^4_{E₁} r = 2` hold while `E₂(β * ℓ₁) ≠ ℓ₂ / ℓ₁` and `^4_{E₂} r ≠ 2`. -/
theorem lock3_same_field_non_transfer_t2
    {r : ℚ} (hr : 1 < r) (hden : r.den ≠ 1) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E₁ E₂ : K → Kˣ) (ℓ₁ ℓ₂ β : K),
      E₁ 0 = 1 ∧ (∀ a b : K, E₁ (a + b) = E₁ a * E₁ b) ∧ Function.Surjective E₁ ∧
      E₂ 0 = 1 ∧ (∀ a b : K, E₂ (a + b) = E₂ a * E₂ b) ∧ Function.Surjective E₂ ∧
      ℓ₁ ≠ 0 ∧ β ∈ algebraicClosure ℚ K ∧ ¬ (∃ q : ℚ, (q : K) = β) ∧
      (∀ x ∈ algebraicClosure ℚ K, E₁ x = E₂ x) ∧
      ((E₁ ℓ₁ : Kˣ) : K) = (r : K) ∧ ((E₂ ℓ₁ : Kˣ) : K) = (r : K) ∧
      ((E₁ ℓ₂ : Kˣ) : K) = (2 : K) ∧ ((E₂ ℓ₂ : Kˣ) : K) = (2 : K) ∧
      ((E₁ ((r : K) * ℓ₁) : Kˣ) : K) = β ∧ ((E₂ ((r : K) * ℓ₁) : Kˣ) : K) = β ∧
      ((E₁ (β * ℓ₁) : Kˣ) : K) = ℓ₂ / ℓ₁ ∧
      ((E₁ (((E₁ (β * ℓ₁) : Kˣ) : K) * ℓ₁) : Kˣ) : K) = (2 : K) ∧
      ((E₂ (β * ℓ₁) : Kˣ) : K) ≠ ℓ₂ / ℓ₁ ∧
      ((E₂ (((E₂ (β * ℓ₁) : Kˣ) : K) * ℓ₁) : Kˣ) : K) ≠ (2 : K) := by
  obtain ⟨K, i1, i2, i3, i4, E₁, E₂, _, _, ℓ₁, ℓ₂, β,
    h0₁, hadd₁, hsurj₁, h0₂, hadd₂, hsurj₂, _, _, _, _, _, _, _,
    hℓ₁, hβ_mem, hβ_irr, _, _, hagree,
    hE₁_ℓ₁, hE₂_ℓ₁, hE₁_ℓ₂, hE₂_ℓ₂, hE₁_rℓ₁, hE₂_rℓ₁,
    hid₁, htet4_1, hid₂, htet4_2⟩ :=
    lock3_same_field_non_transfer_general_nat (N := 2) le_rfl hr hden
  exact ⟨K, i1, i2, i3, i4, E₁, E₂, ℓ₁, ℓ₂, β,
    h0₁, hadd₁, hsurj₁, h0₂, hadd₂, hsurj₂,
    hℓ₁, hβ_mem, hβ_irr, hagree,
    hE₁_ℓ₁, hE₂_ℓ₁, by simpa using hE₁_ℓ₂, by simpa using hE₂_ℓ₂,
    hE₁_rℓ₁, hE₂_rℓ₁, hid₁, by simpa using htet4_1, hid₂, by simpa using htet4_2⟩

/-- **Goal 3.4 (`lock3_two_exp_fields_sharing_qbar_non_transfer_t2`):**
Two-field `(K₁, E₁)` vs `(K₂, E₂)` formulation of Lock-3 over a shared algebraically closed
characteristic-zero base `QBar` connected by a `QBar`-fixing field isomorphism `σ : K₁ ≃ₐ[QBar] K₂`:
even when `σ` intertwines `E₁` and `E₂` on all of `QBar` and matches `E(ℓ₁) = r`, `E(ℓ₂) = 2`,
and `E(r * ℓ₁) = β ∈ QBar \ ℚ`, `E₁(β * ℓ₁) = ℓ₂ / ℓ₁` and `^4_{E₁} r = 2` hold in `(K₁, E₁)`
while `E₂(β * σ ℓ₁) ≠ σ ℓ₂ / σ ℓ₁` and `^4_{E₂} r ≠ 2` in `(K₂, E₂)`. -/
theorem lock3_two_exp_fields_sharing_qbar_non_transfer_t2
    {r : ℚ} (hr : 1 < r) (hden : r.den ≠ 1) :
    ∃ (QBar K₁ K₂ : Type) (_ : Field QBar) (_ : CharZero QBar) (_ : Algebra.IsAlgebraic ℚ QBar)
      (_ : Field K₁) (_ : CharZero K₁) (_ : IsAlgClosed K₁)
      (_ : Field K₂) (_ : CharZero K₂) (_ : IsAlgClosed K₂)
      (_ : Algebra QBar K₁) (_ : Algebra QBar K₂)
      (σ : K₁ ≃ₐ[QBar] K₂) (E₁ : K₁ → K₁ˣ) (E₂ : K₂ → K₂ˣ)
      (β₀ : QBar) (ℓ₁ ℓ₂ : K₁),
      E₁ 0 = 1 ∧ (∀ a b : K₁, E₁ (a + b) = E₁ a * E₁ b) ∧
      E₂ 0 = 1 ∧ (∀ a b : K₂, E₂ (a + b) = E₂ a * E₂ b) ∧
      ℓ₁ ≠ 0 ∧ ¬ (∃ q : ℚ, (q : QBar) = β₀) ∧
      (∀ α : QBar,
        ((E₂ (algebraMap QBar K₂ α) : K₂ˣ) : K₂) =
          σ ((E₁ (algebraMap QBar K₁ α) : K₁ˣ) : K₁)) ∧
      ((E₁ ℓ₁ : K₁ˣ) : K₁) = (r : K₁) ∧ ((E₂ (σ ℓ₁) : K₂ˣ) : K₂) = (r : K₂) ∧
      ((E₁ ℓ₂ : K₁ˣ) : K₁) = (2 : K₁) ∧ ((E₂ (σ ℓ₂) : K₂ˣ) : K₂) = (2 : K₂) ∧
      ((E₁ (algebraMap QBar K₁ β₀ * ℓ₁) : K₁ˣ) : K₁) = ℓ₂ / ℓ₁ ∧
      ((E₁ (((E₁ (algebraMap QBar K₁ β₀ * ℓ₁) : K₁ˣ) : K₁) * ℓ₁) : K₁ˣ) : K₁) = (2 : K₁) ∧
      ((E₂ (algebraMap QBar K₂ β₀ * σ ℓ₁) : K₂ˣ) : K₂) ≠ σ ℓ₂ / σ ℓ₁ ∧
      ((E₂ (((E₂ (algebraMap QBar K₂ β₀ * σ ℓ₁) : K₂ˣ) : K₂) * σ ℓ₁) : K₂ˣ) : K₂) ≠ (2 : K₂) := by
  obtain ⟨K, iF, iCZ, iAC, _, E₁, E₂, ℓ₁, ℓ₂, β,
    h0₁, hadd₁, _, h0₂, hadd₂, _, hℓ₁, hβ_mem, hβ_irr, hagree,
    hE₁_ℓ₁, hE₂_ℓ₁, hE₁_ℓ₂, hE₂_ℓ₂, _, _, hid₁, htet4_1, hid₂, htet4_2⟩ :=
    lock3_same_field_non_transfer_t2 hr hden
  let QBar : Type := ↥(algebraicClosure ℚ K)
  let β₀ : QBar := ⟨β, hβ_mem⟩
  have hβ₀_irr : ¬ ∃ q : ℚ, (q : QBar) = β₀ := by
    rintro ⟨q, hq⟩
    exact hβ_irr ⟨q, congrArg Subtype.val hq⟩
  refine ⟨QBar, K, K, inferInstance, inferInstance, algebraicClosure.isAlgebraic ℚ K,
    iF, iCZ, iAC, iF, iCZ, iAC, inferInstance, inferInstance,
    AlgEquiv.refl, E₁, E₂, β₀, ℓ₁, ℓ₂,
    h0₁, hadd₁, h0₂, hadd₂, hℓ₁, hβ₀_irr, ?_,
    hE₁_ℓ₁, hE₂_ℓ₁, hE₁_ℓ₂, hE₂_ℓ₂, hid₁, htet4_1, hid₂, htet4_2⟩
  intro α
  exact (congrArg Units.val (hagree α.1 α.2)).symm

/-! ## Section 4: Mandatory O3 Controls -/

/-- **Goal 4.1 (`o3_control_r_two_N_65536_fails_mulIndep`):**
At integer `r = 2` (`(2 : ℚ).den = 1`) and `N = 65536 = ^4 2`:
- `PiTower.tetration 2 4 = 65536`;
- Multiplicative independence over `ℤ` fails (`2 ^ 16 * 65536 ^ (-1) = 1`);
- `Real.log 65536 / Real.log 2 = 16 ∈ ℚ` (neither irrational nor transcendental);
- `(^3 2) ^ (^3 2) = 16 ^ 16` and `65536 ^ (^3 2) = 65536 ^ 16` are rational integers, confirming
  that `r.den ≠ 1` is strictly necessary throughout Section 1. -/
theorem o3_control_r_two_N_65536_fails_mulIndep :
    (2 : ℚ).den = 1 ∧
      PiTower.tetration ((2 : ℚ) : ℝ) 4 = (65536 : ℝ) ∧
      ((2 : ℝ) ^ (16 : ℤ) * (65536 : ℝ) ^ (-1 : ℤ) = 1 ∧ (16 : ℤ) ≠ 0) ∧
      ¬ (∀ a b : ℤ, (2 : ℝ) ^ a * (65536 : ℝ) ^ b = 1 → a = 0 ∧ b = 0) ∧
      Real.log (65536 : ℝ) / Real.log ((2 : ℚ) : ℝ) = 16 ∧
      ¬ Irrational (Real.log (65536 : ℝ) / Real.log ((2 : ℚ) : ℝ)) ∧
      ¬ Transcendental ℚ (Real.log (65536 : ℝ) / Real.log ((2 : ℚ) : ℝ)) ∧
      ¬ Transcendental ℚ ((PiTower.tetration ((2 : ℚ) : ℝ) 3) ^
          (PiTower.tetration ((2 : ℚ) : ℝ) 3)) ∧
      ¬ (Transcendental ℚ ((65536 : ℝ) ^ PiTower.tetration ((2 : ℚ) : ℝ) 3) ∨
          Transcendental ℚ ((65536 : ℝ) ^ (PiTower.tetration ((2 : ℚ) : ℝ) 3 ^ 2))) := by
  have hden : (2 : ℚ).den = 1 := rfl
  have htet4 : PiTower.tetration ((2 : ℚ) : ℝ) 4 = (65536 : ℝ) := by
    simpa using tetration_two_four_eq
  have hrel : (2 : ℝ) ^ (16 : ℤ) * (65536 : ℝ) ^ (-1 : ℤ) = 1 := by norm_num
  have hnot_indep : ¬ (∀ a b : ℤ, (2 : ℝ) ^ a * (65536 : ℝ) ^ b = 1 → a = 0 ∧ b = 0) := by
    intro hall
    exact absurd (hall 16 (-1) hrel).1 (by omega)
  have hlog2_ne : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hlog_ratio : Real.log (65536 : ℝ) / Real.log ((2 : ℚ) : ℝ) = 16 := by
    have h65536 : (65536 : ℝ) = (2 : ℝ) ^ (16 : ℕ) := by norm_num
    simp only [Rat.cast_ofNat]
    rw [h65536, Real.log_pow, Nat.cast_ofNat, mul_div_cancel_right₀ _ hlog2_ne]
  have hnot_irr : ¬ Irrational (Real.log (65536 : ℝ) / Real.log ((2 : ℚ) : ℝ)) := by
    rw [hlog_ratio]
    intro hirr
    exact hirr ⟨16, by norm_num⟩
  have hnot_tr : ¬ Transcendental ℚ (Real.log (65536 : ℝ) / Real.log ((2 : ℚ) : ℝ)) := by
    rw [hlog_ratio]
    intro htr
    exact htr (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (16 : ℚ)))
  have htet2 : PiTower.tetration (2 : ℝ) 2 = 4 := by
    rw [PiTower.tetration_two, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have htet3 : PiTower.tetration ((2 : ℚ) : ℝ) 3 = 16 := by
    simp only [Rat.cast_ofNat]
    rw [PiTower.tetration_succ, htet2, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hnat_rpow_alg : ∀ (a k : ℕ), IsAlgebraic ℚ ((a : ℝ) ^ (k : ℝ)) := by
    intro a k
    rw [Real.rpow_natCast, ← Nat.cast_pow]
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) ((a ^ k : ℕ) : ℚ))
  have hnot_tr_tet3 :
      ¬ Transcendental ℚ ((PiTower.tetration ((2 : ℚ) : ℝ) 3) ^
          (PiTower.tetration ((2 : ℚ) : ℝ) 3)) := by
    rw [htet3]
    intro htr
    exact htr (by simpa using hnat_rpow_alg 16 16)
  have hnot_tr_pair :
      ¬ (Transcendental ℚ ((65536 : ℝ) ^ PiTower.tetration ((2 : ℚ) : ℝ) 3) ∨
          Transcendental ℚ ((65536 : ℝ) ^ (PiTower.tetration ((2 : ℚ) : ℝ) 3 ^ 2))) := by
    rw [htet3]
    rintro (h1 | h2)
    · exact h1 (by simpa using hnat_rpow_alg 65536 16)
    · rw [show (16 : ℝ) ^ 2 = ((256 : ℕ) : ℝ) by norm_num] at h2
      exact h2 (by simpa using hnat_rpow_alg 65536 256)
  exact ⟨hden, htet4, ⟨hrel, by omega⟩, hnot_indep, hlog_ratio,
    hnot_irr, hnot_tr, hnot_tr_tet3, hnot_tr_pair⟩

/-- **Goal 4.2 (`o3_control_superRoot4_nat_duality`):**
For every `N : ℕ` with `2 ≤ N`, the true real fourth super-root `superRoot4 (N : ℝ)` satisfies
`1 < superRoot4 (N : ℝ)`, `PiTower.tetration (superRoot4 (N : ℝ)) 4 = (N : ℝ)`, and the exact
self-tower duality
`(N : ℝ) ^ ((superRoot4 (N : ℝ)) ^ (superRoot4 (N : ℝ))) = (PiTower.tetration (superRoot4 (N : ℝ)) 3) ^ (PiTower.tetration (superRoot4 (N : ℝ)) 3)`
together with all integer-power shift identities. -/
theorem o3_control_superRoot4_nat_duality {N : ℕ} (hN : 2 ≤ N) :
    1 < superRoot4 (N : ℝ) ∧
      PiTower.tetration (superRoot4 (N : ℝ)) 4 = (N : ℝ) ∧
      (N : ℝ) ^ ((superRoot4 (N : ℝ)) ^ (superRoot4 (N : ℝ))) =
        (PiTower.tetration (superRoot4 (N : ℝ)) 3) ^
          (PiTower.tetration (superRoot4 (N : ℝ)) 3) ∧
      (∀ k : ℤ,
        (N : ℝ) ^ (PiTower.tetration (superRoot4 (N : ℝ)) 3 ^ k) =
          (superRoot4 (N : ℝ)) ^ (PiTower.tetration (superRoot4 (N : ℝ)) 3 ^ (k + 1))) := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by
    have : 1 < N := by omega
    exact_mod_cast this
  obtain ⟨ht1, hteq⟩ := superRoot4_spec hN1
  exact ⟨ht1, hteq,
    tet4_eq_real_implies_self_tower_duality ht1 hteq,
    tet4_eq_real_implies_rpow_tet3_zpow ht1 hteq⟩

/-- **Goal 4.3 (`o3_control_lock3_transfers_when_exp_preserved`):**
Positive control for Lock-3 (`lock3_abstract_two_field_transfer_iff`): when `σ : K₁ →ₐ[QBar] K₂`
DOES preserve the exponential map at the transcendental point `β₁ * ℓ₁` (and `E₂ (σ ℓ₂) = N`),
both `E₂ (β₂ * σ ℓ₁) = σ ℓ₂ / σ ℓ₁` and `^4_{E₂} r = N` transfer cleanly to `(K₂, E₂)`. -/
theorem o3_control_lock3_transfers_when_exp_preserved
    {QBar K₁ K₂ : Type*} [Field QBar] [CharZero QBar]
    [Field K₁] [CharZero K₁] [Field K₂] [CharZero K₂]
    [Algebra QBar K₁] [Algebra QBar K₂]
    (σ : K₁ →ₐ[QBar] K₂)
    (E₁ : K₁ → K₁ˣ) (E₂ : K₂ → K₂ˣ)
    {N : ℕ} {β₀ : QBar} {ℓ₁ ℓ₂ : K₁} (hℓ₁ : ℓ₁ ≠ 0)
    (hQBar : ∀ α : QBar,
      ((E₂ (algebraMap QBar K₂ α) : K₂ˣ) : K₂) =
        σ ((E₁ (algebraMap QBar K₁ α) : K₁ˣ) : K₁))
    (hE₂_ℓ₂ : ((E₂ (σ ℓ₂) : K₂ˣ) : K₂) = (N : K₂))
    (hid₁ : ((E₁ (algebraMap QBar K₁ β₀ * ℓ₁) : K₁ˣ) : K₁) = ℓ₂ / ℓ₁)
    (hpres : ((E₂ (σ (algebraMap QBar K₁ β₀ * ℓ₁)) : K₂ˣ) : K₂) =
        σ ((E₁ (algebraMap QBar K₁ β₀ * ℓ₁) : K₁ˣ) : K₁)) :
    ((E₂ (algebraMap QBar K₂ β₀ * σ ℓ₁) : K₂ˣ) : K₂) = σ ℓ₂ / σ ℓ₁ ∧
      ((E₂ (((E₂ (algebraMap QBar K₂ β₀ * σ ℓ₁) : K₂ˣ) : K₂) * σ ℓ₁) : K₂ˣ) : K₂) = (N : K₂) := by
  have hid₂ := (lock3_abstract_two_field_transfer_iff σ E₁ E₂ hℓ₁ hQBar hid₁).mpr hpres
  have hσℓ₁_ne : σ ℓ₁ ≠ 0 := map_ne_zero_iff σ σ.injective |>.mpr hℓ₁
  refine ⟨hid₂, ?_⟩
  rw [hid₂, div_mul_cancel₀ _ hσℓ₁_ne, hE₂_ℓ₂]

end PiTower.Staging.W5B1T2GeneralLock3
