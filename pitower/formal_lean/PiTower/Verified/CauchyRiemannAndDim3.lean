import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import PiTower.Verified.FrozenRound4
import PiTower.Verified.GelfondSchneider
import PiTower.Verified.GelfondSchneiderCorollaries
import PiTower.Verified.RealSuperRootBarrier

/-!
# Track IV Wave 2 Bonus: Unconditional Dimension-3 Tower Lemma & Anisotropic Cauchy–Riemann Barrier
(`PiTower.Verified.CauchyRiemannAndDim3`)

Clean-room formalization of two pillars from `curriculum_memory/ORDERED_EXP_BARRIER_STUDY.md`
(§4 Remark 4.3, §5 Lemma 5.1, §7.3):

1. **Unconditional Dimension-3 Lemma (`dim_span_superroot_ge_three`):**
   For every non-integer real `t > 1` (in particular, for every unique real fourth super-root
   `t_N ∈ (3, 4)` solving `tetration t 4 = N`), the `ℚ`-subspace spanned by
   `{1, t, t^t, t^(t^t)}` has dimension at least `3` over `ℚ`.
   - Case `t ∈ ℚ \ ℤ`: `t^t` is algebraic irrational (`GelfondSchneiderCorollaries.t1_1a`),
     so `t^(t^t)` is transcendental by Gelfond–Schneider (`PiTower.gelfond_schneider_real`),
     making `1, t^t, t^(t^t)` linearly independent over `ℚ`.
   - Case `t ∉ ℚ`: if `finrank ≤ 2` then `t^t = a + b*t` and `t^(t^t) = c + d*t` with
     `a, b, c, d ∈ ℚ`; Gelfond–Schneider forces `t` transcendental over `ℚ`, so clearing
     fractional powers in `t^a * (a + b*t)^b = c + d*t` yields an exact polynomial identity in
     `Polynomial ℚ`, whose roots at `0` and `-a / b` (or degrees when `a = 0` / `b = 0`)
     contradict `t^t > t > 1`.

2. **Anisotropic Smooth Involutive Countermodel & Cauchy–Riemann Obstruction
   (`anisotropic_cauchy_riemann_barrier`):**
   For every integer `N` strictly between `tetration 3 4` and `tetration 4 4`, letting
   `t_N ∈ (3, 4)` be the unique real fourth super-root (`RealSuperRootBarrier`), the map
   `anisoExp (π / t_N) (x + i y) = exp(x + i (π / t_N) y)` is a conjugation-involutive
   homomorphism `ℂ → ℂˣ` whose restriction to `ℝ` is literally `Real.exp`, whose minimal positive
   Euler half-period is `t_N ∈ (3, 4)` (`E(i t_N) = -1`, `E(i y) ≠ -1` for `0 < y < t_N`), and
   whose height-4 tower over `t_N` equals `N`; yet `HasDerivAt (anisoExp (π / t_N)) 1 0` holds
   if and only if `t_N = π` (equivalently `tetration π 4 = N` in standard `ℝ`).
-/

namespace PiTower.CauchyRiemannAndDim3

open PiTower.RealSuperRootBarrier

/-! ## Section 1: Unconditional Dimension-3 Lemma (`ORDERED_EXP_BARRIER_STUDY.md` Lemma 5.1) -/

/-- Helper: `(x ^ (u : ℝ)) ^ m = x ^ z` for `x > 0`, `u : ℚ`, `m : ℕ`, `z : ℤ` with `z = m * u`. -/
private theorem rpow_rat_pow_eq_zpow {x : ℝ} (hx : 0 < x) {u : ℚ} {m : ℕ} {z : ℤ}
    (hz : (z : ℚ) = (m : ℚ) * u) :
    (x ^ (u : ℝ)) ^ m = x ^ z := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, mul_comm]
  have hR : (m : ℝ) * (u : ℝ) = (z : ℝ) := by exact_mod_cast hz.symm
  rw [hR, Real.rpow_intCast]

/-- Key polynomial rigidity lemma: no transcendental real `t > 1` can simultaneously satisfy
`t ^ t = a + b * t` and `t ^ (t ^ t) = c + d * t` with rational `a, b, c, d`. -/
theorem not_linear_tower_of_transcendental {t : ℝ} (ht1 : 1 < t)
    (ht_trans : Transcendental ℚ t) (a b c d : ℚ)
    (h2 : t ^ t = (a : ℝ) + (b : ℝ) * t)
    (h3 : t ^ (t ^ t) = (c : ℝ) + (d : ℝ) * t) : False := by
  have ht0 : 0 < t := lt_trans zero_lt_one ht1
  have ht2_gt_t : t < t ^ t := by
    rw [← tetration_two]
    exact lt_tetration_two_of_one_lt ht1
  have ht2_gt1 : 1 < t ^ t := lt_trans ht1 ht2_gt_t
  have ht2_pos : 0 < t ^ t := lt_trans zero_lt_one ht2_gt1
  have ht3_pos : 0 < t ^ (t ^ t) := Real.rpow_pos_of_pos ht0 _
  have hab_pos : (0 : ℝ) < (a : ℝ) + (b : ℝ) * t := h2 ▸ ht2_pos
  have hcd_pos : (0 : ℝ) < (c : ℝ) + (d : ℝ) * t := h3 ▸ ht3_pos
  -- Common denominator `m > 0` for `a` and `b`.
  let m : ℕ := a.den * b.den
  have hm_pos : 0 < m := Nat.mul_pos a.pos b.pos
  have hm_ne : m ≠ 0 := hm_pos.ne'
  let p : ℤ := a.num * (b.den : ℤ)
  let q : ℤ := b.num * (a.den : ℤ)
  have hp_eq : (p : ℚ) = (m : ℚ) * a := by
    dsimp only [p, m]
    push_cast
    have ha := Rat.mul_den_eq_num a
    linear_combination (b.den : ℚ) * ha.symm
  have hq_eq : (q : ℚ) = (m : ℚ) * b := by
    dsimp only [q, m]
    push_cast
    have hb := Rat.mul_den_eq_num b
    linear_combination (a.den : ℚ) * hb.symm
  -- Real identity `t ^ p * (a + b * t) ^ q = (c + d * t) ^ m`.
  have hprod_eq : t ^ (a : ℝ) * ((a : ℝ) + (b : ℝ) * t) ^ (b : ℝ) = (c : ℝ) + (d : ℝ) * t := by
    rw [← h2, ← Real.rpow_mul ht0.le, mul_comm t (b : ℝ), ← Real.rpow_add ht0, ← h2, h3]
  have hzpow_eq : t ^ p * ((a : ℝ) + (b : ℝ) * t) ^ q = ((c : ℝ) + (d : ℝ) * t) ^ m := by
    have hpow := congrArg (fun x : ℝ => x ^ m) hprod_eq
    rw [mul_pow, rpow_rat_pow_eq_zpow ht0 hp_eq, rpow_rat_pow_eq_zpow hab_pos hq_eq] at hpow
    exact hpow
  -- Split `p` and `q` into positive and negative parts and clear denominators.
  let pPos : ℕ := p.toNat
  let pNeg : ℕ := (-p).toNat
  let qPos : ℕ := q.toNat
  let qNeg : ℕ := (-q).toNat
  have hp_split : p = (pPos : ℤ) - (pNeg : ℤ) := by dsimp only [pPos, pNeg]; omega
  have hq_split : q = (qPos : ℤ) - (qNeg : ℤ) := by dsimp only [qPos, qNeg]; omega
  have hclear_R : t ^ pPos * ((a : ℝ) + (b : ℝ) * t) ^ qPos =
      t ^ pNeg * ((a : ℝ) + (b : ℝ) * t) ^ qNeg * ((c : ℝ) + (d : ℝ) * t) ^ m := by
    rw [hp_split, hq_split, zpow_sub₀ ht0.ne', zpow_sub₀ hab_pos.ne',
      zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast] at hzpow_eq
    have ht_pn : t ^ pNeg ≠ 0 := pow_ne_zero _ ht0.ne'
    have hab_qn : ((a : ℝ) + (b : ℝ) * t) ^ qNeg ≠ 0 := pow_ne_zero _ hab_pos.ne'
    field_simp [ht_pn, hab_qn] at hzpow_eq
    linear_combination hzpow_eq
  -- Lift to an exact identity in `Polynomial ℚ` by transcendence of `t`.
  let P : Polynomial ℚ :=
    Polynomial.X ^ pPos * (Polynomial.C a + Polynomial.C b * Polynomial.X) ^ qPos -
    Polynomial.X ^ pNeg * (Polynomial.C a + Polynomial.C b * Polynomial.X) ^ qNeg *
      (Polynomial.C c + Polynomial.C d * Polynomial.X) ^ m
  have hP_eval : Polynomial.aeval t P = 0 := by
    simp only [P, map_sub, map_mul, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      eq_ratCast]
    linear_combination hclear_R
  have hP_zero : P = 0 := by
    by_contra hne
    exact ht_trans ⟨P, hne, hP_eval⟩
  have hPoly :
      Polynomial.X ^ pPos * (Polynomial.C a + Polynomial.C b * Polynomial.X) ^ qPos =
      Polynomial.X ^ pNeg * (Polynomial.C a + Polynomial.C b * Polynomial.X) ^ qNeg *
        (Polynomial.C c + Polynomial.C d * Polynomial.X) ^ m :=
    sub_eq_zero.mp hP_zero
  -- Case split on whether `a = 0` and `b = 0`.
  by_cases ha0 : a = 0
  · by_cases hb0 : b = 0
    · rw [ha0, hb0] at hab_pos
      norm_num at hab_pos
    · -- `a = 0, b ≠ 0`: `b * t = t ^ t > t`, so `b > 1`, `q > m`.
      have hb_gt1 : (1 : ℚ) < b := by
        have hbt : (b : ℝ) * t = t ^ t := by rw [h2, ha0]; simp
        have hbt_gt : t < (b : ℝ) * t := hbt ▸ ht2_gt_t
        have hbR : (1 : ℝ) < (b : ℝ) := by nlinarith
        exact_mod_cast hbR
      have hp0 : p = 0 := by
        have : (p : ℚ) = 0 := by rw [hp_eq, ha0, mul_zero]
        exact_mod_cast this
      have hq_gt_m : (m : ℤ) < q := by
        have h1 : (m : ℚ) < (q : ℚ) := by
          rw [hq_eq]
          have hmQ : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm_pos
          nlinarith
        exact_mod_cast h1
      have hpPos0 : pPos = 0 := by dsimp only [pPos]; omega
      have hpNeg0 : pNeg = 0 := by dsimp only [pNeg]; omega
      have hqNeg0 : qNeg = 0 := by dsimp only [qNeg]; omega
      have hqPos_gt : m < qPos := by dsimp only [qPos]; omega
      rw [ha0, hpPos0, hpNeg0, hqNeg0, map_zero, zero_add, pow_zero, one_mul, one_mul] at hPoly
      -- Evaluate at `0` to get `c = 0`.
      have hc0 : c = 0 := by
        have hev := congrArg (Polynomial.eval (0 : ℚ)) hPoly
        simp only [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_X, mul_zero, add_zero, pow_zero, one_mul] at hev
        have hqPos_ne : qPos ≠ 0 := by omega
        rw [zero_pow hqPos_ne] at hev
        by_contra hc
        exact pow_ne_zero _ hc hev.symm
      have hd0 : d ≠ 0 := by
        intro hd
        rw [hc0, hd] at hcd_pos
        norm_num at hcd_pos
      rw [hc0, map_zero, zero_add] at hPoly
      -- Compare `natDegree` of `(C b * X)^qPos = (C d * X)^m`.
      have hPoly' : Polynomial.C (b ^ qPos) * Polynomial.X ^ qPos =
          Polynomial.C (d ^ m) * Polynomial.X ^ m := by
        simpa [mul_pow, ← map_pow] using hPoly
      have hdeg := congrArg Polynomial.natDegree hPoly'
      rw [Polynomial.natDegree_C_mul_X_pow qPos (b ^ qPos) (pow_ne_zero _ hb0),
        Polynomial.natDegree_C_mul_X_pow m (d ^ m) (pow_ne_zero _ hd0)] at hdeg
      omega
  · by_cases hb0 : b = 0
    · -- `a ≠ 0, b = 0`: `a = t ^ t > 1`, so `p > m`.
      have ha_gt1 : (1 : ℚ) < a := by
        have haR : (1 : ℝ) < (a : ℝ) := by
          have : (a : ℝ) = t ^ t := by rw [h2, hb0]; simp
          linarith
        exact_mod_cast haR
      have hq0 : q = 0 := by
        have : (q : ℚ) = 0 := by rw [hq_eq, hb0, mul_zero]
        exact_mod_cast this
      have hp_gt_m : (m : ℤ) < p := by
        have h1 : (m : ℚ) < (p : ℚ) := by
          rw [hp_eq]
          have hmQ : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm_pos
          nlinarith
        exact_mod_cast h1
      have hqPos0 : qPos = 0 := by dsimp only [qPos]; omega
      have hqNeg0 : qNeg = 0 := by dsimp only [qNeg]; omega
      have hpNeg0 : pNeg = 0 := by dsimp only [pNeg]; omega
      have hpPos_gt : m < pPos := by dsimp only [pPos]; omega
      simp only [hb0, hqPos0, hqNeg0, hpNeg0, pow_zero, mul_one, one_mul] at hPoly
      have hc0 : c = 0 := by
        have hev := congrArg (Polynomial.eval (0 : ℚ)) hPoly
        simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, mul_zero, add_zero] at hev
        have hpPos_ne : pPos ≠ 0 := by omega
        rw [zero_pow hpPos_ne] at hev
        by_contra hc
        exact pow_ne_zero _ hc hev.symm
      have hd0 : d ≠ 0 := by
        intro hd
        rw [hc0, hd] at hcd_pos
        norm_num at hcd_pos
      rw [hc0, map_zero, zero_add] at hPoly
      have hPoly' : Polynomial.X ^ pPos = Polynomial.C (d ^ m) * Polynomial.X ^ m := by
        simpa [mul_pow, ← map_pow] using hPoly
      have hdeg := congrArg Polynomial.natDegree hPoly'
      rw [Polynomial.natDegree_X_pow,
        Polynomial.natDegree_C_mul_X_pow m (d ^ m) (pow_ne_zero _ hd0)] at hdeg
      omega
    · -- `a ≠ 0` and `b ≠ 0`: roots `0` and `-a / b` are distinct and give an immediate contradiction.
      have hp_ne : p ≠ 0 := by
        intro hp0
        have : (m : ℚ) * a = 0 := by rw [← hp_eq, hp0, Int.cast_zero]
        exact ha0 ((mul_eq_zero.mp this).resolve_left (Nat.cast_ne_zero.mpr hm_ne))
      have hq_ne : q ≠ 0 := by
        intro hq0
        have : (m : ℚ) * b = 0 := by rw [← hq_eq, hq0, Int.cast_zero]
        exact hb0 ((mul_eq_zero.mp this).resolve_left (Nat.cast_ne_zero.mpr hm_ne))
      rcases lt_or_gt_of_ne hp_ne with hp_neg | hp_pos
      · -- `p < 0`: `pPos = 0, pNeg > 0`, evaluate at `0`.
        have hpPos0 : pPos = 0 := by dsimp only [pPos]; omega
        have hpNeg_ne : pNeg ≠ 0 := by dsimp only [pNeg]; omega
        have hev := congrArg (Polynomial.eval (0 : ℚ)) hPoly
        simp only [hpPos0, pow_zero, one_mul, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, mul_zero, add_zero,
          zero_pow hpNeg_ne, zero_mul] at hev
        exact pow_ne_zero _ ha0 hev
      · -- `p > 0`: `pPos > 0, pNeg = 0`. Evaluate at `0` to get `c = 0`.
        have hpPos_ne : pPos ≠ 0 := by dsimp only [pPos]; omega
        have hpNeg0 : pNeg = 0 := by dsimp only [pNeg]; omega
        have hc0 : c = 0 := by
          have hev := congrArg (Polynomial.eval (0 : ℚ)) hPoly
          simp only [hpNeg0, pow_zero, one_mul, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, mul_zero, add_zero,
            zero_pow hpPos_ne, zero_mul] at hev
          have hcm : c ^ m = 0 := (mul_eq_zero.mp hev.symm).resolve_left (pow_ne_zero _ ha0)
          by_contra hc
          exact pow_ne_zero _ hc hcm
        have hd0 : d ≠ 0 := by
          intro hd
          rw [hc0, hd] at hcd_pos
          norm_num at hcd_pos
        -- Now evaluate at `x₀ = -a / b ≠ 0` where `a + b * x₀ = 0`.
        let x₀ : ℚ := -a / b
        have hx₀_ne : x₀ ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha0) hb0
        have hlin_x₀ : a + b * x₀ = 0 := by dsimp only [x₀]; field_simp [hb0]; ring
        have hev := congrArg (Polynomial.eval x₀) hPoly
        simp only [hpNeg0, hc0, pow_zero, one_mul, map_zero, zero_add,
          Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_X, hlin_x₀] at hev
        rcases lt_or_gt_of_ne hq_ne with hq_neg | hq_pos
        · have hqPos0 : qPos = 0 := by dsimp only [qPos]; omega
          have hqNeg_ne : qNeg ≠ 0 := by dsimp only [qNeg]; omega
          rw [hqPos0, pow_zero, mul_one, zero_pow hqNeg_ne, zero_mul] at hev
          exact pow_ne_zero _ hx₀_ne hev
        · have hqPos_ne : qPos ≠ 0 := by dsimp only [qPos]; omega
          have hqNeg0 : qNeg = 0 := by dsimp only [qNeg]; omega
          rw [hqNeg0, pow_zero, one_mul, zero_pow hqPos_ne, mul_zero] at hev
          exact pow_ne_zero _ (mul_ne_zero hd0 hx₀_ne) hev.symm

/-- **Unconditional Dimension-3 Lemma (`ORDERED_EXP_BARRIER_STUDY.md` Lemma 5.1):**
For every non-integer real `t > 1`, the `ℚ`-vector space spanned by `{1, t, t^t, t^(t^t)}`
has dimension at least `3`. -/
theorem dim_span_superroot_ge_three {t : ℝ} (ht1 : 1 < t)
    (ht_nonint : ¬ ∃ m : ℤ, t = (m : ℝ)) :
    3 ≤ Module.finrank ℚ
      (Submodule.span ℚ
        ({1, t, PiTower.FrozenRound4.tetration t 2,
          PiTower.FrozenRound4.tetration t 3} : Set ℝ)) := by
  have ht0 : 0 < t := lt_trans zero_lt_one ht1
  have ht_ne1 : t ≠ 1 := ht1.ne'
  set S : Submodule ℚ ℝ :=
    Submodule.span ℚ
      ({1, t, PiTower.FrozenRound4.tetration t 2,
        PiTower.FrozenRound4.tetration t 3} : Set ℝ)
  have hS_fin : ({1, t, PiTower.FrozenRound4.tetration t 2,
      PiTower.FrozenRound4.tetration t 3} : Set ℝ).Finite :=
    (((Set.finite_singleton _).insert _).insert _).insert _
  have : FiniteDimensional ℚ S := FiniteDimensional.span_of_finite ℚ hS_fin
  by_cases hrat : ∃ r : ℚ, (r : ℝ) = t
  · -- Case (i): `t ∈ ℚ \ ℤ`. Then `1, t^t, t^(t^t)` are `ℚ`-linearly independent.
    rcases hrat with ⟨r, rfl⟩
    have hr1 : 1 < r := by exact_mod_cast ht1
    have hr0 : 0 < r := lt_trans zero_lt_one hr1
    have hr_nonint : ¬ ∃ m : ℤ, r = (m : ℚ) := by
      rintro ⟨m, rfl⟩
      exact ht_nonint ⟨m, by simp⟩
    have hrr_alg : IsAlgebraic ℚ ((r : ℝ) ^ (r : ℝ)) :=
      PiTower.GelfondSchneiderCorollaries.isAlgebraic_rat_rpow_self hr0
    have hrr_irr : Irrational ((r : ℝ) ^ (r : ℝ)) :=
      PiTower.GelfondSchneiderCorollaries.t1_1a r hr0 hr_nonint
    have hr_alg : IsAlgebraic ℚ (r : ℝ) := by
      simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℝ) r
    have h3_trans : ¬ IsAlgebraic ℚ ((r : ℝ) ^ ((r : ℝ) ^ (r : ℝ))) :=
      PiTower.gelfond_schneider_real (r : ℝ) ((r : ℝ) ^ (r : ℝ)) ht0 ht_ne1 hr_alg hrr_alg hrr_irr
    let v : Fin 3 → ℝ :=
      ![1, (r : ℝ) ^ (r : ℝ), (r : ℝ) ^ ((r : ℝ) ^ (r : ℝ))]
    have hv_li : LinearIndependent ℚ v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_three] at hg
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Rat.smul_def, mul_one] at hg
      have hg2 : g 2 = 0 := by
        by_contra h2
        have h2R : (g 2 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr h2
        have heq : (r : ℝ) ^ ((r : ℝ) ^ (r : ℝ)) =
            ((-g 0 / g 2 : ℚ) : ℝ) + ((-g 1 / g 2 : ℚ) : ℝ) * ((r : ℝ) ^ (r : ℝ)) := by
          push_cast
          field_simp [h2R]
          linarith
        apply h3_trans
        rw [heq]
        have ha0 : IsAlgebraic ℚ ((-g 0 / g 2 : ℚ) : ℝ) := by
          simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (-g 0 / g 2)
        have ha1 : IsAlgebraic ℚ ((-g 1 / g 2 : ℚ) : ℝ) := by
          simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (-g 1 / g 2)
        exact (ha0.isIntegral.add (ha1.isIntegral.mul hrr_alg.isIntegral)).isAlgebraic
      have hg1 : g 1 = 0 := by
        by_contra h1
        rw [hg2, Rat.cast_zero, zero_mul, add_zero] at hg
        apply hrr_irr
        refine ⟨-g 0 / g 1, ?_⟩
        have h1R : (g 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr h1
        push_cast
        field_simp [h1R]
        linarith
      have hg0 : g 0 = 0 := by
        rw [hg2, hg1, Rat.cast_zero, zero_mul, zero_mul, add_zero, add_zero] at hg
        exact Rat.cast_eq_zero.mp hg
      intro i
      fin_cases i
      · exact hg0
      · exact hg1
      · exact hg2
    have hsub : Submodule.span ℚ (Set.range v) ≤ S := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine Submodule.subset_span ?_
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl (tetration_two (r : ℝ)).symm))
      · exact Or.inr (Or.inr (Or.inr (tetration_three (r : ℝ)).symm))
    have hfin3 : Module.finrank ℚ (Submodule.span ℚ (Set.range v)) = 3 := by
      rw [finrank_span_eq_card hv_li, Fintype.card_fin]
    rw [← hfin3]
    exact Submodule.finrank_mono hsub
  · -- Case (ii): `t ∉ ℚ`.
    have ht_irr : Irrational t := fun ⟨r, hr⟩ => hrat ⟨r, hr⟩
    let v2 : Fin 2 → ℝ := ![1, t]
    have hv2_li : LinearIndependent ℚ v2 := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_two] at hg
      simp only [v2, Matrix.cons_val_zero, Matrix.cons_val_one, Rat.smul_def, mul_one] at hg
      have hg1 : g 1 = 0 := by
        by_contra h1
        apply ht_irr
        refine ⟨-g 0 / g 1, ?_⟩
        have h1R : (g 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr h1
        push_cast
        field_simp [h1R]
        linarith
      have hg0 : g 0 = 0 := by
        rw [hg1, Rat.cast_zero, zero_mul, add_zero] at hg
        exact Rat.cast_eq_zero.mp hg
      intro i
      fin_cases i
      · exact hg0
      · exact hg1
    let S2 : Submodule ℚ ℝ := Submodule.span ℚ (Set.range v2)
    have hS2_le : S2 ≤ S := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine Submodule.subset_span ?_
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    have hS2_fin : Module.finrank ℚ S2 = 2 := by
      rw [finrank_span_eq_card hv2_li, Fintype.card_fin]
    by_contra hlt
    push Not at hlt
    have hfin_ge : 2 ≤ Module.finrank ℚ S := hS2_fin ▸ Submodule.finrank_mono hS2_le
    have hS2_eq : S2 = S := Submodule.eq_of_le_of_finrank_eq hS2_le (by omega)
    have ht2_mem : t ^ t ∈ S2 := by
      rw [hS2_eq]
      exact Submodule.subset_span (Or.inr (Or.inr (Or.inl (tetration_two t).symm)))
    have ht3_mem : t ^ (t ^ t) ∈ S2 := by
      rw [hS2_eq]
      exact Submodule.subset_span (Or.inr (Or.inr (Or.inr (tetration_three t).symm)))
    rw [Submodule.mem_span_range_iff_exists_fun] at ht2_mem ht3_mem
    rcases ht2_mem with ⟨g, hg⟩
    rcases ht3_mem with ⟨h, hh⟩
    have h2 : t ^ t = (g 0 : ℝ) + (g 1 : ℝ) * t := by
      rw [Fin.sum_univ_two] at hg
      simp only [v2, Matrix.cons_val_zero, Matrix.cons_val_one, Rat.smul_def, mul_one] at hg
      exact hg.symm
    have h3 : t ^ (t ^ t) = (h 0 : ℝ) + (h 1 : ℝ) * t := by
      rw [Fin.sum_univ_two] at hh
      simp only [v2, Matrix.cons_val_zero, Matrix.cons_val_one, Rat.smul_def, mul_one] at hh
      exact hh.symm
    have ht_trans : Transcendental ℚ t := by
      intro ht_alg
      have ht2_trans : ¬ IsAlgebraic ℚ (t ^ t) :=
        PiTower.gelfond_schneider_real t t ht0 ht_ne1 ht_alg ht_alg ht_irr
      apply ht2_trans
      rw [h2]
      have ha0 : IsAlgebraic ℚ (g 0 : ℝ) := by
        simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (g 0)
      have ha1 : IsAlgebraic ℚ (g 1 : ℝ) := by
        simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (g 1)
      exact (ha0.isIntegral.add (ha1.isIntegral.mul ht_alg.isIntegral)).isAlgebraic
    exact not_linear_tower_of_transcendental ht1 ht_trans (g 0) (g 1) (h 0) (h 1) h2 h3

/-- Corollary for every unique fourth super-root `t_N ∈ (3, 4)` (`tetration 3 4 < N < tetration 4 4`). -/
theorem dim_span_superroot_in_three_four_ge_three (N : ℤ)
    (h3 : PiTower.FrozenRound4.tetration 3 4 < (N : ℝ))
    (h4 : (N : ℝ) < PiTower.FrozenRound4.tetration 4 4) :
    ∃ t : ℝ, 3 < t ∧ t < 4 ∧ PiTower.FrozenRound4.tetration t 4 = (N : ℝ) ∧
      3 ≤ Module.finrank ℚ
        (Submodule.span ℚ
          ({1, t, PiTower.FrozenRound4.tetration t 2,
            PiTower.FrozenRound4.tetration t 3} : Set ℝ)) := by
  obtain ⟨t, ⟨ht3, ht4, htet⟩, _⟩ := existsUnique_superroot_in_three_four N h3 h4
  refine ⟨t, ht3, ht4, htet, dim_span_superroot_ge_three (by linarith) ?_⟩
  rintro ⟨m, rfl⟩
  have h3m : (3 : ℤ) < m := by exact_mod_cast ht3
  have hm4 : m < (4 : ℤ) := by exact_mod_cast ht4
  omega

/-! ## Section 2: Anisotropic Smooth Involutive Countermodel & Cauchy–Riemann Obstruction -/

/-- Anisotropic real-analytic exponential map `z = x + i y ↦ exp(x + i b y)` on `ℂ`,
rescaling the imaginary frequency by `b : ℝ` while preserving the standard real exponential. -/
noncomputable def anisoExp (b : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((z.re : ℂ) + Complex.I * (b : ℂ) * (z.im : ℂ))

theorem anisoExp_zero (b : ℝ) : anisoExp b 0 = 1 := by
  simp [anisoExp]

theorem anisoExp_ne_zero (b : ℝ) (z : ℂ) : anisoExp b z ≠ 0 :=
  Complex.exp_ne_zero _

theorem anisoExp_add (b : ℝ) (z w : ℂ) :
    anisoExp b (z + w) = anisoExp b z * anisoExp b w := by
  unfold anisoExp
  rw [← Complex.exp_add]
  congr 1
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_add]
  ring

/-- Packaged additive-to-multiplicative unit homomorphism `Multiplicative ℂ →* ℂˣ`. -/
noncomputable def anisoExpUnitHom (b : ℝ) : Multiplicative ℂ →* ℂˣ where
  toFun z := Units.mk0 (anisoExp b (Multiplicative.toAdd z)) (anisoExp_ne_zero b _)
  map_one' := by
    apply Units.ext
    exact anisoExp_zero b
  map_mul' z w := by
    apply Units.ext
    exact anisoExp_add b (Multiplicative.toAdd z) (Multiplicative.toAdd w)

/-- Equivalently packaged as an `AddMonoidHom` `ℂ →+ Additive ℂˣ`. -/
noncomputable def anisoExpAddHom (b : ℝ) : ℂ →+ Additive ℂˣ where
  toFun z := Additive.ofMul (Units.mk0 (anisoExp b z) (anisoExp_ne_zero b z))
  map_zero' := by
    apply Additive.ofMul.injective
    apply Units.ext
    exact anisoExp_zero b
  map_add' z w := by
    apply Additive.ofMul.injective
    apply Units.ext
    exact anisoExp_add b z w

theorem anisoExp_star (b : ℝ) (z : ℂ) :
    anisoExp b (star z) = star (anisoExp b z) := by
  unfold anisoExp
  change Complex.exp (((starRingEnd ℂ z).re : ℂ) +
      Complex.I * (b : ℂ) * ((starRingEnd ℂ z).im : ℂ)) =
    starRingEnd ℂ (Complex.exp ((z.re : ℂ) + Complex.I * (b : ℂ) * (z.im : ℂ)))
  rw [← Complex.exp_conj]
  congr 1
  simp only [Complex.conj_re, Complex.conj_im, Complex.ofReal_neg, map_add, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  ring

theorem anisoExp_ofReal (b : ℝ) (x : ℝ) :
    anisoExp b (x : ℂ) = (Real.exp x : ℂ) := by
  simp [anisoExp, Complex.ofReal_exp]

theorem anisoExp_I_mul (b : ℝ) (y : ℝ) :
    anisoExp b (Complex.I * (y : ℂ)) = Complex.exp (Complex.I * ((b * y : ℝ) : ℂ)) := by
  simp [anisoExp, Complex.ofReal_mul, mul_assoc]

/-- Exact Cauchy–Riemann obstruction at `0`: `anisoExp b` has complex derivative `1` at `0`
if and only if `b = 1` (so `anisoExp b = Complex.exp`). -/
theorem hasDerivAt_anisoExp_iff (b : ℝ) :
    HasDerivAt (anisoExp b) 1 0 ↔ b = 1 := by
  constructor
  · intro h
    have hmul : HasDerivAt (fun w : ℂ => Complex.I * w) Complex.I 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul Complex.I
    have hcompC : HasDerivAt (fun w : ℂ => anisoExp b (Complex.I * w)) Complex.I 0 := by
      have h0 : HasDerivAt (anisoExp b) 1 (Complex.I * (0 : ℂ)) := by
        simpa using h
      simpa [Function.comp_def] using h0.comp (0 : ℂ) hmul
    have h1 : HasDerivAt (fun y : ℝ => anisoExp b (Complex.I * (y : ℂ))) Complex.I (0 : ℝ) := by
      simpa using hcompC.comp_ofReal
    have hlin : HasDerivAt (fun w : ℂ => Complex.I * (b : ℂ) * w) (Complex.I * (b : ℂ)) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (Complex.I * (b : ℂ))
    have hexpC :
        HasDerivAt (fun w : ℂ => Complex.exp (Complex.I * (b : ℂ) * w)) (Complex.I * (b : ℂ)) 0 := by
      have he := (Complex.hasDerivAt_exp (Complex.I * (b : ℂ) * (0 : ℂ))).comp (0 : ℂ) hlin
      simpa [Function.comp_def] using he
    have h2 :
        HasDerivAt (fun y : ℝ => anisoExp b (Complex.I * (y : ℂ))) (Complex.I * (b : ℂ)) (0 : ℝ) := by
      have h2' :
          HasDerivAt (fun y : ℝ => Complex.exp (Complex.I * (b : ℂ) * (y : ℂ)))
            (Complex.I * (b : ℂ)) (0 : ℝ) := by
        simpa using hexpC.comp_ofReal
      have hfun :
          (fun y : ℝ => Complex.exp (Complex.I * (b : ℂ) * (y : ℂ))) =
            (fun y : ℝ => anisoExp b (Complex.I * (y : ℂ))) := by
        funext y
        rw [anisoExp_I_mul, Complex.ofReal_mul, mul_assoc]
      rwa [hfun] at h2'
    have heq : Complex.I = Complex.I * (b : ℂ) := h1.unique h2
    have hbC : (b : ℂ) = 1 := by
      have hmul' : Complex.I * (b : ℂ) = Complex.I * 1 := by
        simpa using heq.symm
      exact mul_left_cancel₀ Complex.I_ne_zero hmul'
    exact Complex.ofReal_eq_one.mp hbC
  · rintro rfl
    have heq : anisoExp 1 = Complex.exp := by
      funext z
      unfold anisoExp
      congr 1
      have hz := Complex.re_add_im z
      calc
        (z.re : ℂ) + Complex.I * (1 : ℝ) * (z.im : ℂ)
            = (z.re : ℂ) + (z.im : ℂ) * Complex.I := by
              simp only [Complex.ofReal_one]
              ring
        _ = z := hz
    rw [heq]
    simpa using Complex.hasDerivAt_exp (0 : ℂ)

/-- **Anisotropic Cauchy–Riemann Barrier:**
For every integer `N` strictly between `tetration 3 4` and `tetration 4 4`, the unique real fourth
super-root `t ∈ (3, 4)` admits the smooth conjugation-involutive exponential homomorphism
`E = anisoExp (π / t) : ℂ → ℂ` whose restriction to `ℝ` is literally `Real.exp`, whose minimal
positive Euler half-period is `t` (`E(i t) = -1` and `E(i y) ≠ -1` for `0 < y < t`), and whose
height-4 tower over `t` equals `N`; yet `E` satisfies the Cauchy–Riemann normalization
`HasDerivAt E 1 0` if and only if `t = π` (equivalently `tetration π 4 = N` in standard `ℝ`). -/
theorem anisotropic_cauchy_riemann_barrier (N : ℤ)
    (h3 : PiTower.FrozenRound4.tetration 3 4 < (N : ℝ))
    (h4 : (N : ℝ) < PiTower.FrozenRound4.tetration 4 4) :
    ∃ t : ℝ,
      3 < t ∧
      t < 4 ∧
      PiTower.FrozenRound4.tetration t 4 = (N : ℝ) ∧
      (∀ z w : ℂ, anisoExp (Real.pi / t) (z + w) =
        anisoExp (Real.pi / t) z * anisoExp (Real.pi / t) w) ∧
      (∀ z : ℂ, anisoExp (Real.pi / t) (star z) = star (anisoExp (Real.pi / t) z)) ∧
      (∀ x : ℝ, anisoExp (Real.pi / t) (x : ℂ) = (Real.exp x : ℂ)) ∧
      anisoExp (Real.pi / t) (Complex.I * (t : ℂ)) = -1 ∧
      (∀ y : ℝ, 0 < y → y < t → anisoExp (Real.pi / t) (Complex.I * (y : ℂ)) ≠ -1) ∧
      (let ℓ : ℂ := (Real.log t : ℂ);
       let w₁ := anisoExp (Real.pi / t) ℓ;
       let w₂ := anisoExp (Real.pi / t) (w₁ * ℓ);
       let w₃ := anisoExp (Real.pi / t) (w₂ * ℓ);
       w₁ = (t : ℂ) ∧ anisoExp (Real.pi / t) (w₃ * ℓ) = (N : ℂ)) ∧
      (HasDerivAt (anisoExp (Real.pi / t)) 1 0 ↔ t = Real.pi) ∧
      (HasDerivAt (anisoExp (Real.pi / t)) 1 0 ↔
        PiTower.FrozenRound4.tetration Real.pi 4 = (N : ℝ)) := by
  obtain ⟨t, ⟨ht3, ht4, htet4⟩, huniq⟩ :=
    PiTower.RealSuperRootBarrier.existsUnique_superroot_in_three_four N h3 h4
  have ht_pos : 0 < t := by linarith
  have ht_ne : t ≠ 0 := ht_pos.ne'
  have hderiv_pi : HasDerivAt (anisoExp (Real.pi / t)) 1 0 ↔ t = Real.pi := by
    rw [hasDerivAt_anisoExp_iff, div_eq_one_iff_eq ht_ne, eq_comm]
  refine ⟨t, ht3, ht4, htet4, anisoExp_add (Real.pi / t), anisoExp_star (Real.pi / t),
    anisoExp_ofReal (Real.pi / t), ?_, ?_, ?_, hderiv_pi, ?_⟩
  · rw [anisoExp_I_mul, div_mul_cancel₀ Real.pi ht_ne, mul_comm]
    exact Complex.exp_pi_mul_I
  · intro y hy0 hyt hEq
    rw [anisoExp_I_mul] at hEq
    set θ : ℝ := Real.pi / t * y
    have hθ_pos : 0 < θ := mul_pos (div_pos Real.pi_pos ht_pos) hy0
    have hθ_lt : θ < Real.pi := by
      have hmul : Real.pi / t * y < Real.pi / t * t :=
        mul_lt_mul_of_pos_left hyt (div_pos Real.pi_pos ht_pos)
      rwa [div_mul_cancel₀ Real.pi ht_ne] at hmul
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
    have him : (Complex.exp (Complex.I * (θ : ℂ))).im = Real.sin θ := by
      rw [mul_comm, Complex.exp_ofReal_mul_I_im]
    have hzero : Real.sin θ = 0 := by
      have h := congrArg Complex.im hEq
      rw [him] at h
      simpa using h
    linarith
  · dsimp only
    have hw1 : anisoExp (Real.pi / t) (Real.log t : ℂ) = (t : ℂ) := by
      rw [anisoExp_ofReal, Real.exp_log ht_pos]
    have hw2 : anisoExp (Real.pi / t) (anisoExp (Real.pi / t) (Real.log t : ℂ) * (Real.log t : ℂ)) =
        (PiTower.FrozenRound4.tetration t 2 : ℂ) := by
      rw [hw1, ← Complex.ofReal_mul, anisoExp_ofReal]
      have h2 := PiTower.RealSuperRootBarrier.exp_tetration_mul_log ht_pos 1
      rw [PiTower.RealSuperRootBarrier.tetration_one] at h2
      rw [h2]
    have hw3 :
        anisoExp (Real.pi / t)
          (anisoExp (Real.pi / t) (anisoExp (Real.pi / t) (Real.log t : ℂ) * (Real.log t : ℂ)) *
            (Real.log t : ℂ)) =
          (PiTower.FrozenRound4.tetration t 3 : ℂ) := by
      rw [hw2, ← Complex.ofReal_mul, anisoExp_ofReal,
        PiTower.RealSuperRootBarrier.exp_tetration_mul_log ht_pos 2]
    refine ⟨hw1, ?_⟩
    rw [hw3, ← Complex.ofReal_mul, anisoExp_ofReal,
      PiTower.RealSuperRootBarrier.exp_tetration_mul_log ht_pos 3, htet4, Complex.ofReal_intCast]
  · rw [hderiv_pi]
    constructor
    · intro ht_pi
      rw [← ht_pi]
      exact htet4
    · intro hpi4
      exact (huniq Real.pi ⟨Real.pi_gt_three, Real.pi_lt_four, hpi4⟩).symm

end PiTower.CauchyRiemannAndDim3
