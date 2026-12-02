import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import PiTower.Verified.Round8RidoutTwoSidedCore
import PiTower.Verified.Round8SparsePrimeBaseSeries

/-
# Full Finite-Set Two-Sided Ridout 1957 Theorem and Composite-Base Sparse Series

This module proves:
- `exists_base_rounding_of_finset_prod_pow`: pure-`ℕ` exponent-vector rounding gate
  decomposing a finite product of prime/integer powers into a bounded base vector
  power and a controlled remainder.
- `ridout_finite_set`: the full finite-set two-sided Ridout 1957 theorem for
  arbitrary finite base sets `S` (numerator) and `T` (denominator), with free
  factors `u`, `v` bounded by `c * |p|^μ` and `c * q^ν` for `μ + ν < κ`.
- `transcendental_sparse_int_base_series`: transcendence over `ℚ` of
  `∑' n : ℕ, ((b : ℝ) ^ a n)⁻¹` for any integer base `b ≥ 2` and strictly
  increasing `a` with frequent `(1 + δ)` exponent gaps.
- `transcendental_ten_pow_inv_fib`: transcendence of the base-10 reciprocal
  Fibonacci series `∑' n : ℕ, ((10 : ℝ) ^ Nat.fib (n + 2))⁻¹`.
- O3 necessity controls for `α ≠ 0`, strict `μ + ν < κ`, and the rational
  base-10 geometric series `(∑' n : ℕ, ((10 : ℝ) ^ (n + 1))⁻¹) = 1 / 9`.
-/

namespace PiTower.Staging.W21B1RidoutFiniteSet

noncomputable section

open Filter
open PiTower.Round8RidoutTwoSidedCore
open PiTower.Round8SparsePrimeBaseSeries

/- Section 1: Pure-`ℕ` Exponent-Vector Rounding Gate -/

/-- Pure-`ℕ` exponent-vector rounding lemma decomposing `∏ Q ∈ T, Q ^ σ Q` into a
bounded-exponent power `(∏ Q ∈ T, Q ^ e Q) ^ k` and a remainder `w` whose `G`-th power
is controlled by `(∏ Q ∈ T, Q) ^ (G * G) * (∏ Q ∈ T, Q ^ σ Q) ^ Nat.clog 2 (∏ Q ∈ T, Q)`. -/
theorem exists_base_rounding_of_finset_prod_pow
    (T : Finset ℕ) (σ : ℕ → ℕ) (G : ℕ) (hG : 1 ≤ G) (hT : ∀ Q ∈ T, 2 ≤ Q) :
    ∃ (e : ℕ → ℕ) (k w : ℕ),
      (∀ Q ∈ T, e Q ≤ G) ∧
      ∏ Q ∈ T, Q ^ σ Q = w * (∏ Q ∈ T, Q ^ e Q) ^ k ∧
      w ^ G ≤ (∏ Q ∈ T, Q) ^ (G * G) * (∏ Q ∈ T, Q ^ σ Q) ^ Nat.clog 2 (∏ Q ∈ T, Q) := by
  let s : ℕ := ∑ Q ∈ T, σ Q
  by_cases hs0 : s = 0
  · have hσ0 : ∀ Q ∈ T, σ Q = 0 := fun Q hQ =>
      Nat.eq_zero_of_le_zero (hs0 ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) hQ)
    refine ⟨fun _ => 0, 0, 1, fun _ _ => Nat.zero_le G, ?_, ?_⟩
    · have hprod1 : ∏ Q ∈ T, Q ^ σ Q = 1 :=
        Finset.prod_eq_one fun Q hQ => by rw [hσ0 Q hQ, pow_zero]
      simp [hprod1]
    · have hP_ge1 : 1 ≤ ∏ Q ∈ T, Q :=
        Finset.one_le_prod fun Q hQ => by have := hT Q hQ; omega
      have hprod1 : ∏ Q ∈ T, Q ^ σ Q = 1 :=
        Finset.prod_eq_one fun Q hQ => by rw [hσ0 Q hQ, pow_zero]
      rw [hprod1, one_pow, one_pow, mul_one]
      exact Nat.one_le_pow _ _ hP_ge1
  · have hs_pos : 0 < s := Nat.pos_of_ne_zero hs0
    have hG_pos : 0 < G := by omega
    let e : ℕ → ℕ := fun Q => (G * σ Q) / s
    let k : ℕ := s / G
    let r : ℕ → ℕ := fun Q => σ Q - e Q * k
    let w : ℕ := ∏ Q ∈ T, Q ^ r Q
    have he_le : ∀ Q ∈ T, e Q ≤ G := by
      intro Q hQ
      have hσ_le : σ Q ≤ s := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hQ
      calc
        e Q = (G * σ Q) / s := rfl
        _ ≤ (G * s) / s := Nat.div_le_div_right (Nat.mul_le_mul_left G hσ_le)
        _ = G := Nat.mul_div_cancel G hs_pos
    have hek_le : ∀ Q ∈ T, e Q * k ≤ σ Q := by
      intro Q _
      have hmul_le : G * (e Q * k) ≤ G * σ Q := by
        calc
          G * (e Q * k) = e Q * (k * G) := by ring
          _ ≤ e Q * s := Nat.mul_le_mul_left (e Q) (Nat.div_mul_le_self s G)
          _ ≤ G * σ Q := Nat.div_mul_le_self (G * σ Q) s
      exact Nat.le_of_mul_le_mul_left hmul_le hG_pos
    have hfac : ∏ Q ∈ T, Q ^ σ Q = w * (∏ Q ∈ T, Q ^ e Q) ^ k := by
      calc
        ∏ Q ∈ T, Q ^ σ Q = ∏ Q ∈ T, (Q ^ r Q * (Q ^ e Q) ^ k) := by
          refine Finset.prod_congr rfl fun Q hQ => ?_
          rw [← pow_mul, ← pow_add, Nat.sub_add_cancel (hek_le Q hQ)]
        _ = (∏ Q ∈ T, Q ^ r Q) * ∏ Q ∈ T, (Q ^ e Q) ^ k := Finset.prod_mul_distrib
        _ = w * (∏ Q ∈ T, Q ^ e Q) ^ k := by rw [← Finset.prod_pow]
    have hGr_le : ∀ Q ∈ T, G * r Q ≤ G * G + s := by
      intro Q hQ
      have h1 : G * σ Q < e Q * s + s := by
        have hm := Nat.mod_lt (G * σ Q) hs_pos
        have hdm := Nat.div_add_mod (G * σ Q) s
        dsimp [e]
        rw [Nat.mul_comm s _] at hdm
        omega
      have h2 : s ≤ k * G + G := by
        have hm := Nat.mod_lt s hG_pos
        have hdm := Nat.div_add_mod s G
        dsimp [k]
        rw [Nat.mul_comm G _] at hdm
        omega
      have h3 : e Q * s ≤ e Q * k * G + e Q * G := by
        calc
          e Q * s ≤ e Q * (k * G + G) := Nat.mul_le_mul_left (e Q) h2
          _ = e Q * k * G + e Q * G := by ring
      have h4 : e Q * G ≤ G * G := Nat.mul_le_mul_right G (he_le Q hQ)
      have h5 : G * σ Q ≤ G * (e Q * k) + G * G + s := by
        have hmul_eq : G * (e Q * k) = e Q * k * G := by ring
        omega
      have hsub_le : G * σ Q - G * (e Q * k) ≤ G * G + s :=
        Nat.sub_le_of_le_add (by omega)
      calc
        G * r Q = G * σ Q - G * (e Q * k) := Nat.mul_sub G (σ Q) (e Q * k)
        _ ≤ G * G + s := hsub_le
    have hw_pow : w ^ G ≤ (∏ Q ∈ T, Q) ^ (G * G) * (∏ Q ∈ T, Q) ^ s := by
      calc
        w ^ G = ∏ Q ∈ T, (Q ^ r Q) ^ G := by dsimp [w]; rw [Finset.prod_pow]
        _ = ∏ Q ∈ T, Q ^ (G * r Q) := by
          refine Finset.prod_congr rfl fun Q _ => ?_
          rw [← pow_mul, Nat.mul_comm]
        _ ≤ ∏ Q ∈ T, Q ^ (G * G + s) := by
          refine Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun Q hQ => ?_
          exact Nat.pow_le_pow_right (by have := hT Q hQ; omega) (hGr_le Q hQ)
        _ = ∏ Q ∈ T, (Q ^ (G * G) * Q ^ s) := by
          refine Finset.prod_congr rfl fun Q _ => pow_add Q (G * G) s
        _ = (∏ Q ∈ T, Q ^ (G * G)) * (∏ Q ∈ T, Q ^ s) := Finset.prod_mul_distrib
        _ = (∏ Q ∈ T, Q) ^ (G * G) * (∏ Q ∈ T, Q) ^ s := by
          rw [← Finset.prod_pow, ← Finset.prod_pow]
    have hclog : ∏ Q ∈ T, Q ≤ 2 ^ Nat.clog 2 (∏ Q ∈ T, Q) :=
      Nat.le_pow_clog (by decide : 1 < 2) (∏ Q ∈ T, Q)
    have h2s : 2 ^ s ≤ ∏ Q ∈ T, Q ^ σ Q := by
      rw [← Finset.prod_pow_eq_pow_sum T σ 2]
      exact Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun Q hQ =>
        Nat.pow_le_pow_left (hT Q hQ) (σ Q)
    have hP_pow_s : (∏ Q ∈ T, Q) ^ s ≤ (∏ Q ∈ T, Q ^ σ Q) ^ Nat.clog 2 (∏ Q ∈ T, Q) := by
      calc
        (∏ Q ∈ T, Q) ^ s ≤ (2 ^ Nat.clog 2 (∏ Q ∈ T, Q)) ^ s :=
          Nat.pow_le_pow_left hclog s
        _ = (2 ^ s) ^ Nat.clog 2 (∏ Q ∈ T, Q) := by
          rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        _ ≤ (∏ Q ∈ T, Q ^ σ Q) ^ Nat.clog 2 (∏ Q ∈ T, Q) :=
          Nat.pow_le_pow_left h2s (Nat.clog 2 (∏ Q ∈ T, Q))
    refine ⟨e, k, w, he_le, hfac, hw_pow.trans (Nat.mul_le_mul_left _ hP_pow_s)⟩

/- Section 2: Full Finite-Set Two-Sided Ridout 1957 Theorem -/

private lemma rpow_bound_of_pow_le {w P m C G : ℕ} (hG : 1 ≤ G)
    (h : w ^ G ≤ P ^ (G * G) * m ^ C) :
    (w : ℝ) ≤ (P : ℝ) ^ G * (m : ℝ) ^ ((C : ℝ) / (G : ℝ)) := by
  have hG_pos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast (by omega : 0 < G)
  have hG_ne : (G : ℝ) ≠ 0 := hG_pos.ne'
  have hR : ((w : ℝ) ^ G) ≤ (P : ℝ) ^ (G * G) * (m : ℝ) ^ C := by exact_mod_cast h
  have hpow := Real.rpow_le_rpow (by positivity) hR (by positivity : (0 : ℝ) ≤ 1 / (G : ℝ))
  have hlhs : ((w : ℝ) ^ G) ^ (1 / (G : ℝ)) = (w : ℝ) := by
    rw [← Real.rpow_natCast (w : ℝ) G, ← Real.rpow_mul (Nat.cast_nonneg w),
      mul_one_div_cancel hG_ne, Real.rpow_one]
  have hrhs1 : ((P : ℝ) ^ (G * G)) ^ (1 / (G : ℝ)) = (P : ℝ) ^ G := by
    rw [← Real.rpow_natCast (P : ℝ) (G * G), ← Real.rpow_mul (Nat.cast_nonneg P),
      Nat.cast_mul, mul_assoc, mul_one_div_cancel hG_ne, mul_one, Real.rpow_natCast]
  have hrhs2 : ((m : ℝ) ^ C) ^ (1 / (G : ℝ)) = (m : ℝ) ^ ((C : ℝ) / (G : ℝ)) := by
    rw [← Real.rpow_natCast (m : ℝ) C, ← Real.rpow_mul (Nat.cast_nonneg m),
      mul_one_div]
  rw [hlhs, Real.mul_rpow (by positivity) (by positivity), hrhs1, hrhs2] at hpow
  exact hpow

/-- Full finite-set two-sided Ridout 1957 theorem: for any nonzero real algebraic
number `α`, any finite sets `S, T` of integers `≥ 2`, exponents `0 ≤ μ, ν ≤ 1`
with `μ + ν < κ`, and constant `1 ≤ c`, there are only finitely many coprime
rational approximations `p / q` satisfying `|α - p / q| < q ^ (-κ)` where `p`
factors over `S` up to a free factor bounded by `c * |p| ^ μ` and `q` factors
over `T` up to a free factor bounded by `c * q ^ ν`. -/
theorem ridout_finite_set
    (α : ℝ) (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0)
    (S T : Finset ℕ) (hS : ∀ P ∈ S, 2 ≤ P) (hT : ∀ Q ∈ T, 2 ≤ Q)
    (μ ν c κ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hc : 1 ≤ c) (hκ : μ + ν < κ) :
    {x : ℤ × ℕ | 1 ≤ x.2 ∧ IsCoprime x.1 (x.2 : ℤ) ∧
      (∃ (u : ℤ) (ρ : ℕ → ℕ), x.1 = u * ∏ P ∈ S, (P : ℤ) ^ ρ P ∧ |(u : ℝ)| ≤ c * |(x.1 : ℝ)| ^ μ) ∧
      (∃ (v : ℕ) (σ : ℕ → ℕ), x.2 = v * ∏ Q ∈ T, Q ^ σ Q ∧ (v : ℝ) ≤ c * (x.2 : ℝ) ^ ν) ∧
      |α - (x.1 : ℝ) / (x.2 : ℝ)| < (x.2 : ℝ) ^ (-κ)}.Finite := by
  let _ := hμ1
  let _ := hν1
  let δ : ℝ := κ - (μ + ν)
  have hδ_pos : 0 < δ := sub_pos.mpr hκ
  let P_S : ℕ := ∏ P ∈ S, P
  let P_T : ℕ := ∏ Q ∈ T, Q
  have hPS_ge1 : 1 ≤ P_S := Finset.one_le_prod fun P hP => by have := hS P hP; omega
  have hPT_ge1 : 1 ≤ P_T := Finset.one_le_prod fun Q hQ => by have := hT Q hQ; omega
  let C_S : ℕ := Nat.clog 2 P_S
  let C_T : ℕ := Nat.clog 2 P_T
  let G : ℕ := max 1 (max (Nat.ceil ((3 * (C_S : ℝ)) / δ) + 1)
    (Nat.ceil ((3 * (C_T : ℝ)) / δ) + 1))
  have hG : 1 ≤ G := le_max_left _ _
  have hG_pos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast (by omega : 0 < G)
  have hCS_lt : (C_S : ℝ) / (G : ℝ) < δ / 3 := by
    have hlt_nat : Nat.ceil ((3 * (C_S : ℝ)) / δ) < G := by
      have h1 : Nat.ceil ((3 * (C_S : ℝ)) / δ) + 1 ≤ G :=
        (le_max_left _ _).trans (le_max_right _ _)
      omega
    have h1 : (3 * (C_S : ℝ)) / δ < (G : ℝ) :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast hlt_nat)
    have h2 : 3 * (C_S : ℝ) < (G : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp h1
    rw [div_lt_div_iff₀ hG_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  have hCT_lt : (C_T : ℝ) / (G : ℝ) < δ / 3 := by
    have hlt_nat : Nat.ceil ((3 * (C_T : ℝ)) / δ) < G := by
      have h1 : Nat.ceil ((3 * (C_T : ℝ)) / δ) + 1 ≤ G :=
        (le_max_right _ _).trans (le_max_right _ _)
      omega
    have h1 : (3 * (C_T : ℝ)) / δ < (G : ℝ) :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast hlt_nat)
    have h2 : 3 * (C_T : ℝ) < (G : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp h1
    rw [div_lt_div_iff₀ hG_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  let μ' : ℝ := min 1 (μ + (C_S : ℝ) / (G : ℝ))
  let ν' : ℝ := min 1 (ν + (C_T : ℝ) / (G : ℝ))
  have hμ'0 : 0 ≤ μ' := le_min zero_le_one (add_nonneg hμ0 (by positivity))
  have hμ'1 : μ' ≤ 1 := min_le_left _ _
  have hν'0 : 0 ≤ ν' := le_min zero_le_one (add_nonneg hν0 (by positivity))
  have hν'1 : ν' ≤ 1 := min_le_left _ _
  have hκ' : μ' + ν' < κ := by
    have h1 : μ' ≤ μ + (C_S : ℝ) / (G : ℝ) := min_le_right _ _
    have h2 : ν' ≤ ν + (C_T : ℝ) / (G : ℝ) := min_le_right _ _
    dsimp [δ] at hCS_lt hCT_lt
    linarith
  let c' : ℝ := c * (P_S : ℝ) ^ G * (P_T : ℝ) ^ G
  have hPS_pow_ge1 : (1 : ℝ) ≤ (P_S : ℝ) ^ G :=
    one_le_pow₀ (by exact_mod_cast hPS_ge1)
  have hPT_pow_ge1 : (1 : ℝ) ≤ (P_T : ℝ) ^ G :=
    one_le_pow₀ (by exact_mod_cast hPT_ge1)
  have hc' : 1 ≤ c' := by
    have h1 : 1 ≤ c * (P_S : ℝ) ^ G := one_le_mul_of_one_le_of_one_le hc hPS_pow_ge1
    exact one_le_mul_of_one_le_of_one_le h1 hPT_pow_ge1
  have hcS_le : c * (P_S : ℝ) ^ G ≤ c' :=
    le_mul_of_one_le_right (mul_nonneg (by linarith) (by positivity)) hPT_pow_ge1
  have hcT_le : c * (P_T : ℝ) ^ G ≤ c' := by
    calc
      c * (P_T : ℝ) ^ G = (c * 1) * (P_T : ℝ) ^ G := by ring
      _ ≤ (c * (P_S : ℝ) ^ G) * (P_T : ℝ) ^ G := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left hPS_pow_ge1 (by linarith)
  let baseS : (↥S → Fin (G + 1)) → ℕ := fun f => ∏ P ∈ S.attach, P.1 ^ (f P).1
  let baseT : (↥T → Fin (G + 1)) → ℕ := fun f => ∏ Q ∈ T.attach, Q.1 ^ (f Q).1
  have hbaseS_ge1 : ∀ f, 1 ≤ baseS f := fun f =>
    Finset.one_le_prod fun P _ => Nat.one_le_pow _ _ (by have := hS P.1 P.2; omega)
  have hbaseT_ge1 : ∀ f, 1 ≤ baseT f := fun f =>
    Finset.one_le_prod fun Q _ => Nat.one_le_pow _ _ (by have := hT Q.1 Q.2; omega)
  let coreSet : (↥S → Fin (G + 1)) × (↥T → Fin (G + 1)) → Set (ℤ × ℕ) := fun idx =>
    {x : ℤ × ℕ | 1 ≤ x.2 ∧ IsCoprime x.1 (x.2 : ℤ) ∧
      (∃ (u : ℤ) (l : ℕ), x.1 = u * (baseS idx.1 : ℤ) ^ l ∧ |(u : ℝ)| ≤ c' * |(x.1 : ℝ)| ^ μ') ∧
      (∃ v k : ℕ, x.2 = v * baseT idx.2 ^ k ∧ (v : ℝ) ≤ c' * (x.2 : ℝ) ^ ν') ∧
      |α - (x.1 : ℝ) / (x.2 : ℝ)| < (x.2 : ℝ) ^ (-κ)}
  have hunion_fin : (({((0 : ℤ), (1 : ℕ))} : Set (ℤ × ℕ)) ∪ ⋃ idx, coreSet idx).Finite :=
    (Set.finite_singleton _).union
      (Set.finite_iUnion fun idx =>
        ridout_two_sided_core α hα hα0 (baseS idx.1) (baseT idx.2)
          (hbaseS_ge1 idx.1) (hbaseT_ge1 idx.2) μ' ν' c' κ hμ'0 hμ'1 hν'0 hν'1 hc' hκ')
  refine hunion_fin.subset ?_
  rintro ⟨p, q⟩ ⟨hq1, hcop, ⟨u, ρ, hp_eq, hu_bd⟩, ⟨v, σ, hq_eq, hv_bd⟩, happrox⟩
  dsimp only at hq1 hcop hp_eq hu_bd hq_eq hv_bd happrox
  by_cases hp0 : p = 0
  · left
    have hunit : IsUnit (q : ℤ) := isCoprime_zero_left.mp (hp0 ▸ hcop)
    rcases Int.isUnit_iff.mp hunit with hq_pos1 | hq_neg1
    · have hq_nat : q = 1 := by omega
      simp [hp0, hq_nat]
    · omega
  · right
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hv_pos : 1 ≤ v := by
      rcases Nat.eq_zero_or_pos v with hv0 | hv_gt
      · rw [hv0, zero_mul] at hq_eq
        omega
      · exact hv_gt
    have hprodT_le_q : ∏ Q ∈ T, Q ^ σ Q ≤ q := by
      calc
        ∏ Q ∈ T, Q ^ σ Q = 1 * ∏ Q ∈ T, Q ^ σ Q := (one_mul _).symm
        _ ≤ v * ∏ Q ∈ T, Q ^ σ Q := Nat.mul_le_mul_right _ hv_pos
        _ = q := hq_eq.symm
    obtain ⟨e_T, k_T, w_T, heT_le, hfac_T, hwT_bd⟩ :=
      exists_base_rounding_of_finset_prod_pow T σ G hG hT
    let fT : ↥T → Fin (G + 1) := fun Q => ⟨e_T Q.1, Nat.lt_succ_of_le (heT_le Q.1 Q.2)⟩
    have hbaseT_eq : baseT fT = ∏ Q ∈ T, Q ^ e_T Q := by
      dsimp [baseT, fT]
      exact Finset.prod_attach T (fun Q => Q ^ e_T Q)
    have hq_fac' : q = (v * w_T) * (baseT fT) ^ k_T := by
      rw [hq_eq, hfac_T, hbaseT_eq, mul_assoc]
    have hwT_bd_q : w_T ^ G ≤ P_T ^ (G * G) * q ^ C_T :=
      hwT_bd.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hprodT_le_q C_T))
    have hwT_real : (w_T : ℝ) ≤ (P_T : ℝ) ^ G * (q : ℝ) ^ ((C_T : ℝ) / (G : ℝ)) :=
      rpow_bound_of_pow_le hG hwT_bd_q
    have hvwT_bd : ((v * w_T : ℕ) : ℝ) ≤ c' * (q : ℝ) ^ ν' := by
      rcases le_total (ν + (C_T : ℝ) / (G : ℝ)) 1 with hle1 | hge1
      · have hν'_eq : ν' = ν + (C_T : ℝ) / (G : ℝ) := min_eq_right hle1
        rw [hν'_eq, Nat.cast_mul]
        calc
          (v : ℝ) * (w_T : ℝ) ≤ (c * (q : ℝ) ^ ν) * ((P_T : ℝ) ^ G * (q : ℝ) ^ ((C_T : ℝ) / (G : ℝ))) :=
            mul_le_mul hv_bd hwT_real (Nat.cast_nonneg w_T) (by positivity)
          _ = (c * (P_T : ℝ) ^ G) * ((q : ℝ) ^ ν * (q : ℝ) ^ ((C_T : ℝ) / (G : ℝ))) := by ring
          _ = (c * (P_T : ℝ) ^ G) * (q : ℝ) ^ (ν + (C_T : ℝ) / (G : ℝ)) := by
            rw [← Real.rpow_add hq_pos]
          _ ≤ c' * (q : ℝ) ^ (ν + (C_T : ℝ) / (G : ℝ)) :=
            mul_le_mul_of_nonneg_right hcT_le (by positivity)
      · have hν'_eq : ν' = 1 := min_eq_left hge1
        rw [hν'_eq, Real.rpow_one]
        have hvwT_le_q : v * w_T ≤ q := by
          calc
            v * w_T = (v * w_T) * 1 := (mul_one _).symm
            _ ≤ (v * w_T) * (baseT fT) ^ k_T :=
              Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (hbaseT_ge1 fT))
            _ = q := hq_fac'.symm
        have hvwT_real : ((v * w_T : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hvwT_le_q
        exact hvwT_real.trans (le_mul_of_one_le_left hq_pos.le hc')
    have hu_ne : u ≠ 0 := by
      intro hu0
      rw [hu0, zero_mul] at hp_eq
      exact hp0 hp_eq
    have hu_abs_ge1 : (1 : ℝ) ≤ |(u : ℝ)| := by
      have : (1 : ℤ) ≤ |u| := Int.one_le_abs hu_ne
      exact_mod_cast this
    have hp_abs_eq : |(p : ℝ)| = |(u : ℝ)| * ((∏ P ∈ S, P ^ ρ P : ℕ) : ℝ) := by
      have hp_nat_cast : (∏ P ∈ S, (P : ℤ) ^ ρ P) = ((∏ P ∈ S, P ^ ρ P : ℕ) : ℤ) := by
        push_cast
        rfl
      have hpR : (p : ℝ) = (u : ℝ) * ((∏ P ∈ S, P ^ ρ P : ℕ) : ℝ) := by
        exact_mod_cast (hp_nat_cast ▸ hp_eq)
      have hnonneg : (0 : ℝ) ≤ ((∏ P ∈ S, P ^ ρ P : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [hpR, abs_mul, abs_of_nonneg hnonneg]
    have hprodS_le_p : ((∏ P ∈ S, P ^ ρ P : ℕ) : ℝ) ≤ |(p : ℝ)| := by
      rw [hp_abs_eq]
      exact le_mul_of_one_le_left (Nat.cast_nonneg _) hu_abs_ge1
    obtain ⟨e_S, k_S, w_S, heS_le, hfac_S, hwS_bd⟩ :=
      exists_base_rounding_of_finset_prod_pow S ρ G hG hS
    let fS : ↥S → Fin (G + 1) := fun P => ⟨e_S P.1, Nat.lt_succ_of_le (heS_le P.1 P.2)⟩
    have hbaseS_eq : baseS fS = ∏ P ∈ S, P ^ e_S P := by
      dsimp [baseS, fS]
      exact Finset.prod_attach S (fun P => P ^ e_S P)
    let u' : ℤ := u * (w_S : ℤ)
    have hp_fac' : p = u' * (baseS fS : ℤ) ^ k_S := by
      have h1 : (∏ P ∈ S, (P : ℤ) ^ ρ P) = (w_S : ℤ) * (baseS fS : ℤ) ^ k_S := by
        have hnat : ∏ P ∈ S, P ^ ρ P = w_S * (baseS fS) ^ k_S := by
          rw [hfac_S, hbaseS_eq]
        exact_mod_cast hnat
      rw [hp_eq, h1]
      dsimp [u']
      ring
    have hwS_real : (w_S : ℝ) ≤ (P_S : ℝ) ^ G * |(p : ℝ)| ^ ((C_S : ℝ) / (G : ℝ)) := by
      have h1 : (w_S : ℝ) ≤ (P_S : ℝ) ^ G * ((∏ P ∈ S, P ^ ρ P : ℕ) : ℝ) ^ ((C_S : ℝ) / (G : ℝ)) :=
        rpow_bound_of_pow_le hG hwS_bd
      have h2 : ((∏ P ∈ S, P ^ ρ P : ℕ) : ℝ) ^ ((C_S : ℝ) / (G : ℝ)) ≤
          |(p : ℝ)| ^ ((C_S : ℝ) / (G : ℝ)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hprodS_le_p (by positivity)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hp_pos : 0 < |(p : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hp0)
    have hu'_bd : |(u' : ℝ)| ≤ c' * |(p : ℝ)| ^ μ' := by
      rcases le_total (μ + (C_S : ℝ) / (G : ℝ)) 1 with hle1 | hge1
      · have hμ'_eq : μ' = μ + (C_S : ℝ) / (G : ℝ) := min_eq_right hle1
        rw [hμ'_eq]
        have hu'_abs : |(u' : ℝ)| = |(u : ℝ)| * (w_S : ℝ) := by
          dsimp [u']
          push_cast
          have hw_nonneg : (0 : ℝ) ≤ (w_S : ℝ) := Nat.cast_nonneg w_S
          rw [abs_mul, abs_of_nonneg hw_nonneg]
        rw [hu'_abs]
        calc
          |(u : ℝ)| * (w_S : ℝ) ≤ (c * |(p : ℝ)| ^ μ) * ((P_S : ℝ) ^ G * |(p : ℝ)| ^ ((C_S : ℝ) / (G : ℝ))) :=
            mul_le_mul hu_bd hwS_real (Nat.cast_nonneg w_S) (by positivity)
          _ = (c * (P_S : ℝ) ^ G) * (|(p : ℝ)| ^ μ * |(p : ℝ)| ^ ((C_S : ℝ) / (G : ℝ))) := by ring
          _ = (c * (P_S : ℝ) ^ G) * |(p : ℝ)| ^ (μ + (C_S : ℝ) / (G : ℝ)) := by
            rw [← Real.rpow_add hp_pos]
          _ ≤ c' * |(p : ℝ)| ^ (μ + (C_S : ℝ) / (G : ℝ)) :=
            mul_le_mul_of_nonneg_right hcS_le (by positivity)
      · have hμ'_eq : μ' = 1 := min_eq_left hge1
        rw [hμ'_eq, Real.rpow_one]
        have hp_abs_split : |(p : ℝ)| = |(u' : ℝ)| * ((baseS fS : ℝ) ^ k_S) := by
          have hpR : (p : ℝ) = (u' : ℝ) * (baseS fS : ℝ) ^ k_S := by exact_mod_cast hp_fac'
          have hbase_nonneg : (0 : ℝ) ≤ (baseS fS : ℝ) ^ k_S := pow_nonneg (Nat.cast_nonneg _) _
          rw [hpR, abs_mul, abs_of_nonneg hbase_nonneg]
        have hbase_pow_ge1 : (1 : ℝ) ≤ (baseS fS : ℝ) ^ k_S :=
          one_le_pow₀ (by exact_mod_cast hbaseS_ge1 fS)
        have hu'_le_p : |(u' : ℝ)| ≤ |(p : ℝ)| := by
          rw [hp_abs_split]
          exact le_mul_of_one_le_right (abs_nonneg _) hbase_pow_ge1
        exact hu'_le_p.trans (le_mul_of_one_le_left (abs_nonneg _) hc')
    exact Set.mem_iUnion.mpr ⟨(fS, fT), hq1, hcop,
      ⟨u', k_S, hp_fac', hu'_bd⟩, ⟨v * w_T, k_T, hq_fac', hvwT_bd⟩, happrox⟩

/- Section 3: Composite-Base Sparse Series and Base-10 Reciprocal Fibonacci Series -/

private lemma isCoprime_sparsePrefixNum_pow (b : ℕ) {a : ℕ → ℕ} (ha : StrictMono a) (N : ℕ) :
    IsCoprime (sparsePrefixNum b a N) ((b ^ a N : ℕ) : ℤ) := by
  have hsplit : ∃ m : ℤ, sparsePrefixNum b a N = (b : ℤ) * m + 1 := by
    unfold sparsePrefixNum
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero]
    have hterm : ∀ n ∈ Finset.range N,
        (b : ℤ) ^ (a N - a n) = (b : ℤ) * (b : ℤ) ^ (a N - a n - 1) := by
      intro n hn
      have hn_lt : n < N := Finset.mem_range.mp hn
      have ha_lt : a n < a N := ha hn_lt
      have hpos : 1 ≤ a N - a n := by omega
      rw [← pow_succ', Nat.sub_add_cancel hpos]
    refine ⟨∑ n ∈ Finset.range N, (b : ℤ) ^ (a N - a n - 1), ?_⟩
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  rcases hsplit with ⟨m, hm⟩
  have hcop_base : IsCoprime (sparsePrefixNum b a N) (b : ℤ) :=
    ⟨1, -m, by rw [hm]; ring⟩
  simpa [Nat.cast_pow] using hcop_base.pow_right (n := a N)

/-- For any integer base `b ≥ 2`, strictly increasing `a : ℕ → ℕ`, and `δ > 0`
such that `(1 + δ) * a n ≤ a (n + 1)` holds frequently, the sparse base-`b`
series `∑' n : ℕ, ((b : ℝ) ^ a n)⁻¹` is transcendental over `ℚ`. -/
theorem transcendental_sparse_int_base_series
    (b : ℕ) (hb : 2 ≤ b) (a : ℕ → ℕ) (ha : StrictMono a)
    (δ : ℝ) (hδ : 0 < δ)
    (hgap : ∃ᶠ n in Filter.atTop, (1 + δ) * (a n : ℝ) ≤ (a (n + 1) : ℝ)) :
    Transcendental ℚ (∑' n : ℕ, ((b : ℝ) ^ a n)⁻¹) := by
  set x : ℝ := ∑' n : ℕ, ((b : ℝ) ^ a n)⁻¹
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
  have hb_ge2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hx_sum : Summable (fun n : ℕ => ((b : ℝ) ^ a n)⁻¹) :=
    summable_prime_base_inv_pow hb ha
  have hx_pos : 0 < x := by
    have h0_pos : 0 < ((b : ℝ) ^ a 0)⁻¹ := inv_pos.mpr (pow_pos hb_pos _)
    have h0_le : ((b : ℝ) ^ a 0)⁻¹ ≤ x :=
      hx_sum.le_tsum 0 (fun n _ => inv_nonneg.mpr (by positivity))
    exact lt_of_lt_of_le h0_pos h0_le
  have hx_ne : x ≠ 0 := hx_pos.ne'
  intro hAlg
  have hfin := ridout_two_sided_core x hAlg hx_ne 1 b le_rfl (by omega : 1 ≤ b)
    1 0 1 (1 + δ / 2) zero_le_one le_rfl le_rfl zero_le_one le_rfl (by linarith)
  set S : Set (ℤ × ℕ) :=
    {z : ℤ × ℕ | 1 ≤ z.2 ∧ IsCoprime z.1 (z.2 : ℤ) ∧
      (∃ (u : ℤ) (l : ℕ), z.1 = u * ((1 : ℕ) : ℤ) ^ l ∧ |(u : ℝ)| ≤ 1 * |(z.1 : ℝ)| ^ (1 : ℝ)) ∧
      (∃ v k : ℕ, z.2 = v * b ^ k ∧ (v : ℝ) ≤ 1 * (z.2 : ℝ) ^ (0 : ℝ)) ∧
      |x - (z.1 : ℝ) / (z.2 : ℝ)| < (z.2 : ℝ) ^ (-(1 + δ / 2))}
  obtain ⟨M, hM⟩ := (hfin.image Prod.snd).bddAbove
  let N₀ : ℕ := max (M + 1) (Nat.ceil (4 / δ))
  obtain ⟨N, hgapN, hN_ge⟩ := (hgap.and_eventually (Filter.eventually_ge_atTop N₀)).exists
  have hN_M : M + 1 ≤ N := (le_max_left _ _).trans hN_ge
  have hN_δ : Nat.ceil (4 / δ) ≤ N := (le_max_right _ _).trans hN_ge
  have haN_ge_N : (N : ℝ) ≤ (a N : ℝ) := by exact_mod_cast ha.id_le N
  have h2_le_half_δa : 2 ≤ (δ / 2) * (a N : ℝ) := by
    have h1 : 4 / δ ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN_δ)
    have h2 : 4 ≤ δ * (N : ℝ) := by
      have := mul_le_mul_of_nonneg_left h1 hδ.le
      rwa [mul_div_cancel₀ _ hδ.ne'] at this
    linarith [mul_le_mul_of_nonneg_left haN_ge_N (by linarith : 0 ≤ δ / 2)]
  have htwo_lt_rpow : (2 : ℝ) < (b : ℝ) ^ ((δ / 2) * (a N : ℝ)) := by
    have h1 : (2 : ℝ) < (b : ℝ) ^ (2 : ℝ) := by
      have hsq : (b : ℝ) ^ (2 : ℝ) = (b : ℝ) ^ (2 : ℕ) := Real.rpow_natCast _ 2
      rw [hsq]
      nlinarith
    have h2 : (b : ℝ) ^ (2 : ℝ) ≤ (b : ℝ) ^ ((δ / 2) * (a N : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hb_ge1 h2_le_half_δa
    exact h1.trans_le h2
  have hrpow_next : (b : ℝ) ^ ((1 + δ) * (a N : ℝ)) ≤ (b : ℝ) ^ (a (N + 1) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hb_ge1 hgapN
  have hrpow_split :
      (b : ℝ) ^ ((1 + δ) * (a N : ℝ)) =
        (b : ℝ) ^ ((1 + δ / 2) * (a N : ℝ)) * (b : ℝ) ^ ((δ / 2) * (a N : ℝ)) := by
    rw [← Real.rpow_add hb_pos]
    congr 1
    ring
  have hpow_next_pos : 0 < (b : ℝ) ^ (a (N + 1) : ℝ) := Real.rpow_pos_of_pos hb_pos _
  have hpow_half_pos : 0 < (b : ℝ) ^ ((1 + δ / 2) * (a N : ℝ)) := Real.rpow_pos_of_pos hb_pos _
  have h2_lt_ratio :
      2 * (b : ℝ) ^ ((1 + δ / 2) * (a N : ℝ)) < (b : ℝ) ^ (a (N + 1) : ℝ) := by
    calc
      2 * (b : ℝ) ^ ((1 + δ / 2) * (a N : ℝ))
          = (b : ℝ) ^ ((1 + δ / 2) * (a N : ℝ)) * 2 := mul_comm _ _
      _ < (b : ℝ) ^ ((1 + δ / 2) * (a N : ℝ)) * (b : ℝ) ^ ((δ / 2) * (a N : ℝ)) :=
            mul_lt_mul_of_pos_left htwo_lt_rpow hpow_half_pos
      _ = (b : ℝ) ^ ((1 + δ) * (a N : ℝ)) := hrpow_split.symm
      _ ≤ (b : ℝ) ^ (a (N + 1) : ℝ) := hrpow_next
  have h2_div_lt :
      2 / (b : ℝ) ^ a (N + 1) < ((b : ℝ) ^ a N) ^ (-(1 + δ / 2)) := by
    have h1 : (b : ℝ) ^ a (N + 1) = (b : ℝ) ^ (a (N + 1) : ℝ) := (Real.rpow_natCast _ _).symm
    have h2 : ((b : ℝ) ^ a N) ^ (-(1 + δ / 2)) = ((b : ℝ) ^ ((1 + δ / 2) * (a N : ℝ)))⁻¹ := by
      rw [← Real.rpow_natCast (b : ℝ) (a N), ← Real.rpow_mul hb_pos.le,
        show (a N : ℝ) * -(1 + δ / 2) = -((1 + δ / 2) * (a N : ℝ)) by ring,
        Real.rpow_neg hb_pos.le]
    rw [h1, h2, inv_eq_one_div, div_lt_div_iff₀ hpow_next_pos hpow_half_pos, one_mul]
    exact h2_lt_ratio
  obtain ⟨hpos, hle⟩ := sparse_tail_bounds hb ha N
  change 0 < x - (sparsePrefixNum b a N : ℝ) / (b : ℝ) ^ a N at hpos
  change x - (sparsePrefixNum b a N : ℝ) / (b : ℝ) ^ a N ≤ 2 / (b : ℝ) ^ a (N + 1) at hle
  have hmem : (sparsePrefixNum b a N, b ^ a N) ∈ S := by
    refine ⟨Nat.one_le_pow _ _ (by omega), isCoprime_sparsePrefixNum_pow b ha N,
      ⟨sparsePrefixNum b a N, 0, by simp, by simp [Real.rpow_one]⟩,
      ⟨1, a N, by simp, by simp [Real.rpow_zero]⟩, ?_⟩
    change |x - (sparsePrefixNum b a N : ℝ) / ((b ^ a N : ℕ) : ℝ)| <
      ((b ^ a N : ℕ) : ℝ) ^ (-(1 + δ / 2))
    rw [Nat.cast_pow, abs_of_pos hpos]
    exact hle.trans_lt h2_div_lt
  have hpow_le_M : b ^ a N ≤ M := hM ⟨(sparsePrefixNum b a N, b ^ a N), hmem, rfl⟩
  have hN_lt_pow : N < b ^ a N := by
    calc
      N ≤ a N := ha.id_le N
      _ < 2 ^ a N := Nat.lt_two_pow_self
      _ ≤ b ^ a N := Nat.pow_le_pow_left hb (a N)
  omega

/-- The base-10 reciprocal Fibonacci series `∑' n : ℕ, ((10 : ℝ) ^ Nat.fib (n + 2))⁻¹`
is transcendental over `ℚ`. -/
theorem transcendental_ten_pow_inv_fib :
    Transcendental ℚ (∑' n : ℕ, ((10 : ℝ) ^ Nat.fib (n + 2))⁻¹) := by
  refine transcendental_sparse_int_base_series 10 (by omega)
    (fun n => Nat.fib (n + 2)) Nat.fib_add_two_strictMono (1 / 2) (by norm_num) ?_
  refine Filter.Eventually.frequently (Filter.Eventually.of_forall fun n => ?_)
  have hle : Nat.fib (n + 1) ≤ Nat.fib (n + 2) := Nat.fib_le_fib_succ
  have hrec : Nat.fib (n + 1 + 2) = Nat.fib (n + 1) + Nat.fib (n + 2) := by
    rw [show n + 1 + 2 = (n + 1) + 2 by omega, Nat.fib_add_two]
  have hle_nat : 3 * Nat.fib (n + 2) ≤ 2 * Nat.fib (n + 1 + 2) := by
    have h0 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
    have h1 : Nat.fib n ≤ Nat.fib (n + 1) := Nat.fib_le_fib_succ
    omega
  have hle_real : (3 : ℝ) * (Nat.fib (n + 2) : ℝ) ≤ 2 * (Nat.fib (n + 1 + 2) : ℝ) := by
    exact_mod_cast hle_nat
  linarith

/- Section 4: O3 Necessity Controls -/

/-- O3 nonzero-alpha control for `ridout_finite_set`: at `α = 0`, `S = ∅`,
`T = {2, 3}`, and `κ = 1 / 2`, `x = (1, 6 ^ (k + 1))` gives infinitely many solutions. -/
theorem o3_ridout_finite_set_requires_alpha_ne_zero :
    ¬ {x : ℤ × ℕ | 1 ≤ x.2 ∧ IsCoprime x.1 (x.2 : ℤ) ∧
      (∃ (u : ℤ) (ρ : ℕ → ℕ), x.1 = u * ∏ P ∈ (∅ : Finset ℕ), (P : ℤ) ^ ρ P ∧
        |(u : ℝ)| ≤ 1 * |(x.1 : ℝ)| ^ (0 : ℝ)) ∧
      (∃ (v : ℕ) (σ : ℕ → ℕ), x.2 = v * ∏ Q ∈ ({2, 3} : Finset ℕ), Q ^ σ Q ∧
        (v : ℝ) ≤ 1 * (x.2 : ℝ) ^ (0 : ℝ)) ∧
      |(0 : ℝ) - (x.1 : ℝ) / (x.2 : ℝ)| < (x.2 : ℝ) ^ (-(1 / 2 : ℝ))}.Finite := by
  intro hfin
  let f : ℕ → ℤ × ℕ := fun k => (1, 6 ^ (k + 1))
  have hf_inj : Function.Injective f := fun k₁ k₂ h => by
    have hsnd : 6 ^ (k₁ + 1) = 6 ^ (k₂ + 1) := congr_arg Prod.snd h
    have hinj := Nat.pow_right_injective (by omega : 2 ≤ 6) hsnd
    omega
  have hsub : Set.range f ⊆
      {x : ℤ × ℕ | 1 ≤ x.2 ∧ IsCoprime x.1 (x.2 : ℤ) ∧
        (∃ (u : ℤ) (ρ : ℕ → ℕ), x.1 = u * ∏ P ∈ (∅ : Finset ℕ), (P : ℤ) ^ ρ P ∧
          |(u : ℝ)| ≤ 1 * |(x.1 : ℝ)| ^ (0 : ℝ)) ∧
        (∃ (v : ℕ) (σ : ℕ → ℕ), x.2 = v * ∏ Q ∈ ({2, 3} : Finset ℕ), Q ^ σ Q ∧
          (v : ℝ) ≤ 1 * (x.2 : ℝ) ^ (0 : ℝ)) ∧
        |(0 : ℝ) - (x.1 : ℝ) / (x.2 : ℝ)| < (x.2 : ℝ) ^ (-(1 / 2 : ℝ))} := by
    rintro x ⟨k, rfl⟩
    dsimp only [f]
    have hpow_ge6 : 6 ≤ 6 ^ (k + 1) := by
      calc
        6 = 6 ^ 1 := (pow_one 6).symm
        _ ≤ 6 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_add_left 1 k)
    have hpow_gt1 : (1 : ℝ) < ((6 ^ (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 < 6 ^ (k + 1))
    have hpow_pos : (0 : ℝ) < ((6 ^ (k + 1) : ℕ) : ℝ) := by linarith
    have hprod23 : ∏ Q ∈ ({2, 3} : Finset ℕ), Q ^ (k + 1) = 6 ^ (k + 1) := by
      rw [Finset.prod_pair (by omega : 2 ≠ 3), ← mul_pow]
      norm_num
    refine ⟨by omega, isCoprime_one_left,
      ⟨1, fun _ => 0, by simp, by simp⟩,
      ⟨1, fun _ => k + 1, by simp [hprod23], by simp⟩, ?_⟩
    change |(0 : ℝ) - (1 : ℝ) / ((6 ^ (k + 1) : ℕ) : ℝ)| <
      ((6 ^ (k + 1) : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
    rw [zero_sub, abs_neg, abs_of_pos (one_div_pos.mpr hpow_pos), one_div, ← Real.rpow_neg_one]
    exact Real.rpow_lt_rpow_of_exponent_lt hpow_gt1 (by norm_num)
  exact (Set.infinite_range_of_injective hf_inj) (hfin.subset hsub)

/-- O3 strict-exponent control for `ridout_finite_set`: at `α = 1`, `S = {2}`,
`T = {3}`, and `κ = μ + ν = 0`, `x = (2 ^ (k + 1), 3 ^ (k + 1))` gives
infinitely many solutions. -/
theorem o3_ridout_finite_set_requires_strict_kappa :
    ¬ {x : ℤ × ℕ | 1 ≤ x.2 ∧ IsCoprime x.1 (x.2 : ℤ) ∧
      (∃ (u : ℤ) (ρ : ℕ → ℕ), x.1 = u * ∏ P ∈ ({2} : Finset ℕ), (P : ℤ) ^ ρ P ∧
        |(u : ℝ)| ≤ 1 * |(x.1 : ℝ)| ^ (0 : ℝ)) ∧
      (∃ (v : ℕ) (σ : ℕ → ℕ), x.2 = v * ∏ Q ∈ ({3} : Finset ℕ), Q ^ σ Q ∧
        (v : ℝ) ≤ 1 * (x.2 : ℝ) ^ (0 : ℝ)) ∧
      |(1 : ℝ) - (x.1 : ℝ) / (x.2 : ℝ)| < (x.2 : ℝ) ^ (-(0 : ℝ))}.Finite := by
  intro hfin
  let f : ℕ → ℤ × ℕ := fun k => (((2 ^ (k + 1) : ℕ) : ℤ), 3 ^ (k + 1))
  have hf_inj : Function.Injective f := fun k₁ k₂ h => by
    have hsnd : 3 ^ (k₁ + 1) = 3 ^ (k₂ + 1) := congr_arg Prod.snd h
    have hinj := Nat.pow_right_injective (by omega : 2 ≤ 3) hsnd
    omega
  have hsub : Set.range f ⊆
      {x : ℤ × ℕ | 1 ≤ x.2 ∧ IsCoprime x.1 (x.2 : ℤ) ∧
        (∃ (u : ℤ) (ρ : ℕ → ℕ), x.1 = u * ∏ P ∈ ({2} : Finset ℕ), (P : ℤ) ^ ρ P ∧
          |(u : ℝ)| ≤ 1 * |(x.1 : ℝ)| ^ (0 : ℝ)) ∧
        (∃ (v : ℕ) (σ : ℕ → ℕ), x.2 = v * ∏ Q ∈ ({3} : Finset ℕ), Q ^ σ Q ∧
          (v : ℝ) ≤ 1 * (x.2 : ℝ) ^ (0 : ℝ)) ∧
        |(1 : ℝ) - (x.1 : ℝ) / (x.2 : ℝ)| < (x.2 : ℝ) ^ (-(0 : ℝ))} := by
    rintro x ⟨k, rfl⟩
    dsimp only [f]
    have hcop_nat : Nat.Coprime (2 ^ (k + 1)) (3 ^ (k + 1)) :=
      (by decide : Nat.Coprime 2 3).pow (k + 1) (k + 1)
    have hcop : IsCoprime (((2 ^ (k + 1) : ℕ) : ℤ)) ((3 ^ (k + 1) : ℕ) : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa [Int.natAbs_natCast] using hcop_nat)
    have h3_pos : (0 : ℝ) < ((3 ^ (k + 1) : ℕ) : ℝ) := by positivity
    have h2_pos : (0 : ℝ) < (((2 ^ (k + 1) : ℕ) : ℤ) : ℝ) := by positivity
    have h2_lt_3 : (((2 ^ (k + 1) : ℕ) : ℤ) : ℝ) < ((3 ^ (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_lt_pow_left (by omega : 2 < 3) (Nat.succ_ne_zero k)
    have hfrac_pos : 0 < (((2 ^ (k + 1) : ℕ) : ℤ) : ℝ) / ((3 ^ (k + 1) : ℕ) : ℝ) :=
      div_pos h2_pos h3_pos
    have hfrac_lt1 : (((2 ^ (k + 1) : ℕ) : ℤ) : ℝ) / ((3 ^ (k + 1) : ℕ) : ℝ) < 1 :=
      (div_lt_one h3_pos).mpr h2_lt_3
    refine ⟨Nat.one_le_pow _ _ (by omega), hcop,
      ⟨1, fun _ => k + 1, by simp, by simp⟩,
      ⟨1, fun _ => k + 1, by simp, by simp⟩, ?_⟩
    change |(1 : ℝ) - (((2 ^ (k + 1) : ℕ) : ℤ) : ℝ) / ((3 ^ (k + 1) : ℕ) : ℝ)| <
      ((3 ^ (k + 1) : ℕ) : ℝ) ^ (-(0 : ℝ))
    rw [neg_zero, Real.rpow_zero, abs_of_nonneg (by linarith)]
    linarith
  exact (Set.infinite_range_of_injective hf_inj) (hfin.subset hsub)

/-- O3 necessity control: without a `1 + δ` gap (`a n = n + 1`), the base-10
series sums to `1 / 9`. -/
theorem o3_geometric_ten_rational :
    (∑' n : ℕ, ((10 : ℝ) ^ (n + 1))⁻¹) = 1 / 9 := by
  have h : (fun n : ℕ => ((10 : ℝ) ^ (n + 1))⁻¹) =
      fun n : ℕ => (10 : ℝ)⁻¹ * ((10 : ℝ)⁻¹) ^ n := by
    ext n
    rw [pow_succ', mul_inv, inv_pow]
  rw [h, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

end

end PiTower.Staging.W21B1RidoutFiniteSet
