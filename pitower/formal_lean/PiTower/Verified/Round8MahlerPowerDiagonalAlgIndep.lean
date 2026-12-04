import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import PiTower.Verified.Round8EFunAlgebra
import PiTower.Verified.Round8MahlerDiscEval
import PiTower.Verified.Round8MahlerAuxAndDeg
import PiTower.Verified.Round8MahlerGapSeriesNotRational
import PiTower.Verified.Round8MahlerOrbitLiouville
import PiTower.Verified.Round8MahlerOrbitNonvanishing
import PiTower.Verified.Round8MahlerUpperAndFamilies

/-
# Power-Diagonal Affine Mahler Algebraic Independence

Algebraic independence of the values of a power-diagonal affine Mahler system
`f_i(z) = c^{e_i} f_i(z^d) + b_i(z)` (`d ≥ 2`, `c ≥ 2`, `b_i ∈ ℚ[z]`) at an algebraic point
`0 < |α| < 1`, when the `f_i` are algebraically independent over `ℚ[z]`.  This is the
constant-coefficient power-diagonal special case, in the line of Mahler (1930, Math. Z. 32;
Math. Ann. 103) and Kubota (1977, Math. Ann. 227).  It is a special case of, and does not claim,
the general theorem of Ku. Nishioka (1990) for systems with a matrix of rational functions.

Proof of the main theorem.  From a relation `Q(f(α)) = 0` form `F = Q(s^{e_i} f_i(z) + w_i)`.
  auxiliary function  (`exists_reduced_aux`)           `P_0 ≠ 0`, `ord_z ∑ P_j F^j ≥ p = m N`;
  upper bound         (`orbitVal_upper`)               `|P_0(p_k)| ≤ C₁^{k+1} |α|^{p d^k}`;
  non-vanishing       (`orbitVal_eventually_ne_zero`)  `P_0(p_k) ≠ 0` for large `k`;
  Liouville           (`orbitVal_liouville`)           `|P_0(p_k)| ≥ C₂^{-(k+1)} exp(-κ N d^k)`.
With `|α|^m ≤ exp(-(κ + 1))` these give `exp(N d^k) ≤ (C₁ C₂)^{k+1}`, false for large `k`.
-/

namespace PiTower.Round8MahlerPowerDiagonalAlgIndep

open PiTower.Round8EFunAlgebra (evalC)
open PiTower.Round8MahlerDiscEval
open PiTower.Round8MahlerAuxAndDeg (exists_reduced_aux degreeOf_coeff_auxF_le
  constantCoeff_auxF_ne_zero)
open PiTower.Round8MahlerOrbitLiouville (orbitVal_liouville)
open PiTower.Round8MahlerOrbitNonvanishing (orbitVal_eventually_ne_zero)
open PiTower.Round8MahlerUpperAndFamilies (orbitVal_upper eulerGap_algIndep gapSeries_algIndep)
open PiTower.Round8MahlerGapSeriesNotRational

/- ## Main theorem -/

private theorem sq_le_two_pow (k : ℕ) (hk : 4 ≤ k) : k ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ 2 k]
    nlinarith

private theorem lin_lt_two_pow (M k : ℕ) (hk : M + 4 ≤ k) : M * (k + 1) < 2 ^ k := by
  have h := sq_le_two_pow k (by omega)
  have h2 := Nat.mul_le_mul_right k hk
  nlinarith

/-- **Algebraic independence of the values of a power-diagonal affine Mahler system.**
Let `d ≥ 2`, `c ≥ 2`, and let `f_1, …, f_r ∈ ℚ⟦z⟧` satisfy `f_i(z) = c^{e_i} f_i(z^d) + b_i(z)` with
`b_i ∈ ℚ[z]`.  If `f_1, …, f_r` are algebraically independent over `ℚ[z]`, then for every algebraic
`α` with `0 < |α| < 1` the values `f_1(α), …, f_r(α)` are algebraically independent over `ℚ`.
Constant-coefficient power-diagonal special case in the line of Mahler (1930, Math. Z. 32;
Math. Ann. 103) and Kubota (1977, Math. Ann. 227); not the general theorem of Ku. Nishioka
(1990). -/
theorem mahler_power_diagonal_algIndep {r : ℕ} (d : ℕ) (hd : 2 ≤ d) (c : ℕ) (hc : 2 ≤ c)
    (e : Fin r → ℕ) (b : Fin r → Polynomial ℚ) (f : Fin r → PowerSeries ℚ)
    (hsys : MahlerSys d (by omega) c e b f) (hfun : AlgebraicIndependent (Polynomial ℚ) f)
    (α : ℂ) (hα : IsAlgebraic ℚ α) (h0 : 0 < ‖α‖) (h1 : ‖α‖ < 1) :
    AlgebraicIndependent ℚ (fun i => evalC (f i) α) := by
  classical
  rw [algebraicIndependent_iff]
  intro Q hQ
  by_contra hQne
  obtain ⟨κ, -, hLiou⟩ := orbitVal_liouville d hd c e b α hα
  obtain ⟨m0, hm0⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).eventually
      (gt_mem_nhds (Real.exp_pos (-(κ + 1)))))
  have hmle : ‖α‖ ^ (m0 + 1) ≤ Real.exp (-(κ + 1)) := (hm0 (m0 + 1) (Nat.le_succ m0)).le
  obtain ⟨D', hD'⟩ : ∃ D' : ℕ, D' = Q.totalDegree * (1 + ∑ i, e i) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = (m0 + 1) * (D' + 1) ^ (r + 1) := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := by
    rw [hN]
    exact Nat.mul_pos (Nat.succ_pos m0) (pow_pos (Nat.succ_pos D') _)
  have hcount : (m0 + 1) * N * (N + N * D' + 1) ^ Fintype.card (Option (Fin r)) <
      (N + 1) ^ (Fintype.card (Option (Fin r)) + 2) := by
    rw [Fintype.card_option, Fintype.card_fin]
    have hle : N + N * D' + 1 ≤ (N + 1) * (D' + 1) := by nlinarith
    have hpos : 0 < (N + 1) ^ (r + 1) := pow_pos (Nat.succ_pos N) _
    calc (m0 + 1) * N * (N + N * D' + 1) ^ (r + 1)
        ≤ (m0 + 1) * N * ((N + 1) * (D' + 1)) ^ (r + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle _)
      _ = N * ((m0 + 1) * (D' + 1) ^ (r + 1)) * (N + 1) ^ (r + 1) := by
          rw [mul_pow]
          ring
      _ = N * N * (N + 1) ^ (r + 1) := by rw [← hN]
      _ < (N + 1) ^ 2 * (N + 1) ^ (r + 1) := Nat.mul_lt_mul_of_pos_right (by nlinarith) hpos
      _ = (N + 1) ^ (r + 1 + 2) := by ring
  obtain ⟨n, P, -, hP0, hdegX, hdegY, hdvd⟩ := exists_reduced_aux (auxF e f Q) D' N ((m0 + 1) * N)
    (fun n i => by rw [hD']; exact degreeOf_coeff_auxF_le e f Q n i)
    (constantCoeff_auxF_ne_zero e f Q hQne) hcount
  obtain ⟨C1, hC1, hup⟩ := orbitVal_upper d hd c e b f hsys α h0 h1 Q hQ n ((m0 + 1) * N) P hdvd
  obtain ⟨C2, hC2, hlow⟩ := hLiou N (P 0) (hdegX 0) (hdegY 0)
  obtain ⟨K0, hK0⟩ := Filter.eventually_atTop.mp
    (orbitVal_eventually_ne_zero d hd c hc e b f hsys hfun α h0 h1 (P 0) hP0)
  obtain ⟨M, hM⟩ := exists_nat_gt (C1 * C2)
  have hBM : C1 * C2 ≤ Real.exp M := by linarith [Real.add_one_le_exp (M : ℝ)]
  obtain ⟨k, hk1, hk2⟩ : ∃ k : ℕ, K0 ≤ k ∧ M + 4 ≤ k := ⟨max K0 (M + 4), le_max_left _ _, le_max_right _ _⟩
  have hlo := hlow k (hK0 k hk1)
  have hu := hup k
  have hpow : ‖α‖ ^ ((m0 + 1) * N * d ^ k) ≤ Real.exp (-(κ + 1) * ((N : ℝ) * (d : ℝ) ^ k)) := by
    calc ‖α‖ ^ ((m0 + 1) * N * d ^ k) = (‖α‖ ^ (m0 + 1)) ^ (N * d ^ k) := by rw [← pow_mul, mul_assoc]
      _ ≤ Real.exp (-(κ + 1)) ^ (N * d ^ k) := pow_le_pow_left₀ (pow_nonneg h0.le _) hmle _
      _ = Real.exp (((N * d ^ k : ℕ) : ℝ) * (-(κ + 1))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-(κ + 1) * ((N : ℝ) * (d : ℝ) ^ k)) := by
          congr 1
          push_cast
          ring
  have hC1k : 0 ≤ C1 ^ (k + 1) := pow_nonneg (by linarith) _
  have hC2k : 0 ≤ C2 ^ (k + 1) := pow_nonneg (by linarith) _
  have hchain : Real.exp (-(κ * ((N : ℝ) * (d : ℝ) ^ k))) ≤
      (C1 * C2) ^ (k + 1) * Real.exp (-(κ + 1) * ((N : ℝ) * (d : ℝ) ^ k)) := by
    calc Real.exp (-(κ * ((N : ℝ) * (d : ℝ) ^ k))) = Real.exp (-(κ * N * (d : ℝ) ^ k)) := by
          rw [mul_assoc]
      _ ≤ C2 ^ (k + 1) * ‖orbitVal d c e b α (P 0) k‖ := hlo
      _ ≤ C2 ^ (k + 1) * (C1 ^ (k + 1) * ‖α‖ ^ ((m0 + 1) * N * d ^ k)) :=
          mul_le_mul_of_nonneg_left hu hC2k
      _ ≤ C2 ^ (k + 1) * (C1 ^ (k + 1) * Real.exp (-(κ + 1) * ((N : ℝ) * (d : ℝ) ^ k))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hC1k) hC2k
      _ = (C1 * C2) ^ (k + 1) * Real.exp (-(κ + 1) * ((N : ℝ) * (d : ℝ) ^ k)) := by
          rw [mul_pow]
          ring
  have hsplit : Real.exp ((N : ℝ) * (d : ℝ) ^ k) * Real.exp (-(κ + 1) * ((N : ℝ) * (d : ℝ) ^ k)) =
      Real.exp (-(κ * ((N : ℝ) * (d : ℝ) ^ k))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hexp : Real.exp ((N : ℝ) * (d : ℝ) ^ k) ≤ Real.exp (((k + 1 : ℕ) : ℝ) * (M : ℝ)) := by
    have h3 : Real.exp ((N : ℝ) * (d : ℝ) ^ k) ≤ (C1 * C2) ^ (k + 1) :=
      le_of_mul_le_mul_right (hsplit.le.trans hchain) (Real.exp_pos _)
    have h4 : (C1 * C2) ^ (k + 1) ≤ Real.exp (M : ℝ) ^ (k + 1) :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) hBM (k + 1)
    have h5 : Real.exp (M : ℝ) ^ (k + 1) = Real.exp (((k + 1 : ℕ) : ℝ) * (M : ℝ)) :=
      (Real.exp_nat_mul _ _).symm
    exact (h3.trans h4).trans h5.le
  have hxle := Real.exp_le_exp.mp hexp
  have hdk : (2 : ℝ) ^ k ≤ (N : ℝ) * (d : ℝ) ^ k := by
    have hd' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have h4 : (2 : ℝ) ^ k ≤ (d : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) hd' k
    nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ (d : ℝ)) k]
  have hlt : ((M * (k + 1) : ℕ) : ℝ) < ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast lin_lt_two_pow M k hk2
  push_cast at hlt hxle
  linarith

/- ## Values of the two families as series -/

private theorem coeff_eulerGap_pow (d k n : ℕ) :
    PowerSeries.coeff (d ^ n) (eulerGap d k) = ((d ^ n : ℕ) : ℚ) ^ k := by
  unfold eulerGap
  rw [PowerSeries.coeff_mk]
  split_ifs with h
  · rfl
  · exact absurd ⟨n, rfl⟩ h

private theorem coeff_eulerGap_of_not {d k j : ℕ} (h : ¬ ∃ n : ℕ, d ^ n = j) :
    PowerSeries.coeff j (eulerGap d k) = 0 := by
  unfold eulerGap
  rw [PowerSeries.coeff_mk]
  split_ifs
  rfl

private theorem coeff_gapSeries_mul (d m n : ℕ) : PowerSeries.coeff (m * d ^ n) (gapSeries d m) = 1 := by
  unfold gapSeries
  rw [PowerSeries.coeff_mk]
  split_ifs with h
  · rfl
  · exact absurd ⟨n, rfl⟩ h

private theorem coeff_gapSeries_of_not {d m j : ℕ} (h : ¬ ∃ n : ℕ, m * d ^ n = j) :
    PowerSeries.coeff j (gapSeries d m) = 0 := by
  unfold gapSeries
  rw [PowerSeries.coeff_mk]
  split_ifs
  rfl

private theorem evalC_eulerGap {d : ℕ} (hd : 2 ≤ d) (k : ℕ) (z : ℂ) :
    evalC (eulerGap d k) z = ∑' n : ℕ, (d : ℂ) ^ (k * n) * z ^ d ^ n := by
  have hinj : Function.Injective (fun n : ℕ => d ^ n) := Nat.pow_right_injective hd
  have hsupp : Function.support (fun j : ℕ => ((PowerSeries.coeff j (eulerGap d k) : ℚ) : ℂ) * z ^ j) ⊆
      Set.range (fun n : ℕ => d ^ n) := by
    intro j hj
    by_contra hnot
    refine Function.mem_support.mp hj ?_
    rw [coeff_eulerGap_of_not fun ⟨n, hn⟩ => hnot ⟨n, hn⟩, Rat.cast_zero, zero_mul]
  unfold evalC
  rw [← hinj.tsum_eq hsupp]
  refine tsum_congr fun n => ?_
  rw [coeff_eulerGap_pow]
  push_cast
  rw [← pow_mul, mul_comm n k]

private theorem evalC_gapSeries {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (hm : m ≠ 0) (z : ℂ) :
    evalC (gapSeries d m) z = ∑' n : ℕ, z ^ (m * d ^ n) := by
  have hinj : Function.Injective (fun n : ℕ => m * d ^ n) := fun a b hab =>
    Nat.pow_right_injective hd (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm) hab)
  have hsupp : Function.support (fun j : ℕ => ((PowerSeries.coeff j (gapSeries d m) : ℚ) : ℂ) * z ^ j) ⊆
      Set.range (fun n : ℕ => m * d ^ n) := by
    intro j hj
    by_contra hnot
    refine Function.mem_support.mp hj ?_
    rw [coeff_gapSeries_of_not fun ⟨n, hn⟩ => hnot ⟨n, hn⟩, Rat.cast_zero, zero_mul]
  unfold evalC
  rw [← hinj.tsum_eq hsupp]
  refine tsum_congr fun n => ?_
  rw [coeff_gapSeries_mul, Rat.cast_one, one_mul]

/- ## Corollaries -/

/-- The numbers `∑_n d^{k n} α^{d^n}`, `k = 0, …, m`, are algebraically independent over `ℚ` for
algebraic `α` with `0 < |α| < 1`.  These are the values at `α` of `(z d/dz)^k ∑_n z^{d^n}`
(in the line of Mahler 1930). -/
theorem fredholm_euler_values_algIndep (d : ℕ) (hd : 2 ≤ d) (m : ℕ)
    (α : ℂ) (hα : IsAlgebraic ℚ α) (h0 : 0 < ‖α‖) (h1 : ‖α‖ < 1) :
    AlgebraicIndependent ℚ
      (fun k : Fin (m + 1) => ∑' n : ℕ, (d : ℂ) ^ ((k : ℕ) * n) * α ^ d ^ n) := by
  have h := mahler_power_diagonal_algIndep d hd d hd _ _ _ (eulerGap_mahlerSys d hd m)
    (eulerGap_algIndep d hd m) α hα h0 h1
  have heq : (fun k : Fin (m + 1) => ∑' n : ℕ, (d : ℂ) ^ ((k : ℕ) * n) * α ^ d ^ n) =
      fun k : Fin (m + 1) => evalC (eulerGap d k) α :=
    funext fun k => (evalC_eulerGap hd k α).symm
  rw [heq]
  exact h

/-- The values `∑_n α^{m_i d^n}`, for distinct `m_i` not divisible by `d`, are algebraically
independent over `ℚ` for algebraic `α` with `0 < |α| < 1`. -/
theorem gap_family_values_algIndep (d : ℕ) (hd : 2 ≤ d) {r : ℕ} (m : Fin r → ℕ) (hm : ∀ i, ¬ d ∣ m i)
    (hinj : Function.Injective m) (α : ℂ) (hα : IsAlgebraic ℚ α) (h0 : 0 < ‖α‖) (h1 : ‖α‖ < 1) :
    AlgebraicIndependent ℚ (fun i => ∑' n : ℕ, α ^ (m i * d ^ n)) := by
  have h := mahler_power_diagonal_algIndep d hd d hd _ _ _ (gapSeries_mahlerSys d hd m hm)
    (gapSeries_algIndep d hd m hm hinj) α hα h0 h1
  have heq : (fun i => ∑' n : ℕ, α ^ (m i * d ^ n)) = fun i => evalC (gapSeries d (m i)) α :=
    funext fun i => (evalC_gapSeries hd (fun h0' => hm i (by rw [h0']; exact dvd_zero d)) α).symm
  rw [heq]
  exact h

/-- The odd-exponent Fredholm family: `∑_n α^{(2j+1) 2^n}`, `j = 0, …, m`, are algebraically
independent over `ℚ` for algebraic `α` with `0 < |α| < 1`. -/
theorem fredholm_odd_family_algIndep (m : ℕ) (α : ℂ) (hα : IsAlgebraic ℚ α) (h0 : 0 < ‖α‖)
    (h1 : ‖α‖ < 1) :
    AlgebraicIndependent ℚ (fun j : Fin (m + 1) => ∑' n : ℕ, α ^ ((2 * (j : ℕ) + 1) * 2 ^ n)) :=
  gap_family_values_algIndep 2 (le_refl 2) (fun j : Fin (m + 1) => 2 * (j : ℕ) + 1)
    (fun j => by omega) (fun a b hab => Fin.ext (by
      have h2 : 2 * (a : ℕ) + 1 = 2 * (b : ℕ) + 1 := hab
      omega)) α hα h0 h1

/-- The real numbers `∑_n 2^{-(2j+1) 2^n}`, `j = 0, …, m`, are algebraically independent over `ℚ`. -/
theorem fredholm_odd_family_half_algIndep (m : ℕ) :
    AlgebraicIndependent ℚ
      (fun j : Fin (m + 1) => ∑' n : ℕ, ((1 : ℝ) / 2) ^ ((2 * (j : ℕ) + 1) * 2 ^ n)) := by
  have hα : IsAlgebraic ℚ ((1 : ℂ) / 2) := by
    have hcast : ((1 : ℂ) / 2) = algebraMap ℚ ℂ (1 / 2) := by simp
    rw [hcast]
    exact isAlgebraic_algebraMap _
  have h := fredholm_odd_family_algIndep m ((1 : ℂ) / 2) hα (by norm_num) (by norm_num)
  refine AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℚ ℝ ℂ) ?_
  have heq : (IsScalarTower.toAlgHom ℚ ℝ ℂ) ∘
      (fun j : Fin (m + 1) => ∑' n : ℕ, ((1 : ℝ) / 2) ^ ((2 * (j : ℕ) + 1) * 2 ^ n)) =
      fun j : Fin (m + 1) => ∑' n : ℕ, ((1 : ℂ) / 2) ^ ((2 * (j : ℕ) + 1) * 2 ^ n) := by
    funext j
    simp only [Function.comp_apply, IsScalarTower.coe_toAlgHom', Complex.coe_algebraMap]
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    push_cast
    rfl
  rw [heq]
  exact h

/- ## Derivative form -/

/-- A linear change of variables with invertible matrix keeps algebraic independence. -/
private theorem algIndep_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Type*} [Field S]
    [Algebra S ℂ] (A : Matrix ι ι S) (hA : IsUnit A.det) (x : ι → ℂ)
    (hx : AlgebraicIndependent S x) :
    AlgebraicIndependent S (fun k => ∑ j, algebraMap S ℂ (A k j) * x j) := by
  rw [algebraicIndependent_iff_injective_aeval] at hx ⊢
  let τ : Matrix ι ι S → (MvPolynomial ι S →ₐ[S] MvPolynomial ι S) := fun B =>
    MvPolynomial.aeval fun k => ∑ j, MvPolynomial.C (B k j) * MvPolynomial.X j
  have hcomp : (τ A⁻¹).comp (τ A) = AlgHom.id S (MvPolynomial ι S) := by
    apply MvPolynomial.algHom_ext
    intro k
    have h1 : ∀ l, ∑ j, A k j * A⁻¹ j l = (1 : Matrix ι ι S) k l := fun l => by
      rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv A hA]
    simp only [τ, AlgHom.comp_apply, MvPolynomial.aeval_X, map_sum, map_mul, MvPolynomial.aeval_C,
      AlgHom.id_apply, MvPolynomial.algebraMap_eq]
    calc ∑ j, MvPolynomial.C (A k j) * ∑ l, MvPolynomial.C (A⁻¹ j l) * MvPolynomial.X l
        = ∑ l, MvPolynomial.C (∑ j, A k j * A⁻¹ j l) * (MvPolynomial.X l : MvPolynomial ι S) := by
          simp only [Finset.mul_sum, map_sum, Finset.sum_mul, map_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = MvPolynomial.X k := by
          simp only [h1, Matrix.one_apply]
          rw [Finset.sum_eq_single k]
          · simp
          · intro l _ hl
            simp [Ne.symm hl]
          · intro h
            exact absurd (Finset.mem_univ k) h
  have hτ : Function.Injective (τ A) := fun a b hab => by
    have h := congrArg (τ A⁻¹) hab
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, hcomp] at h
    exact h
  have h2 : MvPolynomial.aeval (fun k => ∑ j, algebraMap S ℂ (A k j) * x j) =
      (MvPolynomial.aeval x).comp (τ A) := by
    apply MvPolynomial.algHom_ext
    intro k
    simp [τ]
  rw [h2]
  exact hx.comp hτ

private theorem summable_deriv_terms {d : ℕ} (hd : 2 ≤ d) (j : ℕ) (α : ℂ) (h0 : 0 < ‖α‖) (h1 : ‖α‖ < 1) :
    Summable fun n : ℕ => (((d ^ n).descFactorial j : ℕ) : ℂ) * α ^ (d ^ n - j) := by
  have hinj : Function.Injective (fun n : ℕ => d ^ n) := Nat.pow_right_injective hd
  have hbase : Summable fun u : ℕ => ((u : ℝ) ^ j * ‖α‖ ^ u) :=
    summable_pow_mul_geometric_of_norm_lt_one j (by rw [norm_norm]; exact h1)
  have hg : Summable fun n : ℕ => (‖α‖ ^ j)⁻¹ * (((d ^ n : ℕ) : ℝ) ^ j * ‖α‖ ^ (d ^ n)) :=
    (hbase.comp_injective hinj).mul_left _
  refine Summable.of_norm_bounded hg fun n => ?_
  rw [norm_mul, norm_pow, Complex.norm_natCast]
  by_cases hlt : d ^ n < j
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, zero_mul]
    positivity
  · have hle : j ≤ d ^ n := Nat.le_of_not_lt hlt
    have hsplit : ‖α‖ ^ (d ^ n) = ‖α‖ ^ j * ‖α‖ ^ (d ^ n - j) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    have hD : (((d ^ n).descFactorial j : ℕ) : ℝ) ≤ ((d ^ n : ℕ) : ℝ) ^ j := by
      exact_mod_cast Nat.descFactorial_le_pow (d ^ n) j
    rw [hsplit]
    calc (((d ^ n).descFactorial j : ℕ) : ℝ) * ‖α‖ ^ (d ^ n - j)
        ≤ ((d ^ n : ℕ) : ℝ) ^ j * ‖α‖ ^ (d ^ n - j) :=
          mul_le_mul_of_nonneg_right hD (pow_nonneg h0.le _)
      _ = (‖α‖ ^ j)⁻¹ * (((d ^ n : ℕ) : ℝ) ^ j * (‖α‖ ^ j * ‖α‖ ^ (d ^ n - j))) := by
          have hone : (‖α‖ ^ j)⁻¹ * ‖α‖ ^ j = 1 := inv_mul_cancel₀ (pow_pos h0 j).ne'
          linear_combination (-(((d ^ n : ℕ) : ℝ) ^ j * ‖α‖ ^ (d ^ n - j))) * hone

private theorem pow_eq_sum_stirling (M k x : ℕ) (hk : k ≤ M) :
    x ^ k = ∑ j ∈ Finset.range (M + 1), Nat.stirlingSecond k j * x.descFactorial j := by
  rw [Nat.pow_eq_sum_stirlingSecond_mul_descFactorial]
  refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun j _ hj => ?_
  rw [Nat.stirlingSecond_eq_zero_of_lt (by rw [Finset.mem_range] at hj; omega), zero_mul]

/-- `∑_n d^{k n} α^{d^n} = ∑_j S(k, j) α^j ∑_n (d^n)_j α^{d^n - j}`. -/
private theorem euler_eq_sum_deriv {d : ℕ} (hd : 2 ≤ d) (m : ℕ) (α : ℂ) (h0 : 0 < ‖α‖) (h1 : ‖α‖ < 1)
    (k : Fin (m + 1)) :
    ∑' n : ℕ, (d : ℂ) ^ ((k : ℕ) * n) * α ^ d ^ n =
      ∑ j : Fin (m + 1), ((Nat.stirlingSecond k j : ℂ) * α ^ (j : ℕ)) *
        ∑' n : ℕ, (((d ^ n).descFactorial (j : ℕ) : ℕ) : ℂ) * α ^ (d ^ n - (j : ℕ)) := by
  have hterm : ∀ n : ℕ, (d : ℂ) ^ ((k : ℕ) * n) * α ^ d ^ n =
      ∑ j : Fin (m + 1), ((Nat.stirlingSecond k j : ℂ) * α ^ (j : ℕ)) *
        ((((d ^ n).descFactorial (j : ℕ) : ℕ) : ℂ) * α ^ (d ^ n - (j : ℕ))) := by
    intro n
    have hpow : (d : ℂ) ^ ((k : ℕ) * n) =
        ∑ j ∈ Finset.range (m + 1), (Nat.stirlingSecond k j : ℂ) * (((d ^ n).descFactorial j : ℕ) : ℂ) := by
      have hc := congrArg (fun t : ℕ => (t : ℂ)) (pow_eq_sum_stirling m k (d ^ n) (Nat.lt_succ_iff.mp k.2))
      simp only [Nat.cast_pow, Nat.cast_sum, Nat.cast_mul] at hc
      rw [mul_comm, pow_mul]
      exact hc
    rw [hpow, Finset.sum_mul, Fin.sum_univ_eq_sum_range
      (fun j => ((Nat.stirlingSecond k j : ℂ) * α ^ j) *
        ((((d ^ n).descFactorial j : ℕ) : ℂ) * α ^ (d ^ n - j))) (m + 1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hlt : d ^ n < j
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero]
      ring
    · have hsplit : α ^ d ^ n = α ^ j * α ^ (d ^ n - j) := by
        rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_not_lt hlt)]
      rw [hsplit]
      ring
  have hswap := Summable.tsum_finsetSum (s := (Finset.univ : Finset (Fin (m + 1))))
    (f := fun (j : Fin (m + 1)) (n : ℕ) => ((Nat.stirlingSecond k j : ℂ) * α ^ (j : ℕ)) *
      ((((d ^ n).descFactorial (j : ℕ) : ℕ) : ℂ) * α ^ (d ^ n - (j : ℕ))))
    (fun j _ => (summable_deriv_terms hd (j : ℕ) α h0 h1).mul_left _)
  rw [tsum_congr hterm, hswap]
  exact Finset.sum_congr rfl fun j _ => tsum_mul_left

private theorem deriv_of_euler {d : ℕ} (hd : 2 ≤ d) (m : ℕ) (α : ℂ) (h0 : 0 < ‖α‖) (h1 : ‖α‖ < 1)
    (K : IntermediateField ℚ ℂ) (g : K) (hg : algebraMap K ℂ g = α)
    (hG : AlgebraicIndependent K (fun k : Fin (m + 1) => ∑' n : ℕ, (d : ℂ) ^ ((k : ℕ) * n) * α ^ d ^ n)) :
    AlgebraicIndependent K (fun k : Fin (m + 1) =>
      ∑' n : ℕ, (((d ^ n).descFactorial (k : ℕ) : ℕ) : ℂ) * α ^ (d ^ n - (k : ℕ))) := by
  classical
  have hα0 : α ≠ 0 := norm_pos_iff.mp h0
  have hg0 : g ≠ 0 := fun h => hα0 (by rw [← hg, h, map_zero])
  let T : Matrix (Fin (m + 1)) (Fin (m + 1)) K := fun k j => (Nat.stirlingSecond k j : K) * g ^ (j : ℕ)
  have hTtri : T.IsLowerTriangular := by
    intro i j hij
    have hlt : (i : ℕ) < (j : ℕ) := hij
    change (Nat.stirlingSecond i j : K) * g ^ (j : ℕ) = 0
    rw [Nat.stirlingSecond_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
  have hdet : IsUnit T.det := by
    rw [Matrix.det_of_isLowerTriangular T hTtri]
    refine isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
    change (Nat.stirlingSecond i i : K) * g ^ (i : ℕ) ≠ 0
    rw [Nat.stirlingSecond_self, Nat.cast_one, one_mul]
    exact pow_ne_zero _ hg0
  have hTact : ∀ k : Fin (m + 1), (∑' n : ℕ, (d : ℂ) ^ ((k : ℕ) * n) * α ^ d ^ n) =
      ∑ j : Fin (m + 1), algebraMap K ℂ (T k j) *
        ∑' n : ℕ, (((d ^ n).descFactorial (j : ℕ) : ℕ) : ℂ) * α ^ (d ^ n - (j : ℕ)) := fun k => by
    rw [euler_eq_sum_deriv hd m α h0 h1 k]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [T, map_mul, map_natCast, map_pow, hg]
  have hres := algIndep_mulVec T⁻¹ (Matrix.isUnit_nonsing_inv_det T hdet) _ hG
  have hH : (fun k : Fin (m + 1) => ∑ j, algebraMap K ℂ (T⁻¹ k j) *
      ∑' n : ℕ, (d : ℂ) ^ ((j : ℕ) * n) * α ^ d ^ n) =
      fun k : Fin (m + 1) => ∑' n : ℕ, (((d ^ n).descFactorial (k : ℕ) : ℕ) : ℂ) * α ^ (d ^ n - (k : ℕ)) := by
    funext k
    have h1' : ∀ l : Fin (m + 1), ∑ j, algebraMap K ℂ (T⁻¹ k j) * (algebraMap K ℂ (T j l) *
        ∑' n : ℕ, (((d ^ n).descFactorial (l : ℕ) : ℕ) : ℂ) * α ^ (d ^ n - (l : ℕ))) =
        algebraMap K ℂ ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) K) k l) *
          ∑' n : ℕ, (((d ^ n).descFactorial (l : ℕ) : ℕ) : ℂ) * α ^ (d ^ n - (l : ℕ)) := fun l => by
      rw [← Matrix.nonsing_inv_mul T hdet, Matrix.mul_apply, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul (algebraMap K ℂ) (T⁻¹ k j) (T j l)]
      ring
    simp only [hTact, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [h1', Matrix.one_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hl
      simp [Ne.symm hl]
    · intro h
      exact absurd (Finset.mem_univ k) h
  rw [hH] at hres
  exact hres

/-- **Derivative form.**  The values at `α` of `f, f', …, f^{(m)}` for `f(z) = ∑_n z^{d^n}`, written
as the termwise differentiated series `∑_n (d^n)(d^n - 1)⋯(d^n - k + 1) α^{d^n - k}`, are
algebraically independent over `ℚ` for algebraic `α` with `0 < |α| < 1` (in the line of Mahler
1930).  Obtained from `fredholm_euler_values_algIndep` by the triangular change of basis
`x^k = ∑_j S(k, j) x(x - 1)⋯(x - j + 1)` over `ℚ(α)`. -/
theorem fredholm_derivative_values_algIndep (d : ℕ) (hd : 2 ≤ d) (m : ℕ)
    (α : ℂ) (hα : IsAlgebraic ℚ α) (h0 : 0 < ‖α‖) (h1 : ‖α‖ < 1) :
    AlgebraicIndependent ℚ
      (fun k : Fin (m + 1) => ∑' n : ℕ, (((d ^ n).descFactorial (k : ℕ) : ℕ) : ℂ) * α ^ (d ^ n - (k : ℕ))) := by
  have hG := fredholm_euler_values_algIndep d hd m α hα h0 h1
  have halg : Algebra.IsAlgebraic ℚ (IntermediateField.adjoin ℚ ({α} : Set ℂ)) :=
    IntermediateField.isAlgebraic_adjoin_simple hα.isIntegral
  have hGK := hG.extendScalars (IntermediateField.adjoin ℚ ({α} : Set ℂ))
  have hHK := deriv_of_euler hd m α h0 h1 (IntermediateField.adjoin ℚ ({α} : Set ℂ))
    (IntermediateField.AdjoinSimple.gen ℚ α) (IntermediateField.AdjoinSimple.algebraMap_gen ℚ α) hGK
  exact hHK.restrictScalars (algebraMap ℚ (IntermediateField.adjoin ℚ ({α} : Set ℂ))).injective

/- ## O3 controls -/

/-- O3: at `α = 0` every value of the Euler family is `0`. -/
theorem o3_values_at_zero (d k : ℕ) (hd : 2 ≤ d) : evalC (eulerGap d k) 0 = 0 := by
  rw [evalC_eulerGap hd]
  have hz : ∀ n : ℕ, (d : ℂ) ^ (k * n) * (0 : ℂ) ^ d ^ n = 0 := fun n => by
    rw [zero_pow (pow_ne_zero n (by omega)), mul_zero]
  rw [tsum_congr hz, tsum_zero]

/-- O3: the hypothesis `0 < |α|` of the main theorem is needed: at `α = 0` the values of the
algebraically independent pair `(g_0, g_1)` are both `0`. -/
theorem o3_mahler_power_diagonal_needs_alpha_ne_zero :
    ¬ AlgebraicIndependent ℚ (fun k : Fin 2 => evalC (eulerGap 2 k) 0) := by
  intro h
  have h01 : (0 : Fin 2) = 1 := h.injective (by
    rw [o3_values_at_zero 2 _ (le_refl 2), o3_values_at_zero 2 _ (le_refl 2)])
  exact absurd h01 (by decide)

private theorem summable_half_pow : Summable fun n : ℕ => ((1 : ℂ) / 2) ^ (1 * 2 ^ n) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => ((1 : ℝ) / 2) ^ n)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)) fun n => ?_
  have hnorm : ‖((1 : ℂ) / 2)‖ = 1 / 2 := by norm_num
  rw [norm_pow, hnorm, one_mul]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) Nat.lt_two_pow_self.le

/-- O3: functional independence is needed.  `f(z) = ∑ z^{2^n}` and `f(z^2)` solve the system
with `e = 0`, `b = (z, z^2)` (proved in `o3_dependent_pair_mahlerSys`), and their values at `1/2`
satisfy a linear relation. -/
theorem o3_dependent_pair_values :
    evalC (gapSeries 2 1) (1 / 2) - evalC (gapSeries 2 2) (1 / 2) - 1 / 2 = 0 := by
  rw [evalC_gapSeries (le_refl 2) one_ne_zero, evalC_gapSeries (le_refl 2) two_ne_zero,
    summable_half_pow.tsum_eq_zero_add]
  have hshift : ∀ n : ℕ, ((1 : ℂ) / 2) ^ (1 * 2 ^ (n + 1)) = ((1 : ℂ) / 2) ^ (2 * 2 ^ n) := fun n => by
    rw [one_mul, pow_succ, mul_comm]
  rw [tsum_congr hshift]
  norm_num

/-- O3: the values at `1/2` of the dependent pair `(f(z), f(z^2))` are not algebraically
independent over `ℚ`. -/
theorem o3_mahler_power_diagonal_needs_fun_indep :
    ¬ AlgebraicIndependent ℚ (fun i : Fin 2 => evalC (gapSeries 2 ((i : ℕ) + 1)) (1 / 2)) := by
  intro h
  rw [algebraicIndependent_iff] at h
  have hrel := h (MvPolynomial.X 0 - MvPolynomial.X 1 - MvPolynomial.C (1 / 2)) (by
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
    have hc : algebraMap ℚ ℂ (1 / 2) = 1 / 2 := by simp
    rw [hc]
    exact o3_dependent_pair_values)
  have hev := congrArg (MvPolynomial.eval (fun i : Fin 2 => if i = 0 then (1 : ℚ) else 0)) hrel
  simp at hev
  norm_num at hev

private theorem orbitB_pair (z : ℂ) (k : ℕ) :
    orbitB 2 2 0 Polynomial.X z k - orbitB 2 2 0 (Polynomial.X ^ 2) z k = z - z ^ 2 ^ k := by
  induction k with
  | zero => simp [orbitB]
  | succ k ih =>
    unfold orbitB at ih ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [zero_mul, pow_zero, one_mul, Polynomial.aeval_X, map_pow] at ih ⊢
    rw [pow_succ 2 k, pow_mul]
    linear_combination ih

/-- O3 helper: the dependent pair `(gapSeries 2 1, gapSeries 2 2)` genuinely solves the
power-diagonal affine Mahler system with `d = 2`, `c = 2`, `e = 0`, and `b = (X, X^2)`. -/
theorem o3_dependent_pair_mahlerSys :
    MahlerSys 2 two_ne_zero 2 (fun _ : Fin 2 => 0)
      (fun i : Fin 2 => if i = 0 then Polynomial.X else Polynomial.X ^ 2)
      (fun i : Fin 2 => gapSeries 2 ((i : ℕ) + 1)) := by
  intro i
  fin_cases i
  · simpa using gapSeries_mahlerSys 2 (le_refl 2) (fun _ : Fin 1 => 1) (fun _ => by decide) 0
  · change gapSeries 2 2 =
      PowerSeries.C ((2 : ℚ) ^ 0) * (gapSeries 2 2).expand 2 two_ne_zero +
        ((Polynomial.X ^ 2 : Polynomial ℚ) : PowerSeries ℚ)
    rw [pow_zero, map_one, one_mul]
    ext n
    rw [map_add, PowerSeries.coeff_expand, Polynomial.coeff_coe,
      Polynomial.coeff_X_pow]
    unfold gapSeries
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    by_cases hn2 : n = 2
    · subst hn2
      have h1 : ∃ j : ℕ, 2 * 2 ^ j = 2 := ⟨0, by norm_num⟩
      have h2 : ¬ ∃ j : ℕ, 2 * 2 ^ j = 1 := by
        rintro ⟨j, hj⟩
        have hpos : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
        linarith
      rw [ite_eq_left h1, ite_eq_left (by decide : 2 ∣ 2), ite_eq_right h2]
      norm_num
    · simp only [hn2, ↓reduceIte, add_zero]
      by_cases hdvd : 2 ∣ n
      · simp only [hdvd, ↓reduceIte]
        have hiff : (∃ j : ℕ, 2 * 2 ^ j = n) ↔ (∃ j : ℕ, 2 * 2 ^ j = n / 2) := by
          constructor
          · rintro ⟨j, hj⟩
            rcases j with _ | j
            · simp at hj; exact absurd hj.symm hn2
            · refine ⟨j, ?_⟩
              rw [pow_succ'] at hj
              omega
          · rintro ⟨j, hj⟩
            refine ⟨j + 1, ?_⟩
            rw [pow_succ']
            omega
        by_cases hex : ∃ j : ℕ, 2 * 2 ^ j = n
        · simp [hex, hiff.mp hex]
        · have hnot : ¬ ∃ j : ℕ, 2 * 2 ^ j = n / 2 := fun h => hex (hiff.mpr h)
          simp [hex, hnot]
      · have hnot : ¬ ∃ j : ℕ, 2 * 2 ^ j = n := by
          rintro ⟨j, hj⟩
          exact hdvd ⟨2 ^ j, hj.symm⟩
        simp [hdvd, hnot]

/-- O3: for the dependent pair the non-vanishing step fails: the polynomial
`w_1 - w_2 - 1/2 + z` (non-zero by `o3_dependent_pair_orbit_poly_ne_zero`) vanishes at every orbit
point. -/
theorem o3_dependent_pair_orbit (k : ℕ) :
    orbitVal 2 2 (fun _ : Fin 2 => 0) (fun i : Fin 2 => if i = 0 then Polynomial.X else Polynomial.X ^ 2)
      (1 / 2)
      (Polynomial.C (MvPolynomial.X (some 0) - MvPolynomial.X (some 1) - MvPolynomial.C (1 / 2)) +
        Polynomial.X) k = 0 := by
  have h := orbitB_pair (2⁻¹ : ℂ) k
  rw [inv_pow] at h
  unfold orbitVal orbitPt
  simp
  linear_combination h

/-- O3 helper: the polynomial `w_1 - w_2 - 1/2 + z` annihilating the dependent-pair orbit is
non-zero. -/
theorem o3_dependent_pair_orbit_poly_ne_zero :
    (Polynomial.C (MvPolynomial.X (some (0 : Fin 2)) - MvPolynomial.X (some (1 : Fin 2)) -
      MvPolynomial.C (1 / 2 : ℚ)) + Polynomial.X :
      Polynomial (MvPolynomial (Option (Fin 2)) ℚ)) ≠ 0 := by
  intro h
  have h1 := congrArg (fun p : Polynomial (MvPolynomial (Option (Fin 2)) ℚ) => p.coeff 1) h
  simp at h1

end PiTower.Round8MahlerPowerDiagonalAlgIndep
