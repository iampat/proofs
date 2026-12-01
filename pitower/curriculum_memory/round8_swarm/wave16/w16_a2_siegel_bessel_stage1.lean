import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Siegel Bessel Stage 1: Homogeneous `besselD` Kernel Theorem and Linear Order Bound

Formalizes:
1. `besselD_homog_eigen_eq_zero`: for every `m ≥ 1`, any polynomial in `ℂ[z, X, Y]`
   homogeneous of degree `m` in `(X, Y)` that is an eigenfunction of `besselD` with
   eigenvalue `a * z + b` vanishes identically.
2. `besselJ0PS_linear_order_le`: the `3 * n + 3` linear order bound at zero for
   `a(z) + b(z) * J_0(z) + c(z) * J_0'(z)` over `ℚ⟦z⟧`.
3. True-negative O3 controls (`sinCosD` decoy, degree `m = 0` decoy, and unbounded
   order when `besselJ0PS` is replaced by `1`).
-/

noncomputable section

namespace PiTower.Staging.W16A2SiegelBesselStage1

open scoped Polynomial

/- ## Part 1: Homogeneous `besselD` Kernel Theorem -/

/-- Differential operator `z ∂_z - z Y ∂_X + (z X - Y) ∂_Y` on `ℂ[z, X, Y]`. -/
def besselD (P : MvPolynomial (Fin 3) ℂ) : MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.X 0 * MvPolynomial.pderiv 0 P -
    MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.pderiv 1 P +
    (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2) * MvPolynomial.pderiv 2 P

private def mon3 (n j k : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 n + Finsupp.single 1 j + Finsupp.single 2 k

@[simp]
private lemma mon3_0 (n j k : ℕ) : mon3 n j k 0 = n := by simp [mon3]

@[simp]
private lemma mon3_1 (n j k : ℕ) : mon3 n j k 1 = j := by simp [mon3]

@[simp]
private lemma mon3_2 (n j k : ℕ) : mon3 n j k 2 = k := by simp [mon3]

private lemma mon3_of_finsupp (s : Fin 3 →₀ ℕ) : mon3 (s 0) (s 1) (s 2) = s := by
  ext i
  fin_cases i <;> simp [mon3]

private lemma mon3_add_single_0 (n j k : ℕ) :
    mon3 n j k + Finsupp.single 0 1 = mon3 (n + 1) j k := by
  ext i; fin_cases i <;> simp [mon3]

private lemma mon3_add_single_1 (n j k : ℕ) :
    mon3 n j k + Finsupp.single 1 1 = mon3 n (j + 1) k := by
  ext i; fin_cases i <;> simp [mon3]

private lemma mon3_add_single_2 (n j k : ℕ) :
    mon3 n j k + Finsupp.single 2 1 = mon3 n j (k + 1) := by
  ext i; fin_cases i <;> simp [mon3]

private lemma mon3_sub_single_0 (n j k : ℕ) :
    mon3 (n + 1) j k - Finsupp.single 0 1 = mon3 n j k := by
  rw [← mon3_add_single_0, add_tsub_cancel_right]

private lemma mon3_sub_single_1 (n j k : ℕ) :
    mon3 n (j + 1) k - Finsupp.single 1 1 = mon3 n j k := by
  rw [← mon3_add_single_1, add_tsub_cancel_right]

private lemma mon3_sub_single_2 (n j k : ℕ) :
    mon3 n j (k + 1) - Finsupp.single 2 1 = mon3 n j k := by
  rw [← mon3_add_single_2, add_tsub_cancel_right]

private lemma coeff_X_mul_pderiv (i : Fin 3) (P : MvPolynomial (Fin 3) ℂ) (s : Fin 3 →₀ ℕ) :
    (MvPolynomial.X i * MvPolynomial.pderiv i P).coeff s = (s i : ℂ) * P.coeff s := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
  | monomial m r =>
    rw [MvPolynomial.X_mul_pderiv_monomial, MvPolynomial.coeff_smul, nsmul_eq_mul,
      MvPolynomial.coeff_monomial]
    split_ifs with h
    · subst h; rfl
    · simp

private lemma coeff_X0_mul_zero (P : MvPolynomial (Fin 3) ℂ) (j k : ℕ) :
    (MvPolynomial.X 0 * P).coeff (mon3 0 j k) = 0 := by
  rw [MvPolynomial.coeff_X_mul']; simp

private lemma coeff_X0_mul_succ (P : MvPolynomial (Fin 3) ℂ) (n j k : ℕ) :
    (MvPolynomial.X 0 * P).coeff (mon3 (n + 1) j k) = P.coeff (mon3 n j k) := by
  rw [MvPolynomial.coeff_X_mul']; simp [mon3_sub_single_0]

private lemma coeff_X1_mul_zero (P : MvPolynomial (Fin 3) ℂ) (n k : ℕ) :
    (MvPolynomial.X 1 * P).coeff (mon3 n 0 k) = 0 := by
  rw [MvPolynomial.coeff_X_mul']; simp

private lemma coeff_X1_mul_succ (P : MvPolynomial (Fin 3) ℂ) (n j k : ℕ) :
    (MvPolynomial.X 1 * P).coeff (mon3 n (j + 1) k) = P.coeff (mon3 n j k) := by
  rw [MvPolynomial.coeff_X_mul']; simp [mon3_sub_single_1]

private lemma coeff_X2_mul_zero (P : MvPolynomial (Fin 3) ℂ) (n j : ℕ) :
    (MvPolynomial.X 2 * P).coeff (mon3 n j 0) = 0 := by
  rw [MvPolynomial.coeff_X_mul']; simp

private lemma coeff_X2_mul_succ (P : MvPolynomial (Fin 3) ℂ) (n j k : ℕ) :
    (MvPolynomial.X 2 * P).coeff (mon3 n j (k + 1)) = P.coeff (mon3 n j k) := by
  rw [MvPolynomial.coeff_X_mul']; simp [mon3_sub_single_2]

private lemma coeff_pderiv_1 (P : MvPolynomial (Fin 3) ℂ) (n j k : ℕ) :
    (MvPolynomial.pderiv 1 P).coeff (mon3 n j k) =
      P.coeff (mon3 n (j + 1) k) * ((j : ℂ) + 1) := by
  rw [MvPolynomial.coeff_pderiv, mon3_add_single_1]; simp

private lemma coeff_pderiv_2 (P : MvPolynomial (Fin 3) ℂ) (n j k : ℕ) :
    (MvPolynomial.pderiv 2 P).coeff (mon3 n j k) =
      P.coeff (mon3 n j (k + 1)) * ((k : ℂ) + 1) := by
  rw [MvPolynomial.coeff_pderiv, mon3_add_single_2]; simp

private lemma coeff_eq_zero_of_lt_min_z {P : MvPolynomial (Fin 3) ℂ} {e n j k : ℕ}
    (hmin : ∀ s ∈ P.support, e ≤ s 0) (hn : n < e) :
    P.coeff (mon3 n j k) = 0 := by
  rw [← MvPolynomial.notMem_support_iff]
  intro hmem
  have hle := hmin _ hmem
  simp only [mon3_0] at hle
  omega

private lemma coeff_eq_zero_of_gt_max_z {P : MvPolynomial (Fin 3) ℂ} {d n j k : ℕ}
    (hmax : ∀ s ∈ P.support, s 0 ≤ d) (hn : d < n) :
    P.coeff (mon3 n j k) = 0 := by
  rw [← MvPolynomial.notMem_support_iff]
  intro hmem
  have hle := hmax _ hmem
  simp only [mon3_0] at hle
  omega

private lemma besselD_split (P : MvPolynomial (Fin 3) ℂ) :
    besselD P =
      (MvPolynomial.X 0 * MvPolynomial.pderiv 0 P - MvPolynomial.X 2 * MvPolynomial.pderiv 2 P) -
        MvPolynomial.X 0 * (MvPolynomial.X 2 * MvPolynomial.pderiv 1 P) +
        MvPolynomial.X 0 * (MvPolynomial.X 1 * MvPolynomial.pderiv 2 P) := by
  unfold besselD; ring

private lemma besselD_bottom_eigenvalue {m : ℕ} {a b : ℂ} {P : MvPolynomial (Fin 3) ℂ}
    (hne : P.support.Nonempty)
    (hHom : ∀ s ∈ P.support, s 1 + s 2 = m)
    (hEig : besselD P = (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b) * P) :
    b = ((P.support.inf' hne fun s => s 0 : ℕ) : ℂ) - (m : ℂ) := by
  set e : ℕ := P.support.inf' hne fun s => s 0
  have hmin : ∀ s ∈ P.support, e ≤ s 0 := fun s hs => Finset.inf'_le (fun s => s 0) hs
  obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ :=
    Finset.exists_mem_eq_inf' hne (fun s : Fin 3 →₀ ℕ => s 0)
  have hshift0 : ∀ (Q : MvPolynomial (Fin 3) ℂ) (j k : ℕ),
      (∀ n j' k', n < e → Q.coeff (mon3 n j' k') = 0) →
      (MvPolynomial.X 0 * Q).coeff (mon3 e j k) = 0 := by
    intro Q j k hQ
    cases he : e with
    | zero => exact coeff_X0_mul_zero Q j k
    | succ e' =>
      rw [coeff_X0_mul_succ]
      exact hQ e' j k (by omega)
  have hb_at_min : ∀ s ∈ P.support, s 0 = e → b = (e : ℂ) - (s 2 : ℂ) := by
    intro s hs hsz
    have hs_coeff : P.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    have hmon : mon3 e (s 1) (s 2) = s := by rw [← hsz]; exact mon3_of_finsupp s
    have heq :
        ((MvPolynomial.X 0 * MvPolynomial.pderiv 0 P - MvPolynomial.X 2 * MvPolynomial.pderiv 2 P) -
          MvPolynomial.X 0 * (MvPolynomial.X 2 * MvPolynomial.pderiv 1 P) +
          MvPolynomial.X 0 * (MvPolynomial.X 1 * MvPolynomial.pderiv 2 P)).coeff (mon3 e (s 1) (s 2)) =
          (MvPolynomial.C a * (MvPolynomial.X 0 * P) + MvPolynomial.C b * P).coeff (mon3 e (s 1) (s 2)) := by
      have h' :
          (MvPolynomial.X 0 * MvPolynomial.pderiv 0 P - MvPolynomial.X 2 * MvPolynomial.pderiv 2 P) -
            MvPolynomial.X 0 * (MvPolynomial.X 2 * MvPolynomial.pderiv 1 P) +
            MvPolynomial.X 0 * (MvPolynomial.X 1 * MvPolynomial.pderiv 2 P) =
            MvPolynomial.C a * (MvPolynomial.X 0 * P) + MvPolynomial.C b * P := by
        calc _ = besselD P := (besselD_split P).symm
          _ = (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b) * P := hEig
          _ = MvPolynomial.C a * (MvPolynomial.X 0 * P) + MvPolynomial.C b * P := by ring
      exact congrArg (fun R : MvPolynomial (Fin 3) ℂ => R.coeff (mon3 e (s 1) (s 2))) h'
    have ht1 : (MvPolynomial.X 0 * (MvPolynomial.X 2 * MvPolynomial.pderiv 1 P)).coeff
        (mon3 e (s 1) (s 2)) = 0 := by
      refine hshift0 _ (s 1) (s 2) fun n j' k' hn => ?_
      cases k' with
      | zero => exact coeff_X2_mul_zero _ n j'
      | succ k'' =>
        rw [coeff_X2_mul_succ, coeff_pderiv_1, coeff_eq_zero_of_lt_min_z hmin hn, zero_mul]
    have ht2 : (MvPolynomial.X 0 * (MvPolynomial.X 1 * MvPolynomial.pderiv 2 P)).coeff
        (mon3 e (s 1) (s 2)) = 0 := by
      refine hshift0 _ (s 1) (s 2) fun n j' k' hn => ?_
      cases j' with
      | zero => exact coeff_X1_mul_zero _ n k'
      | succ j'' =>
        rw [coeff_X1_mul_succ, coeff_pderiv_2, coeff_eq_zero_of_lt_min_z hmin hn, zero_mul]
    have ht3 : (MvPolynomial.X 0 * P).coeff (mon3 e (s 1) (s 2)) = 0 :=
      hshift0 P (s 1) (s 2) fun n j' k' hn => coeff_eq_zero_of_lt_min_z hmin hn
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sub,
      MvPolynomial.coeff_C_mul, ht1, ht2, ht3, mul_zero, zero_add, sub_zero] at heq
    rw [hmon, coeff_X_mul_pderiv, coeff_X_mul_pderiv, hsz] at heq
    have heq' : ((e : ℂ) - (s 2 : ℂ)) * P.coeff s = b * P.coeff s := by
      linear_combination heq
    exact (mul_right_cancel₀ hs_coeff heq').symm
  have hb₀ : b = (e : ℂ) - (s₀ 2 : ℂ) := hb_at_min s₀ hs₀_mem hs₀_eq.symm
  have hcol : ∀ j' k' : ℕ, k' ≠ s₀ 2 → P.coeff (mon3 e j' k') = 0 := by
    intro j' k' hne_k
    by_contra hnz
    have hmem := MvPolynomial.mem_support_iff.mpr hnz
    have hbk := hb_at_min (mon3 e j' k') hmem (mon3_0 e j' k')
    simp only [mon3_2] at hbk
    have hcast : (k' : ℂ) = (s₀ 2 : ℂ) := by linear_combination hb₀.symm.trans hbk
    exact hne_k (Nat.cast_injective hcast)
  have hs₀_deg : s₀ 1 + s₀ 2 = m := hHom s₀ hs₀_mem
  have hs₀_k : s₀ 2 = m := by
    by_contra hne_m
    have hlt : s₀ 2 < m := by omega
    obtain ⟨j', hj'⟩ : ∃ j', s₀ 1 = j' + 1 := ⟨s₀ 1 - 1, by omega⟩
    set k := s₀ 2
    set t := mon3 (e + 1) j' (k + 1)
    have ht_eq :
        ((MvPolynomial.X 0 * MvPolynomial.pderiv 0 P - MvPolynomial.X 2 * MvPolynomial.pderiv 2 P) -
          MvPolynomial.X 0 * (MvPolynomial.X 2 * MvPolynomial.pderiv 1 P) +
          MvPolynomial.X 0 * (MvPolynomial.X 1 * MvPolynomial.pderiv 2 P)).coeff t =
          (MvPolynomial.C a * (MvPolynomial.X 0 * P) + MvPolynomial.C b * P).coeff t := by
      have h' :
          (MvPolynomial.X 0 * MvPolynomial.pderiv 0 P - MvPolynomial.X 2 * MvPolynomial.pderiv 2 P) -
            MvPolynomial.X 0 * (MvPolynomial.X 2 * MvPolynomial.pderiv 1 P) +
            MvPolynomial.X 0 * (MvPolynomial.X 1 * MvPolynomial.pderiv 2 P) =
            MvPolynomial.C a * (MvPolynomial.X 0 * P) + MvPolynomial.C b * P := by
        calc _ = besselD P := (besselD_split P).symm
          _ = (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b) * P := hEig
          _ = MvPolynomial.C a * (MvPolynomial.X 0 * P) + MvPolynomial.C b * P := by ring
      exact congrArg (fun R : MvPolynomial (Fin 3) ℂ => R.coeff t) h'
    have hterm_p1 :
        (MvPolynomial.X 0 * (MvPolynomial.X 2 * MvPolynomial.pderiv 1 P)).coeff t =
          P.coeff s₀ * ((j' : ℂ) + 1) := by
      dsimp [t]
      rw [coeff_X0_mul_succ, coeff_X2_mul_succ, coeff_pderiv_1]
      congr 1
      have he_eq : e = s₀ 0 := hs₀_eq
      rw [← hj', he_eq, mon3_of_finsupp]
    have hterm_p2 :
        (MvPolynomial.X 0 * (MvPolynomial.X 1 * MvPolynomial.pderiv 2 P)).coeff t = 0 := by
      dsimp [t]
      rw [coeff_X0_mul_succ]
      cases hj'' : j' with
      | zero => exact coeff_X1_mul_zero _ e (k + 1)
      | succ j'' =>
        rw [coeff_X1_mul_succ, coeff_pderiv_2, hcol j'' (k + 2) (by omega), zero_mul]
    have hterm_rhs : (MvPolynomial.X 0 * P).coeff t = 0 := by
      dsimp [t]
      rw [coeff_X0_mul_succ]
      exact hcol j' (k + 1) (by omega)
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sub,
      MvPolynomial.coeff_C_mul, hterm_p1, hterm_p2, hterm_rhs, mul_zero, zero_add, add_zero] at ht_eq
    rw [coeff_X_mul_pderiv, coeff_X_mul_pderiv] at ht_eq
    have ht0 : (t 0 : ℂ) = (e : ℂ) + 1 := by dsimp [t]; simp [Nat.cast_add, Nat.cast_one]
    have ht2 : (t 2 : ℂ) = (k : ℂ) + 1 := by dsimp [t]; simp [Nat.cast_add, Nat.cast_one]
    rw [ht0, ht2, hb₀] at ht_eq
    have hzero : P.coeff s₀ * ((j' : ℂ) + 1) = 0 := by linear_combination -ht_eq
    rcases mul_eq_zero.mp hzero with hc | hjz
    · exact MvPolynomial.mem_support_iff.mp hs₀_mem hc
    · exact Nat.cast_add_one_ne_zero j' hjz
  rw [hb₀, hs₀_k]

private def uvMap (i : Fin 3) : MvPolynomial (Fin 3) ℂ :=
  match i with
  | 0 => MvPolynomial.X 0
  | 1 => MvPolynomial.C (1 / 2 : ℂ) * (MvPolynomial.X 1 + MvPolynomial.X 2)
  | 2 => MvPolynomial.C (-Complex.I / 2) * (MvPolynomial.X 1 - MvPolynomial.X 2)

private def xyMap (i : Fin 3) : MvPolynomial (Fin 3) ℂ :=
  match i with
  | 0 => MvPolynomial.X 0
  | 1 => MvPolynomial.X 1 + MvPolynomial.C Complex.I * MvPolynomial.X 2
  | 2 => MvPolynomial.X 1 - MvPolynomial.C Complex.I * MvPolynomial.X 2

private def toUV : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.aeval uvMap

private def fromUV : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.aeval xyMap

private lemma toUV_C (c : ℂ) : toUV (MvPolynomial.C c) = MvPolynomial.C c := by simp [toUV]

private lemma fromUV_C (c : ℂ) : fromUV (MvPolynomial.C c) = MvPolynomial.C c := by simp [fromUV]

private lemma toUV_X0 : toUV (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [toUV, uvMap]

private lemma toUV_X1 :
    toUV (MvPolynomial.X 1) = MvPolynomial.C (1 / 2 : ℂ) * (MvPolynomial.X 1 + MvPolynomial.X 2) := by
  simp [toUV, uvMap]

private lemma toUV_X2 :
    toUV (MvPolynomial.X 2) = MvPolynomial.C (-Complex.I / 2) * (MvPolynomial.X 1 - MvPolynomial.X 2) := by
  simp [toUV, uvMap]

private lemma fromUV_X0 : fromUV (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [fromUV, xyMap]

private lemma fromUV_X1 :
    fromUV (MvPolynomial.X 1) = MvPolynomial.X 1 + MvPolynomial.C Complex.I * MvPolynomial.X 2 := by
  simp [fromUV, xyMap]

private lemma fromUV_X2 :
    fromUV (MvPolynomial.X 2) = MvPolynomial.X 1 - MvPolynomial.C Complex.I * MvPolynomial.X 2 := by
  simp [fromUV, xyMap]

private lemma fromUV_toUV (P : MvPolynomial (Fin 3) ℂ) : fromUV (toUV P) = P := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [toUV_C, fromUV_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp =>
    have hX : fromUV (toUV (MvPolynomial.X i)) = MvPolynomial.X i := by
      fin_cases i
      · change fromUV (toUV (MvPolynomial.X 0)) = MvPolynomial.X 0
        rw [toUV_X0, fromUV_X0]
      · change fromUV (toUV (MvPolynomial.X 1)) = MvPolynomial.X 1
        rw [toUV_X1, map_mul, fromUV_C, map_add, fromUV_X1, fromUV_X2]
        have hhalf : MvPolynomial.C (1 / 2 : ℂ) * 2 = (1 : MvPolynomial (Fin 3) ℂ) := by
          rw [← map_ofNat MvPolynomial.C 2, ← map_mul]; norm_num
        linear_combination MvPolynomial.X 1 * hhalf
      · change fromUV (toUV (MvPolynomial.X 2)) = MvPolynomial.X 2
        rw [toUV_X2, map_mul, fromUV_C, map_sub, fromUV_X1, fromUV_X2]
        have hCI : MvPolynomial.C (-Complex.I / 2) * (2 * MvPolynomial.C Complex.I) =
            (1 : MvPolynomial (Fin 3) ℂ) := by
          rw [← map_ofNat MvPolynomial.C 2, ← map_mul, ← map_mul]
          have : (-Complex.I / 2) * (2 * Complex.I) = 1 := by
            calc (-Complex.I / 2) * (2 * Complex.I) = -(Complex.I ^ 2) := by ring
              _ = 1 := by rw [Complex.I_sq]; ring
          rw [this, map_one]
        linear_combination MvPolynomial.X 2 * hCI
    rw [map_mul, map_mul, hp, hX]

private def besselD_UV (Q : MvPolynomial (Fin 3) ℂ) : MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.X 0 * MvPolynomial.pderiv 0 Q +
    MvPolynomial.C Complex.I *
      (MvPolynomial.X 0 * (MvPolynomial.X 1 * MvPolynomial.pderiv 1 Q) -
        MvPolynomial.X 0 * (MvPolynomial.X 2 * MvPolynomial.pderiv 2 Q)) -
    MvPolynomial.C (1 / 2 : ℂ) *
      (MvPolynomial.X 1 * MvPolynomial.pderiv 1 Q + MvPolynomial.X 2 * MvPolynomial.pderiv 2 Q) +
    MvPolynomial.C (1 / 2 : ℂ) *
      (MvPolynomial.X 2 * MvPolynomial.pderiv 1 Q + MvPolynomial.X 1 * MvPolynomial.pderiv 2 Q)

private lemma besselD_C (c : ℂ) : besselD (MvPolynomial.C c) = 0 := by simp [besselD]
private lemma besselD_add (p q : MvPolynomial (Fin 3) ℂ) :
    besselD (p + q) = besselD p + besselD q := by simp only [besselD, map_add]; ring
private lemma besselD_mul (p q : MvPolynomial (Fin 3) ℂ) :
    besselD (p * q) = besselD p * q + p * besselD q := by simp only [besselD, MvPolynomial.pderiv_mul]; ring
private lemma besselD_UV_C (c : ℂ) : besselD_UV (MvPolynomial.C c) = 0 := by simp [besselD_UV]
private lemma besselD_UV_add (p q : MvPolynomial (Fin 3) ℂ) :
    besselD_UV (p + q) = besselD_UV p + besselD_UV q := by simp only [besselD_UV, map_add]; ring
private lemma besselD_UV_sub (p q : MvPolynomial (Fin 3) ℂ) :
    besselD_UV (p - q) = besselD_UV p - besselD_UV q := by simp only [besselD_UV, map_sub]; ring
private lemma besselD_UV_mul (p q : MvPolynomial (Fin 3) ℂ) :
    besselD_UV (p * q) = besselD_UV p * q + p * besselD_UV q := by simp only [besselD_UV, MvPolynomial.pderiv_mul]; ring

private lemma besselD_UV_X0 : besselD_UV (MvPolynomial.X 0) = MvPolynomial.X 0 := by
  simp [besselD_UV]

private lemma besselD_UV_X1 :
    besselD_UV (MvPolynomial.X 1) =
      MvPolynomial.C Complex.I * MvPolynomial.X 0 * MvPolynomial.X 1 -
        MvPolynomial.C (1 / 2 : ℂ) * MvPolynomial.X 1 +
        MvPolynomial.C (1 / 2 : ℂ) * MvPolynomial.X 2 := by
  simp [besselD_UV]; ring

private lemma besselD_UV_X2 :
    besselD_UV (MvPolynomial.X 2) =
      -MvPolynomial.C Complex.I * MvPolynomial.X 0 * MvPolynomial.X 2 -
        MvPolynomial.C (1 / 2 : ℂ) * MvPolynomial.X 2 +
        MvPolynomial.C (1 / 2 : ℂ) * MvPolynomial.X 1 := by
  simp [besselD_UV]; ring

private lemma toUV_besselD (P : MvPolynomial (Fin 3) ℂ) :
    toUV (besselD P) = besselD_UV (toUV P) := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [besselD_C, map_zero, toUV_C, besselD_UV_C]
  | add p q hp hq => rw [besselD_add, map_add, hp, hq, map_add, besselD_UV_add]
  | mul_X p i hp =>
    have hstep : toUV (besselD (MvPolynomial.X i)) = besselD_UV (toUV (MvPolynomial.X i)) := by
      fin_cases i
      · change toUV (besselD (MvPolynomial.X 0)) = besselD_UV (toUV (MvPolynomial.X 0))
        have hb0 : besselD (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [besselD]
        rw [hb0, toUV_X0, besselD_UV_X0]
      · change toUV (besselD (MvPolynomial.X 1)) = besselD_UV (toUV (MvPolynomial.X 1))
        have hb1 : besselD (MvPolynomial.X 1) = -(MvPolynomial.X 0 * MvPolynomial.X 2) := by
          simp [besselD]
        rw [hb1, map_neg, map_mul, toUV_X0, toUV_X2, toUV_X1,
          besselD_UV_mul, besselD_UV_C, zero_mul, zero_add,
          besselD_UV_add, besselD_UV_X1, besselD_UV_X2]
        have hc1 : (-MvPolynomial.C (-Complex.I / 2) : MvPolynomial (Fin 3) ℂ) =
            MvPolynomial.C Complex.I * MvPolynomial.C (1 / 2 : ℂ) := by
          rw [← map_neg, ← map_mul]; congr 1; ring
        linear_combination (MvPolynomial.X 0 * (MvPolynomial.X 1 - MvPolynomial.X 2)) * hc1
      · change toUV (besselD (MvPolynomial.X 2)) = besselD_UV (toUV (MvPolynomial.X 2))
        have hb2 : besselD (MvPolynomial.X 2) = MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 := by
          simp [besselD]
        rw [hb2, map_sub, map_mul, toUV_X0, toUV_X1, toUV_X2,
          besselD_UV_mul, besselD_UV_C, zero_mul, zero_add,
          besselD_UV_sub, besselD_UV_X1, besselD_UV_X2]
        have hCI2 : (MvPolynomial.C Complex.I * MvPolynomial.C (-Complex.I / 2) :
            MvPolynomial (Fin 3) ℂ) = MvPolynomial.C (1 / 2 : ℂ) := by
          rw [← map_mul]
          have : Complex.I * (-Complex.I / 2) = 1 / 2 := by
            calc Complex.I * (-Complex.I / 2) = -(Complex.I ^ 2) / 2 := by ring
              _ = 1 / 2 := by rw [Complex.I_sq]; ring
          rw [this]
        have h2half : MvPolynomial.C (1 / 2 : ℂ) + MvPolynomial.C (1 / 2 : ℂ) =
            (1 : MvPolynomial (Fin 3) ℂ) := by
          rw [← map_add]; norm_num
        linear_combination
          -(MvPolynomial.X 0 * (MvPolynomial.X 1 + MvPolynomial.X 2)) * hCI2 +
            (MvPolynomial.C (-Complex.I / 2) * (MvPolynomial.X 1 - MvPolynomial.X 2)) * h2half
    simp only [besselD_mul, map_add, map_mul, hp, hstep, besselD_UV_mul]

private lemma monomial_mon3 (n j k : ℕ) (r : ℂ) :
    MvPolynomial.monomial (mon3 n j k) r =
      MvPolynomial.C r * MvPolynomial.X 0 ^ n * MvPolynomial.X 1 ^ j * MvPolynomial.X 2 ^ k := by
  simp only [MvPolynomial.C_apply, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
    mul_one, zero_add]
  rfl

private lemma mem_support_C_eq_zero {c : ℂ} {u : Fin 3 →₀ ℕ}
    (hu : u ∈ (MvPolynomial.C c : MvPolynomial (Fin 3) ℂ).support) : u = 0 := by
  rw [MvPolynomial.C_apply] at hu
  exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hu)

private lemma algHom_preserve_deg {φ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ}
    (h0 : φ (MvPolynomial.X 0) = MvPolynomial.X 0)
    (h1 : ∀ s ∈ (φ (MvPolynomial.X 1)).support, s 0 = 0 ∧ s 1 + s 2 = 1)
    (h2 : ∀ s ∈ (φ (MvPolynomial.X 2)).support, s 0 = 0 ∧ s 1 + s 2 = 1) :
    ∀ (P : MvPolynomial (Fin 3) ℂ) (s : Fin 3 →₀ ℕ),
      s ∈ (φ P).support → ∃ t ∈ P.support, s 0 = t 0 ∧ s 1 + s 2 = t 1 + t 2 := by
  have hpow : ∀ (Ximg : MvPolynomial (Fin 3) ℂ),
      (∀ u ∈ Ximg.support, u 0 = 0 ∧ u 1 + u 2 = 1) →
      ∀ (k : ℕ) (s : Fin 3 →₀ ℕ), s ∈ (Ximg ^ k).support → s 0 = 0 ∧ s 1 + s 2 = k := by
    intro Ximg hX k
    induction k with
    | zero =>
      intro s hs
      rw [pow_zero, MvPolynomial.support_one, Finset.mem_singleton] at hs
      subst hs; simp
    | succ k ih =>
      intro s hs
      rw [pow_succ] at hs
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hs)
      obtain ⟨hu0, hu12⟩ := ih u hu
      obtain ⟨hv0, hv12⟩ := hX v hv
      simp only [Finsupp.coe_add, Pi.add_apply]
      omega
  intro P s hs
  conv_lhs at hs => rw [MvPolynomial.as_sum P]
  rw [map_sum] at hs
  obtain ⟨t, ht_mem, hst⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hs)
  refine ⟨t, ht_mem, ?_⟩
  have ht_eq : t = mon3 (t 0) (t 1) (t 2) := (mon3_of_finsupp t).symm
  rw [ht_eq, monomial_mon3, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, h0,
    ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq] at hst
  obtain ⟨u123, hu123, v3, hv3, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hst)
  obtain ⟨u12, hu12, v2, hv2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hu123)
  obtain ⟨v0, hv0, v1, hv1, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hu12)
  have hv0' : v0 = 0 := mem_support_C_eq_zero hv0
  rw [MvPolynomial.support_X_pow, Finset.mem_singleton] at hv1
  obtain ⟨hv2_0, hv2_12⟩ := hpow _ h1 (t 1) v2 hv2
  obtain ⟨hv3_0, hv3_12⟩ := hpow _ h2 (t 2) v3 hv3
  subst hv0'; subst hv1
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0)]
  omega

private lemma toUV_support_deg :
    ∀ (P : MvPolynomial (Fin 3) ℂ) (s : Fin 3 →₀ ℕ),
      s ∈ (toUV P).support → ∃ t ∈ P.support, s 0 = t 0 ∧ s 1 + s 2 = t 1 + t 2 := by
  refine algHom_preserve_deg (by simp [toUV, uvMap]) ?_ ?_
  · intro s hs
    simp only [toUV, MvPolynomial.aeval_X, uvMap] at hs
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hs)
    have hu0 : u = 0 := mem_support_C_eq_zero hu
    subst hu0
    rcases Finset.mem_union.mp (MvPolynomial.support_add hv) with hv1 | hv2
    · rw [MvPolynomial.support_X, Finset.mem_singleton] at hv1; subst hv1; simp
    · rw [MvPolynomial.support_X, Finset.mem_singleton] at hv2; subst hv2; simp
  · intro s hs
    simp only [toUV, MvPolynomial.aeval_X, uvMap] at hs
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hs)
    have hu0 : u = 0 := mem_support_C_eq_zero hu
    subst hu0
    rw [sub_eq_add_neg] at hv
    rcases Finset.mem_union.mp (MvPolynomial.support_add hv) with hv1 | hv2
    · rw [MvPolynomial.support_X, Finset.mem_singleton] at hv1; subst hv1; simp
    · rw [MvPolynomial.support_neg, MvPolynomial.support_X, Finset.mem_singleton] at hv2
      subst hv2; simp

private lemma fromUV_support_deg :
    ∀ (Q : MvPolynomial (Fin 3) ℂ) (s : Fin 3 →₀ ℕ),
      s ∈ (fromUV Q).support → ∃ t ∈ Q.support, s 0 = t 0 ∧ s 1 + s 2 = t 1 + t 2 := by
  refine algHom_preserve_deg (by simp [fromUV, xyMap]) ?_ ?_
  · intro s hs
    simp only [fromUV, MvPolynomial.aeval_X, xyMap] at hs
    rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with hs1 | hs2
    · rw [MvPolynomial.support_X, Finset.mem_singleton] at hs1; subst hs1; simp
    · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hs2)
      have hu0 : u = 0 := mem_support_C_eq_zero hu
      subst hu0
      rw [MvPolynomial.support_X, Finset.mem_singleton] at hv; subst hv; simp
  · intro s hs
    simp only [fromUV, MvPolynomial.aeval_X, xyMap] at hs
    rw [sub_eq_add_neg] at hs
    rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with hs1 | hs2
    · rw [MvPolynomial.support_X, Finset.mem_singleton] at hs1; subst hs1; simp
    · rw [MvPolynomial.support_neg] at hs2
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hs2)
      have hu0 : u = 0 := mem_support_C_eq_zero hu
      subst hu0
      rw [MvPolynomial.support_X, Finset.mem_singleton] at hv; subst hv; simp

private lemma besselD_UV_top_eigenvalue {m d : ℕ} {a b : ℂ} {Q : MvPolynomial (Fin 3) ℂ}
    (hHom : ∀ s ∈ Q.support, s 1 + s 2 = m)
    (hmax : ∀ s ∈ Q.support, s 0 ≤ d)
    (hex : ∃ s ∈ Q.support, s 0 = d)
    (hEig : besselD_UV Q = (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b) * Q) :
    b = (d : ℂ) - (m : ℂ) / 2 := by
  have ha_at_max : ∀ s ∈ Q.support, s 0 = d →
      a = Complex.I * ((s 1 : ℂ) - (s 2 : ℂ)) := by
    intro s hs hsz
    have hs_coeff : Q.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    have hmon : mon3 d (s 1) (s 2) = s := by rw [← hsz]; exact mon3_of_finsupp s
    have hrhs :
        (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b) * Q =
          MvPolynomial.C a * (MvPolynomial.X 0 * Q) + MvPolynomial.C b * Q := by ring
    have heq := congrArg (fun R : MvPolynomial (Fin 3) ℂ => R.coeff (mon3 (d + 1) (s 1) (s 2)))
      (hEig.trans hrhs)
    have h0_zero : (MvPolynomial.X 0 * MvPolynomial.pderiv 0 Q).coeff (mon3 (d + 1) (s 1) (s 2)) = 0 := by
      rw [coeff_X_mul_pderiv, coeff_eq_zero_of_gt_max_z hmax (by omega), mul_zero]
    have h11_zero : (MvPolynomial.X 1 * MvPolynomial.pderiv 1 Q).coeff (mon3 (d + 1) (s 1) (s 2)) = 0 := by
      rw [coeff_X_mul_pderiv, coeff_eq_zero_of_gt_max_z hmax (by omega), mul_zero]
    have h22_zero : (MvPolynomial.X 2 * MvPolynomial.pderiv 2 Q).coeff (mon3 (d + 1) (s 1) (s 2)) = 0 := by
      rw [coeff_X_mul_pderiv, coeff_eq_zero_of_gt_max_z hmax (by omega), mul_zero]
    have h21_zero : (MvPolynomial.X 2 * MvPolynomial.pderiv 1 Q).coeff (mon3 (d + 1) (s 1) (s 2)) = 0 := by
      cases hs2 : s 2 with
      | zero => exact coeff_X2_mul_zero _ (d + 1) (s 1)
      | succ k' =>
        rw [coeff_X2_mul_succ, coeff_pderiv_1, coeff_eq_zero_of_gt_max_z hmax (by omega), zero_mul]
    have h12_zero : (MvPolynomial.X 1 * MvPolynomial.pderiv 2 Q).coeff (mon3 (d + 1) (s 1) (s 2)) = 0 := by
      cases hs1 : s 1 with
      | zero => exact coeff_X1_mul_zero _ (d + 1) (s 2)
      | succ j' =>
        rw [coeff_X1_mul_succ, coeff_pderiv_2, coeff_eq_zero_of_gt_max_z hmax (by omega), zero_mul]
    have hQ_zero : Q.coeff (mon3 (d + 1) (s 1) (s 2)) = 0 :=
      coeff_eq_zero_of_gt_max_z hmax (by omega)
    simp only [besselD_UV, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sub,
      MvPolynomial.coeff_C_mul] at heq
    rw [h0_zero, h11_zero, h22_zero, h21_zero, h12_zero, hQ_zero,
      coeff_X0_mul_succ, coeff_X0_mul_succ, coeff_X0_mul_succ,
      coeff_X_mul_pderiv, coeff_X_mul_pderiv, mon3_1, mon3_2, hmon] at heq
    have heq' : Complex.I * ((s 1 : ℂ) - (s 2 : ℂ)) * Q.coeff s = a * Q.coeff s := by
      linear_combination heq
    exact (mul_right_cancel₀ hs_coeff heq').symm
  obtain ⟨s₁, hs₁_mem, hs₁_eq⟩ := hex
  set j := s₁ 1
  set k := s₁ 2
  have hjkm : j + k = m := hHom s₁ hs₁_mem
  have ha_eq : a = Complex.I * ((j : ℂ) - (k : ℂ)) := ha_at_max s₁ hs₁_mem hs₁_eq
  have hcol : ∀ j' k' : ℕ, j' ≠ j → Q.coeff (mon3 d j' k') = 0 := by
    intro j' k' hne_j
    by_contra hnz
    have hmem := MvPolynomial.mem_support_iff.mpr hnz
    have hdeg := hHom _ hmem
    simp only [mon3_1, mon3_2] at hdeg
    have ha' := ha_at_max _ hmem (mon3_0 d j' k')
    simp only [mon3_1, mon3_2] at ha'
    have hdiff : ((j' : ℂ) - (k' : ℂ)) = (j : ℂ) - (k : ℂ) :=
      mul_left_cancel₀ Complex.I_ne_zero (ha'.symm.trans ha_eq)
    have hsum : ((j' : ℂ) + (k' : ℂ)) = (j : ℂ) + (k : ℂ) := by
      exact_mod_cast hdeg.trans hjkm.symm
    have hcast : (j' : ℂ) = (j : ℂ) := by linear_combination (hdiff + hsum) / 2
    exact hne_j (Nat.cast_injective hcast)
  have hrhs :
      (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b) * Q =
        MvPolynomial.C a * (MvPolynomial.X 0 * Q) + MvPolynomial.C b * Q := by ring
  have hmon : mon3 d j k = s₁ := by rw [← hs₁_eq]; exact mon3_of_finsupp s₁
  have heq := congrArg (fun R : MvPolynomial (Fin 3) ℂ => R.coeff (mon3 d j k))
    (hEig.trans hrhs)
  have h21_zero : (MvPolynomial.X 2 * MvPolynomial.pderiv 1 Q).coeff (mon3 d j k) = 0 := by
    cases hk : k with
    | zero => exact coeff_X2_mul_zero _ d j
    | succ k' =>
      rw [coeff_X2_mul_succ, coeff_pderiv_1, hcol (j + 1) k' (by omega), zero_mul]
  have h12_zero : (MvPolynomial.X 1 * MvPolynomial.pderiv 2 Q).coeff (mon3 d j k) = 0 := by
    cases hj' : j with
    | zero => exact coeff_X1_mul_zero _ d k
    | succ j' =>
      rw [coeff_X1_mul_succ, coeff_pderiv_2, hcol j' (k + 1) (by omega), zero_mul]
  have hrot_cancel :
      Complex.I *
          ((MvPolynomial.X 0 * (MvPolynomial.X 1 * MvPolynomial.pderiv 1 Q)).coeff (mon3 d j k) -
            (MvPolynomial.X 0 * (MvPolynomial.X 2 * MvPolynomial.pderiv 2 Q)).coeff (mon3 d j k)) =
        a * (MvPolynomial.X 0 * Q).coeff (mon3 d j k) := by
    cases hd : d with
    | zero =>
      rw [coeff_X0_mul_zero, coeff_X0_mul_zero, coeff_X0_mul_zero]; ring
    | succ d' =>
      rw [coeff_X0_mul_succ, coeff_X0_mul_succ, coeff_X0_mul_succ,
        coeff_X_mul_pderiv, coeff_X_mul_pderiv, mon3_1, mon3_2, ha_eq]
      ring
  simp only [besselD_UV, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sub,
    MvPolynomial.coeff_C_mul, h21_zero, h12_zero, mul_zero, add_zero] at heq
  have heq1 :
      (MvPolynomial.X 0 * MvPolynomial.pderiv 0 Q).coeff (mon3 d j k) -
        (1 / 2 : ℂ) *
          ((MvPolynomial.X 1 * MvPolynomial.pderiv 1 Q).coeff (mon3 d j k) +
            (MvPolynomial.X 2 * MvPolynomial.pderiv 2 Q).coeff (mon3 d j k)) =
      b * Q.coeff (mon3 d j k) := by
    linear_combination heq - hrot_cancel
  rw [coeff_X_mul_pderiv, coeff_X_mul_pderiv, coeff_X_mul_pderiv,
    mon3_0, mon3_1, mon3_2, hmon] at heq1
  have hm_cast : (j : ℂ) + (k : ℂ) = (m : ℂ) := by exact_mod_cast hjkm
  have heq2 : ((d : ℂ) - (m : ℂ) / 2) * Q.coeff s₁ = b * Q.coeff s₁ := by
    linear_combination heq1 + (Q.coeff s₁ / 2) * hm_cast
  exact (mul_right_cancel₀ (MvPolynomial.mem_support_iff.mp hs₁_mem) heq2).symm

/-- Homogeneous `besselD` kernel theorem: for every `m ≥ 1`, any nonzero polynomial
homogeneous of degree `m` in `(X_1, X_2)` cannot be an eigenfunction of `besselD`
with eigenvalue `a * X_0 + b`. -/
theorem besselD_homog_eigen_eq_zero :
    ∀ m : ℕ, 1 ≤ m → ∀ (a b : ℂ) (P : MvPolynomial (Fin 3) ℂ),
      (∀ s ∈ P.support, s 1 + s 2 = m) →
      besselD P = (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b) * P →
      P = 0 := by
  intro m hm a b P hHom hEig
  by_contra hP
  have hne : P.support.Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]
  set e : ℕ := P.support.inf' hne fun s => s 0
  set d : ℕ := P.support.sup' hne fun s => s 0
  have hb_bot : b = (e : ℂ) - (m : ℂ) := besselD_bottom_eigenvalue hne hHom hEig
  set Q : MvPolynomial (Fin 3) ℂ := toUV P
  have hQ_hom : ∀ s ∈ Q.support, s 1 + s 2 = m := by
    intro s hs
    obtain ⟨t, ht, -, h12⟩ := toUV_support_deg P s hs
    rw [h12, hHom t ht]
  have hQ_max : ∀ s ∈ Q.support, s 0 ≤ d := by
    intro s hs
    obtain ⟨t, ht, h0, -⟩ := toUV_support_deg P s hs
    rw [h0]
    exact Finset.le_sup' (fun u : Fin 3 →₀ ℕ => u 0) ht
  have hQ_ex : ∃ s ∈ Q.support, s 0 = d := by
    by_contra hno
    push Not at hno
    obtain ⟨s₁, hs₁, hd_eq⟩ := Finset.exists_mem_eq_sup' hne (fun s : Fin 3 →₀ ℕ => s 0)
    have hP_lt : s₁ 0 < d := by
      have hfrom : ∀ u ∈ (fromUV Q).support, u 0 < d := by
        intro u hu
        obtain ⟨v, hv, hu0, -⟩ := fromUV_support_deg Q u hu
        rw [hu0]
        exact lt_of_le_of_ne (hQ_max v hv) (hno v hv)
      rw [fromUV_toUV P] at hfrom
      exact hfrom s₁ hs₁
    change d = s₁ 0 at hd_eq
    omega
  have hQ_eig : besselD_UV Q = (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b) * Q := by
    have hmap := congrArg toUV hEig
    rw [toUV_besselD, map_mul, map_add, map_mul, toUV_C, toUV_C, toUV_X0] at hmap
    exact hmap
  have hb_top : b = (d : ℂ) - (m : ℂ) / 2 :=
    besselD_UV_top_eigenvalue hQ_hom hQ_max hQ_ex hQ_eig
  have hcast : ((2 * e : ℕ) : ℂ) = ((2 * d + m : ℕ) : ℂ) := by
    push_cast
    linear_combination -2 * (hb_top.symm.trans hb_bot)
  have hnat : 2 * e = 2 * d + m := Nat.cast_injective hcast
  obtain ⟨s₀, hs₀⟩ := hne
  have he_le : e ≤ s₀ 0 := Finset.inf'_le (fun s : Fin 3 →₀ ℕ => s 0) hs₀
  have hd_ge : s₀ 0 ≤ d := Finset.le_sup' (fun s : Fin 3 →₀ ℕ => s 0) hs₀
  omega

/- ## Part 2: Linear Order Bound for `(1, J_0, J_0')` over `ℚ⟦z⟧` -/

/-- Formal power series for the Bessel function `J_0(z)` over `ℚ`. -/
def besselJ0PS : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    if Even n then (-1 : ℚ) ^ (n / 2) / (4 ^ (n / 2) * ((n / 2).factorial : ℚ) ^ 2) else 0

private lemma besselJ0PS_coeff_zero : PowerSeries.coeff 0 besselJ0PS = 1 := by
  simp [besselJ0PS]

private lemma besselJ0PS_order : besselJ0PS.order = 0 :=
  le_antisymm (PowerSeries.order_le 0 (by simp [besselJ0PS_coeff_zero])) bot_le

private lemma besselJ0PS_ode :
    PowerSeries.X * PowerSeries.derivative (PowerSeries.derivative besselJ0PS) +
      PowerSeries.derivative besselJ0PS + PowerSeries.X * besselJ0PS = 0 := by
  ext m
  cases m with
  | zero =>
    rw [map_add, map_add, map_zero, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_derivative,
      PowerSeries.coeff_zero_X_mul]
    simp [besselJ0PS]
  | succ k =>
    rw [map_add, map_add, map_zero, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      PowerSeries.coeff_derivative, PowerSeries.coeff_succ_X_mul]
    by_cases hk : Even k
    · obtain ⟨r, hr⟩ := hk
      have hk2 : k + 2 = (r + 1) + (r + 1) := by omega
      have hev1 : Even k := ⟨r, hr⟩
      have hev2 : Even (k + 2) := ⟨r + 1, hk2⟩
      have hdiv1 : k / 2 = r := by omega
      have hdiv2 : (k + 2) / 2 = r + 1 := by omega
      simp only [besselJ0PS, PowerSeries.coeff_mk, hev1, hev2, ↓reduceIte, hdiv1, hdiv2]
      have hfact : ((r + 1).factorial : ℚ) = ((r : ℚ) + 1) * (r.factorial : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfact_ne : (r.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
      have hr1_ne : (r : ℚ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero r
      have hk_cast : (k : ℚ) = 2 * (r : ℚ) := by
        have : k = 2 * r := by omega
        exact_mod_cast this
      rw [hfact, pow_succ (-1 : ℚ) r, pow_succ (4 : ℚ) r]
      push_cast
      rw [hk_cast]
      field_simp
      ring
    · have hk2 : ¬ Even (k + 2) := by
        rintro ⟨r, hr⟩
        exact hk ⟨r - 1, by omega⟩
      simp [besselJ0PS, hk, hk2]

private def Dps (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.X * PowerSeries.derivative f

private def stepA (a : Polynomial ℚ) : Polynomial ℚ :=
  Polynomial.X * a.derivative

private def stepB (b c : Polynomial ℚ) : Polynomial ℚ :=
  Polynomial.X * b.derivative - Polynomial.X * c

private def stepC (b c : Polynomial ℚ) : Polynomial ℚ :=
  Polynomial.X * c.derivative + Polynomial.X * b - c

private lemma order_le_Dps (f : PowerSeries ℚ) : f.order ≤ (Dps f).order := by
  refine PowerSeries.le_order (Dps f) f.order fun i hi => ?_
  cases i with
  | zero => exact PowerSeries.coeff_zero_X_mul _
  | succ j =>
    rw [Dps, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      PowerSeries.coeff_of_lt_order (j + 1) hi, zero_mul]

private lemma Dps_linForm (a b c : Polynomial ℚ) :
    Dps ((a : PowerSeries ℚ) + (b : PowerSeries ℚ) * besselJ0PS +
        (c : PowerSeries ℚ) * PowerSeries.derivative besselJ0PS) =
      (stepA a : PowerSeries ℚ) + (stepB b c : PowerSeries ℚ) * besselJ0PS +
        (stepC b c : PowerSeries ℚ) * PowerSeries.derivative besselJ0PS := by
  unfold Dps stepA stepB stepC
  simp only [map_add, Derivation.leibniz, smul_eq_mul, PowerSeries.derivative_coe,
    Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_X]
  linear_combination (c : PowerSeries ℚ) * besselJ0PS_ode

private lemma natDegree_stepA_le (p : Polynomial ℚ) : (stepA p).natDegree ≤ p.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  cases k with
  | zero => simp [stepA]
  | succ m =>
    rw [stepA, Polynomial.coeff_X_mul, Polynomial.coeff_derivative,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

private lemma natDegree_stepB_le {b c : Polynomial ℚ} {k : ℕ}
    (hb : b.natDegree ≤ k) (hc : c.natDegree ≤ k) : (stepB b c).natDegree ≤ k + 1 := by
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact (natDegree_stepA_le b).trans (by omega)
  · exact Polynomial.natDegree_mul_le.trans (by have := Polynomial.natDegree_X_le (R := ℚ); omega)

private lemma natDegree_stepC_le {b c : Polynomial ℚ} {k : ℕ}
    (hb : b.natDegree ≤ k) (hc : c.natDegree ≤ k) : (stepC b c).natDegree ≤ k + 1 := by
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by omega))
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (natDegree_stepA_le c).trans (by omega)
  · exact Polynomial.natDegree_mul_le.trans (by have := Polynomial.natDegree_X_le (R := ℚ); omega)

private lemma order_coe_le_natDegree {p : Polynomial ℚ} (hp : p ≠ 0) :
    (p : PowerSeries ℚ).order ≤ (p.natDegree : ℕ∞) := by
  refine PowerSeries.order_le p.natDegree ?_
  rw [Polynomial.coeff_coe]
  exact Polynomial.leadingCoeff_ne_zero.mpr hp

private lemma coeff_two_mul_sq (p : Polynomial ℚ) {d : ℕ} (hp : p.natDegree ≤ d) :
    (p * p).coeff (2 * d) = (p.coeff d) ^ 2 := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (d, d)]
  · ring
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    dsimp only at hij
    have hlt : d < i ∨ d < j := by
      by_contra hnot
      push Not at hnot
      exact hne (Prod.ext (by omega) (by omega))
    rcases hlt with hi | hj
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hi), zero_mul]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hj), mul_zero]
  · intro hnot
    exfalso
    exact hnot (Finset.mem_antidiagonal.mpr (by omega))

private lemma coeff_two_mul_mul_deriv (p q : Polynomial ℚ) {d : ℕ}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    (p * q.derivative).coeff (2 * d) = 0 := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_zero]
  rintro ⟨i, j⟩ hij
  rw [Finset.mem_antidiagonal] at hij
  dsimp only at hij ⊢
  by_cases hi : d < i
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hi), zero_mul]
  · have hqz : q.coeff (j + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [Polynomial.coeff_derivative, hqz, zero_mul, mul_zero]

private lemma wronskian2_ne_zero {b c : Polynomial ℚ} (hbc : b ≠ 0 ∨ c ≠ 0) :
    b * stepC b c - stepB b c * c ≠ 0 := by
  set d := max b.natDegree c.natDegree
  have hb : b.natDegree ≤ d := le_max_left _ _
  have hc : c.natDegree ≤ d := le_max_right _ _
  have hid :
      b * stepC b c - stepB b c * c =
        Polynomial.X * (b * b + c * c) +
          Polynomial.X * (b * c.derivative - c * b.derivative) - b * c := by
    unfold stepB stepC; ring
  have hbc_deg : (b * c).natDegree < 2 * d + 1 :=
    lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega)
  have hcoeff :
      (b * stepC b c - stepB b c * c).coeff (2 * d + 1) =
        (b.coeff d) ^ 2 + (c.coeff d) ^ 2 := by
    rw [hid, Polynomial.coeff_sub, Polynomial.coeff_add,
      Polynomial.coeff_X_mul, Polynomial.coeff_X_mul,
      Polynomial.coeff_add, Polynomial.coeff_sub,
      coeff_two_mul_sq b hb, coeff_two_mul_sq c hc,
      coeff_two_mul_mul_deriv b c hb hc, coeff_two_mul_mul_deriv c b hc hb,
      Polynomial.coeff_eq_zero_of_natDegree_lt hbc_deg]
    ring
  have hlead : b.coeff d ≠ 0 ∨ c.coeff d ≠ 0 := by
    rcases le_total b.natDegree c.natDegree with hle | hle
    · have hd : d = c.natDegree := max_eq_right hle
      by_cases hc0 : c = 0
      · have hbn : b ≠ 0 := hbc.resolve_right (not_not.mpr hc0)
        have hbz : b.natDegree = 0 := by rw [hc0, Polynomial.natDegree_zero] at hle; omega
        have hbd : b.natDegree = d := by rw [hd, hc0, Polynomial.natDegree_zero, hbz]
        exact Or.inl (hbd ▸ Polynomial.leadingCoeff_ne_zero.mpr hbn)
      · exact Or.inr (hd ▸ Polynomial.leadingCoeff_ne_zero.mpr hc0)
    · have hd : d = b.natDegree := max_eq_left hle
      by_cases hb0 : b = 0
      · have hcn : c ≠ 0 := hbc.resolve_left (not_not.mpr hb0)
        have hcz : c.natDegree = 0 := by rw [hb0, Polynomial.natDegree_zero] at hle; omega
        have hcd : c.natDegree = d := by rw [hd, hb0, Polynomial.natDegree_zero, hcz]
        exact Or.inr (hcd ▸ Polynomial.leadingCoeff_ne_zero.mpr hcn)
      · exact Or.inl (hd ▸ Polynomial.leadingCoeff_ne_zero.mpr hb0)
  have hpos : 0 < (b.coeff d) ^ 2 + (c.coeff d) ^ 2 := by
    rcases hlead with hb_ne | hc_ne
    · have := sq_pos_of_ne_zero hb_ne; positivity
    · have := sq_pos_of_ne_zero hc_ne; positivity
  intro hz
  rw [hz, Polynomial.coeff_zero] at hcoeff
  linarith

private lemma bessel_poly_ode_eq_zero {P W : Polynomial ℚ} (hW : W ≠ 0)
    (hODE :
      Polynomial.X * W ^ 2 * P.derivative.derivative -
        Polynomial.X * W * W.derivative.derivative * P -
        2 * Polynomial.X * W * W.derivative * P.derivative +
        2 * Polynomial.X * W.derivative ^ 2 * P +
        W ^ 2 * P.derivative - W * W.derivative * P +
        Polynomial.X * W ^ 2 * P = 0) :
    P = 0 := by
  by_contra hP
  set p := P.natDegree
  set w := W.natDegree
  set M := 1 + 2 * w + p
  have hM_pos : 0 < M := by omega
  have hdeg_main : (Polynomial.X * W ^ 2 * P).natDegree = M := by
    have hX : (Polynomial.X : Polynomial ℚ) ≠ 0 := Polynomial.X_ne_zero
    have hW2 : W ^ 2 ≠ 0 := pow_ne_zero 2 hW
    have hXW2 : Polynomial.X * W ^ 2 ≠ 0 := mul_ne_zero hX hW2
    rw [Polynomial.natDegree_mul hXW2 hP, Polynomial.natDegree_mul hX hW2,
      Polynomial.natDegree_X, Polynomial.natDegree_pow]
  have hderiv1 : ∀ f : Polynomial ℚ, f.derivative.natDegree ≤ f.natDegree - 1 :=
    Polynomial.natDegree_derivative_le
  have hderiv2 : ∀ f : Polynomial ℚ, f.derivative.derivative.natDegree ≤ f.natDegree - 2 := fun f =>
    (Polynomial.natDegree_derivative_le _).trans (Nat.sub_le_sub_right (Polynomial.natDegree_derivative_le f) 1)
  have h2_deg : (2 : Polynomial ℚ).natDegree ≤ 0 := by simp
  have ht1 : (Polynomial.X * W ^ 2 * P.derivative.derivative).natDegree < M := by
    by_cases hd : P.derivative.derivative = 0
    · simp [hd, hM_pos]
    · have hp2 : p ≥ 2 := by
        by_contra hlt
        have : P.derivative.derivative = 0 := by
          by_cases h0 : p = 0
          · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C, Polynomial.derivative_zero]
          · have hpd : P.derivative.natDegree = 0 := by have := hderiv1 P; omega
            rw [Polynomial.eq_C_of_natDegree_eq_zero hpd, Polynomial.derivative_C]
        exact hd this
      refine lt_of_le_of_lt (Polynomial.natDegree_mul_le.trans (add_le_add
        (Polynomial.natDegree_mul_le.trans (add_le_add Polynomial.natDegree_X_le (by rw [Polynomial.natDegree_pow])))
        (hderiv2 P))) ?_
      omega
  have ht2 : (Polynomial.X * W * W.derivative.derivative * P).natDegree < M := by
    by_cases hd : W.derivative.derivative = 0
    · simp [hd, hM_pos]
    · have hw2 : w ≥ 2 := by
        by_contra hlt
        have : W.derivative.derivative = 0 := by
          by_cases h0 : w = 0
          · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C, Polynomial.derivative_zero]
          · have hwd : W.derivative.natDegree = 0 := by have := hderiv1 W; omega
            rw [Polynomial.eq_C_of_natDegree_eq_zero hwd, Polynomial.derivative_C]
        exact hd this
      refine lt_of_le_of_lt (Polynomial.natDegree_mul_le.trans (add_le_add
        (Polynomial.natDegree_mul_le.trans (add_le_add
          (Polynomial.natDegree_mul_le.trans (add_le_add Polynomial.natDegree_X_le le_rfl))
          (hderiv2 W))) le_rfl)) ?_
      omega
  have ht3 : (2 * Polynomial.X * W * W.derivative * P.derivative).natDegree < M := by
    by_cases hWd : W.derivative = 0
    · simp [hWd, hM_pos]
    · have hw1 : w ≥ 1 := by
        by_contra hlt
        have h0 : w = 0 := by omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C] at hWd
        exact hWd rfl
      refine lt_of_le_of_lt (Polynomial.natDegree_mul_le.trans (add_le_add
        (Polynomial.natDegree_mul_le.trans (add_le_add
          (Polynomial.natDegree_mul_le.trans (add_le_add
            (Polynomial.natDegree_mul_le.trans (add_le_add h2_deg Polynomial.natDegree_X_le))
            le_rfl)) (hderiv1 W))) (hderiv1 P))) ?_
      omega
  have ht4 : (2 * Polynomial.X * W.derivative ^ 2 * P).natDegree < M := by
    by_cases hWd : W.derivative = 0
    · simp [hWd, hM_pos]
    · have hw1 : w ≥ 1 := by
        by_contra hlt
        have h0 : w = 0 := by omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C] at hWd
        exact hWd rfl
      have hW'2 : (W.derivative ^ 2).natDegree ≤ 2 * (w - 1) := by
        rw [Polynomial.natDegree_pow]
        exact Nat.mul_le_mul_left 2 (hderiv1 W)
      refine lt_of_le_of_lt (Polynomial.natDegree_mul_le.trans (add_le_add
        (Polynomial.natDegree_mul_le.trans (add_le_add
          (Polynomial.natDegree_mul_le.trans (add_le_add h2_deg Polynomial.natDegree_X_le))
          hW'2))
        le_rfl)) ?_
      omega
  have ht5 : (W ^ 2 * P.derivative).natDegree < M := by
    refine lt_of_le_of_lt (Polynomial.natDegree_mul_le.trans (add_le_add
      (by rw [Polynomial.natDegree_pow]) (hderiv1 P))) ?_
    omega
  have ht6 : (W * W.derivative * P).natDegree < M := by
    refine lt_of_le_of_lt (Polynomial.natDegree_mul_le.trans (add_le_add
      (Polynomial.natDegree_mul_le.trans (add_le_add le_rfl (hderiv1 W))) le_rfl)) ?_
    omega
  set T :=
    Polynomial.X * W ^ 2 * P.derivative.derivative -
      Polynomial.X * W * W.derivative.derivative * P -
      2 * Polynomial.X * W * W.derivative * P.derivative +
      2 * Polynomial.X * W.derivative ^ 2 * P +
      W ^ 2 * P.derivative - W * W.derivative * P
  have hT_lt : T.natDegree < M := by
    refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt ?_ ht6)
    refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ ht5)
    refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ ht4)
    refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt ?_ ht3)
    exact (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt ht1 ht2)
  have hmain_eq : Polynomial.X * W ^ 2 * P = -T := by linear_combination hODE
  have hdeg_contra : M = T.natDegree := by rw [← hdeg_main, hmain_eq, Polynomial.natDegree_neg]
  omega

private lemma bessel_elimination_eq_zero
    {a a1 a2 b b1 b2 c c1 c2 W P Q : Polynomial ℚ}
    (ha : a ≠ 0) (hW : W ≠ 0) (hW_def : W = b * c1 - b1 * c)
    (hEq0 : W * a = P * b + Q * c)
    (hEq1 : W * a1 = P * b1 + Q * c1)
    (hEq2 : W * a2 = P * b2 + Q * c2)
    (ha1 : Polynomial.X * a.derivative = a1)
    (ha2 : Polynomial.X * a1.derivative = a2)
    (hb1 : Polynomial.X * b.derivative = b1 + Polynomial.X * c)
    (hc1 : Polynomial.X * c.derivative = c1 - Polynomial.X * b + c)
    (hb2 : Polynomial.X * b1.derivative = b2 + Polynomial.X * c1)
    (hc2 : Polynomial.X * c1.derivative = c2 - Polynomial.X * b1 + c1) :
    False := by
  have hD0 := congrArg (fun f : Polynomial ℚ => Polynomial.X * f.derivative) hEq0
  have hD1 := congrArg (fun f : Polynomial ℚ => Polynomial.X * f.derivative) hEq1
  rw [Polynomial.derivative_mul, Polynomial.derivative_add,
    Polynomial.derivative_mul, Polynomial.derivative_mul] at hD0
  rw [Polynomial.derivative_mul, Polynomial.derivative_add,
    Polynomial.derivative_mul, Polynomial.derivative_mul] at hD1
  set E1 := W * Polynomial.X * P.derivative - Polynomial.X * W.derivative * P - Polynomial.X * W * Q
  set E2 := W * Polynomial.X * Q.derivative - Polynomial.X * W.derivative * Q +
    Polynomial.X * W * P + W * Q
  have hLin0 : E1 * b + E2 * c = 0 := by
    dsimp [E1, E2]
    linear_combination
      -(W * hD0 - Polynomial.X * W.derivative * hEq0 - W ^ 2 * ha1 - W * hEq1 +
          (W * P) * hb1 + (W * Q) * hc1)
  have hLin1 : E1 * b1 + E2 * c1 = 0 := by
    dsimp [E1, E2]
    linear_combination
      -(W * hD1 - Polynomial.X * W.derivative * hEq1 - W ^ 2 * ha2 - W * hEq2 +
          (W * P) * hb2 + (W * Q) * hc2)
  have hWE1 : W * E1 = 0 := by linear_combination c1 * hLin0 - c * hLin1 + E1 * hW_def
  have hWE2 : W * E2 = 0 := by linear_combination b * hLin1 - b1 * hLin0 + E2 * hW_def
  have hE1 : E1 = 0 := (mul_eq_zero.mp hWE1).resolve_left hW
  have hE2 : E2 = 0 := (mul_eq_zero.mp hWE2).resolve_left hW
  have hX_mul_WQ : Polynomial.X * (W * P.derivative - W.derivative * P - W * Q) = 0 := by
    linear_combination hE1
  have hWQ : W * Q = W * P.derivative - W.derivative * P := by
    have hz := (mul_eq_zero.mp hX_mul_WQ).resolve_left Polynomial.X_ne_zero
    linear_combination -hz
  have hWQ' := congrArg Polynomial.derivative hWQ
  rw [Polynomial.derivative_mul (f := W) (g := Q), Polynomial.derivative_sub,
    Polynomial.derivative_mul (f := W) (g := P.derivative),
    Polynomial.derivative_mul (f := W.derivative) (g := P)] at hWQ'
  have hODE :
      Polynomial.X * W ^ 2 * P.derivative.derivative -
        Polynomial.X * W * W.derivative.derivative * P -
        2 * Polynomial.X * W * W.derivative * P.derivative +
        2 * Polynomial.X * W.derivative ^ 2 * P +
        W ^ 2 * P.derivative - W * W.derivative * P +
        Polynomial.X * W ^ 2 * P = 0 := by
    dsimp [E2] at hE2
    linear_combination
      W * hE2 - W * Polynomial.X * hWQ' + (W - 2 * Polynomial.X * W.derivative) * hWQ.symm
  have hP0 : P = 0 := bessel_poly_ode_eq_zero hW hODE
  have hWQ0 : W * Q = 0 := by
    rw [hP0, Polynomial.derivative_zero, mul_zero, mul_zero, sub_zero] at hWQ
    exact hWQ
  have hQ0 : Q = 0 := (mul_eq_zero.mp hWQ0).resolve_left hW
  have hWa : W * a = 0 := by rw [hEq0, hP0, hQ0]; ring
  exact ha ((mul_eq_zero.mp hWa).resolve_left hW)

private lemma det3_ne_zero {a b c : Polynomial ℚ} (ha : a ≠ 0) (hbc : b ≠ 0 ∨ c ≠ 0) :
    let a1 := stepA a
    let b1 := stepB b c
    let c1 := stepC b c
    let a2 := stepA a1
    let b2 := stepB b1 c1
    let c2 := stepC b1 c1
    a * (b1 * c2 - b2 * c1) + a1 * (b2 * c - b * c2) + a2 * (b * c1 - b1 * c) ≠ 0 := by
  intro a1 b1 c1 a2 b2 c2 hD
  have hW : b * c1 - b1 * c ≠ 0 := wronskian2_ne_zero hbc
  exact bessel_elimination_eq_zero
    (a := a) (a1 := a1) (a2 := a2) (b := b) (b1 := b1) (b2 := b2) (c := c) (c1 := c1) (c2 := c2)
    (W := b * c1 - b1 * c) (P := a * c1 - a1 * c) (Q := b * a1 - b1 * a)
    ha hW rfl (by ring) (by ring) (by linear_combination hD)
    rfl rfl (by dsimp [b1, stepB]; ring) (by dsimp [c1, stepC]; ring)
    (by dsimp [b2, stepB]; ring) (by dsimp [c2, stepC]; ring)

/-- Linear order bound for `(1, J_0, J_0')` over `ℚ⟦z⟧`: any nontrivial `ℚ[z]`-linear
combination of degree at most `n` has order at zero at most `3 * n + 3`. -/
theorem besselJ0PS_linear_order_le :
    ∀ n : ℕ, ∀ a b c : Polynomial ℚ,
      a.natDegree ≤ n → b.natDegree ≤ n → c.natDegree ≤ n →
      (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      ((a : PowerSeries ℚ) + (b : PowerSeries ℚ) * besselJ0PS +
        (c : PowerSeries ℚ) * PowerSeries.derivative besselJ0PS).order ≤
        ((3 * n + 3 : ℕ) : ℕ∞) := by
  intro n a b c ha_deg hb_deg hc_deg hne
  set R0 : PowerSeries ℚ :=
    (a : PowerSeries ℚ) + (b : PowerSeries ℚ) * besselJ0PS +
      (c : PowerSeries ℚ) * PowerSeries.derivative besselJ0PS
  by_cases hbc : b = 0 ∧ c = 0
  · obtain ⟨rfl, rfl⟩ := hbc
    have ha0 : a ≠ 0 := hne.resolve_right (by simp)
    have hR0 : R0 = (a : PowerSeries ℚ) := by simp [R0]
    rw [hR0]
    refine (order_coe_le_natDegree ha0).trans ?_
    exact_mod_cast (by omega : a.natDegree ≤ 3 * n + 3)
  · have hbc_or : b ≠ 0 ∨ c ≠ 0 := by
      rw [not_and_or] at hbc
      exact hbc
    by_cases ha0 : a = 0
    · subst ha0
      set R1 : PowerSeries ℚ := Dps R0
      have hR1 :
          R1 = (stepB b c : PowerSeries ℚ) * besselJ0PS +
            (stepC b c : PowerSeries ℚ) * PowerSeries.derivative besselJ0PS := by
        dsimp [R1]
        rw [Dps_linForm]
        have hstepA0 : stepA (0 : Polynomial ℚ) = 0 := by simp [stepA]
        rw [hstepA0, Polynomial.coe_zero, zero_add]
      set W := b * stepC b c - stepB b c * c
      have hW_ne : W ≠ 0 := wronskian2_ne_zero hbc_or
      have hW_deg : W.natDegree ≤ 2 * n + 1 := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact Polynomial.natDegree_mul_le.trans
            ((add_le_add hb_deg (natDegree_stepC_le hb_deg hc_deg)).trans (by omega))
        · exact Polynomial.natDegree_mul_le.trans
            ((add_le_add (natDegree_stepB_le hb_deg hc_deg) hc_deg).trans (by omega))
      have hW_rel :
          (W : PowerSeries ℚ) * besselJ0PS =
            (stepC b c : PowerSeries ℚ) * R0 - (c : PowerSeries ℚ) * R1 := by
        dsimp [W, R0]
        rw [hR1]
        push_cast
        ring
      have hord_R : R0.order ≤ ((W : PowerSeries ℚ) * besselJ0PS).order := by
        rw [hW_rel, sub_eq_add_neg]
        refine le_trans (le_min ?_ ?_) (PowerSeries.min_order_le_order_add _ _)
        · exact le_trans le_add_self (PowerSeries.le_order_mul _ _)
        · rw [PowerSeries.order_neg]
          exact le_trans (order_le_Dps R0) (le_trans le_add_self (PowerSeries.le_order_mul _ _))
      have hord_W : ((W : PowerSeries ℚ) * besselJ0PS).order ≤ ((3 * n + 3 : ℕ) : ℕ∞) := by
        rw [PowerSeries.order_mul, besselJ0PS_order, add_zero]
        refine (order_coe_le_natDegree hW_ne).trans ?_
        exact_mod_cast (by omega : W.natDegree ≤ 3 * n + 3)
      exact hord_R.trans hord_W
    · set a1 := stepA a
      set b1 := stepB b c
      set c1 := stepC b c
      set a2 := stepA a1
      set b2 := stepB b1 c1
      set c2 := stepC b1 c1
      set M0 := b1 * c2 - b2 * c1
      set M1 := b2 * c - b * c2
      set M2 := b * c1 - b1 * c
      set D3 := a * M0 + a1 * M1 + a2 * M2
      have hD3_ne : D3 ≠ 0 := det3_ne_zero ha0 hbc_or
      have ha1_deg : a1.natDegree ≤ n := (natDegree_stepA_le a).trans ha_deg
      have ha2_deg : a2.natDegree ≤ n := (natDegree_stepA_le a1).trans ha1_deg
      have hb1_deg : b1.natDegree ≤ n + 1 := natDegree_stepB_le hb_deg hc_deg
      have hc1_deg : c1.natDegree ≤ n + 1 := natDegree_stepC_le hb_deg hc_deg
      have hb2_deg : b2.natDegree ≤ n + 2 := natDegree_stepB_le hb1_deg hc1_deg
      have hc2_deg : c2.natDegree ≤ n + 2 := natDegree_stepC_le hb1_deg hc1_deg
      have hM0_deg : M0.natDegree ≤ 2 * n + 3 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le
          (Polynomial.natDegree_mul_le.trans (by omega))
          (Polynomial.natDegree_mul_le.trans (by omega)))
      have hM1_deg : M1.natDegree ≤ 2 * n + 2 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le
          (Polynomial.natDegree_mul_le.trans (by omega))
          (Polynomial.natDegree_mul_le.trans (by omega)))
      have hM2_deg : M2.natDegree ≤ 2 * n + 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le
          (Polynomial.natDegree_mul_le.trans (by omega))
          (Polynomial.natDegree_mul_le.trans (by omega)))
      have hD3_deg : D3.natDegree ≤ 3 * n + 3 := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le
          ((Polynomial.natDegree_add_le _ _).trans (max_le
            (Polynomial.natDegree_mul_le.trans (by omega))
            (Polynomial.natDegree_mul_le.trans (by omega))))
          (Polynomial.natDegree_mul_le.trans (by omega)))
      set R1 : PowerSeries ℚ := Dps R0
      set R2 : PowerSeries ℚ := Dps R1
      have hR1 :
          R1 = (a1 : PowerSeries ℚ) + (b1 : PowerSeries ℚ) * besselJ0PS +
            (c1 : PowerSeries ℚ) * PowerSeries.derivative besselJ0PS := by
        dsimp [R1, R0]
        exact Dps_linForm a b c
      have hR2 :
          R2 = (a2 : PowerSeries ℚ) + (b2 : PowerSeries ℚ) * besselJ0PS +
            (c2 : PowerSeries ℚ) * PowerSeries.derivative besselJ0PS := by
        dsimp [R2]
        rw [hR1]
        exact Dps_linForm a1 b1 c1
      have hCramer :
          (D3 : PowerSeries ℚ) =
            (M0 : PowerSeries ℚ) * R0 + (M1 : PowerSeries ℚ) * R1 + (M2 : PowerSeries ℚ) * R2 := by
        dsimp [D3, M0, M1, M2]
        rw [hR1, hR2]
        dsimp [R0]
        push_cast
        ring
      have hord_R : R0.order ≤ (D3 : PowerSeries ℚ).order := by
        rw [hCramer]
        have h0 : R0.order ≤ ((M0 : PowerSeries ℚ) * R0).order :=
          le_trans le_add_self (PowerSeries.le_order_mul _ _)
        have h1 : R0.order ≤ ((M1 : PowerSeries ℚ) * R1).order :=
          le_trans (order_le_Dps R0) (le_trans le_add_self (PowerSeries.le_order_mul _ _))
        have h2 : R0.order ≤ ((M2 : PowerSeries ℚ) * R2).order :=
          le_trans ((order_le_Dps R0).trans (order_le_Dps R1))
            (le_trans le_add_self (PowerSeries.le_order_mul _ _))
        have h01 : R0.order ≤ ((M0 : PowerSeries ℚ) * R0 + (M1 : PowerSeries ℚ) * R1).order :=
          (le_min h0 h1).trans (PowerSeries.min_order_le_order_add _ _)
        exact (le_min h01 h2).trans (PowerSeries.min_order_le_order_add _ _)
      exact hord_R.trans ((order_coe_le_natDegree hD3_ne).trans (by exact_mod_cast hD3_deg))

/- ## Part 3: O3 True-Negative Controls -/

/-- Analogous `sin`/`cos` operator `z ∂_z - z Y ∂_X + z X ∂_Y` without the `-Y ∂_Y` term. -/
def sinCosD (P : MvPolynomial (Fin 3) ℂ) : MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.X 0 * MvPolynomial.pderiv 0 P -
    MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.pderiv 1 P +
    MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.pderiv 2 P

/-- O3 control 1: without the `-Y ∂_Y` term (`sinCosD`), `X_0 * (X_1^2 + X_2^2)` is a nonzero
homogeneous degree `2` eigenfunction with eigenvalue `0 * X_0 + 1`. -/
theorem o3_sinCosD_decoy :
    let P : MvPolynomial (Fin 3) ℂ :=
      MvPolynomial.X 0 * (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2)
    P ≠ 0 ∧ (∀ s ∈ P.support, s 1 + s 2 = 2) ∧
      sinCosD P = (MvPolynomial.C (0 : ℂ) * MvPolynomial.X 0 + MvPolynomial.C (1 : ℂ)) * P := by
  intro P
  refine ⟨?_, ?_, ?_⟩
  · intro hP
    have hc := congrArg (fun R : MvPolynomial (Fin 3) ℂ => R.coeff (mon3 1 2 0)) hP
    dsimp [P] at hc
    rw [coeff_X0_mul_succ, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      MvPolynomial.coeff_X_pow, MvPolynomial.coeff_X_pow] at hc
    have h1 : Finsupp.single (1 : Fin 3) 2 = mon3 0 2 0 := by
      ext i; fin_cases i <;> simp [mon3]
    have h2 : Finsupp.single (2 : Fin 3) 2 ≠ mon3 0 2 0 := by
      intro h
      have := congrArg (fun f : Fin 3 →₀ ℕ => f 1) h
      simp [mon3] at this
    simp [h1, h2] at hc
  · intro s hs
    dsimp [P] at hs
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hs)
    rw [MvPolynomial.support_X, Finset.mem_singleton] at hu
    subst hu
    rcases Finset.mem_union.mp (MvPolynomial.support_add hv) with hv1 | hv2
    · rw [MvPolynomial.support_X_pow, Finset.mem_singleton] at hv1; subst hv1; simp
    · rw [MvPolynomial.support_X_pow, Finset.mem_singleton] at hv2; subst hv2; simp
  · dsimp [P, sinCosD]
    simp only [MvPolynomial.pderiv_mul, map_add, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1),
      MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2),
      MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0),
      MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2),
      MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0),
      MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1),
      map_zero]
    ring

/-- O3 control 2: at degree `m = 0`, `X_0` is a nonzero `besselD`-eigenfunction with
eigenvalue `0 * X_0 + 1`. -/
theorem o3_besselD_deg_zero_decoy :
    let P : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 0
    P ≠ 0 ∧ (∀ s ∈ P.support, s 1 + s 2 = 0) ∧
      besselD P = (MvPolynomial.C (0 : ℂ) * MvPolynomial.X 0 + MvPolynomial.C (1 : ℂ)) * P := by
  intro P
  refine ⟨MvPolynomial.X_ne_zero 0, ?_, ?_⟩
  · intro s hs
    dsimp [P] at hs
    rw [MvPolynomial.support_X, Finset.mem_singleton] at hs
    subst hs
    simp
  · dsimp [P, besselD]
    simp

/-- O3 control 3: replacing `besselJ0PS` with `1` yields an exact cancellation at degree `0`
whose power-series order is `⊤`, violating any finite `3 * n + 3` order bound. -/
theorem o3_besselJ0PS_replaced_by_one_unbounded :
    let a : Polynomial ℚ := -1
    let b : Polynomial ℚ := 1
    let c : Polynomial ℚ := 0
    a.natDegree ≤ 0 ∧ b.natDegree ≤ 0 ∧ c.natDegree ≤ 0 ∧ (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
      ((a : PowerSeries ℚ) + (b : PowerSeries ℚ) * (1 : PowerSeries ℚ) +
        (c : PowerSeries ℚ) * PowerSeries.derivative (1 : PowerSeries ℚ)).order = ⊤ ∧
      (∀ n : ℕ,
        ¬ (((a : PowerSeries ℚ) + (b : PowerSeries ℚ) * (1 : PowerSeries ℚ) +
          (c : PowerSeries ℚ) * PowerSeries.derivative (1 : PowerSeries ℚ)).order ≤
            ((3 * n + 3 : ℕ) : ℕ∞))) := by
  intro a b c
  have hvanish :
      (a : PowerSeries ℚ) + (b : PowerSeries ℚ) * (1 : PowerSeries ℚ) +
        (c : PowerSeries ℚ) * PowerSeries.derivative (1 : PowerSeries ℚ) = 0 := by
    dsimp [a, b, c]
    simp
  refine ⟨by simp [a], by simp [b], by simp [c], Or.inr (Or.inl one_ne_zero), ?_, ?_⟩
  · rw [hvanish, PowerSeries.order_zero]
  · intro n hle
    rw [hvanish, PowerSeries.order_zero] at hle
    exact ENat.natCast_ne_top (3 * n + 3) (top_le_iff.mp hle)

end PiTower.Staging.W16A2SiegelBesselStage1

end
