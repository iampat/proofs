import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Int.Basic
import PiTower.Verified.Round8DysonGelfondApproximation
import PiTower.Verified.Round8HenselLocalisationAndPadicLiouville
import PiTower.Verified.Round8PadicRootCentreDivisibility
import PiTower.Verified.Round8RothLemmaBivariate
import PiTower.Verified.Round8RothLemmaMVar
import PiTower.Verified.Round8RothTheorem
import PiTower.Verified.Round8ThueEquationFiniteness

/-
# Multi-Place Thue-Mahler Finiteness Core from Root-Free Multivariate Roth Slab Index

This module proves the multi-place Thue-Mahler finiteness core `ThueMahlerCoreMonic`
from the root-free multivariate Roth slab index interface `RothSlabIndexRootFree`:
1. `thue_mahler_core_of_root_free_slab`: for monic `ℚ`-irreducible `F : ℤ[X]` of degree
   at least `3`, `M ≥ 1`, and finite prime set `S`, the coprime wedge solutions `(x, y)`
   with `1 ≤ y`, `|x| ≤ M * y`, and `thueEval F x y` supported only on primes in `S`
   form a finite set.
2. `o3_thue_mahler_core_needs_deg_ge_three`: degree-2 O3 control showing that
   `X ^ 2 - 2` has infinitely many coprime wedge solutions with `M = 2` and `S = ∅`.
-/

namespace PiTower.Staging.W25TM2ThueMahlerCore

noncomputable section

open scoped Polynomial
open PiTower.Round8RothLemmaBivariate (rothShift RothIndexGE)
open PiTower.Round8ThueEquationFiniteness (thueEval)
open PiTower.Round8DysonGelfondApproximation
  (rothShift_coeff_eq_sum rothShift_coeff_shift_eq degreeOf_rothShift_le)
open PiTower.Round8RothTheorem
  (rothShift_coeff_mul_den_eq_int support_card_le_two_pow_sum
   prod_rpow_eq_rpow_sum abs_rothShift_diag_coeff_le)
open PiTower.Round8RothLemmaMVar (roth_lemma_m_var)
open PiTower.Round8ThueEquationFiniteness
  (cast_thueEval_eq_pow_mul_eval thueEval_ne_zero_of_y_ne_zero complex_root_factorization
   rootSepProd rootSepProd_pos mul_rootSepProd_le_prod_dist
   pellPair pellPair_spec pellPair_pos pellPair_snd_strictMono)
open PiTower.Round8PadicRootCentreDivisibility (rothShift_padic_centre_divisibility)
open PiTower.Round8HenselLocalisationAndPadicLiouville (exists_common_padic_root_of_infinite)

/-- Root-free multivariate Roth slab index interface (discharged by `TM-L1`). -/
def RothSlabIndexRootFree : Prop :=
  ∀ (F : Polynomial ℤ), F.Monic → Irreducible (F.map (Int.castRingHom ℚ)) →
    ∃ B : ℕ, 1 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ m : ℕ, 16 * Real.log (8 * (F.natDegree : ℝ)) ≤ ε ^ 2 * (m : ℝ) →
        ∀ r : Fin m → ℕ, (∀ h, 1 ≤ r h) →
          ∃ P : MvPolynomial (Fin m) ℤ, P ≠ 0 ∧ (∀ h, P.degreeOf h ≤ r h) ∧
            (∀ j, |P.coeff j| ≤ (B : ℤ) ^ (∑ h, r h)) ∧
            (∀ j ∈ P.support, (∑ h, (j h : ℝ) / (r h : ℝ)) ≤ (m : ℝ) / 2 * (1 + ε)) ∧
            (∀ α : ℝ, Polynomial.aeval α F = 0 → RothIndexGE P (fun _ => α) r ((m : ℝ) / 2 * (1 - ε))) ∧
            (∀ (ℓ : ℕ) [Fact ℓ.Prime] (θ : ℤ_[ℓ]), Polynomial.aeval θ F = 0 →
              ∀ i : Fin m →₀ ℕ, (∑ h, (i h : ℝ) / (r h : ℝ)) < (m : ℝ) / 2 * (1 - ε) →
                (MvPolynomial.aeval (fun h : Fin m => (MvPolynomial.X h + MvPolynomial.C θ : MvPolynomial (Fin m) ℤ_[ℓ])) P).coeff i = 0)

/-- Multi-place Thue-Mahler finiteness core for monic `ℚ`-irreducible integer polynomials of
degree at least `3` on the archimedean wedge `1 ≤ y`, `|x| ≤ M * y`. -/
def ThueMahlerCoreMonic : Prop :=
  ∀ (F : Polynomial ℤ), F.Monic → Irreducible (F.map (Int.castRingHom ℚ)) → 3 ≤ F.natDegree →
    ∀ (M : ℕ), 1 ≤ M → ∀ (S : Finset ℕ),
      {p : ℤ × ℤ | IsCoprime p.1 p.2 ∧ 1 ≤ p.2 ∧ |p.1| ≤ (M : ℤ) * p.2 ∧
        ∀ q : ℕ, q.Prime → q ∣ (thueEval F p.1 p.2).natAbs → q ∈ S}.Finite

/- ## Section 1: Elementary Factorization, Wedge, and Pigeonhole Helpers -/

private lemma nat_floor_le_of_le_cast {X : ℝ} {N : ℕ} (h : X ≤ (N : ℝ)) : Nat.floor X ≤ N := by
  by_cases hX : 0 ≤ X
  · exact_mod_cast (Nat.floor_le hX).trans h
  · rw [Nat.floor_eq_zero.mpr (by linarith)]
    exact Nat.zero_le N

private lemma finite_wedge_le_y (M Y : ℕ) :
    {p : ℤ × ℤ | 1 ≤ p.2 ∧ |p.1| ≤ (M : ℤ) * p.2 ∧ p.2 ≤ (Y : ℤ)}.Finite := by
  let B : ℤ := (M : ℤ) * (Y : ℤ)
  let box : Finset (ℤ × ℤ) := Finset.Icc (-B) B ×ˢ Finset.Icc 1 (Y : ℤ)
  refine box.finite_toSet.subset ?_
  rintro ⟨x, y⟩ ⟨hy1, hx, hyY⟩
  have hB : |x| ≤ B := hx.trans (mul_le_mul_of_nonneg_left hyY (Int.natCast_nonneg M))
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  exact ⟨abs_le.mp hB, hy1, hyY⟩

private lemma exists_infinite_fiber_finset {α β : Type*} (T : Set α) (hT : T.Infinite)
    (s : Finset β) (f : α → β) (hf : ∀ x ∈ T, f x ∈ s) :
    ∃ b ∈ s, {x ∈ T | f x = b}.Infinite := by
  by_contra hno
  push Not at hno
  have hfin : ∀ b ∈ s, {x ∈ T | f x = b}.Finite := hno
  have hcov : T ⊆ ⋃ b ∈ s, {x ∈ T | f x = b} := fun x hx =>
    Set.mem_biUnion (hf x hx) ⟨hx, rfl⟩
  exact hT ((s.finite_toSet.biUnion hfin).subset hcov)

private lemma nat_eq_prod_factorization_of_subset {n : ℕ} (hn : n ≠ 0) {S' : Finset ℕ}
    (hS' : ∀ q : ℕ, q.Prime → q ∣ n → q ∈ S') :
    n = ∏ ℓ ∈ S', ℓ ^ (n.factorization ℓ) := by
  have hsub : n.factorization.support ⊆ S' := by
    intro q hq
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hq
    exact hS' q hq.1 hq.2.1
  have hprod : (∏ ℓ ∈ n.factorization.support, ℓ ^ (n.factorization ℓ)) = n :=
    Nat.prod_factorization_pow_eq_self hn
  calc n = ∏ ℓ ∈ n.factorization.support, ℓ ^ (n.factorization ℓ) := hprod.symm
    _ = ∏ ℓ ∈ S', ℓ ^ (n.factorization ℓ) :=
        Finset.prod_subset hsub fun ℓ _ hnot => by
          rw [Finsupp.notMem_support_iff.mp hnot, pow_zero]

private lemma not_dvd_y_of_prime_dvd_thueEval_monic {F : Polynomial ℤ} (hF_monic : F.Monic)
    {ℓ : ℕ} (hℓ : ℓ.Prime) {x y : ℤ} (hcop : IsCoprime x y)
    (hdvd : (ℓ : ℤ) ∣ thueEval F x y) : ¬ ((ℓ : ℤ) ∣ y) := by
  intro hy
  let tail : ℤ := ∑ i ∈ Finset.range F.natDegree,
    F.coeff i * x ^ i * y ^ (F.natDegree - i)
  have hsplit : thueEval F x y = tail + x ^ F.natDegree := by
    dsimp [thueEval, tail]
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    have hlead : F.coeff F.natDegree = 1 := hF_monic.leadingCoeff
    rw [hlead, one_mul]
  have htail_dvd : (ℓ : ℤ) ∣ tail := by
    refine Finset.dvd_sum fun i hi => ?_
    have hi_lt : i < F.natDegree := Finset.mem_range.mp hi
    have hy_pow : y ∣ y ^ (F.natDegree - i) := dvd_pow_self y (by omega)
    exact dvd_mul_of_dvd_right (hy.trans hy_pow) _
  have hx_pow : (ℓ : ℤ) ∣ x ^ F.natDegree := by
    have hsub := dvd_sub hdvd htail_dvd
    simpa [hsplit] using hsub
  have hℓ_int : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
  have hx_dvd : (ℓ : ℤ) ∣ x := hℓ_int.dvd_of_dvd_pow hx_pow
  rcases hcop with ⟨a, b, hab⟩
  have h1 : (ℓ : ℤ) ∣ 1 := by
    rw [← hab]
    exact dvd_add (dvd_mul_of_dvd_right hx_dvd a) (dvd_mul_of_dvd_right hy b)
  have hle : (ℓ : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one h1
  have h2 : (2 : ℤ) ≤ (ℓ : ℤ) := by exact_mod_cast hℓ.two_le
  omega

private lemma abs_thueEval_le_of_wedge (F : Polynomial ℤ) {M : ℕ} (hM : 1 ≤ M)
    {x y : ℤ} (hy : 1 ≤ y) (hx : |x| ≤ (M : ℤ) * y) :
    |((thueEval F x y : ℤ) : ℝ)| ≤
      ((∑ i ∈ Finset.range (F.natDegree + 1), |(F.coeff i : ℝ)|) * (M : ℝ) ^ F.natDegree + 1) *
        (y : ℝ) ^ F.natDegree := by
  let S : ℝ := ∑ i ∈ Finset.range (F.natDegree + 1), |(F.coeff i : ℝ)|
  have hy_nonneg : (0 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ y)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hx_le : |(x : ℝ)| ≤ (M : ℝ) * (y : ℝ) := by exact_mod_cast hx
  have hy_abs : |(y : ℝ)| ≤ (M : ℝ) * (y : ℝ) := by
    rw [abs_of_nonneg hy_nonneg]
    exact le_mul_of_one_le_left hy_nonneg hM1
  have habs_le : |((thueEval F x y : ℤ) : ℝ)| ≤ S * ((M : ℝ) * (y : ℝ)) ^ F.natDegree := by
    dsimp [thueEval]
    push_cast
    calc |∑ i ∈ Finset.range (F.natDegree + 1),
            (F.coeff i : ℝ) * (x : ℝ) ^ i * (y : ℝ) ^ (F.natDegree - i)|
        ≤ ∑ i ∈ Finset.range (F.natDegree + 1),
            |(F.coeff i : ℝ) * (x : ℝ) ^ i * (y : ℝ) ^ (F.natDegree - i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (F.natDegree + 1),
            |(F.coeff i : ℝ)| * ((M : ℝ) * (y : ℝ)) ^ F.natDegree := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi_le : i ≤ F.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [abs_mul, abs_mul, abs_pow, abs_pow]
          have hpow : |(x : ℝ)| ^ i * |(y : ℝ)| ^ (F.natDegree - i) ≤
              ((M : ℝ) * (y : ℝ)) ^ F.natDegree := by
            calc |(x : ℝ)| ^ i * |(y : ℝ)| ^ (F.natDegree - i)
                ≤ ((M : ℝ) * (y : ℝ)) ^ i * ((M : ℝ) * (y : ℝ)) ^ (F.natDegree - i) :=
                  mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx_le i)
                    (pow_le_pow_left₀ (abs_nonneg _) hy_abs (F.natDegree - i))
                    (pow_nonneg (abs_nonneg _) _) (by positivity)
              _ = ((M : ℝ) * (y : ℝ)) ^ (i + (F.natDegree - i)) := (pow_add _ _ _).symm
              _ = ((M : ℝ) * (y : ℝ)) ^ F.natDegree := by rw [Nat.add_sub_cancel' hi_le]
          calc |(F.coeff i : ℝ)| * |(x : ℝ)| ^ i * |(y : ℝ)| ^ (F.natDegree - i)
              = |(F.coeff i : ℝ)| * (|(x : ℝ)| ^ i * |(y : ℝ)| ^ (F.natDegree - i)) := by ring
            _ ≤ |(F.coeff i : ℝ)| * ((M : ℝ) * (y : ℝ)) ^ F.natDegree :=
                mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
      _ = S * ((M : ℝ) * (y : ℝ)) ^ F.natDegree := by rw [← Finset.sum_mul]
  rw [mul_pow] at habs_le
  have h1 : S * ((M : ℝ) ^ F.natDegree * (y : ℝ) ^ F.natDegree) =
      (S * (M : ℝ) ^ F.natDegree) * (y : ℝ) ^ F.natDegree := by ring
  have h2 : (S * (M : ℝ) ^ F.natDegree) * (y : ℝ) ^ F.natDegree ≤
      (S * (M : ℝ) ^ F.natDegree + 1) * (y : ℝ) ^ F.natDegree :=
    mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hy_nonneg _)
  exact habs_le.trans (h1 ▸ h2)

private lemma exists_common_padic_roots_finset (F : Polynomial ℤ) (cFun : ℕ → ℕ)
    (hcSpec : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∀ T : Set (ℤ × ℤ × ℕ), T.Infinite →
      (∀ s ∈ T, ¬ ((ℓ : ℤ) ∣ s.2.1) ∧ (ℓ : ℤ) ^ (s.2.2 + cFun ℓ) ∣ thueEval F s.1 s.2.1) →
      ∃ θ : ℤ_[ℓ], Polynomial.aeval θ F = 0 ∧
        {s : ℤ × ℤ × ℕ | s ∈ T ∧ ‖(s.1 : ℤ_[ℓ]) - θ * (s.2.1 : ℤ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (-(s.2.2 : ℤ))}.Infinite)
    (kFun : ℕ → ℤ × ℤ → ℕ) (S₀ : Finset ℕ) :
    (∀ ℓ ∈ S₀, ℓ.Prime) →
    ∀ T : Set (ℤ × ℤ), T.Infinite →
      (∀ ℓ ∈ S₀, ∀ p ∈ T, ¬ ((ℓ : ℤ) ∣ p.2) ∧ (ℓ : ℤ) ^ (kFun ℓ p + cFun ℓ) ∣ thueEval F p.1 p.2) →
      ∃ T' ⊆ T, T'.Infinite ∧
        ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ∈ S₀ →
          ∃ θ : ℤ_[ℓ], Polynomial.aeval θ F = 0 ∧
            ∀ p ∈ T', ‖(p.1 : ℤ_[ℓ]) - θ * (p.2 : ℤ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (-(kFun ℓ p : ℤ)) := by
  classical
  induction S₀ using Finset.induction_on with
  | empty =>
    intro _ T hT _
    exact ⟨T, Set.Subset.rfl, hT, fun ℓ _ hmem => False.elim (Finset.notMem_empty ℓ hmem)⟩
  | @insert ℓ s hnot ih =>
    intro hprimes T hT hcond
    have hs_primes : ∀ q ∈ s, q.Prime := fun q hq => hprimes q (Finset.mem_insert_of_mem hq)
    have hs_cond : ∀ q ∈ s, ∀ p ∈ T,
        ¬ ((q : ℤ) ∣ p.2) ∧ (q : ℤ) ^ (kFun q p + cFun q) ∣ thueEval F p.1 p.2 :=
      fun q hq => hcond q (Finset.mem_insert_of_mem hq)
    obtain ⟨T₁, hT₁_sub, hT₁_inf, hT₁_roots⟩ := ih hs_primes T hT hs_cond
    have hInst : Fact ℓ.Prime := ⟨hprimes ℓ (Finset.mem_insert_self _ _)⟩
    let emb : ℤ × ℤ → ℤ × ℤ × ℕ := fun p => (p.1, p.2, kFun ℓ p)
    have hemb_inj : Function.Injective emb := by
      rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
      dsimp [emb] at h
      exact Prod.ext (congrArg (fun z : ℤ × ℤ × ℕ => z.1) h)
        (congrArg (fun z : ℤ × ℤ × ℕ => z.2.1) h)
    let T_emb : Set (ℤ × ℤ × ℕ) := emb '' T₁
    have hT_emb_inf : T_emb.Infinite := hT₁_inf.image hemb_inj.injOn
    have hT_emb_cond : ∀ u ∈ T_emb,
        ¬ ((ℓ : ℤ) ∣ u.2.1) ∧ (ℓ : ℤ) ^ (u.2.2 + cFun ℓ) ∣ thueEval F u.1 u.2.1 := by
      rintro _ ⟨p, hp, rfl⟩
      exact hcond ℓ (Finset.mem_insert_self _ _) p (hT₁_sub hp)
    obtain ⟨θ₀, hθ₀_root, hT_emb_sub_inf⟩ := hcSpec ℓ T_emb hT_emb_inf hT_emb_cond
    let T₂ : Set (ℤ × ℤ) :=
      {p : ℤ × ℤ | p ∈ T₁ ∧ ‖(p.1 : ℤ_[ℓ]) - θ₀ * (p.2 : ℤ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (-(kFun ℓ p : ℤ))}
    have hT₂_sub_T₁ : T₂ ⊆ T₁ := fun _ hp => hp.1
    have hT₂_inf : T₂.Infinite := by
      intro hfin
      have hfin_im : (emb '' T₂).Finite := hfin.image emb
      have him : {u : ℤ × ℤ × ℕ | u ∈ T_emb ∧ ‖(u.1 : ℤ_[ℓ]) - θ₀ * (u.2.1 : ℤ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (-(u.2.2 : ℤ))} ⊆
          emb '' T₂ := by
        rintro u ⟨⟨p, hp, rfl⟩, hdist⟩
        exact ⟨p, ⟨hp, hdist⟩, rfl⟩
      exact hT_emb_sub_inf (hfin_im.subset him)
    refine ⟨T₂, hT₂_sub_T₁.trans hT₁_sub, hT₂_inf, ?_⟩
    intro q instQ hq
    rcases Finset.mem_insert.mp hq with rfl | hqs
    · have heq : instQ = hInst := Subsingleton.elim _ _
      subst heq
      exact ⟨θ₀, hθ₀_root, fun p hp => hp.2⟩
    · obtain ⟨θq, hθq_root, hθq_dist⟩ := hT₁_roots q hqs
      exact ⟨θq, hθq_root, fun p hp => hθq_dist p (hT₂_sub_T₁ hp)⟩

/- ## Section 2: Multi-Place Roth Contradiction Engine -/

private lemma abs_rothShift_coeff_le_direct {n : ℕ} {P : MvPolynomial (Fin n) ℤ}
    {r : Fin n → ℕ} {B : ℕ} {y : Fin n → ℝ} {M_arch : ℝ}
    (hdeg : ∀ h, P.degreeOf h ≤ r h)
    (hB : ∀ j, |P.coeff j| ≤ (B : ℤ) ^ (∑ h, r h))
    (hM1 : 1 ≤ M_arch) (hy : ∀ h, |y h| ≤ M_arch) (i : Fin n →₀ ℕ) :
    |(rothShift P y).coeff i| ≤ (4 * M_arch * (B : ℝ)) ^ (∑ h, r h) := by
  let R : ℕ := ∑ h : Fin n, r h
  rw [rothShift_coeff_eq_sum]
  have hterm : ∀ k ∈ P.support,
      |(∏ h : Fin n, ((Nat.choose (k h) (i h) : ℝ) * (y h) ^ (k h - i h))) * (P.coeff k : ℝ)| ≤
        (2 * M_arch * (B : ℝ)) ^ R := by
    intro k hk
    have hprod_le :
        |∏ h : Fin n, ((Nat.choose (k h) (i h) : ℝ) * (y h) ^ (k h - i h))| ≤
          (2 * M_arch) ^ R := by
      rw [Finset.abs_prod]
      calc ∏ h : Fin n, |(Nat.choose (k h) (i h) : ℝ) * (y h) ^ (k h - i h)|
          ≤ ∏ h : Fin n, ((2 : ℝ) ^ (r h) * M_arch ^ (r h)) := by
            refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun h _ => ?_
            have hk_le : k h ≤ r h := le_trans (MvPolynomial.monomial_le_degreeOf h hk) (hdeg h)
            have hc : (Nat.choose (k h) (i h) : ℝ) ≤ (2 : ℝ) ^ (r h) := by
              exact_mod_cast (Nat.choose_le_two_pow _ _).trans
                (Nat.pow_le_pow_right (by omega) hk_le)
            have hy_pow : |y h| ^ (k h - i h) ≤ M_arch ^ (r h) :=
              (pow_le_pow_left₀ (abs_nonneg _) (hy h) _).trans
                (pow_le_pow_right₀ hM1 (le_trans (Nat.sub_le _ _) hk_le))
            rw [abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
            exact mul_le_mul hc hy_pow (by positivity) (by positivity)
        _ = ∏ h : Fin n, (2 * M_arch) ^ (r h) := by
            refine Finset.prod_congr rfl fun h _ => ?_
            rw [mul_pow]
        _ = (2 * M_arch) ^ R := Finset.prod_pow_eq_pow_sum Finset.univ r (2 * M_arch)
    have hP : |(P.coeff k : ℝ)| ≤ (B : ℝ) ^ R := by exact_mod_cast hB k
    rw [abs_mul]
    calc |∏ h : Fin n, ((Nat.choose (k h) (i h) : ℝ) * (y h) ^ (k h - i h))| * |(P.coeff k : ℝ)|
        ≤ (2 * M_arch) ^ R * (B : ℝ) ^ R :=
          mul_le_mul hprod_le hP (abs_nonneg _) (by positivity)
      _ = (2 * M_arch * (B : ℝ)) ^ R := by rw [← mul_pow]
  have hcard : (P.support.card : ℝ) ≤ (2 : ℝ) ^ R := by
    exact_mod_cast support_card_le_two_pow_sum P r hdeg
  calc |∑ k ∈ P.support,
        (∏ h : Fin n, ((Nat.choose (k h) (i h) : ℝ) * (y h) ^ (k h - i h))) * (P.coeff k : ℝ)|
      ≤ ∑ k ∈ P.support,
          |(∏ h : Fin n, ((Nat.choose (k h) (i h) : ℝ) * (y h) ^ (k h - i h))) * (P.coeff k : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ P.support, (2 * M_arch * (B : ℝ)) ^ R := Finset.sum_le_sum hterm
    _ = (P.support.card : ℝ) * (2 * M_arch * (B : ℝ)) ^ R := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ R * (2 * M_arch * (B : ℝ)) ^ R :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (4 * M_arch * (B : ℝ)) ^ R := by
        rw [← mul_pow]
        congr 1
        ring

private lemma abs_rothShift_coeff_le_near_alpha {m : ℕ} {P : MvPolynomial (Fin (m + 2)) ℤ}
    {r q : Fin (m + 2) → ℕ} {B : ℕ} {y : Fin (m + 2) → ℝ} {α Mα t θ_inf : ℝ}
    (hr_pos : ∀ h, 1 ≤ r h) (hq0_ge2 : 2 ≤ q 0) (hq_pos : ∀ h, 1 ≤ q h)
    (hqq_lo : ∀ h, (q 0 : ℝ) ^ (r 0) ≤ (q h : ℝ) ^ (r h))
    (hθ_nn : 0 ≤ θ_inf) (hMα : 1 ≤ Mα) (hα : |α| ≤ Mα)
    (happrox : ∀ h, |y h - α| ≤ (q h : ℝ) ^ (-θ_inf))
    (hdeg : ∀ h, P.degreeOf h ≤ r h)
    (hB : ∀ j, |P.coeff j| ≤ (B : ℤ) ^ (∑ h, r h))
    (hidx : RothIndexGE P (fun _ => α) r t)
    {i : Fin (m + 2) →₀ ℕ} (hi : (∑ h, (i h : ℝ) / (r h : ℝ)) < 1) :
    |(rothShift P y).coeff i| ≤
      (16 * Mα * (B : ℝ)) ^ (∑ h, r h) * (q 0 : ℝ) ^ (-θ_inf * (t - 1) * (r 0 : ℝ)) := by
  let R : ℕ := ∑ h : Fin (m + 2), r h
  let x : Fin (m + 2) → ℝ := fun _ => α
  have hr0_pos : (0 : ℝ) < (r 0 : ℝ) := Nat.cast_pos.mpr (hr_pos 0)
  have hq0_pos : (0 : ℝ) < (q 0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq0_gt1 : (1 : ℝ) < (q 0 : ℝ) := by exact_mod_cast (by omega : 1 < q 0)
  have hcard_shift : ((rothShift P x).support.card : ℝ) ≤ (2 : ℝ) ^ R := by
    have hdeg_shift : ∀ h : Fin (m + 2), (rothShift P x).degreeOf h ≤ r h :=
      fun h => (degreeOf_rothShift_le P x h).trans (hdeg h)
    exact_mod_cast support_card_le_two_pow_sum (rothShift P x) r hdeg_shift
  have hterm_bd : ∀ j ∈ (rothShift P x).support,
      |(∏ h : Fin (m + 2), ((Nat.choose (j h) (i h) : ℝ) * (y h - x h) ^ (j h - i h))) *
          (rothShift P x).coeff j| ≤
        (8 * Mα * (B : ℝ)) ^ R * (q 0 : ℝ) ^ (-θ_inf * (t - 1) * (r 0 : ℝ)) := by
    intro j hj
    by_cases hij : ∀ h : Fin (m + 2), i h ≤ j h
    · have hji_sum : t ≤ ∑ h : Fin (m + 2), (j h : ℝ) / (r h : ℝ) := by
        by_contra hlt
        push Not at hlt
        exact (MvPolynomial.mem_support_iff.mp hj) (hidx j hlt)
      have hdiff_sum :
          t - 1 ≤ ∑ h : Fin (m + 2), ((j h - i h : ℕ) : ℝ) / (r h : ℝ) := by
        have hsub :
            (∑ h : Fin (m + 2), ((j h - i h : ℕ) : ℝ) / (r h : ℝ)) =
              (∑ h : Fin (m + 2), (j h : ℝ) / (r h : ℝ)) -
                (∑ h : Fin (m + 2), (i h : ℝ) / (r h : ℝ)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Nat.cast_sub (hij h), sub_div]
        linarith
      have hch_prod : (∏ h : Fin (m + 2), (Nat.choose (j h) (i h) : ℝ)) ≤ (2 : ℝ) ^ R := by
        calc (∏ h : Fin (m + 2), (Nat.choose (j h) (i h) : ℝ))
            ≤ ∏ h : Fin (m + 2), (2 : ℝ) ^ (r h) := by
              refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun h _ => ?_
              have hj_le : j h ≤ r h :=
                le_trans (MvPolynomial.monomial_le_degreeOf h hj)
                  ((degreeOf_rothShift_le P x h).trans (hdeg h))
              exact_mod_cast (Nat.choose_le_two_pow _ _).trans
                (Nat.pow_le_pow_right (by omega) hj_le)
          _ = (2 : ℝ) ^ R := Finset.prod_pow_eq_pow_sum Finset.univ r 2
      have hpow_fac : ∀ h : Fin (m + 2),
          |y h - x h| ^ (j h - i h) ≤
            (q 0 : ℝ) ^ (-θ_inf * (r 0 : ℝ) * (((j h - i h : ℕ) : ℝ) / (r h : ℝ))) := by
        intro h
        have hqh_pos : (0 : ℝ) < (q h : ℝ) := Nat.cast_pos.mpr (hq_pos h)
        have hrh_pos : (0 : ℝ) < (r h : ℝ) := Nat.cast_pos.mpr (hr_pos h)
        have h1 : |y h - x h| ^ (j h - i h) ≤ ((q h : ℝ) ^ (-θ_inf)) ^ (j h - i h) :=
          pow_le_pow_left₀ (abs_nonneg _) (happrox h) _
        have hexp_h : ((q h : ℝ) ^ (-θ_inf)) ^ (j h - i h) =
            ((q h : ℝ) ^ (r h)) ^ (-θ_inf * (((j h - i h : ℕ) : ℝ) / (r h : ℝ))) := by
          rw [← Real.rpow_natCast ((q h : ℝ) ^ (-θ_inf)), ← Real.rpow_mul hqh_pos.le,
            ← Real.rpow_natCast (q h : ℝ) (r h), ← Real.rpow_mul hqh_pos.le]
          congr 1
          field_simp [hrh_pos.ne']
        have hexp_0 : ((q 0 : ℝ) ^ (r 0)) ^ (-θ_inf * (((j h - i h : ℕ) : ℝ) / (r h : ℝ))) =
            (q 0 : ℝ) ^ (-θ_inf * (r 0 : ℝ) * (((j h - i h : ℕ) : ℝ) / (r h : ℝ))) := by
          rw [← Real.rpow_natCast (q 0 : ℝ) (r 0), ← Real.rpow_mul hq0_pos.le]
          ring_nf
        have hle_base : ((q h : ℝ) ^ (r h)) ^ (-θ_inf * (((j h - i h : ℕ) : ℝ) / (r h : ℝ))) ≤
            ((q 0 : ℝ) ^ (r 0)) ^ (-θ_inf * (((j h - i h : ℕ) : ℝ) / (r h : ℝ))) :=
          Real.rpow_le_rpow_of_nonpos (pow_pos hq0_pos _) (hqq_lo h)
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ_nn) (by positivity))
        exact h1.trans (hexp_h.symm ▸ hle_base.trans_eq hexp_0)
      have herr_prod :
          (∏ h : Fin (m + 2), |y h - x h| ^ (j h - i h)) ≤
            (q 0 : ℝ) ^ (-θ_inf * (t - 1) * (r 0 : ℝ)) := by
        calc (∏ h : Fin (m + 2), |y h - x h| ^ (j h - i h))
            ≤ ∏ h : Fin (m + 2),
                (q 0 : ℝ) ^ (-θ_inf * (r 0 : ℝ) * (((j h - i h : ℕ) : ℝ) / (r h : ℝ))) :=
              Finset.prod_le_prod₀ (fun _ _ => by positivity) fun h _ => hpow_fac h
          _ = (q 0 : ℝ) ^ (∑ h : Fin (m + 2),
                -θ_inf * (r 0 : ℝ) * (((j h - i h : ℕ) : ℝ) / (r h : ℝ))) :=
              prod_rpow_eq_rpow_sum hq0_pos _
          _ = (q 0 : ℝ) ^ (-θ_inf * (r 0 : ℝ) *
                ∑ h : Fin (m + 2), ((j h - i h : ℕ) : ℝ) / (r h : ℝ)) := by
              rw [← Finset.mul_sum]
          _ ≤ (q 0 : ℝ) ^ (-θ_inf * (t - 1) * (r 0 : ℝ)) := by
              refine Real.rpow_le_rpow_of_exponent_le hq0_gt1.le ?_
              have hmul := mul_le_mul_of_nonneg_left hdiff_sum (mul_nonneg hθ_nn hr0_pos.le)
              linarith
      have hshift_coeff : |(rothShift P x).coeff j| ≤ (4 * Mα * (B : ℝ)) ^ R :=
        abs_rothShift_diag_coeff_le hdeg hB hMα hα j
      have hprod_split :
          |∏ h : Fin (m + 2), ((Nat.choose (j h) (i h) : ℝ) * (y h - x h) ^ (j h - i h))| =
            (∏ h : Fin (m + 2), (Nat.choose (j h) (i h) : ℝ)) *
              ∏ h : Fin (m + 2), |y h - x h| ^ (j h - i h) := by
        rw [Finset.abs_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun h _ => ?_
        rw [abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
      rw [abs_mul, hprod_split]
      calc (∏ h : Fin (m + 2), (Nat.choose (j h) (i h) : ℝ)) *
            (∏ h : Fin (m + 2), |y h - x h| ^ (j h - i h)) * |(rothShift P x).coeff j|
          = ((∏ h : Fin (m + 2), (Nat.choose (j h) (i h) : ℝ)) * |(rothShift P x).coeff j|) *
              (∏ h : Fin (m + 2), |y h - x h| ^ (j h - i h)) := by ring
        _ ≤ ((2 : ℝ) ^ R * (4 * Mα * (B : ℝ)) ^ R) *
              (q 0 : ℝ) ^ (-θ_inf * (t - 1) * (r 0 : ℝ)) :=
            mul_le_mul (mul_le_mul hch_prod hshift_coeff (by positivity) (by positivity))
              herr_prod (by positivity) (by positivity)
        _ = (8 * Mα * (B : ℝ)) ^ R * (q 0 : ℝ) ^ (-θ_inf * (t - 1) * (r 0 : ℝ)) := by
            rw [← mul_pow]
            congr 2
            ring
    · push Not at hij
      obtain ⟨h₀, hh₀⟩ := hij
      have hch0 : (Nat.choose (j h₀) (i h₀) : ℝ) = 0 := by
        rw [Nat.choose_eq_zero_of_lt hh₀, Nat.cast_zero]
      have hprod0 :
          (∏ h : Fin (m + 2), ((Nat.choose (j h) (i h) : ℝ) * (y h - x h) ^ (j h - i h))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ h₀) (by simp [hch0])
      rw [hprod0, zero_mul, abs_zero]
      positivity
  rw [rothShift_coeff_shift_eq (m + 2) P x y i]
  calc |∑ j ∈ (rothShift P x).support,
        (∏ h : Fin (m + 2), ((Nat.choose (j h) (i h) : ℝ) * (y h - x h) ^ (j h - i h))) *
          (rothShift P x).coeff j|
      ≤ ∑ j ∈ (rothShift P x).support,
          |(∏ h : Fin (m + 2), ((Nat.choose (j h) (i h) : ℝ) * (y h - x h) ^ (j h - i h))) *
            (rothShift P x).coeff j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ (rothShift P x).support,
          (8 * Mα * (B : ℝ)) ^ R * (q 0 : ℝ) ^ (-θ_inf * (t - 1) * (r 0 : ℝ)) :=
        Finset.sum_le_sum hterm_bd
    _ = ((rothShift P x).support.card : ℝ) *
          ((8 * Mα * (B : ℝ)) ^ R * (q 0 : ℝ) ^ (-θ_inf * (t - 1) * (r 0 : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ R *
          ((8 * Mα * (B : ℝ)) ^ R * (q 0 : ℝ) ^ (-θ_inf * (t - 1) * (r 0 : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard_shift (by positivity)
    _ = (16 * Mα * (B : ℝ)) ^ R * (q 0 : ℝ) ^ (-θ_inf * (t - 1) * (r 0 : ℝ)) := by
        rw [← mul_assoc, ← mul_pow]
        congr 2
        ring

private lemma exists_infinite_y_gt {M : ℕ} {T : Set (ℤ × ℤ)} (hT_inf : T.Infinite)
    (hT_wedge : ∀ p ∈ T, 1 ≤ p.2 ∧ |p.1| ≤ (M : ℤ) * p.2) (Y₀ : ℕ) :
    ∃ p ∈ T, (Y₀ : ℤ) < p.2 := by
  by_contra hno
  push Not at hno
  exact hT_inf ((finite_wedge_le_y M Y₀).subset fun p hp =>
    ⟨(hT_wedge p hp).1, (hT_wedge p hp).2, hno p hp⟩)

private lemma exists_rapid_chain_in_set {M : ℕ} {T : Set (ℤ × ℤ)} (hT_inf : T.Infinite)
    (hT_wedge : ∀ p ∈ T, 1 ≤ p.2 ∧ |p.1| ≤ (M : ℤ) * p.2) (Q₀ K₁ n : ℕ) :
    ∃ (p : Fin (n + 1) → ℤ) (q : Fin (n + 1) → ℕ),
      Q₀ < q 0 ∧
      (∀ h : Fin n, q h.castSucc ^ K₁ < q h.succ) ∧
      (∀ h, (p h, (q h : ℤ)) ∈ T) := by
  induction n with
  | zero =>
    obtain ⟨⟨x₀, y₀⟩, hmem, hy_gt⟩ := exists_infinite_y_gt hT_inf hT_wedge Q₀
    have hy0 : 0 ≤ y₀ := by linarith [(hT_wedge (x₀, y₀) hmem).1]
    have hq_eq : (y₀.toNat : ℤ) = y₀ := Int.toNat_of_nonneg hy0
    refine ⟨fun _ => x₀, fun _ => y₀.toNat, ?_, fun h => Fin.elim0 h, ?_⟩
    · exact_mod_cast (by rw [hq_eq]; exact hy_gt : (Q₀ : ℤ) < (y₀.toNat : ℤ))
    · intro _
      rw [hq_eq]
      exact hmem
  | succ k ih =>
    obtain ⟨p, q, hq0, hstep, hmem⟩ := ih
    obtain ⟨⟨x_last, y_last⟩, hlast_mem, hy_last_gt⟩ :=
      exists_infinite_y_gt hT_inf hT_wedge (q (Fin.last k) ^ K₁)
    have hy_last0 : 0 ≤ y_last := by linarith [(hT_wedge (x_last, y_last) hlast_mem).1]
    have hq_last_eq : (y_last.toNat : ℤ) = y_last := Int.toNat_of_nonneg hy_last0
    refine ⟨Fin.snoc p x_last, Fin.snoc q y_last.toNat, ?_, ?_, ?_⟩
    · have h0 : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
      rw [h0, Fin.snoc_castSucc]
      exact hq0
    · intro h
      refine Fin.lastCases ?_ (fun j => ?_) h
      · have hcast : (Fin.last k).castSucc = Fin.castSucc (Fin.last k) := rfl
        have hsucc : (Fin.last k).succ = Fin.last (k + 1) := Fin.ext (by simp)
        rw [hcast, Fin.snoc_castSucc, hsucc, Fin.snoc_last]
        exact_mod_cast (by rw [hq_last_eq]; exact hy_last_gt : ((q (Fin.last k) ^ K₁ : ℕ) : ℤ) < (y_last.toNat : ℤ))
      · have hsucc : j.castSucc.succ = j.succ.castSucc := Fin.ext (by simp)
        rw [Fin.snoc_castSucc, hsucc, Fin.snoc_castSucc]
        exact hstep j
    · intro h
      refine Fin.lastCases ?_ (fun j => ?_) h
      · simp only [Fin.snoc_last]
        rw [hq_last_eq]
        exact hlast_mem
      · simpa using hmem j

private theorem multi_place_roth_contradiction_aux
    (hSlab : RothSlabIndexRootFree) (F : Polynomial ℤ)
    (hF_monic : F.Monic) (hF_irr : Irreducible (F.map (Int.castRingHom ℚ)))
    (M : ℕ) (S₀ : Finset ℕ) (hS₀_prime : ∀ ℓ ∈ S₀, ℓ.Prime)
    (T₃ : Set (ℤ × ℤ)) (hT₃_inf : T₃.Infinite)
    (hT₃_basic : ∀ p ∈ T₃, IsCoprime p.1 p.2 ∧ 1 ≤ p.2 ∧ |p.1| ≤ (M : ℤ) * p.2)
    (kFun : ℕ → ℤ × ℤ → ℕ)
    (hPadic : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ∈ S₀ →
      ∃ θ : ℤ_[ℓ], Polynomial.aeval θ F = 0 ∧
        ∀ p ∈ T₃, ‖(p.1 : ℤ_[ℓ]) - θ * (p.2 : ℤ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (-(kFun ℓ p : ℤ)))
    (θ_inf : ℝ) (θ_p : ℕ → ℝ) (hθ_p_nn : ∀ ℓ ∈ S₀, 0 ≤ θ_p ℓ)
    (hθ_sum : (26 / 10 : ℝ) ≤ θ_inf + ∑ ℓ ∈ S₀, θ_p ℓ)
    (hPadic_exp : ∀ ℓ ∈ S₀, ∀ p ∈ T₃, θ_p ℓ * Real.log (p.2 : ℝ) ≤ (kFun ℓ p : ℝ) * Real.log (ℓ : ℝ))
    (M_arch : ℝ) (hM_arch : 1 ≤ M_arch)
    (hArchCoeff : ∀ (m : ℕ) (P : MvPolynomial (Fin (m + 2)) ℤ) (r : Fin (m + 2) → ℕ)
      (p : Fin (m + 2) → ℤ) (q : Fin (m + 2) → ℕ) (B : ℕ) (t : ℝ),
      (∀ h, 1 ≤ r h) → 2 ≤ q 0 → (∀ h, 1 ≤ q h) →
      (∀ h, (q 0 : ℝ) ^ (r 0) ≤ (q h : ℝ) ^ (r h)) →
      (∀ h, (p h, (q h : ℤ)) ∈ T₃) →
      (∀ h, P.degreeOf h ≤ r h) →
      (∀ j, |P.coeff j| ≤ (B : ℤ) ^ (∑ h, r h)) →
      (∀ α : ℝ, Polynomial.aeval α F = 0 → RothIndexGE P (fun _ => α) r t) →
      ∀ i : Fin (m + 2) →₀ ℕ, (∑ h, (i h : ℝ) / (r h : ℝ)) < 1 →
        |(rothShift P (fun h => (p h : ℝ) / (q h : ℝ))).coeff i| ≤
          (16 * M_arch * (B : ℝ)) ^ (∑ h, r h) * (q 0 : ℝ) ^ (-θ_inf * (t - 1) * (r 0 : ℝ))) :
    False := by
  obtain ⟨B, hB1, haux⟩ := hSlab F hF_monic hF_irr
  let ε : ℝ := 1 / 100
  have hε0 : 0 < ε := by dsimp [ε]; norm_num
  have hε1 : ε < 1 := by dsimp [ε]; norm_num
  let m : ℕ := max 20 (Nat.ceil (16 * Real.log (8 * (F.natDegree : ℝ)) / ε ^ 2))
  have hm20 : 20 ≤ m := le_max_left _ _
  have hm_log : 16 * Real.log (8 * (F.natDegree : ℝ)) ≤ ε ^ 2 * ((m + 2 : ℕ) : ℝ) := by
    have h1 : 16 * Real.log (8 * (F.natDegree : ℝ)) / ε ^ 2 ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    have h2 : 16 * Real.log (8 * (F.natDegree : ℝ)) ≤ ε ^ 2 * (m : ℝ) := by
      have := (div_le_iff₀ (sq_pos_of_pos hε0)).mp h1
      linarith
    have h3 : (m : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right m 2
    nlinarith [sq_nonneg ε]
  let t : ℝ := ((m + 2 : ℕ) : ℝ) / 2 * (1 - ε)
  have ht_ge : (1089 / 100 : ℝ) ≤ t := by
    have hmR : (20 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm20
    dsimp [t, ε]
    push_cast
    linarith
  have ht_sub_pos : 0 < t - 1 := by linarith
  let Θ : ℝ := θ_inf + ∑ ℓ ∈ S₀, θ_p ℓ
  let Δ : ℝ := Θ * (t - 1) - ((m : ℝ) + 3)
  have hΔ_gt1 : 1 < Δ := by
    have h1 : (26 / 10 : ℝ) * (t - 1) ≤ Θ * (t - 1) :=
      mul_le_mul_of_nonneg_right hθ_sum ht_sub_pos.le
    have hmR : (20 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm20
    have h2 : (m : ℝ) + 4 < (26 / 10 : ℝ) * (t - 1) := by
      dsimp [t, ε]
      push_cast
      linarith
    dsimp [Δ]
    linarith
  have hΔ_pos : 0 < Δ := by linarith
  obtain ⟨ω, C, hω0, hω1, hroth⟩ := roth_lemma_m_var m 1 (by norm_num) le_rfl
  let P_S₀ : ℝ := ∏ ℓ ∈ S₀, (ℓ : ℝ)
  have hP_S₀_ge1 : 1 ≤ P_S₀ := by
    have hnat : 1 ≤ ∏ ℓ ∈ S₀, ℓ :=
      Finset.one_le_prod fun ℓ hℓ => (hS₀_prime ℓ hℓ).one_lt.le
    have hcast : (1 : ℝ) ≤ ((∏ ℓ ∈ S₀, ℓ : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [P_S₀, Nat.cast_prod] using hcast
  have hP_S₀_pos : 0 < P_S₀ := by linarith
  let C_base : ℝ := (16 * M_arch * (B : ℝ)) ^ (m + 2) * P_S₀
  have hC_base_pos : 0 < C_base := by
    have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB1
    exact mul_pos (pow_pos (by nlinarith) _) hP_S₀_pos
  let C₀ : ℝ := max 1 (max C ((B : ℝ) ^ (m + 2)))
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let K₁ : ℕ := Nat.ceil (2 / ω) + 1
  let Q₀ : ℕ := max 2 (max (Nat.ceil (C₀ ^ (1 / ω)) + 1) (Nat.ceil (C_base ^ (1 / Δ)) + 1))
  obtain ⟨p, q, hq0_gt, hq_step, hpq_mem⟩ :=
    exists_rapid_chain_in_set hT₃_inf (fun u hu => ⟨(hT₃_basic u hu).2.1, (hT₃_basic u hu).2.2⟩) Q₀ K₁ (m + 1)
  have hq_mono : ∀ i j : Fin (m + 2), i ≤ j → q i ≤ q j := by
    have haux_mono : ∀ s : ℕ, ∀ hs : s < m + 2, ∀ i : Fin (m + 2), i.val ≤ s → q i ≤ q ⟨s, hs⟩ := by
      intro s
      induction s with
      | zero =>
        intro hs i hi
        have hi0 : i = ⟨0, hs⟩ := Fin.ext (Nat.le_zero.mp hi)
        subst hi0
        exact le_rfl
      | succ s ih =>
        intro hs i hi
        rcases eq_or_lt_of_le hi with heq | hlt
        · have his : i = ⟨s + 1, hs⟩ := Fin.ext heq
          subst his
          exact le_rfl
        · have hs' : s < m + 1 := by omega
          have h1 := ih (Nat.lt_succ_of_lt hs') i (Nat.lt_succ_iff.mp hlt)
          have hstep_s := hq_step ⟨s, hs'⟩
          have hcast : (⟨s, hs'⟩ : Fin (m + 1)).castSucc = ⟨s, Nat.lt_succ_of_lt hs'⟩ := rfl
          have hsucc : (⟨s, hs'⟩ : Fin (m + 1)).succ = ⟨s + 1, hs⟩ := rfl
          rw [hcast, hsucc] at hstep_s
          have hpow : q ⟨s, Nat.lt_succ_of_lt hs'⟩ ≤ q ⟨s, Nat.lt_succ_of_lt hs'⟩ ^ K₁ :=
            Nat.le_self_pow (by omega : K₁ ≠ 0) _
          omega
    intro i j hij
    exact haux_mono j.val j.isLt i hij
  have hq0_ge2 : 2 ≤ q 0 := by
    have h1 : 2 ≤ Q₀ := le_max_left _ _
    omega
  have hq_ge2 : ∀ h : Fin (m + 2), 2 ≤ q h := fun h => by
    have := hq_mono 0 h (Fin.zero_le h)
    omega
  have hq_pos : ∀ h : Fin (m + 2), 1 ≤ q h := fun h => by have := hq_ge2 h; omega
  have hcop : ∀ h : Fin (m + 2), IsCoprime (p h) (q h : ℤ) := fun h =>
    (hT₃_basic (p h, (q h : ℤ)) (hpq_mem h)).1
  have hq0_C₀ : C₀ < (q 0 : ℝ) ^ ω := by
    have hnt : Nat.ceil (C₀ ^ (1 / ω)) < q 0 := by
      have h1 : Nat.ceil (C₀ ^ (1 / ω)) + 1 ≤ Q₀ := (le_max_left _ _).trans (le_max_right _ _)
      omega
    have hlt : C₀ ^ (1 / ω) < (q 0 : ℝ) := (Nat.le_ceil _).trans_lt (by exact_mod_cast hnt)
    have hrpow := Real.rpow_lt_rpow (by positivity) hlt hω0
    rwa [← Real.rpow_mul hC₀_pos.le, one_div_mul_cancel hω0.ne', Real.rpow_one] at hrpow
  have hq_C : ∀ h : Fin (m + 2), C ≤ (q h : ℝ) ^ ω := by
    intro h
    have hC_le : C ≤ C₀ := (le_max_left _ _).trans (le_max_right _ _)
    have hq0_le : (q 0 : ℝ) ≤ (q h : ℝ) := by exact_mod_cast hq_mono 0 h (Fin.zero_le h)
    have hrpow : (q 0 : ℝ) ^ ω ≤ (q h : ℝ) ^ ω :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hq0_le hω0.le
    exact (hC_le.trans hq0_C₀.le).trans hrpow
  have hq0_B : (B : ℝ) ^ (m + 2) ≤ (q 0 : ℝ) ^ ω :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hq0_C₀.le
  have hC_base_lt : C_base < (q 0 : ℝ) ^ Δ := by
    have hnt : Nat.ceil (C_base ^ (1 / Δ)) < q 0 := by
      have h1 : Nat.ceil (C_base ^ (1 / Δ)) + 1 ≤ Q₀ := (le_max_right _ _).trans (le_max_right _ _)
      omega
    have hlt : C_base ^ (1 / Δ) < (q 0 : ℝ) := (Nat.le_ceil _).trans_lt (by exact_mod_cast hnt)
    have hrpow := Real.rpow_lt_rpow (by positivity) hlt hΔ_pos
    rwa [← Real.rpow_mul hC_base_pos.le, one_div_mul_cancel hΔ_pos.ne', Real.rpow_one] at hrpow
  let Q_last : ℕ := q (Fin.last (m + 1))
  let P_tail : ℕ := ∏ h : Fin (m + 1), q h.succ
  let r₀ : ℕ := max 1 (max (Nat.log (q 0) Q_last + 1) (Nat.log (q 0) P_tail + 1))
  have hr₀_ge1 : 1 ≤ r₀ := le_max_left _ _
  let r : Fin (m + 2) → ℕ := fun h => if h = 0 then r₀ else Nat.log (q h) (q 0 ^ r₀) + 1
  have hr_zero : r 0 = r₀ := by simp [r]
  have hr_pos : ∀ h : Fin (m + 2), 1 ≤ r h := by
    intro h
    by_cases h0 : h = 0
    · subst h0; simpa [r] using hr₀_ge1
    · simp [r, h0]
  have hqq_lo_nat : ∀ h : Fin (m + 2), q 0 ^ r₀ ≤ q h ^ r h := by
    intro h
    by_cases h0 : h = 0
    · subst h0; simp [r]
    · simp only [r, h0, ↓reduceIte]
      exact (Nat.lt_pow_succ_log_self (by have := hq_ge2 h; omega : 1 < q h) (q 0 ^ r₀)).le
  have hqq_lo : ∀ h : Fin (m + 2), (q 0 : ℝ) ^ (r 0) ≤ (q h : ℝ) ^ (r h) := by
    intro h
    rw [hr_zero]
    exact_mod_cast hqq_lo_nat h
  have hQ_last_lt : Q_last < q 0 ^ r₀ := by
    have h1 : Q_last < q 0 ^ (Nat.log (q 0) Q_last + 1) :=
      Nat.lt_pow_succ_log_self (by omega : 1 < q 0) Q_last
    have h2 : Nat.log (q 0) Q_last + 1 ≤ r₀ := (le_max_left _ _).trans (le_max_right _ _)
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega : 0 < q 0) h2)
  have hprod_hi_nat : ∏ h : Fin (m + 2), q h ^ r h ≤ q 0 ^ ((m + 3) * r₀) := by
    rw [Fin.prod_univ_succ, hr_zero]
    have htail_fac : ∀ h : Fin (m + 1), q h.succ ^ r h.succ ≤ q 0 ^ r₀ * q h.succ := by
      intro h
      have hne : h.succ ≠ 0 := Fin.succ_ne_zero h
      have hr_eq : r h.succ = Nat.log (q h.succ) (q 0 ^ r₀) + 1 := by simp [r, hne]
      rw [hr_eq, pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self (q h.succ) (pow_ne_zero r₀ (by omega)))
    have htail_prod :
        ∏ h : Fin (m + 1), q h.succ ^ r h.succ ≤ (q 0 ^ r₀) ^ (m + 1) * P_tail := by
      calc ∏ h : Fin (m + 1), q h.succ ^ r h.succ
          ≤ ∏ h : Fin (m + 1), (q 0 ^ r₀ * q h.succ) :=
            Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun h _ => htail_fac h
        _ = (∏ _h : Fin (m + 1), q 0 ^ r₀) * (∏ h : Fin (m + 1), q h.succ) :=
            Finset.prod_mul_distrib
        _ = (q 0 ^ r₀) ^ (m + 1) * P_tail := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hP_tail_le : P_tail ≤ q 0 ^ r₀ := by
      have hlt := Nat.lt_pow_succ_log_self (by omega : 1 < q 0) P_tail
      have hexp : Nat.log (q 0) P_tail + 1 ≤ r₀ := (le_max_right _ _).trans (le_max_right _ _)
      exact hlt.le.trans (Nat.pow_le_pow_right (by omega : 0 < q 0) hexp)
    calc q 0 ^ r₀ * ∏ h : Fin (m + 1), q h.succ ^ r h.succ
        ≤ q 0 ^ r₀ * ((q 0 ^ r₀) ^ (m + 1) * q 0 ^ r₀) :=
          Nat.mul_le_mul_left _ (htail_prod.trans (Nat.mul_le_mul_left _ hP_tail_le))
      _ = (q 0 ^ r₀) ^ (m + 3) := by ring
      _ = q 0 ^ ((m + 3) * r₀) := by rw [← pow_mul, Nat.mul_comm]
  have hprod_hi : ∏ h : Fin (m + 2), (q h : ℝ) ^ (r h) ≤ (q 0 : ℝ) ^ ((m + 3) * r 0) := by
    rw [hr_zero]
    exact_mod_cast hprod_hi_nat
  have hr_ratio : ∀ h : Fin (m + 1), (r h.succ : ℝ) ≤ ω * (r h.castSucc : ℝ) := by
    intro h
    have hne : h.succ ≠ 0 := Fin.succ_ne_zero h
    let a_log : ℕ := Nat.log (q h.succ) (q 0 ^ r₀)
    have hr_succ : r h.succ = a_log + 1 := by simp [r, hne, a_log]
    have ha_pos : 1 ≤ a_log := by
      refine Nat.le_log_of_pow_le (by have := hq_ge2 h.succ; omega : 1 < q h.succ) ?_
      rw [pow_one]
      exact (hq_mono h.succ (Fin.last (m + 1)) (Fin.le_last _)).trans hQ_last_lt.le
    have hpow_le : q h.castSucc ^ (K₁ * a_log) ≤ q h.castSucc ^ (r h.castSucc) := by
      calc q h.castSucc ^ (K₁ * a_log) = (q h.castSucc ^ K₁) ^ a_log := pow_mul _ _ _
        _ ≤ q h.succ ^ a_log := Nat.pow_le_pow_left (hq_step h).le a_log
        _ ≤ q 0 ^ r₀ := Nat.pow_log_le_self (q h.succ) (pow_ne_zero r₀ (by omega))
        _ ≤ q h.castSucc ^ (r h.castSucc) := hqq_lo_nat h.castSucc
    have hKa_le : K₁ * a_log ≤ r h.castSucc :=
      (Nat.pow_le_pow_iff_right (by have := hq_ge2 h.castSucc; omega : 1 < q h.castSucc)).mp hpow_le
    have hr_le_2a : (r h.succ : ℝ) ≤ 2 * (a_log : ℝ) := by
      rw [hr_succ]
      exact_mod_cast (by omega : a_log + 1 ≤ 2 * a_log)
    have hK₁_real : 2 ≤ ω * (K₁ : ℝ) := by
      have hceil : 2 / ω ≤ (K₁ : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
      have hmul := mul_le_mul_of_nonneg_left hceil hω0.le
      rwa [mul_div_cancel₀ _ hω0.ne'] at hmul
    calc (r h.succ : ℝ) ≤ 2 * (a_log : ℝ) := hr_le_2a
      _ ≤ (ω * (K₁ : ℝ)) * (a_log : ℝ) := mul_le_mul_of_nonneg_right hK₁_real (Nat.cast_nonneg a_log)
      _ = ω * ((K₁ * a_log : ℕ) : ℝ) := by push_cast; ring
      _ ≤ ω * (r h.castSucc : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hKa_le) hω0.le
  have hr_le_r0 : ∀ h : Fin (m + 2), r h ≤ r 0 := by
    have haux_r : ∀ s : ℕ, ∀ hs : s < m + 2, r ⟨s, hs⟩ ≤ r 0 := by
      intro s
      induction s with
      | zero => intro hs; exact le_rfl
      | succ s ih =>
        intro hs
        have hs' : s < m + 1 := by omega
        have hih := ih (Nat.lt_succ_of_lt hs')
        have hstep := hr_ratio ⟨s, hs'⟩
        have hcast : (⟨s, hs'⟩ : Fin (m + 1)).castSucc = ⟨s, Nat.lt_succ_of_lt hs'⟩ := rfl
        have hsucc : (⟨s, hs'⟩ : Fin (m + 1)).succ = ⟨s + 1, hs⟩ := rfl
        rw [hcast, hsucc] at hstep
        have hle_real : (r ⟨s + 1, hs⟩ : ℝ) ≤ (r ⟨s, Nat.lt_succ_of_lt hs'⟩ : ℝ) :=
          hstep.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hω1)
        exact le_trans (by exact_mod_cast hle_real) hih
    intro h
    exact haux_r h.val h.isLt
  obtain ⟨P, hP_ne, hP_deg, hP_coeff, _, hP_arch, hP_padic⟩ :=
    haux ε hε0 hε1 (m + 2) hm_log r hr_pos
  have hP_coeff_roth : ∀ j, (|P.coeff j| : ℝ) ≤ (q 0 : ℝ) ^ (ω * (r 0 : ℝ)) := by
    intro j
    have hsum_le : ∑ h : Fin (m + 2), r h ≤ (m + 2) * r 0 := by
      calc ∑ h : Fin (m + 2), r h ≤ ∑ _h : Fin (m + 2), r 0 := Finset.sum_le_sum fun h _ => hr_le_r0 h
        _ = (m + 2) * r 0 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have h1 : (|P.coeff j| : ℝ) ≤ (B : ℝ) ^ (∑ h : Fin (m + 2), r h) := by exact_mod_cast hP_coeff j
    have h2 : (B : ℝ) ^ (∑ h : Fin (m + 2), r h) ≤ (B : ℝ) ^ ((m + 2) * r 0) :=
      pow_le_pow_right₀ (by exact_mod_cast hB1) hsum_le
    have h3 : (B : ℝ) ^ ((m + 2) * r 0) ≤ ((q 0 : ℝ) ^ ω) ^ (r 0) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) hq0_B (r 0)
    have h4 : ((q 0 : ℝ) ^ ω) ^ (r 0) = (q 0 : ℝ) ^ (ω * (r 0 : ℝ)) := by
      rw [← Real.rpow_natCast ((q 0 : ℝ) ^ ω) (r 0), ← Real.rpow_mul (by positivity)]
    exact h1.trans (h2.trans (h3.trans_eq h4))
  have hP_rat_idx : RothIndexGE P (fun h => (p h : ℝ) / (q h : ℝ)) r 1 := by
    intro i hi
    let y : Fin (m + 2) → ℝ := fun h => (p h : ℝ) / (q h : ℝ)
    let R : ℕ := ∑ h : Fin (m + 2), r h
    have hR_le : R ≤ (m + 2) * r 0 := by
      calc R = ∑ h : Fin (m + 2), r h := rfl
        _ ≤ ∑ _h : Fin (m + 2), r 0 := Finset.sum_le_sum fun h _ => hr_le_r0 h
        _ = (m + 2) * r 0 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hr0_ne : r 0 ≠ 0 := Nat.ne_of_gt (hr_pos 0)
    have hr0_pos : (0 : ℝ) < (r 0 : ℝ) := Nat.cast_pos.mpr (hr_pos 0)
    have hq0_pos : (0 : ℝ) < (q 0 : ℝ) := Nat.cast_pos.mpr (by omega)
    have hq0_gt1 : (1 : ℝ) < (q 0 : ℝ) := by exact_mod_cast (by omega : 1 < q 0)
    let L : ℝ := (r 0 : ℝ) * Real.log (q 0 : ℝ)
    have hL_pos : 0 < L := mul_pos hr0_pos (Real.log_pos hq0_gt1)
    have hlog_qh_lo : ∀ h : Fin (m + 2), L ≤ (r h : ℝ) * Real.log (q h : ℝ) := by
      intro h
      have h1 := Real.log_le_log (pow_pos hq0_pos _) (hqq_lo h)
      simpa [L, Real.log_pow] using h1
    obtain ⟨Z, hZ⟩ := rothShift_coeff_mul_den_eq_int (m + 2) P r p q hq_pos hP_deg i
    let E : ℕ → ℕ := fun ℓ => Nat.floor ((t - 1) * θ_p ℓ * L / Real.log (ℓ : ℝ))
    have hE_dvd : ∀ ℓ ∈ S₀, (ℓ : ℤ) ^ E ℓ ∣ Z := by
      intro ℓ hℓ_mem
      have hℓ_p : ℓ.Prime := hS₀_prime ℓ hℓ_mem
      have : Fact ℓ.Prime := ⟨hℓ_p⟩
      have hℓ_gt1 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ_p.one_lt
      have hlog_ℓ_pos : 0 < Real.log (ℓ : ℝ) := Real.log_pos hℓ_gt1
      obtain ⟨θ, hθ_root, hθ_dist⟩ := hPadic ℓ hℓ_mem
      have hcond_E : ∀ j : Fin (m + 2) →₀ ℕ, (∀ h, i h ≤ j h) → (∀ h, j h ≤ r h) →
          t ≤ ∑ h, (j h : ℝ) / (r h : ℝ) → E ℓ ≤ ∑ h, kFun ℓ (p h, (q h : ℤ)) * (j h - i h) := by
        intro j hij _ ht_le
        refine nat_floor_le_of_le_cast ?_
        rw [div_le_iff₀ hlog_ℓ_pos]
        have hdiff_sum :
            t - 1 ≤ ∑ h : Fin (m + 2), ((j h - i h : ℕ) : ℝ) / (r h : ℝ) := by
          have hsub :
              (∑ h : Fin (m + 2), ((j h - i h : ℕ) : ℝ) / (r h : ℝ)) =
                (∑ h : Fin (m + 2), (j h : ℝ) / (r h : ℝ)) -
                  (∑ h : Fin (m + 2), (i h : ℝ) / (r h : ℝ)) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [Nat.cast_sub (hij h), sub_div]
          linarith
        have hθ_ℓ_nn : 0 ≤ θ_p ℓ := hθ_p_nn ℓ hℓ_mem
        have hterm : ∀ h : Fin (m + 2),
            (((j h - i h : ℕ) : ℝ) / (r h : ℝ)) * (θ_p ℓ * L) ≤
              ((kFun ℓ (p h, (q h : ℤ)) * (j h - i h) : ℕ) : ℝ) * Real.log (ℓ : ℝ) := by
          intro h
          have hrh_pos : (0 : ℝ) < (r h : ℝ) := Nat.cast_pos.mpr (hr_pos h)
          have hdiff_nn : 0 ≤ ((j h - i h : ℕ) : ℝ) := Nat.cast_nonneg _
          have h1 : (((j h - i h : ℕ) : ℝ) / (r h : ℝ)) * (θ_p ℓ * L) ≤
              (((j h - i h : ℕ) : ℝ) / (r h : ℝ)) * (θ_p ℓ * ((r h : ℝ) * Real.log (q h : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hlog_qh_lo h) hθ_ℓ_nn)
              (div_nonneg hdiff_nn hrh_pos.le)
          have h2 : (((j h - i h : ℕ) : ℝ) / (r h : ℝ)) * (θ_p ℓ * ((r h : ℝ) * Real.log (q h : ℝ))) =
              ((j h - i h : ℕ) : ℝ) * (θ_p ℓ * Real.log (q h : ℝ)) := by
            field_simp [hrh_pos.ne']
          have h3 : ((j h - i h : ℕ) : ℝ) * (θ_p ℓ * Real.log (q h : ℝ)) ≤
              ((j h - i h : ℕ) : ℝ) * ((kFun ℓ (p h, (q h : ℤ)) : ℝ) * Real.log (ℓ : ℝ)) :=
            mul_le_mul_of_nonneg_left (hPadic_exp ℓ hℓ_mem (p h, (q h : ℤ)) (hpq_mem h)) hdiff_nn
          have h4 : ((j h - i h : ℕ) : ℝ) * ((kFun ℓ (p h, (q h : ℤ)) : ℝ) * Real.log (ℓ : ℝ)) =
              ((kFun ℓ (p h, (q h : ℤ)) * (j h - i h) : ℕ) : ℝ) * Real.log (ℓ : ℝ) := by
            push_cast
            ring
          exact h1.trans (h2 ▸ h3.trans_eq h4)
        have hsum_step : (t - 1) * θ_p ℓ * L ≤
            (∑ h : Fin (m + 2), ((j h - i h : ℕ) : ℝ) / (r h : ℝ)) * (θ_p ℓ * L) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right hdiff_sum (mul_nonneg hθ_ℓ_nn hL_pos.le)
        calc (t - 1) * θ_p ℓ * L
            ≤ (∑ h : Fin (m + 2), ((j h - i h : ℕ) : ℝ) / (r h : ℝ)) * (θ_p ℓ * L) := hsum_step
          _ = ∑ h : Fin (m + 2), (((j h - i h : ℕ) : ℝ) / (r h : ℝ)) * (θ_p ℓ * L) :=
              Finset.sum_mul _ _ _
          _ ≤ ∑ h : Fin (m + 2),
                ((kFun ℓ (p h, (q h : ℤ)) * (j h - i h) : ℕ) : ℝ) * Real.log (ℓ : ℝ) :=
              Finset.sum_le_sum fun h _ => hterm h
          _ = ((∑ h : Fin (m + 2), kFun ℓ (p h, (q h : ℤ)) * (j h - i h) : ℕ) : ℝ) *
                Real.log (ℓ : ℝ) := by
              rw [← Finset.sum_mul, Nat.cast_sum]
      obtain ⟨Z_ℓ, hZ_ℓ, hdvd_ℓ⟩ := rothShift_padic_centre_divisibility ℓ (m + 2) P r
        (fun h => kFun ℓ (p h, (q h : ℤ))) p q θ t (E ℓ) hq_pos hP_deg (hP_padic ℓ θ hθ_root)
        (fun h => hθ_dist (p h, (q h : ℤ)) (hpq_mem h)) i hcond_E
      have hZ_eq_int : Z_ℓ = Z := by
        exact_mod_cast hZ_ℓ.trans hZ.symm
      rwa [← hZ_eq_int]
    have hD_dvd : (∏ ℓ ∈ S₀, (ℓ : ℤ) ^ E ℓ) ∣ Z := by
      refine Finset.prod_dvd_of_coprime ?_ hE_dvd
      intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
      have hcop_nat : Nat.Coprime (ℓ₁ ^ E ℓ₁) (ℓ₂ ^ E ℓ₂) :=
        ((Nat.coprime_primes (hS₀_prime ℓ₁ hℓ₁) (hS₀_prime ℓ₂ hℓ₂)).mpr hne).pow _ _
      exact Int.isCoprime_iff_nat_coprime.mpr (by simpa [Int.natAbs_pow] using hcop_nat)
    have hE_lb_each : ∀ ℓ ∈ S₀,
        (q 0 : ℝ) ^ ((t - 1) * θ_p ℓ * (r 0 : ℝ)) ≤ (ℓ : ℝ) ^ (r 0) * (ℓ : ℝ) ^ (E ℓ) := by
      intro ℓ hℓ_mem
      have hℓ_p : ℓ.Prime := hS₀_prime ℓ hℓ_mem
      have hℓ_gt1 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ_p.one_lt
      have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by linarith
      have hlog_ℓ_pos : 0 < Real.log (ℓ : ℝ) := Real.log_pos hℓ_gt1
      have hlt_floor : (t - 1) * θ_p ℓ * L / Real.log (ℓ : ℝ) < (E ℓ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hX_lt : (t - 1) * θ_p ℓ * L < ((E ℓ : ℝ) + 1) * Real.log (ℓ : ℝ) :=
        (div_lt_iff₀ hlog_ℓ_pos).mp hlt_floor
      have hq_exp : (q 0 : ℝ) ^ ((t - 1) * θ_p ℓ * (r 0 : ℝ)) = Real.exp ((t - 1) * θ_p ℓ * L) := by
        rw [Real.rpow_def_of_pos hq0_pos]
        congr 1
        dsimp [L]
        ring
      have hexp_lt : Real.exp ((t - 1) * θ_p ℓ * L) <
          Real.exp (((E ℓ : ℝ) + 1) * Real.log (ℓ : ℝ)) := Real.exp_lt_exp.mpr hX_lt
      have hexp_eq : Real.exp (((E ℓ : ℝ) + 1) * Real.log (ℓ : ℝ)) =
          (ℓ : ℝ) * (ℓ : ℝ) ^ (E ℓ) := by
        rw [mul_comm, ← Real.rpow_def_of_pos hℓ_pos, Real.rpow_add hℓ_pos, Real.rpow_one,
          Real.rpow_natCast]
        ring
      have hℓ_le_pow : (ℓ : ℝ) ≤ (ℓ : ℝ) ^ (r 0) :=
        le_self_pow₀ hℓ_gt1.le hr0_ne
      calc (q 0 : ℝ) ^ ((t - 1) * θ_p ℓ * (r 0 : ℝ))
          = Real.exp ((t - 1) * θ_p ℓ * L) := hq_exp
        _ ≤ (ℓ : ℝ) * (ℓ : ℝ) ^ (E ℓ) := (hexp_lt.trans_eq hexp_eq).le
        _ ≤ (ℓ : ℝ) ^ (r 0) * (ℓ : ℝ) ^ (E ℓ) :=
            mul_le_mul_of_nonneg_right hℓ_le_pow (by positivity)
    have hD_lb : (q 0 : ℝ) ^ ((t - 1) * (∑ ℓ ∈ S₀, θ_p ℓ) * (r 0 : ℝ)) ≤
        P_S₀ ^ (r 0) * ∏ ℓ ∈ S₀, (ℓ : ℝ) ^ (E ℓ) := by
      calc (q 0 : ℝ) ^ ((t - 1) * (∑ ℓ ∈ S₀, θ_p ℓ) * (r 0 : ℝ))
          = (q 0 : ℝ) ^ (∑ ℓ ∈ S₀, (t - 1) * θ_p ℓ * (r 0 : ℝ)) := by
            congr 1
            rw [Finset.mul_sum, Finset.sum_mul]
        _ = ∏ ℓ ∈ S₀, (q 0 : ℝ) ^ ((t - 1) * θ_p ℓ * (r 0 : ℝ)) :=
            (prod_rpow_eq_rpow_sum hq0_pos _).symm
        _ ≤ ∏ ℓ ∈ S₀, ((ℓ : ℝ) ^ (r 0) * (ℓ : ℝ) ^ (E ℓ)) :=
            Finset.prod_le_prod₀ (fun _ _ => by positivity) hE_lb_each
        _ = (∏ ℓ ∈ S₀, (ℓ : ℝ) ^ (r 0)) * ∏ ℓ ∈ S₀, (ℓ : ℝ) ^ (E ℓ) :=
            Finset.prod_mul_distrib
        _ = P_S₀ ^ (r 0) * ∏ ℓ ∈ S₀, (ℓ : ℝ) ^ (E ℓ) := by
            rw [← Finset.prod_pow]
    have hcoeff_ub := hArchCoeff m P r p q B t hr_pos hq0_ge2 hq_pos hqq_lo hpq_mem hP_deg hP_coeff
      hP_arch i hi
    have hbase_ge1 : 1 ≤ 16 * M_arch * (B : ℝ) := by
      have hB_real : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB1
      nlinarith
    have hpow_R_le : (16 * M_arch * (B : ℝ)) ^ R ≤ ((16 * M_arch * (B : ℝ)) ^ (m + 2)) ^ (r 0) := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hbase_ge1 hR_le
    have hC_pow : (((16 * M_arch * (B : ℝ)) ^ (m + 2)) * P_S₀) ^ (r 0) < (q 0 : ℝ) ^ (Δ * (r 0 : ℝ)) := by
      have hpow := pow_lt_pow_left₀ hC_base_lt (by positivity) hr0_ne
      rwa [← Real.rpow_natCast ((q 0 : ℝ) ^ Δ) (r 0), ← Real.rpow_mul hq0_pos.le] at hpow
    have hq_prod_cast :
        (∏ h : Fin (m + 2), (q h : ℝ) ^ (r h)) ≤ (q 0 : ℝ) ^ (((m : ℝ) + 3) * (r 0 : ℝ)) := by
      have hpow_eq : (q 0 : ℝ) ^ ((m + 3) * r 0) = (q 0 : ℝ) ^ (((m : ℝ) + 3) * (r 0 : ℝ)) := by
        rw [← Real.rpow_natCast (q 0 : ℝ) ((m + 3) * r 0)]
        congr 1
        push_cast
        ring
      exact hprod_hi.trans_eq hpow_eq
    have hZ_lt_prod : |(Z : ℝ)| * P_S₀ ^ (r 0) <
        (∏ ℓ ∈ S₀, (ℓ : ℝ) ^ (E ℓ)) * P_S₀ ^ (r 0) := by
      have hP_S₀_pow_pos : 0 < P_S₀ ^ (r 0) := pow_pos hP_S₀_pos _
      have hprod_pos : 0 < ∏ h : Fin (m + 2), (q h : ℝ) ^ (r h) :=
        Finset.prod_pos fun h _ => pow_pos (Nat.cast_pos.mpr (hq_pos h)) _
      have h1 : (16 * M_arch * (B : ℝ)) ^ R * P_S₀ ^ (r 0) *
            (q 0 : ℝ) ^ (-θ_inf * (t - 1) * (r 0 : ℝ)) <
          (q 0 : ℝ) ^ (Δ * (r 0 : ℝ)) * (q 0 : ℝ) ^ (-θ_inf * (t - 1) * (r 0 : ℝ)) := by
        have hleft : (16 * M_arch * (B : ℝ)) ^ R * P_S₀ ^ (r 0) ≤
            (((16 * M_arch * (B : ℝ)) ^ (m + 2)) * P_S₀) ^ (r 0) :=
          (mul_le_mul_of_nonneg_right hpow_R_le hP_S₀_pow_pos.le).trans_eq (mul_pow _ _ _).symm
        exact mul_lt_mul_of_pos_right (hleft.trans_lt hC_pow) (Real.rpow_pos_of_pos hq0_pos _)
      have h2 : ((∏ h : Fin (m + 2), (q h : ℝ) ^ (r h)) * |(rothShift P y).coeff i|) * P_S₀ ^ (r 0) <
          (q 0 : ℝ) ^ (((m : ℝ) + 3) * (r 0 : ℝ)) *
            ((q 0 : ℝ) ^ (Δ * (r 0 : ℝ)) * (q 0 : ℝ) ^ (-θ_inf * (t - 1) * (r 0 : ℝ))) := by
        have hrearr : (16 * M_arch * (B : ℝ)) ^ R * (q 0 : ℝ) ^ (-θ_inf * (t - 1) * (r 0 : ℝ)) *
              P_S₀ ^ (r 0) =
            (16 * M_arch * (B : ℝ)) ^ R * P_S₀ ^ (r 0) *
              (q 0 : ℝ) ^ (-θ_inf * (t - 1) * (r 0 : ℝ)) := by ring
        have hcP : |(rothShift P y).coeff i| * P_S₀ ^ (r 0) <
            (q 0 : ℝ) ^ (Δ * (r 0 : ℝ)) * (q 0 : ℝ) ^ (-θ_inf * (t - 1) * (r 0 : ℝ)) := by
          have hmul := mul_le_mul_of_nonneg_right hcoeff_ub hP_S₀_pow_pos.le
          rw [hrearr] at hmul
          exact hmul.trans_lt h1
        calc ((∏ h : Fin (m + 2), (q h : ℝ) ^ (r h)) * |(rothShift P y).coeff i|) * P_S₀ ^ (r 0)
            = (∏ h : Fin (m + 2), (q h : ℝ) ^ (r h)) * (|(rothShift P y).coeff i| * P_S₀ ^ (r 0)) := by ring
          _ < (q 0 : ℝ) ^ (((m : ℝ) + 3) * (r 0 : ℝ)) *
                ((q 0 : ℝ) ^ (Δ * (r 0 : ℝ)) * (q 0 : ℝ) ^ (-θ_inf * (t - 1) * (r 0 : ℝ))) :=
              mul_lt_mul' hq_prod_cast hcP (mul_nonneg (abs_nonneg _) hP_S₀_pow_pos.le)
                (Real.rpow_pos_of_pos hq0_pos _)
      have h3 : (q 0 : ℝ) ^ (((m : ℝ) + 3) * (r 0 : ℝ)) *
            ((q 0 : ℝ) ^ (Δ * (r 0 : ℝ)) * (q 0 : ℝ) ^ (-θ_inf * (t - 1) * (r 0 : ℝ))) =
          (q 0 : ℝ) ^ ((t - 1) * (∑ ℓ ∈ S₀, θ_p ℓ) * (r 0 : ℝ)) := by
        rw [← Real.rpow_add hq0_pos, ← Real.rpow_add hq0_pos]
        congr 1
        dsimp [Δ, Θ]
        ring
      have hZ_abs_eq : |(Z : ℝ)| = (∏ h : Fin (m + 2), (q h : ℝ) ^ (r h)) * |(rothShift P y).coeff i| := by
        rw [hZ, abs_mul, abs_of_pos hprod_pos]
      rw [hZ_abs_eq]
      exact (h2.trans_eq h3).trans_le (hD_lb.trans_eq (mul_comm _ _))
    have hZ_lt_D : |(Z : ℝ)| < ∏ ℓ ∈ S₀, (ℓ : ℝ) ^ (E ℓ) :=
      lt_of_mul_lt_mul_right hZ_lt_prod (pow_pos hP_S₀_pos _).le
    rcases hD_dvd with ⟨W, hW⟩
    have hD_pos : (0 : ℝ) < ∏ ℓ ∈ S₀, (ℓ : ℝ) ^ (E ℓ) :=
      Finset.prod_pos fun ℓ hℓ => pow_pos (by exact_mod_cast (hS₀_prime ℓ hℓ).pos) _
    have hZ_cast : |(Z : ℝ)| = (∏ ℓ ∈ S₀, (ℓ : ℝ) ^ (E ℓ)) * |(W : ℝ)| := by
      have h1 : (Z : ℝ) = (∏ ℓ ∈ S₀, (ℓ : ℝ) ^ (E ℓ)) * (W : ℝ) := by
        exact_mod_cast hW
      rw [h1, abs_mul, abs_of_pos hD_pos]
    have hW_lt1 : |(W : ℝ)| < 1 := by
      by_contra hge
      have hge1 : 1 ≤ |(W : ℝ)| := le_of_not_gt hge
      have hmul : ∏ ℓ ∈ S₀, (ℓ : ℝ) ^ (E ℓ) ≤ (∏ ℓ ∈ S₀, (ℓ : ℝ) ^ (E ℓ)) * |(W : ℝ)| :=
        le_mul_of_one_le_right hD_pos.le hge1
      linarith [hZ_lt_D, hZ_cast]
    have hW_int : |W| < 1 := by exact_mod_cast hW_lt1
    have hW0 : W = 0 := Int.abs_lt_one_iff.mp hW_int
    have hZ0 : Z = 0 := by rw [hW, hW0, mul_zero]
    rw [hZ0, Int.cast_zero] at hZ
    have hprod_pos : 0 < ∏ h : Fin (m + 2), (q h : ℝ) ^ (r h) :=
      Finset.prod_pos fun h _ => pow_pos (Nat.cast_pos.mpr (hq_pos h)) _
    exact (mul_eq_zero.mp hZ.symm).resolve_left hprod_pos.ne'
  exact hroth r p q P hr_pos hr_ratio hcop hq_C hqq_lo hP_ne hP_deg hP_coeff_roth hP_rat_idx

private theorem multi_place_roth_contradiction
    (hSlab : RothSlabIndexRootFree) (F : Polynomial ℤ)
    (hF_monic : F.Monic) (hF_irr : Irreducible (F.map (Int.castRingHom ℚ)))
    (M : ℕ) (hM1 : 1 ≤ M) (S₀ : Finset ℕ) (hS₀_prime : ∀ ℓ ∈ S₀, ℓ.Prime)
    (T₃ : Set (ℤ × ℤ)) (hT₃_inf : T₃.Infinite)
    (hT₃_basic : ∀ p ∈ T₃, IsCoprime p.1 p.2 ∧ 1 ≤ p.2 ∧ |p.1| ≤ (M : ℤ) * p.2)
    (kFun : ℕ → ℤ × ℤ → ℕ)
    (hPadic : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ∈ S₀ →
      ∃ θ : ℤ_[ℓ], Polynomial.aeval θ F = 0 ∧
        ∀ p ∈ T₃, ‖(p.1 : ℤ_[ℓ]) - θ * (p.2 : ℤ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (-(kFun ℓ p : ℤ)))
    (θ_inf : ℝ) (hθ_inf_nn : 0 ≤ θ_inf) (θ_p : ℕ → ℝ) (hθ_p_nn : ∀ ℓ ∈ S₀, 0 ≤ θ_p ℓ)
    (hθ_sum : (26 / 10 : ℝ) ≤ θ_inf + ∑ ℓ ∈ S₀, θ_p ℓ)
    (hPadic_exp : ∀ ℓ ∈ S₀, ∀ p ∈ T₃, θ_p ℓ * Real.log (p.2 : ℝ) ≤ (kFun ℓ p : ℝ) * Real.log (ℓ : ℝ))
    (hArch : θ_inf = 0 ∨
      ∃ α : ℝ, Polynomial.aeval α F = 0 ∧
        ∀ p ∈ T₃, |(p.1 : ℝ) / (p.2 : ℝ) - α| ≤ (p.2 : ℝ) ^ (-θ_inf)) :
    False := by
  rcases hArch with hθ0 | ⟨α, hα_root, hα_approx⟩
  · refine multi_place_roth_contradiction_aux hSlab F hF_monic hF_irr M S₀ hS₀_prime T₃ hT₃_inf
      hT₃_basic kFun hPadic θ_inf θ_p hθ_p_nn hθ_sum hPadic_exp (M : ℝ) (by exact_mod_cast hM1) ?_
    intro m P r p q B t _ _ hq_pos _ hpq_mem hdeg hB _ i _
    have hy_bd : ∀ h : Fin (m + 2), |(p h : ℝ) / (q h : ℝ)| ≤ (M : ℝ) := by
      intro h
      have hmem := hT₃_basic (p h, (q h : ℤ)) (hpq_mem h)
      have hqh_pos : (0 : ℝ) < (q h : ℝ) := Nat.cast_pos.mpr (hq_pos h)
      have hpx_le : |(p h : ℝ)| ≤ (M : ℝ) * (q h : ℝ) := by exact_mod_cast hmem.2.2
      rw [abs_div, abs_of_pos hqh_pos, div_le_iff₀ hqh_pos]
      exact hpx_le
    have hdir := abs_rothShift_coeff_le_direct hdeg hB (by exact_mod_cast hM1) hy_bd i
    have hpow_le : (4 * (M : ℝ) * (B : ℝ)) ^ (∑ h, r h) ≤ (16 * (M : ℝ) * (B : ℝ)) ^ (∑ h, r h) := by
      refine pow_le_pow_left₀ (by positivity) ?_ _
      have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      have hB_nn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
      nlinarith [mul_nonneg hM_nn hB_nn]
    have hq_exp : (q 0 : ℝ) ^ (-θ_inf * (t - 1) * (r 0 : ℝ)) = 1 := by
      rw [hθ0]
      simp
    rw [hq_exp, mul_one]
    exact hdir.trans hpow_le
  · let Mα : ℝ := |α| + 1
    have hMα : 1 ≤ Mα := le_add_of_nonneg_left (abs_nonneg α)
    refine multi_place_roth_contradiction_aux hSlab F hF_monic hF_irr M S₀ hS₀_prime T₃ hT₃_inf
      hT₃_basic kFun hPadic θ_inf θ_p hθ_p_nn hθ_sum hPadic_exp Mα hMα ?_
    intro m P r p q B t hr_pos hq0_ge2 hq_pos hqq_lo hpq_mem hdeg hB hArch_idx i hi
    exact abs_rothShift_coeff_le_near_alpha hr_pos hq0_ge2 hq_pos hqq_lo hθ_inf_nn hMα
      (le_add_of_nonneg_right zero_le_one)
      (fun h => hα_approx (p h, (q h : ℤ)) (hpq_mem h))
      hdeg hB (hArch_idx α hα_root) hi

/- ## Section 3: Archimedean Binning and Headline Thue-Mahler Core Theorem -/

private lemma card_add_one_div_eight_mul (n : ℕ) :
    (1 + (n : ℝ)) / ((8 * (n + 1) : ℕ) : ℝ) = 1 / 8 := by
  push_cast
  have h1 : (1 + (n : ℝ)) * 8 = 1 * (8 * ((n : ℝ) + 1)) := by ring
  exact (div_eq_div_iff (by positivity) (by norm_num)).mpr h1

private lemma archimedean_exponent_bounds
    (F : Polynomial ℤ) (hd : 3 ≤ F.natDegree) (M : ℕ) (hM1 : 1 ≤ M)
    (S₀ : Finset ℕ) (hS₀_prime : ∀ ℓ ∈ S₀, ℓ.Prime)
    (kFun : ℕ → ℤ × ℤ → ℕ) (cFun : ℕ → ℕ)
    (α₀ : ℂ) (hα₀_root : (F.map (Int.castRingHom ℂ)).IsRoot α₀)
    (C_A : ℝ) (C_arch : ℝ)
    (hC_arch_eq : C_arch = if α₀.im = 0 then C_A else max 1 (C_A / |α₀.im|))
    (hC_arch_ge1 : 1 ≤ C_arch)
    (C_F : ℝ)
    (hC_F_eq : C_F = (∑ i ∈ Finset.range (F.natDegree + 1), |(F.coeff i : ℝ)|) * (M : ℝ) ^ F.natDegree + 1)
    (Y_cut : ℕ) (hY_ge2 : 2 ≤ Y_cut) (hCF_le : Nat.ceil C_F ≤ Y_cut)
    (hC4_le : Nat.ceil (C_arch ^ 4) ≤ Y_cut)
    (p : ℤ × ℤ)
    (hbas : IsCoprime p.1 p.2 ∧ 1 ≤ p.2 ∧ |p.1| ≤ (M : ℤ) * p.2)
    (hp_ne : thueEval F p.1 p.2 ≠ 0)
    (hp_dvd : ∀ ℓ ∈ S₀, (ℓ : ℤ) ^ (kFun ℓ p + cFun ℓ) ∣ thueEval F p.1 p.2)
    (hdist : ‖(p.1 : ℂ) / (p.2 : ℂ) - α₀‖ * (p.2 : ℝ) ^ F.natDegree ≤
      C_A * ∏ ℓ ∈ S₀, (ℓ : ℝ) ^ (kFun ℓ p))
    (hy_gt_Y : (Y_cut : ℤ) < p.2) :
    let β_inf_p : ℝ := if α₀.im = 0 then
      max 0 (min (F.natDegree : ℝ) (-Real.log |(p.1 : ℝ) / (p.2 : ℝ) - α₀.re| / Real.log (p.2 : ℝ)))
    else 0
    let β_p_fn : ℕ → ℝ := fun ℓ => (kFun ℓ p : ℝ) * Real.log (ℓ : ℝ) / Real.log (p.2 : ℝ)
    0 ≤ β_inf_p ∧ β_inf_p ≤ (F.natDegree + 1 : ℝ) ∧
      (∀ ℓ ∈ S₀, 0 ≤ β_p_fn ℓ ∧ β_p_fn ℓ ≤ (F.natDegree + 1 : ℝ)) ∧
      (275 / 100 : ℝ) ≤ β_inf_p + ∑ ℓ ∈ S₀, β_p_fn ℓ := by
  intro β_inf_p β_p_fn
  let d : ℕ := F.natDegree
  have hy_gt1 : (1 : ℝ) < (p.2 : ℝ) := by
    exact_mod_cast (by linarith [show (2 : ℤ) ≤ (Y_cut : ℤ) by exact_mod_cast hY_ge2] : (1 : ℤ) < p.2)
  have hy_pos : (0 : ℝ) < (p.2 : ℝ) := by linarith
  have hlog_y_pos : 0 < Real.log (p.2 : ℝ) := Real.log_pos hy_gt1
  have hβ_inf_bd : 0 ≤ β_inf_p ∧ β_inf_p ≤ (d + 1 : ℝ) := by
    dsimp [β_inf_p, d]
    split_ifs
    · exact ⟨le_max_left _ _, max_le (by exact_mod_cast (by omega : 0 ≤ F.natDegree + 1))
        ((min_le_left _ _).trans (by linarith))⟩
    · exact ⟨le_rfl, by exact_mod_cast (by omega : 0 ≤ F.natDegree + 1)⟩
  have hβ_p_bd : ∀ ℓ ∈ S₀, 0 ≤ β_p_fn ℓ ∧ β_p_fn ℓ ≤ (d + 1 : ℝ) := by
    intro ℓ hℓ
    have hℓ_p := hS₀_prime ℓ hℓ
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ_p.pos
    have hlog_ℓ_nn : 0 ≤ Real.log (ℓ : ℝ) := Real.log_nonneg (by exact_mod_cast hℓ_p.one_lt.le)
    refine ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog_ℓ_nn) hlog_y_pos.le, ?_⟩
    rw [div_le_iff₀ hlog_y_pos]
    have hk_dvd : (ℓ : ℤ) ^ (kFun ℓ p) ∣ thueEval F p.1 p.2 :=
      (pow_dvd_pow (ℓ : ℤ) (Nat.le_add_right (kFun ℓ p) (cFun ℓ))).trans (hp_dvd ℓ hℓ)
    have hpow_le_abs : (ℓ : ℝ) ^ (kFun ℓ p) ≤ |((thueEval F p.1 p.2 : ℤ) : ℝ)| := by
      have hpos_pow : 0 < (ℓ : ℝ) ^ (kFun ℓ p) := pow_pos hℓ_pos _
      rcases hk_dvd with ⟨w, hw⟩
      have hw_ne : w ≠ 0 := by
        intro hw0
        rw [hw0, mul_zero] at hw
        exact hp_ne hw
      have hw_ge1 : (1 : ℝ) ≤ |(w : ℝ)| := by exact_mod_cast Int.one_le_abs hw_ne
      have hw_cast : ((thueEval F p.1 p.2 : ℤ) : ℝ) = (ℓ : ℝ) ^ (kFun ℓ p) * (w : ℝ) := by
        exact_mod_cast hw
      rw [hw_cast, abs_mul, abs_of_pos hpos_pow]
      exact le_mul_of_one_le_right hpos_pow.le hw_ge1
    have hCF_lt_y : C_F < (p.2 : ℝ) := by
      have h1 : C_F ≤ (Nat.ceil C_F : ℝ) := Nat.le_ceil C_F
      have h3 : (Y_cut : ℝ) < (p.2 : ℝ) := by exact_mod_cast hy_gt_Y
      exact h1.trans_lt ((by exact_mod_cast hCF_le : (Nat.ceil C_F : ℝ) ≤ (Y_cut : ℝ)).trans_lt h3)
    have hℓ_pow_le_y : (ℓ : ℝ) ^ (kFun ℓ p) ≤ (p.2 : ℝ) ^ (d + 1) := by
      have hwedge := abs_thueEval_le_of_wedge F hM1 hbas.2.1 hbas.2.2
      rw [← hC_F_eq] at hwedge
      have hmul : C_F * (p.2 : ℝ) ^ d ≤ (p.2 : ℝ) * (p.2 : ℝ) ^ d :=
        mul_le_mul_of_nonneg_right hCF_lt_y.le (pow_nonneg hy_pos.le _)
      have hpow_succ : (p.2 : ℝ) * (p.2 : ℝ) ^ d = (p.2 : ℝ) ^ (d + 1) := by ring
      exact hpow_le_abs.trans (hwedge.trans (hmul.trans_eq hpow_succ))
    have hlog_le := Real.log_le_log (pow_pos hℓ_pos _) hℓ_pow_le_y
    rw [Real.log_pow, Real.log_pow] at hlog_le
    push_cast at hlog_le
    exact hlog_le
  have hlog_C_arch_lt : Real.log C_arch / Real.log (p.2 : ℝ) < 1 / 4 := by
    have hC4_lt_y : C_arch ^ 4 < (p.2 : ℝ) := by
      have h1 : C_arch ^ 4 ≤ (Nat.ceil (C_arch ^ 4) : ℝ) := Nat.le_ceil _
      have h3 : (Y_cut : ℝ) < (p.2 : ℝ) := by exact_mod_cast hy_gt_Y
      exact h1.trans_lt ((by exact_mod_cast hC4_le : (Nat.ceil (C_arch ^ 4) : ℝ) ≤ (Y_cut : ℝ)).trans_lt h3)
    have hlog4 : 4 * Real.log C_arch < Real.log (p.2 : ℝ) := by
      have h := Real.log_lt_log (by positivity) hC4_lt_y
      rwa [Real.log_pow] at h
    rw [div_lt_iff₀ hlog_y_pos]
    linarith
  have hsum_lb : (d : ℝ) - Real.log C_arch / Real.log (p.2 : ℝ) ≤ β_inf_p + ∑ ℓ ∈ S₀, β_p_fn ℓ := by
    have hprod_pos : 0 < ∏ ℓ ∈ S₀, (ℓ : ℝ) ^ (kFun ℓ p) :=
      Finset.prod_pos fun ℓ hℓ => pow_pos (by exact_mod_cast (hS₀_prime ℓ hℓ).pos) _
    have hlog_prod : Real.log (∏ ℓ ∈ S₀, (ℓ : ℝ) ^ (kFun ℓ p)) =
        ∑ ℓ ∈ S₀, (kFun ℓ p : ℝ) * Real.log (ℓ : ℝ) := by
      rw [Real.log_prod]
      · refine Finset.sum_congr rfl fun ℓ _ => Real.log_pow _ _
      · intro ℓ hℓ
        exact (pow_pos (by exact_mod_cast (hS₀_prime ℓ hℓ).pos) _).ne'
    have hsum_βp : (∑ ℓ ∈ S₀, β_p_fn ℓ) =
        Real.log (∏ ℓ ∈ S₀, (ℓ : ℝ) ^ (kFun ℓ p)) / Real.log (p.2 : ℝ) := by
      dsimp [β_p_fn]
      rw [hlog_prod, Finset.sum_div]
    by_cases him : α₀.im = 0
    · have hC_eq : C_arch = C_A := by rw [hC_arch_eq]; simp only [him, ↓reduceIte]
      have hα_eq : α₀ = (α₀.re : ℂ) := Complex.ext_iff.mpr ⟨rfl, him⟩
      have hdiff_eq : |(p.1 : ℝ) / (p.2 : ℝ) - α₀.re| = ‖(p.1 : ℂ) / (p.2 : ℂ) - α₀‖ := by
        have hsub : ((p.1 : ℂ) / (p.2 : ℂ) - α₀) =
            (((p.1 : ℝ) / (p.2 : ℝ) - α₀.re : ℝ) : ℂ) := by
          rw [hα_eq]
          push_cast
          rfl
        rw [hsub, Complex.norm_real, Real.norm_eq_abs]
      have hdiff_pos : 0 < |(p.1 : ℝ) / (p.2 : ℝ) - α₀.re| := by
        rw [hdiff_eq]
        refine norm_sub_pos_iff.mpr fun heq => ?_
        have hFC0 : (F.map (Int.castRingHom ℂ)).eval ((p.1 : ℂ) / (p.2 : ℂ)) = 0 := by
          rw [heq]
          exact hα₀_root
        have hyC_ne : (p.2 : ℂ) ≠ 0 := by exact_mod_cast (by linarith [hbas.2.1] : p.2 ≠ 0)
        have hcast0 : ((thueEval F p.1 p.2 : ℤ) : ℂ) = 0 := by
          rw [cast_thueEval_eq_pow_mul_eval (K := ℂ) F p.1 p.2 hyC_ne, hFC0, mul_zero]
        exact hp_ne (Int.cast_eq_zero.mp hcast0)
      have hdist_real : |(p.1 : ℝ) / (p.2 : ℝ) - α₀.re| * (p.2 : ℝ) ^ d ≤
          C_arch * ∏ ℓ ∈ S₀, (ℓ : ℝ) ^ (kFun ℓ p) := by
        simpa [hdiff_eq, hC_eq, d] using hdist
      have hlog_ineq :
          Real.log |(p.1 : ℝ) / (p.2 : ℝ) - α₀.re| + (d : ℝ) * Real.log (p.2 : ℝ) ≤
            Real.log C_arch + Real.log (∏ ℓ ∈ S₀, (ℓ : ℝ) ^ (kFun ℓ p)) := by
        have h1 := Real.log_le_log (mul_pos hdiff_pos (pow_pos hy_pos _)) hdist_real
        rwa [Real.log_mul hdiff_pos.ne' (pow_pos hy_pos _).ne', Real.log_pow,
          Real.log_mul (by linarith : C_arch ≠ 0) hprod_pos.ne'] at h1
      have hdiv_ineq :
          (d : ℝ) - Real.log C_arch / Real.log (p.2 : ℝ) ≤
            -Real.log |(p.1 : ℝ) / (p.2 : ℝ) - α₀.re| / Real.log (p.2 : ℝ) +
              ∑ ℓ ∈ S₀, β_p_fn ℓ := by
        rw [hsum_βp]
        have h1 : (d : ℝ) * Real.log (p.2 : ℝ) - Real.log C_arch ≤
            -Real.log |(p.1 : ℝ) / (p.2 : ℝ) - α₀.re| +
              Real.log (∏ ℓ ∈ S₀, (ℓ : ℝ) ^ (kFun ℓ p)) := by linarith
        have h2 := (div_le_div_iff_of_pos_right hlog_y_pos).mpr h1
        simpa [sub_div, add_div, neg_div, mul_div_cancel_right₀ _ hlog_y_pos.ne'] using h2
      have hβ_eq : β_inf_p =
          max 0 (min (d : ℝ) (-Real.log |(p.1 : ℝ) / (p.2 : ℝ) - α₀.re| / Real.log (p.2 : ℝ))) := by
        dsimp [β_inf_p, d]
        simp only [him, ↓reduceIte]
      rw [hβ_eq]
      rcases le_total (d : ℝ) (-Real.log |(p.1 : ℝ) / (p.2 : ℝ) - α₀.re| / Real.log (p.2 : ℝ)) with hd_le | hle_d
      · have hmin : min (d : ℝ) (-Real.log |(p.1 : ℝ) / (p.2 : ℝ) - α₀.re| / Real.log (p.2 : ℝ)) = (d : ℝ) :=
          min_eq_left hd_le
        have hmax : max 0 (d : ℝ) = (d : ℝ) := max_eq_right (by exact_mod_cast (by omega : 0 ≤ d))
        have hsum_nn : 0 ≤ ∑ ℓ ∈ S₀, β_p_fn ℓ :=
          Finset.sum_nonneg fun ℓ hℓ => (hβ_p_bd ℓ hℓ).1
        have hlog_C_nn : 0 ≤ Real.log C_arch / Real.log (p.2 : ℝ) :=
          div_nonneg (Real.log_nonneg hC_arch_ge1) hlog_y_pos.le
        rw [hmin, hmax]
        linarith
      · have hmin : min (d : ℝ) (-Real.log |(p.1 : ℝ) / (p.2 : ℝ) - α₀.re| / Real.log (p.2 : ℝ)) =
            -Real.log |(p.1 : ℝ) / (p.2 : ℝ) - α₀.re| / Real.log (p.2 : ℝ) :=
          min_eq_right hle_d
        have hle_max : -Real.log |(p.1 : ℝ) / (p.2 : ℝ) - α₀.re| / Real.log (p.2 : ℝ) ≤
            max 0 (-Real.log |(p.1 : ℝ) / (p.2 : ℝ) - α₀.re| / Real.log (p.2 : ℝ)) :=
          le_max_right _ _
        rw [hmin]
        linarith
    · have hC_eq : C_arch = max 1 (C_A / |α₀.im|) := by rw [hC_arch_eq]; simp only [him, ↓reduceIte]
      have him_pos : 0 < |α₀.im| := abs_pos.mpr him
      have hym : |α₀.im| ≤ ‖(p.1 : ℂ) / (p.2 : ℂ) - α₀‖ := by
        have him_eq : ((p.1 : ℂ) / (p.2 : ℂ) - α₀).im = -α₀.im := by
          have hreal : (p.1 : ℂ) / (p.2 : ℂ) = (((p.1 : ℝ) / (p.2 : ℝ) : ℝ) : ℂ) := by push_cast; rfl
          rw [Complex.sub_im, hreal, Complex.ofReal_im, zero_sub]
        calc |α₀.im| = |-α₀.im| := (abs_neg _).symm
          _ = |((p.1 : ℂ) / (p.2 : ℂ) - α₀).im| := by rw [him_eq]
          _ ≤ ‖(p.1 : ℂ) / (p.2 : ℂ) - α₀‖ := Complex.abs_im_le_norm _
      have hpow_le : (p.2 : ℝ) ^ d ≤ C_arch * ∏ ℓ ∈ S₀, (ℓ : ℝ) ^ (kFun ℓ p) := by
        have h1 : |α₀.im| * (p.2 : ℝ) ^ d ≤ C_A * ∏ ℓ ∈ S₀, (ℓ : ℝ) ^ (kFun ℓ p) :=
          (mul_le_mul_of_nonneg_right hym (pow_nonneg hy_pos.le _)).trans hdist
        have h2 : (p.2 : ℝ) ^ d ≤ (C_A / |α₀.im|) * ∏ ℓ ∈ S₀, (ℓ : ℝ) ^ (kFun ℓ p) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ him_pos]
          linarith [h1]
        have h3 : C_A / |α₀.im| ≤ C_arch := by rw [hC_eq]; exact le_max_right _ _
        exact h2.trans (mul_le_mul_of_nonneg_right h3 hprod_pos.le)
      have hlog_ineq : (d : ℝ) * Real.log (p.2 : ℝ) ≤
          Real.log C_arch + Real.log (∏ ℓ ∈ S₀, (ℓ : ℝ) ^ (kFun ℓ p)) := by
        have h1 := Real.log_le_log (pow_pos hy_pos _) hpow_le
        rwa [Real.log_pow, Real.log_mul (by linarith : C_arch ≠ 0) hprod_pos.ne'] at h1
      have hβ_eq : β_inf_p = 0 := by dsimp [β_inf_p]; simp only [him, ↓reduceIte]
      rw [hβ_eq, zero_add, hsum_βp]
      have h1 : (d : ℝ) * Real.log (p.2 : ℝ) - Real.log C_arch ≤
          Real.log (∏ ℓ ∈ S₀, (ℓ : ℝ) ^ (kFun ℓ p)) := by linarith
      have h2 := (div_le_div_iff_of_pos_right hlog_y_pos).mpr h1
      simpa [sub_div, mul_div_cancel_right₀ _ hlog_y_pos.ne'] using h2
  have hd_ge3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  exact ⟨hβ_inf_bd.1, hβ_inf_bd.2, hβ_p_bd, by linarith⟩

private theorem archimedean_binning_contradiction
    (hSlab : RothSlabIndexRootFree) (F : Polynomial ℤ)
    (hF_monic : F.Monic) (hF_irr : Irreducible (F.map (Int.castRingHom ℚ)))
    (hd : 3 ≤ F.natDegree) (M : ℕ) (hM1 : 1 ≤ M)
    (S₀ : Finset ℕ) (hS₀_prime : ∀ ℓ ∈ S₀, ℓ.Prime)
    (T₂' : Set (ℤ × ℤ)) (hT₂'_inf : T₂'.Infinite)
    (hT₂'_basic : ∀ p ∈ T₂', IsCoprime p.1 p.2 ∧ 1 ≤ p.2 ∧ |p.1| ≤ (M : ℤ) * p.2)
    (hT₂'_ne : ∀ p ∈ T₂', thueEval F p.1 p.2 ≠ 0)
    (kFun : ℕ → ℤ × ℤ → ℕ) (cFun : ℕ → ℕ)
    (hT₂'_dvd : ∀ ℓ ∈ S₀, ∀ p ∈ T₂', (ℓ : ℤ) ^ (kFun ℓ p + cFun ℓ) ∣ thueEval F p.1 p.2)
    (hPadic : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ∈ S₀ →
      ∃ θ : ℤ_[ℓ], Polynomial.aeval θ F = 0 ∧
        ∀ p ∈ T₂', ‖(p.1 : ℤ_[ℓ]) - θ * (p.2 : ℤ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (-(kFun ℓ p : ℤ)))
    (α₀ : ℂ) (hα₀_root : (F.map (Int.castRingHom ℂ)).IsRoot α₀)
    (C_A : ℝ) (hC_A_ge1 : 1 ≤ C_A)
    (hT₂'_dist : ∀ p ∈ T₂',
      ‖(p.1 : ℂ) / (p.2 : ℂ) - α₀‖ * (p.2 : ℝ) ^ F.natDegree ≤
        C_A * ∏ ℓ ∈ S₀, (ℓ : ℝ) ^ (kFun ℓ p)) :
    False := by
  classical
  let d : ℕ := F.natDegree
  let C_arch : ℝ := if α₀.im = 0 then C_A else max 1 (C_A / |α₀.im|)
  have hC_arch_ge1 : 1 ≤ C_arch := by
    dsimp [C_arch]
    split_ifs
    · exact hC_A_ge1
    · exact le_max_left _ _
  let C_F : ℝ :=
    (∑ i ∈ Finset.range (F.natDegree + 1), |(F.coeff i : ℝ)|) * (M : ℝ) ^ F.natDegree + 1
  let Y_cut : ℕ := max 2 (max (Nat.ceil C_F) (Nat.ceil (C_arch ^ 4)))
  let T₂'' : Set (ℤ × ℤ) := {p ∈ T₂' | (Y_cut : ℤ) < p.2}
  have hT₂''_inf : T₂''.Infinite := by
    intro hfin
    exact hT₂'_inf ((hfin.union (finite_wedge_le_y M Y_cut)).subset fun p hp => by
      by_cases hgt : (Y_cut : ℤ) < p.2
      · exact Or.inl ⟨hp, hgt⟩
      · have hbas := hT₂'_basic p hp
        exact Or.inr ⟨hbas.2.1, hbas.2.2, le_of_not_gt hgt⟩)
  let β_inf : ℤ × ℤ → ℝ := fun p =>
    if α₀.im = 0 then
      max 0 (min (d : ℝ) (-Real.log |(p.1 : ℝ) / (p.2 : ℝ) - α₀.re| / Real.log (p.2 : ℝ)))
    else 0
  let β_p : ℕ → ℤ × ℤ → ℝ := fun ℓ p =>
    (kFun ℓ p : ℝ) * Real.log (ℓ : ℝ) / Real.log (p.2 : ℝ)
  have hT₂''_bounds : ∀ p ∈ T₂'',
      0 ≤ β_inf p ∧ β_inf p ≤ (d + 1 : ℝ) ∧
      (∀ ℓ ∈ S₀, 0 ≤ β_p ℓ p ∧ β_p ℓ p ≤ (d + 1 : ℝ)) ∧
      (275 / 100 : ℝ) ≤ β_inf p + ∑ ℓ ∈ S₀, β_p ℓ p := fun p hp =>
    archimedean_exponent_bounds F hd M hM1 S₀ hS₀_prime kFun cFun α₀ hα₀_root C_A C_arch rfl
      hC_arch_ge1 C_F rfl Y_cut (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) p (hT₂'_basic p hp.1) (hT₂'_ne p hp.1)
      (fun ℓ hℓ => hT₂'_dvd ℓ hℓ p hp.1) (hT₂'_dist p hp.1) hp.2
  let N_step : ℕ := 8 * (S₀.card + 1)
  have hN_step_pos : 0 < N_step := by dsimp [N_step]; omega
  let K_box : ℕ := (d + 1) * N_step + 1
  have hfloor_lt : ∀ x : ℝ, 0 ≤ x → x ≤ (d + 1 : ℝ) → Nat.floor (x * (N_step : ℝ)) < K_box := by
    intro x _ hx_le
    have hmul : x * (N_step : ℝ) ≤ (((d + 1) * N_step : ℕ) : ℝ) := by
      push_cast
      exact mul_le_mul_of_nonneg_right hx_le (Nat.cast_nonneg _)
    exact Nat.lt_succ_of_le (nat_floor_le_of_le_cast hmul)
  let bucket : ℤ × ℤ → Fin K_box × (S₀ → Fin K_box) := fun p =>
    if hp : p ∈ T₂'' then
      (⟨Nat.floor (β_inf p * (N_step : ℝ)),
          hfloor_lt (β_inf p) (hT₂''_bounds p hp).1 (hT₂''_bounds p hp).2.1⟩,
       fun ℓ => ⟨Nat.floor (β_p ℓ.1 p * (N_step : ℝ)),
          hfloor_lt (β_p ℓ.1 p) ((hT₂''_bounds p hp).2.2.1 ℓ.1 ℓ.2).1
            ((hT₂''_bounds p hp).2.2.1 ℓ.1 ℓ.2).2⟩)
    else (⟨0, by dsimp [K_box]; omega⟩, fun _ => ⟨0, by dsimp [K_box]; omega⟩)
  obtain ⟨⟨b₀, b_S⟩, _, hT₃_inf⟩ :=
    exists_infinite_fiber_finset T₂'' hT₂''_inf (Finset.univ : Finset (Fin K_box × (S₀ → Fin K_box)))
      bucket (fun _ _ => Finset.mem_univ _)
  let T₃ : Set (ℤ × ℤ) := {p ∈ T₂'' | bucket p = (b₀, b_S)}
  let θ_inf : ℝ := (b₀.val : ℝ) / (N_step : ℝ)
  let θ_p : ℕ → ℝ := fun ℓ => if h : ℓ ∈ S₀ then ((b_S ⟨ℓ, h⟩).val : ℝ) / (N_step : ℝ) else 0
  have hN_step_real_pos : (0 : ℝ) < (N_step : ℝ) := Nat.cast_pos.mpr hN_step_pos
  have hθ_inf_nn : 0 ≤ θ_inf := div_nonneg (Nat.cast_nonneg _) hN_step_real_pos.le
  have hθ_p_nn : ∀ ℓ ∈ S₀, 0 ≤ θ_p ℓ := fun ℓ hℓ => by
    simp only [θ_p, hℓ, ↓reduceDIte]
    exact div_nonneg (Nat.cast_nonneg _) hN_step_real_pos.le
  have hT₃_basic : ∀ p ∈ T₃, IsCoprime p.1 p.2 ∧ 1 ≤ p.2 ∧ |p.1| ≤ (M : ℤ) * p.2 :=
    fun p hp => hT₂'_basic p hp.1.1
  have hT₃_padic : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ∈ S₀ →
      ∃ θ : ℤ_[ℓ], Polynomial.aeval θ F = 0 ∧
        ∀ p ∈ T₃, ‖(p.1 : ℤ_[ℓ]) - θ * (p.2 : ℤ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (-(kFun ℓ p : ℤ)) := by
    intro ℓ _ hℓ
    obtain ⟨θ, hθ_root, hθ_dist⟩ := hPadic ℓ hℓ
    exact ⟨θ, hθ_root, fun p hp => hθ_dist p hp.1.1⟩
  have hbin_inf : ∀ p ∈ T₃, θ_inf ≤ β_inf p ∧ β_inf p < θ_inf + 1 / (N_step : ℝ) := by
    intro p hp
    have hmem : p ∈ T₂'' := hp.1
    have hbuck : bucket p = (b₀, b_S) := hp.2
    have hb₀_eq : Nat.floor (β_inf p * (N_step : ℝ)) = b₀.val := by
      have h1 := congrArg (fun z => z.1.val) hbuck
      dsimp only [bucket] at h1
      split_ifs at h1
      exact h1
    have hlo : (b₀.val : ℝ) ≤ β_inf p * (N_step : ℝ) := by
      rw [← hb₀_eq]
      exact Nat.floor_le (mul_nonneg (hT₂''_bounds p hmem).1 hN_step_real_pos.le)
    have hhi : β_inf p * (N_step : ℝ) < (b₀.val : ℝ) + 1 := by
      rw [← hb₀_eq]
      exact Nat.lt_floor_add_one _
    refine ⟨(div_le_iff₀ hN_step_real_pos).mpr hlo, ?_⟩
    have h1 : β_inf p < ((b₀.val : ℝ) + 1) / (N_step : ℝ) :=
      (lt_div_iff₀ hN_step_real_pos).mpr hhi
    rw [add_div] at h1
    exact h1
  have hbin_p : ∀ ℓ ∈ S₀, ∀ p ∈ T₃, θ_p ℓ ≤ β_p ℓ p ∧ β_p ℓ p < θ_p ℓ + 1 / (N_step : ℝ) := by
    intro ℓ hℓ p hp
    have hmem : p ∈ T₂'' := hp.1
    have hbuck : bucket p = (b₀, b_S) := hp.2
    have hbℓ_eq : Nat.floor (β_p ℓ p * (N_step : ℝ)) = (b_S ⟨ℓ, hℓ⟩).val := by
      have h1 := congrArg (fun z => (z.2 ⟨ℓ, hℓ⟩).val) hbuck
      dsimp only [bucket] at h1
      split_ifs at h1
      exact h1
    have hlo : ((b_S ⟨ℓ, hℓ⟩).val : ℝ) ≤ β_p ℓ p * (N_step : ℝ) := by
      rw [← hbℓ_eq]
      exact Nat.floor_le (mul_nonneg ((hT₂''_bounds p hmem).2.2.1 ℓ hℓ).1 hN_step_real_pos.le)
    have hhi : β_p ℓ p * (N_step : ℝ) < ((b_S ⟨ℓ, hℓ⟩).val : ℝ) + 1 := by
      rw [← hbℓ_eq]
      exact Nat.lt_floor_add_one _
    have hθ_eq : θ_p ℓ = ((b_S ⟨ℓ, hℓ⟩).val : ℝ) / (N_step : ℝ) := by
      dsimp only [θ_p]
      split_ifs
      rfl
    refine ⟨?_, ?_⟩
    · rw [hθ_eq, div_le_iff₀ hN_step_real_pos]
      exact hlo
    · have h1 : β_p ℓ p < (((b_S ⟨ℓ, hℓ⟩).val : ℝ) + 1) / (N_step : ℝ) :=
        (lt_div_iff₀ hN_step_real_pos).mpr hhi
      rw [add_div, ← hθ_eq] at h1
      exact h1
  have hθ_sum : (26 / 10 : ℝ) ≤ θ_inf + ∑ ℓ ∈ S₀, θ_p ℓ := by
    obtain ⟨p₀, hp₀⟩ := hT₃_inf.nonempty
    have hsum_β : (275 / 100 : ℝ) ≤ β_inf p₀ + ∑ ℓ ∈ S₀, β_p ℓ p₀ := (hT₂''_bounds p₀ hp₀.1).2.2.2
    have hsum_p_ub : ∑ ℓ ∈ S₀, β_p ℓ p₀ ≤ ∑ ℓ ∈ S₀, (θ_p ℓ + 1 / (N_step : ℝ)) :=
      Finset.sum_le_sum fun ℓ hℓ => (hbin_p ℓ hℓ p₀ hp₀).2.le
    have hsum_split : ∑ ℓ ∈ S₀, (θ_p ℓ + 1 / (N_step : ℝ)) =
        (∑ ℓ ∈ S₀, θ_p ℓ) + (S₀.card : ℝ) / (N_step : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    have hstep_frac : (1 + (S₀.card : ℝ)) / (N_step : ℝ) = 1 / 8 :=
      card_add_one_div_eight_mul S₀.card
    have hinf_ub : β_inf p₀ ≤ θ_inf + 1 / (N_step : ℝ) := (hbin_inf p₀ hp₀).2.le
    have h1 : (275 / 100 : ℝ) ≤ θ_inf + ∑ ℓ ∈ S₀, θ_p ℓ + (1 + (S₀.card : ℝ)) / (N_step : ℝ) := by
      calc (275 / 100 : ℝ) ≤ β_inf p₀ + ∑ ℓ ∈ S₀, β_p ℓ p₀ := hsum_β
        _ ≤ (θ_inf + 1 / (N_step : ℝ)) + ((∑ ℓ ∈ S₀, θ_p ℓ) + (S₀.card : ℝ) / (N_step : ℝ)) :=
            add_le_add hinf_ub (hsum_p_ub.trans_eq hsum_split)
        _ = θ_inf + ∑ ℓ ∈ S₀, θ_p ℓ + (1 + (S₀.card : ℝ)) / (N_step : ℝ) := by ring
    linarith [hstep_frac, h1]
  have hPadic_exp : ∀ ℓ ∈ S₀, ∀ p ∈ T₃,
      θ_p ℓ * Real.log (p.2 : ℝ) ≤ (kFun ℓ p : ℝ) * Real.log (ℓ : ℝ) := by
    intro ℓ hℓ p hp
    have hy_gt1 : (1 : ℝ) < (p.2 : ℝ) := by
      have h2_le_Y : 2 ≤ Y_cut := le_max_left _ _
      exact_mod_cast (by linarith [hp.1.2, show (2 : ℤ) ≤ (Y_cut : ℤ) by exact_mod_cast h2_le_Y] : (1 : ℤ) < p.2)
    have hlog_y_pos : 0 < Real.log (p.2 : ℝ) := Real.log_pos hy_gt1
    have hle := (hbin_p ℓ hℓ p hp).1
    dsimp [β_p] at hle
    exact (le_div_iff₀ hlog_y_pos).mp hle
  have hArch : θ_inf = 0 ∨
      ∃ α_r : ℝ, Polynomial.aeval α_r F = 0 ∧
        ∀ p ∈ T₃, |(p.1 : ℝ) / (p.2 : ℝ) - α_r| ≤ (p.2 : ℝ) ^ (-θ_inf) := by
    by_cases hθ0 : θ_inf = 0
    · exact Or.inl hθ0
    · right
      have hθ_pos : 0 < θ_inf := lt_of_le_of_ne hθ_inf_nn (Ne.symm hθ0)
      obtain ⟨p₀, hp₀⟩ := hT₃_inf.nonempty
      have hβ_pos : 0 < β_inf p₀ := lt_of_lt_of_le hθ_pos (hbin_inf p₀ hp₀).1
      have him : α₀.im = 0 := by
        by_contra hne
        dsimp [β_inf] at hβ_pos
        simp only [hne, ↓reduceIte] at hβ_pos
        exact lt_irrefl _ hβ_pos
      let α_r : ℝ := α₀.re
      have hα_eq : α₀ = (α_r : ℂ) := Complex.ext_iff.mpr ⟨rfl, him⟩
      have haeval_r : Polynomial.aeval α_r F = 0 := by
        have hFC_eval : (F.map (Int.castRingHom ℂ)).eval (α_r : ℂ) = 0 := by
          rw [← hα_eq]
          exact hα₀_root
        have hhom : Complex.ofRealHom (Polynomial.aeval α_r F) =
            (F.map (Int.castRingHom ℂ)).eval (α_r : ℂ) := by
          rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
          have hcomp : Complex.ofRealHom.comp (algebraMap ℤ ℝ) = Int.castRingHom ℂ := by
            ext
            simp
          rw [hcomp, ← Polynomial.eval_map]
          rfl
        rw [hFC_eval] at hhom
        exact Complex.ofReal_eq_zero.mp hhom
      refine ⟨α_r, haeval_r, fun p hp => ?_⟩
      have h2_le_Y : 2 ≤ Y_cut := le_max_left _ _
      have hy_gt1 : (1 : ℝ) < (p.2 : ℝ) := by
        exact_mod_cast (by linarith [hp.1.2, show (2 : ℤ) ≤ (Y_cut : ℤ) by exact_mod_cast h2_le_Y] : (1 : ℤ) < p.2)
      have hy_pos : (0 : ℝ) < (p.2 : ℝ) := by linarith
      have hlog_y_pos : 0 < Real.log (p.2 : ℝ) := Real.log_pos hy_gt1
      have hβp_pos : 0 < β_inf p := lt_of_lt_of_le hθ_pos (hbin_inf p hp).1
      have hβp_eq : β_inf p =
          max 0 (min (d : ℝ) (-Real.log |(p.1 : ℝ) / (p.2 : ℝ) - α_r| / Real.log (p.2 : ℝ))) := by
        dsimp [β_inf]
        simp only [him, ↓reduceIte]
        rfl
      have hmin_pos :
          0 < min (d : ℝ) (-Real.log |(p.1 : ℝ) / (p.2 : ℝ) - α_r| / Real.log (p.2 : ℝ)) := by
        by_contra hle
        rw [hβp_eq, max_eq_left (le_of_not_gt hle)] at hβp_pos
        exact lt_irrefl _ hβp_pos
      have hθ_le_neglog : θ_inf ≤ -Real.log |(p.1 : ℝ) / (p.2 : ℝ) - α_r| / Real.log (p.2 : ℝ) := by
        have h1 : θ_inf ≤ β_inf p := (hbin_inf p hp).1
        rw [hβp_eq, max_eq_right hmin_pos.le] at h1
        exact h1.trans (min_le_right _ _)
      have hdiff_pos : 0 < |(p.1 : ℝ) / (p.2 : ℝ) - α_r| := by
        have hdiff_eq : |(p.1 : ℝ) / (p.2 : ℝ) - α_r| = ‖(p.1 : ℂ) / (p.2 : ℂ) - α₀‖ := by
          have hsub : ((p.1 : ℂ) / (p.2 : ℂ) - α₀) =
              (((p.1 : ℝ) / (p.2 : ℝ) - α_r : ℝ) : ℂ) := by
            rw [hα_eq]
            push_cast
            rfl
          rw [hsub, Complex.norm_real, Real.norm_eq_abs]
        rw [hdiff_eq]
        refine norm_sub_pos_iff.mpr fun heq => ?_
        have hFC0 : (F.map (Int.castRingHom ℂ)).eval ((p.1 : ℂ) / (p.2 : ℂ)) = 0 := by
          rw [heq]
          exact hα₀_root
        have hbas := hT₂'_basic p hp.1.1
        have hyC_ne : (p.2 : ℂ) ≠ 0 := by exact_mod_cast (by linarith [hbas.2.1] : p.2 ≠ 0)
        have hcast0 : ((thueEval F p.1 p.2 : ℤ) : ℂ) = 0 := by
          rw [cast_thueEval_eq_pow_mul_eval (K := ℂ) F p.1 p.2 hyC_ne, hFC0, mul_zero]
        exact hT₂'_ne p hp.1.1 (Int.cast_eq_zero.mp hcast0)
      have hlog_diff_le : Real.log |(p.1 : ℝ) / (p.2 : ℝ) - α_r| ≤ Real.log (p.2 : ℝ) * (-θ_inf) := by
        have h1 := (le_div_iff₀ hlog_y_pos).mp hθ_le_neglog
        linarith
      calc |(p.1 : ℝ) / (p.2 : ℝ) - α_r|
          = Real.exp (Real.log |(p.1 : ℝ) / (p.2 : ℝ) - α_r|) := (Real.exp_log hdiff_pos).symm
        _ ≤ Real.exp (Real.log (p.2 : ℝ) * (-θ_inf)) := Real.exp_le_exp.mpr hlog_diff_le
        _ = (p.2 : ℝ) ^ (-θ_inf) := (Real.rpow_def_of_pos hy_pos (-θ_inf)).symm
  exact multi_place_roth_contradiction hSlab F hF_monic hF_irr M hM1 S₀ hS₀_prime T₃ hT₃_inf
    hT₃_basic kFun hT₃_padic θ_inf hθ_inf_nn θ_p hθ_p_nn hθ_sum hPadic_exp hArch

/-- Main multi-place Thue-Mahler finiteness core: `RothSlabIndexRootFree → ThueMahlerCoreMonic`. -/
theorem thue_mahler_core_of_root_free_slab : RothSlabIndexRootFree → ThueMahlerCoreMonic := by
  classical
  intro hSlab F hF_monic hF_irr hd M hM1 S
  by_contra hT₀_inf
  let T₀ : Set (ℤ × ℤ) :=
    {p : ℤ × ℤ | IsCoprime p.1 p.2 ∧ 1 ≤ p.2 ∧ |p.1| ≤ (M : ℤ) * p.2 ∧
      ∀ q : ℕ, q.Prime → q ∣ (thueEval F p.1 p.2).natAbs → q ∈ S}
  have hT₀_inf' : T₀.Infinite := hT₀_inf
  let S' : Finset ℕ := S.filter Nat.Prime
  have hS'_prime : ∀ ℓ ∈ S', ℓ.Prime := fun ℓ hℓ => (Finset.mem_filter.mp hℓ).2
  have hT₀_ne : ∀ p ∈ T₀, thueEval F p.1 p.2 ≠ 0 := fun p hp =>
    thueEval_ne_zero_of_y_ne_zero hF_irr (by omega) (by linarith [hp.2.1])
  have hT₀_natAbs_ne : ∀ p ∈ T₀, (thueEval F p.1 p.2).natAbs ≠ 0 := fun p hp =>
    Int.natAbs_ne_zero.mpr (hT₀_ne p hp)
  have hT₀_prod : ∀ p ∈ T₀,
      (thueEval F p.1 p.2).natAbs = ∏ ℓ ∈ S', ℓ ^ ((thueEval F p.1 p.2).natAbs.factorization ℓ) := by
    intro p hp
    refine nat_eq_prod_factorization_of_subset (hT₀_natAbs_ne p hp) fun q hq hdvd => ?_
    exact Finset.mem_filter.mpr ⟨hp.2.2.2 q hq hdvd, hq⟩
  have hc_ex : ∀ ℓ : ℕ, ∃ c : ℕ, ∀ [Fact ℓ.Prime],
      ∀ T : Set (ℤ × ℤ × ℕ), T.Infinite →
        (∀ s ∈ T, ¬ ((ℓ : ℤ) ∣ s.2.1) ∧ (ℓ : ℤ) ^ (s.2.2 + c) ∣ thueEval F s.1 s.2.1) →
        ∃ θ : ℤ_[ℓ], Polynomial.aeval θ F = 0 ∧
          {s : ℤ × ℤ × ℕ | s ∈ T ∧ ‖(s.1 : ℤ_[ℓ]) - θ * (s.2.1 : ℤ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (-(s.2.2 : ℤ))}.Infinite := by
    intro ℓ
    by_cases hℓ : ℓ.Prime
    · have hInst : Fact ℓ.Prime := ⟨hℓ⟩
      obtain ⟨c, hc⟩ := exists_common_padic_root_of_infinite ℓ F hF_irr
      refine ⟨c, fun {hInst'} => ?_⟩
      have heq : hInst' = hInst := Subsingleton.elim _ _
      subst heq
      exact hc
    · exact ⟨0, fun {hInst'} => absurd hInst'.out hℓ⟩
  let cFun : ℕ → ℕ := fun ℓ => Classical.choose (hc_ex ℓ)
  have hcSpec : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∀ T : Set (ℤ × ℤ × ℕ), T.Infinite →
      (∀ s ∈ T, ¬ ((ℓ : ℤ) ∣ s.2.1) ∧ (ℓ : ℤ) ^ (s.2.2 + cFun ℓ) ∣ thueEval F s.1 s.2.1) →
      ∃ θ : ℤ_[ℓ], Polynomial.aeval θ F = 0 ∧
        {s : ℤ × ℤ × ℕ | s ∈ T ∧ ‖(s.1 : ℤ_[ℓ]) - θ * (s.2.1 : ℤ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (-(s.2.2 : ℤ))}.Infinite :=
    fun ℓ _ => Classical.choose_spec (hc_ex ℓ)
  let S_active : ℤ × ℤ → Finset ℕ := fun p =>
    S'.filter (fun ℓ => cFun ℓ < (thueEval F p.1 p.2).natAbs.factorization ℓ)
  obtain ⟨S₀, hS₀_mem, hT₁_inf⟩ := exists_infinite_fiber_finset T₀ hT₀_inf' S'.powerset S_active
    (fun p _ => Finset.mem_powerset.mpr (Finset.filter_subset _ _))
  let T₁ : Set (ℤ × ℤ) := {p ∈ T₀ | S_active p = S₀}
  have hS₀_sub : S₀ ⊆ S' := Finset.mem_powerset.mp hS₀_mem
  have hS₀_prime : ∀ ℓ ∈ S₀, ℓ.Prime := fun ℓ hℓ => hS'_prime ℓ (hS₀_sub hℓ)
  let kFun : ℕ → ℤ × ℤ → ℕ := fun ℓ p =>
    (thueEval F p.1 p.2).natAbs.factorization ℓ - cFun ℓ
  let C_hensel : ℕ := ∏ ℓ ∈ S', ℓ ^ (cFun ℓ)
  have hT₁_cond : ∀ ℓ ∈ S₀, ∀ p ∈ T₁,
      ¬ ((ℓ : ℤ) ∣ p.2) ∧ (ℓ : ℤ) ^ (kFun ℓ p + cFun ℓ) ∣ thueEval F p.1 p.2 := by
    intro ℓ hℓ p hp
    have hact : ℓ ∈ S_active p := by rw [hp.2]; exact hℓ
    have hlt : cFun ℓ < (thueEval F p.1 p.2).natAbs.factorization ℓ :=
      (Finset.mem_filter.mp hact).2
    have hpow_eq : kFun ℓ p + cFun ℓ = (thueEval F p.1 p.2).natAbs.factorization ℓ := by
      dsimp [kFun]
      omega
    have hℓ_p : ℓ.Prime := hS₀_prime ℓ hℓ
    have hdvd_nat : ℓ ^ (kFun ℓ p + cFun ℓ) ∣ (thueEval F p.1 p.2).natAbs := by
      rw [hpow_eq]
      exact (hℓ_p.pow_dvd_iff_le_factorization (hT₀_natAbs_ne p hp.1)).mpr le_rfl
    have hdvd_int : (ℓ : ℤ) ^ (kFun ℓ p + cFun ℓ) ∣ thueEval F p.1 p.2 := by
      exact_mod_cast Int.natCast_dvd.mpr hdvd_nat
    have hdvd_one : (ℓ : ℤ) ∣ thueEval F p.1 p.2 :=
      (dvd_pow_self (ℓ : ℤ) (by omega : kFun ℓ p + cFun ℓ ≠ 0)).trans hdvd_int
    exact ⟨not_dvd_y_of_prime_dvd_thueEval_monic hF_monic hℓ_p hp.1.1 hdvd_one, hdvd_int⟩
  have hT₁_natAbs_le : ∀ p ∈ T₁,
      (thueEval F p.1 p.2).natAbs ≤ C_hensel * ∏ ℓ ∈ S₀, ℓ ^ (kFun ℓ p) := by
    intro p hp
    let n : ℕ := (thueEval F p.1 p.2).natAbs
    have hn_prod : n = ∏ ℓ ∈ S', ℓ ^ (n.factorization ℓ) := hT₀_prod p hp.1
    have hn_eq : n = (∏ ℓ ∈ S' \ S₀, ℓ ^ (n.factorization ℓ)) *
        (∏ ℓ ∈ S₀, ℓ ^ (n.factorization ℓ)) := by
      calc n = ∏ ℓ ∈ S', ℓ ^ (n.factorization ℓ) := hn_prod
        _ = (∏ ℓ ∈ S' \ S₀, ℓ ^ (n.factorization ℓ)) *
              (∏ ℓ ∈ S₀, ℓ ^ (n.factorization ℓ)) := (Finset.prod_sdiff hS₀_sub).symm
    have htail_le : ∏ ℓ ∈ S' \ S₀, ℓ ^ (n.factorization ℓ) ≤ ∏ ℓ ∈ S' \ S₀, ℓ ^ (cFun ℓ) := by
      refine Finset.prod_le_prod fun ℓ hℓ => ?_
      have hmem_S' : ℓ ∈ S' := (Finset.mem_sdiff.mp hℓ).1
      have hnot_S₀ : ℓ ∉ S₀ := (Finset.mem_sdiff.mp hℓ).2
      rw [← hp.2] at hnot_S₀
      have hle_c : n.factorization ℓ ≤ cFun ℓ := by
        by_contra hgt
        exact hnot_S₀ (Finset.mem_filter.mpr ⟨hmem_S', Nat.lt_of_not_ge hgt⟩)
      exact Nat.pow_le_pow_right (hS'_prime ℓ hmem_S').pos hle_c
    have hhead_eq : ∏ ℓ ∈ S₀, ℓ ^ (n.factorization ℓ) =
        (∏ ℓ ∈ S₀, ℓ ^ (cFun ℓ)) * ∏ ℓ ∈ S₀, ℓ ^ (kFun ℓ p) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ℓ hℓ => ?_
      have hact : ℓ ∈ S_active p := by rw [hp.2]; exact hℓ
      have hlt : cFun ℓ < n.factorization ℓ := (Finset.mem_filter.mp hact).2
      have hsum_exp : cFun ℓ + kFun ℓ p = n.factorization ℓ := by
        dsimp [n, kFun] at hlt ⊢
        omega
      rw [← pow_add, hsum_exp]
    calc n = (∏ ℓ ∈ S' \ S₀, ℓ ^ (n.factorization ℓ)) * (∏ ℓ ∈ S₀, ℓ ^ (n.factorization ℓ)) := hn_eq
      _ ≤ (∏ ℓ ∈ S' \ S₀, ℓ ^ (cFun ℓ)) * ((∏ ℓ ∈ S₀, ℓ ^ (cFun ℓ)) * ∏ ℓ ∈ S₀, ℓ ^ (kFun ℓ p)) := by
          rw [hhead_eq]
          exact Nat.mul_le_mul_right _ htail_le
      _ = ((∏ ℓ ∈ S' \ S₀, ℓ ^ (cFun ℓ)) * ∏ ℓ ∈ S₀, ℓ ^ (cFun ℓ)) * ∏ ℓ ∈ S₀, ℓ ^ (kFun ℓ p) := by
          ring
      _ = C_hensel * ∏ ℓ ∈ S₀, ℓ ^ (kFun ℓ p) := by rw [Finset.prod_sdiff hS₀_sub]
  obtain ⟨T₂, hT₂_sub_T₁, hT₂_inf, hPadic⟩ :=
    exists_common_padic_roots_finset F cFun hcSpec kFun S₀ hS₀_prime T₁ hT₁_inf hT₁_cond
  obtain ⟨α, hα_inj, hα_root, hFC_norm⟩ := complex_root_factorization F hF_irr
  let d : ℕ := F.natDegree
  have hd_pos : 0 < d := by omega
  let iNearest : ℤ × ℤ → Fin d := fun p =>
    Classical.choose (Finset.exists_min_image Finset.univ
      (fun i : Fin d => ‖(p.1 : ℂ) / (p.2 : ℂ) - α i‖) ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩)
  obtain ⟨i₀, _, hT₂'_inf⟩ :=
    exists_infinite_fiber_finset T₂ hT₂_inf (Finset.univ : Finset (Fin d)) iNearest
      (fun _ _ => Finset.mem_univ _)
  let T₂' : Set (ℤ × ℤ) := {p ∈ T₂ | iNearest p = i₀}
  have hsep_pos : 0 < rootSepProd α i₀ := rootSepProd_pos hα_inj i₀
  let C_A : ℝ := max 1 ((C_hensel : ℝ) / rootSepProd α i₀)
  have hC_A_ge1 : 1 ≤ C_A := le_max_left _ _
  have hT₂'_dist : ∀ p ∈ T₂',
      ‖(p.1 : ℂ) / (p.2 : ℂ) - α i₀‖ * (p.2 : ℝ) ^ d ≤
        C_A * ∏ ℓ ∈ S₀, (ℓ : ℝ) ^ (kFun ℓ p) := by
    intro p hp
    have hp₁ : p ∈ T₁ := hT₂_sub_T₁ hp.1
    have hp₀ : p ∈ T₀ := hp₁.1
    have hi₀_min : ∀ j : Fin d, ‖(p.1 : ℂ) / (p.2 : ℂ) - α i₀‖ ≤ ‖(p.1 : ℂ) / (p.2 : ℂ) - α j‖ := by
      have hspec := (Classical.choose_spec (Finset.exists_min_image Finset.univ
        (fun i : Fin d => ‖(p.1 : ℂ) / (p.2 : ℂ) - α i‖) ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩)).2
      intro j
      have heq : iNearest p = i₀ := hp.2
      rw [← heq]
      exact hspec j (Finset.mem_univ j)
    let z : ℂ := (p.1 : ℂ) / (p.2 : ℂ)
    have hlead1 : ‖(F.leadingCoeff : ℂ)‖ = 1 := by
      rw [hF_monic.leadingCoeff, Int.cast_one, norm_one]
    have hmul_le : ‖z - α i₀‖ * rootSepProd α i₀ ≤ ‖(F.map (Int.castRingHom ℂ)).eval z‖ := by
      calc ‖z - α i₀‖ * rootSepProd α i₀
          ≤ ∏ j : Fin d, ‖z - α j‖ := mul_rootSepProd_le_prod_dist α i₀ z hi₀_min
        _ = ‖(F.leadingCoeff : ℂ)‖ * ∏ j : Fin d, ‖z - α j‖ := by rw [hlead1, one_mul]
        _ = ‖(F.map (Int.castRingHom ℂ)).eval z‖ := (hFC_norm z).symm
    have hyC_ne : (p.2 : ℂ) ≠ 0 := by
      have hy1 : 1 ≤ p.2 := hp₀.2.1
      exact_mod_cast (by omega : p.2 ≠ 0)
    have hcast_eq : ((thueEval F p.1 p.2 : ℤ) : ℂ) =
        (p.2 : ℂ) ^ d * (F.map (Int.castRingHom ℂ)).eval z :=
      cast_thueEval_eq_pow_mul_eval (K := ℂ) F p.1 p.2 hyC_ne
    have hy_nonneg : (0 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast (by linarith [hp₀.2.1] : 0 ≤ p.2)
    have hnorm_thue : |((thueEval F p.1 p.2 : ℤ) : ℝ)| =
        (p.2 : ℝ) ^ d * ‖(F.map (Int.castRingHom ℂ)).eval z‖ := by
      have hnorm := congrArg norm hcast_eq
      rw [Complex.norm_intCast, norm_mul, norm_pow, Complex.norm_intCast, abs_of_nonneg hy_nonneg] at hnorm
      exact hnorm
    have hnat_real : |((thueEval F p.1 p.2 : ℤ) : ℝ)| ≤
        (C_hensel : ℝ) * ∏ ℓ ∈ S₀, (ℓ : ℝ) ^ (kFun ℓ p) := by
      have hcast_abs : |((thueEval F p.1 p.2 : ℤ) : ℝ)| = ((thueEval F p.1 p.2).natAbs : ℝ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs (thueEval F p.1 p.2), Int.cast_natCast]
      rw [hcast_abs]
      exact_mod_cast hT₁_natAbs_le p hp₁
    have hprod_le : (‖z - α i₀‖ * (p.2 : ℝ) ^ d) * rootSepProd α i₀ ≤
        (C_hensel : ℝ) * ∏ ℓ ∈ S₀, (ℓ : ℝ) ^ (kFun ℓ p) := by
      calc (‖z - α i₀‖ * (p.2 : ℝ) ^ d) * rootSepProd α i₀
          = (p.2 : ℝ) ^ d * (‖z - α i₀‖ * rootSepProd α i₀) := by ring
        _ ≤ (p.2 : ℝ) ^ d * ‖(F.map (Int.castRingHom ℂ)).eval z‖ :=
            mul_le_mul_of_nonneg_left hmul_le (pow_nonneg hy_nonneg _)
        _ = |((thueEval F p.1 p.2 : ℤ) : ℝ)| := hnorm_thue.symm
        _ ≤ (C_hensel : ℝ) * ∏ ℓ ∈ S₀, (ℓ : ℝ) ^ (kFun ℓ p) := hnat_real
    have hdiv_le : ‖z - α i₀‖ * (p.2 : ℝ) ^ d ≤
        ((C_hensel : ℝ) / rootSepProd α i₀) * ∏ ℓ ∈ S₀, (ℓ : ℝ) ^ (kFun ℓ p) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hsep_pos]
      exact hprod_le
    exact hdiv_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Finset.prod_nonneg fun _ _ => by positivity))
  exact archimedean_binning_contradiction hSlab F hF_monic hF_irr hd M hM1 S₀ hS₀_prime
    T₂' hT₂'_inf
    (fun p hp => let hp₀ := (hT₂_sub_T₁ hp.1).1; ⟨hp₀.1, hp₀.2.1, hp₀.2.2.1⟩)
    (fun p hp => hT₀_ne p (hT₂_sub_T₁ hp.1).1)
    kFun cFun (fun ℓ hℓ p hp => (hT₁_cond ℓ hℓ p (hT₂_sub_T₁ hp.1)).2)
    (fun ℓ _ hℓ => let ⟨θ, hθr, hθd⟩ := hPadic ℓ hℓ; ⟨θ, hθr, fun p hp => hθd p hp.1⟩)
    (α i₀) (hα_root i₀) C_A hC_A_ge1 hT₂'_dist

/- ## Section 4: O3 Degree-2 Pell Control -/

private lemma thueEval_X_sq_sub_two (x y : ℤ) :
    thueEval (Polynomial.X ^ 2 - 2 : Polynomial ℤ) x y = x ^ 2 - 2 * y ^ 2 := by
  have h2 : (Polynomial.X ^ 2 - 2 : Polynomial ℤ) = Polynomial.X ^ 2 - Polynomial.C 2 := rfl
  have hdeg : (Polynomial.X ^ 2 - 2 : Polynomial ℤ).natDegree = 2 := by
    rw [h2, Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp
  dsimp [thueEval]
  rw [hdeg, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [Polynomial.coeff_X_pow]
  ring

/-- O3 degree-necessity control: at degree `2`, `X ^ 2 - 2` admits infinitely many
coprime wedge solutions `(x, y)` with `1 ≤ y`, `|x| ≤ 2 * y`, and `S = ∅`. -/
theorem o3_thue_mahler_core_needs_deg_ge_three :
    ¬ {p : ℤ × ℤ | IsCoprime p.1 p.2 ∧ 1 ≤ p.2 ∧ |p.1| ≤ (2 : ℤ) * p.2 ∧
      ∀ q : ℕ, q.Prime → q ∣ (thueEval (Polynomial.X ^ 2 - 2 : Polynomial ℤ) p.1 p.2).natAbs → q ∈ (∅ : Finset ℕ)}.Finite := by
  intro hfin
  have hinj : Function.Injective pellPair := fun a b hab =>
    pellPair_snd_strictMono.injective (congrArg Prod.snd hab)
  have hsub : Set.range pellPair ⊆
      {p : ℤ × ℤ | IsCoprime p.1 p.2 ∧ 1 ≤ p.2 ∧ |p.1| ≤ (2 : ℤ) * p.2 ∧
        ∀ q : ℕ, q.Prime → q ∣ (thueEval (Polynomial.X ^ 2 - 2 : Polynomial ℤ) p.1 p.2).natAbs → q ∈ (∅ : Finset ℕ)} := by
    rintro _ ⟨n, rfl⟩
    have hspec := pellPair_spec n
    have hpos := pellPair_pos n
    have hcop : IsCoprime (pellPair n).1 (pellPair n).2 :=
      ⟨(pellPair n).1, -2 * (pellPair n).2, by linear_combination hspec⟩
    have hle : |(pellPair n).1| ≤ (2 : ℤ) * (pellPair n).2 := by
      have hx_le : (pellPair n).1 ≤ (2 : ℤ) * (pellPair n).2 := by nlinarith [hspec, hpos.1, hpos.2]
      rwa [abs_of_pos hpos.1]
    have heval : thueEval (Polynomial.X ^ 2 - 2 : Polynomial ℤ) (pellPair n).1 (pellPair n).2 = 1 := by
      rw [thueEval_X_sq_sub_two]
      exact hspec
    refine ⟨hcop, by omega, hle, fun q hq hdvd => ?_⟩
    rw [heval] at hdvd
    exact False.elim (hq.not_dvd_one hdvd)
  exact (Set.infinite_range_of_injective hinj) (hfin.subset hsub)

end

end PiTower.Staging.W25TM2ThueMahlerCore
