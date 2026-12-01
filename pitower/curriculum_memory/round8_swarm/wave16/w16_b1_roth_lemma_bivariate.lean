import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Pochhammer

/-
# Two-Variable Roth Lemma

This module proves the bivariate Roth lemma `roth_lemma_bivariate` using
divided coordinate Hasse derivatives, minimal-rank decomposition over `Q`,
Wronskian separation, primitive integer scaling, Gauss's lemma, and
index calculus, together with two O3 hypothesis-necessity controls.
-/

namespace PiTower.Staging.W16B1RothLemmaBivariate

noncomputable section

open scoped Polynomial

/-- Shift of an integer multivariate polynomial by a real vector `x`. -/
def rothShift {m : ℕ} (P : MvPolynomial (Fin m) ℤ) (x : Fin m → ℝ) :
    MvPolynomial (Fin m) ℝ :=
  MvPolynomial.aeval (fun h => MvPolynomial.X h + MvPolynomial.C (x h)) P

/-- Roth index lower bound predicate at `x` with degree weights `r`. -/
def RothIndexGE {m : ℕ} (P : MvPolynomial (Fin m) ℤ) (x : Fin m → ℝ)
    (r : Fin m → ℕ) (t : ℝ) : Prop :=
  ∀ i : Fin m →₀ ℕ, (∑ h, (i h : ℝ) / (r h : ℝ)) < t → (rothShift P x).coeff i = 0

/- Section 1: Coordinate Hasse Derivatives and Index Calculus -/

/-- Divided `k`-th Hasse derivative of a multivariate polynomial along coordinate `h`. -/
def coordHasseDeriv {m : ℕ} {R : Type*} [CommSemiring R]
    (h : Fin m) (k : ℕ) (P : MvPolynomial (Fin m) R) : MvPolynomial (Fin m) R :=
  ∑ a ∈ P.support,
    if k ≤ a h then
      MvPolynomial.monomial (a - Finsupp.single h k) ((Nat.choose (a h) k : R) * P.coeff a)
    else 0

theorem coeff_coordHasseDeriv {m : ℕ} {R : Type*} [CommSemiring R]
    (h : Fin m) (k : ℕ) (P : MvPolynomial (Fin m) R) (i : Fin m →₀ ℕ) :
    (coordHasseDeriv h k P).coeff i =
      (Nat.choose (i h + k) k : R) * P.coeff (i + Finsupp.single h k) := by
  classical
  unfold coordHasseDeriv; rw [MvPolynomial.coeff_sum]
  have hterm : ∀ a : Fin m →₀ ℕ,
      (if k ≤ a h then
        MvPolynomial.monomial (a - Finsupp.single h k) ((Nat.choose (a h) k : R) * P.coeff a)
      else (0 : MvPolynomial (Fin m) R)).coeff i =
      if a = i + Finsupp.single h k then
        (Nat.choose (i h + k) k : R) * P.coeff (i + Finsupp.single h k) else 0 := by
    intro a; by_cases hle : k ≤ a h
    · by_cases ha : a = i + Finsupp.single h k
      · simp only [↓reduceIte, ha, Finsupp.add_apply, Finsupp.single_eq_same]
        rw [show i + Finsupp.single h k - Finsupp.single h k = i from by ext j; simp]; simp
      · simp only [hle, ha, ↓reduceIte, MvPolynomial.coeff_monomial]; split_ifs with hsub
        · exfalso; apply ha; rw [← hsub]; ext j
          by_cases hj : j = h
          · subst hj; simp [Nat.sub_add_cancel hle]
          · simp [hj]
        · rfl
    · simp only [hle, ↓reduceIte, AddMonoidAlgebra.coeff_zero]; by_cases ha : a = i + Finsupp.single h k
      · exfalso; apply hle; rw [ha]; simp
      · simp [ha]
  simp_rw [hterm]; rw [Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp hmem, mul_zero]

@[simp] theorem coordHasseDeriv_zero {m : ℕ} {R : Type*} [CommSemiring R]
    (h : Fin m) (P : MvPolynomial (Fin m) R) : coordHasseDeriv h 0 P = P := by
  ext i; simp [coeff_coordHasseDeriv]

theorem coordHasseDeriv_add {m : ℕ} {R : Type*} [CommSemiring R]
    (h : Fin m) (k : ℕ) (P Q : MvPolynomial (Fin m) R) :
    coordHasseDeriv h k (P + Q) = coordHasseDeriv h k P + coordHasseDeriv h k Q := by
  ext i; simp [coeff_coordHasseDeriv, mul_add]

theorem coordHasseDeriv_C_mul {m : ℕ} {R : Type*} [CommSemiring R]
    (h : Fin m) (k : ℕ) (r : R) (P : MvPolynomial (Fin m) R) :
    coordHasseDeriv h k (MvPolynomial.C r * P) = MvPolynomial.C r * coordHasseDeriv h k P := by
  ext i; simp only [coeff_coordHasseDeriv, MvPolynomial.coeff_C_mul]; ring

theorem coordHasseDeriv_sum {m : ℕ} {R : Type*} [CommSemiring R] {ι : Type*}
    (h : Fin m) (k : ℕ) (s : Finset ι) (f : ι → MvPolynomial (Fin m) R) :
    coordHasseDeriv h k (∑ u ∈ s, f u) = ∑ u ∈ s, coordHasseDeriv h k (f u) := by
  ext i; simp [coeff_coordHasseDeriv, Finset.mul_sum]

theorem coordHasseDeriv_map {m : ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (h : Fin m) (k : ℕ) (P : MvPolynomial (Fin m) R) :
    coordHasseDeriv h k (MvPolynomial.map φ P) = MvPolynomial.map φ (coordHasseDeriv h k P) := by
  ext i; simp [coeff_coordHasseDeriv, MvPolynomial.coeff_map]

theorem coordHasseDeriv_C_of_pos {m : ℕ} {R : Type*} [CommSemiring R]
    (h : Fin m) {k : ℕ} (hk : 0 < k) (r : R) : coordHasseDeriv h k (MvPolynomial.C r) = 0 := by
  ext i; rw [coeff_coordHasseDeriv, MvPolynomial.coeff_C]
  have hne : i + Finsupp.single h k ≠ 0 := fun hz => by
    have := congr_fun (congr_arg DFunLike.coe hz) h
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.zero_apply] at this; omega
  simp [hne.symm]

theorem coordHasseDeriv_mul_X_of_ne {m : ℕ} {R : Type*} [CommSemiring R]
    {h j : Fin m} (hjh : j ≠ h) (k : ℕ) (P : MvPolynomial (Fin m) R) :
    coordHasseDeriv h k (P * MvPolynomial.X j) = coordHasseDeriv h k P * MvPolynomial.X j := by
  classical
  ext i; rw [coeff_coordHasseDeriv, MvPolynomial.coeff_mul_X', MvPolynomial.coeff_mul_X']
  have hmem : j ∈ (i + Finsupp.single h k).support ↔ j ∈ i.support := by
    simp [Finsupp.mem_support_iff, hjh]
  split_ifs with h1 h2 h2
  · rw [coeff_coordHasseDeriv, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hjh.symm, tsub_zero]
    congr 2; ext t
    by_cases hth : t = h <;> by_cases htj : t = j <;> simp [hth, htj, hjh, hjh.symm]
  · exact absurd (hmem.mp h1) h2
  · exact absurd (hmem.mpr h2) h1
  · rw [mul_zero]

theorem coordHasseDeriv_succ_mul_X_self {m : ℕ} {R : Type*} [CommSemiring R]
    (h : Fin m) (k : ℕ) (P : MvPolynomial (Fin m) R) :
    coordHasseDeriv h (k + 1) (P * MvPolynomial.X h) =
      coordHasseDeriv h (k + 1) P * MvPolynomial.X h + coordHasseDeriv h k P := by
  classical
  ext i
  have hadd : i + Finsupp.single h (k + 1) = (i + Finsupp.single h k) + Finsupp.single h 1 := by
    ext t; by_cases ht : t = h <;> simp [ht, add_assoc]
  rw [coeff_coordHasseDeriv, hadd, MvPolynomial.coeff_mul_X]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, MvPolynomial.coeff_mul_X',
    coeff_coordHasseDeriv]
  by_cases hi0 : i h = 0
  · simp [show h ∉ i.support by simp [Finsupp.mem_support_iff, hi0], hi0]
  · have hmem : h ∈ i.support := by simp [Finsupp.mem_support_iff, hi0]
    have hstep1 : i - Finsupp.single h 1 + Finsupp.single h (k + 1) = i + Finsupp.single h k := by
      ext t; by_cases ht : t = h
      · subst ht; simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, Finsupp.add_apply]; omega
      · simp [ht]
    simp only [hmem, ↓reduceIte, hstep1, Finsupp.tsub_apply, Finsupp.single_eq_same]
    rw [show i h - 1 + (k + 1) = i h + k by omega, show i h + (k + 1) = (i h + k) + 1 by omega,
      Nat.choose_succ_succ (i h + k) k, Nat.cast_add, add_mul]
    ring

/-- Shift ring algebra endomorphism on `MvPolynomial (Fin m) R`. -/
def mvShift {m : ℕ} {R : Type*} [CommRing R] (x : Fin m → R) :
    MvPolynomial (Fin m) R →ₐ[R] MvPolynomial (Fin m) R :=
  MvPolynomial.aeval (fun h => MvPolynomial.X h + MvPolynomial.C (x h))

theorem rothShift_eq_mvShift_map {m : ℕ} (P : MvPolynomial (Fin m) ℤ) (x : Fin m → ℝ) :
    rothShift P x = mvShift x (MvPolynomial.map (Int.castRingHom ℝ) P) := by
  unfold rothShift mvShift
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X, hp]

theorem mvShift_coordHasseDeriv {m : ℕ} {R : Type*} [CommRing R]
    (x : Fin m → R) (h : Fin m) (k : ℕ) (P : MvPolynomial (Fin m) R) :
    mvShift x (coordHasseDeriv h k P) = coordHasseDeriv h k (mvShift x P) := by
  induction P using MvPolynomial.induction_on generalizing k with
  | C r => cases k with
    | zero => simp
    | succ k =>
      rw [coordHasseDeriv_C_of_pos h (Nat.succ_pos k), map_zero]
      simp only [mvShift, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      rw [coordHasseDeriv_C_of_pos h (Nat.succ_pos k)]
  | add p q hp hq => rw [coordHasseDeriv_add, map_add, map_add, coordHasseDeriv_add, hp, hq]
  | mul_X p j hp =>
    have hX : mvShift x (MvPolynomial.X j) = MvPolynomial.X j + MvPolynomial.C (x j) := by simp [mvShift]
    by_cases hjh : j = h
    · subst hjh; cases k with
      | zero => simp
      | succ k =>
        rw [coordHasseDeriv_succ_mul_X_self j k p, map_add, map_mul, hp (k + 1), hp k, map_mul,
          hX, mul_add (mvShift x p), coordHasseDeriv_add, coordHasseDeriv_succ_mul_X_self,
          mul_comm _ (MvPolynomial.C (x j)), coordHasseDeriv_C_mul, mul_comm (MvPolynomial.C (x j))]
        ring
    · rw [coordHasseDeriv_mul_X_of_ne hjh k p, map_mul, hp k, map_mul, hX,
        mul_add (mvShift x p), coordHasseDeriv_add, coordHasseDeriv_mul_X_of_ne hjh k,
        mul_comm _ (MvPolynomial.C (x j)), coordHasseDeriv_C_mul, mul_comm (MvPolynomial.C (x j))]
      ring

theorem rothShift_coordHasseDeriv {m : ℕ} (P : MvPolynomial (Fin m) ℤ)
    (x : Fin m → ℝ) (h : Fin m) (k : ℕ) :
    rothShift (coordHasseDeriv h k P) x = coordHasseDeriv h k (rothShift P x) := by
  rw [rothShift_eq_mvShift_map, rothShift_eq_mvShift_map, ← coordHasseDeriv_map, mvShift_coordHasseDeriv]

/-- Mixed divided Hasse derivative of order `(i, j)` on bivariate polynomials. -/
def hasseDeriv2 {R : Type*} [CommSemiring R] (i j : ℕ) (P : MvPolynomial (Fin 2) R) :
    MvPolynomial (Fin 2) R := coordHasseDeriv 0 i (coordHasseDeriv 1 j P)

theorem coeff_hasseDeriv2 {R : Type*} [CommSemiring R] (i j : ℕ)
    (P : MvPolynomial (Fin 2) R) (a : Fin 2 →₀ ℕ) :
    (hasseDeriv2 i j P).coeff a = (Nat.choose (a 0 + i) i : R) * (Nat.choose (a 1 + j) j : R) *
      P.coeff (a + Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j) := by
  unfold hasseDeriv2
  rw [coeff_coordHasseDeriv, coeff_coordHasseDeriv,
    show (a + Finsupp.single (0 : Fin 2) i) 1 = a 1 by simp, mul_assoc]

theorem hasseDeriv2_sum {R : Type*} [CommSemiring R] {ι : Type*} (i j : ℕ)
    (s : Finset ι) (f : ι → MvPolynomial (Fin 2) R) :
    hasseDeriv2 i j (∑ u ∈ s, f u) = ∑ u ∈ s, hasseDeriv2 i j (f u) := by
  unfold hasseDeriv2; rw [coordHasseDeriv_sum, coordHasseDeriv_sum]

theorem hasseDeriv2_map {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (i j : ℕ) (P : MvPolynomial (Fin 2) R) :
    hasseDeriv2 i j (MvPolynomial.map φ P) = MvPolynomial.map φ (hasseDeriv2 i j P) := by
  unfold hasseDeriv2; rw [coordHasseDeriv_map, coordHasseDeriv_map]

theorem rothShift_hasseDeriv2 (P : MvPolynomial (Fin 2) ℤ) (x : Fin 2 → ℝ) (i j : ℕ) :
    rothShift (hasseDeriv2 i j P) x = hasseDeriv2 i j (rothShift P x) := by
  unfold hasseDeriv2; rw [rothShift_coordHasseDeriv, rothShift_coordHasseDeriv]

theorem rothIndexGE_mono {m : ℕ} {P : MvPolynomial (Fin m) ℤ} {x : Fin m → ℝ}
    {r : Fin m → ℕ} {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) (hP : RothIndexGE P x r t₂) :
    RothIndexGE P x r t₁ := fun i hi => hP i (lt_of_lt_of_le hi h)

theorem rothIndexGE_zero {m : ℕ} (x : Fin m → ℝ) (r : Fin m → ℕ) (t : ℝ) :
    RothIndexGE 0 x r t := fun _ _ => by simp [rothShift]

theorem rothIndexGE_one {m : ℕ} (x : Fin m → ℝ) (r : Fin m → ℕ) :
    RothIndexGE 1 x r 0 := fun _ hi => absurd
  (Finset.sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (not_le.mpr hi)

theorem rothIndexGE_add {m : ℕ} {P Q : MvPolynomial (Fin m) ℤ} {x : Fin m → ℝ}
    {r : Fin m → ℕ} {t : ℝ} (hP : RothIndexGE P x r t) (hQ : RothIndexGE Q x r t) :
    RothIndexGE (P + Q) x r t := fun i hi => by
  have hp := hP i hi; have hq := hQ i hi; simp only [rothShift, map_add]
  change (rothShift P x + rothShift Q x).coeff i = 0
  rw [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, hp, hq, add_zero]

theorem rothIndexGE_zsmul {m : ℕ} (z : ℤ) {P : MvPolynomial (Fin m) ℤ} {x : Fin m → ℝ}
    {r : Fin m → ℕ} {t : ℝ} (hP : RothIndexGE P x r t) : RothIndexGE (z • P) x r t := fun i hi => by
  have hp := hP i hi
  have hshift : rothShift (z • P) x = MvPolynomial.C (z : ℝ) * rothShift P x := by
    simp [rothShift, zsmul_eq_mul]
  rw [hshift, MvPolynomial.coeff_C_mul, hp, mul_zero]

theorem rothIndexGE_sum {m : ℕ} {ι : Type*} {s : Finset ι}
    {f : ι → MvPolynomial (Fin m) ℤ} {x : Fin m → ℝ} {r : Fin m → ℕ} {t : ℝ}
    (hf : ∀ u ∈ s, RothIndexGE (f u) x r t) : RothIndexGE (∑ u ∈ s, f u) x r t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rothIndexGE_zero x r t
  | insert u s hu ih =>
    rw [Finset.sum_insert hu]
    exact rothIndexGE_add (hf u (Finset.mem_insert_self u s))
      (ih fun v hv => hf v (Finset.mem_insert_of_mem hv))

theorem rothIndexGE_mul {m : ℕ} {A B : MvPolynomial (Fin m) ℤ} {x : Fin m → ℝ}
    {r : Fin m → ℕ} {t₁ t₂ : ℝ} (hA : RothIndexGE A x r t₁) (hB : RothIndexGE B x r t₂) :
    RothIndexGE (A * B) x r (t₁ + t₂) := by
  classical
  intro i hi
  rw [show rothShift (A * B) x = rothShift A x * rothShift B x from by simp [rothShift],
    MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun ab hab => ?_
  have h1 : ab.1 + ab.2 = i := Finset.mem_antidiagonal.mp hab
  have hsum : (∑ h : Fin m, (i h : ℝ) / (r h : ℝ)) =
      (∑ h : Fin m, (ab.1 h : ℝ) / (r h : ℝ)) + (∑ h : Fin m, (ab.2 h : ℝ) / (r h : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun h _ => by
      have hij : i h = ab.1 h + ab.2 h := by rw [← h1]; rfl
      rw [hij, Nat.cast_add, add_div]
  by_cases ha : (∑ h : Fin m, (ab.1 h : ℝ) / (r h : ℝ)) < t₁
  · rw [hA ab.1 ha, zero_mul]
  · rw [hB ab.2 (by linarith), mul_zero]

theorem rothIndexGE_prod {m : ℕ} {ι : Type*} {s : Finset ι}
    {f : ι → MvPolynomial (Fin m) ℤ} {x : Fin m → ℝ} {r : Fin m → ℕ} {t : ι → ℝ}
    (hf : ∀ u ∈ s, RothIndexGE (f u) x r (t u)) :
    RothIndexGE (∏ u ∈ s, f u) x r (∑ u ∈ s, t u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rothIndexGE_one x r
  | insert u s hu ih =>
    rw [Finset.prod_insert hu, Finset.sum_insert hu]
    exact rothIndexGE_mul (hf u (Finset.mem_insert_self u s))
      (ih fun v hv => hf v (Finset.mem_insert_of_mem hv))

theorem rothIndexGE_hasseDeriv2 {P : MvPolynomial (Fin 2) ℤ} {x : Fin 2 → ℝ}
    {r : Fin 2 → ℕ} {η : ℝ} (hP : RothIndexGE P x r η) (i j : ℕ)
    (hr0 : 0 < r 0) (hr1 : 0 < r 1) :
    RothIndexGE (hasseDeriv2 i j P) x r (max 0 (η - (i : ℝ) / (r 0 : ℝ) - (j : ℝ) / (r 1 : ℝ))) := by
  intro a ha; rw [rothShift_hasseDeriv2, coeff_hasseDeriv2]
  have ha_nonneg : 0 ≤ ∑ h : Fin 2, (a h : ℝ) / (r h : ℝ) :=
    Finset.sum_nonneg fun h _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have ha' : ∑ h : Fin 2, (a h : ℝ) / (r h : ℝ) < η - (i : ℝ) / (r 0 : ℝ) - (j : ℝ) / (r 1 : ℝ) := by
    rcases le_total 0 (η - (i : ℝ) / (r 0 : ℝ) - (j : ℝ) / (r 1 : ℝ)) with hp | hn
    · rwa [max_eq_right hp] at ha
    · rw [max_eq_left hn] at ha; linarith
  have hsplit : (∑ h : Fin 2, ((a + Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j) h : ℝ) /
      (r h : ℝ)) = (∑ h : Fin 2, (a h : ℝ) / (r h : ℝ)) + (i : ℝ) / (r 0 : ℝ) + (j : ℝ) / (r 1 : ℝ) := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ite_true, ite_false, add_zero, Nat.cast_add]
    have h0 : (r 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr0.ne'
    have h1 : (r 1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr1.ne'
    ring
  rw [hP _ (by linarith), mul_zero]

theorem rothIndexGE_det {m k : ℕ} (M : Matrix (Fin k) (Fin k) (MvPolynomial (Fin m) ℤ))
    (x : Fin m → ℝ) (r : Fin m → ℕ) (t : Fin k → Fin k → ℝ) (T : ℝ)
    (hM : ∀ i j : Fin k, RothIndexGE (M i j) x r (t i j))
    (hT : ∀ σ : Equiv.Perm (Fin k), T ≤ ∑ u : Fin k, t (σ u) u) : RothIndexGE M.det x r T := by
  rw [Matrix.det_apply]; refine rothIndexGE_sum fun σ _ => ?_; rw [Units.smul_def]
  exact rothIndexGE_zsmul _ (rothIndexGE_mono (hT σ) (rothIndexGE_prod fun u _ => hM (σ u) u))

/- Section 2: Univariate Hasse Wronskian Nonvanishing -/

/-- Univariate Hasse Wronskian determinant of `k` polynomials over a commutative ring. -/
def hasseWronskian {R : Type*} [CommRing R] {k : ℕ} (f : Fin k → R[X]) : R[X] :=
  Matrix.det (Matrix.of fun i j : Fin k => Polynomial.hasseDeriv i.val (f j))

theorem chooseMatrix_det_ne_zero {K : Type*} [Field K] [CharZero K] {k : ℕ}
    {d : Fin k → ℕ} (hd : Function.Injective d) :
    (Matrix.of fun i j : Fin k => (Nat.choose (d j) i.val : K)).det ≠ 0 := by
  have hvand : (Matrix.vandermonde fun i : Fin k => (d i : K)).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr fun _ _ hij => hd (Nat.cast_injective hij)
  have hdet := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
    (fun i : Fin k => (d i : K)) (fun j : Fin k => descPochhammer K j.val)
    (fun i : Fin k => descPochhammer_natDegree K i.val) (fun i : Fin k => monic_descPochhammer K i.val)
  have hmat :
      (Matrix.of fun i j : Fin k => (descPochhammer K j.val).eval (d i : K)).det =
        (∏ i : Fin k, (Nat.factorial i.val : K)) *
          (Matrix.of fun i j : Fin k => (Nat.choose (d j) i.val : K)).det := by
    have htrans :
        Matrix.transpose (Matrix.of fun i j : Fin k => (descPochhammer K j.val).eval (d i : K)) =
          Matrix.of fun i j : Fin k => (Nat.factorial i.val : K) * (Nat.choose (d j) i.val : K) := by
      ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]
      rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    rw [← Matrix.det_transpose (Matrix.of fun i j : Fin k => (descPochhammer K j.val).eval (d i : K)),
      htrans]
    exact Matrix.det_mul_column (fun i : Fin k => (Nat.factorial i.val : K)) _
  rw [hdet, hmat] at hvand; exact right_ne_zero_of_mul hvand

private lemma coeff_mul_of_natDegree_le {R : Type*} [CommSemiring R]
    {p q : R[X]} {m n : ℕ} (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    (p * q).coeff (m + n) = p.coeff m * q.coeff n := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_single (m, n) (fun ab hab hne => ?_) (fun h => False.elim (h (Finset.mem_antidiagonal.mpr rfl)))
  have hsum : ab.1 + ab.2 = m + n := Finset.mem_antidiagonal.mp hab
  by_cases h1 : m < ab.1
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h1), zero_mul]
  · by_cases h2 : n < ab.2
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq h2), mul_zero]
    · exfalso; apply hne; ext <;> omega

private lemma natDegree_prod_le {R : Type*} [CommSemiring R] {ι : Type*}
    (s : Finset ι) (p : ι → R[X]) (m : ι → ℕ) (h : ∀ i ∈ s, (p i).natDegree ≤ m i) :
    (∏ i ∈ s, p i).natDegree ≤ ∑ i ∈ s, m i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact le_trans Polynomial.natDegree_mul_le (add_le_add (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

private lemma coeff_prod_of_natDegree_le {R : Type*} [CommSemiring R] {ι : Type*}
    (s : Finset ι) (p : ι → R[X]) (m : ι → ℕ) (h : ∀ i ∈ s, (p i).natDegree ≤ m i) :
    (∏ i ∈ s, p i).coeff (∑ i ∈ s, m i) = ∏ i ∈ s, (p i).coeff (m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi,
      coeff_mul_of_natDegree_le (h i (Finset.mem_insert_self i s))
        (natDegree_prod_le s p m fun j hj => h j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => h j (Finset.mem_insert_of_mem hj)]

theorem hasseWronskian_ne_zero_of_injective_natDegree {K : Type*} [Field K] [CharZero K]
    {k : ℕ} {f : Fin k → K[X]} (hne : ∀ j : Fin k, f j ≠ 0)
    (hinj : Function.Injective (fun j : Fin k => (f j).natDegree)) :
    hasseWronskian f ≠ 0 := by
  let d : Fin k → ℕ := fun j => (f j).natDegree
  let N : ℕ := (∑ j : Fin k, d j) - ∑ i : Fin k, i.val
  have hterm : ∀ σ : Equiv.Perm (Fin k),
      (∏ j : Fin k, Polynomial.hasseDeriv (σ j).val (f j)).coeff N =
        (∏ j : Fin k, (f j).leadingCoeff) * ∏ j : Fin k, (Nat.choose (d j) (σ j).val : K) := by
    intro σ
    by_cases hle : ∀ j : Fin k, (σ j).val ≤ d j
    · have hsum_deg : ∑ j : Fin k, (d j - (σ j).val) = N := by
        have hperm : ∑ j : Fin k, (σ j).val = ∑ i : Fin k, i.val := Equiv.sum_comp σ fun i => i.val
        have hadd : ∑ j : Fin k, (d j - (σ j).val) + ∑ j : Fin k, (σ j).val = ∑ j : Fin k, d j := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hle j)
        dsimp [N]; rw [← hperm, ← hadd, Nat.add_sub_cancel]
      rw [← hsum_deg, coeff_prod_of_natDegree_le Finset.univ _ (fun j => d j - (σ j).val)
        fun j _ => Polynomial.natDegree_hasseDeriv_le (f j) (σ j).val]
      have hfac : ∀ j : Fin k, (Polynomial.hasseDeriv (σ j).val (f j)).coeff (d j - (σ j).val) =
          (f j).leadingCoeff * (Nat.choose (d j) (σ j).val : K) := fun j => by
        rw [Polynomial.hasseDeriv_coeff, Nat.sub_add_cancel (hle j), ← Polynomial.coeff_natDegree, mul_comm]
      simp_rw [hfac, Finset.prod_mul_distrib]
    · push Not at hle; rcases hle with ⟨j₀, hj₀⟩
      have hcz : ∏ j : Fin k, (Nat.choose (d j) (σ j).val : K) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [Nat.choose_eq_zero_of_lt hj₀, Nat.cast_zero])
      rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (Polynomial.hasseDeriv_eq_zero_of_lt_natDegree _ _ hj₀),
        Polynomial.coeff_zero, hcz, mul_zero]
  have hcoeff : (hasseWronskian f).coeff N = (∏ j : Fin k, (f j).leadingCoeff) *
      (Matrix.of fun i j : Fin k => (Nat.choose (d j) i.val : K)).det := by
    unfold hasseWronskian; rw [Matrix.det_apply, Polynomial.finsetSum_coeff]
    have hdet : (Matrix.of fun i j : Fin k => (Nat.choose (d j) i.val : K)).det =
        ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : K) *
          ∏ j : Fin k, (Nat.choose (d j) (σ j).val : K) := by
      rw [Matrix.det_apply]
      exact Finset.sum_congr rfl fun σ _ => by rw [Units.smul_def, zsmul_eq_mul]; rfl
    rw [hdet, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Matrix.of_apply, Units.smul_def, zsmul_eq_mul, Polynomial.coeff_intCast_mul, hterm σ]
    ring
  intro hz; rw [hz, Polynomial.coeff_zero] at hcoeff
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => Polynomial.leadingCoeff_ne_zero.mpr (hne j))
    (chooseMatrix_det_ne_zero hinj) hcoeff.symm

theorem hasseWronskian_ne_zero {K : Type*} [Field K] [CharZero K] {k : ℕ}
    {f : Fin k → K[X]} (hli : LinearIndependent K f) : hasseWronskian f ≠ 0 := by
  suffices h : ∀ D : ℕ, ∀ g : Fin k → K[X],
      (∑ j : Fin k, (g j).natDegree) = D → LinearIndependent K g → hasseWronskian g ≠ 0 from
    h (∑ j : Fin k, (f j).natDegree) f rfl hli
  intro D
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    intro g hD hgli
    by_cases hinj : Function.Injective (fun j : Fin k => (g j).natDegree)
    · exact hasseWronskian_ne_zero_of_injective_natDegree (fun j => hgli.ne_zero j) hinj
    · unfold Function.Injective at hinj; push Not at hinj
      rcases hinj with ⟨a, b, hdeg_eq, hab⟩
      let c : K := -(g b).leadingCoeff / (g a).leadingCoeff
      let g' : Fin k → K[X] := Function.update g b (g b + Polynomial.C c * g a)
      have hgli' : LinearIndependent K g' := by
        rw [Fintype.linearIndependent_iff] at hgli ⊢
        intro α hsum j
        have hrew : (∑ u : Fin k, α u • g' u) =
            ∑ u : Fin k, (if u = a then α a + α b * c else α u) • g u := by
          have h1 : ∀ u : Fin k, α u • g' u =
              α u • g u + (if u = b then (α b * c) • g a else 0) := fun u => by
            by_cases hu : u = b
            · subst hu; simp only [g', Function.update_self, ↓reduceIte, smul_add, Polynomial.C_mul', smul_smul]
            · simp [g', hu]
          have h2 : ∀ u : Fin k, (if u = a then α a + α b * c else α u) • g u =
              α u • g u + (if u = a then (α b * c) • g a else 0) := fun u => by
            by_cases hu : u = a
            · subst hu; simp [add_smul]
            · simp [hu]
          simp_rw [h1, h2, Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
        rw [hrew] at hsum
        have hzero := hgli _ hsum
        have hb0 : α b = 0 := by simpa [hab.symm] using hzero b
        by_cases hj : j = a
        · subst hj; simpa [hb0] using hzero j
        · simpa [hj] using hzero j
      have hdeg_lt : (g' b).natDegree < (g b).natDegree := by
        have hcoeff_ge : ∀ n : ℕ, (g b).natDegree ≤ n → (g' b).coeff n = 0 := fun n hn => by
          dsimp [g']; rw [Function.update_self, Polynomial.coeff_add, Polynomial.coeff_C_mul]
          rcases eq_or_lt_of_le hn with rfl | hgt
          · rw [Polynomial.coeff_natDegree, ← hdeg_eq, Polynomial.coeff_natDegree]
            have ha_lead := Polynomial.leadingCoeff_ne_zero.mpr (hgli.ne_zero a)
            dsimp [c]; field_simp [ha_lead]; ring
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt,
              Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg_eq.symm ▸ hgt), mul_zero, add_zero]
        by_contra hnot
        exact Polynomial.leadingCoeff_ne_zero.mpr (hgli'.ne_zero b) (hcoeff_ge _ (not_lt.mp hnot))
      have hD' : ∑ j : Fin k, (g' j).natDegree < D := by
        rw [← hD, ← Finset.add_sum_erase Finset.univ (fun j => (g' j).natDegree) (Finset.mem_univ b),
          ← Finset.add_sum_erase Finset.univ (fun j => (g j).natDegree) (Finset.mem_univ b)]
        have hrest : ∑ j ∈ Finset.univ.erase b, (g' j).natDegree =
            ∑ j ∈ Finset.univ.erase b, (g j).natDegree :=
          Finset.sum_congr rfl fun j hj => by dsimp [g']; rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hrest]; exact Nat.add_lt_add_right hdeg_lt _
      have hdet_eq : hasseWronskian g' = hasseWronskian g := by
        unfold hasseWronskian
        let A := Matrix.of fun i j : Fin k => Polynomial.hasseDeriv i.val (g j)
        have hmat : Matrix.of (fun i j : Fin k => Polynomial.hasseDeriv i.val (g' j)) =
            Matrix.updateCol A b (fun i => A i b + Polynomial.C c • A i a) := by
          ext i j; by_cases hjb : j = b
          · subst hjb; simp only [A, Matrix.of_apply, Matrix.updateCol_self, g', Function.update_self,
              map_add, Polynomial.C_mul', LinearMap.map_smul, smul_eq_mul]
          · simp only [A, Matrix.of_apply, Matrix.updateCol_ne hjb, g', Function.update_of_ne hjb]
        rw [hmat, Matrix.det_updateCol_add_smul_self A (Ne.symm hab) (Polynomial.C c)]
      rw [← hdet_eq]; exact ih _ hD' g' rfl hgli'

/- Section 3: Gate 1 Minimal-Rank Decomposition and Wronskian Separation -/

/-- Embed univariate polynomials into the first variable `X_0` of `MvPolynomial (Fin 2) R`. -/
def embed0 {R : Type*} [CommSemiring R] : R[X] →+* MvPolynomial (Fin 2) R :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)

/-- Embed univariate polynomials into the second variable `X_1` of `MvPolynomial (Fin 2) R`. -/
def embed1 {R : Type*} [CommSemiring R] : R[X] →+* MvPolynomial (Fin 2) R :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1)

private lemma fin2_eq_single_add (a : Fin 2 →₀ ℕ) :
    a = Finsupp.single (0 : Fin 2) (a 0) + Finsupp.single (1 : Fin 2) (a 1) := by
  ext h; fin_cases h <;> simp

theorem coeff_embed0_mul_embed1 {R : Type*} [CommSemiring R]
    (f g : R[X]) (a : Fin 2 →₀ ℕ) :
    (embed0 f * embed1 g).coeff a = f.coeff (a 0) * g.coeff (a 1) := by
  induction f using Polynomial.induction_on' generalizing g with
  | add p q hp hq =>
    simp only [map_add, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, hp, hq]
  | monomial m r =>
    induction g using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, hp, hq]
    | monomial n s =>
      have hm0 : embed0 (Polynomial.monomial m r) =
          MvPolynomial.monomial (Finsupp.single (0 : Fin 2) m) r := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        simp [embed0, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial]
      have hm1 : embed1 (Polynomial.monomial n s) =
          MvPolynomial.monomial (Finsupp.single (1 : Fin 2) n) s := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        simp [embed1, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial]
      rw [hm0, hm1, MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial,
        Polynomial.coeff_monomial, Polynomial.coeff_monomial]
      by_cases hm : m = a 0
      · by_cases hn : n = a 1
        · subst hm; subst hn; rw [← fin2_eq_single_add a]; simp
        · simp [show Finsupp.single (0 : Fin 2) m + Finsupp.single (1 : Fin 2) n ≠ a from
            fun h => hn (by rw [← h]; simp), hn]
      · simp [show Finsupp.single (0 : Fin 2) m + Finsupp.single (1 : Fin 2) n ≠ a from
          fun h => hm (by rw [← h]; simp), hm]

theorem embed0_map {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (f : R[X]) : MvPolynomial.map φ (embed0 f) = embed0 (f.map φ) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | monomial n r => simp [← Polynomial.C_mul_X_pow_eq_monomial, embed0, MvPolynomial.map_C]

theorem embed1_map {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (g : R[X]) : MvPolynomial.map φ (embed1 g) = embed1 (g.map φ) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | monomial n r => simp [← Polynomial.C_mul_X_pow_eq_monomial, embed1, MvPolynomial.map_C]

theorem hasseDeriv2_embed0_mul_embed1 {R : Type*} [CommSemiring R]
    (i j : ℕ) (f g : R[X]) :
    hasseDeriv2 i j (embed0 f * embed1 g) =
      embed0 (Polynomial.hasseDeriv i f) * embed1 (Polynomial.hasseDeriv j g) := by
  ext a
  rw [coeff_hasseDeriv2, coeff_embed0_mul_embed1, coeff_embed0_mul_embed1,
    Polynomial.hasseDeriv_coeff, Polynomial.hasseDeriv_coeff,
    show (a + Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j) 0 = a 0 + i by simp,
    show (a + Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j) 1 = a 1 + j by simp]
  ring

/-- Existence of a separated rank-`k` decomposition `sum_{u < k} f_u(X_0) g_u(X_1)` over `Q`. -/
def HasRankDecomp (Q : MvPolynomial (Fin 2) ℚ) (k : ℕ) : Prop :=
  ∃ f g : Fin k → ℚ[X], Q = ∑ u : Fin k, embed0 (f u) * embed1 (g u)

theorem hasRankDecomp_of_degreeOf_le (Q : MvPolynomial (Fin 2) ℚ) (r0 r1 : ℕ)
    (hr0 : Q.degreeOf 0 ≤ r0) (hr1 : Q.degreeOf 1 ≤ r1) : HasRankDecomp Q (r1 + 1) := by
  let g : Fin (r1 + 1) → ℚ[X] := fun v => Polynomial.X ^ v.val
  let f : Fin (r1 + 1) → ℚ[X] := fun v => ∑ u ∈ Finset.range (r0 + 1),
    Polynomial.C (Q.coeff (Finsupp.single (0 : Fin 2) u + Finsupp.single (1 : Fin 2) v.val)) *
      Polynomial.X ^ u
  refine ⟨f, g, ?_⟩; ext a; rw [MvPolynomial.coeff_sum]; simp_rw [coeff_embed0_mul_embed1]
  by_cases ha1 : r1 < a 1
  · rw [MvPolynomial.notMem_support_iff.mp (MvPolynomial.notMem_support_of_degreeOf_lt 1 (hr1.trans_lt ha1))]
    exact (Finset.sum_eq_zero fun v _ => by simp [g, Polynomial.coeff_X_pow, show a 1 ≠ v.val by omega]).symm
  · let v₀ : Fin (r1 + 1) := ⟨a 1, Nat.lt_succ_of_le (Nat.le_of_not_lt ha1)⟩
    rw [Finset.sum_eq_single v₀]
    · simp only [g, v₀, Polynomial.coeff_X_pow, ↓reduceIte, mul_one, f, Polynomial.finsetSum_coeff,
        Polynomial.coeff_C_mul_X_pow]
      by_cases ha0 : r0 < a 0
      · rw [MvPolynomial.notMem_support_iff.mp (MvPolynomial.notMem_support_of_degreeOf_lt 0 (hr0.trans_lt ha0))]
        exact (Finset.sum_eq_zero fun u hu => by
          rw [Finset.mem_range] at hu; simp [show a 0 ≠ u by omega]).symm
      · rw [Finset.sum_eq_single (a 0)]
        · simp [← fin2_eq_single_add a]
        · intro u _ hune; simp [Ne.symm hune]
        · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_not_lt ha0))) hn
    · intro v _ hvne; simp [g, Polynomial.coeff_X_pow, show a 1 ≠ v.val from fun h => hvne (Fin.ext h.symm)]
    · intro hn; exact absurd (Finset.mem_univ v₀) hn

private lemma shrink_rank_aux {k' : ℕ} {Q : MvPolynomial (Fin 2) ℚ}
    (eA eB : ℚ[X] →+* MvPolynomial (Fin 2) ℚ)
    (hC : ∀ q : ℚ, eA (Polynomial.C q) = eB (Polynomial.C q))
    {f g : Fin (k' + 1) → ℚ[X]} (hQ : Q = ∑ u : Fin (k' + 1), eA (f u) * eB (g u))
    {c : Fin (k' + 1) → ℚ} (hc : ∑ u : Fin (k' + 1), c u • f u = 0)
    (u₀ : Fin (k' + 1)) (hu₀ : c u₀ ≠ 0) :
    ∃ f' g' : Fin k' → ℚ[X], Q = ∑ v : Fin k', eA (f' v) * eB (g' v) := by
  let f' : Fin k' → ℚ[X] := fun v => f (u₀.succAbove v)
  let g' : Fin k' → ℚ[X] := fun v =>
    g (u₀.succAbove v) - Polynomial.C (c (u₀.succAbove v) / c u₀) * g u₀
  refine ⟨f', g', ?_⟩
  have hf₀ : f u₀ = ∑ v : Fin k', (-(c (u₀.succAbove v) / c u₀)) • f (u₀.succAbove v) := by
    have hsplit : c u₀ • f u₀ + ∑ v : Fin k', c (u₀.succAbove v) • f (u₀.succAbove v) = 0 := by
      rwa [← Fin.sum_univ_succAbove (fun u => c u • f u) u₀]
    have hinv := congr_arg (fun p : ℚ[X] => (c u₀)⁻¹ • p) (eq_neg_of_add_eq_zero_left hsplit)
    simp only [smul_smul, inv_mul_cancel₀ hu₀, one_smul, smul_neg, Finset.smul_sum] at hinv
    rw [hinv, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v _ => by rw [← neg_smul]; congr 1; ring
  rw [hQ, Fin.sum_univ_succAbove (fun u => eA (f u) * eB (g u)) u₀, hf₀, map_sum, Finset.sum_mul]
  have hterm : (∑ v : Fin k', eA ((-(c (u₀.succAbove v) / c u₀)) • f (u₀.succAbove v)) * eB (g u₀)) =
      ∑ v : Fin k', -(eA (f (u₀.succAbove v)) *
        (eA (Polynomial.C (c (u₀.succAbove v) / c u₀)) * eB (g u₀))) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Polynomial.smul_eq_C_mul, Polynomial.C_neg, map_mul, map_neg, neg_mul, neg_mul]; ring
  rw [hterm, add_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  dsimp [f', g']; simp only [map_sub, map_mul, mul_sub, hC]; ring

private lemma min_rank_li {Q : MvPolynomial (Fin 2) ℚ} {k : ℕ}
    (hk : HasRankDecomp Q k) (hmin : ∀ m < k, ¬ HasRankDecomp Q m) (hQ : Q ≠ 0) :
    1 ≤ k ∧ ∃ f g : Fin k → ℚ[X], Q = ∑ u : Fin k, embed0 (f u) * embed1 (g u) ∧
      LinearIndependent ℚ f ∧ LinearIndependent ℚ g := by
  cases k with
  | zero => exfalso; rcases hk with ⟨f, g, h0⟩; simp at h0; exact hQ h0
  | succ k' =>
    rcases hk with ⟨f, g, hfg⟩
    refine ⟨Nat.succ_pos k', f, g, hfg, ?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]; intro c hc u₀; by_contra hu₀
      exact hmin k' (Nat.lt_succ_self k')
        (shrink_rank_aux embed0 embed1 (fun q => by simp [embed0, embed1]) hfg hc u₀ hu₀)
    · rw [Fintype.linearIndependent_iff]; intro c hc u₀; by_contra hu₀
      have hfg_swap : Q = ∑ u : Fin (k' + 1), embed1 (g u) * embed0 (f u) := by
        rw [hfg]; exact Finset.sum_congr rfl fun u _ => mul_comm _ _
      obtain ⟨g', f', hres⟩ :=
        shrink_rank_aux embed1 embed0 (fun q => by simp [embed0, embed1]) hfg_swap hc u₀ hu₀
      exact hmin k' (Nat.lt_succ_self k') ⟨f', g', by rw [hres]; exact Finset.sum_congr rfl fun v _ => mul_comm _ _⟩

theorem exists_min_rank_decomp (P : MvPolynomial (Fin 2) ℤ) (r : Fin 2 → ℕ)
    (hP : P ≠ 0) (hdeg : ∀ h : Fin 2, P.degreeOf h ≤ r h) :
    ∃ (k : ℕ) (f g : Fin k → ℚ[X]), 1 ≤ k ∧ k ≤ r 1 + 1 ∧
      MvPolynomial.map (Int.castRingHom ℚ) P = ∑ u : Fin k, embed0 (f u) * embed1 (g u) ∧
      LinearIndependent ℚ f ∧ LinearIndependent ℚ g := by
  classical
  let Q : MvPolynomial (Fin 2) ℚ := MvPolynomial.map (Int.castRingHom ℚ) P
  have hQne : Q ≠ 0 := fun h0 => hP <|
    MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (h0.trans (map_zero _).symm)
  have hdegQ : ∀ h : Fin 2, Q.degreeOf h ≤ r h := fun h => MvPolynomial.degreeOf_le_iff.mpr fun a ha =>
    MvPolynomial.degreeOf_le_iff.mp (hdeg h) a (MvPolynomial.support_map_subset (Int.castRingHom ℚ) P ha)
  have hex : ∃ k : ℕ, HasRankDecomp Q k :=
    ⟨r 1 + 1, hasRankDecomp_of_degreeOf_le Q (r 0) (r 1) (hdegQ 0) (hdegQ 1)⟩
  obtain ⟨hk1, f, g, hfg, hli_f, hli_g⟩ := min_rank_li (Nat.find_spec hex) (fun m hm => Nat.find_min hex hm) hQne
  exact ⟨Nat.find hex, f, g, hk1,
    Nat.find_min' hex (hasRankDecomp_of_degreeOf_le Q (r 0) (r 1) (hdegQ 0) (hdegQ 1)), hfg, hli_f, hli_g⟩

/-- Integer bivariate Hasse Wronskian determinant of order `k`. -/
def wronskianPoly (k : ℕ) (P : MvPolynomial (Fin 2) ℤ) : MvPolynomial (Fin 2) ℤ :=
  Matrix.det (Matrix.of fun i j : Fin k => hasseDeriv2 i.val j.val P)

theorem wronskianPoly_map_eq_embed0_mul_embed1 (k : ℕ) (P : MvPolynomial (Fin 2) ℤ)
    (f g : Fin k → ℚ[X])
    (hPQ : MvPolynomial.map (Int.castRingHom ℚ) P = ∑ u : Fin k, embed0 (f u) * embed1 (g u)) :
    MvPolynomial.map (Int.castRingHom ℚ) (wronskianPoly k P) =
      embed0 (hasseWronskian f) * embed1 (hasseWronskian g) := by
  unfold wronskianPoly; rw [RingHom.map_det, RingHom.mapMatrix_apply]
  let A : Matrix (Fin k) (Fin k) (MvPolynomial (Fin 2) ℚ) :=
    Matrix.of fun i u : Fin k => embed0 (Polynomial.hasseDeriv i.val (f u))
  let B : Matrix (Fin k) (Fin k) (MvPolynomial (Fin 2) ℚ) :=
    Matrix.of fun u j : Fin k => embed1 (Polynomial.hasseDeriv j.val (g u))
  have hmat : (Matrix.of fun i j : Fin k => hasseDeriv2 i.val j.val P).map
      (MvPolynomial.map (Int.castRingHom ℚ)) = A * B := by
    ext i j; simp only [Matrix.map_apply, Matrix.of_apply, Matrix.mul_apply, A, B]
    rw [← hasseDeriv2_map, hPQ, hasseDeriv2_sum]; simp_rw [hasseDeriv2_embed0_mul_embed1]
  rw [hmat, Matrix.det_mul]
  have hA : A.det = embed0 (hasseWronskian f) := by
    unfold hasseWronskian; rw [RingHom.map_det, RingHom.mapMatrix_apply]; congr 1
  have hB : B.det = embed1 (hasseWronskian g) := by
    rw [← Matrix.det_transpose B]; unfold hasseWronskian; rw [RingHom.map_det, RingHom.mapMatrix_apply]; congr 1
  rw [hA, hB]

private lemma clear_rat_poly_to_primitive (U : ℚ[X]) (hU : U ≠ 0) :
    ∃ (c : ℚ) (U₀ : ℤ[X]), c ≠ 0 ∧ U₀.IsPrimitive ∧ U₀ ≠ 0 ∧
      U = Polynomial.C c * U₀.map (Int.castRingHom ℚ) := by
  let D : ℕ := ∏ i ∈ Finset.range (U.natDegree + 1), (U.coeff i).den
  have hD_pos : 1 ≤ D := Finset.prod_pos fun i _ => (U.coeff i).pos
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let U_Z : ℤ[X] := ∑ i ∈ Finset.range (U.natDegree + 1),
    Polynomial.C ((U.coeff i).num * ((D / (U.coeff i).den : ℕ) : ℤ)) * Polynomial.X ^ i
  have hU_Z_map : U_Z.map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * U := by
    ext n; rw [Polynomial.coeff_map, eq_intCast, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hn
    · have hden_ne : ((U.coeff n).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (U.coeff n).den_nz
      have hmul : ((D / (U.coeff n).den : ℕ) : ℚ) * ((U.coeff n).den : ℚ) = (D : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hn))
      have hq : ((U.coeff n).num : ℚ) = U.coeff n * ((U.coeff n).den : ℚ) :=
        (div_eq_iff hden_ne).mp (U.coeff n).num_div_den
      change (((U.coeff n).num * ((D / (U.coeff n).den : ℕ) : ℤ) : ℤ) : ℚ) = (D : ℚ) * U.coeff n
      rw [Int.cast_mul, Int.cast_natCast, hq, mul_assoc, mul_comm ((U.coeff n).den : ℚ) _, hmul, mul_comm]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : U.natDegree < n), mul_zero, Int.cast_zero]
  have hU_Z_ne : U_Z ≠ 0 := fun hz => by
    rw [hz, Polynomial.map_zero] at hU_Z_map
    rcases mul_eq_zero.mp hU_Z_map.symm with hC0 | hU0
    · exact hD_ne (Polynomial.C_eq_zero.mp hC0)
    · exact hU hU0
  have hmap := congr_arg (Polynomial.map (Int.castRingHom ℚ)) (Polynomial.eq_C_content_mul_primPart U_Z)
  rw [hU_Z_map, Polynomial.map_mul, Polynomial.map_C, eq_intCast] at hmap
  refine ⟨(U_Z.content : ℚ) / (D : ℚ), U_Z.primPart,
    div_ne_zero (Int.cast_ne_zero.mpr (mt Polynomial.content_eq_zero_iff.mp hU_Z_ne)) hD_ne,
    Polynomial.isPrimitive_primPart U_Z, Polynomial.primPart_ne_zero U_Z, ?_⟩
  have hC : U = Polynomial.C ((D : ℚ)⁻¹) * (Polynomial.C (D : ℚ) * U) := by
    rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hD_ne, Polynomial.C_1, one_mul]
  rw [hC, hmap, ← mul_assoc, ← Polynomial.C_mul, inv_mul_eq_div]

theorem wronskianPoly_primitive_factorization (P : MvPolynomial (Fin 2) ℤ) (r : Fin 2 → ℕ)
    (hP : P ≠ 0) (hdeg : ∀ h : Fin 2, P.degreeOf h ≤ r h) :
    ∃ (k : ℕ) (c : ℤ) (U₀ V₀ : ℤ[X]), 1 ≤ k ∧ k ≤ r 1 + 1 ∧ c ≠ 0 ∧ U₀ ≠ 0 ∧ V₀ ≠ 0 ∧
      wronskianPoly k P = MvPolynomial.C c * (embed0 U₀ * embed1 V₀) := by
  obtain ⟨k, f, g, hk1, hkr, hPQ, hli_f, hli_g⟩ := exists_min_rank_decomp P r hP hdeg
  obtain ⟨cU, U₀, hcU_ne, hU₀_prim, hU₀_ne, hU_eq⟩ :=
    clear_rat_poly_to_primitive (hasseWronskian f) (hasseWronskian_ne_zero hli_f)
  obtain ⟨cV, V₀, hcV_ne, hV₀_prim, hV₀_ne, hV_eq⟩ :=
    clear_rat_poly_to_primitive (hasseWronskian g) (hasseWronskian_ne_zero hli_g)
  let F := wronskianPoly k P; let cQ : ℚ := cU * cV
  have hcQ_ne : cQ ≠ 0 := mul_ne_zero hcU_ne hcV_ne
  have hF_map : MvPolynomial.map (Int.castRingHom ℚ) F =
      MvPolynomial.C cQ * MvPolynomial.map (Int.castRingHom ℚ) (embed0 U₀ * embed1 V₀) := by
    have hsep := wronskianPoly_map_eq_embed0_mul_embed1 k P f g hPQ
    rw [hU_eq, hV_eq, map_mul, map_mul] at hsep
    simp only [map_mul, embed0_map, embed1_map]; rw [hsep]
    have hC0 : embed0 (Polynomial.C cU) = MvPolynomial.C cU := by simp [embed0]
    have hC1 : embed1 (Polynomial.C cV) = MvPolynomial.C cV := by simp [embed1]
    rw [hC0, hC1]; dsimp [cQ]; rw [MvPolynomial.C_mul]; ring
  have hden_dvd : ∀ i j : ℕ, (cQ.den : ℤ) ∣ U₀.coeff i * V₀.coeff j := by
    intro i j; let a : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j
    have hcoeff := congr_arg (fun Q : MvPolynomial (Fin 2) ℚ => Q.coeff a) hF_map
    rw [MvPolynomial.coeff_map, eq_intCast, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map,
      coeff_embed0_mul_embed1, eq_intCast, show a 0 = i by simp [a], show a 1 = j by simp [a]] at hcoeff
    have hmul : (((cQ.den : ℤ) * F.coeff a : ℤ) : ℚ) = ((cQ.num * (U₀.coeff i * V₀.coeff j) : ℤ) : ℚ) := by
      rw [Int.cast_mul, Int.cast_natCast, hcoeff, ← mul_assoc, mul_comm (cQ.den : ℚ) cQ,
        Rat.mul_den_eq_num cQ, ← Int.cast_mul]
    have hcop : IsCoprime (cQ.den : ℤ) cQ.num := by
      rw [← Int.natAbs_natCast cQ.den]; exact Int.isCoprime_iff_nat_coprime.mpr cQ.reduced.symm
    exact hcop.dvd_of_dvd_mul_left ⟨F.coeff a, Int.cast_injective hmul.symm⟩
  have hden_one : cQ.den = 1 := by
    by_contra hne1
    let p : ℕ := cQ.den.minFac
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (Nat.minFac_prime hne1)
    have hp_prod : ∀ i j : ℕ, (p : ℤ) ∣ U₀.coeff i * V₀.coeff j :=
      fun i j => dvd_trans (Int.natCast_dvd_natCast.mpr cQ.den.minFac_dvd) (hden_dvd i j)
    have hor : (∀ i : ℕ, (p : ℤ) ∣ U₀.coeff i) ∨ (∀ j : ℕ, (p : ℤ) ∣ V₀.coeff j) := by
      by_cases hU_all : ∀ i : ℕ, (p : ℤ) ∣ U₀.coeff i
      · exact Or.inl hU_all
      · right; push Not at hU_all; rcases hU_all with ⟨i₀, hi₀⟩
        exact fun j => (hp_int.dvd_or_dvd (hp_prod i₀ j)).resolve_left hi₀
    rcases hor with hU_dvd | hV_dvd
    · exact hp_int.not_isUnit ((Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hU₀_prim) (p : ℤ)
        ((Polynomial.C_dvd_iff_dvd_coeff (p : ℤ) U₀).mpr hU_dvd))
    · exact hp_int.not_isUnit ((Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hV₀_prim) (p : ℤ)
        ((Polynomial.C_dvd_iff_dvd_coeff (p : ℤ) V₀).mpr hV_dvd))
  let c : ℤ := cQ.num
  have hc_int : cQ = (c : ℚ) := by conv_lhs => rw [← Rat.num_div_den cQ, hden_one]; simp
  refine ⟨k, c, U₀, V₀, hk1, hkr, fun h0 => hcQ_ne (by rw [hc_int, h0, Int.cast_zero]), hU₀_ne, hV₀_ne, ?_⟩
  apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [hF_map, hc_int]; simp only [map_mul, MvPolynomial.map_C]; rfl

theorem wronskianPoly_leading_bound {k : ℕ} {c : ℤ} {U₀ V₀ : ℤ[X]}
    {P : MvPolynomial (Fin 2) ℤ} (hc : c ≠ 0)
    (hF : wronskianPoly k P = MvPolynomial.C c * (embed0 U₀ * embed1 V₀)) :
    (|U₀.leadingCoeff| : ℝ) * (|V₀.leadingCoeff| : ℝ) ≤
      (|(wronskianPoly k P).coeff
        (Finsupp.single (0 : Fin 2) U₀.natDegree + Finsupp.single (1 : Fin 2) V₀.natDegree)| : ℝ) := by
  let a := Finsupp.single (0 : Fin 2) U₀.natDegree + Finsupp.single (1 : Fin 2) V₀.natDegree
  rw [hF, MvPolynomial.coeff_C_mul, coeff_embed0_mul_embed1]
  change (|U₀.leadingCoeff| : ℝ) * (|V₀.leadingCoeff| : ℝ) ≤
    (|(c * (U₀.coeff (a 0) * V₀.coeff (a 1)) : ℤ)| : ℝ)
  rw [show a 0 = U₀.natDegree by simp [a], show a 1 = V₀.natDegree by simp [a],
    Polynomial.coeff_natDegree, Polynomial.coeff_natDegree]
  push_cast; rw [abs_mul, abs_mul]
  have hc1 : (1 : ℝ) ≤ |(c : ℝ)| := by exact_mod_cast Int.one_le_abs hc
  simpa using mul_le_mul_of_nonneg_right hc1 (show 0 ≤ |(U₀.leadingCoeff : ℝ)| * |(V₀.leadingCoeff : ℝ)| by positivity)

/- Section 4: Gate 2 Gauss Lemma, Shift Multiplicity, and Coefficient Bound -/

private lemma gauss_dvd_leadingCoeff (U₀ : ℤ[X]) (hU₀ : U₀ ≠ 0) (p : ℤ) (q s : ℕ)
    (hq : 1 ≤ q) (hcop : IsCoprime p (q : ℤ))
    (hdvd_rat : (Polynomial.X - Polynomial.C ((p : ℚ) / (q : ℚ))) ^ s ∣
      U₀.map (Int.castRingHom ℚ)) :
    (q : ℝ) ^ s ≤ (|U₀.leadingCoeff| : ℝ) := by
  let xQ : ℚ := (p : ℚ) / (q : ℚ)
  let L : ℤ[X] := Polynomial.C (q : ℤ) * Polynomial.X - Polynomial.C p
  have hL_prim : L.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    have h0 : r ∣ L.coeff 0 := (Polynomial.C_dvd_iff_dvd_coeff r L).mp hr 0
    have h1 : r ∣ L.coeff 1 := (Polynomial.C_dvd_iff_dvd_coeff r L).mp hr 1
    have hc0 : L.coeff 0 = -p := by
      dsimp [L]; rw [Polynomial.coeff_C_mul_X, Polynomial.coeff_C]; simp
    have hc1 : L.coeff 1 = (q : ℤ) := by
      dsimp [L]; rw [Polynomial.coeff_C_mul_X, Polynomial.coeff_C]; simp
    rw [hc0, dvd_neg] at h0; rw [hc1] at h1
    exact hcop.isUnit_of_dvd' h0 h1
  have hLs_prim_all : ∀ m : ℕ, (L ^ m).IsPrimitive := fun m => by
    induction m with
    | zero => simp [Polynomial.isPrimitive_one]
    | succ n ih => rw [pow_succ]; exact ih.mul hL_prim
  have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hL_map : L.map (Int.castRingHom ℚ) = Polynomial.C (q : ℚ) * (Polynomial.X - Polynomial.C xQ) := by
    dsimp [L]
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.map_C, eq_intCast, eq_intCast, Int.cast_natCast, mul_sub]
    have hqx : (q : ℚ) * xQ = (p : ℚ) := by dsimp [xQ]; field_simp [hq_ne]
    rw [← Polynomial.C_mul, hqx]
  have hdvd_int : L ^ s ∣ U₀ := by
    refine (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast
      (L ^ s) U₀ (hLs_prim_all s)).mpr ?_
    rw [Polynomial.map_pow, hL_map, mul_pow, ← Polynomial.C_pow]
    rcases hdvd_rat with ⟨R, hR⟩
    refine ⟨Polynomial.C (((q : ℚ) ^ s)⁻¹) * R, ?_⟩
    rw [hR, ← mul_assoc, mul_right_comm _ _ (Polynomial.C _), ← Polynomial.C_mul,
      mul_inv_cancel₀ (pow_ne_zero s hq_ne), Polynomial.C_1, one_mul]
  have hL_deg : L.natDegree = 1 := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
    · exact le_trans (Polynomial.natDegree_sub_le _ _)
        (max_le (le_trans Polynomial.natDegree_mul_le (by simp)) (by simp))
    · dsimp [L]; rw [Polynomial.coeff_C_mul_X, Polynomial.coeff_C]; simp; omega
  have hL_lead : L.leadingCoeff = (q : ℤ) := by
    rw [← Polynomial.coeff_natDegree, hL_deg]
    dsimp [L]; rw [Polynomial.coeff_C_mul_X, Polynomial.coeff_C]; simp
  have hlead_dvd : (q : ℤ) ^ s ∣ U₀.leadingCoeff := by
    rcases hdvd_int with ⟨Q, hQ⟩
    rw [hQ, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_pow, hL_lead]
    exact dvd_mul_right _ _
  have hnat_dvd : q ^ s ∣ U₀.leadingCoeff.natAbs := by
    rw [← Int.natCast_dvd]; simpa using hlead_dvd
  have hnat_le : q ^ s ≤ U₀.leadingCoeff.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hU₀)) hnat_dvd
  have hz : ((q ^ s : ℕ) : ℤ) ≤ |U₀.leadingCoeff| := by
    rw [← Int.natCast_natAbs]; exact Int.ofNat_le.mpr hnat_le
  simpa using (Int.cast_le (R := ℝ)).mpr hz

theorem gauss_leadingCoeff_lower_bound (U₀ : ℤ[X]) (hU₀ : U₀ ≠ 0) (p : ℤ) (q : ℕ)
    (hq : 1 ≤ q) (hcop : IsCoprime p (q : ℤ)) :
    ∃ s : ℕ, (Polynomial.taylor ((p : ℝ) / (q : ℝ)) (U₀.map (Int.castRingHom ℝ))).coeff s ≠ 0 ∧
      (q : ℝ) ^ s ≤ (|U₀.leadingCoeff| : ℝ) := by
  let x : ℝ := (p : ℝ) / (q : ℝ)
  let U₀_shift : ℝ[X] := Polynomial.taylor x (U₀.map (Int.castRingHom ℝ))
  have hU₀R : U₀.map (Int.castRingHom ℝ) ≠ 0 := fun h => hU₀ <|
    Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective (h.trans (Polynomial.map_zero _).symm)
  have hshift_ne : U₀_shift ≠ 0 := fun h0 => by rw [Polynomial.taylor_eq_zero] at h0; exact hU₀R h0
  let s : ℕ := U₀_shift.support.min' (Polynomial.support_nonempty.mpr hshift_ne)
  have hs_ne : U₀_shift.coeff s ≠ 0 :=
    Polynomial.mem_support_iff.mp (Finset.min'_mem _ (Polynomial.support_nonempty.mpr hshift_ne))
  have hs_min : ∀ n < s, U₀_shift.coeff n = 0 := fun n hn => by
    by_contra hne
    exact absurd (Finset.min'_le _ n (Polynomial.mem_support_iff.mpr hne)) (not_le.mpr hn)
  let xQ : ℚ := (p : ℚ) / (q : ℚ)
  let U₀Q : ℚ[X] := U₀.map (Int.castRingHom ℚ)
  let U₀_shiftQ : ℚ[X] := Polynomial.taylor xQ U₀Q
  have hmap_shift : U₀_shiftQ.map (Rat.castHom ℝ) = U₀_shift := by
    dsimp [U₀_shiftQ, U₀_shift, U₀Q]
    rw [Polynomial.taylor_apply, Polynomial.taylor_apply, Polynomial.map_comp, Polynomial.map_map]
    have hcomp : (Rat.castHom ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ := by ext; simp
    have hlin : (Polynomial.X + Polynomial.C xQ).map (Rat.castHom ℝ) = Polynomial.X + Polynomial.C x := by
      simp [xQ, x]
    rw [hcomp, hlin]
  have hs_minQ : ∀ n < s, U₀_shiftQ.coeff n = 0 := fun n hn => Rat.cast_injective <| by
    change (Rat.castHom ℝ) (U₀_shiftQ.coeff n) = (0 : ℝ)
    rw [← Polynomial.coeff_map, hmap_shift, hs_min n hn]
  have hdvd_rat : (Polynomial.X - Polynomial.C xQ) ^ s ∣ U₀Q := by
    rcases Polynomial.X_pow_dvd_iff.mpr hs_minQ with ⟨R, hR⟩
    refine ⟨R.comp (Polynomial.X - Polynomial.C xQ), ?_⟩
    have hback : U₀Q = U₀_shiftQ.comp (Polynomial.X - Polynomial.C xQ) := by
      dsimp [U₀_shiftQ]; rw [Polynomial.taylor_apply, Polynomial.comp_assoc]
      simp [Polynomial.add_comp, Polynomial.comp_X]
    rw [hback, hR, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]
  exact ⟨s, hs_ne, gauss_dvd_leadingCoeff U₀ hU₀ p q s hq hcop hdvd_rat⟩

theorem rothShift_embed0 (U₀ : ℤ[X]) (x : Fin 2 → ℝ) :
    rothShift (embed0 U₀) x = embed0 (Polynomial.taylor (x 0) (U₀.map (Int.castRingHom ℝ))) := by
  unfold rothShift
  induction U₀ using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | monomial n r =>
    have hm : embed0 (Polynomial.monomial n r) = MvPolynomial.C r * MvPolynomial.X 0 ^ n := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]; simp [embed0]
    rw [hm, Polynomial.map_monomial, Polynomial.taylor_monomial, map_mul, map_pow,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X, map_mul, map_pow, map_add]; simp [embed0]

theorem rothShift_embed1 (V₀ : ℤ[X]) (x : Fin 2 → ℝ) :
    rothShift (embed1 V₀) x = embed1 (Polynomial.taylor (x 1) (V₀.map (Int.castRingHom ℝ))) := by
  unfold rothShift
  induction V₀ using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | monomial n r =>
    have hm : embed1 (Polynomial.monomial n r) = MvPolynomial.C r * MvPolynomial.X 1 ^ n := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]; simp [embed1]
    rw [hm, Polynomial.map_monomial, Polynomial.taylor_monomial, map_mul, map_pow,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X, map_mul, map_pow, map_add]; simp [embed1]

theorem rothIndexGE_factor_le {k : ℕ} {c : ℤ} {U₀ V₀ : ℤ[X]}
    {P : MvPolynomial (Fin 2) ℤ} {x : Fin 2 → ℝ} {r : Fin 2 → ℕ} {θ : ℝ}
    (hc : c ≠ 0) (hF : wronskianPoly k P = MvPolynomial.C c * (embed0 U₀ * embed1 V₀))
    (hidx : RothIndexGE (wronskianPoly k P) x r θ) {s t : ℕ}
    (hs : (Polynomial.taylor (x 0) (U₀.map (Int.castRingHom ℝ))).coeff s ≠ 0)
    (ht : (Polynomial.taylor (x 1) (V₀.map (Int.castRingHom ℝ))).coeff t ≠ 0) :
    θ ≤ (s : ℝ) / (r 0 : ℝ) + (t : ℝ) / (r 1 : ℝ) := by
  by_contra hlt; push Not at hlt
  let a : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) s + Finsupp.single (1 : Fin 2) t
  have hzero : (rothShift (wronskianPoly k P) x).coeff a = 0 :=
    hidx a (by rw [Fin.sum_univ_two]; simpa [a] using hlt)
  have hshift : rothShift (wronskianPoly k P) x =
      MvPolynomial.C (c : ℝ) * (embed0 (Polynomial.taylor (x 0) (U₀.map (Int.castRingHom ℝ))) *
        embed1 (Polynomial.taylor (x 1) (V₀.map (Int.castRingHom ℝ)))) := by
    have hmul : ∀ A B : MvPolynomial (Fin 2) ℤ, rothShift (A * B) x = rothShift A x * rothShift B x :=
      fun A B => by simp [rothShift]
    rw [hF, hmul, hmul, show rothShift (MvPolynomial.C c) x = MvPolynomial.C (c : ℝ) by simp [rothShift],
      rothShift_embed0, rothShift_embed1]
  rw [hshift, MvPolynomial.coeff_C_mul, coeff_embed0_mul_embed1,
    show a 0 = s by simp [a], show a 1 = t by simp [a]] at hzero
  exact mul_ne_zero (Int.cast_ne_zero.mpr hc) (mul_ne_zero hs ht) hzero

/-- L1 norm (sum of absolute values of coefficients) of an integer multivariate polynomial. -/
def mvL1Norm {m : ℕ} (P : MvPolynomial (Fin m) ℤ) : ℝ :=
  ∑ a ∈ P.support, (|P.coeff a| : ℝ)

theorem mvL1Norm_nonneg {m : ℕ} (P : MvPolynomial (Fin m) ℤ) : 0 ≤ mvL1Norm P :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem abs_coeff_le_mvL1Norm {m : ℕ} (P : MvPolynomial (Fin m) ℤ) (a : Fin m →₀ ℕ) :
    (|P.coeff a| : ℝ) ≤ mvL1Norm P := by
  by_cases ha : a ∈ P.support
  · exact Finset.single_le_sum (fun b _ => show (0 : ℝ) ≤ (|P.coeff b| : ℝ) by positivity) ha
  · rw [MvPolynomial.notMem_support_iff.mp ha]; simpa using mvL1Norm_nonneg P

theorem mvL1Norm_add_le {m : ℕ} (P Q : MvPolynomial (Fin m) ℤ) :
    mvL1Norm (P + Q) ≤ mvL1Norm P + mvL1Norm Q := by
  classical
  have hsub : ∀ R : MvPolynomial (Fin m) ℤ, R.support ⊆ P.support ∪ Q.support →
      (∑ a ∈ P.support ∪ Q.support, (|R.coeff a| : ℝ)) = ∑ a ∈ R.support, (|R.coeff a| : ℝ) := fun R hs =>
    (Finset.sum_subset hs fun a _ ha => by simp [MvPolynomial.notMem_support_iff.mp ha]).symm
  unfold mvL1Norm
  calc ∑ a ∈ (P + Q).support, (|(P + Q).coeff a| : ℝ)
      ≤ ∑ a ∈ P.support ∪ Q.support, (|(P + Q).coeff a| : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg MvPolynomial.support_add fun _ _ _ => by positivity
    _ ≤ ∑ a ∈ P.support ∪ Q.support, ((|P.coeff a| : ℝ) + (|Q.coeff a| : ℝ)) :=
        Finset.sum_le_sum fun a _ => by
          rw [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
          exact_mod_cast abs_add_le (P.coeff a) (Q.coeff a)
    _ = mvL1Norm P + mvL1Norm Q := by
        rw [Finset.sum_add_distrib, hsub P Finset.subset_union_left, hsub Q Finset.subset_union_right]; rfl

theorem mvL1Norm_sum_le {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin m) ℤ) :
    mvL1Norm (∑ u ∈ s, f u) ≤ ∑ u ∈ s, mvL1Norm (f u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvL1Norm]
  | insert u s hu ih => rw [Finset.sum_insert hu, Finset.sum_insert hu]; exact le_trans (mvL1Norm_add_le _ _) (add_le_add le_rfl ih)

private lemma mvL1Norm_units_smul {m : ℕ} (ε : ℤˣ) (P : MvPolynomial (Fin m) ℤ) :
    mvL1Norm (ε • P) = mvL1Norm P := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [mvL1Norm]

theorem mvL1Norm_mul_le {m : ℕ} (P Q : MvPolynomial (Fin m) ℤ) :
    mvL1Norm (P * Q) ≤ mvL1Norm P * mvL1Norm Q := by
  have hprod : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      MvPolynomial.monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => MvPolynomial.monomial_mul_monomial
  have hmon : ∀ (a : Fin m →₀ ℕ) (z : ℤ), mvL1Norm (MvPolynomial.monomial a z) ≤ (|z| : ℝ) := fun a z => by
    by_cases hz : z = 0 <;> simp [mvL1Norm, MvPolynomial.support_monomial, hz]
  calc mvL1Norm (P * Q)
      ≤ ∑ a ∈ P.support, mvL1Norm (∑ b ∈ Q.support,
          MvPolynomial.monomial (a + b) (P.coeff a * Q.coeff b)) := by rw [hprod]; exact mvL1Norm_sum_le _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (|P.coeff a| : ℝ) * (|Q.coeff b| : ℝ) :=
        Finset.sum_le_sum fun a _ => le_trans (mvL1Norm_sum_le _ _) <| Finset.sum_le_sum fun b _ => by
          simpa [abs_mul, Int.cast_mul] using hmon (a + b) (P.coeff a * Q.coeff b)
    _ = mvL1Norm P * mvL1Norm Q := (Finset.sum_mul_sum _ _ _ _).symm

theorem mvL1Norm_prod_le {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin m) ℤ) :
    mvL1Norm (∏ u ∈ s, f u) ≤ ∏ u ∈ s, mvL1Norm (f u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvL1Norm]
  | insert u s hu ih =>
    rw [Finset.prod_insert hu, Finset.prod_insert hu]
    exact le_trans (mvL1Norm_mul_le _ _) (mul_le_mul le_rfl ih (mvL1Norm_nonneg _) (mvL1Norm_nonneg _))

theorem mvL1Norm_det_le {m k : ℕ} (E : Matrix (Fin k) (Fin k) (MvPolynomial (Fin m) ℤ))
    {L : ℝ} (hL0 : 0 ≤ L) (hE : ∀ i j : Fin k, mvL1Norm (E i j) ≤ L) :
    mvL1Norm E.det ≤ (Nat.factorial k : ℝ) * L ^ k := by
  rw [Matrix.det_apply]; refine le_trans (mvL1Norm_sum_le _ _) ?_
  have hterm : ∀ σ : Equiv.Perm (Fin k),
      mvL1Norm (Equiv.Perm.sign σ • ∏ u : Fin k, E (σ u) u) ≤ L ^ k := fun σ => by
    rw [mvL1Norm_units_smul]; refine le_trans (mvL1Norm_prod_le _ _) ?_
    have hprod : ∀ s : Finset (Fin k), ∏ u ∈ s, mvL1Norm (E (σ u) u) ≤ L ^ s.card := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert u s hu ih =>
        rw [Finset.prod_insert hu, Finset.card_insert_of_notMem hu, pow_succ']
        exact mul_le_mul (hE (σ u) u) ih (Finset.prod_nonneg fun _ _ => mvL1Norm_nonneg _) hL0
    simpa [Fintype.card_fin] using hprod Finset.univ
  calc ∑ σ : Equiv.Perm (Fin k), mvL1Norm (Equiv.Perm.sign σ • ∏ u : Fin k, E (σ u) u)
      ≤ ∑ _σ : Equiv.Perm (Fin k), L ^ k := Finset.sum_le_sum fun σ _ => hterm σ
    _ = (Nat.factorial k : ℝ) * L ^ k := by
        simp [Finset.sum_const, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

private lemma support_card_le_of_degreeOf_le (Q : MvPolynomial (Fin 2) ℤ) {r0 r1 : ℕ}
    (h0 : Q.degreeOf 0 ≤ r0) (h1 : Q.degreeOf 1 ≤ r1) :
    Q.support.card ≤ (r0 + 1) * (r1 + 1) := by
  let S : Finset (ℕ × ℕ) := Finset.range (r0 + 1) ×ˢ Finset.range (r1 + 1)
  have hinj : Set.InjOn (fun a : Fin 2 →₀ ℕ => (a 0, a 1)) ↑Q.support := fun a _ b _ hab => by
    ext t; fin_cases t
    · exact congr_arg Prod.fst hab
    · exact congr_arg Prod.snd hab
  have hmaps : Set.MapsTo (fun a : Fin 2 →₀ ℕ => (a 0, a 1)) ↑Q.support ↑S := fun a ha => by
    simp [S, Nat.lt_succ_of_le (le_trans (MvPolynomial.monomial_le_degreeOf 0 ha) h0),
      Nat.lt_succ_of_le (le_trans (MvPolynomial.monomial_le_degreeOf 1 ha) h1)]
  simpa [S, Finset.card_product, Finset.card_range] using
    Finset.card_le_card_of_injOn (fun a : Fin 2 →₀ ℕ => (a 0, a 1)) hmaps hinj

private lemma mvL1Norm_hasseDeriv2_le (P : MvPolynomial (Fin 2) ℤ) {r0 r1 : ℕ}
    (h0 : P.degreeOf 0 ≤ r0) (h1 : P.degreeOf 1 ≤ r1) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ a : Fin 2 →₀ ℕ, (|P.coeff a| : ℝ) ≤ M) (i j : ℕ) :
    mvL1Norm (hasseDeriv2 i j P) ≤
      ((r0 + 1 : ℕ) : ℝ) * ((r1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (r0 + r1) * M := by
  let H := hasseDeriv2 i j P
  have ha_le : ∀ a ∈ H.support, a 0 + i ≤ r0 ∧ a 1 + j ≤ r1 := fun a ha => by
    rw [MvPolynomial.mem_support_iff, coeff_hasseDeriv2] at ha
    have hPne : P.coeff (a + Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j) ≠ 0 :=
      fun hz => ha (by simp [hz])
    have hmem := MvPolynomial.mem_support_iff.mpr hPne
    exact ⟨by simpa using le_trans (MvPolynomial.monomial_le_degreeOf 0 hmem) h0,
      by simpa using le_trans (MvPolynomial.monomial_le_degreeOf 1 hmem) h1⟩
  have hdeg0 : H.degreeOf 0 ≤ r0 := MvPolynomial.degreeOf_le_iff.mpr fun a ha => by have := (ha_le a ha).1; omega
  have hdeg1 : H.degreeOf 1 ≤ r1 := MvPolynomial.degreeOf_le_iff.mpr fun a ha => by have := (ha_le a ha).2; omega
  have hcoeff_le : ∀ a ∈ H.support, (|H.coeff a| : ℝ) ≤ (2 : ℝ) ^ (r0 + r1) * M := fun a ha => by
    obtain ⟨ha0, ha1⟩ := ha_le a ha
    have hc0 : (Nat.choose (a 0 + i) i : ℝ) ≤ (2 : ℝ) ^ r0 := by
      exact_mod_cast le_trans (Nat.choose_le_two_pow _ _) (Nat.pow_le_pow_right (by omega) ha0)
    have hc1 : (Nat.choose (a 1 + j) j : ℝ) ≤ (2 : ℝ) ^ r1 := by
      exact_mod_cast le_trans (Nat.choose_le_two_pow _ _) (Nat.pow_le_pow_right (by omega) ha1)
    rw [coeff_hasseDeriv2]; push_cast
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    calc (Nat.choose (a 0 + i) i : ℝ) * (Nat.choose (a 1 + j) j : ℝ) *
          |(P.coeff (a + Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j) : ℝ)|
        ≤ (2 : ℝ) ^ r0 * (2 : ℝ) ^ r1 * M :=
          mul_le_mul (mul_le_mul hc0 hc1 (Nat.cast_nonneg _) (by positivity))
            (by exact_mod_cast hM _) (abs_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (r0 + r1) * M := by rw [pow_add]
  calc mvL1Norm H ≤ ∑ _a ∈ H.support, (2 : ℝ) ^ (r0 + r1) * M := Finset.sum_le_sum fun a ha => hcoeff_le a ha
    _ = (H.support.card : ℝ) * ((2 : ℝ) ^ (r0 + r1) * M) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((r0 + 1) * (r1 + 1) : ℕ) : ℝ) * ((2 : ℝ) ^ (r0 + r1) * M) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (support_card_le_of_degreeOf_le H hdeg0 hdeg1)) (by positivity)
    _ = ((r0 + 1 : ℕ) : ℝ) * ((r1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (r0 + r1) * M := by push_cast; ring

private lemma nat_add_one_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with | zero => simp | succ n ih => rw [pow_succ]; omega

theorem wronskianPoly_coeff_le {P : MvPolynomial (Fin 2) ℤ} {r : Fin 2 → ℕ} {k : ℕ}
    {M : ℝ} (hM0 : 0 ≤ M) (hr1 : r 1 ≤ r 0) (hk : k ≤ r 1 + 1)
    (hdeg : ∀ h : Fin 2, P.degreeOf h ≤ r h)
    (hM : ∀ a : Fin 2 →₀ ℕ, (|P.coeff a| : ℝ) ≤ M) (a : Fin 2 →₀ ℕ) :
    (|(wronskianPoly k P).coeff a| : ℝ) ≤ ((2 : ℝ) ^ (5 * r 0) * M) ^ k := by
  let L : ℝ := ((r 0 + 1 : ℕ) : ℝ) * ((r 1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (r 0 + r 1) * M
  have hL0 : 0 ≤ L := by positivity
  have hk_pow : (Nat.factorial k : ℝ) ≤ (2 : ℝ) ^ (r 0 * k) := by
    have h2 : k ≤ 2 ^ r 0 := le_trans hk (le_trans (by omega) (nat_add_one_le_two_pow (r 0)))
    have h3 : Nat.factorial k ≤ (2 ^ r 0) ^ k := le_trans (Nat.factorial_le_pow k) (Nat.pow_le_pow_left h2 k)
    rw [← pow_mul] at h3; exact_mod_cast h3
  have hr0_pow : ((r 0 + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ r 0 := by exact_mod_cast nat_add_one_le_two_pow (r 0)
  have hr1_pow : ((r 1 + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ r 0 := by
    exact_mod_cast le_trans (by omega : r 1 + 1 ≤ r 0 + 1) (nat_add_one_le_two_pow (r 0))
  have h2_pow : (2 : ℝ) ^ (r 0 + r 1) ≤ (2 : ℝ) ^ (2 * r 0) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega : r 0 + r 1 ≤ 2 * r 0)
  have hL_le : L ≤ (2 : ℝ) ^ (4 * r 0) * M := by
    have hp : (2 : ℝ) ^ r 0 * (2 : ℝ) ^ r 0 * (2 : ℝ) ^ (2 * r 0) = (2 : ℝ) ^ (4 * r 0) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    calc L ≤ (2 : ℝ) ^ r 0 * (2 : ℝ) ^ r 0 * (2 : ℝ) ^ (2 * r 0) * M :=
          mul_le_mul (mul_le_mul (mul_le_mul hr0_pow hr1_pow (Nat.cast_nonneg _) (by positivity))
            h2_pow (by positivity) (by positivity)) le_rfl hM0 (by positivity)
      _ = (2 : ℝ) ^ (4 * r 0) * M := by rw [hp]
  calc (|(wronskianPoly k P).coeff a| : ℝ) ≤ mvL1Norm (wronskianPoly k P) := abs_coeff_le_mvL1Norm _ _
    _ ≤ (Nat.factorial k : ℝ) * L ^ k :=
        mvL1Norm_det_le _ hL0 fun i j => mvL1Norm_hasseDeriv2_le P (hdeg 0) (hdeg 1) hM0 hM i.val j.val
    _ ≤ (2 : ℝ) ^ (r 0 * k) * ((2 : ℝ) ^ (4 * r 0) * M) ^ k :=
        mul_le_mul hk_pow (pow_le_pow_left₀ hL0 hL_le k) (by positivity) (by positivity)
    _ = ((2 : ℝ) ^ (5 * r 0) * M) ^ k := by
        rw [mul_pow, ← mul_assoc, ← pow_mul, ← pow_add]
        rw [show r 0 * k + 4 * r 0 * k = 5 * r 0 * k by ring, pow_mul, mul_pow]

/- Section 5: Gate 3 Index Sum Lower Bound and Main Theorem -/

private lemma sum_range_cast_real (m : ℕ) :
    ∑ u ∈ Finset.range m, (u : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem index_sum_lower_bound {r1 k : ℕ} {α : ℝ} (hr1 : 1 ≤ r1) (_hk1 : 1 ≤ k)
    (hkr : k ≤ r1 + 1) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (k : ℝ) * α ^ 2 / 4 ≤ ∑ u ∈ Finset.range k, max 0 (α - (u : ℝ) / (r1 : ℝ)) := by
  let m : ℕ := min k (Nat.floor (α * (r1 : ℝ)) + 1)
  have hmk : m ≤ k := min_le_left _ _
  have hr1_pos : (0 : ℝ) < (r1 : ℝ) := Nat.cast_pos.mpr hr1
  have hm_sub : (m : ℝ) - 1 ≤ α * (r1 : ℝ) := by
    have hfl : (Nat.floor (α * (r1 : ℝ)) : ℝ) ≤ α * (r1 : ℝ) := Nat.floor_le (mul_nonneg hα0.le hr1_pos.le)
    have hm_cast : (m : ℝ) ≤ (Nat.floor (α * (r1 : ℝ)) : ℝ) + 1 := by exact_mod_cast min_le_right k _
    linarith
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hsub_sum : (m : ℝ) * α / 2 ≤ ∑ u ∈ Finset.range m, (α - (u : ℝ) / (r1 : ℝ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, sum_range_cast_real, ← div_eq_mul_inv]
    have hdiv : (m : ℝ) * ((m : ℝ) - 1) / 2 / (r1 : ℝ) ≤ (m : ℝ) * α / 2 := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    rw [← div_eq_mul_inv]; linarith
  have hchain : (m : ℝ) * α / 2 ≤ ∑ u ∈ Finset.range k, max 0 (α - (u : ℝ) / (r1 : ℝ)) :=
    le_trans hsub_sum (le_trans (Finset.sum_le_sum fun u _ => le_max_right (0 : ℝ) (α - (u : ℝ) / (r1 : ℝ)))
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmk) fun _ _ _ => le_max_left _ _))
  refine le_trans ?_ hchain
  by_cases hcase : k ≤ Nat.floor (α * (r1 : ℝ)) + 1
  · dsimp [m]; rw [min_eq_left hcase]
    nlinarith [mul_le_mul_of_nonneg_left (show α ^ 2 ≤ α by nlinarith) (Nat.cast_nonneg k)]
  · have hgt : α * (r1 : ℝ) < (m : ℝ) := by
      dsimp [m]; rw [min_eq_right (le_of_not_ge hcase)]; push_cast; exact Nat.lt_floor_add_one _
    have hk_le_2r1 : (k : ℝ) ≤ 2 * (r1 : ℝ) := by exact_mod_cast le_trans hkr (by omega)
    nlinarith

theorem wronskianPoly_rothIndexGE {P : MvPolynomial (Fin 2) ℤ} {x : Fin 2 → ℝ}
    {r : Fin 2 → ℕ} {η ω : ℝ} {k : ℕ} (hr0 : 0 < r 0) (hr1 : 1 ≤ r 1)
    (hr_ratio : (r 1 : ℝ) ≤ ω * (r 0 : ℝ)) (hk1 : 1 ≤ k) (hkr : k ≤ r 1 + 1)
    (hα0 : 0 < η - ω) (hα1 : η - ω ≤ 1) (hP : RothIndexGE P x r η) :
    RothIndexGE (wronskianPoly k P) x r ((k : ℝ) * (η - ω) ^ 2 / 4) := by
  unfold wronskianPoly
  refine rothIndexGE_det _ x r (fun i j => max 0 (η - (i.val : ℝ) / (r 0 : ℝ) - (j.val : ℝ) / (r 1 : ℝ))) _
    (fun i j => rothIndexGE_hasseDeriv2 hP i.val j.val hr0 hr1) fun σ => ?_
  have hstep : ∀ u : Fin k, max 0 (η - ω - (u.val : ℝ) / (r 1 : ℝ)) ≤
      max 0 (η - ((σ u).val : ℝ) / (r 0 : ℝ) - (u.val : ℝ) / (r 1 : ℝ)) := fun u => by
    have hlt : (σ u).val ≤ r 1 := Nat.lt_succ_iff.mp (lt_of_lt_of_le (σ u).isLt hkr)
    have hdiv : ((σ u).val : ℝ) / (r 0 : ℝ) ≤ ω :=
      (div_le_iff₀ (Nat.cast_pos.mpr hr0)).mpr (le_trans (Nat.cast_le.mpr hlt) hr_ratio)
    exact max_le_max le_rfl (by linarith)
  refine le_trans (index_sum_lower_bound hr1 hk1 hkr hα0 hα1) ?_
  rw [← Fin.sum_univ_eq_sum_range (fun u => max 0 (η - ω - (u : ℝ) / (r 1 : ℝ)))]
  exact Finset.sum_le_sum fun u _ => hstep u

/-- Two-variable Roth lemma for integer polynomials at rational pairs. -/
theorem roth_lemma_bivariate :
    ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ ω : ℝ, 0 < ω ∧ ω ≤ 1 ∧
        ∀ (r : Fin 2 → ℕ) (p : Fin 2 → ℤ) (q : Fin 2 → ℕ) (P : MvPolynomial (Fin 2) ℤ),
          1 ≤ r 1 →
          (r 1 : ℝ) ≤ ω * (r 0 : ℝ) →
          (∀ h, IsCoprime (p h) (q h : ℤ)) →
          (64 : ℝ) ≤ (q 0 : ℝ) ^ ω →
          (q 0 : ℝ) ^ (r 0) ≤ (q 1 : ℝ) ^ (r 1) →
          P ≠ 0 →
          (∀ h, P.degreeOf h ≤ r h) →
          (∀ j, (|P.coeff j| : ℝ) ≤ (q 0 : ℝ) ^ (ω * (r 0 : ℝ))) →
          ¬ RothIndexGE P (fun h => (p h : ℝ) / (q h : ℝ)) r η := by
  intro η hη0 hη1; let ω : ℝ := η ^ 2 / 64
  have hω0 : 0 < ω := by positivity
  have hω1 : ω ≤ 1 := by dsimp [ω]; nlinarith
  refine ⟨ω, hω0, hω1, fun r p q P hr1 hr_ratio hcop hq0_pow hqq hP hdeg hcoeff hidx => ?_⟩
  have hr0_ge_r1 : r 1 ≤ r 0 := Nat.cast_le.mp (le_trans hr_ratio (mul_le_of_le_one_left (Nat.cast_nonneg _) hω1))
  have hr0 : 0 < r 0 := lt_of_lt_of_le hr1 hr0_ge_r1
  have hr0_pos : (0 : ℝ) < (r 0 : ℝ) := Nat.cast_pos.mpr hr0
  have hr1_pos : (0 : ℝ) < (r 1 : ℝ) := Nat.cast_pos.mpr hr1
  have hq0_gt1 : (1 : ℝ) < (q 0 : ℝ) := by
    by_contra hle; have hq0_le1 : q 0 ≤ 1 := by exact_mod_cast not_lt.mp hle
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq0_le1 with h0 | h1
    · rw [h0, Nat.cast_zero, Real.zero_rpow hω0.ne'] at hq0_pow; linarith
    · rw [h1, Nat.cast_one, Real.one_rpow] at hq0_pow; linarith
  have hq0_ge1 : 1 ≤ q 0 := by exact_mod_cast hq0_gt1.le
  have hq0_pos : (0 : ℝ) < (q 0 : ℝ) := by linarith
  have hq1_ge1 : 1 ≤ q 1 := by
    by_contra hlt; have h0 : q 1 = 0 := by omega
    rw [h0, Nat.cast_zero, zero_pow (by omega : r 1 ≠ 0)] at hqq
    linarith [pow_pos hq0_pos (r 0)]
  obtain ⟨k, c, U₀, V₀, hk1, hkr, hc, hU₀, hV₀, hF⟩ := wronskianPoly_primitive_factorization P r hP hdeg
  have hα0 : 0 < η - ω := by dsimp [ω]; nlinarith
  have hF_idx := wronskianPoly_rothIndexGE hr0 hr1 hr_ratio hk1 hkr hα0 (by linarith) hidx
  obtain ⟨s, hs, hq0_s⟩ := gauss_leadingCoeff_lower_bound U₀ hU₀ (p 0) (q 0) hq0_ge1 (hcop 0)
  obtain ⟨t, ht, hq1_t⟩ := gauss_leadingCoeff_lower_bound V₀ hV₀ (p 1) (q 1) hq1_ge1 (hcop 1)
  have hst := rothIndexGE_factor_le hc hF hF_idx hs ht
  let a₀ := Finsupp.single (0 : Fin 2) U₀.natDegree + Finsupp.single (1 : Fin 2) V₀.natDegree
  have hlead_prod : (q 0 : ℝ) ^ s * (q 1 : ℝ) ^ t ≤ (|(wronskianPoly k P).coeff a₀| : ℝ) :=
    le_trans (mul_le_mul hq0_s hq1_t (by positivity) (by positivity)) (wronskianPoly_leading_bound hc hF)
  have hlow : (q 0 : ℝ) ^ ((r 0 : ℝ) * ((k : ℝ) * (η - ω) ^ 2 / 4)) ≤ (q 0 : ℝ) ^ s * (q 1 : ℝ) ^ t := by
    have hexp_le : (r 0 : ℝ) * ((k : ℝ) * (η - ω) ^ 2 / 4) ≤ (s : ℝ) + (r 0 : ℝ) * ((t : ℝ) / (r 1 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hst hr0_pos.le
      rwa [mul_add, mul_div_cancel₀ _ hr0_pos.ne'] at this
    have hq1_pow : (q 0 : ℝ) ^ ((r 0 : ℝ) * ((t : ℝ) / (r 1 : ℝ))) ≤ (q 1 : ℝ) ^ t := by
      calc (q 0 : ℝ) ^ ((r 0 : ℝ) * ((t : ℝ) / (r 1 : ℝ)))
          = ((q 0 : ℝ) ^ (r 0)) ^ ((t : ℝ) / (r 1 : ℝ)) := by rw [← Real.rpow_natCast (q 0 : ℝ) (r 0), ← Real.rpow_mul hq0_pos.le]
        _ ≤ ((q 1 : ℝ) ^ (r 1)) ^ ((t : ℝ) / (r 1 : ℝ)) := Real.rpow_le_rpow (by positivity) hqq (by positivity)
        _ = (q 1 : ℝ) ^ t := by rw [← Real.rpow_natCast (q 1 : ℝ) (r 1), ← Real.rpow_mul (Nat.cast_nonneg _), mul_div_cancel₀ _ hr1_pos.ne', Real.rpow_natCast]
    calc (q 0 : ℝ) ^ ((r 0 : ℝ) * ((k : ℝ) * (η - ω) ^ 2 / 4))
        ≤ (q 0 : ℝ) ^ ((s : ℝ) + (r 0 : ℝ) * ((t : ℝ) / (r 1 : ℝ))) := Real.rpow_le_rpow_of_exponent_le hq0_gt1.le hexp_le
      _ = (q 0 : ℝ) ^ s * (q 0 : ℝ) ^ ((r 0 : ℝ) * ((t : ℝ) / (r 1 : ℝ))) := by rw [Real.rpow_add hq0_pos, Real.rpow_natCast]
      _ ≤ (q 0 : ℝ) ^ s * (q 1 : ℝ) ^ t := mul_le_mul_of_nonneg_left hq1_pow (by positivity)
  have hcoeff_ub : (|(wronskianPoly k P).coeff a₀| : ℝ) ≤ (q 0 : ℝ) ^ ((r 0 : ℝ) * (2 * (k : ℝ) * ω)) := by
    have hM0 : 0 ≤ (q 0 : ℝ) ^ (ω * (r 0 : ℝ)) := by positivity
    have h2r : (2 : ℝ) ^ (5 * r 0) ≤ (q 0 : ℝ) ^ (ω * (r 0 : ℝ)) := by
      calc (2 : ℝ) ^ (5 * r 0) = ((2 : ℝ) ^ 5) ^ (r 0) := pow_mul 2 5 (r 0)
        _ ≤ ((q 0 : ℝ) ^ ω) ^ (r 0) := pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num) hq0_pow) _
        _ = (q 0 : ℝ) ^ (ω * (r 0 : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hq0_pos.le]
    have hbase : (2 : ℝ) ^ (5 * r 0) * (q 0 : ℝ) ^ (ω * (r 0 : ℝ)) ≤ (q 0 : ℝ) ^ (2 * ω * (r 0 : ℝ)) := by
      calc (2 : ℝ) ^ (5 * r 0) * (q 0 : ℝ) ^ (ω * (r 0 : ℝ))
          ≤ (q 0 : ℝ) ^ (ω * (r 0 : ℝ)) * (q 0 : ℝ) ^ (ω * (r 0 : ℝ)) := mul_le_mul_of_nonneg_right h2r hM0
        _ = (q 0 : ℝ) ^ (2 * ω * (r 0 : ℝ)) := by rw [← Real.rpow_add hq0_pos]; ring_nf
    calc (|(wronskianPoly k P).coeff a₀| : ℝ)
        ≤ ((2 : ℝ) ^ (5 * r 0) * (q 0 : ℝ) ^ (ω * (r 0 : ℝ))) ^ k := wronskianPoly_coeff_le hM0 hr0_ge_r1 hkr hdeg hcoeff a₀
      _ ≤ ((q 0 : ℝ) ^ (2 * ω * (r 0 : ℝ))) ^ k := pow_le_pow_left₀ (by positivity) hbase k
      _ = (q 0 : ℝ) ^ ((r 0 : ℝ) * (2 * (k : ℝ) * ω)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hq0_pos.le]; ring_nf
  have hfinal : (k : ℝ) * (η - ω) ^ 2 / 4 ≤ 2 * (k : ℝ) * ω :=
    (mul_le_mul_iff_right₀ hr0_pos).mp ((Real.rpow_le_rpow_left_iff hq0_gt1).mp (le_trans hlow (le_trans hlead_prod hcoeff_ub)))
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hsq_le : (k : ℝ) * (η / 2) ^ 2 / 4 ≤ (k : ℝ) * (η - ω) ^ 2 / 4 := by
    have : (η / 2) ^ 2 ≤ (η - ω) ^ 2 := by dsimp [ω]; nlinarith
    nlinarith
  have hcontra : (k : ℝ) * η ^ 2 / 16 ≤ (k : ℝ) * η ^ 2 / 32 := by
    calc (k : ℝ) * η ^ 2 / 16 = (k : ℝ) * (η / 2) ^ 2 / 4 := by ring
      _ ≤ 2 * (k : ℝ) * ω := le_trans hsq_le hfinal
      _ = (k : ℝ) * η ^ 2 / 32 := by dsimp [ω]; ring
  nlinarith

/- Section 6: O3 Hypothesis-Necessity Controls -/

/-- Ratio control: when `r 0 = r 1 = d`, `(X_0 - X_1)^d` achieves Roth index `1`. -/
theorem o3_ratio_hypothesis_control (d : ℕ) (hd : 1 ≤ d) (x : ℝ) :
    let r : Fin 2 → ℕ := ![d, d]
    let P : MvPolynomial (Fin 2) ℤ := (MvPolynomial.X 0 - MvPolynomial.X 1) ^ d
    P ≠ 0 ∧ (∀ h, P.degreeOf h ≤ r h) ∧ RothIndexGE P (fun _ => x) r 1 := by
  intro r P
  refine ⟨fun h0 => by have := congr_arg (MvPolynomial.eval ![1, 0]) h0; simp [P] at this, ?_, ?_⟩
  · intro h
    refine le_trans (MvPolynomial.degreeOf_pow_le h _ d) ?_
    have hlin : (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ).degreeOf h ≤ 1 := by
      rw [sub_eq_add_neg]; refine le_trans (MvPolynomial.degreeOf_add_le h _ _) (max_le ?_ ?_)
      · fin_cases h <;> simp [MvPolynomial.degreeOf_X]
      · rw [neg_eq_neg_one_mul, show (-1 : MvPolynomial (Fin 2) ℤ) = MvPolynomial.C (-1) by simp]
        refine le_trans (MvPolynomial.degreeOf_C_mul_le _ _ _) ?_
        fin_cases h <;> simp [MvPolynomial.degreeOf_X]
    fin_cases h <;> simpa [r] using Nat.mul_le_mul_left d hlin
  · intro i hi
    have hshift : rothShift P (fun _ => x) = (MvPolynomial.X 0 - MvPolynomial.X 1) ^ d := by simp [rothShift, P]
    have hhom : ((MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ d).IsHomogeneous d := by
      simpa using ((MvPolynomial.isHomogeneous_X ℝ 0).sub (MvPolynomial.isHomogeneous_X ℝ 1)).pow d
    have hdeg_ne : i.degree ≠ d := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      rw [Fin.sum_univ_two] at hi
      have hsum_lt : (i 0 : ℝ) + (i 1 : ℝ) < (d : ℝ) := by
        have := mul_lt_mul_of_pos_right hi hd_pos; dsimp [r] at this
        rwa [add_mul, div_mul_cancel₀ _ hd_pos.ne', div_mul_cancel₀ _ hd_pos.ne', one_mul] at this
      have hsum_nat : i 0 + i 1 < d := by exact_mod_cast hsum_lt
      have hdeg_eq : i.degree = i 0 + i 1 := by
        rw [Finsupp.degree_apply,
          Finset.sum_subset (Finset.subset_univ _) (fun _ _ h => Finsupp.notMem_support_iff.mp h), Fin.sum_univ_two]
      omega
    rw [hshift]; exact hhom.coeff_eq_zero hdeg_ne

/-- Height control: `(q_0 X_0 - p_0)^(r_0)` achieves Roth index `1` without the coefficient bound. -/
theorem o3_height_hypothesis_control (r : Fin 2 → ℕ) (p : Fin 2 → ℤ) (q : Fin 2 → ℕ)
    (hr0 : 1 ≤ r 0) (hq0 : 1 ≤ q 0) :
    let P : MvPolynomial (Fin 2) ℤ :=
      (MvPolynomial.C (q 0 : ℤ) * MvPolynomial.X 0 - MvPolynomial.C (p 0)) ^ (r 0)
    P ≠ 0 ∧ (∀ h, P.degreeOf h ≤ r h) ∧ RothIndexGE P (fun h => (p h : ℝ) / (q h : ℝ)) r 1 := by
  intro P
  have hq0_ne : (q 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hshift : rothShift P (fun h => (p h : ℝ) / (q h : ℝ)) =
      MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (r 0)) ((q 0 : ℝ) ^ (r 0)) := by
    have hlin : algebraMap ℤ (MvPolynomial (Fin 2) ℝ) (q 0 : ℤ) *
        (MvPolynomial.X 0 + MvPolynomial.C ((p 0 : ℝ) / (q 0 : ℝ))) -
        algebraMap ℤ (MvPolynomial (Fin 2) ℝ) (p 0) = MvPolynomial.C (q 0 : ℝ) * MvPolynomial.X 0 := by
      simp only [eq_intCast, Int.cast_natCast, mul_add]
      rw [show ((q 0 : ℕ) : MvPolynomial (Fin 2) ℝ) = MvPolynomial.C (q 0 : ℝ) from rfl,
        show ((p 0 : ℤ) : MvPolynomial (Fin 2) ℝ) = MvPolynomial.C (p 0 : ℝ) from rfl,
        ← MvPolynomial.C_mul, mul_div_cancel₀ _ hq0_ne, add_sub_cancel_right]
    rw [rothShift, map_pow, map_sub, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, hlin, mul_pow, ← MvPolynomial.C_pow,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have hc : (rothShift P fun h => (p h : ℝ) / (q h : ℝ)).coeff (Finsupp.single (0 : Fin 2) (r 0)) = 0 := by
      rw [h0]; simp [rothShift]
    rw [hshift] at hc; simp [hq0_ne] at hc
  · intro h
    refine le_trans (MvPolynomial.degreeOf_pow_le h _ (r 0)) ?_
    have hlin : ((MvPolynomial.C (q 0 : ℤ) * MvPolynomial.X 0 -
        MvPolynomial.C (p 0) : MvPolynomial (Fin 2) ℤ)).degreeOf h ≤ if h = 0 then 1 else 0 := by
      rw [sub_eq_add_neg]; refine le_trans (MvPolynomial.degreeOf_add_le h _ _) (max_le ?_ ?_)
      · refine le_trans (MvPolynomial.degreeOf_C_mul_le _ _ _) ?_; fin_cases h <;> simp [MvPolynomial.degreeOf_X]
      · rw [← MvPolynomial.C_neg, MvPolynomial.degreeOf_C]; exact Nat.zero_le _
    fin_cases h <;> exact le_trans (Nat.mul_le_mul_left (r 0) hlin) (by simp)
  · intro i hi
    rw [hshift, MvPolynomial.coeff_monomial]; split_ifs with heq
    · subst heq; rw [Fin.sum_univ_two] at hi
      have hr0_ne : (r 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp [div_self hr0_ne] at hi
    · rfl

end

end PiTower.Staging.W16B1RothLemmaBivariate
