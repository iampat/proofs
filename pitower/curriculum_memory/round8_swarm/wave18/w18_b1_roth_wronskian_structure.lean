import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import PiTower.Verified.Round8RothLemmaBivariate
import PiTower.Verified.Round8GeneralizedWronskian
import PiTower.Verified.Round8DysonGelfondApproximation

/-
# Multivariate Roth Wronskian Structure Theorem

This module formalizes the word-to-Hasse bridge, multivariable generalized
Wronskian factorization over the integers, degree and height bounds, Roth
index lower bounds, and the main multivariate Roth Wronskian structure theorem,
together with ratio-hypothesis and characteristic-two controls.
-/

namespace PiTower.Staging.W18B1RothWronskianStructure

noncomputable section

open scoped Polynomial
open PiTower.Round8RothLemmaBivariate

/- Section 1: Multi-Variable Hasse Operator and Word-to-Hasse Gate -/

/-- Divided multivariate Hasse derivative of multi-order `c`. -/
def multiHasseDeriv {n : ℕ} {R : Type*} [CommSemiring R]
    (c : Fin n → ℕ) (P : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  (List.finRange n).foldr (fun h Q => coordHasseDeriv h (c h) Q) P

private lemma sum_single_finset_apply {n : ℕ} (s : Finset (Fin n)) (c : Fin n → ℕ) (t : Fin n) :
    (∑ h ∈ s, Finsupp.single h (c h)) t = if t ∈ s then c t else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finsupp.add_apply, ih]
    by_cases hta : t = a
    · subst hta; simp [ha]
    · simp [hta]

private lemma sum_single_apply {n : ℕ} (c : Fin n → ℕ) (t : Fin n) :
    (∑ h : Fin n, Finsupp.single h (c h)) t = c t := by
  rw [sum_single_finset_apply]
  simp

private lemma coeff_foldr_coordHasseDeriv {n : ℕ} {R : Type*} [CommSemiring R]
    (L : List (Fin n)) (hL : L.Nodup) (c : Fin n → ℕ)
    (P : MvPolynomial (Fin n) R) (e : Fin n →₀ ℕ) :
    (L.foldr (fun h Q => coordHasseDeriv h (c h) Q) P).coeff e =
      (∏ h ∈ L.toFinset, (Nat.choose (e h + c h) (c h) : R)) *
        P.coeff (e + ∑ h ∈ L.toFinset, Finsupp.single h (c h)) := by
  induction L generalizing e with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hL
    have ha_mem : a ∉ tl.toFinset := by simpa using hL.1
    rw [List.foldr_cons, coeff_coordHasseDeriv, ih hL.2 (e + Finsupp.single a (c a)),
      List.toFinset_cons, Finset.prod_insert ha_mem, Finset.sum_insert ha_mem, ← mul_assoc]
    have hprod :
        ∏ h ∈ tl.toFinset, (Nat.choose ((e + Finsupp.single a (c a)) h + c h) (c h) : R) =
          ∏ h ∈ tl.toFinset, (Nat.choose (e h + c h) (c h) : R) := by
      refine Finset.prod_congr rfl fun h hh => ?_
      have hne : h ≠ a := fun heq => ha_mem (heq ▸ hh)
      simp [hne]
    rw [hprod, add_assoc]

theorem coeff_multiHasseDeriv {n : ℕ} {R : Type*} [CommSemiring R]
    (c : Fin n → ℕ) (P : MvPolynomial (Fin n) R) (e : Fin n →₀ ℕ) :
    (multiHasseDeriv c P).coeff e =
      (∏ h : Fin n, (Nat.choose (e h + c h) (c h) : R)) *
        P.coeff (e + ∑ h : Fin n, Finsupp.single h (c h)) := by
  unfold multiHasseDeriv
  simpa [List.toFinset_finRange] using
    coeff_foldr_coordHasseDeriv (List.finRange n) (List.nodup_finRange n) c P e

theorem multiHasseDeriv_add {n : ℕ} {R : Type*} [CommSemiring R]
    (c : Fin n → ℕ) (P Q : MvPolynomial (Fin n) R) :
    multiHasseDeriv c (P + Q) = multiHasseDeriv c P + multiHasseDeriv c Q := by
  ext e
  simp [coeff_multiHasseDeriv, mul_add]

theorem multiHasseDeriv_sum {n : ℕ} {R : Type*} [CommSemiring R] {ι : Type*}
    (c : Fin n → ℕ) (s : Finset ι) (f : ι → MvPolynomial (Fin n) R) :
    multiHasseDeriv c (∑ u ∈ s, f u) = ∑ u ∈ s, multiHasseDeriv c (f u) := by
  ext e
  simp [coeff_multiHasseDeriv, Finset.mul_sum]

theorem multiHasseDeriv_map {n : ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (c : Fin n → ℕ) (P : MvPolynomial (Fin n) R) :
    multiHasseDeriv c (MvPolynomial.map φ P) = MvPolynomial.map φ (multiHasseDeriv c P) := by
  ext e
  simp [coeff_multiHasseDeriv, MvPolynomial.coeff_map]

theorem rothShift_multiHasseDeriv {n : ℕ} (c : Fin n → ℕ)
    (P : MvPolynomial (Fin n) ℤ) (x : Fin n → ℝ) :
    rothShift (multiHasseDeriv c P) x = multiHasseDeriv c (rothShift P x) := by
  unfold multiHasseDeriv
  have hfoldr : ∀ (L : List (Fin n)) (Q : MvPolynomial (Fin n) ℤ),
      rothShift (L.foldr (fun h R => coordHasseDeriv h (c h) R) Q) x =
        L.foldr (fun h R => coordHasseDeriv h (c h) R) (rothShift Q x) := by
    intro L Q
    induction L with
    | nil => rfl
    | cons h tl ih =>
      rw [List.foldr_cons, List.foldr_cons, rothShift_coordHasseDeriv, ih]
  exact hfoldr (List.finRange n) P

private lemma coeff_pderiv_foldr {n : ℕ} {R : Type*} [CommSemiring R]
    (w : List (Fin n)) (Q : MvPolynomial (Fin n) R) (e : Fin n →₀ ℕ) :
    (w.foldr (fun h P => MvPolynomial.pderiv h P) Q).coeff e =
      (∏ h : Fin n, ((e h + w.count h).descFactorial (w.count h) : R)) *
        Q.coeff (e + ∑ h : Fin n, Finsupp.single h (w.count h)) := by
  induction w generalizing e with
  | nil => simp
  | cons a tl ih =>
    rw [List.foldr_cons, MvPolynomial.coeff_pderiv, ih (e + Finsupp.single a 1)]
    have hcoeff_arg :
        e + Finsupp.single a 1 + ∑ h : Fin n, Finsupp.single h (tl.count h) =
          e + ∑ h : Fin n, Finsupp.single h ((a :: tl).count h) := by
      ext t
      simp only [Finsupp.add_apply, sum_single_apply, List.count_cons]
      by_cases hta : a = t
      · subst hta; simp; omega
      · simp [hta]
    rw [hcoeff_arg, mul_right_comm]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
      ← Finset.mul_prod_erase Finset.univ
        (fun h : Fin n => ((e h + (a :: tl).count h).descFactorial ((a :: tl).count h) : R))
        (Finset.mem_univ a)]
    rw [mul_comm _ ((e a : R) + 1), ← mul_assoc]
    congr 1
    · have hcnt : (a :: tl).count a = tl.count a + 1 := by simp
      rw [hcnt]
      have hdesc :
          (e a + (tl.count a + 1)).descFactorial (tl.count a + 1) =
            (e a + 1) * (e a + 1 + tl.count a).descFactorial (tl.count a) := by
        rw [Nat.descFactorial_succ]
        have hsub : e a + (tl.count a + 1) - tl.count a = e a + 1 := by omega
        have hadd : e a + (tl.count a + 1) = e a + 1 + tl.count a := by omega
        rw [hsub, hadd]
      have hdescR := congr_arg (Nat.cast (R := R)) hdesc
      push_cast at hdescR
      simpa [add_assoc] using hdescR.symm
    · refine Finset.prod_congr rfl fun h hh => ?_
      have hne : h ≠ a := (Finset.mem_erase.mp hh).1
      have hne_beq : (a == h) = false := beq_false_of_ne hne.symm
      simp [Finsupp.single_eq_of_ne hne, List.count_cons, hne_beq]

/-- Word-to-Hasse Gate: iterated partial derivatives equal the factorial scaling of `multiHasseDeriv`. -/
theorem pderiv_foldr_eq_factorial_mul_coordHasseDeriv_foldr :
    ∀ (n : ℕ) (w : List (Fin n)) (Q : MvPolynomial (Fin n) ℚ),
      w.foldr (fun h R => MvPolynomial.pderiv h R) Q =
        MvPolynomial.C (∏ h : Fin n, ((w.count h).factorial : ℚ)) *
          (List.finRange n).foldr (fun h R => coordHasseDeriv h (w.count h) R) Q := by
  intro n w Q
  ext e
  rw [coeff_pderiv_foldr, MvPolynomial.coeff_C_mul]
  change _ = (∏ h : Fin n, ((w.count h).factorial : ℚ)) *
    (multiHasseDeriv (fun h => w.count h) Q).coeff e
  rw [coeff_multiHasseDeriv, ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun h _ => ?_
  rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose]

/- Section 2: Splitting off the Last Coordinate -/

/-- Embed `MvPolynomial (Fin n) R` into the first `n` variables of `MvPolynomial (Fin (n + 1)) R`. -/
def embedInit {n : ℕ} {R : Type*} [CommSemiring R] :
    MvPolynomial (Fin n) R →+* MvPolynomial (Fin (n + 1)) R :=
  (MvPolynomial.rename (Fin.castSucc : Fin n → Fin (n + 1))).toRingHom

/-- Embed univariate polynomials into the last variable `X (Fin.last n)`. -/
def embedLast {n : ℕ} {R : Type*} [CommSemiring R] :
    R[X] →+* MvPolynomial (Fin (n + 1)) R :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (Fin.last n))

/-- Extend a multi-index on `Fin n` by a final exponent `b` at `Fin.last n`. -/
def snocFinsupp {n : ℕ} (a : Fin n →₀ ℕ) (b : ℕ) : Fin (n + 1) →₀ ℕ :=
  (∑ h : Fin n, Finsupp.single h.castSucc (a h)) + Finsupp.single (Fin.last n) b

/-- Restrict a multi-index on `Fin (n + 1)` to its first `n` coordinates. -/
def initFinsupp {n : ℕ} (a : Fin (n + 1) →₀ ℕ) : Fin n →₀ ℕ :=
  ∑ h : Fin n, Finsupp.single h (a h.castSucc)

private lemma sum_castSucc_single_apply {n : ℕ} (a : Fin n → ℕ) :
    (∀ i : Fin n, (∑ h : Fin n, Finsupp.single h.castSucc (a h)) i.castSucc = a i) ∧
      (∑ h : Fin n, Finsupp.single h.castSucc (a h)) (Fin.last n) = 0 := by
  let S : Finset (Fin n) → (Fin (n + 1) →₀ ℕ) := fun s => ∑ h ∈ s, Finsupp.single h.castSucc (a h)
  have hs : ∀ s : Finset (Fin n),
      (∀ i : Fin n, S s i.castSucc = if i ∈ s then a i else 0) ∧
        S s (Fin.last n) = 0 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [S]
    | insert h s hh ih =>
      refine ⟨fun i => ?_, ?_⟩
      · rw [show S (insert h s) = Finsupp.single h.castSucc (a h) + S s from by
            simp only [S]; exact Finset.sum_insert hh,
          Finsupp.add_apply, ih.1 i]
        by_cases hih : i = h
        · subst hih; simp [hh]
        · have hne : i.castSucc ≠ h.castSucc := fun heq => hih (Fin.castSucc_injective n heq)
          simp [Finsupp.single_eq_of_ne hne, hih]
      · rw [show S (insert h s) = Finsupp.single h.castSucc (a h) + S s from by
            simp only [S]; exact Finset.sum_insert hh,
          Finsupp.add_apply, ih.2, add_zero, Finsupp.single_eq_of_ne (Fin.castSucc_ne_last h).symm]
  exact ⟨fun i => by simp [S, (hs Finset.univ).1 i], by simp [S, (hs Finset.univ).2]⟩

@[simp] theorem snocFinsupp_castSucc {n : ℕ} (a : Fin n →₀ ℕ) (b : ℕ) (i : Fin n) :
    snocFinsupp a b i.castSucc = a i := by
  unfold snocFinsupp
  rw [Finsupp.add_apply, (sum_castSucc_single_apply a).1 i,
    Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i), add_zero]

@[simp] theorem snocFinsupp_last {n : ℕ} (a : Fin n →₀ ℕ) (b : ℕ) :
    snocFinsupp a b (Fin.last n) = b := by
  unfold snocFinsupp
  rw [Finsupp.add_apply, (sum_castSucc_single_apply a).2, zero_add, Finsupp.single_eq_same]

@[simp] theorem initFinsupp_apply {n : ℕ} (a : Fin (n + 1) →₀ ℕ) (i : Fin n) :
    initFinsupp a i = a i.castSucc := by
  unfold initFinsupp
  rw [sum_single_apply]

@[simp] theorem snocFinsupp_init_last {n : ℕ} (a : Fin (n + 1) →₀ ℕ) :
    snocFinsupp (initFinsupp a) (a (Fin.last n)) = a := by
  ext t
  refine Fin.lastCases ?_ ?_ t
  · simp
  · intro i; simp

theorem snocFinsupp_add {n : ℕ} (a₁ a₂ : Fin n →₀ ℕ) (b₁ b₂ : ℕ) :
    snocFinsupp (a₁ + a₂) (b₁ + b₂) = snocFinsupp a₁ b₁ + snocFinsupp a₂ b₂ := by
  ext t
  refine Fin.lastCases ?_ ?_ t
  · simp
  · intro i; simp

theorem snocFinsupp_eq_iff {n : ℕ} (e : Fin n →₀ ℕ) (b : ℕ) (a : Fin (n + 1) →₀ ℕ) :
    snocFinsupp e b = a ↔ e = initFinsupp a ∧ b = a (Fin.last n) := by
  constructor
  · intro h
    subst h
    refine ⟨?_, by simp⟩
    ext i; simp
  · rintro ⟨rfl, rfl⟩
    exact snocFinsupp_init_last a

private lemma monomial_eq_C_mul_prod_univ {n : ℕ} {R : Type*} [CommSemiring R]
    (a : Fin n →₀ ℕ) (r : R) :
    MvPolynomial.monomial a r =
      MvPolynomial.C r * ∏ h : Fin n, (MvPolynomial.X h : MvPolynomial (Fin n) R) ^ a h := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod]
  congr 1
  change (∏ h ∈ a.support, (MvPolynomial.X h : MvPolynomial (Fin n) R) ^ a h) = _
  exact Finset.prod_subset (Finset.subset_univ a.support)
    (f := fun h : Fin n => (MvPolynomial.X h : MvPolynomial (Fin n) R) ^ a h)
    fun h _ hh => by rw [Finsupp.notMem_support_iff.mp hh, pow_zero]

private lemma embedInit_X {n : ℕ} {R : Type*} [CommSemiring R] (j : Fin n) :
    embedInit (MvPolynomial.X j : MvPolynomial (Fin n) R) = MvPolynomial.X j.castSucc :=
  MvPolynomial.rename_X Fin.castSucc j

private lemma embedInit_C {n : ℕ} {R : Type*} [CommSemiring R] (r : R) :
    embedInit (MvPolynomial.C r : MvPolynomial (Fin n) R) = MvPolynomial.C r :=
  MvPolynomial.rename_C Fin.castSucc r

private lemma embedInit_monomial {n : ℕ} {R : Type*} [CommSemiring R]
    (a : Fin n →₀ ℕ) (r : R) :
    embedInit (MvPolynomial.monomial a r) =
      MvPolynomial.monomial (∑ h : Fin n, Finsupp.single h.castSucc (a h)) r := by
  rw [monomial_eq_C_mul_prod_univ a r, monomial_eq_C_mul_prod_univ _ r, map_mul, embedInit_C,
    map_prod]
  congr 1
  rw [Fin.prod_univ_castSucc, (sum_castSucc_single_apply a).2, pow_zero, mul_one]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, embedInit_X, (sum_castSucc_single_apply a).1 i]

private lemma embedLast_monomial {n : ℕ} {R : Type*} [CommSemiring R]
    (b : ℕ) (s : R) :
    embedLast (n := n) (Polynomial.monomial b s) =
      MvPolynomial.monomial (Finsupp.single (Fin.last n) b) s := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
  simp [embedLast, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial]

theorem coeff_embedInit_mul_embedLast {n : ℕ} {R : Type*} [CommSemiring R]
    (f : MvPolynomial (Fin n) R) (g : R[X]) (a : Fin (n + 1) →₀ ℕ) :
    (embedInit f * embedLast g).coeff a = f.coeff (initFinsupp a) * g.coeff (a (Fin.last n)) := by
  induction f using MvPolynomial.induction_on' generalizing g with
  | add p q hp hq =>
    simp only [map_add, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, hp, hq]
  | monomial e r =>
    induction g using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, hp, hq]
    | monomial b s =>
      rw [embedInit_monomial, embedLast_monomial, MvPolynomial.monomial_mul_monomial,
        show (∑ h : Fin n, Finsupp.single h.castSucc (e h)) + Finsupp.single (Fin.last n) b =
          snocFinsupp e b from rfl,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, Polynomial.coeff_monomial]
      by_cases he : e = initFinsupp a
      · by_cases hb : b = a (Fin.last n)
        · rw [(snocFinsupp_eq_iff e b a).mpr ⟨he, hb⟩]
          simp [he, hb]
        · have hne : snocFinsupp e b ≠ a := fun h => hb ((snocFinsupp_eq_iff e b a).mp h).2
          subst he
          simp [hb, hne]
      · have hne : snocFinsupp e b ≠ a := fun h => he ((snocFinsupp_eq_iff e b a).mp h).1
        simp [he, hne]

theorem coeff_embedInit_mul_embedLast_snoc {n : ℕ} {R : Type*} [CommSemiring R]
    (f : MvPolynomial (Fin n) R) (g : R[X]) (i : Fin n →₀ ℕ) (s : ℕ) :
    (embedInit f * embedLast g).coeff (snocFinsupp i s) = f.coeff i * g.coeff s := by
  rw [coeff_embedInit_mul_embedLast, snocFinsupp_last,
    show initFinsupp (snocFinsupp i s) = i from by ext h; simp]

theorem embedInit_map {n : ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (f : MvPolynomial (Fin n) R) :
    MvPolynomial.map φ (embedInit f) = embedInit (MvPolynomial.map φ f) := by
  simpa [embedInit] using MvPolynomial.map_rename φ Fin.castSucc f

theorem embedLast_map {n : ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (g : R[X]) :
    MvPolynomial.map φ (embedLast (n := n) g) = embedLast (n := n) (g.map φ) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | monomial b s => simp [← Polynomial.C_mul_X_pow_eq_monomial, embedLast, MvPolynomial.map_C]

theorem multiHasseDeriv_embedInit_mul_embedLast {n : ℕ} {R : Type*} [CommSemiring R]
    (c : Fin n → ℕ) (d : ℕ) (f : MvPolynomial (Fin n) R) (g : R[X]) :
    multiHasseDeriv (Fin.snoc c d) (embedInit f * embedLast g) =
      embedInit (multiHasseDeriv c f) * embedLast (Polynomial.hasseDeriv d g) := by
  ext a
  rw [coeff_multiHasseDeriv, coeff_embedInit_mul_embedLast, coeff_embedInit_mul_embedLast,
    coeff_multiHasseDeriv, Polynomial.hasseDeriv_coeff]
  have hsum :
      a + ∑ h : Fin (n + 1), Finsupp.single h (Fin.snoc c d h) =
        snocFinsupp (initFinsupp a + ∑ h : Fin n, Finsupp.single h (c h)) (a (Fin.last n) + d) := by
    ext t
    refine Fin.lastCases ?_ ?_ t
    · rw [Finsupp.add_apply, sum_single_apply, Fin.snoc_last, snocFinsupp_last]
    · intro i
      rw [Finsupp.add_apply, sum_single_apply, Fin.snoc_castSucc, snocFinsupp_castSucc,
        Finsupp.add_apply, initFinsupp_apply, sum_single_apply]
  rw [hsum, snocFinsupp_last, show initFinsupp (snocFinsupp
      (initFinsupp a + ∑ h : Fin n, Finsupp.single h (c h)) (a (Fin.last n) + d)) =
      initFinsupp a + ∑ h : Fin n, Finsupp.single h (c h) from by ext i; simp]
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, initFinsupp_apply]
  ring

theorem rothShift_embedInit {n : ℕ} (V : MvPolynomial (Fin n) ℤ) (x : Fin (n + 1) → ℝ) :
    rothShift (embedInit V) x = embedInit (rothShift V (fun h => x h.castSucc)) := by
  unfold rothShift
  induction V using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, embedInit_X, MvPolynomial.aeval_X, hp]
    rw [map_mul, MvPolynomial.aeval_X, map_mul, map_add, embedInit_X, embedInit_C]

theorem rothShift_embedLast {n : ℕ} (U : ℤ[X]) (x : Fin (n + 1) → ℝ) :
    rothShift (embedLast U) x =
      embedLast (Polynomial.taylor (x (Fin.last n)) (U.map (Int.castRingHom ℝ))) := by
  unfold rothShift
  induction U using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | monomial b s =>
    have hm : embedLast (Polynomial.monomial b s) =
        MvPolynomial.C s * MvPolynomial.X (Fin.last n) ^ b := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      simp [embedLast]
    rw [hm, Polynomial.map_monomial, Polynomial.taylor_monomial, map_mul, map_pow,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X, map_mul, map_pow, map_add]
    simp [embedLast]

/- Section 3: Minimal-Rank Decomposition over Q -/

/-- Existence of a rank-`k` decomposition splitting off the last variable over `ℚ`. -/
def HasRankDecompM {n : ℕ} (Q : MvPolynomial (Fin (n + 1)) ℚ) (k : ℕ) : Prop :=
  ∃ (φ : Fin k → MvPolynomial (Fin n) ℚ) (ψ : Fin k → ℚ[X]),
    Q = ∑ u : Fin k, embedInit (φ u) * embedLast (ψ u)

private lemma embedLast_eq_aeval {n : ℕ} {R : Type*} [CommSemiring R] (g : R[X]) :
    embedLast g = Polynomial.aeval (MvPolynomial.X (Fin.last n)) g := by
  rw [Polynomial.aeval_def, MvPolynomial.algebraMap_eq]
  rfl

theorem hasRankDecompM_of_degreeOf_le {n : ℕ} (Q : MvPolynomial (Fin (n + 1)) ℚ) (rLast : ℕ)
    (hdeg : Q.degreeOf (Fin.last n) ≤ rLast) : HasRankDecompM Q (rLast + 1) := by
  classical
  let ψ : Fin (rLast + 1) → ℚ[X] := fun v => Polynomial.X ^ v.val
  let φ : Fin (rLast + 1) → MvPolynomial (Fin n) ℚ := fun v =>
    ∑ a ∈ Q.support.filter (fun a => a (Fin.last n) = v.val),
      MvPolynomial.monomial (initFinsupp a) (Q.coeff a)
  refine ⟨φ, ψ, ?_⟩
  ext e
  rw [MvPolynomial.coeff_sum]
  simp_rw [coeff_embedInit_mul_embedLast]
  by_cases he : rLast < e (Fin.last n)
  · rw [MvPolynomial.notMem_support_iff.mp
      (MvPolynomial.notMem_support_of_degreeOf_lt (Fin.last n) (hdeg.trans_lt he))]
    refine (Finset.sum_eq_zero fun v _ => ?_).symm
    have hne : e (Fin.last n) ≠ v.val := by omega
    simp [ψ, Polynomial.coeff_X_pow, hne]
  · let v₀ : Fin (rLast + 1) := ⟨e (Fin.last n), Nat.lt_succ_of_le (Nat.le_of_not_lt he)⟩
    rw [Finset.sum_eq_single v₀]
    · simp only [ψ, v₀, Polynomial.coeff_X_pow, ↓reduceIte, mul_one, φ, MvPolynomial.coeff_sum]
      have hterm : ∀ a ∈ Q.support.filter (fun a => a (Fin.last n) = e (Fin.last n)),
          (MvPolynomial.monomial (initFinsupp a) (Q.coeff a)).coeff (initFinsupp e) =
            if a = e then Q.coeff e else 0 := by
        intro a ha
        have ha_last : a (Fin.last n) = e (Fin.last n) := (Finset.mem_filter.mp ha).2
        rw [MvPolynomial.coeff_monomial]
        by_cases hae : a = e
        · subst hae; simp
        · have hne : initFinsupp a ≠ initFinsupp e := fun hinit => by
            apply hae
            rw [← snocFinsupp_init_last a, ← snocFinsupp_init_last e, hinit, ha_last]
          simp [hne, hae]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      split_ifs with hmem
      · rfl
      · by_contra hne0
        apply hmem
        rw [Finset.mem_filter]
        exact ⟨MvPolynomial.mem_support_iff.mpr hne0, rfl⟩
    · intro v _ hvne
      have hne : e (Fin.last n) ≠ v.val := fun h => hvne (Fin.ext h.symm)
      simp [ψ, Polynomial.coeff_X_pow, hne]
    · intro hnot
      exact absurd (Finset.mem_univ v₀) hnot

private lemma shrink_rank_poly {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    [Algebra ℚ A] [Algebra ℚ B] [Algebra ℚ C]
    (eA : A →ₐ[ℚ] C) (eB : B →ₐ[ℚ] C) {k' : ℕ} {Q : C}
    {φ : Fin (k' + 1) → A} {ψ : Fin (k' + 1) → B}
    (hQ : Q = ∑ u : Fin (k' + 1), eA (φ u) * eB (ψ u))
    {c : Fin (k' + 1) → ℚ} (hc : ∑ u : Fin (k' + 1), c u • φ u = 0)
    (u₀ : Fin (k' + 1)) (hu₀ : c u₀ ≠ 0) :
    ∃ (φ' : Fin k' → A) (ψ' : Fin k' → B), Q = ∑ v : Fin k', eA (φ' v) * eB (ψ' v) := by
  let φ' : Fin k' → A := fun v => φ (u₀.succAbove v)
  let ψ' : Fin k' → B := fun v => ψ (u₀.succAbove v) - (c (u₀.succAbove v) / c u₀) • ψ u₀
  refine ⟨φ', ψ', ?_⟩
  have hφ₀ : φ u₀ = ∑ v : Fin k', (-(c (u₀.succAbove v) / c u₀)) • φ (u₀.succAbove v) := by
    have hsplit : c u₀ • φ u₀ + ∑ v : Fin k', c (u₀.succAbove v) • φ (u₀.succAbove v) = 0 := by
      rwa [← Fin.sum_univ_succAbove (fun u => c u • φ u) u₀]
    have hinv := congr_arg (fun p : A => (c u₀)⁻¹ • p) (eq_neg_of_add_eq_zero_left hsplit)
    simp only [smul_smul, inv_mul_cancel₀ hu₀, one_smul, smul_neg, Finset.smul_sum] at hinv
    rw [hinv, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v _ => by rw [← neg_smul]; congr 1; ring
  rw [hQ, Fin.sum_univ_succAbove (fun u => eA (φ u) * eB (ψ u)) u₀, hφ₀, map_sum, Finset.sum_mul]
  have hterm :
      (∑ v : Fin k', eA ((-(c (u₀.succAbove v) / c u₀)) • φ (u₀.succAbove v)) * eB (ψ u₀)) =
        ∑ v : Fin k', -(eA (φ (u₀.succAbove v)) *
          eB ((c (u₀.succAbove v) / c u₀) • ψ u₀)) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [neg_smul, map_neg, neg_mul, map_smul, smul_mul_assoc, map_smul, mul_smul_comm]
  rw [hterm, add_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  dsimp [φ', ψ']
  simp only [map_sub, mul_sub]
  ring

private lemma min_rank_li_m {n k : ℕ} {Q : MvPolynomial (Fin (n + 1)) ℚ}
    (hk : HasRankDecompM Q k) (hmin : ∀ m < k, ¬ HasRankDecompM Q m) (hQ : Q ≠ 0) :
    1 ≤ k ∧ ∃ (φ : Fin k → MvPolynomial (Fin n) ℚ) (ψ : Fin k → ℚ[X]),
      Q = ∑ u : Fin k, embedInit (φ u) * embedLast (ψ u) ∧
      LinearIndependent ℚ φ ∧ LinearIndependent ℚ ψ := by
  cases k with
  | zero =>
    exfalso
    rcases hk with ⟨φ, ψ, h0⟩
    simp at h0
    exact hQ h0
  | succ k' =>
    rcases hk with ⟨φ, ψ, hfg⟩
    refine ⟨Nat.succ_pos k', φ, ψ, hfg, ?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro c hc u₀
      by_contra hu₀
      let eA : MvPolynomial (Fin n) ℚ →ₐ[ℚ] MvPolynomial (Fin (n + 1)) ℚ :=
        MvPolynomial.rename Fin.castSucc
      let eB : ℚ[X] →ₐ[ℚ] MvPolynomial (Fin (n + 1)) ℚ :=
        Polynomial.aeval (MvPolynomial.X (Fin.last n))
      have hQ' : Q = ∑ u : Fin (k' + 1), eA (φ u) * eB (ψ u) := by
        rw [hfg]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← embedLast_eq_aeval]
        rfl
      obtain ⟨φ', ψ', hres⟩ := shrink_rank_poly eA eB hQ' hc u₀ hu₀
      have hres' : Q = ∑ v : Fin k', embedInit (φ' v) * embedLast (ψ' v) := by
        rw [hres]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← embedLast_eq_aeval]
        rfl
      exact hmin k' (Nat.lt_succ_self k') ⟨φ', ψ', hres'⟩
    · rw [Fintype.linearIndependent_iff]
      intro c hc u₀
      by_contra hu₀
      let eA : ℚ[X] →ₐ[ℚ] MvPolynomial (Fin (n + 1)) ℚ :=
        Polynomial.aeval (MvPolynomial.X (Fin.last n))
      let eB : MvPolynomial (Fin n) ℚ →ₐ[ℚ] MvPolynomial (Fin (n + 1)) ℚ :=
        MvPolynomial.rename Fin.castSucc
      have hQ' : Q = ∑ u : Fin (k' + 1), eA (ψ u) * eB (φ u) := by
        rw [hfg]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← embedLast_eq_aeval, mul_comm]
        rfl
      obtain ⟨ψ', φ', hres⟩ := shrink_rank_poly eA eB hQ' hc u₀ hu₀
      have hres' : Q = ∑ v : Fin k', embedInit (φ' v) * embedLast (ψ' v) := by
        rw [hres]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← embedLast_eq_aeval, mul_comm]
        rfl
      exact hmin k' (Nat.lt_succ_self k') ⟨φ', ψ', hres'⟩

theorem exists_min_rank_decomp_m {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℤ) (rLast : ℕ)
    (hP : P ≠ 0) (hdeg : P.degreeOf (Fin.last n) ≤ rLast) :
    ∃ (k : ℕ) (φ : Fin k → MvPolynomial (Fin n) ℚ) (ψ : Fin k → ℚ[X]),
      1 ≤ k ∧ k ≤ rLast + 1 ∧
      MvPolynomial.map (Int.castRingHom ℚ) P = ∑ u : Fin k, embedInit (φ u) * embedLast (ψ u) ∧
      LinearIndependent ℚ φ ∧ LinearIndependent ℚ ψ := by
  classical
  let Q : MvPolynomial (Fin (n + 1)) ℚ := MvPolynomial.map (Int.castRingHom ℚ) P
  have hQne : Q ≠ 0 := fun h0 => hP <|
    MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (h0.trans (map_zero _).symm)
  have hdegQ : Q.degreeOf (Fin.last n) ≤ rLast :=
    MvPolynomial.degreeOf_le_iff.mpr fun a ha =>
      MvPolynomial.degreeOf_le_iff.mp hdeg a (MvPolynomial.support_map_subset (Int.castRingHom ℚ) P ha)
  have hex : ∃ k : ℕ, HasRankDecompM Q k :=
    ⟨rLast + 1, hasRankDecompM_of_degreeOf_le Q rLast hdegQ⟩
  obtain ⟨hk1, φ, ψ, hfg, hli_φ, hli_ψ⟩ :=
    min_rank_li_m (Nat.find_spec hex) (fun m hm => Nat.find_min hex hm) hQne
  exact ⟨Nat.find hex, φ, ψ, hk1,
    Nat.find_min' hex (hasRankDecompM_of_degreeOf_le Q rLast hdegQ), hfg, hli_φ, hli_ψ⟩

/- Section 4: Generalized x Hasse Wronskian and Integral Factorization -/

theorem wronskian_factorization_m {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℤ) (rLast : ℕ)
    (hP : P ≠ 0) (hdeg : P.degreeOf (Fin.last n) ≤ rLast) :
    ∃ (k : ℕ) (w : Fin k → List (Fin n)) (V : MvPolynomial (Fin n) ℤ) (U : ℤ[X]),
      1 ≤ k ∧ k ≤ rLast + 1 ∧ (∀ u : Fin k, (w u).length ≤ u.val) ∧
      V ≠ 0 ∧ U ≠ 0 ∧
      Matrix.det (Matrix.of fun u v : Fin k =>
        multiHasseDeriv (Fin.snoc (fun h => (w u).count h) v.val) P) =
        embedInit V * embedLast U := by
  obtain ⟨k, φ, ψ, hk1, hkr, hPQ, hli_φ, hli_ψ⟩ := exists_min_rank_decomp_m P rLast hP hdeg
  obtain ⟨w, hw_len, hw_det⟩ :=
    PiTower.Round8GeneralizedWronskian.exists_generalized_wronskian_ne_zero φ hli_φ
  let M_V : Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) ℚ) :=
    Matrix.of fun u t : Fin k => multiHasseDeriv (fun h => (w u).count h) (φ t)
  let V_Q : MvPolynomial (Fin n) ℚ := M_V.det
  have hw_mat :
      (Matrix.of fun u t : Fin k => (w u).foldr (fun h R => MvPolynomial.pderiv h R) (φ t)) =
        Matrix.of fun u t : Fin k =>
          MvPolynomial.C (∏ h : Fin n, (((w u).count h).factorial : ℚ)) * M_V u t := by
    refine Matrix.ext fun u t => ?_
    exact pderiv_foldr_eq_factorial_mul_coordHasseDeriv_foldr n (w u) (φ t)
  rw [hw_mat, Matrix.det_mul_column] at hw_det
  have hVQ_ne : V_Q ≠ 0 := right_ne_zero_of_mul hw_det
  let U_Q : ℚ[X] := hasseWronskian ψ
  have hUQ_ne : U_Q ≠ 0 := hasseWronskian_ne_zero hli_ψ
  let A : Matrix (Fin k) (Fin k) (MvPolynomial (Fin (n + 1)) ℤ) :=
    Matrix.of fun u v : Fin k => multiHasseDeriv (Fin.snoc (fun h => (w u).count h) v.val) P
  let W : MvPolynomial (Fin (n + 1)) ℤ := A.det
  have hW_sep : MvPolynomial.map (Int.castRingHom ℚ) W = embedInit V_Q * embedLast U_Q := by
    dsimp [W]
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    let MA : Matrix (Fin k) (Fin k) (MvPolynomial (Fin (n + 1)) ℚ) :=
      Matrix.of fun u t : Fin k => embedInit (multiHasseDeriv (fun h => (w u).count h) (φ t))
    let MB : Matrix (Fin k) (Fin k) (MvPolynomial (Fin (n + 1)) ℚ) :=
      Matrix.of fun t v : Fin k => embedLast (Polynomial.hasseDeriv v.val (ψ t))
    have hmat : A.map (MvPolynomial.map (Int.castRingHom ℚ)) = MA * MB := by
      ext u v
      simp only [Matrix.map_apply, Matrix.of_apply, Matrix.mul_apply, A, MA, MB]
      rw [← multiHasseDeriv_map, hPQ, multiHasseDeriv_sum]
      simp_rw [multiHasseDeriv_embedInit_mul_embedLast]
    rw [hmat, Matrix.det_mul]
    have hMA : MA.det = embedInit V_Q := by
      dsimp [V_Q, MA]
      rw [RingHom.map_det, RingHom.mapMatrix_apply]
      congr 1
    have hMB : MB.det = embedLast U_Q := by
      rw [← Matrix.det_transpose MB]
      dsimp [U_Q, hasseWronskian, MB]
      rw [RingHom.map_det, RingHom.mapMatrix_apply]
      congr 1
    rw [hMA, hMB]
  obtain ⟨cU, U, hcU_ne, hU_prim, hU_ne, hU_eq⟩ := clear_rat_poly_to_primitive U_Q hUQ_ne
  let V_Q' : MvPolynomial (Fin n) ℚ := MvPolynomial.C cU * V_Q
  have hVQ'_ne : V_Q' ≠ 0 := mul_ne_zero (MvPolynomial.C_ne_zero.mpr hcU_ne) hVQ_ne
  have hW_sep' :
      MvPolynomial.map (Int.castRingHom ℚ) W =
        embedInit V_Q' * embedLast (U.map (Int.castRingHom ℚ)) := by
    rw [hW_sep, hU_eq, map_mul, show embedLast (n := n) (Polynomial.C cU) = MvPolynomial.C cU by
      simp [embedLast]]
    have hC : embedInit (n := n) (MvPolynomial.C cU) = MvPolynomial.C cU := embedInit_C cU
    dsimp [V_Q']
    rw [map_mul, hC]
    ring
  have hden_one : ∀ a : Fin n →₀ ℕ, (V_Q'.coeff a).den = 1 := by
    intro a
    let q : ℚ := V_Q'.coeff a
    have hdvd : ∀ b : ℕ, (q.den : ℤ) ∣ U.coeff b := by
      intro b
      have hcoeff := congr_arg (fun Q : MvPolynomial (Fin (n + 1)) ℚ =>
        Q.coeff (snocFinsupp a b)) hW_sep'
      rw [MvPolynomial.coeff_map, eq_intCast, coeff_embedInit_mul_embedLast_snoc,
        Polynomial.coeff_map, eq_intCast] at hcoeff
      have hmul : (((q.den : ℤ) * W.coeff (snocFinsupp a b) : ℤ) : ℚ) =
          ((q.num * U.coeff b : ℤ) : ℚ) := by
        rw [Int.cast_mul, Int.cast_natCast, hcoeff, ← mul_assoc, mul_comm (q.den : ℚ) q,
          Rat.mul_den_eq_num q, ← Int.cast_mul]
      have hcop : IsCoprime (q.den : ℤ) q.num := by
        rw [← Int.natAbs_natCast q.den]
        exact Int.isCoprime_iff_nat_coprime.mpr q.reduced.symm
      exact hcop.dvd_of_dvd_mul_left ⟨W.coeff (snocFinsupp a b), Int.cast_injective hmul.symm⟩
    have hC_dvd : Polynomial.C (q.den : ℤ) ∣ U :=
      (Polynomial.C_dvd_iff_dvd_coeff (q.den : ℤ) U).mpr hdvd
    have hunit : IsUnit (q.den : ℤ) :=
      (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hU_prim) (q.den : ℤ) hC_dvd
    simpa using Int.isUnit_iff_natAbs_eq.mp hunit
  let V : MvPolynomial (Fin n) ℤ :=
    ∑ a ∈ V_Q'.support, MvPolynomial.monomial a (V_Q'.coeff a).num
  have hV_map : MvPolynomial.map (Int.castRingHom ℚ) V = V_Q' := by
    ext a
    rw [MvPolynomial.coeff_map, eq_intCast]
    have hV_coeff : V.coeff a = (V_Q'.coeff a).num := by
      dsimp [V]
      rw [MvPolynomial.coeff_sum]
      by_cases ha : a ∈ V_Q'.support
      · rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba
          rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
          intro h
          exact False.elim (hba h)
        · intro hnot
          exact False.elim (hnot ha)
      · have h0 : V_Q'.coeff a = 0 := MvPolynomial.notMem_support_iff.mp ha
        rw [h0, Rat.num_zero]
        refine Finset.sum_eq_zero fun b hb => ?_
        rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
        intro hba
        subst hba
        exact False.elim (ha hb)
    rw [hV_coeff]
    conv_rhs => rw [← Rat.num_div_den (V_Q'.coeff a), hden_one a]
    simp
  have hV_ne : V ≠ 0 := fun h0 => hVQ'_ne (by rw [← hV_map, h0, map_zero])
  refine ⟨k, w, V, U, hk1, hkr, hw_len, hV_ne, hU_ne, ?_⟩
  apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  change MvPolynomial.map (Int.castRingHom ℚ) W = _
  rw [hW_sep', ← hV_map, map_mul, embedInit_map, embedLast_map]

/- Section 5: Degree, Height, and Index Bounds; Main Structure Theorem -/

private lemma mem_support_multiHasseDeriv_add_le {n : ℕ} {R : Type*} [CommSemiring R]
    {c : Fin n → ℕ} {P : MvPolynomial (Fin n) R} {a : Fin n →₀ ℕ}
    (ha : a ∈ (multiHasseDeriv c P).support) (h : Fin n) :
    a h + c h ≤ P.degreeOf h := by
  rw [MvPolynomial.mem_support_iff, coeff_multiHasseDeriv] at ha
  have hPne : P.coeff (a + ∑ t : Fin n, Finsupp.single t (c t)) ≠ 0 :=
    fun hz => ha (by simp [hz])
  have hmem := MvPolynomial.mem_support_iff.mpr hPne
  have hle := MvPolynomial.monomial_le_degreeOf h hmem
  rwa [Finsupp.add_apply, sum_single_apply] at hle

theorem degreeOf_multiHasseDeriv_le {n : ℕ} {R : Type*} [CommSemiring R]
    (c : Fin n → ℕ) (P : MvPolynomial (Fin n) R) (h : Fin n) :
    (multiHasseDeriv c P).degreeOf h ≤ P.degreeOf h :=
  MvPolynomial.degreeOf_le_iff.mpr fun _ ha =>
    le_trans (Nat.le_add_right _ _) (mem_support_multiHasseDeriv_add_le ha h)

private lemma degreeOf_det_le {n k : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) R)) (h : Fin n) (d : ℕ)
    (hM : ∀ u v : Fin k, (M u v).degreeOf h ≤ d) :
    M.det.degreeOf h ≤ k * d := by
  rw [Matrix.det_apply]
  refine le_trans (MvPolynomial.degreeOf_sum_le h _ _) ?_
  refine Finset.sup_le fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul,
    show ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n) R) =
      MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : R) from by simp]
  refine le_trans (MvPolynomial.degreeOf_C_mul_le _ h _) ?_
  refine le_trans (MvPolynomial.degreeOf_prod_le h _ _) ?_
  calc ∑ u : Fin k, (M (σ u) u).degreeOf h
      ≤ ∑ _u : Fin k, d := Finset.sum_le_sum fun u _ => hM (σ u) u
    _ = k * d := by simp [Finset.sum_const]

private lemma support_card_le_of_degreeOf_le_m {n : ℕ} {R : Type*} [CommSemiring R]
    (Q : MvPolynomial (Fin n) R) {r : Fin n → ℕ} (hdeg : ∀ h : Fin n, Q.degreeOf h ≤ r h) :
    Q.support.card ≤ ∏ h : Fin n, (r h + 1) := by
  classical
  let S : Finset (Fin n → ℕ) := Fintype.piFinset fun h => Finset.range (r h + 1)
  have hinj : Set.InjOn (fun a : Fin n →₀ ℕ => (a : Fin n → ℕ)) ↑Q.support :=
    fun _ _ _ _ hab => DFunLike.coe_injective hab
  have hmaps : Set.MapsTo (fun a : Fin n →₀ ℕ => (a : Fin n → ℕ)) ↑Q.support ↑S := by
    intro a ha
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro h
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (le_trans (MvPolynomial.monomial_le_degreeOf h ha) (hdeg h))
  have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
  simpa [S, Fintype.card_piFinset, Finset.card_range] using hcard

private lemma nat_add_one_le_two_pow_m (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

private lemma mvL1Norm_multiHasseDeriv_le {n : ℕ} (P : MvPolynomial (Fin n) ℤ)
    {r : Fin n → ℕ} (hdeg : ∀ h : Fin n, P.degreeOf h ≤ r h)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ a : Fin n →₀ ℕ, (|P.coeff a| : ℝ) ≤ M)
    (c : Fin n → ℕ) :
    mvL1Norm (multiHasseDeriv c P) ≤
      (∏ h : Fin n, ((r h + 1 : ℕ) : ℝ)) * (∏ h : Fin n, (2 : ℝ) ^ (r h)) * M := by
  let H := multiHasseDeriv c P
  have hdegH : ∀ h : Fin n, H.degreeOf h ≤ r h := fun h =>
    le_trans (degreeOf_multiHasseDeriv_le c P h) (hdeg h)
  have hcoeff_le : ∀ a ∈ H.support, (|H.coeff a| : ℝ) ≤ (∏ h : Fin n, (2 : ℝ) ^ (r h)) * M := by
    intro a ha
    have ha_le : ∀ h : Fin n, a h + c h ≤ r h := fun h =>
      le_trans (mem_support_multiHasseDeriv_add_le ha h) (hdeg h)
    have hch_nat : (∏ h : Fin n, Nat.choose (a h + c h) (c h)) ≤ ∏ h : Fin n, 2 ^ (r h) :=
      Finset.prod_le_prod fun h _ =>
        le_trans (Nat.choose_le_two_pow _ _) (Nat.pow_le_pow_right (by omega) (ha_le h))
    have hch : (∏ h : Fin n, (Nat.choose (a h + c h) (c h) : ℝ)) ≤ ∏ h : Fin n, (2 : ℝ) ^ (r h) := by
      exact_mod_cast hch_nat
    rw [coeff_multiHasseDeriv]
    push_cast
    rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)]
    exact mul_le_mul hch (by exact_mod_cast hM _) (abs_nonneg _)
      (Finset.prod_nonneg fun _ _ => by positivity)
  calc mvL1Norm H
      ≤ ∑ _a ∈ H.support, (∏ h : Fin n, (2 : ℝ) ^ (r h)) * M :=
        Finset.sum_le_sum fun a ha => hcoeff_le a ha
    _ = (H.support.card : ℝ) * ((∏ h : Fin n, (2 : ℝ) ^ (r h)) * M) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((∏ h : Fin n, (r h + 1) : ℕ) : ℝ) * ((∏ h : Fin n, (2 : ℝ) ^ (r h)) * M) :=
        mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (support_card_le_of_degreeOf_le_m H hdegH)) (by positivity)
    _ = (∏ h : Fin n, ((r h + 1 : ℕ) : ℝ)) * (∏ h : Fin n, (2 : ℝ) ^ (r h)) * M := by
        push_cast
        ring

theorem rothIndexGE_multiHasseDeriv {n : ℕ} {P : MvPolynomial (Fin n) ℤ} {x : Fin n → ℝ}
    {r : Fin n → ℕ} {η : ℝ} (hP : RothIndexGE P x r η) (c : Fin n → ℕ)
    (hr : ∀ h : Fin n, 0 < r h) :
    RothIndexGE (multiHasseDeriv c P) x r (max 0 (η - ∑ h : Fin n, (c h : ℝ) / (r h : ℝ))) := by
  intro a ha
  rw [rothShift_multiHasseDeriv, coeff_multiHasseDeriv]
  have ha_nonneg : 0 ≤ ∑ h : Fin n, (a h : ℝ) / (r h : ℝ) :=
    Finset.sum_nonneg fun h _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have ha' : ∑ h : Fin n, (a h : ℝ) / (r h : ℝ) < η - ∑ h : Fin n, (c h : ℝ) / (r h : ℝ) := by
    rcases le_total 0 (η - ∑ h : Fin n, (c h : ℝ) / (r h : ℝ)) with hp | hn
    · rwa [max_eq_right hp] at ha
    · rw [max_eq_left hn] at ha
      linarith
  have hsplit :
      (∑ h : Fin n, ((a + ∑ t : Fin n, Finsupp.single t (c t)) h : ℝ) / (r h : ℝ)) =
        (∑ h : Fin n, (a h : ℝ) / (r h : ℝ)) + ∑ h : Fin n, (c h : ℝ) / (r h : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finsupp.add_apply, sum_single_apply, Nat.cast_add, add_div]
  have hzero := hP (a + ∑ t : Fin n, Finsupp.single t (c t)) (by linarith)
  have hne : ∀ h : Fin n, (r h : ℝ) ≠ 0 := fun h => Nat.cast_ne_zero.mpr (hr h).ne'
  rw [hzero, mul_zero]

private lemma sum_count_eq_length {n : ℕ} (w : List (Fin n)) :
    ∑ h : Fin n, w.count h = w.length := by
  induction w with
  | nil => simp
  | cons a tl ih =>
    rw [List.length_cons, ← ih]
    have hsplit : ∑ h : Fin n, (a :: tl).count h =
        ∑ h : Fin n, (tl.count h + if h = a then 1 else 0) := by
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [List.count_cons]
      by_cases hha : h = a
      · subst hha; simp
      · have hbeq : (a == h) = false := beq_false_of_ne (Ne.symm hha)
        simp [hha, hbeq]
    rw [hsplit, Finset.sum_add_distrib]
    simp

/-- Headline `S`: multivariate Roth Wronskian structure theorem. -/
theorem roth_wronskian_structure :
    ∀ m : ℕ, ∃ K : ℕ, 1 ≤ K ∧
      ∀ (P : MvPolynomial (Fin (m + 2)) ℤ) (r : Fin (m + 2) → ℕ),
        P ≠ 0 →
        (∀ h, 1 ≤ r h) →
        (∀ h, r h ≤ r 0) →
        (∀ h, P.degreeOf h ≤ r h) →
        ∃ (k : ℕ) (V : MvPolynomial (Fin (m + 1)) ℤ) (U : Polynomial ℤ),
          1 ≤ k ∧
          k ≤ r (Fin.last (m + 1)) + 1 ∧
          V ≠ 0 ∧
          U ≠ 0 ∧
          (∀ h : Fin (m + 1), V.degreeOf h ≤ k * r h.castSucc) ∧
          (∀ M : ℝ, (∀ a, (|P.coeff a| : ℝ) ≤ M) →
            (∀ a, (|V.coeff a| : ℝ) ≤ ((K : ℝ) ^ (r 0) * M) ^ k) ∧
            (|U.leadingCoeff| : ℝ) ≤ ((K : ℝ) ^ (r 0) * M) ^ k) ∧
          ∀ (x : Fin (m + 2) → ℝ) (θ ω : ℝ),
            0 < θ - ω →
            θ - ω ≤ 1 →
            (∀ h : Fin (m + 1), (r (Fin.last (m + 1)) : ℝ) ≤ ω * (r h.castSucc : ℝ)) →
            RothIndexGE P x r θ →
            ∀ (i : Fin (m + 1) →₀ ℕ) (s : ℕ),
              (rothShift V (fun h => x h.castSucc)).coeff i ≠ 0 →
              (Polynomial.taylor (x (Fin.last (m + 1))) (U.map (Int.castRingHom ℝ))).coeff s ≠ 0 →
              (k : ℝ) * (θ - ω) ^ 2 / 4 ≤
                (∑ h : Fin (m + 1), (i h : ℝ) / (r h.castSucc : ℝ)) +
                (s : ℝ) / (r (Fin.last (m + 1)) : ℝ) := by
  intro m
  let K : ℕ := 2 ^ (2 * m + 5)
  refine ⟨K, Nat.one_le_pow _ _ (by omega), fun P r hP hr1 hr_le hdeg => ?_⟩
  obtain ⟨k, w, V, U, hk1, hkr, hw_len, hV_ne, hU_ne, hW_eq⟩ :=
    wronskian_factorization_m P (r (Fin.last (m + 1))) hP (hdeg (Fin.last (m + 1)))
  let A : Matrix (Fin k) (Fin k) (MvPolynomial (Fin (m + 2)) ℤ) :=
    Matrix.of fun u v : Fin k => multiHasseDeriv (Fin.snoc (fun h => (w u).count h) v.val) P
  let W : MvPolynomial (Fin (m + 2)) ℤ := A.det
  change W = embedInit V * embedLast U at hW_eq
  refine ⟨k, V, U, hk1, hkr, hV_ne, hU_ne, ?_, ?_, ?_⟩
  · intro h
    have hW_deg : W.degreeOf h.castSucc ≤ k * r h.castSucc :=
      degreeOf_det_le A h.castSucc (r h.castSucc) fun u v =>
        le_trans (degreeOf_multiHasseDeriv_le _ P h.castSucc) (hdeg h.castSucc)
    rw [MvPolynomial.degreeOf_le_iff]
    intro a ha
    have hU_lead : U.coeff U.natDegree ≠ 0 := by
      rw [Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr hU_ne
    have hW_mem : snocFinsupp a U.natDegree ∈ W.support := by
      rw [MvPolynomial.mem_support_iff, hW_eq, coeff_embedInit_mul_embedLast_snoc]
      exact mul_ne_zero (MvPolynomial.mem_support_iff.mp ha) hU_lead
    have hle := MvPolynomial.monomial_le_degreeOf h.castSucc hW_mem
    rw [snocFinsupp_castSucc] at hle
    exact le_trans hle hW_deg
  · intro M hM
    have hM0 : 0 ≤ M := le_trans (by positivity) (hM 0)
    let L : ℝ := (∏ h : Fin (m + 2), ((r h + 1 : ℕ) : ℝ)) *
      (∏ h : Fin (m + 2), (2 : ℝ) ^ (r h)) * M
    have hL0 : 0 ≤ L := by positivity
    have hA_norm : ∀ u v : Fin k, mvL1Norm (A u v) ≤ L := fun u v =>
      mvL1Norm_multiHasseDeriv_le P hdeg hM0 hM _
    have hprod1_nat : (∏ h : Fin (m + 2), (r h + 1)) ≤ (2 ^ (r 0)) ^ (m + 2) := by
      calc (∏ h : Fin (m + 2), (r h + 1))
          ≤ ∏ _h : Fin (m + 2), 2 ^ (r 0) :=
            Finset.prod_le_prod fun h _ =>
              le_trans (Nat.succ_le_succ (hr_le h)) (nat_add_one_le_two_pow_m (r 0))
        _ = (2 ^ (r 0)) ^ (m + 2) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hprod1 : (∏ h : Fin (m + 2), ((r h + 1 : ℕ) : ℝ)) ≤ ((2 : ℝ) ^ (r 0)) ^ (m + 2) := by
      exact_mod_cast hprod1_nat
    have hprod2_nat : (∏ h : Fin (m + 2), 2 ^ (r h)) ≤ (2 ^ (r 0)) ^ (m + 2) := by
      calc (∏ h : Fin (m + 2), 2 ^ (r h))
          ≤ ∏ _h : Fin (m + 2), 2 ^ (r 0) :=
            Finset.prod_le_prod fun h _ => Nat.pow_le_pow_right (by omega) (hr_le h)
        _ = (2 ^ (r 0)) ^ (m + 2) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hprod2 : (∏ h : Fin (m + 2), (2 : ℝ) ^ (r h)) ≤ ((2 : ℝ) ^ (r 0)) ^ (m + 2) := by
      exact_mod_cast hprod2_nat
    have hL_le : L ≤ ((2 : ℝ) ^ (r 0)) ^ (2 * m + 4) * M := by
      have hexp : ((2 : ℝ) ^ (r 0)) ^ (m + 2) * ((2 : ℝ) ^ (r 0)) ^ (m + 2) =
          ((2 : ℝ) ^ (r 0)) ^ (2 * m + 4) := by
        rw [← pow_add]
        congr 1
        omega
      dsimp [L]
      calc (∏ h : Fin (m + 2), ((r h + 1 : ℕ) : ℝ)) * (∏ h : Fin (m + 2), (2 : ℝ) ^ (r h)) * M
          ≤ ((2 : ℝ) ^ (r 0)) ^ (m + 2) * ((2 : ℝ) ^ (r 0)) ^ (m + 2) * M :=
            mul_le_mul (mul_le_mul hprod1 hprod2 (by positivity) (by positivity))
              le_rfl hM0 (by positivity)
        _ = ((2 : ℝ) ^ (r 0)) ^ (2 * m + 4) * M := by rw [hexp]
    have hk_pow : (Nat.factorial k : ℝ) ≤ ((2 : ℝ) ^ (r 0)) ^ k := by
      have h2 : k ≤ 2 ^ r 0 :=
        le_trans hkr (le_trans (Nat.succ_le_succ (hr_le (Fin.last (m + 1))))
          (nat_add_one_le_two_pow_m (r 0)))
      exact_mod_cast le_trans (Nat.factorial_le_pow k) (Nat.pow_le_pow_left h2 k)
    have hW_norm : mvL1Norm W ≤ ((K : ℝ) ^ (r 0) * M) ^ k := by
      have hbase : (2 : ℝ) ^ (r 0) * ((2 : ℝ) ^ (r 0)) ^ (2 * m + 4) = (K : ℝ) ^ (r 0) := by
        calc (2 : ℝ) ^ (r 0) * ((2 : ℝ) ^ (r 0)) ^ (2 * m + 4)
            = ((2 : ℝ) ^ (r 0)) ^ (2 * m + 5) := by rw [← pow_succ']
          _ = ((2 : ℝ) ^ (2 * m + 5)) ^ (r 0) := by rw [← pow_mul, mul_comm, pow_mul]
          _ = (K : ℝ) ^ (r 0) := by dsimp [K]; push_cast; rfl
      calc mvL1Norm W
          ≤ (Nat.factorial k : ℝ) * L ^ k := mvL1Norm_det_le A hL0 hA_norm
        _ ≤ ((2 : ℝ) ^ (r 0)) ^ k * (((2 : ℝ) ^ (r 0)) ^ (2 * m + 4) * M) ^ k :=
            mul_le_mul hk_pow (pow_le_pow_left₀ hL0 hL_le k) (by positivity) (by positivity)
        _ = ((2 : ℝ) ^ (r 0) * (((2 : ℝ) ^ (r 0)) ^ (2 * m + 4) * M)) ^ k := (mul_pow _ _ k).symm
        _ = ((K : ℝ) ^ (r 0) * M) ^ k := by rw [← mul_assoc, hbase]
    have hUlead_ge1 : (1 : ℝ) ≤ (|U.leadingCoeff| : ℝ) := by
      exact_mod_cast Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.mpr hU_ne)
    refine ⟨fun a => ?_, ?_⟩
    · have hcoeff : W.coeff (snocFinsupp a U.natDegree) = V.coeff a * U.leadingCoeff := by
        rw [hW_eq, coeff_embedInit_mul_embedLast_snoc, Polynomial.coeff_natDegree]
      have habs : (|V.coeff a| : ℝ) ≤ (|W.coeff (snocFinsupp a U.natDegree)| : ℝ) := by
        rw [hcoeff]
        push_cast
        rw [abs_mul]
        exact le_mul_of_one_le_right (abs_nonneg _) hUlead_ge1
      exact le_trans habs (le_trans (abs_coeff_le_mvL1Norm W _) hW_norm)
    · have hexV : ∃ a₀ : Fin (m + 1) →₀ ℕ, V.coeff a₀ ≠ 0 := by
        by_contra hnone
        push Not at hnone
        exact hV_ne (by ext a; exact hnone a)
      rcases hexV with ⟨a₀, ha₀⟩
      have hVa₀ : (1 : ℝ) ≤ (|V.coeff a₀| : ℝ) := by exact_mod_cast Int.one_le_abs ha₀
      have hcoeff : W.coeff (snocFinsupp a₀ U.natDegree) = V.coeff a₀ * U.leadingCoeff := by
        rw [hW_eq, coeff_embedInit_mul_embedLast_snoc, Polynomial.coeff_natDegree]
      have habs : (|U.leadingCoeff| : ℝ) ≤ (|W.coeff (snocFinsupp a₀ U.natDegree)| : ℝ) := by
        rw [hcoeff]
        push_cast
        rw [abs_mul]
        exact le_mul_of_one_le_left (abs_nonneg _) hVa₀
      exact le_trans habs (le_trans (abs_coeff_le_mvL1Norm W _) hW_norm)
  · intro x θ ω hα0 hα1 hr_ratio hidx i s hi hs
    have hr_pos : ∀ h : Fin (m + 2), 0 < r h := fun h => hr1 h
    have hrLast1 : 1 ≤ r (Fin.last (m + 1)) := hr1 (Fin.last (m + 1))
    have hrLast_pos : (0 : ℝ) < (r (Fin.last (m + 1)) : ℝ) := Nat.cast_pos.mpr hrLast1
    have hω0 : 0 ≤ ω := by
      have hr0_pos : (0 : ℝ) < (r (Fin.castSucc (0 : Fin (m + 1))) : ℝ) :=
        Nat.cast_pos.mpr (hr1 _)
      have h0 := hr_ratio 0
      nlinarith
    have hW_idx : RothIndexGE W x r ((k : ℝ) * (θ - ω) ^ 2 / 4) := by
      dsimp [W]
      refine rothIndexGE_det A x r
        (fun _ v => max 0 (θ - ω - (v.val : ℝ) / (r (Fin.last (m + 1)) : ℝ))) _ ?_ ?_
      · intro u v
        let c : Fin (m + 2) → ℕ := Fin.snoc (fun h => (w u).count h) v.val
        have hderiv := rothIndexGE_multiHasseDeriv hidx c hr_pos
        refine rothIndexGE_mono ?_ hderiv
        have hsum_le :
            (∑ t : Fin (m + 2), (c t : ℝ) / (r t : ℝ)) ≤
              ω + (v.val : ℝ) / (r (Fin.last (m + 1)) : ℝ) := by
          rw [Fin.sum_univ_castSucc]
          simp only [c, Fin.snoc_castSucc, Fin.snoc_last]
          have hinit_le :
              (∑ h : Fin (m + 1), (((w u).count h : ℕ) : ℝ) / (r h.castSucc : ℝ)) ≤ ω := by
            have hterm : ∀ h : Fin (m + 1),
                (((w u).count h : ℕ) : ℝ) / (r h.castSucc : ℝ) ≤
                  (((w u).count h : ℕ) : ℝ) * (ω / (r (Fin.last (m + 1)) : ℝ)) := fun h => by
              have hrh_pos : (0 : ℝ) < (r h.castSucc : ℝ) := Nat.cast_pos.mpr (hr1 _)
              have hinv : 1 / (r h.castSucc : ℝ) ≤ ω / (r (Fin.last (m + 1)) : ℝ) := by
                rw [div_le_div_iff₀ hrh_pos hrLast_pos, one_mul]
                exact hr_ratio h
              calc (((w u).count h : ℕ) : ℝ) / (r h.castSucc : ℝ)
                  = (((w u).count h : ℕ) : ℝ) * (1 / (r h.castSucc : ℝ)) := by ring
                _ ≤ (((w u).count h : ℕ) : ℝ) * (ω / (r (Fin.last (m + 1)) : ℝ)) :=
                    mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg _)
            calc (∑ h : Fin (m + 1), (((w u).count h : ℕ) : ℝ) / (r h.castSucc : ℝ))
                ≤ ∑ h : Fin (m + 1),
                    (((w u).count h : ℕ) : ℝ) * (ω / (r (Fin.last (m + 1)) : ℝ)) :=
                  Finset.sum_le_sum fun h _ => hterm h
              _ = (((∑ h : Fin (m + 1), (w u).count h : ℕ)) : ℝ) *
                    (ω / (r (Fin.last (m + 1)) : ℝ)) := by
                  rw [← Finset.sum_mul]
                  push_cast
                  rfl
              _ = ((w u).length : ℝ) * (ω / (r (Fin.last (m + 1)) : ℝ)) := by
                  rw [sum_count_eq_length]
              _ ≤ (r (Fin.last (m + 1)) : ℝ) * (ω / (r (Fin.last (m + 1)) : ℝ)) := by
                  have hlen_le : (w u).length ≤ r (Fin.last (m + 1)) := by
                    have h1 := hw_len u
                    have h2 := u.isLt
                    omega
                  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen_le)
                    (div_nonneg hω0 hrLast_pos.le)
              _ = ω := mul_div_cancel₀ ω hrLast_pos.ne'
          linarith
        exact max_le_max le_rfl (by linarith)
      · intro σ
        refine le_trans (index_sum_lower_bound hrLast1 hkr hα0 hα1) ?_
        rw [← Fin.sum_univ_eq_sum_range
          (fun v => max 0 (θ - ω - (v : ℝ) / (r (Fin.last (m + 1)) : ℝ)))]
    by_contra hlt
    push Not at hlt
    have hsum_snoc :
        (∑ t : Fin (m + 2), ((snocFinsupp i s t : ℕ) : ℝ) / (r t : ℝ)) =
          (∑ h : Fin (m + 1), (i h : ℝ) / (r h.castSucc : ℝ)) +
            (s : ℝ) / (r (Fin.last (m + 1)) : ℝ) := by
      rw [Fin.sum_univ_castSucc]
      simp [snocFinsupp_castSucc, snocFinsupp_last]
    have hzero : (rothShift W x).coeff (snocFinsupp i s) = 0 :=
      hW_idx (snocFinsupp i s) (by rw [hsum_snoc]; exact hlt)
    have hshift :
        rothShift W x =
          embedInit (rothShift V (fun h => x h.castSucc)) *
            embedLast (Polynomial.taylor (x (Fin.last (m + 1))) (U.map (Int.castRingHom ℝ))) := by
      rw [hW_eq]
      have hmul : rothShift (embedInit V * embedLast U) x =
          rothShift (embedInit V) x * rothShift (embedLast U) x := by
        simp [rothShift]
      rw [hmul, rothShift_embedInit, rothShift_embedLast]
    rw [hshift, coeff_embedInit_mul_embedLast_snoc] at hzero
    exact mul_ne_zero hi hs hzero

/- Section 6: O3 Controls -/

/-- O3 ratio-hypothesis necessity control: omitting the degree-ratio bound falsifies the index
lower bound for every nonzero pair `(V, U)` at `theta = 0, omega = -1`. -/
theorem o3_ratio_hypothesis_necessity :
    ∀ (m : ℕ) (P : MvPolynomial (Fin (m + 2)) ℤ) (r : Fin (m + 2) → ℕ),
      (∀ h, 1 ≤ r h) →
      ∀ (k : ℕ) (V : MvPolynomial (Fin (m + 1)) ℤ) (U : Polynomial ℤ),
        1 ≤ k →
        V ≠ 0 →
        U ≠ 0 →
        ∃ (x : Fin (m + 2) → ℝ) (θ ω : ℝ) (i : Fin (m + 1) →₀ ℕ) (s : ℕ),
          0 < θ - ω ∧
          θ - ω ≤ 1 ∧
          RothIndexGE P x r θ ∧
          (rothShift V (fun h => x h.castSucc)).coeff i ≠ 0 ∧
          (Polynomial.taylor (x (Fin.last (m + 1))) (U.map (Int.castRingHom ℝ))).coeff s ≠ 0 ∧
          ¬ ((k : ℝ) * (θ - ω) ^ 2 / 4 ≤
            (∑ h : Fin (m + 1), (i h : ℝ) / (r h.castSucc : ℝ)) +
            (s : ℝ) / (r (Fin.last (m + 1)) : ℝ)) := by
  intro m P r _ k V U hk1 hV hU
  have hVR_ne : MvPolynomial.map (Int.castRingHom ℝ) V ≠ 0 := fun h0 =>
    hV (MvPolynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective
      (h0.trans (map_zero _).symm))
  have hex_y : ∃ y : Fin (m + 1) → ℝ,
      MvPolynomial.eval y (MvPolynomial.map (Int.castRingHom ℝ) V) ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hVR_ne (MvPolynomial.funext fun y => by simpa using hnone y)
  rcases hex_y with ⟨y, hy⟩
  have hUR_ne : U.map (Int.castRingHom ℝ) ≠ 0 := fun h0 =>
    hU (Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective
      (h0.trans (Polynomial.map_zero _).symm))
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (U.map (Int.castRingHom ℝ)).roots.toFinset
  have hz_eval : (U.map (Int.castRingHom ℝ)).eval z ≠ 0 := fun h0 =>
    hz (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hUR_ne).mpr h0))
  let x : Fin (m + 2) → ℝ := Fin.snoc y z
  refine ⟨x, 0, -1, 0, 0, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro a ha
    have hnonneg : 0 ≤ ∑ h : Fin (m + 2), (a h : ℝ) / (r h : ℝ) :=
      Finset.sum_nonneg fun h _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    linarith
  · have hsnoc : (fun h : Fin (m + 1) => x h.castSucc) = y :=
      funext fun h => by simp [x]
    rw [hsnoc, rothShift_eq_mvShift_map]
    have hcoeff0 : ∀ Q : MvPolynomial (Fin (m + 1)) ℝ,
        (mvShift y Q).coeff 0 = MvPolynomial.eval y Q := by
      intro Q
      have heval0 : ∀ R : MvPolynomial (Fin (m + 1)) ℝ, R.coeff 0 = MvPolynomial.eval 0 R := by
        intro R
        rw [MvPolynomial.eval_zero]
        rfl
      rw [heval0]
      induction Q using MvPolynomial.induction_on with
      | C c => simp [mvShift]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p j hp =>
        have hX : mvShift y (MvPolynomial.X j) = MvPolynomial.X j + MvPolynomial.C (y j) := by
          simp [mvShift]
        rw [map_mul, map_mul, map_mul, hp, hX, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C,
          Pi.zero_apply, zero_add, MvPolynomial.eval_X]
    rw [hcoeff0]
    exact hy
  · dsimp only [x]
    rw [Fin.snoc_last, Polynomial.taylor_coeff_zero]
    exact hz_eval
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    simp only [Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, zero_div, Finset.sum_const_zero,
      add_zero]
    linarith

/-- O3 characteristic-two control: re-exposes the `ZMod 2` generalized Wronskian failure
together with the explicit vanishing of iterated `pderiv` versus nonvanishing of `coordHasseDeriv`. -/
theorem o3_char_two_wronskian_control :
    (∃ f : Fin 2 → MvPolynomial (Fin 1) (ZMod 2),
      LinearIndependent (ZMod 2) f ∧
      ∀ w : Fin 2 → List (Fin 1),
        Matrix.det (Matrix.of fun u v : Fin 2 =>
          (w u).foldr (fun h Q => MvPolynomial.pderiv h Q) (f v)) = 0 ∨
        ∃ u : Fin 2, (u : ℕ) < (w u).length) ∧
    ([0, 0] : List (Fin 1)).foldr (fun h Q => MvPolynomial.pderiv h Q)
      ((MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) ^ 2) = 0 ∧
    coordHasseDeriv (0 : Fin 1) 2
      ((MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) ^ 2) = 1 := by
  refine ⟨PiTower.Round8GeneralizedWronskian.o3_generalized_wronskian_fails_char_two, ?_, ?_⟩
  · have hp1 : MvPolynomial.pderiv (0 : Fin 1)
        ((MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) ^ 2) = 0 := by
      rw [sq, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, one_mul, mul_one]
      calc MvPolynomial.X (0 : Fin 1) + MvPolynomial.X (0 : Fin 1)
          = MvPolynomial.C (1 + 1 : ZMod 2) * MvPolynomial.X 0 := by
            rw [map_add, MvPolynomial.C_1]; ring
        _ = 0 := by rw [show (1 + 1 : ZMod 2) = 0 by decide, map_zero, zero_mul]
    simp [List.foldr_cons, hp1]
  · ext a
    rw [coeff_coordHasseDeriv, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial,
      MvPolynomial.coeff_one]
    by_cases ha : a = 0
    · subst ha
      simp
    · have ha0 : a 0 ≠ 0 := fun h => ha (Finsupp.ext fun t => by fin_cases t; exact h)
      have hne1 : Finsupp.single (0 : Fin 1) 2 ≠ a + Finsupp.single (0 : Fin 1) 2 := by
        intro heq
        have h0 := congr_arg (fun e : Fin 1 →₀ ℕ => e 0) heq
        simp only [Finsupp.single_eq_same, Finsupp.add_apply] at h0
        exact ha0 (by omega)
      have hne2 : (0 : Fin 1 →₀ ℕ) ≠ a := Ne.symm ha
      simp [hne1, hne2]

end

end PiTower.Staging.W18B1RothWronskianStructure
