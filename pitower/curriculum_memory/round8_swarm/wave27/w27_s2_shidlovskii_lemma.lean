import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PiTower.Verified.Round8SiegelBesselKernelAndOrder

/-
# Shidlovskii's lemma (1959) for linear differential systems

Staging module of Strike 3 (Wave 27, node S2). Canonical owner of `Dop` and `Rform`.

Setting. `K` is a field of characteristic zero, `T` a polynomial and `A` a polynomial matrix.
For a row vector `P` of polynomials put `D(P) = T P' + P A` (`Dop`) and, for power series
`f_1, ..., f_m` with `T f' = A f`, put `R(P) = sum_j P_j f_j` (`Rform`), so that
`R(D P) = T R(P)'` (`Rform_Dop`).

Main results.
* `shidlovskii_lemma`: if the `f_j` are linearly independent over `K[X]`, and `a` is a nonzero
  point with `T(a)` nonzero, there is a constant `c₀` such that every nonzero `P` of degree at
  most `n` whose form vanishes at `0` to order `ν` with `ν > (m - 1) n + c₀` and `ν + t ≥ m n`
  has a nonzero determinant of its first `m` iterates `D^k P`, and `m` iterates of index at most
  `t + c₀` whose values at `a` are linearly independent.
* `det_iterates_ne_zero`: the first of these two conclusions, which needs no condition on `a`
  beyond `T(a)` nonzero.
* O3, `o3_independence_needed`: for the dependent pair `f = (1, 1)` the conclusion fails for
  every constant, so linear independence of `f` cannot be dropped.
* Positive control, `bessel_shidlovskii`: the lemma applied to the system of `(1, J_0, J_0')`
  (`T = X`, which vanishes at `0`, and `A` of degree one), with hypotheses taken from
  `Round8SiegelBesselKernelAndOrder`.

Proof outline.
1. A formal fundamental matrix `W` exists at any point `a` with `T(a)` nonzero (power series in
   a local parameter; polynomials enter through `p ↦ p(X + a)`).
2. For a form `P`, the constant vectors `c` with `P W c = 0` form a subspace of `K^m`. After a
   choice of coordinates `I` on it, every iterate `D^k P` has its `I`-coordinates given by the
   remaining ones through a matrix of rational functions. Its entries are quotients of elements
   of a fixed finite-dimensional space, so their numerators and denominators have degree bounded
   independently of `P`.
3. Stabilisation of the saturated spans of the iterates shows that the first `r = m - |I|`
   iterates are nonsingular on the coordinates outside `I`.
4. Cramer's rule at `0` gives order at most `r n + O(1)` for the form, so a form of order above
   `(m - 1) n + c₀` has full rank.
5. The same fundamental matrix at `a` bounds the multiplicity of the determinant at `a`, which
   gives `m` independent rows at `a`.
-/

namespace PiTower.Staging.W27S2ShidlovskiiLemma

noncomputable section

open scoped Polynomial PowerSeries

variable {K : Type*} [Field K] {m : ℕ}


/-- The row-vector operator `D(P) = T P' + P A` attached to the system `T y' = A y`. -/
def Dop (T : K[X]) (A : Matrix (Fin m) (Fin m) K[X]) (P : Fin m → K[X]) : Fin m → K[X] :=
  fun j => T * Polynomial.derivative (P j) + ∑ i, P i * A i j

/-- The linear form `R(P) = ∑ P_j f_j`, a power series at `0`. -/
def Rform (f : Fin m → K⟦X⟧) (P : Fin m → K[X]) : K⟦X⟧ :=
  ∑ j, (P j : K⟦X⟧) * f j

/-- `D` kills the zero vector. -/
theorem Dop_zero (T : K[X]) (A : Matrix (Fin m) (Fin m) K[X]) : Dop T A 0 = 0 := by
  funext j
  simp [Dop]

/-- `D` is additive. -/
theorem Dop_add (T : K[X]) (A : Matrix (Fin m) (Fin m) K[X]) (P Q : Fin m → K[X]) :
    Dop T A (P + Q) = Dop T A P + Dop T A Q := by
  funext j
  simp only [Dop, Pi.add_apply, map_add, mul_add, add_mul, Finset.sum_add_distrib]
  ring

/-- The Leibniz rule `D(g P) = (T g') P + g D(P)`. -/
theorem Dop_smul (T : K[X]) (A : Matrix (Fin m) (Fin m) K[X]) (g : K[X]) (P : Fin m → K[X]) :
    Dop T A (g • P) = (T * Polynomial.derivative g) • P + g • Dop T A P := by
  funext j
  simp only [Dop, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Polynomial.derivative_mul]
  have h : ∑ i, g * P i * A i j = g * ∑ i, P i * A i j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  linear_combination h

private theorem coe_sum_poly {ι : Type*} (s : Finset ι) (p : ι → K[X]) :
    ((∑ i ∈ s, p i : K[X]) : K⟦X⟧) = ∑ i ∈ s, (p i : K⟦X⟧) := by
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  rfl

/-- `R(D P) = T · R(P)'`. -/
theorem Rform_Dop (T : K[X]) (A : Matrix (Fin m) (Fin m) K[X]) (f : Fin m → K⟦X⟧)
    (hf : ∀ i, (T : K⟦X⟧) * PowerSeries.derivative (f i) = ∑ j, (A i j : K⟦X⟧) * f j)
    (P : Fin m → K[X]) :
    Rform f (Dop T A P) = (T : K⟦X⟧) * PowerSeries.derivative (Rform f P) := by
  have h1 : ∀ j, ((Dop T A P j : K[X]) : K⟦X⟧) * f j =
      (T : K⟦X⟧) * ((Polynomial.derivative (P j) : K[X]) : K⟦X⟧) * f j +
        ∑ i, (P i : K⟦X⟧) * ((A i j : K⟦X⟧) * f j) := by
    intro j
    rw [Dop, Polynomial.coe_add, Polynomial.coe_mul, coe_sum_poly, add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coe_mul, mul_assoc]
  have h2 : PowerSeries.derivative (Rform f P) =
      ∑ j, ((P j : K⟦X⟧) * PowerSeries.derivative (f j) +
        f j * ((Polynomial.derivative (P j) : K[X]) : K⟦X⟧)) := by
    simp only [Rform, map_sum, Derivation.leibniz, smul_eq_mul, PowerSeries.derivative_coe]
  rw [Rform, Finset.sum_congr rfl (fun j _ => h1 j), h2, Finset.sum_add_distrib, Finset.sum_comm,
    Finset.mul_sum]
  have h3 : ∀ i, ∑ j, (P i : K⟦X⟧) * ((A i j : K⟦X⟧) * f j) =
      (P i : K⟦X⟧) * ((T : K⟦X⟧) * PowerSeries.derivative (f i)) := by
    intro i
    rw [hf i, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun i _ => h3 i), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `D` commutes with a change of base field. -/
theorem Dop_map {L : Type*} [Field L] (φ : K →+* L) (T : K[X])
    (A : Matrix (Fin m) (Fin m) K[X]) (P : Fin m → K[X]) :
    (fun j => (Dop T A P j).map φ) =
      Dop (T.map φ) (A.map (Polynomial.map φ)) (fun j => (P j).map φ) := by
  funext j
  simp only [Dop, Polynomial.map_add, Polynomial.map_mul, Polynomial.derivative_map,
    Polynomial.map_sum, Matrix.map_apply]

/-- The iterates of `D` commute with a change of base field. -/
theorem iterate_Dop_map {L : Type*} [Field L] (φ : K →+* L) (T : K[X])
    (A : Matrix (Fin m) (Fin m) K[X]) (P : Fin m → K[X]) (k : ℕ) :
    (fun j => ((Dop T A)^[k] P j).map φ) =
      (Dop (T.map φ) (A.map (Polynomial.map φ)))^[k] (fun j => (P j).map φ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Dop_map, ih]

/- ### Order calculus at `0` -/

private theorem X_pow_dvd_derivative {N : ℕ} {φ : K⟦X⟧} (h : (PowerSeries.X : K⟦X⟧) ^ (N + 1) ∣ φ) :
    (PowerSeries.X : K⟦X⟧) ^ N ∣ PowerSeries.derivative φ := by
  rw [PowerSeries.X_pow_dvd_iff] at h ⊢
  intro k hk
  rw [PowerSeries.coeff_derivative, h (k + 1) (by omega), zero_mul]

private theorem X_pow_dvd_mul_derivative {N : ℕ} (τ : K⟦X⟧) {φ : K⟦X⟧}
    (h : (PowerSeries.X : K⟦X⟧) ^ N ∣ φ) :
    (PowerSeries.X : K⟦X⟧) ^ (N - 1) ∣ τ * PowerSeries.derivative φ := by
  rcases N with _ | N
  · simp
  · exact Dvd.dvd.mul_left (X_pow_dvd_derivative h) τ

/-- Each application of `D` lowers the order of the form at `0` by at most one. -/
theorem X_pow_dvd_Rform_iterate (T : K[X]) (A : Matrix (Fin m) (Fin m) K[X]) (f : Fin m → K⟦X⟧)
    (hf : ∀ i, (T : K⟦X⟧) * PowerSeries.derivative (f i) = ∑ j, (A i j : K⟦X⟧) * f j)
    (P : Fin m → K[X]) {N : ℕ} (h : (PowerSeries.X : K⟦X⟧) ^ N ∣ Rform f P) (k : ℕ) :
    (PowerSeries.X : K⟦X⟧) ^ (N - k) ∣ Rform f ((Dop T A)^[k] P) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply', Rform_Dop T A f hf]
    have := X_pow_dvd_mul_derivative (T : K⟦X⟧) ih
    rwa [Nat.sub_sub] at this

private theorem order_coe_le_natDegree' {p : K[X]} (hp : p ≠ 0) :
    (p : K⟦X⟧).order ≤ (p.natDegree : ℕ∞) := by
  apply PowerSeries.order_le
  rw [Polynomial.coeff_coe]
  exact Polynomial.leadingCoeff_ne_zero.mpr hp

private theorem nat_le_order_of_dvd {b : ℕ} {φ : K⟦X⟧} (h : (PowerSeries.X : K⟦X⟧) ^ b ∣ φ) :
    (b : ℕ∞) ≤ φ.order :=
  PowerSeries.nat_le_order φ b (PowerSeries.X_pow_dvd_iff.mp h)

/-- If `X^b ∣ p · φ`, `p ≠ 0` has degree `≤ D` and `φ` has a nonzero coefficient of index `≤ N`,
then `b ≤ D + N`. -/
private theorem le_of_X_pow_dvd_coe_mul {b D N k : ℕ} {p : K[X]} {φ : K⟦X⟧} (hp : p ≠ 0)
    (hD : p.natDegree ≤ D) (hk : k ≤ N) (hφ : PowerSeries.coeff k φ ≠ 0)
    (h : (PowerSeries.X : K⟦X⟧) ^ b ∣ (p : K⟦X⟧) * φ) : b ≤ D + N := by
  have h1 := nat_le_order_of_dvd h
  rw [PowerSeries.order_mul] at h1
  have h2 : (p : K⟦X⟧).order ≤ (D : ℕ∞) :=
    (order_coe_le_natDegree' hp).trans (by exact_mod_cast hD)
  have h3 : φ.order ≤ (N : ℕ∞) := (PowerSeries.order_le k hφ).trans (by exact_mod_cast hk)
  have h4 : (b : ℕ∞) ≤ ((D + N : ℕ) : ℕ∞) := by
    push_cast
    exact h1.trans (add_le_add h2 h3)
  exact_mod_cast h4

/-- If `X^b ∣ p · φ` and `φ` has a nonzero coefficient of index `≤ o`, then `X^(b - o) ∣ p`. -/
private theorem X_pow_dvd_of_X_pow_dvd_coe_mul {b o k : ℕ} {p : K[X]} {φ : K⟦X⟧} (hk : k ≤ o)
    (hφ : PowerSeries.coeff k φ ≠ 0) (h : (PowerSeries.X : K⟦X⟧) ^ b ∣ (p : K⟦X⟧) * φ) :
    (Polynomial.X : K[X]) ^ (b - o) ∣ p := by
  rw [Polynomial.X_pow_dvd_iff]
  intro i hi
  by_contra hne
  have h1 := nat_le_order_of_dvd h
  rw [PowerSeries.order_mul] at h1
  have h2 : (p : K⟦X⟧).order ≤ (i : ℕ∞) :=
    PowerSeries.order_le i (by rwa [Polynomial.coeff_coe])
  have h3 : φ.order ≤ (k : ℕ∞) := PowerSeries.order_le k hφ
  have h4 : (b : ℕ∞) ≤ ((i + k : ℕ) : ℕ∞) := by
    push_cast
    exact h1.trans (add_le_add h2 h3)
  have h5 : b ≤ i + k := by exact_mod_cast h4
  omega

/- ### Saturated spans and stabilisation -/

/-- The saturation of the `K[X]`-span of the first `r` iterates `D^k P`, `k < r`. -/
private def SatSpan (T : K[X]) (A : Matrix (Fin m) (Fin m) K[X]) (P : Fin m → K[X]) (r : ℕ) :
    Submodule K[X] (Fin m → K[X]) where
  carrier := {v | ∃ h : K[X], h ≠ 0 ∧
    h • v ∈ Submodule.span K[X] (Set.range fun k : Fin r => (Dop T A)^[(k : ℕ)] P)}
  add_mem' := by
    rintro u v ⟨h₁, h₁0, hu⟩ ⟨h₂, h₂0, hv⟩
    refine ⟨h₁ * h₂, mul_ne_zero h₁0 h₂0, ?_⟩
    have e : (h₁ * h₂) • (u + v) = h₂ • (h₁ • u) + h₁ • (h₂ • v) := by
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hu) (Submodule.smul_mem _ _ hv)
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  smul_mem' := by
    rintro g v ⟨h, h0, hv⟩
    exact ⟨h, h0, by rw [smul_comm]; exact Submodule.smul_mem _ _ hv⟩

private theorem mem_SatSpan_iff (T : K[X]) (A : Matrix (Fin m) (Fin m) K[X]) (P : Fin m → K[X]) (r : ℕ)
    (v : Fin m → K[X]) :
    v ∈ SatSpan T A P r ↔ ∃ h : K[X], h ≠ 0 ∧
      h • v ∈ Submodule.span K[X] (Set.range fun k : Fin r => (Dop T A)^[(k : ℕ)] P) :=
  Iff.rfl

private theorem span_le_SatSpan (T : K[X]) (A : Matrix (Fin m) (Fin m) K[X]) (P : Fin m → K[X]) (r : ℕ) :
    Submodule.span K[X] (Set.range fun k : Fin r => (Dop T A)^[(k : ℕ)] P) ≤ SatSpan T A P r :=
  fun v hv => ⟨1, one_ne_zero, by simpa using hv⟩

private theorem iterate_mem_SatSpan_of_lt (T : K[X]) (A : Matrix (Fin m) (Fin m) K[X]) (P : Fin m → K[X])
    {r k : ℕ} (hk : k < r) : (Dop T A)^[k] P ∈ SatSpan T A P r :=
  span_le_SatSpan T A P r (Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩)

private theorem SatSpan_div (T : K[X]) (A : Matrix (Fin m) (Fin m) K[X]) (P : Fin m → K[X]) (r : ℕ)
    {h : K[X]} (h0 : h ≠ 0) {v : Fin m → K[X]} (hv : h • v ∈ SatSpan T A P r) :
    v ∈ SatSpan T A P r := by
  obtain ⟨h', h'0, hv'⟩ := hv
  exact ⟨h' * h, mul_ne_zero h'0 h0, by rwa [mul_smul]⟩

private theorem Dop_mem_SatSpan (T : K[X]) (A : Matrix (Fin m) (Fin m) K[X]) (P : Fin m → K[X]) (r : ℕ)
    (hr : (Dop T A)^[r] P ∈ SatSpan T A P r) {v : Fin m → K[X]} (hv : v ∈ SatSpan T A P r) :
    Dop T A v ∈ SatSpan T A P r := by
  have key : ∀ u ∈ Submodule.span K[X] (Set.range fun k : Fin r => (Dop T A)^[(k : ℕ)] P),
      Dop T A u ∈ SatSpan T A P r := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      have e : Dop T A ((Dop T A)^[(k : ℕ)] P) = (Dop T A)^[(k : ℕ) + 1] P :=
        (Function.iterate_succ_apply' _ _ _).symm
      change Dop T A ((Dop T A)^[(k : ℕ)] P) ∈ _
      rw [e]
      by_cases hk : (k : ℕ) + 1 < r
      · exact iterate_mem_SatSpan_of_lt T A P hk
      · have : (k : ℕ) + 1 = r := by have := k.isLt; omega
        rw [this]
        exact hr
    | zero => rw [Dop_zero]; exact Submodule.zero_mem _
    | add x y hx hy ihx ihy => rw [Dop_add]; exact Submodule.add_mem _ ihx ihy
    | smul g x hx ih =>
      rw [Dop_smul]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (span_le_SatSpan T A P r hx))
        (Submodule.smul_mem _ _ ih)
  obtain ⟨h, h0, hspan⟩ := hv
  have h1 := key _ hspan
  rw [Dop_smul] at h1
  have h2 : (T * Polynomial.derivative h) • v ∈ SatSpan T A P r :=
    Submodule.smul_mem _ _ ⟨h, h0, hspan⟩
  have h3 : h • Dop T A v ∈ SatSpan T A P r := by
    have := Submodule.sub_mem _ h1 h2
    rwa [add_sub_cancel_left] at this
  exact SatSpan_div T A P r h0 h3

private theorem iterate_mem_SatSpan (T : K[X]) (A : Matrix (Fin m) (Fin m) K[X]) (P : Fin m → K[X])
    (r : ℕ) (hr : (Dop T A)^[r] P ∈ SatSpan T A P r) (k : ℕ) :
    (Dop T A)^[k] P ∈ SatSpan T A P r := by
  induction k with
  | zero =>
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · subst h0; exact hr
    · exact iterate_mem_SatSpan_of_lt T A P h0
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact Dop_mem_SatSpan T A P r hr ih

/-- A linearly independent family inside the saturated span of `r` vectors has at most `r`
members. -/
private theorem card_le_of_linearIndependent_mem_SatSpan (T : K[X]) (A : Matrix (Fin m) (Fin m) K[X])
    (P : Fin m → K[X]) (r : ℕ) {ι : Type*} [Fintype ι] (u : ι → Fin m → K[X])
    (hu : LinearIndependent K[X] u) (hmem : ∀ i, u i ∈ SatSpan T A P r) :
    Fintype.card ι ≤ r := by
  classical
  choose h h0 hspan using hmem
  have hli : LinearIndependent K[X] (fun i => h i • u i) := by
    rw [Fintype.linearIndependent_iff] at hu ⊢
    intro c hc i
    have h1 : ∑ i, (c i * h i) • u i = 0 := by
      rw [← hc]
      exact Finset.sum_congr rfl fun i _ => mul_smul _ _ _
    have h2 := hu _ h1 i
    exact (mul_eq_zero.mp h2).resolve_right (h0 i)
  have hsub : Set.range (fun i => h i • u i) ⊆
      ↑(Submodule.span K[X] (Set.range fun k : Fin r => (Dop T A)^[(k : ℕ)] P)) := by
    rintro _ ⟨i, rfl⟩
    exact hspan i
  have h1 := linearIndependent_le_span_aux' _ hli _ hsub
  have h2 : Fintype.card ↑(Set.range fun k : Fin r => (Dop T A)^[(k : ℕ)] P) ≤ Fintype.card (Fin r) :=
    Fintype.card_range_le _
  rw [Fintype.card_fin] at h2
  exact h1.trans h2


/- ### Rational ratios inside a finite-dimensional space have bounded degree -/

/-- Shidlovskii's bounded-degree lemma. Let `Φ_1, …, Φ_N` be elements of a domain `R` containing
`K[X]`. There is a constant `c` such that whenever a quotient of two `K`-linear combinations of
the `Φ_s` is a rational function, it is a quotient of polynomials of degree at most `c`, and the
denominator depends only on the denominator combination. -/
private theorem bounded_ratio {R : Type*} [CommRing R] [IsDomain R] (ι : K[X] →+* R)
    (hι : Function.Injective ι) {σ : Type*} [Fintype σ] (Φ : σ → R) :
    ∃ c : ℕ, ∀ γ' : σ → K, (∑ s, ι (Polynomial.C (γ' s)) * Φ s) ≠ 0 →
      ∃ q₀ : K[X], q₀ ≠ 0 ∧ q₀.natDegree ≤ c ∧
        ∀ (γ : σ → K) (p q : K[X]), q ≠ 0 →
          ι q * (∑ s, ι (Polynomial.C (γ s)) * Φ s) =
            ι p * (∑ s, ι (Polynomial.C (γ' s)) * Φ s) →
          ∃ p₀ : K[X], p₀.natDegree ≤ c ∧
            ι q₀ * (∑ s, ι (Polynomial.C (γ s)) * Φ s) =
              ι p₀ * (∑ s, ι (Polynomial.C (γ' s)) * Φ s) := by
  classical
  let _ : Algebra K[X] R := ι.toAlgebra
  have hsmul : ∀ (g : K[X]) (x : R), g • x = ι g * x := fun g x => rfl
  have : Module.IsTorsionFree K[X] R := by
    refine ⟨fun r hr x y hxy => ?_⟩
    have hr0 : ι r ≠ 0 := fun h => hr.ne_zero (hι (by rw [h, map_zero]))
    have hxy' : ι r * x = ι r * y := hxy
    exact mul_left_cancel₀ hr0 hxy'
  let M : Submodule K[X] R := Submodule.span K[X] (Set.range Φ)
  have : Module.Finite K[X] M := Module.Finite.span_of_finite K[X] (Set.finite_range Φ)
  obtain ⟨ρ, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := K[X]) (M := M)
  have hΦ : ∀ s, Φ s ∈ M := fun s => Submodule.subset_span ⟨s, rfl⟩
  let g : σ → Fin ρ → K[X] := fun s l => b.repr ⟨Φ s, hΦ s⟩ l
  let c : ℕ := Finset.univ.sup fun s => Finset.univ.sup fun l => (g s l).natDegree
  have hg : ∀ s l, (g s l).natDegree ≤ c := fun s l =>
    (Finset.le_sup (f := fun l => (g s l).natDegree) (Finset.mem_univ l)).trans
      (Finset.le_sup (f := fun s => Finset.univ.sup fun l => (g s l).natDegree) (Finset.mem_univ s))
  let comb : (σ → K) → M := fun γ => ∑ s, Polynomial.C (γ s) • (⟨Φ s, hΦ s⟩ : M)
  have hcomb_val : ∀ γ, ((comb γ : M) : R) = ∑ s, ι (Polynomial.C (γ s)) * Φ s := by
    intro γ
    simp only [comb, Submodule.coe_sum, Submodule.coe_smul, hsmul]
  have hrepr : ∀ γ l, b.repr (comb γ) l = ∑ s, Polynomial.C (γ s) * g s l := by
    intro γ l
    simp only [comb, map_sum, map_smul]
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_congr rfl fun s _ => rfl
  have hdeg : ∀ γ l, (b.repr (comb γ) l).natDegree ≤ c := by
    intro γ l
    rw [hrepr]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s _ => ?_
    exact (Polynomial.natDegree_C_mul_le _ _).trans (hg s l)
  refine ⟨c, fun γ' hy => ?_⟩
  have hy' : comb γ' ≠ 0 := by
    intro h
    apply hy
    rw [← hcomb_val, h]
    rfl
  obtain ⟨l, hl⟩ : ∃ l, b.repr (comb γ') l ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hy' (b.repr.map_eq_zero_iff.mp (Finsupp.ext hcon))
  refine ⟨b.repr (comb γ') l, hl, hdeg γ' l, fun γ p q hq hrel => ⟨b.repr (comb γ) l, hdeg γ l, ?_⟩⟩
  rw [← hcomb_val, ← hcomb_val] at hrel ⊢
  have hrelM : q • comb γ = p • comb γ' := Subtype.ext (by
    simp only [Submodule.coe_smul, hsmul]
    exact hrel)
  have hcoord : q * b.repr (comb γ) l = p * b.repr (comb γ') l := by
    have h1 := congrArg (fun x => b.repr x l) hrelM
    simpa only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] using h1
  have hq' : ι q ≠ 0 := fun h => hq (hι (by rw [h, map_zero]))
  apply mul_left_cancel₀ hq'
  calc ι q * (ι (b.repr (comb γ') l) * ((comb γ : M) : R))
      = ι (b.repr (comb γ') l) * (ι q * ((comb γ : M) : R)) := by ring
    _ = ι (b.repr (comb γ') l) * (ι p * ((comb γ' : M) : R)) := by rw [hrel]
    _ = ι (p * b.repr (comb γ') l) * ((comb γ' : M) : R) := by rw [map_mul]; ring
    _ = ι (q * b.repr (comb γ) l) * ((comb γ' : M) : R) := by rw [hcoord]
    _ = ι q * (ι (b.repr (comb γ) l) * ((comb γ' : M) : R)) := by rw [map_mul]; ring

/- ### Nonzero forms of bounded degree have bounded order -/

/-- If `f_1, …, f_m` are linearly independent over `K[X]`, the nonzero forms `∑ g_j f_j` with
`deg g_j ≤ c` have order at `0` bounded by a constant depending only on `c`. -/
theorem bounded_order (f : Fin m → K⟦X⟧) (hf : ∀ g : Fin m → K[X], Rform f g = 0 → g = 0)
    (c : ℕ) :
    ∃ N : ℕ, ∀ g : Fin m → K[X], (∀ j, (g j).natDegree ≤ c) → g ≠ 0 →
      ∃ k, k ≤ N ∧ PowerSeries.coeff k (Rform f g) ≠ 0 := by
  classical
  let L : (Fin m → Polynomial.degreeLT K (c + 1)) →ₗ[K] K⟦X⟧ :=
    { toFun := fun v => Rform f (fun j => ((v j : Polynomial.degreeLT K (c + 1)) : K[X]))
      map_add' := by
        intro u v
        change ∑ j, (((u j + v j : Polynomial.degreeLT K (c + 1)) : K[X]) : K⟦X⟧) * f j =
          ∑ j, (((u j : Polynomial.degreeLT K (c + 1)) : K[X]) : K⟦X⟧) * f j +
            ∑ j, (((v j : Polynomial.degreeLT K (c + 1)) : K[X]) : K⟦X⟧) * f j
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Submodule.coe_add, Polynomial.coe_add, add_mul]
      map_smul' := by
        intro a v
        change ∑ j, (((a • v j : Polynomial.degreeLT K (c + 1)) : K[X]) : K⟦X⟧) * f j =
          a • ∑ j, (((v j : Polynomial.degreeLT K (c + 1)) : K[X]) : K⟦X⟧) * f j
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Submodule.coe_smul, Polynomial.smul_eq_C_mul, Polynomial.coe_mul, Polynomial.coe_C,
          mul_assoc, ← PowerSeries.smul_eq_C_mul] }
  let kerN : ℕ → Submodule K (Fin m → Polynomial.degreeLT K (c + 1)) := fun n =>
    ⨅ k ∈ Finset.range n, LinearMap.ker ((PowerSeries.coeff k : K⟦X⟧ →ₗ[K] K) ∘ₗ L)
  have hmem : ∀ n v, v ∈ kerN n ↔ ∀ k < n, PowerSeries.coeff k (L v) = 0 := by
    intro n v
    simp only [kerN, Submodule.mem_iInf, Finset.mem_range, LinearMap.mem_ker, LinearMap.comp_apply]
  let F : ℕ →o (Submodule K (Fin m → Polynomial.degreeLT K (c + 1)))ᵒᵈ :=
    { toFun := fun n => OrderDual.toDual (kerN n)
      monotone' := by
        intro a b hab
        change kerN b ≤ kerN a
        intro v hv
        rw [hmem] at hv ⊢
        exact fun k hk => hv k (lt_of_lt_of_le hk hab) }
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes F
  refine ⟨n, fun g hg g0 => ?_⟩
  by_contra hcon
  push Not at hcon
  let v : Fin m → Polynomial.degreeLT K (c + 1) := fun j => ⟨g j, Polynomial.mem_degreeLT.mpr
    ((Polynomial.degree_le_natDegree).trans_lt (by exact_mod_cast Nat.lt_succ_of_le (hg j)))⟩
  have hLv : L v = Rform f g := rfl
  have hv : v ∈ kerN n := by
    rw [hmem]
    intro k hk
    rw [hLv]
    exact hcon k hk.le
  have hall : ∀ k, PowerSeries.coeff k (Rform f g) = 0 := by
    intro k
    have h1 : kerN n = kerN (max n (k + 1)) := by
      have := hn (max n (k + 1)) (le_max_left _ _)
      exact OrderDual.toDual.injective this
    rw [h1, hmem] at hv
    rw [← hLv]
    exact hv k (lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right _ _))
  exact g0 (hf g (PowerSeries.ext hall))

/- ### Extracting a nonsingular square matrix from a separating family of rows -/

/-- A family of row vectors that separates points of `K^ι` contains a nonsingular square
block of rows. -/
theorem exists_det_ne_zero_of_separating {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*}
    (v : κ → ι → K) (h : ∀ d : ι → K, (∀ k, ∑ i, v k i * d i = 0) → d = 0) :
    ∃ e : ι → κ, Matrix.det (Matrix.of fun i i' => v (e i) i') ≠ 0 := by
  classical
  have hspan : Submodule.span K (Set.range v) = ⊤ := by
    by_contra hne
    obtain ⟨φ, φ0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    apply φ0
    have hφ : ∀ w : ι → K, φ w = ∑ i, w i * φ (fun j => if i = j then 1 else 0) := by
      intro w
      rw [LinearMap.pi_apply_eq_sum_univ φ w]
      rfl
    have hd := h (fun i => φ (fun j => if i = j then 1 else 0)) (fun k => by
      rw [← hφ]
      exact hle (Submodule.subset_span ⟨k, rfl⟩))
    have hd' : ∀ i, φ (fun j => if i = j then 1 else 0) = 0 := congrFun hd
    refine LinearMap.ext fun w => ?_
    rw [hφ]
    simp [hd']
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent K (Set.range v)
  have hb_top : ⊤ ≤ Submodule.span K (Set.range ((↑) : b → ι → K)) := by
    rw [Subtype.range_coe, hb_span, hspan]
  let B := Module.Basis.mk hb_li hb_top
  have : Fintype b := FiniteDimensional.fintypeBasisIndex B
  have hcard : Fintype.card ι = Fintype.card b := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_fintype_fun_eq_card]
  let eqv : ι ≃ b := Fintype.equivOfCardEq hcard
  have hex : ∀ i, ∃ k, v k = (eqv i : ι → K) := fun i => hb_sub (eqv i).2
  choose e he using hex
  refine ⟨e, ?_⟩
  have hrows : LinearIndependent K (Matrix.of fun i i' => v (e i) i').row := by
    have h1 : (Matrix.of fun i i' => v (e i) i').row = ((↑) : b → ι → K) ∘ eqv := by
      funext i
      exact he i
    rw [h1]
    exact hb_li.comp eqv eqv.injective
  have hunit := Matrix.linearIndependent_row_iff_isUnit.mp hrows
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero

/- ### Degree of a determinant of polynomials -/

private theorem natDegree_det_le {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K[X]) (d : ℕ)
    (h : ∀ i j, (M i j).natDegree ≤ d) : M.det.natDegree ≤ Fintype.card ι * d := by
  rw [Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : ι, d := Finset.sum_le_sum fun i _ => h _ _
    _ = Fintype.card ι * d := by simp


/- ### Translation to a base point `a` and formal solutions there -/

/-- The translation `p(X) ↦ p(X + a)`, with values in power series. -/
private def tr (a : K) : K[X] →+* K⟦X⟧ :=
  (Polynomial.coeToPowerSeries.ringHom).comp
    (Polynomial.compRingHom (Polynomial.X + Polynomial.C a))

private theorem tr_apply (a : K) (p : K[X]) :
    tr a p = ((p.comp (Polynomial.X + Polynomial.C a) : K[X]) : K⟦X⟧) := rfl

private theorem tr_injective (a : K) : Function.Injective (tr a) := by
  intro p q h
  rw [tr_apply, tr_apply] at h
  have h2 := Polynomial.coe_inj.mp h
  rw [← Polynomial.taylor_apply, ← Polynomial.taylor_apply] at h2
  exact Polynomial.taylor_injective a h2

private theorem constantCoeff_tr (a : K) (p : K[X]) :
    PowerSeries.constantCoeff (tr a p) = p.eval a := by
  rw [tr_apply, Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.eval_comp]
  simp

private theorem derivative_tr (a : K) (p : K[X]) :
    PowerSeries.derivative (tr a p) = tr a (Polynomial.derivative p) := by
  rw [tr_apply, tr_apply, PowerSeries.derivative_coe, Polynomial.derivative_comp]
  simp

private theorem tr_C (a c : K) : tr a (Polynomial.C c) = PowerSeries.C c := by
  rw [tr_apply, Polynomial.C_comp, Polynomial.coe_C]

/-- The derivation `τ · d/dX` with `τ = T(X + a)`. -/
private def del (a : K) (T : K[X]) (x : K⟦X⟧) : K⟦X⟧ := tr a T * PowerSeries.derivative x

/-- The pairing of a polynomial row vector with a power-series column vector at the base point. -/
private def pair (a : K) (Q : Fin m → K[X]) (u : Fin m → K⟦X⟧) : K⟦X⟧ := ∑ j, tr a (Q j) * u j

private theorem del_pair (a : K) (T : K[X]) (A : Matrix (Fin m) (Fin m) K[X]) (u : Fin m → K⟦X⟧)
    (hu : ∀ j, del a T (u j) = ∑ i, tr a (A j i) * u i) (Q : Fin m → K[X]) :
    del a T (pair a Q u) = pair a (Dop T A Q) u := by
  have h1 : ∀ j, tr a (Dop T A Q j) * u j =
      tr a T * tr a (Polynomial.derivative (Q j)) * u j +
        ∑ i, tr a (Q i) * (tr a (A i j) * u j) := by
    intro j
    rw [Dop, map_add, map_mul, map_sum, add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, mul_assoc]
  have h2 : PowerSeries.derivative (pair a Q u) =
      ∑ j, (tr a (Q j) * PowerSeries.derivative (u j) +
        u j * tr a (Polynomial.derivative (Q j))) := by
    simp only [pair, map_sum, Derivation.leibniz, smul_eq_mul, derivative_tr]
  symm
  rw [pair, Finset.sum_congr rfl (fun j _ => h1 j), del, h2, Finset.sum_add_distrib,
    Finset.sum_comm, Finset.mul_sum]
  have h3 : ∀ i, ∑ j, tr a (Q i) * (tr a (A i j) * u j) =
      tr a (Q i) * (tr a T * PowerSeries.derivative (u i)) := by
    intro i
    have := hu i
    rw [del] at this
    rw [this, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun i _ => h3 i), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem iterate_del_pair (a : K) (T : K[X]) (A : Matrix (Fin m) (Fin m) K[X])
    (u : Fin m → K⟦X⟧) (hu : ∀ j, del a T (u j) = ∑ i, tr a (A j i) * u i) (P : Fin m → K[X])
    (k : ℕ) : (del a T)^[k] (pair a P u) = pair a ((Dop T A)^[k] P) u := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, del_pair a T A u hu]

/-- The solution `W c` attached to a constant vector `c`. -/
private def sol (W : Matrix (Fin m) (Fin m) K⟦X⟧) (c : Fin m → K) (j : Fin m) : K⟦X⟧ :=
  ∑ l, W j l * PowerSeries.C (c l)

private theorem del_sol (a : K) (T : K[X]) (A : Matrix (Fin m) (Fin m) K[X])
    (W : Matrix (Fin m) (Fin m) K⟦X⟧)
    (hW : ∀ i j, tr a T * PowerSeries.derivative (W i j) = ∑ l, tr a (A i l) * W l j)
    (c : Fin m → K) (j : Fin m) :
    del a T (sol W c j) = ∑ i, tr a (A j i) * sol W c i := by
  have h1 : del a T (sol W c j) = ∑ l, PowerSeries.C (c l) * ∑ i, tr a (A j i) * W i l := by
    simp only [del, sol, map_sum, Derivation.leibniz, smul_eq_mul, PowerSeries.derivative_C,
      mul_zero, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := hW j l
    rw [← Finset.mul_sum, ← this]
    ring
  rw [h1]
  simp only [sol, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  ring

private theorem constantCoeff_sol (W : Matrix (Fin m) (Fin m) K⟦X⟧)
    (hW0 : ∀ i j, PowerSeries.constantCoeff (W i j) = if i = j then 1 else 0)
    (c : Fin m → K) (j : Fin m) : PowerSeries.constantCoeff (sol W c j) = c j := by
  simp [sol, hW0]

private theorem constantCoeff_pair_sol (a : K) (W : Matrix (Fin m) (Fin m) K⟦X⟧)
    (hW0 : ∀ i j, PowerSeries.constantCoeff (W i j) = if i = j then 1 else 0)
    (Q : Fin m → K[X]) (c : Fin m → K) :
    PowerSeries.constantCoeff (pair a Q (sol W c)) = ∑ j, (Q j).eval a * c j := by
  simp only [pair, map_sum, map_mul, constantCoeff_tr, constantCoeff_sol W hW0]

/- ### Separation: a power series is determined by the constant terms of its `del`-iterates -/

private theorem X_pow_dvd_del (a : K) (T : K[X]) {N : ℕ} {x : K⟦X⟧}
    (h : (PowerSeries.X : K⟦X⟧) ^ (N + 1) ∣ x) : (PowerSeries.X : K⟦X⟧) ^ N ∣ del a T x :=
  Dvd.dvd.mul_left (X_pow_dvd_derivative h) _

private theorem X_pow_dvd_iterate_del (a : K) (T : K[X]) {N : ℕ} {x : K⟦X⟧}
    (h : (PowerSeries.X : K⟦X⟧) ^ N ∣ x) (k : ℕ) :
    (PowerSeries.X : K⟦X⟧) ^ (N - k) ∣ (del a T)^[k] x := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have := X_pow_dvd_mul_derivative (tr a T) ih
    rwa [Nat.sub_sub] at this

private theorem coeff_mul_of_X_pow_dvd (τ : K⟦X⟧) {k : ℕ} {y : K⟦X⟧}
    (h : (PowerSeries.X : K⟦X⟧) ^ k ∣ y) :
    PowerSeries.coeff k (τ * y) = PowerSeries.constantCoeff τ * PowerSeries.coeff k y := by
  obtain ⟨z, rfl⟩ := h
  have e : τ * (PowerSeries.X ^ k * z) = PowerSeries.X ^ k * (τ * z) := by ring
  rw [e, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  simp only [le_refl, ↓reduceIte, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    map_mul]

private theorem constantCoeff_iterate_del (a : K) (T : K[X]) (k : ℕ) (x : K⟦X⟧)
    (h : (PowerSeries.X : K⟦X⟧) ^ k ∣ x) :
    PowerSeries.constantCoeff ((del a T)^[k] x) =
      (k.factorial : K) * (T.eval a) ^ k * PowerSeries.coeff k x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih _ (X_pow_dvd_del a T h), del,
      coeff_mul_of_X_pow_dvd _ (X_pow_dvd_derivative h), constantCoeff_tr,
      PowerSeries.coeff_derivative, Nat.factorial_succ]
    push_cast
    ring

private theorem X_pow_dvd_of_constantCoeff_iterate_del [CharZero K] (a : K) (T : K[X])
    (hT : T.eval a ≠ 0) (x : K⟦X⟧) (N : ℕ)
    (h : ∀ k < N, PowerSeries.constantCoeff ((del a T)^[k] x) = 0) :
    (PowerSeries.X : K⟦X⟧) ^ N ∣ x := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 := ih fun k hk => h k (Nat.lt_succ_of_lt hk)
    have h2 := constantCoeff_iterate_del a T N x h1
    rw [h N (Nat.lt_succ_self N)] at h2
    have h3 : PowerSeries.coeff N x = 0 := by
      have hfac : (N.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
      have := h2.symm
      rcases mul_eq_zero.mp this with h4 | h4
      · exact absurd h4 (mul_ne_zero hfac (pow_ne_zero _ hT))
      · exact h4
    rw [PowerSeries.X_pow_dvd_iff] at h1 ⊢
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact h1 i hlt
    · exact h3

private theorem eq_zero_of_constantCoeff_iterate_del [CharZero K] (a : K) (T : K[X])
    (hT : T.eval a ≠ 0) (x : K⟦X⟧)
    (h : ∀ k, PowerSeries.constantCoeff ((del a T)^[k] x) = 0) : x = 0 := by
  ext n
  have h1 := X_pow_dvd_of_constantCoeff_iterate_del a T hT x (n + 1) fun k _ => h k
  rw [PowerSeries.X_pow_dvd_iff] at h1
  simpa using h1 n (Nat.lt_succ_self n)

/- ### Existence of a formal fundamental matrix at a regular point -/

/-- Taylor coefficients of the solution of `W' = M W`, `W(0) = 1`. -/
private def wc (Mc : ℕ → Matrix (Fin m) (Fin m) K) : ℕ → Matrix (Fin m) (Fin m) K
  | 0 => 1
  | n + 1 => ((n : K) + 1)⁻¹ • ∑ k ∈ Finset.range (n + 1), Mc k * wc Mc (n - k)
decreasing_by omega

private theorem exists_matrix_ode [CharZero K] (Mx : Matrix (Fin m) (Fin m) K⟦X⟧) :
    ∃ W : Matrix (Fin m) (Fin m) K⟦X⟧,
      (∀ i j, PowerSeries.derivative (W i j) = ∑ l, Mx i l * W l j) ∧
      (∀ i j, PowerSeries.constantCoeff (W i j) = if i = j then 1 else 0) := by
  let Mc : ℕ → Matrix (Fin m) (Fin m) K := fun k i j => PowerSeries.coeff k (Mx i j)
  refine ⟨fun i j => PowerSeries.mk fun n => wc Mc n i j, fun i j => ?_, fun i j => ?_⟩
  · ext n
    have hn : ((n : K) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, map_sum, wc]
    simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply, smul_eq_mul,
      PowerSeries.coeff_mul, PowerSeries.coeff_mk]
    rw [mul_comm, mul_inv_cancel_left₀ hn, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun p q => PowerSeries.coeff p (Mx i l) * wc Mc q l j) n).symm
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, wc,
      Matrix.one_apply]

/-- A formal fundamental matrix of `T y' = A y` at the base point `a`. -/
private structure FundSys (T : K[X]) (A : Matrix (Fin m) (Fin m) K[X]) (a : K) where
  /-- The matrix of solutions. -/
  W : Matrix (Fin m) (Fin m) K⟦X⟧
  ode : ∀ i j, tr a T * PowerSeries.derivative (W i j) = ∑ l, tr a (A i l) * W l j
  init : ∀ i j, PowerSeries.constantCoeff (W i j) = if i = j then 1 else 0

private theorem exists_fundSys [CharZero K] (T : K[X]) (A : Matrix (Fin m) (Fin m) K[X]) (a : K)
    (hT : T.eval a ≠ 0) : Nonempty (FundSys T A a) := by
  have hτ : PowerSeries.constantCoeff (tr a T) ≠ 0 := by rwa [constantCoeff_tr]
  obtain ⟨W, hode, hinit⟩ := exists_matrix_ode (fun i l => (tr a T)⁻¹ * tr a (A i l))
  refine ⟨⟨W, fun i j => ?_, hinit⟩⟩
  rw [hode, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← mul_assoc, ← mul_assoc, PowerSeries.mul_inv_cancel _ hτ, one_mul]


/- ### The constant vectors whose solutions are annihilated by the form -/

/-- Constant vectors orthogonal to every evaluated iterate `(D^k P)(a)`. -/
private def kerC (T : K[X]) (A : Matrix (Fin m) (Fin m) K[X]) (a : K) (P : Fin m → K[X]) :
    Submodule K (Fin m → K) where
  carrier := {c | ∀ k : ℕ, ∑ j, ((Dop T A)^[k] P j).eval a * c j = 0}
  add_mem' := by
    intro c d hc hd k
    have e : ∑ j, ((Dop T A)^[k] P j).eval a * (c + d) j =
        ∑ j, ((Dop T A)^[k] P j).eval a * c j + ∑ j, ((Dop T A)^[k] P j).eval a * d j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [Pi.add_apply, mul_add]
    rw [e, hc k, hd k, add_zero]
  zero_mem' := by
    intro k
    simp
  smul_mem' := by
    intro r c hc k
    have e : ∑ j, ((Dop T A)^[k] P j).eval a * (r • c) j =
        r * ∑ j, ((Dop T A)^[k] P j).eval a * c j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
    rw [e, hc k, mul_zero]

private theorem mem_kerC (T : K[X]) (A : Matrix (Fin m) (Fin m) K[X]) (a : K) (P : Fin m → K[X])
    (c : Fin m → K) :
    c ∈ kerC T A a P ↔ ∀ k : ℕ, ∑ j, ((Dop T A)^[k] P j).eval a * c j = 0 := Iff.rfl

private theorem del_zero (a : K) (T : K[X]) : del a T 0 = 0 := by simp [del]

private theorem pair_sol_eq_zero [CharZero K] (T : K[X]) (A : Matrix (Fin m) (Fin m) K[X]) (a : K)
    (hT : T.eval a ≠ 0) (FS : FundSys T A a) (P : Fin m → K[X]) {c : Fin m → K}
    (hc : c ∈ kerC T A a P) (k : ℕ) : pair a ((Dop T A)^[k] P) (sol FS.W c) = 0 := by
  have hu := del_sol a T A FS.W FS.ode c
  have hx : pair a P (sol FS.W c) = 0 := by
    apply eq_zero_of_constantCoeff_iterate_del a T hT
    intro k
    rw [iterate_del_pair a T A _ hu, constantCoeff_pair_sol a FS.W FS.init]
    exact hc k
  rw [← iterate_del_pair a T A _ hu, hx]
  exact Function.iterate_fixed (del_zero a T) k

/-- Every subspace of `K^m` is the graph of a linear map from some coordinate subspace. -/
private theorem exists_coordinates (S : Submodule K (Fin m → K)) :
    ∃ I : Finset (Fin m), (∀ t : Fin m → K, ∃ c ∈ S, ∀ j ∈ I, c j = t j) ∧
      (∀ c ∈ S, (∀ j ∈ I, c j = 0) → c = 0) := by
  classical
  let good : Finset (Fin m) → Prop := fun I => ∀ t : Fin m → K, ∃ c ∈ S, ∀ j ∈ I, c j = t j
  have hne : (Finset.univ.filter good).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ =>
      ⟨0, S.zero_mem, fun j hj => absurd hj (Finset.notMem_empty j)⟩⟩⟩
  obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image _ Finset.card hne
  have hgood : good I := (Finset.mem_filter.mp hI).2
  refine ⟨I, hgood, fun c hc hzero => ?_⟩
  by_contra hc0
  obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra h
    push Not at h
    exact hc0 (funext h)
  have hiI : i ∉ I := fun h => hi (hzero i h)
  have hgood' : good (insert i I) := by
    intro t
    obtain ⟨c', hc', hc't⟩ := hgood t
    refine ⟨c' + ((t i - c' i) / c i) • c, S.add_mem hc' (S.smul_mem _ hc), fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with hji | hj
    · subst hji
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_cancel₀ _ hi]
      ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hzero j hj, hc't j hj, mul_zero,
        add_zero]
  have h1 := hmax (insert i I) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood'⟩)
  rw [Finset.card_insert_of_notMem hiI] at h1
  omega

/- ### The finite-dimensional space containing all minors of `W C` -/

/-- The `K`-span of `1` and the entries of `W`. -/
private def E1 (W : Matrix (Fin m) (Fin m) K⟦X⟧) : Submodule K K⟦X⟧ :=
  Submodule.span K (insert 1 (Set.range fun p : Fin m × Fin m => W p.1 p.2))

private theorem one_mem_E1 (W : Matrix (Fin m) (Fin m) K⟦X⟧) : (1 : K⟦X⟧) ∈ E1 W :=
  Submodule.subset_span (Set.mem_insert _ _)

private theorem zero_or_one_mem_E1 (W : Matrix (Fin m) (Fin m) K⟦X⟧) (b : Prop) [Decidable b] :
    (if b then (1 : K⟦X⟧) else 0) ∈ E1 W := by
  split_ifs
  · exact one_mem_E1 W
  · exact Submodule.zero_mem _

private theorem sol_mem_E1 (W : Matrix (Fin m) (Fin m) K⟦X⟧) (c : Fin m → K) (i : Fin m) :
    sol W c i ∈ E1 W := by
  refine Submodule.sum_mem _ fun l _ => ?_
  have e : W i l * PowerSeries.C (c l) = c l • W i l := by
    rw [PowerSeries.smul_eq_C_mul, mul_comm]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨(i, l), rfl⟩))

private theorem E1_pow_mono (W : Matrix (Fin m) (Fin m) K⟦X⟧) {d e : ℕ} (h : d ≤ e) :
    E1 W ^ d ≤ E1 W ^ e := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  intro x hx
  have h1 : x * (1 : K⟦X⟧) ^ k ∈ E1 W ^ d * E1 W ^ k :=
    Submodule.mul_mem_mul hx (Submodule.pow_mem_pow _ (one_mem_E1 W) k)
  rwa [one_pow, mul_one, ← pow_add] at h1

private theorem prod_mem_E1_pow (W : Matrix (Fin m) (Fin m) K⟦X⟧) {ι : Type*} (s : Finset ι)
    (x : ι → K⟦X⟧) (hx : ∀ i ∈ s, x i ∈ E1 W) : ∏ i ∈ s, x i ∈ E1 W ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Submodule.one_le.mp le_rfl]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
    exact Submodule.mul_mem_mul (hx i (Finset.mem_insert_self i s))
      (ih fun j hj => hx j (Finset.mem_insert_of_mem hj))

private theorem det_mem_E1_pow (W : Matrix (Fin m) (Fin m) K⟦X⟧) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι K⟦X⟧) (hM : ∀ i j, M i j ∈ E1 W) : M.det ∈ E1 W ^ Fintype.card ι := by
  rw [Matrix.det_apply]
  refine Submodule.sum_mem _ fun σ _ => ?_
  have h1 : ∏ i, M (σ i) i ∈ E1 W ^ Fintype.card ι :=
    prod_mem_E1_pow W Finset.univ _ fun i _ => hM _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, one_smul]
    exact h1
  · rw [h, Units.neg_smul, one_smul]
    exact Submodule.neg_mem _ h1

private theorem finite_E1_pow (W : Matrix (Fin m) (Fin m) K⟦X⟧) (d : ℕ) :
    Module.Finite K ↥(E1 W ^ d) := by
  rw [Module.Finite.iff_fg]
  apply Submodule.FG.pow
  exact Submodule.fg_span ((Set.finite_range _).insert 1)

/-- Subspace form of the bounded-degree lemma, at the base point `a`. -/
private theorem bounded_ratio_sub (a : K) (S : Submodule K K⟦X⟧) [Module.Finite K S] :
    ∃ c : ℕ, ∀ y ∈ S, y ≠ 0 → ∃ q₀ : K[X], q₀ ≠ 0 ∧ q₀.natDegree ≤ c ∧
      ∀ x ∈ S, ∀ p q : K[X], q ≠ 0 → tr a q * x = tr a p * y →
        ∃ p₀ : K[X], p₀.natDegree ≤ c ∧ tr a q₀ * x = tr a p₀ * y := by
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := K) (M := S)
  obtain ⟨c, hc⟩ := bounded_ratio (tr a) (tr_injective a) (fun i => (s i : K⟦X⟧))
  have hrep : ∀ x ∈ S, ∃ γ : Fin n → K,
      x = ∑ i, tr a (Polynomial.C (γ i)) * (s i : K⟦X⟧) := by
    intro x hx
    have h1 : (⟨x, hx⟩ : S) ∈ Submodule.span K (Set.range s) := by
      rw [hs]
      trivial
    obtain ⟨γ, hγ⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp h1
    refine ⟨γ, ?_⟩
    have h2 := congrArg Subtype.val hγ
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun i _ => by rw [tr_C, PowerSeries.smul_eq_C_mul]
  refine ⟨c, fun y hy hy0 => ?_⟩
  obtain ⟨γ', rfl⟩ := hrep y hy
  obtain ⟨q₀, hq₀, hdeg, hq⟩ := hc γ' hy0
  refine ⟨q₀, hq₀, hdeg, fun x hx p q hq0 hrel => ?_⟩
  obtain ⟨γ, rfl⟩ := hrep x hx
  exact hq γ p q hq0 hrel

/- ### The matrices `U_I`, `U_J` and the Cramer relation -/

/-- Rows `I` of the solution matrix `W C`. -/
private def UI (W : Matrix (Fin m) (Fin m) K⟦X⟧) (I : Finset (Fin m))
    (cv : {j // j ∈ I} → Fin m → K) : Matrix {j // j ∈ I} {j // j ∈ I} K⟦X⟧ :=
  Matrix.of fun j j₀ => sol W (cv j₀) j.1

/-- Rows outside `I` of the solution matrix `W C`. -/
private def UJ (W : Matrix (Fin m) (Fin m) K⟦X⟧) (I : Finset (Fin m))
    (cv : {j // j ∈ I} → Fin m → K) : Matrix {i // i ∉ I} {j // j ∈ I} K⟦X⟧ :=
  Matrix.of fun i j₀ => sol W (cv j₀) i.1

/-- The numerator matrix `-(U_J · adj U_I)`. -/
private def phiM (W : Matrix (Fin m) (Fin m) K⟦X⟧) (I : Finset (Fin m))
    (cv : {j // j ∈ I} → Fin m → K) : Matrix {i // i ∉ I} {j // j ∈ I} K⟦X⟧ :=
  -(UJ W I cv * (UI W I cv).adjugate)

private theorem det_UI_ne_zero (W : Matrix (Fin m) (Fin m) K⟦X⟧)
    (hW0 : ∀ i j, PowerSeries.constantCoeff (W i j) = if i = j then 1 else 0)
    (I : Finset (Fin m)) (cv : {j // j ∈ I} → Fin m → K)
    (hcv : ∀ (j₀ : {j // j ∈ I}) (j : Fin m), j ∈ I → cv j₀ j = if j = j₀.1 then 1 else 0) :
    (UI W I cv).det ≠ 0 := by
  have h1 : (PowerSeries.constantCoeff (R := K)).mapMatrix (UI W I cv) = 1 := by
    ext j j₀
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, UI, Matrix.of_apply, constantCoeff_sol W hW0,
      hcv j₀ j.1 j.2, Matrix.one_apply]
    simp only [Subtype.ext_iff]
  have h2 : PowerSeries.constantCoeff (UI W I cv).det = 1 := by
    rw [RingHom.map_det, h1, Matrix.det_one]
  intro h0
  rw [h0, map_zero] at h2
  exact zero_ne_one h2

private theorem det_UI_mem (W : Matrix (Fin m) (Fin m) K⟦X⟧) (I : Finset (Fin m))
    (cv : {j // j ∈ I} → Fin m → K) : (UI W I cv).det ∈ E1 W ^ (m + 1) := by
  have h1 := det_mem_E1_pow W (UI W I cv) fun j j₀ => sol_mem_E1 W _ _
  refine E1_pow_mono W ?_ h1
  have h2 : Fintype.card {j // j ∈ I} ≤ Fintype.card (Fin m) := Fintype.card_subtype_le _
  rw [Fintype.card_fin] at h2
  omega

private theorem phiM_mem (W : Matrix (Fin m) (Fin m) K⟦X⟧) (I : Finset (Fin m))
    (cv : {j // j ∈ I} → Fin m → K) (i : {i // i ∉ I}) (j₀ : {j // j ∈ I}) :
    phiM W I cv i j₀ ∈ E1 W ^ (m + 1) := by
  classical
  have hcard : Fintype.card {j // j ∈ I} ≤ m := by
    have h2 : Fintype.card {j // j ∈ I} ≤ Fintype.card (Fin m) := Fintype.card_subtype_le _
    rwa [Fintype.card_fin] at h2
  rw [phiM, Matrix.neg_apply, Matrix.mul_apply]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j₁ _ => ?_)
  have h1 : (UI W I cv).adjugate j₁ j₀ ∈ E1 W ^ Fintype.card {j // j ∈ I} := by
    rw [Matrix.adjugate_apply]
    refine det_mem_E1_pow W _ fun j j' => ?_
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      exact zero_or_one_mem_E1 W _
    · exact sol_mem_E1 W _ _
  have h2 : UJ W I cv i j₁ * (UI W I cv).adjugate j₁ j₀ ∈
      E1 W ^ (Fintype.card {j // j ∈ I} + 1) := by
    rw [pow_succ']
    exact Submodule.mul_mem_mul (sol_mem_E1 W _ _) h1
  exact E1_pow_mono W (by omega) h2

/-- The Cramer relation: a row vector annihilating the solutions `W c_{j₀}` has its `I`-coordinates
determined by the others. -/
private theorem cramer_star (a : K) (W : Matrix (Fin m) (Fin m) K⟦X⟧) (I : Finset (Fin m))
    (cv : {j // j ∈ I} → Fin m → K) (Q : Fin m → K[X])
    (hQ : ∀ j₀ : {j // j ∈ I}, pair a Q (sol W (cv j₀)) = 0) (j₀ : {j // j ∈ I}) :
    tr a (Q j₀) * (UI W I cv).det = ∑ i : {i // i ∉ I}, tr a (Q i) * phiM W I cv i j₀ := by
  classical
  have h2 : Matrix.vecMul (fun j : {j // j ∈ I} => tr a (Q j)) (UI W I cv) +
      Matrix.vecMul (fun i : {i // i ∉ I} => tr a (Q i)) (UJ W I cv) = 0 := by
    funext j₁
    have h1 := hQ j₁
    rw [pair, ← Fintype.sum_subtype_add_sum_subtype (· ∈ I)
      (fun j => tr a (Q j) * sol W (cv j₁) j)] at h1
    simp only [Pi.add_apply, Pi.zero_apply, Matrix.vecMul, dotProduct, UI, UJ, Matrix.of_apply]
    convert h1
  have h3 := congrArg (fun v => Matrix.vecMul v (UI W I cv).adjugate) h2
  simp only [Matrix.add_vecMul, Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.zero_vecMul,
    Matrix.vecMul_smul, Matrix.vecMul_one] at h3
  have h4 := congrFun h3 j₀
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h4
  have h5 : Matrix.vecMul (fun i : {i // i ∉ I} => tr a (Q i))
      (UJ W I cv * (UI W I cv).adjugate) j₀ =
      ∑ i : {i // i ∉ I}, tr a (Q i) * (UJ W I cv * (UI W I cv).adjugate) i j₀ := rfl
  have h6 : ∑ i : {i // i ∉ I}, tr a (Q i) * phiM W I cv i j₀ =
      -∑ i : {i // i ∉ I}, tr a (Q i) * (UJ W I cv * (UI W I cv).adjugate) i j₀ := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [phiM, Matrix.neg_apply, mul_neg]
  rw [h6, ← h5]
  linear_combination h4

/-- Rationality of the entries of `phiM / det U_I`, read off from any nonsingular block of
iterates. -/
private theorem cramer_rational (a : K) (W : Matrix (Fin m) (Fin m) K⟦X⟧) (I : Finset (Fin m))
    (cv : {j // j ∈ I} → Fin m → K) (Qs : {i // i ∉ I} → Fin m → K[X])
    (hQ : ∀ (i₁ : {i // i ∉ I}) (j₀ : {j // j ∈ I}), pair a (Qs i₁) (sol W (cv j₀)) = 0)
    (i₂ : {i // i ∉ I}) (j₀ : {j // j ∈ I}) :
    tr a (Matrix.det (Matrix.of fun i i' : {i // i ∉ I} => Qs i i'.1)) * phiM W I cv i₂ j₀ =
      tr a (∑ i₁, (Matrix.adjugate (Matrix.of fun i i' : {i // i ∉ I} => Qs i i'.1)) i₂ i₁ *
        Qs i₁ j₀) * (UI W I cv).det := by
  classical
  set Mq : Matrix {i // i ∉ I} {i // i ∉ I} K[X] := Matrix.of fun i i' => Qs i i'.1
  have h1 : (fun i₁ : {i // i ∉ I} => tr a (Qs i₁ j₀) * (UI W I cv).det) =
      Matrix.mulVec ((tr a).mapMatrix Mq) (fun i => phiM W I cv i j₀) := by
    funext i₁
    exact cramer_star a W I cv (Qs i₁) (hQ i₁) j₀
  have h2 : Matrix.mulVec ((tr a).mapMatrix Mq).adjugate
      (fun i₁ : {i // i ∉ I} => tr a (Qs i₁ j₀) * (UI W I cv).det) =
      Matrix.mulVec ((tr a).mapMatrix Mq).adjugate
        (Matrix.mulVec ((tr a).mapMatrix Mq) (fun i => phiM W I cv i j₀)) := by
    rw [h1]
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h2
  have h3 := congrFun h2 i₂
  change ∑ i₁, ((tr a).mapMatrix Mq).adjugate i₂ i₁ * (tr a (Qs i₁ j₀) * (UI W I cv).det) =
    ((tr a).mapMatrix Mq).det * phiM W I cv i₂ j₀ at h3
  rw [RingHom.map_det, ← h3, map_sum (tr a), Finset.sum_mul]
  refine Finset.sum_congr rfl fun i₁ _ => ?_
  rw [map_mul, ← RingHom.map_adjugate, RingHom.mapMatrix_apply, Matrix.map_apply]
  ring


/- ### Degrees of the iterates -/

/-- A common bound for the degrees of `T` and of the entries of `A`. -/
def qdeg (T : K[X]) (A : Matrix (Fin m) (Fin m) K[X]) : ℕ :=
  max T.natDegree (Finset.univ.sup fun i => Finset.univ.sup fun j => (A i j).natDegree)

/-- Every entry of `A` has degree at most `qdeg T A`. -/
theorem natDegree_le_qdeg (T : K[X]) (A : Matrix (Fin m) (Fin m) K[X]) (i j : Fin m) :
    (A i j).natDegree ≤ qdeg T A :=
  ((Finset.le_sup (f := fun j => (A i j).natDegree) (Finset.mem_univ j)).trans
    (Finset.le_sup (f := fun i => Finset.univ.sup fun j => (A i j).natDegree)
      (Finset.mem_univ i))).trans (le_max_right _ _)

/-- `D` raises the degrees of the entries by at most `qdeg T A`. -/
theorem natDegree_Dop_le (T : K[X]) (A : Matrix (Fin m) (Fin m) K[X]) (P : Fin m → K[X])
    (d : ℕ) (h : ∀ j, (P j).natDegree ≤ d) (j : Fin m) :
    (Dop T A P j).natDegree ≤ d + qdeg T A := by
  rw [Dop]
  refine Polynomial.natDegree_add_le_of_degree_le ?_ ?_
  · refine Polynomial.natDegree_mul_le.trans ?_
    have h1 := Polynomial.natDegree_derivative_le (P j)
    have h2 : T.natDegree ≤ qdeg T A := le_max_left _ _
    have h3 := h j
    omega
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    refine Polynomial.natDegree_mul_le.trans ?_
    exact Nat.add_le_add (h i) (natDegree_le_qdeg T A i j)

/-- The `k`-th iterate of `D` raises the degrees of the entries by at most `k * qdeg T A`. -/
theorem natDegree_iterate_Dop_le (T : K[X]) (A : Matrix (Fin m) (Fin m) K[X])
    (P : Fin m → K[X]) (n : ℕ) (h : ∀ j, (P j).natDegree ≤ n) (k : ℕ) (j : Fin m) :
    ((Dop T A)^[k] P j).natDegree ≤ n + k * qdeg T A := by
  induction k generalizing j with
  | zero => simpa using h j
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have := natDegree_Dop_le T A _ _ ih j
    rw [Nat.succ_mul]
    omega

/- ### The reduction supplied by the fundamental matrix -/

/-- The fundamental-matrix analysis, packaged as a statement about polynomials. For every form
`P` there are a coordinate set `I`, a nonzero denominator `q₀` and numerators `p₀`, all of degree
bounded independently of `P`, such that every iterate `D^k P` has its `I`-coordinates determined
by the remaining ones, and some block of iterates is nonsingular on the remaining coordinates. -/
private theorem exists_reduction [CharZero K] (T : K[X]) (A : Matrix (Fin m) (Fin m) K[X]) (a : K)
    (hT : T.eval a ≠ 0) (FS : FundSys T A a) :
    ∃ c₁ : ℕ, ∀ P : Fin m → K[X], ∃ (I : Finset (Fin m)) (q₀ : K[X])
      (p₀ : {i // i ∉ I} → {j // j ∈ I} → K[X]) (κ : {i // i ∉ I} → ℕ),
      q₀ ≠ 0 ∧ q₀.natDegree ≤ c₁ ∧ (∀ i j, (p₀ i j).natDegree ≤ c₁) ∧
      (∀ (k : ℕ) (j₀ : {j // j ∈ I}),
        q₀ * (Dop T A)^[k] P j₀ = ∑ i : {i // i ∉ I}, (Dop T A)^[k] P i * p₀ i j₀) ∧
      Matrix.det (Matrix.of fun i i' : {i // i ∉ I} => (Dop T A)^[κ i] P i') ≠ 0 := by
  classical
  have hfin := finite_E1_pow FS.W (m + 1)
  obtain ⟨c₁, hc₁⟩ := bounded_ratio_sub a (E1 FS.W ^ (m + 1))
  refine ⟨c₁, fun P => ?_⟩
  obtain ⟨I, hsurj, hinj⟩ := exists_coordinates (kerC T A a P)
  have hsep : ∀ d : {i // i ∉ I} → K,
      (∀ k : ℕ, ∑ i : {i // i ∉ I}, ((Dop T A)^[k] P i).eval a * d i = 0) → d = 0 := by
    intro d hd
    let c : Fin m → K := fun j => if h : j ∈ I then 0 else d ⟨j, h⟩
    have hcI : ∀ j, j ∈ I → c j = 0 := fun j hj => by simp only [c, hj, ↓reduceDIte]
    have hcJ : ∀ i : {i // i ∉ I}, c i = d i := fun i => by
      simp only [c, i.2, ↓reduceDIte]
    have hc : c ∈ kerC T A a P := by
      intro k
      rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ I)
        (fun j => ((Dop T A)^[k] P j).eval a * c j)]
      have h1 : ∑ j : {j // j ∈ I}, ((Dop T A)^[k] P j).eval a * c j = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hcI j j.2, mul_zero]
      have h2 : ∑ i : {i // i ∉ I}, ((Dop T A)^[k] P i).eval a * c i = 0 := by
        rw [← hd k]
        exact Finset.sum_congr rfl fun i _ => by rw [hcJ i]
      rw [h2, add_zero]
      convert h1
    have hc0 := hinj c hc hcI
    funext i
    rw [← hcJ i, hc0]
    rfl
  obtain ⟨κ, hκ⟩ := exists_det_ne_zero_of_separating
    (fun (k : ℕ) (i : {i // i ∉ I}) => ((Dop T A)^[k] P i).eval a) hsep
  have hcv : ∀ j₀ : {j // j ∈ I}, ∃ c ∈ kerC T A a P,
      ∀ j ∈ I, c j = if j = j₀.1 then 1 else 0 := fun j₀ => hsurj _
  choose cv hcv_mem hcv using hcv
  have hpair : ∀ (k : ℕ) (j₀ : {j // j ∈ I}),
      pair a ((Dop T A)^[k] P) (sol FS.W (cv j₀)) = 0 :=
    fun k j₀ => pair_sol_eq_zero T A a hT FS P (hcv_mem j₀) k
  have hψ0 := det_UI_ne_zero FS.W FS.init I cv hcv
  obtain ⟨q₀, hq₀, hq₀deg, hq₀prop⟩ := hc₁ _ (det_UI_mem FS.W I cv) hψ0
  have hκ' : Matrix.det (Matrix.of fun i i' : {i // i ∉ I} => (Dop T A)^[κ i] P i') ≠ 0 := by
    intro h0
    apply hκ
    have h1 := congrArg (Polynomial.evalRingHom a) h0
    rw [RingHom.map_det, map_zero] at h1
    rw [← h1]
    rfl
  have hp₀ : ∀ (i : {i // i ∉ I}) (j₀ : {j // j ∈ I}), ∃ p₀ : K[X], p₀.natDegree ≤ c₁ ∧
      tr a q₀ * phiM FS.W I cv i j₀ = tr a p₀ * (UI FS.W I cv).det := by
    intro i j₀
    have hrat := cramer_rational a FS.W I cv (fun i₁ => (Dop T A)^[κ i₁] P)
      (fun i₁ j₁ => hpair (κ i₁) j₁) i j₀
    exact hq₀prop _ (phiM_mem FS.W I cv i j₀) _ _ hκ' hrat
  choose p₀ hp₀deg hp₀eq using hp₀
  refine ⟨I, q₀, p₀, κ, hq₀, hq₀deg, hp₀deg, fun k j₀ => ?_, hκ'⟩
  apply tr_injective a
  apply mul_right_cancel₀ hψ0
  rw [map_mul, map_sum, mul_assoc, cramer_star a FS.W I cv _ (hpair k) j₀, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul]
  calc tr a q₀ * (tr a ((Dop T A)^[k] P i) * phiM FS.W I cv i j₀)
      = tr a ((Dop T A)^[k] P i) * (tr a q₀ * phiM FS.W I cv i j₀) := by ring
    _ = tr a ((Dop T A)^[k] P i) * (tr a (p₀ i j₀) * (UI FS.W I cv).det) := by rw [hp₀eq]
    _ = tr a ((Dop T A)^[k] P i) * tr a (p₀ i j₀) * (UI FS.W I cv).det := by ring

/- ### Vectors whose `I`-coordinates are determined by the others -/

/-- The module of row vectors `v` with `q₀ v_{j₀} = ∑_{i ∉ I} v_i p₀_{i j₀}` for `j₀ ∈ I`. -/
private def RedSub (I : Finset (Fin m)) (q₀ : K[X]) (p₀ : {i // i ∉ I} → {j // j ∈ I} → K[X]) :
    Submodule K[X] (Fin m → K[X]) where
  carrier := {v | ∀ j₀ : {j // j ∈ I}, q₀ * v j₀ = ∑ i : {i // i ∉ I}, v i * p₀ i j₀}
  add_mem' := by
    intro u v hu hv j₀
    simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib, hu j₀, hv j₀]
  zero_mem' := by
    intro j₀
    simp
  smul_mem' := by
    intro g v hv j₀
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_left_comm, hv j₀, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

private theorem mem_RedSub (I : Finset (Fin m)) (q₀ : K[X]) (p₀ : {i // i ∉ I} → {j // j ∈ I} → K[X])
    (v : Fin m → K[X]) :
    v ∈ RedSub I q₀ p₀ ↔ ∀ j₀ : {j // j ∈ I}, q₀ * v j₀ = ∑ i : {i // i ∉ I}, v i * p₀ i j₀ :=
  Iff.rfl

private theorem RedSub_eq_zero (I : Finset (Fin m)) (q₀ : K[X])
    (p₀ : {i // i ∉ I} → {j // j ∈ I} → K[X]) (hq₀ : q₀ ≠ 0) {v : Fin m → K[X]}
    (hv : v ∈ RedSub I q₀ p₀) (h0 : ∀ i : {i // i ∉ I}, v i = 0) : v = 0 := by
  funext j
  by_cases hj : j ∈ I
  · have h1 := hv ⟨j, hj⟩
    have h2 : ∑ i : {i // i ∉ I}, v i * p₀ i ⟨j, hj⟩ = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [h0 i, zero_mul]
    rw [h2] at h1
    exact (mul_eq_zero.mp h1).resolve_left hq₀
  · exact h0 ⟨j, hj⟩

/-- Coefficient vector of the reduced form `Λ_i = q₀ f_i + ∑_{j₀ ∈ I} p₀_{i j₀} f_{j₀}`. -/
private def gLam (I : Finset (Fin m)) (q₀ : K[X]) (p₀ : {i // i ∉ I} → {j // j ∈ I} → K[X])
    (i : {i // i ∉ I}) : Fin m → K[X] :=
  fun j => if h : j ∈ I then p₀ i ⟨j, h⟩ else if j = i.1 then q₀ else 0

private theorem gLam_ne_zero (I : Finset (Fin m)) (q₀ : K[X]) (p₀ : {i // i ∉ I} → {j // j ∈ I} → K[X])
    (hq₀ : q₀ ≠ 0) (i : {i // i ∉ I}) : gLam I q₀ p₀ i ≠ 0 := by
  intro h
  have h1 := congrFun h i.1
  simp only [gLam, i.2, ↓reduceDIte, ↓reduceIte, Pi.zero_apply] at h1
  exact hq₀ h1

private theorem natDegree_gLam_le (I : Finset (Fin m)) (q₀ : K[X])
    (p₀ : {i // i ∉ I} → {j // j ∈ I} → K[X]) (c : ℕ) (hq₀ : q₀.natDegree ≤ c)
    (hp₀ : ∀ i j, (p₀ i j).natDegree ≤ c) (i : {i // i ∉ I}) (j : Fin m) :
    (gLam I q₀ p₀ i j).natDegree ≤ c := by
  rw [gLam]
  split_ifs
  · exact hp₀ _ _
  · exact hq₀
  · simp

private theorem Rform_gLam (f : Fin m → K⟦X⟧) (I : Finset (Fin m)) (q₀ : K[X])
    (p₀ : {i // i ∉ I} → {j // j ∈ I} → K[X]) (i : {i // i ∉ I}) :
    Rform f (gLam I q₀ p₀ i) =
      ∑ j₀ : {j // j ∈ I}, (p₀ i j₀ : K⟦X⟧) * f j₀ + (q₀ : K⟦X⟧) * f i := by
  classical
  rw [Rform, ← Fintype.sum_subtype_add_sum_subtype (· ∈ I)
    (fun j => ((gLam I q₀ p₀ i j : K[X]) : K⟦X⟧) * f j)]
  have h1 : ∑ j : {j // j ∈ I}, ((gLam I q₀ p₀ i j : K[X]) : K⟦X⟧) * f j =
      ∑ j₀ : {j // j ∈ I}, (p₀ i j₀ : K⟦X⟧) * f j₀ :=
    Finset.sum_congr rfl fun j _ => by simp only [gLam, j.2, ↓reduceDIte]
  have h2 : ∑ j : {j // j ∉ I}, ((gLam I q₀ p₀ i j : K[X]) : K⟦X⟧) * f j =
      (q₀ : K⟦X⟧) * f i := by
    rw [Finset.sum_eq_single i]
    · simp only [gLam, i.2, ↓reduceDIte, ↓reduceIte]
    · intro b _ hb
      have hb' : (b : Fin m) ≠ i.1 := fun h => hb (Subtype.ext h)
      simp only [gLam, b.2, ↓reduceDIte, hb', ↓reduceIte, Polynomial.coe_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [h2]
  congr 1
  convert h1

private theorem RedSub_Rform (f : Fin m → K⟦X⟧) (I : Finset (Fin m)) (q₀ : K[X])
    (p₀ : {i // i ∉ I} → {j // j ∈ I} → K[X]) {v : Fin m → K[X]} (hv : v ∈ RedSub I q₀ p₀) :
    (q₀ : K⟦X⟧) * Rform f v =
      ∑ i : {i // i ∉ I}, (v i : K⟦X⟧) * Rform f (gLam I q₀ p₀ i) := by
  classical
  have h1 : Rform f v = ∑ j₀ : {j // j ∈ I}, (v j₀ : K⟦X⟧) * f j₀ +
      ∑ i : {i // i ∉ I}, (v i : K⟦X⟧) * f i := by
    rw [Rform, ← Fintype.sum_subtype_add_sum_subtype (· ∈ I) (fun j => (v j : K⟦X⟧) * f j)]
    congr 1
    convert rfl
  have h2 : ∀ j₀ : {j // j ∈ I}, (q₀ : K⟦X⟧) * ((v j₀ : K⟦X⟧) * f j₀) =
      ∑ i : {i // i ∉ I}, (v i : K⟦X⟧) * ((p₀ i j₀ : K⟦X⟧) * f j₀) := by
    intro j₀
    have h3 := congrArg (fun p : K[X] => (p : K⟦X⟧)) (hv j₀)
    simp only [Polynomial.coe_mul, coe_sum_poly] at h3
    rw [← mul_assoc, h3, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1, mul_add, Finset.mul_sum, Finset.sum_congr rfl (fun j₀ _ => h2 j₀), Finset.sum_comm,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Rform_gLam, mul_add, Finset.mul_sum]
  congr 1
  ring

/- ### Rank arguments -/

private theorem exists_mem_SatSpan_of_relation (T : K[X]) (A : Matrix (Fin m) (Fin m) K[X])
    (P : Fin m → K[X]) (r : ℕ) (g : Fin r → K[X]) (hg : g ≠ 0)
    (hrel : ∑ k : Fin r, g k • (Dop T A)^[(k : ℕ)] P = 0) :
    ∃ k₁, k₁ < r ∧ (Dop T A)^[k₁] P ∈ SatSpan T A P k₁ := by
  classical
  obtain ⟨k₀, hk₀⟩ : ∃ k, g k ≠ 0 := by
    by_contra h
    push Not at h
    exact hg (funext h)
  have hne : (Finset.univ.filter fun k : Fin r => g k ≠ 0).Nonempty :=
    ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₀⟩⟩
  obtain ⟨k₁, hk₁, hmax⟩ := Finset.exists_max_image _ (fun k : Fin r => (k : ℕ)) hne
  refine ⟨k₁, k₁.2, (mem_SatSpan_iff T A P k₁ _).mpr ⟨g k₁, (Finset.mem_filter.mp hk₁).2, ?_⟩⟩
  have h1 := Finset.add_sum_erase Finset.univ (fun k : Fin r => g k • (Dop T A)^[(k : ℕ)] P)
    (Finset.mem_univ k₁)
  rw [hrel] at h1
  rw [eq_neg_of_add_eq_zero_left h1]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun k hk => ?_)
  by_cases hgk : g k = 0
  · rw [hgk, zero_smul]
    exact Submodule.zero_mem _
  · have h2 : (k : ℕ) ≤ k₁ := hmax k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgk⟩)
    have h3 : k ≠ k₁ := Finset.ne_of_mem_erase hk
    have h4 : (k : ℕ) < k₁ := lt_of_le_of_ne h2 fun h => h3 (Fin.ext h)
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, h4⟩, rfl⟩)

/-- A nonsingular block of iterates bounds the number of its columns by the length of any
nontrivial relation among the first iterates. -/
private theorem card_lt_of_relation (T : K[X]) (A : Matrix (Fin m) (Fin m) K[X]) (P : Fin m → K[X])
    (I : Finset (Fin m)) (κ : {i // i ∉ I} → ℕ)
    (hκ : Matrix.det (Matrix.of fun i i' : {i // i ∉ I} => (Dop T A)^[κ i] P i') ≠ 0)
    (r : ℕ) (g : Fin r → K[X]) (hg : g ≠ 0)
    (hrel : ∑ k : Fin r, g k • (Dop T A)^[(k : ℕ)] P = 0) :
    Fintype.card {i // i ∉ I} < r := by
  classical
  obtain ⟨k₁, hk₁, hmem⟩ := exists_mem_SatSpan_of_relation T A P r g hg hrel
  have hall := iterate_mem_SatSpan T A P k₁ hmem
  have hli : LinearIndependent K[X] (fun i : {i // i ∉ I} => (Dop T A)^[κ i] P) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h1 : Matrix.vecMul c (Matrix.of fun i i' : {i // i ∉ I} => (Dop T A)^[κ i] P i') = 0 := by
      funext i'
      have h2 := congrFun hc i'.1
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2
      exact h2
    exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hκ h1)
  have h3 := card_le_of_linearIndependent_mem_SatSpan T A P k₁ _ hli fun i => hall (κ i)
  omega

/-- With the reduction in hand, the first `r` iterates are already nonsingular on the
coordinates outside `I`, where `r` is the number of those coordinates. -/
private theorem det_first_rows_ne_zero (T : K[X]) (A : Matrix (Fin m) (Fin m) K[X]) (P : Fin m → K[X])
    (I : Finset (Fin m)) (q₀ : K[X]) (p₀ : {i // i ∉ I} → {j // j ∈ I} → K[X]) (hq₀ : q₀ ≠ 0)
    (hred : ∀ k, (Dop T A)^[k] P ∈ RedSub I q₀ p₀) (κ : {i // i ∉ I} → ℕ)
    (hκ : Matrix.det (Matrix.of fun i i' : {i // i ∉ I} => (Dop T A)^[κ i] P i') ≠ 0)
    (σ : {i // i ∉ I} ≃ Fin (Fintype.card {i // i ∉ I})) :
    Matrix.det (Matrix.of fun i i' : {i // i ∉ I} => (Dop T A)^[(σ i : ℕ)] P i') ≠ 0 := by
  classical
  intro h0
  obtain ⟨g, hg, hgM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  have hv : ∑ i : {i // i ∉ I}, g i • (Dop T A)^[(σ i : ℕ)] P = 0 := by
    apply RedSub_eq_zero I q₀ p₀ hq₀
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hred _))
    intro i'
    have h1 := congrFun hgM i'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact h1
  have hrel : ∑ k : Fin (Fintype.card {i // i ∉ I}),
      (g (σ.symm k)) • (Dop T A)^[(k : ℕ)] P = 0 := by
    rw [← hv, ← Equiv.sum_comp σ]
    exact Finset.sum_congr rfl fun i _ => by rw [Equiv.symm_apply_apply]
  have hg' : (fun k => g (σ.symm k)) ≠ 0 := by
    intro h
    apply hg
    funext i
    have := congrFun h (σ i)
    simpa using this
  exact lt_irrefl _ (card_lt_of_relation T A P I κ hκ _ _ hg' hrel)


/- ### The order bound for forms of deficient rank -/

private theorem X_pow_dvd_of_X_pow_dvd_mul {b o k : ℕ} {y φ : K⟦X⟧} (hk : k ≤ o)
    (hφ : PowerSeries.coeff k φ ≠ 0) (h : (PowerSeries.X : K⟦X⟧) ^ b ∣ y * φ) :
    (PowerSeries.X : K⟦X⟧) ^ (b - o) ∣ y := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro i hi
  by_contra hne
  have h1 := nat_le_order_of_dvd h
  rw [PowerSeries.order_mul] at h1
  have h2 : y.order ≤ (i : ℕ∞) := PowerSeries.order_le i hne
  have h3 : φ.order ≤ (k : ℕ∞) := PowerSeries.order_le k hφ
  have h4 : (b : ℕ∞) ≤ ((i + k : ℕ) : ℕ∞) := by
    push_cast
    exact h1.trans (add_le_add h2 h3)
  have h5 : b ≤ i + k := by exact_mod_cast h4
  omega

/-- Shidlovskii's order bound: with `r` coordinates outside `I`, a nonzero form of degree `≤ n`
whose iterates all lie in `RedSub` vanishes at `0` to order at most `r n + O(1)`. -/
private theorem order_bound_of_reduction (T : K[X]) (A : Matrix (Fin m) (Fin m) K[X])
    (f : Fin m → K⟦X⟧)
    (hf : ∀ i, (T : K⟦X⟧) * PowerSeries.derivative (f i) = ∑ j, (A i j : K⟦X⟧) * f j)
    (I : Finset (Fin m)) (q₀ : K[X]) (p₀ : {i // i ∉ I} → {j // j ∈ I} → K[X]) (hq₀ : q₀ ≠ 0)
    (N₁ : ℕ)
    (hΛ : ∀ i : {i // i ∉ I}, ∃ k, k ≤ N₁ ∧
      PowerSeries.coeff k (Rform f (gLam I q₀ p₀ i)) ≠ 0)
    (P : Fin m → K[X]) (n : ℕ) (hdeg : ∀ j, (P j).natDegree ≤ n) (hP : P ≠ 0)
    (hred : ∀ k, (Dop T A)^[k] P ∈ RedSub I q₀ p₀) (κ : {i // i ∉ I} → ℕ)
    (hκ : Matrix.det (Matrix.of fun i i' : {i // i ∉ I} => (Dop T A)^[κ i] P i') ≠ 0)
    (ν : ℕ) (hν : (PowerSeries.X : K⟦X⟧) ^ ν ∣ Rform f P) :
    ν ≤ Fintype.card {i // i ∉ I} * (n + Fintype.card {i // i ∉ I} * qdeg T A) + N₁ +
      Fintype.card {i // i ∉ I} := by
  classical
  have hne : Nonempty {i // i ∉ I} := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact hP (RedSub_eq_zero I q₀ p₀ hq₀ (hred 0) fun i => (hemp.false i).elim)
  obtain ⟨i'⟩ := hne
  let σ := Fintype.equivFin {i // i ∉ I}
  let M₀ : Matrix {i // i ∉ I} {i // i ∉ I} K[X] :=
    Matrix.of fun i i'' => (Dop T A)^[(σ i : ℕ)] P i''
  have hdet : M₀.det ≠ 0 := det_first_rows_ne_zero T A P I q₀ p₀ hq₀ hred κ hκ σ
  let cr : K[X] →+* K⟦X⟧ := Polynomial.coeToPowerSeries.ringHom
  let Lam : {i // i ∉ I} → K⟦X⟧ := fun i => Rform f (gLam I q₀ p₀ i)
  have h1 : (fun i : {i // i ∉ I} => (q₀ : K⟦X⟧) * Rform f ((Dop T A)^[(σ i : ℕ)] P)) =
      Matrix.mulVec (cr.mapMatrix M₀) Lam := by
    funext i
    exact RedSub_Rform f I q₀ p₀ (hred _)
  have h2 : Matrix.mulVec (cr.mapMatrix M₀).adjugate
      (fun i : {i // i ∉ I} => (q₀ : K⟦X⟧) * Rform f ((Dop T A)^[(σ i : ℕ)] P)) =
      Matrix.mulVec (cr.mapMatrix M₀).adjugate (Matrix.mulVec (cr.mapMatrix M₀) Lam) := by
    rw [h1]
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h2
  have h3 := congrFun h2 i'
  change ∑ i, (cr.mapMatrix M₀).adjugate i' i *
      ((q₀ : K⟦X⟧) * Rform f ((Dop T A)^[(σ i : ℕ)] P)) =
    (cr.mapMatrix M₀).det * Lam i' at h3
  rw [← RingHom.map_det] at h3
  have hdvd : (PowerSeries.X : K⟦X⟧) ^ (ν - (Fintype.card {i // i ∉ I} - 1)) ∣
      (M₀.det : K⟦X⟧) * Lam i' := by
    have hcr : cr M₀.det = (M₀.det : K⟦X⟧) := rfl
    rw [← hcr, ← h3]
    refine Finset.dvd_sum fun i _ => ?_
    have h4 := X_pow_dvd_Rform_iterate T A f hf P hν (σ i : ℕ)
    have h5 : ν - (Fintype.card {i // i ∉ I} - 1) ≤ ν - (σ i : ℕ) := by
      have := (σ i).isLt
      omega
    exact Dvd.dvd.mul_left (Dvd.dvd.mul_left ((pow_dvd_pow _ h5).trans h4) _) _
  obtain ⟨k, hk, hcoeff⟩ := hΛ i'
  have hD : M₀.det.natDegree ≤
      Fintype.card {i // i ∉ I} * (n + Fintype.card {i // i ∉ I} * qdeg T A) := by
    refine natDegree_det_le M₀ _ fun i i'' => ?_
    have h6 := natDegree_iterate_Dop_le T A P n hdeg (σ i : ℕ) i''
    have h7 : (σ i : ℕ) * qdeg T A ≤ Fintype.card {i // i ∉ I} * qdeg T A :=
      Nat.mul_le_mul_right _ (σ i).isLt.le
    exact h6.trans (by omega)
  have h8 := le_of_X_pow_dvd_coe_mul hdet hD hk hcoeff hdvd
  omega

/-- **Shidlovskii's lemma, first half.** If `f_1, …, f_m` are linearly independent over `K[X]`
and solve `T y' = A y`, there is a constant `c₀` such that every nonzero form `P` of degree `≤ n`
whose value `∑ P_j f_j` vanishes at `0` to order `> (m - 1) n + c₀` has a nonzero determinant of
its first `m` iterates `D^k P`. -/
theorem det_iterates_ne_zero [CharZero K] (T : K[X]) (A : Matrix (Fin m) (Fin m) K[X]) (a : K)
    (hT : T.eval a ≠ 0) (f : Fin m → K⟦X⟧)
    (hf : ∀ i, (T : K⟦X⟧) * PowerSeries.derivative (f i) = ∑ j, (A i j : K⟦X⟧) * f j)
    (hfli : ∀ g : Fin m → K[X], Rform f g = 0 → g = 0) :
    ∃ c₀ : ℕ, ∀ (n : ℕ) (P : Fin m → K[X]), P ≠ 0 → (∀ j, (P j).natDegree ≤ n) →
      ∀ ν : ℕ, (PowerSeries.X : K⟦X⟧) ^ ν ∣ Rform f P → (m - 1) * n + c₀ < ν →
        Matrix.det (Matrix.of fun (k j : Fin m) => (Dop T A)^[(k : ℕ)] P j) ≠ 0 := by
  classical
  obtain ⟨FS⟩ := exists_fundSys T A a hT
  obtain ⟨c₁, hc₁⟩ := exists_reduction T A a hT FS
  obtain ⟨N₁, hN₁⟩ := bounded_order f hfli c₁
  refine ⟨m * (m * qdeg T A) + N₁ + m, fun n P hP hdeg ν hν hlt h0 => ?_⟩
  obtain ⟨I, q₀, p₀, κ, hq₀, hq₀deg, hp₀deg, hred, hκ⟩ := hc₁ P
  obtain ⟨g, hg, hgM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  have hrel : ∑ k : Fin m, g k • (Dop T A)^[(k : ℕ)] P = 0 := by
    funext j
    have h1 := congrFun hgM j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact h1
  have hcard := card_lt_of_relation T A P I κ hκ m g hg hrel
  have hΛ : ∀ i : {i // i ∉ I}, ∃ k, k ≤ N₁ ∧
      PowerSeries.coeff k (Rform f (gLam I q₀ p₀ i)) ≠ 0 :=
    fun i => hN₁ _ (natDegree_gLam_le I q₀ p₀ c₁ hq₀deg hp₀deg i) (gLam_ne_zero I q₀ p₀ hq₀ i)
  have hb := order_bound_of_reduction T A f hf I q₀ p₀ hq₀ N₁ hΛ P n hdeg hP hred κ hκ ν hν
  have hr : Fintype.card {i // i ∉ I} ≤ m - 1 := by omega
  have h1 : Fintype.card {i // i ∉ I} * (n + Fintype.card {i // i ∉ I} * qdeg T A) ≤
      (m - 1) * n + m * (m * qdeg T A) := by
    calc Fintype.card {i // i ∉ I} * (n + Fintype.card {i // i ∉ I} * qdeg T A)
        = Fintype.card {i // i ∉ I} * n +
          Fintype.card {i // i ∉ I} * (Fintype.card {i // i ∉ I} * qdeg T A) := by ring
      _ ≤ (m - 1) * n + m * (m * qdeg T A) :=
        Nat.add_le_add (Nat.mul_le_mul_right n hr)
          (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega)))
  omega

/- ### Multiplicity of the determinant at the base point -/

private theorem X_sub_C_pow_dvd_of_tr (a : K) (p : K[X]) (N : ℕ)
    (h : (PowerSeries.X : K⟦X⟧) ^ N ∣ tr a p) : (Polynomial.X - Polynomial.C a) ^ N ∣ p := by
  rw [tr_apply, PowerSeries.X_pow_dvd_iff] at h
  have h1 : (Polynomial.X : K[X]) ^ N ∣ p.comp (Polynomial.X + Polynomial.C a) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    have h2 := h d hd
    rwa [Polynomial.coeff_coe] at h2
  obtain ⟨s, hs⟩ := h1
  refine ⟨s.comp (Polynomial.X - Polynomial.C a), ?_⟩
  have h2 := congrArg (fun q : K[X] => q.comp (Polynomial.X - Polynomial.C a)) hs
  simp only [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
    sub_add_cancel, Polynomial.comp_X, Polynomial.mul_comp, Polynomial.pow_comp] at h2
  exact h2

/-- If a nonzero constant vector is orthogonal to the evaluated iterates `(D^k P)(a)`, `k ≤ M`,
then the determinant of the first `m` iterates vanishes at `a` to order `≥ M + 2 - m`. -/
private theorem X_sub_C_pow_dvd_det [CharZero K] (T : K[X]) (A : Matrix (Fin m) (Fin m) K[X]) (a : K)
    (hT : T.eval a ≠ 0) (FS : FundSys T A a) (P : Fin m → K[X]) (c : Fin m → K) (hc : c ≠ 0)
    (M : ℕ) (hvan : ∀ k, k ≤ M → ∑ j, ((Dop T A)^[k] P j).eval a * c j = 0) :
    (Polynomial.X - Polynomial.C a) ^ (M + 1 - (m - 1)) ∣
      Matrix.det (Matrix.of fun (k j : Fin m) => (Dop T A)^[(k : ℕ)] P j) := by
  classical
  apply X_sub_C_pow_dvd_of_tr
  have hu := del_sol a T A FS.W FS.ode c
  have hxdvd : (PowerSeries.X : K⟦X⟧) ^ (M + 1) ∣ pair a P (sol FS.W c) := by
    apply X_pow_dvd_of_constantCoeff_iterate_del a T hT
    intro k hk
    rw [iterate_del_pair a T A _ hu, constantCoeff_pair_sol a FS.W FS.init]
    exact hvan k (Nat.lt_succ_iff.mp hk)
  let Full : Matrix (Fin m) (Fin m) K[X] := Matrix.of fun k j => (Dop T A)^[(k : ℕ)] P j
  have h1 : (fun k : Fin m => (del a T)^[(k : ℕ)] (pair a P (sol FS.W c))) =
      Matrix.mulVec ((tr a).mapMatrix Full) (sol FS.W c) := by
    funext k
    rw [iterate_del_pair a T A _ hu]
    rfl
  have h2 : Matrix.mulVec ((tr a).mapMatrix Full).adjugate
      (fun k : Fin m => (del a T)^[(k : ℕ)] (pair a P (sol FS.W c))) =
      Matrix.mulVec ((tr a).mapMatrix Full).adjugate
        (Matrix.mulVec ((tr a).mapMatrix Full) (sol FS.W c)) := by
    rw [h1]
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h2
  obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
    by_contra h
    push Not at h
    exact hc (funext h)
  have h3 := congrFun h2 j
  change ∑ k, ((tr a).mapMatrix Full).adjugate j k *
      (del a T)^[(k : ℕ)] (pair a P (sol FS.W c)) =
    ((tr a).mapMatrix Full).det * sol FS.W c j at h3
  rw [← RingHom.map_det] at h3
  have hdvd : (PowerSeries.X : K⟦X⟧) ^ (M + 1 - (m - 1)) ∣ tr a Full.det * sol FS.W c j := by
    rw [← h3]
    refine Finset.dvd_sum fun k _ => ?_
    have h4 := X_pow_dvd_iterate_del a T hxdvd (k : ℕ)
    have h5 : M + 1 - (m - 1) ≤ M + 1 - (k : ℕ) := by
      have := k.isLt
      omega
    exact Dvd.dvd.mul_left ((pow_dvd_pow _ h5).trans h4) _
  have h6 : PowerSeries.coeff 0 (sol FS.W c j) ≠ 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_sol FS.W FS.init]
    exact hj
  have h7 := X_pow_dvd_of_X_pow_dvd_mul (le_refl 0) h6 hdvd
  simpa using h7

/-- If the determinant `Δ` of the first `m` iterates is nonzero of degree `≤ D` and divisible
by `X^ν₀`, then `m` of the first `D - ν₀ + m` iterates are linearly independent at `a ≠ 0`. -/
private theorem exists_det_eval_ne_zero [CharZero K] (T : K[X]) (A : Matrix (Fin m) (Fin m) K[X])
    (a : K) (hT : T.eval a ≠ 0) (ha : a ≠ 0) (P : Fin m → K[X]) (D ν₀ : ℕ)
    (hΔ : Matrix.det (Matrix.of fun (k j : Fin m) => (Dop T A)^[(k : ℕ)] P j) ≠ 0)
    (hD : (Matrix.det (Matrix.of fun (k j : Fin m) => (Dop T A)^[(k : ℕ)] P j)).natDegree ≤ D)
    (hν₀ : (Polynomial.X : K[X]) ^ ν₀ ∣
      Matrix.det (Matrix.of fun (k j : Fin m) => (Dop T A)^[(k : ℕ)] P j)) :
    ∃ κ : Fin m → ℕ, (∀ i, κ i ≤ D - ν₀ + (m - 1)) ∧
      Matrix.det (Matrix.of fun (i j : Fin m) => ((Dop T A)^[κ i] P j).eval a) ≠ 0 := by
  classical
  obtain ⟨FS⟩ := exists_fundSys T A a hT
  have hsep : ∀ d : Fin m → K,
      (∀ k : Fin (D - ν₀ + (m - 1) + 1), ∑ j, ((Dop T A)^[(k : ℕ)] P j).eval a * d j = 0) →
        d = 0 := by
    intro d hd
    by_contra hd0
    have h1 := X_sub_C_pow_dvd_det T A a hT FS P d hd0 (D - ν₀ + (m - 1))
      (fun k hk => hd ⟨k, Nat.lt_succ_of_le hk⟩)
    have hcop : IsCoprime ((Polynomial.X : K[X]) ^ ν₀)
        ((Polynomial.X - Polynomial.C a) ^ (D - ν₀ + (m - 1) + 1 - (m - 1))) := by
      have h2 : IsCoprime (Polynomial.X - Polynomial.C (0 : K)) (Polynomial.X - Polynomial.C a) :=
        Polynomial.isCoprime_X_sub_C_of_isUnit_sub (by simpa using ha.isUnit)
      rw [Polynomial.C_0, sub_zero] at h2
      exact h2.pow
    have h2 := hcop.mul_dvd hν₀ h1
    have h3 := Polynomial.natDegree_le_of_dvd h2 hΔ
    rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero)
      (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero a)), Polynomial.natDegree_X_pow,
      Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C] at h3
    have h4 := Polynomial.natDegree_le_of_dvd hν₀ hΔ
    rw [Polynomial.natDegree_X_pow] at h4
    omega
  obtain ⟨e, he⟩ := exists_det_ne_zero_of_separating
    (fun (k : Fin (D - ν₀ + (m - 1) + 1)) (j : Fin m) => ((Dop T A)^[(k : ℕ)] P j).eval a) hsep
  exact ⟨fun i => (e i : ℕ), fun i => Nat.lt_succ_iff.mp (e i).isLt, he⟩

/-- The determinant of the first `m` iterates inherits the vanishing of the form at `0`. -/
private theorem X_pow_dvd_det (T : K[X]) (A : Matrix (Fin m) (Fin m) K[X]) (f : Fin m → K⟦X⟧)
    (hf : ∀ i, (T : K⟦X⟧) * PowerSeries.derivative (f i) = ∑ j, (A i j : K⟦X⟧) * f j)
    (P : Fin m → K[X]) (ν : ℕ) (hν : (PowerSeries.X : K⟦X⟧) ^ ν ∣ Rform f P) (j₀ : Fin m)
    (o k₀ : ℕ) (hk₀ : k₀ ≤ o) (hfj : PowerSeries.coeff k₀ (f j₀) ≠ 0) :
    (Polynomial.X : K[X]) ^ (ν - (m - 1) - o) ∣
      Matrix.det (Matrix.of fun (k j : Fin m) => (Dop T A)^[(k : ℕ)] P j) := by
  classical
  let Full : Matrix (Fin m) (Fin m) K[X] := Matrix.of fun k j => (Dop T A)^[(k : ℕ)] P j
  let cr : K[X] →+* K⟦X⟧ := Polynomial.coeToPowerSeries.ringHom
  have h1 : (fun k : Fin m => Rform f ((Dop T A)^[(k : ℕ)] P)) =
      Matrix.mulVec (cr.mapMatrix Full) f := by
    funext k
    rfl
  have h2 : Matrix.mulVec (cr.mapMatrix Full).adjugate
      (fun k : Fin m => Rform f ((Dop T A)^[(k : ℕ)] P)) =
      Matrix.mulVec (cr.mapMatrix Full).adjugate (Matrix.mulVec (cr.mapMatrix Full) f) := by
    rw [h1]
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h2
  have h3 := congrFun h2 j₀
  change ∑ k, (cr.mapMatrix Full).adjugate j₀ k * Rform f ((Dop T A)^[(k : ℕ)] P) =
    (cr.mapMatrix Full).det * f j₀ at h3
  rw [← RingHom.map_det] at h3
  have hdvd : (PowerSeries.X : K⟦X⟧) ^ (ν - (m - 1)) ∣ (Full.det : K⟦X⟧) * f j₀ := by
    have hcr : cr Full.det = (Full.det : K⟦X⟧) := rfl
    rw [← hcr, ← h3]
    refine Finset.dvd_sum fun k _ => ?_
    have h4 := X_pow_dvd_Rform_iterate T A f hf P hν (k : ℕ)
    have h5 : ν - (m - 1) ≤ ν - (k : ℕ) := by
      have := k.isLt
      omega
    exact Dvd.dvd.mul_left ((pow_dvd_pow _ h5).trans h4) _
  exact X_pow_dvd_of_X_pow_dvd_coe_mul hk₀ hfj hdvd

/- ### Shidlovskii's lemma -/

/-- **Shidlovskii's lemma (1959), in the form used by the Siegel–Shidlovskii method.**

Let `K` be a field of characteristic `0`, `T ≠ 0` and `A` a polynomial matrix, and let
`f_1, …, f_m ∈ K⟦X⟧` be linearly independent over `K[X]` and satisfy `T f' = A f`. Let `a ≠ 0`
be a point with `T(a) ≠ 0`. There is a constant `c₀`, depending only on this data, such that for
every nonzero row vector `P` of polynomials of degree `≤ n` whose form `R = ∑ P_j f_j` vanishes at
`0` to order `ν` with `ν > (m - 1) n + c₀` and `ν ≥ m n - t`:

* the polynomial determinant of the first `m` iterates `D^k P` (`D(P) = T P' + P A`, so that
  `R(D P) = T R(P)'`) is nonzero;
* among the first `t + c₀ + 1` iterates there are `m` whose values at `a` are linearly
  independent over `K`. -/
theorem shidlovskii_lemma [CharZero K] (T : K[X]) (A : Matrix (Fin m) (Fin m) K[X])
    (f : Fin m → K⟦X⟧)
    (hf : ∀ i, (T : K⟦X⟧) * PowerSeries.derivative (f i) = ∑ j, (A i j : K⟦X⟧) * f j)
    (hfli : ∀ g : Fin m → K[X], Rform f g = 0 → g = 0)
    (a : K) (ha : a ≠ 0) (hT : T.eval a ≠ 0) :
    ∃ c₀ : ℕ, ∀ (n : ℕ) (P : Fin m → K[X]), P ≠ 0 → (∀ j, (P j).natDegree ≤ n) →
      ∀ ν t : ℕ, (PowerSeries.X : K⟦X⟧) ^ ν ∣ Rform f P → (m - 1) * n + c₀ < ν →
        m * n ≤ ν + t →
        Matrix.det (Matrix.of fun (k j : Fin m) => (Dop T A)^[(k : ℕ)] P j) ≠ 0 ∧
        ∃ κ : Fin m → ℕ, (∀ i, κ i ≤ t + c₀) ∧
          Matrix.det (Matrix.of fun (i j : Fin m) => ((Dop T A)^[κ i] P j).eval a) ≠ 0 := by
  classical
  obtain ⟨c, hc⟩ := det_iterates_ne_zero T A a hT f hf hfli
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    exact ⟨0, fun n P hP => absurd (Subsingleton.elim P 0) hP⟩
  · have hfj : f ⟨0, hm⟩ ≠ 0 := by
      intro h0
      have h1 : Rform f (Pi.single ⟨0, hm⟩ 1) = 0 := by
        rw [Rform, Finset.sum_eq_single (⟨0, hm⟩ : Fin m)]
        · rw [h0, mul_zero]
        · intro b _ hb
          rw [Pi.single_eq_of_ne hb, Polynomial.coe_zero, zero_mul]
        · intro h
          exact absurd (Finset.mem_univ _) h
      have h2 := congrFun (hfli _ h1) ⟨0, hm⟩
      simp at h2
    obtain ⟨o, ho⟩ : ∃ o, PowerSeries.coeff o (f ⟨0, hm⟩) ≠ 0 := by
      by_contra h
      push Not at h
      exact hfj (PowerSeries.ext h)
    refine ⟨max c (m * (m * qdeg T A) + o + 2 * m), fun n P hP hdeg ν t hν hlt hmn => ?_⟩
    have hΔ := hc n P hP hdeg ν hν
      (lt_of_le_of_lt (Nat.add_le_add_left (le_max_left _ _) _) hlt)
    refine ⟨hΔ, ?_⟩
    have hD : (Matrix.det (Matrix.of fun (k j : Fin m) => (Dop T A)^[(k : ℕ)] P j)).natDegree ≤
        m * (n + m * qdeg T A) := by
      have h1 := natDegree_det_le (Matrix.of fun (k j : Fin m) => (Dop T A)^[(k : ℕ)] P j)
        (n + m * qdeg T A) (fun k j =>
          (natDegree_iterate_Dop_le T A P n hdeg (k : ℕ) j).trans
            (Nat.add_le_add_left (Nat.mul_le_mul_right _ k.isLt.le) n))
      rwa [Fintype.card_fin] at h1
    have hν₀ := X_pow_dvd_det T A f hf P ν hν ⟨0, hm⟩ o o le_rfl ho
    obtain ⟨κ, hκ, hdet⟩ := exists_det_eval_ne_zero T A a hT ha P _ _ hΔ hD hν₀
    refine ⟨κ, fun i => (hκ i).trans ?_, hdet⟩
    have h1 : m * (n + m * qdeg T A) = m * n + m * (m * qdeg T A) := Nat.mul_add _ _ _
    have h2 := le_max_right c (m * (m * qdeg T A) + o + 2 * m)
    omega

/- ### Controls -/

section Controls

open PiTower.Round8SiegelBesselKernelAndOrder

/-- True negative: without linear independence of `f` over `K[X]` the lemma is false. For
`f = (1, 1)` and the system `y' = 0`, the form `P = (1, -1)` has `R(P) = 0`, which vanishes to
every order, and `D P = 0`. -/
theorem o3_independence_needed :
    ∃ (T : ℚ[X]) (A : Matrix (Fin 2) (Fin 2) ℚ[X]) (f : Fin 2 → ℚ⟦X⟧),
      (∀ i, (T : ℚ⟦X⟧) * PowerSeries.derivative (f i) = ∑ j, (A i j : ℚ⟦X⟧) * f j) ∧
      Polynomial.eval 1 T ≠ 0 ∧
      ∀ c₀ : ℕ, ∃ (n : ℕ) (P : Fin 2 → ℚ[X]), P ≠ 0 ∧ (∀ j, (P j).natDegree ≤ n) ∧
        ∃ ν : ℕ, (PowerSeries.X : ℚ⟦X⟧) ^ ν ∣ Rform f P ∧ (2 - 1) * n + c₀ < ν ∧
          Matrix.det (Matrix.of fun (k j : Fin 2) => (Dop T A)^[(k : ℕ)] P j) = 0 := by
  refine ⟨1, 0, fun _ => 1, fun i => ?_, by simp, fun c₀ => ?_⟩
  · simp
  · let P : Fin 2 → ℚ[X] := fun j => if j = 0 then 1 else -1
    have hP0 : P 0 = 1 := rfl
    have hP1 : P 1 = -1 := rfl
    have hD : ∀ j, Dop (1 : ℚ[X]) (0 : Matrix (Fin 2) (Fin 2) ℚ[X]) P j = 0 := by
      intro j
      fin_cases j <;> simp [Dop, P]
    refine ⟨0, P, ?_, ?_, c₀ + 1, ?_, by omega, ?_⟩
    · intro h
      have h1 := congrFun h 0
      rw [hP0] at h1
      exact one_ne_zero h1
    · intro j
      fin_cases j <;> simp [P]
    · have hR : Rform (fun _ : Fin 2 => (1 : ℚ⟦X⟧)) P = 0 := by
        simp [Rform, Fin.sum_univ_two, hP0, hP1]
      rw [hR]
      exact dvd_zero _
    · rw [Matrix.det_fin_two]
      simp [hD, hP0, hP1]

/-- The vector `(1, J_0, J_0')` of power series. -/
def besselVec3 : Fin 3 → ℚ⟦X⟧ :=
  fun i => if i = 0 then 1 else if i = 1 then besselJ0PS else PowerSeries.derivative besselJ0PS

/-- The matrix of the system `X y' = A y` satisfied by `(1, J_0, J_0')`. -/
def besselMat3 : Matrix (Fin 3) (Fin 3) ℚ[X] :=
  Matrix.of fun i j =>
    if i = 1 ∧ j = 2 then Polynomial.X
    else if i = 2 ∧ j = 1 then -Polynomial.X
    else if i = 2 ∧ j = 2 then -1
    else 0

/-- The differential system of `(1, J_0, J_0')`, from `besselJ0PS_ode`. -/
theorem besselVec3_ode (i : Fin 3) :
    ((Polynomial.X : ℚ[X]) : ℚ⟦X⟧) * PowerSeries.derivative (besselVec3 i) =
      ∑ j, (besselMat3 i j : ℚ⟦X⟧) * besselVec3 j := by
  have h := besselJ0PS_ode
  fin_cases i
  · simp [besselVec3, besselMat3]
  · simp [besselVec3, besselMat3, Fin.sum_univ_three]
  · simp only [besselVec3, besselMat3, Fin.sum_univ_three, Matrix.of_apply, Polynomial.coe_X]
    simp
    linear_combination h

/-- The form attached to `(1, J_0, J_0')`, written out. -/
theorem Rform_besselVec3 (g : Fin 3 → ℚ[X]) :
    Rform besselVec3 g = (g 0 : ℚ⟦X⟧) + (g 1 : ℚ⟦X⟧) * besselJ0PS +
      (g 2 : ℚ⟦X⟧) * PowerSeries.derivative besselJ0PS := by
  simp [Rform, besselVec3, Fin.sum_univ_three]

/-- `1`, `J_0`, `J_0'` are linearly independent over `ℚ[X]`, from
`besselJ0PS_linear_order_le`. -/
theorem besselVec3_linearIndependent (g : Fin 3 → ℚ[X]) (h : Rform besselVec3 g = 0) :
    g = 0 := by
  by_contra hg
  have hne : g 0 ≠ 0 ∨ g 1 ≠ 0 ∨ g 2 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hg
    funext j
    fin_cases j
    · exact hcon.1
    · exact hcon.2.1
    · exact hcon.2.2
  have hord := besselJ0PS_linear_order_le
    (max (g 0).natDegree (max (g 1).natDegree (g 2).natDegree)) (g 0) (g 1) (g 2)
    (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _)) hne
  rw [← Rform_besselVec3, h, PowerSeries.order_zero] at hord
  exact ENat.natCast_ne_top _ (top_le_iff.mp hord)

/-- The general operator `Dop` specialises to `stepA`, `stepB`, `stepC` of
`Round8SiegelBesselKernelAndOrder`. -/
theorem Dop_besselMat3 (v : Fin 3 → ℚ[X]) :
    Dop Polynomial.X besselMat3 v 0 = stepA (v 0) ∧
      Dop Polynomial.X besselMat3 v 1 = stepB (v 1) (v 2) ∧
      Dop Polynomial.X besselMat3 v 2 = stepC (v 1) (v 2) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Dop, besselMat3, stepA]
  · simp [Dop, besselMat3, stepB]
    ring
  · simp [Dop, besselMat3, stepC, Fin.sum_univ_three]
    ring

/-- Positive control: Shidlovskii's lemma for `(1, J_0, J_0')` at every nonzero rational point,
obtained from the general lemma. Here `T = X` vanishes at `0` and `A` has degree one. -/
theorem bessel_shidlovskii (r : ℚ) (hr : r ≠ 0) :
    ∃ c₀ : ℕ, ∀ (n : ℕ) (P : Fin 3 → ℚ[X]), P ≠ 0 → (∀ j, (P j).natDegree ≤ n) →
      ∀ ν t : ℕ, (PowerSeries.X : ℚ⟦X⟧) ^ ν ∣ Rform besselVec3 P → (3 - 1) * n + c₀ < ν →
        3 * n ≤ ν + t →
        Matrix.det (Matrix.of fun (k j : Fin 3) =>
          (Dop Polynomial.X besselMat3)^[(k : ℕ)] P j) ≠ 0 ∧
        ∃ κ : Fin 3 → ℕ, (∀ i, κ i ≤ t + c₀) ∧
          Matrix.det (Matrix.of fun (i j : Fin 3) =>
            ((Dop Polynomial.X besselMat3)^[κ i] P j).eval r) ≠ 0 :=
  shidlovskii_lemma Polynomial.X besselMat3 besselVec3 besselVec3_ode
    besselVec3_linearIndependent r hr (by simpa using hr)

end Controls

end

end PiTower.Staging.W27S2ShidlovskiiLemma
