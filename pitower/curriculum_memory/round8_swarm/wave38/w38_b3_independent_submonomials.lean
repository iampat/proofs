import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import PiTower.Verified.Round8MonomialSystemAndCount
import PiTower.Verified.Round8ShidlovskiiLemma

/-
# Strike 8, pin B3: monomials in an algebraically independent sub-family

Staging module of Wave 38 (leaf B3). Not promoted.

Statement. Let `f_1, ..., f_r` be power series over a field `K` and let `f_{ι(1)}, ..., f_{ι(t)}`
be a sub-family that is algebraically independent over `K[X]`. The monomials of degree at most
`N` in the whole family are indexed by an equivalence `e`. Then there are `binom(N + t, t)`
vectors `D_j` of polynomials such that the combinations `R(D_j) = sum_μ D_{j μ} f^{e μ}` are
linearly independent over `K[X]` (`independent_submonomials`).

Proof. Each `D_j` is a unit vector: it picks the monomial `f^v` of the whole family whose exponent
`v` is the extension by zero, along `ι`, of an exponent `w` of degree at most `N` on the
sub-family. There are `binom(N + t, t)` such `w` (`nat_card_monomials_le`), and the monomials
`∏ f_{ι(s)}^{w_s}` are linearly independent over `K[X]` because `aeval` is injective on
`MvPolynomial (Fin t) K[X]` and the monomials form a basis there.
-/

namespace PiTower.Staging.W38B3IndependentSubmonomials

noncomputable section

open scoped Polynomial PowerSeries
open PiTower.Round8ShidlovskiiLemma (Rform)

/-- The monomials `∏ s, u s ^ w s` of an algebraically independent family `u` are linearly
independent over the base ring. -/
theorem linearIndependent_prod_pow_of_algebraicIndependent {R A : Type*} [CommRing R]
    [CommRing A] [Algebra R A] {t : ℕ} {u : Fin t → A} (hu : AlgebraicIndependent R u) :
    LinearIndependent R (fun w : Fin t →₀ ℕ => ∏ s, u s ^ w s) := by
  have h := (MvPolynomial.basisMonomials (Fin t) R).linearIndependent.map'
    (MvPolynomial.aeval u).toLinearMap (LinearMap.ker_eq_bot.mpr hu)
  convert h using 1
  funext w
  simp [MvPolynomial.coe_basisMonomials, MvPolynomial.aeval_monomial, Finsupp.prod_fintype]

/-- Extension by zero along an injective map does not change a product of powers. -/
private lemma prod_pow_extend {M : Type*} [CommMonoid M] {r t : ℕ} (ι : Fin t → Fin r)
    (hι : Function.Injective ι) (g : Fin r → M) (w : Fin t → ℕ) :
    ∏ i, g i ^ Function.extend ι w 0 i = ∏ s, g (ι s) ^ w s := by
  refine (Fintype.prod_of_injective ι hι (fun s => g (ι s) ^ w s)
    (fun i => g i ^ Function.extend ι w 0 i) (fun i hi => ?_) (fun s => ?_)).symm
  · rw [Function.extend_apply' _ _ _ (fun ⟨a, ha⟩ => hi ⟨a, ha⟩)]
    simp
  · rw [hι.extend_apply]

/-- Extension by zero along an injective map does not change the sum of the exponents. -/
private lemma sum_extend {r t : ℕ} (ι : Fin t → Fin r) (hι : Function.Injective ι)
    (w : Fin t → ℕ) : ∑ i, Function.extend ι w 0 i = ∑ s, w s := by
  refine (Fintype.sum_of_injective ι hι w (Function.extend ι w 0) (fun i hi => ?_)
    (fun s => ?_)).symm
  · rw [Function.extend_apply' _ _ _ (fun ⟨a, ha⟩ => hi ⟨a, ha⟩)]
    rfl
  · rw [hι.extend_apply]

/-- **Pin B3.** Monomials of degree at most `N` in an algebraically independent sub-family
`(f (ι s))_s` of size `t` give `binom(N + t, t)` combinations of the monomials of degree at most
`N` in the whole family that are linearly independent over `K[X]`. -/
theorem independent_submonomials {K : Type*} [Field K] {r t : ℕ} (f : Fin r → K⟦X⟧)
    (ι : Fin t → Fin r) (hι : Function.Injective ι)
    (hu : AlgebraicIndependent K[X] (fun s => f (ι s))) (N M : ℕ)
    (e : Fin M ≃ {v : Fin r → ℕ // ∑ i, v i ≤ N}) :
    ∃ D : Fin ((N + t).choose t) → Fin M → K[X],
      ∀ c : Fin ((N + t).choose t) → K[X],
        Rform (fun j => Rform (fun μ => ∏ i, f i ^ (e μ).1 i) (D j)) c = 0 → c = 0 := by
  classical
  set S := {w : Fin t → ℕ // ∑ s, w s ≤ N}
  have hcard : Nat.card S = (N + t).choose t :=
    PiTower.Round8MonomialSystemAndCount.nat_card_monomials_le t N
  have hfin : Finite S :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact (Nat.choose_pos (Nat.le_add_left t N)).ne')
  let eqv : Fin ((N + t).choose t) ≃ S := (finCongr hcard.symm).trans (Finite.equivFin S).symm
  let w : Fin ((N + t).choose t) → Fin t → ℕ := fun j => (eqv j).1
  let μ : Fin ((N + t).choose t) → Fin M := fun j =>
    e.symm ⟨Function.extend ι (w j) 0, by rw [sum_extend ι hι]; exact (eqv j).2⟩
  refine ⟨fun j => Pi.single (μ j) 1, fun c hc => ?_⟩
  have hD : ∀ j, Rform (fun μ' => ∏ i, f i ^ (e μ').1 i) (Pi.single (μ j) 1) =
      ∏ s, f (ι s) ^ w j s := by
    intro j
    rw [Rform, Finset.sum_eq_single (μ j) (fun b _ hb => by simp [hb]) (by simp)]
    simp only [Pi.single_eq_same, Polynomial.coe_one, one_mul, μ, Equiv.apply_symm_apply]
    exact prod_pow_extend ι hι f (w j)
  let W : Fin ((N + t).choose t) → Fin t →₀ ℕ := fun j => Finsupp.equivFunOnFinite.symm (w j)
  have hW : Function.Injective W := fun j k hjk =>
    eqv.injective (Subtype.ext (Finsupp.equivFunOnFinite.symm.injective hjk))
  have hli := (linearIndependent_prod_pow_of_algebraicIndependent hu).comp W hW
  have hsum : ∑ j, c j • ∏ s, f (ι s) ^ (W j) s = 0 := by
    rw [← hc, Rform]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hD j, Algebra.smul_def]
    rfl
  funext j
  exact Fintype.linearIndependent_iff.mp hli c hsum j

end

end PiTower.Staging.W38B3IndependentSubmonomials
