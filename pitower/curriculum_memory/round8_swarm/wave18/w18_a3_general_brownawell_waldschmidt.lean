import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import PiTower.Verified.HermiteLindemann
import PiTower.Verified.PiTowerTrdegTwo
import PiTower.Verified.PiTranscendental
import PiTower.Verified.Round8BrownawellWaldschmidtExpExp
import PiTower.Verified.Round8GelfondCubicBoundary
import PiTower.Verified.SiegelAndSubharmonicBounds
import PiTower.Verified.TijdemanZeroEstimate

/-
# General Brownawell-Waldschmidt Pair Theorem and `(e, pi)` Corollary

Formalization of the general Brownawell-Waldschmidt pair theorem for
`omega, eta : Fin 2 -> Complex` with `exp(omega 0 * eta 0)` and `exp(omega 0 * eta 1)`
algebraic over `Q`, together with its conditional algebraic independence corollary for
`(exp 1, pi)` assuming `exp(pi^2)` is algebraic over `Q`, and O3 necessity and
specialization controls.
-/

namespace PiTower.Staging.W18A3GeneralBrownawellWaldschmidt

open scoped Polynomial
open Filter IntermediateField Polynomial
open PiTower.PiTowerTrdegTwo
open PiTower.Round8BrownawellWaldschmidtExpExp

/- ## Section 1: Split-Denominator Algebraic Package and `Rep` Combinators -/

private theorem exists_split_package {θ : ℂ} (hθ : Transcendental ℚ θ)
    {α₀₀ α₀₁ : ℂ} (hα₀₀ : IsAlgebraic ℚ α₀₀) (hα₀₁ : IsAlgebraic ℚ α₀₁)
    {ι : Type} [Fintype ι] (g : ι → ℂ) (hg : ∀ a, IsAlgebraic ℚ⟮θ⟯ (g a)) :
    ∃ (D : ℕ) (δ : Fin D → ℂ) (b₀ h₀ : ℕ) (b₁ : ℤ[X]) (d₁ h₁ : ℕ),
      1 ≤ D ∧ 1 ≤ b₀ ∧ b₀ ≤ h₀ ∧ b₁ ≠ 0 ∧ 1 ≤ d₁ ∧ b₁.natDegree ≤ d₁ ∧
      1 ≤ h₁ ∧ polyLen b₁ ≤ h₁ ∧
      (∀ q : Fin D → ℤ[X], ∑ i, aeval θ (q i) * δ i = 0 → ∀ i, q i = 0) ∧
      Rep θ δ (C (b₀ : ℤ)) 1 0 h₀ α₀₀ ∧
      Rep θ δ (C (b₀ : ℤ)) 1 0 h₀ α₀₁ ∧
      (∀ a, Rep θ δ b₁ 1 d₁ h₁ (g a)) := by
  classical
  let K₀ : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({α₀₀, α₀₁} : Set ℂ)
  have hInt₀ : ∀ x ∈ ({α₀₀, α₀₁} : Set ℂ), IsIntegral ℚ x := by
    rintro x (rfl | rfl); exact hα₀₀.isIntegral; exact hα₀₁.isIntegral
  have _ : FiniteDimensional ℚ K₀ := IntermediateField.finiteDimensional_adjoin hInt₀
  have _ : Algebra.IsAlgebraic ℚ K₀ := IntermediateField.isAlgebraic_adjoin hInt₀
  let D₀ : ℕ := Module.finrank ℚ K₀
  have hD₀ : 1 ≤ D₀ := Module.finrank_pos
  let bs₀ := Module.finBasis ℚ K₀
  let β : Fin D₀ → ℂ := fun i => ((bs₀ i : K₀) : ℂ)
  have hβ : ∀ q : Fin D₀ → ℤ[X], ∑ i, aeval θ (q i) * β i = 0 → ∀ i, q i = 0 := by
    intro q hq i₀; by_contra hqi
    let N : ℕ := Finset.univ.sup fun i => (q i).natDegree
    let cK : ℕ → K₀ := fun n => ∑ i : Fin D₀, ((q i).coeff n : ℚ) • bs₀ i
    let P : K₀[X] := ∑ n ∈ Finset.range (N + 1), C (cK n) * X ^ n
    have hPne : P ≠ 0 := by
      intro hP0
      have hlt : (q i₀).natDegree < N + 1 :=
        Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (q i).natDegree) (Finset.mem_univ i₀))
      have hc0 : cK (q i₀).natDegree = 0 := by
        have h1 := congrArg (fun f : K₀[X] => f.coeff (q i₀).natDegree) hP0
        simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at h1
        rw [Finset.sum_eq_single (q i₀).natDegree] at h1
        · simpa using h1
        · intro n _ hn; exact ite_eq_right_iff.mpr fun h => absurd h.symm hn
        · intro hn; exact absurd (Finset.mem_range.mpr hlt) hn
      have hli := Fintype.linearIndependent_iff.mp bs₀.linearIndependent
        (fun i => ((q i).coeff (q i₀).natDegree : ℚ)) hc0 i₀
      exact Polynomial.leadingCoeff_ne_zero.mpr hqi (by exact_mod_cast hli)
    have hPeval : Polynomial.aeval θ P = 0 := by
      have hsum : Polynomial.aeval θ P =
          ∑ n ∈ Finset.range (N + 1), ∑ i : Fin D₀, (((q i).coeff n : ℤ) : ℂ) * θ ^ n * β i := by
        simp only [P, map_sum, map_mul, map_pow, aeval_C, aeval_X]
        refine Finset.sum_congr rfl fun n _ => ?_
        simp only [cK, map_sum, Rat.smul_def, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by
          change (((q i).coeff n : ℚ) : ℂ) * β i * θ ^ n = (((q i).coeff n : ℤ) : ℂ) * θ ^ n * β i
          push_cast; ring
      rw [hsum, Finset.sum_comm]
      have hmatch : ∑ i : Fin D₀, ∑ n ∈ Finset.range (N + 1),
            (((q i).coeff n : ℤ) : ℂ) * θ ^ n * β i = ∑ i : Fin D₀, aeval θ (q i) * β i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_mul]
        have hlt : (q i).natDegree < N + 1 :=
          Nat.lt_succ_of_le (Finset.le_sup (f := fun j => (q j).natDegree) (Finset.mem_univ i))
        have haev : aeval θ (q i) = ∑ n ∈ Finset.range (N + 1), (((q i).coeff n : ℤ) : ℂ) * θ ^ n := by
          rw [Polynomial.aeval_eq_sum_range' hlt]
          exact Finset.sum_congr rfl fun n _ => by simp [zsmul_eq_mul]
        rw [haev]
      rw [hmatch, hq]
    have hKθ : IsAlgebraic K₀ θ := ⟨P, hPne, hPeval⟩
    exact hθ (hKθ.restrictScalars ℚ)
  let g₀ : Fin 2 → ℂ := ![α₀₀, α₀₁]
  have hg₀K₀ : ∀ a : Fin 2, g₀ a ∈ K₀ := fun a =>
    IntermediateField.subset_adjoin _ _ (by fin_cases a <;> simp [g₀])
  let r₀ : Fin 2 → Fin D₀ → Fin D₀ → ℚ := fun a i j => bs₀.repr (⟨g₀ a, hg₀K₀ a⟩ * bs₀ j) i
  let b₀ : ℕ := ∏ t : Fin 2 × Fin D₀ × Fin D₀, (r₀ t.1 t.2.1 t.2.2).den
  have hb₀ : 1 ≤ b₀ := Finset.prod_pos fun (t : Fin 2 × Fin D₀ × Fin D₀) _ => (r₀ t.1 t.2.1 t.2.2).den_pos
  let mInt : Fin 2 → Fin D₀ → Fin D₀ → ℤ := fun a i j =>
    (r₀ a i j).num * ((∏ t ∈ (Finset.univ.erase (a, i, j) : Finset (Fin 2 × Fin D₀ × Fin D₀)),
      (r₀ t.1 t.2.1 t.2.2).den : ℕ) : ℤ)
  have hmInt : ∀ a i j, ((mInt a i j : ℤ) : ℂ) = (b₀ : ℂ) * (r₀ a i j : ℂ) := fun a i j => by
    have hsplit : b₀ = (r₀ a i j).den *
        ∏ t ∈ (Finset.univ.erase (a, i, j) : Finset (Fin 2 × Fin D₀ × Fin D₀)), (r₀ t.1 t.2.1 t.2.2).den :=
      (Finset.mul_prod_erase Finset.univ
        (fun t : Fin 2 × Fin D₀ × Fin D₀ => (r₀ t.1 t.2.1 t.2.2).den) (Finset.mem_univ (a, i, j))).symm
    have hq : (mInt a i j : ℚ) = (b₀ : ℚ) * r₀ a i j := by
      have hnum : ((r₀ a i j).num : ℚ) = r₀ a i j * ((r₀ a i j).den : ℚ) := by rw [Rat.mul_den_eq_num]
      dsimp [mInt]; rw [hsplit]; push_cast; rw [hnum]; ring
    exact_mod_cast hq
  let h₀ : ℕ := max b₀ (Finset.univ.sup fun t : Fin 2 × Fin D₀ × Fin D₀ => (mInt t.1 t.2.1 t.2.2).natAbs)
  have hm₀_eq : ∀ (a : Fin 2) (j : Fin D₀),
      (b₀ : ℂ) * g₀ a * β j = ∑ i : Fin D₀, ((mInt a i j : ℤ) : ℂ) * β i := fun a j => by
    have hcoord : g₀ a * β j = ∑ i : Fin D₀, (r₀ a i j : ℂ) * β i := by
      have h1 := congrArg (fun z : K₀ => (z : ℂ)) (bs₀.sum_repr (⟨g₀ a, hg₀K₀ a⟩ * bs₀ j))
      simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, Rat.smul_def] at h1
      rw [← h1]; rfl
    calc (b₀ : ℂ) * g₀ a * β j = (b₀ : ℂ) * (g₀ a * β j) := by ring
      _ = ∑ i : Fin D₀, (b₀ : ℂ) * (r₀ a i j : ℂ) * β i := by
          rw [hcoord, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin D₀, ((mInt a i j : ℤ) : ℂ) * β i := Finset.sum_congr rfl fun i _ => by rw [hmInt]
  let F₀ : IntermediateField ℚ⟮θ⟯ ℂ := IntermediateField.adjoin ℚ⟮θ⟯ ({α₀₀, α₀₁} : Set ℂ)
  have hK₀F₀ : K₀ ≤ F₀.restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.mpr fun _ hx => IntermediateField.subset_adjoin ℚ⟮θ⟯ _ hx
  have hβF₀ : ∀ i : Fin D₀, β i ∈ F₀ := fun i => hK₀F₀ (bs₀ i).2
  have hF₀_span : ∀ x : F₀, ∃ c : Fin D₀ → ℚ⟮θ⟯, (x : ℂ) = ∑ i : Fin D₀, (c i : ℂ) * β i := by
    let S : Subalgebra ℚ⟮θ⟯ ℂ :=
      { carrier := {z : ℂ | ∃ c : Fin D₀ → ℚ⟮θ⟯, z = ∑ i : Fin D₀, (c i : ℂ) * β i}
        mul_mem' := by
          rintro x y ⟨cx, rfl⟩ ⟨cy, rfl⟩
          refine ⟨fun k => ∑ i : Fin D₀, ∑ j : Fin D₀,
            cx i * cy j * ((bs₀.repr (bs₀ i * bs₀ j) k : ℚ) : ℚ⟮θ⟯), ?_⟩
          have hmulβ : ∀ i j : Fin D₀, β i * β j =
              ∑ k : Fin D₀, ((bs₀.repr (bs₀ i * bs₀ j) k : ℚ) : ℂ) * β k := fun i j => by
            have h1 := congrArg (fun z : K₀ => (z : ℂ)) (bs₀.sum_repr (bs₀ i * bs₀ j))
            simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, Rat.smul_def] at h1
            rw [← h1]; rfl
          calc (∑ i : Fin D₀, (cx i : ℂ) * β i) * (∑ j : Fin D₀, (cy j : ℂ) * β j)
              = ∑ i : Fin D₀, ∑ j : Fin D₀, (cx i : ℂ) * (cy j : ℂ) * (β i * β j) := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
            _ = ∑ i : Fin D₀, ∑ j : Fin D₀, ∑ k : Fin D₀,
                  ((cx i * cy j * ((bs₀.repr (bs₀ i * bs₀ j) k : ℚ) : ℚ⟮θ⟯) : ℚ⟮θ⟯) : ℂ) * β k := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                rw [hmulβ i j, Finset.mul_sum]
                exact Finset.sum_congr rfl fun k _ => by push_cast; ring
            _ = ∑ k : Fin D₀, ((∑ i : Fin D₀, ∑ j : Fin D₀,
                  cx i * cy j * ((bs₀.repr (bs₀ i * bs₀ j) k : ℚ) : ℚ⟮θ⟯) : ℚ⟮θ⟯) : ℂ) * β k := by
                have hswap : ∀ i : Fin D₀, (∑ j : Fin D₀, ∑ k : Fin D₀,
                    ((cx i * cy j * ((bs₀.repr (bs₀ i * bs₀ j) k : ℚ) : ℚ⟮θ⟯) : ℚ⟮θ⟯) : ℂ) * β k) =
                    ∑ k : Fin D₀, ∑ j : Fin D₀,
                      ((cx i * cy j * ((bs₀.repr (bs₀ i * bs₀ j) k : ℚ) : ℚ⟮θ⟯) : ℚ⟮θ⟯) : ℂ) * β k :=
                  fun _ => Finset.sum_comm
                simp_rw [hswap]; rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun k _ => by simp only [IntermediateField.coe_sum, Finset.sum_mul]
        add_mem' := by
          rintro x y ⟨cx, rfl⟩ ⟨cy, rfl⟩
          exact ⟨fun i => cx i + cy i, by simp only [IntermediateField.coe_add, add_mul, Finset.sum_add_distrib]⟩
        algebraMap_mem' := fun r => by
          refine ⟨fun i => r * ((bs₀.repr (1 : K₀) i : ℚ) : ℚ⟮θ⟯), ?_⟩
          have h1 : (1 : ℂ) = ∑ i : Fin D₀, ((bs₀.repr (1 : K₀) i : ℚ) : ℂ) * β i := by
            have hsum := congrArg (fun z : K₀ => (z : ℂ)) (bs₀.sum_repr (1 : K₀))
            simp only [IntermediateField.coe_one, IntermediateField.coe_sum, Rat.smul_def] at hsum
            rw [← hsum]; rfl
          calc (algebraMap ℚ⟮θ⟯ ℂ r) = (r : ℂ) * 1 := by simp
            _ = (r : ℂ) * ∑ i : Fin D₀, ((bs₀.repr (1 : K₀) i : ℚ) : ℂ) * β i := by rw [← h1]
            _ = ∑ i : Fin D₀, ((r * ((bs₀.repr (1 : K₀) i : ℚ) : ℚ⟮θ⟯) : ℚ⟮θ⟯) : ℂ) * β i := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by push_cast; ring }
    have hS_gen : ∀ z ∈ ({α₀₀, α₀₁} : Set ℂ), z ∈ S := fun z hz => by
      have hzK : z ∈ K₀ := IntermediateField.subset_adjoin _ _ hz
      refine ⟨fun i => ((bs₀.repr ⟨z, hzK⟩ i : ℚ) : ℚ⟮θ⟯), ?_⟩
      have h1 := congrArg (fun w : K₀ => (w : ℂ)) (bs₀.sum_repr ⟨z, hzK⟩)
      simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, Rat.smul_def] at h1
      calc z = ∑ i : Fin D₀, ((bs₀.repr ⟨z, hzK⟩ i : ℚ) : ℂ) * β i := h1.symm
        _ = ∑ i : Fin D₀, (((bs₀.repr ⟨z, hzK⟩ i : ℚ) : ℚ⟮θ⟯) : ℂ) * β i := Finset.sum_congr rfl fun _ _ => by simp
    have hS_adj : Algebra.adjoin ℚ⟮θ⟯ ({α₀₀, α₀₁} : Set ℂ) ≤ S := Algebra.adjoin_le hS_gen
    have hF₀_eq : F₀.toSubalgebra = Algebra.adjoin ℚ⟮θ⟯ ({α₀₀, α₀₁} : Set ℂ) :=
      IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun x hx => by
        rcases hx with rfl | rfl <;> [exact hα₀₀.tower_top ℚ⟮θ⟯; exact hα₀₁.tower_top ℚ⟮θ⟯]
    exact fun x => hS_adj (by rw [← hF₀_eq]; exact x.2)
  let L : IntermediateField F₀ ℂ := IntermediateField.adjoin F₀ (Set.range g)
  have hfin₁ : FiniteDimensional F₀ L := IntermediateField.finiteDimensional_adjoin fun x ⟨a, ha⟩ => by
    subst ha; exact ((hg a).tower_top F₀).isIntegral
  let D₁ : ℕ := Module.finrank F₀ L; have hD₁ : 1 ≤ D₁ := Module.finrank_pos
  let bs₁ := Module.finBasis F₀ L; let γ : Fin D₁ → ℂ := fun j => ((bs₁ j : L) : ℂ)
  let D : ℕ := D₀ * D₁; have hD : 1 ≤ D := Nat.mul_pos hD₀ hD₁
  let e : Fin D₀ × Fin D₁ ≃ Fin D := finProdFinEquiv
  let δ : Fin D → ℂ := fun k => β (e.symm k).1 * γ (e.symm k).2
  have hδ : ∀ q : Fin D → ℤ[X], ∑ k, aeval θ (q k) * δ k = 0 → ∀ k, q k = 0 := by
    intro q hq k
    have hsum_eq : ∑ j : Fin D₁, (∑ i : Fin D₀, aeval θ (q (e (i, j))) * β i) * γ j = 0 := by
      calc ∑ j : Fin D₁, (∑ i : Fin D₀, aeval θ (q (e (i, j))) * β i) * γ j
          = ∑ j : Fin D₁, ∑ i : Fin D₀, aeval θ (q (e (i, j))) * (β i * γ j) :=
            Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ p : Fin D₀ × Fin D₁, aeval θ (q (e p)) * (β p.1 * γ p.2) := by rw [Fintype.sum_prod_type, Finset.sum_comm]
        _ = ∑ k' : Fin D, aeval θ (q k') * δ k' := Fintype.sum_equiv e _ _ fun p => by simp [δ]
        _ = 0 := hq
    let cF : Fin D₁ → F₀ := fun j => ∑ i : Fin D₀,
      algebraMap ℚ⟮θ⟯ F₀ (aeval (⟨θ, IntermediateField.mem_adjoin_simple_self ℚ θ⟩ : ℚ⟮θ⟯) (q (e (i, j)))) *
        ⟨β i, hβF₀ i⟩
    have hcF_coe : ∀ j : Fin D₁, ((cF j : F₀) : ℂ) = ∑ i : Fin D₀, aeval θ (q (e (i, j))) * β i := fun j => by
      simp only [cF, IntermediateField.coe_sum, IntermediateField.coe_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcoe := IntermediateField.aeval_coe ℚ⟮θ⟯
        (⟨θ, IntermediateField.mem_adjoin_simple_self ℚ θ⟩ : ℚ⟮θ⟯) (q (e (i, j)))
      change ((aeval _ (q (e (i, j))) : ℚ⟮θ⟯) : ℂ) * β i = aeval θ (q (e (i, j))) * β i; rw [hcoe]
    have hL0 : ∑ j : Fin D₁, cF j • bs₁ j = (0 : L) := Subtype.ext <| by
      rw [IntermediateField.coe_sum]
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hsum_eq
      change ((cF j : F₀) : ℂ) * γ j = _; rw [hcF_coe j]
    have hcj0 : ∀ j : Fin D₁, cF j = 0 := Fintype.linearIndependent_iff.mp bs₁.linearIndependent cF hL0
    have hqij : ∀ i j, q (e (i, j)) = 0 := fun i j => hβ (fun i' => q (e (i', j)))
      (by rw [← hcF_coe j, hcj0 j]; rfl) i
    simpa using hqij (e.symm k).1 (e.symm k).2
  have hrep_g₀ : ∀ a : Fin 2, Rep θ δ (C (b₀ : ℤ)) 1 0 h₀ (g₀ a) := fun a => by
    let Q : Matrix (Fin D) (Fin D) ℤ[X] := Matrix.of fun k₁ k₂ =>
      if (e.symm k₁).2 = (e.symm k₂).2 then C (mInt a (e.symm k₁).1 (e.symm k₂).1) else 0
    refine ⟨Q, fun k₁ k₂ => by dsimp [Q]; split_ifs <;> simp, fun k₁ k₂ => ?_, fun k₂ => ?_⟩
    · dsimp [Q]; split_ifs
      · rw [polyLen_C]
        exact (Finset.le_sup (f := fun t : Fin 2 × Fin D₀ × Fin D₀ => (mInt t.1 t.2.1 t.2.2).natAbs)
          (Finset.mem_univ (a, (e.symm k₁).1, (e.symm k₂).1))).trans (le_max_right _ _)
      · rw [polyLen_zero]; exact Nat.zero_le _
    · have hsum_k : ∑ k₁ : Fin D, aeval θ (Q k₁ k₂) * δ k₁ =
          ∑ i₁ : Fin D₀, ((mInt a i₁ (e.symm k₂).1 : ℤ) : ℂ) * (β i₁ * γ (e.symm k₂).2) := by
        calc ∑ k₁ : Fin D, aeval θ (Q k₁ k₂) * δ k₁
            = ∑ p : Fin D₀ × Fin D₁, aeval θ (Q (e p) k₂) * (β p.1 * γ p.2) :=
              (Fintype.sum_equiv e _ _ fun p => by simp [δ]).symm
          _ = ∑ i₁ : Fin D₀, ∑ j₁ : Fin D₁,
                (if j₁ = (e.symm k₂).2 then ((mInt a i₁ (e.symm k₂).1 : ℤ) : ℂ) else 0) * (β i₁ * γ j₁) := by
              rw [Fintype.sum_prod_type]
              exact Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun j₁ _ => by
                dsimp [Q]; simp only [Equiv.symm_apply_apply]; split_ifs <;> simp
          _ = ∑ i₁ : Fin D₀, ((mInt a i₁ (e.symm k₂).1 : ℤ) : ℂ) * (β i₁ * γ (e.symm k₂).2) :=
              Finset.sum_congr rfl fun i₁ _ => by
                rw [Finset.sum_eq_single (e.symm k₂).2 (fun _ _ hj₁ => by simp [hj₁])
                  (fun hj => absurd (Finset.mem_univ _) hj)]; simp
      rw [hsum_k]
      calc (aeval θ (C (b₀ : ℤ))) ^ 1 * g₀ a * δ k₂
          = ((b₀ : ℂ) * g₀ a * β (e.symm k₂).1) * γ (e.symm k₂).2 := by simp [δ]; ring
        _ = (∑ i₁ : Fin D₀, ((mInt a i₁ (e.symm k₂).1 : ℤ) : ℂ) * β i₁) * γ (e.symm k₂).2 := by
            rw [hm₀_eq a (e.symm k₂).1]
        _ = ∑ i₁ : Fin D₀, ((mInt a i₁ (e.symm k₂).1 : ℤ) : ℂ) * (β i₁ * γ (e.symm k₂).2) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hgL : ∀ a : ι, g a ∈ L := fun a => IntermediateField.subset_adjoin _ _ (Set.mem_range_self a)
  have hcoord₁ : ∀ (a : ι) (k₂ : Fin D), ∃ c : Fin D₁ → Fin D₀ → ℚ⟮θ⟯,
      g a * δ k₂ = ∑ j₁ : Fin D₁, ∑ i₁ : Fin D₀, (c j₁ i₁ : ℂ) * (β i₁ * γ j₁) := fun a k₂ => by
    let v : L := (⟨g a, hgL a⟩ : L) * ((⟨β (e.symm k₂).1, hβF₀ _⟩ : F₀) • bs₁ (e.symm k₂).2)
    have hv_coe : (v : ℂ) = g a * δ k₂ := by simp [v, Algebra.smul_def, δ, γ]; ring
    have hv_sum : (v : ℂ) = ∑ j₁ : Fin D₁, ((bs₁.repr v j₁ : F₀) : ℂ) * γ j₁ := by
      have h1 := congrArg (fun z : L => (z : ℂ)) (bs₁.sum_repr v)
      simp only [IntermediateField.coe_sum] at h1; exact h1.symm
    choose c hc using fun j₁ : Fin D₁ => hF₀_span (bs₁.repr v j₁)
    refine ⟨c, ?_⟩
    rw [← hv_coe, hv_sum]
    exact Finset.sum_congr rfl fun j₁ _ => by
      rw [hc j₁, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  choose cMat hcMat using hcoord₁
  let coeffQ : ι → Fin D → Fin D → ℚ⟮θ⟯ := fun a k₁ k₂ => cMat a k₂ (e.symm k₁).2 (e.symm k₁).1
  have hcoord_δ : ∀ (a : ι) (k₂ : Fin D), g a * δ k₂ = ∑ k₁ : Fin D, (coeffQ a k₁ k₂ : ℂ) * δ k₁ :=
    fun a k₂ => by
      rw [hcMat a k₂]
      calc ∑ j₁ : Fin D₁, ∑ i₁ : Fin D₀, (cMat a k₂ j₁ i₁ : ℂ) * (β i₁ * γ j₁)
          = ∑ p : Fin D₀ × Fin D₁, (cMat a k₂ p.2 p.1 : ℂ) * (β p.1 * γ p.2) := by
            rw [Fintype.sum_prod_type, Finset.sum_comm]
        _ = ∑ k₁ : Fin D, (coeffQ a k₁ k₂ : ℂ) * δ k₁ :=
            Fintype.sum_equiv e _ _ fun p => by simp [coeffQ, δ]
  choose Pn Qd hQd hPQ using fun a k₁ k₂ => exists_int_poly_frac θ (coeffQ a k₁ k₂).2
  let b₁ : ℤ[X] := ∏ t : ι × Fin D × Fin D, Qd t.1 t.2.1 t.2.2
  let N : ι → Fin D → Fin D → ℤ[X] := fun a k₁ k₂ =>
    Pn a k₁ k₂ * ∏ t ∈ (Finset.univ.erase (a, k₁, k₂) : Finset (ι × Fin D × Fin D)), Qd t.1 t.2.1 t.2.2
  have hb₁_eval : aeval θ b₁ ≠ 0 := by dsimp [b₁]; rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun t _ => hQd _ _ _
  have hb₁ : b₁ ≠ 0 := fun h0 => hb₁_eval (by rw [h0, map_zero])
  have hN : ∀ a k₁ k₂, (coeffQ a k₁ k₂ : ℂ) * aeval θ b₁ = aeval θ (N a k₁ k₂) := fun a k₁ k₂ => by
    have hsplit : b₁ = Qd a k₁ k₂ *
        ∏ t ∈ (Finset.univ.erase (a, k₁, k₂) : Finset (ι × Fin D × Fin D)), Qd t.1 t.2.1 t.2.2 :=
      (Finset.mul_prod_erase Finset.univ
        (fun t : ι × Fin D × Fin D => Qd t.1 t.2.1 t.2.2) (Finset.mem_univ (a, k₁, k₂))).symm
    dsimp [N]; rw [hsplit, map_mul (aeval θ), map_mul (aeval θ), ← mul_assoc, hPQ a k₁ k₂]
  let d₁ : ℕ := max 1 (max b₁.natDegree (Finset.univ.sup fun t : ι × Fin D × Fin D => (N t.1 t.2.1 t.2.2).natDegree))
  let h₁ : ℕ := max 1 (max (polyLen b₁) (Finset.univ.sup fun t : ι × Fin D × Fin D => polyLen (N t.1 t.2.1 t.2.2)))
  refine ⟨D, δ, b₀, h₀, b₁, d₁, h₁, hD, hb₀, le_max_left _ _, hb₁,
    le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), hδ, hrep_g₀ 0, hrep_g₀ 1, fun a => ?_⟩
  refine ⟨Matrix.of fun k₁ k₂ => N a k₁ k₂, fun k₁ k₂ => ?_, fun k₁ k₂ => ?_, fun k₂ => ?_⟩
  · exact (Finset.le_sup (f := fun t : ι × Fin D × Fin D => (N t.1 t.2.1 t.2.2).natDegree)
      (Finset.mem_univ (a, k₁, k₂))).trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact (Finset.le_sup (f := fun t : ι × Fin D × Fin D => polyLen (N t.1 t.2.1 t.2.2))
      (Finset.mem_univ (a, k₁, k₂))).trans ((le_max_right _ _).trans (le_max_right _ _))
  · rw [pow_one, mul_assoc, hcoord_δ a k₂, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k₁ _ => by rw [Matrix.of_apply, ← hN a k₁ k₂]; ring

private theorem rep_pair_prod {θ : ℂ} {D : ℕ} {δ : Fin D → ℂ} {b : ℤ[X]} {d h : ℕ}
    (hD : 1 ≤ D) (hbd : b.natDegree ≤ d) (hbh : polyLen b ≤ h)
    {u₁ u₂ : ℂ} (hr₁ : Rep θ δ b 1 d h u₁) (hr₂ : Rep θ δ b 1 d h u₂)
    {e₁ e₂ E : ℕ} (he : e₁ + e₂ ≤ E) :
    Rep θ δ b E (E * d) (D * (D * h) ^ E) (u₁ ^ e₁ * u₂ ^ e₂) := by
  have h1 := hr₁.pow e₁
  have h2 := hr₂.pow e₂
  rw [mul_one] at h1 h2
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le he
  have hpad := (h1.mul h2).pad k
  rw [← hk] at hpad
  refine hpad.mono ?_ ?_
  · calc k * b.natDegree + (e₁ * d + e₂ * d)
        ≤ k * d + (e₁ * d + e₂ * d) := Nat.add_le_add_right (Nat.mul_le_mul_left k hbd) _
      _ = E * d := by rw [hk]; ring
  · have hblen : polyLen b ≤ D * h := hbh.trans (Nat.le_mul_of_pos_left h hD)
    calc polyLen b ^ k * (D * ((D * h) ^ e₁ * (D * h) ^ e₂))
        ≤ (D * h) ^ k * (D * ((D * h) ^ e₁ * (D * h) ^ e₂)) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hblen k)
      _ = D * ((D * h) ^ e₁ * (D * h) ^ e₂ * (D * h) ^ k) := by ring
      _ = D * (D * h) ^ E := by rw [← pow_add, ← pow_add, ← hk]

private theorem rep_combine_denom {θ : ℂ} {D : ℕ} {δ : Fin D → ℂ}
    {b₀ b₁ : ℤ[X]} {E₀ E₁ d₀ d₁ H₀ H₁ : ℕ} {u v : ℂ}
    (hu : Rep θ δ b₀ E₀ d₀ H₀ u) (hv : Rep θ δ b₁ E₁ d₁ H₁ v) :
    Rep θ δ (b₀ ^ E₀ * b₁ ^ E₁) 1 (d₀ + d₁) (D * (H₀ * H₁)) (u * v) := by
  obtain ⟨Q₀, hQd₀, hQl₀, hQ₀⟩ := hu
  obtain ⟨Q₁, hQd₁, hQl₁, hQ₁⟩ := hv
  refine ⟨Q₀ * Q₁, fun i j => ?_, fun i j => ?_, fun j => ?_⟩
  · rw [Matrix.mul_apply]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
    exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hQd₀ i k) (hQd₁ k j))
  · rw [Matrix.mul_apply]
    refine (polyLen_sum_le _ _).trans ?_
    calc ∑ k : Fin D, polyLen (Q₀ i k * Q₁ k j) ≤ ∑ _k : Fin D, H₀ * H₁ :=
          Finset.sum_le_sum fun k _ => (polyLen_mul_le _ _).trans (Nat.mul_le_mul (hQl₀ i k) (hQl₁ k j))
      _ = D * (H₀ * H₁) := by simp
  · calc (aeval θ (b₀ ^ E₀ * b₁ ^ E₁)) ^ 1 * (u * v) * δ j
        = (aeval θ b₀) ^ E₀ * u * ((aeval θ b₁) ^ E₁ * v * δ j) := by
          rw [pow_one, map_mul, map_pow, map_pow]; ring
      _ = (aeval θ b₀) ^ E₀ * u * ∑ i, aeval θ (Q₁ i j) * δ i := by rw [hQ₁ j]
      _ = ∑ i, aeval θ (Q₁ i j) * ((aeval θ b₀) ^ E₀ * u * δ i) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i, aeval θ (Q₁ i j) * ∑ k, aeval θ (Q₀ k i) * δ k :=
          Finset.sum_congr rfl fun i _ => by rw [hQ₀ i]
      _ = ∑ k, aeval θ ((Q₀ * Q₁) k j) * δ k := by
          simp_rw [Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

/- ## Section 2: Grid Orientation and General Derivative `Rep` -/

private def freqBW (η : Fin 2 → ℂ) (μ : ℕ × ℕ) : ℂ :=
  (μ.1 : ℂ) * η 0 + (μ.2 : ℂ) * η 1

private def gridPtBW (ω : Fin 2 → ℂ) (s₁ s₂ : ℕ) : ℂ :=
  (s₁ : ℂ) * ω 0 + (s₂ : ℂ) * ω 1

private def wordLenGen (D h₀ h₁ L0 L1 S1 S2 T : ℕ) : ℕ :=
  D ^ 5 * (T + 1) * 2 ^ T * L0 ^ L0 * h₁ ^ (L0 + T) *
    (D * (S1 + S2) * h₁) ^ L0 * (2 * D * L1 * h₁) ^ T *
    (D * h₀) ^ (2 * L1 * S1) * (D * h₁) ^ (2 * L1 * S2)

private theorem choose_le_two_pow (t j : ℕ) : t.choose j ≤ 2 ^ t := by
  by_cases hj : j ≤ t
  · calc t.choose j ≤ ∑ i ∈ Finset.range (t + 1), t.choose i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
      _ = 2 ^ t := Nat.sum_range_choose t
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hj)]; exact Nat.zero_le _

private theorem factorial_le_pow_self (n : ℕ) (hn : 1 ≤ n) : n.factorial ≤ n ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
    · simp
    · rw [Nat.factorial_succ, pow_succ']
      exact Nat.mul_le_mul_left _ ((ih hk).trans (Nat.pow_le_pow_left (Nat.le_succ k) k))

private theorem rep_deriv_monomial_gen {θ : ℂ} {D b₀ h₀ : ℕ} {δ : Fin D → ℂ}
    {b₁ : ℤ[X]} {d₁ h₁ : ℕ} {ω η : Fin 2 → ℂ}
    (hD : 1 ≤ D) (hb₀h : b₀ ≤ h₀) (hbd₁ : b₁.natDegree ≤ d₁) (hbh₁ : polyLen b₁ ≤ h₁)
    (hh₁ : 1 ≤ h₁)
    (hr00 : Rep θ δ (C (b₀ : ℤ)) 1 0 h₀ (Complex.exp (ω 0 * η 0)))
    (hr01 : Rep θ δ (C (b₀ : ℤ)) 1 0 h₀ (Complex.exp (ω 0 * η 1)))
    (hrω0 : Rep θ δ b₁ 1 d₁ h₁ (ω 0)) (hrω1 : Rep θ δ b₁ 1 d₁ h₁ (ω 1))
    (hrη0 : Rep θ δ b₁ 1 d₁ h₁ (η 0)) (hrη1 : Rep θ δ b₁ 1 d₁ h₁ (η 1))
    (hr10 : Rep θ δ b₁ 1 d₁ h₁ (Complex.exp (ω 1 * η 0)))
    (hr11 : Rep θ δ b₁ 1 d₁ h₁ (Complex.exp (ω 1 * η 1)))
    {L0 L1 S1 S2 T t s₁ s₂ l μ₁ μ₂ : ℕ}
    (hL0 : 1 ≤ L0) (hL1 : 1 ≤ L1) (hS : 1 ≤ S1 + S2)
    (ht : t ≤ T) (hl : l ≤ L0) (hμ₁ : μ₁ ≤ L1) (hμ₂ : μ₂ ≤ L1)
    (hs₁ : s₁ ≤ S1) (hs₂ : s₂ ≤ S2) :
    Rep θ δ ((C (b₀ : ℤ)) ^ (2 * L1 * S1) * b₁ ^ (L0 + T + 2 * L1 * S2)) 1
      ((L0 + T + 2 * L1 * S2) * d₁) (wordLenGen D h₀ h₁ L0 L1 S1 S2 T)
      (iteratedDeriv t (fun w : ℂ => w ^ l * Complex.exp (freqBW η (μ₁, μ₂) * w))
        (gridPtBW ω s₁ s₂)) := by
  have he0 : μ₁ * s₁ + μ₂ * s₁ ≤ 2 * L1 * S1 := by
    nlinarith [Nat.mul_le_mul hμ₁ hs₁, Nat.mul_le_mul hμ₂ hs₁]
  have hb₀len : polyLen (C (b₀ : ℤ)) ≤ h₀ := by rw [polyLen_C, Int.natAbs_natCast]; exact hb₀h
  have h_half0 : Rep θ δ (C (b₀ : ℤ)) (2 * L1 * S1) 0 (D * (D * h₀) ^ (2 * L1 * S1))
      (Complex.exp (ω 0 * η 0) ^ (μ₁ * s₁) * Complex.exp (ω 0 * η 1) ^ (μ₂ * s₁)) := by
    simpa only [mul_zero] using rep_pair_prod hD (by simp) hb₀len hr00 hr01 he0
  have hz : Rep θ δ b₁ 1 d₁ ((S1 + S2) * h₁) (gridPtBW ω s₁ s₂) := by
    simpa [gridPtBW, show S1 * h₁ + S2 * h₁ = (S1 + S2) * h₁ by ring] using
      ((hrω0.natCast_mul s₁).mono le_rfl (Nat.mul_le_mul_right h₁ hs₁)).add
        ((hrω1.natCast_mul s₂).mono le_rfl (Nat.mul_le_mul_right h₁ hs₂))
  have hw : Rep θ δ b₁ 1 d₁ (2 * L1 * h₁) (freqBW η (μ₁, μ₂)) := by
    simpa [freqBW, show L1 * h₁ + L1 * h₁ = 2 * L1 * h₁ by ring] using
      ((hrη0.natCast_mul μ₁).mono le_rfl (Nat.mul_le_mul_right h₁ hμ₁)).add
        ((hrη1.natCast_mul μ₂).mono le_rfl (Nat.mul_le_mul_right h₁ hμ₂))
  let termLen : ℕ := 2 ^ T * L0 ^ L0 *
    (h₁ ^ (L0 + T) * (D * ((D * (S1 + S2) * h₁) ^ L0 * (2 * D * L1 * h₁) ^ T)))
  have h_term : ∀ j ∈ Finset.range (t + 1),
      Rep θ δ b₁ (L0 + T) ((L0 + T) * d₁) termLen
        (((t.choose j * l.descFactorial j : ℕ) : ℂ) *
          (gridPtBW ω s₁ s₂ ^ (l - j) * freqBW η (μ₁, μ₂) ^ (t - j))) := fun j _ => by
    have hzp := hz.pow (l - j); have hwp := hw.pow (t - j); rw [mul_one] at hzp hwp
    have hle : (l - j) + (t - j) ≤ L0 + T := by omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    have hpad := ((hzp.mul hwp).pad k).natCast_mul (t.choose j * l.descFactorial j)
    rw [← hk] at hpad
    refine hpad.mono (by calc k * b₁.natDegree + ((l - j) * d₁ + (t - j) * d₁)
        ≤ k * d₁ + ((l - j) * d₁ + (t - j) * d₁) := Nat.add_le_add_right (Nat.mul_le_mul_left k hbd₁) _
      _ = (L0 + T) * d₁ := by rw [hk]; ring) ?_
    have hch : t.choose j ≤ 2 ^ T := (choose_le_two_pow t j).trans (Nat.pow_le_pow_right (by norm_num) ht)
    have hdf : l.descFactorial j ≤ L0 ^ L0 := by
      by_cases hjl : j ≤ l
      · exact (Nat.descFactorial_le_pow l j).trans ((Nat.pow_le_pow_left hl j).trans (Nat.pow_le_pow_right hL0 (hjl.trans hl)))
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hjl)]; exact Nat.zero_le _
    have hbk : polyLen b₁ ^ k ≤ h₁ ^ (L0 + T) := (Nat.pow_le_pow_left hbh₁ k).trans (Nat.pow_le_pow_right hh₁ (by omega))
    have hbase_z : 1 ≤ D * (S1 + S2) * h₁ := Nat.mul_pos (Nat.mul_pos hD hS) hh₁
    have hbase_w : 1 ≤ 2 * D * L1 * h₁ := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) hD) hL1) hh₁
    have hzpow : (D * ((S1 + S2) * h₁)) ^ (l - j) ≤ (D * (S1 + S2) * h₁) ^ L0 := by
      rw [show D * ((S1 + S2) * h₁) = D * (S1 + S2) * h₁ by ring]; exact Nat.pow_le_pow_right hbase_z (by omega)
    have hwpow : (D * (2 * L1 * h₁)) ^ (t - j) ≤ (2 * D * L1 * h₁) ^ T := by
      rw [show D * (2 * L1 * h₁) = 2 * D * L1 * h₁ by ring]; exact Nat.pow_le_pow_right hbase_w (by omega)
    dsimp [termLen]
    exact Nat.mul_le_mul (Nat.mul_le_mul hch hdf) (Nat.mul_le_mul hbk (Nat.mul_le_mul_left D (Nat.mul_le_mul hzpow hwpow)))
  have h_sum := (rep_sum (Finset.range (t + 1)) _ h_term).mono le_rfl
    (Nat.mul_le_mul_right termLen (show (Finset.range (t + 1)).card ≤ T + 1 by rw [Finset.card_range]; exact Nat.succ_le_succ ht))
  have he1 : μ₁ * s₂ + μ₂ * s₂ ≤ 2 * L1 * S2 := by
    nlinarith [Nat.mul_le_mul hμ₁ hs₂, Nat.mul_le_mul hμ₂ hs₂]
  have h_exp : Rep θ δ b₁ (2 * L1 * S2) ((2 * L1 * S2) * d₁) (D * (D * h₁) ^ (2 * L1 * S2))
      (Complex.exp (ω 1 * η 0) ^ (μ₁ * s₂) * Complex.exp (ω 1 * η 1) ^ (μ₂ * s₂)) :=
    rep_pair_prod hD hbd₁ hbh₁ hr10 hr11 he1
  have h_half1 := h_sum.mul h_exp
  rw [show (L0 + T) * d₁ + (2 * L1 * S2) * d₁ = (L0 + T + 2 * L1 * S2) * d₁ by ring] at h_half1
  have h_comb := rep_combine_denom h_half0 h_half1
  rw [zero_add] at h_comb
  have hval : (Complex.exp (ω 0 * η 0) ^ (μ₁ * s₁) * Complex.exp (ω 0 * η 1) ^ (μ₂ * s₁)) *
      ((∑ j ∈ Finset.range (t + 1), (((t.choose j * l.descFactorial j : ℕ) : ℂ) *
          (gridPtBW ω s₁ s₂ ^ (l - j) * freqBW η (μ₁, μ₂) ^ (t - j)))) *
        (Complex.exp (ω 1 * η 0) ^ (μ₁ * s₂) * Complex.exp (ω 1 * η 1) ^ (μ₂ * s₂))) =
      iteratedDeriv t (fun w : ℂ => w ^ l * Complex.exp (freqBW η (μ₁, μ₂) * w))
        (gridPtBW ω s₁ s₂) := by
    have hexp : Complex.exp (freqBW η (μ₁, μ₂) * gridPtBW ω s₁ s₂) =
        (Complex.exp (ω 0 * η 0) ^ (μ₁ * s₁) * Complex.exp (ω 0 * η 1) ^ (μ₂ * s₁)) *
        (Complex.exp (ω 1 * η 0) ^ (μ₁ * s₂) * Complex.exp (ω 1 * η 1) ^ (μ₂ * s₂)) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
        ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; unfold freqBW gridPtBW; push_cast; ring
    rw [iteratedDeriv_pow_mul_exp, hexp, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; ring
  rw [hval] at h_comb
  refine h_comb.mono le_rfl (le_of_eq ?_)
  dsimp [termLen, wordLenGen]; ring

/- ## Section 3: Auxiliary Function, Siegel Step, Tijdeman Estimate, Schwarz-Cauchy Step -/

private noncomputable def auxCoeffGen (θ : ℂ) {L0 L1 : ℕ}
    (p : Fin (L0 + 1) × (Fin (L1 + 1) × Fin (L1 + 1)) → ℤ[X])
    (μ : Fin (L1 + 1) × Fin (L1 + 1)) : ℂ[X] :=
  ∑ l : Fin (L0 + 1), C (aeval θ (p (l, μ))) * X ^ (l : ℕ)

private noncomputable def auxFunGen (θ : ℂ) (η : Fin 2 → ℂ) {L0 L1 : ℕ}
    (p : Fin (L0 + 1) × (Fin (L1 + 1) × Fin (L1 + 1)) → ℤ[X]) (z : ℂ) : ℂ :=
  ∑ μ : Fin (L1 + 1) × Fin (L1 + 1),
    (auxCoeffGen θ p μ).eval z * Complex.exp (freqBW η (μ.1, μ.2) * z)

private theorem differentiable_auxFunGen (θ : ℂ) (η : Fin 2 → ℂ) {L0 L1 : ℕ}
    (p : Fin (L0 + 1) × (Fin (L1 + 1) × Fin (L1 + 1)) → ℤ[X]) :
    Differentiable ℂ (auxFunGen θ η p) := by
  unfold auxFunGen; refine Differentiable.fun_sum fun μ _ => by fun_prop

private theorem natDegree_auxCoeffGen_le (θ : ℂ) {L0 L1 : ℕ}
    (p : Fin (L0 + 1) × (Fin (L1 + 1) × Fin (L1 + 1)) → ℤ[X])
    (μ : Fin (L1 + 1) × Fin (L1 + 1)) : (auxCoeffGen θ p μ).natDegree ≤ L0 :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp l.isLt)

private theorem coeff_auxCoeffGen (θ : ℂ) {L0 L1 : ℕ}
    (p : Fin (L0 + 1) × (Fin (L1 + 1) × Fin (L1 + 1)) → ℤ[X])
    (μ : Fin (L1 + 1) × Fin (L1 + 1)) (l : Fin (L0 + 1)) :
    (auxCoeffGen θ p μ).coeff (l : ℕ) = aeval θ (p (l, μ)) := by
  simp only [auxCoeffGen, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single l]
  · simp
  · intro l' _ hl'; simp [show ¬ ((l : ℕ) = (l' : ℕ)) from fun h => hl' (Fin.ext h.symm)]
  · intro hl; exact absurd (Finset.mem_univ l) hl

private theorem iteratedDeriv_finset_sum_entire {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, Differentiable ℂ (f i)) :
    ∀ t (z : ℂ), iteratedDeriv t (fun w => ∑ i ∈ s, f i w) z = ∑ i ∈ s, iteratedDeriv t (f i) z := by
  classical
  intro t; induction t with
  | zero => intro z; simp
  | succ t ih =>
    intro z
    rw [iteratedDeriv_succ, show iteratedDeriv t (fun w => ∑ i ∈ s, f i w) =
      fun w => ∑ i ∈ s, iteratedDeriv t (f i) w from funext ih]
    rw [deriv_fun_sum fun i hi =>
      PiTower.TijdemanZeroEstimate.differentiable_iteratedDeriv_of_differentiable (hf i hi) t z]
    exact Finset.sum_congr rfl fun i _ => (congrFun (iteratedDeriv_succ (n := t) (f := f i)) z).symm

private theorem iteratedDeriv_const_mul_entire (c : ℂ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    ∀ t (z : ℂ), iteratedDeriv t (fun w => c * f w) z = c * iteratedDeriv t f z := by
  intro t; induction t with
  | zero => intro z; simp
  | succ t ih =>
    intro z
    rw [iteratedDeriv_succ, show iteratedDeriv t (fun w => c * f w) = fun w => c * iteratedDeriv t f w
      from funext ih]
    rw [deriv_const_mul c (PiTower.TijdemanZeroEstimate.differentiable_iteratedDeriv_of_differentiable hf t z),
      ← iteratedDeriv_succ]

private theorem iteratedDeriv_auxFunGen (θ : ℂ) (η : Fin 2 → ℂ) {L0 L1 : ℕ}
    (p : Fin (L0 + 1) × (Fin (L1 + 1) × Fin (L1 + 1)) → ℤ[X]) (t : ℕ) (z : ℂ) :
    iteratedDeriv t (auxFunGen θ η p) z =
      ∑ lam : Fin (L0 + 1) × (Fin (L1 + 1) × Fin (L1 + 1)),
        aeval θ (p lam) *
          iteratedDeriv t (fun w : ℂ => w ^ (lam.1 : ℕ) * Complex.exp (freqBW η (lam.2.1, lam.2.2) * w)) z := by
  have hterm_eq : auxFunGen θ η p = fun w =>
      ∑ lam : Fin (L0 + 1) × (Fin (L1 + 1) × Fin (L1 + 1)),
        aeval θ (p lam) * (w ^ (lam.1 : ℕ) * Complex.exp (freqBW η (lam.2.1, lam.2.2) * w)) := by
    funext w
    unfold auxFunGen auxCoeffGen
    conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [hterm_eq, iteratedDeriv_finset_sum_entire Finset.univ
    (fun lam w => aeval θ (p lam) * (w ^ (lam.1 : ℕ) * Complex.exp (freqBW η (lam.2.1, lam.2.2) * w)))
    (fun lam _ => by fun_prop)]
  exact Finset.sum_congr rfl fun lam _ =>
    iteratedDeriv_const_mul_entire (aeval θ (p lam)) (by fun_prop) t z

private theorem pair_linComb_inj {v : Fin 2 → ℂ} (hv : LinearIndependent ℚ v) {a b a' b' : ℕ}
    (h : (a : ℂ) * v 0 + (b : ℂ) * v 1 = (a' : ℂ) * v 0 + (b' : ℂ) * v 1) : a = a' ∧ b = b' := by
  rw [Fintype.linearIndependent_iff] at hv
  have hc := hv ![(a : ℚ) - (a' : ℚ), (b : ℚ) - (b' : ℚ)] (by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Rat.smul_def]
    push_cast; linear_combination h)
  have h0 := hc 0; have h1 := hc 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact ⟨by exact_mod_cast sub_eq_zero.mp h0, by exact_mod_cast sub_eq_zero.mp h1⟩

private theorem freqBW_injective {η : Fin 2 → ℂ} (hη : LinearIndependent ℚ η) {L1 : ℕ} :
    Function.Injective (fun μ : Fin (L1 + 1) × Fin (L1 + 1) => freqBW η (μ.1, μ.2)) := fun _ _ h =>
  let ⟨h1, h2⟩ := pair_linComb_inj hη h; Prod.ext (Fin.ext h1) (Fin.ext h2)

private theorem gridPtBW_injective {ω : Fin 2 → ℂ} (hω : LinearIndependent ℚ ω) {S1 S2 : ℕ} :
    Function.Injective (fun s : Fin S1 × Fin S2 => gridPtBW ω s.1 s.2) := fun _ _ h =>
  let ⟨h1, h2⟩ := pair_linComb_inj hω h; Prod.ext (Fin.ext h1) (Fin.ext h2)

private theorem norm_freqBW_le {η : Fin 2 → ℂ} {Wη L1 : ℕ} (hWη : ‖η 0‖ + ‖η 1‖ ≤ (Wη : ℝ))
    (μ : Fin (L1 + 1) × Fin (L1 + 1)) :
    ‖freqBW η (μ.1, μ.2)‖ ≤ (L1 : ℝ) * (Wη : ℝ) := by
  unfold freqBW
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  have h1 : ((μ.1 : ℕ) : ℝ) ≤ L1 := by exact_mod_cast Nat.lt_succ_iff.mp μ.1.isLt
  have h2 : ((μ.2 : ℕ) : ℝ) ≤ L1 := by exact_mod_cast Nat.lt_succ_iff.mp μ.2.isLt
  nlinarith [norm_nonneg (η 0), norm_nonneg (η 1)]

private theorem norm_gridPtBW_le {ω : Fin 2 → ℂ} {Wω s₁ s₂ S1 S2 : ℕ}
    (hWω : ‖ω 0‖ + ‖ω 1‖ ≤ (Wω : ℝ)) (hs₁ : s₁ ≤ S1) (hs₂ : s₂ ≤ S2) :
    ‖gridPtBW ω s₁ s₂‖ ≤ ((S1 + S2 : ℕ) : ℝ) * (Wω : ℝ) := by
  unfold gridPtBW
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  have h1 : (s₁ : ℝ) ≤ S1 := by exact_mod_cast hs₁
  have h2 : (s₂ : ℝ) ≤ S2 := by exact_mod_cast hs₂
  push_cast
  nlinarith [norm_nonneg (ω 0), norm_nonneg (ω 1)]

private theorem norm_auxFunGen_le {θ : ℂ} {η : Fin 2 → ℂ} {Wη L0 L1 : ℕ}
    (hWη : ‖η 0‖ + ‖η 1‖ ≤ (Wη : ℝ))
    {p : Fin (L0 + 1) × (Fin (L1 + 1) × Fin (L1 + 1)) → ℤ[X]} {Pmax : ℝ}
    (hp : ∀ lam, ‖aeval θ (p lam)‖ ≤ Pmax) {Rm : ℝ} (hRm : 1 ≤ Rm)
    {z : ℂ} (hz : ‖z‖ ≤ Rm) :
    ‖auxFunGen θ η p z‖ ≤
      (((L0 + 1) * (L1 + 1) ^ 2 : ℕ) : ℝ) * Pmax * Rm ^ L0 * Real.exp ((L1 : ℝ) * (Wη : ℝ) * Rm) := by
  have hRm0 : 0 ≤ Rm := zero_le_one.trans hRm
  have hPmax0 : 0 ≤ Pmax := (norm_nonneg _).trans (hp ⟨0, 0, 0⟩)
  unfold auxFunGen; refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ μ : Fin (L1 + 1) × Fin (L1 + 1),
      ‖(auxCoeffGen θ p μ).eval z * Complex.exp (freqBW η (μ.1, μ.2) * z)‖ ≤
        ((L0 + 1 : ℕ) : ℝ) * Pmax * Rm ^ L0 * Real.exp ((L1 : ℝ) * (Wη : ℝ) * Rm) := fun μ => by
    rw [norm_mul]
    have hcoeff : ‖(auxCoeffGen θ p μ).eval z‖ ≤ ((L0 + 1 : ℕ) : ℝ) * Pmax * Rm ^ L0 := by
      simp only [auxCoeffGen, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ l : Fin (L0 + 1), ‖aeval θ (p (l, μ)) * z ^ (l : ℕ)‖
          ≤ ∑ _l : Fin (L0 + 1), Pmax * Rm ^ L0 := Finset.sum_le_sum fun l _ => by
              rw [norm_mul, norm_pow]
              exact mul_le_mul (hp (l, μ)) ((pow_le_pow_left₀ (norm_nonneg _) hz _).trans
                (pow_le_pow_right₀ hRm (Nat.lt_succ_iff.mp l.isLt))) (by positivity) hPmax0
        _ = ((L0 + 1 : ℕ) : ℝ) * Pmax * Rm ^ L0 := by simp [mul_assoc]
    have hexp : ‖Complex.exp (freqBW η (μ.1, μ.2) * z)‖ ≤ Real.exp ((L1 : ℝ) * (Wη : ℝ) * Rm) :=
      (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr <| by
        rw [norm_mul]; exact mul_le_mul (norm_freqBW_le hWη μ) hz (norm_nonneg _) (by positivity))
    exact mul_le_mul hcoeff hexp (norm_nonneg _) (by positivity)
  calc ∑ μ : Fin (L1 + 1) × Fin (L1 + 1), _
      ≤ ∑ _μ : Fin (L1 + 1) × Fin (L1 + 1), ((L0 + 1 : ℕ) : ℝ) * Pmax * Rm ^ L0 * Real.exp ((L1 : ℝ) * (Wη : ℝ) * Rm) :=
        Finset.sum_le_sum fun μ _ => hterm μ
    _ = (((L0 + 1) * (L1 + 1) ^ 2 : ℕ) : ℝ) * Pmax * Rm ^ L0 * Real.exp ((L1 : ℝ) * (Wη : ℝ) * Rm) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

private theorem siegel_step_gen {θ : ℂ} {ω η : Fin 2 → ℂ} {D : ℕ} {δ : Fin D → ℂ} {b : ℤ[X]}
    {L0 L1 S1 S2 T0 E d B : ℕ}
    (hw : ∀ (t : Fin T0) (s : Fin S1 × Fin S2)
        (lam : Fin (L0 + 1) × (Fin (L1 + 1) × Fin (L1 + 1))),
      Rep θ δ b E d B (iteratedDeriv (t : ℕ)
        (fun w : ℂ => w ^ (lam.1 : ℕ) * Complex.exp (freqBW η (lam.2.1, lam.2.2) * w))
        (gridPtBW ω s.1 s.2)))
    (hS1 : 1 ≤ S1) (hS2 : 1 ≤ S2) (hT0 : 1 ≤ T0) (hD : 1 ≤ D) (hB : 1 ≤ B)
    (hcount : 2 * (S1 * S2 * T0 * D ^ 2 * (2 * d + 1)) ≤ (L0 + 1) * (L1 + 1) ^ 2 * (d + 1)) :
    ∃ p : Fin (L0 + 1) × (Fin (L1 + 1) × Fin (L1 + 1)) → ℤ[X],
      (∃ lam, p lam ≠ 0) ∧ (∀ lam, (p lam).natDegree ≤ d) ∧
      (∀ lam, polyLen (p lam) ≤ (d + 1) * ((L0 + 1) * (L1 + 1) ^ 2 * (d + 1) * B)) ∧
      ∀ (t : Fin T0) (s : Fin S1 × Fin S2) (j : Fin D),
        (aeval θ b) ^ E * iteratedDeriv (t : ℕ) (auxFunGen θ η p) (gridPtBW ω s.1 s.2) * δ j = 0 := by
  classical
  choose Q hQd hQl hQ using hw
  let ιIdx := (Fin T0 × (Fin S1 × Fin S2)) × Fin D × Fin D × Fin (2 * d + 1)
  let κIdx := (Fin (L0 + 1) × (Fin (L1 + 1) × Fin (L1 + 1))) × Fin (d + 1)
  let A : ιIdx → κIdx → ℤ := fun r c =>
    if (c.2 : ℕ) ≤ (r.2.2.2 : ℕ) then (Q r.1.1 r.1.2 c.1 r.2.1 r.2.2.1).coeff ((r.2.2.2 : ℕ) - (c.2 : ℕ)) else 0
  have hcardι : Fintype.card ιIdx = S1 * S2 * T0 * D ^ 2 * (2 * d + 1) := by
    simp [ιIdx, Fintype.card_fin]; ring
  have hcardκ : Fintype.card κIdx = (L0 + 1) * (L1 + 1) ^ 2 * (d + 1) := by
    simp [κIdx, Fintype.card_fin]; ring
  have hA : ∀ r c, |A r c| ≤ (B : ℤ) := fun r c => by
    simp only [A]; split_ifs
    · rw [Int.abs_eq_natAbs]; exact_mod_cast (natAbs_coeff_le_polyLen _ _).trans (hQl r.1.1 r.1.2 c.1 r.2.1 r.2.2.1)
    · simp
  have hK1 : 1 ≤ Fintype.card κIdx * B := by rw [hcardκ]; exact Nat.mul_pos (by positivity) hB
  have hM0 : Fintype.card ιIdx ≠ 0 := by rw [hcardι]; exact ne_of_gt (by positivity)
  have hMN2 : 2 * Fintype.card ιIdx ≤ Fintype.card κIdx := by rw [hcardι, hcardκ]; exact hcount
  have hcard : (Fintype.card κIdx * B * (Fintype.card κIdx * B) + 1) ^ Fintype.card ιIdx <
      (Fintype.card κIdx * B + 1) ^ Fintype.card κIdx :=
    PiTower.SiegelAndSubharmonicBounds.siegel_height_criterion hK1 (by omega)
      ((Nat.pow_lt_pow_left (Nat.lt_succ_self _) hM0).trans_le (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))
  obtain ⟨c, ⟨c0, hc0⟩, hcH, hcz⟩ := PiTower.SiegelAndSubharmonicBounds.siegel_pigeonhole_int A B _ hA hcard
  rw [hcardκ] at hcH
  let p : Fin (L0 + 1) × (Fin (L1 + 1) × Fin (L1 + 1)) → ℤ[X] :=
    fun lam => ∑ k : Fin (d + 1), C (c (lam, k)) * X ^ (k : ℕ)
  have hpcoeff : ∀ lam (k : Fin (d + 1)), (p lam).coeff (k : ℕ) = c (lam, k) := fun lam k => by
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single k (fun _ _ hk' => by simp [show ¬ ((k : ℕ) = (_ : ℕ)) from fun h => hk' (Fin.ext h.symm)])
      (fun hk => absurd (Finset.mem_univ k) hk)]
    simp
  refine ⟨p, ⟨c0.1, fun h0 => ?_⟩, fun lam => ?_, fun lam => ?_, fun t s j => ?_⟩
  · have h1 := hpcoeff c0.1 c0.2; rw [h0, Polynomial.coeff_zero] at h1; exact hc0 h1.symm
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp k.isLt)
  · refine (polyLen_sum_le _ _).trans ?_
    calc ∑ k : Fin (d + 1), polyLen (C (c (lam, k)) * X ^ (k : ℕ))
        ≤ ∑ _k : Fin (d + 1), (L0 + 1) * (L1 + 1) ^ 2 * (d + 1) * B := Finset.sum_le_sum fun k _ => by
            rw [polyLen_C_mul_X_pow]; exact Int.ofNat_le.mp (by simpa [Int.natCast_natAbs] using hcH (lam, k))
      _ = (d + 1) * ((L0 + 1) * (L1 + 1) ^ 2 * (d + 1) * B) := by simp
  · have hpoly : ∀ i : Fin D, ∑ lam, p lam * Q t s lam i j = 0 := fun i => by
      ext n; rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero]
      simp_rw [show ∀ lam, (p lam * Q t s lam i j).coeff n = ∑ k : Fin (d + 1), c (lam, k) *
          (if (k : ℕ) ≤ n then (Q t s lam i j).coeff (n - (k : ℕ)) else 0) from fun lam => by
        simp only [p, Finset.sum_mul, Polynomial.finsetSum_coeff, mul_assoc,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']]
      by_cases hn : n < 2 * d + 1
      · have h1 := hcz ((t, s), i, j, ⟨n, hn⟩); rw [Fintype.sum_prod_type] at h1
        exact Eq.trans (Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun k _ => mul_comm _ _) h1
      · refine Finset.sum_eq_zero fun lam _ => Finset.sum_eq_zero fun k _ => ?_
        have hk : (k : ℕ) ≤ d := Nat.lt_succ_iff.mp k.isLt
        have hdeg : (Q t s lam i j).natDegree < n - (k : ℕ) := lt_of_le_of_lt (hQd t s lam i j) (by omega)
        simp only [show (k : ℕ) ≤ n by omega, ↓reduceIte, Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
    rw [iteratedDeriv_auxFunGen]
    calc (aeval θ b) ^ E * (∑ lam, aeval θ (p lam) * iteratedDeriv (t : ℕ)
            (fun w : ℂ => w ^ (lam.1 : ℕ) * Complex.exp (freqBW η (lam.2.1, lam.2.2) * w)) (gridPtBW ω s.1 s.2)) * δ j
        = ∑ lam, aeval θ (p lam) * ((aeval θ b) ^ E * iteratedDeriv (t : ℕ)
            (fun w : ℂ => w ^ (lam.1 : ℕ) * Complex.exp (freqBW η (lam.2.1, lam.2.2) * w)) (gridPtBW ω s.1 s.2) * δ j) := by
          rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ lam, aeval θ (p lam) * ∑ i, aeval θ (Q t s lam i j) * δ i :=
          Finset.sum_congr rfl fun lam _ => by rw [hQ t s lam j]
      _ = ∑ i, aeval θ (∑ lam, p lam * Q t s lam i j) * δ i := by
          simp_rw [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by simp [hpoly]

private theorem exists_deriv_grid_ne_zero_gen {θ : ℂ} (hθ : Transcendental ℚ θ)
    {ω η : Fin 2 → ℂ} (hω : LinearIndependent ℚ ω) (hη : LinearIndependent ℚ η)
    {Wω Wη L0 L1 S1 S2 T1 : ℕ}
    (hWω : ‖ω 0‖ + ‖ω 1‖ ≤ (Wω : ℝ)) (hWη : ‖η 0‖ + ‖η 1‖ ≤ (Wη : ℝ))
    {p : Fin (L0 + 1) × (Fin (L1 + 1) × Fin (L1 + 1)) → ℤ[X]} (hp : ∃ lam, p lam ≠ 0)
    (htij : (5 / 2 : ℝ) * (((L1 + 1) ^ 2 * (L0 + 1) : ℕ) : ℝ) +
        9 * (((S1 + S2 : ℕ) : ℝ) * (Wω : ℝ)) * ((L1 : ℝ) * (Wη : ℝ)) < ((S1 * S2 * T1 : ℕ) : ℝ)) :
    ∃ (t : Fin T1) (s : Fin S1 × Fin S2),
      iteratedDeriv (t : ℕ) (auxFunGen θ η p) (gridPtBW ω s.1 s.2) ≠ 0 := by
  classical
  by_contra hall; push Not at hall
  have hne : ∃ z : ℂ, (∑ μ : Fin (L1 + 1) × Fin (L1 + 1),
      (auxCoeffGen θ p μ).eval z * Complex.exp (freqBW η (μ.1, μ.2) * z)) ≠ 0 := by
    by_contra hz; push Not at hz; obtain ⟨lam, hlam⟩ := hp
    have hzero := PiTower.TijdemanZeroEstimate.expPoly_eq_zero_forall_imp Finset.univ
      (auxCoeffGen θ p) (fun μ => freqBW η (μ.1, μ.2))
      (fun _ _ _ _ hEq => freqBW_injective hη hEq) hz lam.2 (Finset.mem_univ _)
    have hc := coeff_auxCoeffGen θ p lam.2 lam.1
    rw [hzero, Polynomial.coeff_zero] at hc; exact aeval_ne_zero_of_transcendental hθ hlam hc.symm
  let Z : Finset ℂ := Finset.univ.image (fun s : Fin S1 × Fin S2 => gridPtBW ω s.1 s.2)
  have hZcard : Z.card = S1 * S2 := by
    rw [Finset.card_image_of_injective _ (gridPtBW_injective hω), Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  have hr_nn : (0 : ℝ) ≤ ((S1 + S2 : ℕ) : ℝ) * (Wω : ℝ) := by positivity
  have hΩ_nn : (0 : ℝ) ≤ (L1 : ℝ) * (Wη : ℝ) := by positivity
  have hbound := PiTower.TijdemanZeroEstimate.tijdeman_fintype_mult_zero_count_bound
    (auxCoeffGen θ p) (fun μ => freqBW η (μ.1, μ.2))
    (fun _ => L0) (fun μ => natDegree_auxCoeffGen_le θ p μ) hne
    hr_nn (fun μ => norm_freqBW_le hWη μ) Z (fun _ => T1)
    (fun c hc => by obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hc; exact norm_gridPtBW_le hWω s.1.isLt.le s.2.isLt.le)
    (fun c hc j hj => by obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hc; exact hall ⟨j, hj⟩ s)
  have hrat := PiTower.TijdemanZeroEstimate.rat_bound_of_log_bound hr_nn hΩ_nn hbound
  rw [Finset.sum_const, smul_eq_mul, hZcard,
    show (∑ _μ : Fin (L1 + 1) × Fin (L1 + 1), (L0 + 1)) = (L1 + 1) ^ 2 * (L0 + 1) by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]; ring] at hrat
  push_cast at hrat htij; linarith

private theorem schwarz_cauchy_bound_gen {θ : ℂ} {ω η : Fin 2 → ℂ}
    (hω : LinearIndependent ℚ ω) {Wω L0 L1 S1 S2 T0 T1 m : ℕ}
    (hWω : ‖ω 0‖ + ‖ω 1‖ ≤ (Wω : ℝ))
    {p : Fin (L0 + 1) × (Fin (L1 + 1) × Fin (L1 + 1)) → ℤ[X]}
    (hzero : ∀ (t : Fin T0) (s : Fin S1 × Fin S2),
      iteratedDeriv (t : ℕ) (auxFunGen θ η p) (gridPtBW ω s.1 s.2) = 0)
    {Bc : ℝ} (hBc : 0 ≤ Bc)
    (hcirc : ∀ w : ℂ, ‖w‖ = ((2 * m + 3) * ((S1 + S2) * Wω + 1) : ℕ) → ‖auxFunGen θ η p w‖ ≤ Bc)
    (t : Fin T1) (s : Fin S1 × Fin S2) :
    ‖iteratedDeriv (t : ℕ) (auxFunGen θ η p) (gridPtBW ω s.1 s.2)‖ *
        ((m : ℝ) + 1) ^ (S1 * S2 * T0) ≤ (T1.factorial : ℝ) * Bc := by
  classical
  let rRad : ℝ := (((S1 + S2) * Wω + 1 : ℕ) : ℝ); let R : ℝ := ((2 * m + 3) * ((S1 + S2) * Wω + 1) : ℕ)
  have hrpos : 0 < rRad := by dsimp [rRad]; positivity
  have hRm : rRad < R := by
    rw [show R = (2 * (m : ℝ) + 3) * rRad by dsimp [R, rRad]; push_cast; ring]
    exact lt_mul_of_one_lt_left hrpos (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  let Z : Finset ℂ := Finset.univ.image (fun s' : Fin S1 × Fin S2 => gridPtBW ω s'.1 s'.2)
  have hZcard : Z.card = S1 * S2 := by
    rw [Finset.card_image_of_injective _ (gridPtBW_injective hω), Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  have hsphere : ∀ w ∈ Metric.sphere (gridPtBW ω s.1 s.2) 1,
      ‖auxFunGen θ η p w‖ ≤ Bc * (1 / ((m : ℝ) + 1)) ^ (S1 * S2 * T0) := fun w hw => by
    have hdist : ‖w - gridPtBW ω s.1 s.2‖ = 1 := by simpa [Metric.mem_sphere, Complex.dist_eq] using hw
    have hw_norm : ‖w‖ ≤ rRad := by
      have htri := norm_add_le (w - gridPtBW ω s.1 s.2) (gridPtBW ω s.1 s.2); rw [sub_add_cancel] at htri
      have hs_le := norm_gridPtBW_le hWω s.1.isLt.le s.2.isLt.le; dsimp [rRad]; push_cast at hs_le ⊢; linarith
    have hsch := PiTower.TijdemanZeroEstimate.schwarz_interpolation_bound_mult
      (differentiable_auxFunGen θ η p) Z (fun _ => T0)
      (fun c hc j hj => by obtain ⟨s', _, rfl⟩ := Finset.mem_image.mp hc; exact hzero ⟨j, hj⟩ s')
      hrpos.le hRm hBc (fun c hc => by
        obtain ⟨s', _, rfl⟩ := Finset.mem_image.mp hc
        have hs' := norm_gridPtBW_le hWω s'.1.isLt.le s'.2.isLt.le; dsimp [rRad]; push_cast at hs' ⊢; linarith)
      hw_norm hcirc
    have hratio : (2 * rRad) / (R - rRad) = 1 / ((m : ℝ) + 1) := by
      have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      rw [show R - rRad = 2 * ((m : ℝ) + 1) * rRad by dsimp [R, rRad]; push_cast; ring]
      field_simp [hrpos.ne', hmpos.ne']
    rwa [hratio, Finset.sum_const, smul_eq_mul, hZcard] at hsch
  have hcauchy : ‖iteratedDeriv (t : ℕ) (auxFunGen θ η p) (gridPtBW ω s.1 s.2)‖ ≤
      ((t : ℕ).factorial : ℝ) * (Bc * (1 / ((m : ℝ) + 1)) ^ (S1 * S2 * T0)) := by
    simpa using Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (t : ℕ) one_pos
      (differentiable_auxFunGen θ η p).differentiableOn.diffContOnCl hsphere
  have htfac : ((t : ℕ).factorial : ℝ) ≤ (T1.factorial : ℝ) := by exact_mod_cast Nat.factorial_le t.isLt.le
  have h1 : ‖iteratedDeriv (t : ℕ) (auxFunGen θ η p) (gridPtBW ω s.1 s.2)‖ ≤
      (T1.factorial : ℝ) * Bc * (1 / ((m : ℝ) + 1)) ^ (S1 * S2 * T0) := by
    have hnn : 0 ≤ Bc * (1 / ((m : ℝ) + 1)) ^ (S1 * S2 * T0) := by positivity
    exact hcauchy.trans (by nlinarith)
  calc _ ≤ ((T1.factorial : ℝ) * Bc * (1 / ((m : ℝ) + 1)) ^ (S1 * S2 * T0)) * ((m : ℝ) + 1) ^ (S1 * S2 * T0) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (T1.factorial : ℝ) * Bc := by
        rw [mul_assoc, ← mul_pow, show (1 / ((m : ℝ) + 1)) * ((m : ℝ) + 1) = 1 by field_simp, one_pow, mul_one]

private def finalNatGen (D b₀ h₀ h₁ d₁ Θn Wω Wη ρn L0 L1 S1 S2 T0 T1 m : ℕ) : ℕ :=
  let E0 := 2 * L1 * S1
  let E10 := L0 + T0 + 2 * L1 * S2
  let E11 := L0 + T1 + 2 * L1 * S2
  let deg0 := E10 * d₁
  let deg1 := E11 * d₁
  let Lp := (deg0 + 1) * ((L0 + 1) * (L1 + 1) ^ 2 * (deg0 + 1) * wordLenGen D h₀ h₁ L0 L1 S1 S2 T0)
  let Hξ := (L0 + 1) * (L1 + 1) ^ 2 * (Lp * wordLenGen D h₀ h₁ L0 L1 S1 S2 T1)
  let Rnat := (2 * m + 3) * ((S1 + S2) * Wω + 1)
  (b₀ ^ E0 * (h₁ * Θn ^ d₁) ^ E11) *
    (T1.factorial * ((L0 + 1) * (L1 + 1) ^ 2 * (Lp * Θn ^ deg0) *
      Rnat ^ L0 * 3 ^ (L1 * Wη * Rnat))) *
    (D.factorial * Hξ ^ D * Θn ^ (D * (deg0 + deg1)) * ρn)

private theorem core_step_gen {θ : ℂ} (hθ : Transcendental ℚ θ)
    {ω η : Fin 2 → ℂ} (hω : LinearIndependent ℚ ω) (hη : LinearIndependent ℚ η)
    {D b₀ h₀ : ℕ} {δ : Fin D → ℂ} {b₁ : ℤ[X]} {d₁ h₁ : ℕ}
    (hD : 1 ≤ D) (hb₀ : 1 ≤ b₀) (hb₀h : b₀ ≤ h₀) (hb₁ : b₁ ≠ 0)
    (hbd₁ : b₁.natDegree ≤ d₁) (hh₁ : 1 ≤ h₁) (hbh₁ : polyLen b₁ ≤ h₁)
    (hδ : ∀ q : Fin D → ℤ[X], ∑ i, aeval θ (q i) * δ i = 0 → ∀ i, q i = 0)
    (k0 : Fin D) {ρn : ℕ} (hρ : ∑ j, ‖δ j‖ ≤ (ρn : ℝ) * ‖δ k0‖)
    {Θn Wω Wη : ℕ} (hΘ1 : 1 ≤ Θn) (hΘ : ‖θ‖ ≤ (Θn : ℝ))
    (hWω : ‖ω 0‖ + ‖ω 1‖ ≤ (Wω : ℝ)) (hWη : ‖η 0‖ + ‖η 1‖ ≤ (Wη : ℝ))
    (hr00 : Rep θ δ (C (b₀ : ℤ)) 1 0 h₀ (Complex.exp (ω 0 * η 0)))
    (hr01 : Rep θ δ (C (b₀ : ℤ)) 1 0 h₀ (Complex.exp (ω 0 * η 1)))
    (hrω0 : Rep θ δ b₁ 1 d₁ h₁ (ω 0)) (hrω1 : Rep θ δ b₁ 1 d₁ h₁ (ω 1))
    (hrη0 : Rep θ δ b₁ 1 d₁ h₁ (η 0)) (hrη1 : Rep θ δ b₁ 1 d₁ h₁ (η 1))
    (hr10 : Rep θ δ b₁ 1 d₁ h₁ (Complex.exp (ω 1 * η 0)))
    (hr11 : Rep θ δ b₁ 1 d₁ h₁ (Complex.exp (ω 1 * η 1)))
    {L0 L1 S1 S2 T0 T1 m : ℕ} (hL0 : 1 ≤ L0) (hL1 : 1 ≤ L1) (hS1 : 1 ≤ S1) (hS2 : 1 ≤ S2) (hT0 : 1 ≤ T0)
    (hcount : 2 * (S1 * S2 * T0 * D ^ 2 * (2 * ((L0 + T0 + 2 * L1 * S2) * d₁) + 1)) ≤
      (L0 + 1) * (L1 + 1) ^ 2 * ((L0 + T0 + 2 * L1 * S2) * d₁ + 1))
    (htij : (5 / 2 : ℝ) * (((L1 + 1) ^ 2 * (L0 + 1) : ℕ) : ℝ) +
      9 * (((S1 + S2 : ℕ) : ℝ) * (Wω : ℝ)) * ((L1 : ℝ) * (Wη : ℝ)) < ((S1 * S2 * T1 : ℕ) : ℝ)) :
    ∃ P : ℤ[X], P ≠ 0 ∧
      P.natDegree ≤ D * ((L0 + T0 + 2 * L1 * S2) * d₁ + (L0 + T1 + 2 * L1 * S2) * d₁) ∧
      polyLen P ≤ D.factorial * ((L0 + 1) * (L1 + 1) ^ 2 *
        (((L0 + T0 + 2 * L1 * S2) * d₁ + 1) * ((L0 + 1) * (L1 + 1) ^ 2 *
          ((L0 + T0 + 2 * L1 * S2) * d₁ + 1) * wordLenGen D h₀ h₁ L0 L1 S1 S2 T0) *
          wordLenGen D h₀ h₁ L0 L1 S1 S2 T1)) ^ D ∧
      ‖aeval θ P‖ * ((m : ℝ) + 1) ^ (S1 * S2 * T0) ≤
        (finalNatGen D b₀ h₀ h₁ d₁ Θn Wω Wη ρn L0 L1 S1 S2 T0 T1 m : ℝ) := by
  classical
  set E0 := 2 * L1 * S1; set E10 := L0 + T0 + 2 * L1 * S2; set E11 := L0 + T1 + 2 * L1 * S2
  set deg0 := E10 * d₁; set deg1 := E11 * d₁
  set Lp := (deg0 + 1) * ((L0 + 1) * (L1 + 1) ^ 2 * (deg0 + 1) * wordLenGen D h₀ h₁ L0 L1 S1 S2 T0)
  set Hξ := (L0 + 1) * (L1 + 1) ^ 2 * (Lp * wordLenGen D h₀ h₁ L0 L1 S1 S2 T1)
  set bComb0 : ℤ[X] := (C (b₀ : ℤ)) ^ E0 * b₁ ^ E10
  set bComb1 : ℤ[X] := (C (b₀ : ℤ)) ^ E0 * b₁ ^ E11
  have hb₀ne : (C (b₀ : ℤ) : ℤ[X]) ≠ 0 := Polynomial.C_ne_zero.mpr (Int.ofNat_ne_zero.mpr (by omega))
  have hbComb0_ne : bComb0 ≠ 0 := mul_ne_zero (pow_ne_zero _ hb₀ne) (pow_ne_zero _ hb₁)
  have hbComb1_ne : bComb1 ≠ 0 := mul_ne_zero (pow_ne_zero _ hb₀ne) (pow_ne_zero _ hb₁)
  have hbComb0_θ : aeval θ bComb0 ≠ 0 := aeval_ne_zero_of_transcendental hθ hbComb0_ne
  have hδk : δ k0 ≠ 0 := beta_ne_zero hδ k0
  have hh₀ : 1 ≤ h₀ := hb₀.trans hb₀h; have hS : 1 ≤ S1 + S2 := by omega
  have hB0 : 1 ≤ wordLenGen D h₀ h₁ L0 L1 S1 S2 T0 := Nat.succ_le_of_lt (by unfold wordLenGen; positivity)
  have hB1 : 1 ≤ wordLenGen D h₀ h₁ L0 L1 S1 S2 T1 := Nat.succ_le_of_lt (by unfold wordLenGen; positivity)
  have hw0 : ∀ (t : Fin T0) (s : Fin S1 × Fin S2) (lam : Fin (L0 + 1) × (Fin (L1 + 1) × Fin (L1 + 1))),
      Rep θ δ bComb0 1 deg0 (wordLenGen D h₀ h₁ L0 L1 S1 S2 T0) (iteratedDeriv (t : ℕ)
        (fun w : ℂ => w ^ (lam.1 : ℕ) * Complex.exp (freqBW η (lam.2.1, lam.2.2) * w)) (gridPtBW ω s.1 s.2)) :=
    fun t s lam => rep_deriv_monomial_gen hD hb₀h hbd₁ hbh₁ hh₁ hr00 hr01 hrω0 hrω1 hrη0 hrη1 hr10 hr11
      hL0 hL1 hS t.isLt.le (Nat.lt_succ_iff.mp lam.1.isLt) (Nat.lt_succ_iff.mp lam.2.1.isLt)
      (Nat.lt_succ_iff.mp lam.2.2.isLt) s.1.isLt.le s.2.isLt.le
  obtain ⟨p, hpne, hpdeg, hplen, hpzero⟩ := siegel_step_gen hw0 hS1 hS2 hT0 hD hB0 hcount
  have hzero : ∀ (t : Fin T0) (s : Fin S1 × Fin S2),
      iteratedDeriv (t : ℕ) (auxFunGen θ η p) (gridPtBW ω s.1 s.2) = 0 := fun t s =>
    (mul_eq_zero.mp ((mul_eq_zero.mp (hpzero t s k0)).resolve_right hδk)).resolve_left (pow_ne_zero _ hbComb0_θ)
  obtain ⟨t₁, s₁, hs₁⟩ := exists_deriv_grid_ne_zero_gen hθ hω hη hWω hWη hpne htij
  have hΘ1' : (1 : ℝ) ≤ (Θn : ℝ) := by exact_mod_cast hΘ1
  have hpnorm : ∀ lam, ‖aeval θ (p lam)‖ ≤ (Lp : ℝ) * (Θn : ℝ) ^ deg0 := fun lam =>
    (norm_aeval_le_polyLen θ (p lam) hΘ1' hΘ (hpdeg lam)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hplen lam) (by positivity))
  set Rnat : ℕ := (2 * m + 3) * ((S1 + S2) * Wω + 1); set Rm : ℝ := (Rnat : ℝ)
  have hRm : 1 ≤ Rm := by have : 1 ≤ Rnat := Nat.mul_pos (by omega) (by omega); dsimp [Rm]; exact_mod_cast this
  set Bc : ℝ := (((L0 + 1) * (L1 + 1) ^ 2 : ℕ) : ℝ) * ((Lp : ℝ) * (Θn : ℝ) ^ deg0) *
    Rm ^ L0 * Real.exp ((L1 : ℝ) * (Wη : ℝ) * Rm)
  have hsch := schwarz_cauchy_bound_gen hω hWω hzero (by dsimp [Bc, Rm]; positivity)
    (fun w hw => norm_auxFunGen_le hWη hpnorm hRm (le_of_eq hw)) t₁ s₁
  set ξ : ℂ := iteratedDeriv (t₁ : ℕ) (auxFunGen θ η p) (gridPtBW ω s₁.1 s₁.2)
  have hξrep : Rep θ δ bComb1 1 (deg0 + deg1) Hξ ξ := by
    dsimp [ξ]; rw [iteratedDeriv_auxFunGen]
    have h1 := rep_sum (θ := θ) (β := δ) (b := bComb1)
      (Finset.univ : Finset (Fin (L0 + 1) × (Fin (L1 + 1) × Fin (L1 + 1))))
      (fun lam => aeval θ (p lam) * iteratedDeriv (t₁ : ℕ)
        (fun w : ℂ => w ^ (lam.1 : ℕ) * Complex.exp (freqBW η (lam.2.1, lam.2.2) * w)) (gridPtBW ω s₁.1 s₁.2))
      (T := 1) (d := deg0 + deg1) (h := Lp * wordLenGen D h₀ h₁ L0 L1 S1 S2 T1) (fun lam _ =>
        ((rep_deriv_monomial_gen hD hb₀h hbd₁ hbh₁ hh₁ hr00 hr01 hrω0 hrω1 hrη0 hrη1 hr10 hr11
          hL0 hL1 hS t₁.isLt.le (Nat.lt_succ_iff.mp lam.1.isLt) (Nat.lt_succ_iff.mp lam.2.1.isLt)
          (Nat.lt_succ_iff.mp lam.2.2.isLt) s₁.1.isLt.le s₁.2.isLt.le).poly_mul (p lam)).mono
          (Nat.add_le_add_right (hpdeg lam) _) (Nat.mul_le_mul_right _ (hplen lam)))
    rwa [show (Finset.univ : Finset (Fin (L0 + 1) × (Fin (L1 + 1) × Fin (L1 + 1)))).card =
      (L0 + 1) * (L1 + 1) ^ 2 by simp [Fintype.card_prod, Fintype.card_fin]; ring] at h1
  have hLp1 : 1 ≤ Lp := Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (by positivity) hB0))
  have hhF : 1 ≤ Hξ := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (Nat.mul_pos hLp1 hB1))
  obtain ⟨P, hPne, hPdeg, hPlen, hPnorm⟩ := norm_step hθ hbComb1_ne hδ hhF hs₁ hξrep hΘ1' hΘ k0
  refine ⟨P, hPne, hPdeg, hPlen, ?_⟩
  set C_norm : ℝ := (((D.factorial * Hξ ^ D : ℕ) : ℝ) * (Θn : ℝ) ^ (D * (deg0 + deg1)) * (ρn : ℝ))
  have h2 : ‖aeval θ P‖ ≤ ‖aeval θ bComb1‖ ^ 1 * ‖ξ‖ * C_norm :=
    le_of_mul_le_mul_right (hPnorm.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hρ (by positivity)) (by positivity)) (by dsimp [C_norm]; ring)))
      (norm_pos_iff.mpr hδk)
  have hbnorm : ‖aeval θ bComb1‖ ^ 1 ≤ ((b₀ ^ E0 * (h₁ * Θn ^ d₁) ^ E11 : ℕ) : ℝ) := by
    have hb₁norm : ‖aeval θ b₁‖ ≤ (h₁ : ℝ) * (Θn : ℝ) ^ d₁ :=
      (norm_aeval_le_polyLen θ b₁ hΘ1' hΘ hbd₁).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hbh₁) (by positivity))
    have hb0norm : ‖aeval θ (C (b₀ : ℤ))‖ = (b₀ : ℝ) := by simp
    have hmul : ‖aeval θ bComb1‖ ≤ (b₀ : ℝ) ^ E0 * ((h₁ : ℝ) * (Θn : ℝ) ^ d₁) ^ E11 := by
      dsimp [bComb1]; rw [map_mul, map_pow, map_pow, norm_mul, norm_pow, norm_pow, hb0norm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb₁norm E11) (by positivity)
    rw [pow_one]; refine hmul.trans_eq ?_; push_cast; ring
  have hexp3 : Real.exp ((L1 : ℝ) * (Wη : ℝ) * Rm) ≤ ((3 ^ (L1 * Wη * Rnat) : ℕ) : ℝ) := by
    have h3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    rw [show (L1 : ℝ) * (Wη : ℝ) * Rm = ((L1 * Wη * Rnat : ℕ) : ℝ) * 1 by dsimp [Rm]; push_cast; ring, Real.exp_nat_mul]
    push_cast; exact pow_le_pow_left₀ (Real.exp_pos 1).le h3 _
  have hBc_le : Bc ≤ (((((L0 + 1) * (L1 + 1) ^ 2 * (Lp * Θn ^ deg0) * Rnat ^ L0 * 3 ^ (L1 * Wη * Rnat)) : ℕ)) : ℝ) := by
    refine (mul_le_mul_of_nonneg_left hexp3 (by positivity)).trans_eq ?_; dsimp [Rm]; push_cast; ring
  calc ‖aeval θ P‖ * ((m : ℝ) + 1) ^ (S1 * S2 * T0)
      ≤ ‖aeval θ bComb1‖ ^ 1 * (‖ξ‖ * ((m : ℝ) + 1) ^ (S1 * S2 * T0)) * C_norm := by
        linarith only [mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ ((m : ℝ) + 1) ^ (S1 * S2 * T0))]
    _ ≤ ((b₀ ^ E0 * (h₁ * Θn ^ d₁) ^ E11 : ℕ) : ℝ) * ((T1.factorial : ℝ) * Bc) * C_norm :=
        mul_le_mul_of_nonneg_right (mul_le_mul hbnorm hsch (by positivity) (by positivity)) (by positivity)
    _ ≤ (finalNatGen D b₀ h₀ h₁ d₁ Θn Wω Wη ρn L0 L1 S1 S2 T0 T1 m : ℝ) := by
        have hstep : ((b₀ ^ E0 * (h₁ * Θn ^ d₁) ^ E11 : ℕ) : ℝ) * ((T1.factorial : ℝ) * Bc) * C_norm ≤
            ((b₀ ^ E0 * (h₁ * Θn ^ d₁) ^ E11 : ℕ) : ℝ) * ((T1.factorial : ℝ) *
              (((((L0 + 1) * (L1 + 1) ^ 2 * (Lp * Θn ^ deg0) * Rnat ^ L0 *
                3 ^ (L1 * Wη * Rnat)) : ℕ)) : ℝ)) * C_norm := by gcongr
        refine hstep.trans_eq ?_; dsimp only [finalNatGen, deg0, deg1, E0, E10, E11, Lp, Hξ, Rnat, C_norm]
        push_cast; ring

/- ## Section 4: Integer Schedule, `EBNm` Bookkeeping, and `core_seq_gen` -/

private theorem count_ok_gen (D c1 u deg0 : ℕ) :
    let c := c1 ^ 2; let l := 2 * D * c1; let m := l * u
    2 * (c * l * m * u * m ^ 2 * D ^ 2 * (2 * deg0 + 1)) ≤ (m ^ 2 + 1) * (l * m + 1) ^ 2 * (deg0 + 1) := by
  intro c l m
  have h1 : 2 * (c * l * m * u * m ^ 2 * D ^ 2 * (2 * deg0 + 1)) + 2 * (c * m ^ 4 * D ^ 2) =
      m ^ 2 * (l * m) ^ 2 * (deg0 + 1) := by dsimp [m, c, l]; ring
  exact (Nat.le.intro h1).trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_left (Nat.le_succ _) 2)))

private theorem tijdeman_ok_gen (D Wω Wη c1 u : ℕ) (hD : 1 ≤ D) (hc1 : 1 ≤ c1) (hu : 1 ≤ u) :
    let c := c1 ^ 2; let l := 2 * D * c1; let m := l * u; let M0 := 80 * D ^ 2 + 18 * Wω * Wη + 1
    (5 / 2 : ℝ) * (((l * m + 1) ^ 2 * (m ^ 2 + 1) : ℕ) : ℝ) +
        9 * (((c * l * m + u : ℕ) : ℝ) * (Wω : ℝ)) * (((l * m : ℕ) : ℝ) * (Wη : ℝ)) <
      (((c * l * m) * u * (M0 * m ^ 2) : ℕ) : ℝ) := by
  intro c l m M0
  have hl1 : 1 ≤ l := by dsimp [l]; nlinarith [Nat.mul_pos hD hc1]
  have hm1 : 1 ≤ m := Nat.mul_pos hl1 hu; have hc1' : 1 ≤ c := Nat.one_le_pow 2 c1 hc1
  have hL0 : m ^ 2 + 1 ≤ 2 * m ^ 2 := by nlinarith [Nat.one_le_pow 2 m hm1]
  have hL1 : (l * m + 1) ^ 2 ≤ 4 * l ^ 2 * m ^ 2 :=
    (Nat.pow_le_pow_left (by nlinarith [Nat.mul_pos hl1 hm1] : l * m + 1 ≤ 2 * (l * m)) 2).trans (le_of_eq (by ring))
  have hl2c : l ^ 2 = 4 * D ^ 2 * c := by dsimp [l, c]; ring
  have hl2m2 : l ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (by dsimp [m]; exact Nat.le_mul_of_pos_right l hu) 2
  have huS1 : u ≤ c * l * m := (Nat.le_mul_of_pos_left u hl1).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos hc1' hl1))
  have hnat : 5 * ((l * m + 1) ^ 2 * (m ^ 2 + 1)) + 18 * ((c * l * m + u) * Wω * (l * m * Wη)) <
      2 * (c * l * m * u * (M0 * m ^ 2)) := by
    have hA : 5 * ((l * m + 1) ^ 2 * (m ^ 2 + 1)) ≤ 160 * D ^ 2 * c * m ^ 4 :=
      calc _ ≤ 5 * (4 * l ^ 2 * m ^ 2 * (2 * m ^ 2)) := Nat.mul_le_mul_left 5 (Nat.mul_le_mul hL1 hL0)
        _ = 160 * D ^ 2 * c * m ^ 4 := by rw [hl2c]; ring
    have hB : 18 * ((c * l * m + u) * Wω * (l * m * Wη)) ≤ 36 * Wω * Wη * c * m ^ 4 :=
      calc _ ≤ 18 * (2 * (c * l * m) * Wω * (l * m * Wη)) :=
            Nat.mul_le_mul_left 18 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right Wω (by omega)))
        _ = 36 * Wω * Wη * c * (l ^ 2 * m ^ 2) := by ring
        _ ≤ 36 * Wω * Wη * c * (m ^ 2 * m ^ 2) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hl2m2)
        _ = 36 * Wω * Wη * c * m ^ 4 := by ring
    have hcm4 : 0 < c * m ^ 4 := by positivity
    calc _ ≤ (160 * D ^ 2 + 36 * Wω * Wη) * c * m ^ 4 := by linarith only [hA, hB]
      _ < (160 * D ^ 2 + 36 * Wω * Wη + 2) * c * m ^ 4 := by nlinarith
      _ = 2 * (c * l * m * u * (M0 * m ^ 2)) := by dsimp [M0, m]; ring
  have hreal : (5 : ℝ) * (((l * m + 1) ^ 2 * (m ^ 2 + 1) : ℕ) : ℝ) +
      18 * ((((c * l * m + u : ℕ) : ℝ) * (Wω : ℝ)) * (((l * m : ℕ) : ℝ) * (Wη : ℝ))) <
      2 * (((c * l * m) * u * (M0 * m ^ 2) : ℕ) : ℝ) := by exact_mod_cast hnat
  linarith

private theorem wordLenGen_sched_le (D h₀ h₁ c1 A_T : ℕ)
    (hD : 1 ≤ D) (hc1 : 1 ≤ c1) :
    let c := c1 ^ 2; let l := 2 * D * c1
    ∃ W : ℕ, ∀ u : ℕ, 1 ≤ u →
      let m := l * u
      wordLenGen D h₀ h₁ (m ^ 2) (l * m) (c * l * m) u (A_T * m ^ 2) ≤
        (m + 1) ^ ((A_T + 3) * m ^ 2) * W ^ (m ^ 2) := by
  intro c l
  let W : ℕ := (D ^ 5 + 1) * ((A_T + 1) * 4) * 2 ^ A_T * (h₁ + 1) ^ (A_T + 1) *
    (D * (c * l + 1) * h₁) * (2 * D * l * h₁) ^ A_T * (D * h₀) ^ (2 * c * l ^ 2) * (D * h₁) ^ 2
  refine ⟨W, fun u hu => ?_⟩; intro m
  have hl1 : 1 ≤ l := by dsimp [l]; exact Nat.mul_pos (Nat.mul_pos (by norm_num) hD) hc1
  have hm1 : 1 ≤ m := Nat.mul_pos hl1 hu; have hm2 : m ^ 2 ≠ 0 := by positivity
  have hD5 : D ^ 5 ≤ (D ^ 5 + 1) ^ (m ^ 2) := (Nat.le_succ _).trans (Nat.le_self_pow hm2 _)
  have hT_fac : A_T * m ^ 2 + 1 ≤ ((A_T + 1) * 4) ^ (m ^ 2) := by
    have hm_sq : m ^ 2 ≤ 4 ^ (m ^ 2) :=
      calc m ^ 2 ≤ (2 ^ m) ^ 2 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2
        _ = (2 ^ 2) ^ m := by rw [← pow_mul, mul_comm, pow_mul]
        _ ≤ 4 ^ (m ^ 2) := by norm_num; exact Nat.pow_le_pow_right (by norm_num) (Nat.le_self_pow (by norm_num) m)
    exact (by nlinarith [Nat.one_le_pow 2 m hm1] : A_T * m ^ 2 + 1 ≤ (A_T + 1) * m ^ 2).trans
      ((Nat.mul_le_mul (Nat.le_self_pow hm2 (A_T + 1)) hm_sq).trans (le_of_eq (mul_pow _ _ _).symm))
  have hm2_pow : (m ^ 2) ^ (m ^ 2) ≤ (m + 1) ^ (2 * m ^ 2) :=
    (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.le_succ m) 2) _).trans (le_of_eq (by rw [← pow_mul]))
  have hh_pow : h₁ ^ (m ^ 2 + A_T * m ^ 2) ≤ ((h₁ + 1) ^ (A_T + 1)) ^ (m ^ 2) := by
    rw [show m ^ 2 + A_T * m ^ 2 = (A_T + 1) * m ^ 2 by ring, ← pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_succ h₁) _
  have hS_pow : (D * (c * l * m + u) * h₁) ^ (m ^ 2) ≤ (D * (c * l + 1) * h₁) ^ (m ^ 2) * (m + 1) ^ (m ^ 2) := by
    have hsu : c * l * m + u ≤ (c * l + 1) * m := by
      rw [add_mul, one_mul]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_left u hl1) _
    calc (D * (c * l * m + u) * h₁) ^ (m ^ 2) ≤ ((D * (c * l + 1) * h₁) * m) ^ (m ^ 2) :=
          Nat.pow_le_pow_left (by nlinarith [Nat.mul_le_mul_right h₁ (Nat.mul_le_mul_left D hsu)]) _
      _ = (D * (c * l + 1) * h₁) ^ (m ^ 2) * m ^ (m ^ 2) := mul_pow _ _ _
      _ ≤ (D * (c * l + 1) * h₁) ^ (m ^ 2) * (m + 1) ^ (m ^ 2) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ m) _)
  have hL1_pow : (2 * D * (l * m) * h₁) ^ (A_T * m ^ 2) ≤
      ((2 * D * l * h₁) ^ A_T) ^ (m ^ 2) * (m + 1) ^ (A_T * m ^ 2) := by
    rw [show 2 * D * (l * m) * h₁ = (2 * D * l * h₁) * m by ring, mul_pow, pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ m) _)
  have he0 : 2 * (l * m) * (c * l * m) = 2 * c * l ^ 2 * m ^ 2 := by ring
  have he1 : 2 * (l * m) * u = 2 * m ^ 2 := by dsimp [m]; ring
  unfold wordLenGen
  calc _ ≤ (D ^ 5 + 1) ^ (m ^ 2) * ((A_T + 1) * 4) ^ (m ^ 2) * (2 ^ A_T) ^ (m ^ 2) *
          (m + 1) ^ (2 * m ^ 2) * ((h₁ + 1) ^ (A_T + 1)) ^ (m ^ 2) *
          ((D * (c * l + 1) * h₁) ^ (m ^ 2) * (m + 1) ^ (m ^ 2)) *
          (((2 * D * l * h₁) ^ A_T) ^ (m ^ 2) * (m + 1) ^ (A_T * m ^ 2)) *
          ((D * h₀) ^ (2 * c * l ^ 2)) ^ (m ^ 2) * ((D * h₁) ^ 2) ^ (m ^ 2) := by
        rw [← pow_mul 2 A_T (m ^ 2), he0, pow_mul (D * h₀) _ (m ^ 2), he1, pow_mul (D * h₁) 2 (m ^ 2)]; gcongr
    _ = ((m + 1) ^ (2 * m ^ 2) * (m + 1) ^ (m ^ 2) * (m + 1) ^ (A_T * m ^ 2)) *
          ((D ^ 5 + 1) ^ (m ^ 2) * ((A_T + 1) * 4) ^ (m ^ 2) * (2 ^ A_T) ^ (m ^ 2) *
            ((h₁ + 1) ^ (A_T + 1)) ^ (m ^ 2) * (D * (c * l + 1) * h₁) ^ (m ^ 2) *
            ((2 * D * l * h₁) ^ A_T) ^ (m ^ 2) * ((D * h₀) ^ (2 * c * l ^ 2)) ^ (m ^ 2) *
            ((D * h₁) ^ 2) ^ (m ^ 2)) := by ring
    _ = (m + 1) ^ ((A_T + 3) * m ^ 2) * W ^ (m ^ 2) := by
        rw [← pow_add, ← pow_add, show 2 * m ^ 2 + m ^ 2 + A_T * m ^ 2 = (A_T + 3) * m ^ 2 by ring]
        simp only [W, mul_pow]

private theorem lenBound_sched_gen (D h₀ h₁ d₁ Wω Wη c1 : ℕ) (hD : 1 ≤ D) (hc1 : 1 ≤ c1) :
    let c := c1 ^ 2; let l := 2 * D * c1; let M0 := 80 * D ^ 2 + 18 * Wω * Wη + 1
    ∃ W_len : ℕ, ∀ u : ℕ, 1 ≤ u →
      let m := l * u
      let deg0 := (m ^ 2 + m ^ 2 + 2 * (l * m) * u) * d₁
      let Lp := (deg0 + 1) * ((m ^ 2 + 1) * (l * m + 1) ^ 2 * (deg0 + 1) *
        wordLenGen D h₀ h₁ (m ^ 2) (l * m) (c * l * m) u (m ^ 2))
      let Hξ := (m ^ 2 + 1) * (l * m + 1) ^ 2 * (Lp *
        wordLenGen D h₀ h₁ (m ^ 2) (l * m) (c * l * m) u (M0 * m ^ 2))
      D.factorial * Hξ ^ D ≤ (m + 1) ^ (D * (M0 + 7) * m ^ 2) * W_len ^ (m ^ 2) := by
  intro c l M0
  have hl1 : 1 ≤ l := by dsimp [l]; exact Nat.mul_pos (Nat.mul_pos (by norm_num) hD) hc1
  obtain ⟨W0, hW0⟩ := wordLenGen_sched_le D h₀ h₁ c1 1 hD hc1
  obtain ⟨W1, hW1⟩ := wordLenGen_sched_le D h₀ h₁ c1 M0 hD hc1
  have hL0 := ebnm_poly hl1 (by norm_num) (p := 2) (f := fun u => (l * u) ^ 2 + 1) 2 2 fun u hu => by
    nlinarith [Nat.one_le_pow 2 (l * u) (Nat.mul_pos hl1 hu)]
  have hL1 := ebnm_poly hl1 (by norm_num) (p := 2) (f := fun u => l * (l * u) + 1) (l + 1) 1 fun u hu => by
    nlinarith [Nat.mul_pos hl1 hu]
  have hdeg0p := ebnm_poly hl1 (by norm_num) (p := 2)
    (f := fun u => ((l * u) ^ 2 + (l * u) ^ 2 + 2 * (l * (l * u)) * u) * d₁ + 1) (4 * d₁ + 1) 2 fun u hu => by
    rw [show 2 * (l * (l * u)) * u = 2 * (l * u) ^ 2 by ring]; nlinarith [Nat.one_le_pow 2 (l * u) (Nat.mul_pos hl1 hu)]
  obtain ⟨Wp, hWp⟩ := ebnm_mul (ebnm_mul hL0 (ebnm_pow hL1 2))
    (ebnm_mul hdeg0p (ebnm_mul (ebnm_mul hL0 (ebnm_pow hL1 2)) hdeg0p))
  refine ⟨(D.factorial + 1) * (Wp * W0 * W1) ^ D, fun u hu => ?_⟩
  intro m deg0 Lp Hξ
  have hm2 : m ^ 2 ≠ 0 := by have := Nat.mul_pos hl1 hu; positivity
  have hw0 : wordLenGen D h₀ h₁ (m ^ 2) (l * m) (c * l * m) u (m ^ 2) ≤ (m + 1) ^ (4 * m ^ 2) * W0 ^ (m ^ 2) := by
    simpa only [one_mul, show 1 + 3 = 4 by norm_num] using hW0 u hu
  have hw1 := hW1 u hu
  have hwp : (m ^ 2 + 1) * (l * m + 1) ^ 2 * ((deg0 + 1) * ((m ^ 2 + 1) * (l * m + 1) ^ 2 * (deg0 + 1))) ≤
      Wp ^ (m ^ 2) := by simpa [m, deg0] using hWp u hu
  have hinner : Hξ ≤ (m + 1) ^ ((M0 + 7) * m ^ 2) * (Wp * W0 * W1) ^ (m ^ 2) :=
    calc Hξ = ((m ^ 2 + 1) * (l * m + 1) ^ 2 * ((deg0 + 1) * ((m ^ 2 + 1) * (l * m + 1) ^ 2 * (deg0 + 1)))) *
          (wordLenGen D h₀ h₁ (m ^ 2) (l * m) (c * l * m) u (m ^ 2) *
            wordLenGen D h₀ h₁ (m ^ 2) (l * m) (c * l * m) u (M0 * m ^ 2)) := by dsimp [Hξ, Lp]; ring
      _ ≤ Wp ^ (m ^ 2) * (((m + 1) ^ (4 * m ^ 2) * W0 ^ (m ^ 2)) *
            ((m + 1) ^ ((M0 + 3) * m ^ 2) * W1 ^ (m ^ 2))) := Nat.mul_le_mul hwp (Nat.mul_le_mul hw0 hw1)
      _ = ((m + 1) ^ (4 * m ^ 2) * (m + 1) ^ ((M0 + 3) * m ^ 2)) * (Wp ^ (m ^ 2) * W0 ^ (m ^ 2) * W1 ^ (m ^ 2)) := by ring
      _ = (m + 1) ^ ((M0 + 7) * m ^ 2) * (Wp * W0 * W1) ^ (m ^ 2) := by
          rw [← pow_add, show 4 * m ^ 2 + (M0 + 3) * m ^ 2 = (M0 + 7) * m ^ 2 by ring, ← mul_pow, ← mul_pow]
  calc D.factorial * Hξ ^ D
      ≤ (D.factorial + 1) ^ (m ^ 2) * ((m + 1) ^ ((M0 + 7) * m ^ 2) * (Wp * W0 * W1) ^ (m ^ 2)) ^ D :=
        Nat.mul_le_mul ((Nat.le_succ _).trans (Nat.le_self_pow hm2 _)) (Nat.pow_le_pow_left hinner D)
    _ = (m + 1) ^ (D * (M0 + 7) * m ^ 2) * ((D.factorial + 1) * (Wp * W0 * W1) ^ D) ^ (m ^ 2) := by
        rw [mul_pow ((m + 1) ^ _) ((Wp * W0 * W1) ^ _) D, mul_pow (D.factorial + 1) ((Wp * W0 * W1) ^ D) (m ^ 2),
          ← pow_mul (m + 1) _ D, ← pow_mul (Wp * W0 * W1) _ D, ← pow_mul (Wp * W0 * W1) D _,
          show (M0 + 7) * m ^ 2 * D = D * (M0 + 7) * m ^ 2 by dsimp [m]; ring,
          show m ^ 2 * D = D * m ^ 2 by dsimp [m]; ring]; ring

private theorem ebn3_finalNatGen (D b₀ h₀ h₁ d₁ Θn Wω Wη ρn c1 : ℕ) (hD : 1 ≤ D) (hc1 : 1 ≤ c1) :
    let c := c1 ^ 2; let l := 2 * D * c1; let M0 := 80 * D ^ 2 + 18 * Wω * Wη + 1
    EBNm l 3 (fun u => let m := l * u
      finalNatGen D b₀ h₀ h₁ d₁ Θn Wω Wη ρn (m ^ 2) (l * m) (c * l * m) u (m ^ 2) (M0 * m ^ 2) m) := by
  intro c l M0
  have hl1 : 1 ≤ l := by dsimp [l]; exact Nat.mul_pos (Nat.mul_pos (by norm_num) hD) hc1
  have hM0 : 1 ≤ M0 := by dsimp [M0]; omega
  have hE0_3 : ∀ u, 1 ≤ u → 2 * (l * (l * u)) * (c * l * (l * u)) ≤ (2 * c * l ^ 2) * (l * u) ^ 3 := fun u hu => by
    rw [show 2 * (l * (l * u)) * (c * l * (l * u)) = (2 * c * l ^ 2) * (l * u) ^ 2 by ring]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.mul_pos hl1 hu) (by norm_num))
  have hE11_3 : ∀ u, 1 ≤ u → (l * u) ^ 2 + M0 * (l * u) ^ 2 + 2 * (l * (l * u)) * u ≤ (M0 + 3) * (l * u) ^ 3 :=
    fun u hu => by
      rw [show (l * u) ^ 2 + M0 * (l * u) ^ 2 + 2 * (l * (l * u)) * u = (M0 + 3) * (l * u) ^ 2 by ring]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.mul_pos hl1 hu) (by norm_num : 2 ≤ 3))
  have hdeg0_3 : ∀ u, 1 ≤ u → ((l * u) ^ 2 + (l * u) ^ 2 + 2 * (l * (l * u)) * u) * d₁ ≤ (4 * d₁) * (l * u) ^ 3 :=
    fun u hu => by
      rw [show ((l * u) ^ 2 + (l * u) ^ 2 + 2 * (l * (l * u)) * u) * d₁ = (4 * d₁) * (l * u) ^ 2 by ring]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.mul_pos hl1 hu) (by norm_num : 2 ≤ 3))
  have hL0 := ebnm_of_le (p := 2) (q := 3) hl1 (by norm_num) (ebnm_poly hl1 (by norm_num) (p := 2)
    (f := fun u => (l * u) ^ 2 + 1) 2 2 fun u hu => by nlinarith [Nat.one_le_pow 2 (l * u) (Nat.mul_pos hl1 hu)])
  have hL1 := ebnm_of_le (p := 2) (q := 3) hl1 (by norm_num) (ebnm_poly hl1 (by norm_num) (p := 2)
    (f := fun u => l * (l * u) + 1) (l + 1) 1 fun u hu => by nlinarith [Nat.mul_pos hl1 hu])
  have hdeg0p := ebnm_of_le (p := 2) (q := 3) hl1 (by norm_num) (ebnm_poly hl1 (by norm_num) (p := 2)
    (f := fun u => ((l * u) ^ 2 + (l * u) ^ 2 + 2 * (l * (l * u)) * u) * d₁ + 1) (4 * d₁ + 1) 2 fun u hu => by
    rw [show 2 * (l * (l * u)) * u = 2 * (l * u) ^ 2 by ring]; nlinarith [Nat.one_le_pow 2 (l * u) (Nat.mul_pos hl1 hu)])
  have hw_ebn : ∀ A_T : ℕ,
      EBNm l 3 (fun u => wordLenGen D h₀ h₁ ((l * u) ^ 2) (l * (l * u)) (c * l * (l * u)) u (A_T * (l * u) ^ 2)) :=
    fun A_T => by
      obtain ⟨W, hW⟩ := wordLenGen_sched_le D h₀ h₁ c1 A_T hD hc1
      obtain ⟨W', hW'⟩ := ebnm_mul (ebnm3_m_add_one_pow_sq l (A_T + 3))
        (ebnm_of_le (p := 2) hl1 (by norm_num) (ebnm_const_pow W 1 fun u _ => by rw [one_mul]))
      exact ⟨W', fun u hu => (hW u hu).trans (hW' u hu)⟩
  have hLp := by
    have h1 := hw_ebn 1; simp only [one_mul] at h1
    exact ebnm_mul hdeg0p (ebnm_mul (ebnm_mul (ebnm_mul hL0 (ebnm_pow hL1 2)) hdeg0p) h1)
  have hTfac : EBNm l 3 (fun u => (M0 * (l * u) ^ 2).factorial) := by
    obtain ⟨W, hW⟩ := ebnm3_poly_pow_sq hl1 M0 2 M0 (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    exact ⟨W, fun u hu => (factorial_le_pow_self _ (Nat.mul_pos hM0
      (Nat.one_le_pow 2 _ (Nat.mul_pos hl1 hu)))).trans (hW u hu)⟩
  have hrad : ∀ u, 1 ≤ u → (2 * (l * u) + 3) * ((c * l * (l * u) + u) * Wω + 1) ≤
      (5 * ((c * l + 1) * Wω + 1)) * (l * u) ^ 2 := fun u hu => by
    have hm1 : 1 ≤ l * u := Nat.mul_pos hl1 hu; have hu_le : u ≤ l * u := Nat.le_mul_of_pos_left u hl1
    calc (2 * (l * u) + 3) * ((c * l * (l * u) + u) * Wω + 1)
        ≤ (5 * (l * u)) * (((c * l + 1) * Wω + 1) * (l * u)) := Nat.mul_le_mul (by omega) (by nlinarith)
      _ = (5 * ((c * l + 1) * Wω + 1)) * (l * u) ^ 2 := by ring
  have hRadPow := ebnm3_poly_pow_sq hl1 (5 * ((c * l + 1) * Wω + 1)) 2 1
    (e := fun u => (l * u) ^ 2) hrad (fun _ _ => by simp)
  have hRadExp := ebnm_const_pow (l := l) (p := 3) 3 (5 * l * Wη * ((c * l + 1) * Wω + 1)) fun u hu => by
    calc l * (l * u) * Wη * ((2 * (l * u) + 3) * ((c * l * (l * u) + u) * Wω + 1))
        ≤ l * (l * u) * Wη * ((5 * ((c * l + 1) * Wω + 1)) * (l * u) ^ 2) := Nat.mul_le_mul_left _ (hrad u hu)
      _ = 5 * l * Wη * ((c * l + 1) * Wω + 1) * (l * u) ^ 3 := by ring
  have hHξ := ebnm_mul (ebnm_mul hL0 (ebnm_pow hL1 2)) (ebnm_mul hLp (hw_ebn M0))
  unfold finalNatGen
  refine ebnm_mul (ebnm_mul (ebnm_mul (ebnm_const_pow b₀ (2 * c * l ^ 2) hE0_3)
      (ebnm_const_pow (h₁ * Θn ^ d₁) (M0 + 3) hE11_3))
    (ebnm_mul hTfac (ebnm_mul (ebnm_mul (ebnm_mul (ebnm_mul hL0 (ebnm_pow hL1 2))
      (ebnm_mul hLp (ebnm_const_pow Θn (4 * d₁) hdeg0_3))) hRadPow) hRadExp)))
    (ebnm_mul (ebnm_mul (ebnm_mul (ebnm_const hl1 D.factorial) (ebnm_pow hHξ D))
      (ebnm_const_pow Θn (D * (M0 + 7) * d₁) fun u hu => by
        rw [show D * (((l * u) ^ 2 + (l * u) ^ 2 + 2 * (l * (l * u)) * u) * d₁ +
            ((l * u) ^ 2 + M0 * (l * u) ^ 2 + 2 * (l * (l * u)) * u) * d₁) = D * (M0 + 7) * d₁ * (l * u) ^ 2 by
          rw [show 2 * (l * (l * u)) * u = 2 * (l * u) ^ 2 by ring]; ring]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.mul_pos hl1 hu) (by norm_num : 2 ≤ 3)))) (ebnm_const hl1 ρn))

private theorem core_seq_gen {θ : ℂ} (hθ : Transcendental ℚ θ)
    {ω η : Fin 2 → ℂ} (hω : LinearIndependent ℚ ω) (hη : LinearIndependent ℚ η)
    {D b₀ h₀ : ℕ} {δ : Fin D → ℂ} {b₁ : ℤ[X]} {d₁ h₁ : ℕ}
    (hD : 1 ≤ D) (hb₀ : 1 ≤ b₀) (hb₀h : b₀ ≤ h₀) (hb₁ : b₁ ≠ 0)
    (hd₁ : 1 ≤ d₁) (hbd₁ : b₁.natDegree ≤ d₁) (hh₁ : 1 ≤ h₁) (hbh₁ : polyLen b₁ ≤ h₁)
    (hδ : ∀ q : Fin D → ℤ[X], ∑ i, aeval θ (q i) * δ i = 0 → ∀ i, q i = 0)
    (hr00 : Rep θ δ (C (b₀ : ℤ)) 1 0 h₀ (Complex.exp (ω 0 * η 0)))
    (hr01 : Rep θ δ (C (b₀ : ℤ)) 1 0 h₀ (Complex.exp (ω 0 * η 1)))
    (hrω0 : Rep θ δ b₁ 1 d₁ h₁ (ω 0)) (hrω1 : Rep θ δ b₁ 1 d₁ h₁ (ω 1))
    (hrη0 : Rep θ δ b₁ 1 d₁ h₁ (η 0)) (hrη1 : Rep θ δ b₁ 1 d₁ h₁ (η 1))
    (hr10 : Rep θ δ b₁ 1 d₁ h₁ (Complex.exp (ω 1 * η 0)))
    (hr11 : Rep θ δ b₁ 1 d₁ h₁ (Complex.exp (ω 1 * η 1))) :
    ∃ A_deg A_log : ℕ, 1 ≤ A_deg ∧ 1 ≤ A_log ∧ ∀ c1 : ℕ, 1 ≤ c1 →
      ∃ W_len W' : ℕ, ∀ u : ℕ, 1 ≤ u →
        let m := 2 * D * c1 * u
        ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ A_deg * m ^ 2 ∧
          polyLen P ≤ (m + 1) ^ (A_log * m ^ 2) * W_len ^ (m ^ 2) ∧
          ‖aeval θ P‖ * ((m : ℝ) + 1) ^ (c1 ^ 2 * m ^ 4) ≤ (W' : ℝ) ^ (m ^ 3) := by
  obtain ⟨k0, -⟩ : ∃ k0 : Fin D, True := ⟨⟨0, hD⟩, trivial⟩
  obtain ⟨ρn, hρn⟩ : ∃ ρn : ℕ, ρn = ⌈(∑ j, ‖δ j‖) / ‖δ k0‖⌉₊ := ⟨_, rfl⟩
  have hρ : ∑ j, ‖δ j‖ ≤ (ρn : ℝ) * ‖δ k0‖ := by
    rw [hρn]; exact (div_le_iff₀ (norm_pos_iff.mpr (beta_ne_zero hδ k0))).mp (Nat.le_ceil _)
  obtain ⟨Θn, hΘn⟩ : ∃ Θn : ℕ, Θn = ⌈‖θ‖⌉₊ + 1 := ⟨_, rfl⟩
  have hΘ1 : 1 ≤ Θn := by omega
  have hΘ : ‖θ‖ ≤ (Θn : ℝ) := by rw [hΘn]; push_cast; linarith [Nat.le_ceil ‖θ‖]
  obtain ⟨Wω, hWωdef⟩ : ∃ Wω : ℕ, Wω = ⌈‖ω 0‖ + ‖ω 1‖⌉₊ := ⟨_, rfl⟩
  have hWω : ‖ω 0‖ + ‖ω 1‖ ≤ (Wω : ℝ) := by rw [hWωdef]; exact Nat.le_ceil _
  obtain ⟨Wη, hWηdef⟩ : ∃ Wη : ℕ, Wη = ⌈‖η 0‖ + ‖η 1‖⌉₊ := ⟨_, rfl⟩
  have hWη : ‖η 0‖ + ‖η 1‖ ≤ (Wη : ℝ) := by rw [hWηdef]; exact Nat.le_ceil _
  obtain ⟨M0, hM0def⟩ : ∃ M0 : ℕ, M0 = 80 * D ^ 2 + 18 * Wω * Wη + 1 := ⟨_, rfl⟩
  have hM0pos : 1 ≤ M0 := by omega
  refine ⟨D * (M0 + 7) * d₁, D * (M0 + 7), Nat.mul_pos (Nat.mul_pos hD (by omega)) hd₁, Nat.mul_pos hD (by omega), fun c1 hc1 => ?_⟩
  obtain ⟨W_len, hW_len⟩ := lenBound_sched_gen D h₀ h₁ d₁ Wω Wη c1 hD hc1
  obtain ⟨W', hW'⟩ := ebn3_finalNatGen D b₀ h₀ h₁ d₁ Θn Wω Wη ρn c1 hD hc1
  rw [← hM0def] at hW_len hW'
  refine ⟨W_len, W', fun u hu => ?_⟩
  intro m; set c := c1 ^ 2; set l := 2 * D * c1
  have hl1 : 1 ≤ l := by dsimp [l]; exact Nat.mul_pos (Nat.mul_pos (by norm_num) hD) hc1
  have hm1 : 1 ≤ m := by dsimp [m]; exact Nat.mul_pos hl1 hu
  have hL0 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm1
  have hS1 : 1 ≤ c * l * m := Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow 2 c1 hc1) hl1) hm1
  have htij := tijdeman_ok_gen D Wω Wη c1 u hD hc1 hu; rw [← hM0def] at htij
  obtain ⟨P, hPne, hPdeg, hPlen, hPnorm⟩ := core_step_gen hθ hω hη hD hb₀ hb₀h hb₁ hbd₁ hh₁ hbh₁
    hδ k0 hρ hΘ1 hΘ hWω hWη hr00 hr01 hrω0 hrω1 hrη0 hrη1 hr10 hr11
    hL0 (Nat.mul_pos hl1 hm1) hS1 hu hL0
    (count_ok_gen D c1 u ((m ^ 2 + m ^ 2 + 2 * (l * m) * u) * d₁)) htij
  have hm_eq : m = l * u := by dsimp [m, l]
  have h2L1S2 : 2 * (l * m) * u = 2 * m ^ 2 := by rw [hm_eq]; ring
  have hS1S2T0 : c * l * m * u * m ^ 2 = c1 ^ 2 * m ^ 4 := by dsimp [c]; rw [hm_eq]; ring
  refine ⟨P, hPne, hPdeg.trans (le_of_eq (by rw [h2L1S2]; ring)), hPlen.trans (hW_len u hu), ?_⟩
  rw [hS1S2T0] at hPnorm; exact hPnorm.trans (by exact_mod_cast hW' u hu)

/- ## Section 5: Main Theorems and O3 Controls -/

private theorem isAlgebraic_ofReal {r : ℝ} (hr : IsAlgebraic ℚ r) : IsAlgebraic ℚ (r : ℂ) := by
  by_contra h
  exact (transcendental_algebraMap_iff (R := ℚ) (S := ℝ) (A := ℂ)
    (algebraMap ℝ ℂ).injective).mp h hr

/-- General Brownawell-Waldschmidt pair theorem: for `Q`-linearly independent pairs `omega` and
`eta`, if `exp(omega 0 * eta 0)` and `exp(omega 0 * eta 1)` are algebraic over `Q`, then no
simple extension `Q(theta)` can contain `omega`, `eta`, `exp(omega 1 * eta 0)`, and
`exp(omega 1 * eta 1)` in its algebraic closure. -/
theorem brownawell_waldschmidt_general_pair :
    ∀ ω η : Fin 2 → ℂ,
      LinearIndependent ℚ ω →
      LinearIndependent ℚ η →
      IsAlgebraic ℚ (Complex.exp (ω 0 * η 0)) →
      IsAlgebraic ℚ (Complex.exp (ω 0 * η 1)) →
      ∀ θ : ℂ,
        ¬ ((∀ i, IsAlgebraic (IntermediateField.adjoin ℚ ({θ} : Set ℂ)) (ω i)) ∧
           (∀ j, IsAlgebraic (IntermediateField.adjoin ℚ ({θ} : Set ℂ)) (η j)) ∧
           ∀ j, IsAlgebraic (IntermediateField.adjoin ℚ ({θ} : Set ℂ)) (Complex.exp (ω 1 * η j))) := by
  intro ω η hω hη hα00 hα01 θ ⟨hωθ, hηθ, hE1θ⟩
  by_cases hθ : Transcendental ℚ θ
  · let g : Fin 6 → ℂ := ![ω 0, ω 1, η 0, η 1, Complex.exp (ω 1 * η 0), Complex.exp (ω 1 * η 1)]
    have hg : ∀ a : Fin 6, IsAlgebraic ℚ⟮θ⟯ (g a) := fun a => by
      fin_cases a; exact hωθ 0; exact hωθ 1; exact hηθ 0; exact hηθ 1; exact hE1θ 0; exact hE1θ 1
    obtain ⟨D, δ, b₀, h₀, b₁, d₁, h₁, hD, hb₀, hb₀h, hb₁, hd₁, hbd₁, hh₁, hbh₁,
        hδ, hr00, hr01, hrep⟩ := exists_split_package hθ hα00 hα01 g hg
    obtain ⟨A_deg, A_log, hAd, hAl, hseq⟩ := core_seq_gen hθ hω hη hD hb₀ hb₀h hb₁ hd₁ hbd₁ hh₁ hbh₁
      hδ hr00 hr01 (hrep 0) (hrep 1) (hrep 2) (hrep 3) (hrep 4) (hrep 5)
    exact gelfond_contradiction_bw hθ hD hAd hAl hseq
  · have hθalg : IsAlgebraic ℚ θ := not_not.mp hθ
    have _ : Algebra.IsAlgebraic ℚ ℚ⟮θ⟯ :=
      IntermediateField.isAlgebraic_adjoin_simple hθalg.isIntegral
    have hω0 : IsAlgebraic ℚ (ω 0) := (hωθ 0).restrictScalars ℚ
    have hη0 : IsAlgebraic ℚ (η 0) := (hηθ 0).restrictScalars ℚ
    have hprod : IsAlgebraic ℚ (ω 0 * η 0) := (hω0.isIntegral.mul hη0.isIntegral).isAlgebraic
    have hne : ω 0 * η 0 ≠ 0 := mul_ne_zero (hω.ne_zero 0) (hη.ne_zero 0)
    exact PiTower.transcendental_exp_of_isAlgebraic_ne_zero hprod hne hα00

/-- Conditional Brownawell-Waldschmidt corollary: if `Real.exp (Real.pi ^ 2)` is algebraic over `Q`,
then `Real.exp 1` and `Real.pi` are algebraically independent over `Q`. -/
theorem algIndep_exp_one_pi_of_isAlgebraic_exp_pi_sq :
    IsAlgebraic ℚ (Real.exp (Real.pi ^ 2)) →
      AlgebraicIndependent ℚ (fun i : Fin 2 => if i = 0 then Real.exp 1 else Real.pi) := by
  intro hpi2
  have htr : Transcendental ℚ⟮(Real.pi : ℂ)⟯ (Complex.exp 1) := by
    intro hexp1
    let ω : Fin 2 → ℂ := ![Complex.I * (Real.pi : ℂ), 1]
    let η : Fin 2 → ℂ := ![1, -Complex.I * (Real.pi : ℂ)]
    have hli_imag : ∀ s : ℝ, s ≠ 0 → LinearIndependent ℚ ![Complex.I * (s : ℂ), 1] := by
      intro s hs
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hre := congrArg Complex.re hc; have him := congrArg Complex.im hc
      simp only [Fin.sum_univ_two, Complex.add_re, Complex.add_im, Rat.smul_def,
        Complex.mul_re, Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im,
        Matrix.cons_val_zero, Matrix.cons_val_one, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
        Complex.zero_re, Complex.zero_im] at hre him
      have hc1 : c 1 = 0 := by exact_mod_cast (by linarith : ((c 1 : ℚ) : ℝ) = 0)
      have hc0 : c 0 = 0 := by
        have hmul : ((c 0 : ℚ) : ℝ) * s = 0 := by linarith
        exact_mod_cast (mul_eq_zero.mp hmul).resolve_right hs
      fin_cases i <;> assumption
    have hω : LinearIndependent ℚ ω := hli_imag Real.pi Real.pi_ne_zero
    have hη : LinearIndependent ℚ η := by
      have hbase := hli_imag (-Real.pi) (neg_ne_zero.mpr Real.pi_ne_zero)
      have hswap : Function.Injective (fun i : Fin 2 => if i = 0 then (1 : Fin 2) else 0) := by
        intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
      convert hbase.comp (fun i : Fin 2 => if i = 0 then (1 : Fin 2) else 0) hswap using 1
      funext i; fin_cases i <;> simp [η]
    have hα00 : IsAlgebraic ℚ (Complex.exp (ω 0 * η 0)) := by
      rw [show ω 0 * η 0 = (Real.pi : ℂ) * Complex.I by dsimp [ω, η]; ring, Complex.exp_pi_mul_I]
      exact isAlgebraic_intCast (-1)
    have hα01 : IsAlgebraic ℚ (Complex.exp (ω 0 * η 1)) := by
      have harg : ω 0 * η 1 = ((Real.pi ^ 2 : ℝ) : ℂ) := by
        dsimp [ω, η]
        calc (Complex.I * (Real.pi : ℂ)) * (-Complex.I * (Real.pi : ℂ))
            = -(Complex.I ^ 2) * (Real.pi : ℂ) ^ 2 := by ring
          _ = ((Real.pi ^ 2 : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
      rw [harg, ← Complex.ofReal_exp]
      exact isAlgebraic_ofReal hpi2
    have hI_q : IsAlgebraic ℚ Complex.I := by
      refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
      · intro h0
        have hev := congrArg (fun f : ℚ[X] => f.eval 0) h0
        simp at hev
      · simp
    have hI : IsAlgebraic ℚ⟮(Real.pi : ℂ)⟯ Complex.I := hI_q.tower_top _
    have hpi_gen : IsAlgebraic ℚ⟮(Real.pi : ℂ)⟯ (Real.pi : ℂ) :=
      PiTower.GeometricGridGelfondQuartic.isAlgebraic_adjoin_simple_gen (Real.pi : ℂ)
    refine brownawell_waldschmidt_general_pair ω η hω hη hα00 hα01 (Real.pi : ℂ)
      ⟨fun i => ?_, fun j => ?_, fun j => ?_⟩
    · fin_cases i
      · exact (hI.isIntegral.mul hpi_gen.isIntegral).isAlgebraic
      · exact isAlgebraic_one
    · fin_cases j
      · exact isAlgebraic_one
      · exact ((hI.isIntegral.neg).mul hpi_gen.isIntegral).isAlgebraic
    · fin_cases j
      · change IsAlgebraic _ (Complex.exp (ω 1 * η 0)); simpa [ω, η] using hexp1
      · change IsAlgebraic _ (Complex.exp (ω 1 * η 1))
        have harg : ω 1 * η 1 = -((Real.pi : ℂ) * Complex.I) := by dsimp [ω, η]; ring
        rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
        exact isAlgebraic_intCast (-1)
  have hC := algebraicIndependent_pair_of_transcendental transcendental_pi_complex htr
  have hswap : Function.Injective (fun i : Fin 2 => if i = 0 then (1 : Fin 2) else 0) := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  have hC' : AlgebraicIndependent ℚ (fun i : Fin 2 => if i = 0 then Complex.exp 1 else (Real.pi : ℂ)) := by
    convert hC.comp (fun i : Fin 2 => if i = 0 then (1 : Fin 2) else 0) hswap using 1
    funext i; fin_cases i <;> rfl
  have hinj : Function.Injective (IsScalarTower.toAlgHom ℚ ℝ ℂ) := (algebraMap ℝ ℂ).injective
  rw [← AlgHom.algebraicIndependent_iff (IsScalarTower.toAlgHom ℚ ℝ ℂ) hinj]
  convert hC' using 1
  funext i; fin_cases i <;> simp [Complex.ofReal_exp]

/-- O3 necessity control: dropping `Q`-linear independence allows counterexamples with
`exp(omega 0 * eta 0) = 2` and `exp(omega 0 * eta 1) = 4` algebraic over `Q`, and all six
numbers `omega 0, omega 1, eta 0, eta 1, exp(omega 1 * eta 0), exp(omega 1 * eta 1)` algebraic
over `Q(log 2)`. -/
theorem o3_linear_independence_necessary :
    let ω : Fin 2 → ℂ := ![1, 2]
    let η : Fin 2 → ℂ := ![Complex.log 2, 2 * Complex.log 2]
    let θ : ℂ := Complex.log 2
    ¬ LinearIndependent ℚ ω ∧ ¬ LinearIndependent ℚ η ∧
    IsAlgebraic ℚ (Complex.exp (ω 0 * η 0)) ∧
    IsAlgebraic ℚ (Complex.exp (ω 0 * η 1)) ∧
    (∀ i, IsAlgebraic (IntermediateField.adjoin ℚ ({θ} : Set ℂ)) (ω i)) ∧
    (∀ j, IsAlgebraic (IntermediateField.adjoin ℚ ({θ} : Set ℂ)) (η j)) ∧
    ∀ j, IsAlgebraic (IntermediateField.adjoin ℚ ({θ} : Set ℂ)) (Complex.exp (ω 1 * η j)) := by
  intro ω η θ
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  have hlog : Complex.exp (Complex.log 2) = (2 : ℂ) := Complex.exp_log h2ne
  have h4 : (2 : ℂ) ^ 2 = ((4 : ℕ) : ℂ) := by norm_num
  have h16 : (2 : ℂ) ^ 4 = ((16 : ℕ) : ℂ) := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have hc := Fintype.linearIndependent_iff.mp h ![2, -1] (by simp [ω, Fin.sum_univ_two, Rat.smul_def]) 0; simp at hc
  · intro h; have hc := Fintype.linearIndependent_iff.mp h ![2, -1] (by simp [η, Fin.sum_univ_two, Rat.smul_def]) 0; simp at hc
  · rw [show ω 0 * η 0 = Complex.log 2 by simp [ω, η], hlog]; exact isAlgebraic_natCast 2
  · rw [show ω 0 * η 1 = ((2 : ℕ) : ℂ) * Complex.log 2 by simp [ω, η], Complex.exp_nat_mul, hlog, h4]; exact isAlgebraic_natCast 4
  · intro i; fin_cases i <;> [exact isAlgebraic_one; exact isAlgebraic_natCast 2]
  · intro j
    have hθ : IsAlgebraic ℚ⟮θ⟯ θ := PiTower.GeometricGridGelfondQuartic.isAlgebraic_adjoin_simple_gen θ
    fin_cases j
    · dsimp only; simpa [η, θ] using hθ
    · dsimp only; simpa [η, θ] using ((isAlgebraic_natCast 2).isIntegral.mul hθ.isIntegral).isAlgebraic
  · intro j; fin_cases j
    · change IsAlgebraic _ (Complex.exp (ω 1 * η 0))
      rw [show ω 1 * η 0 = ((2 : ℕ) : ℂ) * Complex.log 2 by simp [ω, η], Complex.exp_nat_mul, hlog, h4]; exact isAlgebraic_natCast 4
    · change IsAlgebraic _ (Complex.exp (ω 1 * η 1))
      rw [show ω 1 * η 1 = ((4 : ℕ) : ℂ) * Complex.log 2 by simp [ω, η]; ring, Complex.exp_nat_mul, hlog, h16]; exact isAlgebraic_natCast 16

/-- O3 positive specialization control: instantiating `brownawell_waldschmidt_general_pair` at
`omega = (exp 1, 1)`, `eta = (1, exp 1)`, `theta = exp 1` recovers the Brownawell-Waldschmidt
contradiction for `exp(exp 1)` and `exp(exp 1 ^ 2)`. -/
theorem o3_positive_specialization_exp_exp :
    ¬ (IsAlgebraic ℚ (Complex.exp (Complex.exp 1)) ∧
      IsAlgebraic ℚ (Complex.exp (Complex.exp 1 ^ 2))) := by
  rintro ⟨h1, h2⟩
  let ω : Fin 2 → ℂ := ![Complex.exp 1, 1]
  let η : Fin 2 → ℂ := ![1, Complex.exp 1]
  have hpow := PiTower.PiTowerTrdegTwo.linearIndependent_pow_of_transcendental
    PiTower.GeometricGridGelfondQuartic.transcendental_exp_one_complex 2
  have hη : LinearIndependent ℚ η := by convert hpow using 1; funext i; fin_cases i <;> simp [η]
  have hω : LinearIndependent ℚ ω := by
    have hswap : Function.Injective (fun i : Fin 2 => if i = 0 then (1 : Fin 2) else 0) := by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
    convert hpow.comp (fun i : Fin 2 => if i = 0 then (1 : Fin 2) else 0) hswap using 1
    funext i; fin_cases i <;> simp [ω]
  refine brownawell_waldschmidt_general_pair ω η hω hη ?_ ?_ (Complex.exp 1) ⟨fun i => ?_, fun j => ?_, fun j => ?_⟩
  · simp only [ω, η, Matrix.cons_val_zero, mul_one]; exact h1
  · simp only [ω, η, Matrix.cons_val_zero, Matrix.cons_val_one, ← sq]; exact h2
  · fin_cases i <;> dsimp only
    · exact PiTower.GeometricGridGelfondQuartic.isAlgebraic_adjoin_simple_gen (Complex.exp 1)
    · exact isAlgebraic_one
  · fin_cases j <;> dsimp only
    · exact isAlgebraic_one
    · exact PiTower.GeometricGridGelfondQuartic.isAlgebraic_adjoin_simple_gen (Complex.exp 1)
  · fin_cases j
    · change IsAlgebraic _ (Complex.exp (ω 1 * η 0)); rw [show ω 1 * η 0 = 1 by simp [ω, η]]
      exact PiTower.GeometricGridGelfondQuartic.isAlgebraic_adjoin_simple_gen (Complex.exp 1)
    · change IsAlgebraic _ (Complex.exp (ω 1 * η 1)); rw [show ω 1 * η 1 = Complex.exp 1 by simp [ω, η]]
      exact h1.tower_top _

/-- O3 real specialization control: at least one of `Real.exp (Real.exp 1)` and
`Real.exp (Real.exp 1 ^ 2)` is transcendental over `Q`. -/
theorem o3_positive_specialization_real_exp_exp :
    Transcendental ℚ (Real.exp (Real.exp 1)) ∨ Transcendental ℚ (Real.exp (Real.exp 1 ^ 2)) := by
  by_contra h; rw [not_or] at h
  have h1 : IsAlgebraic ℚ (Complex.exp (Complex.exp 1)) := by
    have hr := isAlgebraic_ofReal (not_not.mp h.1); rwa [Complex.ofReal_exp, Complex.ofReal_exp, Complex.ofReal_one] at hr
  have h2 : IsAlgebraic ℚ (Complex.exp (Complex.exp 1 ^ 2)) := by
    have hr := isAlgebraic_ofReal (not_not.mp h.2); rwa [Complex.ofReal_exp, Complex.ofReal_pow, Complex.ofReal_exp, Complex.ofReal_one] at hr
  exact o3_positive_specialization_exp_exp ⟨h1, h2⟩

end PiTower.Staging.W18A3GeneralBrownawellWaldschmidt
