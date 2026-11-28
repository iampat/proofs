import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.RingTheory.MvPolynomial.Symmetric.Eval
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.FloorPow
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import PiTower.Verified.MinimalHypotheses

/-!
# Rung 5: Unconditional General Hermite–Lindemann Theorem (`PiTower.Verified.HermiteLindemann`)

Proves the full Hermite–Lindemann theorem unconditionally (100% kernel-checked, complete proof,
standard foundations only):
- `transcendental_exp_of_isAlgebraic_ne_zero`: for every nonzero complex algebraic number `α`,
  `Complex.exp α` is transcendental over `ℚ`.
- `transcendental_real_exp_of_isAlgebraic_ne_zero`: real specialization `Real.exp x`.
- `transcendental_exp_one`: Hermite's theorem (`Real.exp 1` is transcendental over `ℚ`).
- `transcendental_log_of_isAlgebraic_pos_ne_one`: for every positive algebraic real `x ≠ 1`,
  `Real.log x` is transcendental over `ℚ`.
- `transcendental_pi_of_hermite_lindemann`: 4-line deduction of `Transcendental ℚ Real.pi`.

## Proof Architecture
Given nonzero algebraic `α : ℂ` with `exp α` algebraic over `ℚ`:
1. Clear denominators and factor out powers of `X` to obtain `P, R : ℤ[X]` with
   `P.aeval α = 0`, `P.eval 0 ≠ 0` (so all roots `α_i` of `P` are nonzero), and
   `R.aeval (exp α) = 0`, `R.eval 0 ≠ 0`, `m := R.natDegree ≥ 1`.
2. Expand `∏ i, R.aeval (exp (α_i)) = 0` over `f : σ → Fin (m + 1)` into
   `∑ f, w(f) * exp (β(f)) = 0`, then multiply by `∑ g, w(g) * exp (-β(g))` to obtain the
   manifestly symmetric identity `∑ (f, g), w(f) * w(g) * exp (β(f) - β(g)) = 0`.
3. The constant-term weight `M = ∑_{β(f) = β(g)} w(f) * w(g) = ∑_γ C(γ)^2` is strictly positive:
   ordering `ℂ` lexicographically gives a unique maximal exponent `β(f_max)` with
   `C(β(f_max)) = w(f_max) ≠ 0`, hence `M ≥ 1 > 0`.
4. Build the symmetric integer polynomial `Q : ℤ[X]` whose roots are all differences
   `β(f) - β(g)`, factor out `X ^ r`, and apply `LindemannWeierstrass.exp_polynomial_approx`
   plus symmetric-polynomial integrality (`aevalMultiset_map_aroots_mem_range_algebraMap`)
   to derive `1 ≤ |Z_p| < 1` for a sufficiently large prime `p`.
-/

namespace PiTower

open scoped Polynomial Nat
open Polynomial Complex

/-- Strict lexicographic positivity on `ℂ`: `re > 0` or (`re = 0` and `im > 0`). -/
private def complexLexPos (z : ℂ) : Prop :=
  0 < z.re ∨ (z.re = 0 ∧ 0 < z.im)

/-- Non-strict lexicographic nonnegativity on `ℂ`: `re > 0` or (`re = 0` and `im ≥ 0`). -/
private def complexLexNonneg (z : ℂ) : Prop :=
  0 < z.re ∨ (z.re = 0 ∧ 0 ≤ z.im)

private theorem complexLexPos_not_zero : ¬ complexLexPos 0 := by
  simp [complexLexPos]

private theorem complexLexNonneg_zero : complexLexNonneg 0 := by
  simp [complexLexNonneg]

private theorem complexLexPos_imp_nonneg {z : ℂ} (h : complexLexPos z) : complexLexNonneg z := by
  rcases h with hre | ⟨hre, him⟩
  · exact Or.inl hre
  · exact Or.inr ⟨hre, him.le⟩

private theorem complexLexNonneg_add {z w : ℂ} (hz : complexLexNonneg z)
    (hw : complexLexNonneg w) : complexLexNonneg (z + w) := by
  rcases hz with hzre | ⟨hzre, hzim⟩
  · rcases hw with hwre | ⟨hwre, _⟩
    · left; simp only [Complex.add_re]; linarith
    · left; simp only [Complex.add_re]; linarith
  · rcases hw with hwre | ⟨hwre, hwim⟩
    · left; simp only [Complex.add_re]; linarith
    · right; simp only [Complex.add_re, Complex.add_im]; exact ⟨by linarith, by linarith⟩

private theorem complexLexPos_add_nonneg {z w : ℂ} (hz : complexLexPos z)
    (hw : complexLexNonneg w) : complexLexPos (z + w) := by
  rcases hz with hzre | ⟨hzre, hzim⟩
  · rcases hw with hwre | ⟨hwre, _⟩
    · left; simp only [Complex.add_re]; linarith
    · left; simp only [Complex.add_re]; linarith
  · rcases hw with hwre | ⟨hwre, hwim⟩
    · left; simp only [Complex.add_re]; linarith
    · right; simp only [Complex.add_re, Complex.add_im]; exact ⟨by linarith, by linarith⟩

private theorem complexLexPos_of_ne_zero_or_neg {z : ℂ} (hz : z ≠ 0) :
    complexLexPos z ∨ complexLexPos (-z) := by
  rcases lt_trichotomy 0 z.re with hpos | hzero | hneg
  · exact Or.inl (Or.inl hpos)
  · have him_ne : z.im ≠ 0 := by
      intro him0
      apply hz
      apply Complex.ext <;> simp [hzero.symm, him0]
    rcases lt_or_gt_of_ne him_ne with him_neg | him_pos
    · exact Or.inr (Or.inr ⟨by simp [hzero.symm], by simp [him_neg]⟩)
    · exact Or.inl (Or.inr ⟨hzero.symm, him_pos⟩)
  · exact Or.inr (Or.inl (by simp [hneg]))

private theorem complexLexPos_real_mul {c : ℝ} {z : ℂ} (hc : 0 < c) (hz : complexLexPos z) :
    complexLexPos ((c : ℂ) * z) := by
  rcases hz with hre | ⟨hre, him⟩
  · left
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos hc hre
  · right
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero]
    exact ⟨by rw [hre, mul_zero], mul_pos hc him⟩

private theorem complexLexNonneg_sum {ι : Type*} (s : Finset ι) (u : ι → ℂ)
    (hu : ∀ i ∈ s, complexLexNonneg (u i)) :
    complexLexNonneg (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using complexLexNonneg_zero
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact complexLexNonneg_add (hu a (Finset.mem_insert_self a t))
      (ih fun i hi => hu i (Finset.mem_insert_of_mem hi))

private theorem complexLexPos_sum_of_mem {ι : Type*} [DecidableEq ι] (s : Finset ι) (u : ι → ℂ)
    (hu : ∀ i ∈ s, complexLexNonneg (u i)) {i₀ : ι} (hi₀ : i₀ ∈ s) (hpos : complexLexPos (u i₀)) :
    complexLexPos (∑ i ∈ s, u i) := by
  rw [← Finset.add_sum_erase s u hi₀]
  exact complexLexPos_add_nonneg hpos
    (complexLexNonneg_sum (s.erase i₀) u fun i hi => hu i (Finset.mem_of_mem_erase hi))

/-- Clear denominators of a nonzero rational polynomial with complex root `z` to obtain
a nonzero integer polynomial `P : ℤ[X]` with `P.aeval z = 0`. -/
theorem isAlgebraic_int_of_isAlgebraic_rat {z : ℂ} (hz : IsAlgebraic ℚ z) :
    IsAlgebraic ℤ z := by
  rcases hz with ⟨p, hp, hpeval⟩
  let D : ℤ := ∏ n ∈ p.support, (p.coeff n).den
  have hD_pos : (0 : ℤ) < D := Finset.prod_pos fun n _ => Nat.cast_pos.mpr (p.coeff n).pos
  have hD_ne : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD_pos.ne'
  let P : ℤ[X] := ∑ n ∈ p.support, Polynomial.monomial n
    ((p.coeff n).num * (∏ k ∈ p.support.erase n, ((p.coeff k).den : ℤ)))
  have hP_map : P.map (algebraMap ℤ ℚ) = Polynomial.C (D : ℚ) * p := by
    rw [Polynomial.map_sum]
    conv_rhs => rw [Polynomial.as_sum_support p, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Polynomial.map_monomial, Polynomial.C_mul_monomial]
    congr 1
    simp only [eq_intCast, Int.cast_mul, Int.cast_prod, Int.cast_natCast]
    have hD_split : (D : ℚ) = ((p.coeff n).den : ℚ) *
        ∏ k ∈ p.support.erase n, ((p.coeff k).den : ℚ) := by
      simp only [D, Int.cast_prod, Int.cast_natCast]
      rw [← Finset.mul_prod_erase p.support (fun k => ((p.coeff k).den : ℚ)) hn]
    rw [hD_split]
    have hrat : ((p.coeff n).den : ℚ) * p.coeff n = (p.coeff n).num :=
      Rat.den_mul_eq_num (p.coeff n)
    calc ((p.coeff n).num : ℚ) * ∏ k ∈ p.support.erase n, ((p.coeff k).den : ℚ)
        = (((p.coeff n).den : ℚ) * p.coeff n) *
            ∏ k ∈ p.support.erase n, ((p.coeff k).den : ℚ) := by rw [hrat]
      _ = (((p.coeff n).den : ℚ) *
            ∏ k ∈ p.support.erase n, ((p.coeff k).den : ℚ)) * p.coeff n := by ring
  have hP_ne : P ≠ 0 := by
    intro h0
    have h1 : Polynomial.C (D : ℚ) * p = 0 := by rw [← hP_map, h0, Polynomial.map_zero]
    rcases mul_eq_zero.mp h1 with hC | hp0
    · exact hD_ne (Polynomial.C_eq_zero.mp hC)
    · exact hp hp0
  refine ⟨P, hP_ne, ?_⟩
  have heval_eq : Polynomial.aeval z P = Polynomial.aeval z (P.map (algebraMap ℤ ℚ)) := by
    rw [Polynomial.aeval_map_algebraMap]
  rw [heval_eq, hP_map, map_mul, hpeval, mul_zero]

/-- Factor out all powers of `X` from a nonzero integer polynomial `P` vanishing at `z ≠ 0`
to obtain a nonzero `P' : ℤ[X]` with `P'.eval 0 ≠ 0` and `P'.aeval z = 0`. -/
private theorem exists_int_poly_eval_zero_ne_zero {z : ℂ} (hz : IsAlgebraic ℚ z) (hne : z ≠ 0) :
    ∃ P : ℤ[X], P ≠ 0 ∧ P.eval 0 ≠ 0 ∧ Polynomial.aeval z P = 0 := by
  obtain ⟨P₀, hP₀_ne, hP₀_eval⟩ := isAlgebraic_int_of_isAlgebraic_rat hz
  let r : ℕ := P₀.rootMultiplicity 0
  obtain ⟨P, hP_eq⟩ : (Polynomial.X : ℤ[X]) ^ r ∣ P₀ := by
    have hd := Polynomial.pow_rootMultiplicity_dvd P₀ 0
    rwa [Polynomial.C_0, sub_zero] at hd
  have hP_ne : P ≠ 0 := by
    intro h0
    apply hP₀_ne
    simp [hP_eq, h0]
  have hP_eval0 : P.eval 0 ≠ 0 := by
    intro h0
    have hXdvd : (Polynomial.X : ℤ[X]) ∣ P := by
      have h1 := Polynomial.dvd_iff_isRoot.mpr h0
      rwa [Polynomial.C_0, sub_zero] at h1
    rcases hXdvd with ⟨g, rfl⟩
    have hdvd : (Polynomial.X - Polynomial.C (0 : ℤ)) ^ (r + 1) ∣ P₀ := by
      rw [Polynomial.C_0, sub_zero]
      refine ⟨g, ?_⟩
      rw [hP_eq, pow_succ, mul_assoc]
    have hle := (Polynomial.le_rootMultiplicity_iff hP₀_ne).mpr hdvd
    omega
  have hP_aeval : Polynomial.aeval z P = 0 := by
    rw [hP_eq, map_mul, map_pow, Polynomial.aeval_X] at hP₀_eval
    exact (mul_eq_zero.mp hP₀_eval).resolve_left (pow_ne_zero r hne)
  exact ⟨P, hP_ne, hP_eval0, hP_aeval⟩

/-- Given a nonzero integer polynomial `P : ℤ[X]` and degree bound `m : ℕ`, there exists
a nonzero integer polynomial `Q : ℤ[X]` whose complex root multiset consists of all
weighted root-difference combinations
`∑ i, (f i : ℂ) * α_i - ∑ i, (g i : ℂ) * α_i` over `(f, g) : (σ → Fin (m + 1)) × (σ → Fin (m + 1))`. -/
private theorem exists_weighted_diff_poly (P : ℤ[X]) (hP : P ≠ 0) (m : ℕ) :
    let d := (P.aroots ℂ).card
    let σ := Fin d
    let α : σ → ℂ := fun i => (P.aroots ℂ).toList.get ⟨i.1, by simp [d, i.2]⟩
    let F := σ → Fin (m + 1)
    let β : F → ℂ := fun f => ∑ i : σ, ((f i).1 : ℂ) * α i
    ∃ Q : ℤ[X], Q ≠ 0 ∧
      Q.aroots ℂ = (Finset.univ : Finset (F × F)).val.map (fun p => β p.1 - β p.2) := by
  classical
  let d := (P.aroots ℂ).card
  let σ := Fin d
  let α : σ → ℂ := fun i => (P.aroots ℂ).toList.get ⟨i.1, by simp [d, i.2]⟩
  let F := σ → Fin (m + 1)
  let β : F → ℂ := fun f => ∑ i : σ, ((f i).1 : ℂ) * α i
  have hα_map : (Finset.univ : Finset σ).val.map α = P.aroots ℂ := by
    have h1 : (Finset.univ : Finset σ).val = (List.finRange d : Multiset σ) := rfl
    rw [h1, Multiset.map_coe, ← Multiset.coe_toList (P.aroots ℂ)]
    congr 1
    apply List.ext_getElem
    · rw [List.length_map, List.length_finRange, Multiset.length_toList]
    · intro i hi1 hi2
      simp only [List.getElem_map, α, List.get_eq_getElem]
      have hfin : ((List.finRange d)[i]'(by rw [List.length_finRange]; simpa [d] using hi2)).val = i := by
        rw [List.getElem_finRange]
        rfl
      simp_rw [hfin]
  let a : ℤ := P.leadingCoeff
  have ha_ne : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have ha_ne_C : (a : ℂ) ≠ 0 := Int.cast_ne_zero.mpr ha_ne
  let βPoly : F → MvPolynomial σ ℤ :=
    fun f => ∑ i : σ, MvPolynomial.C ((f i).1 : ℤ) * MvPolynomial.X i
  let Ψ : (MvPolynomial σ ℤ)[X] :=
    ∏ p : F × F, (Polynomial.X - Polynomial.C (βPoly p.1 - βPoly p.2))
  have hΨ_symm : ∀ j : ℕ, (Ψ.coeff j).IsSymmetric := by
    intro j e
    let permF : F ≃ F :=
      { toFun := fun f => fun i => f (e.symm i)
        invFun := fun f => fun i => f (e i)
        left_inv := fun f => by funext i; simp
        right_inv := fun f => by funext i; simp }
    let permFF : (F × F) ≃ (F × F) := Equiv.prodCongr permF permF
    have hβ_rename : ∀ f : F, (MvPolynomial.rename e) (βPoly f) = βPoly (permF f) := by
      intro f
      simp only [βPoly, map_sum, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X]
      rw [← Equiv.sum_comp e.symm (fun i : σ => MvPolynomial.C ((f i).1 : ℤ) * MvPolynomial.X (e i))]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [permF]
    have hmap : Ψ.map (MvPolynomial.rename e).toRingHom = Ψ := by
      simp only [Ψ, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      have hterm : ∀ p : F × F,
          ((Polynomial.X : (MvPolynomial σ ℤ)[X]) -
            Polynomial.C ((MvPolynomial.rename e).toRingHom (βPoly p.1 - βPoly p.2))) =
          ((Polynomial.X : (MvPolynomial σ ℤ)[X]) -
            Polynomial.C (βPoly (permFF p).1 - βPoly (permFF p).2)) := by
        intro p
        congr 2
        change (MvPolynomial.rename e) (βPoly p.1 - βPoly p.2) = βPoly (permF p.1) - βPoly (permF p.2)
        rw [map_sub, hβ_rename p.1, hβ_rename p.2]
      simp_rw [hterm]
      exact Equiv.prod_comp permFF
        (fun p : F × F => Polynomial.X - Polynomial.C (βPoly p.1 - βPoly p.2))
    have hcoeff := congrArg (fun p => p.coeff j) hmap
    simpa [Polynomial.coeff_map] using hcoeff
  let evalHom : MvPolynomial σ ℤ →+* ℂ :=
    (MvPolynomial.aeval (fun i : σ => (a : ℂ) * α i)).toRingHom
  let R_C : ℂ[X] := Ψ.map evalHom
  have heval_β : ∀ f : F, evalHom (βPoly f) = (a : ℂ) * β f := by
    intro f
    simp only [evalHom, βPoly, β, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [eq_intCast, Int.cast_natCast]
    ring
  have hR_C_eq :
      R_C = ∏ p : F × F, (Polynomial.X - Polynomial.C ((a : ℂ) * (β p.1 - β p.2))) := by
    simp only [R_C, Ψ, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    refine Finset.prod_congr rfl fun p _ => ?_
    congr 2
    rw [map_sub, heval_β p.1, heval_β p.2, mul_sub]
  have hsplit : (P.map (algebraMap ℤ ℂ)).Splits := IsAlgClosed.splits _
  have hR_coeff_int : ∀ j : ℕ, ∃ c : ℤ, (c : ℂ) = R_C.coeff j := by
    intro j
    have hmem := MvPolynomial.symmetricSubalgebra.aevalMultiset_map_aroots_mem_range_algebraMap
      (R := ℤ) (S := ℤ) (A := ℂ) (q := P) (p := ⟨Ψ.coeff j, hΨ_symm j⟩) hsplit
    have hval :
        MvPolynomial.symmetricSubalgebra.aevalMultiset σ ℤ
          ((P.aroots ℂ).map (P.leadingCoeff • ·)) ⟨Ψ.coeff j, hΨ_symm j⟩ = R_C.coeff j := by
      have hmap_a : (P.aroots ℂ).map (P.leadingCoeff • ·) =
          (Finset.univ : Finset σ).val.map (fun i => (a : ℂ) * α i) := by
        rw [← hα_map, Multiset.map_map]
        congr 1
        funext i
        simp [a, zsmul_eq_mul]
      rw [hmap_a, MvPolynomial.symmetricSubalgebra.aevalMultiset_map]
      simp [R_C, Polynomial.coeff_map, evalHom]
    rw [hval] at hmem
    rcases hmem with ⟨c, hc⟩
    exact ⟨c, hc⟩
  let R : ℤ[X] := ∑ j ∈ Finset.range (R_C.natDegree + 1),
    Polynomial.monomial j (Classical.choose (hR_coeff_int j))
  have hR_map : R.map (algebraMap ℤ ℂ) = R_C := by
    rw [Polynomial.map_sum]
    conv_rhs => rw [Polynomial.as_sum_range R_C]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.map_monomial]
    congr 1
    exact Classical.choose_spec (hR_coeff_int j)
  let Q : ℤ[X] := R.comp (Polynomial.C a * Polynomial.X)
  have hQ_map : Q.map (algebraMap ℤ ℂ) =
      Polynomial.C ((a : ℂ) ^ Fintype.card (F × F)) *
        ∏ p : F × F, (Polynomial.X - Polynomial.C (β p.1 - β p.2)) := by
    rw [show Q.map (algebraMap ℤ ℂ) =
        (R.map (algebraMap ℤ ℂ)).comp (Polynomial.C (a : ℂ) * Polynomial.X) by
      simp [Q, Polynomial.map_comp]]
    rw [hR_map, hR_C_eq, Polynomial.prod_comp]
    have hfac : ∀ p : F × F,
        (Polynomial.X - Polynomial.C ((a : ℂ) * (β p.1 - β p.2))).comp
          (Polynomial.C (a : ℂ) * Polynomial.X) =
        Polynomial.C (a : ℂ) * (Polynomial.X - Polynomial.C (β p.1 - β p.2)) := by
      intro p
      simp [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, mul_sub]
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← map_pow]
  have hQ_map_ne : Q.map (algebraMap ℤ ℂ) ≠ 0 := by
    rw [hQ_map]
    refine mul_ne_zero (Polynomial.C_ne_zero.mpr (pow_ne_zero _ ha_ne_C)) ?_
    exact Finset.prod_ne_zero_iff.mpr fun p _ => Polynomial.X_sub_C_ne_zero _
  have hQ_ne : Q ≠ 0 := by
    intro h0
    apply hQ_map_ne
    simp [h0]
  refine ⟨Q, hQ_ne, ?_⟩
  rw [Polynomial.aroots_def, hQ_map]
  rw [Polynomial.roots_C_mul _ (pow_ne_zero _ ha_ne_C)]
  rw [Polynomial.roots_prod _ Finset.univ
    (Finset.prod_ne_zero_iff.mpr fun p _ => Polynomial.X_sub_C_ne_zero _)]
  simp_rw [Polynomial.roots_X_sub_C]
  simp only [Multiset.bind_singleton]
  rfl

/-- **General Hermite–Lindemann Theorem (Unconditional):**
for every nonzero complex algebraic number `α`, `Complex.exp α` is transcendental over `ℚ`. -/
theorem transcendental_exp_of_isAlgebraic_ne_zero {α : ℂ} (hα : IsAlgebraic ℚ α) (hne : α ≠ 0) :
    Transcendental ℚ (Complex.exp α) := by
  classical
  intro hexp_alg
  -- Step 1: Nonzero integer polynomials `P` for `α` and `R` for `exp α` with nonzero constant terms.
  obtain ⟨P, hP_ne, hP_eval0, hP_aeval⟩ := exists_int_poly_eval_zero_ne_zero hα hne
  obtain ⟨R, hR_ne, hR_eval0, hR_aeval⟩ :=
    exists_int_poly_eval_zero_ne_zero hexp_alg (Complex.exp_ne_zero α)
  let m : ℕ := R.natDegree
  have hR_coeff0_ne : R.coeff 0 ≠ 0 := by
    rwa [Polynomial.coeff_zero_eq_eval_zero]
  have hR_coeffm_ne : R.coeff m ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hR_ne
  -- Enumerate the complex roots of `P`.
  let d := (P.aroots ℂ).card
  let σ := Fin d
  let αv : σ → ℂ := fun i => (P.aroots ℂ).toList.get ⟨i.1, by simp [d, i.2]⟩
  have hα_map : (Finset.univ : Finset σ).val.map αv = P.aroots ℂ := by
    have h1 : (Finset.univ : Finset σ).val = (List.finRange d : Multiset σ) := rfl
    rw [h1, Multiset.map_coe, ← Multiset.coe_toList (P.aroots ℂ)]
    congr 1
    apply List.ext_getElem
    · rw [List.length_map, List.length_finRange, Multiset.length_toList]
    · intro i hi1 hi2
      simp only [List.getElem_map, αv, List.get_eq_getElem]
      have hfin : ((List.finRange d)[i]'(by rw [List.length_finRange]; simpa [d] using hi2)).val = i := by
        rw [List.getElem_finRange]
        rfl
      simp_rw [hfin]
  have hαv_ne : ∀ i : σ, αv i ≠ 0 := by
    intro i h0
    have hmem : (0 : ℂ) ∈ P.aroots ℂ := by
      rw [← hα_map, Multiset.mem_map]
      exact ⟨i, Finset.mem_val.mpr (Finset.mem_univ _), h0⟩
    have hC : (P.map (algebraMap ℤ ℂ)).eval 0 = 0 := (Polynomial.mem_roots'.mp hmem).2
    rw [Polynomial.eval_zero_map] at hC
    exact hP_eval0 (Int.cast_eq_zero.mp hC)
  -- Define index space `F = σ → Fin (m + 1)`, exponents `β`, and weights `w`.
  let F := σ → Fin (m + 1)
  let β : F → ℂ := fun f => ∑ i : σ, ((f i).1 : ℂ) * αv i
  let w : F → ℤ := fun f => ∏ i : σ, R.coeff (f i).1
  -- Step 2: Expand `∏ i, R.aeval (exp (αv i)) = 0` into `∑ f, w(f) * exp (β(f)) = 0`.
  have hprod_zero :
      (∏ i : σ, ∑ k : Fin (m + 1), (R.coeff k.1 : ℂ) * Complex.exp (αv i) ^ k.1) = 0 := by
    have hα_mem : α ∈ P.aroots ℂ := by
      rw [Polynomial.mem_aroots]
      exact ⟨hP_ne, hP_aeval⟩
    have hmem_list : α ∈ (P.aroots ℂ).toList := Multiset.mem_toList.mpr hα_mem
    obtain ⟨i0, hi0_lt, hi0_eq⟩ := List.getElem_of_mem hmem_list
    have hi0_lt' : i0 < d := by simpa [d] using hi0_lt
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨i0, hi0_lt'⟩ : σ)) ?_
    have hα_eq : αv ⟨i0, hi0_lt'⟩ = α := hi0_eq
    rw [hα_eq]
    have hsum_aeval :
        ∑ k : Fin (m + 1), (R.coeff k.1 : ℂ) * Complex.exp α ^ k.1 =
        Polynomial.aeval (Complex.exp α) R := by
      rw [Polynomial.aeval_eq_sum_range]
      change ∑ k : Fin (R.natDegree + 1), (R.coeff k.1 : ℂ) * Complex.exp α ^ k.1 = _
      rw [Fin.sum_univ_eq_sum_range (fun i => (R.coeff i : ℂ) * Complex.exp α ^ i)]
      simp [zsmul_eq_mul]
    rw [hsum_aeval, hR_aeval]
  have hexpand_single : ∑ f : F, (w f : ℂ) * Complex.exp (β f) = 0 := by
    rw [Fintype.prod_sum] at hprod_zero
    rw [← hprod_zero]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [w, β, Int.cast_prod, Complex.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 1
    rw [Complex.exp_nat_mul]
  -- Symmetrize by multiplying with `∑ g, w(g) * exp (-β(g))`.
  have hexpand_double :
      ∑ p : F × F, ((w p.1 * w p.2 : ℤ) : ℂ) * Complex.exp (β p.1 - β p.2) = 0 := by
    have hmul :
        (∑ f : F, (w f : ℂ) * Complex.exp (β f)) *
          (∑ g : F, (w g : ℂ) * Complex.exp (-β g)) = 0 := by
      rw [hexpand_single, zero_mul]
    rw [← hmul, Finset.sum_mul_sum, ← Finset.sum_product']
    change ∑ p : F × F, ((w p.1 * w p.2 : ℤ) : ℂ) * Complex.exp (β p.1 - β p.2) =
      ∑ p : F × F, ((w p.1 : ℂ) * Complex.exp (β p.1)) * ((w p.2 : ℂ) * Complex.exp (-β p.2))
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Int.cast_mul, sub_eq_add_neg, Complex.exp_add]
    ring
  -- Step 3: Partition `F × F` into `Z0 = {β p.1 = β p.2}` and `Z1 = {β p.1 ≠ β p.2}`,
  -- and prove the constant-term sum `M = ∑_{Z0} w p.1 * w p.2 = ∑_γ C(γ)^2 > 0`.
  let Z0 : Finset (F × F) := Finset.univ.filter (fun p => β p.1 - β p.2 = 0)
  let Z1 : Finset (F × F) := Finset.univ.filter (fun p => β p.1 - β p.2 ≠ 0)
  let M : ℤ := ∑ p ∈ Z0, w p.1 * w p.2
  have hM_ne : M ≠ 0 := by
    -- Lexicographically maximal index `f_max` uniquely attains `β f_max` with nonzero weight.
    let f_max : F := fun i =>
      if complexLexPos (αv i) then ⟨m, Nat.lt_succ_self m⟩ else ⟨0, Nat.succ_pos m⟩
    have hfmax_unique : ∀ f : F, β f = β f_max → f = f_max := by
      intro f hβ_eq
      by_contra hne_f
      have hex : ∃ i₀ : σ, f i₀ ≠ f_max i₀ := by
        by_contra hall
        push Not at hall
        exact hne_f (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      let δ : σ → ℂ := fun i => (((f_max i).1 : ℂ) - ((f i).1 : ℂ)) * αv i
      have hδ_nonneg : ∀ i : σ, complexLexNonneg (δ i) := by
        intro i
        by_cases hfi : f i = f_max i
        · have h0 : δ i = 0 := by simp [δ, hfi]
          rw [h0]; exact complexLexNonneg_zero
        · apply complexLexPos_imp_nonneg
          by_cases hpos : complexLexPos (αv i)
          · have hfm : (f_max i).1 = m := by simp [f_max, hpos]
            have hlt : (f i).1 < m := by
              have hle : (f i).1 ≤ m := Nat.le_of_lt_succ (f i).2
              have hneq : (f i).1 ≠ m := by
                intro heq
                apply hfi
                apply Fin.ext
                rw [hfm, heq]
              omega
            have hc : (0 : ℝ) < (m : ℝ) - ((f i).1 : ℝ) := by
              have : ((f i).1 : ℝ) < (m : ℝ) := by exact_mod_cast hlt
              linarith
            have hrew : δ i = ((((m : ℝ) - ((f i).1 : ℝ)) : ℝ) : ℂ) * αv i := by
              simp [δ, hfm]
            rw [hrew]
            exact complexLexPos_real_mul hc hpos
          · have hneg_pos : complexLexPos (-αv i) :=
              (complexLexPos_of_ne_zero_or_neg (hαv_ne i)).resolve_left hpos
            have hfm : (f_max i).1 = 0 := by simp [f_max, hpos]
            have hgt : 0 < (f i).1 := by
              have hneq : (f i).1 ≠ 0 := by
                intro heq
                apply hfi
                apply Fin.ext
                rw [hfm, heq]
              omega
            have hc : (0 : ℝ) < ((f i).1 : ℝ) := by exact_mod_cast hgt
            have hrew : δ i = (((f i).1 : ℝ) : ℂ) * (-αv i) := by
              simp [δ, hfm]
            rw [hrew]
            exact complexLexPos_real_mul hc hneg_pos
      have hδ_pos_i0 : complexLexPos (δ i₀) := by
        by_cases hpos : complexLexPos (αv i₀)
        · have hfm : (f_max i₀).1 = m := by simp [f_max, hpos]
          have hlt : (f i₀).1 < m := by
            have hle : (f i₀).1 ≤ m := Nat.le_of_lt_succ (f i₀).2
            have hneq : (f i₀).1 ≠ m := by
              intro heq
              apply hi₀
              apply Fin.ext
              rw [hfm, heq]
            omega
          have hc : (0 : ℝ) < (m : ℝ) - ((f i₀).1 : ℝ) := by
            have : ((f i₀).1 : ℝ) < (m : ℝ) := by exact_mod_cast hlt
            linarith
          have hrew : δ i₀ = ((((m : ℝ) - ((f i₀).1 : ℝ)) : ℝ) : ℂ) * αv i₀ := by
            simp [δ, hfm]
          rw [hrew]
          exact complexLexPos_real_mul hc hpos
        · have hneg_pos : complexLexPos (-αv i₀) :=
            (complexLexPos_of_ne_zero_or_neg (hαv_ne i₀)).resolve_left hpos
          have hfm : (f_max i₀).1 = 0 := by simp [f_max, hpos]
          have hgt : 0 < (f i₀).1 := by
            have hneq : (f i₀).1 ≠ 0 := by
              intro heq
              apply hi₀
              apply Fin.ext
              rw [hfm, heq]
            omega
          have hc : (0 : ℝ) < ((f i₀).1 : ℝ) := by exact_mod_cast hgt
          have hrew : δ i₀ = (((f i₀).1 : ℝ) : ℂ) * (-αv i₀) := by
            simp [δ, hfm]
          rw [hrew]
          exact complexLexPos_real_mul hc hneg_pos
      have hsum_pos : complexLexPos (∑ i : σ, δ i) :=
        complexLexPos_sum_of_mem Finset.univ δ (fun i _ => hδ_nonneg i) (Finset.mem_univ i₀) hδ_pos_i0
      have hsum_eq : ∑ i : σ, δ i = β f_max - β f := by
        simp only [δ, β, sub_mul, Finset.sum_sub_distrib]
      rw [hsum_eq, hβ_eq, sub_self] at hsum_pos
      exact complexLexPos_not_zero hsum_pos
    have hwfmax_ne : w f_max ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      by_cases hpos : complexLexPos (αv i)
      · simpa [f_max, hpos] using hR_coeffm_ne
      · simpa [f_max, hpos] using hR_coeff0_ne
    -- Express `M = ∑ γ ∈ S, (C γ)^2` where `S = univ.image β` and `C γ = ∑_{β f = γ} w f`.
    let S : Finset ℂ := (Finset.univ : Finset F).image β
    let C : ℂ → ℤ := fun γ => ∑ f ∈ (Finset.univ : Finset F).filter (fun f => β f = γ), w f
    have hM_sq : M = ∑ γ ∈ S, C γ * C γ := by
      have hpart : Z0 = S.biUnion (fun γ =>
          ((Finset.univ : Finset F).filter (fun f => β f = γ)) ×ˢ
          ((Finset.univ : Finset F).filter (fun g => β g = γ))) := by
        ext ⟨f, g⟩
        simp only [Z0, S, Finset.mem_filter, Finset.mem_univ, true_and, sub_eq_zero,
          Finset.mem_biUnion, Finset.mem_image, Finset.mem_product]
        constructor
        · intro hfg
          exact ⟨β f, ⟨f, rfl⟩, rfl, hfg.symm⟩
        · rintro ⟨γ, _, rfl, hgf⟩
          exact hgf.symm
      have hdisj : Set.PairwiseDisjoint (S : Set ℂ) (fun γ =>
          ((Finset.univ : Finset F).filter (fun f => β f = γ)) ×ˢ
          ((Finset.univ : Finset F).filter (fun g => β g = γ))) := by
        intro γ₁ _ γ₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        rintro ⟨f, g⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.1.symm.trans h2.1)
      calc M = ∑ p ∈ Z0, w p.1 * w p.2 := rfl
        _ = ∑ γ ∈ S, ∑ p ∈ ((Finset.univ : Finset F).filter (fun f => β f = γ)) ×ˢ
              ((Finset.univ : Finset F).filter (fun g => β g = γ)), w p.1 * w p.2 := by
            rw [hpart, Finset.sum_biUnion hdisj]
        _ = ∑ γ ∈ S, C γ * C γ := by
            refine Finset.sum_congr rfl fun γ _ => ?_
            rw [Finset.sum_product, ← Finset.sum_mul_sum]
    have hC_fmax : C (β f_max) = w f_max := by
      have hfilt : (Finset.univ : Finset F).filter (fun f => β f = β f_max) = {f_max} := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨hfmax_unique f, fun h => by rw [h]⟩
      simp [C, hfilt]
    have hmem_S : β f_max ∈ S := Finset.mem_image.mpr ⟨f_max, Finset.mem_univ _, rfl⟩
    have hM_pos : 0 < M := by
      rw [hM_sq, ← Finset.add_sum_erase S (fun γ => C γ * C γ) hmem_S]
      have h1 : 0 < C (β f_max) * C (β f_max) := by
        rw [hC_fmax]
        exact mul_self_pos.mpr hwfmax_ne
      have h2 : 0 ≤ ∑ γ ∈ S.erase (β f_max), C γ * C γ :=
        Finset.sum_nonneg fun γ _ => mul_self_nonneg (C γ)
      linarith
    exact hM_pos.ne'
  -- Hence `∑ p ∈ Z1, (w p.1 * w p.2 : ℂ) * exp (β p.1 - β p.2) = -M`.
  have hZ1_exp_sum :
      ∑ p ∈ Z1, ((w p.1 * w p.2 : ℤ) : ℂ) * Complex.exp (β p.1 - β p.2) = -(M : ℂ) := by
    have hpart := (Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (F × F)) (fun p => β p.1 - β p.2 = 0)
      (fun p => ((w p.1 * w p.2 : ℤ) : ℂ) * Complex.exp (β p.1 - β p.2))).symm
    rw [hexpand_double] at hpart
    have hZ0_sum :
        ∑ p ∈ Z0, ((w p.1 * w p.2 : ℤ) : ℂ) * Complex.exp (β p.1 - β p.2) = (M : ℂ) := by
      simp only [M, Int.cast_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have h0 : β p.1 - β p.2 = 0 := (Finset.mem_filter.mp hp).2
      simp [h0]
    change (0 : ℂ) =
      ∑ p ∈ Z0, ((w p.1 * w p.2 : ℤ) : ℂ) * Complex.exp (β p.1 - β p.2) +
      ∑ p ∈ Z1, ((w p.1 * w p.2 : ℤ) : ℂ) * Complex.exp (β p.1 - β p.2) at hpart
    rw [hZ0_sum] at hpart
    linear_combination -hpart
  -- Step 4: Build `Q : ℤ[X]` with roots `β p.1 - β p.2`, factor `Q = X ^ r * f_poly` with `f_poly.eval 0 ≠ 0`.
  obtain ⟨Q, hQ_ne, hQ_roots⟩ := exists_weighted_diff_poly P hP_ne m
  let r : ℕ := Q.rootMultiplicity 0
  obtain ⟨f_poly, hf_eq⟩ : (Polynomial.X : ℤ[X]) ^ r ∣ Q := by
    have hd := Polynomial.pow_rootMultiplicity_dvd Q 0
    rwa [Polynomial.C_0, sub_zero] at hd
  have hf_ne : f_poly ≠ 0 := by
    intro hf0
    apply hQ_ne
    simp [hf_eq, hf0]
  have hf_eval0 : f_poly.eval 0 ≠ 0 := by
    intro h0
    have hXdvd : (Polynomial.X : ℤ[X]) ∣ f_poly := by
      have h1 := Polynomial.dvd_iff_isRoot.mpr h0
      rwa [Polynomial.C_0, sub_zero] at h1
    rcases hXdvd with ⟨g, rfl⟩
    have hdvd : (Polynomial.X - Polynomial.C (0 : ℤ)) ^ (r + 1) ∣ Q := by
      rw [Polynomial.C_0, sub_zero]
      refine ⟨g, ?_⟩
      rw [hf_eq, pow_succ, mul_assoc]
    have hle := (Polynomial.le_rootMultiplicity_iff hQ_ne).mpr hdvd
    omega
  have hQ_roots_split : Q.aroots ℂ = Multiset.replicate r (0 : ℂ) + f_poly.aroots ℂ := by
    rw [Polynomial.aroots_def, hf_eq, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
    have hmul_ne : (Polynomial.X : ℂ[X]) ^ r * f_poly.map (algebraMap ℤ ℂ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
        ((Polynomial.map_ne_zero_iff (f := algebraMap ℤ ℂ) Int.cast_injective).mpr hf_ne)
    rw [Polynomial.roots_mul hmul_ne, Polynomial.roots_X_pow]
    simp [Multiset.nsmul_singleton, Polynomial.aroots_def]
  have hZ1_mem_f : ∀ p ∈ Z1, β p.1 - β p.2 ∈ f_poly.aroots ℂ := by
    intro p hp
    have hne0 : β p.1 - β p.2 ≠ 0 := (Finset.mem_filter.mp hp).2
    have hmemQ : β p.1 - β p.2 ∈ Q.aroots ℂ := by
      rw [hQ_roots, Multiset.mem_map]
      exact ⟨p, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
    rw [hQ_roots_split, Multiset.mem_add] at hmemQ
    rcases hmemQ with hrep | hfmem
    · exact absurd (Multiset.eq_of_mem_replicate hrep) hne0
    · exact hfmem
  -- Step 5: Apply `LindemannWeierstrass.exp_polynomial_approx` and symmetric-polynomial integrality.
  obtain ⟨c, hc⟩ := LindemannWeierstrass.exp_polynomial_approx f_poly hf_eval0
  let a : ℤ := P.leadingCoeff
  have ha_ne : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  let D_f : ℕ := f_poly.natDegree
  let W : ℝ := ∑ p ∈ Z1, ‖((w p.1 * w p.2 : ℤ) : ℂ)‖
  let K : ℝ := (max |c| 1) * (max ‖(a : ℂ)‖ 1) ^ D_f
  have htend : Filter.Tendsto (fun n : ℕ => W * K * (K ^ n / (n ! : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop K).const_mul (W * K)
  have hev : ∀ᶠ n : ℕ in Filter.atTop, W * K * (K ^ n / (n ! : ℝ)) < 1 :=
    htend.eventually (gt_mem_nhds zero_lt_one)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  let B : ℕ := max (max (max (f_poly.eval 0).natAbs M.natAbs) a.natAbs) (N₀ + 2) + 1
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes B
  have hp_gt_eval0 : p > (f_poly.eval 0).natAbs := by omega
  have hp_gt_M : p > M.natAbs := by omega
  have hp_gt_a : p > a.natAbs := by omega
  have hp_ge_N0 : p - 1 ≥ N₀ := by omega
  obtain ⟨nₚ, hnₚ_ndvd, gₚ, hgₚ_deg, hgₚ_bound⟩ := hc p hp_gt_eval0 hp_prime
  -- Symmetric polynomial integrality for `a ^ (p * D_f) * ∑ q ∈ Z1, w(q.1) * w(q.2) * gₚ(β q.1 - β q.2)`.
  have hZ1_symm_int : ∃ kₚ : ℤ,
      (kₚ : ℂ) = (a : ℂ) ^ (p * D_f) *
        ∑ q ∈ Z1, ((w q.1 * w q.2 : ℤ) : ℂ) * Polynomial.aeval (β q.1 - β q.2) gₚ := by
    let βPoly : F → MvPolynomial σ ℤ :=
      fun f => ∑ i : σ, MvPolynomial.C ((f i).1 : ℤ) * MvPolynomial.X i
    let H : MvPolynomial σ ℤ :=
      ∑ q : F × F, MvPolynomial.C (w q.1 * w q.2) *
        Polynomial.aeval (βPoly q.1 - βPoly q.2) (gₚ.scaleRoots a)
    have hH_symm : H.IsSymmetric := by
      intro e
      let permF : F ≃ F :=
        { toFun := fun f => fun i => f (e.symm i)
          invFun := fun f => fun i => f (e i)
          left_inv := fun f => by funext i; simp
          right_inv := fun f => by funext i; simp }
      let permFF : (F × F) ≃ (F × F) := Equiv.prodCongr permF permF
      have hw_phi : ∀ f : F, w (permF f) = w f := by
        intro f
        exact Equiv.prod_comp e.symm (fun i : σ => R.coeff (f i).1)
      have hβ_rename : ∀ f : F, (MvPolynomial.rename e) (βPoly f) = βPoly (permF f) := by
        intro f
        simp only [βPoly, map_sum, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X]
        rw [← Equiv.sum_comp e.symm (fun i : σ => MvPolynomial.C ((f i).1 : ℤ) * MvPolynomial.X (e i))]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [permF]
      have hterm : ∀ q : F × F,
          (MvPolynomial.rename e) (MvPolynomial.C (w q.1 * w q.2) *
            Polynomial.aeval (βPoly q.1 - βPoly q.2) (gₚ.scaleRoots a)) =
          MvPolynomial.C (w (permFF q).1 * w (permFF q).2) *
            Polynomial.aeval (βPoly (permFF q).1 - βPoly (permFF q).2) (gₚ.scaleRoots a) := by
        rintro ⟨q1, q2⟩
        rw [map_mul, MvPolynomial.rename_C]
        change MvPolynomial.C (w q1 * w q2) *
            (MvPolynomial.rename e) (Polynomial.aeval (βPoly q1 - βPoly q2) (gₚ.scaleRoots a)) =
          MvPolynomial.C (w (permF q1) * w (permF q2)) *
            Polynomial.aeval (βPoly (permF q1) - βPoly (permF q2)) (gₚ.scaleRoots a)
        rw [hw_phi q1, hw_phi q2]
        congr 1
        rw [← Polynomial.aeval_algHom_apply]
        congr 1
        rw [map_sub, hβ_rename q1, hβ_rename q2]
      calc (MvPolynomial.rename e) H
          = ∑ q : F × F, (MvPolynomial.rename e) (MvPolynomial.C (w q.1 * w q.2) *
              Polynomial.aeval (βPoly q.1 - βPoly q.2) (gₚ.scaleRoots a)) := by
            simp only [H, map_sum]
        _ = ∑ q : F × F, MvPolynomial.C (w (permFF q).1 * w (permFF q).2) *
              Polynomial.aeval (βPoly (permFF q).1 - βPoly (permFF q).2) (gₚ.scaleRoots a) :=
            Finset.sum_congr rfl fun q _ => hterm q
        _ = H :=
            Equiv.sum_comp permFF (fun q : F × F =>
              MvPolynomial.C (w q.1 * w q.2) *
                Polynomial.aeval (βPoly q.1 - βPoly q.2) (gₚ.scaleRoots a))
    have hsplit : (P.map (algebraMap ℤ ℂ)).Splits := IsAlgClosed.splits _
    have hmem := MvPolynomial.symmetricSubalgebra.aevalMultiset_map_aroots_mem_range_algebraMap
      (R := ℤ) (S := ℤ) (A := ℂ) (q := P) (p := ⟨H, hH_symm⟩) hsplit
    have hval :
        MvPolynomial.symmetricSubalgebra.aevalMultiset σ ℤ
          ((P.aroots ℂ).map (P.leadingCoeff • ·)) ⟨H, hH_symm⟩ =
        (a : ℂ) ^ gₚ.natDegree *
          ∑ q : F × F, ((w q.1 * w q.2 : ℤ) : ℂ) * Polynomial.aeval (β q.1 - β q.2) gₚ := by
      have hmap_a : (P.aroots ℂ).map (P.leadingCoeff • ·) =
          (Finset.univ : Finset σ).val.map (fun i => (a : ℂ) * αv i) := by
        rw [← hα_map, Multiset.map_map]
        congr 1
        funext i
        simp [a, zsmul_eq_mul]
      rw [hmap_a, MvPolynomial.symmetricSubalgebra.aevalMultiset_map]
      simp only [H, map_sum, map_mul, eq_intCast, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Polynomial.aeval_algHom_apply]
      have hev_β : ∀ f : F, (MvPolynomial.aeval fun i => (a : ℂ) * αv i) (βPoly f) =
          (a : ℂ) * β f := by
        intro f
        simp only [βPoly, β, map_sum, map_mul, MvPolynomial.aeval_X, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [MvPolynomial.aeval_C]
        simp only [eq_intCast, Int.cast_natCast]
        ring
      have hdiff_eq : (MvPolynomial.aeval fun i => (a : ℂ) * αv i) (βPoly q.1 - βPoly q.2) =
          a • (β q.1 - β q.2) := by
        rw [map_sub, hev_β q.1, hev_β q.2, ← mul_sub, zsmul_eq_mul]
      rw [hdiff_eq, Polynomial.scaleRoots_aeval_smul]
      simp [zsmul_eq_mul]
      ring
    rw [hval] at hmem
    rcases hmem with ⟨t, ht⟩
    have hdeg_le : gₚ.natDegree ≤ p * D_f := hgₚ_deg.trans (Nat.sub_le _ _)
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hdeg_le
    refine ⟨a ^ e * t - a ^ (p * D_f) * M * gₚ.eval 0, ?_⟩
    have hpart_g :
        ∑ q : F × F, ((w q.1 * w q.2 : ℤ) : ℂ) * Polynomial.aeval (β q.1 - β q.2) gₚ =
        (M : ℂ) * ((gₚ.eval 0 : ℤ) : ℂ) +
          ∑ q ∈ Z1, ((w q.1 * w q.2 : ℤ) : ℂ) * Polynomial.aeval (β q.1 - β q.2) gₚ := by
      have h1 := (Finset.sum_filter_add_sum_filter_not
        (Finset.univ : Finset (F × F)) (fun q => β q.1 - β q.2 = 0)
        (fun q => ((w q.1 * w q.2 : ℤ) : ℂ) * Polynomial.aeval (β q.1 - β q.2) gₚ)).symm
      change ∑ q : F × F, ((w q.1 * w q.2 : ℤ) : ℂ) * Polynomial.aeval (β q.1 - β q.2) gₚ =
        ∑ q ∈ Z0, ((w q.1 * w q.2 : ℤ) : ℂ) * Polynomial.aeval (β q.1 - β q.2) gₚ +
        ∑ q ∈ Z1, ((w q.1 * w q.2 : ℤ) : ℂ) * Polynomial.aeval (β q.1 - β q.2) gₚ at h1
      rw [h1]
      congr 1
      simp only [M, Int.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q hq => ?_
      have h0 : β q.1 - β q.2 = 0 := (Finset.mem_filter.mp hq).2
      rw [h0]
      have hev0 : Polynomial.aeval (0 : ℂ) gₚ = ((gₚ.eval 0 : ℤ) : ℂ) := by
        change Polynomial.eval₂ (algebraMap ℤ ℂ) 0 gₚ =
          algebraMap ℤ ℂ (Polynomial.eval₂ (RingHom.id ℤ) 0 gₚ)
        rw [Polynomial.eval₂_at_zero, Polynomial.eval₂_at_zero]
        rfl
      rw [hev0]
    have ht' : (t : ℂ) = (a : ℂ) ^ gₚ.natDegree *
        ∑ q : F × F, ((w q.1 * w q.2 : ℤ) : ℂ) * Polynomial.aeval (β q.1 - β q.2) gₚ := by
      simpa using ht
    have hpow : (a : ℂ) ^ e * (a : ℂ) ^ gₚ.natDegree = (a : ℂ) ^ (p * D_f) := by
      rw [he, pow_add, mul_comm]
    set S1 : ℂ := ∑ q ∈ Z1, ((w q.1 * w q.2 : ℤ) : ℂ) * Polynomial.aeval (β q.1 - β q.2) gₚ
    set g0 : ℂ := ((gₚ.eval 0 : ℤ) : ℂ)
    set aC : ℂ := (a : ℂ)
    have hcast : ((a ^ e * t - a ^ (p * D_f) * M * gₚ.eval 0 : ℤ) : ℂ) =
        aC ^ e * (t : ℂ) - aC ^ (p * D_f) * (M : ℂ) * g0 := by
      simp [aC, g0]
    rw [hcast, ht', hpart_g]
    calc aC ^ e * (aC ^ gₚ.natDegree * ((M : ℂ) * g0 + S1)) - aC ^ (p * D_f) * (M : ℂ) * g0
        = (aC ^ e * aC ^ gₚ.natDegree) * ((M : ℂ) * g0 + S1) - aC ^ (p * D_f) * (M : ℂ) * g0 := by
          ring
      _ = aC ^ (p * D_f) * ((M : ℂ) * g0 + S1) - aC ^ (p * D_f) * (M : ℂ) * g0 := by rw [hpow]
      _ = aC ^ (p * D_f) * S1 := by ring
  rcases hZ1_symm_int with ⟨kₚ, hkₚ⟩
  -- Define target nonzero integer `Zₚ`.
  let Zₚ : ℤ := -(a ^ (p * D_f) * nₚ * M) - (p : ℤ) * kₚ
  have hZₚ_ne : Zₚ ≠ 0 := by
    intro h0
    have hp_dvd_Z : (p : ℤ) ∣ Zₚ := by simp [h0]
    have hp_dvd_term : (p : ℤ) ∣ a ^ (p * D_f) * nₚ * M := by
      have h1 : (p : ℤ) ∣ -(a ^ (p * D_f) * nₚ * M) := by
        have hrew : -(a ^ (p * D_f) * nₚ * M) = Zₚ + (p : ℤ) * kₚ := by ring
        rw [hrew]
        exact dvd_add hp_dvd_Z (dvd_mul_right _ _)
      exact dvd_neg.mp h1
    have hp_prime_Z : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
    rcases hp_prime_Z.dvd_or_dvd hp_dvd_term with h12 | hM_dvd
    · rcases hp_prime_Z.dvd_or_dvd h12 with ha_pow | hnp_dvd
      · have ha_dvd : (p : ℤ) ∣ a := hp_prime_Z.dvd_of_dvd_pow ha_pow
        have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr ha_ne) (Int.natCast_dvd.mp ha_dvd)
        omega
      · exact hnₚ_ndvd hnp_dvd
    · have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hM_ne) (Int.natCast_dvd.mp hM_dvd)
      omega
  have hZₚ_eq : (Zₚ : ℂ) =
      (a : ℂ) ^ (p * D_f) *
        ∑ q ∈ Z1, ((w q.1 * w q.2 : ℤ) : ℂ) *
          (nₚ • Complex.exp (β q.1 - β q.2) - p • Polynomial.aeval (β q.1 - β q.2) gₚ) := by
    have hsplit_sum :
        ∑ q ∈ Z1, ((w q.1 * w q.2 : ℤ) : ℂ) *
          (nₚ • Complex.exp (β q.1 - β q.2) - p • Polynomial.aeval (β q.1 - β q.2) gₚ) =
        (nₚ : ℂ) * (∑ q ∈ Z1, ((w q.1 * w q.2 : ℤ) : ℂ) * Complex.exp (β q.1 - β q.2)) -
        (p : ℂ) * (∑ q ∈ Z1, ((w q.1 * w q.2 : ℤ) : ℂ) * Polynomial.aeval (β q.1 - β q.2) gₚ) := by
      simp only [zsmul_eq_mul, nsmul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun q _ => by ring
    rw [hsplit_sum, hZ1_exp_sum, mul_sub]
    have h2 : (a : ℂ) ^ (p * D_f) *
        ((p : ℂ) * ∑ q ∈ Z1, ((w q.1 * w q.2 : ℤ) : ℂ) * Polynomial.aeval (β q.1 - β q.2) gₚ) =
        (p : ℂ) * (kₚ : ℂ) := by
      rw [hkₚ]
      ring
    rw [h2]
    simp only [Zₚ, Int.cast_sub, Int.cast_neg, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    ring
  -- Lower bound `1 ≤ ‖(Zₚ : ℂ)‖`.
  have hlow : (1 : ℝ) ≤ ‖(Zₚ : ℂ)‖ := by
    rw [Complex.norm_intCast]
    have hpos : (1 : ℤ) ≤ |Zₚ| := Int.one_le_abs hZₚ_ne
    exact_mod_cast hpos
  -- Upper bound `‖(Zₚ : ℂ)‖ < 1`.
  have hup_sum :
      ‖∑ q ∈ Z1, ((w q.1 * w q.2 : ℤ) : ℂ) *
        (nₚ • Complex.exp (β q.1 - β q.2) - p • Polynomial.aeval (β q.1 - β q.2) gₚ)‖ ≤
      W * (c ^ p / ((p - 1)! : ℝ)) := by
    calc ‖∑ q ∈ Z1, ((w q.1 * w q.2 : ℤ) : ℂ) *
            (nₚ • Complex.exp (β q.1 - β q.2) - p • Polynomial.aeval (β q.1 - β q.2) gₚ)‖
        ≤ ∑ q ∈ Z1, ‖((w q.1 * w q.2 : ℤ) : ℂ) *
            (nₚ • Complex.exp (β q.1 - β q.2) - p • Polynomial.aeval (β q.1 - β q.2) gₚ)‖ :=
            norm_sum_le _ _
      _ ≤ ∑ q ∈ Z1, ‖((w q.1 * w q.2 : ℤ) : ℂ)‖ * (c ^ p / ((p - 1)! : ℝ)) := by
            refine Finset.sum_le_sum fun q hq => ?_
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hgₚ_bound (hZ1_mem_f q hq)) (norm_nonneg _)
      _ = W * (c ^ p / ((p - 1)! : ℝ)) := by rw [← Finset.sum_mul]
  have hup_Z : ‖(Zₚ : ℂ)‖ ≤ W * K * (K ^ (p - 1) / ((p - 1)! : ℝ)) := by
    rw [hZₚ_eq, norm_mul, norm_pow]
    have hbound1 : ‖(a : ℂ)‖ ^ (p * D_f) *
        ‖∑ q ∈ Z1, ((w q.1 * w q.2 : ℤ) : ℂ) *
          (nₚ • Complex.exp (β q.1 - β q.2) - p • Polynomial.aeval (β q.1 - β q.2) gₚ)‖ ≤
        ‖(a : ℂ)‖ ^ (p * D_f) * (W * (c ^ p / ((p - 1)! : ℝ))) :=
      mul_le_mul_of_nonneg_left hup_sum (by positivity)
    refine hbound1.trans ?_
    have hc_le : c ^ p ≤ (max |c| 1) ^ p := by
      have h2 : |c| ^ p ≤ (max |c| 1) ^ p :=
        pow_le_pow_left₀ (abs_nonneg c) (le_max_left _ _) p
      calc c ^ p ≤ |c ^ p| := le_abs_self _
        _ = |c| ^ p := abs_pow c p
        _ ≤ (max |c| 1) ^ p := h2
    have ha_le : ‖(a : ℂ)‖ ^ (p * D_f) ≤ ((max ‖(a : ℂ)‖ 1) ^ D_f) ^ p := by
      rw [← pow_mul, mul_comm D_f p]
      exact pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) (p * D_f)
    have hK_pow : K ^ p = K * K ^ (p - 1) := by
      have hp_eq : p = (p - 1) + 1 := (Nat.sub_add_cancel hp_prime.one_le).symm
      conv_lhs => rw [hp_eq, pow_succ']
    have hfact_pos : (0 : ℝ) < ((p - 1)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hmul_le : ‖(a : ℂ)‖ ^ (p * D_f) * (c ^ p / ((p - 1)! : ℝ)) ≤
        K ^ p / ((p - 1)! : ℝ) := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hfact_pos]
      have hprod_le : ‖(a : ℂ)‖ ^ (p * D_f) * c ^ p ≤
          ((max ‖(a : ℂ)‖ 1) ^ D_f) ^ p * (max |c| 1) ^ p := by
        have h1 : ‖(a : ℂ)‖ ^ (p * D_f) * c ^ p ≤
            ‖(a : ℂ)‖ ^ (p * D_f) * (max |c| 1) ^ p :=
          mul_le_mul_of_nonneg_left hc_le (by positivity)
        have h2 : ‖(a : ℂ)‖ ^ (p * D_f) * (max |c| 1) ^ p ≤
            ((max ‖(a : ℂ)‖ 1) ^ D_f) ^ p * (max |c| 1) ^ p :=
          mul_le_mul_of_nonneg_right ha_le (by positivity)
        exact h1.trans h2
      simpa [K, mul_pow, mul_comm] using hprod_le
    have hW_nonneg : 0 ≤ W := Finset.sum_nonneg fun q _ => norm_nonneg _
    calc ‖(a : ℂ)‖ ^ (p * D_f) * (W * (c ^ p / ((p - 1)! : ℝ)))
        = W * (‖(a : ℂ)‖ ^ (p * D_f) * (c ^ p / ((p - 1)! : ℝ))) := by ring
      _ ≤ W * (K ^ p / ((p - 1)! : ℝ)) :=
            mul_le_mul_of_nonneg_left hmul_le hW_nonneg
      _ = W * K * (K ^ (p - 1) / ((p - 1)! : ℝ)) := by rw [hK_pow]; ring
  have hlt1 : W * K * (K ^ (p - 1) / ((p - 1)! : ℝ)) < 1 := hN₀ (p - 1) hp_ge_N0
  linarith

/-! ## Corollaries of Hermite–Lindemann -/

/-- Real Hermite–Lindemann Theorem: for every nonzero algebraic real `x`,
`Real.exp x` is transcendental over `ℚ`. -/
theorem transcendental_real_exp_of_isAlgebraic_ne_zero {x : ℝ}
    (hx : IsAlgebraic ℚ x) (hne : x ≠ 0) :
    Transcendental ℚ (Real.exp x) := by
  have hx_C : IsAlgebraic ℚ (x : ℂ) := by
    rcases hx with ⟨p, hp, hpeval⟩
    refine ⟨p, hp, ?_⟩
    have hcomp : Polynomial.aeval (x : ℂ) p = ((Polynomial.aeval x p : ℝ) : ℂ) := by
      simpa using (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℚ ℝ ℂ) x p)
    rw [hcomp, hpeval, Complex.ofReal_zero]
  have htrans_C : Transcendental ℚ (Complex.exp (x : ℂ)) :=
    transcendental_exp_of_isAlgebraic_ne_zero hx_C (Complex.ofReal_ne_zero.mpr hne)
  rw [← Complex.ofReal_exp] at htrans_C
  exact transcendental_real_of_ofReal htrans_C

/-- Hermite's Theorem (1873): `e = Real.exp 1` is transcendental over `ℚ`. -/
theorem transcendental_exp_one : Transcendental ℚ (Real.exp 1) :=
  transcendental_real_exp_of_isAlgebraic_ne_zero
    (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (1 : ℚ)))
    one_ne_zero

/-- General Lindemann Logarithm Theorem: for every positive algebraic real `x ≠ 1`,
`Real.log x` is transcendental over `ℚ`. -/
theorem transcendental_log_of_isAlgebraic_pos_ne_one {x : ℝ}
    (hx_pos : 0 < x) (hx_ne1 : x ≠ 1) (hx_alg : IsAlgebraic ℚ x) :
    Transcendental ℚ (Real.log x) := by
  intro hlog_alg
  have hlog_ne : Real.log x ≠ 0 := by
    intro h0
    apply hx_ne1
    have := congrArg Real.exp h0
    rwa [Real.exp_log hx_pos, Real.exp_zero] at this
  have htrans := transcendental_real_exp_of_isAlgebraic_ne_zero hlog_alg hlog_ne
  rw [Real.exp_log hx_pos] at htrans
  exact htrans hx_alg

/-- Direct 4-line deduction of `Transcendental ℚ Real.pi` from general Hermite–Lindemann. -/
theorem transcendental_pi_of_hermite_lindemann : Transcendental ℚ Real.pi := by
  intro halg_pi
  have halg_pi_C : IsAlgebraic ℚ (Real.pi : ℂ) := by
    rcases halg_pi with ⟨p, hp, hpeval⟩
    refine ⟨p, hp, ?_⟩
    have hcomp : Polynomial.aeval (Real.pi : ℂ) p = ((Polynomial.aeval Real.pi p : ℝ) : ℂ) := by
      simpa using (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℚ ℝ ℂ) Real.pi p)
    rw [hcomp, hpeval, Complex.ofReal_zero]
  have halg_I : IsAlgebraic ℚ Complex.I :=
    ⟨Polynomial.X ^ 2 + 1, by
      intro h0
      have := congrArg (fun p : ℚ[X] => p.eval 0) h0
      simp at this, by simp⟩
  have htrans := transcendental_exp_of_isAlgebraic_ne_zero (halg_pi_C.mul halg_I)
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero)
  rw [Complex.exp_pi_mul_I] at htrans
  exact htrans (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (-1 : ℚ)))

end PiTower
