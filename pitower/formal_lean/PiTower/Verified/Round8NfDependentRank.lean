import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown
import PiTower.Verified.Round8NfEFunAlgebra
import PiTower.Verified.Round8NfSiegelShidlovskiiRank
import PiTower.Verified.Round8ShidlovskiiLemma

/-
# Wave 38, leaf B1: the Siegel-Shidlovskii rank bound for linearly dependent families

Port of the Strike 8 Gate 1 probe `DepRank.lean` (Round 8, Strike 8, leaf B1).

The `K[X]`-span `Λ` of strict `E`-functions `g_1, …, g_ν` solving `T g' = B g` is a finitely
generated torsion-free module over the principal ideal domain `K[X]`, hence free. A basis
`h_1, …, h_μ` consists of `K[X]`-combinations of the `g_i`, and `T Λ' ⊆ Λ` gives a system
`T h' = A h` with the same `T`. So the verified rank theorem for independent families
(`siegel_shidlovskii_rank_K`) applies to `h` at every `a ≠ 0` with `T(a) ≠ 0`, and the values of
`g` and of `h` at `a` span the same space. No preparation matrix with relation rows is needed.

Main statements:
- `exists_free_basis_same_T`: a free `K[X]`-basis of the span solving a system with the same `T`;
- `siegel_shidlovskii_rank_K_dependent`: the rank bound without an independence hypothesis;
- `linear_relation_lifts_of_finrank_one`: for `[K:ℚ] = 1`, every `K`-linear relation among the
  values at a regular point is the value of a `K[X]`-linear relation among the functions.

O3 controls: `o3_rank_needs_regular_point` (the regularity hypothesis `T(a) ≠ 0` is needed) and
`o3_subfamily_value_vanishes` (the bound is about combinations, not about a chosen sub-family).
-/

namespace PiTower.Round8NfDependentRank

noncomputable section

open scoped Polynomial PowerSeries
open PiTower.Round8ShidlovskiiLemma (Rform)
open PiTower.Round8NfEFunAlgebra (IsEFunK evalK evalK_Rform isEFunK_coe evalK_coe evalK_mul
  expMulPS isEFunK_expMulPS evalK_expMulPS derivative_expMulPS)
open PiTower.Round8NfSiegelShidlovskiiRank (siegel_shidlovskii_rank_K)

/-- **Free basis with the same denominator.** For power series `g_1, …, g_ν` over a field with
`T g' = B g`, the `K[X]`-span of the `g_i` has a basis `h_j = Rform g (C j)`; every `g_i` is a
`K[X]`-combination `Rform h (E i)`, the `h_j` are linearly independent over `K[X]`, they solve a
system `T h' = A h` with the same `T`, and every `K[X]`-independent family of combinations of the
`g_i` has at most `μ` members. -/
theorem exists_free_basis_same_T {K : Type*} [Field K] {ν : ℕ} (g : Fin ν → K⟦X⟧) (T : K[X])
    (B : Matrix (Fin ν) (Fin ν) K[X])
    (hode : ∀ i, (T : K⟦X⟧) * PowerSeries.derivative (g i) = ∑ j, (B i j : K⟦X⟧) * g j) :
    ∃ (μ : ℕ) (C : Fin μ → Fin ν → K[X]) (E : Fin ν → Fin μ → K[X])
      (A : Matrix (Fin μ) (Fin μ) K[X]),
      (∀ i, g i = Rform (fun j => Rform g (C j)) (E i)) ∧
      (∀ c : Fin μ → K[X], Rform (fun j => Rform g (C j)) c = 0 → c = 0) ∧
      (∀ j, (T : K⟦X⟧) * PowerSeries.derivative (Rform g (C j)) =
        ∑ k, (A j k : K⟦X⟧) * Rform g (C k)) ∧
      (∀ (r : ℕ) (D : Fin r → Fin ν → K[X]),
        (∀ c : Fin r → K[X], Rform (fun j => Rform g (D j)) c = 0 → c = 0) → r ≤ μ) := by
  classical
  let ι : K[X] →+* K⟦X⟧ := Polynomial.coeToPowerSeries.ringHom
  let _ : Algebra K[X] K⟦X⟧ := ι.toAlgebra
  have hsmul : ∀ (p : K[X]) (x : K⟦X⟧), p • x = (p : K⟦X⟧) * x := fun p x => rfl
  have : Module.IsTorsionFree K[X] K⟦X⟧ := by
    refine ⟨fun r hr x y hxy => ?_⟩
    have hr0 : (r : K⟦X⟧) ≠ 0 := fun h => hr.ne_zero (Polynomial.coe_eq_zero_iff.mp h)
    have hxy' : (r : K⟦X⟧) * x = (r : K⟦X⟧) * y := hxy
    exact mul_left_cancel₀ hr0 hxy'
  let Λ : Submodule K[X] K⟦X⟧ := Submodule.span K[X] (Set.range g)
  have : Module.Finite K[X] Λ := Module.Finite.span_of_finite K[X] (Set.finite_range g)
  obtain ⟨μ, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := K[X]) (M := Λ)
  have hg : ∀ i, g i ∈ Λ := fun i => Submodule.subset_span ⟨i, rfl⟩
  have hRmem : ∀ c : Fin ν → K[X], Rform g c ∈ Λ := fun c =>
    Submodule.sum_mem _ fun j _ => Λ.smul_mem (c j) (hg j)
  have hmem : ∀ x ∈ Λ, ∃ c : Fin ν → K[X], x = Rform g c := by
    intro x hx
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K[X]).mp hx
    exact ⟨c, hc.symm⟩
  choose C hC using fun j => hmem (b j) (b j).2
  -- coordinates in the basis
  have hrepr : ∀ (x : K⟦X⟧) (hx : x ∈ Λ),
      x = Rform (fun j => Rform g (C j)) (fun k => b.repr ⟨x, hx⟩ k) := by
    intro x hx
    have h1 : ((∑ k, b.repr ⟨x, hx⟩ k • b k : Λ) : K⟦X⟧) = x :=
      congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
    rw [Submodule.coe_sum] at h1
    refine h1.symm.trans (Finset.sum_congr rfl fun k _ => ?_)
    change ((b.repr ⟨x, hx⟩ k : K[X]) : K⟦X⟧) * (b k : K⟦X⟧) = _
    rw [hC k]
  -- `T Λ' ⊆ Λ`
  have hder : ∀ c : Fin ν → K[X], (T : K⟦X⟧) * PowerSeries.derivative (Rform g c) ∈ Λ := by
    intro c
    unfold Rform
    rw [map_sum, Finset.mul_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [Derivation.leibniz, PowerSeries.derivative_coe, smul_eq_mul, smul_eq_mul, mul_add]
    refine Submodule.add_mem _ ?_ ?_
    · have h2 : (T : K⟦X⟧) * ((c j : K⟦X⟧) * PowerSeries.derivative (g j)) =
          c j • ∑ k, B j k • g k := by
        rw [hsmul, mul_left_comm, hode j]
        rfl
      rw [h2]
      exact Λ.smul_mem _ (Submodule.sum_mem _ fun k _ => Λ.smul_mem _ (hg k))
    · have h2 : (T : K⟦X⟧) * (g j * ((Polynomial.derivative (c j) : K[X]) : K⟦X⟧)) =
          (T * Polynomial.derivative (c j)) • g j := by
        rw [hsmul, Polynomial.coe_mul]
        ring
      rw [h2]
      exact Λ.smul_mem _ (hg j)
  refine ⟨μ, C, fun i k => b.repr ⟨g i, hg i⟩ k,
    Matrix.of fun j k => b.repr ⟨_, hder (C j)⟩ k, fun i => hrepr _ (hg i), ?_, ?_, ?_⟩
  · intro c hc
    have h1 : ∑ k, c k • b k = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, Submodule.coe_zero, ← hc]
      refine Finset.sum_congr rfl fun k _ => ?_
      change ((c k : K[X]) : K⟦X⟧) * (b k : K⟦X⟧) = _
      rw [hC k]
    funext k
    exact Fintype.linearIndependent_iff.mp b.linearIndependent c h1 k
  · intro j
    exact hrepr _ (hder (C j))
  · intro r D hD
    have hli : LinearIndependent K[X] (fun j : Fin r => (⟨Rform g (D j), hRmem (D j)⟩ : Λ)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc k
      have h1 := congrArg Subtype.val hc
      rw [Submodule.coe_sum, Submodule.coe_zero] at h1
      exact congrFun (hD c h1) k
    have h2 := hli.fintype_card_le_finrank
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin, Fintype.card_fin] at h2
    exact h2

/-- Value of a `K[X]`-combination at a point of `K`. -/
private lemma evalK_Rform_at {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ) {m : ℕ}
    {f : Fin m → K⟦X⟧} (hf : ∀ j, IsEFunK (f j)) (P : Fin m → K[X]) (a : K) :
    evalK φ (Rform f P) (φ a) = ∑ j, φ ((P j).eval a) * evalK φ (f j) (φ a) := by
  rw [evalK_Rform φ hf]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]

/-- **Siegel-Shidlovskii rank bound, dependent families.** Let `g_1, …, g_ν` be strict
`E`-functions over a number field `K` solving `T g' = B g` (no independence hypothesis), and let
`a ≠ 0` in `K` with `T(a) ≠ 0` be a point at which some `g_i` does not vanish. If `r` combinations
of the `g_i` with coefficients in `K[X]` are linearly independent over `K[X]`, then
`r ≤ [K:ℚ] ρ`, where `ρ` is the dimension over `φ(K)` of the span of the values `g_i(a)`. -/
theorem siegel_shidlovskii_rank_K_dependent {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ)
    {ν : ℕ} (g : Fin ν → K⟦X⟧) (hE : ∀ j, IsEFunK (g j)) (T : K[X])
    (B : Matrix (Fin ν) (Fin ν) K[X])
    (hode : ∀ i, (T : K⟦X⟧) * PowerSeries.derivative (g i) = ∑ j, (B i j : K⟦X⟧) * g j)
    (a : K) (ha0 : a ≠ 0) (hTa : T.eval a ≠ 0) (hv : ∃ j, evalK φ (g j) (φ a) ≠ 0)
    (r : ℕ) (D : Fin r → Fin ν → K[X])
    (hD : ∀ c : Fin r → K[X], Rform (fun j => Rform g (D j)) c = 0 → c = 0) :
    r ≤ Module.finrank ℚ K *
      Module.finrank φ.fieldRange
        (Submodule.span φ.fieldRange (Set.range fun j => evalK φ (g j) (φ a))) := by
  classical
  obtain ⟨μ, C, E, A, hgE, hli, hodeh, hmax⟩ := exists_free_basis_same_T g T B hode
  have hEh : ∀ j, IsEFunK (Rform g (C j)) := fun j => IsEFunK.Rform hE (C j)
  have hvh : ∃ j, evalK φ (Rform g (C j)) (φ a) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨i, hi⟩ := hv
    apply hi
    rw [hgE i, evalK_Rform_at φ hEh]
    exact Finset.sum_eq_zero fun j _ => by rw [hcon j, mul_zero]
  have h1 := siegel_shidlovskii_rank_K φ (fun j => Rform g (C j)) hEh T A hodeh hli a ha0 hTa hvh
  have hle : Submodule.span φ.fieldRange (Set.range fun j => evalK φ (Rform g (C j)) (φ a)) ≤
      Submodule.span φ.fieldRange (Set.range fun j => evalK φ (g j) (φ a)) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    change evalK φ (Rform g (C j)) (φ a) ∈ _
    rw [evalK_Rform_at φ hE]
    refine Submodule.sum_mem _ fun i _ => ?_
    exact Submodule.smul_mem _ (⟨φ ((C j i).eval a), RingHom.mem_fieldRange.mpr ⟨_, rfl⟩⟩ :
      φ.fieldRange) (Submodule.subset_span ⟨i, rfl⟩)
  have : Module.Finite φ.fieldRange
      (Submodule.span φ.fieldRange (Set.range fun j => evalK φ (g j) (φ a))) :=
    FiniteDimensional.span_of_finite _ (Set.finite_range _)
  exact (hmax r D hD).trans (h1.trans (Nat.mul_le_mul_left _ (Submodule.finrank_mono hle)))

/-- **Linear relations lift when `[K:ℚ] = 1`.** Under the hypotheses of the dependent rank bound
and `[K:ℚ] = 1`, every linear relation over `K` among the values `g_i(a)` is the value at `a` of a
linear relation over `K[X]` among the functions `g_i`. Applied to the monomials of a fixed degree
this is the lifting theorem for rational coefficients at a rational regular point. -/
theorem linear_relation_lifts_of_finrank_one {K : Type*} [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 1) (φ : K →+* ℂ)
    {ν : ℕ} (g : Fin ν → K⟦X⟧) (hE : ∀ j, IsEFunK (g j)) (T : K[X])
    (B : Matrix (Fin ν) (Fin ν) K[X])
    (hode : ∀ i, (T : K⟦X⟧) * PowerSeries.derivative (g i) = ∑ j, (B i j : K⟦X⟧) * g j)
    (a : K) (ha0 : a ≠ 0) (hTa : T.eval a ≠ 0) (hv : ∃ j, evalK φ (g j) (φ a) ≠ 0)
    (c : Fin ν → K) (hc : ∑ i, φ (c i) * evalK φ (g i) (φ a) = 0) :
    ∃ ℓ : Fin ν → K[X], Rform g ℓ = 0 ∧ ∀ i, (ℓ i).eval a = c i := by
  classical
  obtain ⟨μ, C, E, A, hgE, hli, hodeh, -⟩ := exists_free_basis_same_T g T B hode
  have hEh : ∀ j, IsEFunK (Rform g (C j)) := fun j => IsEFunK.Rform hE (C j)
  have hvh : ∃ j, evalK φ (Rform g (C j)) (φ a) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨i, hi⟩ := hv
    apply hi
    rw [hgE i, evalK_Rform_at φ hEh]
    exact Finset.sum_eq_zero fun j _ => by rw [hcon j, mul_zero]
  have h1 := siegel_shidlovskii_rank_K φ (fun j => Rform g (C j)) hEh T A hodeh hli a ha0 hTa hvh
  rw [hd, one_mul] at h1
  -- the values of the basis are linearly independent over `φ(K)`
  have hind : LinearIndependent φ.fieldRange (fun j => evalK φ (Rform g (C j)) (φ a)) := by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
    refine le_antisymm h1 ?_
    have h2 := finrank_range_le_card (R := φ.fieldRange)
      (b := fun j => evalK φ (Rform g (C j)) (φ a))
    rwa [Fintype.card_fin] at h2
  -- `c E(a) = 0`
  have hcE : ∀ j, ∑ i, c i * (E i j).eval a = 0 := by
    have h3 : ∑ j, (⟨φ (∑ i, c i * (E i j).eval a), RingHom.mem_fieldRange.mpr ⟨_, rfl⟩⟩ :
        φ.fieldRange) • evalK φ (Rform g (C j)) (φ a) = 0 := by
      rw [← hc]
      have h4 : ∀ i, evalK φ (g i) (φ a) =
          ∑ j, φ ((E i j).eval a) * evalK φ (Rform g (C j)) (φ a) := by
        intro i
        conv_lhs => rw [hgE i]
        exact evalK_Rform_at φ hEh (E i) a
      simp_rw [h4, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      change φ (∑ i, c i * (E i j).eval a) * _ = _
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, mul_assoc]
    intro j
    have h5 := Fintype.linearIndependent_iff.mp hind _ h3 j
    exact (map_eq_zero φ).mp (congrArg Subtype.val h5)
  -- the lift `ℓ = c (1 - E C)`
  refine ⟨fun i => Polynomial.C (c i) - ∑ j, (∑ k, Polynomial.C (c k) * E k j) * C j i, ?_, ?_⟩
  · have h6 : ∀ k, g k = ∑ j, ((E k j : K[X]) : K⟦X⟧) * Rform g (C j) := fun k => hgE k
    have hcoe : ∀ i,
        ((Polynomial.C (c i) - ∑ j, (∑ k, Polynomial.C (c k) * E k j) * C j i : K[X]) : K⟦X⟧) *
          g i = ((Polynomial.C (c i) : K[X]) : K⟦X⟧) * g i -
          ∑ j, (∑ k, ((Polynomial.C (c k) : K[X]) : K⟦X⟧) * ((E k j : K[X]) : K⟦X⟧)) *
            (((C j i : K[X]) : K⟦X⟧) * g i) := by
      intro i
      have e1 : ((∑ j, (∑ k, Polynomial.C (c k) * E k j) * C j i : K[X]) : K⟦X⟧) =
          ∑ j, (∑ k, ((Polynomial.C (c k) : K[X]) : K⟦X⟧) * ((E k j : K[X]) : K⟦X⟧)) *
            ((C j i : K[X]) : K⟦X⟧) := by
        rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, map_sum]
        simp only [map_mul, Polynomial.coeToPowerSeries.ringHom_apply]
      rw [Polynomial.coe_sub, e1, sub_mul, Finset.sum_mul]
      simp only [mul_assoc]
    have hfin : ∑ k, ((Polynomial.C (c k) : K[X]) : K⟦X⟧) * g k =
        ∑ j, (∑ k, ((Polynomial.C (c k) : K[X]) : K⟦X⟧) * ((E k j : K[X]) : K⟦X⟧)) *
          Rform g (C j) := by
      calc ∑ k, ((Polynomial.C (c k) : K[X]) : K⟦X⟧) * g k
          = ∑ k, ((Polynomial.C (c k) : K[X]) : K⟦X⟧) *
              ∑ j, ((E k j : K[X]) : K⟦X⟧) * Rform g (C j) :=
            Finset.sum_congr rfl fun k _ => by rw [← h6 k]
        _ = ∑ k, ∑ j, ((Polynomial.C (c k) : K[X]) : K⟦X⟧) * ((E k j : K[X]) : K⟦X⟧) *
              Rform g (C j) := by simp only [Finset.mul_sum, mul_assoc]
        _ = ∑ j, ∑ k, ((Polynomial.C (c k) : K[X]) : K⟦X⟧) * ((E k j : K[X]) : K⟦X⟧) *
              Rform g (C j) := Finset.sum_comm
        _ = _ := by simp only [Finset.sum_mul]
    have hgoal : Rform g (fun i => Polynomial.C (c i) -
        ∑ j, (∑ k, Polynomial.C (c k) * E k j) * C j i) =
        ∑ i, ((Polynomial.C (c i) : K[X]) : K⟦X⟧) * g i -
          ∑ i, ∑ j, (∑ k, ((Polynomial.C (c k) : K[X]) : K⟦X⟧) * ((E k j : K[X]) : K⟦X⟧)) *
            (((C j i : K[X]) : K⟦X⟧) * g i) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => hcoe i
    rw [hgoal, sub_eq_zero, Finset.sum_comm, hfin]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]
    rfl
  · intro i
    rw [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_finsetSum, sub_eq_self]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
    rw [hcE j, zero_mul]

/- The O3 controls use `exp X` over `ℚ`, which is `expMulPS 1`. -/

private lemma exp_eq_expMulPS_one : PowerSeries.exp ℚ = expMulPS (1 : ℚ) := by
  ext n
  simp [expMulPS, PowerSeries.coeff_exp]

private lemma isEFunK_exp_rat : IsEFunK (PowerSeries.exp ℚ) := by
  rw [exp_eq_expMulPS_one]
  exact isEFunK_expMulPS 1

private lemma evalK_exp_rat (z : ℂ) :
    evalK (algebraMap ℚ ℂ) (PowerSeries.exp ℚ) z = Complex.exp z := by
  rw [exp_eq_expMulPS_one, evalK_expMulPS, map_one, one_mul]

private lemma evalK_X_sub_one_mul_exp_one :
    evalK (algebraMap ℚ ℂ) (((Polynomial.X - 1 : ℚ[X]) : ℚ⟦X⟧) * PowerSeries.exp ℚ) 1 = 0 := by
  rw [evalK_mul _ (isEFunK_coe _) isEFunK_exp_rat, evalK_coe]
  simp

/-- The regularity hypothesis `T(a) ≠ 0` is necessary for the dependent rank bound: the single
function `(X - 1) exp X` solves `(X - 1) y' = X y`, is not zero, and vanishes at `1`. -/
theorem o3_rank_needs_regular_point :
    IsEFunK (((Polynomial.X - 1 : ℚ[X]) : ℚ⟦X⟧) * PowerSeries.exp ℚ) ∧
      (((Polynomial.X - 1 : ℚ[X]) : ℚ⟦X⟧) *
        PowerSeries.derivative (((Polynomial.X - 1 : ℚ[X]) : ℚ⟦X⟧) * PowerSeries.exp ℚ) =
        ((Polynomial.X : ℚ[X]) : ℚ⟦X⟧) * (((Polynomial.X - 1 : ℚ[X]) : ℚ⟦X⟧) * PowerSeries.exp ℚ)) ∧
      evalK (algebraMap ℚ ℂ) (((Polynomial.X - 1 : ℚ[X]) : ℚ⟦X⟧) * PowerSeries.exp ℚ) 1 = 0 ∧
      ((Polynomial.X - 1 : ℚ[X]) : ℚ⟦X⟧) * PowerSeries.exp ℚ ≠ 0 := by
  refine ⟨(isEFunK_coe _).mul isEFunK_exp_rat, ?_, evalK_X_sub_one_mul_exp_one, ?_⟩
  · have hd : PowerSeries.derivative (PowerSeries.exp ℚ) = PowerSeries.exp ℚ := by
      rw [exp_eq_expMulPS_one, derivative_expMulPS, map_one, one_mul]
    rw [Derivation.leibniz, PowerSeries.derivative_coe, hd, smul_eq_mul, smul_eq_mul]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_one,
      sub_zero, Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_one]
    ring
  · refine mul_ne_zero ?_ ?_
    · rw [Ne, Polynomial.coe_eq_zero_iff, sub_eq_zero]
      intro h
      have h2 := congrArg (Polynomial.eval (0 : ℚ)) h
      simp at h2
    · intro h
      have h2 := congrArg PowerSeries.constantCoeff h
      simp at h2

/-- A sub-family that is a `K(z)`-basis of the span need not have independent values: in
`(exp X, (X - 1) exp X)` with `T = 1` the second function alone has value `0` at the regular
point `1`. The rank bound must be stated for combinations, not for a chosen sub-family. -/
theorem o3_subfamily_value_vanishes :
    evalK (algebraMap ℚ ℂ) (((Polynomial.X - 1 : ℚ[X]) : ℚ⟦X⟧) * PowerSeries.exp ℚ) 1 = 0 ∧
      evalK (algebraMap ℚ ℂ) (PowerSeries.exp ℚ) 1 ≠ 0 := by
  refine ⟨evalK_X_sub_one_mul_exp_one, ?_⟩
  rw [evalK_exp_rat]
  exact Complex.exp_ne_zero 1

end

end PiTower.Round8NfDependentRank
