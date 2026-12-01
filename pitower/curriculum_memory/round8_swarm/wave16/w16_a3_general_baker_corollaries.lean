import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Algebraic.Basic
import PiTower.Verified.Round8BakerGeneralN

/-
General `n`-logarithm Baker corollaries over `ℂ` without a `ℚ`-linear-independence hypothesis on `lam`:
1. Homogeneous linear forms in logarithms (`baker_linear_form_transcendental`),
2. Exponentials of inhomogeneous linear forms (`baker_exp_linear_form_transcendental`),
3. Products of algebraic powers (`baker_pow_product_transcendental`),
4. Required O3 controls for `β₀ = 0` and `ℚ`-linearly dependent `β`.
-/

namespace PiTower.Staging.W16A3GeneralBakerCorollaries

open PiTower.BarrierSchanuelDefectAndEulerGs
open PiTower.Round8BakerGeneralN

/- Section 1: Gate 1 Rational-Basis Extraction -/

private theorem exists_rat_basis_of_fin {n : ℕ} (lam : Fin n → ℂ) :
    ∃ (k : ℕ) (ι : Fin k → Fin n) (c : Fin n → Fin k → ℚ),
      Function.Injective ι ∧
      LinearIndependent ℚ (lam ∘ ι) ∧
      (∀ i : Fin n, lam i = ∑ j : Fin k, (c i j : ℂ) * lam (ι j)) := by
  classical
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℚ (Set.range lam)
  have hs_fin : s.Finite := (Set.finite_range lam).subset hs_sub
  let sFin : Finset ℂ := hs_fin.toFinset
  let k : ℕ := sFin.card
  let e : Fin k ≃ sFin := sFin.equivFin.symm
  have he_mem : ∀ j : Fin k, (e j : ℂ) ∈ Set.range lam := fun j =>
    hs_sub (hs_fin.mem_toFinset.mp (e j).2)
  let ι : Fin k → Fin n := fun j => Classical.choose (he_mem j)
  have hι_eq : ∀ j : Fin k, lam (ι j) = (e j : ℂ) := fun j =>
    Classical.choose_spec (he_mem j)
  have hι_inj : Function.Injective ι := by
    intro a b hab
    have hval : (e a : ℂ) = (e b : ℂ) := by rw [← hι_eq a, ← hι_eq b, hab]
    exact e.injective (Subtype.ext hval)
  have hli : LinearIndependent ℚ (lam ∘ ι) := by
    let g : Fin k → s := fun j => ⟨(e j : ℂ), hs_fin.mem_toFinset.mp (e j).2⟩
    have hg_inj : Function.Injective g := by
      intro a b hab
      exact e.injective (Subtype.ext (congrArg (fun z : s => (z : ℂ)) hab))
    have hcomp : LinearIndependent ℚ (fun j : Fin k => ((g j : s) : ℂ)) :=
      hs_li.comp g hg_inj
    convert hcomp using 1
    ext j
    exact hι_eq j
  have hrange_eq : Set.range (lam ∘ ι) = s := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      rw [Function.comp_apply, hι_eq]
      exact hs_fin.mem_toFinset.mp (e j).2
    · intro hx
      have hx' : x ∈ sFin := hs_fin.mem_toFinset.mpr hx
      refine ⟨e.symm ⟨x, hx'⟩, ?_⟩
      rw [Function.comp_apply, hι_eq, Equiv.apply_symm_apply]
  have hcoord : ∀ i : Fin n, ∃ ci : Fin k → ℚ, lam i = ∑ j : Fin k, (ci j : ℂ) * lam (ι j) := by
    intro i
    have hmem : lam i ∈ Submodule.span ℚ (Set.range (lam ∘ ι)) := by
      rw [hrange_eq, hs_span]
      exact Submodule.subset_span ⟨i, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun ℚ] at hmem
    obtain ⟨ci, hci⟩ := hmem
    refine ⟨ci, ?_⟩
    simpa [Rat.smul_def] using hci.symm
  refine ⟨k, ι, fun i => Classical.choose (hcoord i), hι_inj, hli,
    fun i => Classical.choose_spec (hcoord i)⟩

private theorem coord_at_basis_self {k : ℕ} {v : Fin k → ℂ} (hli : LinearIndependent ℚ v)
    {c : Fin k → ℚ} {j₀ : Fin k} (h : v j₀ = ∑ j : Fin k, (c j : ℂ) * v j) :
    c j₀ = 1 := by
  rw [Fintype.linearIndependent_iff] at hli
  let d : Fin k → ℚ := fun j => c j - if j = j₀ then 1 else 0
  have hd : ∑ j : Fin k, d j • v j = 0 := by
    have h1 : (∑ j : Fin k, (c j : ℂ) * v j) - ∑ j : Fin k, (if j = j₀ then (1 : ℂ) else 0) * v j = 0 := by
      rw [← h]
      have h2 : ∑ j : Fin k, (if j = j₀ then (1 : ℂ) else 0) * v j = v j₀ := by
        simp [Finset.sum_ite_eq']
      rw [h2, sub_self]
    convert h1 using 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [d]
    rw [Rat.smul_def]
    split_ifs <;> push_cast <;> ring
  have hd0 := hli d hd j₀
  dsimp only [d] at hd0
  simp only [↓reduceIte, sub_eq_zero] at hd0
  exact hd0

private theorem linear_form_basis_eq {n k : ℕ} (lam β : Fin n → ℂ)
    (hβ : ∀ i, IsAlgebraic ℚ (β i)) (ι : Fin k → Fin n) (c : Fin n → Fin k → ℚ)
    (hcomb : ∀ i : Fin n, lam i = ∑ j : Fin k, (c i j : ℂ) * lam (ι j)) :
    let qb := algebraicClosure ℚ ℂ
    let βbar : Fin n → ↥qb := fun i => ⟨β i, mem_algebraicClosure_iff.mpr (hβ i)⟩
    let β'bar : Fin k → ↥qb := fun j => ∑ i : Fin n, βbar i * (c i j : ↥qb)
    ∑ i : Fin n, β i * lam i = ∑ j : Fin k, (β'bar j : ℂ) * lam (ι j) := by
  intro qb βbar β'bar
  calc ∑ i : Fin n, β i * lam i
      = ∑ i : Fin n, β i * ∑ j : Fin k, (c i j : ℂ) * lam (ι j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hcomb i]
    _ = ∑ i : Fin n, ∑ j : Fin k, (β i * (c i j : ℂ)) * lam (ι j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j : Fin k, ∑ i : Fin n, (β i * (c i j : ℂ)) * lam (ι j) := Finset.sum_comm
    _ = ∑ j : Fin k, (β'bar j : ℂ) * lam (ι j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_mul]
        congr 1
        dsimp only [β'bar, βbar]
        push_cast
        rfl

/- Section 2: General Baker Corollaries for Arbitrary `n` -/

/-- Transcendence of a nonzero `ℚbar`-linear form in algebraic-exponential logarithms
without any `ℚ`-linear-independence hypothesis on `lam`. -/
theorem baker_linear_form_transcendental {n : ℕ} (lam β : Fin n → ℂ)
    (hlam : ∀ i, IsAlgebraic ℚ (Complex.exp (lam i)))
    (hβ : ∀ i, IsAlgebraic ℚ (β i))
    (hne : ∑ i, β i * lam i ≠ 0) :
    Transcendental ℚ (∑ i, β i * lam i) := by
  intro halg_sum
  obtain ⟨k, ι, c, _, hli, hcomb⟩ := exists_rat_basis_of_fin lam
  let qb := algebraicClosure ℚ ℂ
  let αbar : ↥qb := ⟨∑ i, β i * lam i, mem_algebraicClosure_iff.mpr halg_sum⟩
  let βbar : Fin n → ↥qb := fun i => ⟨β i, mem_algebraicClosure_iff.mpr (hβ i)⟩
  let β'bar : Fin k → ↥qb := fun j => ∑ i : Fin n, βbar i * (c i j : ↥qb)
  have hsum_eq : ∑ i : Fin n, β i * lam i = ∑ j : Fin k, (β'bar j : ℂ) * lam (ι j) :=
    linear_form_basis_eq lam β hβ ι c hcomb
  have hB := satisfiesBaker_complex (lam ∘ ι) hli (fun j => hlam (ι j))
  let coeffs : Fin (k + 1) → ↥qb := Fin.cons (-αbar) β'bar
  have hlin_rel : ∑ j : Fin (k + 1),
      coeffs j • (Fin.cons (1 : ℂ) (lam ∘ ι) : Fin (k + 1) → ℂ) j = 0 := by
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [coeffs, Fin.cons_succ, Algebra.smul_def]
    change -(αbar : ℂ) * 1 + ∑ j : Fin k, (β'bar j : ℂ) * lam (ι j) = 0
    rw [mul_one, ← hsum_eq]
    dsimp only [αbar]
    ring
  have hzero := Fintype.linearIndependent_iff.mp hB coeffs hlin_rel 0
  dsimp only [coeffs] at hzero
  rw [Fin.cons_zero, neg_eq_zero] at hzero
  have hα0 : (αbar : ℂ) = 0 := congrArg (fun x : ↥qb => (x : ℂ)) hzero
  exact hne hα0

/-- Transcendence of `exp (β₀ + ∑ i, β i * lam i)` for algebraic `β₀ ≠ 0`, `β i`,
and algebraic `exp (lam i)`, without any `ℚ`-linear-independence hypothesis on `lam`. -/
theorem baker_exp_linear_form_transcendental {n : ℕ} (lam β : Fin n → ℂ) (β₀ : ℂ)
    (hlam : ∀ i, IsAlgebraic ℚ (Complex.exp (lam i)))
    (hβ : ∀ i, IsAlgebraic ℚ (β i))
    (hβ₀ : IsAlgebraic ℚ β₀)
    (hne : β₀ ≠ 0) :
    Transcendental ℚ (Complex.exp (β₀ + ∑ i, β i * lam i)) := by
  intro hexp_alg
  let lam_ext : Fin (n + 1) → ℂ := Fin.cons (β₀ + ∑ i, β i * lam i) lam
  let β_ext : Fin (n + 1) → ℂ := Fin.cons (1 : ℂ) (fun i => -β i)
  have hlam_ext : ∀ j, IsAlgebraic ℚ (Complex.exp (lam_ext j)) :=
    Fin.cases hexp_alg hlam
  have hβ_ext : ∀ j, IsAlgebraic ℚ (β_ext j) :=
    Fin.cases isAlgebraic_one (fun i => (hβ i).neg)
  have hsum_ext : ∑ j : Fin (n + 1), β_ext j * lam_ext j = β₀ := by
    rw [Fin.sum_univ_succ]
    simp only [lam_ext, β_ext, Fin.cons_zero, Fin.cons_succ, one_mul, neg_mul,
      Finset.sum_neg_distrib]
    abel
  have htrans := baker_linear_form_transcendental lam_ext β_ext hlam_ext hβ_ext
    (by rw [hsum_ext]; exact hne)
  rw [hsum_ext] at htrans
  exact htrans hβ₀

/-- Transcendence of `exp (∑ i, β i * lam i)` when `exp (lam i)` are algebraic,
`lam i ≠ 0`, `β i` are algebraic, `(1, β)` is `ℚ`-linearly independent, and `1 ≤ n`. -/
theorem baker_pow_product_transcendental {n : ℕ} (lam β : Fin n → ℂ)
    (hlam : ∀ i, IsAlgebraic ℚ (Complex.exp (lam i)))
    (hlam0 : ∀ i, lam i ≠ 0)
    (hβ : ∀ i, IsAlgebraic ℚ (β i))
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℂ) β : Fin (n + 1) → ℂ))
    (hn : 1 ≤ n) :
    Transcendental ℚ (Complex.exp (∑ i, β i * lam i)) := by
  intro hexp_alg
  let lam_new : ℂ := ∑ i : Fin n, β i * lam i
  obtain ⟨k, ι, c, _, hli_ι, hcomb⟩ := exists_rat_basis_of_fin lam
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := Nat.eq_zero_of_not_pos hk0
    subst hk_eq
    have h0 : lam ⟨0, hn⟩ = 0 := by simpa using hcomb ⟨0, hn⟩
    exact hlam0 ⟨0, hn⟩ h0
  let j₀ : Fin k := ⟨0, hk_pos⟩
  let qb := algebraicClosure ℚ ℂ
  let βbar : Fin n → ↥qb := fun i => ⟨β i, mem_algebraicClosure_iff.mpr (hβ i)⟩
  let β'bar : Fin k → ↥qb := fun j => ∑ i : Fin n, βbar i * (c i j : ↥qb)
  have hlam_new_eq : lam_new = ∑ j : Fin k, (β'bar j : ℂ) * lam (ι j) :=
    linear_form_basis_eq lam β hβ ι c hcomb
  let lam_ext : Fin (k + 1) → ℂ := Fin.cons lam_new (lam ∘ ι)
  by_cases hli_ext : LinearIndependent ℚ lam_ext
  · have hexp_ext : ∀ j : Fin (k + 1), IsAlgebraic ℚ (Complex.exp (lam_ext j)) :=
      Fin.cases hexp_alg (fun j => hlam (ι j))
    have hB := satisfiesBaker_complex lam_ext hli_ext hexp_ext
    let c_ext : Fin (k + 2) → ↥qb := Fin.cons (0 : ↥qb) (Fin.cons (-1 : ↥qb) β'bar)
    have hrel : ∑ j : Fin (k + 2),
        c_ext j • (Fin.cons (1 : ℂ) lam_ext : Fin (k + 2) → ℂ) j = 0 := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [c_ext, lam_ext, Fin.cons_zero, Fin.cons_succ, Algebra.smul_def,
        map_zero, map_neg, map_one, zero_mul, zero_add]
      change -(1 : ℂ) * lam_new + ∑ j : Fin k, (β'bar j : ℂ) * lam (ι j) = 0
      rw [← hlam_new_eq]
      ring
    have hzero := Fintype.linearIndependent_iff.mp hB c_ext hrel 1
    simp [c_ext] at hzero
  · rw [Fintype.not_linearIndependent_iff] at hli_ext
    obtain ⟨g, hg_sum, j_nz, hj_nz⟩ := hli_ext
    rw [Fin.sum_univ_succ] at hg_sum
    simp only [lam_ext, Fin.cons_zero, Fin.cons_succ] at hg_sum
    have hg0 : g 0 ≠ 0 := by
      intro hg0_eq
      rw [hg0_eq, zero_smul, zero_add] at hg_sum
      have hg_succ : ∀ j : Fin k, g j.succ = 0 :=
        Fintype.linearIndependent_iff.mp hli_ι (fun j => g j.succ) (by simpa using hg_sum)
      refine hj_nz ?_
      refine Fin.cases hg0_eq (fun j => hg_succ j) j_nz
    let r : Fin k → ℚ := fun j => -g j.succ / g 0
    have hg0_C : (g 0 : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hg0
    have hlam_new_rat : lam_new = ∑ j : Fin k, (r j : ℂ) * lam (ι j) := by
      have hC : (g 0 : ℂ) * lam_new + ∑ j : Fin k, (g j.succ : ℂ) * lam (ι j) = 0 := by
        simpa [Rat.smul_def] using hg_sum
      have hmul : (g 0 : ℂ) * lam_new = (g 0 : ℂ) * ∑ j : Fin k, (r j : ℂ) * lam (ι j) := by
        have hsum_r : (g 0 : ℂ) * ∑ j : Fin k, (r j : ℂ) * lam (ι j) =
            -(∑ j : Fin k, (g j.succ : ℂ) * lam (ι j)) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [r]
          push_cast
          field_simp [hg0_C]
        rw [hsum_r]
        linear_combination hC
      exact mul_left_cancel₀ hg0_C hmul
    have hB := satisfiesBaker_complex (lam ∘ ι) hli_ι (fun j => hlam (ι j))
    let coeff : Fin k → ↥qb := fun j => β'bar j - (r j : ↥qb)
    let c_sub : Fin (k + 1) → ↥qb := Fin.cons (0 : ↥qb) coeff
    have hrel : ∑ j : Fin (k + 1),
        c_sub j • (Fin.cons (1 : ℂ) (lam ∘ ι) : Fin (k + 1) → ℂ) j = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [c_sub, Fin.cons_zero, Fin.cons_succ, Algebra.smul_def, map_zero,
        zero_mul, zero_add]
      calc ∑ j : Fin k, (coeff j : ℂ) * lam (ι j)
          = ∑ j : Fin k, ((β'bar j : ℂ) * lam (ι j) - (r j : ℂ) * lam (ι j)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [coeff, sub_mul]
        _ = (∑ j : Fin k, (β'bar j : ℂ) * lam (ι j)) - ∑ j : Fin k, (r j : ℂ) * lam (ι j) := by
            rw [Finset.sum_sub_distrib]
        _ = lam_new - lam_new := by rw [← hlam_new_eq, ← hlam_new_rat]
        _ = 0 := sub_self lam_new
    have hzero := Fintype.linearIndependent_iff.mp hB c_sub hrel j₀.succ
    dsimp only [c_sub] at hzero
    rw [Fin.cons_succ] at hzero
    have hzero_C : (coeff j₀ : ℂ) = 0 := congrArg (fun x : ↥qb => (x : ℂ)) hzero
    have hc_eq : (coeff j₀ : ℂ) = (∑ i : Fin n, (c i j₀ : ℂ) * β i) - (r j₀ : ℂ) := by
      dsimp only [coeff, β'bar, βbar]
      push_cast
      refine congrArg (· - (r j₀ : ℂ)) (Finset.sum_congr rfl fun i _ => ?_)
      ring
    let qrat : Fin (n + 1) → ℚ := Fin.cons (-r j₀) (fun i => c i j₀)
    have hrat_rel : ∑ q ∈ Finset.univ,
        qrat q • (Fin.cons (1 : ℂ) β : Fin (n + 1) → ℂ) q = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [qrat, Fin.cons_zero, Fin.cons_succ, Rat.smul_def, mul_one]
      push_cast
      linear_combination hzero_C - hc_eq
    have hc_self_zero := Fintype.linearIndependent_iff.mp hli qrat hrat_rel (ι j₀).succ
    dsimp only [qrat] at hc_self_zero
    rw [Fin.cons_succ] at hc_self_zero
    have hc_self_one : c (ι j₀) j₀ = 1 := coord_at_basis_self hli_ι (hcomb (ι j₀))
    rw [hc_self_one] at hc_self_zero
    exact one_ne_zero hc_self_zero

/- Section 3: O3 Controls -/

private theorem isAlgebraic_exp_complex_log_two :
    IsAlgebraic ℚ (Complex.exp (Complex.log 2)) := by
  rw [Complex.exp_log (by norm_num)]
  simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (2 : ℚ)

private theorem complex_log_two_ne_zero : Complex.log 2 ≠ 0 := by
  intro h
  have h2 := congrArg Complex.exp h
  rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2
  norm_num at h2

private theorem isAlgebraic_sqrt_two_complex : IsAlgebraic ℚ ((Real.sqrt 2 : ℝ) : ℂ) := by
  refine IsAlgebraic.of_pow (n := 2) two_pos ?_
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (2 : ℚ)

/-- O3 control for `baker_exp_linear_form_transcendental`: when `β₀ = 0` at `n = 1`,
`lam = ![Complex.log 2]`, `β = ![1]`, the exponential evaluates to `2`, which is algebraic. -/
theorem o3_baker_exp_linear_form_fails_at_beta0_zero :
    let lam : Fin 1 → ℂ := ![Complex.log 2]
    let β : Fin 1 → ℂ := ![1]
    let β₀ : ℂ := 0
    (∀ i, IsAlgebraic ℚ (Complex.exp (lam i))) ∧
      (∀ i, IsAlgebraic ℚ (β i)) ∧
      IsAlgebraic ℚ β₀ ∧
      Complex.exp (β₀ + ∑ i, β i * lam i) = 2 ∧
      IsAlgebraic ℚ (Complex.exp (β₀ + ∑ i, β i * lam i)) := by
  intro lam β β₀
  refine ⟨?_, ?_, isAlgebraic_zero, ?_, ?_⟩
  · intro i
    fin_cases i
    exact isAlgebraic_exp_complex_log_two
  · intro i
    fin_cases i
    exact isAlgebraic_one
  · have hsum : β₀ + ∑ i : Fin 1, β i * lam i = Complex.log 2 := by
      simp [lam, β, β₀]
    rw [hsum, Complex.exp_log (by norm_num)]
  · have hsum : β₀ + ∑ i : Fin 1, β i * lam i = Complex.log 2 := by
      simp [lam, β, β₀]
    rw [hsum]
    exact isAlgebraic_exp_complex_log_two

/-- O3 control for `baker_pow_product_transcendental`: when `(1, β)` is `ℚ`-linearly dependent
at `n = 2`, `lam = ![Complex.log 2, Complex.log 2]`, `β = ![(Real.sqrt 2 : ℂ), -(Real.sqrt 2 : ℂ)]`,
the exponential evaluates to `1`, which is algebraic. -/
theorem o3_baker_pow_product_fails_at_linear_dependent_beta :
    let lam : Fin 2 → ℂ := ![Complex.log 2, Complex.log 2]
    let β : Fin 2 → ℂ := ![(Real.sqrt 2 : ℂ), -(Real.sqrt 2 : ℂ)]
    (∀ i, IsAlgebraic ℚ (Complex.exp (lam i))) ∧
      (∀ i, lam i ≠ 0) ∧
      (∀ i, IsAlgebraic ℚ (β i)) ∧
      ¬ LinearIndependent ℚ (Fin.cons (1 : ℂ) β : Fin 3 → ℂ) ∧
      Complex.exp (∑ i, β i * lam i) = 1 ∧
      IsAlgebraic ℚ (Complex.exp (∑ i, β i * lam i)) := by
  intro lam β
  have hsum : ∑ i : Fin 2, β i * lam i = 0 := by
    rw [Fin.sum_univ_two]
    simp [lam, β]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> exact isAlgebraic_exp_complex_log_two
  · intro i
    fin_cases i <;> exact complex_log_two_ne_zero
  · intro i
    fin_cases i
    · exact isAlgebraic_sqrt_two_complex
    · exact isAlgebraic_sqrt_two_complex.neg
  · intro hli
    have hzero := Fintype.linearIndependent_iff.mp hli ![0, (1 : ℚ), (1 : ℚ)] (by
      rw [Fin.sum_univ_three]
      simp [β]) 1
    simp at hzero
  · rw [hsum, Complex.exp_zero]
  · rw [hsum, Complex.exp_zero]
    exact isAlgebraic_one

end PiTower.Staging.W16A3GeneralBakerCorollaries
