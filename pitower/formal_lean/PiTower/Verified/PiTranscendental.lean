import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.RingTheory.MvPolynomial.Symmetric.Eval
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.FloorPow
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Unconditional Proof of the Transcendence of `Real.pi` (`PiTower.Verified.PiTranscendental`)

Proves `Transcendental ℚ Real.pi` unconditionally (fully machine-checked in Lean 4)
by combining Mathlib's `LindemannWeierstrass.exp_polynomial_approx`,
`MvPolynomial.symmetricSubalgebra.aevalMultiset_map_aroots_mem_range_algebraMap`,
and `Polynomial.pow_smul_sum_map_aroots_aeval_mem_range_algebraMap` with Euler's
identity `Complex.exp (Real.pi * Complex.I) = -1`.
-/

namespace PiTower

open scoped Polynomial Nat
open Polynomial Complex

/-- Given a nonzero integer polynomial `P`, there exists a nonzero integer polynomial `Q`
whose complex root multiset equals the multiset of all subset sums of `P.aroots ℂ`. -/
theorem exists_subset_sum_poly (P : ℤ[X]) (hP : P ≠ 0) :
    ∃ Q : ℤ[X], Q ≠ 0 ∧
      Q.aroots ℂ =
        (Finset.univ : Finset (Finset (Fin (P.aroots ℂ).card))).val.map
          (fun s => ∑ i ∈ s, ((P.aroots ℂ).toList.get ⟨i.1, by simp [i.2]⟩)) := by
  classical
  let d := (P.aroots ℂ).card
  let σ := Fin d
  let α : σ → ℂ := fun i => (P.aroots ℂ).toList.get ⟨i.1, by simp [d, i.2]⟩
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
  -- Universal polynomial in `(MvPolynomial σ ℤ)[X]` with roots `∑ i ∈ s, X i`.
  let Ψ : (MvPolynomial σ ℤ)[X] :=
    ∏ s : Finset σ, (Polynomial.X - Polynomial.C (∑ i ∈ s, MvPolynomial.X i))
  -- Every permutation of `σ` fixes `Ψ`, hence every coefficient of `Ψ` is symmetric.
  have hΨ_symm : ∀ j : ℕ, (Ψ.coeff j).IsSymmetric := by
    intro j e
    have hmap : Ψ.map (MvPolynomial.rename e).toRingHom = Ψ := by
      simp only [Ψ, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      have hterm : ∀ s : Finset σ,
          ((Polynomial.X : (MvPolynomial σ ℤ)[X]) -
            Polynomial.C ((MvPolynomial.rename e).toRingHom (∑ i ∈ s, (MvPolynomial.X i : MvPolynomial σ ℤ)))) =
          ((Polynomial.X : (MvPolynomial σ ℤ)[X]) -
            Polynomial.C (∑ i ∈ s.map e.toEmbedding, (MvPolynomial.X i : MvPolynomial σ ℤ))) := by
        intro s
        congr 2
        simp [Finset.sum_map]
      simp_rw [hterm]
      exact Equiv.prod_comp (Equiv.finsetCongr e)
        (fun s : Finset σ => Polynomial.X - Polynomial.C (∑ i ∈ s, MvPolynomial.X i))
    have hcoeff := congrArg (fun p => p.coeff j) hmap
    simpa [Polynomial.coeff_map] using hcoeff
  -- Evaluating `Ψ` at `a • α` yields a complex polynomial whose coefficients are integers.
  let evalHom : MvPolynomial σ ℤ →+* ℂ := (MvPolynomial.aeval (fun i : σ => (a : ℂ) * α i)).toRingHom
  let R_C : ℂ[X] := Ψ.map evalHom
  have hR_C_eq : R_C = ∏ s : Finset σ, (Polynomial.X - Polynomial.C ((a : ℂ) * ∑ i ∈ s, α i)) := by
    simp only [R_C, Ψ, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    refine Finset.prod_congr rfl fun s _ => ?_
    congr 2
    simp [evalHom, Finset.mul_sum]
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
  -- Assemble the integer polynomial `R : ℤ[X]` whose map to `ℂ[X]` is `R_C`.
  let R : ℤ[X] := ∑ j ∈ Finset.range (R_C.natDegree + 1),
    Polynomial.monomial j (Classical.choose (hR_coeff_int j))
  have hR_map : R.map (algebraMap ℤ ℂ) = R_C := by
    rw [Polynomial.map_sum]
    conv_rhs => rw [Polynomial.as_sum_range R_C]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.map_monomial]
    congr 1
    exact Classical.choose_spec (hR_coeff_int j)
  -- Unscale `X ↦ a * X` to recover roots `∑ i ∈ s, α i`.
  let Q : ℤ[X] := R.comp (Polynomial.C a * Polynomial.X)
  have hQ_map : Q.map (algebraMap ℤ ℂ) =
      Polynomial.C ((a : ℂ) ^ Fintype.card (Finset σ)) *
        ∏ s : Finset σ, (Polynomial.X - Polynomial.C (∑ i ∈ s, α i)) := by
    rw [show Q.map (algebraMap ℤ ℂ) =
        (R.map (algebraMap ℤ ℂ)).comp (Polynomial.C (a : ℂ) * Polynomial.X) by
      simp [Q, Polynomial.map_comp]]
    rw [hR_map, hR_C_eq, Polynomial.prod_comp]
    have hfac : ∀ s : Finset σ,
        (Polynomial.X - Polynomial.C ((a : ℂ) * ∑ i ∈ s, α i)).comp
          (Polynomial.C (a : ℂ) * Polynomial.X) =
        Polynomial.C (a : ℂ) * (Polynomial.X - Polynomial.C (∑ i ∈ s, α i)) := by
      intro s
      simp [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, mul_sub]
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← map_pow]
  have hQ_map_ne : Q.map (algebraMap ℤ ℂ) ≠ 0 := by
    rw [hQ_map]
    refine mul_ne_zero (Polynomial.C_ne_zero.mpr (pow_ne_zero _ ha_ne_C)) ?_
    exact Finset.prod_ne_zero_iff.mpr fun s _ => Polynomial.X_sub_C_ne_zero _
  have hQ_ne : Q ≠ 0 := by
    intro h0
    apply hQ_map_ne
    simp [h0]
  refine ⟨Q, hQ_ne, ?_⟩
  rw [Polynomial.aroots_def, hQ_map]
  rw [Polynomial.roots_C_mul _ (pow_ne_zero _ ha_ne_C)]
  rw [Polynomial.roots_prod _ Finset.univ
    (Finset.prod_ne_zero_iff.mpr fun s _ => Polynomial.X_sub_C_ne_zero _)]
  simp_rw [Polynomial.roots_X_sub_C]
  simp only [Multiset.bind_singleton]
  rfl

/-- Unconditional transcendence of `Real.pi` over `ℚ`, proved from Mathlib's
`LindemannWeierstrass.exp_polynomial_approx` and Euler's identity `exp (π * I) = -1`. -/
theorem transcendental_pi : Transcendental ℚ Real.pi := by
  intro halg_pi
  -- Step 1: `Complex.I * Real.pi` is algebraic over `ℚ`.
  have halg_pi_C : IsAlgebraic ℚ (Real.pi : ℂ) := by
    rcases halg_pi with ⟨p, hp, hpeval⟩
    refine ⟨p, hp, ?_⟩
    have hcomp : Polynomial.aeval (Real.pi : ℂ) p = ((Polynomial.aeval Real.pi p : ℝ) : ℂ) := by
      simpa using (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℚ ℝ ℂ) Real.pi p)
    simp [hcomp, hpeval]
  have halg_I : IsAlgebraic ℚ Complex.I := by
    refine ⟨Polynomial.X ^ 2 + 1, by
      intro h0
      have := congrArg (fun p : ℚ[X] => p.eval 0) h0
      simp at this, ?_⟩
    simp
  have halg_Ipi : IsAlgebraic ℚ (Complex.I * (Real.pi : ℂ)) := halg_I.mul halg_pi_C
  -- Step 2: Obtain a nonzero integer polynomial `P : ℤ[X]` vanishing at `I * π`.
  have halg_Z : IsAlgebraic ℤ (Complex.I * (Real.pi : ℂ)) := by
    rcases halg_Ipi with ⟨p, hp, hpeval⟩
    -- Clear denominators of `p : ℚ[X]` directly via `Rat.den`.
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
    have heval_eq : Polynomial.aeval (Complex.I * (Real.pi : ℂ)) P =
        Polynomial.aeval (Complex.I * (Real.pi : ℂ)) (P.map (algebraMap ℤ ℚ)) := by
      rw [Polynomial.aeval_map_algebraMap]
    rw [heval_eq, hP_map, map_mul, hpeval, mul_zero]
  rcases halg_Z with ⟨P, hP_ne, hP_eval⟩
  -- Step 3: Build `Q : ℤ[X]` whose complex roots are all subset sums of `P.aroots ℂ`.
  obtain ⟨Q, hQ_ne, hQ_roots⟩ := exists_subset_sum_poly P hP_ne
  let d := (P.aroots ℂ).card
  let σ := Fin d
  let α : σ → ℂ := fun i => (P.aroots ℂ).toList.get ⟨i.1, by simp [d, i.2]⟩
  -- `I * π ∈ P.aroots ℂ`, hence `∏ i, (1 + exp (α i)) = 0`.
  have hIpi_mem : Complex.I * (Real.pi : ℂ) ∈ P.aroots ℂ := by
    rw [Polynomial.mem_aroots]
    exact ⟨hP_ne, hP_eval⟩
  have hprod_zero : (∏ i : σ, (1 + Complex.exp (α i))) = 0 := by
    have hmem_list : Complex.I * (Real.pi : ℂ) ∈ (P.aroots ℂ).toList :=
      Multiset.mem_toList.mpr hIpi_mem
    obtain ⟨i0, hi0_lt, hi0_eq⟩ := List.getElem_of_mem hmem_list
    have hi0_lt' : i0 < d := by simpa [d] using hi0_lt
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨i0, hi0_lt'⟩ : σ)) ?_
    have hα_eq : α ⟨i0, hi0_lt'⟩ = Complex.I * (Real.pi : ℂ) := hi0_eq
    rw [hα_eq, mul_comm, Complex.exp_pi_mul_I]
    ring
  -- Expand the product into the sum of exponentials over `Q.aroots ℂ`.
  have hQ_exp_sum : ((Q.aroots ℂ).map Complex.exp).sum = 0 := by
    rw [hQ_roots, Multiset.map_map]
    change (∑ s ∈ (Finset.univ : Finset (Finset σ)), Complex.exp (∑ i ∈ s, α i)) = 0
    have hexp : ∀ s : Finset σ, Complex.exp (∑ i ∈ s, α i) = ∏ i ∈ s, Complex.exp (α i) :=
      fun s => Complex.exp_sum s α
    simp_rw [hexp]
    rw [← Finset.powerset_univ, ← Finset.prod_one_add]
    exact hprod_zero
  -- Step 4: Factor `Q = X ^ m * f` with `m ≥ 1` and `f.eval 0 ≠ 0`.
  let m : ℕ := Q.rootMultiplicity 0
  have h0_mem_Q : (0 : ℂ) ∈ Q.aroots ℂ := by
    rw [hQ_roots, Multiset.mem_map]
    exact ⟨∅, Finset.mem_val.mpr (Finset.mem_univ _), by simp⟩
  have hm_pos : 0 < m := by
    have h0_root : Q.IsRoot 0 := by
      have hC : (Q.map (algebraMap ℤ ℂ)).eval 0 = 0 := (Polynomial.mem_roots'.mp h0_mem_Q).2
      rw [Polynomial.eval_zero_map] at hC
      exact Int.cast_eq_zero.mp hC
    exact (Polynomial.rootMultiplicity_pos hQ_ne).mpr h0_root
  obtain ⟨f, hf_eq⟩ : (Polynomial.X : ℤ[X]) ^ m ∣ Q := by
    have hd := Polynomial.pow_rootMultiplicity_dvd Q 0
    rwa [Polynomial.C_0, sub_zero] at hd
  have hf_ne : f ≠ 0 := by
    intro hf0
    apply hQ_ne
    simp [hf_eq, hf0]
  have hf_eval0 : f.eval 0 ≠ 0 := by
    intro h0
    have hXdvd : (Polynomial.X : ℤ[X]) ∣ f := by
      have h1 := Polynomial.dvd_iff_isRoot.mpr h0
      rwa [Polynomial.C_0, sub_zero] at h1
    rcases hXdvd with ⟨g, rfl⟩
    have hdvd : (Polynomial.X - Polynomial.C (0 : ℤ)) ^ (m + 1) ∣ Q := by
      rw [Polynomial.C_0, sub_zero]
      refine ⟨g, ?_⟩
      rw [hf_eq, pow_succ, mul_assoc]
    have hle := (Polynomial.le_rootMultiplicity_iff hQ_ne).mpr hdvd
    omega
  -- Split `Q.aroots ℂ = Multiset.replicate m 0 + f.aroots ℂ`.
  have hQ_roots_split : Q.aroots ℂ = Multiset.replicate m (0 : ℂ) + f.aroots ℂ := by
    rw [Polynomial.aroots_def, hf_eq, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
    have hmul_ne : (Polynomial.X : ℂ[X]) ^ m * f.map (algebraMap ℤ ℂ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
        ((Polynomial.map_ne_zero_iff (f := algebraMap ℤ ℂ) Int.cast_injective).mpr hf_ne)
    rw [Polynomial.roots_mul hmul_ne, Polynomial.roots_X_pow]
    simp [Multiset.nsmul_singleton, Polynomial.aroots_def]
  have hf_exp_sum : ((f.aroots ℂ).map Complex.exp).sum = -(m : ℂ) := by
    have h1 := hQ_exp_sum
    rw [hQ_roots_split, Multiset.map_add, Multiset.sum_add] at h1
    simp only [Multiset.map_replicate, Complex.exp_zero, Multiset.sum_replicate, nsmul_eq_mul,
      mul_one] at h1
    linear_combination h1
  -- Step 5: Apply `LindemannWeierstrass.exp_polynomial_approx` and symmetric integrality.
  obtain ⟨c, hc⟩ := LindemannWeierstrass.exp_polynomial_approx f hf_eval0
  let a_f : ℤ := f.leadingCoeff
  have ha_f_ne : a_f ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  let D_f : ℕ := f.natDegree
  let K : ℝ := (max |c| 1) * (max ‖(a_f : ℂ)‖ 1) ^ D_f
  have hK_nonneg : 0 ≤ K := by positivity
  -- Pick a sufficiently large prime `p` so that the upper bound `< 1` and `p ∤ a_f * m`.
  have htend : Filter.Tendsto (fun n : ℕ => ((f.aroots ℂ).card : ℝ) * K * (K ^ n / (n ! : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop K).const_mul
      (((f.aroots ℂ).card : ℝ) * K)
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      ((f.aroots ℂ).card : ℝ) * K * (K ^ n / (n ! : ℝ)) < 1 :=
    htend.eventually (gt_mem_nhds zero_lt_one)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  let B : ℕ := max (max (max (f.eval 0).natAbs m) a_f.natAbs) (N₀ + 2) + 1
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes B
  have hp_gt_eval0 : p > (f.eval 0).natAbs := by omega
  have hp_gt_m : p > m := by omega
  have hp_gt_af : p > a_f.natAbs := by omega
  have hp_ge_N0 : p - 1 ≥ N₀ := by omega
  obtain ⟨nₚ, hnₚ_ndvd, gₚ, hgₚ_deg, hgₚ_bound⟩ := hc p hp_gt_eval0 hp_prime
  -- Symmetric polynomial integrality: `a_f ^ (p * D_f) • ∑ r ∈ f.aroots ℂ, gₚ.aeval r ∈ ℤ`.
  have hsymm_int := Polynomial.pow_smul_sum_map_aroots_aeval_mem_range_algebraMap
    (R := ℤ) (A := ℂ) f gₚ a_f (p * D_f) dvd_rfl (hgₚ_deg.trans (Nat.sub_le _ _))
    (IsAlgClosed.splits _)
  rcases hsymm_int with ⟨kₚ, hkₚ⟩
  -- Define the target nonzero integer `Zₚ`.
  let Zₚ : ℤ := -(a_f ^ (p * D_f) * nₚ * (m : ℤ)) - (p : ℤ) * kₚ
  -- Prove `Zₚ ≠ 0` by checking `¬ (p : ℤ) ∣ Zₚ`.
  have hZₚ_ne : Zₚ ≠ 0 := by
    intro h0
    have hp_dvd_Z : (p : ℤ) ∣ Zₚ := by simp [h0]
    have hp_dvd_term : (p : ℤ) ∣ a_f ^ (p * D_f) * nₚ * (m : ℤ) := by
      have h1 : (p : ℤ) ∣ -(a_f ^ (p * D_f) * nₚ * (m : ℤ)) := by
        have hrew : -(a_f ^ (p * D_f) * nₚ * (m : ℤ)) = Zₚ + (p : ℤ) * kₚ := by ring
        rw [hrew]
        exact dvd_add hp_dvd_Z (dvd_mul_right _ _)
      exact dvd_neg.mp h1
    have hp_prime_Z : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
    have hcase1 := hp_prime_Z.dvd_or_dvd hp_dvd_term
    rcases hcase1 with h12 | hm_dvd
    · rcases hp_prime_Z.dvd_or_dvd h12 with haf_pow | hnp_dvd
      · have haf_dvd : (p : ℤ) ∣ a_f := hp_prime_Z.dvd_of_dvd_pow haf_pow
        have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr ha_f_ne) (Int.natCast_dvd.mp haf_dvd)
        omega
      · exact hnₚ_ndvd hnp_dvd
    · have hle := Nat.le_of_dvd hm_pos (Int.natCast_dvd_natCast.mp hm_dvd)
      omega
  -- Express `(Zₚ : ℂ)` as the scaled sum of the Lindemann-Weierstrass remainders.
  have hZₚ_eq : (Zₚ : ℂ) =
      (a_f : ℂ) ^ (p * D_f) *
        ((f.aroots ℂ).map (fun r => nₚ • Complex.exp r - p • Polynomial.aeval r gₚ)).sum := by
    have hsum_split :
        ((f.aroots ℂ).map (fun r => nₚ • Complex.exp r - p • Polynomial.aeval r gₚ)).sum =
        nₚ • ((f.aroots ℂ).map Complex.exp).sum - p • ((f.aroots ℂ).map (gₚ.aeval ·)).sum := by
      induction (f.aroots ℂ) using Multiset.induction with
      | empty => simp
      | cons r s ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, ih, smul_add]
        abel
    rw [hsum_split, hf_exp_sum, mul_sub]
    have h2 : (a_f : ℂ) ^ (p * D_f) * (p • ((f.aroots ℂ).map (gₚ.aeval ·)).sum) =
        (p : ℂ) * (kₚ : ℂ) := by
      have hkₚ' : (kₚ : ℂ) = a_f ^ (p * D_f) • ((f.aroots ℂ).map (gₚ.aeval ·)).sum := by
        simpa using hkₚ
      rw [hkₚ']
      simp [zsmul_eq_mul, nsmul_eq_mul]
      ring
    rw [h2]
    simp only [Zₚ, Int.cast_sub, Int.cast_neg, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      zsmul_eq_mul]
    ring
  -- Lower bound `1 ≤ ‖(Zₚ : ℂ)‖`.
  have hlow : (1 : ℝ) ≤ ‖(Zₚ : ℂ)‖ := by
    rw [Complex.norm_intCast]
    have hpos : (1 : ℤ) ≤ |Zₚ| := Int.one_le_abs hZₚ_ne
    exact_mod_cast hpos
  -- Upper bound `‖(Zₚ : ℂ)‖ < 1`.
  have hup_sum : ‖((f.aroots ℂ).map (fun r => nₚ • Complex.exp r - p • Polynomial.aeval r gₚ)).sum‖ ≤
      ((f.aroots ℂ).card : ℝ) * (c ^ p / ((p - 1)! : ℝ)) := by
    have hgen : ∀ s : Multiset ℂ,
        (∀ r ∈ s, ‖nₚ • Complex.exp r - p • Polynomial.aeval r gₚ‖ ≤ c ^ p / ((p - 1)! : ℝ)) →
        ‖(s.map (fun r => nₚ • Complex.exp r - p • Polynomial.aeval r gₚ)).sum‖ ≤
          (s.card : ℝ) * (c ^ p / ((p - 1)! : ℝ)) := by
      intro s
      induction s using Multiset.induction with
      | empty => intro _; simp
      | cons r t ih =>
        intro hmem
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
          Nat.cast_one, add_mul, one_mul]
        have hr := hmem r (Multiset.mem_cons_self r t)
        have ht := ih (fun x hx => hmem x (Multiset.mem_cons_of_mem hx))
        linarith [norm_add_le (nₚ • Complex.exp r - p • Polynomial.aeval r gₚ)
          ((t.map (fun r => nₚ • Complex.exp r - p • Polynomial.aeval r gₚ)).sum)]
    exact hgen (f.aroots ℂ) (fun r hr => hgₚ_bound hr)
  have hup_Z : ‖(Zₚ : ℂ)‖ ≤ ((f.aroots ℂ).card : ℝ) * K * (K ^ (p - 1) / ((p - 1)! : ℝ)) := by
    rw [hZₚ_eq, norm_mul, norm_pow]
    have hbound1 : ‖(a_f : ℂ)‖ ^ (p * D_f) *
        ‖((f.aroots ℂ).map (fun r => nₚ • Complex.exp r - p • Polynomial.aeval r gₚ)).sum‖ ≤
        ‖(a_f : ℂ)‖ ^ (p * D_f) * (((f.aroots ℂ).card : ℝ) * (c ^ p / ((p - 1)! : ℝ))) :=
      mul_le_mul_of_nonneg_left hup_sum (by positivity)
    refine hbound1.trans ?_
    have hc_le : c ^ p ≤ (max |c| 1) ^ p := by
      have h2 : |c| ^ p ≤ (max |c| 1) ^ p :=
        pow_le_pow_left₀ (abs_nonneg c) (le_max_left _ _) p
      calc c ^ p ≤ |c ^ p| := le_abs_self _
        _ = |c| ^ p := abs_pow c p
        _ ≤ (max |c| 1) ^ p := h2
    have haf_le : ‖(a_f : ℂ)‖ ^ (p * D_f) ≤ ((max ‖(a_f : ℂ)‖ 1) ^ D_f) ^ p := by
      rw [← pow_mul, mul_comm D_f p]
      exact pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) (p * D_f)
    have hK_pow : K ^ p = K * K ^ (p - 1) := by
      have hp_eq : p = (p - 1) + 1 := (Nat.sub_add_cancel hp_prime.one_le).symm
      conv_lhs => rw [hp_eq, pow_succ']
    have hfact_pos : (0 : ℝ) < ((p - 1)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hmul_le : ‖(a_f : ℂ)‖ ^ (p * D_f) * (c ^ p / ((p - 1)! : ℝ)) ≤
        K ^ p / ((p - 1)! : ℝ) := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hfact_pos]
      have hprod_le : ‖(a_f : ℂ)‖ ^ (p * D_f) * c ^ p ≤
          ((max ‖(a_f : ℂ)‖ 1) ^ D_f) ^ p * (max |c| 1) ^ p := by
        have h1 : ‖(a_f : ℂ)‖ ^ (p * D_f) * c ^ p ≤
            ‖(a_f : ℂ)‖ ^ (p * D_f) * (max |c| 1) ^ p :=
          mul_le_mul_of_nonneg_left hc_le (by positivity)
        have h2 : ‖(a_f : ℂ)‖ ^ (p * D_f) * (max |c| 1) ^ p ≤
            ((max ‖(a_f : ℂ)‖ 1) ^ D_f) ^ p * (max |c| 1) ^ p :=
          mul_le_mul_of_nonneg_right haf_le (by positivity)
        exact h1.trans h2
      simpa [K, mul_pow, mul_comm] using hprod_le
    calc ‖(a_f : ℂ)‖ ^ (p * D_f) * (((f.aroots ℂ).card : ℝ) * (c ^ p / ((p - 1)! : ℝ)))
        = ((f.aroots ℂ).card : ℝ) * (‖(a_f : ℂ)‖ ^ (p * D_f) * (c ^ p / ((p - 1)! : ℝ))) := by ring
      _ ≤ ((f.aroots ℂ).card : ℝ) * (K ^ p / ((p - 1)! : ℝ)) :=
            mul_le_mul_of_nonneg_left hmul_le (by positivity)
      _ = ((f.aroots ℂ).card : ℝ) * K * (K ^ (p - 1) / ((p - 1)! : ℝ)) := by
            rw [hK_pow]; ring
  have hlt1 : ((f.aroots ℂ).card : ℝ) * K * (K ^ (p - 1) / ((p - 1)! : ℝ)) < 1 :=
    hN₀ (p - 1) hp_ge_N0
  linarith

end PiTower
