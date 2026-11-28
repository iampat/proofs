import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.RingTheory.Polynomial.ScaleRoots
import PiTower.Verified.PiTranscendental

/-!
# Unconditional Lindemann Transcendence of `Real.log N` (`PiTower.Verified.LogTranscendence`)

Proves unconditionally that `Real.log (N : ℝ)` is transcendental over `ℚ` for every
integer `N ≥ 2`, combining `LindemannWeierstrass.exp_polynomial_approx`,
`PiTower.exists_subset_sum_poly`, and symmetric-polynomial integrality over `P.aroots ℂ`.
-/

namespace PiTower

open scoped Polynomial Nat
open Polynomial Complex

/-- Unconditional Lindemann theorem for natural logarithms:
for every `N : ℕ` with `2 ≤ N`, `Real.log (N : ℝ)` is transcendental over `ℚ`. -/
theorem transcendental_log_nat {N : ℕ} (hN : 2 ≤ N) :
    Transcendental ℚ (Real.log (N : ℝ)) := by
  classical
  intro halg_log
  have hN_pos_R : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Step 1: `-Real.log N` is algebraic over `ℚ` in `ℂ`.
  have halg_log_C : IsAlgebraic ℚ ((Real.log (N : ℝ) : ℝ) : ℂ) := by
    rcases halg_log with ⟨p, hp, hpeval⟩
    refine ⟨p, hp, ?_⟩
    have hcomp : Polynomial.aeval ((Real.log (N : ℝ) : ℝ) : ℂ) p =
        ((Polynomial.aeval (Real.log (N : ℝ)) p : ℝ) : ℂ) := by
      simpa using (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℚ ℝ ℂ) (Real.log (N : ℝ)) p)
    rw [hcomp, hpeval, Complex.ofReal_zero]
  have halg_neg : IsAlgebraic ℚ (-((Real.log (N : ℝ) : ℝ) : ℂ)) := halg_log_C.neg
  -- Step 2: Clear denominators to get a nonzero integer polynomial `P : ℤ[X]` with root `-log N`.
  have halg_Z : IsAlgebraic ℤ (-((Real.log (N : ℝ) : ℝ) : ℂ)) := by
    rcases halg_neg with ⟨p, hp, hpeval⟩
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
    have heval_eq : Polynomial.aeval (-((Real.log (N : ℝ) : ℝ) : ℂ)) P =
        Polynomial.aeval (-((Real.log (N : ℝ) : ℝ) : ℂ)) (P.map (algebraMap ℤ ℚ)) := by
      rw [Polynomial.aeval_map_algebraMap]
    rw [heval_eq, hP_map, map_mul, hpeval, mul_zero]
  rcases halg_Z with ⟨P, hP_ne, hP_eval⟩
  -- Step 3: Build `Q : ℤ[X]` whose complex roots are all subset sums `β s = ∑ i ∈ s, α i`.
  obtain ⟨Q, hQ_ne, hQ_roots⟩ := exists_subset_sum_poly P hP_ne
  let d := (P.aroots ℂ).card
  let σ := Fin d
  let α : σ → ℂ := fun i => (P.aroots ℂ).toList.get ⟨i.1, by simp [d, i.2]⟩
  let β : Finset σ → ℂ := fun s => ∑ i ∈ s, α i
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
  -- `-log N ∈ P.aroots ℂ`, hence `∏ i : σ, (1 + (-N) * exp (α i)) = 0`.
  have hneg_mem : -((Real.log (N : ℝ) : ℝ) : ℂ) ∈ P.aroots ℂ := by
    rw [Polynomial.mem_aroots]
    exact ⟨hP_ne, hP_eval⟩
  have hprod_zero : (∏ i : σ, (1 + (-(N : ℂ)) * Complex.exp (α i))) = 0 := by
    have hmem_list : -((Real.log (N : ℝ) : ℝ) : ℂ) ∈ (P.aroots ℂ).toList :=
      Multiset.mem_toList.mpr hneg_mem
    obtain ⟨i0, hi0_lt, hi0_eq⟩ := List.getElem_of_mem hmem_list
    have hi0_lt' : i0 < d := by simpa [d] using hi0_lt
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨i0, hi0_lt'⟩ : σ)) ?_
    have hα_eq : α ⟨i0, hi0_lt'⟩ = -((Real.log (N : ℝ) : ℝ) : ℂ) := hi0_eq
    rw [hα_eq, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hN_pos_R]
    have hN_ne_C : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [hN_ne_C]
  -- Expand the product into `∑ s : Finset σ, (-N) ^ s.card * exp (β s) = 0`.
  have hexpand_zero : ∑ s : Finset σ, (-(N : ℂ)) ^ s.card * Complex.exp (β s) = 0 := by
    have hterm : ∀ s : Finset σ,
        (-(N : ℂ)) ^ s.card * Complex.exp (β s) = ∏ i ∈ s, ((-(N : ℂ)) * Complex.exp (α i)) := by
      intro s
      rw [Finset.prod_mul_distrib, Finset.prod_const, ← Complex.exp_sum]
    simp_rw [hterm]
    rw [← Finset.powerset_univ, ← Finset.prod_one_add]
    exact hprod_zero
  -- Partition `Finset σ` into `Z0 = {s | β s = 0}` and `Z1 = {s | β s ≠ 0}`.
  let Z0 : Finset (Finset σ) := Finset.univ.filter (fun s => β s = 0)
  let Z1 : Finset (Finset σ) := Finset.univ.filter (fun s => β s ≠ 0)
  let M : ℤ := ∑ s ∈ Z0, (-(N : ℤ)) ^ s.card
  -- Show `M ≡ 1 (mod N)`, hence `M ≠ 0` since `2 ≤ N`.
  have hM_ne : M ≠ 0 := by
    have h0_mem : (∅ : Finset σ) ∈ Z0 := by simp [Z0, β]
    have hM_split : M = 1 + ∑ s ∈ Z0.erase ∅, (-(N : ℤ)) ^ s.card := by
      have h1 := Finset.add_sum_erase Z0 (fun s => (-(N : ℤ)) ^ s.card) h0_mem
      simpa using h1.symm
    have hN_dvd_rest : (N : ℤ) ∣ ∑ s ∈ Z0.erase ∅, (-(N : ℤ)) ^ s.card := by
      refine Finset.dvd_sum fun s hs => ?_
      have hs_ne : s ≠ ∅ := (Finset.mem_erase.mp hs).1
      have hcard_pos : 0 < s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs_ne)
      have h1 : (-(N : ℤ)) ∣ (-(N : ℤ)) ^ s.card := dvd_pow_self _ hcard_pos.ne'
      exact dvd_trans (by exact ⟨-1, by ring⟩) h1
    intro hM0
    have hN_dvd_neg1 : (N : ℤ) ∣ (-1 : ℤ) := by
      have heq : (-1 : ℤ) = ∑ s ∈ Z0.erase ∅, (-(N : ℤ)) ^ s.card := by linarith
      rw [heq]
      exact hN_dvd_rest
    have hN_dvd_1 : (N : ℤ) ∣ (1 : ℤ) := by simpa using dvd_neg.mp hN_dvd_neg1
    have hN_le : N ≤ 1 := Nat.le_of_dvd Nat.one_pos (Int.natCast_dvd_natCast.mp hN_dvd_1)
    omega
  -- Hence `∑ s ∈ Z1, (-N)^s.card * exp (β s) = -M`.
  have hZ1_exp_sum : ∑ s ∈ Z1, (-(N : ℂ)) ^ s.card * Complex.exp (β s) = -(M : ℂ) := by
    have hpart := (Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Finset σ)) (fun s => β s = 0)
      (fun s => (-(N : ℂ)) ^ s.card * Complex.exp (β s))).symm
    rw [hexpand_zero] at hpart
    have hZ0_sum : ∑ s ∈ Z0, (-(N : ℂ)) ^ s.card * Complex.exp (β s) = (M : ℂ) := by
      simp only [M, Int.cast_sum, Int.cast_pow, Int.cast_neg, Int.cast_natCast]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hβ0 : β s = 0 := (Finset.mem_filter.mp hs).2
      simp [hβ0]
    change (0 : ℂ) = ∑ s ∈ Z0, (-(N : ℂ)) ^ s.card * Complex.exp (β s) +
      ∑ s ∈ Z1, (-(N : ℂ)) ^ s.card * Complex.exp (β s) at hpart
    rw [hZ0_sum] at hpart
    linear_combination -hpart
  -- Step 4: Factor `Q = X ^ m * f` with `f.eval 0 ≠ 0` so every `s ∈ Z1` satisfies `β s ∈ f.aroots ℂ`.
  let m : ℕ := Q.rootMultiplicity 0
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
  have hQ_roots_split : Q.aroots ℂ = Multiset.replicate m (0 : ℂ) + f.aroots ℂ := by
    rw [Polynomial.aroots_def, hf_eq, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
    have hmul_ne : (Polynomial.X : ℂ[X]) ^ m * f.map (algebraMap ℤ ℂ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
        ((Polynomial.map_ne_zero_iff (f := algebraMap ℤ ℂ) Int.cast_injective).mpr hf_ne)
    rw [Polynomial.roots_mul hmul_ne, Polynomial.roots_X_pow]
    simp [Multiset.nsmul_singleton, Polynomial.aroots_def]
  have hZ1_mem_f : ∀ s ∈ Z1, β s ∈ f.aroots ℂ := by
    intro s hs
    have hβ_ne : β s ≠ 0 := (Finset.mem_filter.mp hs).2
    have hmemQ : β s ∈ Q.aroots ℂ := by
      rw [hQ_roots, Multiset.mem_map]
      exact ⟨s, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
    rw [hQ_roots_split, Multiset.mem_add] at hmemQ
    rcases hmemQ with hrep | hfmem
    · exact absurd (Multiset.eq_of_mem_replicate hrep) hβ_ne
    · exact hfmem
  -- Step 5: Apply `LindemannWeierstrass.exp_polynomial_approx f hf_eval0` and symmetric integrality.
  obtain ⟨c, hc⟩ := LindemannWeierstrass.exp_polynomial_approx f hf_eval0
  let a : ℤ := P.leadingCoeff
  have ha_ne : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  let D_f : ℕ := f.natDegree
  let W : ℝ := ∑ s ∈ Z1, (N : ℝ) ^ s.card
  let K : ℝ := (max |c| 1) * (max ‖(a : ℂ)‖ 1) ^ D_f
  have hK_nonneg : 0 ≤ K := by positivity
  have htend : Filter.Tendsto (fun n : ℕ => W * K * (K ^ n / (n ! : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop K).const_mul (W * K)
  have hev : ∀ᶠ n : ℕ in Filter.atTop, W * K * (K ^ n / (n ! : ℝ)) < 1 :=
    htend.eventually (gt_mem_nhds zero_lt_one)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  let B : ℕ := max (max (max (f.eval 0).natAbs M.natAbs) a.natAbs) (N₀ + 2) + 1
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes B
  have hp_gt_eval0 : p > (f.eval 0).natAbs := by omega
  have hp_gt_M : p > M.natAbs := by omega
  have hp_gt_a : p > a.natAbs := by omega
  have hp_ge_N0 : p - 1 ≥ N₀ := by omega
  obtain ⟨nₚ, hnₚ_ndvd, gₚ, hgₚ_deg, hgₚ_bound⟩ := hc p hp_gt_eval0 hp_prime
  -- Symmetric polynomial integrality for `a ^ (p * D_f) * ∑ s ∈ Z1, (-N)^s.card * gₚ.aeval (β s)`.
  have hZ1_symm_int : ∃ kₚ : ℤ,
      (kₚ : ℂ) = (a : ℂ) ^ (p * D_f) *
        ∑ s ∈ Z1, (-(N : ℂ)) ^ s.card * Polynomial.aeval (β s) gₚ := by
    let H : MvPolynomial σ ℤ :=
      ∑ s : Finset σ, MvPolynomial.C ((-(N : ℤ)) ^ s.card) *
        Polynomial.aeval (∑ i ∈ s, (MvPolynomial.X i : MvPolynomial σ ℤ)) (gₚ.scaleRoots a)
    have hH_symm : H.IsSymmetric := by
      intro e
      simp only [H, map_sum, map_mul, MvPolynomial.rename_C]
      have hterm : ∀ s : Finset σ,
          MvPolynomial.C ((-(N : ℤ)) ^ s.card) *
            (MvPolynomial.rename e)
              (Polynomial.aeval (∑ i ∈ s, (MvPolynomial.X i : MvPolynomial σ ℤ)) (gₚ.scaleRoots a)) =
          MvPolynomial.C ((-(N : ℤ)) ^ (s.map e.toEmbedding).card) *
            Polynomial.aeval (∑ i ∈ s.map e.toEmbedding, (MvPolynomial.X i : MvPolynomial σ ℤ))
              (gₚ.scaleRoots a) := by
        intro s
        rw [Finset.card_map]
        congr 1
        rw [← Polynomial.aeval_algHom_apply]
        congr 1
        simp [Finset.sum_map]
      simp_rw [hterm]
      exact Equiv.sum_comp (Equiv.finsetCongr e) (fun s : Finset σ =>
        MvPolynomial.C ((-(N : ℤ)) ^ s.card) *
          Polynomial.aeval (∑ i ∈ s, (MvPolynomial.X i : MvPolynomial σ ℤ)) (gₚ.scaleRoots a))
    have hsplit : (P.map (algebraMap ℤ ℂ)).Splits := IsAlgClosed.splits _
    have hmem := MvPolynomial.symmetricSubalgebra.aevalMultiset_map_aroots_mem_range_algebraMap
      (R := ℤ) (S := ℤ) (A := ℂ) (q := P) (p := ⟨H, hH_symm⟩) hsplit
    have hval :
        MvPolynomial.symmetricSubalgebra.aevalMultiset σ ℤ
          ((P.aroots ℂ).map (P.leadingCoeff • ·)) ⟨H, hH_symm⟩ =
        (a : ℂ) ^ gₚ.natDegree *
          ∑ s : Finset σ, (-(N : ℂ)) ^ s.card * Polynomial.aeval (β s) gₚ := by
      have hmap_a : (P.aroots ℂ).map (P.leadingCoeff • ·) =
          (Finset.univ : Finset σ).val.map (fun i => (a : ℂ) * α i) := by
        rw [← hα_map, Multiset.map_map]
        congr 1
        funext i
        simp [a, zsmul_eq_mul]
      rw [hmap_a, MvPolynomial.symmetricSubalgebra.aevalMultiset_map]
      simp only [H, map_sum, map_mul, eq_intCast, Int.cast_pow,
        Int.cast_neg, Int.cast_natCast, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Polynomial.aeval_algHom_apply]
      have hsum_eq : (MvPolynomial.aeval fun i => (a : ℂ) * α i)
          (∑ i ∈ s, (MvPolynomial.X i : MvPolynomial σ ℤ)) = a • β s := by
        simp [β, Finset.mul_sum, zsmul_eq_mul]
      rw [hsum_eq, Polynomial.scaleRoots_aeval_smul]
      simp [zsmul_eq_mul]
      ring
    rw [hval] at hmem
    rcases hmem with ⟨t, ht⟩
    have hdeg_le : gₚ.natDegree ≤ p * D_f := hgₚ_deg.trans (Nat.sub_le _ _)
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hdeg_le
    refine ⟨a ^ e * t - a ^ (p * D_f) * M * gₚ.eval 0, ?_⟩
    have hpart_g :
        ∑ s : Finset σ, (-(N : ℂ)) ^ s.card * Polynomial.aeval (β s) gₚ =
        (M : ℂ) * ((gₚ.eval 0 : ℤ) : ℂ) +
          ∑ s ∈ Z1, (-(N : ℂ)) ^ s.card * Polynomial.aeval (β s) gₚ := by
      have h1 := (Finset.sum_filter_add_sum_filter_not
        (Finset.univ : Finset (Finset σ)) (fun s => β s = 0)
        (fun s => (-(N : ℂ)) ^ s.card * Polynomial.aeval (β s) gₚ)).symm
      change ∑ s : Finset σ, (-(N : ℂ)) ^ s.card * Polynomial.aeval (β s) gₚ =
        ∑ s ∈ Z0, (-(N : ℂ)) ^ s.card * Polynomial.aeval (β s) gₚ +
        ∑ s ∈ Z1, (-(N : ℂ)) ^ s.card * Polynomial.aeval (β s) gₚ at h1
      rw [h1]
      congr 1
      simp only [M, Int.cast_sum, Int.cast_pow, Int.cast_neg, Int.cast_natCast, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hβ0 : β s = 0 := (Finset.mem_filter.mp hs).2
      rw [hβ0]
      have hev0 : Polynomial.aeval (0 : ℂ) gₚ = ((gₚ.eval 0 : ℤ) : ℂ) := by
        change Polynomial.eval₂ (algebraMap ℤ ℂ) 0 gₚ = algebraMap ℤ ℂ (Polynomial.eval₂ (RingHom.id ℤ) 0 gₚ)
        rw [Polynomial.eval₂_at_zero, Polynomial.eval₂_at_zero]
        rfl
      rw [hev0]
    have ht' : (t : ℂ) = (a : ℂ) ^ gₚ.natDegree *
        ∑ s : Finset σ, (-(N : ℂ)) ^ s.card * Polynomial.aeval (β s) gₚ := by
      simpa using ht
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, ht', hpart_g]
    have hpow : (a : ℂ) ^ e * (a : ℂ) ^ gₚ.natDegree = (a : ℂ) ^ (p * D_f) := by
      rw [he, pow_add, mul_comm]
    calc (a : ℂ) ^ e *
          ((a : ℂ) ^ gₚ.natDegree *
            ((M : ℂ) * ((gₚ.eval 0 : ℤ) : ℂ) +
              ∑ s ∈ Z1, (-(N : ℂ)) ^ s.card * Polynomial.aeval (β s) gₚ)) -
          (a : ℂ) ^ (p * D_f) * (M : ℂ) * ((gₚ.eval 0 : ℤ) : ℂ)
        = ((a : ℂ) ^ e * (a : ℂ) ^ gₚ.natDegree) *
            ((M : ℂ) * ((gₚ.eval 0 : ℤ) : ℂ) +
              ∑ s ∈ Z1, (-(N : ℂ)) ^ s.card * Polynomial.aeval (β s) gₚ) -
          (a : ℂ) ^ (p * D_f) * (M : ℂ) * ((gₚ.eval 0 : ℤ) : ℂ) := by ring
      _ = (a : ℂ) ^ (p * D_f) *
            ((M : ℂ) * ((gₚ.eval 0 : ℤ) : ℂ) +
              ∑ s ∈ Z1, (-(N : ℂ)) ^ s.card * Polynomial.aeval (β s) gₚ) -
          (a : ℂ) ^ (p * D_f) * (M : ℂ) * ((gₚ.eval 0 : ℤ) : ℂ) := by rw [hpow]
      _ = (a : ℂ) ^ (p * D_f) *
            ∑ s ∈ Z1, (-(N : ℂ)) ^ s.card * Polynomial.aeval (β s) gₚ := by ring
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
  -- Express `(Zₚ : ℂ)` as the scaled weighted remainder sum over `Z1`.
  have hZₚ_eq : (Zₚ : ℂ) =
      (a : ℂ) ^ (p * D_f) *
        ∑ s ∈ Z1, (-(N : ℂ)) ^ s.card *
          (nₚ • Complex.exp (β s) - p • Polynomial.aeval (β s) gₚ) := by
    have hsplit_sum :
        ∑ s ∈ Z1, (-(N : ℂ)) ^ s.card *
          (nₚ • Complex.exp (β s) - p • Polynomial.aeval (β s) gₚ) =
        (nₚ : ℂ) * (∑ s ∈ Z1, (-(N : ℂ)) ^ s.card * Complex.exp (β s)) -
        (p : ℂ) * (∑ s ∈ Z1, (-(N : ℂ)) ^ s.card * Polynomial.aeval (β s) gₚ) := by
      simp only [zsmul_eq_mul, nsmul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun s _ => by ring
    rw [hsplit_sum, hZ1_exp_sum, mul_sub]
    have h2 : (a : ℂ) ^ (p * D_f) *
        ((p : ℂ) * ∑ s ∈ Z1, (-(N : ℂ)) ^ s.card * Polynomial.aeval (β s) gₚ) =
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
      ‖∑ s ∈ Z1, (-(N : ℂ)) ^ s.card *
        (nₚ • Complex.exp (β s) - p • Polynomial.aeval (β s) gₚ)‖ ≤
      W * (c ^ p / ((p - 1)! : ℝ)) := by
    calc ‖∑ s ∈ Z1, (-(N : ℂ)) ^ s.card *
            (nₚ • Complex.exp (β s) - p • Polynomial.aeval (β s) gₚ)‖
        ≤ ∑ s ∈ Z1, ‖(-(N : ℂ)) ^ s.card *
            (nₚ • Complex.exp (β s) - p • Polynomial.aeval (β s) gₚ)‖ :=
            norm_sum_le _ _
      _ ≤ ∑ s ∈ Z1, (N : ℝ) ^ s.card * (c ^ p / ((p - 1)! : ℝ)) := by
            refine Finset.sum_le_sum fun s hs => ?_
            rw [norm_mul, norm_pow, norm_neg, Complex.norm_natCast]
            exact mul_le_mul_of_nonneg_left (hgₚ_bound (hZ1_mem_f s hs)) (by positivity)
      _ = W * (c ^ p / ((p - 1)! : ℝ)) := by rw [← Finset.sum_mul]
  have hup_Z : ‖(Zₚ : ℂ)‖ ≤ W * K * (K ^ (p - 1) / ((p - 1)! : ℝ)) := by
    rw [hZₚ_eq, norm_mul, norm_pow]
    have hbound1 : ‖(a : ℂ)‖ ^ (p * D_f) *
        ‖∑ s ∈ Z1, (-(N : ℂ)) ^ s.card *
          (nₚ • Complex.exp (β s) - p • Polynomial.aeval (β s) gₚ)‖ ≤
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
    have hW_nonneg : 0 ≤ W := Finset.sum_nonneg fun s _ => by positivity
    calc ‖(a : ℂ)‖ ^ (p * D_f) * (W * (c ^ p / ((p - 1)! : ℝ)))
        = W * (‖(a : ℂ)‖ ^ (p * D_f) * (c ^ p / ((p - 1)! : ℝ))) := by ring
      _ ≤ W * (K ^ p / ((p - 1)! : ℝ)) :=
            mul_le_mul_of_nonneg_left hmul_le hW_nonneg
      _ = W * K * (K ^ (p - 1) / ((p - 1)! : ℝ)) := by rw [hK_pow]; ring
  have hlt1 : W * K * (K ^ (p - 1) / ((p - 1)! : ℝ)) < 1 := hN₀ (p - 1) hp_ge_N0
  linarith

/-- Unconditional Lindemann theorem for integer logarithms:
for every `N : ℤ` with `2 ≤ N`, `Real.log (N : ℝ)` is transcendental over `ℚ`. -/
theorem transcendental_log_int {N : ℤ} (hN : 2 ≤ N) :
    Transcendental ℚ (Real.log (N : ℝ)) := by
  have hN_nonneg : 0 ≤ N := by omega
  have htoNat : 2 ≤ N.toNat := by omega
  have hcast : ((N.toNat : ℕ) : ℝ) = (N : ℝ) := by
    have : (N.toNat : ℤ) = N := Int.toNat_of_nonneg hN_nonneg
    exact_mod_cast this
  rw [← hcast]
  exact transcendental_log_nat htoNat

end PiTower
