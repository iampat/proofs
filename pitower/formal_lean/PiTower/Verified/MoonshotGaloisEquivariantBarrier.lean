import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import PiTower.Verified.BarrierSchanuelDefectAndEulerGs
import PiTower.Verified.MoonshotFourExpAndTowerReductions
import PiTower.Verified.RationalTowerBarrier

/-!
# Round 6 Moonshot Track `R6.M2b`: Lock 1B — The Full `p`-Branch Galois-Equivariant Rational-Base Defect-1 Barrier

This module formalizes **Lock 1B**, proving unconditionally that adjoining all `p` Galois-conjugate
branches `β_j = ζ_p^j β_0` (`j = 0, …, p - 1`) of `β_0 = (a/p)^{a/p}` (for any prime `p` and
integer `a > p` coprime to `p`, including `r = 22/7`) together with their exponential torus values
`γ_j = E(β_j λ)` satisfying the exact Galois-conjugate torus product law `∏_{j=0}^{p-1} γ_j = 1`
still stays identically at Schanuel defect `δ = 1` inside the countable algebraically closed
exponential field `(K_r, E)` where `^4_λ (a/p) = N`.
-/

namespace PiTower.MoonshotGaloisEquivariantBarrier

open scoped Cardinal Polynomial
open Polynomial IntermediateField
open PiTower.ExponentialFieldBarrier PiTower.RationalTowerBarrier
  PiTower.FrozenRound4 PiTower.BarrierModelsSatisfyAil PiTower.AsymmetricGelfondAndBarrierLw
  PiTower.BarrierSchanuelDefectAndEulerGs PiTower.MoonshotFourExpAndTowerReductions

/-! ## Section 1: Prime-Denominator Degree-`p` Eisenstein & Cyclotomic `ℚ`-Linear Independence -/

section S1_EisensteinAndCyclotomic

/-- For a prime `p` and `p < a`, the rational base `r = a / p` satisfies `1 < r`. -/
theorem rat_base_gt_one {p a : ℕ} (hp : Nat.Prime p) (hpa : p < a) :
    (1 : ℚ) < (a : ℚ) / (p : ℚ) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp.pos
  rw [one_lt_div hp_pos]
  exact Nat.cast_lt.mpr hpa

/-- For a prime `p` and `a` coprime to `p`, `r = a / p` is not an integer. -/
theorem rat_base_not_int {p a : ℕ} (hp : Nat.Prime p) (hcop : Nat.Coprime a p) :
    ¬ ∃ m : ℤ, ((a : ℚ) / (p : ℚ)) = (m : ℚ) := by
  rintro ⟨m, hm⟩
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h1 : (a : ℚ) = (m : ℚ) * (p : ℚ) := (div_eq_iff hp_ne).mp hm
  have h2 : (a : ℤ) = (p : ℤ) * m := by
    have h1' : ((a : ℤ) : ℚ) = (((p : ℤ) * m : ℤ) : ℚ) := by push_cast; linarith
    exact Int.cast_injective h1'
  have hdvdZ : (p : ℤ) ∣ (a : ℤ) := ⟨m, h2⟩
  have hdvd : p ∣ a := Int.natCast_dvd_natCast.mp hdvdZ
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd (dvd_refl p))

/-- In any characteristic-zero field `K`, if `β ^ p = ((a : ℚ) / (p : ℚ) : K) ^ a` with `p` prime
and `p < a`, then `β ≠ 0`. -/
theorem beta_ne_zero_of_pow_eq {K : Type*} [Field K] [CharZero K] {p a : ℕ}
    (hp : Nat.Prime p) (hpa : p < a) {β : K}
    (hβp : β ^ p = (((a : ℚ) / (p : ℚ) : ℚ) : K) ^ a) : β ≠ 0 := by
  intro h0
  rw [h0, zero_pow hp.ne_zero] at hβp
  have hr_pos : (0 : ℚ) < (a : ℚ) / (p : ℚ) :=
    lt_trans zero_lt_one (rat_base_gt_one hp hpa)
  have hr_ne : (((a : ℚ) / (p : ℚ) : ℚ) : K) ≠ 0 :=
    Rat.cast_ne_zero.mpr hr_pos.ne'
  exact pow_ne_zero a hr_ne hβp.symm

/-- Bézout auxiliary element `η = a * (β ^ u * r ^ v)⁻¹` inside `K`, where
`u = Int.gcdA a p` and `v = Int.gcdB a p` satisfy `a * u + p * v = 1`. -/
noncomputable def bezoutEta {K : Type*} [Field K] (p a : ℕ) (β : K) : K :=
  let r : ℚ := (a : ℚ) / (p : ℚ)
  let u : ℤ := Int.gcdA a p
  let v : ℤ := Int.gcdB a p
  (a : K) * (β ^ u * (r : K) ^ v)⁻¹

/-- Under `Nat.Coprime a p`, the Bézout coefficients `u = Int.gcdA a p` and `v = Int.gcdB a p`
satisfy `(a : ℤ) * u + (p : ℤ) * v = 1`. -/
theorem bezout_coprime_eq_one {p a : ℕ} (hcop : Nat.Coprime a p) :
    (a : ℤ) * Int.gcdA a p + (p : ℤ) * Int.gcdB a p = 1 := by
  have h := Int.gcd_eq_gcd_ab (a : ℤ) (p : ℤ)
  have hgcd : Int.gcd (a : ℤ) (p : ℤ) = 1 := hcop
  rw [hgcd, Nat.cast_one] at h
  exact h.symm

/-- The Bézout auxiliary element `η = bezoutEta p a β` lies in `ℚ⟮β⟯`, generates the exact same
simple extension `ℚ⟮η⟯ = ℚ⟮β⟯`, and satisfies `η ^ p = ((a ^ (p - 1) * p : ℕ) : K)`. -/
theorem bezoutEta_mem_and_pow_eq {K : Type*} [Field K] [CharZero K] {p a : ℕ}
    (hp : Nat.Prime p) (hpa : p < a) (hcop : Nat.Coprime a p) {β : K}
    (hβp : β ^ p = (((a : ℚ) / (p : ℚ) : ℚ) : K) ^ a) :
    bezoutEta p a β ∈ ℚ⟮β⟯ ∧
    ℚ⟮bezoutEta p a β⟯ = ℚ⟮β⟯ ∧
    (bezoutEta p a β) ^ p = ((a ^ (p - 1) * p : ℕ) : K) := by
  set r : ℚ := (a : ℚ) / (p : ℚ)
  set u : ℤ := Int.gcdA a p
  set v : ℤ := Int.gcdB a p
  have hbez : (a : ℤ) * u + (p : ℤ) * v = 1 := bezout_coprime_eq_one hcop
  have hβ0 : β ≠ 0 := beta_ne_zero_of_pow_eq hp hpa hβp
  have ha_pos : 0 < a := lt_trans hp.pos hpa
  have ha0 : (a : K) ≠ 0 := Nat.cast_ne_zero.mpr ha_pos.ne'
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hr0 : (r : K) ≠ 0 := by
    have hr_pos : (0 : ℚ) < r := lt_trans zero_lt_one (rat_base_gt_one hp hpa)
    exact Rat.cast_ne_zero.mpr hr_pos.ne'
  set θ : K := β ^ u * (r : K) ^ v
  have hθ0 : θ ≠ 0 := mul_ne_zero (zpow_ne_zero u hβ0) (zpow_ne_zero v hr0)
  have hβ_zpow : β ^ (p : ℤ) = (r : K) ^ (a : ℤ) := by
    simpa [zpow_natCast] using hβp
  have hθ_pow_p : θ ^ p = (r : K) := by
    have h1 : θ ^ (p : ℤ) = (r : K) ^ (1 : ℤ) := by
      dsimp only [θ]
      have hleft : (β ^ u) ^ (p : ℤ) = (r : K) ^ ((a : ℤ) * u) := by
        rw [← zpow_mul, mul_comm u (p : ℤ), zpow_mul, hβ_zpow, ← zpow_mul]
      have hright : ((r : K) ^ v) ^ (p : ℤ) = (r : K) ^ ((p : ℤ) * v) := by
        rw [← zpow_mul, mul_comm v (p : ℤ)]
      rw [mul_zpow, hleft, hright, ← zpow_add₀ hr0, hbez]
    simpa [zpow_natCast, zpow_one] using h1
  have hθ_pow_a : θ ^ a = β := by
    have h1 : θ ^ (a : ℤ) = β ^ (1 : ℤ) := by
      dsimp only [θ]
      have hleft : (β ^ u) ^ (a : ℤ) = β ^ ((a : ℤ) * u) := by
        rw [← zpow_mul, mul_comm u (a : ℤ)]
      have hright : ((r : K) ^ v) ^ (a : ℤ) = β ^ ((p : ℤ) * v) := by
        rw [← zpow_mul, mul_comm v (a : ℤ), zpow_mul, ← hβ_zpow, ← zpow_mul]
      rw [mul_zpow, hleft, hright, ← zpow_add₀ hβ0, hbez]
    simpa [zpow_natCast, zpow_one] using h1
  have hη_mem : bezoutEta p a β ∈ ℚ⟮β⟯ := by
    dsimp only [bezoutEta]
    refine ℚ⟮β⟯.mul_mem (ℚ⟮β⟯.natCast_mem a) (ℚ⟮β⟯.inv_mem ?_)
    exact ℚ⟮β⟯.mul_mem (zpow_mem (mem_adjoin_simple_self ℚ β) u)
      (zpow_mem (SubfieldClass.ratCast_mem ℚ⟮β⟯ r) v)
  have hη_pow : (bezoutEta p a β) ^ p = ((a ^ (p - 1) * p : ℕ) : K) := by
    change ((a : K) * θ⁻¹) ^ p = _
    rw [mul_pow, inv_pow, hθ_pow_p]
    have hr_cast : (r : K) = (a : K) / (p : K) := by
      dsimp only [r]; push_cast; rfl
    have hpow_split : (a : K) ^ p = (a : K) ^ (p - 1) * (a : K) := by
      rw [← pow_succ, Nat.sub_add_cancel hp.pos]
    rw [hr_cast, inv_div, hpow_split, mul_assoc, mul_div_cancel₀ _ ha0]
    push_cast
    rfl
  have hη0 : bezoutEta p a β ≠ 0 := mul_ne_zero ha0 (inv_ne_zero hθ0)
  have hθ_from_η : θ = (a : K) * (bezoutEta p a β)⁻¹ := by
    change θ = (a : K) * ((a : K) * θ⁻¹)⁻¹
    rw [mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
  set F_η : IntermediateField ℚ K := ℚ⟮bezoutEta p a β⟯
  have hβ_mem_η : β ∈ F_η := by
    have hβ_eq_η : β = ((a : K) * (bezoutEta p a β)⁻¹) ^ a :=
      hθ_pow_a.symm.trans (congrArg (· ^ a) hθ_from_η)
    have hpow_mem : ((a : K) * (bezoutEta p a β)⁻¹) ^ a ∈ F_η :=
      pow_mem
        (F_η.mul_mem (F_η.natCast_mem a)
          (F_η.inv_mem (mem_adjoin_simple_self ℚ (bezoutEta p a β)))) a
    rw [hβ_eq_η]
    exact hpow_mem
  have h_eq : ℚ⟮bezoutEta p a β⟯ = ℚ⟮β⟯ := by
    refine le_antisymm ?_ ?_
    · rw [adjoin_le_iff, Set.singleton_subset_iff]; exact hη_mem
    · rw [adjoin_le_iff, Set.singleton_subset_iff]; exact hβ_mem_η
  exact ⟨hη_mem, h_eq, hη_pow⟩

/-- The polynomial `X ^ p - C ((a ^ (p - 1) * p : ℕ) : ℤ)` is monic and irreducible in `ℤ[X]`
by Eisenstein's criterion at the prime ideal `(p)`, and its cast to `ℚ[X]` is irreducible. -/
theorem irreducible_X_pow_sub_C_eisenstein_rat {p a : ℕ}
    (hp : Nat.Prime p) (hcop : Nat.Coprime a p) :
    Irreducible (X ^ p - C ((a ^ (p - 1) * p : ℕ) : ℚ) : ℚ[X]) := by
  let c : ℕ := a ^ (p - 1) * p
  let fZ : ℤ[X] := X ^ p - C (c : ℤ)
  have hmoZ : fZ.Monic := monic_X_pow_sub_C (c : ℤ) hp.ne_zero
  have hdegZ : fZ.degree = p := degree_X_pow_sub_C hp.pos (c : ℤ)
  have hnatDegZ : fZ.natDegree = p := natDegree_X_pow_sub_C (c : ℤ)
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hpZ_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hP_prime : P.IsPrime :=
    (Ideal.span_singleton_prime hpZ_ne).mpr (Nat.prime_iff_prime_int.mp hp)
  have hfl : fZ.leadingCoeff ∉ P := by
    rw [hmoZ.leadingCoeff, Ideal.mem_span_singleton]
    intro hdvd
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hdvd)
  have hfP : ∀ n : ℕ, (n : WithBot ℕ) < fZ.degree → fZ.coeff n ∈ P := by
    intro n hn
    rw [hdegZ, Nat.cast_lt] at hn
    have hnp : n ≠ p := hn.ne
    dsimp only [fZ]
    rw [coeff_sub, coeff_X_pow, ite_eq_right hnp, coeff_C, zero_sub]
    split_ifs with hn0
    · rw [neg_mem_iff, Ideal.mem_span_singleton]
      exact ⟨(a ^ (p - 1) : ℕ), by dsimp only [c]; push_cast; ring⟩
    · rw [neg_zero]; exact P.zero_mem
  have h0 : fZ.coeff 0 ∉ P ^ 2 := by
    dsimp only [fZ]
    rw [coeff_sub, coeff_X_pow, ite_eq_right hp.ne_zero.symm, coeff_C, ite_eq_left rfl, zero_sub,
      Ideal.span_singleton_pow, neg_mem_iff, Ideal.mem_span_singleton]
    intro hdvdZ
    have hdvdN : p * p ∣ a ^ (p - 1) * p := by
      have h1 : ((p * p : ℕ) : ℤ) ∣ (c : ℤ) := by
        simpa [sq, Nat.cast_mul] using hdvdZ
      exact Int.natCast_dvd_natCast.mp h1
    have hdvd_pow : p ∣ a ^ (p - 1) := (Nat.mul_dvd_mul_iff_right hp.pos).mp hdvdN
    have hdvd_a : p ∣ a := hp.dvd_of_dvd_pow hdvd_pow
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd_a (dvd_refl p))
  have hirrZ : Irreducible fZ :=
    irreducible_of_eisenstein_criterion hP_prime hfl hfP
      (by rw [hdegZ]; exact_mod_cast hp.pos) h0 hmoZ.isPrimitive
  have hirrQ : Irreducible (fZ.map (algebraMap ℤ ℚ)) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmoZ.isPrimitive).mp hirrZ
  have hmap_eq : fZ.map (algebraMap ℤ ℚ) = (X ^ p - C (c : ℚ) : ℚ[X]) := by
    dsimp only [fZ]
    simp
  rwa [hmap_eq] at hirrQ

/-- **Section 1 Theorem A (`finrank_adjoin_beta_eq_prime`):**
For any prime `p`, integer `a > p` with `Nat.Coprime a p`, and element `β` in a characteristic-zero
field `K` satisfying `β ^ p = ((a : ℚ) / (p : ℚ) : K) ^ a`, the simple extension `ℚ⟮β⟯` has exact
degree `Module.finrank ℚ ℚ⟮β⟯ = p`, and `(minpoly ℚ β).natDegree = p`. -/
theorem finrank_adjoin_beta_eq_prime {K : Type*} [Field K] [CharZero K] {p a : ℕ}
    (hp : Nat.Prime p) (hpa : p < a) (hcop : Nat.Coprime a p) {β : K}
    (hβp : β ^ p = (((a : ℚ) / (p : ℚ) : ℚ) : K) ^ a) :
    IsIntegral ℚ β ∧
    Module.finrank ℚ ℚ⟮β⟯ = p ∧
    (minpoly ℚ β).natDegree = p := by
  obtain ⟨_, h_adjoin_eq, hη_pow⟩ := bezoutEta_mem_and_pow_eq hp hpa hcop hβp
  set η := bezoutEta p a β
  set c : ℕ := a ^ (p - 1) * p
  set fQ : ℚ[X] := X ^ p - C (c : ℚ)
  have hmoQ : fQ.Monic := monic_X_pow_sub_C (c : ℚ) hp.ne_zero
  have hirrQ : Irreducible fQ := irreducible_X_pow_sub_C_eisenstein_rat hp hcop
  have haeval_η : Polynomial.aeval η fQ = 0 := by
    dsimp only [fQ]
    simp only [map_sub, map_pow, aeval_X, aeval_C]
    change η ^ p - ((c : ℚ) : K) = 0
    push_cast at hη_pow ⊢
    exact sub_eq_zero.mpr hη_pow
  have hη_int : IsIntegral ℚ η := ⟨fQ, hmoQ, haeval_η⟩
  have hmin_η : minpoly ℚ η = fQ :=
    (minpoly.eq_of_irreducible_of_monic hirrQ haeval_η hmoQ).symm
  have hfin_η : Module.finrank ℚ ℚ⟮η⟯ = p := by
    rw [IntermediateField.adjoin.finrank hη_int, hmin_η, natDegree_X_pow_sub_C]
  have hfin_β : Module.finrank ℚ ℚ⟮β⟯ = p := h_adjoin_eq ▸ hfin_η
  have hβ_int : IsIntegral ℚ β := by
    refine ⟨X ^ p - C (((a : ℚ) / (p : ℚ)) ^ a), monic_X_pow_sub_C _ hp.ne_zero, ?_⟩
    simp [hβp]
  have hdeg_β : (minpoly ℚ β).natDegree = p := by
    rw [← IntermediateField.adjoin.finrank hβ_int, hfin_β]
  exact ⟨hβ_int, hfin_β, hdeg_β⟩

/-- The `p`-tuple `(1, β, ζ * β, …, ζ ^ (p - 2) * β)` combining `1` with the first `p - 1`
cyclotomic conjugates of `β`. -/
def cTuple {K : Type*} [Field K] (β ζ : K) (p : ℕ) (i : Fin p) : K :=
  if i.1 = 0 then 1 else ζ ^ (i.1 - 1) * β

/-- **Section 1 Theorem B (`galois_cyclotomic_linearIndependent`):**
If `p` is prime, `p < a`, `Nat.Coprime a p`, `β ^ p = ((a : ℚ) / (p : ℚ) : K) ^ a`, and `ζ : K`
is a primitive `p`-th root of unity (`IsPrimitiveRoot ζ p`), then the `p`-tuple
`cTuple β ζ p = ![1, β, ζ * β, …, ζ ^ (p - 2) * β]` is `ℚ`-linearly independent. -/
theorem galois_cyclotomic_linearIndependent {K : Type*} [Field K] [CharZero K] {p a : ℕ}
    (hp : Nat.Prime p) (hpa : p < a) (hcop : Nat.Coprime a p) {β ζ : K}
    (hβp : β ^ p = (((a : ℚ) / (p : ℚ) : ℚ) : K) ^ a) (hζ : IsPrimitiveRoot ζ p) :
    LinearIndependent ℚ (cTuple β ζ p) := by
  obtain ⟨hβ_int, hfin_β, hdeg_β⟩ := finrank_adjoin_beta_eq_prime hp hpa hcop hβp
  have hβ0 : β ≠ 0 := beta_ne_zero_of_pow_eq hp hpa hβp
  have hζ_int : IsIntegral ℚ ζ :=
    ⟨X ^ p - C 1, monic_X_pow_sub_C 1 hp.ne_zero, by simp [hζ.pow_eq_one]⟩
  have hmin_ζ : minpoly ℚ ζ = Polynomial.cyclotomic p ℚ :=
    (Polynomial.cyclotomic_eq_minpoly_rat hζ hp.pos).symm
  have hdeg_ζ : (minpoly ℚ ζ).natDegree = p - 1 := by
    rw [hmin_ζ, Polynomial.natDegree_cyclotomic, Nat.totient_prime hp]
  have hfin_ζ : Module.finrank ℚ ℚ⟮ζ⟯ = p - 1 := by
    rw [IntermediateField.adjoin.finrank hζ_int, hdeg_ζ]
  have hfd_ζ : FiniteDimensional ℚ ℚ⟮ζ⟯ := IntermediateField.adjoin.finiteDimensional hζ_int
  rw [Fintype.linearIndependent_iff]
  intro q hq
  let i0 : Fin p := ⟨0, hp.pos⟩
  have hsplit : q i0 • cTuple β ζ p i0 +
      ∑ i ∈ Finset.univ.erase i0, q i • cTuple β ζ p i = 0 := by
    rw [Finset.add_sum_erase Finset.univ (fun i => q i • cTuple β ζ p i) (Finset.mem_univ i0)]
    exact hq
  have hc0 : cTuple β ζ p i0 = 1 := by simp [cTuple, i0]
  have hci : ∀ i ∈ Finset.univ.erase i0, cTuple β ζ p i = ζ ^ (i.1 - 1) * β := by
    intro i hi
    have hne : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
    simp [cTuple, hne]
  let S : K := ∑ i ∈ Finset.univ.erase i0, (q i : K) * ζ ^ (i.1 - 1)
  have hS_mul : (∑ i ∈ Finset.univ.erase i0, q i • cTuple β ζ p i) = S * β := by
    dsimp only [S]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hci i hi, Rat.smul_def, mul_assoc]
  have hrel : (q i0 : K) + S * β = 0 := by
    rw [hc0, hS_mul, Rat.smul_def, mul_one] at hsplit
    exact hsplit
  have hS_mem : S ∈ ℚ⟮ζ⟯ := by
    dsimp only [S]
    refine sum_mem fun i _ => ?_
    exact mul_mem (SubfieldClass.ratCast_mem ℚ⟮ζ⟯ (q i))
      (pow_mem (mem_adjoin_simple_self ℚ ζ) (i.1 - 1))
  -- Step 1: `q i0 = 0`, otherwise `β ∈ ℚ⟮ζ⟯` forces `p ∣ p - 1`.
  have hq0 : q i0 = 0 := by
    by_contra hq0_ne
    have hq0K : (q i0 : K) ≠ 0 := Rat.cast_ne_zero.mpr hq0_ne
    have hS_ne : S ≠ 0 := by
      intro hS0
      rw [hS0, zero_mul, add_zero] at hrel
      exact hq0K hrel
    have hβ_eq : β = -(q i0 : K) * S⁻¹ := by
      apply mul_left_cancel₀ hS_ne
      calc S * β = -(q i0 : K) := eq_neg_of_add_eq_zero_right hrel
        _ = S * (-(q i0 : K) * S⁻¹) := by
          rw [mul_comm S, mul_assoc, inv_mul_cancel₀ hS_ne, mul_one]
    have hβ_mem : β ∈ ℚ⟮ζ⟯ := by
      rw [hβ_eq]
      exact mul_mem (neg_mem (SubfieldClass.ratCast_mem ℚ⟮ζ⟯ (q i0)))
        (inv_mem hS_mem)
    let β' : ↥ℚ⟮ζ⟯ := ⟨β, hβ_mem⟩
    have hβ'_int : IsIntegral ℚ β' := Algebra.IsIntegral.isIntegral β'
    have hdvd : (minpoly ℚ β').natDegree ∣ Module.finrank ℚ ℚ⟮ζ⟯ :=
      minpoly.degree_dvd hβ'_int
    rw [IntermediateField.minpoly_eq β', hdeg_β, hfin_ζ] at hdvd
    have hp_ge2 : 2 ≤ p := hp.two_le
    have hle : p ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd
    omega
  -- Step 2: `S = 0`, so the degree `< p - 1` polynomial `P` evaluating to `S` at `ζ` must vanish.
  have hS0 : S = 0 := by
    rw [hq0, Rat.cast_zero, zero_add] at hrel
    exact (mul_eq_zero.mp hrel).resolve_right hβ0
  let P : ℚ[X] := ∑ i ∈ Finset.univ.erase i0, C (q i) * X ^ (i.1 - 1)
  have hP_coeff_at : ∀ i ∈ Finset.univ.erase i0, P.coeff (i.1 - 1) = q i := by
    intro i hi
    have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
    dsimp only [P]
    rw [finsetSum_coeff, Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
      have hne_val : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
      have hne_sub : i.1 - 1 ≠ j.1 - 1 := by omega
      simp [coeff_C_mul, coeff_X_pow, hne_sub]
    · intro hnot; exact absurd hi hnot
  have hP_coeff_ge : ∀ m : ℕ, p - 1 ≤ m → P.coeff m = 0 := by
    intro m hm
    dsimp only [P]
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
    have hi_lt : i.1 < p := i.2
    have hne : m ≠ i.1 - 1 := by omega
    simp [coeff_C_mul, coeff_X_pow, hne]
  have hP_eval : Polynomial.aeval ζ P = 0 := by
    dsimp only [P]
    simp only [map_sum, map_mul, aeval_C, aeval_X_pow, eq_ratCast]
    exact hS0
  have hP_zero : P = 0 := by
    by_contra hP_ne
    have hdvd : minpoly ℚ ζ ∣ P := minpoly.dvd ℚ ζ hP_eval
    have hdeg_le : p - 1 ≤ P.natDegree := by
      rw [← hdeg_ζ]
      exact Polynomial.natDegree_le_of_dvd hdvd hP_ne
    have hlead : P.coeff P.natDegree = 0 := hP_coeff_ge P.natDegree hdeg_le
    exact (Polynomial.leadingCoeff_ne_zero.mpr hP_ne) hlead
  intro i
  by_cases hi : i = i0
  · rw [hi]; exact hq0
  · have hmem : i ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
    rw [← hP_coeff_at i hmem, hP_zero, coeff_zero]

end S1_EisensteinAndCyclotomic

/-! ## Section 2: Full `p`-Branch Galois-Conjugate Torus Law Inside `(K, E)` -/

section S2_GaloisConjugateTorus

/-- For any homomorphism `E : K → Kˣ` (`E 0 = 1`, `E (x + y) = E x * E y`), `E (n * x) = (E x) ^ n`. -/
theorem E_natCast_mul {K : Type*} [Field K] {E : K → Kˣ}
    (h0 : E 0 = 1) (hadd : ∀ x y : K, E (x + y) = E x * E y) (n : ℕ) (x : K) :
    ((E ((n : K) * x) : Kˣ) : K) = ((E x : Kˣ) : K) ^ n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    push_cast
    rw [add_mul, one_mul, hadd, Units.val_mul, ih, pow_succ]

/-- For any homomorphism `E : K → Kˣ`, `E` maps a finite sum to the product of images. -/
theorem E_finset_sum {K ι : Type*} [Field K] {E : K → Kˣ}
    (h0 : E 0 = 1) (hadd : ∀ x y : K, E (x + y) = E x * E y) (s : Finset ι) (f : ι → K) :
    ((E (∑ i ∈ s, f i) : Kˣ) : K) = ∏ i ∈ s, ((E (f i) : Kˣ) : K) := by
  classical
  induction s using Finset.induction with
  | empty => simp [h0]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, hadd, Units.val_mul, Finset.prod_insert hi, ih]

/-- In any characteristic-zero exponential field `(K, E)`, if `r = a / p` with `p ≠ 0`,
`E lam = r`, and `E (r * lam) = β`, then `β ^ p = (r : K) ^ a`. -/
theorem beta_pow_eq_rat_pow_of_exp {K : Type*} [Field K] [CharZero K] {E : K → Kˣ}
    (h0 : E 0 = 1) (hadd : ∀ x y : K, E (x + y) = E x * E y)
    {p a : ℕ} (hp : p ≠ 0) {lam β : K}
    (hElam : ((E lam : Kˣ) : K) = (((a : ℚ) / (p : ℚ) : ℚ) : K))
    (hErlam : ((E ((((a : ℚ) / (p : ℚ) : ℚ) : K) * lam) : Kˣ) : K) = β) :
    β ^ p = (((a : ℚ) / (p : ℚ) : ℚ) : K) ^ a := by
  set r : ℚ := (a : ℚ) / (p : ℚ)
  have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have hmul : (p : K) * ((r : K) * lam) = (a : K) * lam := by
    have hrK : (r : K) = (a : K) / (p : K) := by dsimp only [r]; push_cast; rfl
    rw [hrK, ← mul_assoc, mul_div_cancel₀ _ hpK]
  calc β ^ p = ((E ((r : K) * lam) : Kˣ) : K) ^ p := by rw [hErlam]
    _ = ((E ((p : K) * ((r : K) * lam)) : Kˣ) : K) := (E_natCast_mul h0 hadd p ((r : K) * lam)).symm
    _ = ((E ((a : K) * lam) : Kˣ) : K) := by rw [hmul]
    _ = ((E lam : Kˣ) : K) ^ a := E_natCast_mul h0 hadd a lam
    _ = (r : K) ^ a := by rw [hElam]

/-- The `j`-th Galois-conjugate branch `β_conj j = ζ ^ j * β` (`j : Fin p`). -/
def betaConj {K : Type*} [Field K] (β ζ : K) (p : ℕ) (j : Fin p) : K :=
  ζ ^ j.1 * β

/-- The `j`-th exponential torus value `γ_conj j = E (β_conj j * lam)` (`j : Fin p`). -/
def gammaConj {K : Type*} [Field K] (E : K → Kˣ) (lam β ζ : K) (p : ℕ) (j : Fin p) : Kˣ :=
  E (betaConj β ζ p j * lam)

/-- At `j = 0`, `betaConj β ζ p ⟨0, hp.pos⟩ = β`. -/
theorem betaConj_zero {K : Type*} [Field K] (β ζ : K) {p : ℕ} (hp : 0 < p) :
    betaConj β ζ p ⟨0, hp⟩ = β := by
  simp [betaConj]

/-- Every Galois conjugate `betaConj β ζ p j` satisfies `(betaConj β ζ p j) ^ p = (r : K) ^ a`. -/
theorem betaConj_pow_eq {K : Type*} [Field K] {p a : ℕ} {β ζ : K}
    (hβp : β ^ p = (((a : ℚ) / (p : ℚ) : ℚ) : K) ^ a) (hζ : IsPrimitiveRoot ζ p) (j : Fin p) :
    (betaConj β ζ p j) ^ p = (((a : ℚ) / (p : ℚ) : ℚ) : K) ^ a := by
  dsimp only [betaConj]
  rw [mul_pow, ← pow_mul, mul_comm j.1 p, pow_mul, hζ.pow_eq_one, one_pow, one_mul, hβp]

/-- The sum of all `p` Galois-conjugate branches vanishes: `∑ j : Fin p, betaConj β ζ p j = 0`. -/
theorem sum_betaConj_eq_zero {K : Type*} [Field K] {p : ℕ} (hp : Nat.Prime p)
    (β : K) {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    ∑ j : Fin p, betaConj β ζ p j = 0 := by
  dsimp only [betaConj]
  rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun i => ζ ^ i) p,
    hζ.geom_sum_eq_zero hp.one_lt, zero_mul]

/-- **Galois-Conjugate Torus Product Law:**
The product of all `p` exponential torus branches equals `1`:
`∏ j : Fin p, ((gammaConj E lam β ζ p j : Kˣ) : K) = 1`. -/
theorem prod_gammaConj_eq_one {K : Type*} [Field K] {E : K → Kˣ}
    (h0 : E 0 = 1) (hadd : ∀ x y : K, E (x + y) = E x * E y)
    {p : ℕ} (hp : Nat.Prime p) (lam β : K) {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    ∏ j : Fin p, ((gammaConj E lam β ζ p j : Kˣ) : K) = 1 := by
  dsimp only [gammaConj]
  rw [← E_finset_sum h0 hadd, ← Finset.sum_mul, sum_betaConj_eq_zero hp β hζ,
    zero_mul, h0, Units.val_one]

/-- In any exponential field `(K, E)` with surjective `E`, every prime `q` has a logarithm `ℓ_q`
satisfying `E ℓ_q = q`. -/
theorem exists_prime_log {K : Type*} [Field K] [CharZero K] {E : K → Kˣ}
    (hsurj : Function.Surjective E) (q : ℕ) (hq : Nat.Prime q) :
    ∃ ℓ_q : K, ((E ℓ_q : Kˣ) : K) = (q : K) := by
  have hq0 : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  obtain ⟨ℓ_q, hℓ⟩ := hsurj (Units.mk0 (q : K) hq0)
  exact ⟨ℓ_q, by rw [hℓ]; rfl⟩

/-- The complex primitive `p`-th root of unity `exp(2πi / p)` lies in `cfg.B₀ = algCl ⊥`. -/
theorem primitiveRoot_mem_B₀ {r : ℚ} {N : ℤ} (cfg : RatConfig r N) {p : ℕ} (hp : Nat.Prime p) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (p : ℂ)) ∈ cfg.B₀ := by
  let ζ_C : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (p : ℂ))
  have hζC : IsPrimitiveRoot ζ_C p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  rw [cfg.hB₀_eq, mem_algCl_iff]
  refine ⟨X ^ p - C (1 : ↥(⊥ : IntermediateField ℚ ℂ)),
    (monic_X_pow_sub_C (1 : ↥(⊥ : IntermediateField ℚ ℂ)) hp.ne_zero).ne_zero, ?_⟩
  simp [ζ_C, hζC.pow_eq_one]

/-- **Section 2 Main Theorem (`galois_conjugate_torus_law_in_rat_barrier`):**
For every prime `p`, integer `a > p` with `Nat.Coprime a p`, and `N ≥ 2`, the rational-base
ELA barrier field `(K, E)` for `r = a / p` contains a primitive `p`-th root of unity `ζ : K`
such that `β ^ p = (r : K) ^ a` and the `p` Galois-conjugate branches `β_conj j = ζ ^ j * β` and
`γ_conj j = E(β_conj j * lam)` satisfy:
1. `∀ j : Fin p, (β_conj j) ^ p = (r : K) ^ a` and `β_conj 0 = β`;
2. `∑ j : Fin p, β_conj j = 0`;
3. `∏ j : Fin p, ((γ_conj j : Kˣ) : K) = 1`, `((γ_conj 0 : Kˣ) : K) = γ`, and
   `((E (((γ_conj 0 : Kˣ) : K) * lam) : Kˣ) : K) = (N : K)`;
4. Every prime `q` has a logarithm `ℓ_q ∈ K` with `E(ℓ_q) = q`. -/
theorem galois_conjugate_torus_law_in_rat_barrier {p a : ℕ}
    (hp : Nat.Prime p) (hpa : p < a) (hcop : Nat.Coprime a p) (N : ℤ) (hN : 2 ≤ N) :
    let r : ℚ := (a : ℚ) / (p : ℚ)
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (τ lam β γ ζ : K),
      E 0 = 1 ∧ (∀ x y : K, E (x + y) = E x * E y) ∧ Function.Surjective E ∧
      (∀ z : K, E z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ) ∧
      ((E lam : Kˣ) : K) = (r : K) ∧ ((E ((r : K) * lam) : Kˣ) : K) = β ∧
      ((E (β * lam) : Kˣ) : K) = γ ∧ ((E (γ * lam) : Kˣ) : K) = (N : K) ∧
      β ^ p = (r : K) ^ a ∧ IsPrimitiveRoot ζ p ∧
      (∀ j : Fin p, (betaConj β ζ p j) ^ p = (r : K) ^ a) ∧
      betaConj β ζ p ⟨0, hp.pos⟩ = β ∧
      (∑ j : Fin p, betaConj β ζ p j = 0) ∧
      (∏ j : Fin p, ((gammaConj E lam β ζ p j : Kˣ) : K) = 1) ∧
      ((gammaConj E lam β ζ p ⟨0, hp.pos⟩ : Kˣ) : K) = γ ∧
      ((E (((gammaConj E lam β ζ p ⟨0, hp.pos⟩ : Kˣ) : K) * lam) : Kˣ) : K) = (N : K) ∧
      (∀ q : ℕ, Nat.Prime q → ∃ ℓ_q : K, ((E ℓ_q : Kˣ) : K) = (q : K)) := by
  intro r
  have hr : 1 < r := rat_base_gt_one hp hpa
  have hnonint : ¬ ∃ m : ℤ, r = (m : ℚ) := rat_base_not_int hp hcop
  obtain ⟨K, i1, i2, i3, i4, E, τ, lam, β, γ, -, -, h0, hadd, hsurj, -, -, -, -,
    -, -, -, hE1, hE2, hE3, hE4, -, -, hker, -⟩ :=
    PiTower.RationalTowerBarrier.r4_1b r hr hnonint N hN
  have hβp : β ^ p = (r : K) ^ a :=
    beta_pow_eq_rat_pow_of_exp h0 hadd hp.ne_zero hE1 hE2
  -- Obtain a primitive `p`-th root of unity `ζ : K` from `IsAlgClosed K` via `Polynomial.cyclotomic p K`.
  have hdeg_pos : 0 < (Polynomial.cyclotomic p K).degree := by
    rw [Polynomial.degree_cyclotomic]
    exact_mod_cast Nat.totient_pos.mpr hp.pos
  obtain ⟨ζ, hζ_root⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic p K) hdeg_pos.ne'
  have : NeZero (p : K) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
  have hζ : IsPrimitiveRoot ζ p :=
    (Polynomial.isRoot_cyclotomic_iff (R := K)).mp hζ_root
  have hγ0 : ((gammaConj E lam β ζ p ⟨0, hp.pos⟩ : Kˣ) : K) = γ := by
    dsimp only [gammaConj]
    rw [betaConj_zero β ζ hp.pos, hE3]
  refine ⟨K, i1, i2, i3, i4, E, τ, lam, β, γ, ζ, h0, hadd, hsurj, hker,
    hE1, hE2, hE3, hE4, hβp, hζ,
    betaConj_pow_eq hβp hζ, betaConj_zero β ζ hp.pos,
    sum_betaConj_eq_zero hp β hζ, prod_gammaConj_eq_one h0 hadd hp lam β hζ,
    hγ0, by rw [hγ0, hE4], exists_prime_log hsurj⟩

end S2_GaloisConjugateTorus

/-! ## Section 3: Lock 1B Main Theorem (`lock1b_galois_conjugate_torus_defect_one` & `22/7`) -/

section S3_Lock1BMainTheorem

/-- The `(p + 2)`-element Galois-conjugate torus tuple
`(τ, lam, β_conj 0 * lam, …, β_conj (p - 2) * lam, γ * lam)` in `K`. -/
def galoisTorusTuple {K : Type*} [Field K] (τ lam β γ ζ : K) (p : ℕ) (i : Fin (p + 2)) : K :=
  if i.1 = 0 then τ
  else if i.1 = 1 then lam
  else if i.1 < p + 1 then (ζ ^ (i.1 - 2) * β) * lam
  else γ * lam

/-- The `(p + 1)`-element base Galois torus tuple `(τ, lam, β_conj 0 * lam, …, β_conj (p - 2) * lam)`
obtained by dropping the top-rung generator `γ * lam`. -/
def galoisTorusBaseTuple {K : Type*} [Field K] (τ lam β γ ζ : K) (p : ℕ) (j : Fin (p + 1)) : K :=
  galoisTorusTuple τ lam β γ ζ p j.castSucc

@[simp]
theorem galoisTorusTuple_zero {K : Type*} [Field K] (τ lam β γ ζ : K) (p : ℕ) :
    galoisTorusTuple τ lam β γ ζ p 0 = τ := rfl

theorem galoisTorusTuple_succ_castSucc {K : Type*} [Field K] (τ lam β γ ζ : K) (p : ℕ)
    (k : Fin p) :
    galoisTorusTuple τ lam β γ ζ p k.succ.castSucc = cTuple β ζ p k * lam := by
  dsimp only [galoisTorusTuple, cTuple]
  by_cases hk0 : k.1 = 0
  · simp [hk0]
  · simp [hk0]

theorem galoisTorusTuple_last {K : Type*} [Field K] (τ lam β γ ζ : K) {p : ℕ} (hp : 0 < p) :
    galoisTorusTuple τ lam β γ ζ p (Fin.last (p + 1)) = γ * lam := by
  dsimp only [galoisTorusTuple]
  have hp0 : p ≠ 0 := hp.ne'
  simp [hp0]

/-- If `(c0 : ℂ) * gen 1 + b12 * gen 0 + (c3 : ℂ) * (gen 2 * gen 0) = 0` with `b12 ∈ cfg.B₀`,
algebraic independence of `cfg.gen` over `cfg.B₀` forces `c0 = 0`, `b12 = 0`, and `c3 = 0`. -/
theorem ratConfig_gen_linear_eq_zero {r : ℚ} {N : ℤ} (cfg : RatConfig r N)
    {c0 c3 : ℚ} {b12 : ℂ} (hb12 : b12 ∈ cfg.B₀)
    (hsum : (c0 : ℂ) * cfg.gen 1 + b12 * cfg.gen 0 + (c3 : ℂ) * (cfg.gen 2 * cfg.gen 0) = 0) :
    c0 = 0 ∧ b12 = 0 ∧ c3 = 0 := by
  let b0 : ↥cfg.B₀ := algebraMap ℚ ↥cfg.B₀ c0
  let b12B : ↥cfg.B₀ := ⟨b12, hb12⟩
  let b3 : ↥cfg.B₀ := algebraMap ℚ ↥cfg.B₀ c3
  let P : MvPolynomial (Fin 4) ↥cfg.B₀ :=
    MvPolynomial.C b0 * MvPolynomial.X 1 + MvPolynomial.C b12B * MvPolynomial.X 0 +
      MvPolynomial.C b3 * MvPolynomial.X 2 * MvPolynomial.X 0
  have hP_eval : MvPolynomial.aeval cfg.gen P = 0 := by
    simp only [P, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    change (c0 : ℂ) * cfg.gen 1 + b12 * cfg.gen 0 + (c3 : ℂ) * cfg.gen 2 * cfg.gen 0 = 0
    linear_combination hsum
  have hP0 : P = 0 := (algebraicIndependent_iff.mp cfg.hgen_ind) P hP_eval
  have hev : ∀ v : Fin 4 → ↥cfg.B₀, b0 * v 1 + b12B * v 0 + b3 * v 2 * v 0 = 0 := by
    intro v
    have h := congrArg (MvPolynomial.eval v) hP0
    simpa [P] using h
  have hc0 : c0 = 0 := by
    have h := congrArg Subtype.val (hev ![0, 1, 0, 0])
    simpa [b0] using h
  have hb12_0 : b12 = 0 := by
    have h := congrArg Subtype.val (hev ![1, 0, 0, 0])
    simpa [b12B] using h
  have hc3 : c3 = 0 := by
    have h := congrArg Subtype.val (hev ![1, 0, 1, 0])
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mul_zero, zero_add, mul_one] at h
    have h' : b12 + (c3 : ℂ) = 0 := h
    rw [hb12_0, zero_add] at h'
    exact Rat.cast_eq_zero.mp h'
  exact ⟨hc0, hb12_0, hc3⟩

/-- Master construction theorem for the `buildRatConfig` ELA model equipped with the primitive
`p`-th root of unity `ζ` and `ℚ`-linear independence of `galoisTorusTuple`. -/
theorem ratConfig_ela_galois_model {p a : ℕ}
    (hp : Nat.Prime p) (hpa : p < a) (hcop : Nat.Coprime a p) (N : ℤ) (hN : 2 ≤ N) :
    let r : ℚ := (a : ℚ) / (p : ℚ)
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (τ lam β γ ζ : K) (T_r : Submodule ℚ K),
      E 0 = 1 ∧ (∀ x y : K, E (x + y) = E x * E y) ∧ Function.Surjective E ∧
      Transcendental ℚ τ ∧ IsAlgebraic ℚ β ∧ ¬ (∃ q : ℚ, (q : K) = β) ∧ Transcendental ℚ γ ∧
      ((E lam : Kˣ) : K) = (r : K) ∧ ((E ((r : K) * lam) : Kˣ) : K) = β ∧
      ((E (β * lam) : Kˣ) : K) = γ ∧ ((E (γ * lam) : Kˣ) : K) = (N : K) ∧
      (∀ z : K, E z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ) ∧
      T_r = Submodule.span ℚ (Set.range ![lam, β * lam, γ * lam]) ∧
      Module.finrank ℚ T_r = 3 ∧
      (∀ V : Submodule ℚ K, FiniteDimensional ℚ V → ¬ T_r ≤ V →
        PiTower.FrozenRound4.ZilberPredimNonnegOverQBar (D := ⊤) (fun x => E x.1) V le_top) ∧
      IsPrimitiveRoot ζ p ∧
      LinearIndependent ℚ (galoisTorusTuple τ lam β γ ζ p) := by
  classical
  intro r
  have hr : 1 < r := rat_base_gt_one hp hpa
  have hnonint : ¬ ∃ m : ℤ, r = (m : ℚ) := rat_base_not_int hp hcop
  let cfg := buildRatConfig r hr hnonint N hN
  let P₀ := cfg.toPartialExpSubfield
  let K_sub := elaField P₀
  let K := ↥K_sub
  have : IsAlgClosed K := isAlgClosed_elaField P₀
  have : Countable K := countable_elaField P₀
  have hΩ_le_K : cfg.Ω_sub ≤ K_sub := elaChain_F_le_elaField P₀ 0
  let τ : K := ⟨cfg.gen 1, hΩ_le_K (cfg.hgen_mem 1)⟩
  let lam : K := ⟨cfg.gen 0, hΩ_le_K (cfg.hgen_mem 0)⟩
  let γ : K := ⟨cfg.gen 2, hΩ_le_K (cfg.hgen_mem 2)⟩
  let β : K := ⟨cfg.βC, hΩ_le_K (cfg.hB₀_le cfg.hβ_B₀)⟩
  let ζ_C : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (p : ℂ))
  have hζ_B₀ : ζ_C ∈ cfg.B₀ := primitiveRoot_mem_B₀ cfg hp
  let ζ : K := ⟨ζ_C, hΩ_le_K (cfg.hB₀_le hζ_B₀)⟩
  have hζC : IsPrimitiveRoot ζ_C p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  have hζ : IsPrimitiveRoot ζ p := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨Subtype.ext (by change ζ_C ^ p = 1; exact hζC.pow_eq_one), fun l hl => ?_⟩
    exact hζC.dvd_of_pow_eq_one l (congrArg Subtype.val hl)
  let tK : Fin 3 → K := ![lam, β * lam, γ * lam]
  let T_r : Submodule ℚ K := Submodule.span ℚ (Set.range tK)
  let emb : K →ₗ[ℚ] ℂ := Submodule.subtype K_sub.toSubmodule
  have hemb_inj : Function.Injective emb := Subtype.val_injective
  have htK_C : ∀ j : Fin 3, ((tK j : K) : ℂ) = cfg.y_C j.succ := by
    intro j
    fin_cases j <;> simp [tK, lam, β, γ, cfg.hy_eq] <;> rfl
  have hy_stage : ∀ j : Fin 4, cfg.y_C j ∈ (elaChain P₀ 0).D := fun j => cfg.y_mem j
  have hyK : ∀ j : Fin 4, cfg.y_C j ∈ K_sub := fun j =>
    hΩ_le_K (cfg.hD₀_le _ (cfg.y_mem j))
  have hE_y : ∀ j : Fin 4,
      ((elaExp P₀ ⟨cfg.y_C j, hyK j⟩ : Kˣ) : ℂ) = ![1, (r : ℂ), cfg.gen 2, (N : ℂ)] j := by
    intro j
    change ((elaExpC P₀ ⟨cfg.y_C j, hyK j⟩ : ℂˣ) : ℂ) = _
    rw [elaExpC_eq_stage P₀ _ 0 (hy_stage j)]
    exact cfg.hE₀_y j
  have hy_vals : cfg.y_C 0 = cfg.gen 1 ∧ cfg.y_C 1 = cfg.gen 0 ∧
      cfg.y_C 2 = cfg.βC * cfg.gen 0 ∧ cfg.y_C 3 = cfg.gen 2 * cfg.gen 0 := by
    rw [cfg.hy_eq]
    exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨hy0, hy1, hy2, hy3⟩ := hy_vals
  have h0 : elaExp P₀ 0 = 1 := elaExp_zero P₀
  have hadd : ∀ x y : K, elaExp P₀ (x + y) = elaExp P₀ x * elaExp P₀ y := elaExp_add P₀
  have hsurj : Function.Surjective (elaExp P₀) := elaExp_surjective P₀
  have hE1 : ((elaExp P₀ lam : Kˣ) : K) = (r : K) := by
    apply Subtype.ext
    have h := hE_y 1
    have hlam : lam = ⟨cfg.y_C 1, hyK 1⟩ := Subtype.ext hy1.symm
    rw [hlam]
    change _ = K_sub.val (r : K)
    rw [map_ratCast, h]
    simp
  have hE2 : ((elaExp P₀ ((r : K) * lam) : Kˣ) : K) = β := by
    apply Subtype.ext
    have hmem : (r : ℂ) * cfg.gen 0 ∈ cfg.D₀ := by
      have h1 : r • cfg.y_C 1 ∈ cfg.D₀ := cfg.D₀.smul_mem r (cfg.y_mem 1)
      rwa [Rat.smul_def, hy1] at h1
    change ((elaExpC P₀ ((r : K) * lam) : ℂˣ) : ℂ) = cfg.βC
    have hval : (((r : K) * lam : K) : ℂ) = (r : ℂ) * cfg.gen 0 := by
      change K_sub.val ((r : K) * lam) = _
      rw [map_mul, map_ratCast]; rfl
    have hmem' : (((r : K) * lam : K) : ℂ) ∈ (elaChain P₀ 0).D := by
      rw [hval]; exact hmem
    rw [elaExpC_eq_stage P₀ _ 0 hmem']
    have h2 := cfg.hE₀_ry hmem
    have hsub : (⟨(((r : K) * lam : K) : ℂ), hmem'⟩ : cfg.D₀) = ⟨(r : ℂ) * cfg.gen 0, hmem⟩ :=
      Subtype.ext hval
    exact (congrArg (fun d : cfg.D₀ => ((cfg.E₀ d : ℂˣ) : ℂ)) hsub).trans h2
  have hE3 : ((elaExp P₀ (β * lam) : Kˣ) : K) = γ := by
    apply Subtype.ext
    have hβl : β * lam = ⟨cfg.y_C 2, hyK 2⟩ := by
      apply Subtype.ext; change K_sub.val (β * lam) = _; rw [map_mul]; exact hy2.symm
    rw [hβl, hE_y 2]; rfl
  have hE4 : ((elaExp P₀ (γ * lam) : Kˣ) : K) = (N : K) := by
    apply Subtype.ext
    have hγl : γ * lam = ⟨cfg.y_C 3, hyK 3⟩ := by
      apply Subtype.ext; change K_sub.val (γ * lam) = _; rw [map_mul]; exact hy3.symm
    rw [hγl, hE_y 3]
    change _ = K_sub.val (N : K)
    rw [map_intCast]; rfl
  have hβp : β ^ p = (r : K) ^ a :=
    beta_pow_eq_rat_pow_of_exp h0 hadd hp.ne_zero hE1 hE2
  have hc_ind : LinearIndependent ℚ (cTuple β ζ p) :=
    galois_cyclotomic_linearIndependent hp hpa hcop hβp hζ
  have htorus_ind : LinearIndependent ℚ (galoisTorusTuple τ lam β γ ζ p) := by
    rw [Fintype.linearIndependent_iff]
    intro q hq
    have hsplit : q 0 • galoisTorusTuple τ lam β γ ζ p 0 +
        (∑ k : Fin p, q k.succ.castSucc • galoisTorusTuple τ lam β γ ζ p k.succ.castSucc) +
        q (Fin.last (p + 1)) • galoisTorusTuple τ lam β γ ζ p (Fin.last (p + 1)) = 0 := by
      have h1 := hq
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ, Fin.castSucc_zero] at h1
      exact h1
    rw [galoisTorusTuple_zero, galoisTorusTuple_last τ lam β γ ζ hp.pos] at hsplit
    let b_mid : K := ∑ k : Fin p, q k.succ.castSucc • cTuple β ζ p k
    have hmid_eq : (∑ k : Fin p, q k.succ.castSucc • galoisTorusTuple τ lam β γ ζ p k.succ.castSucc) =
        b_mid * lam := by
      dsimp only [b_mid]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [galoisTorusTuple_succ_castSucc, Rat.smul_def, Rat.smul_def, mul_assoc]
    rw [hmid_eq, Rat.smul_def, Rat.smul_def] at hsplit
    have hC_sum : (q 0 : ℂ) * cfg.gen 1 + (b_mid : ℂ) * cfg.gen 0 +
        (q (Fin.last (p + 1)) : ℂ) * (cfg.gen 2 * cfg.gen 0) = 0 := by
      have h1 : K_sub.val ((q 0 : K) * τ + b_mid * lam +
          (q (Fin.last (p + 1)) : K) * (γ * lam)) = K_sub.val 0 :=
        congrArg K_sub.val hsplit
      simp only [map_add, map_mul, map_ratCast, map_zero] at h1
      exact h1
    have hb_mid_B₀ : (b_mid : ℂ) ∈ cfg.B₀ := by
      change K_sub.val (∑ k : Fin p, q k.succ.castSucc • cTuple β ζ p k) ∈ cfg.B₀
      rw [map_sum]
      refine sum_mem fun k _ => ?_
      rw [Rat.smul_def, map_mul, map_ratCast]
      refine cfg.B₀.mul_mem (SubfieldClass.ratCast_mem cfg.B₀ _) ?_
      dsimp only [cTuple]
      split_ifs
      · exact cfg.B₀.one_mem
      · change (ζ_C ^ (k.1 - 1)) * cfg.βC ∈ cfg.B₀
        exact cfg.B₀.mul_mem (pow_mem hζ_B₀ _) cfg.hβ_B₀
    obtain ⟨hq0, hb_mid0, hqlast⟩ := ratConfig_gen_linear_eq_zero cfg hb_mid_B₀ hC_sum
    have hb_mid_K : b_mid = 0 := Subtype.ext hb_mid0
    have hq_mid : ∀ k : Fin p, q k.succ.castSucc = 0 :=
      (Fintype.linearIndependent_iff.mp hc_ind) (fun k => q k.succ.castSucc) hb_mid_K
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact hqlast
    · refine Fin.cases ?_ (fun k => ?_) j
      · exact hq0
      · exact hq_mid k
  have htK_li : LinearIndependent ℚ tK := by
    have hC : LinearIndependent ℚ (fun j : Fin 3 => cfg.y_C j.succ) :=
      cfg.hy_ind.comp _ (Fin.succ_injective _)
    apply LinearIndependent.of_comp emb
    convert hC using 1
    funext j
    exact htK_C j
  have hTr_rank : Module.finrank ℚ T_r = 3 := by
    rw [finrank_span_eq_card htK_li, Fintype.card_fin]
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance,
    elaExp P₀, τ, lam, β, γ, ζ, T_r, h0, hadd, hsurj,
    ?_, ?_, ?_, ?_, hE1, hE2, hE3, hE4, ?_, rfl, hTr_rank, ?_, hζ, htorus_ind⟩
  · -- `τ` transcendental
    intro halg
    apply cfg.hgen_ind.transcendental 1
    rcases halg with ⟨p_poly, hp_ne, hpeval⟩
    refine ⟨p_poly.map (algebraMap ℚ ↥cfg.B₀), Polynomial.map_ne_zero hp_ne, ?_⟩
    have hcomp : Polynomial.aeval (cfg.gen 1) (p_poly.map (algebraMap ℚ ↥cfg.B₀)) =
        ((Polynomial.aeval τ p_poly : K) : ℂ) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.aeval_def]
      exact (Polynomial.hom_eval₂ p_poly (algebraMap ℚ K) K_sub.val.toRingHom τ).symm
    rw [hcomp, hpeval]; rfl
  · -- `β` algebraic
    exact (finrank_adjoin_beta_eq_prime hp hpa hcop hβp).1.isAlgebraic
  · -- `β` irrational
    rintro ⟨c, hc⟩
    apply cfg.hβ_irr c
    have h1 := congrArg (fun z : K => (z : ℂ)) hc
    rw [← map_ratCast K_sub.val c]
    exact h1
  · -- `γ` transcendental
    intro halg
    apply cfg.hgen_ind.transcendental 2
    rcases halg with ⟨p_poly, hp_ne, hpeval⟩
    refine ⟨p_poly.map (algebraMap ℚ ↥cfg.B₀), Polynomial.map_ne_zero hp_ne, ?_⟩
    have hcomp : Polynomial.aeval (cfg.gen 2) (p_poly.map (algebraMap ℚ ↥cfg.B₀)) =
        ((Polynomial.aeval γ p_poly : K) : ℂ) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.aeval_def]
      exact (Polynomial.hom_eval₂ p_poly (algebraMap ℚ K) K_sub.val.toRingHom γ).symm
    rw [hcomp, hpeval]; rfl
  · -- kernel
    intro z
    rw [elaExp_ker P₀ z]
    constructor
    · rintro ⟨hzD₀, hE0⟩
      rcases (cfg.hE₀_ker ⟨z.1, hzD₀⟩).mp hE0 with ⟨k, hk⟩
      refine ⟨k, Subtype.ext ?_⟩
      change (z : ℂ) = K_sub.val ((k : K) * τ)
      simp only [map_mul, map_intCast]
      exact hk
    · rintro ⟨k, hk⟩
      have hkC : (z : ℂ) = (k : ℂ) * cfg.gen 1 := by
        have h1 : (z : ℂ) = K_sub.val ((k : K) * τ) := congrArg (fun w : K => (w : ℂ)) hk
        simp only [map_mul, map_intCast] at h1
        exact h1
      have hzD₀ : z.1 ∈ cfg.D₀ := by
        have hmem : (k : ℚ) • cfg.y_C 0 ∈ cfg.D₀ := cfg.D₀.smul_mem _ (cfg.y_mem 0)
        have hEq : (k : ℚ) • cfg.y_C 0 = (z : ℂ) := by
          rw [hkC, Rat.smul_def, hy0]; push_cast; ring
        exact hEq ▸ hmem
      exact ⟨hzD₀, (cfg.hE₀_ker ⟨z.1, hzD₀⟩).mpr ⟨k, hkC⟩⟩
  · -- Zilber predimension on subspaces not containing `T_r`
    intro V hV_fd hnot_T
    unfold PiTower.FrozenRound4.ZilberPredimNonnegOverQBar
    rw [trdeg_adjoin_algCl_eq, ← Module.finrank_eq_rank ℚ V]
    let V_C : Submodule ℚ ℂ := V.map emb
    have hV_fin_eq : Module.finrank ℚ V_C = Module.finrank ℚ V :=
      (Submodule.equivMapOfInjective emb hemb_inj V).finrank_eq.symm
    have hV_C_fd : FiniteDimensional ℚ V_C :=
      (Submodule.equivMapOfInjective emb hemb_inj V).finiteDimensional
    let bV := Module.finBasis ℚ V_C
    have hex_stage : ∀ i : Fin (Module.finrank ℚ V_C),
        ∃ n : ℕ, (bV i : ℂ) ∈ (elaChain P₀ n).D := by
      intro i
      rcases (bV i).2 with ⟨u, _, hu_eq⟩
      obtain ⟨s, hs⟩ := (mem_elaField_iff P₀ u.1).mp u.2
      obtain ⟨n, hn⟩ := elaChain_mem_D_eventually P₀ s hs
      exact ⟨n, hu_eq ▸ hn⟩
    choose n_of hn_of using hex_stage
    let M : ℕ := Finset.univ.sup n_of
    have hVM : V_C ≤ (elaChain P₀ M).D := by
      intro w hw
      have hw_sum : (⟨w, hw⟩ : V_C) = ∑ i, bV.repr ⟨w, hw⟩ i • bV i := (bV.sum_repr _).symm
      have hwC : w = ∑ i, bV.repr ⟨w, hw⟩ i • (bV i : ℂ) := by
        have h1 := congrArg (fun u : V_C => (u : ℂ)) hw_sum
        rw [Submodule.coe_sum] at h1
        exact h1
      rw [hwC]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      exact (elaChain_extends P₀ (Finset.le_sup (f := n_of) (Finset.mem_univ i))).hD (hn_of i)
    have hS3 := S3_relative_predim_chain (elaChain P₀) (elaChain_isFreeStep P₀) M V_C hV_C_fd hVM
    let W_C : Submodule ℚ ℂ := V_C ⊓ P₀.D
    let W_Ω : Submodule ℚ ↥cfg.Ω_sub := W_C.comap (Submodule.subtype cfg.Ω_sub.toSubmodule)
    have hW_le : W_Ω ≤ cfg.D₀_in_Ω := fun _ hx => hx.2
    have hW_T : ∃ j : Fin 4, j ≠ 0 ∧ ∀ w ∈ W_Ω, (w : ℂ) ≠ cfg.y_C j := by
      by_contra hcon
      push Not at hcon
      apply hnot_T
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      obtain ⟨w, hw, hwe⟩ := hcon i.succ (Fin.succ_ne_zero i)
      rcases hw.1 with ⟨v, hvV, hvw⟩
      have hv_eq : v = tK i := by
        apply Subtype.ext
        rw [htK_C i]
        exact hvw.trans hwe
      exact hv_eq ▸ hvV
    have hT1b := cfg.predim_of_not_T hr hN W_Ω hW_le hW_T
    unfold PiTower.ExponentialFieldBarrier.ZilberPredimNonnegOverQBar at hT1b
    rw [trdeg_adjoin_algCl_eq] at hT1b
    let eW : W_Ω ≃ₗ[ℚ] W_C :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, cfg.hD₀_le x.1 x.2.2⟩, x.2⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hW_C_fd : FiniteDimensional ℚ W_C := Submodule.finiteDimensional_of_le inf_le_left
    have hW_Ω_fd : FiniteDimensional ℚ W_Ω := eW.symm.finiteDimensional
    have hW_fin_eq : Module.finrank ℚ W_Ω = Module.finrank ℚ W_C := eW.finrank_eq
    let L₀_C : IntermediateField ℚ ℂ :=
      IntermediateField.adjoin ℚ (expGraphSetC P₀ W_C inf_le_right)
    let L₀_Ω : IntermediateField ℚ ↥cfg.Ω_sub :=
      IntermediateField.adjoin ℚ
        (PiTower.ExponentialFieldBarrier.expGraphSet cfg.E₀_in_Ω W_Ω hW_le)
    have htr_L0 : Algebra.trdeg ℚ ↥L₀_Ω ≤ Algebra.trdeg ℚ ↥L₀_C := by
      have hmap_le : L₀_Ω.map cfg.Ω_sub.val ≤ L₀_C := by
        rintro _ ⟨u, hu, rfl⟩
        have hsub : L₀_Ω ≤ L₀_C.comap cfg.Ω_sub.val := by
          rw [IntermediateField.adjoin_le_iff]
          rintro z (hz | ⟨x, rfl⟩)
          · exact IntermediateField.subset_adjoin ℚ _ (Or.inl hz)
          · exact IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨⟨x.1.1, x.2⟩, rfl⟩)
        exact hsub hu
      let ψ : ↥L₀_Ω →ₐ[ℚ] ↥L₀_C :=
        (IntermediateField.inclusion hmap_le).comp (L₀_Ω.equivMap cfg.Ω_sub.val).toAlgHom
      exact trdeg_le_of_injective ψ
        ((IntermediateField.inclusion_injective hmap_le).comp
          (L₀_Ω.equivMap cfg.Ω_sub.val).injective)
    have hW_C_le_trL0 : (Module.finrank ℚ W_C : Cardinal) ≤ Algebra.trdeg ℚ ↥L₀_C := by
      rw [← hW_fin_eq, Module.finrank_eq_rank ℚ W_Ω]
      exact hT1b.trans htr_L0
    have hL0_le_P0 : L₀_C ≤ P₀.F := by
      rw [IntermediateField.adjoin_le_iff]
      rintro w (hw | ⟨x, rfl⟩)
      · exact P₀.hD_le w hw.2
      · exact P₀.hE_mem ⟨x.1, x.2.2⟩
    let S_V_C : Set ℂ := expGraphSetC (elaChain P₀ M) V_C hVM
    have hL0_le_LV : L₀_C ≤ IntermediateField.adjoin ℚ S_V_C := by
      rw [IntermediateField.adjoin_le_iff]
      rintro w (hw | ⟨x, rfl⟩)
      · exact IntermediateField.subset_adjoin ℚ S_V_C (Or.inl hw.1)
      · refine IntermediateField.subset_adjoin ℚ S_V_C (Or.inr ⟨⟨x.1, x.2.1⟩, ?_⟩)
        exact congrArg (fun u : ℂˣ => (u : ℂ))
          ((elaChain_extends P₀ (Nat.zero_le M)).hE x.1 x.2.2)
    have hadd_base := trdeg_add_base_le hL0_le_P0 S_V_C hL0_le_LV
    let L_V_C : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ S_V_C
    let L_V_K : IntermediateField ℚ K :=
      IntermediateField.adjoin ℚ
        (PiTower.FrozenRound4.expGraphSet (D := ⊤) (fun x => elaExp P₀ x.1) V le_top)
    have htr_LV : Algebra.trdeg ℚ ↥L_V_C ≤ Algebra.trdeg ℚ ↥L_V_K := by
      have hsub : L_V_C ≤ L_V_K.map K_sub.val := by
        rw [IntermediateField.adjoin_le_iff]
        rintro w (⟨v, hvV, rfl⟩ | ⟨⟨w', ⟨v, hvV, hvw⟩⟩, rfl⟩)
        · exact ⟨v, IntermediateField.subset_adjoin ℚ _ (Or.inl hvV), rfl⟩
        · refine ⟨((elaExp P₀ v : Kˣ) : K),
            IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨⟨v, hvV⟩, rfl⟩), ?_⟩
          change ((elaExpC P₀ v : ℂˣ) : ℂ) = _
          have hvM : v.1 ∈ (elaChain P₀ M).D := hVM ⟨v, hvV, rfl⟩
          rw [elaExpC_eq_stage P₀ v M hvM]
          congr 2
          exact Subtype.ext hvw
      let ψ : ↥L_V_C →ₐ[ℚ] ↥L_V_K :=
        (L_V_K.equivMap K_sub.val).symm.toAlgHom.comp (IntermediateField.inclusion hsub)
      exact trdeg_le_of_injective ψ
        ((L_V_K.equivMap K_sub.val).symm.injective.comp
          (IntermediateField.inclusion_injective hsub))
    calc (Module.finrank ℚ V : Cardinal)
        = (Module.finrank ℚ V_C : Cardinal) := by rw [hV_fin_eq]
      _ ≤ Algebra.trdeg ↥P₀.F (IntermediateField.adjoin ↥P₀.F S_V_C) +
            (Module.finrank ℚ W_C : Cardinal) := hS3
      _ ≤ Algebra.trdeg ↥P₀.F (IntermediateField.adjoin ↥P₀.F S_V_C) +
            Algebra.trdeg ℚ ↥L₀_C := by gcongr
      _ = Algebra.trdeg ℚ ↥L₀_C +
            Algebra.trdeg ↥P₀.F (IntermediateField.adjoin ↥P₀.F S_V_C) := add_comm _ _
      _ ≤ Algebra.trdeg ℚ ↥L_V_C := hadd_base
      _ ≤ Algebra.trdeg ℚ ↥L_V_K := htr_LV

/-- Every Galois conjugate branch `betaConj β ζ p j * lam` (`j : Fin p`) lies in the base
`(p + 1)`-dimensional subspace `W_p = span_ℚ(galoisTorusBaseTuple)`, and hence in `V_p`. -/
theorem betaConj_mul_lam_mem_base_span {K : Type*} [Field K] [CharZero K] {p : ℕ}
    (hp : Nat.Prime p) (τ lam β γ : K) {ζ : K} (hζ : IsPrimitiveRoot ζ p) (j : Fin p) :
    betaConj β ζ p j * lam ∈
      Submodule.span ℚ (Set.range (galoisTorusBaseTuple τ lam β γ ζ p)) := by
  let W_p : Submodule ℚ K := Submodule.span ℚ (Set.range (galoisTorusBaseTuple τ lam β γ ζ p))
  have hlt_mem : ∀ i : Fin p, i.1 < p - 1 → betaConj β ζ p i * lam ∈ W_p := by
    intro i hi
    let k : Fin p := ⟨i.1 + 1, by omega⟩
    have hk : galoisTorusBaseTuple τ lam β γ ζ p k.succ = betaConj β ζ p i * lam := by
      dsimp only [galoisTorusBaseTuple]
      rw [galoisTorusTuple_succ_castSucc]
      have hk0 : k.1 ≠ 0 := by change i.1 + 1 ≠ 0; omega
      have hsub : k.1 - 1 = i.1 := by change i.1 + 1 - 1 = i.1; omega
      simp [cTuple, betaConj, hk0, hsub]
    rw [← hk]
    exact Submodule.subset_span ⟨k.succ, rfl⟩
  by_cases hj : j.1 < p - 1
  · exact hlt_mem j hj
  · have hjp : j.1 = p - 1 := by have := j.2; omega
    have hsum0 : (∑ i : Fin p, (betaConj β ζ p i * lam)) = 0 := by
      rw [← Finset.sum_mul, sum_betaConj_eq_zero hp β hζ, zero_mul]
    rw [← Finset.add_sum_erase Finset.univ (fun i => betaConj β ζ p i * lam) (Finset.mem_univ j)] at hsum0
    have hj_eq : betaConj β ζ p j * lam =
        - ∑ i ∈ Finset.univ.erase j, (betaConj β ζ p i * lam) :=
      eq_neg_of_add_eq_zero_left hsum0
    rw [hj_eq]
    refine W_p.neg_mem (W_p.sum_mem fun i hi => hlt_mem i ?_)
    have hne : i.1 ≠ j.1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
    have := i.2
    omega

theorem betaConj_mul_lam_mem_span {K : Type*} [Field K] [CharZero K] {p : ℕ}
    (hp : Nat.Prime p) (τ lam β γ : K) {ζ : K} (hζ : IsPrimitiveRoot ζ p) (j : Fin p) :
    betaConj β ζ p j * lam ∈
      Submodule.span ℚ (Set.range (galoisTorusTuple τ lam β γ ζ p)) := by
  refine Submodule.span_mono ?_ (betaConj_mul_lam_mem_base_span hp τ lam β γ hζ j)
  rintro _ ⟨s, rfl⟩
  exact ⟨s.castSucc, rfl⟩

/-- The `(p + 1)` transcendental/torus generators `(τ, lam, γ_conj 0, …, γ_conj (p - 2))` over which
every element of `V_p ∪ E(V_p)` is algebraic. -/
def galoisTorusGenerators {K : Type*} [Field K] (E : K → Kˣ) (τ lam β ζ : K) (p : ℕ)
    (s : Fin (p + 1)) : K :=
  if hs0 : s.1 = 0 then τ
  else if hs1 : s.1 = 1 then lam
  else ((gammaConj E lam β ζ p ⟨s.1 - 2, by omega⟩ : Kˣ) : K)

/-- Every element of `Set.range galoisTorusTuple ∪ Set.range (E ∘ galoisTorusTuple)` is algebraic
over the `(p + 1)`-generator field `ℚ(galoisTorusGenerators E τ lam β ζ p)`. -/
theorem galoisTorusTuple_isAlgebraic_over_generators {K : Type*} [Field K] [CharZero K]
    {E : K → Kˣ} {p : ℕ} (hp : Nat.Prime p) {r : ℚ} {N : ℤ}
    {τ lam β γ ζ : K}
    (hβ_alg : IsAlgebraic ℚ β) (hζ : IsPrimitiveRoot ζ p)
    (hEτ : ((E τ : Kˣ) : K) = 1)
    (hElam : ((E lam : Kˣ) : K) = (r : K))
    (hEβlam : ((E (β * lam) : Kˣ) : K) = γ)
    (hEγlam : ((E (γ * lam) : Kˣ) : K) = (N : K)) :
    let g := galoisTorusGenerators E τ lam β ζ p
    let G := IntermediateField.adjoin ℚ (Set.range g)
    ∀ x ∈ Set.range (galoisTorusTuple τ lam β γ ζ p) ∪
        Set.range (fun i => ((E (galoisTorusTuple τ lam β γ ζ p i) : Kˣ) : K)),
      IsAlgebraic ↥G x := by
  intro g G
  have hp2 : 2 ≤ p := hp.two_le
  have hmemAlg : ∀ z ∈ G, IsAlgebraic ↥G z := fun z hz =>
    isAlgebraic_algebraMap (R := ↥G) (A := K) ⟨z, hz⟩
  have hτG : τ ∈ G := by
    have h0 : g ⟨0, by omega⟩ = τ := by simp [g, galoisTorusGenerators]
    rw [← h0]; exact IntermediateField.subset_adjoin ℚ _ ⟨⟨0, by omega⟩, rfl⟩
  have hlamG : lam ∈ G := by
    have h1 : g ⟨1, by omega⟩ = lam := by simp [g, galoisTorusGenerators]
    rw [← h1]; exact IntermediateField.subset_adjoin ℚ _ ⟨⟨1, by omega⟩, rfl⟩
  have hγconjG : ∀ j : Fin p, j.1 < p - 1 → ((gammaConj E lam β ζ p j : Kˣ) : K) ∈ G := by
    intro j hj
    let s : Fin (p + 1) := ⟨j.1 + 2, by omega⟩
    have hs : g s = ((gammaConj E lam β ζ p j : Kˣ) : K) := by
      simp [g, galoisTorusGenerators, s]
    rw [← hs]
    exact IntermediateField.subset_adjoin ℚ _ ⟨s, rfl⟩
  have hγG : γ ∈ G := by
    have h0 : ((gammaConj E lam β ζ p ⟨0, hp.pos⟩ : Kˣ) : K) = γ := by
      dsimp only [gammaConj]
      rw [betaConj_zero β ζ hp.pos, hEβlam]
    rw [← h0]
    exact hγconjG ⟨0, hp.pos⟩ (by change 0 < p - 1; omega)
  have hζ_int : IsIntegral ℚ ζ :=
    ⟨X ^ p - C 1, monic_X_pow_sub_C 1 hp.ne_zero, by simp [hζ.pow_eq_one]⟩
  have hc_alg : ∀ k : Fin p, IsAlgebraic ↥G (cTuple β ζ p k) := by
    intro k
    have hcQ : IsAlgebraic ℚ (cTuple β ζ p k) := by
      dsimp only [cTuple]
      split_ifs
      · exact isAlgebraic_one
      · exact ((hζ_int.pow (k.1 - 1)).mul hβ_alg.isIntegral).isAlgebraic
    exact hcQ.tower_top ↥G
  rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [galoisTorusTuple_last τ lam β γ ζ hp.pos]
      exact hmemAlg _ (G.mul_mem hγG hlamG)
    · refine Fin.cases ?_ (fun k => ?_) j
      · rw [Fin.castSucc_zero, galoisTorusTuple_zero]
        exact hmemAlg _ hτG
      · rw [galoisTorusTuple_succ_castSucc]
        exact (hc_alg k).mul (hmemAlg _ hlamG)
  · dsimp only
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [galoisTorusTuple_last τ lam β γ ζ hp.pos, hEγlam]
      exact hmemAlg _ (G.intCast_mem N)
    · refine Fin.cases ?_ (fun k => ?_) j
      · rw [Fin.castSucc_zero, galoisTorusTuple_zero, hEτ]
        exact hmemAlg _ G.one_mem
      · rw [galoisTorusTuple_succ_castSucc]
        by_cases hk0 : k.1 = 0
        · have hc0 : cTuple β ζ p k = 1 := by simp [cTuple, hk0]
          rw [hc0, one_mul, hElam]
          exact hmemAlg _ (SubfieldClass.ratCast_mem G r)
        · let j' : Fin p := ⟨k.1 - 1, by omega⟩
          have hj'_lt : j'.1 < p - 1 := by change k.1 - 1 < p - 1; have := k.2; omega
          have hcj : cTuple β ζ p k * lam = betaConj β ζ p j' * lam := by
            simp [cTuple, betaConj, hk0, j']
          rw [hcj]
          exact hmemAlg _ (hγconjG j' hj'_lt)

/-- **Section 3 Main Theorem (`lock1b_galois_conjugate_torus_defect_one`):**
For every prime `p`, integer `a > p` coprime to `p` (`r = a / p`), and integer `N ≥ 2`, there exists
a countable algebraically closed characteristic-zero exponential field `(K, E)` with cyclic kernel
`τ ℤ` and `^4_λ r = N` containing a primitive `p`-th root of unity `ζ : K` such that:
1. `β ^ p = (r : K) ^ a`, `Module.finrank ℚ ℚ⟮β⟯ = p`, and `LinearIndependent ℚ (cTuple β ζ p)`;
2. The `p` Galois-conjugate branches `β_conj j = ζ ^ j * β` and `γ_conj j = E(β_conj j * lam)`
   satisfy `(β_conj j) ^ p = (r : K) ^ a`, `∑ j, β_conj j = 0`, and the exact Galois-conjugate
   torus product law `∏ j, γ_conj j = 1` with `γ_conj 0 = γ` and `E(γ_conj 0 * lam) = N`;
3. Every prime `q` has a logarithm `ℓ_q ∈ K` with `E(ℓ_q) = q`;
4. The `(p + 2)`-element tuple `galoisTorusTuple τ lam β γ ζ p` is `ℚ`-linearly independent, its
   `ℚ`-span `V_p` has `Module.finrank ℚ V_p = p + 2`, contains all `p` conjugate branches
   `β_conj j * lam` (`j : Fin p`), and has **exact Schanuel defect `δ = 1`**:
   `trdeg_{ℚ̄} ℚ̄(V_p ∪ E(V_p)) + 1 = p + 2`;
5. `(K, E)` simultaneously satisfies `SatisfiesStrongFourExpFull K E`, `SatisfiesStrongFourExp K E`,
   `SatisfiesFourExp K E`, `SatisfiesFiveExp K E`, `SatisfiesSixExp K E`, `SatisfiesLWOverQBar K E`,
   `SatisfiesLW K E`, `SatisfiesAIL K E`, `SatisfiesSchanuelDefect K E 1`,
   `SatisfiesSchanuelDefectSubspace K E 1`, and zero-defect `n`-tuple Schanuel over `ℚ` for all
   `n ≤ 2`. -/
theorem lock1b_galois_conjugate_torus_defect_one {p a : ℕ}
    (hp : Nat.Prime p) (hpa : p < a) (hcop : Nat.Coprime a p) (N : ℤ) (hN : 2 ≤ N) :
    let r : ℚ := (a : ℚ) / (p : ℚ)
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (τ lam β γ ζ : K) (V_p : Submodule ℚ K),
      E 0 = 1 ∧ (∀ x y : K, E (x + y) = E x * E y) ∧ Function.Surjective E ∧
      Transcendental ℚ τ ∧ IsAlgebraic ℚ β ∧ ¬ (∃ q : ℚ, (q : K) = β) ∧ Transcendental ℚ γ ∧
      ((E lam : Kˣ) : K) = (r : K) ∧ ((E ((r : K) * lam) : Kˣ) : K) = β ∧
      ((E (β * lam) : Kˣ) : K) = γ ∧ ((E (γ * lam) : Kˣ) : K) = (N : K) ∧
      (∀ z : K, E z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ) ∧
      β ^ p = (r : K) ^ a ∧ Module.finrank ℚ ℚ⟮β⟯ = p ∧
      IsPrimitiveRoot ζ p ∧ LinearIndependent ℚ (cTuple β ζ p) ∧
      (∀ j : Fin p, (betaConj β ζ p j) ^ p = (r : K) ^ a) ∧
      betaConj β ζ p ⟨0, hp.pos⟩ = β ∧
      (∑ j : Fin p, betaConj β ζ p j = 0) ∧
      (∏ j : Fin p, ((gammaConj E lam β ζ p j : Kˣ) : K) = 1) ∧
      ((gammaConj E lam β ζ p ⟨0, hp.pos⟩ : Kˣ) : K) = γ ∧
      ((E (((gammaConj E lam β ζ p ⟨0, hp.pos⟩ : Kˣ) : K) * lam) : Kˣ) : K) = (N : K) ∧
      (∀ q : ℕ, Nat.Prime q → ∃ ℓ_q : K, ((E ℓ_q : Kˣ) : K) = (q : K)) ∧
      V_p = Submodule.span ℚ (Set.range (galoisTorusTuple τ lam β γ ζ p)) ∧
      LinearIndependent ℚ (galoisTorusTuple τ lam β γ ζ p) ∧
      Module.finrank ℚ V_p = p + 2 ∧
      (∀ j : Fin p, betaConj β ζ p j * lam ∈ V_p) ∧
      Algebra.trdeg ↥(algebraicClosure ℚ K)
        (IntermediateField.adjoin ↥(algebraicClosure ℚ K)
          (PiTower.FrozenRound4.expGraphSet (D := ⊤) (fun x => E x.1) V_p le_top)) + 1 =
        ((p + 2 : ℕ) : Cardinal) ∧
      SatisfiesStrongFourExpFull K E ∧ SatisfiesStrongFourExp K E ∧
      SatisfiesFourExp K E ∧ SatisfiesFiveExp K E ∧ SatisfiesSixExp K E ∧
      SatisfiesLWOverQBar K E ∧ SatisfiesLW K E ∧ SatisfiesAIL K E ∧
      SatisfiesSchanuelDefect K E 1 ∧ SatisfiesSchanuelDefectSubspace K E 1 ∧
      ¬ SatisfiesSchanuelDefect K E 0 ∧
      (∀ (n : ℕ), n ≤ 2 → ∀ (u : Fin n → K), LinearIndependent ℚ u →
        (n : Cardinal) ≤
          Algebra.trdeg ℚ
            (IntermediateField.adjoin ℚ
              (Set.range u ∪ Set.range (fun i => ((E (u i) : Kˣ) : K))))) := by
  intro r
  have hr : 1 < r := rat_base_gt_one hp hpa
  obtain ⟨K, i1, i2, i3, i4, E, τ, lam, β, γ, ζ, T_r, h0, hadd, hsurj, hτ, hβ, hβirr, hγ,
    hE1, hE2, hE3, hE4, hker, hTr_eq, hTr_rank, hpred, hζ, htorus_ind⟩ :=
    ratConfig_ela_galois_model hp hpa hcop N hN
  have hβp : β ^ p = (r : K) ^ a :=
    beta_pow_eq_rat_pow_of_exp h0 hadd hp.ne_zero hE1 hE2
  have hfin_β : Module.finrank ℚ ℚ⟮β⟯ = p :=
    (finrank_adjoin_beta_eq_prime hp hpa hcop hβp).2.1
  have hc_ind : LinearIndependent ℚ (cTuple β ζ p) :=
    galois_cyclotomic_linearIndependent hp hpa hcop hβp hζ
  let V_p : Submodule ℚ K := Submodule.span ℚ (Set.range (galoisTorusTuple τ lam β γ ζ p))
  have : FiniteDimensional ℚ V_p :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
  have hVp_rank : Module.finrank ℚ V_p = p + 2 := by
    rw [finrank_span_eq_card htorus_ind, Fintype.card_fin]
  have : FiniteDimensional ℚ T_r := Module.finite_of_finrank_pos (by omega)
  have hTr_ne_bot : T_r ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hTr_rank
    omega
  have hS1 : SatisfiesSchanuelDefectSubspace K E 1 :=
    satisfiesSchanuelDefectSubspace_one_of_predim_avoiding E T_r hTr_ne_bot hpred
  have hT1 : SatisfiesSchanuelDefect K E 1 :=
    satisfiesSchanuelDefect_of_satisfiesSchanuelDefectSubspace h0 hadd hS1
  have hUp2 : SatisfiesSchanuelPredimUpTo K E 2 :=
    satisfiesSchanuelPredimUpTo_of_predim_avoiding_subspace E T_r (by omega) hpred
  have hEτ : ((E τ : Kˣ) : K) = 1 := by
    have h1 : E τ = 1 := (hker τ).mpr ⟨1, by simp⟩
    rw [h1, Units.val_one]
  have halg_gen :=
    galoisTorusTuple_isAlgebraic_over_generators hp hβ hζ hEτ hE1 hE3 hE4
  have htr_le : Algebra.trdeg ↥(algebraicClosure ℚ K)
      (IntermediateField.adjoin ↥(algebraicClosure ℚ K)
        (PiTower.FrozenRound4.expGraphSet (D := ⊤) (fun x => E x.1) V_p le_top)) ≤
      ((p + 1 : ℕ) : Cardinal) := by
    rw [trdeg_expGraphSet_span_eq E h0 hadd (galoisTorusTuple τ lam β γ ζ p)]
    exact trdeg_tupleSet_le_of_isAlgebraic E (galoisTorusTuple τ lam β γ ζ p)
      (galoisTorusGenerators E τ lam β ζ p) halg_gen
  have hnot_le : ¬ ((p + 2 : ℕ) : Cardinal) ≤
      Algebra.trdeg ↥(algebraicClosure ℚ K)
        (IntermediateField.adjoin ↥(algebraicClosure ℚ K)
          (PiTower.FrozenRound4.expGraphSet (D := ⊤) (fun x => E x.1) V_p le_top)) := by
    intro hle
    have h1 : ((p + 2 : ℕ) : Cardinal) ≤ ((p + 1 : ℕ) : Cardinal) := hle.trans htr_le
    have h2 : p + 2 ≤ p + 1 := by exact_mod_cast h1
    omega
  have hlow : ((p + 2 : ℕ) : Cardinal) ≤
      Algebra.trdeg ↥(algebraicClosure ℚ K)
        (IntermediateField.adjoin ↥(algebraicClosure ℚ K)
          (PiTower.FrozenRound4.expGraphSet (D := ⊤) (fun x => E x.1) V_p le_top)) + 1 := by
    have h := hS1 V_p inferInstance
    rwa [hVp_rank] at h
  have hexact : Algebra.trdeg ↥(algebraicClosure ℚ K)
      (IntermediateField.adjoin ↥(algebraicClosure ℚ K)
        (PiTower.FrozenRound4.expGraphSet (D := ⊤) (fun x => E x.1) V_p le_top)) + 1 =
      ((p + 2 : ℕ) : Cardinal) :=
    cardinal_add_one_eq_of_le_of_not_le hlow hnot_le
  have hT0 : ¬ SatisfiesSchanuelDefect K E 0 :=
    not_satisfiesSchanuelDefect_of_isAlgebraic E 0
      (galoisTorusTuple τ lam β γ ζ p) htorus_ind
      (galoisTorusGenerators E τ lam β ζ p) halg_gen (by omega)
  have hlam0 : lam ≠ 0 := by
    rintro rfl
    rw [h0, Units.val_one] at hE1
    have : r = 1 := by exact_mod_cast hE1.symm
    linarith
  have hlam_mem_Tr : lam ∈ T_r := by
    rw [hTr_eq]; exact Submodule.subset_span ⟨0, rfl⟩
  have hβlam_mem_Tr : β * lam ∈ T_r := by
    rw [hTr_eq]; exact Submodule.subset_span ⟨1, rfl⟩
  have hγlam_mem_Tr : γ * lam ∈ T_r := by
    rw [hTr_eq]; exact Submodule.subset_span ⟨2, rfl⟩
  have hanchor : ∃ d₁ ∈ T_r, Transcendental ℚ d₁ := by
    by_cases hlam : IsAlgebraic ℚ lam
    · exact ⟨γ * lam, hγlam_mem_Tr, by rw [mul_comm]; exact transcendental_mul_of_isAlgebraic hlam hlam0 hγ⟩
    · exact ⟨lam, hlam_mem_Tr, hlam⟩
  have hLWQ : SatisfiesLWOverQBar K E :=
    satisfiesLWOverQBar_of_predim_avoiding_subspace E h0 hadd T_r hanchor hpred
  have hAIL : SatisfiesAIL K E :=
    satisfiesAIL_of_predim_avoiding_subspace E h0 hadd T_r
      ⟨β * lam, hβlam_mem_Tr, by rw [hE3]; exact hγ⟩ hpred
  obtain ⟨-, -, -, -, h4, h5, h6⟩ := fullSuite_of_satisfiesAIL hadd hAIL
  have hS4F : SatisfiesStrongFourExpFull K E := strongFourExpFull_of_ail h0 hadd hAIL
  have hγ0 : ((gammaConj E lam β ζ p ⟨0, hp.pos⟩ : Kˣ) : K) = γ := by
    dsimp only [gammaConj]
    rw [betaConj_zero β ζ hp.pos, hE3]
  exact ⟨K, i1, i2, i3, i4, E, τ, lam, β, γ, ζ, V_p, h0, hadd, hsurj,
    hτ, hβ, hβirr, hγ, hE1, hE2, hE3, hE4, hker, hβp, hfin_β, hζ, hc_ind,
    betaConj_pow_eq hβp hζ, betaConj_zero β ζ hp.pos,
    sum_betaConj_eq_zero hp β hζ, prod_gammaConj_eq_one h0 hadd hp lam β hζ,
    hγ0, by rw [hγ0, hE4], exists_prime_log hsurj,
    rfl, htorus_ind, hVp_rank, betaConj_mul_lam_mem_span hp τ lam β γ hζ, hexact,
    hS4F, satisfiesStrongFourExp_of_full hS4F, h4, h5, h6, hLWQ,
    satisfiesLW_of_satisfiesLWOverQBar hLWQ, hAIL, hT1, hS1, hT0,
    schanuelTuple_of_predimUpTo h0 hadd hUp2⟩

/-- **Specialization of Lock 1B to `r = 22 / 7` (`a = 22, p = 7`):**
Adjoining all `7` Galois-conjugate branches `β_0, …, β_6` of `(22/7)^{22/7}` and their exponential
torus values `γ_0, …, γ_6` (`∏_{j=0}^6 γ_j = 1`) spans the `9`-dimensional subspace `V_7` with
exact Schanuel defect `δ = 1` (`Module.finrank ℚ V_7 = 9` and `trdeg_{ℚ̄} ℚ̄(V_7 ∪ E(V_7)) + 1 = 9`). -/
theorem lock1b_22_div_7_seven_branch_defect_one (N : ℤ) (hN : 2 ≤ N) :
    let r : ℚ := (22 : ℚ) / (7 : ℚ)
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (τ lam β γ ζ : K) (V_7 : Submodule ℚ K),
      E 0 = 1 ∧ (∀ x y : K, E (x + y) = E x * E y) ∧ Function.Surjective E ∧
      ((E lam : Kˣ) : K) = (r : K) ∧ ((E ((r : K) * lam) : Kˣ) : K) = β ∧
      ((E (β * lam) : Kˣ) : K) = γ ∧ ((E (γ * lam) : Kˣ) : K) = (N : K) ∧
      (∀ z : K, E z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ) ∧
      β ^ 7 = (r : K) ^ 22 ∧ Module.finrank ℚ ℚ⟮β⟯ = 7 ∧
      IsPrimitiveRoot ζ 7 ∧ LinearIndependent ℚ (cTuple β ζ 7) ∧
      (∀ j : Fin 7, (betaConj β ζ 7 j) ^ 7 = (r : K) ^ 22) ∧
      (∑ j : Fin 7, betaConj β ζ 7 j = 0) ∧
      (∏ j : Fin 7, ((gammaConj E lam β ζ 7 j : Kˣ) : K) = 1) ∧
      ((gammaConj E lam β ζ 7 ⟨0, by decide⟩ : Kˣ) : K) = γ ∧
      V_7 = Submodule.span ℚ (Set.range (galoisTorusTuple τ lam β γ ζ 7)) ∧
      LinearIndependent ℚ (galoisTorusTuple τ lam β γ ζ 7) ∧
      Module.finrank ℚ V_7 = 9 ∧
      (∀ j : Fin 7, betaConj β ζ 7 j * lam ∈ V_7) ∧
      Algebra.trdeg ↥(algebraicClosure ℚ K)
        (IntermediateField.adjoin ↥(algebraicClosure ℚ K)
          (PiTower.FrozenRound4.expGraphSet (D := ⊤) (fun x => E x.1) V_7 le_top)) + 1 =
        (9 : Cardinal) ∧
      SatisfiesStrongFourExpFull K E ∧ SatisfiesFourExp K E ∧
      SatisfiesFiveExp K E ∧ SatisfiesSixExp K E ∧
      SatisfiesLWOverQBar K E ∧ SatisfiesAIL K E ∧
      SatisfiesSchanuelDefect K E 1 ∧ ¬ SatisfiesSchanuelDefect K E 0 := by
  intro r
  have hp7 : Nat.Prime 7 := by decide
  have hlt : 7 < 22 := by decide
  have hcop : Nat.Coprime 22 7 := by decide
  obtain ⟨K, i1, i2, i3, i4, E, τ, lam, β, γ, ζ, V_7, h0, hadd, hsurj, -, -, -, -,
    hE1, hE2, hE3, hE4, hker, hβp, hfin_β, hζ, hc_ind, hconj_pow, -, hconj_sum, hconj_prod,
    hγ0, -, -, hV_eq, htorus_ind, hV_rank, hmem_V, hexact, hS4F, -, h4, h5, h6, hLWQ, -, hAIL,
    hT1, -, hT0, -⟩ :=
    lock1b_galois_conjugate_torus_defect_one hp7 hlt hcop N hN
  exact ⟨K, i1, i2, i3, i4, E, τ, lam, β, γ, ζ, V_7, h0, hadd, hsurj,
    hE1, hE2, hE3, hE4, hker, hβp, hfin_β, hζ, hc_ind, hconj_pow, hconj_sum, hconj_prod,
    hγ0, hV_eq, htorus_ind, hV_rank, hmem_V, by simpa using hexact,
    hS4F, h4, h5, h6, hLWQ, hAIL, hT1, hT0⟩

end S3_Lock1BMainTheorem

/-! ## Section 4: Mandatory `O3` Sharpness & Hypothesis-Necessity Witnesses -/

section S4_O3Witnesses

/-- **Section 4 Theorem A (`o3_galois_torus_without_top_rung_zero_defect`):**
`O3` sharpness witness for Lock 1B: dropping the top-rung generator `γ * lam` from `galoisTorusTuple`
leaves the `(p + 1)`-dimensional subspace `W_p = span_ℚ {τ, lam, β_0 * lam, …, β_{p-2} * lam}`
which still contains all `p` conjugate branches `β_0 * lam, …, β_{p-1} * lam` (`j : Fin p`) but
does **not** contain `γ * lam` (and thus `¬ T_r ≤ W_p`). Consequently, `ZilberPredimNonnegOverQBar`
holds on `W_p` and gives **exact Schanuel defect `δ = 0`** (`trdeg_{ℚ̄} ℚ̄(W_p ∪ E(W_p)) = p + 1`). -/
theorem o3_galois_torus_without_top_rung_zero_defect {p a : ℕ}
    (hp : Nat.Prime p) (hpa : p < a) (hcop : Nat.Coprime a p) (N : ℤ) (hN : 2 ≤ N) :
    let r : ℚ := (a : ℚ) / (p : ℚ)
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (τ lam β γ ζ : K) (T_r W_p : Submodule ℚ K),
      E 0 = 1 ∧ (∀ x y : K, E (x + y) = E x * E y) ∧ Function.Surjective E ∧
      ((E lam : Kˣ) : K) = (r : K) ∧ ((E ((r : K) * lam) : Kˣ) : K) = β ∧
      ((E (β * lam) : Kˣ) : K) = γ ∧ ((E (γ * lam) : Kˣ) : K) = (N : K) ∧
      IsPrimitiveRoot ζ p ∧
      T_r = Submodule.span ℚ (Set.range ![lam, β * lam, γ * lam]) ∧
      W_p = Submodule.span ℚ (Set.range (galoisTorusBaseTuple τ lam β γ ζ p)) ∧
      LinearIndependent ℚ (galoisTorusBaseTuple τ lam β γ ζ p) ∧
      Module.finrank ℚ W_p = p + 1 ∧
      (∀ j : Fin p, betaConj β ζ p j * lam ∈ W_p) ∧
      γ * lam ∉ W_p ∧ ¬ T_r ≤ W_p ∧
      PiTower.FrozenRound4.ZilberPredimNonnegOverQBar (D := ⊤) (fun x => E x.1) W_p le_top ∧
      Algebra.trdeg ↥(algebraicClosure ℚ K)
        (IntermediateField.adjoin ↥(algebraicClosure ℚ K)
          (PiTower.FrozenRound4.expGraphSet (D := ⊤) (fun x => E x.1) W_p le_top)) =
        ((p + 1 : ℕ) : Cardinal) := by
  intro r
  obtain ⟨K, i1, i2, i3, i4, E, τ, lam, β, γ, ζ, T_r, h0, hadd, hsurj, -, hβ, -, -,
    hE1, hE2, hE3, hE4, hker, hTr_eq, -, hpred, hζ, htorus_ind⟩ :=
    ratConfig_ela_galois_model hp hpa hcop N hN
  let W_p : Submodule ℚ K := Submodule.span ℚ (Set.range (galoisTorusBaseTuple τ lam β γ ζ p))
  have hbase_ind : LinearIndependent ℚ (galoisTorusBaseTuple τ lam β γ ζ p) :=
    htorus_ind.comp _ (Fin.castSucc_injective (p + 1))
  have : FiniteDimensional ℚ W_p :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
  have hWp_rank : Module.finrank ℚ W_p = p + 1 := by
    rw [finrank_span_eq_card hbase_ind, Fintype.card_fin]
  have hγlam_notin : γ * lam ∉ W_p := by
    intro hmem
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    rcases hmem with ⟨c, hc⟩
    let q : Fin (p + 2) → ℚ := Fin.snoc c (-1)
    have hsum0 : ∑ i : Fin (p + 2), q i • galoisTorusTuple τ lam β γ ζ p i = 0 := by
      rw [Fin.sum_univ_castSucc]
      have hcast : (∑ j : Fin (p + 1), q j.castSucc • galoisTorusTuple τ lam β γ ζ p j.castSucc) =
          γ * lam := by
        rw [← hc]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [q, galoisTorusBaseTuple]
      have hlast : q (Fin.last (p + 1)) • galoisTorusTuple τ lam β γ ζ p (Fin.last (p + 1)) =
          -(γ * lam) := by
        simp [q, galoisTorusTuple_last τ lam β γ ζ hp.pos]
      rw [hcast, hlast, add_neg_cancel]
    have hqlast0 : q (Fin.last (p + 1)) = 0 :=
      (Fintype.linearIndependent_iff.mp htorus_ind) q hsum0 (Fin.last (p + 1))
    simp [q] at hqlast0
  have hnot_Tr : ¬ T_r ≤ W_p := by
    intro hle
    apply hγlam_notin
    apply hle
    rw [hTr_eq]
    exact Submodule.subset_span ⟨2, rfl⟩
  have hpred_Wp : PiTower.FrozenRound4.ZilberPredimNonnegOverQBar (D := ⊤) (fun x => E x.1) W_p le_top :=
    hpred W_p inferInstance hnot_Tr
  have htr_ge : ((p + 1 : ℕ) : Cardinal) ≤
      Algebra.trdeg ↥(algebraicClosure ℚ K)
        (IntermediateField.adjoin ↥(algebraicClosure ℚ K)
          (PiTower.FrozenRound4.expGraphSet (D := ⊤) (fun x => E x.1) W_p le_top)) := by
    have h := hpred_Wp
    unfold PiTower.FrozenRound4.ZilberPredimNonnegOverQBar at h
    rwa [← Module.finrank_eq_rank ℚ W_p, hWp_rank] at h
  have hEτ : ((E τ : Kˣ) : K) = 1 := by
    have h1 : E τ = 1 := (hker τ).mpr ⟨1, by simp⟩
    rw [h1, Units.val_one]
  have halg_full :=
    galoisTorusTuple_isAlgebraic_over_generators hp hβ hζ hEτ hE1 hE3 hE4
  have halg_base : ∀ x ∈ Set.range (galoisTorusBaseTuple τ lam β γ ζ p) ∪
      Set.range (fun j => ((E (galoisTorusBaseTuple τ lam β γ ζ p j) : Kˣ) : K)),
      IsAlgebraic ↥(IntermediateField.adjoin ℚ (Set.range (galoisTorusGenerators E τ lam β ζ p))) x := by
    rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact halg_full _ (Or.inl ⟨j.castSucc, rfl⟩)
    · exact halg_full _ (Or.inr ⟨j.castSucc, rfl⟩)
  have htr_le : Algebra.trdeg ↥(algebraicClosure ℚ K)
      (IntermediateField.adjoin ↥(algebraicClosure ℚ K)
        (PiTower.FrozenRound4.expGraphSet (D := ⊤) (fun x => E x.1) W_p le_top)) ≤
      ((p + 1 : ℕ) : Cardinal) := by
    rw [trdeg_expGraphSet_span_eq E h0 hadd (galoisTorusBaseTuple τ lam β γ ζ p)]
    exact trdeg_tupleSet_le_of_isAlgebraic E (galoisTorusBaseTuple τ lam β γ ζ p)
      (galoisTorusGenerators E τ lam β ζ p) halg_base
  exact ⟨K, i1, i2, i3, i4, E, τ, lam, β, γ, ζ, T_r, W_p, h0, hadd, hsurj,
    hE1, hE2, hE3, hE4, hζ, hTr_eq, rfl, hbase_ind, hWp_rank,
    betaConj_mul_lam_mem_base_span hp τ lam β γ hζ, hγlam_notin, hnot_Tr, hpred_Wp,
    le_antisymm htr_le htr_ge⟩

/-- **Section 4 Theorem B (`o3_non_coprime_degree_collapse`):**
`O3` hypothesis-necessity witness for `Nat.Coprime a p` in `finrank_adjoin_beta_eq_prime`:
at `a = 4, p = 2` (`r = 4 / 2 = 2`), `Nat.Prime 2` and `2 < 4` hold while `¬ Nat.Coprime 4 2`,
and `β = (4 : ℚ)` satisfies `β ^ 2 = ((4 : ℚ) / (2 : ℚ)) ^ 4`, yet `Module.finrank ℚ ℚ⟮β⟯ = 1 < 2`. -/
theorem o3_non_coprime_degree_collapse :
    Nat.Prime 2 ∧ (2 : ℕ) < 4 ∧ ¬ Nat.Coprime 4 2 ∧
    ∃ β : ℚ,
      β ^ 2 = ((4 : ℚ) / (2 : ℚ)) ^ 4 ∧
      Module.finrank ℚ (IntermediateField.adjoin ℚ ({β} : Set ℚ)) = 1 ∧
      Module.finrank ℚ (IntermediateField.adjoin ℚ ({β} : Set ℚ)) < 2 := by
  have h1 : Module.finrank ℚ (IntermediateField.adjoin ℚ ({(4 : ℚ)} : Set ℚ)) = 1 :=
    IntermediateField.finrank_adjoin_simple_eq_one_iff.mpr
      (IntermediateField.algebraMap_mem ⊥ (4 : ℚ))
  refine ⟨by decide, by decide, by decide, (4 : ℚ), by norm_num, h1, ?_⟩
  rw [h1]
  decide

end S4_O3Witnesses

end PiTower.MoonshotGaloisEquivariantBarrier
