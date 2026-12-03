import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Tactic.Ring

/-
Wave 33a leaf W33-N2: Auxiliary function of Mahler's method over a coefficient ring
`MvPolynomial σ K` by plain linear algebra, the order-transfer step, the auxiliary series
`auxF`, and the degree / non-vanishing bounds for `auxF`.
-/

namespace PiTower.Staging.W33N2MahlerAuxAndDeg

section MahlerAux

open Finset

/-- Exponent vector of a point of the box `{0, …, N}^σ`. -/
private noncomputable def boxExp {σ : Type*} [Fintype σ] {N : ℕ} (μ : σ → Fin (N + 1)) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (μ i : ℕ)

private theorem boxExp_apply {σ : Type*} [Fintype σ] {N : ℕ} (μ : σ → Fin (N + 1)) (i : σ) :
    boxExp μ i = (μ i : ℕ) := rfl

private theorem boxExp_injective {σ : Type*} [Fintype σ] {N : ℕ} :
    Function.Injective (boxExp (σ := σ) (N := N)) := by
  intro μ ν h
  funext i
  exact Fin.ext (by simpa [boxExp_apply] using DFunLike.congr_fun h i)

private theorem degreeOf_coeff_pow_le {σ : Type*} {K : Type*} [Field K]
    (F : PowerSeries (MvPolynomial σ K)) (D : ℕ)
    (hF : ∀ n i, (PowerSeries.coeff n F).degreeOf i ≤ D) (j n : ℕ) (i : σ) :
    (PowerSeries.coeff n (F ^ j)).degreeOf i ≤ j * D := by
  induction j generalizing n with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs <;> simp
  | succ j ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun x _ => ?_)
    refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    have h1 := ih x.1
    have h2 := hF x.2 i
    rw [Nat.succ_mul]
    omega

section

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {K : Type*} [Field K]

/-- The products `w^μ · X^a · F^j` spanning the space of auxiliary functions. -/
private noncomputable def auxB (F : PowerSeries (MvPolynomial σ K)) (N : ℕ)
    (t : Fin (N + 1) × Fin (N + 1) × (σ → Fin (N + 1))) : PowerSeries (MvPolynomial σ K) :=
  PowerSeries.C (MvPolynomial.monomial (boxExp t.2.2) (1 : K)) *
    (PowerSeries.X ^ (t.2.1 : ℕ) * F ^ (t.1 : ℕ))

omit [DecidableEq σ] in
private theorem degreeOf_monomial_boxExp_le {N : ℕ} (μ : σ → Fin (N + 1)) (c : K) (i : σ) :
    (MvPolynomial.monomial (boxExp μ) c).degreeOf i ≤ N := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [MvPolynomial.degreeOf_monomial_eq _ _ hc, boxExp_apply]
    exact Nat.lt_succ_iff.mp (μ i).2

omit [DecidableEq σ] in
private theorem degreeOf_coeff_auxB_le (F : PowerSeries (MvPolynomial σ K)) (D N : ℕ)
    (hF : ∀ n i, (PowerSeries.coeff n F).degreeOf i ≤ D)
    (t : Fin (N + 1) × Fin (N + 1) × (σ → Fin (N + 1))) (n : ℕ) (i : σ) :
    (PowerSeries.coeff n (auxB F N t)).degreeOf i ≤ N + N * D := by
  rw [auxB, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans (Nat.add_le_add (degreeOf_monomial_boxExp_le _ _ _) ?_)
  split_ifs
  · refine (degreeOf_coeff_pow_le F D hF _ _ i).trans (Nat.mul_le_mul_right D ?_)
    exact Nat.lt_succ_iff.mp t.1.2
  · simp

/-- **Auxiliary function, coordinate form.** If the coefficients of `F` have degree at most `D`
in every variable and `p (N + N D + 1)^{|σ|} < (N + 1)^{|σ| + 2}`, there are scalars `x`, not all
zero, such that `∑ x_t · w^μ X^a F^j` vanishes to order `p` at `X = 0`. -/
theorem exists_aux_coords (F : PowerSeries (MvPolynomial σ K)) (D N p : ℕ)
    (hF : ∀ n i, (PowerSeries.coeff n F).degreeOf i ≤ D)
    (hcount : p * (N + N * D + 1) ^ Fintype.card σ < (N + 1) ^ (Fintype.card σ + 2)) :
    ∃ x : Fin (N + 1) × Fin (N + 1) × (σ → Fin (N + 1)) → K, x ≠ 0 ∧
      ∀ n < p, PowerSeries.coeff n
        (∑ t, PowerSeries.C (MvPolynomial.C (x t)) * auxB F N t) = 0 := by
  classical
  let A : Matrix (Fin p × (σ → Fin (N + N * D + 1))) (Fin (N + 1) × Fin (N + 1) × (σ → Fin (N + 1))) K :=
    fun q t => (PowerSeries.coeff (q.1 : ℕ) (auxB F N t)).coeff (boxExp q.2)
  have hninj : ¬ Function.Injective (Matrix.mulVecLin A) := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at hle
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun] at hle
    have : (N + 1) ^ (Fintype.card σ + 2) = (N + 1) * ((N + 1) * (N + 1) ^ Fintype.card σ) := by ring
    omega
  obtain ⟨x, hx0, hx⟩ : ∃ x, x ≠ 0 ∧ A.mulVec x = 0 := by
    by_contra hcon
    apply hninj
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    exact hcon ⟨x, hx0, hx⟩
  refine ⟨x, hx0, fun n hn => ?_⟩
  have hdeg : ∀ i, (PowerSeries.coeff n
      (∑ t, PowerSeries.C (MvPolynomial.C (x t)) * auxB F N t)).degreeOf i ≤ N + N * D := by
    intro i
    rw [map_sum]
    refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun t _ => ?_)
    rw [PowerSeries.coeff_C_mul]
    refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    rw [MvPolynomial.degreeOf_C, zero_add]
    exact degreeOf_coeff_auxB_le F D N hF t n i
  have hg : PowerSeries.coeff n (∑ t, PowerSeries.C (MvPolynomial.C (x t)) * auxB F N t) =
      ∑ t, MvPolynomial.C (x t) * PowerSeries.coeff n (auxB F N t) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun t _ => PowerSeries.coeff_C_mul _ _ _
  by_contra hne
  obtain ⟨m, hmne⟩ := MvPolynomial.ne_zero_iff.mp hne
  by_cases hm : ∀ i, m i ≤ N + N * D
  · have hm' : m = boxExp (N := N + N * D) fun i => ⟨m i, Nat.lt_succ_iff.mpr (hm i)⟩ := by
      ext i; rfl
    have hrow := congrFun hx (⟨n, hn⟩, fun i => ⟨m i, Nat.lt_succ_iff.mpr (hm i)⟩)
    simp only [Matrix.mulVec, dotProduct, A, Pi.zero_apply] at hrow
    rw [← hm'] at hrow
    apply hmne
    rw [hg, MvPolynomial.coeff_sum, ← hrow]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [MvPolynomial.coeff_C_mul, mul_comm]
  · obtain ⟨i, hi⟩ := not_forall.mp hm
    have hsupp := MvPolynomial.mem_support_iff.mpr hmne
    have := MvPolynomial.monomial_le_degreeOf i hsupp
    have := hdeg i
    omega

/-- The polynomial `P_j` attached to a coordinate vector. -/
private noncomputable def auxP {N : ℕ} (x : Fin (N + 1) × Fin (N + 1) × (σ → Fin (N + 1)) → K) (j : Fin (N + 1)) :
    Polynomial (MvPolynomial σ K) :=
  ∑ a : Fin (N + 1), ∑ μ : σ → Fin (N + 1),
    Polynomial.C (MvPolynomial.monomial (boxExp μ) (x (j, a, μ))) * Polynomial.X ^ (a : ℕ)

private theorem auxP_coeff {N : ℕ} (x : Fin (N + 1) × Fin (N + 1) × (σ → Fin (N + 1)) → K) (j a : Fin (N + 1)) :
    (auxP x j).coeff (a : ℕ) = ∑ μ : σ → Fin (N + 1), MvPolynomial.monomial (boxExp μ) (x (j, a, μ)) := by
  classical
  simp only [auxP, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun μ _ => ?_
    have hne : (a : ℕ) ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
    simp only [hne, ↓reduceIte]
  · intro h; exact absurd (Finset.mem_univ a) h

private theorem auxP_coeff_of_lt {N : ℕ} (x : Fin (N + 1) × Fin (N + 1) × (σ → Fin (N + 1)) → K) (j : Fin (N + 1))
    (n : ℕ) (hn : N < n) : (auxP x j).coeff n = 0 := by
  classical
  simp only [auxP, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun μ _ => ?_
  have hne : n ≠ (a : ℕ) := by have := a.2; omega
  simp only [hne, ↓reduceIte]

private theorem auxP_coe_mul {N : ℕ} (F : PowerSeries (MvPolynomial σ K))
    (x : Fin (N + 1) × Fin (N + 1) × (σ → Fin (N + 1)) → K) :
    ∑ j : Fin (N + 1), ((auxP x j : Polynomial (MvPolynomial σ K)) : PowerSeries (MvPolynomial σ K)) * F ^ (j : ℕ) =
      ∑ t, PowerSeries.C (MvPolynomial.C (x t)) * auxB F N t := by
  classical
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  have hcoe : ((auxP x j : Polynomial (MvPolynomial σ K)) : PowerSeries (MvPolynomial σ K)) =
      ∑ a : Fin (N + 1), ∑ μ : σ → Fin (N + 1),
        PowerSeries.C (MvPolynomial.monomial (boxExp μ) (x (j, a, μ))) * PowerSeries.X ^ (a : ℕ) := by
    change Polynomial.coeToPowerSeries.ringHom (auxP x j) = _
    simp only [auxP, map_sum, map_mul, map_pow]
    simp [Polynomial.coeToPowerSeries.ringHom_apply]
  rw [hcoe, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [auxB]
  rw [show MvPolynomial.monomial (boxExp μ) (x (j, a, μ)) =
      MvPolynomial.C (x (j, a, μ)) * MvPolynomial.monomial (boxExp μ) (1 : K) by
    rw [MvPolynomial.C_mul_monomial, mul_one]]
  rw [map_mul]
  ring

/-- Over a domain, a factor with non-zero constant term can be removed without lowering the
order of vanishing. -/
theorem X_pow_dvd_of_X_pow_dvd_mul {R : Type*} [CommRing R] [IsDomain R] (F H : PowerSeries R)
    (p : ℕ) (hF : PowerSeries.constantCoeff F ≠ 0) (h : PowerSeries.X ^ p ∣ F * H) :
    PowerSeries.X ^ p ∣ H := by
  rw [PowerSeries.X_pow_dvd_iff] at h ⊢
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
    intro hm
    have hm0 := h m hm
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, m)] at hm0
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hm0
      exact (mul_eq_zero.mp hm0).resolve_left hF
    · rintro ⟨a, b⟩ hab hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
      have hb : b < m := by
        rcases Nat.eq_zero_or_pos a with h0 | h0
        · subst h0; simp only [zero_add] at hab; subst hab; exact absurd rfl hne
        · omega
      simp only
      rw [ihm b hb (by omega), mul_zero]
    · intro hnot; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add m)) hnot

/-- **Order transfer.** Over a domain, a power of a series with non-zero constant term can be
removed without lowering the order of vanishing. -/
theorem X_pow_dvd_of_X_pow_dvd_pow_mul {R : Type*} [CommRing R] [IsDomain R] (F G : PowerSeries R)
    (v p : ℕ) (hF : PowerSeries.constantCoeff F ≠ 0) (h : PowerSeries.X ^ p ∣ F ^ v * G) :
    PowerSeries.X ^ p ∣ G := by
  induction v with
  | zero => simpa using h
  | succ v ih =>
    apply ih
    rw [pow_succ', mul_assoc] at h
    exact X_pow_dvd_of_X_pow_dvd_mul F _ p hF h

/-- **Auxiliary function of Mahler's method, reduced form.** There are polynomials
`P_0, …, P_n` with `n ≤ N`, of degree at most `N` in `X` and in every coefficient variable,
with `P_0 ≠ 0`, such that `∑ P_j F^j` vanishes to order `p` at `X = 0`. -/
theorem exists_reduced_aux (F : PowerSeries (MvPolynomial σ K)) (D N p : ℕ)
    (hF : ∀ n i, (PowerSeries.coeff n F).degreeOf i ≤ D)
    (hF0 : PowerSeries.constantCoeff F ≠ 0)
    (hcount : p * (N + N * D + 1) ^ Fintype.card σ < (N + 1) ^ (Fintype.card σ + 2)) :
    ∃ (n : ℕ) (P : ℕ → Polynomial (MvPolynomial σ K)), n ≤ N ∧ P 0 ≠ 0 ∧
      (∀ j, (P j).natDegree ≤ N) ∧ (∀ j a i, ((P j).coeff a).degreeOf i ≤ N) ∧
      PowerSeries.X ^ p ∣
        ∑ j ∈ range (n + 1), ((P j : Polynomial (MvPolynomial σ K)) : PowerSeries (MvPolynomial σ K)) * F ^ j := by
  classical
  obtain ⟨x, hx0, hx⟩ := exists_aux_coords F D N p hF hcount
  let P' : ℕ → Polynomial (MvPolynomial σ K) := fun j => if h : j < N + 1 then auxP x ⟨j, h⟩ else 0
  have hP'pos : ∀ j (h : j < N + 1), P' j = auxP x ⟨j, h⟩ := fun j h => by
    simp only [P', h, ↓reduceDIte]
  have hP'neg : ∀ j, ¬ j < N + 1 → P' j = 0 := fun j h => by
    simp only [P', h, ↓reduceDIte]
  have hdeg : ∀ j a i, ((P' j).coeff a).degreeOf i ≤ N := by
    intro j a i
    by_cases hj : j < N + 1
    · simp only [P', hj, ↓reduceDIte]
      by_cases ha : a < N + 1
      · have := auxP_coeff x ⟨j, hj⟩ ⟨a, ha⟩
        rw [this]
        exact (MvPolynomial.degreeOf_sum_le _ _ _).trans
          (Finset.sup_le fun μ _ => degreeOf_monomial_boxExp_le μ _ i)
      · rw [auxP_coeff_of_lt x ⟨j, hj⟩ a (by omega)]; simp
    · simp only [P', hj, ↓reduceDIte]; simp
  have hnat : ∀ j, (P' j).natDegree ≤ N := by
    intro j
    by_cases hj : j < N + 1
    · simp only [P', hj, ↓reduceDIte]
      exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => auxP_coeff_of_lt x ⟨j, hj⟩ n hn
    · simp only [P', hj, ↓reduceDIte]; simp
  have hex : ∃ j, P' j ≠ 0 := by
    obtain ⟨t, ht⟩ : ∃ t, x t ≠ 0 := by
      by_contra hcon
      exact hx0 (funext fun t => by_contra fun h => hcon ⟨t, h⟩)
    refine ⟨(t.1 : ℕ), fun hzero => ht ?_⟩
    have h1 : (P' (t.1 : ℕ)).coeff (t.2.1 : ℕ) = 0 := by rw [hzero, Polynomial.coeff_zero]
    simp only [P', t.1.2, ↓reduceDIte, Fin.eta] at h1
    rw [auxP_coeff] at h1
    have h2 := congrArg (fun q : MvPolynomial σ K => q.coeff (boxExp t.2.2)) h1
    rw [MvPolynomial.coeff_sum] at h2
    rw [Finset.sum_eq_single t.2.2] at h2
    · simpa using h2
    · intro μ _ hμ
      have hne : boxExp μ ≠ boxExp t.2.2 := fun h => hμ (boxExp_injective h)
      simp [MvPolynomial.coeff_monomial, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  let v := Nat.find hex
  have hv : P' v ≠ 0 := Nat.find_spec hex
  have hvN : v < N + 1 := by
    by_contra hcon
    exact hv (hP'neg v hcon)
  have hvmin : ∀ j < v, P' j = 0 := fun j hj => by_contra fun h => Nat.find_min hex hj h
  have hsum : ∑ j ∈ range (N + 1), ((P' j : Polynomial (MvPolynomial σ K)) : PowerSeries (MvPolynomial σ K)) * F ^ j =
      F ^ v * ∑ j ∈ range (N - v + 1),
        ((P' (v + j) : Polynomial (MvPolynomial σ K)) : PowerSeries (MvPolynomial σ K)) * F ^ j := by
    have hsplit : N + 1 = v + (N - v + 1) := by omega
    rw [hsplit, Finset.sum_range_add, Finset.sum_eq_zero, zero_add, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_add]; ring
    · intro j hj
      rw [hvmin j (Finset.mem_range.mp hj)]; simp
  have hdvd : PowerSeries.X ^ p ∣
      ∑ j ∈ range (N + 1), ((P' j : Polynomial (MvPolynomial σ K)) : PowerSeries (MvPolynomial σ K)) * F ^ j := by
    have h1 : ∑ j ∈ range (N + 1), ((P' j : Polynomial (MvPolynomial σ K)) : PowerSeries (MvPolynomial σ K)) * F ^ j =
        ∑ j : Fin (N + 1), ((auxP x j : Polynomial (MvPolynomial σ K)) : PowerSeries (MvPolynomial σ K)) * F ^ (j : ℕ) := by
      rw [← Fin.sum_univ_eq_sum_range (fun j =>
        ((P' j : Polynomial (MvPolynomial σ K)) : PowerSeries (MvPolynomial σ K)) * F ^ j) (N + 1)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hP'pos j j.2]
    rw [h1, auxP_coe_mul, PowerSeries.X_pow_dvd_iff]
    exact hx
  refine ⟨N - v, fun j => P' (v + j), Nat.sub_le _ _, by simpa using hv, fun j => hnat _, fun j a i => hdeg _ a i, ?_⟩
  rw [hsum] at hdvd
  exact X_pow_dvd_of_X_pow_dvd_pow_mul F _ v p hF0 hdvd

end

end MahlerAux

section N2b

/-- `F(z; s, w) = Q(s^{e_i} f_i(z) + w_i)` as a power series in `z` over `ℚ[s, w]`. -/
noncomputable def auxF {r : ℕ} (e : Fin r → ℕ) (f : Fin r → PowerSeries ℚ) (Q : MvPolynomial (Fin r) ℚ) :
    PowerSeries (MvPolynomial (Option (Fin r)) ℚ) :=
  MvPolynomial.aeval (R := ℚ)
    (fun i => PowerSeries.C ((MvPolynomial.X none : MvPolynomial (Option (Fin r)) ℚ) ^ e i) *
        PowerSeries.map MvPolynomial.C (f i) +
      PowerSeries.C (MvPolynomial.X (some i) : MvPolynomial (Option (Fin r)) ℚ)) Q

private theorem degreeOf_coeff_mul_le {σ : Type*} {K : Type*} [CommSemiring K]
    (A B : PowerSeries (MvPolynomial σ K)) (D₁ D₂ : ℕ) (o : σ)
    (hA : ∀ m, (PowerSeries.coeff m A).degreeOf o ≤ D₁)
    (hB : ∀ m, (PowerSeries.coeff m B).degreeOf o ≤ D₂) (n : ℕ) :
    (PowerSeries.coeff n (A * B)).degreeOf o ≤ D₁ + D₂ := by
  rw [PowerSeries.coeff_mul]
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun x _ => ?_)
  exact (MvPolynomial.degreeOf_mul_le _ _ _).trans (Nat.add_le_add (hA x.1) (hB x.2))

private theorem degreeOf_coeff_prod_pow_le {ι : Type*} {σ : Type*} [Fintype σ] [DecidableEq σ]
    {K : Type*} [Field K] (g : ι → PowerSeries (MvPolynomial σ K)) (D : ℕ)
    (hg : ∀ i m o, (PowerSeries.coeff m (g i)).degreeOf o ≤ D)
    (s : Finset ι) (d : ι → ℕ) (n : ℕ) (o : σ) :
    (PowerSeries.coeff n (∏ i ∈ s, g i ^ d i)).degreeOf o ≤ (∑ i ∈ s, d i) * D := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    simp only [Finset.prod_empty, PowerSeries.coeff_one, Finset.sum_empty, zero_mul]
    split_ifs <;> simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Nat.add_mul]
    exact degreeOf_coeff_mul_le (g a ^ d a) (∏ i ∈ s, g i ^ d i) (d a * D) ((∑ i ∈ s, d i) * D) o
      (fun m => degreeOf_coeff_pow_le (g a) D (fun k o' => hg a k o') (d a) m o) ih n

private theorem degreeOf_coeff_auxF_gen_le {r : ℕ} (e : Fin r → ℕ) (f : Fin r → PowerSeries ℚ)
    (i : Fin r) (m : ℕ) (o : Option (Fin r)) :
    (PowerSeries.coeff m
      (PowerSeries.C ((MvPolynomial.X none : MvPolynomial (Option (Fin r)) ℚ) ^ e i) *
          PowerSeries.map MvPolynomial.C (f i) +
        PowerSeries.C (MvPolynomial.X (some i) : MvPolynomial (Option (Fin r)) ℚ))).degreeOf o ≤
      1 + ∑ j, e j := by
  rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, PowerSeries.coeff_C]
  refine (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    rw [MvPolynomial.degreeOf_C, add_zero]
    refine (MvPolynomial.degreeOf_pow_le _ _ _).trans ?_
    have hX : (MvPolynomial.X none : MvPolynomial (Option (Fin r)) ℚ).degreeOf o ≤ 1 := by
      rw [MvPolynomial.degreeOf_X]
      split_ifs <;> decide
    have h1 : e i * (MvPolynomial.X none : MvPolynomial (Option (Fin r)) ℚ).degreeOf o ≤ e i := by
      simpa using Nat.mul_le_mul_left (e i) hX
    have h2 : e i ≤ ∑ j, e j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  · split_ifs
    · have hX : (MvPolynomial.X (some i) : MvPolynomial (Option (Fin r)) ℚ).degreeOf o ≤ 1 := by
        rw [MvPolynomial.degreeOf_X]
        split_ifs <;> decide
      omega
    · simp

/-- N2b (Orch leaf): the coefficients of `F` have bounded degree in every variable. -/
theorem degreeOf_coeff_auxF_le {r : ℕ} (e : Fin r → ℕ) (f : Fin r → PowerSeries ℚ)
    (Q : MvPolynomial (Fin r) ℚ) (n : ℕ) (o : Option (Fin r)) :
    (PowerSeries.coeff n (auxF e f Q)).degreeOf o ≤ Q.totalDegree * (1 + ∑ i, e i) := by
  let g : Fin r → PowerSeries (MvPolynomial (Option (Fin r)) ℚ) :=
    fun i => PowerSeries.C ((MvPolynomial.X none : MvPolynomial (Option (Fin r)) ℚ) ^ e i) *
        PowerSeries.map MvPolynomial.C (f i) +
      PowerSeries.C (MvPolynomial.X (some i) : MvPolynomial (Option (Fin r)) ℚ)
  rw [auxF, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, map_sum]
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [PowerSeries.algebraMap_apply, MvPolynomial.algebraMap_eq, PowerSeries.coeff_C_mul]
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  rw [MvPolynomial.degreeOf_C, zero_add]
  refine (degreeOf_coeff_prod_pow_le g (1 + ∑ i, e i) (degreeOf_coeff_auxF_gen_le e f) d.support d n o).trans ?_
  exact Nat.mul_le_mul_right _ (MvPolynomial.le_totalDegree hd)

/-- N2b (Orch leaf): `F(0; s, w) = Q(s^{e_i} f_i(0) + w_i) ≠ 0`. -/
theorem constantCoeff_auxF_ne_zero {r : ℕ} (e : Fin r → ℕ) (f : Fin r → PowerSeries ℚ)
    (Q : MvPolynomial (Fin r) ℚ) (hQ : Q ≠ 0) : PowerSeries.constantCoeff (auxF e f Q) ≠ 0 := by
  let ψ : MvPolynomial (Option (Fin r)) ℚ →ₐ[ℚ] MvPolynomial (Fin r) ℚ :=
    MvPolynomial.aeval fun o =>
      o.elim 0 fun i =>
        MvPolynomial.X i - MvPolynomial.C (if e i = 0 then PowerSeries.constantCoeff (f i) else 0)
  let φ : PowerSeries (MvPolynomial (Option (Fin r)) ℚ) →+* MvPolynomial (Fin r) ℚ :=
    ψ.toRingHom.comp PowerSeries.constantCoeff
  have hφ : ∀ P : MvPolynomial (Fin r) ℚ, φ (auxF e f P) = P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a =>
      simp only [auxF, MvPolynomial.aeval_C, PowerSeries.algebraMap_apply, MvPolynomial.algebraMap_eq]
      simp [φ, ψ]
    | add p q hp hq =>
      simp only [auxF, map_add] at hp hq ⊢
      rw [hp, hq]
    | mul_X p i hp =>
      simp only [auxF, map_mul, MvPolynomial.aeval_X] at hp ⊢
      rw [hp]
      have hgen : φ (PowerSeries.C ((MvPolynomial.X none : MvPolynomial (Option (Fin r)) ℚ) ^ e i) *
          PowerSeries.map MvPolynomial.C (f i) +
        PowerSeries.C (MvPolynomial.X (some i) : MvPolynomial (Option (Fin r)) ℚ)) = MvPolynomial.X i := by
        have hconst : PowerSeries.constantCoeff
            (PowerSeries.map (MvPolynomial.C : ℚ →+* MvPolynomial (Option (Fin r)) ℚ) (f i)) =
            MvPolynomial.C (PowerSeries.constantCoeff (f i)) := by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
            PowerSeries.coeff_zero_eq_constantCoeff_apply]
        simp only [φ, RingHom.comp_apply, map_add, map_mul, map_pow, PowerSeries.constantCoeff_C,
          hconst, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ψ, MvPolynomial.aeval_X,
          MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Option.elim_none, Option.elim_some]
        by_cases he : e i = 0
        · simp [he]
        · simp [he, zero_pow he]
      rw [hgen]
  intro hzero
  apply hQ
  have h1 := hφ Q
  rw [← h1]
  simp [φ, hzero]

end N2b

end PiTower.Staging.W33N2MahlerAuxAndDeg
