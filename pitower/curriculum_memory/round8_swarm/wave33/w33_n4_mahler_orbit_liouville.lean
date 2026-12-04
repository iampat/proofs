import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.NumberTheory.NumberField.House
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PiTower.Verified.SchneiderEngine

/-
# Mahler Orbit Liouville Lower Bound (Wave 33a Leaf W33-N4)

This staging module defines the Mahler orbit coordinates `orbitB`, `orbitPt`, and `orbitVal`
and proves `orbitVal_liouville`, a uniform Liouville lower bound at algebraic points `α`.
The proof clears rational denominators and embeds the orbit value into `ℚ(α)`, combining
the rational norm lower bound `one_le_norm_algebraNorm_of_ne_zero` with conjugate house bounds.
-/

namespace PiTower.Staging.W33N4MahlerOrbitLiouville

open scoped NumberField

/- Shared definitions (replicated verbatim from Pins.lean) -/

/-- `B_{i,k}(α) = ∑_{j<k} c^{e_i j} b_i(α^{d^j})`. -/
noncomputable def orbitB (d c ei : ℕ) (bi : Polynomial ℚ) (α : ℂ) (k : ℕ) : ℂ :=
  ∑ j ∈ Finset.range k, (c : ℂ) ^ (ei * j) * Polynomial.aeval (α ^ d ^ j) bi

/-- The `(s, w)` coordinates of the `k`-th orbit point: `none ↦ c^k`, `some i ↦ B_{i,k}(α)`. -/
noncomputable def orbitPt {r : ℕ} (d c : ℕ) (e : Fin r → ℕ) (b : Fin r → Polynomial ℚ) (α : ℂ)
    (k : ℕ) : Option (Fin r) → ℂ :=
  fun o => o.elim ((c : ℂ) ^ k) fun i => orbitB d c (e i) (b i) α k

/-- Value of `P(z; s, w)` at the `k`-th orbit point `(α^{d^k}, c^k, B_k(α))`. -/
noncomputable def orbitVal {r : ℕ} (d c : ℕ) (e : Fin r → ℕ) (b : Fin r → Polynomial ℚ) (α : ℂ)
    (P : Polynomial (MvPolynomial (Option (Fin r)) ℚ)) (k : ℕ) : ℂ :=
  (P.map (MvPolynomial.aeval (R := ℚ) (orbitPt d c e b α k)).toRingHom).eval (α ^ d ^ k)

/- Section 1: Polymorphic Orbit Lifts and Conjugate Embedding Identities -/

private noncomputable def orbitBK {K : Type*} [CommRing K] [Algebra ℚ K]
    (d c ei : ℕ) (bi : Polynomial ℚ) (x : K) (k : ℕ) : K :=
  ∑ j ∈ Finset.range k, (c : K) ^ (ei * j) * Polynomial.aeval (x ^ d ^ j) bi

private noncomputable def orbitPtK {K : Type*} [CommRing K] [Algebra ℚ K]
    {r : ℕ} (d c : ℕ) (e : Fin r → ℕ) (b : Fin r → Polynomial ℚ) (x : K)
    (k : ℕ) : Option (Fin r) → K :=
  fun o => o.elim ((c : K) ^ k) fun i => orbitBK d c (e i) (b i) x k

private noncomputable def orbitValK {K : Type*} [CommRing K] [Algebra ℚ K]
    {r : ℕ} (d c : ℕ) (e : Fin r → ℕ) (b : Fin r → Polynomial ℚ) (x : K)
    (P : Polynomial (MvPolynomial (Option (Fin r)) ℚ)) (k : ℕ) : K :=
  (P.map (MvPolynomial.aeval (R := ℚ) (orbitPtK d c e b x k)).toRingHom).eval (x ^ d ^ k)

private lemma ringHom_comp_algebraMap_rat {K : Type*} [Field K] [Algebra ℚ K] (φ : K →+* ℂ) :
    φ.comp (algebraMap ℚ K) = algebraMap ℚ ℂ :=
  RingHom.ext_rat _ _

private lemma map_aeval_poly_rat {K : Type*} [Field K] [Algebra ℚ K] (φ : K →+* ℂ)
    (x : K) (p : Polynomial ℚ) :
    φ (Polynomial.aeval x p) = Polynomial.aeval (φ x) p := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, ringHom_comp_algebraMap_rat]

private lemma map_orbitBK {K : Type*} [Field K] [Algebra ℚ K] (φ : K →+* ℂ)
    (d c ei : ℕ) (bi : Polynomial ℚ) (x : K) (k : ℕ) :
    φ (orbitBK d c ei bi x k) = orbitB d c ei bi (φ x) k := by
  simp only [orbitBK, orbitB, map_sum, map_mul, map_pow, map_natCast, map_aeval_poly_rat]

private lemma map_orbitPtK {K : Type*} [Field K] [Algebra ℚ K] (φ : K →+* ℂ)
    {r : ℕ} (d c : ℕ) (e : Fin r → ℕ) (b : Fin r → Polynomial ℚ) (x : K) (k : ℕ)
    (o : Option (Fin r)) :
    φ (orbitPtK d c e b x k o) = orbitPt d c e b (φ x) k o := by
  cases o with
  | none => simp [orbitPtK, orbitPt]
  | some i => simp [orbitPtK, orbitPt, map_orbitBK]

private lemma map_aeval_mvPoly_rat {K : Type*} [Field K] [Algebra ℚ K] (φ : K →+* ℂ)
    {σ : Type*} (f : σ → K) (Q : MvPolynomial σ ℚ) :
    φ (MvPolynomial.aeval (R := ℚ) f Q) = MvPolynomial.aeval (R := ℚ) (fun s => φ (f s)) Q := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.hom_eval₂,
    ringHom_comp_algebraMap_rat]

private lemma map_orbitValK {K : Type*} [Field K] [Algebra ℚ K] (φ : K →+* ℂ)
    {r : ℕ} (d c : ℕ) (e : Fin r → ℕ) (b : Fin r → Polynomial ℚ) (x : K)
    (P : Polynomial (MvPolynomial (Option (Fin r)) ℚ)) (k : ℕ) :
    φ (orbitValK d c e b x P k) = orbitVal d c e b (φ x) P k := by
  simp only [orbitValK, orbitVal, Polynomial.eval_map]
  rw [Polynomial.hom_eval₂]
  congr 1
  · ext Q
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C]
      exact RingHom.congr_fun (ringHom_comp_algebraMap_rat φ) Q
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
      exact map_orbitPtK φ d c e b x k Q
  · simp

private lemma orbitValK_eq_sum {K : Type*} [CommRing K] [Algebra ℚ K]
    {r : ℕ} (d c : ℕ) (e : Fin r → ℕ) (b : Fin r → Polynomial ℚ) (x : K)
    (P : Polynomial (MvPolynomial (Option (Fin r)) ℚ)) (k : ℕ) :
    orbitValK d c e b x P k =
      ∑ a ∈ P.support, ∑ m ∈ (P.coeff a).support,
        algebraMap ℚ K ((P.coeff a).coeff m) * ((c : K) ^ k) ^ (m none) *
          (∏ i : Fin r, (orbitBK d c (e i) (b i) x k) ^ (m (some i))) * (x ^ d ^ k) ^ a := by
  classical
  simp only [orbitValK, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Fintype.prod_option]
  simp only [orbitPtK, Option.elim_none, Option.elim_some, mul_assoc]

/- Section 2: Denominator Clearing and Integrality Over ℤ -/

private lemma exists_common_denom {ι : Type*} (s : Finset ι) (f : ι → ℚ) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ x ∈ s, ∃ z : ℤ, (D : ℚ) * f x = (z : ℚ) := by
  let D : ℕ := ∏ x ∈ s, (f x).den
  have hD_pos : 0 < D := Finset.prod_pos fun x _ => (f x).pos
  refine ⟨D, hD_pos, fun x hx => ?_⟩
  refine ⟨(f x).num * ((D / (f x).den : ℕ) : ℤ), ?_⟩
  have hdvd : (f x).den ∣ D := Finset.dvd_prod_of_mem (fun y => (f y).den) hx
  have hden_ne : ((f x).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (f x).pos.ne'
  rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd hden_ne]
  calc
    (D : ℚ) * f x = (D : ℚ) * (((f x).num : ℚ) / ((f x).den : ℚ)) := by rw [Rat.num_div_den]
    _ = ((f x).num : ℚ) * ((D : ℚ) / ((f x).den : ℚ)) := by ring

private lemma isIntegral_prod {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (s : Finset ι) (f : ι → A) (h : ∀ i ∈ s, IsIntegral R (f i)) :
    IsIntegral R (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isIntegral_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma k_le_pow_of_two_le {d : ℕ} (hd : 2 ≤ d) (k : ℕ) : k ≤ d ^ k :=
  Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hd k)

private lemma orbitBK_mul_isIntegral {K : Type*} [Field K] [Algebra ℚ K]
    {d : ℕ} (hd : 2 ≤ d) (c ei Bdeg D_b q : ℕ) (bi : Polynomial ℚ) (x : K) (k : ℕ)
    (hdeg : bi.natDegree ≤ Bdeg)
    (hDb : ∀ m ∈ Finset.range (Bdeg + 1), ∃ z : ℤ, (D_b : ℚ) * bi.coeff m = (z : ℚ))
    (hx : IsIntegral ℤ ((q : K) * x)) :
    IsIntegral ℤ ((D_b : K) * (q : K) ^ (Bdeg * d ^ k) * orbitBK d c ei bi x k) := by
  simp only [orbitBK, Finset.mul_sum]
  refine IsIntegral.sum _ fun j hj => ?_
  have hj_lt : j < k := Finset.mem_range.mp hj
  have hdj_le : d ^ j ≤ d ^ k := Nat.pow_le_pow_right (by omega) hj_lt.le
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine IsIntegral.sum _ fun m hm => ?_
  have hm_le : m ≤ Bdeg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  obtain ⟨z, hz⟩ := hDb m hm
  have hm_pow_le : m * d ^ j ≤ Bdeg * d ^ k := Nat.mul_le_mul hm_le hdj_le
  have hzK : (D_b : K) * algebraMap ℚ K (bi.coeff m) = (z : K) := by
    have hz_map := congrArg (algebraMap ℚ K) hz
    simpa [map_mul, map_natCast, map_intCast] using hz_map
  have hsmul : bi.coeff m • (x ^ d ^ j) ^ m =
      algebraMap ℚ K (bi.coeff m) * x ^ (m * d ^ j) := by
    rw [Algebra.smul_def, ← pow_mul, mul_comm (d ^ j) m]
  have hterm :
      (D_b : K) * (q : K) ^ (Bdeg * d ^ k) *
        ((c : K) ^ (ei * j) * (bi.coeff m • (x ^ d ^ j) ^ m)) =
        (c : K) ^ (ei * j) * (z : K) * (q : K) ^ (Bdeg * d ^ k - m * d ^ j) *
          ((q : K) * x) ^ (m * d ^ j) := by
    rw [hsmul, mul_pow]
    calc
      (D_b : K) * (q : K) ^ (Bdeg * d ^ k) *
          ((c : K) ^ (ei * j) * (algebraMap ℚ K (bi.coeff m) * x ^ (m * d ^ j)))
        = (c : K) ^ (ei * j) * ((D_b : K) * algebraMap ℚ K (bi.coeff m)) *
            (q : K) ^ (Bdeg * d ^ k) * x ^ (m * d ^ j) := by ring
      _ = (c : K) ^ (ei * j) * (z : K) *
            (q : K) ^ ((Bdeg * d ^ k - m * d ^ j) + m * d ^ j) * x ^ (m * d ^ j) := by
          rw [hzK, Nat.sub_add_cancel hm_pow_le]
      _ = (c : K) ^ (ei * j) * (z : K) *
            ((q : K) ^ (Bdeg * d ^ k - m * d ^ j) * (q : K) ^ (m * d ^ j)) *
            x ^ (m * d ^ j) := by
          rw [pow_add]
      _ = (c : K) ^ (ei * j) * (z : K) * (q : K) ^ (Bdeg * d ^ k - m * d ^ j) *
            ((q : K) ^ (m * d ^ j) * x ^ (m * d ^ j)) := by ring
  rw [hterm]
  exact ((((isIntegral_natCast _).pow _).mul (isIntegral_intCast _)).mul
    ((isIntegral_natCast _).pow _)).mul (hx.pow _)

private lemma orbitValK_mul_isIntegral {K : Type*} [Field K] [Algebra ℚ K]
    {r : ℕ} {d : ℕ} (hd : 2 ≤ d) (c : ℕ) (e : Fin r → ℕ) (b : Fin r → Polynomial ℚ)
    (x : K) (P : Polynomial (MvPolynomial (Option (Fin r)) ℚ)) (k Bdeg D_b D_P q N : ℕ)
    (hb_deg : ∀ i, (b i).natDegree ≤ Bdeg)
    (hDb : ∀ i, ∀ m ∈ Finset.range (Bdeg + 1), ∃ z : ℤ, (D_b : ℚ) * (b i).coeff m = (z : ℚ))
    (hP_deg : P.natDegree ≤ N)
    (hP_mv : ∀ a o, (P.coeff a).degreeOf o ≤ N)
    (hDP : ∀ a ∈ P.support, ∀ m ∈ (P.coeff a).support,
      ∃ z : ℤ, (D_P : ℚ) * (P.coeff a).coeff m = (z : ℚ))
    (hx : IsIntegral ℤ ((q : K) * x)) :
    IsIntegral ℤ
      ((D_P : K) * (D_b : K) ^ (r * N) * (q : K) ^ ((1 + r * Bdeg) * N * d ^ k) *
        orbitValK d c e b x P k) := by
  rw [orbitValK_eq_sum, Finset.mul_sum]
  refine IsIntegral.sum _ fun a ha => ?_
  rw [Finset.mul_sum]
  refine IsIntegral.sum _ fun m hm => ?_
  have ha_le : a ≤ N := (Polynomial.le_natDegree_of_mem_supp a ha).trans hP_deg
  have hm_le : ∀ o, m o ≤ N := fun o => (MvPolynomial.monomial_le_degreeOf o hm).trans (hP_mv a o)
  obtain ⟨z, hz⟩ := hDP a ha m hm
  have hzK : (D_P : K) * algebraMap ℚ K ((P.coeff a).coeff m) = (z : K) := by
    have hz_map := congrArg (algebraMap ℚ K) hz
    simpa [map_mul, map_natCast, map_intCast] using hz_map
  let u : K := (D_b : K) * (q : K) ^ (Bdeg * d ^ k)
  have hu_int : IsIntegral ℤ u := (isIntegral_natCast _).mul ((isIntegral_natCast _).pow _)
  have hu_prod :
      (D_b : K) ^ (r * N) * (q : K) ^ (r * Bdeg * N * d ^ k) = ∏ _i : Fin r, u ^ N := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp only [u, mul_pow, ← pow_mul]
    congr 1
    · rw [mul_comm N r]
    · congr 1
      ring
  have hprod_eq :
      (D_b : K) ^ (r * N) * (q : K) ^ (r * Bdeg * N * d ^ k) *
          (∏ i : Fin r, (orbitBK d c (e i) (b i) x k) ^ (m (some i))) =
        ∏ i : Fin r, u ^ (N - m (some i)) * (u * orbitBK d c (e i) (b i) x k) ^ (m (some i)) := by
    rw [hu_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hmi : m (some i) ≤ N := hm_le (some i)
    calc
      u ^ N * (orbitBK d c (e i) (b i) x k) ^ (m (some i))
        = u ^ ((N - m (some i)) + m (some i)) * (orbitBK d c (e i) (b i) x k) ^ (m (some i)) := by
          rw [Nat.sub_add_cancel hmi]
      _ = u ^ (N - m (some i)) * (u * orbitBK d c (e i) (b i) x k) ^ (m (some i)) := by
          rw [pow_add, mul_pow]; ring
  have hx_eq :
      (q : K) ^ (N * d ^ k) * (x ^ d ^ k) ^ a =
        (q : K) ^ ((N - a) * d ^ k) * ((q : K) * x) ^ (a * d ^ k) := by
    have hN_eq : (N - a) * d ^ k + a * d ^ k = N * d ^ k := by
      rw [← add_mul, Nat.sub_add_cancel ha_le]
    rw [← pow_mul, mul_comm (d ^ k) a, mul_pow, ← mul_assoc, ← pow_add, hN_eq]
  have hq_split :
      (q : K) ^ ((1 + r * Bdeg) * N * d ^ k) =
        (q : K) ^ (N * d ^ k) * (q : K) ^ (r * Bdeg * N * d ^ k) := by
    rw [← pow_add]
    congr 1
    ring
  have hterm :
      (D_P : K) * (D_b : K) ^ (r * N) * (q : K) ^ ((1 + r * Bdeg) * N * d ^ k) *
          (algebraMap ℚ K ((P.coeff a).coeff m) * ((c : K) ^ k) ^ (m none) *
            (∏ i : Fin r, (orbitBK d c (e i) (b i) x k) ^ (m (some i))) * (x ^ d ^ k) ^ a) =
        (z : K) * ((c : K) ^ k) ^ (m none) *
          (∏ i : Fin r, u ^ (N - m (some i)) * (u * orbitBK d c (e i) (b i) x k) ^ (m (some i))) *
          ((q : K) ^ ((N - a) * d ^ k) * ((q : K) * x) ^ (a * d ^ k)) := by
    rw [hq_split, ← hprod_eq, ← hx_eq, ← hzK]
    ring
  rw [hterm]
  refine (((isIntegral_intCast _).mul (((isIntegral_natCast _).pow _).pow _)).mul
    (isIntegral_prod Finset.univ _ fun i _ => ?_)).mul
    (((isIntegral_natCast _).pow _).mul (hx.pow _))
  exact (hu_int.pow _).mul
    ((orbitBK_mul_isIntegral hd c (e i) Bdeg D_b q (b i) x k (hb_deg i) (hDb i) hx).pow _)

/- Section 3: Complex Norm and House Upper Bounds -/

private lemma house_le_of_forall_embedding {K : Type*} [Field K] [NumberField K]
    {x : K} {C : ℝ} (h : ∀ φ : K →+* ℂ, ‖φ x‖ ≤ C) :
    NumberField.house x ≤ C := by
  rw [NumberField.house_eq_sup']
  obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := K →+* ℂ))
    (fun φ : K →+* ℂ => ‖φ x‖₊)
  rw [hφ]
  exact h φ

private lemma norm_algebraMap_rat_complex (q : ℚ) :
    ‖algebraMap ℚ ℂ q‖ = |(q : ℝ)| := by
  have h : algebraMap ℚ ℂ q = ((q : ℝ) : ℂ) := by simp
  rw [h, Complex.norm_real, Real.norm_eq_abs]

private lemma norm_orbitB_le {d : ℕ} (hd : 2 ≤ d) (c ei Bdeg Emax : ℕ) (bi : Polynomial ℚ)
    (z : ℂ) (k : ℕ) {H M_b : ℝ} (hH : 1 ≤ H) (hz : ‖z‖ ≤ H)
    (hdeg : bi.natDegree ≤ Bdeg) (hei : ei ≤ Emax)
    (hMb1 : 1 ≤ M_b) (hMb : ∑ m ∈ Finset.range (Bdeg + 1), |((bi.coeff m : ℚ) : ℝ)| ≤ M_b) :
    ‖orbitB d c ei bi z k‖ ≤ (2 * M_b * ((c : ℝ) + 1) ^ Emax * H ^ Bdeg) ^ (d ^ k) := by
  have hd_pos : 0 < d := by omega
  have hdk_pos : 1 ≤ d ^ k := Nat.one_le_pow k d hd_pos
  have hc1 : (1 : ℝ) ≤ (c : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) c]
  have hpoly_bd : ∀ j < k, ‖Polynomial.aeval (z ^ d ^ j) bi‖ ≤ M_b * H ^ (Bdeg * d ^ k) := by
    intro j hj
    have hdj_le : d ^ j ≤ d ^ k := Nat.pow_le_pow_right hd_pos hj.le
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ m ∈ Finset.range (Bdeg + 1), ‖bi.coeff m • (z ^ d ^ j) ^ m‖
        ≤ ∑ m ∈ Finset.range (Bdeg + 1), |((bi.coeff m : ℚ) : ℝ)| * H ^ (Bdeg * d ^ k) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm_le : m ≤ Bdeg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          rw [Algebra.smul_def, norm_mul, norm_pow, norm_pow, norm_algebraMap_rat_complex]
          have hpow_le : (‖z‖ ^ d ^ j) ^ m ≤ H ^ (Bdeg * d ^ k) := by
            rw [← pow_mul]
            exact (pow_le_pow_left₀ (by positivity) hz _).trans
              (pow_le_pow_right₀ hH ((Nat.mul_le_mul hdj_le hm_le).trans_eq (mul_comm _ _)))
          exact mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)
      _ = (∑ m ∈ Finset.range (Bdeg + 1), |((bi.coeff m : ℚ) : ℝ)|) * H ^ (Bdeg * d ^ k) := by
          rw [← Finset.sum_mul]
      _ ≤ M_b * H ^ (Bdeg * d ^ k) := mul_le_mul_of_nonneg_right hMb (by positivity)
  have hterm_bd : ∀ j ∈ Finset.range k,
      ‖(c : ℂ) ^ (ei * j) * Polynomial.aeval (z ^ d ^ j) bi‖ ≤
        M_b * ((c : ℝ) + 1) ^ (Emax * d ^ k) * H ^ (Bdeg * d ^ k) := by
    intro j hj
    have hj_lt : j < k := Finset.mem_range.mp hj
    have hk_le : k ≤ d ^ k := k_le_pow_of_two_le hd k
    have heij_le : ei * j ≤ Emax * d ^ k := Nat.mul_le_mul hei (hj_lt.le.trans hk_le)
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    have hc_bd : (c : ℝ) ^ (ei * j) ≤ ((c : ℝ) + 1) ^ (Emax * d ^ k) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _).trans (pow_le_pow_right₀ hc1 heij_le)
    calc
      (c : ℝ) ^ (ei * j) * ‖Polynomial.aeval (z ^ d ^ j) bi‖
        ≤ ((c : ℝ) + 1) ^ (Emax * d ^ k) * (M_b * H ^ (Bdeg * d ^ k)) :=
          mul_le_mul hc_bd (hpoly_bd j hj_lt) (norm_nonneg _) (by positivity)
      _ = M_b * ((c : ℝ) + 1) ^ (Emax * d ^ k) * H ^ (Bdeg * d ^ k) := by ring
  have hsum_bd :
      ‖orbitB d c ei bi z k‖ ≤
        (k : ℝ) * (M_b * ((c : ℝ) + 1) ^ (Emax * d ^ k) * H ^ (Bdeg * d ^ k)) := by
    unfold orbitB
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ j ∈ Finset.range k, ‖(c : ℂ) ^ (ei * j) * Polynomial.aeval (z ^ d ^ j) bi‖
        ≤ ∑ _j ∈ Finset.range k, (M_b * ((c : ℝ) + 1) ^ (Emax * d ^ k) * H ^ (Bdeg * d ^ k)) :=
          Finset.sum_le_sum hterm_bd
      _ = (k : ℝ) * (M_b * ((c : ℝ) + 1) ^ (Emax * d ^ k) * H ^ (Bdeg * d ^ k)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hk2 : (k : ℝ) ≤ (2 : ℝ) ^ (d ^ k) := by
    have hnat : k ≤ 2 ^ (d ^ k) := (k_le_pow_of_two_le (le_refl 2) k).trans
      (Nat.pow_le_pow_right (by norm_num) (k_le_pow_of_two_le hd k))
    exact_mod_cast hnat
  have hMb_pow : M_b ≤ M_b ^ (d ^ k) := by
    calc
      M_b = M_b ^ 1 := (pow_one M_b).symm
      _ ≤ M_b ^ (d ^ k) := pow_le_pow_right₀ hMb1 hdk_pos
  calc
    ‖orbitB d c ei bi z k‖
      ≤ (k : ℝ) * (M_b * ((c : ℝ) + 1) ^ (Emax * d ^ k) * H ^ (Bdeg * d ^ k)) := hsum_bd
    _ ≤ (2 : ℝ) ^ (d ^ k) * (M_b ^ (d ^ k) * ((c : ℝ) + 1) ^ (Emax * d ^ k) * H ^ (Bdeg * d ^ k)) := by
        refine mul_le_mul hk2 ?_ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMb_pow (by positivity)) (by positivity)
    _ = (2 * M_b * ((c : ℝ) + 1) ^ Emax * H ^ Bdeg) ^ (d ^ k) := by
        simp only [mul_pow, ← pow_mul]
        ring

private lemma norm_orbitVal_le {r : ℕ} {d : ℕ} (hd : 2 ≤ d) (c : ℕ) (e : Fin r → ℕ)
    (b : Fin r → Polynomial ℚ) (z : ℂ) (P : Polynomial (MvPolynomial (Option (Fin r)) ℚ))
    (k N : ℕ) {H B0 : ℝ} (hH : 1 ≤ H) (hz : ‖z‖ ≤ H) (hB0 : 1 ≤ B0)
    (hB : ∀ i, ‖orbitB d c (e i) (b i) z k‖ ≤ B0 ^ (d ^ k))
    (hP_deg : P.natDegree ≤ N) (hP_mv : ∀ a o, (P.coeff a).degreeOf o ≤ N) :
    ‖orbitVal d c e b z P k‖ ≤
      (1 + ∑ a ∈ P.support, ∑ m ∈ (P.coeff a).support, |((P.coeff a).coeff m : ℝ)|) *
        (((c : ℝ) + 1) * B0 ^ r * H) ^ (N * d ^ k) := by
  have hc1 : (1 : ℝ) ≤ (c : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) c]
  have hB0_dk : (1 : ℝ) ≤ B0 ^ (d ^ k) := one_le_pow₀ hB0
  have hS_eq : orbitVal d c e b z P k = orbitValK d c e b z P k := rfl
  rw [hS_eq, orbitValK_eq_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ a ∈ P.support, ‖∑ m ∈ (P.coeff a).support,
        algebraMap ℚ ℂ ((P.coeff a).coeff m) * ((c : ℂ) ^ k) ^ (m none) *
          (∏ i : Fin r, (orbitB d c (e i) (b i) z k) ^ (m (some i))) * (z ^ d ^ k) ^ a‖
      ≤ ∑ a ∈ P.support, ∑ m ∈ (P.coeff a).support,
          |((P.coeff a).coeff m : ℝ)| * (((c : ℝ) + 1) * B0 ^ r * H) ^ (N * d ^ k) := by
        refine Finset.sum_le_sum fun a ha => (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
        have ha_le : a ≤ N := (Polynomial.le_natDegree_of_mem_supp a ha).trans hP_deg
        have hm_none : m none ≤ N := (MvPolynomial.monomial_le_degreeOf none hm).trans (hP_mv a none)
        have hm_some : ∀ i : Fin r, m (some i) ≤ N := fun i =>
          (MvPolynomial.monomial_le_degreeOf (some i) hm).trans (hP_mv a (some i))
        simp only [norm_mul, norm_pow, norm_prod, norm_algebraMap_rat_complex,
          Complex.norm_natCast]
        have hc_bd : ((c : ℝ) ^ k) ^ (m none) ≤ ((c : ℝ) + 1) ^ (N * d ^ k) := by
          rw [← pow_mul]
          have hkm : k * m none ≤ N * d ^ k := by
            calc
              k * m none ≤ d ^ k * N := Nat.mul_le_mul (k_le_pow_of_two_le hd k) hm_none
              _ = N * d ^ k := mul_comm _ _
          exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _).trans
            (pow_le_pow_right₀ hc1 hkm)
        have hprod_bd : (∏ i : Fin r, ‖orbitB d c (e i) (b i) z k‖ ^ (m (some i))) ≤
            (B0 ^ r) ^ (N * d ^ k) := by
          calc
            ∏ i : Fin r, ‖orbitB d c (e i) (b i) z k‖ ^ (m (some i))
              ≤ ∏ _i : Fin r, B0 ^ (N * d ^ k) := by
                gcongr with i _
                calc
                  ‖orbitB d c (e i) (b i) z k‖ ^ (m (some i))
                    ≤ (B0 ^ (d ^ k)) ^ (m (some i)) :=
                      pow_le_pow_left₀ (norm_nonneg _) (hB i) _
                  _ ≤ (B0 ^ (d ^ k)) ^ N := pow_le_pow_right₀ hB0_dk (hm_some i)
                  _ = B0 ^ (N * d ^ k) := by rw [← pow_mul, mul_comm (d ^ k) N]
            _ = (B0 ^ (N * d ^ k)) ^ r := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            _ = (B0 ^ r) ^ (N * d ^ k) := by rw [← pow_mul, ← pow_mul, mul_comm r (N * d ^ k)]
        have hz_bd : (‖z‖ ^ d ^ k) ^ a ≤ H ^ (N * d ^ k) := by
          rw [← pow_mul]
          exact (pow_le_pow_left₀ (by positivity) hz _).trans
            (pow_le_pow_right₀ hH ((Nat.mul_le_mul_left (d ^ k) ha_le).trans_eq (mul_comm _ _)))
        have h3 : ((c : ℝ) ^ k) ^ (m none) *
              (∏ i : Fin r, ‖orbitB d c (e i) (b i) z k‖ ^ (m (some i))) * (‖z‖ ^ d ^ k) ^ a ≤
            (((c : ℝ) + 1) * B0 ^ r * H) ^ (N * d ^ k) := by
          rw [mul_pow, mul_pow]
          exact mul_le_mul (mul_le_mul hc_bd hprod_bd (by positivity) (by positivity))
            hz_bd (by positivity) (by positivity)
        rw [mul_assoc, mul_assoc]
        calc
          |((P.coeff a).coeff m : ℝ)| * (((c : ℝ) ^ k) ^ (m none) *
              ((∏ i : Fin r, ‖orbitB d c (e i) (b i) z k‖ ^ (m (some i))) * (‖z‖ ^ d ^ k) ^ a))
            = |((P.coeff a).coeff m : ℝ)| * (((c : ℝ) ^ k) ^ (m none) *
                (∏ i : Fin r, ‖orbitB d c (e i) (b i) z k‖ ^ (m (some i))) * (‖z‖ ^ d ^ k) ^ a) := by
              ring
          _ ≤ |((P.coeff a).coeff m : ℝ)| * (((c : ℝ) + 1) * B0 ^ r * H) ^ (N * d ^ k) :=
              mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    _ = (∑ a ∈ P.support, ∑ m ∈ (P.coeff a).support, |((P.coeff a).coeff m : ℝ)|) *
          (((c : ℝ) + 1) * B0 ^ r * H) ^ (N * d ^ k) := by
        simp only [← Finset.sum_mul]
    _ ≤ (1 + ∑ a ∈ P.support, ∑ m ∈ (P.coeff a).support, |((P.coeff a).coeff m : ℝ)|) *
          (((c : ℝ) + 1) * B0 ^ r * H) ^ (N * d ^ k) := by
        refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/- Section 4: Public Theorem -/

/-- `orbitVal P k = R_k(α)` with `R_k ∈ ℚ[x]` of degree at most `N d^k (1 + r β)` and length at
most `C^{k+1}`; the norm from `ℚ(α)` gives the bound.  The constant `κ` does not depend on `N`
or `P`.  Model: `PiTower.Verified.Round8MahlerOrderOneAndPaperfolding` (house bounds) and
`PiTower.one_le_norm_algebraNorm_of_ne_zero`. -/
theorem orbitVal_liouville {r : ℕ} (d : ℕ) (hd : 2 ≤ d) (c : ℕ) (e : Fin r → ℕ)
    (b : Fin r → Polynomial ℚ) (α : ℂ) (hα : IsAlgebraic ℚ α) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (N : ℕ) (P : Polynomial (MvPolynomial (Option (Fin r)) ℚ)),
      P.natDegree ≤ N → (∀ a o, ((P.coeff a).degreeOf o) ≤ N) →
      ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ, orbitVal d c e b α P k ≠ 0 →
        Real.exp (-(κ * N * (d : ℝ) ^ k)) ≤ C ^ (k + 1) * ‖orbitVal d c e b α P k‖ := by
  classical
  let K := IntermediateField.adjoin ℚ ({α} : Set ℂ)
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin fun x hx => by
    rcases hx with rfl
    exact hα.isIntegral
  have : NumberField K := NumberField.mk
  let embC : K →+* ℂ := K.val.toRingHom
  let αK : K := ⟨α, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton α)⟩
  let degK : ℕ := Module.finrank ℚ K
  have hdegK_pos : 1 ≤ degK := Module.finrank_pos
  obtain ⟨q, hq1, hα_int⟩ := PiTower.SchneiderEngine.exists_pos_nat_mul_isIntegral αK hα
  let Bdeg : ℕ := Finset.univ.sup fun i : Fin r => (b i).natDegree
  let Emax : ℕ := Finset.univ.sup e
  have hb_deg : ∀ i : Fin r, (b i).natDegree ≤ Bdeg := fun i =>
    Finset.le_sup (f := fun j : Fin r => (b j).natDegree) (Finset.mem_univ i)
  have he_le : ∀ i : Fin r, e i ≤ Emax := fun i =>
    Finset.le_sup (f := e) (Finset.mem_univ i)
  obtain ⟨D_b, hDb1, hDb_raw⟩ := exists_common_denom
    ((Finset.univ : Finset (Fin r)) ×ˢ Finset.range (Bdeg + 1))
    (fun p => (b p.1).coeff p.2)
  have hDb : ∀ i, ∀ m ∈ Finset.range (Bdeg + 1), ∃ z : ℤ, (D_b : ℚ) * (b i).coeff m = (z : ℚ) :=
    fun i m hm => hDb_raw (i, m) (Finset.mem_product.mpr ⟨Finset.mem_univ i, hm⟩)
  let H : ℝ := max 1 (NumberField.house αK)
  have hH1 : 1 ≤ H := le_max_left _ _
  have hH_house : NumberField.house αK ≤ H := le_max_right _ _
  let M_b : ℝ := 1 + ∑ i : Fin r, ∑ m ∈ Finset.range (Bdeg + 1), |(((b i).coeff m : ℚ) : ℝ)|
  have hMb1 : 1 ≤ M_b := by
    dsimp only [M_b]
    have hnn : 0 ≤ ∑ i : Fin r, ∑ m ∈ Finset.range (Bdeg + 1), |(((b i).coeff m : ℚ) : ℝ)| := by
      positivity
    linarith
  have hMb_i : ∀ i : Fin r, ∑ m ∈ Finset.range (Bdeg + 1), |(((b i).coeff m : ℚ) : ℝ)| ≤ M_b :=
    fun i => by
      dsimp only [M_b]
      have hle : ∑ m ∈ Finset.range (Bdeg + 1), |(((b i).coeff m : ℚ) : ℝ)| ≤
          ∑ j : Fin r, ∑ m ∈ Finset.range (Bdeg + 1), |(((b j).coeff m : ℚ) : ℝ)| :=
        Finset.single_le_sum
          (f := fun j : Fin r => ∑ m ∈ Finset.range (Bdeg + 1), |(((b j).coeff m : ℚ) : ℝ)|)
          (fun j _ => Finset.sum_nonneg fun m _ => abs_nonneg _) (Finset.mem_univ i)
      linarith
  let B0 : ℝ := 2 * M_b * ((c : ℝ) + 1) ^ Emax * H ^ Bdeg
  have hB0_ge : 1 ≤ B0 := by
    have hc1 : (1 : ℝ) ≤ (c : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) c]
    have hc_pow : (1 : ℝ) ≤ ((c : ℝ) + 1) ^ Emax := one_le_pow₀ hc1
    have hH_pow : (1 : ℝ) ≤ H ^ Bdeg := one_le_pow₀ hH1
    have h2M : 1 ≤ 2 * M_b := by linarith
    have h2Mc : 1 ≤ 2 * M_b * ((c : ℝ) + 1) ^ Emax :=
      one_le_mul_of_one_le_of_one_le h2M hc_pow
    exact one_le_mul_of_one_le_of_one_le h2Mc hH_pow
  let A0 : ℝ := (q : ℝ) ^ (1 + r * Bdeg) * (((c : ℝ) + 1) * B0 ^ r * H)
  have hA0_ge1 : 1 ≤ A0 := by
    have hq_real : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hc1 : (1 : ℝ) ≤ (c : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) c]
    have h1 : (1 : ℝ) ≤ (q : ℝ) ^ (1 + r * Bdeg) := one_le_pow₀ hq_real
    have h2 : (1 : ℝ) ≤ ((c : ℝ) + 1) * B0 ^ r * H := by
      have hBr : (1 : ℝ) ≤ B0 ^ r := one_le_pow₀ hB0_ge
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc1 hBr) hH1
    exact one_le_mul_of_one_le_of_one_le h1 h2
  let κ : ℝ := 1 + (degK : ℝ) * Real.log A0
  have hlogA0_nn : 0 ≤ Real.log A0 := Real.log_nonneg hA0_ge1
  have hκ_pos : 0 < κ := by
    dsimp only [κ]
    have hmul_nn : 0 ≤ (degK : ℝ) * Real.log A0 := mul_nonneg (Nat.cast_nonneg degK) hlogA0_nn
    linarith
  refine ⟨κ, hκ_pos, fun N P hP_deg hP_mv => ?_⟩
  obtain ⟨D_P, hDP1, hDP_raw⟩ := exists_common_denom
    (P.support.sigma fun a => (P.coeff a).support)
    (fun p => (P.coeff p.1).coeff p.2)
  have hDP : ∀ a ∈ P.support, ∀ m ∈ (P.coeff a).support,
      ∃ z : ℤ, (D_P : ℚ) * (P.coeff a).coeff m = (z : ℚ) :=
    fun a ha m hm => hDP_raw ⟨a, m⟩ (Finset.mem_sigma.mpr ⟨ha, hm⟩)
  let L_P : ℝ := 1 + ∑ a ∈ P.support, ∑ m ∈ (P.coeff a).support, |((P.coeff a).coeff m : ℝ)|
  have hLP1 : 1 ≤ L_P := by
    dsimp only [L_P]
    have hnn : 0 ≤ ∑ a ∈ P.support, ∑ m ∈ (P.coeff a).support, |((P.coeff a).coeff m : ℝ)| := by
      positivity
    linarith
  let C0 : ℝ := (D_P : ℝ) * (D_b : ℝ) ^ (r * N) * L_P
  have hC0_ge1 : 1 ≤ C0 := by
    have hDP_r : (1 : ℝ) ≤ (D_P : ℝ) := by exact_mod_cast hDP1
    have hDb_r : (1 : ℝ) ≤ (D_b : ℝ) := by exact_mod_cast hDb1
    have hDbr : (1 : ℝ) ≤ (D_b : ℝ) ^ (r * N) := one_le_pow₀ hDb_r
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hDP_r hDbr) hLP1
  let C : ℝ := C0 ^ degK
  have hC1 : 1 ≤ C := one_le_pow₀ hC0_ge1
  refine ⟨C, hC1, fun k hval_ne => ?_⟩
  let scaleK : K := (D_P : K) * (D_b : K) ^ (r * N) * (q : K) ^ ((1 + r * Bdeg) * N * d ^ k)
  let η : K := scaleK * orbitValK d c e b αK P k
  have hη_int : IsIntegral ℤ η :=
    orbitValK_mul_isIntegral hd c e b αK P k Bdeg D_b D_P q N
      hb_deg hDb hP_deg hP_mv hDP hα_int
  let η_int : 𝓞 K := ⟨η, hη_int⟩
  have hα_emb : embC αK = α := rfl
  have hη_emb : embC η =
      ((D_P : ℂ) * (D_b : ℂ) ^ (r * N) * (q : ℂ) ^ ((1 + r * Bdeg) * N * d ^ k)) *
        orbitVal d c e b α P k := by
    dsimp only [η, scaleK]
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast, map_natCast,
      map_orbitValK, hα_emb]
  have hη_ne : η ≠ 0 := by
    intro h0
    have h0_emb : embC η = 0 := by rw [h0, map_zero]
    rw [hη_emb] at h0_emb
    have hDP_ne : (D_P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hDb_ne : (D_b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsc_ne : (D_P : ℂ) * (D_b : ℂ) ^ (r * N) * (q : ℂ) ^ ((1 + r * Bdeg) * N * d ^ k) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hDP_ne (pow_ne_zero _ hDb_ne)) (pow_ne_zero _ hq_ne)
    exact hval_ne ((mul_eq_zero.mp h0_emb).resolve_left hsc_ne)
  have hφ_bd : ∀ φ : K →+* ℂ, ‖φ η‖ ≤ C0 * A0 ^ (N * d ^ k) := by
    intro φ
    have hφ_α : ‖φ αK‖ ≤ H := (NumberField.norm_embedding_le_house αK φ).trans hH_house
    have hφ_B : ∀ i : Fin r, ‖orbitB d c (e i) (b i) (φ αK) k‖ ≤ B0 ^ (d ^ k) := fun i =>
      norm_orbitB_le hd c (e i) Bdeg Emax (b i) (φ αK) k hH1 hφ_α (hb_deg i) (he_le i) hMb1 (hMb_i i)
    have hφ_val : ‖orbitVal d c e b (φ αK) P k‖ ≤ L_P * (((c : ℝ) + 1) * B0 ^ r * H) ^ (N * d ^ k) :=
      norm_orbitVal_le hd c e b (φ αK) P k N hH1 hφ_α hB0_ge hφ_B hP_deg hP_mv
    have hφ_eq : φ η =
        ((D_P : ℂ) * (D_b : ℂ) ^ (r * N) * (q : ℂ) ^ ((1 + r * Bdeg) * N * d ^ k)) *
          orbitVal d c e b (φ αK) P k := by
      dsimp only [η, scaleK]
      rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast, map_natCast,
        map_orbitValK]
    rw [hφ_eq, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast,
      Complex.norm_natCast, Complex.norm_natCast]
    calc
      (D_P : ℝ) * (D_b : ℝ) ^ (r * N) * (q : ℝ) ^ ((1 + r * Bdeg) * N * d ^ k) *
          ‖orbitVal d c e b (φ αK) P k‖
        ≤ (D_P : ℝ) * (D_b : ℝ) ^ (r * N) * (q : ℝ) ^ ((1 + r * Bdeg) * N * d ^ k) *
            (L_P * (((c : ℝ) + 1) * B0 ^ r * H) ^ (N * d ^ k)) := by
          refine mul_le_mul_of_nonneg_left hφ_val (by positivity)
      _ = C0 * A0 ^ (N * d ^ k) := by
          dsimp only [C0, A0]
          have hpow_q : (q : ℝ) ^ ((1 + r * Bdeg) * N * d ^ k) =
              ((q : ℝ) ^ (1 + r * Bdeg)) ^ (N * d ^ k) := by
            rw [← pow_mul]
            congr 1
            ring
          rw [hpow_q]
          calc
            (D_P : ℝ) * (D_b : ℝ) ^ (r * N) * ((q : ℝ) ^ (1 + r * Bdeg)) ^ (N * d ^ k) *
                (L_P * (((c : ℝ) + 1) * B0 ^ r * H) ^ (N * d ^ k))
              = (D_P : ℝ) * (D_b : ℝ) ^ (r * N) * L_P *
                  (((q : ℝ) ^ (1 + r * Bdeg)) ^ (N * d ^ k) *
                    (((c : ℝ) + 1) * B0 ^ r * H) ^ (N * d ^ k)) := by ring
            _ = (D_P : ℝ) * (D_b : ℝ) ^ (r * N) * L_P *
                  ((q : ℝ) ^ (1 + r * Bdeg) * (((c : ℝ) + 1) * B0 ^ r * H)) ^ (N * d ^ k) := by
                rw [← mul_pow]
  have hη_house : NumberField.house η ≤ C0 * A0 ^ (N * d ^ k) :=
    house_le_of_forall_embedding hφ_bd
  have hnorm_ge1 : (1 : ℝ) ≤ ‖Algebra.norm ℚ η‖ :=
    PiTower.SchneiderEngine.one_le_norm_algebraNorm_of_ne_zero η_int hη_ne
  have hliouv : ‖Algebra.norm ℚ η‖ ≤ ‖embC η‖ * NumberField.house η ^ (degK - 1) :=
    NumberField.norm_norm_le_norm_mul_house_pow η embC
  have hemb_norm : ‖embC η‖ ≤ C0 * A0 ^ (N * d ^ k) * ‖orbitVal d c e b α P k‖ := by
    have hq_exp : (q : ℝ) ^ ((1 + r * Bdeg) * N * d ^ k) ≤ A0 ^ (N * d ^ k) := by
      have h1 : (q : ℝ) ^ ((1 + r * Bdeg) * N * d ^ k) =
          ((q : ℝ) ^ (1 + r * Bdeg)) ^ (N * d ^ k) := by
        rw [← pow_mul]
        congr 1
        ring
      have h2 : (q : ℝ) ^ (1 + r * Bdeg) ≤ A0 := by
        have hc_ge : (1 : ℝ) ≤ ((c : ℝ) + 1) * B0 ^ r * H := by
          have hc1 : (1 : ℝ) ≤ (c : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) c]
          have hBr : (1 : ℝ) ≤ B0 ^ r := one_le_pow₀ hB0_ge
          exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc1 hBr) hH1
        dsimp only [A0]
        calc
          (q : ℝ) ^ (1 + r * Bdeg) = (q : ℝ) ^ (1 + r * Bdeg) * 1 := (mul_one _).symm
          _ ≤ (q : ℝ) ^ (1 + r * Bdeg) * (((c : ℝ) + 1) * B0 ^ r * H) :=
              mul_le_mul_of_nonneg_left hc_ge (by positivity)
      rw [h1]
      exact pow_le_pow_left₀ (by positivity) h2 _
    have hD_le_C0 : (D_P : ℝ) * (D_b : ℝ) ^ (r * N) ≤ C0 := by
      dsimp only [C0]
      calc
        (D_P : ℝ) * (D_b : ℝ) ^ (r * N) = (D_P : ℝ) * (D_b : ℝ) ^ (r * N) * 1 := (mul_one _).symm
        _ ≤ (D_P : ℝ) * (D_b : ℝ) ^ (r * N) * L_P :=
            mul_le_mul_of_nonneg_left hLP1 (by positivity)
    rw [hη_emb, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast,
      Complex.norm_natCast, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hD_le_C0 hq_exp (by positivity) (by positivity)) (norm_nonneg _)
  have hhouse_pow : NumberField.house η ^ (degK - 1) ≤
      C0 ^ (degK - 1) * A0 ^ ((degK - 1) * (N * d ^ k)) := by
    calc
      NumberField.house η ^ (degK - 1)
        ≤ (C0 * A0 ^ (N * d ^ k)) ^ (degK - 1) :=
          pow_le_pow_left₀ (NumberField.house_nonneg _) hη_house _
      _ = C0 ^ (degK - 1) * A0 ^ ((degK - 1) * (N * d ^ k)) := by
          rw [mul_pow, ← pow_mul, mul_comm (N * d ^ k) (degK - 1)]
  have hmain_pow : 1 ≤ C * A0 ^ (degK * (N * d ^ k)) * ‖orbitVal d c e b α P k‖ := by
    calc
      (1 : ℝ) ≤ ‖Algebra.norm ℚ η‖ := hnorm_ge1
      _ ≤ ‖embC η‖ * NumberField.house η ^ (degK - 1) := hliouv
      _ ≤ (C0 * A0 ^ (N * d ^ k) * ‖orbitVal d c e b α P k‖) *
            (C0 ^ (degK - 1) * A0 ^ ((degK - 1) * (N * d ^ k))) :=
          mul_le_mul hemb_norm hhouse_pow (pow_nonneg (NumberField.house_nonneg _) _) (by positivity)
      _ = (C0 * C0 ^ (degK - 1)) * (A0 ^ (N * d ^ k) * A0 ^ ((degK - 1) * (N * d ^ k))) *
            ‖orbitVal d c e b α P k‖ := by ring
      _ = C * A0 ^ (degK * (N * d ^ k)) * ‖orbitVal d c e b α P k‖ := by
          have hC_pow : C0 * C0 ^ (degK - 1) = C := by
            rw [← pow_succ', Nat.sub_add_cancel hdegK_pos]
          have hA_pow : A0 ^ (N * d ^ k) * A0 ^ ((degK - 1) * (N * d ^ k)) =
              A0 ^ (degK * (N * d ^ k)) := by
            rw [← pow_add]
            congr 1
            calc
              N * d ^ k + (degK - 1) * (N * d ^ k) = (1 + (degK - 1)) * (N * d ^ k) := by ring
              _ = degK * (N * d ^ k) := by rw [Nat.add_sub_of_le hdegK_pos]
          rw [hC_pow, hA_pow]
  have hC_le : C ≤ C ^ (k + 1) := by
    calc
      C = C ^ 1 := (pow_one C).symm
      _ ≤ C ^ (k + 1) := pow_le_pow_right₀ hC1 (Nat.le_add_left 1 k)
  have hA_exp : A0 ^ (degK * (N * d ^ k)) ≤ Real.exp (κ * N * (d : ℝ) ^ k) := by
    have hA0_pos : 0 < A0 := by linarith
    rw [← Real.exp_log hA0_pos, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    have h_eq : ((degK : ℝ) * ((N : ℝ) * (d : ℝ) ^ k)) * Real.log A0 =
        ((degK : ℝ) * Real.log A0) * ((N : ℝ) * (d : ℝ) ^ k) := by ring
    have hκ_le : (degK : ℝ) * Real.log A0 ≤ κ := by
      dsimp only [κ]
      linarith
    rw [h_eq]
    calc
      ((degK : ℝ) * Real.log A0) * ((N : ℝ) * (d : ℝ) ^ k)
        ≤ κ * ((N : ℝ) * (d : ℝ) ^ k) := mul_le_mul_of_nonneg_right hκ_le (by positivity)
      _ = κ * N * (d : ℝ) ^ k := by ring
  have h1_le : 1 ≤ C ^ (k + 1) * Real.exp (κ * N * (d : ℝ) ^ k) * ‖orbitVal d c e b α P k‖ := by
    refine hmain_pow.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul hC_le hA_exp (by positivity) (by positivity))
      (norm_nonneg _)
  have hexp_pos : 0 < Real.exp (-(κ * N * (d : ℝ) ^ k)) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left h1_le hexp_pos.le
  have hcancel : Real.exp (-(κ * N * (d : ℝ) ^ k)) * Real.exp (κ * N * (d : ℝ) ^ k) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    Real.exp (-(κ * N * (d : ℝ) ^ k))
      = Real.exp (-(κ * N * (d : ℝ) ^ k)) * 1 := (mul_one _).symm
    _ ≤ Real.exp (-(κ * N * (d : ℝ) ^ k)) *
          (C ^ (k + 1) * Real.exp (κ * N * (d : ℝ) ^ k) * ‖orbitVal d c e b α P k‖) := hmul
    _ = C ^ (k + 1) * (Real.exp (-(κ * N * (d : ℝ) ^ k)) * Real.exp (κ * N * (d : ℝ) ^ k)) *
          ‖orbitVal d c e b α P k‖ := by ring
    _ = C ^ (k + 1) * ‖orbitVal d c e b α P k‖ := by rw [hcancel, mul_one]

end PiTower.Staging.W33N4MahlerOrbitLiouville
