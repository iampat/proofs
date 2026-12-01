import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PiTower.Verified.Round8BivariateGelfondResultant
import PiTower.Verified.Round8ScaleSteppingTrdegThree
import PiTower.Verified.Round8EffectiveTwoSqrt2MeasureAndTrdegThree
import PiTower.Verified.Round8CijsouwSharpEMeasure
import PiTower.Verified.Round8EffectivePiAndLogTwoMeasures

/-!
# Measure-Parametric Algebraic Independence Against Super-Liouville Numbers
(`PiTower.Staging.W14B2bSuperLiouvilleIndependence`)

Formalizes algebraic independence of classical constants against super-Liouville numbers:
1. `IsSuperLiouville`, `superLiouvilleConst`, and `isSuperLiouville_const`.
2. `algIndep_of_poly_measure_gen_and_superLiouville`: any `ξ : ℝ` satisfying
   `HasPolyTranscendenceMeasureGenExp (ξ : ℂ) A_d A_H B` is algebraically independent over `ℚ`
   from any super-Liouville number `lam : ℝ`.
3. `algIndep_classical_constants_and_superLiouville`: specialization to
   `ξ ∈ {Real.exp 1, Real.pi, Real.log 2, (2 : ℝ) ^ Real.sqrt 2}`.
4. `o3_not_hasPolyTranscendenceMeasureGenExp_superLiouvilleConst`: O3 necessity control showing
   `superLiouvilleConst` fails `HasPolyTranscendenceMeasureGenExp` for all `(A_d, A_H, B)`.
-/

namespace PiTower.Staging.W14B2bSuperLiouvilleIndependence

noncomputable section

open PiTower.Round8BivariateGelfondResultant
open PiTower.Round8ScaleSteppingTrdegThree
open PiTower.Round8EffectiveTwoSqrt2MeasureAndTrdegThree

/-! ## Section 1: Super-Liouville Numbers and `superLiouvilleConst` -/

section SuperLiouvilleAndAlgIndep

def IsSuperLiouville (lam : ℝ) : Prop :=
  ∀ K B : ℕ, ∃ (p : ℤ) (q : ℕ), B ≤ q ∧ 2 ≤ q ∧ 0 < |lam - (p : ℝ) / (q : ℝ)| ∧ |lam - (p : ℝ) / (q : ℝ)| ≤ Real.exp (-(Real.log (q : ℝ)) ^ K)

def superLiouvilleExp (k : ℕ) : ℕ := 2 ^ Nat.factorial (k + 1)

def superLiouvilleConst : ℝ := ∑' k : ℕ, ((2 : ℝ) ^ superLiouvilleExp k)⁻¹

private lemma superLiouvilleExp_ge_two (k : ℕ) : 2 ≤ superLiouvilleExp k :=
  Nat.le_self_pow (Nat.factorial_pos (k + 1)).ne' 2

private lemma superLiouvilleExp_succ (k : ℕ) : superLiouvilleExp (k + 1) = (superLiouvilleExp k) ^ (k + 2) := by
  unfold superLiouvilleExp; rw [Nat.factorial_succ, mul_comm, pow_mul]

private lemma superLiouvilleExp_step_le (m : ℕ) : superLiouvilleExp m * 2 ≤ superLiouvilleExp (m + 1) := by
  have hge := superLiouvilleExp_ge_two m; rw [superLiouvilleExp_succ]
  exact ((Nat.mul_le_mul_left _ hge).trans_eq (by ring)).trans (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ m + 2))

private lemma superLiouvilleExp_add_le (N m : ℕ) : superLiouvilleExp (N + 1) + m ≤ superLiouvilleExp (N + 1 + m) := by
  induction m with
  | zero => simp
  | succ m ih => have hstep := superLiouvilleExp_step_le (N + 1 + m); have h2 := superLiouvilleExp_ge_two (N + 1 + m); rw [show N + 1 + (m + 1) = N + 1 + m + 1 by omega]; linarith

private lemma nat_le_superLiouvilleExp (k : ℕ) : k ≤ superLiouvilleExp k := by
  induction k with
  | zero => exact (superLiouvilleExp_ge_two 0).trans' (by omega)
  | succ m ih => have h1 := superLiouvilleExp_step_le m; have h2 := superLiouvilleExp_ge_two m; linarith

private lemma summable_superLiouvilleConst : Summable (fun k : ℕ => ((2 : ℝ) ^ superLiouvilleExp k)⁻¹) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
  rw [one_div, inv_pow]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (nat_le_superLiouvilleExp k))

theorem isSuperLiouville_const : IsSuperLiouville superLiouvilleConst := by
  intro K B; let N : ℕ := max K (max B 2)
  have hNK : K ≤ N := le_max_left _ _; have hNB : B ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  let q : ℕ := 2 ^ superLiouvilleExp N
  let p : ℤ := ∑ k ∈ Finset.range (N + 1), (2 ^ (superLiouvilleExp N - superLiouvilleExp k) : ℤ)
  have hEN2 : 2 ≤ superLiouvilleExp N := superLiouvilleExp_ge_two N
  have hq_ge2 : 2 ≤ q := (Nat.le_self_pow (by omega) 2).trans (Nat.pow_le_pow_right (by norm_num) hEN2)
  have h2_le_pow : ∀ m : ℕ, m ≤ 2 ^ m := fun m => by
    induction m with | zero => norm_num | succ m ih => rw [pow_succ]; nlinarith [Nat.one_le_pow m 2 (by norm_num)]
  have hq_geB : B ≤ q := hNB.trans ((nat_le_superLiouvilleExp N).trans (h2_le_pow (superLiouvilleExp N)))
  have hp_div_q : (p : ℝ) / (q : ℝ) = ∑ k ∈ Finset.range (N + 1), ((2 : ℝ) ^ superLiouvilleExp k)⁻¹ := by
    rw [div_eq_iff (by positivity : (q : ℝ) ≠ 0), Finset.sum_mul]; dsimp [p, q]; push_cast; refine Finset.sum_congr rfl fun k hk => ?_
    have hkN : superLiouvilleExp k ≤ superLiouvilleExp N := Nat.pow_le_pow_right (by norm_num) (Nat.factorial_le (Nat.add_le_add_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) 1))
    field_simp; norm_cast; rw [← pow_add, Nat.sub_add_cancel hkN]
  have hs1 := (summable_nat_add_iff (N + 1)).mpr summable_superLiouvilleConst; simp_rw [Nat.add_comm _ (N + 1)] at hs1
  have htail_eq : superLiouvilleConst - (p : ℝ) / (q : ℝ) = ∑' m : ℕ, ((2 : ℝ) ^ superLiouvilleExp (N + 1 + m))⁻¹ := by
    rw [hp_div_q, superLiouvilleConst]; have hsplit := Summable.sum_add_tsum_nat_add (N + 1) summable_superLiouvilleConst; simp_rw [Nat.add_comm _ (N + 1)] at hsplit; linarith
  have htail_pos : 0 < superLiouvilleConst - (p : ℝ) / (q : ℝ) := by rw [htail_eq]; exact lt_of_lt_of_le (by positivity) (Summable.le_tsum hs1 0 (fun _ _ => by positivity))
  have htail_le : superLiouvilleConst - (p : ℝ) / (q : ℝ) ≤ 2 * ((2 : ℝ) ^ superLiouvilleExp (N + 1))⁻¹ := by
    rw [htail_eq]; have hs2 := (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left ((2 : ℝ) ^ superLiouvilleExp (N + 1))⁻¹
    have hterm : ∀ m : ℕ, ((2 : ℝ) ^ superLiouvilleExp (N + 1 + m))⁻¹ ≤ ((2 : ℝ) ^ superLiouvilleExp (N + 1))⁻¹ * (1 / 2 : ℝ) ^ m := fun m => by
      rw [one_div, inv_pow, ← mul_inv, ← pow_add]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (superLiouvilleExp_add_le N m))
    exact (Summable.tsum_le_tsum hterm hs1 hs2).trans_eq (by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)]; ring)
  have hlog2_lt1 : Real.log 2 < 1 := by rw [← Real.log_exp 1]; exact Real.log_lt_log (by norm_num) (by linarith [Real.exp_one_gt_d9])
  have hlog2_gt_half : 1 / 2 < Real.log 2 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < 2 ^ 2 := by rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num]; linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) (lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq)
  have hexp_bound : 2 * ((2 : ℝ) ^ superLiouvilleExp (N + 1))⁻¹ ≤ Real.exp (-(Real.log (q : ℝ)) ^ K) := by
    have h2_eq : 2 * ((2 : ℝ) ^ superLiouvilleExp (N + 1))⁻¹ = Real.exp (Real.log 2 - (superLiouvilleExp (N + 1) : ℝ) * Real.log 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), ← Real.exp_neg, ← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), sub_eq_add_neg]; ring_nf
    rw [h2_eq, Real.exp_le_exp]; have hEN_ge2 : (2 : ℝ) ≤ (superLiouvilleExp N : ℝ) := (by exact_mod_cast hEN2); have h4 : (4 : ℝ) ≤ (superLiouvilleExp N : ℝ) ^ 2 := by nlinarith
    have hENK : 4 * (superLiouvilleExp N : ℝ) ^ K ≤ (superLiouvilleExp (N + 1) : ℝ) :=
      calc 4 * (superLiouvilleExp N : ℝ) ^ K ≤ (superLiouvilleExp N : ℝ) ^ 2 * (superLiouvilleExp N : ℝ) ^ K := by gcongr
        _ = (superLiouvilleExp N : ℝ) ^ (K + 2) := by rw [← pow_add]; ring_nf
        _ ≤ (superLiouvilleExp (N + 1) : ℝ) := by rw [superLiouvilleExp_succ]; push_cast; exact pow_le_pow_right₀ (by linarith) (by omega)
    have hlogqK : (Real.log (q : ℝ)) ^ K ≤ (superLiouvilleExp N : ℝ) ^ K := pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))) (by dsimp [q]; push_cast; rw [Real.log_pow]; exact mul_le_of_le_one_right (by positivity) hlog2_lt1.le) K
    have h1_le : (1 : ℝ) ≤ (superLiouvilleExp N : ℝ) ^ K := one_le_pow₀ (by linarith)
    have hprod : 2 * (superLiouvilleExp N : ℝ) ^ K ≤ (superLiouvilleExp (N + 1) : ℝ) * Real.log 2 :=
      (by ring : 2 * (superLiouvilleExp N : ℝ) ^ K = (4 * (superLiouvilleExp N : ℝ) ^ K) * (1 / 2)).trans_le (mul_le_mul hENK hlog2_gt_half.le (by norm_num) (by positivity))
    linarith
  exact ⟨p, q, hq_geB, hq_ge2, by rw [abs_of_pos htail_pos]; exact htail_pos, by rw [abs_of_pos htail_pos]; exact htail_le.trans hexp_bound⟩

/-! ## Section 2: Measure-Parametric Algebraic Independence Theorem -/

private lemma bivar_poly_of_not_algIndep {ξ lam : ℝ} (hdep : ¬ AlgebraicIndependent ℚ ![ξ, lam]) :
    ∃ P : Polynomial (Polynomial ℤ), P ≠ 0 ∧ Polynomial.eval lam (P.map ((Polynomial.evalRingHom ξ).comp (Polynomial.mapRingHom (Int.castRingHom ℝ)))) = 0 := by
  rw [algebraicIndependent_iff_injective_aeval] at hdep
  have hker : ∃ Q : MvPolynomial (Fin 2) ℚ, Q ≠ 0 ∧ MvPolynomial.aeval ![ξ, lam] Q = 0 := by
    by_contra hnone; push Not at hnone; apply hdep; intro a b hab; by_contra hne
    exact hnone (a - b) (sub_ne_zero.mpr hne) (by rw [map_sub, hab, sub_self])
  rcases hker with ⟨Q, hQ_ne, hQ_eval⟩
  let D : ℕ := ∏ m ∈ Q.support, (Q.coeff m).den; have hD_pos : 0 < D := Finset.prod_pos fun m _ => (Q.coeff m).pos
  let cZ : (Fin 2 →₀ ℕ) → ℤ := fun m => (Q.coeff m).num * ((D / (Q.coeff m).den : ℕ) : ℤ)
  let P : Polynomial (Polynomial ℤ) := ∑ m ∈ Q.support, Polynomial.C (Polynomial.C (cZ m) * Polynomial.X ^ (m 0)) * Polynomial.X ^ (m 1)
  obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hQ_ne
  have hcZ_ne : cZ m₀ ≠ 0 := mul_ne_zero (Rat.num_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hm₀)) (by exact_mod_cast (Nat.div_pos (Nat.le_of_dvd hD_pos (Finset.dvd_prod_of_mem _ hm₀)) (Q.coeff m₀).pos).ne')
  refine ⟨P, ?_, ?_⟩
  · intro h0; have hcoeff_m0 : ((P.coeff (m₀ 1)).coeff (m₀ 0)) = cZ m₀ := by
      dsimp [P]; rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff, Finset.sum_eq_single m₀]
      · simp only [Polynomial.coeff_C_mul_X_pow, ite_true]
      · intro m _ hm_ne; by_cases h1 : m 1 = m₀ 1
        · have h0_ne : m 0 ≠ m₀ 0 := fun h0_eq => hm_ne (by ext i; fin_cases i <;> assumption)
          simp only [Polynomial.coeff_C_mul_X_pow, h1, ite_true, h0_ne.symm, ite_false]
        · simp only [Polynomial.coeff_C_mul_X_pow, Ne.symm h1, ite_false, Polynomial.coeff_zero]
      · exact fun hnot => absurd hm₀ hnot
    rw [h0, Polynomial.coeff_zero, Polynomial.coeff_zero] at hcoeff_m0; exact hcZ_ne hcoeff_m0.symm
  · let evalZ : Polynomial ℤ →+* ℝ := (Polynomial.evalRingHom ξ).comp (Polynomial.mapRingHom (Int.castRingHom ℝ))
    have hev_Q : MvPolynomial.aeval ![ξ, lam] Q = ∑ m ∈ Q.support, ((Q.coeff m : ℚ) : ℝ) * ξ ^ (m 0) * lam ^ (m 1) := by
      conv_lhs => rw [MvPolynomial.as_sum Q, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => by simp),
        Fin.prod_univ_two]; simp [eq_ratCast]; ring
    have hev_P : Polynomial.eval lam (P.map evalZ) = ∑ m ∈ Q.support, (cZ m : ℝ) * ξ ^ (m 0) * lam ^ (m 1) := by
      dsimp [P]; rw [Polynomial.map_sum, Polynomial.eval_finsetSum]; exact Finset.sum_congr rfl fun m _ => by simp [evalZ]
    rw [hev_P]
    have hterm : ∀ m ∈ Q.support, (cZ m : ℝ) * ξ ^ (m 0) * lam ^ (m 1) = (D : ℝ) * (((Q.coeff m : ℚ) : ℝ) * ξ ^ (m 0) * lam ^ (m 1)) := fun m hm => by
      have hcZ_R : (cZ m : ℝ) * ((Q.coeff m).den : ℝ) = ((Q.coeff m).num : ℝ) * (D : ℝ) := by
        have hZ : cZ m * ((Q.coeff m).den : ℤ) = (Q.coeff m).num * (D : ℤ) := by dsimp [cZ]; rw [mul_assoc]; congr 1; exact_mod_cast Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ hm)
        exact_mod_cast hZ
      have hden_ne : ((Q.coeff m).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Q.coeff m).pos.ne'
      have hrat : ((Q.coeff m : ℚ) : ℝ) = ((Q.coeff m).num : ℝ) / ((Q.coeff m).den : ℝ) := by rw [Rat.cast_def]
      rw [hrat]; field_simp [hden_ne]; linear_combination (ξ ^ m 0 * lam ^ m 1) * hcZ_R
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← hev_Q, hQ_eval, mul_zero]

private lemma abs_pow_sub_pow_le {x y : ℝ} (j : ℕ) {B : ℝ} (hB1 : 1 ≤ B) (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |x ^ j - y ^ j| ≤ |x - y| * (j : ℝ) * B ^ j := by
  induction j with
  | zero => simp
  | succ m ih =>
    rw [show x ^ (m + 1) - y ^ (m + 1) = x * (x ^ m - y ^ m) + (x - y) * y ^ m by ring]
    have htri := abs_add_le (x * (x ^ m - y ^ m)) ((x - y) * y ^ m); rw [abs_mul, abs_mul, abs_pow] at htri
    have h1 : |x| * |x ^ m - y ^ m| ≤ B * (|x - y| * (m : ℝ) * B ^ m) := by gcongr
    have h2 : |x - y| * |y| ^ m ≤ |x - y| * B ^ m := by gcongr
    have h3 : |x - y| * B ^ m ≤ |x - y| * B ^ (m + 1) :=
      mul_le_mul_of_nonneg_left (by rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg (by linarith) m) hB1) (abs_nonneg _)
    have h4 : B * (|x - y| * (m : ℝ) * B ^ m) = |x - y| * (m : ℝ) * B ^ (m + 1) := by rw [pow_succ]; ring
    push_cast; linarith

private lemma specialized_poly_norm_and_eval_le (P : Polynomial (Polynomial ℤ)) {ξ lam : ℝ}
    (hP_eval : Polynomial.eval lam (P.map ((Polynomial.evalRingHom ξ).comp (Polynomial.mapRingHom (Int.castRingHom ℝ)))) = 0)
    {L_lam : ℕ} (hL1 : (1 : ℝ) ≤ L_lam) (hlamL : |lam| ≤ L_lam) {p : ℤ} {q K : ℕ} (hq1 : (1 : ℝ) ≤ q)
    (hpqL : |(p : ℝ) / q| ≤ L_lam) (hdiff_le : |lam - (p : ℝ) / q| ≤ Real.exp (-(Real.log q) ^ K)) :
    let M := P.natDegree; let D_x := degX P
    let Rq : Polynomial ℤ := ∑ j ∈ Finset.range (M + 1), P.coeff j * Polynomial.C (p ^ j * (q : ℤ) ^ (M - j))
    Rq.natDegree ≤ D_x ∧
      (polyNorm Rq : ℝ) + 2 ≤ (((M : ℝ) + 1) * ((D_x : ℝ) + 1) * ((bivarNorm P : ℝ) + 1) * (L_lam : ℝ) ^ M + 2) * (q : ℝ) ^ M ∧
      ‖Polynomial.aeval (ξ : ℂ) Rq‖ ≤
        (((M : ℝ) + 1) * ((bivarNorm P : ℝ) + 1) * ((D_x : ℝ) + 1) * (max 1 |ξ|) ^ D_x * (M : ℝ) * (L_lam : ℝ) ^ M + 1) *
          Real.exp ((M : ℝ) * Real.log (q : ℝ) - (Real.log (q : ℝ)) ^ K) := by
  intro M D_x Rq; have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hp_bd : |(p : ℝ)| ≤ (L_lam : ℝ) * (q : ℝ) := by rwa [abs_div, abs_of_pos hq_pos, div_le_iff₀ hq_pos] at hpqL
  have hP_coeff_le : ∀ j i : ℕ, ((P.coeff j).coeff i).natAbs ≤ bivarNorm P := fun j i => by
    by_cases hj : j ∈ P.support
    · by_cases hi : i ∈ (P.coeff j).support
      · unfold bivarNorm; exact le_trans (Finset.le_sup (f := fun k => ((P.coeff j).coeff k).natAbs) hi)
          (Finset.le_sup (f := fun m => (P.coeff m).support.sup (fun k => ((P.coeff m).coeff k).natAbs)) hj)
      · rw [Polynomial.notMem_support_iff.mp hi, Int.natAbs_zero]; exact Nat.zero_le _
    · rw [Polynomial.notMem_support_iff.mp hj, Polynomial.coeff_zero, Int.natAbs_zero]; exact Nat.zero_le _
  refine ⟨?_, ?_, ?_⟩
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => (Polynomial.natDegree_mul_le).trans (by
      simp only [Polynomial.natDegree_C, add_zero]
      by_cases hj : j ∈ P.support
      · exact Finset.le_sup (f := fun k => (P.coeff k).natDegree) hj
      · rw [Polynomial.notMem_support_iff.mp hj, Polynomial.natDegree_zero]; exact Nat.zero_le _)
  · have hsum_le := polyNorm_sum_le (Finset.range (M + 1)) fun j => P.coeff j * Polynomial.C (p ^ j * (q : ℤ) ^ (M - j))
    have hterm_le : ∀ j ∈ Finset.range (M + 1), (polyNorm (P.coeff j * Polynomial.C (p ^ j * (q : ℤ) ^ (M - j))) : ℝ) ≤
        ((D_x : ℝ) + 1) * ((bivarNorm P : ℝ) + 1) * (L_lam : ℝ) ^ M * (q : ℝ) ^ M := fun j hj => by
      have hjM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hmul := polyNorm_mul_le (P.coeff j) (Polynomial.C (p ^ j * (q : ℤ) ^ (M - j))); rw [polyNorm_C] at hmul
      have hmulR : (polyNorm (P.coeff j * Polynomial.C (p ^ j * (q : ℤ) ^ (M - j))) : ℝ) ≤
          ((P.coeff j).natDegree + 1 : ℝ) * (polyNorm (P.coeff j) : ℝ) * ((p ^ j * (q : ℤ) ^ (M - j)).natAbs : ℝ) := by exact_mod_cast hmul
      have hdeg_j : ((P.coeff j).natDegree + 1 : ℝ) ≤ (D_x : ℝ) + 1 := by
        by_cases hjs : j ∈ P.support
        · exact_mod_cast Nat.add_le_add_right (Finset.le_sup (f := fun k => (P.coeff k).natDegree) hjs) 1
        · rw [Polynomial.notMem_support_iff.mp hjs, Polynomial.natDegree_zero]; exact_mod_cast Nat.add_le_add_right (Nat.zero_le D_x) 1
      have hp_norm_j : (polyNorm (P.coeff j) : ℝ) ≤ (bivarNorm P : ℝ) + 1 := by exact_mod_cast (polyNorm_le_iff.mpr (hP_coeff_le j)).trans (Nat.le_succ _)
      have hpow_j : ((p ^ j * (q : ℤ) ^ (M - j)).natAbs : ℝ) ≤ (L_lam : ℝ) ^ M * (q : ℝ) ^ M := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; push_cast; rw [abs_mul, abs_pow, abs_pow, abs_of_pos hq_pos]
        have hqM : (q : ℝ) ^ j * (q : ℝ) ^ (M - j) = (q : ℝ) ^ M := by rw [← pow_add, Nat.add_sub_of_le hjM]
        calc |(p : ℝ)| ^ j * (q : ℝ) ^ (M - j) ≤ ((L_lam : ℝ) * (q : ℝ)) ^ j * (q : ℝ) ^ (M - j) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hp_bd j) (by positivity)
          _ = (L_lam : ℝ) ^ j * (q : ℝ) ^ M := by rw [mul_pow, mul_assoc, hqM]
          _ ≤ (L_lam : ℝ) ^ M * (q : ℝ) ^ M := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 hjM) (by positivity)
      exact hmulR.trans ((mul_le_mul (mul_le_mul hdeg_j hp_norm_j (by positivity) (by positivity)) hpow_j (by positivity) (by positivity)).trans_eq (by ring))
    have hpn : (polyNorm Rq : ℝ) ≤ ((M : ℝ) + 1) * ((D_x : ℝ) + 1) * ((bivarNorm P : ℝ) + 1) * (L_lam : ℝ) ^ M * (q : ℝ) ^ M :=
      calc (polyNorm Rq : ℝ) ≤ ∑ j ∈ Finset.range (M + 1), (polyNorm (P.coeff j * Polynomial.C (p ^ j * (q : ℤ) ^ (M - j))) : ℝ) := by exact_mod_cast hsum_le
        _ ≤ ∑ _j ∈ Finset.range (M + 1), ((D_x : ℝ) + 1) * ((bivarNorm P : ℝ) + 1) * (L_lam : ℝ) ^ M * (q : ℝ) ^ M := Finset.sum_le_sum hterm_le
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have : (1 : ℝ) ≤ (q : ℝ) ^ M := one_le_pow₀ hq1; linarith
  · rw [show Polynomial.aeval (ξ : ℂ) Rq = ((Polynomial.aeval ξ Rq : ℝ) : ℂ) by simpa using Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℝ ℂ) ξ Rq, Complex.norm_real, Real.norm_eq_abs]
    let evalZ : Polynomial ℤ →+* ℝ := (Polynomial.evalRingHom ξ).comp (Polynomial.mapRingHom (Int.castRingHom ℝ))
    have hφ_aeval : ∀ f : Polynomial ℤ, Polynomial.aeval ξ f = evalZ f := fun f => by simp [evalZ, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    have hP_sum : Polynomial.eval lam (P.map evalZ) = ∑ j ∈ Finset.range (M + 1), evalZ (P.coeff j) * lam ^ j := by
      conv_lhs => rw [P.as_sum_range_C_mul_X_pow, Polynomial.map_sum, Polynomial.eval_finsetSum]
      exact Finset.sum_congr rfl fun j _ => by simp
    have hRq_eq_diff : Polynomial.aeval ξ Rq = (q : ℝ) ^ M * ∑ j ∈ Finset.range (M + 1), evalZ (P.coeff j) * (((p : ℝ) / (q : ℝ)) ^ j - lam ^ j) := by
      have hRq_sum : Polynomial.aeval ξ Rq = ∑ j ∈ Finset.range (M + 1), evalZ (P.coeff j) * (p : ℝ) ^ j * (q : ℝ) ^ (M - j) := by
        dsimp [Rq]; rw [map_sum]; exact Finset.sum_congr rfl fun j _ => by rw [map_mul, hφ_aeval, Polynomial.aeval_C, eq_intCast]; push_cast; ring
      rw [hRq_sum]; have hzero_sub : (∑ j ∈ Finset.range (M + 1), evalZ (P.coeff j) * lam ^ j) = 0 := by rw [← hP_sum, hP_eval]
      calc ∑ j ∈ Finset.range (M + 1), evalZ (P.coeff j) * (p : ℝ) ^ j * (q : ℝ) ^ (M - j)
          = (q : ℝ) ^ M * ∑ j ∈ Finset.range (M + 1), evalZ (P.coeff j) * ((p : ℝ) / (q : ℝ)) ^ j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
            have hpow_q : (q : ℝ) ^ M = (q : ℝ) ^ j * (q : ℝ) ^ (M - j) := by rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
            rw [div_pow, hpow_q]; field_simp [hq_pos.ne']
        _ = (q : ℝ) ^ M * (∑ j ∈ Finset.range (M + 1), evalZ (P.coeff j) * ((p : ℝ) / (q : ℝ)) ^ j - ∑ j ∈ Finset.range (M + 1), evalZ (P.coeff j) * lam ^ j) := by rw [hzero_sub, sub_zero]
        _ = (q : ℝ) ^ M * ∑ j ∈ Finset.range (M + 1), evalZ (P.coeff j) * (((p : ℝ) / (q : ℝ)) ^ j - lam ^ j) := by rw [← Finset.sum_sub_distrib]; congr 1; exact Finset.sum_congr rfl fun j _ => by ring
    have heval_CX : ∀ (c : ℤ) (i : ℕ), evalZ (Polynomial.C c * Polynomial.X ^ i) = (c : ℝ) * ξ ^ i := fun c i => by simp [evalZ]
    have hφ_bd : ∀ j : ℕ, |evalZ (P.coeff j)| ≤ ((bivarNorm P : ℝ) + 1) * ((D_x : ℝ) + 1) * (max 1 |ξ|) ^ D_x := fun j => by
      have hdeg_lt : (P.coeff j).natDegree < D_x + 1 :=
        if hj0 : P.coeff j = 0 then by rw [hj0, Polynomial.natDegree_zero]; omega
        else Nat.lt_succ_of_le (Finset.le_sup (f := fun k => (P.coeff k).natDegree) (Polynomial.mem_support_iff.mpr hj0))
      rw [Polynomial.as_sum_range_C_mul_X_pow' (P.coeff j) hdeg_lt, map_sum]; simp_rw [heval_CX]
      calc |∑ i ∈ Finset.range (D_x + 1), ((P.coeff j).coeff i : ℝ) * ξ ^ i| ≤ ∑ i ∈ Finset.range (D_x + 1), |((P.coeff j).coeff i : ℝ) * ξ ^ i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.range (D_x + 1), ((bivarNorm P : ℝ) + 1) * (max 1 |ξ|) ^ D_x := Finset.sum_le_sum fun i hi => by
            rw [abs_mul, abs_pow]; have hc : |((P.coeff j).coeff i : ℝ)| ≤ (bivarNorm P : ℝ) + 1 := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]; exact_mod_cast (hP_coeff_le j i).trans (Nat.le_succ _)
            exact mul_le_mul hc ((pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) i).trans (pow_le_pow_right₀ (le_max_left _ _) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))) (by positivity) (by positivity)
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have hsum_bd : |∑ j ∈ Finset.range (M + 1), evalZ (P.coeff j) * (((p : ℝ) / (q : ℝ)) ^ j - lam ^ j)| ≤ (((M : ℝ) + 1) * ((bivarNorm P : ℝ) + 1) * ((D_x : ℝ) + 1) * (max 1 |ξ|) ^ D_x * (M : ℝ) * (L_lam : ℝ) ^ M + 1) * |lam - (p : ℝ) / (q : ℝ)| :=
      calc |∑ j ∈ Finset.range (M + 1), evalZ (P.coeff j) * (((p : ℝ) / (q : ℝ)) ^ j - lam ^ j)| ≤ ∑ j ∈ Finset.range (M + 1), |evalZ (P.coeff j)| * |((p : ℝ) / (q : ℝ)) ^ j - lam ^ j| := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by rw [abs_mul])
        _ ≤ ∑ _j ∈ Finset.range (M + 1), (((bivarNorm P : ℝ) + 1) * ((D_x : ℝ) + 1) * (max 1 |ξ|) ^ D_x) * (|lam - (p : ℝ) / (q : ℝ)| * (M : ℝ) * (L_lam : ℝ) ^ M) := Finset.sum_le_sum fun j hj => by
            have hjM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); have hp_pow := abs_pow_sub_pow_le j hL1 hpqL hlamL; rw [abs_sub_comm ((p : ℝ) / (q : ℝ)) lam] at hp_pow
            exact mul_le_mul (hφ_bd j) (hp_pow.trans (mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast hjM) (abs_nonneg _)) (pow_le_pow_right₀ hL1 hjM) (by positivity) (by positivity))) (abs_nonneg _) (by positivity)
        _ = ((M : ℝ) + 1) * ((bivarNorm P : ℝ) + 1) * ((D_x : ℝ) + 1) * (max 1 |ξ|) ^ D_x * (M : ℝ) * (L_lam : ℝ) ^ M * |lam - (p : ℝ) / (q : ℝ)| := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
        _ ≤ _ := by nlinarith [abs_nonneg (lam - (p : ℝ) / (q : ℝ))]
    have hqM_exp : (q : ℝ) ^ M = Real.exp ((M : ℝ) * Real.log (q : ℝ)) := by rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq_pos]; ring_nf
    rw [hRq_eq_diff, abs_mul, abs_of_pos (pow_pos hq_pos M), hqM_exp]
    calc Real.exp ((M : ℝ) * Real.log (q : ℝ)) * |∑ j ∈ Finset.range (M + 1), evalZ (P.coeff j) * (((p : ℝ) / (q : ℝ)) ^ j - lam ^ j)| ≤ Real.exp ((M : ℝ) * Real.log (q : ℝ)) * (_ * |lam - (p : ℝ) / (q : ℝ)|) := by gcongr
      _ ≤ Real.exp ((M : ℝ) * Real.log (q : ℝ)) * (_ * Real.exp (-(Real.log (q : ℝ)) ^ K)) := by gcongr
      _ = _ * Real.exp ((M : ℝ) * Real.log (q : ℝ) - (Real.log (q : ℝ)) ^ K) := by rw [mul_left_comm, ← Real.exp_add, sub_eq_add_neg]

theorem algIndep_of_poly_measure_gen_and_superLiouville {ξ lam : ℝ} {A_d A_H B : ℕ}
    (hξ : HasPolyTranscendenceMeasureGenExp (ξ : ℂ) A_d A_H B) (hlam : IsSuperLiouville lam) : AlgebraicIndependent ℚ ![ξ, lam] := by
  by_contra hdep; obtain ⟨P, hP_ne, hP_eval⟩ := bivar_poly_of_not_algIndep hdep; obtain ⟨Cξ, hCξ_pos, hCξ⟩ := hξ
  let M : ℕ := P.natDegree; let D_x : ℕ := degX P; let D : ℕ := max 1 D_x
  obtain ⟨j₀, hj₀⟩ := Polynomial.support_nonempty.mpr hP_ne; have hPj0_ne : P.coeff j₀ ≠ 0 := Polynomial.mem_support_iff.mp hj₀
  obtain ⟨i₀, hi₀⟩ := Polynomial.support_nonempty.mpr hPj0_ne
  let Q₀ : Polynomial ℤ := ∑ j ∈ Finset.range (M + 1), Polynomial.C ((P.coeff j).coeff i₀) * Polynomial.X ^ j
  have hQ₀_ne : Q₀ ≠ 0 := fun h0 => by
    have hc : Q₀.coeff j₀ = (P.coeff j₀).coeff i₀ := by
      dsimp [Q₀]; rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j₀]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · exact fun hnot => absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hPj0_ne))) hnot
    rw [h0, Polynomial.coeff_zero] at hc; exact Polynomial.mem_support_iff.mp hi₀ hc.symm
  let Q₀R : Polynomial ℝ := Q₀.map (Int.castRingHom ℝ)
  have hQ₀R_ne : Q₀R ≠ 0 := (Polynomial.map_eq_zero_iff (Int.cast_injective)).not.mpr hQ₀_ne
  let S_roots : Finset ℝ := Q₀R.roots.toFinset.erase lam
  let δ : ℝ := if h : S_roots.Nonempty then S_roots.inf' h (fun r => |lam - r|) else 1
  have hδ_pos : 0 < δ := by
    dsimp [δ]; split_ifs with hs
    · exact (Finset.lt_inf'_iff hs).mpr fun r hr => abs_pos.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hr).symm)
    · norm_num
  let L_lam : ℕ := ⌈|lam|⌉₊ + 1
  have hL_lam_ge : |lam| + 1 ≤ (L_lam : ℝ) := by have := Nat.le_ceil |lam|; dsimp [L_lam]; push_cast; linarith
  have hL_lam_ge1 : (1 : ℝ) ≤ (L_lam : ℝ) := by linarith [abs_nonneg lam]
  let C_norm : ℝ := ((M : ℝ) + 1) * ((D_x : ℝ) + 1) * ((bivarNorm P : ℝ) + 1) * (L_lam : ℝ) ^ M + 2
  have hC_norm_ge2 : 2 ≤ C_norm := by have hnn : 0 ≤ ((M : ℝ) + 1) * ((D_x : ℝ) + 1) * ((bivarNorm P : ℝ) + 1) * (L_lam : ℝ) ^ M := (by positivity); dsimp [C_norm]; linarith
  let C_logH : ℝ := Real.log C_norm + (M : ℝ) + (D : ℝ)
  have hC_logH_pos : 0 < C_logH := by have hlp : 0 < Real.log C_norm := Real.log_pos (by linarith); dsimp [C_logH]; positivity
  let C_inner : ℝ := (D : ℝ) * C_logH + 100; let C_exp : ℝ := Cξ * (D : ℝ) ^ A_d * C_logH ^ A_H * C_inner ^ B; have hC_exp_pos : 0 < C_exp := (by positivity)
  let C_eval : ℝ := ((M : ℝ) + 1) * ((bivarNorm P : ℝ) + 1) * ((D_x : ℝ) + 1) * (max 1 |ξ|) ^ D_x * (M : ℝ) * (L_lam : ℝ) ^ M + 1
  have hC_eval_ge1 : 1 ≤ C_eval := by have hnn : 0 ≤ ((M : ℝ) + 1) * ((bivarNorm P : ℝ) + 1) * ((D_x : ℝ) + 1) * (max 1 |ξ|) ^ D_x * (M : ℝ) * (L_lam : ℝ) ^ M := (by positivity); dsimp [C_eval]; linarith
  let E_pow : ℕ := max 1 (A_H + B); let K : ℕ := E_pow + 1; let T_thresh : ℝ := C_exp + (M : ℝ) + Real.log C_eval + 2
  let B₀ : ℕ := max 3 (max (⌈Real.exp T_thresh⌉₊ + 1) (⌈Real.exp (max 1 (Real.log (1 / δ) + 1))⌉₊ + 1))
  obtain ⟨p, q, hqB0, _, hdiff_pos, hdiff_le⟩ := hlam K B₀
  have hq3 : 3 ≤ q := le_trans (le_max_left _ _) hqB0; have hq_pos : (0 : ℝ) < (q : ℝ) := (by positivity); have hq1 : (1 : ℝ) ≤ (q : ℝ) := (by exact_mod_cast (by omega : 1 ≤ q))
  have hlogq_ge1 : 1 ≤ Real.log (q : ℝ) := by have h3q : (3 : ℝ) ≤ (q : ℝ) := (by exact_mod_cast hq3); simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlogq_gt_T : T_thresh < Real.log (q : ℝ) := by
    have h1 : (⌈Real.exp T_thresh⌉₊ : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hqB0)
    have hq_exp : Real.exp T_thresh < (q : ℝ) := by linarith [Nat.le_ceil (Real.exp T_thresh)]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos T_thresh) hq_exp
  have hdiff_lt_1 : |lam - (p : ℝ) / (q : ℝ)| ≤ 1 := hdiff_le.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (pow_nonneg (by linarith) K)))
  have hdiff_lt_delta : |lam - (p : ℝ) / (q : ℝ)| < δ := by
    have h1 : (⌈Real.exp (max 1 (Real.log (1 / δ) + 1))⌉₊ : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hqB0)
    have hq_exp : Real.exp (max 1 (Real.log (1 / δ) + 1)) < (q : ℝ) := by linarith [Nat.le_ceil (Real.exp (max 1 (Real.log (1 / δ) + 1)))]
    have hlogq_gt : max 1 (Real.log (1 / δ) + 1) < Real.log (q : ℝ) := by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hq_exp
    have hpow : Real.log (q : ℝ) ≤ (Real.log (q : ℝ)) ^ K := le_self_pow₀ hlogq_ge1 (Nat.succ_ne_zero _)
    have h2 : Real.log (1 / δ) < (Real.log (q : ℝ)) ^ K := by linarith [le_max_right 1 (Real.log (1 / δ) + 1)]
    have hexp_eq : Real.exp (-Real.log (1 / δ)) = δ := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
    exact hdiff_le.trans_lt ((Real.exp_lt_exp.mpr (by linarith)).trans_eq hexp_eq)
  let Rq : Polynomial ℤ := ∑ j ∈ Finset.range (M + 1), P.coeff j * Polynomial.C (p ^ j * (q : ℤ) ^ (M - j))
  have hRq_ne : Rq ≠ 0 := fun h0 => by
    have heval_Q0 : Polynomial.eval ((p : ℝ) / (q : ℝ)) Q₀R = ((Rq.coeff i₀ : ℤ) : ℝ) / (q : ℝ) ^ M := by
      dsimp [Q₀R, Q₀, Rq]; rw [Polynomial.map_sum, Polynomial.eval_finsetSum, Polynomial.finsetSum_coeff]
      simp_rw [Polynomial.coeff_mul_C]; push_cast; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j hj => ?_
      have hpow_q : (q : ℝ) ^ M = (q : ℝ) ^ j * (q : ℝ) ^ (M - j) := by rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      simp [div_pow, hpow_q]; field_simp [hq_pos.ne']
    rw [h0, Polynomial.coeff_zero, Int.cast_zero, zero_div] at heval_Q0
    have hmem_S : ((p : ℝ) / (q : ℝ)) ∈ S_roots := Finset.mem_erase.mpr
      ⟨fun heq => by rw [heq, sub_self, abs_zero] at hdiff_pos; exact lt_irrefl 0 hdiff_pos, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ₀R_ne).mpr heval_Q0)⟩
    have hge_delta : δ ≤ |lam - (p : ℝ) / (q : ℝ)| := by dsimp [δ]; split_ifs with hs; exact Finset.inf'_le _ hmem_S; exact absurd ⟨_, hmem_S⟩ hs
    linarith
  have hp_div_q_bd : |(p : ℝ) / (q : ℝ)| ≤ (L_lam : ℝ) := by
    have heq : (p : ℝ) / (q : ℝ) = lam - (lam - (p : ℝ) / (q : ℝ)) := by ring
    calc |(p : ℝ) / (q : ℝ)| = |lam - (lam - (p : ℝ) / (q : ℝ))| := by conv_lhs => rw [heq]
      _ ≤ |lam| + |lam - (p : ℝ) / (q : ℝ)| := abs_sub _ _
      _ ≤ (L_lam : ℝ) := by linarith [hdiff_lt_1, hL_lam_ge]
  obtain ⟨hRq_deg_le, hRq_norm_le, hRq_eval_le⟩ := specialized_poly_norm_and_eval_le P hP_eval hL_lam_ge1 (by linarith) hq1 hp_div_q_bd hdiff_le
  change Rq.natDegree ≤ D_x at hRq_deg_le; change (polyNorm Rq : ℝ) + 2 ≤ C_norm * (q : ℝ) ^ M at hRq_norm_le
  change ‖Polynomial.aeval (ξ : ℂ) Rq‖ ≤ C_eval * Real.exp ((M : ℝ) * Real.log (q : ℝ) - (Real.log (q : ℝ)) ^ K) at hRq_eval_le
  have hlogq_pow_gt : C_exp * (Real.log (q : ℝ)) ^ E_pow + (M : ℝ) * Real.log (q : ℝ) + Real.log C_eval < (Real.log (q : ℝ)) ^ K := by
    have hpow_ge : (Real.log (q : ℝ)) ≤ (Real.log (q : ℝ)) ^ E_pow := le_self_pow₀ hlogq_ge1 (Nat.ne_of_gt (lt_of_lt_of_le (by omega : 0 < 1) (le_max_left 1 _)))
    have h1_pow : (1 : ℝ) ≤ (Real.log (q : ℝ)) ^ E_pow := one_le_pow₀ hlogq_ge1
    have hmul_lt := mul_lt_mul_of_pos_right (by dsimp [T_thresh] at hlogq_gt_T; linarith : C_exp + (M : ℝ) + Real.log C_eval < Real.log (q : ℝ)) (by positivity : 0 < (Real.log (q : ℝ)) ^ E_pow)
    rw [show Real.log (q : ℝ) * (Real.log (q : ℝ)) ^ E_pow = (Real.log (q : ℝ)) ^ K by dsimp [K]; rw [pow_succ']] at hmul_lt
    nlinarith [mul_nonneg (by positivity : 0 ≤ (M : ℝ)) (sub_nonneg.mpr hpow_ge), mul_nonneg (Real.log_nonneg hC_eval_ge1) (sub_nonneg.mpr h1_pow)]
  have hRq_lt_exp : ‖Polynomial.aeval (ξ : ℂ) Rq‖ < Real.exp (-C_exp * (Real.log (q : ℝ)) ^ E_pow) := by
    refine hRq_eval_le.trans_lt ?_
    have hexp_eq : C_eval * Real.exp ((M : ℝ) * Real.log (q : ℝ) - (Real.log (q : ℝ)) ^ K) = Real.exp (Real.log C_eval + ((M : ℝ) * Real.log (q : ℝ) - (Real.log (q : ℝ)) ^ K)) := by rw [Real.exp_add, Real.exp_log (by linarith)]
    rw [hexp_eq, Real.exp_lt_exp]; linarith
  by_cases hdeg0 : Rq.natDegree = 0
  · obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hdeg0; have hc_ne : c ≠ 0 := fun h0 => hRq_ne (by rw [← hc, h0, Polynomial.C_0])
    have hc_abs : (1 : ℝ) ≤ ‖Polynomial.aeval (ξ : ℂ) Rq‖ := by rw [← hc, Polynomial.aeval_C, eq_intCast, Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hc_ne
    have hlt1 : ‖Polynomial.aeval (ξ : ℂ) Rq‖ < 1 := hRq_lt_exp.trans (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hC_exp_pos) (pow_pos (by linarith) _)))
    linarith
  · have hmeas := hCξ Rq hRq_ne (Nat.pos_of_ne_zero hdeg0); dsimp only at hmeas
    have hd_le : (Rq.natDegree : ℝ) ≤ (D : ℝ) := (by exact_mod_cast hRq_deg_le.trans (le_max_right 1 D_x))
    have hlog_polyNorm_nn : 0 ≤ Real.log ((polyNorm Rq : ℝ) + 2) := Real.log_nonneg (by have h0 : (0 : ℝ) ≤ (polyNorm Rq : ℝ) := Nat.cast_nonneg _; linarith)
    have hlogH_le : Real.log ((polyNorm Rq : ℝ) + 2) + (Rq.natDegree : ℝ) ≤ C_logH * Real.log (q : ℝ) := by
      have h1 : Real.log ((polyNorm Rq : ℝ) + 2) ≤ Real.log C_norm + (M : ℝ) * Real.log (q : ℝ) := (Real.log_le_log (by positivity) hRq_norm_le).trans_eq (by rw [Real.log_mul (by linarith) (by positivity), Real.log_pow])
      have hlnn : 0 ≤ Real.log C_norm := Real.log_nonneg (by linarith); dsimp [C_logH]; nlinarith
    have hinner_le : Real.log ((Rq.natDegree : ℝ) * Real.log ((polyNorm Rq : ℝ) + 2) + 100) ≤ C_inner * Real.log (q : ℝ) := by
      have hlogH_part : Real.log ((polyNorm Rq : ℝ) + 2) ≤ C_logH * Real.log (q : ℝ) := by have h0 : (0 : ℝ) ≤ (Rq.natDegree : ℝ) := Nat.cast_nonneg _; linarith
      have hprod_le : (Rq.natDegree : ℝ) * Real.log ((polyNorm Rq : ℝ) + 2) ≤ (D : ℝ) * (C_logH * Real.log (q : ℝ)) := by gcongr
      calc Real.log ((Rq.natDegree : ℝ) * Real.log ((polyNorm Rq : ℝ) + 2) + 100) ≤ (Rq.natDegree : ℝ) * Real.log ((polyNorm Rq : ℝ) + 2) + 100 - 1 := Real.log_le_sub_one_of_pos (by positivity)
        _ ≤ (D : ℝ) * (C_logH * Real.log (q : ℝ)) + 100 * Real.log (q : ℝ) := by linarith
        _ = C_inner * Real.log (q : ℝ) := by dsimp [C_inner]; ring
    have hlow_exp : Real.exp (-C_exp * (Real.log (q : ℝ)) ^ E_pow) ≤ ‖Polynomial.aeval (ξ : ℂ) Rq‖ := by
      refine hmeas.trans' (Real.exp_le_exp.mpr ?_)
      have hlogH_nn : 0 ≤ Real.log ((polyNorm Rq : ℝ) + 2) + (Rq.natDegree : ℝ) := add_nonneg hlog_polyNorm_nn (Nat.cast_nonneg _)
      have hinner_nn : 0 ≤ Real.log ((Rq.natDegree : ℝ) * Real.log ((polyNorm Rq : ℝ) + 2) + 100) := Real.log_nonneg (by linarith [mul_nonneg (Nat.cast_nonneg Rq.natDegree) hlog_polyNorm_nn])
      have hAB_le : (Real.log (q : ℝ)) ^ (A_H + B) ≤ (Real.log (q : ℝ)) ^ E_pow := pow_le_pow_right₀ hlogq_ge1 (le_max_right 1 (A_H + B))
      have h123 : Cξ * (Rq.natDegree : ℝ) ^ A_d * (Real.log ((polyNorm Rq : ℝ) + 2) + (Rq.natDegree : ℝ)) ^ A_H * (Real.log ((Rq.natDegree : ℝ) * Real.log ((polyNorm Rq : ℝ) + 2) + 100)) ^ B ≤ C_exp * (Real.log (q : ℝ)) ^ E_pow := by
        calc Cξ * (Rq.natDegree : ℝ) ^ A_d * (Real.log ((polyNorm Rq : ℝ) + 2) + (Rq.natDegree : ℝ)) ^ A_H * (Real.log ((Rq.natDegree : ℝ) * Real.log ((polyNorm Rq : ℝ) + 2) + 100)) ^ B
            ≤ Cξ * (D : ℝ) ^ A_d * (C_logH * Real.log (q : ℝ)) ^ A_H * (C_inner * Real.log (q : ℝ)) ^ B :=
              mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hd_le A_d) hCξ_pos.le) (pow_le_pow_left₀ hlogH_nn hlogH_le A_H) (pow_nonneg hlogH_nn _) (by positivity)) (pow_le_pow_left₀ hinner_nn hinner_le B) (pow_nonneg hinner_nn _) (by positivity)
          _ = C_exp * (Real.log (q : ℝ)) ^ (A_H + B) := by dsimp [C_exp]; rw [mul_pow, mul_pow, pow_add]; ring
          _ ≤ C_exp * (Real.log (q : ℝ)) ^ E_pow := by gcongr
      linarith
    linarith

private lemma hasPolyTranscendenceMeasureGenExp_of_exp {α : ℂ} {A B : ℕ} (h : HasPolyTranscendenceMeasureExp α A B) :
    HasPolyTranscendenceMeasureGenExp α A 1 B := by
  obtain ⟨C, hC_pos, hC⟩ := h; refine ⟨C, hC_pos, fun R hR_ne hR_deg => ?_⟩
  have h1 := hC R hR_ne hR_deg; dsimp only at h1 ⊢; rw [pow_one]; convert h1 using 2; ring

theorem algIndep_classical_constants_and_superLiouville {ξ lam : ℝ} (hξ : ξ ∈ ({Real.exp 1, Real.pi, Real.log 2, (2 : ℝ) ^ Real.sqrt 2} : Set ℝ)) (hlam : IsSuperLiouville lam) : AlgebraicIndependent ℚ ![ξ, lam] := by
  rcases hξ with rfl | rfl | rfl | rfl
  · exact algIndep_of_poly_measure_gen_and_superLiouville (by rw [Complex.ofReal_exp, Complex.ofReal_one]; exact hasPolyTranscendenceMeasureGenExp_of_exp PiTower.Round8CijsouwSharpEMeasure.cijsouw_e_transcendence_measure_exp) hlam
  · exact algIndep_of_poly_measure_gen_and_superLiouville (hasPolyTranscendenceMeasureGenExp_of_exp (PiTower.Round8EffectivePiAndLogTwoMeasures.effective_pi_transcendence_measure_exp 5 le_rfl)) hlam
  · exact algIndep_of_poly_measure_gen_and_superLiouville (hasPolyTranscendenceMeasureGenExp_of_exp (PiTower.Round8EffectivePiAndLogTwoMeasures.effective_log_two_transcendence_measure_exp 5 le_rfl)) hlam
  · exact algIndep_of_poly_measure_gen_and_superLiouville PiTower.Round8EffectiveTwoSqrt2MeasureAndTrdegThree.effective_two_pow_sqrt2_measure_exp hlam

end SuperLiouvilleAndAlgIndep

/-! ## Section 3: O3 Hypothesis-Necessity Control -/

section O3Controls

/-- O3 necessity control: `superLiouvilleConst` violates `HasPolyTranscendenceMeasureGenExp` for all `(A_d, A_H, B)`,
verified on linear polynomials `q * X - p` from `isSuperLiouville_const`. -/
theorem o3_not_hasPolyTranscendenceMeasureGenExp_superLiouvilleConst :
    ∀ (A_d A_H B : ℕ),
      ¬ PiTower.Round8EffectiveTwoSqrt2MeasureAndTrdegThree.HasPolyTranscendenceMeasureGenExp
        (superLiouvilleConst : ℂ) A_d A_H B := by
  intro A_d A_H B ⟨C, hC_pos, hC⟩
  let lam : ℝ := superLiouvilleConst
  let L_lam : ℕ := ⌈|lam|⌉₊ + 1
  have hL_ge : |lam| + 1 ≤ (L_lam : ℝ) := by
    have := Nat.le_ceil |lam|
    dsimp [L_lam]; push_cast; linarith
  have hL1 : 1 ≤ L_lam := by omega
  let C_norm : ℝ := (L_lam : ℝ) + 2
  have hC_norm_ge3 : 3 ≤ C_norm := by
    have : (1 : ℝ) ≤ (L_lam : ℝ) := by exact_mod_cast hL1
    dsimp [C_norm]; linarith
  let C_logH : ℝ := Real.log C_norm + 2
  have hC_logH_pos : 0 < C_logH := by
    have : 0 < Real.log C_norm := Real.log_pos (by linarith)
    dsimp [C_logH]; positivity
  let C_inner : ℝ := C_logH + 100
  have hC_inner_pos : 0 < C_inner := by dsimp [C_inner]; linarith
  let C_exp : ℝ := C * C_logH ^ A_H * C_inner ^ B
  have hC_exp_pos : 0 < C_exp := by positivity
  let E_pow : ℕ := max 1 (A_H + B)
  let K : ℕ := E_pow + 1
  let T_thresh : ℝ := C_exp + 2
  let B₀ : ℕ := max 3 (⌈Real.exp T_thresh⌉₊ + 1)
  obtain ⟨p, q, hqB0, _, _, hdiff_le⟩ := isSuperLiouville_const K B₀
  have hq3 : 3 ≤ q := le_trans (le_max_left _ _) hqB0
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hlogq_ge1 : 1 ≤ Real.log (q : ℝ) := by
    have h3q : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlogq_gt_T : T_thresh < Real.log (q : ℝ) := by
    have h1 : (⌈Real.exp T_thresh⌉₊ : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hqB0
    have hq_exp : Real.exp T_thresh < (q : ℝ) := by linarith [Nat.le_ceil (Real.exp T_thresh)]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos T_thresh) hq_exp
  have hdiff_lt_1 : |lam - (p : ℝ) / (q : ℝ)| ≤ 1 :=
    hdiff_le.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (pow_nonneg (by linarith) K)))
  have hp_bd : |(p : ℝ)| ≤ (L_lam : ℝ) * (q : ℝ) := by
    have hpq : |(p : ℝ) / (q : ℝ)| ≤ (L_lam : ℝ) := by
      have heq : (p : ℝ) / (q : ℝ) = lam - (lam - (p : ℝ) / (q : ℝ)) := by ring
      calc |(p : ℝ) / (q : ℝ)| = |lam - (lam - (p : ℝ) / (q : ℝ))| := by conv_lhs => rw [heq]
        _ ≤ |lam| + |lam - (p : ℝ) / (q : ℝ)| := abs_sub _ _
        _ ≤ (L_lam : ℝ) := by linarith
    rwa [abs_div, abs_of_pos hq_pos, div_le_iff₀ hq_pos] at hpq
  let R : Polynomial ℤ := Polynomial.C (q : ℤ) * Polynomial.X - Polynomial.C p
  have hR_coeff1 : R.coeff 1 = (q : ℤ) := by
    dsimp [R]
    simp only [Polynomial.coeff_C_mul_X, ↓reduceIte,
      Polynomial.coeff_C_of_ne_zero (by decide : (1 : ℕ) ≠ 0), sub_zero]
  have hR_ne : R ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : Polynomial ℤ => f.coeff 1) h0
    rw [hR_coeff1, Polynomial.coeff_zero] at hc
    omega
  have hR_deg_eq : R.natDegree = 1 := by
    have hle : R.natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
      exact (Polynomial.natDegree_mul_le).trans (by simp)
    have hge : 1 ≤ R.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hR_coeff1]; omega)
    omega
  have hR_deg : 1 ≤ R.natDegree := by omega
  have hR_norm : (polyNorm R : ℝ) + 2 ≤ C_norm * (q : ℝ) := by
    have hpN : polyNorm R ≤ L_lam * q := by
      refine polyNorm_le_iff.mpr fun i => ?_
      rcases i with _ | _ | k
      · have hc0 : R.coeff 0 = -p := by simp [R]
        rw [hc0, Int.natAbs_neg]
        have hp_nat : (p.natAbs : ℝ) ≤ ((L_lam * q : ℕ) : ℝ) := by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; push_cast; exact hp_bd
        exact_mod_cast hp_nat
      · rw [hR_coeff1, Int.natAbs_natCast]
        exact Nat.le_mul_of_pos_left q hL1
      · have hck : R.coeff (k + 2) = 0 := by
          dsimp [R]
          simp only [Polynomial.coeff_C_mul_X,
            Polynomial.coeff_C_of_ne_zero (by omega : k + 2 ≠ 0), sub_zero]
          split_ifs <;> omega
        rw [hck, Int.natAbs_zero]; exact Nat.zero_le _
    have hpnR : (polyNorm R : ℝ) ≤ (L_lam : ℝ) * (q : ℝ) := by exact_mod_cast hpN
    dsimp [C_norm]; nlinarith
  have hmeas := hC R hR_ne hR_deg
  dsimp only at hmeas
  rw [hR_deg_eq] at hmeas
  have hlog_poly_nn : 0 ≤ Real.log ((polyNorm R : ℝ) + 2) :=
    Real.log_nonneg (by have h0 : (0 : ℝ) ≤ (polyNorm R : ℝ) := Nat.cast_nonneg _; linarith)
  have hlogH_le : Real.log ((polyNorm R : ℝ) + 2) + 1 ≤ C_logH * Real.log (q : ℝ) := by
    have h1 : Real.log ((polyNorm R : ℝ) + 2) ≤ Real.log C_norm + Real.log (q : ℝ) :=
      (Real.log_le_log (by positivity) hR_norm).trans_eq (Real.log_mul (by linarith) hq_pos.ne')
    have hlnn : 0 ≤ Real.log C_norm := Real.log_nonneg (by linarith)
    dsimp [C_logH]; nlinarith
  have hinner_le : Real.log (1 * Real.log ((polyNorm R : ℝ) + 2) + 100) ≤ C_inner * Real.log (q : ℝ) := by
    have hlogH_part : Real.log ((polyNorm R : ℝ) + 2) ≤ C_logH * Real.log (q : ℝ) := by linarith
    calc Real.log (1 * Real.log ((polyNorm R : ℝ) + 2) + 100)
        ≤ 1 * Real.log ((polyNorm R : ℝ) + 2) + 100 - 1 := Real.log_le_sub_one_of_pos (by linarith)
      _ ≤ C_logH * Real.log (q : ℝ) + 100 * Real.log (q : ℝ) := by linarith
      _ = C_inner * Real.log (q : ℝ) := by dsimp [C_inner]; ring
  have hlow_exp : Real.exp (-C_exp * (Real.log (q : ℝ)) ^ E_pow) ≤ ‖Polynomial.aeval (lam : ℂ) R‖ := by
    refine hmeas.trans' (Real.exp_le_exp.mpr ?_)
    have hlogH_nn : 0 ≤ Real.log ((polyNorm R : ℝ) + 2) + 1 := add_nonneg hlog_poly_nn zero_le_one
    have hinner_nn : 0 ≤ Real.log (1 * Real.log ((polyNorm R : ℝ) + 2) + 100) :=
      Real.log_nonneg (by linarith)
    have hAB_le : (Real.log (q : ℝ)) ^ (A_H + B) ≤ (Real.log (q : ℝ)) ^ E_pow :=
      pow_le_pow_right₀ hlogq_ge1 (le_max_right 1 (A_H + B))
    have h123 : C * (1 : ℝ) ^ A_d * (Real.log ((polyNorm R : ℝ) + 2) + 1) ^ A_H *
          (Real.log (1 * Real.log ((polyNorm R : ℝ) + 2) + 100)) ^ B ≤
        C_exp * (Real.log (q : ℝ)) ^ E_pow := by
      calc C * (1 : ℝ) ^ A_d * (Real.log ((polyNorm R : ℝ) + 2) + 1) ^ A_H *
              (Real.log (1 * Real.log ((polyNorm R : ℝ) + 2) + 100)) ^ B
          ≤ C * (C_logH * Real.log (q : ℝ)) ^ A_H * (C_inner * Real.log (q : ℝ)) ^ B := by
            rw [one_pow, mul_one]
            exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogH_nn hlogH_le A_H) hC_pos.le)
              (pow_le_pow_left₀ hinner_nn hinner_le B) (pow_nonneg hinner_nn _) (by positivity)
        _ = C_exp * (Real.log (q : ℝ)) ^ (A_H + B) := by
            dsimp [C_exp]; rw [mul_pow, mul_pow, pow_add]; ring
        _ ≤ C_exp * (Real.log (q : ℝ)) ^ E_pow := by gcongr
    push_cast at h123 ⊢; linarith
  have hup_exp : ‖Polynomial.aeval (lam : ℂ) R‖ ≤ Real.exp (Real.log (q : ℝ) - (Real.log (q : ℝ)) ^ K) := by
    have haeval : Polynomial.aeval (lam : ℂ) R = (((q : ℝ) * lam - (p : ℝ) : ℝ) : ℂ) := by
      dsimp [R]; simp [eq_intCast]
    rw [haeval, Complex.norm_real, Real.norm_eq_abs]
    have heq : |(q : ℝ) * lam - (p : ℝ)| = (q : ℝ) * |lam - (p : ℝ) / (q : ℝ)| := by
      rw [show (q : ℝ) * lam - (p : ℝ) = (q : ℝ) * (lam - (p : ℝ) / (q : ℝ)) by field_simp [hq_pos.ne'],
        abs_mul, abs_of_pos hq_pos]
    rw [heq]
    nth_rw 1 [show (q : ℝ) = Real.exp (Real.log (q : ℝ)) from (Real.exp_log hq_pos).symm]
    calc Real.exp (Real.log (q : ℝ)) * |lam - (p : ℝ) / (q : ℝ)|
        ≤ Real.exp (Real.log (q : ℝ)) * Real.exp (-(Real.log (q : ℝ)) ^ K) := by gcongr
      _ = Real.exp (Real.log (q : ℝ) - (Real.log (q : ℝ)) ^ K) := by rw [← Real.exp_add, sub_eq_add_neg]
  have hpow_gt : C_exp * (Real.log (q : ℝ)) ^ E_pow + Real.log (q : ℝ) < (Real.log (q : ℝ)) ^ K := by
    have hpow_ge : Real.log (q : ℝ) ≤ (Real.log (q : ℝ)) ^ E_pow :=
      le_self_pow₀ hlogq_ge1 (Nat.ne_of_gt (lt_of_lt_of_le (by omega : 0 < 1) (le_max_left 1 _)))
    have hmul_lt := mul_lt_mul_of_pos_right
      (by dsimp [T_thresh] at hlogq_gt_T; linarith : C_exp + 1 < Real.log (q : ℝ))
      (by positivity : 0 < (Real.log (q : ℝ)) ^ E_pow)
    rw [show Real.log (q : ℝ) * (Real.log (q : ℝ)) ^ E_pow = (Real.log (q : ℝ)) ^ K by dsimp [K]; rw [pow_succ']] at hmul_lt
    nlinarith
  have hlt_exp : Real.exp (Real.log (q : ℝ) - (Real.log (q : ℝ)) ^ K) < Real.exp (-C_exp * (Real.log (q : ℝ)) ^ E_pow) := by
    rw [Real.exp_lt_exp]; linarith
  linarith

end O3Controls

end

end PiTower.Staging.W14B2bSuperLiouvilleIndependence
