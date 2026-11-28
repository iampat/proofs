import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Data.Nat.Prime.Basic
import PiTower.Verified.Defs
import PiTower.Verified.ConsecutiveExclusion
import PiTower.Verified.SchanuelImpliesTet4
import PiTower.Verified.LogTranscendence

/-!
# Rung 4 Conditional Reductions, Unconditional Consequences, & Decoy Separation
(`PiTower.Verified.ConditionalReductions`)

Machine-verified Rung 4 discoveries and structural reductions:
1. Foundational logarithmic counter-assumption equivalence (`tet4_pi_eq_int_iff_log`),
   elementary lower bounds (`3 < N`, `3 ^ (3 ^ 27) < tetration Real.pi 4`), and
   IVT existence of real `n`-th super-roots (`exists_super_root_tetration`).
2. Restricted / pointwise Tower-Schanuel reductions strictly weaker than universal
   `SchanuelConjecture`: `TowerSchanuelUpTo4`, `SchanuelAtPiTower`, and the single-step
   lift from `AlgebraicIndependent ℚ ![Real.pi, tetration Real.pi 2, tetration Real.pi 3]`
   plus the single `n = 5` Schanuel inequality.
3. Unconditional consequences of `tetration Real.pi 4 = N` (`N : ℤ`):
   `Irrational (tetration Real.pi 3)` and `Transcendental ℚ (tetration Real.pi 3 * Real.log Real.pi)`.
4. Formal fake-`π` decoy separation theorems (`exists_irrational_tet2_eq_two` unconditionally,
   plus `GelfondSchneiderProp → ∃ T, 1 < T ∧ Transcendental ℚ T ∧ tetration T 2 = 2`).
5. Diophantine and linear-form-in-logarithms exclusion bridges
   (`diophantine_squeeze_not_int`, `linear_form_logs_excludes_tet4_int`).
-/

namespace PiTower

open scoped Cardinal

/-! ## Section 1: Logarithmic Equivalence & Super-Root Existence -/

/-- Logarithmic equivalence for `tetration x (n + 1) = y` when `x > 0` and `y > 0`. -/
theorem tetration_succ_eq_iff_mul_log_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (n : ℕ) :
    tetration x (n + 1) = y ↔ tetration x n * Real.log x = Real.log y := by
  rw [tetration_exp_log hx n]
  constructor
  · intro h
    rw [← h, Real.log_exp]
  · intro h
    rw [h, Real.exp_log hy]

/-- Counter-assumption logarithmic equivalence for `tetration Real.pi 4 = N` (`N ≥ 1`). -/
theorem tet4_pi_eq_int_iff_log (N : ℤ) (hN : 1 ≤ N) :
    tetration Real.pi 4 = (N : ℝ) ↔
      tetration Real.pi 3 * Real.log Real.pi = Real.log (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show (0 : ℤ) < N by omega)
  exact tetration_succ_eq_iff_mul_log_eq Real.pi_pos hN_pos 3

/-- Any hypothetical integer equal to `tetration Real.pi 4` satisfies `3 < N`. -/
theorem tet4_pi_eq_int_gt_three (N : ℤ) (h : tetration Real.pi 4 = (N : ℝ)) : (3 : ℤ) < N := by
  have hgt : (3 : ℝ) < (N : ℝ) := by
    rw [← h]
    exact tetration_pi_gt_three (by decide)
  exact_mod_cast hgt

/-- Continuity of `x ↦ tetration x n` on `[1, ∞)` (in fact `(0, ∞)`). -/
theorem continuousOn_tetration_Ici_one :
    ∀ n : ℕ, ContinuousOn (fun x : ℝ => tetration x n) (Set.Ici 1)
  | 0 => continuousOn_const
  | n + 1 => by
    have hrec := continuousOn_tetration_Ici_one n
    refine ContinuousOn.rpow continuousOn_id hrec ?_
    intro x hx
    left
    have : (1 : ℝ) ≤ x := hx
    linarith

/-- For `x ≥ 1` and `n ≥ 1`, `x ≤ tetration x n`. -/
theorem self_le_tetration {x : ℝ} (hx : 1 ≤ x) : ∀ {n : ℕ}, 1 ≤ n → x ≤ tetration x n
  | 0, hn => absurd hn (by decide)
  | 1, _ => by simp
  | n + 2, _ => by
    have ih : x ≤ tetration x (n + 1) := self_le_tetration hx (Nat.succ_pos n)
    have h1 : (1 : ℝ) ≤ tetration x (n + 1) := hx.trans ih
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ (tetration x (n + 1)) := Real.rpow_le_rpow_of_exponent_le hx h1
      _ = tetration x (n + 2) := rfl

/-- Super-root existence theorem: for every `n ≥ 1` and real `y ≥ 1`, there exists
a real `n`-th super-root `x ≥ 1` with `tetration x n = y`. In particular, for every
integer `N ≥ 1`, there exists a real fourth super-root `t_N` solving `tetration t_N 4 = N`. -/
theorem exists_super_root_tetration {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hy : 1 ≤ y) :
    ∃ x : ℝ, 1 ≤ x ∧ tetration x n = y := by
  have hcont : ContinuousOn (fun x : ℝ => tetration x n) (Set.Icc 1 y) :=
    (continuousOn_tetration_Ici_one n).mono Set.Icc_subset_Ici_self
  have h1 : tetration (1 : ℝ) n = 1 := by
    induction n with
    | zero => rfl
    | succ m _ => simp [tetration_succ]
  have hy_le : y ≤ tetration y n := self_le_tetration hy hn
  have hmem : y ∈ Set.Icc (tetration (1 : ℝ) n) (tetration y n) := by
    rw [h1]
    exact ⟨hy, hy_le⟩
  obtain ⟨x, hx_Icc, hxeq⟩ := intermediate_value_Icc hy hcont hmem
  exact ⟨x, hx_Icc.1, hxeq⟩

/-! ## Section 2: Restricted / Pointwise Tower-Schanuel Reductions -/

/-- Alias for `piSchanuelExponents` highlighting the concrete `π`-tower exponent tuple. -/
noncomputable abbrev piTowerExponents (k : ℕ) : Fin (k + 1) → ℂ := piSchanuelExponents k

/-- Pointwise Schanuel inequality restricted solely to the single concrete exponent tuple
`piTowerExponents k` of length `k + 1`. -/
def SchanuelAtPiTower (k : ℕ) : Prop :=
  LinearIndependent ℚ (piTowerExponents k) →
  ((k + 1 : ℕ) : Cardinal) ≤
    Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        (Set.range (piTowerExponents k) ∪ Set.range (Complex.exp ∘ piTowerExponents k)))

/-- Restricted Tower-Schanuel hypothesis: requires the Schanuel transcendence-degree bound
only on the four concrete tuples `piTowerExponents k` for `1 ≤ k ≤ 4`
(strictly weaker than universal `SchanuelConjecture`). -/
def TowerSchanuelUpTo4 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 4 → SchanuelAtPiTower k

/-- Universal `SchanuelConjecture` implies the restricted 4-tuple hypothesis `TowerSchanuelUpTo4`. -/
theorem schanuel_implies_towerSchanuelUpTo4 (hS : SchanuelConjecture) : TowerSchanuelUpTo4 :=
  fun k _ _ hlin => hS (k + 1) (piSchanuelExponents k) hlin

/-- Helper: algebraic independence of `![tetration π 1, ..., tetration π k]` over `ℚ`
(in `ℝ`) implies `ℚ`-linear independence of `piTowerExponents (k + 1)` (in `ℂ`). -/
private theorem linearIndependent_piTowerExponents_of_algIndep_tet {k : ℕ}
    (hind : AlgebraicIndependent ℚ (fun j : Fin k => tetration Real.pi (j.1 + 1))) :
    LinearIndependent ℚ (piTowerExponents (k + 1)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : (g 0 : ℂ) * (Complex.I * (Real.pi : ℂ)) +
      (∑ j : Fin (k + 1), (g j.succ : ℂ) * ((tetration Real.pi j.1 : ℝ) : ℂ)) *
        ((Real.log Real.pi : ℝ) : ℂ) = 0 := by
    rw [Fin.sum_univ_succ] at hg
    simp only [piTowerExponents, piSchanuelExponents_zero, piSchanuelExponents_succ,
      Rat.smul_def] at hg
    rw [Finset.sum_mul]
    simpa [mul_assoc] using hg
  have hreal_sum_im :
      ((∑ j : Fin (k + 1), (g j.succ : ℂ) * ((tetration Real.pi j.1 : ℝ) : ℂ)) *
        ((Real.log Real.pi : ℝ) : ℂ)).im = 0 := by
    have hcast : (∑ j : Fin (k + 1), (g j.succ : ℂ) * ((tetration Real.pi j.1 : ℝ) : ℂ)) *
        ((Real.log Real.pi : ℝ) : ℂ) =
        (((∑ j : Fin (k + 1), (g j.succ : ℝ) * tetration Real.pi j.1) *
          Real.log Real.pi : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.ofReal_im]
  have him := congrArg Complex.im hsum
  rw [Complex.add_im, hreal_sum_im, add_zero, Complex.zero_im] at him
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.ratCast_re, Complex.ratCast_im, zero_mul, add_zero, mul_zero, one_mul] at him
  have hg0 : g 0 = 0 := by
    have h1 : (g 0 : ℝ) = 0 := (mul_eq_zero.mp (by linarith)).resolve_right Real.pi_ne_zero
    exact_mod_cast h1
  rw [hg0, Rat.cast_zero, zero_mul, zero_add] at hsum
  have hlin_C : ∑ j : Fin (k + 1), (g j.succ : ℂ) * ((tetration Real.pi j.1 : ℝ) : ℂ) = 0 :=
    (mul_eq_zero.mp hsum).resolve_right (Complex.ofReal_ne_zero.mpr log_pi_ne_zero)
  have hlin_R : ∑ j : Fin (k + 1), (g j.succ : ℝ) * tetration Real.pi j.1 = 0 := by
    have hcast : ((∑ j : Fin (k + 1), (g j.succ : ℝ) * tetration Real.pi j.1 : ℝ) : ℂ) = 0 := by
      push_cast
      exact hlin_C
    exact Complex.ofReal_eq_zero.mp hcast
  rw [Fin.sum_univ_succ] at hlin_R
  simp only [Fin.val_zero, tetration_zero, mul_one, Fin.val_succ] at hlin_R
  let P : MvPolynomial (Fin k) ℚ :=
    MvPolynomial.C (g (Fin.succ 0)) +
      ∑ m : Fin k, MvPolynomial.C (g m.succ.succ) * MvPolynomial.X m
  have hP_eval : MvPolynomial.aeval (fun j : Fin k => tetration Real.pi (j.1 + 1)) P = 0 := by
    simp only [P, map_add, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    simpa [eq_ratCast] using hlin_R
  have hP_zero : P = 0 := (algebraicIndependent_iff.mp hind) P hP_eval
  intro i
  refine Fin.cases hg0 ?_ i
  intro j
  refine Fin.cases ?_ ?_ j
  · have hc0 := congrArg (fun p : MvPolynomial (Fin k) ℚ => p.coeff 0) hP_zero
    simp only [P, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_C, ↓reduceIte, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc0
    have hsum0 : ∑ m : Fin k, (MvPolynomial.C (g m.succ.succ) * MvPolynomial.X m).coeff 0 = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    rw [hsum0, add_zero] at hc0
    exact hc0
  · intro m
    have hcm := congrArg
      (fun p : MvPolynomial (Fin k) ℚ => p.coeff (Finsupp.single m 1)) hP_zero
    simp only [P, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_C, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcm
    have hne0 : (0 : Fin k →₀ ℕ) ≠ Finsupp.single m 1 := by
      intro heq
      have := congrArg (fun f : Fin k →₀ ℕ => f m) heq
      simp at this
    rw [ite_eq_right hne0, zero_add] at hcm
    rw [Finset.sum_eq_single m] at hcm
    · simpa [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X] using hcm
    · intro r _ hrm
      have hne : Finsupp.single r (1 : ℕ) ≠ Finsupp.single m 1 := by
        intro heq
        have h1 := congrArg (fun f : Fin k →₀ ℕ => f r) heq
        simp [hrm] at h1
      simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, hne]
    · intro hnot
      exact absurd (Finset.mem_univ m) hnot

/-- Helper: lift `SchanuelAtPiTower k` + `LinearIndependent ℚ (piTowerExponents k)`
to `AlgebraicIndependent ℚ (piTowerFamily k)` for any `k ≥ 1`. -/
private theorem algIndep_piTowerFamily_of_schanuelAt {k : ℕ} (hk : 1 ≤ k)
    (hSk : SchanuelAtPiTower k) (hlin : LinearIndependent ℚ (piTowerExponents k)) :
    AlgebraicIndependent ℚ (piTowerFamily k) := by
  have htr := hSk hlin
  have hmono : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        (Set.range (piSchanuelExponents k) ∪ Set.range (Complex.exp ∘ piSchanuelExponents k))) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (insert Complex.I (Set.range (piTowerFamily k)))) :=
    trdeg_le_of_injective
      (IntermediateField.inclusion (schanuelField_le_adjoin_I_piTowerFamily k hk))
      (IntermediateField.inclusion_injective _)
  have hle : ((k + 1 : ℕ) : Cardinal) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range (piTowerFamily k))) :=
    htr.trans (hmono.trans (trdeg_adjoin_insert_I_le _))
  exact algIndep_of_card_le_trdeg_adjoin (piTowerFamily k) hle

/-- Helper: extract real algebraic independence of `j ↦ tetration Real.pi (j + 1)`
from complex algebraic independence of `piTowerFamily k`. -/
private theorem algIndep_real_tet_of_piTowerFamily {k : ℕ}
    (hind : AlgebraicIndependent ℚ (piTowerFamily k)) :
    AlgebraicIndependent ℚ (fun j : Fin k => tetration Real.pi (j.1 + 1)) := by
  have hsub : AlgebraicIndependent ℚ (piTowerFamily k ∘ Fin.succ) :=
    hind.comp Fin.succ (Fin.succ_injective k)
  rw [algebraicIndependent_iff] at hsub ⊢
  intro P hP_eval
  apply hsub P
  have hcomp : ∀ Q : MvPolynomial (Fin k) ℚ,
      MvPolynomial.aeval (piTowerFamily k ∘ Fin.succ) Q =
      ((MvPolynomial.aeval (fun j : Fin k => tetration Real.pi (j.1 + 1)) Q : ℝ) : ℂ) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, MvPolynomial.aeval_X, Function.comp_apply, Complex.ofReal_mul, hp]
      rfl
  rw [hcomp P, hP_eval, Complex.ofReal_zero]

/-- Restricted Tower-Schanuel (`TowerSchanuelUpTo4`) implies algebraic independence of
`piTowerFamily k` for all `1 ≤ k ≤ 4`. -/
theorem towerSchanuelUpTo4_implies_algIndep_piTowerFamily (hT : TowerSchanuelUpTo4) :
    ∀ k : ℕ, 1 ≤ k → k ≤ 4 → AlgebraicIndependent ℚ (piTowerFamily k)
  | 0, hk, _ => absurd hk (by decide)
  | 1, _, _ => by
    have hlin : LinearIndependent ℚ (piTowerExponents 1) := by
      have hind0 : AlgebraicIndependent ℚ (fun j : Fin 0 => tetration Real.pi (j.1 + 1)) := by
        rw [algebraicIndependent_iff]
        intro P hP
        have hP' : P = MvPolynomial.C (P.coeff 0) := by
          ext d
          have hd0 : d = 0 := by ext i; exact Fin.elim0 i
          subst hd0
          simp [MvPolynomial.coeff_C]
        rw [hP'] at hP ⊢
        simp only [MvPolynomial.aeval_C, eq_ratCast, Rat.cast_eq_zero] at hP
        simp [hP]
      exact linearIndependent_piTowerExponents_of_algIndep_tet hind0
    exact algIndep_piTowerFamily_of_schanuelAt le_rfl (hT 1 le_rfl (by decide)) hlin
  | k + 2, _, hk4 => by
    have ih := towerSchanuelUpTo4_implies_algIndep_piTowerFamily hT (k + 1) (Nat.succ_pos k) (by omega)
    have hind_real := algIndep_real_tet_of_piTowerFamily ih
    have hlin := linearIndependent_piTowerExponents_of_algIndep_tet hind_real
    exact algIndep_piTowerFamily_of_schanuelAt (by omega) (hT (k + 2) (by omega) hk4) hlin

/-- Restricted Tower-Schanuel (`TowerSchanuelUpTo4`, strictly weaker than `SchanuelConjecture`)
implies `tetration Real.pi 4` is transcendental over `ℚ`. -/
theorem towerSchanuelUpTo4_implies_transcendental_tet4 (hT : TowerSchanuelUpTo4) :
    Transcendental ℚ (tetration Real.pi 4) := by
  have hind := towerSchanuelUpTo4_implies_algIndep_piTowerFamily hT 4 (by decide) le_rfl
  have hind_real := algIndep_real_tet_of_piTowerFamily hind
  exact hind_real.transcendental ⟨3, by decide⟩

/-- Restricted Tower-Schanuel (`TowerSchanuelUpTo4`) implies `tetration Real.pi 4` is not an integer. -/
theorem towerSchanuelUpTo4_implies_not_int_tet4 (hT : TowerSchanuelUpTo4) :
    ¬ ∃ N : ℤ, tetration Real.pi 4 = (N : ℝ) := by
  rintro ⟨N, hN⟩
  apply towerSchanuelUpTo4_implies_transcendental_tet4 hT
  rw [hN]
  simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (N : ℚ))

/-- Single-Step Lift Reduction (1): assuming ONLY `AlgebraicIndependent ℚ ![Real.pi, tetration Real.pi 2, tetration Real.pi 3]`
and the single `n = 5` Schanuel inequality `SchanuelAtPiTower 4` implies `Transcendental ℚ (tetration Real.pi 4)`. -/
theorem algIndep_tet3_and_step5_implies_transcendental_tet4
    (hind3 : AlgebraicIndependent ℚ ![Real.pi, tetration Real.pi 2, tetration Real.pi 3])
    (hS4 : SchanuelAtPiTower 4) :
    Transcendental ℚ (tetration Real.pi 4) := by
  have hind3' : AlgebraicIndependent ℚ (fun j : Fin 3 => tetration Real.pi (j.1 + 1)) := by
    have hfun : (fun j : Fin 3 => tetration Real.pi (j.1 + 1)) =
        ![Real.pi, tetration Real.pi 2, tetration Real.pi 3] := by
      funext j
      fin_cases j <;> simp
    rwa [hfun]
  have hlin : LinearIndependent ℚ (piTowerExponents 4) :=
    linearIndependent_piTowerExponents_of_algIndep_tet hind3'
  have hind4 : AlgebraicIndependent ℚ (piTowerFamily 4) :=
    algIndep_piTowerFamily_of_schanuelAt (by decide) hS4 hlin
  exact (algIndep_real_tet_of_piTowerFamily hind4).transcendental ⟨3, by decide⟩

/-- Single-Step Lift Reduction (2): assuming ONLY `AlgebraicIndependent ℚ ![Real.pi, tetration Real.pi 2, tetration Real.pi 3]`
and `SchanuelAtPiTower 4` implies `tetration Real.pi 4` is not an integer. -/
theorem algIndep_tet3_and_step5_implies_not_int_tet4
    (hind3 : AlgebraicIndependent ℚ ![Real.pi, tetration Real.pi 2, tetration Real.pi 3])
    (hS4 : SchanuelAtPiTower 4) :
    ¬ ∃ N : ℤ, tetration Real.pi 4 = (N : ℝ) := by
  rintro ⟨N, hN⟩
  apply algIndep_tet3_and_step5_implies_transcendental_tet4 hind3 hS4
  rw [hN]
  simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (N : ℚ))

/-! ## Section 3: Unconditional Consequences of `tetration Real.pi 4 = N` -/

/-- Unconditional consequence (1): if `tetration Real.pi 4` were an integer,
then `tetration Real.pi 3` must be irrational. -/
theorem tet4_int_implies_irrational_tet3 :
    (∃ N : ℤ, tetration Real.pi 4 = (N : ℝ)) → Irrational (tetration Real.pi 3) := by
  rintro ⟨N, hN⟩ ⟨q, hq⟩
  have halg : IsAlgebraic ℚ (tetration Real.pi 4) := by
    rw [hN]
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (N : ℚ))
  exact consecutive_tetration_pi_not_rat_and_algebraic 3 ⟨⟨q, hq.symm⟩, halg⟩

/-- Unconditional consequence (2): if `tetration Real.pi 4 = N` for an integer `N`,
then `tetration Real.pi 3 * Real.log Real.pi` is transcendental over `ℚ`
(via the unconditional Lindemann transcendence of `Real.log N` for `N ≥ 2`). -/
theorem tet4_int_implies_transcendental_tet3_mul_log_pi :
    ∀ N : ℤ, tetration Real.pi 4 = (N : ℝ) →
      Transcendental ℚ (tetration Real.pi 3 * Real.log Real.pi) := by
  intro N hN
  have hgt3 : (3 : ℤ) < N := tet4_pi_eq_int_gt_three N hN
  have hlog : tetration Real.pi 3 * Real.log Real.pi = Real.log (N : ℝ) :=
    (tet4_pi_eq_int_iff_log N (by omega)).mp hN
  rw [hlog]
  exact transcendental_log_int (by omega)

/-- Unconditional height bound for the third tetration of `π`: `3 ^ 27 < tetration Real.pi 3`. -/
theorem three_pow_27_lt_tet3_pi : (((3 : ℕ) ^ 27 : ℕ) : ℝ) < tetration Real.pi 3 := by
  have h27 : (27 : ℝ) < tetration Real.pi 2 := by
    calc (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) := by norm_num
      _ = (3 : ℝ) ^ (3 : ℝ) := (Real.rpow_natCast 3 3).symm
      _ < Real.pi ^ (3 : ℝ) := Real.rpow_lt_rpow (by norm_num) Real.pi_gt_three (by norm_num)
      _ < Real.pi ^ Real.pi := Real.rpow_lt_rpow_of_exponent_lt one_lt_pi Real.pi_gt_three
      _ = tetration Real.pi 2 := (tetration_two Real.pi).symm
  calc (((3 : ℕ) ^ 27 : ℕ) : ℝ) = (3 : ℝ) ^ (27 : ℕ) := by rw [Nat.cast_pow, Nat.cast_ofNat]
    _ = (3 : ℝ) ^ (27 : ℝ) := (Real.rpow_natCast 3 27).symm
    _ < Real.pi ^ (27 : ℝ) := Real.rpow_lt_rpow (by norm_num) Real.pi_gt_three (by norm_num)
    _ < Real.pi ^ (tetration Real.pi 2) := Real.rpow_lt_rpow_of_exponent_lt one_lt_pi h27
    _ = tetration Real.pi 3 := rfl

/-- Unconditional tower height lower bound: `3 ^ (3 ^ 27) < tetration Real.pi 4`. -/
theorem three_pow_three_pow_27_lt_tet4_pi :
    (3 : ℝ) ^ ((3 : ℕ) ^ 27) < tetration Real.pi 4 := by
  have hexp_pos : (0 : ℝ) < (((3 : ℕ) ^ 27 : ℕ) : ℝ) := by positivity
  calc (3 : ℝ) ^ ((3 : ℕ) ^ 27) = (3 : ℝ) ^ (((3 : ℕ) ^ 27 : ℕ) : ℝ) :=
        (Real.rpow_natCast 3 ((3 : ℕ) ^ 27)).symm
    _ < Real.pi ^ (((3 : ℕ) ^ 27 : ℕ) : ℝ) :=
        Real.rpow_lt_rpow (by norm_num) Real.pi_gt_three hexp_pos
    _ < Real.pi ^ (tetration Real.pi 3) :=
        Real.rpow_lt_rpow_of_exponent_lt one_lt_pi three_pow_27_lt_tet3_pi
    _ = tetration Real.pi 4 := rfl

private theorem int_three_pow_lt_of_tet4_eq (e : ℕ) (he : (e : ℝ) < tetration Real.pi 3)
    (he0 : 0 < e) (N : ℤ) (hN : tetration Real.pi 4 = (N : ℝ)) :
    (3 : ℤ) ^ e < N := by
  have h1 : (3 : ℝ) ^ e < (N : ℝ) := by
    rw [← hN]
    calc (3 : ℝ) ^ e = (3 : ℝ) ^ (e : ℝ) := (Real.rpow_natCast 3 e).symm
      _ < Real.pi ^ (e : ℝ) := Real.rpow_lt_rpow (by norm_num) Real.pi_gt_three (Nat.cast_pos.mpr he0)
      _ < Real.pi ^ (tetration Real.pi 3) := Real.rpow_lt_rpow_of_exponent_lt one_lt_pi he
      _ = tetration Real.pi 4 := rfl
  have h2 : (((3 : ℤ) ^ e : ℤ) : ℝ) < (N : ℝ) := by
    rw [Int.cast_pow, Int.cast_ofNat]
    exact h1
  exact Int.cast_lt.mp h2

/-- Any hypothetical integer equal to `tetration Real.pi 4` satisfies `3 ^ (3 ^ 27) < N`. -/
theorem tet4_pi_eq_int_gt_three_pow_three_pow_27 (N : ℤ)
    (h : tetration Real.pi 4 = (N : ℝ)) : (3 : ℤ) ^ ((3 : ℕ) ^ 27) < N :=
  int_three_pow_lt_of_tet4_eq ((3 : ℕ) ^ 27) three_pow_27_lt_tet3_pi (by positivity) N h

/-! ## Section 4: Formal Fake-`π` Decoy Separation Theorems -/

/-- Unconditional fake-`π` decoy theorem: there exists an irrational real number `T > 1`
satisfying `tetration T 2 = T ^ T = 2`. -/
theorem exists_irrational_tet2_eq_two :
    ∃ T : ℝ, 1 < T ∧ Irrational T ∧ tetration T 2 = 2 := by
  obtain ⟨T, hT1_le, hT_eq⟩ := exists_super_root_tetration (n := 2) (by decide) (y := 2) (by norm_num)
  have hT_gt1 : 1 < T := by
    rcases eq_or_lt_of_le hT1_le with rfl | hlt
    · simp at hT_eq
    · exact hlt
  have hT_lt2 : T < 2 := by
    by_contra hge
    push Not at hge
    have h4 : (4 : ℝ) ≤ T ^ T := by
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ T := Real.rpow_le_rpow_of_exponent_le (by norm_num) hge
        _ ≤ T ^ T := Real.rpow_le_rpow (by norm_num) hge (by linarith)
    rw [tetration_two] at hT_eq
    linarith
  have hT_irr : Irrational T := by
    rintro ⟨q, hq⟩
    have hq_gt1 : (1 : ℝ) < (q : ℝ) := by rwa [hq]
    have hq_lt2 : (q : ℝ) < 2 := by rwa [hq]
    have hq_pos : (0 : ℚ) < q := by exact_mod_cast (zero_lt_one.trans hq_gt1)
    have hnum_pos : (0 : ℤ) < q.num := Rat.num_pos.mpr hq_pos
    let p : ℕ := q.num.toNat
    let d : ℕ := q.den
    have hd_pos : 0 < d := q.pos
    have hp_cast : (q.num : ℤ) = (p : ℤ) := (Int.toNat_of_nonneg hnum_pos.le).symm
    have hcop : Nat.Coprime p d := by
      have h1 : Nat.Coprime q.num.natAbs q.den := q.reduced
      have h2 : q.num.natAbs = p := by
        have := Int.natAbs_of_nonneg hnum_pos.le
        omega
      rwa [h2] at h1
    have hq_cast : (q : ℝ) = (p : ℝ) / (d : ℝ) := by
      rw [Rat.cast_def]
      have : (q.num : ℝ) = (p : ℝ) := by exact_mod_cast hp_cast
      rw [this]
    have hd_lt_p : d < p := by
      have h1 : (d : ℝ) < (p : ℝ) := by
        rw [hq_cast, one_lt_div (Nat.cast_pos.mpr hd_pos)] at hq_gt1
        exact hq_gt1
      exact_mod_cast h1
    have hp_lt_2d : p < 2 * d := by
      have h1 : (p : ℝ) < 2 * (d : ℝ) := by
        rw [hq_cast, div_lt_iff₀ (Nat.cast_pos.mpr hd_pos)] at hq_lt2
        exact hq_lt2
      exact_mod_cast h1
    have hd_ge2 : 2 ≤ d := by omega
    -- Raise `(p / d) ^ (p / d) = 2` to the `d`-th power to get `p ^ p = 2 ^ d * d ^ p`.
    have hpow_R : ((p : ℝ) / (d : ℝ)) ^ (p : ℕ) = (2 : ℝ) ^ (d : ℕ) := by
      have h1 : ((p : ℝ) / (d : ℝ)) ^ ((p : ℝ) / (d : ℝ)) = 2 := by
        rw [← hq_cast, hq, ← tetration_two, hT_eq]
      have h2 : (((p : ℝ) / (d : ℝ)) ^ ((p : ℝ) / (d : ℝ))) ^ (d : ℕ) = (2 : ℝ) ^ (d : ℕ) :=
        congrArg (fun x : ℝ => x ^ (d : ℕ)) h1
      rw [← Real.rpow_natCast (((p : ℝ) / (d : ℝ)) ^ ((p : ℝ) / (d : ℝ))) d,
        ← Real.rpow_mul (by positivity)] at h2
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      rw [div_mul_cancel₀ _ hd_ne, Real.rpow_natCast] at h2
      exact h2
    have hpow_eq_R : (p : ℝ) ^ p = (2 : ℝ) ^ d * (d : ℝ) ^ p := by
      rw [div_pow] at hpow_R
      have hdp_ne : (d : ℝ) ^ p ≠ 0 := pow_ne_zero p (Nat.cast_ne_zero.mpr hd_pos.ne')
      exact (div_eq_iff hdp_ne).mp hpow_R
    have hpow_nat : p ^ p = 2 ^ d * d ^ p := by exact_mod_cast hpow_eq_R
    obtain ⟨r, hr_prime, hr_dvd_d⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
    have hr_dvd_pp : r ∣ p ^ p := by
      rw [hpow_nat]
      exact dvd_mul_of_dvd_right (dvd_pow hr_dvd_d (by omega)) _
    have hr_dvd_p : r ∣ p := hr_prime.dvd_of_dvd_pow hr_dvd_pp
    have hr_dvd_one : r ∣ 1 := by
      rw [← hcop.gcd_eq_one]
      exact Nat.dvd_gcd hr_dvd_p hr_dvd_d
    exact hr_prime.not_dvd_one hr_dvd_one
  exact ⟨T, hT_gt1, hT_irr, hT_eq⟩

/-- Explicit `Prop` formulation of the real Gelfond-Schneider theorem:
for any algebraic real numbers `a, b` with `0 < a`, `a ≠ 1`, and `Irrational b`,
the power `a ^ b` is transcendental over `ℚ`. -/
def GelfondSchneiderProp : Prop :=
  ∀ a b : ℝ, 0 < a → a ≠ 1 → IsAlgebraic ℚ a → IsAlgebraic ℚ b → Irrational b →
    Transcendental ℚ (a ^ b)

/-- Conditional fake-`π` transcendental decoy theorem:
Gelfond-Schneider implies the existence of a transcendental real number `T > 1`
with integer second tetration `tetration T 2 = 2`. -/
theorem gelfondSchneider_implies_exists_transcendental_tet2_eq_two (hGS : GelfondSchneiderProp) :
    ∃ T : ℝ, 1 < T ∧ Transcendental ℚ T ∧ tetration T 2 = 2 := by
  obtain ⟨T, hT_gt1, hT_irr, hT_eq⟩ := exists_irrational_tet2_eq_two
  refine ⟨T, hT_gt1, ?_, hT_eq⟩
  intro hT_alg
  have htrans := hGS T T (by linarith) hT_gt1.ne' hT_alg hT_alg hT_irr
  rw [← tetration_two, hT_eq] at htrans
  exact htrans (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ)))

/-! ## Section 5: Diophantine & Linear-Form-in-Logarithms Exclusion Bridges -/

/-- Elementary Diophantine squeeze exclusion: if `q ∤ p` and `|q * x - p| < 1`,
then `x` cannot be an integer. -/
theorem diophantine_squeeze_not_int {p q : ℤ} {x : ℝ}
    (hndvd : ¬ (q ∣ p)) (hlt : |(q : ℝ) * x - (p : ℝ)| < 1) :
    ¬ ∃ N : ℤ, x = (N : ℝ) := by
  rintro ⟨N, rfl⟩
  have hcast : |((q * N - p : ℤ) : ℝ)| < (1 : ℝ) := by
    simpa [Int.cast_sub, Int.cast_mul] using hlt
  have habs_int : |q * N - p| < 1 := by exact_mod_cast hcast
  have ⟨h1, h2⟩ := abs_lt.mp habs_int
  have hzero : q * N - p = 0 := by omega
  exact hndvd ⟨N, by omega⟩

/-- Linear-form-in-logarithms exclusion bridge:
if `p / q` approximates `tetration Real.pi 3` closely enough that
`|q * tetration Real.pi 3 - p| * Real.log Real.pi < ε` while the Baker-type linear form
satisfies `ε ≤ |q * Real.log N - p * Real.log Real.pi|`, then `tetration Real.pi 4 ≠ N`. -/
theorem linear_form_logs_excludes_tet4_int {N p q : ℤ} {ε : ℝ}
    (hN : 1 ≤ N)
    (happrox : |(q : ℝ) * tetration Real.pi 3 - (p : ℝ)| * Real.log Real.pi < ε)
    (hlower : ε ≤ |(q : ℝ) * Real.log (N : ℝ) - (p : ℝ) * Real.log Real.pi|) :
    tetration Real.pi 4 ≠ (N : ℝ) := by
  intro hEq
  have hlog : tetration Real.pi 3 * Real.log Real.pi = Real.log (N : ℝ) :=
    (tet4_pi_eq_int_iff_log N hN).mp hEq
  have hlog_pos : 0 < Real.log Real.pi := Real.log_pos one_lt_pi
  have hid : (q : ℝ) * Real.log (N : ℝ) - (p : ℝ) * Real.log Real.pi =
      ((q : ℝ) * tetration Real.pi 3 - (p : ℝ)) * Real.log Real.pi := by
    rw [← hlog]
    ring
  rw [hid, abs_mul, abs_of_pos hlog_pos] at hlower
  linarith

end PiTower
