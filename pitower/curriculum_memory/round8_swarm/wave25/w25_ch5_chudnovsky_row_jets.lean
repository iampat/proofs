import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PiTower.Verified.PiTowerTrdegTwo
import PiTower.Verified.Round8PolynomialVectorFieldJets
import PiTower.Verified.Round8WeierstrassDifferentialRing
import PiTower.Verified.Round8WeierstrassZetaAndLegendre

/-
# Chudnovsky Row Jets as `Rep` Tables over `ℤ[θ]` (Node 3b)

Formalizes the differential ring and `Rep` multiplication-table bounds for the
Chudnovsky row-jet derivatives at half-period translates `rowPt L k = ω₂ / 2 + k * ω₂`:

1. Shared Chudnovsky row-jet definitions (`kappa`, `zetaTwist`, `rowStep`, `rowPt`).
2. Exact O3 evaluation `o3_zetaTwist_rowPt_eq` proving
   `zetaTwist L (rowPt L k) = (2 * k + 1) * (rowStep L / 2)`.
3. Polynomial vector-field jet representation for `(℘, ℘', zetaTwist, g₂ / 2, κ)` with
   explicit total-degree bound `2 * i + j + t` and `L¹`-norm bound `(21 * (t + 1)) ^ (2 * i + j + t)`.
4. Headline `Rep` table theorems (`chudnovsky_row_jets_rep` under `b.natDegree ≤ δ`,
   and `chudnovsky_row_jets_rep_uncond` with `max δ b.natDegree`) plus the formal
   O3 necessity witness `o3_rep_pad_needs_natDegree_le`.
-/

namespace PiTower.Staging.W25CH5ChudnovskyRowJets

open Complex Filter Topology
open scoped Polynomial
open PiTower.PiTowerTrdegTwo (Rep polyLen polyLen_C polyLen_one rep_zero)
open PiTower.Round8PolynomialVectorFieldJets
  (vecFieldD mvL1 mvL1_add_le mvL1_monomial_le
   iteratedDeriv_aeval_vecFieldD vecFieldD_iterate_degree_and_l1_bound)
open PiTower.Round8WeierstrassDifferentialRing
  (hasDerivAt_weierstrassP hasDerivAt_derivWeierstrassP)
open PiTower.Round8WeierstrassZetaAndLegendre
  (weierstrassZeta weierstrassEta1 weierstrassEta2
   hasDerivAt_weierstrassZeta weierstrassZeta_neg weierstrassZeta_add_omega2)

noncomputable section

/-- Normalized quasi-period ratio `κ = η₁ / ω₁`. -/
noncomputable def kappa (L : PeriodPair) : ℂ := weierstrassEta1 L / L.ω₁

/-- Twisted Weierstrass zeta function `f(z) = ζ(z) - κ * z`, periodic in `ω₁` with `ω₂`-shift `rowStep L`. -/
noncomputable def zetaTwist (L : PeriodPair) (z : ℂ) : ℂ := weierstrassZeta L z - kappa L * z

/-- Quasi-period shift `c₀ = η₂ - κ * ω₂ = ∓ 2 π i / ω₁` of `zetaTwist L` across `ω₂`. -/
noncomputable def rowStep (L : PeriodPair) : ℂ := weierstrassEta2 L - kappa L * L.ω₂

/-- Half-period row point `u_k = ω₂ / 2 + k * ω₂`. -/
noncomputable def rowPt (L : PeriodPair) (k : ℕ) : ℂ := L.ω₂ / 2 + (k : ℂ) * L.ω₂

section RowPointValues

private lemma nat_mul_omega2_mem_lattice (L : PeriodPair) (k : ℕ) :
    (k : ℂ) * L.ω₂ ∈ L.lattice := by
  simpa [zsmul_eq_mul] using L.lattice.smul_mem (k : ℤ) L.ω₂_mem_lattice

private lemma rowPt_notMem_lattice (L : PeriodPair) (k : ℕ) :
    rowPt L k ∉ L.lattice := by
  intro hmem
  have hsub := L.lattice.sub_mem hmem (nat_mul_omega2_mem_lattice L k)
  simp only [rowPt, add_sub_cancel_right] at hsub
  exact L.ω₂_div_two_notMem_lattice hsub

private lemma weierstrassP_rowPt (L : PeriodPair) (k : ℕ) :
    PeriodPair.weierstrassP L (rowPt L k) = PeriodPair.weierstrassP L (L.ω₂ / 2) :=
  L.weierstrassP_add_coe (L.ω₂ / 2) ⟨(k : ℂ) * L.ω₂, nat_mul_omega2_mem_lattice L k⟩

private lemma derivWeierstrassP_half_omega2 (L : PeriodPair) :
    PeriodPair.derivWeierstrassP L (L.ω₂ / 2) = 0 := by
  have hper := L.derivWeierstrassP_add_coe (-(L.ω₂ / 2)) ⟨L.ω₂, L.ω₂_mem_lattice⟩
  have hadd : -(L.ω₂ / 2) + L.ω₂ = L.ω₂ / 2 := by ring
  rw [hadd, L.derivWeierstrassP_neg] at hper
  exact CharZero.eq_neg_self_iff.mp hper

private lemma derivWeierstrassP_rowPt (L : PeriodPair) (k : ℕ) :
    PeriodPair.derivWeierstrassP L (rowPt L k) = 0 := by
  unfold rowPt
  rw [L.derivWeierstrassP_add_coe (L.ω₂ / 2) ⟨(k : ℂ) * L.ω₂, nat_mul_omega2_mem_lattice L k⟩]
  exact derivWeierstrassP_half_omega2 L

private lemma zetaTwist_neg (L : PeriodPair) (z : ℂ) :
    zetaTwist L (-z) = -zetaTwist L z := by
  unfold zetaTwist
  rw [weierstrassZeta_neg]
  ring

private lemma zetaTwist_add_omega2 (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    zetaTwist L (z + L.ω₂) = zetaTwist L z + rowStep L := by
  unfold zetaTwist rowStep
  rw [weierstrassZeta_add_omega2 L z hz]
  ring

private lemma zetaTwist_half_omega2 (L : PeriodPair) :
    zetaTwist L (L.ω₂ / 2) = rowStep L / 2 := by
  have hneg : -(L.ω₂ / 2) ∉ L.lattice := fun hm =>
    L.ω₂_div_two_notMem_lattice (by simpa using L.lattice.neg_mem hm)
  have hadd := zetaTwist_add_omega2 L hneg
  have harg : -(L.ω₂ / 2) + L.ω₂ = L.ω₂ / 2 := by ring
  rw [harg, zetaTwist_neg] at hadd
  linear_combination hadd / 2

private lemma hasDerivAt_zetaTwist (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (zetaTwist L) (-PeriodPair.weierstrassP L z - kappa L) z := by
  have hz_zeta := hasDerivAt_weierstrassZeta L z hz
  have hz_lin : HasDerivAt (fun w : ℂ => kappa L * w) (kappa L) z := by
    simpa using (hasDerivAt_id' z).const_mul (kappa L)
  exact hz_zeta.sub hz_lin

/-- O3 control evaluating `zetaTwist L (rowPt L k)` at every half-period row translate `k`. -/
theorem o3_zetaTwist_rowPt_eq :
    ∀ (L : PeriodPair) (k : ℕ),
      zetaTwist L (rowPt L k) = ((2 * k + 1 : ℕ) : ℂ) * (rowStep L / 2) := by
  intro L k
  induction k with
  | zero =>
    have hpt : rowPt L 0 = L.ω₂ / 2 := by simp [rowPt]
    rw [hpt, zetaTwist_half_omega2]
    norm_num
  | succ k ih =>
    have hpt : rowPt L (k + 1) = rowPt L k + L.ω₂ := by
      unfold rowPt
      push_cast
      ring
    rw [hpt, zetaTwist_add_omega2 L (rowPt_notMem_lattice L k), ih]
    push_cast
    ring

end RowPointValues

section PolynomialVectorField

private noncomputable def chudQ : Fin 5 → MvPolynomial (Fin 5) ℤ
  | 0 => MvPolynomial.X 1
  | 1 => 6 * MvPolynomial.X 0 ^ 2 - MvPolynomial.X 3
  | 2 => -(MvPolynomial.X 0 + MvPolynomial.X 4)
  | 3 => 0
  | 4 => 0

private noncomputable def chudF (L : PeriodPair) : Fin 5 → ℂ → ℂ
  | 0 => PeriodPair.weierstrassP L
  | 1 => PeriodPair.derivWeierstrassP L
  | 2 => zetaTwist L
  | 3 => fun _ => L.g₂ / 2
  | 4 => fun _ => kappa L

private lemma chudQ_totalDegree_le (r : Fin 5) : (chudQ r).totalDegree ≤ 1 + 1 := by
  fin_cases r
  · change (MvPolynomial.X (1 : Fin 5) : MvPolynomial (Fin 5) ℤ).totalDegree ≤ 1 + 1
    rw [MvPolynomial.totalDegree_X]
    decide
  · change (6 * (MvPolynomial.X (0 : Fin 5) : MvPolynomial (Fin 5) ℤ) ^ 2 - MvPolynomial.X 3).totalDegree ≤
      1 + 1
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h6 : (6 : MvPolynomial (Fin 5) ℤ) = MvPolynomial.C 6 := rfl
      rw [h6, MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_pow _ _).trans (by
        rw [MvPolynomial.totalDegree_X])
    · rw [MvPolynomial.totalDegree_X]
      decide
  · change (-(MvPolynomial.X (0 : Fin 5) + MvPolynomial.X 4 : MvPolynomial (Fin 5) ℤ)).totalDegree ≤ 1 + 1
    rw [MvPolynomial.totalDegree_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_X]
      decide
    · rw [MvPolynomial.totalDegree_X]
      decide
  · change (0 : MvPolynomial (Fin 5) ℤ).totalDegree ≤ 1 + 1
    simp
  · change (0 : MvPolynomial (Fin 5) ℤ).totalDegree ≤ 1 + 1
    simp

private lemma chudQ_mvL1_le (r : Fin 5) : mvL1 (chudQ r) ≤ (7 : ℤ) := by
  fin_cases r
  · have h0 : chudQ 0 = MvPolynomial.monomial (Finsupp.single 1 1) 1 := by
      change MvPolynomial.X 1 = _
      rw [← pow_one (MvPolynomial.X (1 : Fin 5)), MvPolynomial.X_pow_eq_monomial]
    change mvL1 (chudQ 0) ≤ 7
    rw [h0]
    exact (mvL1_monomial_le _ _).trans (by decide)
  · have h1 : chudQ 1 =
        MvPolynomial.monomial (Finsupp.single 0 2) 6 +
          MvPolynomial.monomial (Finsupp.single 3 1) (-1) := by
      change 6 * MvPolynomial.X 0 ^ 2 - MvPolynomial.X 3 = _
      rw [MvPolynomial.X_pow_eq_monomial, ← pow_one (MvPolynomial.X (3 : Fin 5)),
        MvPolynomial.X_pow_eq_monomial,
        show (6 : MvPolynomial (Fin 5) ℤ) = MvPolynomial.C 6 from rfl,
        MvPolynomial.C_mul_monomial, mul_one, sub_eq_add_neg,
        ← map_neg (MvPolynomial.monomial (Finsupp.single (3 : Fin 5) 1)) 1]
    change mvL1 (chudQ 1) ≤ 7
    rw [h1]
    exact (mvL1_add_le _ _).trans
      ((add_le_add (mvL1_monomial_le _ 6) (mvL1_monomial_le _ (-1))).trans (by decide))
  · have h2 : chudQ 2 =
        MvPolynomial.monomial (Finsupp.single 0 1) (-1) +
          MvPolynomial.monomial (Finsupp.single 4 1) (-1) := by
      change -(MvPolynomial.X 0 + MvPolynomial.X 4) = _
      rw [← pow_one (MvPolynomial.X (0 : Fin 5)), MvPolynomial.X_pow_eq_monomial,
        ← pow_one (MvPolynomial.X (4 : Fin 5)), MvPolynomial.X_pow_eq_monomial,
        neg_add,
        ← map_neg (MvPolynomial.monomial (Finsupp.single (0 : Fin 5) 1)) 1,
        ← map_neg (MvPolynomial.monomial (Finsupp.single (4 : Fin 5) 1)) 1]
    change mvL1 (chudQ 2) ≤ 7
    rw [h2]
    exact (mvL1_add_le _ _).trans
      ((add_le_add (mvL1_monomial_le _ (-1)) (mvL1_monomial_le _ (-1))).trans (by decide))
  · change mvL1 (0 : MvPolynomial (Fin 5) ℤ) ≤ 7
    rw [show (0 : MvPolynomial (Fin 5) ℤ) = MvPolynomial.monomial 0 0 from
      MvPolynomial.monomial_zero.symm]
    exact (mvL1_monomial_le _ _).trans (by decide)
  · change mvL1 (0 : MvPolynomial (Fin 5) ℤ) ≤ 7
    rw [show (0 : MvPolynomial (Fin 5) ℤ) = MvPolynomial.monomial 0 0 from
      MvPolynomial.monomial_zero.symm]
    exact (mvL1_monomial_le _ _).trans (by decide)

private lemma hasDerivAt_chudF (L : PeriodPair) :
    ∀ z ∈ (L.lattice : Set ℂ)ᶜ, ∀ r : Fin 5,
      HasDerivAt (chudF L r) (MvPolynomial.aeval (fun j : Fin 5 => chudF L j z) (chudQ r)) z := by
  intro z hz r
  have hzn : z ∉ L.lattice := hz
  fin_cases r
  · simpa [chudF, chudQ] using hasDerivAt_weierstrassP L hzn
  · simpa [chudF, chudQ] using hasDerivAt_derivWeierstrassP L z hzn
  · simpa [chudF, chudQ, sub_eq_add_neg, add_comm] using hasDerivAt_zetaTwist L hzn
  · simpa [chudF, chudQ] using hasDerivAt_const z (L.g₂ / 2)
  · simpa [chudF, chudQ] using hasDerivAt_const z (kappa L)

private lemma iteratedDeriv_row_jet_eq (L : PeriodPair) (i j t k : ℕ) :
    iteratedDeriv t (fun z => PeriodPair.weierstrassP L z ^ i * zetaTwist L z ^ j) (rowPt L k) =
      MvPolynomial.aeval (fun r : Fin 5 => chudF L r (rowPt L k))
        ((vecFieldD chudQ)^[t] ((MvPolynomial.X 0 : MvPolynomial (Fin 5) ℤ) ^ i * MvPolynomial.X 2 ^ j)) := by
  have hfun : (fun z => PeriodPair.weierstrassP L z ^ i * zetaTwist L z ^ j) =
      fun z => MvPolynomial.aeval (fun r : Fin 5 => chudF L r z)
        ((MvPolynomial.X 0 : MvPolynomial (Fin 5) ℤ) ^ i * MvPolynomial.X 2 ^ j) := by
    ext z
    simp [chudF]
  rw [hfun]
  exact iteratedDeriv_aeval_vecFieldD 5 chudQ (chudF L) (L.lattice : Set ℂ)ᶜ
    L.isClosed_lattice.isOpen_compl (hasDerivAt_chudF L)
    ((MvPolynomial.X 0 : MvPolynomial (Fin 5) ℤ) ^ i * MvPolynomial.X 2 ^ j) t
    (rowPt L k) (rowPt_notMem_lattice L k)

private lemma add_succ_pow_le (n t : ℕ) : (n + t + 1) ^ t ≤ (3 * (t + 1)) ^ (n + t) := by
  rw [← @Nat.cast_le ℝ]
  push_cast
  have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have ht1_ge1 : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith
  have hexp : ((n : ℝ) + (t : ℝ) + 1) / ((t : ℝ) + 1) ≤ Real.exp ((n : ℝ) / ((t : ℝ) + 1)) := by
    have hdiv : ((n : ℝ) + (t : ℝ) + 1) / ((t : ℝ) + 1) = (n : ℝ) / ((t : ℝ) + 1) + 1 := by
      field_simp
      ring
    rw [hdiv]
    exact Real.add_one_le_exp _
  have hpow : (((n : ℝ) + (t : ℝ) + 1) / ((t : ℝ) + 1)) ^ t ≤
      Real.exp ((t : ℝ) * ((n : ℝ) / ((t : ℝ) + 1))) := by
    have h1 := pow_le_pow_left₀ (by positivity) hexp t
    rwa [← Real.exp_nat_mul] at h1
  have harg_le : (t : ℝ) * ((n : ℝ) / ((t : ℝ) + 1)) ≤ (n : ℝ) := by
    rw [mul_div_assoc', div_le_iff₀ ht1_pos]
    nlinarith
  have hexp_n : Real.exp ((t : ℝ) * ((n : ℝ) / ((t : ℝ) + 1))) ≤ (3 : ℝ) ^ n := by
    refine (Real.exp_le_exp.mpr harg_le).trans ?_
    have h3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hn : Real.exp (n : ℝ) = Real.exp 1 ^ n := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [hn]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le h3 n
  have hmain : ((n : ℝ) + (t : ℝ) + 1) ^ t ≤ (3 : ℝ) ^ n * ((t : ℝ) + 1) ^ t := by
    have h2 := hpow.trans hexp_n
    rw [div_pow, div_le_iff₀ (pow_pos ht1_pos t)] at h2
    exact h2
  have hpow_3 : (3 : ℝ) ^ n ≤ (3 : ℝ) ^ (n + t) :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_add_right n t)
  have hpow_t : ((t : ℝ) + 1) ^ t ≤ ((t : ℝ) + 1) ^ (n + t) :=
    pow_le_pow_right₀ ht1_ge1 (Nat.le_add_left t n)
  calc ((n : ℝ) + (t : ℝ) + 1) ^ t
      ≤ (3 : ℝ) ^ n * ((t : ℝ) + 1) ^ t := hmain
    _ ≤ (3 : ℝ) ^ (n + t) * ((t : ℝ) + 1) ^ (n + t) :=
        mul_le_mul hpow_3 hpow_t (by positivity) (by positivity)
    _ = (3 * ((t : ℝ) + 1)) ^ (n + t) := by rw [mul_pow]

private lemma chudD_iterate_bounds (i j t : ℕ) :
    let P := (vecFieldD chudQ)^[t] ((MvPolynomial.X 0 : MvPolynomial (Fin 5) ℤ) ^ i * MvPolynomial.X 2 ^ j)
    P.totalDegree ≤ 2 * i + j + t ∧
      ∑ a ∈ P.support, (P.coeff a).natAbs ≤ (21 * (t + 1)) ^ (2 * i + j + t) := by
  intro P
  let P₀ : MvPolynomial (Fin 5) ℤ := MvPolynomial.X 0 ^ i * MvPolynomial.X 2 ^ j
  have hP₀_deg : P₀.totalDegree ≤ i + j := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    exact Nat.add_le_add
      ((MvPolynomial.totalDegree_pow _ _).trans (by
        rw [MvPolynomial.totalDegree_X]
        omega))
      ((MvPolynomial.totalDegree_pow _ _).trans (by
        rw [MvPolynomial.totalDegree_X]
        omega))
  have hP₀_l1 : mvL1 P₀ ≤ (1 : ℤ) := by
    have hmon : P₀ = MvPolynomial.monomial (Finsupp.single 0 i + Finsupp.single 2 j) 1 := by
      dsimp [P₀]
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hmon]
    exact mvL1_monomial_le _ _
  obtain ⟨hdeg, hl1⟩ := vecFieldD_iterate_degree_and_l1_bound 5 chudQ 1 7
    chudQ_totalDegree_le chudQ_mvL1_le P₀ t
  refine ⟨?_, ?_⟩
  · change ((vecFieldD chudQ)^[t] P₀).totalDegree ≤ 2 * i + j + t
    exact hdeg.trans (by omega)
  · have hl1_nat_cast :
        ((∑ a ∈ P.support, (P.coeff a).natAbs : ℕ) : ℤ) = mvL1 P := by
      unfold mvL1
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Int.natCast_natAbs]
    have hprod_le :
        (∏ s ∈ Finset.range t, ((7 : ℤ) * ((P₀.totalDegree + s * 1 : ℕ) : ℤ))) ≤
          ((7 * (2 * i + j + t + 1) : ℕ) : ℤ) ^ t := by
      calc (∏ s ∈ Finset.range t, ((7 : ℤ) * ((P₀.totalDegree + s * 1 : ℕ) : ℤ)))
          ≤ ∏ _s ∈ Finset.range t, ((7 * (2 * i + j + t + 1) : ℕ) : ℤ) := by
            refine Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun s hs => ?_)
            have hs_lt : s < t := Finset.mem_range.mp hs
            push_cast
            have hbound : P₀.totalDegree + s * 1 ≤ 2 * i + j + t + 1 := by omega
            exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hbound) (by norm_num)
        _ = ((7 * (2 * i + j + t + 1) : ℕ) : ℤ) ^ t := by simp
    have hl1_nat : ∑ a ∈ P.support, (P.coeff a).natAbs ≤ (7 * (2 * i + j + t + 1)) ^ t := by
      rw [← Int.ofNat_le, hl1_nat_cast]
      have h1 : mvL1 P ≤ 1 * ∏ s ∈ Finset.range t, ((7 : ℤ) * ((P₀.totalDegree + s * 1 : ℕ) : ℤ)) :=
        hl1.trans (mul_le_mul_of_nonneg_right hP₀_l1 (Finset.prod_nonneg fun _ _ => by positivity))
      rw [one_mul] at h1
      exact_mod_cast h1.trans hprod_le
    refine hl1_nat.trans ?_
    rw [mul_pow]
    have h7 : 7 ^ t ≤ 7 ^ (2 * i + j + t) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_add_left t (2 * i + j))
    have hadd := add_succ_pow_le (2 * i + j) t
    calc 7 ^ t * (2 * i + j + t + 1) ^ t
        ≤ 7 ^ (2 * i + j + t) * (3 * (t + 1)) ^ (2 * i + j + t) :=
          Nat.mul_le_mul h7 hadd
      _ = (21 * (t + 1)) ^ (2 * i + j + t) := by
          rw [← mul_pow, show 7 * (3 * (t + 1)) = 21 * (t + 1) by ring]

end PolynomialVectorField

section RepCalculusHelpers

private lemma rep_intCast_mul {θ : ℂ} {D : ℕ} {β : Fin D → ℂ} {b : ℤ[X]}
    {T d h : ℕ} {u : ℂ} (z : ℤ) (hr : Rep θ β b T d h u) :
    Rep θ β b T d (z.natAbs * h) ((z : ℂ) * u) := by
  have h1 := hr.poly_mul (Polynomial.C z)
  have e1 : (Polynomial.C z : ℤ[X]).natDegree + d = d := by simp
  have e2 : polyLen (Polynomial.C z) = z.natAbs := polyLen_C z
  have e3 : Polynomial.aeval θ (Polynomial.C z : ℤ[X]) = (z : ℂ) := by simp
  rw [e1, e2, e3] at h1
  exact h1

private lemma rep_weighted_sum {θ : ℂ} {D : ℕ} {β : Fin D → ℂ} {b : ℤ[X]}
    {ι : Type*} (s : Finset ι) (w : ι → ℤ) (u : ι → ℂ) {T d H : ℕ}
    (hr : ∀ a ∈ s, Rep θ β b T d H (u a)) :
    Rep θ β b T d ((∑ a ∈ s, (w a).natAbs) * H) (∑ a ∈ s, ((w a : ℤ) : ℂ) * u a) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (rep_zero : Rep θ β b T d 0 0)
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.add_mul]
    exact (rep_intCast_mul (w a) (hr a (Finset.mem_insert_self a t))).add
      (ih fun c hc => hr c (Finset.mem_insert_of_mem hc))

private lemma rep_of_D_eq_zero {θ : ℂ} {β : Fin 0 → ℂ} {b : ℤ[X]}
    {T d H : ℕ} {u : ℂ} : Rep θ β b T d H u :=
  ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun j => Fin.elim0 j⟩

private lemma rep_row_monomial (L : PeriodPair) {θ : ℂ} {D : ℕ} (hD : 1 ≤ D)
    {β : Fin D → ℂ} {b : ℤ[X]} {δ h : ℕ} (hbδ : b.natDegree ≤ δ)
    (hg₂ : Rep θ β b 1 δ h (L.g₂ / 2))
    (hp : Rep θ β b 1 δ h (PeriodPair.weierstrassP L (L.ω₂ / 2)))
    (hκ : Rep θ β b 1 δ h (kappa L)) (hs : Rep θ β b 1 δ h (rowStep L / 2))
    {k N : ℕ} {a : Fin 5 →₀ ℕ} (ha : a.sum (fun _ e => e) ≤ N) :
    Rep θ β b N (δ * N) (D ^ 3 * (2 * (polyLen b + 1) * D * (k + 1) * (h + 1)) ^ N)
      (∏ r : Fin 5, chudF L r (rowPt L k) ^ a r) := by
  by_cases ha1 : a 1 = 0
  · let H_gen : ℕ := (2 * k + 1) * (h + 1)
    have hh_gen : h ≤ H_gen := by
      dsimp [H_gen]
      calc h ≤ 1 * (h + 1) := by omega
        _ ≤ (2 * k + 1) * (h + 1) := Nat.mul_le_mul_right _ (by omega)
    have h0 : Rep θ β b 1 δ H_gen (chudF L 0 (rowPt L k)) := by
      have heq : chudF L 0 (rowPt L k) = PeriodPair.weierstrassP L (L.ω₂ / 2) := by
        simpa [chudF] using weierstrassP_rowPt L k
      rw [heq]
      exact hp.mono le_rfl hh_gen
    have h2 : Rep θ β b 1 δ H_gen (chudF L 2 (rowPt L k)) := by
      have heq : chudF L 2 (rowPt L k) = ((2 * k + 1 : ℕ) : ℂ) * (rowStep L / 2) := by
        simpa [chudF] using o3_zetaTwist_rowPt_eq L k
      rw [heq]
      refine (hs.natCast_mul (2 * k + 1)).mono le_rfl ?_
      exact Nat.mul_le_mul_left (2 * k + 1) (Nat.le_succ h)
    have h3 : Rep θ β b 1 δ H_gen (chudF L 3 (rowPt L k)) := by
      simpa [chudF] using hg₂.mono le_rfl hh_gen
    have h4 : Rep θ β b 1 δ H_gen (chudF L 4 (rowPt L k)) := by
      simpa [chudF] using hκ.mono le_rfl hh_gen
    have h02 := (h0.pow (a 0)).mul (h2.pow (a 2))
    have h34 := (h3.pow (a 3)).mul (h4.pow (a 4))
    have h0234 := h02.mul h34
    have hprod_eq :
        (chudF L 0 (rowPt L k) ^ a 0 * chudF L 2 (rowPt L k) ^ a 2) *
          (chudF L 3 (rowPt L k) ^ a 3 * chudF L 4 (rowPt L k) ^ a 4) =
          ∏ r : Fin 5, chudF L r (rowPt L k) ^ a r := by
      rw [Fin.prod_univ_five, ha1, pow_zero, mul_one]
      ring
    rw [hprod_eq] at h0234
    have he_le : a 0 + a 2 + a 3 + a 4 ≤ N := by
      have hsum : a.sum (fun _ e => e) = a 0 + a 1 + a 2 + a 3 + a 4 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_five]
      omega
    obtain ⟨gap, hgap⟩ := Nat.exists_eq_add_of_le he_le
    have hpad := h0234.pad gap
    have hT_eq : a 0 * 1 + a 2 * 1 + (a 3 * 1 + a 4 * 1) + gap = N := by omega
    rw [hT_eq] at hpad
    refine hpad.mono ?_ ?_
    · calc gap * b.natDegree + (a 0 * δ + a 2 * δ + (a 3 * δ + a 4 * δ))
          ≤ gap * δ + (a 0 * δ + a 2 * δ + (a 3 * δ + a 4 * δ)) :=
            Nat.add_le_add_right (Nat.mul_le_mul_left gap hbδ) _
        _ = δ * (a 0 + a 2 + a 3 + a 4 + gap) := by ring
        _ = δ * N := by rw [← hgap]
    · let M : ℕ := 2 * (polyLen b + 1) * D * (k + 1) * (h + 1)
      have hpb_le : polyLen b ≤ M := by
        have hpos : 0 < 2 * D * (k + 1) * (h + 1) := by positivity
        have h1 : 1 ≤ 2 * D * (k + 1) * (h + 1) := Nat.succ_le_of_lt hpos
        calc polyLen b ≤ polyLen b + 1 := Nat.le_succ _
          _ ≤ (polyLen b + 1) * (2 * D * (k + 1) * (h + 1)) := Nat.le_mul_of_pos_right _ h1
          _ = M := by dsimp [M]; ring
      have hDH_le : D * H_gen ≤ M := by
        have h1 : H_gen ≤ 2 * (k + 1) * (h + 1) := by
          dsimp [H_gen]
          exact Nat.mul_le_mul_right _ (by omega)
        have h2 : D * H_gen ≤ 2 * D * (k + 1) * (h + 1) := by
          calc D * H_gen ≤ D * (2 * (k + 1) * (h + 1)) := Nat.mul_le_mul_left D h1
            _ = 2 * D * (k + 1) * (h + 1) := by ring
        calc D * H_gen ≤ 2 * D * (k + 1) * (h + 1) := h2
          _ ≤ (polyLen b + 1) * (2 * D * (k + 1) * (h + 1)) :=
              Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
          _ = M := by dsimp [M]; ring
      have hlen_eq :
          D * (D * ((D * H_gen) ^ a 0 * (D * H_gen) ^ a 2) *
            (D * ((D * H_gen) ^ a 3 * (D * H_gen) ^ a 4))) =
            D ^ 3 * (D * H_gen) ^ (a 0 + a 2 + a 3 + a 4) := by ring
      rw [hlen_eq]
      calc polyLen b ^ gap * (D ^ 3 * (D * H_gen) ^ (a 0 + a 2 + a 3 + a 4))
          ≤ M ^ gap * (D ^ 3 * M ^ (a 0 + a 2 + a 3 + a 4)) := by
            exact Nat.mul_le_mul (Nat.pow_le_pow_left hpb_le gap)
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hDH_le _))
        _ = D ^ 3 * M ^ (a 0 + a 2 + a 3 + a 4 + gap) := by ring
        _ = D ^ 3 * M ^ N := by rw [← hgap]
  · have hzero : ∏ r : Fin 5, chudF L r (rowPt L k) ^ a r = 0 := by
      have h1 : chudF L 1 (rowPt L k) ^ a 1 = 0 := by
        have hval : chudF L 1 (rowPt L k) = 0 := by
          simpa [chudF] using derivWeierstrassP_rowPt L k
        rw [hval, zero_pow ha1]
      exact Finset.prod_eq_zero (Finset.mem_univ (1 : Fin 5)) h1
    rw [hzero]
    exact (rep_zero : Rep θ β b N (δ * N) 0 0).mono le_rfl (Nat.zero_le _)

end RepCalculusHelpers

section HeadlineAndControls

/-- Node 3b: Chudnovsky row-jet `Rep` bounds over `ℤ[θ]` at `rowPt L k = ω₂ / 2 + k * ω₂`,
assuming `b.natDegree ≤ δ` so padding by `b` preserves the degree budget `δ * (2 * i + j + t)`. -/
theorem chudnovsky_row_jets_rep :
    ∀ (L : PeriodPair) (θ : ℂ) (D : ℕ) (β : Fin D → ℂ) (b : ℤ[X]) (δ h : ℕ),
      b.natDegree ≤ δ →
      Rep θ β b 1 δ h (L.g₂ / 2) → Rep θ β b 1 δ h (PeriodPair.weierstrassP L (L.ω₂ / 2)) →
      Rep θ β b 1 δ h (kappa L) → Rep θ β b 1 δ h (rowStep L / 2) →
      ∃ c : ℕ, ∀ i j t k : ℕ,
        Rep θ β b (2 * i + j + t) (δ * (2 * i + j + t))
          ((c * (t + 1) * (k + 1) * (h + 1)) ^ (2 * i + j + t + 1))
          (iteratedDeriv t (fun z => PeriodPair.weierstrassP L z ^ i * zetaTwist L z ^ j) (rowPt L k)) := by
  intro L θ D β b δ h hbδ hg₂ hp hκ hs
  by_cases hD0 : D = 0
  · subst hD0
    exact ⟨1, fun _ _ _ _ => rep_of_D_eq_zero⟩
  · have hD : 1 ≤ D := Nat.pos_of_ne_zero hD0
    refine ⟨42 * (polyLen b + 1) * D ^ 3, fun i j t k => ?_⟩
    rw [iteratedDeriv_row_jet_eq L i j t k]
    let P : MvPolynomial (Fin 5) ℤ :=
      (vecFieldD chudQ)^[t] ((MvPolynomial.X 0 : MvPolynomial (Fin 5) ℤ) ^ i * MvPolynomial.X 2 ^ j)
    change Rep θ β b (2 * i + j + t) (δ * (2 * i + j + t))
      ((42 * (polyLen b + 1) * D ^ 3 * (t + 1) * (k + 1) * (h + 1)) ^ (2 * i + j + t + 1))
      (MvPolynomial.aeval (fun r : Fin 5 => chudF L r (rowPt L k)) P)
    have hP_eq :
        MvPolynomial.aeval (fun r : Fin 5 => chudF L r (rowPt L k)) P =
          ∑ a ∈ P.support, ((P.coeff a : ℤ) : ℂ) * ∏ r : Fin 5, chudF L r (rowPt L k) ^ a r := by
      conv_lhs => rw [P.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [MvPolynomial.aeval_monomial, eq_intCast, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rw [hP_eq]
    obtain ⟨hdeg_le, hl1_le⟩ := chudD_iterate_bounds i j t
    have hterm : ∀ a ∈ P.support,
        Rep θ β b (2 * i + j + t) (δ * (2 * i + j + t))
          (D ^ 3 * (2 * (polyLen b + 1) * D * (k + 1) * (h + 1)) ^ (2 * i + j + t))
          (∏ r : Fin 5, chudF L r (rowPt L k) ^ a r) := by
      intro a ha
      have ha_deg : a.sum (fun _ e => e) ≤ 2 * i + j + t :=
        (MvPolynomial.le_totalDegree ha).trans hdeg_le
      exact rep_row_monomial L hD hbδ hg₂ hp hκ hs ha_deg
    have hsum := rep_weighted_sum P.support (fun a => P.coeff a)
      (fun a => ∏ r : Fin 5, chudF L r (rowPt L k) ^ a r) hterm
    refine hsum.mono le_rfl ?_
    let c : ℕ := 42 * (polyLen b + 1) * D ^ 3
    let B : ℕ := 2 * (polyLen b + 1) * D * (k + 1) * (h + 1)
    let N : ℕ := 2 * i + j + t
    have hD_le_D3 : D ≤ D ^ 3 := by
      calc D = D * 1 := (mul_one D).symm
        _ ≤ D * D ^ 2 := Nat.mul_le_mul_left D (Nat.one_le_pow 2 D hD)
        _ = D ^ 3 := by ring
    have hbase : 21 * (t + 1) * B ≤ c * (t + 1) * (k + 1) * (h + 1) := by
      calc 21 * (t + 1) * B
          = 42 * (polyLen b + 1) * D * (t + 1) * (k + 1) * (h + 1) := by dsimp [B]; ring
        _ ≤ 42 * (polyLen b + 1) * D ^ 3 * (t + 1) * (k + 1) * (h + 1) := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hD_le_D3)))
        _ = c * (t + 1) * (k + 1) * (h + 1) := rfl
    have hc_le : D ^ 3 ≤ c * (t + 1) * (k + 1) * (h + 1) := by
      have h1 : 1 ≤ 42 * (polyLen b + 1) := by omega
      have h2 : D ^ 3 ≤ c := Nat.le_mul_of_pos_left _ h1
      have hpos : 0 < (t + 1) * (k + 1) * (h + 1) := by positivity
      have h3 : 1 ≤ (t + 1) * (k + 1) * (h + 1) := Nat.succ_le_of_lt hpos
      calc D ^ 3 ≤ c := h2
        _ ≤ c * ((t + 1) * (k + 1) * (h + 1)) := Nat.le_mul_of_pos_right _ h3
        _ = c * (t + 1) * (k + 1) * (h + 1) := by ring
    calc (∑ a ∈ P.support, (P.coeff a).natAbs) * (D ^ 3 * B ^ N)
        ≤ (21 * (t + 1)) ^ N * (D ^ 3 * B ^ N) :=
          Nat.mul_le_mul_right _ hl1_le
      _ = D ^ 3 * ((21 * (t + 1)) ^ N * B ^ N) := by ring
      _ = D ^ 3 * (21 * (t + 1) * B) ^ N := by rw [← mul_pow]
      _ ≤ (c * (t + 1) * (k + 1) * (h + 1)) * (c * (t + 1) * (k + 1) * (h + 1)) ^ N :=
          Nat.mul_le_mul hc_le (Nat.pow_le_pow_left hbase N)
      _ = (c * (t + 1) * (k + 1) * (h + 1)) ^ (N + 1) := (pow_succ' _ N).symm

/-- Unconditional form of `chudnovsky_row_jets_rep` requiring no `b.natDegree ≤ δ` assumption,
replacing the generator degree `δ` by `max δ b.natDegree` in the output `Rep` table. -/
theorem chudnovsky_row_jets_rep_uncond :
    ∀ (L : PeriodPair) (θ : ℂ) (D : ℕ) (β : Fin D → ℂ) (b : ℤ[X]) (δ h : ℕ),
      Rep θ β b 1 δ h (L.g₂ / 2) → Rep θ β b 1 δ h (PeriodPair.weierstrassP L (L.ω₂ / 2)) →
      Rep θ β b 1 δ h (kappa L) → Rep θ β b 1 δ h (rowStep L / 2) →
      ∃ c : ℕ, ∀ i j t k : ℕ,
        Rep θ β b (2 * i + j + t) (max δ b.natDegree * (2 * i + j + t))
          ((c * (t + 1) * (k + 1) * (h + 1)) ^ (2 * i + j + t + 1))
          (iteratedDeriv t (fun z => PeriodPair.weierstrassP L z ^ i * zetaTwist L z ^ j) (rowPt L k)) := by
  intro L θ D β b δ h hg₂ hp hκ hs
  have hle : δ ≤ max δ b.natDegree := le_max_left _ _
  exact chudnovsky_row_jets_rep L θ D β b (max δ b.natDegree) h (le_max_right _ _)
    (hg₂.mono hle le_rfl) (hp.mono hle le_rfl) (hκ.mono hle le_rfl) (hs.mono hle le_rfl)

/-- O3 witness showing that raising the denominator power `T` in `Rep` from `1` to `2` requires
bounding `b.natDegree ≤ δ` (without `b.natDegree ≤ δ`, `Rep` degree bounds fail even at `D = 1`). -/
theorem o3_rep_pad_needs_natDegree_le :
    ¬ (∀ (θ : ℂ) (D : ℕ) (β : Fin D → ℂ) (b : ℤ[X]) (δ h : ℕ) (u : ℂ),
      Rep θ β b 1 δ h u → ∃ c : ℕ, Rep θ β b 2 (2 * δ) (c * (h + 1)) u) := by
  intro hall
  have hrep1 : Rep (1 / 2 : ℂ) (fun _ : Fin 1 => (1 : ℂ)) Polynomial.X 1 0 1 (2 : ℂ) := by
    refine ⟨fun _ _ => (1 : ℤ[X]), ?_, ?_, ?_⟩
    · intro _ _; simp
    · intro _ _; simp [polyLen_one]
    · intro _; norm_num
  obtain ⟨c, Q, hQd, _, hQ⟩ :=
    hall (1 / 2 : ℂ) 1 (fun _ : Fin 1 => (1 : ℂ)) Polynomial.X 0 1 (2 : ℂ) hrep1
  have hdeg0 : (Q 0 0).natDegree = 0 := Nat.eq_zero_of_le_zero (by simpa using hQd 0 0)
  have hQC : Q 0 0 = Polynomial.C ((Q 0 0).coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero hdeg0
  have heq := hQ 0
  rw [Fin.sum_univ_one, hQC] at heq
  simp only [Polynomial.aeval_X, mul_one] at heq
  rw [Polynomial.aeval_C, eq_intCast] at heq
  have hmul2 : (1 : ℂ) = (((2 * (Q 0 0).coeff 0 : ℤ)) : ℂ) := by
    push_cast
    linear_combination 2 * heq
  have hre := congrArg Complex.re hmul2
  simp only [Complex.one_re, Complex.intCast_re] at hre
  have hint : (1 : ℤ) = 2 * (Q 0 0).coeff 0 := by exact_mod_cast hre
  omega

end HeadlineAndControls

end

end PiTower.Staging.W25CH5ChudnovskyRowJets
