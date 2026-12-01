import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.RingTheory.Algebraic.Integral

/-
# Schneider Elliptic Foundation (`PeriodPair` and Shifted `jacobiTheta₂`)

Formalizes the analytic and algebraic foundation for Schneider's elliptic transcendence theorem
using Mathlib's `PeriodPair`, `PeriodPair.weierstrassP`, `PeriodPair.derivWeierstrassP`, and
`jacobiTheta₂`.

Main components:
1. Half-period vanishing of `℘'` and algebraicity of `℘(ω₁ / 2)` when `g₂, g₃` are algebraic.
2. Algebraic independence of `(z, ℘[L](z))` over `ℂ`.
3. Entire pole-clearing `ellipticTheta` and `ellipticPsi` with order-2 growth bounds.
4. Half-period finite-order factorization for `ellipticTheta`.
5. Two O3 necessity and algebraic-dependence controls.
-/

namespace PiTower.Staging.W17A3SchneiderEllipticFoundation

open Complex Real Filter Topology

noncomputable section

section BasicPeriodPair

/-- The first period of any `PeriodPair` is nonzero. -/
lemma omega1_ne_zero (L : PeriodPair) : L.ω₁ ≠ 0 := by
  intro h
  have hlin := LinearIndependent.pair_iff.mp L.indep 1 0
  simp [h] at hlin

/-- The second period of any `PeriodPair` is nonzero. -/
lemma omega2_ne_zero (L : PeriodPair) : L.ω₂ ≠ 0 := by
  intro h
  have hlin := LinearIndependent.pair_iff.mp L.indep 0 1
  simp [h] at hlin

/-- Any integer linear combination of `L.ω₁` and `L.ω₂` lies in `L.lattice`. -/
lemma int_comb_mem_lattice (L : PeriodPair) (m n : ℤ) :
    (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂ ∈ L.lattice :=
  PeriodPair.mem_lattice.mpr ⟨m, n, rfl⟩

/-- Any natural multiple of `L.ω₁` lies in `L.lattice`. -/
lemma nat_mul_omega1_mem_lattice (L : PeriodPair) (n : ℕ) :
    (n : ℂ) * L.ω₁ ∈ L.lattice := by
  simpa using int_comb_mem_lattice L (n : ℤ) 0

end BasicPeriodPair

section HalfPeriodAlgebraicity

/-- The derivative `℘'` vanishes at the half-period `L.ω₁ / 2`. -/
theorem derivWeierstrassP_half_omega1 (L : PeriodPair) :
    PeriodPair.derivWeierstrassP L (L.ω₁ / 2) = 0 := by
  have hper := L.derivWeierstrassP_add_coe (-(L.ω₁ / 2)) ⟨L.ω₁, L.ω₁_mem_lattice⟩
  have hadd : -(L.ω₁ / 2) + L.ω₁ = L.ω₁ / 2 := by ring
  rw [hadd, L.derivWeierstrassP_neg] at hper
  exact CharZero.eq_neg_self_iff.mp hper

/-- At the half-period `L.ω₁ / 2`, `℘(L.ω₁ / 2)` satisfies the cubic relation
`4 * ℘(ω₁ / 2)^3 - g₂ * ℘(ω₁ / 2) - g₃ = 0`. -/
theorem weierstrassP_half_omega1_cubic (L : PeriodPair) :
    4 * PeriodPair.weierstrassP L (L.ω₁ / 2) ^ 3 -
      L.g₂ * PeriodPair.weierstrassP L (L.ω₁ / 2) - L.g₃ = 0 := by
  have hsq := L.derivWeierstrassP_sq (L.ω₁ / 2) L.ω₁_div_two_notMem_lattice
  rw [derivWeierstrassP_half_omega1 L, zero_pow (by decide : 2 ≠ 0)] at hsq
  exact hsq.symm

/-- Whenever `L.g₂` and `L.g₃` are algebraic over `ℚ`, `℘[L](L.ω₁ / 2)` is algebraic over `ℚ`. -/
theorem isAlgebraic_weierstrassP_half_omega1 (L : PeriodPair)
    (hg₂ : IsAlgebraic ℚ L.g₂) (hg₃ : IsAlgebraic ℚ L.g₃) :
    IsAlgebraic ℚ (PeriodPair.weierstrassP L (L.ω₁ / 2)) := by
  let qb := algebraicClosure ℚ ℂ
  let g₂_bar : ↥qb := ⟨L.g₂, mem_algebraicClosure_iff.mpr hg₂⟩
  let g₃_bar : ↥qb := ⟨L.g₃, mem_algebraicClosure_iff.mpr hg₃⟩
  let p : Polynomial ↥qb :=
    Polynomial.X ^ 3 - Polynomial.C (g₂_bar / 4) * Polynomial.X - Polynomial.C (g₃_bar / 4)
  have hp_deg : p.natDegree = 3 := by
    have hdeg_lt : (Polynomial.C (g₂_bar / 4) * Polynomial.X + Polynomial.C (g₃_bar / 4)).natDegree <
        (Polynomial.X ^ 3 : Polynomial ↥qb).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      have h1 : (Polynomial.C (g₂_bar / 4) * Polynomial.X).natDegree ≤ 1 := by
        grw [Polynomial.natDegree_mul_le, Polynomial.natDegree_C, Polynomial.natDegree_X]
      have h2 : (Polynomial.C (g₃_bar / 4)).natDegree ≤ 0 := by simp
      exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (by omega)
    have hp_eq : p = Polynomial.X ^ 3 -
        (Polynomial.C (g₂_bar / 4) * Polynomial.X + Polynomial.C (g₃_bar / 4)) := by
      dsimp [p]
      ring
    rw [hp_eq, Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg_lt, Polynomial.natDegree_X_pow]
  have hp_ne : p ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hp_deg
    omega
  have hp_eval : Polynomial.aeval (PeriodPair.weierstrassP L (L.ω₁ / 2)) p = 0 := by
    simp only [p, map_sub, map_pow, Polynomial.aeval_X, map_mul, Polynomial.aeval_C]
    have hg₂_coe : ((algebraMap ↥qb ℂ) (g₂_bar / 4)) = L.g₂ / 4 := by
      change ((g₂_bar / 4 : ↥qb) : ℂ) = L.g₂ / 4
      push_cast
      rfl
    have hg₃_coe : ((algebraMap ↥qb ℂ) (g₃_bar / 4)) = L.g₃ / 4 := by
      change ((g₃_bar / 4 : ↥qb) : ℂ) = L.g₃ / 4
      push_cast
      rfl
    rw [hg₂_coe, hg₃_coe]
    have hcub := weierstrassP_half_omega1_cubic L
    linear_combination hcub / 4
  have halg_qb : IsAlgebraic ↥qb (PeriodPair.weierstrassP L (L.ω₁ / 2)) :=
    ⟨p, hp_ne, hp_eval⟩
  exact IsAlgebraic.restrictScalars ℚ halg_qb

end HalfPeriodAlgebraicity

section AlgebraicIndependence

/-- A complex polynomial vanishing at points of arbitrarily large norm is the zero polynomial. -/
private lemma polynomial_eq_zero_of_unbounded_roots (p : Polynomial ℂ)
    (h : ∀ B : ℝ, ∃ w : ℂ, B < ‖w‖ ∧ Polynomial.eval w p = 0) : p = 0 := by
  by_contra hp
  let B : ℝ := ∑ w ∈ p.roots.toFinset, ‖w‖
  obtain ⟨w, hwB, hw0⟩ := h B
  have hw_mem : w ∈ p.roots.toFinset := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hw0)
  have hw_le : ‖w‖ ≤ B := Finset.single_le_sum (fun x _ => norm_nonneg x) hw_mem
  linarith

/-- Near `0`, `‖PeriodPair.weierstrassP L z‖` grows without bound away from `L.lattice`. -/
private lemma exists_notMem_lattice_norm_weierstrassP_gt (L : PeriodPair) (B : ℝ) :
    ∃ z : ℂ, z ∉ L.lattice ∧ B < ‖PeriodPair.weierstrassP L z‖ := by
  have hord : meromorphicOrderAt (PeriodPair.weierstrassP L) 0 < 0 := by
    rw [L.order_weierstrassP 0 (zero_mem L.lattice)]
    decide
  have htend : Tendsto (fun z => ‖PeriodPair.weierstrassP L z‖) (𝓝[≠] (0 : ℂ)) atTop :=
    tendsto_norm_atTop_iff_cobounded.mpr (tendsto_cobounded_of_meromorphicOrderAt_neg hord)
  have h1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), B < ‖PeriodPair.weierstrassP L z‖ :=
    htend.eventually (eventually_gt_atTop B)
  have h2 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ ((L.lattice : Set ℂ) \ {(0 : ℂ)})ᶜ :=
    mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0)
  have h3 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ≠ 0 := self_mem_nhdsWithin
  have hall := h1.and (h2.and h3)
  obtain ⟨z, hzB, hzc, hz0⟩ := hall.exists
  have hzl : z ∉ L.lattice := by
    intro hmem
    exact hzc ⟨hmem, hz0⟩
  exact ⟨z, hzl, hzB⟩

/-- `z` and `℘[L](z)` are algebraically independent over `ℂ`. -/
theorem weierstrassP_alg_indep (L : PeriodPair) (P : MvPolynomial (Fin 2) ℂ) (hP : P ≠ 0) :
    ∃ z : ℂ, z ∉ L.lattice ∧
      MvPolynomial.eval (fun i : Fin 2 => if i = 0 then z else PeriodPair.weierstrassP L z) P ≠ 0 := by
  by_contra hcon
  push Not at hcon
  let Q : Polynomial (MvPolynomial (Fin 1) ℂ) := MvPolynomial.finSuccEquiv ℂ 1 P
  have hcons : ∀ (z w : ℂ),
      (fun i : Fin 2 => if i = 0 then z else w) = Fin.cons z (fun _ : Fin 1 => w) := by
    intro z w
    ext i
    fin_cases i <;> rfl
  have hcoeff_zero : ∀ (k : ℕ) (z₀ : ℂ), z₀ ∉ L.lattice →
      MvPolynomial.eval (fun _ : Fin 1 => PeriodPair.weierstrassP L z₀) (Q.coeff k) = 0 := by
    intro k z₀ hz₀
    have hpoly_zero : Polynomial.map (MvPolynomial.eval (fun _ : Fin 1 => PeriodPair.weierstrassP L z₀)) Q = 0 := by
      refine polynomial_eq_zero_of_unbounded_roots _ fun B => ?_
      have hω₁_pos : 0 < ‖L.ω₁‖ := norm_pos_iff.mpr (omega1_ne_zero L)
      obtain ⟨n, hn⟩ := exists_nat_gt ((B + ‖z₀‖) / ‖L.ω₁‖)
      refine ⟨z₀ + (n : ℂ) * L.ω₁, ?_, ?_⟩
      · have h1 : B + ‖z₀‖ < (n : ℝ) * ‖L.ω₁‖ := (div_lt_iff₀ hω₁_pos).mp hn
        have h2 : (n : ℝ) * ‖L.ω₁‖ - ‖z₀‖ ≤ ‖z₀ + (n : ℂ) * L.ω₁‖ := by
          have hsub := norm_sub_norm_le ((n : ℂ) * L.ω₁) (-z₀)
          simp only [norm_neg, Complex.norm_mul, Complex.norm_natCast, sub_neg_eq_add, add_comm] at hsub
          linarith
        linarith
      · have hnot : z₀ + (n : ℂ) * L.ω₁ ∉ L.lattice := by
          intro hmem
          have hsub := L.lattice.sub_mem hmem (nat_mul_omega1_mem_lattice L n)
          simp only [add_sub_cancel_right] at hsub
          exact hz₀ hsub
        have hev := hcon (z₀ + (n : ℂ) * L.ω₁) hnot
        rw [hcons] at hev
        rw [MvPolynomial.eval_eq_eval_mv_eval'] at hev
        have hper : PeriodPair.weierstrassP L (z₀ + (n : ℂ) * L.ω₁) = PeriodPair.weierstrassP L z₀ :=
          L.weierstrassP_add_coe z₀ ⟨(n : ℂ) * L.ω₁, nat_mul_omega1_mem_lattice L n⟩
        simpa [Q, hper] using hev
    have hkc := congrArg (fun q : Polynomial ℂ => q.coeff k) hpoly_zero
    simpa [Polynomial.coeff_map] using hkc
  have hQ_zero : Q = 0 := by
    by_contra hQne
    let k : ℕ := Q.natDegree
    have hlc : Q.coeff k ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQne
    let pk : Polynomial ℂ := MvPolynomial.uniqueAlgEquiv ℂ (Fin 1) (Q.coeff k)
    have hpk_zero : pk = 0 := by
      refine polynomial_eq_zero_of_unbounded_roots pk fun B => ?_
      obtain ⟨z₀, hz₀, hB⟩ := exists_notMem_lattice_norm_weierstrassP_gt L B
      refine ⟨PeriodPair.weierstrassP L z₀, hB, ?_⟩
      have hev := hcoeff_zero k z₀ hz₀
      change Polynomial.eval (PeriodPair.weierstrassP L z₀) pk = 0
      rw [show Polynomial.eval (PeriodPair.weierstrassP L z₀) pk =
          MvPolynomial.eval (fun _ : Fin 1 => PeriodPair.weierstrassP L z₀) (Q.coeff k) from
        MvPolynomial.eval₂_const_uniqueAlgEquiv]
      exact hev
    exact hlc ((MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).injective (hpk_zero.trans (map_zero _).symm))
  exact hP ((MvPolynomial.finSuccEquiv ℂ 1).injective hQ_zero)

end AlgebraicIndependence

section EllipticThetaConstruction

/-- The upper half-plane modular parameter associated to a `PeriodPair`, oriented so that
`0 < (ellipticTau L).im` always holds. -/
noncomputable def ellipticTau (L : PeriodPair) : ℂ :=
  if 0 < (L.ω₂ / L.ω₁).im then L.ω₂ / L.ω₁ else -(L.ω₂ / L.ω₁)

/-- The imaginary part of `L.ω₂ / L.ω₁` is nonzero because `L.ω₁, L.ω₂` are `ℝ`-linearly independent. -/
lemma ratio_im_ne_zero (L : PeriodPair) : (L.ω₂ / L.ω₁).im ≠ 0 := by
  intro him
  have hreal : L.ω₂ / L.ω₁ = ((L.ω₂ / L.ω₁).re : ℂ) := by
    apply Complex.ext <;> simp [him]
  have hrel : (L.ω₂ / L.ω₁).re • L.ω₁ + (-1 : ℝ) • L.ω₂ = 0 := by
    rw [Complex.real_smul, Complex.real_smul, ← hreal]
    have h1 := omega1_ne_zero L
    field_simp
    push_cast
    ring
  have hlin := LinearIndependent.pair_iff.mp L.indep (L.ω₂ / L.ω₁).re (-1) hrel
  norm_num at hlin

/-- The modular parameter `ellipticTau L` always lies in the upper half-plane. -/
lemma ellipticTau_im_pos (L : PeriodPair) : 0 < (ellipticTau L).im := by
  unfold ellipticTau
  split_ifs with h
  · exact h
  · have hne := ratio_im_ne_zero L
    have hlt : (L.ω₂ / L.ω₁).im < 0 := lt_of_le_of_ne (not_lt.mp h) hne
    simpa using neg_pos.mpr hlt

/-- The shifted Jacobi theta function that clears the double poles of `℘[L]` at every
lattice point while remaining periodic in `L.ω₁`. -/
noncomputable def ellipticTheta (L : PeriodPair) (z : ℂ) : ℂ :=
  jacobiTheta₂ ((1 + ellipticTau L) / 2 + z / L.ω₁) (ellipticTau L)

/-- `ellipticTheta L` is entire on `ℂ`. -/
theorem differentiable_ellipticTheta (L : PeriodPair) : Differentiable ℂ (ellipticTheta L) := by
  intro z
  have hτ := ellipticTau_im_pos L
  have hd : DifferentiableAt ℂ (jacobiTheta₂ · (ellipticTau L))
      ((1 + ellipticTau L) / 2 + z / L.ω₁) :=
    differentiableAt_jacobiTheta₂_fst _ hτ
  have haff : DifferentiableAt ℂ (fun w : ℂ => (1 + ellipticTau L) / 2 + w / L.ω₁) z := by
    fun_prop
  exact hd.comp z haff

/-- `ellipticTheta L` is analytic at every complex number. -/
lemma analyticAt_ellipticTheta (L : PeriodPair) (z : ℂ) :
    AnalyticAt ℂ (ellipticTheta L) z :=
  ((differentiable_ellipticTheta L).differentiableOn.analyticOnNhd isOpen_univ) z (Set.mem_univ z)

/-- Integer translation in the first variable of `jacobiTheta₂` is invariant. -/
lemma jacobiTheta2_add_int (z τ : ℂ) (m : ℤ) :
    jacobiTheta₂ (z + (m : ℂ)) τ = jacobiTheta₂ z τ := by
  refine tsum_congr fun n => ?_
  simp only [jacobiTheta₂_term, mul_add, Complex.exp_add]
  have h1 : Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (m : ℂ)) = 1 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (m : ℂ) =
        ((n * m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I (n * m)
  rw [h1, mul_one]

/-- Integer multiples of `τ` produce an explicit exponential multiplier for `jacobiTheta₂`. -/
lemma jacobiTheta2_add_int_mul_tau (z τ : ℂ) (k : ℤ) :
    jacobiTheta₂ (z + (k : ℂ) * τ) τ =
      Complex.exp (-Real.pi * Complex.I * ((k : ℂ) ^ 2 * τ + 2 * (k : ℂ) * z)) *
        jacobiTheta₂ z τ := by
  conv_rhs =>
    rw [jacobiTheta₂, ← tsum_mul_left, ← (Equiv.addRight k).tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [jacobiTheta₂_term, ← Complex.exp_add, Equiv.coe_addRight, Int.cast_add]
  congr 1
  ring

/-- The automorphy multiplier of `ellipticTheta L` under lattice translation by `m * ω₁ + n * ω₂`. -/
noncomputable def ellipticThetaMultiplier (L : PeriodPair) (n : ℤ) (z : ℂ) : ℂ :=
  let k : ℤ := if 0 < (L.ω₂ / L.ω₁).im then n else -n
  Complex.exp (-Real.pi * Complex.I *
    ((k : ℂ) ^ 2 * ellipticTau L + 2 * (k : ℂ) * ((1 + ellipticTau L) / 2 + z / L.ω₁)))

/-- `ellipticThetaMultiplier L n` is entire on `ℂ`. -/
lemma differentiable_ellipticThetaMultiplier (L : PeriodPair) (n : ℤ) :
    Differentiable ℂ (ellipticThetaMultiplier L n) := by
  unfold ellipticThetaMultiplier
  fun_prop

/-- Quasi-periodicity of `ellipticTheta L` under arbitrary lattice shifts `m * ω₁ + n * ω₂`. -/
lemma ellipticTheta_add_int_comb (L : PeriodPair) (z : ℂ) (m n : ℤ) :
    ellipticTheta L (z + ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂)) =
      ellipticThetaMultiplier L n z * ellipticTheta L z := by
  have hω₁ := omega1_ne_zero L
  unfold ellipticTheta ellipticThetaMultiplier
  dsimp only
  let k : ℤ := if 0 < (L.ω₂ / L.ω₁).im then n else -n
  have hshift : (1 + ellipticTau L) / 2 + (z + ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂)) / L.ω₁ =
      ((1 + ellipticTau L) / 2 + z / L.ω₁ + (k : ℂ) * ellipticTau L) + (m : ℂ) := by
    unfold ellipticTau
    split_ifs with h
    · simp only [k, h, ↓reduceIte]
      field_simp
      ring
    · simp only [k, h, ↓reduceIte, Int.cast_neg]
      field_simp
      ring
  rw [hshift, jacobiTheta2_add_int, jacobiTheta2_add_int_mul_tau]

/-- `ellipticTheta L` is strictly periodic with period `L.ω₁`. -/
theorem ellipticTheta_add_omega1 (L : PeriodPair) (z : ℂ) :
    ellipticTheta L (z + L.ω₁) = ellipticTheta L z := by
  have h := ellipticTheta_add_int_comb L z 1 0
  have hmult : ellipticThetaMultiplier L 0 z = 1 := by
    simp [ellipticThetaMultiplier]
  simpa [hmult] using h

/-- `ellipticTheta L` vanishes at `0`. -/
lemma ellipticTheta_zero (L : PeriodPair) : ellipticTheta L 0 = 0 := by
  unfold ellipticTheta
  rw [zero_div, add_zero]
  set τ := ellipticTau L
  set w := (1 + τ) / 2
  have hw_eq : -w + τ = w - 1 := by dsimp [w]; ring
  have h1 := jacobiTheta₂_add_left' (-w) τ
  rw [hw_eq, show w - 1 = w + ((-1 : ℤ) : ℂ) by push_cast; ring] at h1
  rw [jacobiTheta2_add_int w τ (-1), jacobiTheta₂_neg_left] at h1
  have hexp : Complex.exp (-Real.pi * Complex.I * (τ + 2 * -w)) = -1 := by
    have h2 : -Real.pi * Complex.I * (τ + 2 * -w) = Real.pi * Complex.I := by
      dsimp [w]
      ring
    rw [h2, Complex.exp_pi_mul_I]
  rw [hexp, neg_one_mul] at h1
  exact CharZero.eq_neg_self_iff.mp h1

/-- `ellipticTheta L` vanishes at every point of `L.lattice`. -/
theorem ellipticTheta_lattice_zero (L : PeriodPair) :
    ∀ l ∈ L.lattice, ellipticTheta L l = 0 := by
  intro l hl
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hl
  have h := ellipticTheta_add_int_comb L 0 m n
  rw [zero_add, ellipticTheta_zero L, mul_zero] at h
  exact h

/-- Half-shift identity for `jacobiTheta₂`: `θ(z, τ) + θ(z + 1/2, τ) = 2 θ(2z, 4τ)`. -/
private lemma jacobiTheta2_add_half (z τ : ℂ) (hτ : 0 < τ.im) :
    jacobiTheta₂ z τ + jacobiTheta₂ (z + 1 / 2) τ = 2 * jacobiTheta₂ (2 * z) (4 * τ) := by
  have hs1 : Summable (fun n : ℤ => jacobiTheta₂_term n z τ) :=
    (hasSum_jacobiTheta₂_term z hτ).summable
  have hs2 : Summable (fun n : ℤ => jacobiTheta₂_term n (z + 1 / 2) τ) :=
    (hasSum_jacobiTheta₂_term (z + 1 / 2) hτ).summable
  unfold jacobiTheta₂
  rw [← hs1.tsum_add hs2, ← tsum_mul_left]
  let f : ℤ → ℂ := fun n => jacobiTheta₂_term n z τ + jacobiTheta₂_term n (z + 1 / 2) τ
  change ∑' n : ℤ, f n = ∑' m : ℤ, 2 * jacobiTheta₂_term m (2 * z) (4 * τ)
  have hsup : Function.support f ⊆ Set.range (fun m : ℤ => 2 * m) := by
    intro n hn
    by_contra hnot
    apply hn
    rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exfalso
      exact hnot ⟨m, two_mul m⟩
    · have hterm : jacobiTheta₂_term (2 * m + 1) (z + 1 / 2) τ =
          -jacobiTheta₂_term (2 * m + 1) z τ := by
        unfold jacobiTheta₂_term
        have hre : 2 * Real.pi * Complex.I * ((2 * m + 1 : ℤ) : ℂ) * (z + 1 / 2) +
            Real.pi * Complex.I * ((2 * m + 1 : ℤ) : ℂ) ^ 2 * τ =
            (2 * Real.pi * Complex.I * ((2 * m + 1 : ℤ) : ℂ) * z +
              Real.pi * Complex.I * ((2 * m + 1 : ℤ) : ℂ) ^ 2 * τ) +
              (((m : ℂ) * (2 * Real.pi * Complex.I)) + Real.pi * Complex.I) := by
          push_cast
          ring
        simp only [hre, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I,
          mul_neg_one]
      dsimp only [f]
      rw [hterm, add_neg_cancel]
  have hinj : Function.Injective (fun m : ℤ => 2 * m) :=
    mul_right_injective₀ (by decide : (2 : ℤ) ≠ 0)
  rw [← hinj.tsum_eq hsup]
  refine tsum_congr fun m => ?_
  have heven : jacobiTheta₂_term (2 * m) (z + 1 / 2) τ = jacobiTheta₂_term (2 * m) z τ := by
    unfold jacobiTheta₂_term
    have hre : 2 * Real.pi * Complex.I * ((2 * m : ℤ) : ℂ) * (z + 1 / 2) +
        Real.pi * Complex.I * ((2 * m : ℤ) : ℂ) ^ 2 * τ =
        (2 * Real.pi * Complex.I * ((2 * m : ℤ) : ℂ) * z +
          Real.pi * Complex.I * ((2 * m : ℤ) : ℂ) ^ 2 * τ) +
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [hre, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hdouble : jacobiTheta₂_term (2 * m) z τ = jacobiTheta₂_term m (2 * z) (4 * τ) := by
    unfold jacobiTheta₂_term
    congr 1
    push_cast
    ring
  dsimp only [f]
  rw [heven, hdouble]
  ring

/-- For `1 ≤ σ.im`, `jacobiTheta₂ 0 σ ≠ 0`. -/
private lemma jacobiTheta2_zero_ne_zero_of_one_le_im {σ : ℂ} (hσ : 1 ≤ σ.im) :
    jacobiTheta₂ 0 σ ≠ 0 := by
  rw [← jacobiTheta_eq_jacobiTheta₂ σ]
  have him_pos : 0 < σ.im := by linarith
  have hbound := norm_jacobiTheta_sub_one_le him_pos
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hexp_ge : 4 < Real.exp (Real.pi * σ.im) := by
    have h1 := Real.add_one_le_exp (Real.pi * σ.im)
    have h2 : 3 < Real.pi * σ.im := by nlinarith
    linarith
  have hy_lt : Real.exp (-Real.pi * σ.im) < 1 / 4 := by
    rw [neg_mul, Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have hy_nonneg : 0 ≤ Real.exp (-Real.pi * σ.im) := (Real.exp_pos _).le
  have hlt_one : 2 / (1 - Real.exp (-Real.pi * σ.im)) * Real.exp (-Real.pi * σ.im) < 1 := by
    have hden : 0 < 1 - Real.exp (-Real.pi * σ.im) := by linarith
    rw [div_mul_eq_mul_div, div_lt_one hden]
    linarith
  intro h0
  rw [h0, zero_sub, norm_neg, norm_one] at hbound
  linarith

/-- For every `τ` with `0 < τ.im`, `jacobiTheta₂ (·) τ` is not identically zero. -/
private lemma exists_jacobiTheta2_ne_zero_aux :
    ∀ (k : ℕ) (τ : ℂ), 0 < τ.im → 1 ≤ (4 : ℝ) ^ k * τ.im →
      ∃ w : ℂ, jacobiTheta₂ w τ ≠ 0
  | 0, τ, _, h => ⟨0, jacobiTheta2_zero_ne_zero_of_one_le_im (by simpa using h)⟩
  | k + 1, τ, hτ, h => by
    have h4τ_pos : 0 < (4 * τ).im := by
      have : (4 * τ).im = 4 * τ.im := by simp
      linarith
    have h4τ_bound : 1 ≤ (4 : ℝ) ^ k * (4 * τ).im := by
      have him : (4 * τ).im = 4 * τ.im := by simp
      rw [him]
      have hpow : (4 : ℝ) ^ (k + 1) * τ.im = (4 : ℝ) ^ k * (4 * τ.im) := by
        rw [pow_succ]
        ring
      linarith
    obtain ⟨w, hw⟩ := exists_jacobiTheta2_ne_zero_aux k (4 * τ) h4τ_pos h4τ_bound
    have hid := jacobiTheta2_add_half (w / 2) τ hτ
    have hw2 : 2 * (w / 2) = w := by ring
    rw [hw2] at hid
    by_cases h1 : jacobiTheta₂ (w / 2) τ = 0
    · refine ⟨w / 2 + 1 / 2, fun h2 => hw ?_⟩
      rw [h1, h2, zero_add] at hid
      exact mul_eq_zero.mp hid.symm |>.resolve_left (by norm_num)
    · exact ⟨w / 2, h1⟩

/-- `ellipticTheta L` is not identically zero. -/
theorem exists_ellipticTheta_ne_zero (L : PeriodPair) :
    ∃ z : ℂ, ellipticTheta L z ≠ 0 := by
  have hτ := ellipticTau_im_pos L
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hτ
  have hk_bound : 1 ≤ (4 : ℝ) ^ k * (ellipticTau L).im := by
    have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    have h2 : (1 : ℝ) / ((k : ℝ) + 1) < (ellipticTau L).im := hk
    rw [div_lt_iff₀ (by linarith)] at h2
    have h4 : ∀ m : ℕ, (m : ℝ) + 1 ≤ (4 : ℝ) ^ m := by
      intro m
      induction m with
      | zero => norm_num
      | succ n ih =>
        have hpow : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        rw [Nat.cast_succ, pow_succ]
        nlinarith
    have h4k := h4 k
    nlinarith
  obtain ⟨w, hw⟩ := exists_jacobiTheta2_ne_zero_aux k (ellipticTau L) hτ hk_bound
  refine ⟨(w - (1 + ellipticTau L) / 2) * L.ω₁, ?_⟩
  have hω₁ := omega1_ne_zero L
  unfold ellipticTheta
  have harg : (1 + ellipticTau L) / 2 + (w - (1 + ellipticTau L) / 2) * L.ω₁ / L.ω₁ = w := by
    field_simp
    ring
  rwa [harg]

end EllipticThetaConstruction

section EllipticPsiConstruction

/-- The product `Θ(z)^2 * ℘[L](z)` extended across every lattice pole of `℘[L]` by `(Θ'(l))^2`. -/
noncomputable def ellipticPsi (L : PeriodPair) (z : ℂ) : ℂ :=
  letI := Classical.propDecidable
  if z ∈ L.lattice then (deriv (ellipticTheta L) z) ^ 2
  else (ellipticTheta L z) ^ 2 * PeriodPair.weierstrassP L z

/-- Away from `L.lattice`, `ellipticPsi L z = ellipticTheta L z ^ 2 * PeriodPair.weierstrassP L z`. -/
theorem ellipticPsi_of_notMem_lattice (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    ellipticPsi L z = ellipticTheta L z ^ 2 * PeriodPair.weierstrassP L z := by
  classical
  simp [ellipticPsi, hz]

/-- At any lattice point `l`, `ellipticPsi L l = (deriv (ellipticTheta L) l) ^ 2`. -/
lemma ellipticPsi_of_mem_lattice (L : PeriodPair) {l : ℂ} (hl : l ∈ L.lattice) :
    ellipticPsi L l = (deriv (ellipticTheta L) l) ^ 2 := by
  classical
  simp [ellipticPsi, hl]

/-- Local representation of `ellipticPsi L` around a lattice point `l₀` with no division by `(z - l₀)`. -/
private lemma ellipticPsi_eq_except_on_compl (L : PeriodPair) {l₀ z : ℂ}
    (hl₀ : l₀ ∈ L.lattice) (hz : z ∈ ((L.lattice : Set ℂ) \ {l₀})ᶜ) :
    ellipticPsi L z =
      (ellipticTheta L z) ^ 2 * (PeriodPair.weierstrassPExcept L l₀ z - 1 / l₀ ^ 2) +
        (dslope (ellipticTheta L) l₀ z) ^ 2 := by
  by_cases hzl₀ : z = l₀
  · subst hzl₀
    rw [ellipticPsi_of_mem_lattice L hl₀, ellipticTheta_lattice_zero L z hl₀, dslope_same]
    ring
  · have hzn : z ∉ L.lattice := by
      intro hmem
      exact hz ⟨hmem, hzl₀⟩
    rw [ellipticPsi_of_notMem_lattice L hzn]
    have hwp := L.weierstrassPExcept_add ⟨l₀, hl₀⟩ z
    have hds : (z - l₀) * dslope (ellipticTheta L) l₀ z = ellipticTheta L z := by
      simpa [smul_eq_mul] using sub_smul_dslope_of_zero (ellipticTheta_lattice_zero L l₀ hl₀) z
    rw [← hwp]
    calc
      ellipticTheta L z ^ 2 *
          (PeriodPair.weierstrassPExcept L l₀ z + (1 / (z - l₀) ^ 2 - 1 / l₀ ^ 2))
          = ellipticTheta L z ^ 2 * (PeriodPair.weierstrassPExcept L l₀ z - 1 / l₀ ^ 2) +
              ellipticTheta L z ^ 2 * (1 / (z - l₀) ^ 2) := by ring
      _ = ellipticTheta L z ^ 2 * (PeriodPair.weierstrassPExcept L l₀ z - 1 / l₀ ^ 2) +
              ((z - l₀) * dslope (ellipticTheta L) l₀ z) ^ 2 * (1 / (z - l₀) ^ 2) := by rw [hds]
      _ = ellipticTheta L z ^ 2 * (PeriodPair.weierstrassPExcept L l₀ z - 1 / l₀ ^ 2) +
              dslope (ellipticTheta L) l₀ z ^ 2 := by
            have hne : z - l₀ ≠ 0 := sub_ne_zero.mpr hzl₀
            field_simp

/-- `ellipticPsi L` is entire on `ℂ`. -/
theorem differentiable_ellipticPsi (L : PeriodPair) : Differentiable ℂ (ellipticPsi L) := by
  intro z
  by_cases hz : z ∈ L.lattice
  · let g : ℂ → ℂ := fun w =>
      (ellipticTheta L w) ^ 2 * (PeriodPair.weierstrassPExcept L z w - 1 / z ^ 2) +
        (dslope (ellipticTheta L) z w) ^ 2
    have hmem : (↑L.lattice \ {z})ᶜ ∈ 𝓝 z := L.compl_lattice_sdiff_singleton_mem_nhds z
    have heq : ellipticPsi L =ᶠ[𝓝 z] g := by
      filter_upwards [hmem] with w hw
      exact ellipticPsi_eq_except_on_compl L hz hw
    have hg_diff : DifferentiableAt ℂ g z := by
      have h1 : DifferentiableAt ℂ (ellipticTheta L) z := differentiable_ellipticTheta L z
      have h2 : DifferentiableAt ℂ (PeriodPair.weierstrassPExcept L z) z :=
        (L.differentiableOn_weierstrassPExcept z).differentiableAt hmem
      have h3 : DifferentiableAt ℂ (dslope (ellipticTheta L) z) z :=
        ((analyticAt_ellipticTheta L z).dslope z).differentiableAt
      exact ((h1.pow 2).mul (h2.sub_const _)).add (h3.pow 2)
    exact hg_diff.congr_of_eventuallyEq heq
  · let g : ℂ → ℂ := fun w => (ellipticTheta L w) ^ 2 * PeriodPair.weierstrassP L w
    have hmem : (↑L.lattice)ᶜ ∈ 𝓝 z := L.isClosed_lattice.isOpen_compl.mem_nhds hz
    have heq : ellipticPsi L =ᶠ[𝓝 z] g := by
      filter_upwards [hmem] with w hw
      exact ellipticPsi_of_notMem_lattice L hw
    have hg_diff : DifferentiableAt ℂ g z := by
      have h1 : DifferentiableAt ℂ (ellipticTheta L) z := differentiable_ellipticTheta L z
      have h2 : DifferentiableAt ℂ (PeriodPair.weierstrassP L) z :=
        L.differentiableOn_weierstrassP.differentiableAt hmem
      exact (h1.pow 2).mul h2
    exact hg_diff.congr_of_eventuallyEq heq

/-- Quasi-periodicity of `ellipticPsi L` under arbitrary lattice shifts `m * ω₁ + n * ω₂`. -/
lemma ellipticPsi_add_int_comb (L : PeriodPair) (z : ℂ) (m n : ℤ) :
    ellipticPsi L (z + ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂)) =
      (ellipticThetaMultiplier L n z) ^ 2 * ellipticPsi L z := by
  let l : ℂ := (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂
  have hl : l ∈ L.lattice := int_comb_mem_lattice L m n
  by_cases hz : z ∈ L.lattice
  · have hzl : z + l ∈ L.lattice := L.lattice.add_mem hz hl
    rw [ellipticPsi_of_mem_lattice L hzl, ellipticPsi_of_mem_lattice L hz]
    have hfun : (fun w : ℂ => ellipticTheta L (w + l)) =
        (fun w : ℂ => ellipticThetaMultiplier L n w * ellipticTheta L w) := by
      ext w
      exact ellipticTheta_add_int_comb L w m n
    have hderiv_lhs : deriv (fun w : ℂ => ellipticTheta L (w + l)) z =
        deriv (ellipticTheta L) (z + l) :=
      deriv_comp_add_const (ellipticTheta L) l z
    have hderiv_rhs : deriv (fun w : ℂ => ellipticThetaMultiplier L n w * ellipticTheta L w) z =
        ellipticThetaMultiplier L n z * deriv (ellipticTheta L) z := by
      have hmul := deriv_mul ((differentiable_ellipticThetaMultiplier L n) z)
        ((differentiable_ellipticTheta L) z)
      rw [ellipticTheta_lattice_zero L z hz, mul_zero, zero_add] at hmul
      exact hmul
    rw [hfun] at hderiv_lhs
    rw [← hderiv_lhs, hderiv_rhs, mul_pow]
  · have hzl : z + l ∉ L.lattice := by
      intro hmem
      exact hz (by simpa [l] using L.lattice.sub_mem hmem hl)
    rw [ellipticPsi_of_notMem_lattice L hzl, ellipticPsi_of_notMem_lattice L hz]
    have hwp : PeriodPair.weierstrassP L (z + l) = PeriodPair.weierstrassP L z :=
      L.weierstrassP_add_coe z ⟨l, hl⟩
    rw [hwp, ellipticTheta_add_int_comb L z m n, mul_pow]
    ring

end EllipticPsiConstruction

section OrderTwoGrowth

/-- Uniform bound for `‖ellipticThetaMultiplier L n z₀‖` when `z₀` is bounded and `n` is an
integer coordinate floor. -/
private lemma norm_ellipticThetaMultiplier_le (L : PeriodPair) {S₀ a : ℝ}
    {z z₀ : ℂ} (hz₀ : ‖(1 + ellipticTau L) / 2 + z₀ / L.ω₁‖ ≤ S₀)
    {n : ℤ} (hn : |(n : ℝ)| ≤ a * ‖z‖ + 1) :
    ‖ellipticThetaMultiplier L n z₀‖ ≤
      Real.exp ((2 * Real.pi * (‖ellipticTau L‖ + S₀) + Real.pi * S₀) +
        (2 * Real.pi * (‖ellipticTau L‖ + S₀) * a ^ 2) * ‖z‖ ^ 2) := by
  unfold ellipticThetaMultiplier
  dsimp only
  set k : ℤ := if 0 < (L.ω₂ / L.ω₁).im then n else -n
  rw [Complex.norm_exp, Real.exp_le_exp]
  have hre : (-Real.pi * Complex.I *
      ((k : ℂ) ^ 2 * ellipticTau L + 2 * (k : ℂ) * ((1 + ellipticTau L) / 2 + z₀ / L.ω₁))).re ≤
      ‖-Real.pi * Complex.I *
      ((k : ℂ) ^ 2 * ellipticTau L + 2 * (k : ℂ) * ((1 + ellipticTau L) / 2 + z₀ / L.ω₁))‖ :=
    Complex.re_le_norm _
  have hk_norm : ‖(k : ℂ)‖ = |(n : ℝ)| := by
    simp only [Complex.norm_intCast]
    dsimp [k]
    split_ifs <;> simp
  have hS₀ : 0 ≤ S₀ := (norm_nonneg _).trans hz₀
  have hnorm_le : ‖-Real.pi * Complex.I *
      ((k : ℂ) ^ 2 * ellipticTau L + 2 * (k : ℂ) * ((1 + ellipticTau L) / 2 + z₀ / L.ω₁))‖ ≤
      Real.pi * (|(n : ℝ)| ^ 2 * ‖ellipticTau L‖ + 2 * |(n : ℝ)| * S₀) := by
    rw [Complex.norm_mul, Complex.norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg Real.pi_pos.le]
    gcongr
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Complex.norm_mul, norm_pow, hk_norm]
    · rw [Complex.norm_mul, Complex.norm_mul, Complex.norm_ofNat, hk_norm]
      gcongr
  have h2k : 2 * |(n : ℝ)| ≤ |(n : ℝ)| ^ 2 + 1 := by
    nlinarith [sq_nonneg (|(n : ℝ)| - 1)]
  have hk_sq : |(n : ℝ)| ^ 2 ≤ 2 * a ^ 2 * ‖z‖ ^ 2 + 2 := by
    have hsq : |(n : ℝ)| ^ 2 ≤ (a * ‖z‖ + 1) ^ 2 := by
      have h0 : 0 ≤ |(n : ℝ)| := abs_nonneg _
      nlinarith
    have haux : (a * ‖z‖ + 1) ^ 2 ≤ 2 * a ^ 2 * ‖z‖ ^ 2 + 2 := by
      nlinarith [sq_nonneg (a * ‖z‖ - 1)]
    linarith
  have hstep1 : Real.pi * (|(n : ℝ)| ^ 2 * ‖ellipticTau L‖ + 2 * |(n : ℝ)| * S₀) ≤
      Real.pi * (‖ellipticTau L‖ + S₀) * |(n : ℝ)| ^ 2 + Real.pi * S₀ := by
    calc
      Real.pi * (|(n : ℝ)| ^ 2 * ‖ellipticTau L‖ + 2 * |(n : ℝ)| * S₀)
          ≤ Real.pi * (|(n : ℝ)| ^ 2 * ‖ellipticTau L‖ + (|(n : ℝ)| ^ 2 + 1) * S₀) := by gcongr
      _ = Real.pi * (‖ellipticTau L‖ + S₀) * |(n : ℝ)| ^ 2 + Real.pi * S₀ := by ring
  have hstep2 : Real.pi * (‖ellipticTau L‖ + S₀) * |(n : ℝ)| ^ 2 + Real.pi * S₀ ≤
      (2 * Real.pi * (‖ellipticTau L‖ + S₀) + Real.pi * S₀) +
        (2 * Real.pi * (‖ellipticTau L‖ + S₀) * a ^ 2) * ‖z‖ ^ 2 := by
    have hcoeff : 0 ≤ Real.pi * (‖ellipticTau L‖ + S₀) :=
      mul_nonneg Real.pi_pos.le (add_nonneg (norm_nonneg _) hS₀)
    nlinarith
  nlinarith

/-- Order-2 entire growth estimates for both `ellipticTheta L` and `ellipticPsi L`. -/
theorem ellipticTheta_and_ellipticPsi_growth (L : PeriodPair) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ z : ℂ,
      ‖ellipticTheta L z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖ ^ 2) ∧
      ‖ellipticPsi L z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖ ^ 2) := by
  let P : Set ℂ :=
    (fun p : ℝ × ℝ => (p.1 : ℂ) * L.ω₁ + (p.2 : ℂ) * L.ω₂) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1)
  have hP_compact : IsCompact P := by
    refine (isCompact_Icc.prod isCompact_Icc).image ?_
    fun_prop
  obtain ⟨M₀, hM₀⟩ := hP_compact.exists_bound_of_continuousOn
    (differentiable_ellipticTheta L).continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := hP_compact.exists_bound_of_continuousOn
    (differentiable_ellipticPsi L).continuous.continuousOn
  let M : ℝ := max 1 (max M₀ M₁)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hM_theta : ∀ w ∈ P, ‖ellipticTheta L w‖ ≤ M := fun w hw =>
    (hM₀ w hw).trans ((le_max_left M₀ M₁).trans (le_max_right 1 _))
  have hM_psi : ∀ w ∈ P, ‖ellipticPsi L w‖ ≤ M := fun w hw =>
    (hM₁ w hw).trans ((le_max_right M₀ M₁).trans (le_max_right 1 _))
  let c₀ : ℂ →L[ℝ] ℝ := (L.basis.coord 0).toContinuousLinearMap
  let c₁ : ℂ →L[ℝ] ℝ := (L.basis.coord 1).toContinuousLinearMap
  let R₀ : ℝ := ‖L.ω₁‖ + ‖L.ω₂‖
  let S₀ : ℝ := ‖(1 + ellipticTau L) / 2‖ + R₀ / ‖L.ω₁‖
  let a : ℝ := ‖c₁‖
  let B₁ : ℝ := 2 * Real.pi * (‖ellipticTau L‖ + S₀) + Real.pi * S₀
  let B₂ : ℝ := 2 * Real.pi * (‖ellipticTau L‖ + S₀) * a ^ 2
  have hB₁_nonneg : 0 ≤ B₁ := by
    have hR₀ : 0 ≤ R₀ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hS₀ : 0 ≤ S₀ := add_nonneg (norm_nonneg _) (div_nonneg hR₀ (norm_nonneg _))
    have h1 : 0 ≤ Real.pi * (‖ellipticTau L‖ + S₀) :=
      mul_nonneg Real.pi_pos.le (add_nonneg (norm_nonneg _) hS₀)
    have h2 : 0 ≤ Real.pi * S₀ := mul_nonneg Real.pi_pos.le hS₀
    dsimp [B₁]
    linarith
  have hB₂_nonneg : 0 ≤ B₂ := by
    have hR₀ : 0 ≤ R₀ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hS₀ : 0 ≤ S₀ := add_nonneg (norm_nonneg _) (div_nonneg hR₀ (norm_nonneg _))
    dsimp [B₂]
    positivity
  let C₁ : ℝ := M * Real.exp (2 * B₁)
  let C₂ : ℝ := max 1 (2 * B₂)
  refine ⟨C₁, C₂, mul_pos hM_pos (Real.exp_pos _), lt_of_lt_of_le zero_lt_one (le_max_left 1 _), ?_⟩
  intro z
  have hdecomp : z = (c₀ z : ℂ) * L.ω₁ + (c₁ z : ℂ) * L.ω₂ := by
    have hsum := L.basis.sum_repr z
    rw [Fin.sum_univ_two, L.basis_zero, L.basis_one] at hsum
    simpa [c₀, c₁, Complex.real_smul] using hsum.symm
  let m : ℤ := ⌊c₀ z⌋
  let n : ℤ := ⌊c₁ z⌋
  let u : ℝ := Int.fract (c₀ z)
  let v : ℝ := Int.fract (c₁ z)
  let z₀ : ℂ := (u : ℂ) * L.ω₁ + (v : ℂ) * L.ω₂
  have hz₀_mem : z₀ ∈ P :=
    ⟨(u, v), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩, rfl⟩
  have hz_eq : z = z₀ + ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂) := by
    have hu : (m : ℝ) + u = c₀ z := Int.floor_add_fract (c₀ z)
    have hv : (n : ℝ) + v = c₁ z := Int.floor_add_fract (c₁ z)
    conv_lhs => rw [hdecomp]
    rw [← hu, ← hv]
    push_cast
    dsimp [z₀]
    ring
  have hz₀_norm : ‖z₀‖ ≤ R₀ := by
    have hu_le : ‖(u : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg _)]
      exact (Int.fract_lt_one _).le
    have hv_le : ‖(v : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg _)]
      exact (Int.fract_lt_one _).le
    dsimp [z₀, R₀]
    calc
      ‖(u : ℂ) * L.ω₁ + (v : ℂ) * L.ω₂‖ ≤ ‖(u : ℂ) * L.ω₁‖ + ‖(v : ℂ) * L.ω₂‖ := norm_add_le _ _
      _ = ‖(u : ℂ)‖ * ‖L.ω₁‖ + ‖(v : ℂ)‖ * ‖L.ω₂‖ := by simp
      _ ≤ 1 * ‖L.ω₁‖ + 1 * ‖L.ω₂‖ := by gcongr
      _ = ‖L.ω₁‖ + ‖L.ω₂‖ := by ring
  have harg_le : ‖(1 + ellipticTau L) / 2 + z₀ / L.ω₁‖ ≤ S₀ := by
    dsimp [S₀]
    calc
      ‖(1 + ellipticTau L) / 2 + z₀ / L.ω₁‖ ≤ ‖(1 + ellipticTau L) / 2‖ + ‖z₀ / L.ω₁‖ :=
        norm_add_le _ _
      _ = ‖(1 + ellipticTau L) / 2‖ + ‖z₀‖ / ‖L.ω₁‖ := by simp
      _ ≤ ‖(1 + ellipticTau L) / 2‖ + R₀ / ‖L.ω₁‖ := by gcongr
  have hn_le : |(n : ℝ)| ≤ a * ‖z‖ + 1 := by
    have hc1 : |c₁ z| ≤ a * ‖z‖ := by
      simpa [a, Real.norm_eq_abs] using c₁.le_opNorm z
    have hfl1 : (n : ℝ) ≤ c₁ z := Int.floor_le (c₁ z)
    have hfl2 : c₁ z - 1 < (n : ℝ) := Int.sub_one_lt_floor (c₁ z)
    have hn_abs : |(n : ℝ)| ≤ |c₁ z| + 1 := abs_le.mpr ⟨by linarith [neg_abs_le (c₁ z)],
      by linarith [le_abs_self (c₁ z)]⟩
    linarith
  have hmult_le : ‖ellipticThetaMultiplier L n z₀‖ ≤ Real.exp (B₁ + B₂ * ‖z‖ ^ 2) :=
    norm_ellipticThetaMultiplier_le L harg_le hn_le
  have hexp_mono1 : Real.exp (B₁ + B₂ * ‖z‖ ^ 2) ≤ Real.exp (2 * B₁ + C₂ * ‖z‖ ^ 2) := by
    rw [Real.exp_le_exp]
    have hC₂ : 2 * B₂ ≤ C₂ := le_max_right 1 (2 * B₂)
    have hsq : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
    nlinarith
  have hexp_mono2 : Real.exp (2 * B₁ + 2 * B₂ * ‖z‖ ^ 2) ≤ Real.exp (2 * B₁ + C₂ * ‖z‖ ^ 2) := by
    rw [Real.exp_le_exp]
    have hC₂ : 2 * B₂ ≤ C₂ := le_max_right 1 (2 * B₂)
    have hsq : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
    nlinarith
  constructor
  · calc
      ‖ellipticTheta L z‖ = ‖ellipticTheta L (z₀ + ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂))‖ := by
        rw [← hz_eq]
      _ = ‖ellipticThetaMultiplier L n z₀‖ * ‖ellipticTheta L z₀‖ := by
        rw [ellipticTheta_add_int_comb, Complex.norm_mul]
      _ ≤ Real.exp (B₁ + B₂ * ‖z‖ ^ 2) * M := by
        gcongr
        exact hM_theta z₀ hz₀_mem
      _ ≤ Real.exp (2 * B₁ + C₂ * ‖z‖ ^ 2) * M := by gcongr
      _ = C₁ * Real.exp (C₂ * ‖z‖ ^ 2) := by
        rw [Real.exp_add]
        dsimp [C₁]
        ring
  · calc
      ‖ellipticPsi L z‖ = ‖ellipticPsi L (z₀ + ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂))‖ := by
        rw [← hz_eq]
      _ = ‖ellipticThetaMultiplier L n z₀‖ ^ 2 * ‖ellipticPsi L z₀‖ := by
        rw [ellipticPsi_add_int_comb, Complex.norm_mul, Complex.norm_pow]
      _ ≤ (Real.exp (B₁ + B₂ * ‖z‖ ^ 2)) ^ 2 * M := by
        gcongr
        exact hM_psi z₀ hz₀_mem
      _ = Real.exp (2 * B₁ + 2 * B₂ * ‖z‖ ^ 2) * M := by
        rw [← Real.exp_nat_mul]
        congr 2
        push_cast
        ring
      _ ≤ Real.exp (2 * B₁ + C₂ * ‖z‖ ^ 2) * M := by gcongr
      _ = C₁ * Real.exp (C₂ * ‖z‖ ^ 2) := by
        rw [Real.exp_add]
        dsimp [C₁]
        ring

end OrderTwoGrowth

section MainFoundationAndFactorization

/-- Combined three-conjunct foundation for Schneider's elliptic transcendence proof. -/
theorem schneider_elliptic_foundation :
    (∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ →
      PeriodPair.derivWeierstrassP L (L.ω₁ / 2) = 0 ∧
        IsAlgebraic ℚ (PeriodPair.weierstrassP L (L.ω₁ / 2))) ∧
    (∀ (L : PeriodPair) (P : MvPolynomial (Fin 2) ℂ), P ≠ 0 →
      ∃ z : ℂ, z ∉ L.lattice ∧
        MvPolynomial.eval (fun i : Fin 2 => if i = 0 then z else PeriodPair.weierstrassP L z) P ≠ 0) ∧
    (∀ L : PeriodPair, ∃ Θ Ψ : ℂ → ℂ,
      Differentiable ℂ Θ ∧ Differentiable ℂ Ψ ∧
      (∃ z, Θ z ≠ 0) ∧
      (∀ z, Θ (z + L.ω₁) = Θ z) ∧
      (∀ l ∈ L.lattice, Θ l = 0) ∧
      (∀ z, z ∉ L.lattice → Ψ z = Θ z ^ 2 * PeriodPair.weierstrassP L z) ∧
      (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ z : ℂ,
        ‖Θ z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖ ^ 2) ∧ ‖Ψ z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖ ^ 2))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro L hg₂ hg₃
    exact ⟨derivWeierstrassP_half_omega1 L, isAlgebraic_weierstrassP_half_omega1 L hg₂ hg₃⟩
  · intro L P hP
    exact weierstrassP_alg_indep L P hP
  · intro L
    refine ⟨ellipticTheta L, ellipticPsi L, differentiable_ellipticTheta L,
      differentiable_ellipticPsi L, exists_ellipticTheta_ne_zero L,
      ellipticTheta_add_omega1 L, ellipticTheta_lattice_zero L,
      fun z hz => ellipticPsi_of_notMem_lattice L hz,
      ellipticTheta_and_ellipticPsi_growth L⟩

/-- Iterated `dslope` preserves everywhere-analyticity on `ℂ`. -/
private lemma analyticAt_iterate_dslope (f : ℂ → ℂ) (z₀ : ℂ) (hf : ∀ z, AnalyticAt ℂ f z) :
    ∀ (n : ℕ) (z : ℂ), AnalyticAt ℂ ((Function.swap dslope z₀)^[n] f) z
  | 0, z => hf z
  | n + 1, z => by
    rw [Function.iterate_succ_apply']
    exact (analyticAt_iterate_dslope f z₀ hf n z).dslope z₀

/-- Direct finite-order factorization of `ellipticTheta L` at the half-period `L.ω₁ / 2`. -/
theorem ellipticTheta_half_period_factorization (L : PeriodPair) :
    ∃ (s : ℕ) (c : ℂ),
      c ≠ 0 ∧
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g (L.ω₁ / 2) = c ∧
        ∀ z, ellipticTheta L z = (z - L.ω₁ / 2) ^ s * g z := by
  let Θ : ℂ → ℂ := ellipticTheta L
  let z₀ : ℂ := L.ω₁ / 2
  obtain ⟨p, hp⟩ := analyticAt_ellipticTheta L z₀
  have hp_ne : p ≠ 0 := by
    intro hp0
    have hloc : ∀ᶠ z in 𝓝 z₀, Θ z = 0 := hp.locally_zero_iff.mpr hp0
    have han : AnalyticOnNhd ℂ Θ Set.univ :=
      (differentiable_ellipticTheta L).differentiableOn.analyticOnNhd isOpen_univ
    have heq := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ z₀) hloc
    obtain ⟨w, hw⟩ := exists_ellipticTheta_ne_zero L
    exact hw (heq (Set.mem_univ w))
  let s : ℕ := p.order
  let g : ℂ → ℂ := (Function.swap dslope z₀)^[s] Θ
  let c : ℂ := g z₀
  have hc_ne : c ≠ 0 := hp.iterate_dslope_fslope_ne_zero hp_ne
  have hg_diff : Differentiable ℂ g := fun z =>
    (analyticAt_iterate_dslope Θ z₀ (analyticAt_ellipticTheta L) s z).differentiableAt
  have hfac : ∀ z, Θ z = (z - z₀) ^ s * g z := fun z => by
    simpa [smul_eq_mul, s, g] using hp.eq_pow_order_mul_iterate_dslope z
  exact ⟨s, c, hc_ne, g, hg_diff, rfl, hfac⟩

/-- Finite-order vanishing factorization at the half-period `L.ω₁ / 2`. -/
theorem ellipticTheta_half_period_finite_order :
    ∀ L : PeriodPair, ∃ (Θ : ℂ → ℂ) (s : ℕ) (c : ℂ),
      Differentiable ℂ Θ ∧
      (∀ z, Θ (z + L.ω₁) = Θ z) ∧
      (∀ l ∈ L.lattice, Θ l = 0) ∧
      c ≠ 0 ∧
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g (L.ω₁ / 2) = c ∧
        ∀ z, Θ z = (z - L.ω₁ / 2) ^ s * g z := by
  intro L
  obtain ⟨s, c, hc, g, hg_diff, hgc, hfac⟩ := ellipticTheta_half_period_factorization L
  exact ⟨ellipticTheta L, s, c, differentiable_ellipticTheta L,
    ellipticTheta_add_omega1 L, ellipticTheta_lattice_zero L, hc, g, hg_diff, hgc, hfac⟩

end MainFoundationAndFactorization

section O3Controls

/-- O3 pole control: `℘[L]` is not continuous on `ℂ`, showing pole-clearing is necessary. -/
theorem o3_weierstrassP_not_continuous : ∀ L : PeriodPair, ¬ Continuous (PeriodPair.weierstrassP L) :=
  fun L h => L.not_continuousAt_weierstrassP 0 (zero_mem L.lattice) h.continuousAt

/-- O3 algebraic-dependence control: `(℘[L], ℘'[L])` are algebraically dependent over `ℂ`. -/
theorem o3_weierstrassP_and_deriv_alg_dependent :
    ∀ L : PeriodPair, ∃ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 ∧
      ∀ z : ℂ, z ∉ L.lattice →
        MvPolynomial.eval
          (fun i : Fin 2 =>
            if i = 0 then PeriodPair.weierstrassP L z else PeriodPair.derivWeierstrassP L z)
          P = 0 := by
  intro L
  let P : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.X 1 ^ 2 - 4 * MvPolynomial.X 0 ^ 3 +
      MvPolynomial.C L.g₂ * MvPolynomial.X 0 + MvPolynomial.C L.g₃
  refine ⟨P, ?_, ?_⟩
  · intro hP0
    have h1 := congrArg (MvPolynomial.eval (fun i : Fin 2 => if i = 0 then (0 : ℂ) else (1 : ℂ))) hP0
    have h2 := congrArg (MvPolynomial.eval (fun i : Fin 2 => if i = 0 then (0 : ℂ) else (0 : ℂ))) hP0
    simp [P] at h1 h2
    have : (1 : ℂ) = 0 := by linear_combination h1 - h2
    exact one_ne_zero this
  · intro z hz
    have hsq := L.derivWeierstrassP_sq z hz
    simp only [P, map_add, map_sub, map_mul, map_pow, map_ofNat, MvPolynomial.eval_X,
      MvPolynomial.eval_C, Fin.isValue]
    simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
    linear_combination hsq

end O3Controls

end

end PiTower.Staging.W17A3SchneiderEllipticFoundation
