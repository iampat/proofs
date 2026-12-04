import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Real.Irrational
import PiTower.Verified.Round8SchneiderLangCardBound
import PiTower.Verified.Round8EllipticValenceAndComplexMultiplication
import PiTower.Verified.Round8SchneiderLatticePeriods

/-
Schneider's theorem on the Weierstrass function and the exponential function, together with the
elliptic Gel'fond-Schneider theorem on `℘ (β * u)` for algebraic non-CM multipliers `β`, from the
one-variable Schneider-Lang cardinality bound and algebraic independence results.
-/

namespace PiTower.Staging.W23A3SchneiderEllipticExponential

open PiTower.Round8SchneiderLangCardBound
  (schneider_lang_card_bound isAlgebraic_derivWeierstrassP_of_isAlgebraic weierstrassP_nat_mul_mem)
open PiTower.Round8SchneiderEllipticFoundation
  (ellipticTheta ellipticPsi differentiable_ellipticTheta differentiable_ellipticPsi
   ellipticPsi_of_notMem_lattice ellipticTheta_and_ellipticPsi_growth exists_ellipticTheta_ne_zero
   isAlgebraic_weierstrassP_half_omega1 omega1_ne_zero ratio_im_ne_zero
   polynomial_eq_zero_of_unbounded_roots exists_notMem_lattice_norm_weierstrassP_gt)
open PiTower.Round8WeierstrassDifferentialRing
  (hasDerivAt_weierstrassP hasDerivAt_derivWeierstrassP isPreconnected_compl_lattice)
open PiTower.Round8SchneiderLatticePeriods (exists_periodPair_of_mem_lattice squarePeriodPair)
open PiTower.Round8EllipticValenceAndComplexMultiplication
  (exists_periodPair_algebraic_invariants_transcendental_periods derivWeierstrassP_eq_zero_iff
   o3_square_lattice_cm_identity countable_lattice cm_of_weierstrassP_alg_dep)
open PiTower.Round8WeierstrassAdditionAndDuplication (weierstrassP_two_mul)

/-- Two functions are algebraically independent over `ℂ` on `U` when the second one is unbounded on `U`
and the first one is unbounded on every fibre of the second one. -/
theorem alg_indep_of_unbounded_on_fibres (f g : ℂ → ℂ) (U : Set ℂ)
    (hfib : ∀ z₀ ∈ U, ∀ B : ℝ, ∃ z ∈ U, g z = g z₀ ∧ B < ‖f z‖)
    (hg : ∀ B : ℝ, ∃ z ∈ U, B < ‖g z‖)
    (P : MvPolynomial (Fin 2) ℂ) (hP : P ≠ 0) :
    ∃ z ∈ U, MvPolynomial.eval (fun i : Fin 2 => if i = 0 then f z else g z) P ≠ 0 := by
  by_contra hcon
  push Not at hcon
  let Q : Polynomial (MvPolynomial (Fin 1) ℂ) := MvPolynomial.finSuccEquiv ℂ 1 P
  have hcons : ∀ (z w : ℂ),
      (fun i : Fin 2 => if i = 0 then z else w) = Fin.cons z (fun _ : Fin 1 => w) := by
    intro z w
    ext i
    fin_cases i <;> rfl
  have hcoeff_zero : ∀ (k : ℕ) (z₀ : ℂ), z₀ ∈ U →
      MvPolynomial.eval (fun _ : Fin 1 => g z₀) (Q.coeff k) = 0 := by
    intro k z₀ hz₀
    have hpoly_zero : Polynomial.map (MvPolynomial.eval (fun _ : Fin 1 => g z₀)) Q = 0 := by
      refine polynomial_eq_zero_of_unbounded_roots _ fun B => ?_
      obtain ⟨z, hzU, hgz, hB⟩ := hfib z₀ hz₀ B
      refine ⟨f z, hB, ?_⟩
      have hev := hcon z hzU
      rw [hcons] at hev
      rw [MvPolynomial.eval_eq_eval_mv_eval'] at hev
      simpa [Q, hgz] using hev
    have hkc := congrArg (fun q : Polynomial ℂ => q.coeff k) hpoly_zero
    simpa [Polynomial.coeff_map] using hkc
  have hQ_zero : Q = 0 := by
    by_contra hQne
    let k : ℕ := Q.natDegree
    have hlc : Q.coeff k ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQne
    let pk : Polynomial ℂ := MvPolynomial.uniqueAlgEquiv ℂ (Fin 1) (Q.coeff k)
    have hpk_zero : pk = 0 := by
      refine polynomial_eq_zero_of_unbounded_roots pk fun B => ?_
      obtain ⟨z₀, hz₀, hB⟩ := hg B
      refine ⟨g z₀, hB, ?_⟩
      have hev := hcoeff_zero k z₀ hz₀
      change Polynomial.eval (g z₀) pk = 0
      rw [show Polynomial.eval (g z₀) pk =
          MvPolynomial.eval (fun _ : Fin 1 => g z₀) (Q.coeff k) from
        MvPolynomial.eval₂_const_uniqueAlgEquiv]
      exact hev
    exact hlc ((MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).injective (hpk_zero.trans (map_zero _).symm))
  exact hP ((MvPolynomial.finSuccEquiv ℂ 1).injective hQ_zero)

/-- For `γ ≠ 0` some lattice point `l` has `0 < (γ * l).re`. -/
theorem exists_lattice_point_mul_re_pos (L : PeriodPair) {γ : ℂ} (hγ : γ ≠ 0) :
    ∃ l : ℂ, l ∈ L.lattice ∧ 0 < (γ * l).re := by
  have key : (γ * L.ω₁).re ≠ 0 ∨ (γ * L.ω₂).re ≠ 0 := by
    by_contra hboth
    rcases not_or.mp hboth with ⟨h1_not, h2_not⟩
    have h1 : (γ * L.ω₁).re = 0 := not_ne_iff.mp h1_not
    have h2 : (γ * L.ω₂).re = 0 := not_ne_iff.mp h2_not
    have hdiv : (γ * L.ω₂) / (γ * L.ω₁) = L.ω₂ / L.ω₁ := mul_div_mul_left L.ω₂ L.ω₁ hγ
    have h1_im : γ * L.ω₁ = (γ * L.ω₁).im * Complex.I := by
      apply Complex.ext <;> simp [h1]
    have h2_im : γ * L.ω₂ = (γ * L.ω₂).im * Complex.I := by
      apply Complex.ext <;> simp [h2]
    have hrat_real : (L.ω₂ / L.ω₁).im = 0 := by
      rw [← hdiv, h1_im, h2_im, mul_div_mul_right _ _ Complex.I_ne_zero]
      have hcast : (((γ * L.ω₂).im : ℂ) / ((γ * L.ω₁).im : ℂ)) =
          ((((γ * L.ω₂).im / (γ * L.ω₁).im : ℝ) : ℂ)) := by push_cast; rfl
      rw [hcast, Complex.ofReal_im]
    exact ratio_im_ne_zero L hrat_real
  have hpm : ∀ l : ℂ, l ∈ L.lattice → (γ * l).re ≠ 0 → ∃ l' : ℂ, l' ∈ L.lattice ∧ 0 < (γ * l').re := by
    intro l hl hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨-l, L.lattice.neg_mem hl, ?_⟩
      rw [mul_neg, Complex.neg_re]
      linarith
    · exact ⟨l, hl, hgt⟩
  rcases key with h | h
  · exact hpm _ L.ω₁_mem_lattice h
  · exact hpm _ L.ω₂_mem_lattice h

/-- `exp (γ * z)` and `℘ z` are algebraically independent over `ℂ` for `γ ≠ 0`. -/
theorem exp_weierstrassP_alg_indep :
    ∀ (L : PeriodPair) (γ : ℂ), γ ≠ 0 → ∀ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 →
      ∃ z : ℂ, z ∉ L.lattice ∧ MvPolynomial.eval
        (fun j : Fin 2 => if j = 0 then Complex.exp (γ * z) else PeriodPair.weierstrassP L z) P ≠ 0 := by
  intro L γ hγ P hP
  obtain ⟨l, hl, hpos⟩ := exists_lattice_point_mul_re_pos L hγ
  have hfib : ∀ z₀ ∈ (L.lattice : Set ℂ)ᶜ, ∀ B : ℝ, ∃ z ∈ (L.lattice : Set ℂ)ᶜ,
      PeriodPair.weierstrassP L z = PeriodPair.weierstrassP L z₀ ∧ B < ‖Complex.exp (γ * z)‖ := by
    intro z₀ hz₀ B
    have hE : 0 < Real.exp ((γ * z₀).re) := Real.exp_pos _
    obtain ⟨n, hn⟩ := exists_nat_gt (B / (Real.exp ((γ * z₀).re) * (γ * l).re))
    have hnl : (n : ℂ) * l ∈ L.lattice := by
      have h := L.lattice.smul_mem (n : ℤ) hl
      simpa using h
    refine ⟨z₀ + (n : ℂ) * l, ?_, L.weierstrassP_add_coe z₀ ⟨(n : ℂ) * l, hnl⟩, ?_⟩
    · intro hmem
      have hsub := L.lattice.sub_mem hmem hnl
      simp only [add_sub_cancel_right] at hsub
      exact hz₀ hsub
    · rw [Complex.norm_exp]
      have hre : (γ * (z₀ + (n : ℂ) * l)).re = (γ * z₀).re + (n : ℝ) * (γ * l).re := by
        have h : γ * (z₀ + (n : ℂ) * l) = γ * z₀ + (n : ℂ) * (γ * l) := by ring
        have hn_re : ((n : ℂ) * (γ * l)).re = (n : ℝ) * (γ * l).re := by
          rw [show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
        rw [h, Complex.add_re, hn_re]
      rw [hre, Real.exp_add]
      have h1 : (n : ℝ) * (γ * l).re + 1 ≤ Real.exp ((n : ℝ) * (γ * l).re) := Real.add_one_le_exp _
      have h2 : B < (n : ℝ) * (Real.exp ((γ * z₀).re) * (γ * l).re) :=
        (div_lt_iff₀ (mul_pos hE hpos)).mp hn
      have h3 : Real.exp ((γ * z₀).re) * ((n : ℝ) * (γ * l).re + 1) ≤
          Real.exp ((γ * z₀).re) * Real.exp ((n : ℝ) * (γ * l).re) :=
        mul_le_mul_of_nonneg_left h1 hE.le
      nlinarith
  obtain ⟨z, hz, hne⟩ := alg_indep_of_unbounded_on_fibres (fun z => Complex.exp (γ * z))
    (PeriodPair.weierstrassP L) (L.lattice : Set ℂ)ᶜ hfib
    (fun B => by
      obtain ⟨z, hz, hB⟩ := exists_notMem_lattice_norm_weierstrassP_gt L B
      exact ⟨z, hz, hB⟩) P hP
  exact ⟨z, hz, hne⟩

/-- `℘ z` and `exp (β * z)` are algebraically independent over `ℂ` for `β ≠ 0`. -/
theorem weierstrassP_exp_alg_indep :
    ∀ (L : PeriodPair) (β : ℂ), β ≠ 0 → ∀ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 →
      ∃ z : ℂ, z ∉ L.lattice ∧ MvPolynomial.eval
        (fun j : Fin 2 => if j = 0 then PeriodPair.weierstrassP L z else Complex.exp (β * z)) P ≠ 0 := by
  intro L β hβ P hP
  have hinj : Function.Injective
      (MvPolynomial.rename (R := ℂ) (Equiv.swap (0 : Fin 2) 1)) :=
    MvPolynomial.rename_injective _ (Equiv.injective _)
  have hP' : MvPolynomial.rename (R := ℂ) (Equiv.swap (0 : Fin 2) 1) P ≠ 0 := fun h =>
    hP (hinj (h.trans (map_zero _).symm))
  obtain ⟨z, hz, hne⟩ := exp_weierstrassP_alg_indep L β hβ _ hP'
  refine ⟨z, hz, ?_⟩
  rw [MvPolynomial.eval_rename] at hne
  have hfun : ((fun j : Fin 2 => if j = 0 then Complex.exp (β * z) else PeriodPair.weierstrassP L z) ∘
      (Equiv.swap (0 : Fin 2) 1)) =
      (fun j : Fin 2 => if j = 0 then PeriodPair.weierstrassP L z else Complex.exp (β * z)) := by
    funext j
    fin_cases j <;> simp
  rwa [hfun] at hne

/-- Cardinality bound for distinct points off the lattice at which `℘`, `℘'` and `exp (β * ·)` take
values in one number field that contains `g₂` and `β`. -/
theorem exp_weierstrassP_card_le
    (hindep : ∀ (L : PeriodPair) (β : ℂ), β ≠ 0 → ∀ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 → ∃ z : ℂ, z ∉ L.lattice ∧ MvPolynomial.eval (fun j : Fin 2 => if j = 0 then PeriodPair.weierstrassP L z else Complex.exp (β * z)) P ≠ 0)
    (L : PeriodPair) (β : ℂ) (hβ0 : β ≠ 0) (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hg : L.g₂ ∈ K) (hβK : β ∈ K) (S : ℕ) (w : Fin S → ℂ) (hw : Function.Injective w)
    (hwU : ∀ r, w r ∉ L.lattice)
    (hK : ∀ r, PeriodPair.weierstrassP L (w r) ∈ K ∧ PeriodPair.derivWeierstrassP L (w r) ∈ K ∧
      Complex.exp (β * w r) ∈ K) :
    S ≤ (4 * Module.finrank ℚ K + 6) * 2 + 1 := by
  let Q : Fin 5 → MvPolynomial (Fin 5) ℤ := fun i =>
    if i = 0 then MvPolynomial.X 2 else if i = 1 then MvPolynomial.X 4 * MvPolynomial.X 1
    else if i = 2 then 6 * MvPolynomial.X 0 ^ 2 - MvPolynomial.X 3 else 0
  let f : Fin 5 → ℂ → ℂ := fun i z =>
    if i = 0 then PeriodPair.weierstrassP L z else if i = 1 then Complex.exp (β * z)
    else if i = 2 then PeriodPair.derivWeierstrassP L z else if i = 3 then L.g₂ / 2 else β
  have hODE : ∀ z ∈ (L.lattice : Set ℂ)ᶜ, ∀ i : Fin 5,
      HasDerivAt (f i) (MvPolynomial.aeval (fun j : Fin 5 => f j z) (Q i)) z := by
    intro z hz i
    fin_cases i
    · simpa [f, Q] using hasDerivAt_weierstrassP L hz
    · have h1 := ((hasDerivAt_id z).const_mul β).cexp
      simpa [f, Q, mul_comm] using h1
    · simpa [f, Q] using hasDerivAt_derivWeierstrassP L z hz
    · simpa [f, Q] using hasDerivAt_const z (L.g₂ / 2)
    · simpa [f, Q] using hasDerivAt_const z β
  have halg : ∀ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 → ∃ z ∈ (L.lattice : Set ℂ)ᶜ,
      MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f 0 z else f 1 z) P ≠ 0 := by
    intro P hP
    obtain ⟨z, hz, hne⟩ := hindep L β hβ0 P hP
    exact ⟨z, hz, by simpa [f] using hne⟩
  obtain ⟨C₁, C₂, hC₁, hC₂, hgr⟩ := ellipticTheta_and_ellipticPsi_growth L
  have hd1 : Differentiable ℂ (fun z : ℂ => Complex.exp (β * z)) := by fun_prop
  have hΘ : ∃ Θ Ψ₀ Ψ₁ : ℂ → ℂ, Differentiable ℂ Θ ∧ Differentiable ℂ Ψ₀ ∧ Differentiable ℂ Ψ₁ ∧
      (∃ z : ℂ, Θ z ≠ 0) ∧
      (∀ z ∈ (L.lattice : Set ℂ)ᶜ, Ψ₀ z = Θ z * f 0 z ∧ Ψ₁ z = Θ z * f 1 z) ∧
      ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ z : ℂ,
        ‖Θ z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖ ^ 2) ∧
        ‖Ψ₀ z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖ ^ 2) ∧
        ‖Ψ₁ z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖ ^ 2) := by
    refine ⟨fun z => ellipticTheta L z ^ 2, ellipticPsi L,
      fun z => ellipticTheta L z ^ 2 * Complex.exp (β * z),
      (differentiable_ellipticTheta L).pow 2, differentiable_ellipticPsi L,
      ((differentiable_ellipticTheta L).pow 2).mul hd1, ?_, ?_, ?_⟩
    · obtain ⟨z, hz⟩ := exists_ellipticTheta_ne_zero L
      exact ⟨z, pow_ne_zero 2 hz⟩
    · intro z hz
      refine ⟨?_, by simp [f]⟩
      simpa [f] using ellipticPsi_of_notMem_lattice L hz
    · have hB0 : 0 ≤ ‖β‖ := norm_nonneg β
      refine ⟨C₁ ^ 2 * Real.exp ‖β‖ + C₁, 2 * C₂ + ‖β‖, by positivity, by positivity, fun z => ?_⟩
      obtain ⟨hθ, hψ⟩ := hgr z
      set E : ℝ := Real.exp (C₂ * ‖z‖ ^ 2) with hE
      set F : ℝ := Real.exp (‖β‖ * ‖z‖ ^ 2) with hF
      set B : ℝ := Real.exp ‖β‖ with hB
      have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
      have hF1 : 1 ≤ F := Real.one_le_exp (by positivity)
      have hB1 : 1 ≤ B := Real.one_le_exp hB0
      have hEEF : Real.exp ((2 * C₂ + ‖β‖) * ‖z‖ ^ 2) = E * E * F := by
        rw [hE, hF, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rw [hEEF]
      have hθ0 : 0 ≤ ‖ellipticTheta L z‖ := norm_nonneg _
      have hθsq : ‖ellipticTheta L z‖ ^ 2 ≤ C₁ ^ 2 * (E * E) := by
        calc ‖ellipticTheta L z‖ ^ 2 ≤ (C₁ * E) ^ 2 := pow_le_pow_left₀ hθ0 hθ 2
          _ = C₁ ^ 2 * (E * E) := by ring
      have hEE : 0 ≤ E * E := by positivity
      have hC1sq : 0 ≤ C₁ ^ 2 := sq_nonneg _
      have hEEF_ge : E * E ≤ E * E * F := le_mul_of_one_le_right hEE hF1
      have hE_le : E ≤ E * E * F := by nlinarith
      have hexp_le : ‖Complex.exp (β * z)‖ ≤ B * F := by
        rw [Complex.norm_exp]
        have h1 : (β * z).re ≤ ‖β‖ * ‖z‖ := (Complex.re_le_norm _).trans (norm_mul_le β z)
        have h2 : ‖β‖ * ‖z‖ ≤ ‖β‖ + ‖β‖ * ‖z‖ ^ 2 := by
          nlinarith [norm_nonneg z, sq_nonneg (‖z‖ - 1)]
        calc Real.exp (β * z).re ≤ Real.exp (‖β‖ + ‖β‖ * ‖z‖ ^ 2) := Real.exp_le_exp.mpr (h1.trans h2)
          _ = B * F := by rw [Real.exp_add]
      have hBF1 : 1 ≤ B * F := one_le_mul_of_one_le_of_one_le hB1 hF1
      have hmain : C₁ ^ 2 * (E * E) * (B * F) ≤ (C₁ ^ 2 * B + C₁) * (E * E * F) := by
        have : 0 ≤ C₁ * (E * E * F) := by positivity
        nlinarith
      refine ⟨?_, ?_, ?_⟩
      · rw [norm_pow]
        calc ‖ellipticTheta L z‖ ^ 2 ≤ C₁ ^ 2 * (E * E) := hθsq
          _ ≤ C₁ ^ 2 * (E * E) * (B * F) := le_mul_of_one_le_right (by positivity) hBF1
          _ ≤ (C₁ ^ 2 * B + C₁) * (E * E * F) := hmain
      · calc ‖ellipticPsi L z‖ ≤ C₁ * E := hψ
          _ ≤ C₁ * (E * E * F) := mul_le_mul_of_nonneg_left hE_le hC₁.le
          _ ≤ (C₁ ^ 2 * B + C₁) * (E * E * F) := by
              have : 0 ≤ C₁ ^ 2 * B * (E * E * F) := by positivity
              nlinarith
      · rw [norm_mul, norm_pow]
        calc ‖ellipticTheta L z‖ ^ 2 * ‖Complex.exp (β * z)‖
            ≤ C₁ ^ 2 * (E * E) * (B * F) :=
              mul_le_mul hθsq hexp_le (norm_nonneg _) (by positivity)
          _ ≤ (C₁ ^ 2 * B + C₁) * (E * E * F) := hmain
  have hwK : ∀ (r : Fin S) (i : Fin 5), f i (w r) ∈ K := by
    intro r i
    have h2 : (2 : ℂ) ∈ K := by simp
    fin_cases i
    · exact (hK r).1
    · exact (hK r).2.2
    · exact (hK r).2.1
    · exact K.div_mem hg h2
    · exact hβK
  exact schneider_lang_card_bound K 3 2 S (by norm_num) Q f (L.lattice : Set ℂ)ᶜ
    L.isClosed_lattice.isOpen_compl (isPreconnected_compl_lattice L) hODE halg hΘ w hw
    (fun r => hwU r) hwK

/-- Schneider's theorem on `℘` and the exponential function, from the algebraic independence of
`℘ z` and `exp (β * z)`: at a point off the lattice where `℘` is algebraic, `exp (β * u)` is
transcendental for every nonzero algebraic `β`. -/
theorem schneider_exp_weierstrassP_of_alg_indep :
    (∀ (L : PeriodPair) (β : ℂ), β ≠ 0 → ∀ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 → ∃ z : ℂ, z ∉ L.lattice ∧ MvPolynomial.eval (fun j : Fin 2 => if j = 0 then PeriodPair.weierstrassP L z else Complex.exp (β * z)) P ≠ 0) → ∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ → ∀ β : ℂ, IsAlgebraic ℚ β → β ≠ 0 → ∀ u : ℂ, u ∉ L.lattice → IsAlgebraic ℚ (PeriodPair.weierstrassP L u) → Transcendental ℚ (Complex.exp (β * u)) := by
  intro hindep L hg₂ hg₃ β hβ hβ0 u hu hp hexp
  have hq := isAlgebraic_derivWeierstrassP_of_isAlgebraic L hg₂ hg₃ u hu hp
  let G : Set ℂ := {L.g₂, β, PeriodPair.weierstrassP L u, PeriodPair.derivWeierstrassP L u,
    Complex.exp (β * u)}
  have hfin : FiniteDimensional ℚ (IntermediateField.adjoin ℚ G) :=
    IntermediateField.finiteDimensional_adjoin fun x hx => by
      simp only [G, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      exacts [hg₂.isIntegral, hβ.isIntegral, hp.isIntegral, hq.isIntegral, hexp.isIntegral]
  have hmem : ∀ x ∈ G, x ∈ IntermediateField.adjoin ℚ G :=
    fun x hx => IntermediateField.subset_adjoin ℚ _ hx
  have h1 : L.g₂ ∈ IntermediateField.adjoin ℚ G := hmem _ (by simp [G])
  have h2 : β ∈ IntermediateField.adjoin ℚ G := hmem _ (by simp [G])
  have h4 : PeriodPair.weierstrassP L u ∈ IntermediateField.adjoin ℚ G := hmem _ (by simp [G])
  have h5 : PeriodPair.derivWeierstrassP L u ∈ IntermediateField.adjoin ℚ G := hmem _ (by simp [G])
  have h6 : Complex.exp (β * u) ∈ IntermediateField.adjoin ℚ G := hmem _ (by simp [G])
  have hu0 : u ≠ 0 := fun h => hu (h ▸ L.lattice.zero_mem)
  by_cases htor : ∀ k : ℕ, 1 ≤ k → (k : ℂ) * u ∉ L.lattice
  · let w : Fin ((4 * Module.finrank ℚ (IntermediateField.adjoin ℚ G) + 6) * 2 + 2) → ℂ :=
      fun r => ((r.val + 1 : ℕ) : ℂ) * u
    have hw_inj : Function.Injective w := by
      intro a b hab
      have h := mul_right_cancel₀ hu0 hab
      have h' : a.val + 1 = b.val + 1 := by exact_mod_cast h
      exact Fin.ext (by omega)
    have hb := exp_weierstrassP_card_le hindep L β hβ0 (IntermediateField.adjoin ℚ G) h1 h2 _ w hw_inj
      (fun r => htor (r.val + 1) (by omega)) (fun r => by
        obtain ⟨hP, hQ'⟩ := weierstrassP_nat_mul_mem L _ u h1 h4 h5 htor (r.val + 1) (by omega)
        refine ⟨hP, hQ', ?_⟩
        show Complex.exp (β * (((r.val + 1 : ℕ) : ℂ) * u)) ∈ IntermediateField.adjoin ℚ G
        rw [show β * (((r.val + 1 : ℕ) : ℂ) * u) = ((r.val + 1 : ℕ) : ℂ) * (β * u) by ring,
          Complex.exp_nat_mul]
        exact pow_mem h6 _)
    omega
  · push Not at htor
    obtain ⟨m, hm, hml⟩ := htor
    have hm0 : (m : ℂ) ≠ 0 := by
      have : 0 < m := hm
      exact_mod_cast this.ne'
    have hl0 : (m : ℂ) * u ≠ 0 := mul_ne_zero hm0 hu0
    have hnl : ∀ n : ℕ, (n : ℂ) * ((m : ℂ) * u) ∈ L.lattice := fun n => by
      have := L.lattice.nsmul_mem hml n
      rwa [nsmul_eq_mul] at this
    let w : Fin ((4 * Module.finrank ℚ (IntermediateField.adjoin ℚ G) + 6) * 2 + 2) → ℂ :=
      fun r => u + ((r.val : ℕ) : ℂ) * ((m : ℂ) * u)
    have hw_inj : Function.Injective w := by
      intro a b hab
      have h := mul_right_cancel₀ hl0 (add_left_cancel hab)
      have h' : a.val = b.val := by exact_mod_cast h
      exact Fin.ext h'
    have hb := exp_weierstrassP_card_le hindep L β hβ0 (IntermediateField.adjoin ℚ G) h1 h2 _ w hw_inj
      (fun r hmem' => hu (by
        have := L.lattice.sub_mem hmem' (hnl r.val)
        simpa [w] using this)) (fun r => by
        refine ⟨?_, ?_, ?_⟩
        · show PeriodPair.weierstrassP L (u + ((r.val : ℕ) : ℂ) * ((m : ℂ) * u)) ∈ _
          rw [L.weierstrassP_add_coe u ⟨_, hnl r.val⟩]
          exact h4
        · show PeriodPair.derivWeierstrassP L (u + ((r.val : ℕ) : ℂ) * ((m : ℂ) * u)) ∈ _
          rw [L.derivWeierstrassP_add_coe u ⟨_, hnl r.val⟩]
          exact h5
        · show Complex.exp (β * (u + ((r.val : ℕ) : ℂ) * ((m : ℂ) * u))) ∈ _
          rw [show β * (u + ((r.val : ℕ) : ℂ) * ((m : ℂ) * u)) =
            ((1 + r.val * m : ℕ) : ℂ) * (β * u) by push_cast; ring, Complex.exp_nat_mul]
          exact pow_mem h6 _)
    omega

/-- From the theorem on `℘` and `exp`: `exp (β * l)` is transcendental at every nonzero lattice point. -/
theorem transcendental_exp_mul_lattice_point_of_statement :
    (∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ → ∀ β : ℂ, IsAlgebraic ℚ β → β ≠ 0 → ∀ u : ℂ, u ∉ L.lattice → IsAlgebraic ℚ (PeriodPair.weierstrassP L u) → Transcendental ℚ (Complex.exp (β * u))) → ∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ → ∀ β : ℂ, IsAlgebraic ℚ β → β ≠ 0 → ∀ l : ℂ, l ∈ L.lattice → l ≠ 0 → Transcendental ℚ (Complex.exp (β * l)) := by
  intro hS L hg₂ hg₃ β hβ hβ0 l hl hl0 halg
  obtain ⟨L', c, hc, hlc, -, hg2', hg3'⟩ := exists_periodPair_of_mem_lattice L l hl hl0
  have hg₂' : IsAlgebraic ℚ L'.g₂ := by rw [hg2']; exact hg₂
  have hg₃' : IsAlgebraic ℚ L'.g₃ := by rw [hg3']; exact hg₃
  have hp : IsAlgebraic ℚ (PeriodPair.weierstrassP L' (L'.ω₁ / 2)) :=
    isAlgebraic_weierstrassP_half_omega1 L' hg₂' hg₃'
  refine hS L' hg₂' hg₃' β hβ hβ0 _ L'.ω₁_div_two_notMem_lattice hp ?_
  have hpow : Complex.exp (β * l) = Complex.exp (β * (L'.ω₁ / 2)) ^ (2 * c) := by
    rw [← Complex.exp_nat_mul, hlc]
    congr 1
    push_cast
    ring
  rw [hpow] at halg
  exact IsAlgebraic.of_pow (n := 2 * c) (by omega) halg

/-- From the theorem on `℘` and `exp`: `π / l` is transcendental at every nonzero lattice point. -/
theorem transcendental_pi_div_lattice_point_of_statement :
    (∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ → ∀ β : ℂ, IsAlgebraic ℚ β → β ≠ 0 → ∀ u : ℂ, u ∉ L.lattice → IsAlgebraic ℚ (PeriodPair.weierstrassP L u) → Transcendental ℚ (Complex.exp (β * u))) → ∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ → ∀ l : ℂ, l ∈ L.lattice → l ≠ 0 → Transcendental ℚ ((Real.pi : ℂ) / l) := by
  intro hS L hg₂ hg₃ l hl hl0 halg
  have h2 : IsAlgebraic ℚ (2 : ℂ) := by
    simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (2 : ℚ)
  have hI : IsAlgebraic ℚ Complex.I := by
    refine IsAlgebraic.of_pow (n := 2) (by norm_num) ?_
    rw [Complex.I_sq]
    exact isAlgebraic_one.neg
  have hβ : IsAlgebraic ℚ (2 * ((Real.pi : ℂ) / l) * Complex.I) := (h2.mul halg).mul hI
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hβ0 : 2 * ((Real.pi : ℂ) / l) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (div_ne_zero hpi hl0)) Complex.I_ne_zero
  refine transcendental_exp_mul_lattice_point_of_statement hS L hg₂ hg₃ _ hβ hβ0 l hl hl0 ?_
  have harg : 2 * ((Real.pi : ℂ) / l) * Complex.I * l = 2 * Real.pi * Complex.I := by
    field_simp
  rw [harg, Complex.exp_two_pi_mul_I]
  exact isAlgebraic_one

/-- Schneider's theorem on `℘` and the exponential function: at a point off the lattice where `℘` is
algebraic, `exp (β * u)` is transcendental for every nonzero algebraic `β`. -/
theorem schneider_exp_weierstrassP_transcendental :
    ∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ → ∀ β : ℂ, IsAlgebraic ℚ β → β ≠ 0 →
      ∀ u : ℂ, u ∉ L.lattice → IsAlgebraic ℚ (PeriodPair.weierstrassP L u) →
        Transcendental ℚ (Complex.exp (β * u)) :=
  schneider_exp_weierstrassP_of_alg_indep weierstrassP_exp_alg_indep

/-- `exp (γ * u)` and `℘ u` are not both algebraic, for nonzero algebraic `γ` and `u` off the lattice. -/
theorem exp_and_weierstrassP_not_both_algebraic :
    ∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ →
      ∀ γ u : ℂ, γ ≠ 0 → IsAlgebraic ℚ γ → u ∉ L.lattice →
        ¬ (IsAlgebraic ℚ (Complex.exp (γ * u)) ∧ IsAlgebraic ℚ (PeriodPair.weierstrassP L u)) :=
  fun L h2 h3 γ u hγ0 hγ hu h => schneider_exp_weierstrassP_transcendental L h2 h3 γ hγ hγ0 u hu h.2 h.1

/-- `exp (β * l)` is transcendental at every nonzero lattice point `l`, for nonzero algebraic `β`. -/
theorem transcendental_exp_mul_lattice_point :
    ∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ → ∀ β : ℂ, IsAlgebraic ℚ β → β ≠ 0 →
      ∀ l : ℂ, l ∈ L.lattice → l ≠ 0 → Transcendental ℚ (Complex.exp (β * l)) :=
  transcendental_exp_mul_lattice_point_of_statement schneider_exp_weierstrassP_transcendental

/-- `π / l` is transcendental at every nonzero lattice point `l`. -/
theorem transcendental_pi_div_lattice_point :
    ∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ →
      ∀ l : ℂ, l ∈ L.lattice → l ≠ 0 → Transcendental ℚ ((Real.pi : ℂ) / l) :=
  transcendental_pi_div_lattice_point_of_statement schneider_exp_weierstrassP_transcendental

/-- A period pair with algebraic invariants for which `π / ω₁` is transcendental exists. -/
theorem exists_periodPair_transcendental_pi_div_omega1 :
    ∃ L : PeriodPair, IsAlgebraic ℚ L.g₂ ∧ IsAlgebraic ℚ L.g₃ ∧
      Transcendental ℚ ((Real.pi : ℂ) / L.ω₁) := by
  obtain ⟨L, h2, h3, -⟩ := exists_periodPair_algebraic_invariants_transcendental_periods
  exact ⟨L, h2, h3, transcendental_pi_div_lattice_point L h2 h3 L.ω₁ L.ω₁_mem_lattice (omega1_ne_zero L)⟩

/-- O3 control: the factor must be algebraic. Without that hypothesis the statement fails: with the factor
`2 π i / ω₁` the value at `ω₁ / 2` is `-1`. -/
theorem o3_schneider_exp_weierstrassP_needs_isAlgebraic_factor :
    ¬ (∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ → ∀ β : ℂ, β ≠ 0 → ∀ u : ℂ, u ∉ L.lattice → IsAlgebraic ℚ (PeriodPair.weierstrassP L u) → Transcendental ℚ (Complex.exp (β * u))) := by
  intro h
  obtain ⟨L, hg₂, hg₃, -⟩ := exists_periodPair_algebraic_invariants_transcendental_periods
  have hω := omega1_ne_zero L
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hβ0 : 2 * (Real.pi : ℂ) * Complex.I / L.ω₁ ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero) hω
  refine h L hg₂ hg₃ _ hβ0 (L.ω₁ / 2) L.ω₁_div_two_notMem_lattice
    (isAlgebraic_weierstrassP_half_omega1 L hg₂ hg₃) ?_
  have harg : 2 * (Real.pi : ℂ) * Complex.I / L.ω₁ * (L.ω₁ / 2) = Real.pi * Complex.I := by
    field_simp
  rw [harg, Complex.exp_pi_mul_I]
  exact isAlgebraic_one.neg

/-- O3 control: the factor must be nonzero. -/
theorem o3_exp_zero_mul_isAlgebraic :
    ∀ u : ℂ, IsAlgebraic ℚ (Complex.exp (0 * u)) := by
  intro u
  rw [zero_mul, Complex.exp_zero]
  exact isAlgebraic_one

/-- O3 control: an integer factor keeps the value algebraic (duplication formula), so the factor must
not be a multiplier of the lattice. -/
theorem o3_weierstrassP_two_mul_isAlgebraic :
    ∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ → ∀ u : ℂ, u ∉ L.lattice → (2 : ℂ) * u ∉ L.lattice → IsAlgebraic ℚ (PeriodPair.weierstrassP L u) → IsAlgebraic ℚ (PeriodPair.weierstrassP L ((2 : ℂ) * u)) := by
  intro L hg₂ hg₃ u hu h2u hp
  have hq := isAlgebraic_derivWeierstrassP_of_isAlgebraic L hg₂ hg₃ u hu hp
  have hq0 : PeriodPair.derivWeierstrassP L u ≠ 0 :=
    (derivWeierstrassP_eq_zero_iff L u hu).not.mpr h2u
  have hd := weierstrassP_two_mul L u hu h2u
  have hval : PeriodPair.weierstrassP L ((2 : ℂ) * u) =
      (6 * PeriodPair.weierstrassP L u ^ 2 - L.g₂ / 2) ^ 2 /
        (4 * PeriodPair.derivWeierstrassP L u ^ 2) - 2 * PeriodPair.weierstrassP L u := by
    rw [eq_sub_iff_add_eq, eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hq0))]
    linear_combination hd
  have h2 : IsAlgebraic ℚ (2 : ℂ) := by
    simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (2 : ℚ)
  have h4 : IsAlgebraic ℚ (4 : ℂ) := by
    simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (4 : ℚ)
  have h6 : IsAlgebraic ℚ (6 : ℂ) := by
    simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (6 : ℚ)
  rw [hval]
  simp only [div_eq_mul_inv]
  exact ((((h6.mul (hp.pow 2)).sub (hg₂.mul h2.inv)).pow 2).mul ((h4.mul (hq.pow 2)).inv)).sub (h2.mul hp)

/-- O3 control: on the square lattice the complex multiplier `i` keeps the value algebraic. -/
theorem o3_square_lattice_mul_I_isAlgebraic :
    ∀ u : ℂ, IsAlgebraic ℚ (PeriodPair.weierstrassP squarePeriodPair u) → IsAlgebraic ℚ (PeriodPair.weierstrassP squarePeriodPair (Complex.I * u)) := by
  intro u h
  rw [o3_square_lattice_cm_identity u]
  exact h.neg

section Stage2

open Filter Topology

/-- The set of points off a period lattice whose image under multiplication by a nonzero complex
number also avoids the lattice is open and preconnected. -/
theorem isOpen_and_isPreconnected_compl_lattice_and_smul :
    ∀ (L : PeriodPair) (β : ℂ), β ≠ 0 → IsOpen {z : ℂ | z ∉ L.lattice ∧ β * z ∉ L.lattice} ∧ IsPreconnected {z : ℂ | z ∉ L.lattice ∧ β * z ∉ L.lattice} := by
  intro L β hβ
  refine ⟨L.isClosed_lattice.isOpen_compl.inter
    (L.isClosed_lattice.isOpen_compl.preimage (continuous_const.mul continuous_id)), ?_⟩
  have hcount : ((L.lattice : Set ℂ) ∪ (fun z : ℂ => β * z) ⁻¹' (L.lattice : Set ℂ)).Countable :=
    (countable_lattice L).union ((countable_lattice L).preimage fun _ _ h => mul_left_cancel₀ hβ h)
  have heq : {z : ℂ | z ∉ L.lattice ∧ β * z ∉ L.lattice} =
      ((L.lattice : Set ℂ) ∪ (fun z : ℂ => β * z) ⁻¹' (L.lattice : Set ℂ))ᶜ := by
    ext z
    simp
  rw [heq]
  exact (Set.Countable.isConnected_compl_of_one_lt_rank (by simp : 1 < Module.rank ℝ ℂ) hcount).isPreconnected

/-- Cardinality bound for distinct points at which `℘ z`, `℘ (β * z)` and their derivatives take
values in one number field containing `g₂` and `β`, when `β` is not a CM multiplier. -/
theorem weierstrassP_mul_card_le
    (L : PeriodPair) (β : ℂ) (hβ0 : β ≠ 0)
    (hnoCM : ¬ ∃ m : ℕ, 1 ≤ m ∧ ∀ l ∈ L.lattice, (m : ℂ) * β * l ∈ L.lattice)
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hg : L.g₂ ∈ K) (hβK : β ∈ K) (S : ℕ) (w : Fin S → ℂ) (hw : Function.Injective w)
    (hwU : ∀ r, w r ∉ L.lattice ∧ β * w r ∉ L.lattice)
    (hK : ∀ r, PeriodPair.weierstrassP L (w r) ∈ K ∧
      PeriodPair.weierstrassP L (β * w r) ∈ K ∧
      PeriodPair.derivWeierstrassP L (w r) ∈ K ∧
      PeriodPair.derivWeierstrassP L (β * w r) ∈ K) :
    S ≤ (4 * Module.finrank ℚ K + 6) * 2 + 1 := by
  let U : Set ℂ := {z : ℂ | z ∉ L.lattice ∧ β * z ∉ L.lattice}
  obtain ⟨hUo, hUp⟩ := isOpen_and_isPreconnected_compl_lattice_and_smul L β hβ0
  let Q : Fin 6 → MvPolynomial (Fin 6) ℤ := fun i =>
    if i = 0 then MvPolynomial.X 2
    else if i = 1 then MvPolynomial.X 5 * MvPolynomial.X 3
    else if i = 2 then 6 * MvPolynomial.X 0 ^ 2 - MvPolynomial.X 4
    else if i = 3 then MvPolynomial.X 5 * (6 * MvPolynomial.X 1 ^ 2 - MvPolynomial.X 4)
    else 0
  let f : Fin 6 → ℂ → ℂ := fun i z =>
    if i = 0 then PeriodPair.weierstrassP L z
    else if i = 1 then PeriodPair.weierstrassP L (β * z)
    else if i = 2 then PeriodPair.derivWeierstrassP L z
    else if i = 3 then PeriodPair.derivWeierstrassP L (β * z)
    else if i = 4 then L.g₂ / 2
    else β
  have hODE : ∀ z ∈ U, ∀ i : Fin 6,
      HasDerivAt (f i) (MvPolynomial.aeval (fun j : Fin 6 => f j z) (Q i)) z := by
    intro z hz i
    have hmul : HasDerivAt (fun w : ℂ => β * w) β z := by
      simpa using (hasDerivAt_id' z).const_mul β
    fin_cases i
    · simpa [f, Q] using hasDerivAt_weierstrassP L hz.1
    · have h1 : HasDerivAt (fun w => PeriodPair.weierstrassP L (β * w))
          (β * PeriodPair.derivWeierstrassP L (β * z)) z :=
        ((hasDerivAt_weierstrassP L hz.2).comp z hmul).congr_deriv (by ring)
      refine h1.congr_deriv ?_
      simp [f, Q]
    · simpa [f, Q] using hasDerivAt_derivWeierstrassP L z hz.1
    · have h3 : HasDerivAt (fun w => PeriodPair.derivWeierstrassP L (β * w))
          (β * (6 * PeriodPair.weierstrassP L (β * z) ^ 2 - L.g₂ / 2)) z :=
        ((hasDerivAt_derivWeierstrassP L (β * z) hz.2).comp z hmul).congr_deriv (by ring)
      refine h3.congr_deriv ?_
      simp [f, Q]
    · simpa [f, Q] using hasDerivAt_const z (L.g₂ / 2)
    · simpa [f, Q] using hasDerivAt_const z β
  have halg : ∀ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 → ∃ z ∈ U,
      MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f 0 z else f 1 z) P ≠ 0 := by
    intro P hP
    by_contra hcon
    push Not at hcon
    exact hnoCM (cm_of_weierstrassP_alg_dep L β P hP fun z hz1 hz2 => by
      simpa [f] using hcon z ⟨hz1, hz2⟩)
  obtain ⟨C₁, C₂, hC₁, hC₂, hgr⟩ := ellipticTheta_and_ellipticPsi_growth L
  have hd_θ : Differentiable ℂ (ellipticTheta L) := differentiable_ellipticTheta L
  have hd_θb : Differentiable ℂ (fun z : ℂ => ellipticTheta L (β * z)) :=
    hd_θ.comp ((differentiable_const β).mul differentiable_id)
  have hd_ψ : Differentiable ℂ (ellipticPsi L) := differentiable_ellipticPsi L
  have hd_ψb : Differentiable ℂ (fun z : ℂ => ellipticPsi L (β * z)) :=
    hd_ψ.comp ((differentiable_const β).mul differentiable_id)
  have hΘ : ∃ Θ Ψ₀ Ψ₁ : ℂ → ℂ, Differentiable ℂ Θ ∧ Differentiable ℂ Ψ₀ ∧ Differentiable ℂ Ψ₁ ∧
      (∃ z : ℂ, Θ z ≠ 0) ∧
      (∀ z ∈ U, Ψ₀ z = Θ z * f 0 z ∧ Ψ₁ z = Θ z * f 1 z) ∧
      ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧ ∀ z : ℂ,
        ‖Θ z‖ ≤ K₁ * Real.exp (K₂ * ‖z‖ ^ 2) ∧
        ‖Ψ₀ z‖ ≤ K₁ * Real.exp (K₂ * ‖z‖ ^ 2) ∧
        ‖Ψ₁ z‖ ≤ K₁ * Real.exp (K₂ * ‖z‖ ^ 2) := by
    refine ⟨fun z => ellipticTheta L z ^ 2 * ellipticTheta L (β * z) ^ 2,
      fun z => ellipticPsi L z * ellipticTheta L (β * z) ^ 2,
      fun z => ellipticTheta L z ^ 2 * ellipticPsi L (β * z),
      (hd_θ.pow 2).mul (hd_θb.pow 2), hd_ψ.mul (hd_θb.pow 2), (hd_θ.pow 2).mul hd_ψb,
      ?_, ?_, ?_⟩
    · by_contra hzero
      push Not at hzero
      obtain ⟨z₁, hz₁⟩ := exists_ellipticTheta_ne_zero L
      have hne_nhds : ∀ᶠ z in 𝓝 z₁, ellipticTheta L z ^ 2 ≠ 0 :=
        (hd_θ.continuous.pow 2).continuousAt.eventually_ne (pow_ne_zero 2 hz₁)
      have hzero_nhds : (fun z : ℂ => ellipticTheta L (β * z)) =ᶠ[𝓝 z₁] 0 := by
        filter_upwards [hne_nhds] with z hnz
        have hmul0 : ellipticTheta L z ^ 2 * ellipticTheta L (β * z) ^ 2 = 0 := hzero z
        by_contra hne
        exact pow_ne_zero 2 hne ((mul_eq_zero.mp hmul0).resolve_left hnz)
      have han : AnalyticOnNhd ℂ (fun z : ℂ => ellipticTheta L (β * z)) Set.univ :=
        hd_θb.differentiableOn.analyticOnNhd isOpen_univ
      have hall := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (Set.mem_univ z₁) hzero_nhds
      have hval : ellipticTheta L (β * (β⁻¹ * z₁)) = 0 := hall (Set.mem_univ (β⁻¹ * z₁))
      rw [mul_inv_cancel_left₀ hβ0 z₁] at hval
      exact hz₁ hval
    · intro z hz
      refine ⟨?_, ?_⟩
      · dsimp only
        rw [ellipticPsi_of_notMem_lattice L hz.1]
        simp [f]
        ring
      · dsimp only
        rw [ellipticPsi_of_notMem_lattice L hz.2]
        simp [f]
        ring
    · let D₁ : ℝ := max 1 C₁
      have hD₁_ge1 : 1 ≤ D₁ := le_max_left 1 C₁
      have hC₁_le : C₁ ≤ D₁ := le_max_right 1 C₁
      have hD₁_pos : 0 < D₁ := lt_of_lt_of_le zero_lt_one hD₁_ge1
      have hpair : ∀ v : ℂ,
          ‖ellipticTheta L v ^ 2‖ ≤ D₁ ^ 2 * Real.exp (2 * C₂ * ‖v‖ ^ 2) ∧
          ‖ellipticPsi L v‖ ≤ D₁ ^ 2 * Real.exp (2 * C₂ * ‖v‖ ^ 2) := by
        intro v
        obtain ⟨hθv, hψv⟩ := hgr v
        have hE1 : 1 ≤ Real.exp (C₂ * ‖v‖ ^ 2) := Real.one_le_exp (by positivity)
        have hE2 : Real.exp (2 * C₂ * ‖v‖ ^ 2) =
            Real.exp (C₂ * ‖v‖ ^ 2) * Real.exp (C₂ * ‖v‖ ^ 2) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hE2]
        refine ⟨?_, ?_⟩
        · rw [norm_pow]
          calc ‖ellipticTheta L v‖ ^ 2 ≤ (C₁ * Real.exp (C₂ * ‖v‖ ^ 2)) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hθv 2
            _ ≤ (D₁ * Real.exp (C₂ * ‖v‖ ^ 2)) ^ 2 := by
                gcongr
            _ = D₁ ^ 2 * (Real.exp (C₂ * ‖v‖ ^ 2) * Real.exp (C₂ * ‖v‖ ^ 2)) := by ring
        · have hC₁_sq : C₁ ≤ D₁ ^ 2 := by nlinarith
          have hE_le : Real.exp (C₂ * ‖v‖ ^ 2) ≤
              Real.exp (C₂ * ‖v‖ ^ 2) * Real.exp (C₂ * ‖v‖ ^ 2) :=
            le_mul_of_one_le_right (Real.exp_pos _).le hE1
          calc ‖ellipticPsi L v‖ ≤ C₁ * Real.exp (C₂ * ‖v‖ ^ 2) := hψv
            _ ≤ D₁ ^ 2 * (Real.exp (C₂ * ‖v‖ ^ 2) * Real.exp (C₂ * ‖v‖ ^ 2)) :=
              mul_le_mul hC₁_sq hE_le (Real.exp_pos _).le (by positivity)
      refine ⟨D₁ ^ 4, 2 * C₂ + 2 * C₂ * ‖β‖ ^ 2, by positivity, by positivity, fun z => ?_⟩
      obtain ⟨hθ1, hψ1⟩ := hpair z
      obtain ⟨hθ2, hψ2⟩ := hpair (β * z)
      have hprod_exp : (D₁ ^ 2 * Real.exp (2 * C₂ * ‖z‖ ^ 2)) *
          (D₁ ^ 2 * Real.exp (2 * C₂ * ‖β * z‖ ^ 2)) =
          D₁ ^ 4 * Real.exp ((2 * C₂ + 2 * C₂ * ‖β‖ ^ 2) * ‖z‖ ^ 2) := by
        rw [norm_mul, mul_pow, mul_mul_mul_comm, ← Real.exp_add]
        congr 1
        · ring
        · congr 1
          ring
      refine ⟨?_, ?_, ?_⟩
      · rw [norm_mul]
        exact (mul_le_mul hθ1 hθ2 (norm_nonneg _) (by positivity)).trans_eq hprod_exp
      · rw [norm_mul]
        exact (mul_le_mul hψ1 hθ2 (norm_nonneg _) (by positivity)).trans_eq hprod_exp
      · rw [norm_mul]
        exact (mul_le_mul hθ1 hψ2 (norm_nonneg _) (by positivity)).trans_eq hprod_exp
  have hwK : ∀ (r : Fin S) (i : Fin 6), f i (w r) ∈ K := by
    intro r i
    have h2 : (2 : ℂ) ∈ K := by simp
    fin_cases i
    · exact (hK r).1
    · exact (hK r).2.1
    · exact (hK r).2.2.1
    · exact (hK r).2.2.2
    · exact K.div_mem hg h2
    · exact hβK
  exact schneider_lang_card_bound K 4 2 S (by norm_num) Q f U hUo hUp hODE halg hΘ w hw hwU hwK

/-- Elliptic Gel'fond-Schneider theorem: for a period lattice with algebraic invariants, an algebraic
non-CM multiplier `β`, and a point `u` off the lattice with non-torsion `β * u`, if `℘ u` is
algebraic then `℘ (β * u)` is transcendental. -/
theorem schneider_weierstrassP_mul_transcendental :
    ∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ →
      ∀ β : ℂ, IsAlgebraic ℚ β →
        (¬ ∃ m : ℕ, 1 ≤ m ∧ ∀ l ∈ L.lattice, (m : ℂ) * β * l ∈ L.lattice) →
        ∀ u : ℂ, u ∉ L.lattice →
          (∀ k : ℕ, 1 ≤ k → (k : ℂ) * (β * u) ∉ L.lattice) →
          IsAlgebraic ℚ (PeriodPair.weierstrassP L u) →
          Transcendental ℚ (PeriodPair.weierstrassP L (β * u)) := by
  intro L hg₂ hg₃ β hβ hnoCM u hu hβu hp hβp
  have hβ0 : β ≠ 0 := by
    intro h0
    apply hnoCM
    refine ⟨1, le_rfl, fun l _ => ?_⟩
    simp [h0]
  have hβu_not : β * u ∉ L.lattice := by simpa using hβu 1 le_rfl
  have hq := isAlgebraic_derivWeierstrassP_of_isAlgebraic L hg₂ hg₃ u hu hp
  have hβq := isAlgebraic_derivWeierstrassP_of_isAlgebraic L hg₂ hg₃ (β * u) hβu_not hβp
  let G : Set ℂ :=
    {L.g₂, β, PeriodPair.weierstrassP L u, PeriodPair.derivWeierstrassP L u,
      PeriodPair.weierstrassP L (β * u), PeriodPair.derivWeierstrassP L (β * u)}
  have hfin : FiniteDimensional ℚ (IntermediateField.adjoin ℚ G) :=
    IntermediateField.finiteDimensional_adjoin fun x hx => by
      simp only [G, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [hg₂.isIntegral, hβ.isIntegral, hp.isIntegral, hq.isIntegral,
        hβp.isIntegral, hβq.isIntegral]
  have hmem : ∀ x ∈ G, x ∈ IntermediateField.adjoin ℚ G :=
    fun x hx => IntermediateField.subset_adjoin ℚ _ hx
  have h1 : L.g₂ ∈ IntermediateField.adjoin ℚ G := hmem _ (by simp [G])
  have h2 : β ∈ IntermediateField.adjoin ℚ G := hmem _ (by simp [G])
  have h3 : PeriodPair.weierstrassP L u ∈ IntermediateField.adjoin ℚ G := hmem _ (by simp [G])
  have h4 : PeriodPair.derivWeierstrassP L u ∈ IntermediateField.adjoin ℚ G := hmem _ (by simp [G])
  have h5 : PeriodPair.weierstrassP L (β * u) ∈ IntermediateField.adjoin ℚ G :=
    hmem _ (by simp [G])
  have h6 : PeriodPair.derivWeierstrassP L (β * u) ∈ IntermediateField.adjoin ℚ G :=
    hmem _ (by simp [G])
  have hu0 : u ≠ 0 := fun h => hu (h ▸ L.lattice.zero_mem)
  by_cases htor : ∀ k : ℕ, 1 ≤ k → (k : ℂ) * u ∉ L.lattice
  · let w : Fin ((4 * Module.finrank ℚ (IntermediateField.adjoin ℚ G) + 6) * 2 + 2) → ℂ :=
      fun r => ((r.val + 1 : ℕ) : ℂ) * u
    have hw_inj : Function.Injective w := by
      intro a b hab
      have h := mul_right_cancel₀ hu0 hab
      have h' : a.val + 1 = b.val + 1 := by exact_mod_cast h
      exact Fin.ext (by omega)
    have hb := weierstrassP_mul_card_le L β hβ0 hnoCM (IntermediateField.adjoin ℚ G) h1 h2 _ w
      hw_inj
      (fun r => ⟨htor (r.val + 1) (by omega), by
        rw [show β * (((r.val + 1 : ℕ) : ℂ) * u) = ((r.val + 1 : ℕ) : ℂ) * (β * u) by ring]
        exact hβu (r.val + 1) (by omega)⟩)
      (fun r => by
        obtain ⟨hP, hQ'⟩ := weierstrassP_nat_mul_mem L _ u h1 h3 h4 htor (r.val + 1) (by omega)
        obtain ⟨hβP, hβQ'⟩ :=
          weierstrassP_nat_mul_mem L _ (β * u) h1 h5 h6 hβu (r.val + 1) (by omega)
        have harg : β * (((r.val + 1 : ℕ) : ℂ) * u) = ((r.val + 1 : ℕ) : ℂ) * (β * u) := by ring
        refine ⟨hP, ?_, hQ', ?_⟩
        · show PeriodPair.weierstrassP L (β * (((r.val + 1 : ℕ) : ℂ) * u)) ∈
              IntermediateField.adjoin ℚ G
          rw [harg]
          exact hβP
        · show PeriodPair.derivWeierstrassP L (β * (((r.val + 1 : ℕ) : ℂ) * u)) ∈
              IntermediateField.adjoin ℚ G
          rw [harg]
          exact hβQ')
    omega
  · push Not at htor
    obtain ⟨m, hm, hml⟩ := htor
    have hm0 : (m : ℂ) ≠ 0 := by
      have : 0 < m := hm
      exact_mod_cast this.ne'
    have hl0 : (m : ℂ) * u ≠ 0 := mul_ne_zero hm0 hu0
    have hnl : ∀ n : ℕ, (n : ℂ) * ((m : ℂ) * u) ∈ L.lattice := fun n => by
      have := L.lattice.nsmul_mem hml n
      rwa [nsmul_eq_mul] at this
    let w : Fin ((4 * Module.finrank ℚ (IntermediateField.adjoin ℚ G) + 6) * 2 + 2) → ℂ :=
      fun r => u + ((r.val : ℕ) : ℂ) * ((m : ℂ) * u)
    have hw_inj : Function.Injective w := by
      intro a b hab
      have h := mul_right_cancel₀ hl0 (add_left_cancel hab)
      have h' : a.val = b.val := by exact_mod_cast h
      exact Fin.ext h'
    have hb := weierstrassP_mul_card_le L β hβ0 hnoCM (IntermediateField.adjoin ℚ G) h1 h2 _ w
      hw_inj
      (fun r => ⟨fun hmem' => hu (by
        have := L.lattice.sub_mem hmem' (hnl r.val)
        simpa [w] using this), by
        rw [show β * (u + ((r.val : ℕ) : ℂ) * ((m : ℂ) * u)) =
          ((1 + r.val * m : ℕ) : ℂ) * (β * u) by push_cast; ring]
        exact hβu (1 + r.val * m) (by omega)⟩)
      (fun r => by
        obtain ⟨hβP, hβQ'⟩ :=
          weierstrassP_nat_mul_mem L _ (β * u) h1 h5 h6 hβu (1 + r.val * m) (by omega)
        have harg : β * (u + ((r.val : ℕ) : ℂ) * ((m : ℂ) * u)) =
            ((1 + r.val * m : ℕ) : ℂ) * (β * u) := by
          push_cast
          ring
        refine ⟨?_, ?_, ?_, ?_⟩
        · show PeriodPair.weierstrassP L (u + ((r.val : ℕ) : ℂ) * ((m : ℂ) * u)) ∈
              IntermediateField.adjoin ℚ G
          rw [L.weierstrassP_add_coe u ⟨_, hnl r.val⟩]
          exact h3
        · show PeriodPair.weierstrassP L (β * (u + ((r.val : ℕ) : ℂ) * ((m : ℂ) * u))) ∈
              IntermediateField.adjoin ℚ G
          rw [harg]
          exact hβP
        · show PeriodPair.derivWeierstrassP L (u + ((r.val : ℕ) : ℂ) * ((m : ℂ) * u)) ∈
              IntermediateField.adjoin ℚ G
          rw [L.derivWeierstrassP_add_coe u ⟨_, hnl r.val⟩]
          exact h4
        · show PeriodPair.derivWeierstrassP L (β * (u + ((r.val : ℕ) : ℂ) * ((m : ℂ) * u))) ∈
              IntermediateField.adjoin ℚ G
          rw [harg]
          exact hβQ')
    omega

/-- At a half-period `ω₁ / 2` of a period pair with algebraic invariants, `℘ (β * (ω₁ / 2))` is
transcendental whenever `β` is an algebraic non-CM multiplier and `β * (ω₁ / 2)` is non-torsion. -/
theorem transcendental_weierstrassP_mul_half_omega1 :
    ∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ →
      ∀ β : ℂ, IsAlgebraic ℚ β →
        (¬ ∃ m : ℕ, 1 ≤ m ∧ ∀ l ∈ L.lattice, (m : ℂ) * β * l ∈ L.lattice) →
        (∀ k : ℕ, 1 ≤ k → (k : ℂ) * (β * (L.ω₁ / 2)) ∉ L.lattice) →
        Transcendental ℚ (PeriodPair.weierstrassP L (β * (L.ω₁ / 2))) :=
  fun L hg₂ hg₃ β hβ hnoCM hβu =>
    schneider_weierstrassP_mul_transcendental L hg₂ hg₃ β hβ hnoCM (L.ω₁ / 2)
      L.ω₁_div_two_notMem_lattice hβu (isAlgebraic_weierstrassP_half_omega1 L hg₂ hg₃)

private lemma real_mul_sqrt_two_mul_omega1_notMem_lattice (L : PeriodPair) (q : ℚ) (hq : q ≠ 0) :
    ((q : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) * L.ω₁ ∉ L.lattice := by
  intro hmem
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hmem
  have hrel : ((q : ℝ) * Real.sqrt 2 - (a : ℝ)) • L.ω₁ + (-(b : ℝ)) • L.ω₂ = 0 := by
    rw [Complex.real_smul, Complex.real_smul]
    push_cast
    linear_combination -hab
  have hlin :=
    LinearIndependent.pair_iff.mp L.indep ((q : ℝ) * Real.sqrt 2 - (a : ℝ)) (-(b : ℝ)) hrel
  have hzero : (q : ℝ) * Real.sqrt 2 - (a : ℝ) = 0 := hlin.1
  apply irrational_sqrt_two
  refine ⟨(a : ℚ) / q, ?_⟩
  push_cast
  rw [div_eq_iff (by exact_mod_cast hq)]
  linarith

/-- There exists a period pair with algebraic invariants `g₂, g₃` for which
`℘ (√2 * (ω₁ / 2))` is transcendental over `ℚ`. -/
theorem exists_periodPair_transcendental_weierstrassP_sqrt_two_mul_half_omega1 :
    ∃ L : PeriodPair, IsAlgebraic ℚ L.g₂ ∧ IsAlgebraic ℚ L.g₃ ∧
      Transcendental ℚ (PeriodPair.weierstrassP L (((Real.sqrt 2 : ℝ) : ℂ) * (L.ω₁ / 2))) := by
  obtain ⟨L, hg₂, hg₃, -⟩ := exists_periodPair_algebraic_invariants_transcendental_periods
  have hsqrt : IsAlgebraic ℚ (((Real.sqrt 2 : ℝ) : ℂ)) := by
    refine IsAlgebraic.of_pow (n := 2) (by norm_num) ?_
    have hsq : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hsq]
    exact isAlgebraic_natCast 2
  have hnoCM : ¬ ∃ m : ℕ, 1 ≤ m ∧ ∀ l ∈ L.lattice,
      (m : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) * l ∈ L.lattice := by
    rintro ⟨m, hm, hm_mem⟩
    have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hbad := real_mul_sqrt_two_mul_omega1_notMem_lattice L (m : ℚ) hm0
    apply hbad
    have hmul := hm_mem L.ω₁ L.ω₁_mem_lattice
    simpa [mul_assoc] using hmul
  have hnonTor : ∀ k : ℕ, 1 ≤ k →
      (k : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ) * (L.ω₁ / 2)) ∉ L.lattice := by
    intro k hk hmem
    have hk0 : (k : ℚ) / 2 ≠ 0 := div_ne_zero (by exact_mod_cast (by omega : k ≠ 0)) (by norm_num)
    apply real_mul_sqrt_two_mul_omega1_notMem_lattice L ((k : ℚ) / 2) hk0
    have harg : (((k : ℚ) / 2 : ℚ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) * L.ω₁ =
        (k : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ) * (L.ω₁ / 2)) := by
      push_cast
      ring
    rwa [harg]
  exact ⟨L, hg₂, hg₃, transcendental_weierstrassP_mul_half_omega1 L hg₂ hg₃ _ hsqrt hnoCM hnonTor⟩

end Stage2

end PiTower.Staging.W23A3SchneiderEllipticExponential
