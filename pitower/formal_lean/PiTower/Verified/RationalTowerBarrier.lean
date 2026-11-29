import PiTower.Verified.ExponentialFieldBarrier
import PiTower.Verified.FrozenRound4
import PiTower.Verified.GelfondSchneiderCorollaries
import PiTower.Verified.RationalTowers

/-!
# Track IV Silver: the rational-base height-4 barrier `K_r` (`PiTower.RationalTowerBarrier`)

Clean-room formalization of Theorem 6 of `curriculum_memory/EXPONENTIAL_FIELD_BARRIER.md` (§5.1):
for every non-integer rational `r > 1` and integer `N ≥ 2` there is a countable ELA-field
`(K_r, E)` with standard kernel `τℤ` in which `E(λ) = r`, `E(rλ) = β = r^r`, `E(βλ) = γ`,
`E(γλ) = N`, and Zilber's predimension is non-negative on every finite-dimensional subspace not
containing `T_r = span_ℚ(λ, βλ, γλ)`.

The four-point configuration `x = (τ, λ, βλ, γλ)` lives in `Ω_r = algCl ℚ(λ, τ, γ, s)` inside `ℂ`
(`s` an unused fourth transcendental, so that the `Fin 4` Jacobian tools of
`PiTower.ExponentialFieldBarrier` apply verbatim). The free ELA-closure (`elaField`, `elaExp`) and
the relative predimension along free chains (`S3_relative_predim_chain`) are reused unchanged.
-/

namespace PiTower.RationalTowerBarrier

open PiTower.ExponentialFieldBarrier
open scoped Cardinal

/-! ## Section 1: arithmetic of the base `r` -/

theorem qPow_rat_self_eq {r : ℚ} (hr : 0 < r) :
    qPow (r : ℂ) r = (((r : ℝ) ^ (r : ℝ) : ℝ) : ℂ) := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  rw [Real.rpow_def_of_pos hrR, Complex.ofReal_exp]
  unfold qPow
  congr 1
  rw [Complex.ofReal_mul, Complex.ofReal_log hrR.le]
  push_cast
  ring

/-- `β = r^r` is irrational (Gelfond–Schneider corollary `t1_1a`). -/
theorem qPow_rat_self_irrational {r : ℚ} (hr : 1 < r) (hnonint : ¬ ∃ m : ℤ, r = (m : ℚ)) :
    ∀ c : ℚ, (c : ℂ) ≠ qPow (r : ℂ) r := by
  intro c hc
  have hirr : Irrational ((r : ℝ) ^ (r : ℝ)) :=
    PiTower.GelfondSchneiderCorollaries.t1_1a r (by linarith) hnonint
  rw [qPow_rat_self_eq (by linarith)] at hc
  apply hirr
  refine ⟨c, Complex.ofReal_injective ?_⟩
  rw [Complex.ofReal_ratCast]
  exact hc

/-- Multiplicative independence of `r` and `N` (from `t2_1a_iii`). -/
theorem zpow_mul_zpow_eq_one {r : ℚ} (hr : 1 < r) (hnonint : ¬ ∃ m : ℤ, r = (m : ℚ))
    {N : ℤ} (hN : 2 ≤ N) {a b : ℤ} (h : (r : ℂ) ^ a * (N : ℂ) ^ b = 1) : a = 0 ∧ b = 0 := by
  have hli := PiTower.RationalTowers.t2_1a_iii r hr hnonint N hN
  have hrR : (0 : ℝ) < r := by exact_mod_cast (by linarith : (0 : ℚ) < r)
  have hNR : (0 : ℝ) < N := by exact_mod_cast (by omega : (0 : ℤ) < N)
  have hR : (r : ℝ) ^ a * (N : ℝ) ^ b = 1 := by
    have h' : ((((r : ℝ) ^ a * (N : ℝ) ^ b : ℝ)) : ℂ) = ((1 : ℝ) : ℂ) := by
      push_cast; exact h
    exact Complex.ofReal_injective h'
  have hlog : (a : ℝ) * Real.log r + (b : ℝ) * Real.log N = 0 := by
    have h1 := congrArg Real.log hR
    rw [Real.log_mul (zpow_ne_zero _ hrR.ne') (zpow_ne_zero _ hNR.ne'), Real.log_zpow,
      Real.log_zpow, Real.log_one] at h1
    exact h1
  have h0 := Fintype.linearIndependent_iff.1 hli ![(a : ℚ), 0, (b : ℚ)] (by
    simp only [Fin.sum_univ_three, Rat.smul_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Rat.cast_intCast, Rat.cast_zero, zero_mul, add_zero]
    exact hlog)
  have ha := h0 0
  have hb := h0 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    Int.cast_eq_zero] at ha hb
  exact ⟨ha, hb⟩

/-- A nonzero power of `γ` landing in `B` makes `γ` algebraic over `B`. -/
theorem isAlgebraic_of_pow_eq {B : IntermediateField ℚ ℂ} {γ b : ℂ} (hb : b ∈ B) {n : ℕ}
    (hn : 0 < n) (h : γ ^ n = b) : IsAlgebraic ↥B γ := by
  refine ⟨Polynomial.X ^ n - Polynomial.C ⟨b, hb⟩, ?_, ?_⟩
  · intro h0
    have hc := congrArg (fun p : Polynomial ↥B => p.coeff n) h0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C, ↓reduceIte,
      hn.ne', Polynomial.coeff_zero, sub_zero] at hc
    exact one_ne_zero hc
  · simp [h]

theorem zpow_exp_eq_zero_of_transcendental {B : IntermediateField ℚ ℂ} {γ c : ℂ}
    (hγ : Transcendental ↥B γ) (hc : c ∈ B) (hc0 : c ≠ 0) {a : ℤ} (h : c * γ ^ a = 1) :
    a = 0 := by
  by_contra ha
  have hγ0 : γ ≠ 0 := by
    intro h0; apply hγ; rw [h0]; exact isAlgebraic_zero
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · apply hγ
    refine isAlgebraic_of_pow_eq hc (n := (-a).toNat) (by omega) ?_
    have hpow : γ ^ a = (γ ^ (-a).toNat)⁻¹ := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, inv_inv]
    rw [hpow] at h
    field_simp at h
    exact h.symm
  · apply hγ
    refine isAlgebraic_of_pow_eq (B.inv_mem hc) (n := a.toNat) (by omega) ?_
    have hpow : γ ^ a = γ ^ a.toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    rw [hpow] at h
    field_simp
    linear_combination h

/-! ## Section 2: the four-point rational configuration `(Ω_r, D_r, E_r)` -/

/-- Bundled four-point rational-base configuration inside `ℂ`:
`gen = (λ, τ, γ, s)`, `x = (τ, λ, βλ, γλ)`, `E(x) = (1, r, γ, N)`, `E(rλ) = β`, `ker E = τℤ`. -/
structure RatConfig (r : ℚ) (N : ℤ) where
  Ω_sub : IntermediateField ℚ ℂ
  hΩ_count : Countable ↥Ω_sub
  hΩ_algCl : ∀ z : ℂ, IsAlgebraic ↥Ω_sub z → z ∈ Ω_sub
  B₀ : IntermediateField ℚ ℂ
  hB₀_eq : B₀ = algCl ⊥
  hB₀_le : B₀ ≤ Ω_sub
  gen : Fin 4 → ℂ
  hgen_mem : ∀ i, gen i ∈ Ω_sub
  hgen_ind : AlgebraicIndependent ↥B₀ gen
  βC : ℂ
  hβ_eq : βC = qPow (r : ℂ) r
  hβ_B₀ : βC ∈ B₀
  hβ_irr : ∀ c : ℚ, (c : ℂ) ≠ βC
  D₀ : Submodule ℚ ℂ
  hD₀_le : ∀ x ∈ D₀, x ∈ Ω_sub
  y_C : Fin 4 → ℂ
  hy_eq : y_C = ![gen 1, gen 0, βC * gen 0, gen 2 * gen 0]
  hy_ind : LinearIndependent ℚ y_C
  hD₀_eq : D₀ = Submodule.span ℚ (Set.range y_C)
  E₀ : D₀ → ℂˣ
  hE₀_zero : E₀ 0 = 1
  hE₀_add : ∀ a b : D₀, E₀ (a + b) = E₀ a * E₀ b
  hE₀_mem : ∀ a : D₀, ((E₀ a : ℂˣ) : ℂ) ∈ Ω_sub
  hE₀_y : ∀ j : Fin 4,
    ((E₀ ⟨y_C j, by rw [hD₀_eq]; exact Submodule.subset_span ⟨j, rfl⟩⟩ : ℂˣ) : ℂ) =
      ![1, (r : ℂ), gen 2, (N : ℂ)] j
  hE₀_ry : ∀ h : (r : ℂ) * gen 0 ∈ D₀, ((E₀ ⟨(r : ℂ) * gen 0, h⟩ : ℂˣ) : ℂ) = βC
  hE₀_ker : ∀ d : D₀, E₀ d = 1 ↔ ∃ k : ℤ, (d : ℂ) = (k : ℂ) * gen 1
  hE₀_roots : ∀ ζ : ℂˣ, IsOfFinOrder ζ → ∃ d : D₀, E₀ d = ζ

/-- Construction of `RatConfig r N` for every non-integer rational `r > 1` and `N ≥ 2`. -/
noncomputable def buildRatConfig (r : ℚ) (hr : 1 < r) (hnonint : ¬ ∃ m : ℤ, r = (m : ℚ))
    (N : ℤ) (hN : 2 ≤ N) : RatConfig r N := by
  classical
  let B₀ : IntermediateField ℚ ℂ := algCl ⊥
  haveI hB₀_count : Countable ↥B₀ := by
    have : Countable ↥(⊥ : IntermediateField ℚ ℂ) := by
      have hsurj : Function.Surjective
          (fun q : ℚ => (algebraMap ℚ ↥(⊥ : IntermediateField ℚ ℂ) q)) := by
        rintro ⟨x, hx⟩
        rw [IntermediateField.mem_bot] at hx
        rcases hx with ⟨q, rfl⟩
        exact ⟨q, rfl⟩
      exact hsurj.countable
    exact countable_algCl ⊥
  have hB₀_rel : ∀ z : ℂ, IsAlgebraic ↥B₀ z → z ∈ B₀ := algCl_relAlgClosed ⊥
  have hex0 := exists_transcendental_over_countable B₀
  let g0 : ℂ := Classical.choose hex0
  have hg0 : ¬ IsAlgebraic ↥B₀ g0 := Classical.choose_spec hex0
  let F1 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ((B₀ : Set ℂ) ∪ {g0})
  haveI hF1_count : Countable ↥F1 :=
    countable_adjoin_rat ((Set.countable_coe_iff.mp hB₀_count).union (Set.countable_singleton g0))
  have hex1 := exists_transcendental_over_countable F1
  let g1 : ℂ := Classical.choose hex1
  have hg1 : ¬ IsAlgebraic ↥F1 g1 := Classical.choose_spec hex1
  let F2 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ((B₀ : Set ℂ) ∪ {g0, g1})
  haveI hF2_count : Countable ↥F2 :=
    countable_adjoin_rat ((Set.countable_coe_iff.mp hB₀_count).union
      ((Set.countable_singleton g0).union (Set.countable_singleton g1)))
  have hex2 := exists_transcendental_over_countable F2
  let g2 : ℂ := Classical.choose hex2
  have hg2 : ¬ IsAlgebraic ↥F2 g2 := Classical.choose_spec hex2
  let F3 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ((B₀ : Set ℂ) ∪ {g0, g1, g2})
  haveI hF3_count : Countable ↥F3 :=
    countable_adjoin_rat ((Set.countable_coe_iff.mp hB₀_count).union
      ((Set.countable_singleton g0).union
        ((Set.countable_singleton g1).union (Set.countable_singleton g2))))
  have hex3 := exists_transcendental_over_countable F3
  let g3 : ℂ := Classical.choose hex3
  have hg3 : ¬ IsAlgebraic ↥F3 g3 := Classical.choose_spec hex3
  let gen : Fin 4 → ℂ := ![g0, g1, g2, g3]
  have htrans_down : ∀ {L : IntermediateField ↥B₀ ℂ} {F : IntermediateField ℚ ℂ} {t : ℂ},
      L.restrictScalars ℚ ≤ F → ¬ IsAlgebraic ↥F t → ¬ IsAlgebraic ↥L t := by
    intro L F t hle hnot halg
    apply hnot
    rcases halg with ⟨p, hp_ne, hp_eval⟩
    let ι : ↥L →+* ↥F :=
      { toFun := fun x => ⟨x.1, hle x.2⟩
        map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
    refine ⟨p.map ι, Polynomial.map_ne_zero hp_ne, ?_⟩
    have hcomp : (algebraMap ↥F ℂ).comp ι = algebraMap ↥L ℂ := rfl
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
    exact hp_eval
  have hind0 : AlgebraicIndependent ↥B₀ (![] : Fin 0 → ℂ) := by
    rw [algebraicIndependent_iff]
    intro P hP
    have hP_const : P = MvPolynomial.C (P.coeff 0) := by
      ext d; have : d = 0 := by ext i; exact Fin.elim0 i
      subst this; simp
    rw [hP_const] at hP ⊢
    simp only [MvPolynomial.aeval_C, map_eq_zero] at hP
    simp [hP]
  have hind1 : AlgebraicIndependent ↥B₀ ![g0] := by
    have heq : Fin.snoc (![] : Fin 0 → ℂ) g0 = ![g0] := by funext i; fin_cases i; rfl
    rw [← heq]
    refine algebraicIndependent_snoc_of_not_isAlgebraic hind0 ?_
    refine htrans_down ?_ hg0
    rw [IntermediateField.restrictScalars_adjoin, IntermediateField.adjoin_le_iff]
    rintro x (hx | ⟨i, _⟩)
    · exact hx
    · exact Fin.elim0 i
  have hind2 : AlgebraicIndependent ↥B₀ ![g0, g1] := by
    have heq : Fin.snoc ![g0] g1 = ![g0, g1] := by funext i; fin_cases i <;> rfl
    rw [← heq]
    refine algebraicIndependent_snoc_of_not_isAlgebraic hind1 ?_
    refine htrans_down ?_ hg1
    rw [IntermediateField.restrictScalars_adjoin, IntermediateField.adjoin_le_iff]
    rintro x (hx | ⟨i, rfl⟩)
    · exact IntermediateField.subset_adjoin ℚ _ (Or.inl hx)
    · fin_cases i; exact IntermediateField.subset_adjoin ℚ _ (Or.inr rfl)
  have hind3 : AlgebraicIndependent ↥B₀ ![g0, g1, g2] := by
    have heq : Fin.snoc ![g0, g1] g2 = ![g0, g1, g2] := by funext i; fin_cases i <;> rfl
    rw [← heq]
    refine algebraicIndependent_snoc_of_not_isAlgebraic hind2 ?_
    refine htrans_down ?_ hg2
    rw [IntermediateField.restrictScalars_adjoin, IntermediateField.adjoin_le_iff]
    rintro x (hx | ⟨i, rfl⟩)
    · exact IntermediateField.subset_adjoin ℚ _ (Or.inl hx)
    · fin_cases i
      · exact IntermediateField.subset_adjoin ℚ _ (Or.inr (Or.inl rfl))
      · exact IntermediateField.subset_adjoin ℚ _ (Or.inr (Or.inr rfl))
  have hgen_ind : AlgebraicIndependent ↥B₀ gen := by
    have heq : Fin.snoc ![g0, g1, g2] g3 = gen := by funext i; fin_cases i <;> rfl
    rw [← heq]
    refine algebraicIndependent_snoc_of_not_isAlgebraic hind3 ?_
    refine htrans_down ?_ hg3
    rw [IntermediateField.restrictScalars_adjoin, IntermediateField.adjoin_le_iff]
    rintro x (hx | ⟨i, rfl⟩)
    · exact IntermediateField.subset_adjoin ℚ _ (Or.inl hx)
    · fin_cases i
      · exact IntermediateField.subset_adjoin ℚ _ (Or.inr (Or.inl rfl))
      · exact IntermediateField.subset_adjoin ℚ _ (Or.inr (Or.inr (Or.inl rfl)))
      · exact IntermediateField.subset_adjoin ℚ _ (Or.inr (Or.inr (Or.inr rfl)))
  let Ω_sub : IntermediateField ℚ ℂ := algCl (IntermediateField.adjoin ℚ (Set.range gen))
  haveI hΩ_count : Countable ↥Ω_sub := by
    have : Countable ↥(IntermediateField.adjoin ℚ (Set.range gen)) :=
      countable_adjoin_rat (Set.countable_range gen)
    exact countable_algCl _
  have hΩ_algCl : ∀ z : ℂ, IsAlgebraic ↥Ω_sub z → z ∈ Ω_sub := algCl_relAlgClosed _
  have hB₀_le : B₀ ≤ Ω_sub := by
    intro z hz
    rw [mem_algCl_iff]
    have hz_Q : IsAlgebraic ℚ z := by
      rw [mem_algCl_iff] at hz
      rcases hz with ⟨p, hp, hpeval⟩
      let e : ↥(⊥ : IntermediateField ℚ ℂ) ≃+* ℚ :=
        (IntermediateField.botEquiv ℚ ℂ).toRingEquiv
      refine ⟨p.map e.toRingHom, Polynomial.map_ne_zero hp, ?_⟩
      have hcomp : (algebraMap ℚ ℂ).comp e.toRingHom =
          algebraMap ↥(⊥ : IntermediateField ℚ ℂ) ℂ := by
        ext x
        change ((IntermediateField.botEquiv ℚ ℂ x : ℚ) : ℂ) = (x : ℂ)
        have hx := x.2
        rw [IntermediateField.mem_bot] at hx
        rcases hx with ⟨q, hq⟩
        have hEq : x = algebraMap ℚ ↥(⊥ : IntermediateField ℚ ℂ) q := Subtype.ext hq.symm
        rw [hEq]
        simp
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
      exact hpeval
    exact hz_Q.tower_top _
  have hgen_mem : ∀ i : Fin 4, gen i ∈ Ω_sub := fun i =>
    le_algCl _ (IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩)
  have hgen_ne : ∀ i : Fin 4, gen i ≠ 0 := by
    intro i h0
    have htr := hgen_ind.transcendental i
    apply htr
    rw [h0]
    exact isAlgebraic_zero
  -- The algebraic irrational `β = r ^ r`.
  have hr0 : (r : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr (by linarith)
  have hr_B₀ : (r : ℂ) ∈ B₀ := by
    have : (r : ℂ) = algebraMap ℚ ℂ r := by simp
    rw [this]; exact B₀.algebraMap_mem r
  let βC : ℂ := qPow (r : ℂ) r
  have hβ_B₀ : βC ∈ B₀ := qPow_mem_of_relAlgClosed hB₀_rel hr_B₀ hr0 r
  have hβ_irr : ∀ c : ℚ, (c : ℂ) ≠ βC := qPow_rat_self_irrational hr hnonint
  have hr_mem : (r : ℂ) ∈ Ω_sub := hB₀_le hr_B₀
  have hβ_mem : βC ∈ Ω_sub := hB₀_le hβ_B₀
  let y_C : Fin 4 → ℂ := ![gen 1, gen 0, βC * gen 0, gen 2 * gen 0]
  have hy_mem : ∀ j : Fin 4, y_C j ∈ Ω_sub := by
    intro j
    fin_cases j
    · exact hgen_mem 1
    · exact hgen_mem 0
    · exact Ω_sub.mul_mem hβ_mem (hgen_mem 0)
    · exact Ω_sub.mul_mem (hgen_mem 2) (hgen_mem 0)
  have hy_ind : LinearIndependent ℚ y_C := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : (c 0 : ℂ) * gen 1 + (c 1 : ℂ) * gen 0 + (c 2 : ℂ) * (βC * gen 0) +
        (c 3 : ℂ) * (gen 2 * gen 0) = 0 := by
      simpa [y_C, Fin.sum_univ_four, Rat.smul_def, add_assoc] using hc
    have hc12_mem : (c 1 : ℂ) + (c 2 : ℂ) * βC ∈ B₀ :=
      B₀.add_mem (B₀.algebraMap_mem (c 1) |> fun h => by simpa using h)
        (B₀.mul_mem (by simpa using B₀.algebraMap_mem (c 2)) hβ_B₀)
    let b0 : ↥B₀ := algebraMap ℚ ↥B₀ (c 0)
    let b12 : ↥B₀ := ⟨(c 1 : ℂ) + (c 2 : ℂ) * βC, hc12_mem⟩
    let b3 : ↥B₀ := algebraMap ℚ ↥B₀ (c 3)
    let P : MvPolynomial (Fin 4) ↥B₀ :=
      MvPolynomial.C b0 * MvPolynomial.X 1 + MvPolynomial.C b12 * MvPolynomial.X 0 +
        MvPolynomial.C b3 * MvPolynomial.X 2 * MvPolynomial.X 0
    have hP_eval : MvPolynomial.aeval gen P = 0 := by
      simp only [P, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
      change ((c 0 : ℚ) : ℂ) * gen 1 + ((c 1 : ℂ) + (c 2 : ℂ) * βC) * gen 0 +
        ((c 3 : ℚ) : ℂ) * gen 2 * gen 0 = 0
      linear_combination hsum
    have hP0 : P = 0 := (algebraicIndependent_iff.mp hgen_ind) P hP_eval
    have hev : ∀ v : Fin 4 → ↥B₀, b0 * v 1 + b12 * v 0 + b3 * v 2 * v 0 = 0 := by
      intro v
      have h := congrArg (MvPolynomial.eval v) hP0
      simpa [P] using h
    have hc0 : c 0 = 0 := by
      have h := hev ![0, 1, 0, 0]
      simp at h
      have h' := congrArg Subtype.val h
      simpa [b0] using h'
    have hc12 : (c 1 : ℂ) + (c 2 : ℂ) * βC = 0 := by
      have h := hev ![1, 0, 0, 0]
      simp at h
      exact congrArg Subtype.val h
    have hc3 : c 3 = 0 := by
      have h := hev ![1, 0, 1, 0]
      simp [hc0, b0] at h
      have h' := congrArg Subtype.val h
      have h'' : ((c 1 : ℂ) + (c 2 : ℂ) * βC) + ((b3 : ↥B₀) : ℂ) = 0 := h'
      rw [hc12, zero_add] at h''
      simpa [b3] using h''
    have hc2 : c 2 = 0 := by
      by_contra h2
      apply hβ_irr (-(c 1) / c 2)
      have h2C : (c 2 : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr h2
      push_cast
      field_simp
      linear_combination -hc12
    have hc1 : c 1 = 0 := by
      rw [hc2] at hc12
      simpa using hc12
    intro j
    fin_cases j
    · exact hc0
    · exact hc1
    · exact hc2
    · exact hc3
  let D₀ : Submodule ℚ ℂ := Submodule.span ℚ (Set.range y_C)
  have hD₀_le : ∀ x ∈ D₀, x ∈ Ω_sub := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j, rfl⟩; exact hy_mem j
    · exact Ω_sub.zero_mem
    · intro a b _ _ ha hb; exact Ω_sub.add_mem ha hb
    · intro q a _ ha
      rw [Rat.smul_def]
      exact Ω_sub.mul_mem (Ω_sub.algebraMap_mem q) ha
  let bD₀ : Module.Basis (Fin 4) ℚ D₀ := Module.Basis.span hy_ind
  have hbD₀ : ∀ j : Fin 4, (bD₀ j : ℂ) = y_C j := fun j =>
    congrArg Subtype.val (Module.Basis.span_apply hy_ind j)
  let E_coord : (Fin 4 → ℚ) → ℂˣ := fun q =>
    qRootUnit (2 * q 0) * qPowUnit (r : ℂ) (q 1) * qPowUnit (gen 2) (q 2) *
      qPowUnit (N : ℂ) (q 3)
  let E₀ : D₀ → ℂˣ := fun d => E_coord (bD₀.repr d)
  have hE₀_val : ∀ d : D₀, ((E₀ d : ℂˣ) : ℂ) =
      qRoot (2 * bD₀.repr d 0) * qPow (r : ℂ) (bD₀.repr d 1) * qPow (gen 2) (bD₀.repr d 2) *
        qPow (N : ℂ) (bD₀.repr d 3) := fun d => rfl
  have hE₀_zero : E₀ 0 = 1 := by
    apply Units.ext
    rw [hE₀_val]
    simp [qRoot_zero, qPow_zero]
  have hE₀_add : ∀ a b : D₀, E₀ (a + b) = E₀ a * E₀ b := by
    intro a b
    apply Units.ext
    change ((E₀ (a + b) : ℂˣ) : ℂ) = ((E₀ a : ℂˣ) : ℂ) * ((E₀ b : ℂˣ) : ℂ)
    rw [hE₀_val (a + b), hE₀_val a, hE₀_val b]
    simp only [map_add, Finsupp.add_apply, mul_add, qRoot_add, qPow_add]
    ring
  have hN_ne_C : (N : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hN_mem : (N : ℂ) ∈ Ω_sub := by
    have : (N : ℂ) = algebraMap ℚ ℂ (N : ℚ) := by simp
    rw [this]; exact Ω_sub.algebraMap_mem (N : ℚ)
  have hE₀_mem : ∀ d : D₀, ((E₀ d : ℂˣ) : ℂ) ∈ Ω_sub := by
    intro d
    rw [hE₀_val]
    exact Ω_sub.mul_mem (Ω_sub.mul_mem (Ω_sub.mul_mem
      (qRoot_mem_of_relAlgClosed hΩ_algCl _)
      (qPow_mem_of_relAlgClosed hΩ_algCl hr_mem hr0 _))
      (qPow_mem_of_relAlgClosed hΩ_algCl (hgen_mem 2) (hgen_ne 2) _))
      (qPow_mem_of_relAlgClosed hΩ_algCl hN_mem hN_ne_C _)
  have hqRoot2 : qRoot 2 = 1 := (qRoot_eq_one_iff 2).mpr ⟨1, by norm_num⟩
  have hE₀_y : ∀ j : Fin 4,
      ((E₀ ⟨y_C j, Submodule.subset_span ⟨j, rfl⟩⟩ : ℂˣ) : ℂ) =
        ![1, (r : ℂ), gen 2, (N : ℂ)] j := by
    intro j
    have hrepr : bD₀.repr ⟨y_C j, Submodule.subset_span ⟨j, rfl⟩⟩ = Finsupp.single j 1 := by
      have hbj : (⟨y_C j, Submodule.subset_span ⟨j, rfl⟩⟩ : D₀) = bD₀ j :=
        (Module.Basis.span_apply hy_ind j).symm
      rw [hbj, bD₀.repr_self]
    rw [hE₀_val, hrepr]
    fin_cases j <;>
      simp [Finsupp.single_apply, qRoot_zero, qPow_zero, qPow_one hr0, qPow_one (hgen_ne 2),
        qPow_one hN_ne_C, hqRoot2]
  have hE₀_ry : ∀ h : (r : ℂ) * gen 0 ∈ D₀, ((E₀ ⟨(r : ℂ) * gen 0, h⟩ : ℂˣ) : ℂ) = βC := by
    intro h
    have hd : (⟨(r : ℂ) * gen 0, h⟩ : D₀) = r • bD₀ 1 := by
      apply Subtype.ext
      change (r : ℂ) * gen 0 = r • (bD₀ 1 : ℂ)
      rw [Rat.smul_def, hbD₀ 1]
      rfl
    have hrepr : bD₀.repr ⟨(r : ℂ) * gen 0, h⟩ = r • Finsupp.single 1 1 := by
      rw [hd, map_smul, bD₀.repr_self]
    rw [hE₀_val, hrepr]
    simp [Finsupp.single_apply, qRoot_zero, qPow_zero, βC]
  have hE₀_ker : ∀ d : D₀, E₀ d = 1 ↔ ∃ k : ℤ, (d : ℂ) = (k : ℂ) * gen 1 := by
    intro d
    let q : Fin 4 → ℚ := bD₀.repr d
    have hd_sum : (d : ℂ) = ∑ j : Fin 4, (q j : ℂ) * y_C j := by
      have h1 := congrArg (fun x : D₀ => (x : ℂ)) (bD₀.sum_repr d).symm
      rw [Submodule.coe_sum] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      change q j • (bD₀ j : ℂ) = (q j : ℂ) * y_C j
      rw [Rat.smul_def, hbD₀ j]
    constructor
    · intro h1
      have h1C : ((E₀ d : ℂˣ) : ℂ) = 1 := congrArg (fun u : ℂˣ => (u : ℂ)) h1
      let m : ℕ := ∏ j : Fin 4, (q j).den
      have hm_pos : 0 < m := Finset.prod_pos fun j _ => (q j).pos
      have hex_int : ∀ j : Fin 4, ∃ a : ℤ, (a : ℚ) = (m : ℚ) * q j := by
        intro j
        have hdvd : (q j).den ∣ m :=
          Finset.dvd_prod_of_mem (fun j' => (q j').den) (Finset.mem_univ j)
        rcases hdvd with ⟨c, hc⟩
        refine ⟨(c : ℤ) * (q j).num, ?_⟩
        rw [hc]
        have hq := Rat.mul_den_eq_num (q j)
        push_cast
        linear_combination (c : ℚ) * hq.symm
      choose a ha using hex_int
      have hpow_m : (r : ℂ) ^ (a 1) * gen 2 ^ (a 2) * (N : ℂ) ^ (a 3) = 1 := by
        have hpow := congrArg (fun z : ℂ => z ^ m) h1C
        simp only [one_pow] at hpow
        have hroot_m : qRoot (2 * q 0) ^ m = 1 := by
          dsimp only [qRoot]
          rw [← Complex.exp_nat_mul]
          have harg : (m : ℂ) * (((2 * q 0 : ℚ) : ℂ) * (Real.pi : ℂ) * Complex.I) =
              (a 0 : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
            have h0 : (a 0 : ℂ) = (m : ℂ) * (q 0 : ℂ) := by exact_mod_cast ha 0
            push_cast
            linear_combination (2 * (Real.pi : ℂ) * Complex.I) * h0.symm
          rw [harg, Complex.exp_int_mul_two_pi_mul_I]
        have hqpow_m : ∀ {w : ℂ} (_hw : w ≠ 0) (j : Fin 4), qPow w (q j) ^ m = w ^ (a j) := by
          intro w hw j
          dsimp only [qPow]
          rw [← Complex.exp_nat_mul]
          have harg : (m : ℂ) * ((q j : ℂ) * Complex.log w) = (a j : ℂ) * Complex.log w := by
            have hj : (a j : ℂ) = (m : ℂ) * (q j : ℂ) := by exact_mod_cast ha j
            linear_combination Complex.log w * hj.symm
          rw [harg, Complex.exp_int_mul, Complex.exp_log hw]
        rw [hE₀_val] at hpow
        simp only [mul_pow] at hpow
        change qRoot (2 * q 0) ^ m * qPow (r : ℂ) (q 1) ^ m * qPow (gen 2) (q 2) ^ m *
          qPow (N : ℂ) (q 3) ^ m = 1 at hpow
        rw [hroot_m, hqpow_m hr0 1, hqpow_m (hgen_ne 2) 2, hqpow_m hN_ne_C 3, one_mul] at hpow
        exact hpow
      have hc_mem : (r : ℂ) ^ (a 1) * (N : ℂ) ^ (a 3) ∈ B₀ := by
        have hN_B₀ : (N : ℂ) ∈ B₀ := by
          have : (N : ℂ) = algebraMap ℚ ℂ (N : ℚ) := by simp
          rw [this]; exact B₀.algebraMap_mem (N : ℚ)
        exact B₀.mul_mem (zpow_mem hr_B₀ _) (zpow_mem hN_B₀ _)
      have hc_ne : (r : ℂ) ^ (a 1) * (N : ℂ) ^ (a 3) ≠ 0 :=
        mul_ne_zero (zpow_ne_zero _ hr0) (zpow_ne_zero _ hN_ne_C)
      have ha2 : a 2 = 0 :=
        zpow_exp_eq_zero_of_transcendental (hgen_ind.transcendental 2) hc_mem hc_ne
          (by linear_combination hpow_m)
      have hrN : (r : ℂ) ^ (a 1) * (N : ℂ) ^ (a 3) = 1 := by
        rw [ha2, zpow_zero, mul_one] at hpow_m
        exact hpow_m
      obtain ⟨ha1, ha3⟩ := zpow_mul_zpow_eq_one hr hnonint hN hrN
      have hq_zero : ∀ j : Fin 4, a j = 0 → q j = 0 := by
        intro j haj
        have hmq := ha j
        rw [haj, Int.cast_zero] at hmq
        exact (mul_eq_zero.mp hmq.symm).resolve_left (Nat.cast_ne_zero.mpr hm_pos.ne')
      have hq1 : q 1 = 0 := hq_zero 1 ha1
      have hq2 : q 2 = 0 := hq_zero 2 ha2
      have hq3 : q 3 = 0 := hq_zero 3 ha3
      have hroot1 : qRoot (2 * q 0) = 1 := by
        rw [hE₀_val] at h1C
        change qRoot (2 * q 0) * qPow (r : ℂ) (q 1) * qPow (gen 2) (q 2) *
          qPow (N : ℂ) (q 3) = 1 at h1C
        rw [hq1, hq2, hq3] at h1C
        simpa [qPow_zero] using h1C
      rcases (qRoot_eq_one_iff (2 * q 0)).mp hroot1 with ⟨k, hk⟩
      have hq0 : q 0 = k := by linarith
      refine ⟨k, ?_⟩
      rw [hd_sum, Fin.sum_univ_four, hq1, hq2, hq3, hq0]
      simp [y_C]
    · rintro ⟨k, hk⟩
      have hd_eq : d = (k : ℚ) • bD₀ 0 := by
        apply Subtype.ext
        rw [hk]
        change (k : ℂ) * gen 1 = (k : ℚ) • (bD₀ 0 : ℂ)
        rw [Rat.smul_def, hbD₀ 0]
        simp [y_C]
      have hrepr : bD₀.repr d = (k : ℚ) • Finsupp.single 0 1 := by
        rw [hd_eq, map_smul, bD₀.repr_self]
      apply Units.ext
      rw [hE₀_val, hrepr]
      have hroot1 : qRoot (2 * (k : ℚ)) = 1 := (qRoot_eq_one_iff _).mpr ⟨k, rfl⟩
      simp [Finsupp.single_apply, hroot1, qPow_zero]
  have hE₀_roots : ∀ ζ : ℂˣ, IsOfFinOrder ζ → ∃ d : D₀, E₀ d = ζ := by
    intro ζ hζ
    rcases exists_qRootUnit_of_isOfFinOrder hζ with ⟨q0, hq0⟩
    refine ⟨(q0 / 2) • bD₀ 0, ?_⟩
    apply Units.ext
    have hrepr : bD₀.repr ((q0 / 2) • bD₀ 0) = (q0 / 2) • Finsupp.single 0 1 := by
      rw [map_smul, bD₀.repr_self]
    rw [hE₀_val, hrepr]
    have hq0C := congrArg (fun u : ℂˣ => (u : ℂ)) hq0
    simp only [qRootUnit, Units.val_mk0] at hq0C
    have h2 : 2 * (q0 / 2) = q0 := by ring
    simp [Finsupp.single_apply, qPow_zero, h2, hq0C]
  exact
    { Ω_sub := Ω_sub
      hΩ_count := hΩ_count
      hΩ_algCl := hΩ_algCl
      B₀ := B₀
      hB₀_eq := rfl
      hB₀_le := hB₀_le
      gen := gen
      hgen_mem := hgen_mem
      hgen_ind := hgen_ind
      βC := βC
      hβ_eq := rfl
      hβ_B₀ := hβ_B₀
      hβ_irr := hβ_irr
      D₀ := D₀
      hD₀_le := hD₀_le
      y_C := y_C
      hy_eq := rfl
      hy_ind := hy_ind
      hD₀_eq := rfl
      E₀ := E₀
      hE₀_zero := hE₀_zero
      hE₀_add := hE₀_add
      hE₀_mem := hE₀_mem
      hE₀_y := hE₀_y
      hE₀_ry := hE₀_ry
      hE₀_ker := hE₀_ker
      hE₀_roots := hE₀_roots }


/-! ## Section 3: Jacobian rank bound for the rational configuration -/

open scoped Matrix

/-- Local copy of the (private upstream) polynomial ring abbreviation. -/
abbrev MvPoly4 (B : Type) [Field B] := MvPolynomial (Fin 4) B
/-- Local copy of the (private upstream) fraction-field abbreviation. -/
abbrev Frac4 (B : Type) [Field B] := FractionRing (MvPolynomial (Fin 4) B)

/-- Base-change kernel dimension lemma in 4 coordinates. -/
theorem kernel_base_change4 {K : Type} [Field K] [CharZero K] {k : ℕ}
    (q : Fin k → Fin 4 → ℚ) (hq : LinearIndependent ℚ q) :
    let U_Q : Submodule ℚ (Fin 4 → ℚ) :=
      LinearMap.ker (Matrix.mulVecLin (Matrix.of q))
    let U_K : Submodule K (Fin 4 → K) :=
      LinearMap.ker (Matrix.mulVecLin (Matrix.of fun s j => (q s j : K)))
    Module.finrank ℚ U_Q = 4 - k ∧
    Module.finrank K U_K = 4 - k ∧
    U_K = Submodule.span K ((fun (x : Fin 4 → ℚ) (j : Fin 4) => (x j : K)) '' (U_Q : Set (Fin 4 → ℚ))) := by
  intro U_Q U_K
  let Q : Matrix (Fin k) (Fin 4) ℚ := Matrix.of q
  let QK : Matrix (Fin k) (Fin 4) K := Matrix.of fun s j => (q s j : K)
  have hQ_surj : Function.Surjective Q.mulVecLin := by
    have hfin_range : Module.finrank ℚ (LinearMap.range Q.mulVecLin) = k := by
      have htrans_inj : Function.Injective Qᵀ.mulVecLin := by
        rw [injective_iff_map_eq_zero]
        intro v hv
        rw [Fintype.linearIndependent_iff] at hq
        funext s
        apply hq v
        funext j
        have h1 := congrFun hv j
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Q, mul_comm,
          Finset.sum_apply] using h1
      have hker_T : LinearMap.ker Qᵀ.mulVecLin = ⊥ :=
        LinearMap.ker_eq_bot.mpr htrans_inj
      have hrank_T : Module.finrank ℚ (LinearMap.range Qᵀ.mulVecLin) = k := by
        have h := LinearMap.finrank_range_add_finrank_ker Qᵀ.mulVecLin
        rw [hker_T, finrank_bot, add_zero, Module.finrank_fin_fun] at h
        exact h
      have hrank_eq : Q.rank = Qᵀ.rank := (Matrix.rank_transpose Q).symm
      simpa [Matrix.rank, hrank_T] using hrank_eq
    have htop : LinearMap.range Q.mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by simpa [Module.finrank_fin_fun] using hfin_range)
    exact LinearMap.range_eq_top.mp htop
  have hex_R : ∃ R : Matrix (Fin 4) (Fin k) ℚ, Q * R = 1 := by
    choose g hg using fun s : Fin k => hQ_surj (Pi.single s (1 : ℚ))
    refine ⟨Matrix.of (fun j s => g s j), ?_⟩
    ext a b
    have h1 := congrFun (hg b) a
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Pi.single_apply, eq_comm] using h1
  rcases hex_R with ⟨R, hQR⟩
  let RK : Matrix (Fin 4) (Fin k) K := Matrix.of fun j s => (R j s : K)
  have hQKRK : QK * RK = 1 := by
    ext a b
    have h1 := congrArg (fun M : Matrix (Fin k) (Fin k) ℚ => (M a b : K)) hQR
    simpa [QK, RK, Q, Matrix.mul_apply, Matrix.one_apply, apply_ite (Rat.cast (K := K))] using h1
  have hQK_surj : Function.Surjective QK.mulVecLin := by
    intro w
    refine ⟨RK.mulVec w, ?_⟩
    change QK.mulVec (RK.mulVec w) = w
    rw [Matrix.mulVec_mulVec, hQKRK, Matrix.one_mulVec]
  have hfin_UQ : Module.finrank ℚ U_Q = 4 - k := by
    have h := LinearMap.finrank_range_add_finrank_ker Q.mulVecLin
    rw [LinearMap.range_eq_top.mpr hQ_surj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at h
    change k + Module.finrank ℚ U_Q = 4 at h
    omega
  have hfin_UK : Module.finrank K U_K = 4 - k := by
    have h := LinearMap.finrank_range_add_finrank_ker QK.mulVecLin
    rw [LinearMap.range_eq_top.mpr hQK_surj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at h
    change k + Module.finrank K U_K = 4 at h
    omega
  let uB := Module.finBasisOfFinrankEq ℚ U_Q hfin_UQ
  let Umat : Matrix (Fin (4 - k)) (Fin 4) ℚ := Matrix.of fun r j => (uB r : Fin 4 → ℚ) j
  have hU_ind : LinearIndependent ℚ (fun r : Fin (4 - k) => (uB r : Fin 4 → ℚ)) :=
    uB.linearIndependent.map' U_Q.subtype U_Q.ker_subtype
  have hU_surj : Function.Surjective Umat.mulVecLin := by
    have htrans_inj : Function.Injective Umatᵀ.mulVecLin := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      rw [Fintype.linearIndependent_iff] at hU_ind
      funext r
      apply hU_ind v
      funext j
      have h1 := congrFun hv j
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Umat, mul_comm,
        Finset.sum_apply] using h1
    have hrank_T : Umatᵀ.rank = 4 - k := by
      have h := LinearMap.finrank_range_add_finrank_ker Umatᵀ.mulVecLin
      rw [LinearMap.ker_eq_bot.mpr htrans_inj, finrank_bot, add_zero, Module.finrank_fin_fun] at h
      exact h
    have hrank_U : Module.finrank ℚ (LinearMap.range Umat.mulVecLin) = 4 - k := by
      change Umat.rank = 4 - k
      rw [← Matrix.rank_transpose]
      exact hrank_T
    exact LinearMap.range_eq_top.mp
      (Submodule.eq_top_of_finrank_eq (by simpa [Module.finrank_fin_fun] using hrank_U))
  obtain ⟨Smat, hUS⟩ : ∃ Smat : Matrix (Fin 4) (Fin (4 - k)) ℚ, Umat * Smat = 1 := by
    choose g hg using fun r : Fin (4 - k) => hU_surj (Pi.single r (1 : ℚ))
    refine ⟨Matrix.of (fun j r => g r j), ?_⟩
    ext a b
    have h1 := congrFun (hg b) a
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Pi.single_apply, eq_comm] using h1
  let uK : Fin (4 - k) → (Fin 4 → K) := fun r j => ((uB r : Fin 4 → ℚ) j : K)
  have huK_ind : LinearIndependent K uK := by
    rw [Fintype.linearIndependent_iff]
    intro c hc r
    have hUSK : (Matrix.of uK) * (Matrix.of fun j a => (Smat j a : K)) = 1 := by
      ext a b
      have h1 := congrArg (fun M : Matrix (Fin (4 - k)) (Fin (4 - k)) ℚ => (M a b : K)) hUS
      simpa [Umat, uK, Matrix.mul_apply, Matrix.one_apply, apply_ite (Rat.cast (K := K))] using h1
    have hdot : ∀ j : Fin 4, ∑ a : Fin (4 - k), c a * uK a j = 0 := by
      intro j
      simpa [Finset.sum_apply] using congrFun hc j
    calc c r = ∑ a : Fin (4 - k), c a * ((1 : Matrix (Fin (4 - k)) (Fin (4 - k)) K) a r) := by
          simp [Matrix.one_apply]
      _ = ∑ a : Fin (4 - k), c a * (∑ j : Fin 4, uK a j * (Smat j r : K)) := by
          rw [← hUSK]; simp [Matrix.mul_apply]
      _ = ∑ j : Fin 4, (∑ a : Fin (4 - k), c a * uK a j) * (Smat j r : K) := by
          simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
      _ = 0 := by simp [hdot]
  let span_UQ : Submodule K (Fin 4 → K) :=
    Submodule.span K ((fun (x : Fin 4 → ℚ) (j : Fin 4) => (x j : K)) '' (U_Q : Set (Fin 4 → ℚ)))
  have hspan_le : span_UQ ≤ U_K := by
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    change x ∈ U_Q at hx
    change (fun j => (x j : K)) ∈ U_K
    rw [LinearMap.mem_ker]
    funext s
    have h1 := congrFun (LinearMap.mem_ker.mp hx) s
    have h2 := congrArg (Rat.cast (K := K)) h1
    simpa [QK, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using h2
  have huK_span_le : Submodule.span K (Set.range uK) ≤ span_UQ := by
    rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    exact Submodule.subset_span ⟨(uB r : Fin 4 → ℚ), (uB r).2, rfl⟩
  have hfin_span_ge : 4 - k ≤ Module.finrank K span_UQ := by
    have h1 : Module.finrank K (Submodule.span K (Set.range uK)) = 4 - k := by
      rw [finrank_span_eq_card huK_ind, Fintype.card_fin]
    rw [← h1]
    exact Submodule.finrank_mono huK_span_le
  have hspan_eq : span_UQ = U_K :=
    Submodule.eq_of_le_of_finrank_eq hspan_le
      (le_antisymm (Submodule.finrank_mono hspan_le) (hfin_UK.symm ▸ hfin_span_ge))
  exact ⟨hfin_UQ, hfin_UK, hspan_eq.symm⟩

/-- Partial derivatives of the rational-tower `F` function. -/
theorem pderivFrac_ratF {B : Type} [Field B] (βB : B) (a : Fin 4 → ℤ) (r : Fin 4) :
    let X : Fin 4 → Frac4 B := fun j =>
      algebraMap (MvPolynomial (Fin 4) B) (Frac4 B) (MvPolynomial.X j)
    let bF : Frac4 B := algebraMap B (Frac4 B) βB
    pderivFrac r ((a 0 : Frac4 B) * X 1 + (a 1 : Frac4 B) * X 0 +
        (a 2 : Frac4 B) * bF * X 0 + (a 3 : Frac4 B) * X 2 * X 0) =
      match r with
      | ⟨0, _⟩ => (a 1 : Frac4 B) + (a 2 : Frac4 B) * bF + (a 3 : Frac4 B) * X 2
      | ⟨1, _⟩ => (a 0 : Frac4 B)
      | ⟨2, _⟩ => (a 3 : Frac4 B) * X 0
      | ⟨3, _⟩ => 0 := by
  intro X bF
  have hpd_int : ∀ z : ℤ, pderivFrac r (z : Frac4 B) = 0 := by
    intro z
    have : (z : Frac4 B) = algebraMap B (Frac4 B) (z : B) := by simp
    rw [this, Derivation.map_algebraMap]
  have hpd_bF : pderivFrac r bF = 0 := Derivation.map_algebraMap _ _
  have hpd_X : ∀ s : Fin 4, pderivFrac r (X s) = if r = s then 1 else 0 :=
    fun s => pderivFrac_X r s
  simp only [map_add, Derivation.leibniz, smul_eq_mul, hpd_int, hpd_bF, hpd_X, mul_zero, add_zero]
  fin_cases r <;> simp
  ring

/-- Partial derivatives of the rational-tower `G` function. -/
theorem pderivFrac_ratG {B : Type} [Field B] (cB : B) (e : ℤ) (r : Fin 4) :
    let X : Fin 4 → Frac4 B := fun j =>
      algebraMap (MvPolynomial (Fin 4) B) (Frac4 B) (MvPolynomial.X j)
    let G : Frac4 B := algebraMap B (Frac4 B) cB * (X 2) ^ e
    pderivFrac r G =
      match r with
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => 0
      | ⟨2, _⟩ => G * ((e : Frac4 B) / X 2)
      | ⟨3, _⟩ => 0 := by
  intro X G
  have hX_ne : ∀ j : Fin 4, X j ≠ 0 := by
    intro j h0
    have hinj := IsFractionRing.injective (MvPolynomial (Fin 4) B) (Frac4 B)
    have h1 : (MvPolynomial.X j : MvPolynomial (Fin 4) B) = 0 := hinj (by simp [X] at h0)
    exact MvPolynomial.X_ne_zero j h1
  have hpd_X : ∀ s : Fin 4, pderivFrac r (X s) = if r = s then 1 else 0 :=
    fun s => pderivFrac_X r s
  have hpd_c : pderivFrac r (algebraMap B (Frac4 B) cB) = 0 := Derivation.map_algebraMap _ _
  dsimp only [G]
  simp only [Derivation.leibniz, smul_eq_mul, hpd_c,
    derivation_zpow (pderivFrac r) (hX_ne 2), hpd_X]
  fin_cases r <;> simp
  ring

/-- **Theorem 6(a) Jacobian step**: the `2k` functions `F_s, G_s` have Jacobian rank `≥ k`. -/
theorem rat_jacobian_rank_ge {B : Type} [Field B] [CharZero B] {βB : B}
    (hβ : ∀ c : ℚ, (c : B) ≠ βB) {k : ℕ} (hk : k < 4) (q : Fin k → Fin 4 → ℚ)
    (hq : LinearIndependent ℚ q) (hT : k = 3 → ∃ s, q s 0 ≠ 0)
    (m : ℕ) (hm : 0 < m) (a : Fin k → Fin 4 → ℤ)
    (ha : ∀ s j, (a s j : ℚ) = (m : ℚ) * q s j) (c : Fin k → B) (hc : ∀ s, c s ≠ 0) :
    let X : Fin 4 → Frac4 B := fun r =>
      algebraMap (MvPolynomial (Fin 4) B) (Frac4 B) (MvPolynomial.X r)
    let bF := algebraMap B (Frac4 B) βB
    let F_fn : Fin k → Frac4 B := fun s =>
      (a s 0 : Frac4 B) * X 1 + (a s 1 : Frac4 B) * X 0 + (a s 2 : Frac4 B) * bF * X 0 +
        (a s 3 : Frac4 B) * X 2 * X 0
    let G_fn : Fin k → Frac4 B := fun s => algebraMap B (Frac4 B) (c s) * (X 2) ^ (a s 2)
    let h_all := Fin.append F_fn G_fn
    k ≤ Module.finrank (Frac4 B)
      (Submodule.span (Frac4 B)
        (Set.range fun idx : Fin (k + k) => fun r : Fin 4 => pderivFrac r (h_all idx))) := by
  intro X bF F_fn G_fn h_all
  have hX_ne : ∀ r : Fin 4, X r ≠ 0 := by
    intro r h0
    have hinj := IsFractionRing.injective (MvPolynomial (Fin 4) B) (Frac4 B)
    have h1 : (MvPolynomial.X r : MvPolynomial (Fin 4) B) = 0 := hinj (by simp [X] at h0)
    exact MvPolynomial.X_ne_zero r h1
  have hm_ne : (m : Frac4 B) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hG_ne : ∀ s : Fin k, G_fn s ≠ 0 := fun s =>
    mul_ne_zero ((map_ne_zero _).mpr (hc s)) (zpow_ne_zero _ (hX_ne 2))
  have hpd_F : ∀ (s : Fin k) (r : Fin 4),
      pderivFrac r (F_fn s) =
        match r with
        | ⟨0, _⟩ => (a s 1 : Frac4 B) + (a s 2 : Frac4 B) * bF + (a s 3 : Frac4 B) * X 2
        | ⟨1, _⟩ => (a s 0 : Frac4 B)
        | ⟨2, _⟩ => (a s 3 : Frac4 B) * X 0
        | ⟨3, _⟩ => 0 := fun s r => pderivFrac_ratF βB (a s) r
  have hpd_G : ∀ (s : Fin k) (r : Fin 4),
      pderivFrac r (G_fn s) =
        match r with
        | ⟨0, _⟩ => 0
        | ⟨1, _⟩ => 0
        | ⟨2, _⟩ => G_fn s * ((a s 2 : Frac4 B) / X 2)
        | ⟨3, _⟩ => 0 := fun s r => pderivFrac_ratG (c s) (a s 2) r
  let α_lin : (Fin 4 → Frac4 B) →ₗ[Frac4 B] (Fin 4 → Frac4 B) :=
    { toFun := fun v j =>
        match j with
        | ⟨0, _⟩ => v 1
        | ⟨1, _⟩ => v 0
        | ⟨2, _⟩ => bF * v 0
        | ⟨3, _⟩ => X 2 * v 0 + X 0 * v 2
      map_add' := fun u v => by funext j; fin_cases j <;> simp <;> ring
      map_smul' := fun c v => by funext j; fin_cases j <;> simp <;> ring }
  let β_lin : (Fin 4 → Frac4 B) →ₗ[Frac4 B] (Fin 4 → Frac4 B) :=
    { toFun := fun v j =>
        match j with
        | ⟨0, _⟩ => 0
        | ⟨1, _⟩ => 0
        | ⟨2, _⟩ => v 2 / X 2
        | ⟨3, _⟩ => 0
      map_add' := fun u v => by funext j; fin_cases j <;> simp [add_div]
      map_smul' := fun c v => by funext j; fin_cases j <;> simp [mul_div_assoc] }
  let M : Matrix (Fin (k + k)) (Fin 4) (Frac4 B) :=
    Matrix.of fun idx r => pderivFrac r (h_all idx)
  let N_ker : Submodule (Frac4 B) (Fin 4 → Frac4 B) := LinearMap.ker M.mulVecLin
  obtain ⟨hfin_UQ, hfin_UK, hUK_span⟩ := kernel_base_change4 (K := Frac4 B) q hq
  let U_Q : Submodule ℚ (Fin 4 → ℚ) := LinearMap.ker (Matrix.mulVecLin (Matrix.of q))
  let U_K : Submodule (Frac4 B) (Fin 4 → Frac4 B) :=
    LinearMap.ker (Matrix.mulVecLin (Matrix.of fun s j => (q s j : Frac4 B)))
  have ha_F : ∀ s j, (a s j : Frac4 B) = (m : Frac4 B) * (q s j : Frac4 B) := by
    intro s j
    have h1 := congrArg (Rat.cast (K := Frac4 B)) (ha s j)
    simpa using h1
  have hN_ker_iff : ∀ v : Fin 4 → Frac4 B, v ∈ N_ker ↔ α_lin v ∈ U_K ∧ β_lin v ∈ U_K := by
    intro v
    have hF_dot : ∀ s : Fin k,
        (M.mulVec v) (Fin.castAdd k s) =
          (m : Frac4 B) * ∑ j : Fin 4, (q s j : Frac4 B) * α_lin v j := by
      intro s
      simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, h_all, Fin.append_left,
        Fin.sum_univ_four, hpd_F, α_lin, LinearMap.coe_mk, AddHom.coe_mk, ha_F]
      ring
    have hG_dot : ∀ s : Fin k,
        (M.mulVec v) (Fin.natAdd k s) =
          G_fn s * (m : Frac4 B) * ∑ j : Fin 4, (q s j : Frac4 B) * β_lin v j := by
      intro s
      simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, h_all, Fin.append_right,
        Fin.sum_univ_four, hpd_G, β_lin, LinearMap.coe_mk, AddHom.coe_mk, ha_F]
      ring
    constructor
    · intro hv
      rw [LinearMap.mem_ker] at hv
      constructor
      · rw [LinearMap.mem_ker]
        funext s
        have h0 := congrFun hv (Fin.castAdd k s)
        change (M.mulVec v) (Fin.castAdd k s) = 0 at h0
        rw [hF_dot s] at h0
        exact (mul_eq_zero.mp h0).resolve_left hm_ne
      · rw [LinearMap.mem_ker]
        funext s
        have h0 := congrFun hv (Fin.natAdd k s)
        change (M.mulVec v) (Fin.natAdd k s) = 0 at h0
        rw [hG_dot s] at h0
        exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (hG_ne s) hm_ne)
    · rintro ⟨hαU, hβU⟩
      rw [LinearMap.mem_ker]
      funext idx
      refine Fin.addCases ?_ ?_ idx
      · intro s
        change (M.mulVec v) (Fin.castAdd k s) = 0
        rw [hF_dot s]
        have h0 := congrFun (LinearMap.mem_ker.mp hαU) s
        change (∑ j : Fin 4, (q s j : Frac4 B) * α_lin v j) = 0 at h0
        rw [h0, mul_zero]
      · intro s
        change (M.mulVec v) (Fin.natAdd k s) = 0
        rw [hG_dot s]
        have h0 := congrFun (LinearMap.mem_ker.mp hβU) s
        change (∑ j : Fin 4, (q s j : Frac4 B) * β_lin v j) = 0 at h0
        rw [h0, mul_zero]
  have hmap_le : N_ker.map α_lin ≤ U_K := by
    rintro _ ⟨v, hv, rfl⟩
    exact (hN_ker_iff v).mp hv |>.1
  -- rank–nullity for `α_lin` restricted to `N_ker`; its kernel has dimension `≤ 1`
  let g := α_lin.domRestrict N_ker
  have hker_g : Module.finrank (Frac4 B) (LinearMap.ker g) ≤ 1 := by
    let π : LinearMap.ker g →ₗ[Frac4 B] Frac4 B :=
      (LinearMap.proj (R := Frac4 B) (φ := fun _ : Fin 4 => Frac4 B) 3).comp
        (N_ker.subtype.comp (LinearMap.ker g).subtype)
    have hπ : Function.Injective π := by
      rw [injective_iff_map_eq_zero]
      intro w hw
      have hgw : α_lin ((w : N_ker) : Fin 4 → Frac4 B) = 0 := by
        have h : g (w : N_ker) = 0 := LinearMap.mem_ker.mp w.2
        exact h
      have h0 : ((w : N_ker) : Fin 4 → Frac4 B) 1 = 0 := by
        simpa [α_lin] using congrFun hgw 0
      have h1 : ((w : N_ker) : Fin 4 → Frac4 B) 0 = 0 := by
        simpa [α_lin] using congrFun hgw 1
      have h3' : X 2 * ((w : N_ker) : Fin 4 → Frac4 B) 0 +
          X 0 * ((w : N_ker) : Fin 4 → Frac4 B) 2 = 0 := by
        simpa [α_lin] using congrFun hgw 3
      rw [h1, mul_zero, zero_add] at h3'
      have h2 : ((w : N_ker) : Fin 4 → Frac4 B) 2 = 0 :=
        (mul_eq_zero.mp h3').resolve_left (hX_ne 0)
      have h3 : ((w : N_ker) : Fin 4 → Frac4 B) 3 = 0 := hw
      apply Subtype.ext
      apply Subtype.ext
      funext r
      fin_cases r
      · exact h1
      · exact h0
      · exact h2
      · exact h3
    have h := LinearMap.finrank_le_finrank_of_injective hπ
    rwa [Module.finrank_self] at h
  have hrn := LinearMap.finrank_range_add_finrank_ker g
  rw [LinearMap.range_domRestrict] at hrn
  have hmap_fin_le : Module.finrank (Frac4 B) (N_ker.map α_lin) ≤ 4 - k := by
    rw [← hfin_UK]
    exact Submodule.finrank_mono hmap_le
  have hmap_lt : Module.finrank (Frac4 B) (N_ker.map α_lin) < 4 - k := by
    by_contra hnot_lt
    have hmap_eq : N_ker.map α_lin = U_K :=
      Submodule.eq_of_le_of_finrank_eq hmap_le (by rw [hfin_UK]; omega)
    have hex_v : ∀ x ∈ U_Q, ∃ v ∈ N_ker, α_lin v = (fun j => (x j : Frac4 B)) := by
      intro x hx
      have hxK : (fun j => (x j : Frac4 B)) ∈ U_K := by
        change (fun j => (x j : Frac4 B)) ∈
          LinearMap.ker (Matrix.mulVecLin (Matrix.of fun s j => (q s j : Frac4 B)))
        rw [hUK_span]
        exact Submodule.subset_span ⟨x, hx, rfl⟩
      rw [← hmap_eq] at hxK
      exact hxK
    have hβ_aux : ∀ y z : ℚ, bF * (y : Frac4 B) = (z : Frac4 B) → y = 0 ∧ z = 0 := by
      intro y z hyz
      have hB : βB * (y : B) = (z : B) := by
        apply (algebraMap B (Frac4 B)).injective
        rw [map_mul, map_ratCast, map_ratCast]
        exact hyz
      have hy : y = 0 := by
        by_contra hy0
        have hyB : (y : B) ≠ 0 := Rat.cast_ne_zero.mpr hy0
        apply hβ (z / y)
        rw [Rat.cast_div, ← hB]
        field_simp
      refine ⟨hy, ?_⟩
      rw [hy, Rat.cast_zero, mul_zero] at hB
      exact (Rat.cast_eq_zero.mp hB.symm)
    have hstep1_Q : ∀ x ∈ U_Q, x 1 = 0 ∧ x 2 = 0 := by
      intro x hx
      obtain ⟨v, _, hv⟩ := hex_v x hx
      have h1 : v 0 = (x 1 : Frac4 B) := by simpa [α_lin] using congrFun hv 1
      have h2 : bF * v 0 = (x 2 : Frac4 B) := by simpa [α_lin] using congrFun hv 2
      rw [h1] at h2
      exact hβ_aux _ _ h2
    have hUK_coord : ∀ j : Fin 4, (∀ x ∈ U_Q, x j = 0) → ∀ z ∈ U_K, z j = 0 := by
      intro j hj z hz
      change z ∈ LinearMap.ker (Matrix.mulVecLin (Matrix.of fun s j => (q s j : Frac4 B))) at hz
      rw [hUK_span] at hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨x, hx, rfl⟩
        simp [hj x hx]
      · simp
      · intro u v _ _ hu hv; simp [hu, hv]
      · intro c u _ hu; simp [hu]
    have hstep2_Q : ∀ x ∈ U_Q, x 3 = 0 := by
      intro x hx
      obtain ⟨v, hv_ker, hv⟩ := hex_v x hx
      have h1 : v 0 = 0 := by
        have h := congrFun hv 1
        have h' : v 0 = (x 1 : Frac4 B) := by simpa [α_lin] using h
        rw [h', (hstep1_Q x hx).1, Rat.cast_zero]
      have h3 : X 2 * v 0 + X 0 * v 2 = (x 3 : Frac4 B) := by
        simpa [α_lin] using congrFun hv 3
      rw [h1, mul_zero, zero_add] at h3
      have hβ2 : v 2 / X 2 = 0 := by
        have h := hUK_coord 2 (fun x hx => (hstep1_Q x hx).2) (β_lin v)
          ((hN_ker_iff v).mp hv_ker).2
        exact h
      have hv2 : v 2 = 0 := (div_eq_zero_iff.mp hβ2).resolve_right (hX_ne 2)
      rw [hv2, mul_zero] at h3
      exact Rat.cast_eq_zero.mp h3.symm
    have hUQ_le : Module.finrank ℚ U_Q ≤ 1 := by
      let π : U_Q →ₗ[ℚ] ℚ :=
        (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 4 => ℚ) 0).comp U_Q.subtype
      have hπ : Function.Injective π := by
        rw [injective_iff_map_eq_zero]
        intro x hx
        have h0 : (x : Fin 4 → ℚ) 0 = 0 := hx
        apply Subtype.ext
        funext r
        fin_cases r
        · exact h0
        · exact (hstep1_Q x x.2).1
        · exact (hstep1_Q x x.2).2
        · exact hstep2_Q x x.2
      have h := LinearMap.finrank_le_finrank_of_injective hπ
      rwa [Module.finrank_self] at h
    change Module.finrank ℚ U_Q = 4 - k at hfin_UQ
    have hk3 : k = 3 := by omega
    obtain ⟨s, hs⟩ := hT hk3
    have hpos : 0 < Module.finrank ℚ U_Q := by omega
    obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
    have hx0 : (x : Fin 4 → ℚ) 0 ≠ 0 := by
      intro h0
      apply hx
      apply Subtype.ext
      funext r
      fin_cases r
      · exact h0
      · exact (hstep1_Q x x.2).1
      · exact (hstep1_Q x x.2).2
      · exact hstep2_Q x x.2
    have hdot : q s 0 * (x : Fin 4 → ℚ) 0 = 0 := by
      have h := congrFun (LinearMap.mem_ker.mp x.2) s
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Fin.sum_univ_four, (hstep1_Q x x.2).1, (hstep1_Q x x.2).2, hstep2_Q x x.2, mul_zero,
        add_zero, Pi.zero_apply] at h
      exact h
    exact hs ((mul_eq_zero.mp hdot).resolve_right hx0)
  have hrank_M : 4 - Module.finrank (Frac4 B) N_ker = M.rank := by
    have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Module.finrank_fin_fun] at h
    change Module.finrank (Frac4 B) (LinearMap.range M.mulVecLin) +
      Module.finrank (Frac4 B) N_ker = 4 at h
    dsimp only [Matrix.rank]
    omega
  have hrow_eq : Module.finrank (Frac4 B)
      (Submodule.span (Frac4 B)
        (Set.range fun idx : Fin (k + k) => fun r : Fin 4 => pderivFrac r (h_all idx))) =
        M.rank := by
    have hspan_eq_range : Submodule.span (Frac4 B)
        (Set.range fun idx : Fin (k + k) => fun r : Fin 4 => pderivFrac r (h_all idx)) =
        LinearMap.range Mᵀ.mulVecLin := by
      ext w
      simp only [Submodule.mem_span_range_iff_exists_fun, LinearMap.mem_range]
      constructor
      · rintro ⟨c, rfl⟩
        refine ⟨c, ?_⟩
        funext r
        simp only [M, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun idx _ => mul_comm _ _
      · rintro ⟨c, rfl⟩
        refine ⟨c, ?_⟩
        funext r
        simp only [M, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun idx _ => mul_comm _ _
    rw [hspan_eq_range]
    exact Matrix.rank_transpose M
  omega

/-- Transfer of the Jacobian rank bound through an injective `B`-algebra map into `L_W`. -/
theorem rat_trdeg_of_lift {B Ω : Type} [Field B] [CharZero B] [Field Ω] [Algebra B Ω]
    {βB : B} (hβ : ∀ c : ℚ, (c : B) ≠ βB) {k : ℕ} (hk : k < 4) (q : Fin k → Fin 4 → ℚ)
    (hq : LinearIndependent ℚ q) (hT : k = 3 → ∃ s, q s 0 ≠ 0)
    (m : ℕ) (hm : 0 < m) (a : Fin k → Fin 4 → ℤ)
    (ha : ∀ s j, (a s j : ℚ) = (m : ℚ) * q s j) (c : Fin k → B) (hc : ∀ s, c s ≠ 0)
    (φ : Frac4 B →ₐ[B] Ω) (L_W : IntermediateField B Ω)
    (hφ_F : ∀ s : Fin k,
      φ ((a s 0 : Frac4 B) * algebraMap (MvPolynomial (Fin 4) B) (Frac4 B) (MvPolynomial.X 1) +
         (a s 1 : Frac4 B) * algebraMap (MvPolynomial (Fin 4) B) (Frac4 B) (MvPolynomial.X 0) +
         (a s 2 : Frac4 B) * algebraMap B (Frac4 B) βB *
            algebraMap (MvPolynomial (Fin 4) B) (Frac4 B) (MvPolynomial.X 0) +
         (a s 3 : Frac4 B) * algebraMap (MvPolynomial (Fin 4) B) (Frac4 B) (MvPolynomial.X 2) *
            algebraMap (MvPolynomial (Fin 4) B) (Frac4 B) (MvPolynomial.X 0)) ∈ L_W)
    (hφ_G : ∀ s : Fin k,
      φ (algebraMap B (Frac4 B) (c s) *
         (algebraMap (MvPolynomial (Fin 4) B) (Frac4 B) (MvPolynomial.X 2)) ^ (a s 2)) ∈ L_W) :
    (k : Cardinal) ≤ Algebra.trdeg B ↥L_W := by
  let X : Fin 4 → Frac4 B := fun r =>
    algebraMap (MvPolynomial (Fin 4) B) (Frac4 B) (MvPolynomial.X r)
  let bF := algebraMap B (Frac4 B) βB
  let F_fn : Fin k → Frac4 B := fun s =>
    (a s 0 : Frac4 B) * X 1 + (a s 1 : Frac4 B) * X 0 + (a s 2 : Frac4 B) * bF * X 0 +
      (a s 3 : Frac4 B) * X 2 * X 0
  let G_fn : Fin k → Frac4 B := fun s => algebraMap B (Frac4 B) (c s) * (X 2) ^ (a s 2)
  let h_all : Fin (k + k) → Frac4 B := Fin.append F_fn G_fn
  have hjac_k := rat_jacobian_rank_ge hβ hk q hq hT m hm a ha c hc
  let Kh_frac : IntermediateField B (Frac4 B) := IntermediateField.adjoin B (Set.range h_all)
  have htr_frac : (k : Cardinal) ≤ Algebra.trdeg B ↥Kh_frac :=
    (Nat.cast_le.mpr hjac_k).trans (jacobian_rank_le_trdeg h_all)
  have hmap_le : Kh_frac.map φ ≤ L_W := by
    rintro _ ⟨x, hx, rfl⟩
    have hsub : Kh_frac ≤ L_W.comap φ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨idx, rfl⟩
      change φ (h_all idx) ∈ L_W
      refine Fin.addCases ?_ ?_ idx
      · intro s
        rw [show h_all (Fin.castAdd k s) = F_fn s from Fin.append_left F_fn G_fn s]
        exact hφ_F s
      · intro s
        rw [show h_all (Fin.natAdd k s) = G_fn s from Fin.append_right F_fn G_fn s]
        exact hφ_G s
    exact hsub hx
  let ψ : ↥Kh_frac →ₐ[B] ↥L_W :=
    (IntermediateField.inclusion hmap_le).comp
      (Kh_frac.equivMap φ).toAlgHom
  have hψ_inj : Function.Injective ψ :=
    (IntermediateField.inclusion_injective hmap_le).comp
      (Kh_frac.equivMap φ).injective
  exact htr_frac.trans (trdeg_le_of_injective ψ hψ_inj)


/-! ## Section 4: the configuration inside `Ω_r` and Theorem 6(a) -/

namespace RatConfig

variable {r : ℚ} {N : ℤ}

/-- Submodule `D_r` viewed inside `↥cfg.Ω_sub`. -/
noncomputable def D₀_in_Ω (cfg : RatConfig r N) : Submodule ℚ ↥cfg.Ω_sub :=
  cfg.D₀.comap (Submodule.subtype (cfg.Ω_sub.toSubmodule))

/-- Partial exponential `E_r : D_r → Ω_rˣ` valued in units of `↥cfg.Ω_sub`. -/
noncomputable def E₀_in_Ω (cfg : RatConfig r N) : cfg.D₀_in_Ω → (↥cfg.Ω_sub)ˣ := fun d =>
  Units.mk0 ⟨(cfg.E₀ ⟨d.1.1, d.2⟩ : ℂ), cfg.hE₀_mem ⟨d.1.1, d.2⟩⟩
    (fun h0 => (cfg.E₀ ⟨d.1.1, d.2⟩).ne_zero (congrArg Subtype.val h0))

/-- `ℚ̄ ∩ Ω_r` as an intermediate field of `↥cfg.Ω_sub`. -/
noncomputable def B₀_in_Ω (cfg : RatConfig r N) : IntermediateField ℚ ↥cfg.Ω_sub where
  carrier := { x : ↥cfg.Ω_sub | (x : ℂ) ∈ cfg.B₀ }
  mul_mem' ha hb := cfg.B₀.mul_mem ha hb
  one_mem' := cfg.B₀.one_mem
  add_mem' ha hb := cfg.B₀.add_mem ha hb
  zero_mem' := cfg.B₀.zero_mem
  inv_mem' _ ha := cfg.B₀.inv_mem ha
  algebraMap_mem' q := cfg.B₀.algebraMap_mem q

theorem B₀_in_Ω_isAlgebraic (cfg : RatConfig r N) : Algebra.IsAlgebraic ℚ ↥cfg.B₀_in_Ω := by
  have hB₀_alg_Q : ∀ x : ↥cfg.B₀, IsAlgebraic ℚ (x : ℂ) := by
    intro x
    have hx : (x : ℂ) ∈ algCl ⊥ := cfg.hB₀_eq ▸ x.2
    rw [mem_algCl_iff] at hx
    rcases hx with ⟨p, hp, hpeval⟩
    let e : ↥(⊥ : IntermediateField ℚ ℂ) ≃+* ℚ := (IntermediateField.botEquiv ℚ ℂ).toRingEquiv
    refine ⟨p.map e.toRingHom, Polynomial.map_ne_zero hp, ?_⟩
    have hcomp : (algebraMap ℚ ℂ).comp e.toRingHom =
        algebraMap ↥(⊥ : IntermediateField ℚ ℂ) ℂ := by
      ext y
      have hy := y.2
      rw [IntermediateField.mem_bot] at hy
      rcases hy with ⟨q, hq⟩
      have hEq : y = algebraMap ℚ ↥(⊥ : IntermediateField ℚ ℂ) q := Subtype.ext hq.symm
      rw [hEq]; simp [e]
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
    exact hpeval
  constructor
  intro x
  rcases hB₀_alg_Q ⟨x.1.1, x.2⟩ with ⟨p, hp, hpeval⟩
  refine ⟨p, hp, ?_⟩
  apply Subtype.ext; apply Subtype.ext
  let f : ↥cfg.B₀_in_Ω →+* ℂ := cfg.Ω_sub.val.toRingHom.comp cfg.B₀_in_Ω.val.toRingHom
  have hcomp : f (Polynomial.aeval x p) = Polynomial.aeval (x.1 : ℂ) p := by
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
    rfl
  change f (Polynomial.aeval x p) = 0
  rw [hcomp, hpeval]

theorem genΩ_ind (cfg : RatConfig r N) :
    AlgebraicIndependent ↥cfg.B₀_in_Ω
      (fun i : Fin 4 => (⟨cfg.gen i, cfg.hgen_mem i⟩ : ↥cfg.Ω_sub)) := by
  let Ω := ↥cfg.Ω_sub
  let eB₀ : ↥cfg.B₀ ≃ₐ[ℚ] ↥cfg.B₀_in_Ω :=
    { toFun := fun x => ⟨⟨x.1, cfg.hB₀_le x.2⟩, x.2⟩
      invFun := fun x => ⟨x.1.1, x.2⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  let genΩ : Fin 4 → Ω := fun i => ⟨cfg.gen i, cfg.hgen_mem i⟩
  rw [algebraicIndependent_iff]
  intro P hP
  let P_B₀ : MvPolynomial (Fin 4) ↥cfg.B₀ := P.map eB₀.symm.toRingHom
  have hPB0 : P_B₀ = 0 := by
    apply (algebraicIndependent_iff.mp cfg.hgen_ind) P_B₀
    let lhsH : MvPolynomial (Fin 4) ↥cfg.B₀_in_Ω →+* ℂ :=
      (MvPolynomial.aeval cfg.gen).toRingHom.comp (MvPolynomial.map eB₀.symm.toRingHom)
    let rhsH : MvPolynomial (Fin 4) ↥cfg.B₀_in_Ω →+* ℂ :=
      cfg.Ω_sub.val.toRingHom.comp (MvPolynomial.aeval genΩ).toRingHom
    have hheq : lhsH = rhsH := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp [lhsH, rhsH, eB₀]; rfl
      · intro i; simp [lhsH, rhsH, genΩ]
    have h1 := congrArg (fun f => f P) hheq
    change MvPolynomial.aeval cfg.gen P_B₀ = ((MvPolynomial.aeval genΩ P : Ω) : ℂ) at h1
    rw [h1, hP]; rfl
  exact MvPolynomial.map_injective eB₀.symm.toRingHom eB₀.symm.injective
    (by simpa [P_B₀] using hPB0)

theorem y_mem (cfg : RatConfig r N) (j : Fin 4) : cfg.y_C j ∈ cfg.D₀ := by
  rw [cfg.hD₀_eq]; exact Submodule.subset_span ⟨j, rfl⟩

/-- **Theorem 6(a).** Every `ℚ`-subspace `W ≤ D_r` that misses one of the points
`λ, βλ, γλ` (equivalently `T_r ⊄ W`) has `δ_{ℚ̄}(W) ≥ 0`. -/
theorem predim_of_not_T (cfg : RatConfig r N) (hr : 1 < r) (hN : 2 ≤ N) :
    ∀ W : Submodule ℚ ↥cfg.Ω_sub, ∀ hW : W ≤ cfg.D₀_in_Ω,
      (∃ j : Fin 4, j ≠ 0 ∧ ∀ w ∈ W, (w : ℂ) ≠ cfg.y_C j) →
      ZilberPredimNonnegOverQBar cfg.E₀_in_Ω W hW := by
  classical
  intro W hW hT
  let Ω := ↥cfg.Ω_sub
  let bD₀_C : Module.Basis (Fin 4) ℚ cfg.D₀ :=
    (Module.Basis.span cfg.hy_ind).map (LinearEquiv.ofEq _ _ cfg.hD₀_eq.symm)
  have hbD₀_C_apply : ∀ j : Fin 4, (bD₀_C j : ℂ) = cfg.y_C j := by
    intro j
    simp [bD₀_C, Module.Basis.span_apply]
  have : Algebra.IsAlgebraic ℚ ↥cfg.B₀_in_Ω := cfg.B₀_in_Ω_isAlgebraic
  let genΩ : Fin 4 → Ω := fun i => ⟨cfg.gen i, cfg.hgen_mem i⟩
  let B := ↥cfg.B₀_in_Ω
  have hgenΩ_ind : AlgebraicIndependent B genΩ := cfg.genΩ_ind
  let φ : FractionRing (MvPolynomial (Fin 4) B) →ₐ[B] Ω :=
    IsFractionRing.liftAlgHom (algebraicIndependent_iff_injective_aeval.mp hgenΩ_ind)
  have hφ_X : ∀ i : Fin 4, φ (algebraMap (MvPolynomial (Fin 4) B)
      (FractionRing (MvPolynomial (Fin 4) B)) (MvPolynomial.X i)) = genΩ i := by
    intro i
    dsimp only [φ]
    rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    exact MvPolynomial.aeval_X genΩ i
  unfold ZilberPredimNonnegOverQBar
  rw [trdeg_adjoin_algCl_eq, ← trdeg_adjoin_of_isAlgebraic_base cfg.B₀_in_Ω]
  have : FiniteDimensional ℚ cfg.D₀ := Module.Finite.of_basis bD₀_C
  have hD_fin : Module.finrank ℚ cfg.D₀ = 4 := by
    rw [Module.finrank_eq_card_basis bD₀_C, Fintype.card_fin]
  have : FiniteDimensional ℚ W := by
    have hfd : FiniteDimensional ℚ cfg.D₀_in_Ω := by
      let eD : cfg.D₀_in_Ω ≃ₗ[ℚ] cfg.D₀ :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun x => ⟨⟨x.1, cfg.hD₀_le x.1 x.2⟩, x.2⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl,
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      exact eD.symm.finiteDimensional
    exact Submodule.finiteDimensional_of_le hW
  -- The complex image `W_C` of `W`.
  let emb : Ω →ₗ[ℚ] ℂ := Submodule.subtype cfg.Ω_sub.toSubmodule
  have hemb_inj : Function.Injective emb := Subtype.val_injective
  let W_C : Submodule ℚ ℂ := W.map emb
  have hWC_fin : Module.finrank ℚ W_C = Module.finrank ℚ W :=
    (Submodule.equivMapOfInjective emb hemb_inj W).finrank_eq.symm
  have hWC_le : W_C ≤ cfg.D₀ := by
    rintro _ ⟨w, hw, rfl⟩
    exact hW hw
  obtain ⟨j₀, hj₀, hj₀W⟩ := hT
  have hy_notin : cfg.y_C j₀ ∉ W_C := by
    rintro ⟨w, hw, hwe⟩
    exact hj₀W w hw hwe
  have hk : Module.finrank ℚ W < 4 := by
    by_contra hk4
    have hle : Module.finrank ℚ W_C ≤ Module.finrank ℚ cfg.D₀ := Submodule.finrank_mono hWC_le
    have hWC_eq : W_C = cfg.D₀ := Submodule.eq_of_le_of_finrank_eq hWC_le (by omega)
    exact hy_notin (hWC_eq ▸ cfg.y_mem j₀)
  let k : ℕ := Module.finrank ℚ W
  rw [← Module.finrank_eq_rank ℚ W]
  let vB : Module.Basis (Fin k) ℚ W := Module.finBasis ℚ W
  let q : Fin k → Fin 4 → ℚ := fun s j => bD₀_C.repr ⟨(vB s : Ω).1, hW (vB s).2⟩ j
  have hq_ind : LinearIndependent ℚ q := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum0 : ∑ s : Fin k, c s • vB s = 0 := by
      apply Subtype.ext
      apply Subtype.ext
      have hrepr0 : bD₀_C.repr ⟨((∑ s : Fin k, c s • vB s : W) : Ω).1,
          hW (∑ s : Fin k, c s • vB s).2⟩ = 0 := by
        ext j
        have hlin : (⟨((∑ s : Fin k, c s • vB s : W) : Ω).1,
            hW (∑ s : Fin k, c s • vB s).2⟩ : cfg.D₀) =
            ∑ s : Fin k, c s • (⟨(vB s : Ω).1, hW (vB s).2⟩ : cfg.D₀) := by
          apply Subtype.ext; simp
        rw [hlin, map_sum]
        simpa [q, Finset.sum_apply, Rat.smul_def] using congrFun hc j
      have hd0 := bD₀_C.repr.injective (hrepr0.trans (map_zero bD₀_C.repr).symm)
      exact congrArg (fun x : cfg.D₀ => (x : ℂ)) hd0
    exact (Fintype.linearIndependent_iff.mp vB.linearIndependent) c hsum0
  have hv_sum : ∀ s : Fin k, ((vB s : Ω) : ℂ) = ∑ j : Fin 4, (q s j : ℂ) * cfg.y_C j := by
    intro s
    have h1 := congrArg (fun x : cfg.D₀ => (x : ℂ))
      (bD₀_C.sum_repr ⟨(vB s : Ω).1, hW (vB s).2⟩).symm
    rw [Submodule.coe_sum] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    change q s j • (bD₀_C j : ℂ) = (q s j : ℂ) * cfg.y_C j
    rw [Rat.smul_def, hbD₀_C_apply j]
  -- If `k = 3` and every basis vector has zero `τ`-coordinate then `W = T_r`.
  have hT' : k = 3 → ∃ s, q s 0 ≠ 0 := by
    intro hk3
    by_contra hall
    push Not at hall
    let T_C : Submodule ℚ ℂ := Submodule.span ℚ (Set.range fun i : Fin 3 => cfg.y_C i.succ)
    have hWT : W_C ≤ T_C := by
      rintro _ ⟨w, hw, rfl⟩
      have hw_sum : (⟨w, hw⟩ : W) = ∑ s, vB.repr ⟨w, hw⟩ s • vB s := (vB.sum_repr _).symm
      have hwC : emb w = ∑ s, vB.repr ⟨w, hw⟩ s • ((vB s : Ω) : ℂ) := by
        have h1 := congrArg (fun u : W => ((u : Ω) : ℂ)) hw_sum
        simp only [Submodule.coe_sum, Submodule.coe_smul] at h1
        change ((w : Ω) : ℂ) = _
        rw [h1]
        change cfg.Ω_sub.val (∑ s, vB.repr ⟨w, hw⟩ s • (vB s : Ω)) = _
        rw [map_sum]
        rfl
      rw [hwC]
      refine Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ ?_
      rw [hv_sum s, Fin.sum_univ_four, hall s, Rat.cast_zero, zero_mul, zero_add]
      refine T_C.add_mem (T_C.add_mem ?_ ?_) ?_
      · exact T_C.smul_of_tower_mem (q s 1) (Submodule.subset_span ⟨0, rfl⟩) |>
          fun h => by simpa [Rat.smul_def] using h
      · exact T_C.smul_of_tower_mem (q s 2) (Submodule.subset_span ⟨1, rfl⟩) |>
          fun h => by simpa [Rat.smul_def] using h
      · exact T_C.smul_of_tower_mem (q s 3) (Submodule.subset_span ⟨2, rfl⟩) |>
          fun h => by simpa [Rat.smul_def] using h
    haveI : FiniteDimensional ℚ T_C := FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
    have hT_fin : Module.finrank ℚ T_C = 3 := by
      have hli : LinearIndependent ℚ (fun i : Fin 3 => cfg.y_C i.succ) :=
        cfg.hy_ind.comp _ (Fin.succ_injective _)
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hWT_eq : W_C = T_C :=
      Submodule.eq_of_le_of_finrank_eq hWT (by rw [hWC_fin, hT_fin]; exact hk3)
    apply hy_notin
    rw [hWT_eq]
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hj₀
    exact Submodule.subset_span ⟨i, rfl⟩
  let m : ℕ := ∏ s : Fin k, ∏ j : Fin 4, (q s j).den
  have hm_pos : 0 < m :=
    Finset.prod_pos fun s _ => Finset.prod_pos fun j _ => (q s j).pos
  have hex_a : ∀ s j, ∃ z : ℤ, (z : ℚ) = (m : ℚ) * q s j := by
    intro s j
    have hdvd : (q s j).den ∣ m :=
      dvd_trans (Finset.dvd_prod_of_mem (fun j' => (q s j').den) (Finset.mem_univ j))
        (Finset.dvd_prod_of_mem (fun s' => ∏ j' : Fin 4, (q s' j').den) (Finset.mem_univ s))
    rcases hdvd with ⟨c, hc⟩
    refine ⟨(c : ℤ) * (q s j).num, ?_⟩
    rw [hc]
    have hqj := Rat.mul_den_eq_num (q s j)
    push_cast
    linear_combination (c : ℚ) * hqj.symm
  choose a ha using hex_a
  let βB : B := ⟨⟨cfg.βC, cfg.hB₀_le cfg.hβ_B₀⟩, cfg.hβ_B₀⟩
  have hβB : ∀ c : ℚ, (c : B) ≠ βB := by
    intro c h
    apply cfg.hβ_irr c
    have h1 := congrArg (fun x : B => ((x : Ω) : ℂ)) h
    rw [← map_ratCast (cfg.Ω_sub.val.toRingHom.comp cfg.B₀_in_Ω.val.toRingHom) c]
    exact h1
  have hr0 : (r : ℚ) ≠ 0 := by intro h; rw [h] at hr; norm_num at hr
  have hN0 : (N : ℚ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  let c : Fin k → B := fun s => algebraMap ℚ B ((r : ℚ) ^ (a s 1) * (N : ℚ) ^ (a s 3))
  have hc : ∀ s, c s ≠ 0 := by
    intro s h
    have h1 : ((r : ℚ) ^ (a s 1) * (N : ℚ) ^ (a s 3)) = 0 :=
      (algebraMap ℚ B).injective (h.trans (map_zero _).symm)
    exact mul_ne_zero (zpow_ne_zero _ hr0) (zpow_ne_zero _ hN0) h1
  have hc_val : ∀ s, (((c s : B) : Ω) : ℂ) = (r : ℂ) ^ (a s 1) * (N : ℂ) ^ (a s 3) := by
    intro s
    change (((r : ℚ) ^ (a s 1) * (N : ℚ) ^ (a s 3) : ℚ) : ℂ) = _
    push_cast
    rfl
  let L_W : IntermediateField B Ω := IntermediateField.adjoin B (expGraphSet cfg.E₀_in_Ω W hW)
  have hy_vals : cfg.y_C 0 = cfg.gen 1 ∧ cfg.y_C 1 = cfg.gen 0 ∧
      cfg.y_C 2 = cfg.βC * cfg.gen 0 ∧ cfg.y_C 3 = cfg.gen 2 * cfg.gen 0 := by
    rw [cfg.hy_eq]
    exact ⟨rfl, rfl, rfl, rfl⟩
  refine rat_trdeg_of_lift hβB hk q hq_ind hT' m hm_pos a ha c hc φ L_W ?_ ?_
  · intro s
    have hEq : φ ((a s 0 : FractionRing (MvPolynomial (Fin 4) B)) *
            algebraMap (MvPolynomial (Fin 4) B) (FractionRing (MvPolynomial (Fin 4) B)) (MvPolynomial.X 1) +
         (a s 1 : FractionRing (MvPolynomial (Fin 4) B)) *
            algebraMap (MvPolynomial (Fin 4) B) (FractionRing (MvPolynomial (Fin 4) B)) (MvPolynomial.X 0) +
         (a s 2 : FractionRing (MvPolynomial (Fin 4) B)) *
            algebraMap B (FractionRing (MvPolynomial (Fin 4) B)) βB *
            algebraMap (MvPolynomial (Fin 4) B) (FractionRing (MvPolynomial (Fin 4) B)) (MvPolynomial.X 0) +
         (a s 3 : FractionRing (MvPolynomial (Fin 4) B)) *
            algebraMap (MvPolynomial (Fin 4) B) (FractionRing (MvPolynomial (Fin 4) B)) (MvPolynomial.X 2) *
            algebraMap (MvPolynomial (Fin 4) B) (FractionRing (MvPolynomial (Fin 4) B)) (MvPolynomial.X 0)) =
        (m : Ω) * (vB s : Ω) := by
      apply Subtype.ext
      change cfg.Ω_sub.val (φ _) = cfg.Ω_sub.val ((m : Ω) * (vB s : Ω))
      simp only [map_add, map_mul, map_intCast, map_natCast, hφ_X, AlgHom.commutes]
      change (a s 0 : ℂ) * cfg.gen 1 + (a s 1 : ℂ) * cfg.gen 0 + (a s 2 : ℂ) * cfg.βC * cfg.gen 0 +
        (a s 3 : ℂ) * cfg.gen 2 * cfg.gen 0 = (m : ℂ) * ((vB s : Ω) : ℂ)
      rw [hv_sum, Fin.sum_univ_four]
      have haC : ∀ j : Fin 4, (a s j : ℂ) = (m : ℂ) * (q s j : ℂ) := by
        intro j; exact_mod_cast ha s j
      rcases hy_vals with ⟨hy0, hy1, hy2, hy3⟩
      rw [hy0, hy1, hy2, hy3, haC 0, haC 1, haC 2, haC 3]
      ring
    rw [hEq]
    exact L_W.mul_mem (L_W.natCast_mem m)
      (IntermediateField.subset_adjoin B _ (Or.inl (vB s).2))
  · intro s
    have hEq : φ (algebraMap B (FractionRing (MvPolynomial (Fin 4) B)) (c s) *
         (algebraMap (MvPolynomial (Fin 4) B) (FractionRing (MvPolynomial (Fin 4) B))
            (MvPolynomial.X 2)) ^ (a s 2)) =
        ((cfg.E₀_in_Ω ⟨(vB s : Ω), hW (vB s).2⟩ : Ωˣ) : Ω) ^ m := by
      apply Subtype.ext
      have hE_eq : (((cfg.E₀_in_Ω ⟨(vB s : Ω), hW (vB s).2⟩ : Ωˣ) : Ω) : ℂ) ^ m =
          (r : ℂ) ^ (a s 1) * cfg.gen 2 ^ (a s 2) * (N : ℂ) ^ (a s 3) := by
        have hv_sum' : (⟨(vB s : Ω).1, hW (vB s).2⟩ : cfg.D₀) =
            ∑ j : Fin 4, q s j • bD₀_C j := (bD₀_C.sum_repr _).symm
        have hE_zsmul : ∀ (u : cfg.D₀) (z : ℤ), cfg.E₀ (z • u) = cfg.E₀ u ^ z := by
          intro u z
          have hnat : ∀ n : ℕ, cfg.E₀ (n • u) = cfg.E₀ u ^ n := by
            intro n; induction n with
            | zero => simp [cfg.hE₀_zero]
            | succ n ih => rw [succ_nsmul, cfg.hE₀_add, ih, pow_succ]
          have hneg : ∀ v : cfg.D₀, cfg.E₀ (-v) = (cfg.E₀ v)⁻¹ := by
            intro v
            apply eq_inv_of_mul_eq_one_left
            rw [← cfg.hE₀_add, neg_add_cancel, cfg.hE₀_zero]
          cases z with
          | ofNat n => simpa [Int.ofNat_eq_natCast, zpow_natCast] using hnat n
          | negSucc n =>
            rw [negSucc_zsmul, hneg, hnat (n + 1), zpow_negSucc]
        have hE_nsmul : ∀ (u : cfg.D₀) (n : ℕ), cfg.E₀ (n • u) = cfg.E₀ u ^ n := by
          intro u n; simpa using hE_zsmul u (n : ℤ)
        have hmd : m • (⟨(vB s : Ω).1, hW (vB s).2⟩ : cfg.D₀) =
            ∑ j : Fin 4, a s j • bD₀_C j := by
          rw [hv_sum', Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Int.cast_smul_eq_zsmul ℚ (a s j), ha s j, ← Nat.cast_smul_eq_nsmul ℚ m,
            smul_smul]
        have hE_sum : ∀ S : Finset (Fin 4), ∀ f : Fin 4 → cfg.D₀,
            cfg.E₀ (∑ j ∈ S, f j) = ∏ j ∈ S, cfg.E₀ (f j) := by
          intro S f
          induction S using Finset.induction with
          | empty => simp [cfg.hE₀_zero]
          | insert j S hj ih =>
            rw [Finset.sum_insert hj, cfg.hE₀_add, Finset.prod_insert hj, ih]
        have hunit_eq : cfg.E₀ ⟨(vB s : Ω).1, hW (vB s).2⟩ ^ m =
            ∏ j : Fin 4, cfg.E₀ (bD₀_C j) ^ (a s j) := by
          rw [← hE_nsmul, hmd, hE_sum]
          exact Finset.prod_congr rfl fun j _ => hE_zsmul (bD₀_C j) (a s j)
        have hC_eq := congrArg (fun u : ℂˣ => (u : ℂ)) hunit_eq
        have hb_val : ∀ j : Fin 4, ((cfg.E₀ (bD₀_C j) : ℂˣ) : ℂ) =
            ![1, (r : ℂ), cfg.gen 2, (N : ℂ)] j := by
          intro j
          have hEqj : bD₀_C j = ⟨cfg.y_C j, cfg.y_mem j⟩ := by
            apply Subtype.ext; exact hbD₀_C_apply j
          rw [hEqj]
          exact cfg.hE₀_y j
        simp only [Fin.prod_univ_four, Units.val_pow_eq_pow_val, Units.val_mul,
          Units.val_zpow_eq_zpow_val, hb_val] at hC_eq
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, one_zpow, one_mul] at hC_eq
        have hval : (((cfg.E₀_in_Ω ⟨(vB s : Ω), hW (vB s).2⟩ : Ωˣ) : Ω) : ℂ) =
            ((cfg.E₀ ⟨(vB s : Ω).1, hW (vB s).2⟩ : ℂˣ) : ℂ) := rfl
        rw [hval, hC_eq]
      have hφ_G : (φ (algebraMap B (FractionRing (MvPolynomial (Fin 4) B)) (c s) *
         (algebraMap (MvPolynomial (Fin 4) B) (FractionRing (MvPolynomial (Fin 4) B))
            (MvPolynomial.X 2)) ^ (a s 2)) : ℂ) =
          (r : ℂ) ^ (a s 1) * (N : ℂ) ^ (a s 3) * cfg.gen 2 ^ (a s 2) := by
        change cfg.Ω_sub.val (φ _) = _
        simp only [map_mul, map_zpow₀, AlgHom.commutes, hφ_X]
        rw [← hc_val s]
        rfl
      change (φ _ : ℂ) = cfg.Ω_sub.val (((cfg.E₀_in_Ω ⟨(vB s : Ω), hW (vB s).2⟩ : Ωˣ) : Ω) ^ m)
      rw [hφ_G, map_pow cfg.Ω_sub.val]
      change _ = (((cfg.E₀_in_Ω ⟨(vB s : Ω), hW (vB s).2⟩ : Ωˣ) : Ω) : ℂ) ^ m
      rw [hE_eq]
      ring
    rw [hEq]
    exact L_W.pow_mem (IntermediateField.subset_adjoin B _ (Or.inr ⟨vB s, rfl⟩)) m

end RatConfig

/-! ## Section 5: the countable ELA-field `K_r` (Theorem 6(b), (c)) -/

/-- Package a `RatConfig` as a `PartialExpSubfield` seeding the free ELA-closure chain. -/
noncomputable def RatConfig.toPartialExpSubfield {r : ℚ} {N : ℤ} (cfg : RatConfig r N) :
    PartialExpSubfield where
  F := cfg.Ω_sub
  hF_count := cfg.hΩ_count
  hF_algCl := cfg.hΩ_algCl
  D := cfg.D₀
  hD_le := cfg.hD₀_le
  E := cfg.E₀
  hE_zero := cfg.hE₀_zero
  hE_add := cfg.hE₀_add
  hE_mem := cfg.hE₀_mem
  hE_roots := cfg.hE₀_roots

/-- **R4.1b (Theorem 6 of `EXPONENTIAL_FIELD_BARRIER.md`).** -/
theorem r4_1b : PiTower.FrozenRound4.T_R4_1b := by
  classical
  intro r hr hnonint N hN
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
  let tK : Fin 3 → K := ![lam, β * lam, γ * lam]
  let T_r : Submodule ℚ K := Submodule.span ℚ (Set.range tK)
  let t : Fin 3 → T_r := fun j => ⟨tK j, Submodule.subset_span ⟨j, rfl⟩⟩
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
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance,
    elaExp P₀, τ, lam, β, γ, T_r, t,
    elaExp_zero P₀, elaExp_add P₀, elaExp_surjective P₀,
    ?_, ?_, ?_, ?_, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · -- `τ` transcendental
    intro halg
    apply cfg.hgen_ind.transcendental 1
    rcases halg with ⟨p, hp, hpeval⟩
    refine ⟨p.map (algebraMap ℚ ↥cfg.B₀), Polynomial.map_ne_zero hp, ?_⟩
    have hcomp : Polynomial.aeval (cfg.gen 1) (p.map (algebraMap ℚ ↥cfg.B₀)) =
        ((Polynomial.aeval τ p : K) : ℂ) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.aeval_def]
      exact (Polynomial.hom_eval₂ p (algebraMap ℚ K) K_sub.val.toRingHom τ).symm
    rw [hcomp, hpeval]; rfl
  · -- `β` algebraic
    have hr0 : (r : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr (by linarith)
    refine ⟨Polynomial.X ^ r.den - Polynomial.C (r ^ r.num), ?_, ?_⟩
    · intro h0
      have hc := congrArg (fun p : Polynomial ℚ => p.coeff r.den) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C, ↓reduceIte,
        r.pos.ne', Polynomial.coeff_zero, sub_zero] at hc
      exact one_ne_zero hc
    · apply Subtype.ext
      change K_sub.val (Polynomial.aeval β (Polynomial.X ^ r.den - Polynomial.C (r ^ r.num))) = 0
      rw [← Polynomial.aeval_algHom_apply]
      simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      change cfg.βC ^ r.den - algebraMap ℚ ℂ (r ^ r.num) = 0
      rw [cfg.hβ_eq, qPow_pow_den hr0]
      simp
  · -- `β` irrational
    rintro ⟨c, hc⟩
    apply cfg.hβ_irr c
    have h1 := congrArg (fun z : K => (z : ℂ)) hc
    rw [← map_ratCast K_sub.val c]
    exact h1
  · -- `γ` transcendental
    intro halg
    apply cfg.hgen_ind.transcendental 2
    rcases halg with ⟨p, hp, hpeval⟩
    refine ⟨p.map (algebraMap ℚ ↥cfg.B₀), Polynomial.map_ne_zero hp, ?_⟩
    have hcomp : Polynomial.aeval (cfg.gen 2) (p.map (algebraMap ℚ ↥cfg.B₀)) =
        ((Polynomial.aeval γ p : K) : ℂ) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.aeval_def]
      exact (Polynomial.hom_eval₂ p (algebraMap ℚ K) K_sub.val.toRingHom γ).symm
    rw [hcomp, hpeval]; rfl
  · -- `E(λ) = r`
    apply Subtype.ext
    have h := hE_y 1
    have hlam : lam = ⟨cfg.y_C 1, hyK 1⟩ := Subtype.ext hy1.symm
    rw [hlam]
    change _ = K_sub.val (r : K)
    rw [map_ratCast]
    rw [h]
    simp
  · -- `E(r λ) = β`
    apply Subtype.ext
    have hmem : (r : ℂ) * cfg.gen 0 ∈ cfg.D₀ := by
      have h1 : r • cfg.y_C 1 ∈ cfg.D₀ := cfg.D₀.smul_mem r (cfg.y_mem 1)
      rwa [Rat.smul_def, hy1] at h1
    change ((elaExpC P₀ ((r : K) * lam) : ℂˣ) : ℂ) = cfg.βC
    have hval : (((r : K) * lam : K) : ℂ) = (r : ℂ) * cfg.gen 0 := by
      change K_sub.val ((r : K) * lam) = _
      rw [map_mul, map_ratCast]
      rfl
    have hmem' : (((r : K) * lam : K) : ℂ) ∈ (elaChain P₀ 0).D := by
      rw [hval]; exact hmem
    rw [elaExpC_eq_stage P₀ _ 0 hmem']
    have h2 := cfg.hE₀_ry hmem
    have hsub : (⟨(((r : K) * lam : K) : ℂ), hmem'⟩ : cfg.D₀) = ⟨(r : ℂ) * cfg.gen 0, hmem⟩ :=
      Subtype.ext hval
    exact (congrArg (fun d : cfg.D₀ => ((cfg.E₀ d : ℂˣ) : ℂ)) hsub).trans h2
  · -- `E(β λ) = γ`
    apply Subtype.ext
    have hβl : β * lam = ⟨cfg.y_C 2, hyK 2⟩ := by
      apply Subtype.ext; change K_sub.val (β * lam) = _; rw [map_mul]; exact hy2.symm
    rw [hβl, hE_y 2]
    rfl
  · -- `E(γ λ) = N`
    apply Subtype.ext
    have hγl : γ * lam = ⟨cfg.y_C 3, hyK 3⟩ := by
      apply Subtype.ext; change K_sub.val (γ * lam) = _; rw [map_mul]; exact hy3.symm
    rw [hγl, hE_y 3]
    change _ = K_sub.val (N : K)
    rw [map_intCast]
    rfl
  · -- linear independence of `t`
    have hC : LinearIndependent ℚ (fun j : Fin 3 => cfg.y_C j.succ) :=
      cfg.hy_ind.comp _ (Fin.succ_injective _)
    have htK : LinearIndependent ℚ tK := by
      apply LinearIndependent.of_comp emb
      convert hC using 1
      funext j
      exact htK_C j
    exact LinearIndependent.of_comp T_r.subtype htK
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
          rw [hkC, Rat.smul_def, hy0]
          push_cast
          ring
        exact hEq ▸ hmem
      exact ⟨hzD₀, (cfg.hE₀_ker ⟨z.1, hzD₀⟩).mpr ⟨k, hkC⟩⟩
  · -- Zilber predimension on subspaces not containing `T_r`
    intro V hV_fd hnot_T
    unfold PiTower.FrozenRound4.ZilberPredimNonnegOverQBar
    rw [trdeg_adjoin_algCl_eq]
    rw [← Module.finrank_eq_rank ℚ V]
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
        change (v : ℂ) = ((tK i : K) : ℂ)
        rw [htK_C i]
        exact hvw.trans hwe
      exact hv_eq ▸ hvV
    have hT1b := cfg.predim_of_not_T hr hN W_Ω hW_le hW_T
    unfold ZilberPredimNonnegOverQBar at hT1b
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
      IntermediateField.adjoin ℚ (expGraphSet cfg.E₀_in_Ω W_Ω hW_le)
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

end PiTower.RationalTowerBarrier
