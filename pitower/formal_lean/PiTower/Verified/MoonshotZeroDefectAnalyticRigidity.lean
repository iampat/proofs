import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Calculus.MeanValue
import PiTower.Verified.BarrierSchanuelDefectAndEulerGs
import PiTower.Verified.PiTranscendental
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.CircleIntegral
import PiTower.Verified.FrozenRound4

/-!
# Moonshot R6.M1a: analytic zero-defect rigidity and the Lock 4 exponent balance

None of the round targets is proved here: not `π^π ∉ ℚ`, not `2^(2^√2) ∉ ℚ`, not
`^4 (22/7) ∉ ℤ`, not `^4 π ∉ ℤ`. The module records two unconditional pieces of evidence
about where a zero-defect argument has to come from.

## Part A: metric separation of `(ℂ, exp)` from its algebraic twists

For a ring automorphism `σ : ℂ ≃+* ℂ` put `E_σ = σ ∘ exp ∘ σ⁻¹` (`twistExp`). Then `σ` is an
isomorphism of exponential fields `(ℂ, exp) ≅ (ℂ, E_σ)`; in particular
* `satisfiesSchanuelDefect_twistUnit_iff`: `(ℂ, E_σ)` satisfies the defect-`k` Schanuel property
  (`BarrierSchanuelDefectAndEulerGs.SatisfiesSchanuelDefect`) iff `(ℂ, exp)` does, for every `k`
  (proved for every field of characteristic zero);
* `twistExp_eq_one_iff`: `ker E_σ = 2 σ(π) σ(i) ℤ`, and `sigma_towerWith`: towers transport.

Analytic pinning: `eq_exp_of_hom_of_hasDerivAt` (an additive-to-multiplicative `E : ℂ → ℂ` with
`HasDerivAt E 1 0` is `exp`), hence `analytic_pinning`: `HasDerivAt E_σ 1 0 → σ π = π ∨ σ π = -π`.
`exists_ringEquiv_pi_add_one` builds `σ` with `σ π = π + 1` (transcendence basis through `π`).
`metric_separation_theorem` packages it: this `E_σ` has the same Schanuel defect as `exp` at every
tuple size and kernel generator `π + 1`, yet `σ` is not continuous and `E_σ` is not
derivative-normalized. So every argument that only uses the exponential-field isomorphism type
cannot tell `π` from `π + 1`; the derivative normalization `exp'(0) = 1` does.

Not claimed: that `E_σ` itself is discontinuous, or that only `id` and `conj` commute with `exp`
(whether `Aut(ℂ, exp)` is larger is open, as far as we know).

## Part B: Lock 4, exponent balance of the two-by-two Kronecker grid

Parameter bookkeeping for an auxiliary polynomial with `L²` coefficients on `φ(z) = (e^{x₀z},
e^{x₁z})`, vanishing to order `T` at the `S²` grid points: Siegel count `T S² ≤ L²`,
Schwarz gain `T S² log ρ`, Cauchy growth term `L S ρ`.
* `kronecker_gain_le`: gain `≤ (√T / e) ·` growth term, for all parameters (sharp in the limit).
* `kronecker_stall`: strict deficit for every `T ≤ 7`, in particular `T = 1` (four exponentials).
* `kronecker_escape_of_eight_le`: for every `T ≥ 8` some scale escapes (O3: `T ≤ 7` is sharp).
  Derivatives only help when derivative values stay algebraic (a `𝔾_a` factor), which the
  `π^π` and `^4 π` grids do not provide; this last remark is prose, not a theorem.
* `sixExp_escape`, `balanceMargin_*`: controls; the `(2, 3)` grid and Gelfond–Schneider escape,
  `(2, 2)` has margin `0`, one variable has margin `-1`.
The statement "every classical determinant stalls" is a reading of these counts, not a theorem.
-/

namespace PiTower.MoonshotZeroDefectAnalyticRigidity

open Complex

theorem eq_exp_of_hom_of_hasDerivAt {E : ℂ → ℂ} (hE : ∀ z w, E (z + w) = E z * E w)
    (h0 : HasDerivAt E 1 0) : E = Complex.exp := by
  have hE0 : E 0 = 1 := by
    by_contra hne
    have h00 : E 0 = E 0 * E 0 := by simpa using hE 0 0
    have hz : E 0 = 0 := by
      have : E 0 * (E 0 - 1) = 0 := by ring_nf; linear_combination -h00
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd (sub_eq_zero.mp h) hne
    have hzero : E = fun _ => 0 := by
      funext z
      have := hE z 0
      rw [add_zero, hz, mul_zero] at this
      exact this
    rw [hzero] at h0
    have := h0.unique (hasDerivAt_const (0 : ℂ) (0 : ℂ))
    exact one_ne_zero this
  have hder : ∀ z, HasDerivAt E (E z) z := by
    intro z
    have h1 : HasDerivAt (fun w => E (w - z)) 1 z := by
      have : HasDerivAt E 1 (z - z) := by rw [sub_self]; exact h0
      exact this.comp_sub_const z z
    have h2 := h1.const_mul (E z)
    have hfun : (fun w => E z * E (w - z)) = E := by
      funext w
      rw [← hE, add_sub_cancel]
    rw [hfun, mul_one] at h2
    exact h2
  have hg : ∀ z, HasDerivAt (fun w => E w * Complex.exp (-w)) 0 z := by
    intro z
    have hx : HasDerivAt (fun w => Complex.exp (-w)) (Complex.exp (-z) * (-1)) z :=
      (Complex.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z)
    have := (hder z).mul hx
    convert this using 1
    ring
  have hdiff : Differentiable ℂ (fun w => E w * Complex.exp (-w)) :=
    fun z => (hg z).differentiableAt
  have hconst := is_const_of_deriv_eq_zero hdiff (fun z => (hg z).deriv)
  funext z
  have := hconst z 0
  simp only [neg_zero, Complex.exp_zero, mul_one, hE0] at this
  have hexp : Complex.exp (-z) * Complex.exp z = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  calc E z = E z * (Complex.exp (-z) * Complex.exp z) := by rw [hexp, mul_one]
    _ = (E z * Complex.exp (-z)) * Complex.exp z := by ring
    _ = Complex.exp z := by rw [this, one_mul]

/-! ## Twisted exponentials -/

noncomputable def twistExp (σ : ℂ ≃+* ℂ) (z : ℂ) : ℂ := σ (Complex.exp (σ.symm z))

theorem twistExp_apply_sigma (σ : ℂ ≃+* ℂ) (z : ℂ) :
    twistExp σ (σ z) = σ (Complex.exp z) := by
  simp [twistExp]

theorem twistExp_add (σ : ℂ ≃+* ℂ) (z w : ℂ) :
    twistExp σ (z + w) = twistExp σ z * twistExp σ w := by
  simp [twistExp, map_add, Complex.exp_add, map_mul]

theorem twistExp_zero (σ : ℂ ≃+* ℂ) : twistExp σ 0 = 1 := by
  simp [twistExp]

theorem twistExp_ne_zero (σ : ℂ ≃+* ℂ) (z : ℂ) : twistExp σ z ≠ 0 := by
  simp [twistExp, Complex.exp_ne_zero]

theorem twistExp_surjective (σ : ℂ ≃+* ℂ) {w : ℂ} (hw : w ≠ 0) :
    ∃ z, twistExp σ z = w := by
  refine ⟨σ (Complex.log (σ.symm w)), ?_⟩
  have : σ.symm w ≠ 0 := by simpa using hw
  simp [twistExp, Complex.exp_log this]

theorem sigma_I (σ : ℂ ≃+* ℂ) : σ Complex.I = Complex.I ∨ σ Complex.I = -Complex.I := by
  have h : σ Complex.I * σ Complex.I = Complex.I * Complex.I := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  exact mul_self_eq_mul_self_iff.mp h

theorem twistExp_eq_one_iff (σ : ℂ ≃+* ℂ) (z : ℂ) :
    twistExp σ z = 1 ↔
      ∃ n : ℤ, z = n * (2 * σ (Real.pi : ℂ) * σ Complex.I) := by
  have key : twistExp σ z = 1 ↔ Complex.exp (σ.symm z) = 1 := by
    constructor
    · intro h
      have := congrArg σ.symm h
      simpa [twistExp] using this
    · intro h
      simp [twistExp, h]
  rw [key, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have := congrArg σ hn
    simpa [map_mul, map_intCast, map_ofNat, mul_assoc] using this
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [hn]
    simp [map_mul, map_intCast, map_ofNat, mul_assoc]

theorem twistExp_log_sigma (σ : ℂ ≃+* ℂ) (b : ℂ) (hb : b ≠ 0) :
    twistExp σ (σ (Complex.log b)) = σ b := by
  rw [twistExp_apply_sigma, Complex.exp_log hb]

/-- Iterated tower with respect to an exponential `E`, a base `b` and a chosen logarithm `ℓ`. -/
noncomputable def towerWith (E : ℂ → ℂ) (ℓ : ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 => E (towerWith E ℓ n * ℓ)

theorem sigma_towerWith (σ : ℂ ≃+* ℂ) (ℓ : ℂ) (n : ℕ) :
    σ (towerWith Complex.exp ℓ n) = towerWith (twistExp σ) (σ ℓ) n := by
  induction n with
  | zero => simp [towerWith]
  | succ n ih => simp only [towerWith]; rw [← ih, ← map_mul, twistExp_apply_sigma]

theorem twistExp_refl : twistExp (RingEquiv.refl ℂ) = Complex.exp := by
  funext z; simp [twistExp]

theorem twistExp_conj : twistExp Complex.conjAe.toRingEquiv = Complex.exp := by
  have hs : ∀ z, Complex.conjAe.toRingEquiv.symm z = (starRingEnd ℂ) z := fun z => by
    rw [RingEquiv.symm_apply_eq]; simp
  funext z
  simp only [twistExp, hs]
  simp [← Complex.exp_conj]

theorem twistExp_eq_exp_of_continuous (σ : ℂ ≃+* ℂ) (hσ : Continuous σ) :
    twistExp σ = Complex.exp := by
  rcases Complex.ringHom_eq_id_or_conj_of_continuous (f := σ.toRingHom) hσ with h | h
  · funext z
    have h1 : ∀ x, σ x = x := fun x => by simpa using congrArg (fun f => f x) h
    have h2 : ∀ x, σ.symm x = x := fun x => by
      have := h1 (σ.symm x); rw [σ.apply_symm_apply] at this; exact this.symm
    simp [twistExp, h1, h2]
  · funext z
    have h1 : ∀ x, σ x = (starRingEnd ℂ) x := fun x => by simpa using congrArg (fun f => f x) h
    have h2 : ∀ x, σ.symm x = (starRingEnd ℂ) x := fun x => by
      have := h1 (σ.symm x); rw [σ.apply_symm_apply] at this
      have h3 := congrArg (starRingEnd ℂ) this
      rw [Complex.conj_conj] at h3
      exact h3.symm
    simp [twistExp, h1, h2, ← Complex.exp_conj]

/-- `Aut_cont(ℂ) = {id, conj}`: a wrapper of Mathlib's
`Complex.ringHom_eq_id_or_conj_of_continuous` for ring automorphisms. -/
theorem continuous_ringEquiv_eq_id_or_conj (σ : ℂ ≃+* ℂ) (hσ : Continuous σ) :
    (∀ z, σ z = z) ∨ (∀ z, σ z = (starRingEnd ℂ) z) := by
  rcases Complex.ringHom_eq_id_or_conj_of_continuous (f := σ.toRingHom) hσ with h | h
  · exact Or.inl fun z => by simpa using congrArg (fun f => f z) h
  · exact Or.inr fun z => by simpa using congrArg (fun f => f z) h

/-- A continuous automorphism of `ℂ` fixes `π`. -/
theorem continuous_ringEquiv_fix_pi (σ : ℂ ≃+* ℂ) (hσ : Continuous σ) :
    σ (Real.pi : ℂ) = Real.pi := by
  rcases continuous_ringEquiv_eq_id_or_conj σ hσ with h | h
  · exact h _
  · rw [h, Complex.conj_ofReal]

theorem twistExp_eq_exp_iff (σ : ℂ ≃+* ℂ) :
    twistExp σ = Complex.exp ↔ ∀ z, σ (Complex.exp z) = Complex.exp (σ z) := by
  constructor
  · intro h z
    rw [← twistExp_apply_sigma, h]
  · intro h
    funext z
    simp [twistExp, h]

/-- Pinning: if the twisted exponential is `exp`, then `σ π = ± π`. -/
theorem sigma_pi_of_twistExp_eq_exp (σ : ℂ ≃+* ℂ) (h : twistExp σ = Complex.exp) :
    σ (Real.pi : ℂ) = Real.pi ∨ σ (Real.pi : ℂ) = -Real.pi := by
  have hc := (twistExp_eq_exp_iff σ).mp h
  set τ : ℂ := 2 * Real.pi * Complex.I with hτ
  have hτ1 : Complex.exp τ = 1 := by
    rw [hτ]; exact Complex.exp_two_pi_mul_I
  -- σ τ is in the kernel
  have h1 : Complex.exp (σ τ) = 1 := by rw [← hc, hτ1, map_one]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
  -- σ⁻¹ τ is in the kernel
  have hcs : ∀ z, σ.symm (Complex.exp z) = Complex.exp (σ.symm z) := by
    intro z
    apply σ.injective
    rw [σ.apply_symm_apply, hc, σ.apply_symm_apply]
  have h2 : Complex.exp (σ.symm τ) = 1 := by rw [← hcs, hτ1, map_one]
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h2
  have hτne : τ ≠ 0 := by
    rw [hτ]; simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hmn : (m : ℂ) * n = 1 := by
    have : τ = σ (σ.symm τ) := (σ.apply_symm_apply τ).symm
    rw [hm, map_mul, map_intCast, ← hτ, hn] at this
    have h3 : τ * ((m : ℂ) * n - 1) = 0 := by linear_combination -this
    rcases mul_eq_zero.mp h3 with h | h
    · exact absurd h hτne
    · exact sub_eq_zero.mp h
  have hmnZ : m * n = 1 := by exact_mod_cast hmn
  have hn1 : n = 1 ∨ n = -1 := Int.eq_one_or_neg_one_of_mul_eq_one' hmnZ |>.elim
    (fun h => Or.inl h.2) (fun h => Or.inr h.2)
  have hστ : σ τ = 2 * σ (Real.pi : ℂ) * σ Complex.I := by
    rw [hτ, map_mul, map_mul, map_ofNat]
  have hπne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rcases sigma_I σ with hI | hI <;> rcases hn1 with h1' | h1' <;>
    rw [hστ, hI, h1'] at hn <;> push_cast at hn
  · left
    have : 2 * Complex.I * (σ (Real.pi : ℂ) - Real.pi) = 0 := by linear_combination hn
    simpa [Complex.I_ne_zero, sub_eq_zero] using this
  · right
    have : 2 * Complex.I * (σ (Real.pi : ℂ) + Real.pi) = 0 := by linear_combination hn
    simpa [Complex.I_ne_zero, add_eq_zero_iff_eq_neg] using this
  · right
    have : 2 * Complex.I * (σ (Real.pi : ℂ) + Real.pi) = 0 := by linear_combination -hn
    simpa [Complex.I_ne_zero, add_eq_zero_iff_eq_neg] using this
  · left
    have : 2 * Complex.I * (σ (Real.pi : ℂ) - Real.pi) = 0 := by linear_combination -hn
    simpa [Complex.I_ne_zero, sub_eq_zero] using this

theorem analytic_pinning (σ : ℂ ≃+* ℂ) (h : HasDerivAt (twistExp σ) 1 0) :
    σ (Real.pi : ℂ) = Real.pi ∨ σ (Real.pi : ℂ) = -Real.pi :=
  sigma_pi_of_twistExp_eq_exp σ (eq_exp_of_hom_of_hasDerivAt (twistExp_add σ) h)

/-! ## Transport of the Schanuel defect along field automorphisms -/

section Transport

open PiTower.BarrierSchanuelDefectAndEulerGs
open scoped Cardinal

variable {K : Type} [Field K] [CharZero K]

theorem sigma_mem_algebraicClosure (σ : K ≃+* K) {x : K} (hx : x ∈ algebraicClosure ℚ K) :
    σ x ∈ algebraicClosure ℚ K := by
  rw [mem_algebraicClosure_iff] at hx ⊢
  exact IsAlgebraic.algHom σ.toRingHom.toRatAlgHom hx

/-- Restriction of a field automorphism to `ℚ̄ = algebraicClosure ℚ K`. -/
noncomputable def algClRestrict (σ : K ≃+* K) :
    ↥(algebraicClosure ℚ K) →+* ↥(algebraicClosure ℚ K) where
  toFun x := ⟨σ x, sigma_mem_algebraicClosure σ x.2⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

theorem algClRestrict_surjective (σ : K ≃+* K) : Function.Surjective (algClRestrict σ) := by
  intro y
  refine ⟨⟨σ.symm y, sigma_mem_algebraicClosure σ.symm y.2⟩, ?_⟩
  ext; simp [algClRestrict]

theorem sigma_mem_adjoin (σ : K ≃+* K) (T : Set K) {x : K}
    (hx : x ∈ IntermediateField.adjoin ↥(algebraicClosure ℚ K) T) :
    σ x ∈ IntermediateField.adjoin ↥(algebraicClosure ℚ K) (σ '' T) := by
  have hle : (IntermediateField.adjoin ↥(algebraicClosure ℚ K) T).toSubfield ≤
      (IntermediateField.adjoin ↥(algebraicClosure ℚ K) (σ '' T)).toSubfield.comap
        σ.toRingHom := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro y (⟨q, rfl⟩ | hy)
    · rw [SetLike.mem_coe, Subfield.mem_comap, IntermediateField.mem_toSubfield]
      have : σ.toRingHom (algebraMap (↥(algebraicClosure ℚ K)) K q) =
          algebraMap (↥(algebraicClosure ℚ K)) K (algClRestrict σ q) := rfl
      rw [this]
      exact IntermediateField.algebraMap_mem _ _
    · rw [SetLike.mem_coe, Subfield.mem_comap, IntermediateField.mem_toSubfield]
      exact IntermediateField.subset_adjoin _ _ ⟨y, hy, rfl⟩
  exact hle hx

/-- Restriction of `σ` to `ℚ̄(T) → ℚ̄(σ T)`. -/
noncomputable def adjRestrict (σ : K ≃+* K) (T : Set K) :
    ↥(IntermediateField.adjoin ↥(algebraicClosure ℚ K) T) →+*
      ↥(IntermediateField.adjoin ↥(algebraicClosure ℚ K) (σ '' T)) where
  toFun x := ⟨σ x, sigma_mem_adjoin σ T x.2⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

theorem adjRestrict_injective (σ : K ≃+* K) (T : Set K) :
    Function.Injective (adjRestrict σ T) := by
  intro x y h
  have := congrArg Subtype.val h
  exact Subtype.ext (σ.injective this)

/-- Transcendence degree over `ℚ̄` cannot drop along a field automorphism. -/
theorem trdeg_adjoin_le_image (σ : K ≃+* K) (T : Set K) :
    Algebra.trdeg ↥(algebraicClosure ℚ K)
        ↥(IntermediateField.adjoin ↥(algebraicClosure ℚ K) T) ≤
      Algebra.trdeg ↥(algebraicClosure ℚ K)
        ↥(IntermediateField.adjoin ↥(algebraicClosure ℚ K) (σ '' T)) := by
  rw [Algebra.trdeg]
  refine ciSup_le' fun s => ?_
  have H := s.2.ringHom_of_comp_eq (algClRestrict σ) (adjRestrict σ T)
    (algClRestrict_surjective σ) (adjRestrict_injective σ T) (by ext x; rfl)
  exact H.cardinalMk_le_trdeg

/-- Twist of an exponential map `E : K → Kˣ` by a field automorphism `σ`. -/
noncomputable def twistUnit (σ : K ≃+* K) (E : K → Kˣ) (z : K) : Kˣ :=
  Units.map σ.toRingHom.toMonoidHom (E (σ.symm z))

omit [CharZero K] in
theorem coe_twistUnit (σ : K ≃+* K) (E : K → Kˣ) (z : K) :
    ((twistUnit σ E z : Kˣ) : K) = σ ((E (σ.symm z) : Kˣ) : K) := rfl

omit [CharZero K] in
theorem twistUnit_symm_twistUnit (σ : K ≃+* K) (E : K → Kˣ) :
    twistUnit σ.symm (twistUnit σ E) = E := by
  funext z
  ext
  simp [coe_twistUnit]

theorem satisfiesSchanuelDefect_twistUnit (σ : K ≃+* K) (E : K → Kˣ) (k : ℕ)
    (h : SatisfiesSchanuelDefect K E k) : SatisfiesSchanuelDefect K (twistUnit σ E) k := by
  intro n lam hlam
  set lam' : Fin n → K := fun i => σ.symm (lam i) with hlam'def
  have hlam' : LinearIndependent ℚ lam' :=
    hlam.map' (σ.symm.toRatAlgEquiv.toLinearEquiv.toLinearMap) (LinearEquiv.ker _)
  have h1 := h n lam' hlam'
  have hset : Set.range lam ∪ Set.range (fun i => ((twistUnit σ E (lam i) : Kˣ) : K)) =
      σ '' (Set.range lam' ∪ Set.range (fun i => ((E (lam' i) : Kˣ) : K))) := by
    rw [Set.image_union, ← Set.range_comp, ← Set.range_comp]
    congr 1
    congr 1; funext i; simp [lam']
  rw [hset]
  calc (n : Cardinal) ≤ _ := h1
    _ ≤ _ := by gcongr; exact trdeg_adjoin_le_image σ _

/-- The defect-`k` Schanuel property is an invariant of the exponential-field isomorphism type. -/
theorem satisfiesSchanuelDefect_twistUnit_iff (σ : K ≃+* K) (E : K → Kˣ) (k : ℕ) :
    SatisfiesSchanuelDefect K (twistUnit σ E) k ↔ SatisfiesSchanuelDefect K E k := by
  refine ⟨fun h => ?_, satisfiesSchanuelDefect_twistUnit σ E k⟩
  have := satisfiesSchanuelDefect_twistUnit σ.symm (twistUnit σ E) k h
  rwa [twistUnit_symm_twistUnit] at this

end Transport

theorem coe_twistUnit_complexExpUnit (σ : ℂ ≃+* ℂ) (z : ℂ) :
    ((twistUnit σ PiTower.BarrierSchanuelDefectAndEulerGs.complexExpUnit z : ℂˣ) : ℂ) =
      twistExp σ z := rfl

/-! ## A discontinuous automorphism of `ℂ` moving `π` to `π + 1` -/

theorem transcendental_pi_complex' : Transcendental ℚ (Real.pi : ℂ) :=
  (transcendental_algebraMap_iff (R := ℚ) (S := ℝ) (A := ℂ) (algebraMap ℝ ℂ).injective).mpr
    PiTower.transcendental_pi

open MvPolynomial in
/-- There is a ring automorphism `σ` of `ℂ` with `σ π = π + 1` (transcendence basis through `π`,
translation `X_π ↦ X_π + 1` on the polynomial ring, extension to the algebraic closure). -/
theorem exists_ringEquiv_pi_add_one :
    ∃ σ : ℂ ≃+* ℂ, σ (Real.pi : ℂ) = Real.pi + 1 := by
  have hind : AlgebraicIndepOn ℚ id ({(Real.pi : ℂ)} : Set ℂ) := by
    let hu : Unique ({(Real.pi : ℂ)} : Set ℂ) := Set.uniqueSingleton _
    have h1 : AlgebraicIndependent ℚ (fun x : ({(Real.pi : ℂ)} : Set ℂ) => (x : ℂ)) :=
      (algebraicIndependent_unique_type_iff (R := ℚ) (A := ℂ)
        (x := fun x : ({(Real.pi : ℂ)} : Set ℂ) => (x : ℂ))).mpr transcendental_pi_complex'
    exact h1
  obtain ⟨t, hst, ht⟩ := exists_isTranscendenceBasis_superset hind
  let v : t → ℂ := (↑)
  let i0 : t := ⟨Real.pi, hst rfl⟩
  let c : t → ℚ := fun j => if j = i0 then 1 else 0
  let φf : MvPolynomial t ℚ →ₐ[ℚ] MvPolynomial t ℚ := aeval (fun j => X j + C (c j))
  let φb : MvPolynomial t ℚ →ₐ[ℚ] MvPolynomial t ℚ := aeval (fun j => X j - C (c j))
  let φ : MvPolynomial t ℚ ≃ₐ[ℚ] MvPolynomial t ℚ :=
    AlgEquiv.ofAlgHom φf φb (by ext j; simp [φf, φb]) (by ext j; simp [φf, φb])
  let ev := ht.1.aevalEquiv
  let e : Algebra.adjoin ℚ (Set.range v) ≃+* Algebra.adjoin ℚ (Set.range v) :=
    (ev.symm.trans (φ.trans ev)).toRingEquiv
  let _ := IsAlgClosed.isAlgClosure_of_transcendence_basis v ht
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ e, ?_⟩
  have hπ : (Real.pi : ℂ) = algebraMap (Algebra.adjoin ℚ (Set.range v)) ℂ (ev (X i0)) := by
    rw [AlgebraicIndependent.algebraMap_aevalEquiv, aeval_X]
  rw [hπ, IsAlgClosure.equivOfEquiv_algebraMap]
  have he : e (ev (X i0)) = ev (X i0 + C 1) := by
    simp [e, φ, φf, c]
  rw [he, AlgebraicIndependent.algebraMap_aevalEquiv, map_add, aeval_X, aeval_C, map_one,
    ← hπ]

/-! ## Real towers and the metric separation theorem -/

theorem towerWith_exp_log (t : ℝ) (ht : 0 < t) (n : ℕ) :
    towerWith Complex.exp (Real.log t : ℂ) n = (PiTower.FrozenRound4.tetration t n : ℂ) := by
  induction n with
  | zero => simp [towerWith, PiTower.FrozenRound4.tetration]
  | succ n ih =>
    simp only [towerWith, PiTower.FrozenRound4.tetration]
    rw [ih, Real.rpow_def_of_pos ht, ← Complex.ofReal_mul, ← Complex.ofReal_exp, mul_comm]

theorem exp_log_pi_complex : Complex.exp (Real.log Real.pi : ℂ) = (Real.pi : ℂ) := by
  rw [← Complex.ofReal_exp, Real.exp_log Real.pi_pos]

theorem pi_add_one_ne_pm_pi :
    (Real.pi : ℂ) + 1 ≠ Real.pi ∧ (Real.pi : ℂ) + 1 ≠ -Real.pi := by
  constructor
  · intro h
    have : (1 : ℂ) = 0 := by linear_combination h
    exact one_ne_zero this
  · intro h
    have h2 : ((2 * Real.pi + 1 : ℝ) : ℂ) = 0 := by push_cast; linear_combination h
    have h3 : (2 * Real.pi + 1 : ℝ) = 0 := by exact_mod_cast h2
    linarith [Real.pi_pos]

/-- **Metric separation theorem.** There is a ring automorphism `σ` of `ℂ` such that the
twisted exponential `E_σ = σ ∘ exp ∘ σ⁻¹` is isomorphic to `(ℂ, exp)` as an exponential field
(so it has the same Schanuel defect at every tuple size, and every rational value of a real
`π`-tower, such as `π^π = p/q` or `^4 π = N`, is also a value of the `E_σ`-tower over `σ π`),
its kernel is generated by `2 (π + 1) σ(i)`, yet `σ` is not continuous and `E_σ` does not have
complex derivative `1` at `0`. -/
theorem metric_separation_theorem :
    ∃ σ : ℂ ≃+* ℂ,
      σ (Real.pi : ℂ) = Real.pi + 1 ∧
      (∀ z w, twistExp σ (z + w) = twistExp σ z * twistExp σ w) ∧
      (∀ w : ℂ, w ≠ 0 → ∃ z, twistExp σ z = w) ∧
      (σ Complex.I = Complex.I ∨ σ Complex.I = -Complex.I) ∧
      (∀ z, twistExp σ z = 1 ↔
        ∃ n : ℤ, z = n * (2 * ((Real.pi : ℂ) + 1) * σ Complex.I)) ∧
      (∀ k : ℕ, PiTower.BarrierSchanuelDefectAndEulerGs.SatisfiesSchanuelDefect ℂ
          (twistUnit σ PiTower.BarrierSchanuelDefectAndEulerGs.complexExpUnit) k ↔
        PiTower.BarrierSchanuelDefectAndEulerGs.SatisfiesSchanuelDefect ℂ
          PiTower.BarrierSchanuelDefectAndEulerGs.complexExpUnit k) ∧
      twistExp σ (σ (Real.log Real.pi : ℂ)) = Real.pi + 1 ∧
      (∀ (h : ℕ) (q : ℚ), PiTower.FrozenRound4.tetration Real.pi h = q →
        towerWith (twistExp σ) (σ (Real.log Real.pi : ℂ)) h = q) ∧
      ¬ Continuous σ ∧
      ¬ HasDerivAt (twistExp σ) 1 0 ∧
      twistExp σ ≠ Complex.exp := by
  obtain ⟨σ, hσ⟩ := exists_ringEquiv_pi_add_one
  have hnot : twistExp σ ≠ Complex.exp := by
    intro h
    rcases sigma_pi_of_twistExp_eq_exp σ h with h1 | h1 <;> rw [hσ] at h1
    · exact pi_add_one_ne_pm_pi.1 h1
    · exact pi_add_one_ne_pm_pi.2 h1
  refine ⟨σ, hσ, twistExp_add σ, fun w hw => twistExp_surjective σ hw, sigma_I σ, ?_,
    fun k => satisfiesSchanuelDefect_twistUnit_iff σ _ k, ?_, ?_, ?_, ?_, hnot⟩
  · intro z; rw [twistExp_eq_one_iff, hσ]
  · rw [twistExp_apply_sigma, exp_log_pi_complex, hσ]
  · intro h q hq
    rw [← sigma_towerWith, towerWith_exp_log Real.pi Real.pi_pos, hq]
    push_cast
    exact map_ratCast σ q
  · exact fun hc => hnot (twistExp_eq_exp_of_continuous σ hc)
  · exact fun hd => hnot (eq_exp_of_hom_of_hasDerivAt (twistExp_add σ) hd)

/-- The analytic facts of `(ℂ, exp)` used above, all unconditional. -/
theorem complexExp_analytic_package :
    HasDerivAt Complex.exp 1 0 ∧
    (∀ x : ℝ, x + 1 ≤ Real.exp x) ∧
    (∀ R : ℝ, 0 < R → (∮ z in C(0, R), z⁻¹) = 2 * Real.pi * Complex.I) ∧
    (∀ E : ℂ → ℂ, (∀ z w, E (z + w) = E z * E w) → HasDerivAt E 1 0 → E = Complex.exp) := by
  refine ⟨by simpa using Complex.hasDerivAt_exp 0, Real.add_one_le_exp, ?_,
    fun E hE h0 => eq_exp_of_hom_of_hasDerivAt hE h0⟩
  intro R hR
  have := circleIntegral.integral_sub_inv_of_mem_ball (c := 0) (w := 0) (R := R)
    (by simpa using hR)
  simpa using this

/-! ## O3 witnesses for the uniqueness engine -/

theorem o3_scaled_exp_witness :
    (∀ z w : ℂ, Complex.exp (2 * (z + w)) = Complex.exp (2 * z) * Complex.exp (2 * w)) ∧
    HasDerivAt (fun z : ℂ => Complex.exp (2 * z)) 2 0 ∧
    (fun z : ℂ => Complex.exp (2 * z)) ≠ Complex.exp := by
  refine ⟨fun z w => by rw [mul_add, Complex.exp_add], ?_, ?_⟩
  · have := ((hasDerivAt_id (0 : ℂ)).const_mul (2 : ℂ)).cexp
    convert this using 1 <;> simp
  · intro h
    have h1 := congrFun h (Real.pi * Complex.I)
    have h2 : Complex.exp (2 * (Real.pi * Complex.I)) = 1 := by
      rw [← mul_assoc]; exact Complex.exp_two_pi_mul_I
    rw [h2, Complex.exp_pi_mul_I] at h1
    norm_num at h1

theorem o3_conj_exp_witness :
    Continuous (fun z : ℂ => Complex.exp ((starRingEnd ℂ) z)) ∧
    (∀ z w : ℂ, Complex.exp ((starRingEnd ℂ) (z + w)) =
      Complex.exp ((starRingEnd ℂ) z) * Complex.exp ((starRingEnd ℂ) w)) ∧
    (fun z : ℂ => Complex.exp ((starRingEnd ℂ) z)) ≠ Complex.exp := by
  refine ⟨Complex.continuous_exp.comp Complex.continuous_conj,
    fun z w => by rw [map_add, Complex.exp_add], ?_⟩
  intro h
  have h1 := congrFun h ((Real.pi / 2 : ℝ) * Complex.I)
  have hc : (starRingEnd ℂ) ((Real.pi / 2 : ℝ) * Complex.I) = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  rw [hc, Complex.exp_mul_I, Complex.exp_mul_I] at h1
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_two, Real.sin_pi_div_two] at h1
  have h2 : Complex.I = 0 := by
    have : (2 : ℂ) * Complex.I = 0 := by push_cast at h1; linear_combination -h1
    simp at this
  exact Complex.I_ne_zero h2

/-! ## Exponent balance for the two-by-two Kronecker grid -/

theorem log_le_div_exp_one {ρ : ℝ} (hρ : 0 < ρ) : Real.log ρ ≤ ρ / Real.exp 1 := by
  have h := Real.add_one_le_exp (Real.log ρ - 1)
  rw [Real.exp_sub, Real.exp_log hρ] at h
  linarith

theorem sqrt_mul_le_of_sq_le (T S L : ℕ) (hsieg : T * S ^ 2 ≤ L ^ 2) :
    Real.sqrt T * S ≤ L := by
  have h1 : ((T : ℝ) * S ^ 2) ≤ (L : ℝ) ^ 2 := by exact_mod_cast hsieg
  have h2 := Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _),
    Real.sqrt_sq (Nat.cast_nonneg _)] at h2

/-- **Growth ceiling.** Unknowns `L²` at least the conditions `T S²`: the Schwarz gain
`T S² log ρ` is at most `√T / e` times the Cauchy growth term `L S ρ`. -/
theorem kronecker_gain_le (T S L : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (hsieg : T * S ^ 2 ≤ L ^ 2) :
    (T : ℝ) * S ^ 2 * Real.log ρ ≤ Real.sqrt T / Real.exp 1 * ((L : ℝ) * S * ρ) := by
  have hsq := sqrt_mul_le_of_sq_le T S L hsieg
  have hT : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hS : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have hsT : 0 ≤ Real.sqrt T := Real.sqrt_nonneg _
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  rcases le_or_gt (Real.log ρ) 0 with hl | hl
  · have : (T : ℝ) * S ^ 2 * Real.log ρ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hl
    exact this.trans (by positivity)
  · calc (T : ℝ) * S ^ 2 * Real.log ρ
        = Real.sqrt T * (Real.sqrt T * S) * S * Real.log ρ := by
          linear_combination (-(S : ℝ) ^ 2 * Real.log ρ) * hT
      _ ≤ Real.sqrt T * L * S * Real.log ρ := by gcongr
      _ ≤ Real.sqrt T * L * S * (ρ / Real.exp 1) := by
          gcongr; exact log_le_div_exp_one hρ
      _ = Real.sqrt T / Real.exp 1 * ((L : ℝ) * S * ρ) := by field_simp

theorem sqrt_seven_lt_exp_one : Real.sqrt 7 < Real.exp 1 := by
  have he := Real.exp_one_gt_d9
  rw [Real.sqrt_lt' (by linarith)]
  nlinarith

/-- **Stall for `T ≤ 7`.** For multiplicity `T ≤ 7` (in particular without derivatives, `T = 1`),
the Schwarz gain is strictly below the Cauchy growth term at every grid size, every degree
satisfying the Siegel count, and every radius ratio. -/
theorem kronecker_stall (T S L : ℕ) (hT : T ≤ 7) (hS : 1 ≤ S) (hL : 1 ≤ L) {ρ : ℝ}
    (hρ : 0 < ρ) (hsieg : T * S ^ 2 ≤ L ^ 2) :
    (T : ℝ) * S ^ 2 * Real.log ρ < (L : ℝ) * S * ρ := by
  have h1 := kronecker_gain_le T S L hρ hsieg
  have hc : 0 < (L : ℝ) * S * ρ := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have : (1 : ℝ) ≤ S := by exact_mod_cast hS
    positivity
  have h7 : Real.sqrt T ≤ Real.sqrt 7 := Real.sqrt_le_sqrt (by exact_mod_cast hT)
  have hr : Real.sqrt T / Real.exp 1 < 1 := by
    rw [div_lt_one (Real.exp_pos 1)]
    exact h7.trans_lt sqrt_seven_lt_exp_one
  calc (T : ℝ) * S ^ 2 * Real.log ρ ≤ Real.sqrt T / Real.exp 1 * ((L : ℝ) * S * ρ) := h1
    _ < 1 * ((L : ℝ) * S * ρ) := by gcongr
    _ = (L : ℝ) * S * ρ := one_mul _

/-- Four-exponentials case `T = 1`: zero asymptotic margin, strict deficit at every scale. -/
theorem fourExp_no_derivative_stall (S L : ℕ) (hS : 1 ≤ S) (hL : 1 ≤ L) {ρ : ℝ} (hρ : 0 < ρ)
    (hsieg : S ^ 2 ≤ L ^ 2) :
    (S : ℝ) ^ 2 * Real.log ρ < (L : ℝ) * S * ρ := by
  have := kronecker_stall 1 S L (by norm_num) hS hL hρ (by simpa using hsieg)
  simpa using this

theorem exp_one_lt_sqrt_eight : Real.exp 1 < Real.sqrt 8 := by
  have he := Real.exp_one_lt_d9
  rw [Real.lt_sqrt (by positivity)]
  nlinarith [Real.exp_pos 1]

/-- **Escape for `T ≥ 8`** (O3: the bound `T ≤ 7` in `kronecker_stall` is sharp): for every
`T ≥ 8` there are a grid size `S` and a degree `L` with strictly more unknowns than conditions
for which the Schwarz gain beats the Cauchy growth term at `ρ = e`. -/
theorem kronecker_escape_of_eight_le (T : ℕ) (hT : 8 ≤ T) :
    ∃ S L : ℕ, 1 ≤ S ∧ T * S ^ 2 < L ^ 2 ∧
      (L : ℝ) * S * Real.exp 1 < (T : ℝ) * S ^ 2 * Real.log (Real.exp 1) := by
  set a : ℝ := Real.sqrt T with ha
  have he := Real.exp_pos 1
  have ha8 : Real.sqrt 8 ≤ a := Real.sqrt_le_sqrt (by exact_mod_cast hT)
  have hae : Real.exp 1 < a := exp_one_lt_sqrt_eight.trans_le ha8
  have ha0 : 0 < a := he.trans hae
  have haa : a * a = T := Real.mul_self_sqrt (Nat.cast_nonneg _)
  set δ : ℝ := a - Real.exp 1 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set S : ℕ := ⌈2 * Real.exp 1 / (a * δ)⌉₊ + 1 with hSdef
  have hS1 : 1 ≤ S := by omega
  have hSr : 2 * Real.exp 1 / (a * δ) < S := by
    rw [hSdef]; push_cast
    linarith [Nat.le_ceil (2 * Real.exp 1 / (a * δ))]
  have hSpos : (0 : ℝ) < S := by exact_mod_cast hS1
  have hkey : 2 * Real.exp 1 < a * δ * S := by
    rw [div_lt_iff₀ (by positivity)] at hSr; linarith
  set L : ℕ := ⌈a * S⌉₊ + 1 with hLdef
  have hL1 : a * S < L := by
    rw [hLdef]; push_cast; linarith [Nat.le_ceil (a * S)]
  have hL2 : (L : ℝ) ≤ a * S + 2 := by
    rw [hLdef]; push_cast
    linarith [Nat.ceil_lt_add_one (show 0 ≤ a * S by positivity)]
  refine ⟨S, L, hS1, ?_, ?_⟩
  · have h1 : (T : ℝ) * S ^ 2 < (L : ℝ) ^ 2 := by
      have : (T : ℝ) * S ^ 2 = (a * S) ^ 2 := by rw [← haa]; ring
      rw [this]
      exact pow_lt_pow_left₀ hL1 (by positivity) (by norm_num)
    exact_mod_cast h1
  · rw [Real.log_exp, mul_one]
    have : (T : ℝ) * S ^ 2 = a * a * S ^ 2 := by rw [haa]
    rw [this]
    calc (L : ℝ) * S * Real.exp 1 ≤ (a * S + 2) * S * Real.exp 1 := by gcongr
      _ = a * Real.exp 1 * S ^ 2 + 2 * Real.exp 1 * S := by ring
      _ < a * Real.exp 1 * S ^ 2 + a * δ * S * S := by gcongr
      _ = a * a * S ^ 2 := by rw [hδ]; ring

/-- Siegel-count hypothesis is necessary in `kronecker_stall` (O3). -/
theorem o3_siegel_count_necessary :
    ¬ (1 * 3 ^ 2 ≤ 1 ^ 2) ∧
      ((1 : ℕ) : ℝ) * (3 : ℕ) * Real.exp 1 < ((1 : ℕ) : ℝ) * (3 : ℕ) ^ 2 * Real.log (Real.exp 1) := by
  refine ⟨by norm_num, ?_⟩
  have := Real.exp_one_lt_d9
  rw [Real.log_exp]; push_cast; nlinarith

/-- **Six-exponentials control** (`(d, ℓ) = (2, 3)`): with `S = k²`, `L = k³` the count
`S³ ≤ L²` holds and the gain `S³` beats the growth term `L S e` for every `k ≥ 3`. -/
theorem sixExp_escape (k : ℕ) (hk : 3 ≤ k) :
    (k ^ 2) ^ 3 ≤ (k ^ 3) ^ 2 ∧
      ((k ^ 3 : ℕ) : ℝ) * (k ^ 2 : ℕ) * Real.exp 1 <
        ((k ^ 2 : ℕ) : ℝ) ^ 3 * Real.log (Real.exp 1) := by
  refine ⟨by rw [← pow_mul, ← pow_mul], ?_⟩
  rw [Real.log_exp, mul_one]
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have he : Real.exp 1 < k := by linarith [Real.exp_one_lt_d9]
  have hk0 : (0 : ℝ) < (k : ℝ) ^ 5 := by positivity
  push_cast
  calc (k : ℝ) ^ 3 * (k : ℝ) ^ 2 * Real.exp 1 = (k : ℝ) ^ 5 * Real.exp 1 := by ring
    _ < (k : ℝ) ^ 5 * k := by gcongr
    _ = ((k : ℝ) ^ 2) ^ 3 := by ring

/-- Exponent model: degree `S^δ`, multiplicity `S^τ`, grid `S^ℓ` in `d` exponentials with
`d δ = τ + ℓ`; margin = gain exponent `τ + ℓ` minus growth exponent `δ + 1`. -/
def balanceMargin (d ℓ τ : ℚ) : ℚ := (τ + ℓ) - ((τ + ℓ) / d + 1)

theorem balanceMargin_pos_iff (d ℓ : ℚ) (hd : 0 < d) :
    0 < balanceMargin d ℓ 0 ↔ d + ℓ < d * ℓ := by
  have h : balanceMargin d ℓ 0 = (d * ℓ - (d + ℓ)) / d := by
    unfold balanceMargin; field_simp; ring
  rw [h, div_pos_iff_of_pos_right hd, sub_pos]

theorem balanceMargin_fourExp : balanceMargin 2 2 0 = 0 := by norm_num [balanceMargin]

theorem balanceMargin_sixExp : balanceMargin 2 3 0 = 1 / 2 := by norm_num [balanceMargin]

theorem balanceMargin_gelfondSchneider : balanceMargin 2 1 2 = 1 / 2 := by
  norm_num [balanceMargin]

theorem balanceMargin_one_variable (ℓ τ : ℚ) : balanceMargin 1 ℓ τ = -1 := by
  unfold balanceMargin; ring

/-- **Lock 4 (exponent balance on the two-by-two Kronecker grid), summary.**
(i) multiplicity `T ≤ 7` (in particular `T = 1`, the four-exponentials setting without
derivatives): strict deficit at every scale; (ii) `T ≥ 8`: an escaping scale exists;
(iii) the `(2, 3)` grid (six exponentials) escapes without derivatives; (iv) in the exponent model
the no-derivative margin is positive iff `d + ℓ < d ℓ`, zero at `(2, 2)`. -/
theorem lock4_kronecker_exponent_balance :
    (∀ (T S L : ℕ), T ≤ 7 → 1 ≤ S → 1 ≤ L → ∀ ρ : ℝ, 0 < ρ → T * S ^ 2 ≤ L ^ 2 →
      (T : ℝ) * S ^ 2 * Real.log ρ < (L : ℝ) * S * ρ) ∧
    (∀ T : ℕ, 8 ≤ T → ∃ S L : ℕ, 1 ≤ S ∧ T * S ^ 2 < L ^ 2 ∧
      (L : ℝ) * S * Real.exp 1 < (T : ℝ) * S ^ 2 * Real.log (Real.exp 1)) ∧
    (∀ k : ℕ, 3 ≤ k → (k ^ 2) ^ 3 ≤ (k ^ 3) ^ 2 ∧
      ((k ^ 3 : ℕ) : ℝ) * (k ^ 2 : ℕ) * Real.exp 1 <
        ((k ^ 2 : ℕ) : ℝ) ^ 3 * Real.log (Real.exp 1)) ∧
    (∀ d ℓ : ℚ, 0 < d → (0 < balanceMargin d ℓ 0 ↔ d + ℓ < d * ℓ)) ∧
    balanceMargin 2 2 0 = 0 :=
  ⟨fun T S L hT hS hL _ hρ hs => kronecker_stall T S L hT hS hL hρ hs,
    kronecker_escape_of_eight_le, sixExp_escape, balanceMargin_pos_iff,
    balanceMargin_fourExp⟩

end PiTower.MoonshotZeroDefectAnalyticRigidity
