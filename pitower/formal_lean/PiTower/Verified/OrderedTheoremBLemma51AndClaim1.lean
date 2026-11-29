import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Dimension.RankNullity
import PiTower.Verified.CauchyRiemannAndDim3
import PiTower.Verified.OrderedFourPointPredim
import PiTower.Verified.OrderedTrigCollapse

/-!
# Ordered Theorem B, algebraic core: Lemma 5.1, Claim 1 and a conditional base step
(`PiTower.Verified.OrderedTheoremBLemma51AndClaim1`, Round 5 task `R5.14c`)

Clean-room formalization of the unformalized algebraic core of §§5–6 of
`curriculum_memory/ORDERED_EXP_BARRIER_STUDY.md` ("Lock 2"). Indices: the study's `q₁..q₄` are
the `Fin 4` coordinates `0..3`; `W₀ = 1`.

1. **Lemma 5.1, `dim V_rel ≤ 1` (unconditional, Section 1).** `vRel W₁ W₂ W₃` is the kernel of
   `q ↦ q₀ + q₁W₁ + q₂W₂ + q₃W₃` on `ℚ⁴`. Rank-nullity gives
   `dim V_rel + dim span{1, W₁, W₂, W₃} = 4`; with
   `CauchyRiemannAndDim3.dim_span_superroot_ge_three` this yields `dim V_rel ≤ 1` for every
   non-integer `t > 1` and for the super-root `t_N ∈ (3, 4)` (`finrank_vRel_superroot_le_one`).
2. **Claim 1 (unconditional, Sections 2–3).** The linearised constraint map
   `q ↦ (q₀/W₁ - Λq₁, q₁/W₂ - Λq₂, q₂/W₃ - Λq₃)` has kernel exactly
   `ℝ · (Λ³W₁W₂W₃, Λ²W₂W₃, ΛW₃, 1)`, of dimension `1` (needs only `W_j ≠ 0`); its pairing with `(1, W₁, W₂, W₃)` is
   `Λ³W₁W₂W₃ + Λ²W₁W₂W₃ + ΛW₂W₃ + W₃ > 0` for `Λ, W_j > 0`; hence the kernel meets the whole
   relation hyperplane only in `0`, the map is injective there, and every nonzero relation has a
   nonzero coordinate derivative. The defect function `ν_q` is defined with `Real.log`, and
   `HasDerivAt` along each coordinate proves these entries are its partial derivatives, with
   `∂ν_q/∂η₀ = -(q₀ + q₁W₁ + q₂W₂ + q₃W₃) = 0` on relations. All of it holds at the real tower
   (`nuQ_base_superroot`).
3. **The `f''/f` classification (unconditional, Section 4).** For `f = t^a (α + βt)^b`,
   `f' = f g'` and `f'' = f · Q / (t²(α + βt)²)` with
   `Q = β²(a+b)(a+b-1)t² + 2aαβ(a+b-1)t + aα²(a-1)` (`HasDerivAt`). For `α, β ≠ 0`, `Q ≡ 0` iff
   `(a, b) ∈ {(0,0), (0,1), (1,0)}`; the study's case `α = a, β = b` needs no side condition. If
   `f` is affine on an open interval then `Q ≡ 0` (`fQ_eq_zero_of_affine`), so `(a, b)` is one of
   these three (`affine_fPow_classification`, `affine_fPow_study_classification`): the analytic
   step of Lemma 5.1. The weaker "no double pole at `0`, `-α/β`" condition is exactly
   `a, b ∈ {0, 1}` (`fQ_no_double_pole_iff`).
4. **Conditional base step of Theorem B (Sections 5–6, `restatement (conditional)`).**
   `OrderedGenericTowerGerm` packages the o-minimal input that is **not** formalized: an ordered
   field with an exponential compatible with standard parts, and a generic infinitesimal point of
   the germ `S` (`ν = 0` on `V_rel`, Claim 2 as algebraic independence of `(ℓ, w₁, w₂, w₃ℓ)`).
   `OrderedGenericTowerGermProp` asks for such a germ under the rank condition that Claim 1
   proves. From it, `ordered_theoremB_base_step_conditional` derives Claim 3 (the strict Taylor
   bound on `D₀`, via standard parts off `V_rel` and `ν = 0` on it), an ordered partial
   exponential with `^4_ℓ w₁ = N` and `w₁ ∈ (3, 4)`, predimension `≥ 0` with `trdeg = 4`, the
   non-archimedean property when `V_rel ≠ 0`, and the side-by-side contrast with Theorem A
   (`OrderedTrigCollapse`): `(T_trig)` on any total monotone extension forces `^4 π = N`.
   The germ forces the data to be the real tower (`real_tower_relations`), and it is inhabited in
   `ℝ` under the open algebraic independence of the real tower (`germProp_of_real_algebraicIndependent`).
   The closure of §6.3 to a full ELA field is out of scope.
5. **O3 witnesses (Section 7).** Without `W_j > 0` or `Λ > 0` the pairing vanishes and a nonzero
   rational relation has all derivatives zero; only `∃ j` holds in Claim 1; `(1, 0)` occurs,
   `(1, 1)` leaves `f''/f = 2β/(t(α + βt))`; `α ≠ 0` and `β ≠ 0` are needed.
-/

namespace PiTower.OrderedTheoremBLemma51AndClaim1

open PiTower.OrderedFourPointPredim PiTower.OrderedTrigCollapse

/-! ## Section 1: the relation space `V_rel` and `dim V_rel ≤ 1` -/

section VRel

variable (W₁ W₂ W₃ : ℝ)

/-- The base vector `(1, W₁, W₂, W₃)`. -/
def baseVec : Fin 4 → ℝ := ![1, W₁, W₂, W₃]

/-- The `ℚ`-linear pairing `q ↦ q₀ + q₁ W₁ + q₂ W₂ + q₃ W₃`. -/
noncomputable def pairQ : (Fin 4 → ℚ) →ₗ[ℚ] ℝ :=
  Fintype.linearCombination ℚ (baseVec W₁ W₂ W₃)

theorem pairQ_apply (q : Fin 4 → ℚ) :
    pairQ W₁ W₂ W₃ q = (q 0 : ℝ) + (q 1 : ℝ) * W₁ + (q 2 : ℝ) * W₂ + (q 3 : ℝ) * W₃ := by
  simp [pairQ, Fintype.linearCombination_apply, Fin.sum_univ_four, baseVec, Rat.smul_def]

/-- The relation space `V_rel = {q ∈ ℚ⁴ : q₀ + q₁ W₁ + q₂ W₂ + q₃ W₃ = 0}`. -/
noncomputable def vRel : Submodule ℚ (Fin 4 → ℚ) := LinearMap.ker (pairQ W₁ W₂ W₃)

theorem mem_vRel_iff (q : Fin 4 → ℚ) :
    q ∈ vRel W₁ W₂ W₃ ↔ (q 0 : ℝ) + (q 1 : ℝ) * W₁ + (q 2 : ℝ) * W₂ + (q 3 : ℝ) * W₃ = 0 := by
  rw [vRel, LinearMap.mem_ker, pairQ_apply]

theorem range_pairQ :
    LinearMap.range (pairQ W₁ W₂ W₃) = Submodule.span ℚ ({1, W₁, W₂, W₃} : Set ℝ) := by
  rw [pairQ, Fintype.range_linearCombination]
  congr 1
  ext x
  simp [baseVec]
  tauto

/-- **Rank-nullity for the tower:** `dim V_rel + dim span{1, W₁, W₂, W₃} = 4`. -/
theorem finrank_vRel_add_finrank_span :
    Module.finrank ℚ (vRel W₁ W₂ W₃) +
      Module.finrank ℚ (Submodule.span ℚ ({1, W₁, W₂, W₃} : Set ℝ)) = 4 := by
  have h := LinearMap.finrank_range_add_finrank_ker (pairQ W₁ W₂ W₃)
  rw [range_pairQ, Module.finrank_fin_fun] at h
  rw [vRel]
  omega


/-- **Lemma 5.1 (`dim V_rel ≤ 1`), unconditional.** For every non-integer real `t > 1`, the
relation space of `(1, t, t^t, t^(t^t))` has `ℚ`-dimension at most `1`. Derived by rank-nullity
from `CauchyRiemannAndDim3.dim_span_superroot_ge_three`. -/
theorem finrank_vRel_le_one {t : ℝ} (ht1 : 1 < t) (ht_nonint : ¬ ∃ m : ℤ, t = (m : ℝ)) :
    Module.finrank ℚ (vRel t (PiTower.FrozenRound4.tetration t 2)
      (PiTower.FrozenRound4.tetration t 3)) ≤ 1 := by
  have h3 := PiTower.CauchyRiemannAndDim3.dim_span_superroot_ge_three ht1 ht_nonint
  have h := finrank_vRel_add_finrank_span t (PiTower.FrozenRound4.tetration t 2)
    (PiTower.FrozenRound4.tetration t 3)
  omega

/-- Lemma 5.1 for the unique fourth super-root `t_N ∈ (3, 4)` of `N`. -/
theorem finrank_vRel_superroot_le_one (N : ℤ)
    (h3 : PiTower.FrozenRound4.tetration 3 4 < (N : ℝ))
    (h4 : (N : ℝ) < PiTower.FrozenRound4.tetration 4 4) :
    ∃ t : ℝ, 3 < t ∧ t < 4 ∧ PiTower.FrozenRound4.tetration t 4 = (N : ℝ) ∧
      Module.finrank ℚ (vRel t (PiTower.FrozenRound4.tetration t 2)
        (PiTower.FrozenRound4.tetration t 3)) ≤ 1 := by
  obtain ⟨t, ht3, ht4, htet, hdim⟩ :=
    PiTower.CauchyRiemannAndDim3.dim_span_superroot_in_three_four_ge_three N h3 h4
  refine ⟨t, ht3, ht4, htet, ?_⟩
  have h := finrank_vRel_add_finrank_span t (PiTower.FrozenRound4.tetration t 2)
    (PiTower.FrozenRound4.tetration t 3)
  omega

/-- First step of Lemma M: a nonzero relation has `(q₁, q₂, q₃) ≠ 0` when `1` is the only
constant coordinate (`(q₀, 0, 0, 0) ∈ V_rel` forces `q₀ = 0`). -/
theorem vRel_tail_ne_zero {q : Fin 4 → ℚ} (hq : q ∈ vRel W₁ W₂ W₃) (hq0 : q ≠ 0) :
    q 1 ≠ 0 ∨ q 2 ≠ 0 ∨ q 3 ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [mem_vRel_iff, h1, h2, h3] at hq
  simp only [Rat.cast_zero, zero_mul, add_zero] at hq
  apply hq0
  funext i
  fin_cases i
  · exact_mod_cast hq
  · exact h1
  · exact h2
  · exact h3

end VRel

/-! ## Section 2: Claim 1, the linearised constraint matrix and its kernel -/

section ClaimOne

variable (Λ W₁ W₂ W₃ : ℝ)

/-- Real pairing with `(1, W₁, W₂, W₃)`: `q₀ + q₁ W₁ + q₂ W₂ + q₃ W₃`. -/
def pairR (q : Fin 4 → ℝ) : ℝ := q 0 + q 1 * W₁ + q 2 * W₂ + q 3 * W₃

/-- The three coordinate derivatives `∂ν_q/∂η_j = q_{j-1}/W_j - Λ q_j` (`j = 1, 2, 3`) at the base
point, as a function of the real relation vector `q` (`Fin 4` indices `0..3` are the study's
`q₁..q₄`). -/
noncomputable def jac (q : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![q 0 / W₁ - Λ * q 1, q 1 / W₂ - Λ * q 2, q 2 / W₃ - Λ * q 3]

/-- The explicit kernel vector `(Λ³ W₁ W₂ W₃, Λ² W₂ W₃, Λ W₃, 1)`. -/
def kerVec : Fin 4 → ℝ := ![Λ ^ 3 * W₁ * W₂ * W₃, Λ ^ 2 * W₂ * W₃, Λ * W₃, 1]

/-- `jac` as an `ℝ`-linear map `ℝ⁴ → ℝ³`. -/
noncomputable def jacL : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun := jac Λ W₁ W₂ W₃
  map_add' q q' := by
    funext i
    fin_cases i <;> simp [jac] <;> ring
  map_smul' c q := by
    funext i
    fin_cases i <;> simp [jac] <;> ring

/-- `pairR` as an `ℝ`-linear functional. -/
def pairRL : (Fin 4 → ℝ) →ₗ[ℝ] ℝ where
  toFun := pairR W₁ W₂ W₃
  map_add' q q' := by simp [pairR]; ring
  map_smul' c q := by simp [pairR]; ring

/-- The real relation space `V_rel ⊗ ℝ ⊆ {q : pairR q = 0}` (we work with the whole hyperplane,
which is stronger). -/
def relR : Submodule ℝ (Fin 4 → ℝ) := LinearMap.ker (pairRL W₁ W₂ W₃)

variable {Λ W₁ W₂ W₃}

theorem jacL_apply (q : Fin 4 → ℝ) : jacL Λ W₁ W₂ W₃ q = jac Λ W₁ W₂ W₃ q := rfl

theorem mem_relR_iff (q : Fin 4 → ℝ) : q ∈ relR W₁ W₂ W₃ ↔ pairR W₁ W₂ W₃ q = 0 := Iff.rfl

theorem jac_kerVec (h₁ : W₁ ≠ 0) (h₂ : W₂ ≠ 0) (h₃ : W₃ ≠ 0) :
    jac Λ W₁ W₂ W₃ (kerVec Λ W₁ W₂ W₃) = 0 := by
  funext i
  fin_cases i <;> simp [jac, kerVec] <;> field_simp <;> ring

theorem kerVec_ne_zero : kerVec Λ W₁ W₂ W₃ ≠ 0 := by
  intro h
  have := congrFun h 3
  simp [kerVec] at this

/-- **Claim 1, kernel.** If `W₁ W₂ W₃ ≠ 0`, then `jac q = 0` iff `q = q₃ • kerVec`. -/
theorem jac_eq_zero_iff (h₁ : W₁ ≠ 0) (h₂ : W₂ ≠ 0) (h₃ : W₃ ≠ 0) (q : Fin 4 → ℝ) :
    jac Λ W₁ W₂ W₃ q = 0 ↔ q = q 3 • kerVec Λ W₁ W₂ W₃ := by
  constructor
  · intro h
    have e0 : q 0 / W₁ - Λ * q 1 = 0 := by simpa [jac] using congrFun h 0
    have e1 : q 1 / W₂ - Λ * q 2 = 0 := by simpa [jac] using congrFun h 1
    have e2 : q 2 / W₃ - Λ * q 3 = 0 := by simpa [jac] using congrFun h 2
    have q2 : q 2 = Λ * W₃ * q 3 := by
      field_simp at e2; linarith
    have q1 : q 1 = Λ ^ 2 * W₂ * W₃ * q 3 := by
      field_simp at e1; rw [q2] at e1; linear_combination e1
    have q0 : q 0 = Λ ^ 3 * W₁ * W₂ * W₃ * q 3 := by
      field_simp at e0; rw [q1] at e0; linear_combination e0
    funext i
    fin_cases i <;> simp [kerVec, q0, q1, q2] <;> ring
  · intro h
    rw [h]
    have := jac_kerVec (Λ := Λ) h₁ h₂ h₃
    rw [← jacL_apply, map_smul, jacL_apply, this, smul_zero]

/-- **Claim 1, kernel as a span.** `ker jac = ℝ ∙ (Λ³W₁W₂W₃, Λ²W₂W₃, ΛW₃, 1)`. -/
theorem ker_jacL (h₁ : W₁ ≠ 0) (h₂ : W₂ ≠ 0) (h₃ : W₃ ≠ 0) :
    LinearMap.ker (jacL Λ W₁ W₂ W₃) = Submodule.span ℝ {kerVec Λ W₁ W₂ W₃} := by
  ext q
  rw [LinearMap.mem_ker, jacL_apply, jac_eq_zero_iff h₁ h₂ h₃, Submodule.mem_span_singleton]
  constructor
  · intro h; exact ⟨q 3, h.symm⟩
  · rintro ⟨c, rfl⟩
    simp [kerVec]

/-- **Claim 1, the kernel is 1-dimensional.** -/
theorem finrank_ker_jacL (h₁ : W₁ ≠ 0) (h₂ : W₂ ≠ 0) (h₃ : W₃ ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (jacL Λ W₁ W₂ W₃)) = 1 := by
  rw [ker_jacL h₁ h₂ h₃]
  exact finrank_span_singleton kerVec_ne_zero

/-- **Claim 1, pairing identity.** -/
theorem pairR_kerVec :
    pairR W₁ W₂ W₃ (kerVec Λ W₁ W₂ W₃) =
      Λ ^ 3 * W₁ * W₂ * W₃ + Λ ^ 2 * W₁ * W₂ * W₃ + Λ * W₂ * W₃ + W₃ := by
  simp [pairR, kerVec]; ring

/-- **Claim 1, strict positivity of the canonical pairing** for an ordered tower
(`Λ > 0`, `W_j > 0`): a sum of four positive terms. -/
theorem pairR_kerVec_pos (hΛ : 0 < Λ) (h₁ : 0 < W₁) (h₂ : 0 < W₂) (h₃ : 0 < W₃) :
    0 < pairR W₁ W₂ W₃ (kerVec Λ W₁ W₂ W₃) := by
  rw [pairR_kerVec]
  positivity

/-- **Claim 1, transversality.** For an ordered tower the kernel line of the Jacobian meets the
whole relation hyperplane only in `0`. -/
theorem ker_jacL_inf_relR (hΛ : 0 < Λ) (h₁ : 0 < W₁) (h₂ : 0 < W₂) (h₃ : 0 < W₃) :
    LinearMap.ker (jacL Λ W₁ W₂ W₃) ⊓ relR W₁ W₂ W₃ = ⊥ := by
  rw [eq_bot_iff]
  intro q hq
  rw [Submodule.mem_inf] at hq
  obtain ⟨hk, hr⟩ := hq
  rw [ker_jacL h₁.ne' h₂.ne' h₃.ne', Submodule.mem_span_singleton] at hk
  obtain ⟨c, rfl⟩ := hk
  rw [mem_relR_iff] at hr
  have hlin : pairR W₁ W₂ W₃ (c • kerVec Λ W₁ W₂ W₃) = c * pairR W₁ W₂ W₃ (kerVec Λ W₁ W₂ W₃) := by
    simp [pairR]; ring
  rw [hlin] at hr
  have hc : c = 0 :=
    (mul_eq_zero.mp hr).resolve_right (pairR_kerVec_pos hΛ h₁ h₂ h₃).ne'
  rw [hc, zero_smul]
  exact Submodule.zero_mem _

/-- **Claim 1, rank.** The Jacobian is injective on the relation hyperplane, so on any
`r`-dimensional space of relations it has rank `r`. -/
theorem jacL_injOn_relR (hΛ : 0 < Λ) (h₁ : 0 < W₁) (h₂ : 0 < W₂) (h₃ : 0 < W₃) :
    LinearMap.ker ((jacL Λ W₁ W₂ W₃).domRestrict (relR W₁ W₂ W₃)) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro q hq
  have hmem : (q : Fin 4 → ℝ) ∈ LinearMap.ker (jacL Λ W₁ W₂ W₃) ⊓ relR W₁ W₂ W₃ :=
    ⟨hq, q.2⟩
  rw [ker_jacL_inf_relR hΛ h₁ h₂ h₃] at hmem
  exact Subtype.ext ((Submodule.mem_bot ℝ).mp hmem)

/-- **Claim 1, some coordinate derivative is nonzero.** For every nonzero real relation `q`
(`pairR q = 0`) of an ordered tower, some `∂ν_q/∂η_j` (`j = 1, 2, 3`) is nonzero, although
`∂ν_q/∂η_0 = -pairR q = 0` (see `hasDerivAt_nuQ_e0`). Only `∃ j` holds:
see `W_jac_some_coordinate_vanishes`. -/
theorem exists_jac_ne_zero (hΛ : 0 < Λ) (h₁ : 0 < W₁) (h₂ : 0 < W₂) (h₃ : 0 < W₃)
    {q : Fin 4 → ℝ} (hq : pairR W₁ W₂ W₃ q = 0) (hq0 : q ≠ 0) :
    ∃ j : Fin 3, jac Λ W₁ W₂ W₃ q j ≠ 0 := by
  by_contra h
  push Not at h
  have hk : q ∈ LinearMap.ker (jacL Λ W₁ W₂ W₃) ⊓ relR W₁ W₂ W₃ :=
    ⟨LinearMap.mem_ker.mpr (funext h), hq⟩
  rw [ker_jacL_inf_relR hΛ h₁ h₂ h₃] at hk
  exact hq0 ((Submodule.mem_bot ℝ).mp hk)

/-- Rational form: every nonzero `q ∈ V_rel` has a nonzero coordinate derivative. -/
theorem exists_jac_ne_zero_of_vRel (hΛ : 0 < Λ) (h₁ : 0 < W₁) (h₂ : 0 < W₂) (h₃ : 0 < W₃)
    {q : Fin 4 → ℚ} (hq : q ∈ vRel W₁ W₂ W₃) (hq0 : q ≠ 0) :
    ∃ j : Fin 3, jac Λ W₁ W₂ W₃ (fun i => (q i : ℝ)) j ≠ 0 := by
  refine exists_jac_ne_zero hΛ h₁ h₂ h₃ ?_ ?_
  · rw [mem_vRel_iff] at hq
    simpa [pairR] using hq
  · intro h
    apply hq0
    funext i
    have hi : ((q i : ℚ) : ℝ) = 0 := congrFun h i
    rw [Pi.zero_apply]
    exact_mod_cast hi

/-- The rank condition consumed by the conditional assembly (Section 5): every nonzero
`q ∈ V_rel` has a nonzero coordinate derivative `∂ν_q/∂η_j`, `j ∈ {1, 2, 3}`. -/
def TowerJacobianNondeg (Λ W₁ W₂ W₃ : ℝ) : Prop :=
  ∀ q : Fin 4 → ℚ, q ∈ vRel W₁ W₂ W₃ → q ≠ 0 →
    ∃ j : Fin 3, jac Λ W₁ W₂ W₃ (fun i => (q i : ℝ)) j ≠ 0

theorem towerJacobianNondeg_of_pos (hΛ : 0 < Λ) (h₁ : 0 < W₁) (h₂ : 0 < W₂) (h₃ : 0 < W₃) :
    TowerJacobianNondeg Λ W₁ W₂ W₃ :=
  fun _ hq hq0 => exists_jac_ne_zero_of_vRel hΛ h₁ h₂ h₃ hq hq0

end ClaimOne

/-! ## Section 3: the defect function `ν_q` and its partial derivatives -/

section NuQ

variable (Λ W₁ W₂ W₃ N : ℝ)

/-- The study's defect function in the four germ coordinates `η = (e₀, e₁, e₂, e₃)`:
`ν_q(η) = Σ_{j=1}^3 q_{j-1} log w_j + q₃ log N - ℓ (q₀ + q₁ w₁ + q₂ w₂ + q₃ w₃)`
with `ℓ = Λ + e₀`, `w_j = W_j + e_j`. -/
noncomputable def nuQ (q : Fin 4 → ℝ) (e₀ e₁ e₂ e₃ : ℝ) : ℝ :=
  q 0 * Real.log (W₁ + e₁) + q 1 * Real.log (W₂ + e₂) + q 2 * Real.log (W₃ + e₃) +
    q 3 * Real.log N -
    (Λ + e₀) * (q 0 + q 1 * (W₁ + e₁) + q 2 * (W₂ + e₂) + q 3 * (W₃ + e₃))

variable {Λ W₁ W₂ W₃ N}

/-- `ν_q` vanishes at the base point of a tower: `log W₁ = Λ`, `log W_{j+1} = W_j Λ`,
`log N = W₃ Λ`. -/
theorem nuQ_base (h₁ : Real.log W₁ = Λ) (h₂ : Real.log W₂ = W₁ * Λ)
    (h₃ : Real.log W₃ = W₂ * Λ) (hN : Real.log N = W₃ * Λ) (q : Fin 4 → ℝ) :
    nuQ Λ W₁ W₂ W₃ N q 0 0 0 0 = 0 := by
  simp only [nuQ, add_zero, h₁, h₂, h₃, hN]
  ring

/-- `∂ν_q/∂η₀ = -(q₀ + q₁ W₁ + q₂ W₂ + q₃ W₃)` at the base point: it vanishes on `V_rel`. -/
theorem hasDerivAt_nuQ_e0 (q : Fin 4 → ℝ) :
    HasDerivAt (fun s => nuQ Λ W₁ W₂ W₃ N q s 0 0 0) (-pairR W₁ W₂ W₃ q) 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).const_add Λ).mul_const
    (q 0 + q 1 * (W₁ + 0) + q 2 * (W₂ + 0) + q 3 * (W₃ + 0))
  have h2 := h.const_sub (q 0 * Real.log (W₁ + 0) + q 1 * Real.log (W₂ + 0) +
    q 2 * Real.log (W₃ + 0) + q 3 * Real.log N)
  convert h2 using 1
  · funext s; simp only [nuQ, id, add_zero]
  · simp [pairR]

/-- `∂ν_q/∂η₁ = q₀/W₁ - Λ q₁` at the base point (`W₁ > 0`). -/
theorem hasDerivAt_nuQ_e1 (h₁ : 0 < W₁) (q : Fin 4 → ℝ) :
    HasDerivAt (fun s => nuQ Λ W₁ W₂ W₃ N q 0 s 0 0) (jac Λ W₁ W₂ W₃ q 0) 0 := by
  have hw : HasDerivAt (fun s : ℝ => W₁ + s) 1 0 := (hasDerivAt_id 0).const_add W₁
  have hlog : HasDerivAt (fun s : ℝ => Real.log (W₁ + s)) (1 / (W₁ + 0)) 0 := by
    have := hw.log (by simp [h₁.ne'])
    simpa using this
  have h := ((hlog.const_mul (q 0)).add_const (q 1 * Real.log (W₂ + 0) +
      q 2 * Real.log (W₃ + 0) + q 3 * Real.log N)).sub
    (((hw.const_mul (q 1)).const_add (q 0)).add_const
      (q 2 * (W₂ + 0) + q 3 * (W₃ + 0)) |>.const_mul (Λ + 0))
  convert h using 1
  · funext s; simp only [nuQ, Pi.sub_apply, add_zero]; ring
  · simp [jac]; ring

/-- `∂ν_q/∂η₂ = q₁/W₂ - Λ q₂` at the base point (`W₂ > 0`). -/
theorem hasDerivAt_nuQ_e2 (h₂ : 0 < W₂) (q : Fin 4 → ℝ) :
    HasDerivAt (fun s => nuQ Λ W₁ W₂ W₃ N q 0 0 s 0) (jac Λ W₁ W₂ W₃ q 1) 0 := by
  have hw : HasDerivAt (fun s : ℝ => W₂ + s) 1 0 := (hasDerivAt_id 0).const_add W₂
  have hlog : HasDerivAt (fun s : ℝ => Real.log (W₂ + s)) (1 / (W₂ + 0)) 0 := by
    have := hw.log (by simp [h₂.ne'])
    simpa using this
  have h := (((hlog.const_mul (q 1)).const_add (q 0 * Real.log (W₁ + 0))).add_const
      (q 2 * Real.log (W₃ + 0) + q 3 * Real.log N)).sub
    (((hw.const_mul (q 2)).const_add (q 0 + q 1 * (W₁ + 0))).add_const
      (q 3 * (W₃ + 0)) |>.const_mul (Λ + 0))
  convert h using 1
  · funext s; simp only [nuQ, Pi.sub_apply, add_zero]; ring
  · simp [jac]; ring

/-- `∂ν_q/∂η₃ = q₂/W₃ - Λ q₃` at the base point (`W₃ > 0`). -/
theorem hasDerivAt_nuQ_e3 (h₃ : 0 < W₃) (q : Fin 4 → ℝ) :
    HasDerivAt (fun s => nuQ Λ W₁ W₂ W₃ N q 0 0 0 s) (jac Λ W₁ W₂ W₃ q 2) 0 := by
  have hw : HasDerivAt (fun s : ℝ => W₃ + s) 1 0 := (hasDerivAt_id 0).const_add W₃
  have hlog : HasDerivAt (fun s : ℝ => Real.log (W₃ + s)) (1 / (W₃ + 0)) 0 := by
    have := hw.log (by simp [h₃.ne'])
    simpa using this
  have h := (((hlog.const_mul (q 2)).const_add (q 0 * Real.log (W₁ + 0) +
      q 1 * Real.log (W₂ + 0))).add_const (q 3 * Real.log N)).sub
    ((((hw.const_mul (q 3)).const_add (q 0 + q 1 * (W₁ + 0) + q 2 * (W₂ + 0)))).const_mul
      (Λ + 0))
  convert h using 1
  · funext s; simp only [nuQ, Pi.sub_apply, add_zero]
  · simp [jac]; ring

/-- **Claim 1, analytic form.** At the base point of an ordered tower, for every nonzero real
relation `q`: the `η₀`-derivative of `ν_q` vanishes, while some coordinate derivative along
`η₁, η₂` or `η₃` does not. This is why a one-variable argument along a `w_j`-coordinate works
where the `ℓ`-direction is degenerate. -/
theorem nuQ_partials_at_base (hΛ : 0 < Λ) (h₁ : 0 < W₁) (h₂ : 0 < W₂) (h₃ : 0 < W₃)
    {q : Fin 4 → ℝ} (hq : pairR W₁ W₂ W₃ q = 0) (hq0 : q ≠ 0) :
    HasDerivAt (fun s => nuQ Λ W₁ W₂ W₃ N q s 0 0 0) 0 0 ∧
      ((∃ d, d ≠ 0 ∧ HasDerivAt (fun s => nuQ Λ W₁ W₂ W₃ N q 0 s 0 0) d 0) ∨
       (∃ d, d ≠ 0 ∧ HasDerivAt (fun s => nuQ Λ W₁ W₂ W₃ N q 0 0 s 0) d 0) ∨
       (∃ d, d ≠ 0 ∧ HasDerivAt (fun s => nuQ Λ W₁ W₂ W₃ N q 0 0 0 s) d 0)) := by
  refine ⟨?_, ?_⟩
  · have h0 := hasDerivAt_nuQ_e0 (Λ := Λ) (W₁ := W₁) (W₂ := W₂) (W₃ := W₃) (N := N) q
    rwa [hq, neg_zero] at h0
  obtain ⟨j, hj⟩ := exists_jac_ne_zero hΛ h₁ h₂ h₃ hq hq0
  fin_cases j
  · exact Or.inl ⟨_, hj, hasDerivAt_nuQ_e1 h₁ q⟩
  · exact Or.inr (Or.inl ⟨_, hj, hasDerivAt_nuQ_e2 h₂ q⟩)
  · exact Or.inr (Or.inr ⟨_, hj, hasDerivAt_nuQ_e3 h₃ q⟩)

/-- **Satisfiability at the real tower.** For every real `t > 1`, the data
`Λ = log t`, `W_j = ^j t`, `N = ^4 t` satisfy the base-point equations, so `ν_q(0) = 0` for every
`q`, and all hypotheses of Claim 1 hold (`Λ > 0`, `W_j > 0`). -/
theorem nuQ_base_superroot {t : ℝ} (ht1 : 1 < t) (q : Fin 4 → ℝ) :
    nuQ (Real.log t) t (PiTower.FrozenRound4.tetration t 2) (PiTower.FrozenRound4.tetration t 3)
        (PiTower.FrozenRound4.tetration t 4) q 0 0 0 0 = 0 ∧
      0 < Real.log t ∧ 0 < t ∧ 0 < PiTower.FrozenRound4.tetration t 2 ∧
      0 < PiTower.FrozenRound4.tetration t 3 := by
  have ht0 : 0 < t := by linarith
  have hT : ∀ n : ℕ, PiTower.FrozenRound4.tetration t (n + 1) =
      t ^ PiTower.FrozenRound4.tetration t n := fun n => rfl
  have hlog : ∀ n : ℕ, Real.log (PiTower.FrozenRound4.tetration t (n + 1)) =
      PiTower.FrozenRound4.tetration t n * Real.log t := by
    intro n; rw [hT, Real.log_rpow ht0]
  have h1 : PiTower.FrozenRound4.tetration t 1 = t := by
    rw [hT]; simp [PiTower.FrozenRound4.tetration]
  have hpos : ∀ n : ℕ, 0 < PiTower.FrozenRound4.tetration t (n + 1) :=
    fun n => by rw [hT]; exact Real.rpow_pos_of_pos ht0 _
  refine ⟨nuQ_base ?_ ?_ ?_ ?_ q, Real.log_pos ht1, ht0, hpos 1, hpos 2⟩
  · rfl
  · rw [hlog 1, h1]
  · exact hlog 2
  · exact hlog 3

end NuQ

/-! ## Section 4: the `f''/f` classification behind Lemma 5.1 -/

section FppOverF

variable (a b α β : ℝ)

/-- `f(t) = t^a (α + β t)^b` (real powers). In Lemma 5.1, `α = a`, `β = b`. -/
noncomputable def fPow (t : ℝ) : ℝ := t ^ a * (α + β * t) ^ b

/-- `g'(t) = a/t + bβ/(α + βt)`, the derivative of `g = a log t + b log(α + βt)`. -/
noncomputable def gDer (t : ℝ) : ℝ := a / t + b * β / (α + β * t)

/-- `f' = f · g'`. -/
noncomputable def fDer (t : ℝ) : ℝ := fPow a b α β t * gDer a b α β t

/-- The numerator `Q(t) = (f''/f) · t² (α + βt)² = (g')² + g''` cleared of denominators:
`Q(t) = (a(α + βt) + bβt)² - a(α + βt)² - bβ²t²`. -/
def fQ (t : ℝ) : ℝ := (a * (α + β * t) + b * β * t) ^ 2 - a * (α + β * t) ^ 2 - b * β ^ 2 * t ^ 2

/-- Coefficient form of `Q` (checked by SymPy): `β²(a+b)(a+b-1) t² + 2aαβ(a+b-1) t + aα²(a-1)`. -/
theorem fQ_eq (t : ℝ) :
    fQ a b α β t = β ^ 2 * (a + b) * (a + b - 1) * t ^ 2 + 2 * a * α * β * (a + b - 1) * t +
      a * α ^ 2 * (a - 1) := by
  simp only [fQ]; ring

variable {a b α β}

theorem hasDerivAt_fPow {t : ℝ} (ht : 0 < t) (hu : 0 < α + β * t) :
    HasDerivAt (fPow a b α β) (fDer a b α β t) t := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ a) (a * t ^ (a - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hu' : HasDerivAt (fun x : ℝ => α + β * x) β t := by
    simpa using ((hasDerivAt_id t).const_mul β).const_add α
  have h2 : HasDerivAt (fun x : ℝ => (α + β * x) ^ b) (β * b * (α + β * t) ^ (b - 1)) t :=
    hu'.rpow_const (Or.inl hu.ne')
  have h := h1.mul h2
  have heq : fDer a b α β t =
      a * t ^ (a - 1) * (α + β * t) ^ b + t ^ a * (β * b * (α + β * t) ^ (b - 1)) := by
    simp only [fDer, fPow, gDer]
    rw [Real.rpow_sub_one ht.ne', Real.rpow_sub_one hu.ne']
    field_simp
  rw [heq]
  exact h

theorem hasDerivAt_gDer {t : ℝ} (ht : 0 < t) (hu : 0 < α + β * t) :
    HasDerivAt (gDer a b α β) (-a / t ^ 2 - b * β ^ 2 / (α + β * t) ^ 2) t := by
  have hu' : HasDerivAt (fun x : ℝ => α + β * x) β t := by
    simpa using ((hasDerivAt_id t).const_mul β).const_add α
  have h1 := (hasDerivAt_inv ht.ne').const_mul a
  have h2 := (hu'.inv hu.ne').const_mul (b * β)
  have h := h1.add h2
  have hf : gDer a b α β = fun x => a * x⁻¹ + b * β * (α + β * x)⁻¹ := by
    funext x; simp [gDer, div_eq_mul_inv]
  rw [hf]
  convert h using 1
  field_simp
  ring

/-- **Log-derivative identity.** `f'' = f · ((g')² + g'') = f · Q / (t² (α + βt)²)`
on `t > 0`, `α + βt > 0`. -/
theorem hasDerivAt_fDer {t : ℝ} (ht : 0 < t) (hu : 0 < α + β * t) :
    HasDerivAt (fDer a b α β) (fPow a b α β t * fQ a b α β t / (t ^ 2 * (α + β * t) ^ 2)) t := by
  have h := (hasDerivAt_fPow (a := a) (b := b) ht hu).mul (hasDerivAt_gDer (a := a) (b := b) ht hu)
  have heq : fPow a b α β t * fQ a b α β t / (t ^ 2 * (α + β * t) ^ 2) =
      fDer a b α β t * gDer a b α β t +
        fPow a b α β t * (-a / t ^ 2 - b * β ^ 2 / (α + β * t) ^ 2) := by
    simp only [fDer, gDer, fQ]
    field_simp
    ring
  rw [heq]
  exact h

/-- A real quadratic with three distinct roots is zero. -/
theorem quadratic_coeffs_eq_zero {c₂ c₁ c₀ t₁ t₂ t₃ : ℝ} (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃)
    (h23 : t₂ ≠ t₃) (e₁ : c₂ * t₁ ^ 2 + c₁ * t₁ + c₀ = 0) (e₂ : c₂ * t₂ ^ 2 + c₁ * t₂ + c₀ = 0)
    (e₃ : c₂ * t₃ ^ 2 + c₁ * t₃ + c₀ = 0) : c₂ = 0 ∧ c₁ = 0 ∧ c₀ = 0 := by
  have d12 : c₂ * (t₁ + t₂) + c₁ = 0 := by
    have : (c₂ * (t₁ + t₂) + c₁) * (t₁ - t₂) = 0 := by linear_combination e₁ - e₂
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr h12)
  have d13 : c₂ * (t₁ + t₃) + c₁ = 0 := by
    have : (c₂ * (t₁ + t₃) + c₁) * (t₁ - t₃) = 0 := by linear_combination e₁ - e₃
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr h13)
  have hc₂ : c₂ = 0 := by
    have : c₂ * (t₂ - t₃) = 0 := by linear_combination d12 - d13
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr h23)
  have hc₁ : c₁ = 0 := by rw [hc₂] at d12; linarith
  refine ⟨hc₂, hc₁, ?_⟩
  rw [hc₂, hc₁] at e₁; linarith

/-- **Classification (`α ≠ 0`, `β ≠ 0`).** All three coefficients of `Q` vanish iff
`(a, b) ∈ {(0, 0), (0, 1), (1, 0)}`. -/
theorem fQ_coeffs_eq_zero_iff (hα : α ≠ 0) (hβ : β ≠ 0) :
    (β ^ 2 * (a + b) * (a + b - 1) = 0 ∧ 2 * a * α * β * (a + b - 1) = 0 ∧
        a * α ^ 2 * (a - 1) = 0) ↔
      (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
  have hβ2 : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ
  have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα
  constructor
  · rintro ⟨c2, c1, c0⟩
    have ha : a = 0 ∨ a = 1 := by
      rcases mul_eq_zero.mp c0 with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact Or.inl h
        · exact absurd h hα2
      · exact Or.inr (by linarith)
    have hab : a + b = 0 ∨ a + b = 1 := by
      rcases mul_eq_zero.mp c2 with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact absurd h hβ2
        · exact Or.inl h
      · exact Or.inr (by linarith)
    rcases ha with rfl | rfl
    · rcases hab with h | h
      · exact Or.inl ⟨rfl, by linarith⟩
      · exact Or.inr (Or.inl ⟨rfl, by linarith⟩)
    · rcases hab with h | h
      · exfalso
        have : 2 * 1 * α * β * (1 + b - 1) = 2 * α * β * b := by ring
        rw [this] at c1
        have hb : b = -1 := by linarith
        rw [hb] at c1
        have : α * β = 0 := by linarith
        exact mul_ne_zero hα hβ this
      · exact Or.inr (Or.inr ⟨rfl, by linarith⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- `Q ≡ 0` on three distinct points iff `(a, b) ∈ {(0,0), (0,1), (1,0)}` (`α, β ≠ 0`). -/
theorem fQ_vanishes_iff (hα : α ≠ 0) (hβ : β ≠ 0) :
    (∀ t, fQ a b α β t = 0) ↔ (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
  rw [← fQ_coeffs_eq_zero_iff hα hβ]
  constructor
  · intro h
    have e := fun t => (fQ_eq a b α β t).symm.trans (h t)
    obtain ⟨h2, h1, h0⟩ := quadratic_coeffs_eq_zero (t₁ := 0) (t₂ := 1) (t₃ := -1)
      (by norm_num) (by norm_num) (by norm_num) (e 0) (e 1) (e (-1))
    exact ⟨h2, h1, h0⟩
  · rintro ⟨h2, h1, h0⟩ t
    rw [fQ_eq, h2, h1, h0]; ring

/-- The study's specialisation `α = a`, `β = b` needs **no** nonvanishing hypothesis:
`Q ≡ 0` iff `(a, b) ∈ {(0,0), (0,1), (1,0)}`. -/
theorem fQ_study_vanishes_iff :
    (∀ t, fQ a b a b t = 0) ↔ (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
  constructor
  · intro h
    have e := fun t => (fQ_eq a b a b t).symm.trans (h t)
    obtain ⟨c2, c1, c0⟩ := quadratic_coeffs_eq_zero (t₁ := 0) (t₂ := 1) (t₃ := -1)
      (by norm_num) (by norm_num) (by norm_num) (e 0) (e 1) (e (-1))
    have ha : a = 0 ∨ a = 1 := by
      have : a ^ 3 * (a - 1) = 0 := by linear_combination c0
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl (pow_eq_zero_iff (by norm_num) |>.mp h)
      · exact Or.inr (by linarith)
    rcases ha with rfl | rfl
    · have : b ^ 3 * (b - 1) = 0 := by linear_combination c2
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl ⟨rfl, pow_eq_zero_iff (by norm_num) |>.mp h⟩
      · exact Or.inr (Or.inl ⟨rfl, by linarith⟩)
    · have : b ^ 2 = 0 := by linear_combination c1 / 2
      exact Or.inr (Or.inr ⟨rfl, pow_eq_zero_iff (by norm_num) |>.mp this⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) t <;> simp [fQ]

/-- **Lemma 5.1, analytic step.** If `f(t) = t^a (α + βt)^b` agrees with an affine function
`c + d t` on a nonempty open interval inside `{t > 0, α + βt > 0}`, then `f'' ≡ 0` there, so the
quadratic `Q` has infinitely many roots and vanishes identically. No condition on `α, β`. -/
theorem fQ_eq_zero_of_affine {lo hi c d : ℝ} (hlohi : lo < hi)
    (hlo : 0 ≤ lo) (hreg : ∀ t ∈ Set.Ioo lo hi, 0 < α + β * t)
    (heq : ∀ t ∈ Set.Ioo lo hi, fPow a b α β t = c + d * t) :
    ∀ t, fQ a b α β t = 0 := by
  have hQ : ∀ t ∈ Set.Ioo lo hi, fQ a b α β t = 0 := by
    intro t ht
    have ht0 : 0 < t := lt_of_le_of_lt hlo ht.1
    have hnhds : Set.Ioo lo hi ∈ nhds t := Ioo_mem_nhds ht.1 ht.2
    -- `f' = d` on the interval.
    have hder : ∀ s ∈ Set.Ioo lo hi, fDer a b α β s = d := by
      intro s hs
      have hs0 : 0 < s := lt_of_le_of_lt hlo hs.1
      have hlin : HasDerivAt (fun x : ℝ => c + d * x) d s := by
        simpa using ((hasDerivAt_id s).const_mul d).const_add c
      have hev : fPow a b α β =ᶠ[nhds s] fun x => c + d * x :=
        Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) (fun x hx => heq x hx)
      exact (hasDerivAt_fPow hs0 (hreg s hs)).unique (hlin.congr_of_eventuallyEq hev)
    have hev' : fDer a b α β =ᶠ[nhds t] fun _ => d :=
      Filter.eventually_of_mem hnhds hder
    have hconst : HasDerivAt (fDer a b α β) 0 t :=
      (hasDerivAt_const t d).congr_of_eventuallyEq hev'
    have h2 := (hasDerivAt_fDer ht0 (hreg t ht)).unique hconst
    have hfpos : 0 < fPow a b α β t :=
      mul_pos (Real.rpow_pos_of_pos ht0 _) (Real.rpow_pos_of_pos (hreg t ht) _)
    have hden : 0 < t ^ 2 * (α + β * t) ^ 2 := by
      have := hreg t ht
      positivity
    rw [div_eq_zero_iff] at h2
    rcases h2 with h2 | h2
    · exact (mul_eq_zero.mp h2).resolve_left hfpos.ne'
    · exact absurd h2 hden.ne'
  have e := fun t ht => (fQ_eq a b α β t).symm.trans (hQ t ht)
  have m1 : lo + (hi - lo) / 4 ∈ Set.Ioo lo hi := ⟨by linarith, by linarith⟩
  have m2 : lo + (hi - lo) / 2 ∈ Set.Ioo lo hi := ⟨by linarith, by linarith⟩
  have m3 : lo + 3 * (hi - lo) / 4 ∈ Set.Ioo lo hi := ⟨by linarith, by linarith⟩
  obtain ⟨c2, c1, c0⟩ := quadratic_coeffs_eq_zero (by intro h; linarith) (by intro h; linarith)
    (by intro h; linarith) (e _ m1) (e _ m2) (e _ m3)
  intro t
  rw [fQ_eq, c2, c1, c0]; ring

/-- **Lemma 5.1, analytic core (`α, β ≠ 0`).** Affine `f` on an open interval forces
`(a, b) ∈ {(0,0), (0,1), (1,0)}`. -/
theorem affine_fPow_classification (hα : α ≠ 0) (hβ : β ≠ 0) {lo hi c d : ℝ} (hlohi : lo < hi)
    (hlo : 0 ≤ lo) (hreg : ∀ t ∈ Set.Ioo lo hi, 0 < α + β * t)
    (heq : ∀ t ∈ Set.Ioo lo hi, fPow a b α β t = c + d * t) :
    (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) :=
  (fQ_vanishes_iff hα hβ).mp (fQ_eq_zero_of_affine hlohi hlo hreg heq)

/-- **Lemma 5.1, analytic core for the study's `f(t) = t^a (a + bt)^b`.** No side condition:
affine `f` on an open interval forces `(a, b) ∈ {(0,0), (0,1), (1,0)}`. -/
theorem affine_fPow_study_classification {lo hi c d : ℝ} (hlohi : lo < hi) (hlo : 0 ≤ lo)
    (hreg : ∀ t ∈ Set.Ioo lo hi, 0 < a + b * t)
    (heq : ∀ t ∈ Set.Ioo lo hi, fPow a b a b t = c + d * t) :
    (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) :=
  fQ_study_vanishes_iff.mp (fQ_eq_zero_of_affine hlohi hlo hreg heq)

/-- `Q` at the two singular points: `Q(0) = α² a(a-1)` and `Q(-α/β) = α² b(b-1)` (`β ≠ 0`). -/
theorem fQ_at_singular_points (hβ : β ≠ 0) :
    fQ a b α β 0 = α ^ 2 * (a * (a - 1)) ∧ fQ a b α β (-α / β) = α ^ 2 * (b * (b - 1)) := by
  constructor
  · simp only [fQ]; ring
  · simp only [fQ]; field_simp; ring

/-- **No double pole (the brief's `{0, 1}` condition).** For `α, β ≠ 0`, `f''/f = Q/(t²(α+βt)²)`
has no double pole at `0` and at `-α/β` iff `a ∈ {0, 1}` and `b ∈ {0, 1}`. This is weaker than
`Q ≡ 0`: `(1, 1)` still leaves the simple poles of `2β/(t(α + βt))` (`W_fPow_one_one`). -/
theorem fQ_no_double_pole_iff (hα : α ≠ 0) (hβ : β ≠ 0) :
    (fQ a b α β 0 = 0 ∧ fQ a b α β (-α / β) = 0) ↔ (a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1) := by
  obtain ⟨h0, h1⟩ := fQ_at_singular_points (a := a) (b := b) (α := α) hβ
  rw [h0, h1]
  have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα
  simp only [mul_eq_zero, hα2, false_or, sub_eq_zero]

end FppOverF

/-! ## Section 5: conditional assembly of the base step of ordered Theorem B -/

section Assembly

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Standard parts separate: `st x < st y` forces `x < y`. -/
theorem lt_of_standardPart_lt {x y : FinSubring R}
    (h : standardPart R x < standardPart R y) : x.1 < y.1 := by
  obtain ⟨r, h1, h2⟩ := exists_rat_btwn h
  exact (lt_rat_of_stVal_lt h1).trans (rat_lt_of_lt_stVal h2)

theorem standardPart_congr {x y : FinSubring R} (h : x.1 = y.1) :
    standardPart R x = standardPart R y := by
  rw [Subtype.ext h]

/-- The germ coordinates `x = (ℓ, w₁, w₂, L)` with `L = w₃ ℓ`, as in `OrderedFourPointPredim`. -/
def germX (ℓ w₁ w₂ w₃ : R) : Fin 4 → R := ![ℓ, w₁, w₂, w₃ * ℓ]

/-- The `ℚ`-linear map `y(q) = Σ q_j y_j` onto the real points `y = (ℓ, w₁ℓ, w₂ℓ, w₃ℓ)`. -/
noncomputable def yMap (x : Fin 4 → R) : (Fin 4 → ℚ) →ₗ[ℚ] R :=
  Fintype.linearCombination ℚ (towerY x)

theorem yMap_apply (ℓ w₁ w₂ w₃ : R) (q : Fin 4 → ℚ) :
    yMap (germX ℓ w₁ w₂ w₃) q =
      (q 0 : R) * ℓ + (q 1 : R) * (w₁ * ℓ) + (q 2 : R) * (w₂ * ℓ) + (q 3 : R) * (w₃ * ℓ) := by
  simp [yMap, Fintype.linearCombination_apply, Fin.sum_univ_four, towerY, germX, Rat.smul_def]

theorem yMap_single (x : Fin 4 → R) (j : Fin 4) : yMap x (Pi.single j 1) = towerY x j := by
  rw [yMap, Fintype.linearCombination_apply_single, one_smul]

theorem range_yMap (x : Fin 4 → R) :
    LinearMap.range (yMap x) = Submodule.span ℚ (Set.range (towerY x)) :=
  Fintype.range_linearCombination ℚ (towerY x)

/-- **The generic-germ input of §6.1, packaged (`restatement (conditional)`).** An ordered field
`R` (in the study: an `ℵ₁`-saturated elementary extension of `ℝ_{an,exp}`), its exponential
`expS` (homomorphism with the strict Taylor bound, compatible with standard parts on finite
elements), and a point `(ℓ, w₁, w₂, w₃)` of the germ `S` infinitely close to `(Λ, W₁, W₂, W₃)`:

* `ν q` is the study's defect `ν_q(η) = Σ q_{j-1} ln* w_j + q₃ ln N - y(q)` (here only its
  consequences are kept: it is `ℚ`-linear, infinitesimal, `expS (y(e_j) + ν e_j)` are the tower
  values, and `ν q = 0` on `V_rel` because `η ∈ S`);
* `algIndep` is Claim 2 (genericity of `η`), in the coordinates `(ℓ, w₁, w₂, w₃ ℓ)`.

The o-minimal part (implicit function theorem on `S`, saturation, Claim 2) is **not** proved here;
it is exactly what this structure assumes. -/
structure OrderedGenericTowerGerm (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (Λ W₁ W₂ W₃ : ℝ) (N : ℕ) where
  expS : R → R
  expS_add : ∀ x y : R, expS (x + y) = expS x * expS y
  expS_zero : expS 0 = 1
  expS_taylor : ∀ x : R, x ≠ 0 → 1 + x < expS x
  expS_fin : ∀ x : R, x ∈ FinSubring R → expS x ∈ FinSubring R
  expS_st : ∀ (x : R) (hx : x ∈ FinSubring R),
    standardPart R ⟨expS x, expS_fin x hx⟩ = Real.exp (standardPart R ⟨x, hx⟩)
  ℓ : R
  w₁ : R
  w₂ : R
  w₃ : R
  ℓ_fin : ℓ ∈ FinSubring R
  w₁_fin : w₁ ∈ FinSubring R
  w₂_fin : w₂ ∈ FinSubring R
  w₃_fin : w₃ ∈ FinSubring R
  st_ℓ : standardPart R ⟨ℓ, ℓ_fin⟩ = Λ
  st_w₁ : standardPart R ⟨w₁, w₁_fin⟩ = W₁
  st_w₂ : standardPart R ⟨w₂, w₂_fin⟩ = W₂
  st_w₃ : standardPart R ⟨w₃, w₃_fin⟩ = W₃
  ν : (Fin 4 → ℚ) →ₗ[ℚ] R
  ν_fin : ∀ q, ν q ∈ FinSubring R
  ν_infinitesimal : ∀ q, standardPart R ⟨ν q, ν_fin q⟩ = 0
  ν_vRel : ∀ q ∈ vRel W₁ W₂ W₃, ν q = 0
  val₀ : expS (ℓ + ν (Pi.single 0 1)) = w₁
  val₁ : expS (w₁ * ℓ + ν (Pi.single 1 1)) = w₂
  val₂ : expS (w₂ * ℓ + ν (Pi.single 2 1)) = w₃
  val₃ : expS (w₃ * ℓ + ν (Pi.single 3 1)) = (N : R)
  algIndep : AlgebraicIndependent ℚ (germX ℓ w₁ w₂ w₃)

/-- **The packaged unformalised input of ordered Theorem B (`restatement (conditional)`).**
If the linearised constraint matrix of `S` has full rank on `V_rel` (the hypothesis of the
implicit function theorem in Claim 1), then a generic infinitesimal germ point exists in some
ordered field. Claim 1 (`towerJacobianNondeg_of_pos`) discharges the antecedent for every
ordered tower. This is **not** a proof of Theorem B. -/
def OrderedGenericTowerGermProp (Λ W₁ W₂ W₃ : ℝ) (N : ℕ) : Prop :=
  TowerJacobianNondeg Λ W₁ W₂ W₃ →
    ∃ (R : Type) (_ : Field R) (_ : LinearOrder R) (_ : IsStrictOrderedRing R),
      Nonempty (OrderedGenericTowerGerm R Λ W₁ W₂ W₃ N)

namespace OrderedGenericTowerGerm

variable {Λ W₁ W₂ W₃ : ℝ} {N : ℕ} (G : OrderedGenericTowerGerm R Λ W₁ W₂ W₃ N)

/-- The germ coordinates of `G`. -/
def x : Fin 4 → R := germX G.ℓ G.w₁ G.w₂ G.w₃

/-- Claim 2 makes `y` injective: a vanishing `y(q)` with `q ≠ 0` would give a one-element
subspace of predimension `-1`, contradicting `generic_real_tower_predim_nonneg`. -/
theorem yMap_injective : Function.Injective (yMap G.x) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro q hq
  by_contra hq0
  have hli : LinearIndependent ℚ (fun _ : Fin 1 => q) :=
    linearIndependent_unique_iff.mpr hq0
  have h := generic_real_tower_predim_nonneg (B := ℚ) N G.algIndep (fun _ : Fin 1 => q) hli
    (0 : Fin 1 → Fin 4 → ℤ)
  have hF : ∀ s, towerF G.x (fun _ : Fin 1 => q) s = 0 := by
    intro s
    rw [← hq]
    simp [towerF, yMap, Fintype.linearCombination_apply, Rat.smul_def, x]
  have hG : ∀ s, towerG N G.x (0 : Fin 1 → Fin 4 → ℤ) s = 1 := by
    intro s; simp [towerG]
  set K := IntermediateField.adjoin ℚ (Set.range (towerF G.x (fun _ : Fin 1 => q)) ∪
    Set.range (towerG N G.x (0 : Fin 1 → Fin 4 → ℤ))) with hK
  have hKbot : K ≤ ⊥ := by
    rw [hK, IntermediateField.adjoin_le_iff]
    rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · rw [hF s]; exact (⊥ : IntermediateField ℚ R).zero_mem
    · rw [hG s]; exact (⊥ : IntermediateField ℚ R).one_mem
  have halg : Algebra.IsAlgebraic ℚ K := by
    refine ⟨fun z => ?_⟩
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp (hKbot z.2)
    have hz : z = algebraMap ℚ K r := Subtype.ext hr.symm
    rw [hz]
    exact isAlgebraic_algebraMap r
  have h' : ((1 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ ↥K := h
  rw [trdeg_eq_zero] at h'
  simp at h'

theorem yMap_germ_apply (q : Fin 4 → ℚ) :
    yMap G.x q = (q 0 : R) * G.ℓ + (q 1 : R) * (G.w₁ * G.ℓ) + (q 2 : R) * (G.w₂ * G.ℓ) +
      (q 3 : R) * (G.w₃ * G.ℓ) :=
  yMap_apply _ _ _ _ q

/-- `y(q)` as a finite element. -/
def yFin (q : Fin 4 → ℚ) : FinSubring R :=
  ⟨(q 0 : R), ratCast_mem_finSubring _⟩ * ⟨G.ℓ, G.ℓ_fin⟩ +
    ⟨(q 1 : R), ratCast_mem_finSubring _⟩ * (⟨G.w₁, G.w₁_fin⟩ * ⟨G.ℓ, G.ℓ_fin⟩) +
    ⟨(q 2 : R), ratCast_mem_finSubring _⟩ * (⟨G.w₂, G.w₂_fin⟩ * ⟨G.ℓ, G.ℓ_fin⟩) +
    ⟨(q 3 : R), ratCast_mem_finSubring _⟩ * (⟨G.w₃, G.w₃_fin⟩ * ⟨G.ℓ, G.ℓ_fin⟩)

theorem yFin_coe (q : Fin 4 → ℚ) : (G.yFin q).1 = yMap G.x q := by
  rw [yMap_germ_apply]; rfl

/-- `st y(q) = Λ (q₀ + q₁ W₁ + q₂ W₂ + q₃ W₃)`. -/
theorem standardPart_yFin (q : Fin 4 → ℚ) :
    standardPart R (G.yFin q) = Λ * pairQ W₁ W₂ W₃ q := by
  simp only [yFin, map_add, map_mul, standardPart_ratCast, G.st_ℓ, G.st_w₁, G.st_w₂, G.st_w₃,
    pairQ_apply]
  ring

/-- The base-step exponential `E(y) = expS (y + ν(y⁻¹ y))` on `R`. -/
noncomputable def E (z : R) : R := G.expS (z + G.ν (Function.invFun (yMap G.x) z))

theorem E_yMap (q : Fin 4 → ℚ) : G.E (yMap G.x q) = G.expS (yMap G.x q + G.ν q) := by
  rw [E, Function.leftInverse_invFun G.yMap_injective q]

/-- **Claim 3 (conditional).** For `0 ≠ q`, `1 + y(q) < E(y(q))`:
* if `q ∉ V_rel`, the standard parts are separated by `e^c > 1 + c` with `c = Λ · pairQ q ≠ 0`;
* if `q ∈ V_rel`, then `ν q = 0` and the strict Taylor bound of `expS` applies. -/
theorem taylor_yMap (hΛ : Λ ≠ 0) {q : Fin 4 → ℚ} (hq0 : q ≠ 0) :
    1 + yMap G.x q < G.E (yMap G.x q) := by
  rw [E_yMap]
  by_cases hrel : q ∈ vRel W₁ W₂ W₃
  · rw [G.ν_vRel q hrel, add_zero]
    refine G.expS_taylor _ ?_
    intro h0
    exact hq0 (G.yMap_injective (h0.trans (map_zero _).symm))
  · have hc : Λ * pairQ W₁ W₂ W₃ q ≠ 0 := mul_ne_zero hΛ hrel
    set a : FinSubring R := G.yFin q + ⟨G.ν q, G.ν_fin q⟩ with ha
    have ha_coe : a.1 = yMap G.x q + G.ν q := by rw [ha]; simp [G.yFin_coe]
    have hst_a : standardPart R a = Λ * pairQ W₁ W₂ W₃ q := by
      rw [ha, map_add, G.standardPart_yFin, G.ν_infinitesimal, add_zero]
    have hexp_fin : G.expS (yMap G.x q + G.ν q) ∈ FinSubring R := by
      rw [← ha_coe]; exact G.expS_fin _ a.2
    have hst_exp : standardPart R ⟨G.expS (yMap G.x q + G.ν q), hexp_fin⟩ =
        Real.exp (Λ * pairQ W₁ W₂ W₃ q) := by
      have := G.expS_st a.1 a.2
      rw [← hst_a]
      convert this using 2; simp [ha_coe]
    have hst_one : standardPart R (1 + G.yFin q) = 1 + Λ * pairQ W₁ W₂ W₃ q := by
      rw [map_add, map_one, G.standardPart_yFin]
    have hlt : standardPart R (1 + G.yFin q) <
        standardPart R ⟨G.expS (yMap G.x q + G.ν q), hexp_fin⟩ := by
      rw [hst_one, hst_exp, add_comm]
      exact Real.add_one_lt_exp hc
    have := lt_of_standardPart_lt hlt
    simpa [G.yFin_coe] using this

/-- **Base step of ordered Theorem B (conditional on the germ).** The germ yields an ordered
partial exponential on `D₀ = span(ℓ, w₁ℓ, w₂ℓ, w₃ℓ)` whose height-4 tower along `ℓ` ends at `N`. -/
theorem isOrderedPartialExp (hΛ : Λ ≠ 0) :
    IsOrderedPartialExp (LinearMap.range (yMap G.x)) G.E := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨q, rfl⟩ _ ⟨q', rfl⟩
    rw [← map_add, E_yMap, E_yMap, E_yMap, map_add, map_add, ← G.expS_add]
    congr 1; ring
  · have h := G.E_yMap 0
    rw [map_zero, map_zero, add_zero, G.expS_zero] at h
    exact h
  · rintro _ ⟨q, rfl⟩ hne
    refine G.taylor_yMap hΛ ?_
    rintro rfl
    exact hne (map_zero _)

theorem E_tower :
    G.E G.ℓ = G.w₁ ∧ G.E (G.w₁ * G.ℓ) = G.w₂ ∧ G.E (G.w₂ * G.ℓ) = G.w₃ ∧
      G.E (G.w₃ * G.ℓ) = (N : R) := by
  have h : ∀ j, G.E (towerY G.x j) = G.expS (towerY G.x j + G.ν (Pi.single j 1)) := by
    intro j; rw [← yMap_single, E_yMap]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := h 0; simp only [towerY, x, germX] at this; simpa [G.val₀] using this
  · have := h 1; simp only [towerY, x, germX] at this; simpa [G.val₁] using this
  · have := h 2; simp only [towerY, x, germX] at this; simpa [G.val₂] using this
  · have := h 3; simp only [towerY, x, germX] at this; simpa [G.val₃] using this

/-- If `3 < W₁ < 4` then `3 < w₁ < 4` (so `π_R := w₁` is in the right window). -/
theorem w₁_mem (h3 : 3 < W₁) (h4 : W₁ < 4) : 3 < G.w₁ ∧ G.w₁ < 4 := by
  constructor
  · have : standardPart R ⟨((3 : ℚ) : R), ratCast_mem_finSubring _⟩ <
        standardPart R ⟨G.w₁, G.w₁_fin⟩ := by
      rw [standardPart_ratCast, G.st_w₁]; exact_mod_cast h3
    have := lt_of_standardPart_lt this
    simpa using this
  · have : standardPart R ⟨G.w₁, G.w₁_fin⟩ <
        standardPart R ⟨((4 : ℚ) : R), ratCast_mem_finSubring _⟩ := by
      rw [standardPart_ratCast, G.st_w₁]; exact_mod_cast h4
    have := lt_of_standardPart_lt this
    simpa using this

include G in
/-- **Remark 1 (non-archimedean).** A nonzero relation `q ∈ V_rel` makes `y(q)` a nonzero
infinitesimal, so `R` is not archimedean. -/
theorem nonarchimedean_of_vRel_ne_bot {q : Fin 4 → ℚ} (hq : q ∈ vRel W₁ W₂ W₃) (hq0 : q ≠ 0) :
    ∃ ε : R, ε ≠ 0 ∧ ∀ n : ℕ, (n : R) * |ε| < 1 := by
  refine ⟨yMap G.x q, fun h0 => hq0 (G.yMap_injective (h0.trans (map_zero _).symm)), ?_⟩
  intro n
  have hst : standardPart R (G.yFin q) = 0 := by
    rw [G.standardPart_yFin, (LinearMap.mem_ker.mp hq), mul_zero]
  set r : ℚ := 1 / ((n : ℚ) + 1) with hr
  have hr0 : (0 : ℚ) < r := by rw [hr]; positivity
  have hup : (G.yFin q).1 < (r : R) := lt_rat_of_stVal_lt (by
    change standardPart R _ < _
    rw [hst]; exact_mod_cast hr0)
  have hlo : ((-r : ℚ) : R) < (G.yFin q).1 := rat_lt_of_lt_stVal (by
    change _ < standardPart R _
    rw [hst]; push_cast; linarith [(Rat.cast_pos (K := ℝ)).mpr hr0])
  rw [G.yFin_coe] at hup hlo
  have habs : |yMap G.x q| < (r : R) := by
    rw [abs_lt]; constructor
    · push_cast at hlo; linarith
    · exact hup
  have hn1 : (0 : R) < (n : R) + 1 := by positivity
  have hrR : (r : R) * ((n : R) + 1) = 1 := by
    rw [hr]; push_cast; field_simp
  calc (n : R) * |yMap G.x q| ≤ ((n : R) + 1) * |yMap G.x q| := by
        have := abs_nonneg (yMap G.x q)
        nlinarith
    _ < ((n : R) + 1) * (r : R) := by
        exact mul_lt_mul_of_pos_left habs hn1
    _ = 1 := by rw [mul_comm]; exact hrR

end OrderedGenericTowerGerm

end Assembly

/-! ## Section 6: assembly, contrast with Theorem A, and the real consistency check -/

section Final

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

namespace OrderedGenericTowerGerm

variable {Λ W₁ W₂ W₃ : ℝ} {N : ℕ} (G : OrderedGenericTowerGerm R Λ W₁ W₂ W₃ N)

theorem towerY_mem_range (j : Fin 4) : towerY G.x j ∈ LinearMap.range (yMap G.x) :=
  ⟨Pi.single j 1, yMap_single _ j⟩

/-- The standard part of a germ tower value is the real exponential of the standard tower point:
`st E(y_j) = exp(Λ · (1, W₁, W₂, W₃)_j)`. -/
theorem standardPart_tower_value (j : Fin 4) {v : R} (hv : v ∈ FinSubring R)
    (h : G.expS (towerY G.x j + G.ν (Pi.single j 1)) = v) :
    standardPart R ⟨v, hv⟩ = Real.exp (Λ * pairQ W₁ W₂ W₃ (Pi.single j 1)) := by
  set a : FinSubring R := G.yFin (Pi.single j 1) + ⟨G.ν (Pi.single j 1), G.ν_fin _⟩ with ha
  have ha_coe : a.1 = towerY G.x j + G.ν (Pi.single j 1) := by
    rw [ha]; simp [G.yFin_coe, yMap_single]
  have hst_a : standardPart R a = Λ * pairQ W₁ W₂ W₃ (Pi.single j 1) := by
    rw [ha, map_add, G.standardPart_yFin, G.ν_infinitesimal, add_zero]
  have := G.expS_st a.1 a.2
  rw [← hst_a, ← this]
  apply standardPart_congr
  simp [ha_coe, h]

include G in
/-- The germ pins its data to the real tower: `N = exp(W₃ Λ)` (with `W₁ = exp Λ`,
`W₂ = exp(W₁Λ)`, `W₃ = exp(W₂Λ)` similarly). So the packaged `Prop` can only hold for the actual
real tower of `N`. -/
theorem real_tower_relations :
    W₁ = Real.exp Λ ∧ W₂ = Real.exp (W₁ * Λ) ∧ W₃ = Real.exp (W₂ * Λ) ∧
      (N : ℝ) = Real.exp (W₃ * Λ) := by
  have h0 := G.standardPart_tower_value 0 G.w₁_fin (by simpa [towerY, x, germX] using G.val₀)
  have h1 := G.standardPart_tower_value 1 G.w₂_fin (by simpa [towerY, x, germX] using G.val₁)
  have h2 := G.standardPart_tower_value 2 G.w₃_fin (by simpa [towerY, x, germX] using G.val₂)
  have h3 := G.standardPart_tower_value 3 (ratCast_mem_finSubring (N : ℚ))
    (by simpa [towerY, x, germX] using G.val₃)
  rw [G.st_w₁] at h0
  rw [G.st_w₂] at h1
  rw [G.st_w₃] at h2
  rw [standardPart_ratCast] at h3
  simp [pairQ_apply] at h0 h1 h2 h3
  refine ⟨h0, ?_, ?_, ?_⟩
  · rw [h1, mul_comm]
  · rw [h2, mul_comm]
  · rw [h3, mul_comm]

/-- **Theorem 6.1(f) versus Theorem A.** In the conditional Theorem-B base model, any total
strictly increasing exponential extending `E` on `D₀`, together with a circle pair `(C, S)`
satisfying the trigonometric Taylor hypothesis `(T_trig)` and `C w₁ = -1`, `S w₁ = 0`, collapses
the model: `^4 π = N` in `ℝ` (`OrderedTrigCollapse.ordered_trig_collapse_int`). So `(T_trig)` fails
in every such extension unless `^4 π ∈ ℤ`. -/
theorem trig_collapse (h3 : 3 < W₁) (h4 : W₁ < 4) (E' C S : R → R)
    (hE0 : E' 0 = 1) (hEadd : ∀ x y : R, E' (x + y) = E' x * E' y) (hEmono : StrictMono E')
    (hext : ∀ z ∈ LinearMap.range (yMap G.x), E' z = G.E z)
    (hC0 : C 0 = 1) (hS0 : S 0 = 0)
    (hCadd : ∀ x y : R, C (x + y) = C x * C y - S x * S y)
    (hSadd : ∀ x y : R, S (x + y) = S x * C y + C x * S y)
    (hunit : ∀ x : R, C x ^ 2 + S x ^ 2 = 1)
    (hTtrig : ∀ x : R, |x| ≤ 1 → (C x - 1) ^ 2 + (S x - x) ^ 2 ≤ x ^ 4)
    (hCπ : C G.w₁ = -1) (hSπ : S G.w₁ = 0) :
    PiTower.FrozenRound4.tetration Real.pi 4 = ((N : ℤ) : ℝ) := by
  obtain ⟨hw3, hw4⟩ := G.w₁_mem h3 h4
  obtain ⟨e0, e1, e2, e3⟩ := G.E_tower
  have m0 : E' G.ℓ = G.w₁ := (hext _ (G.towerY_mem_range 0)).trans e0
  have m1 : E' (G.w₁ * G.ℓ) = G.w₂ := (hext _ (G.towerY_mem_range 1)).trans e1
  have m2 : E' (G.w₂ * G.ℓ) = G.w₃ := (hext _ (G.towerY_mem_range 2)).trans e2
  have m3 : E' (G.w₃ * G.ℓ) = (N : R) := (hext _ (G.towerY_mem_range 3)).trans e3
  have htet : towerE E' G.ℓ 4 = (((N : ℤ)) : R) := by
    simp only [towerE, one_mul, m0, m1, m2, m3, Int.cast_natCast]
  exact ordered_trig_collapse_int E' C S hE0 hEadd hEmono hC0 hS0 hCadd hSadd hunit hTtrig
    hw3 hw4 m0 hCπ hSπ htet

end OrderedGenericTowerGerm

/-- **Ordered Theorem B, base step, conditional on `OrderedGenericTowerGermProp`
(`restatement (conditional)`).** Let `t ∈ (3, 4)` and `N : ℕ`. Then `dim V_rel ≤ 1`
(unconditional), and **if** the packaged generic-germ input holds for the real tower of `t`,
there is an ordered field `R` with an ordered partial exponential `E` on
`D₀ = span(ℓ, w₁ℓ, w₂ℓ, w₃ℓ)` such that:
* the height-4 tower along `ℓ` ends at `N`, with `π_R := w₁ ∈ (3, 4)`;
* the graph of `D₀` has transcendence degree `4` and every subspace has predimension `≥ 0`;
* `R` is non-archimedean whenever `V_rel ≠ 0` (Remark 1);
* `(T_trig)` on any total monotone extension forces `^4 π = N` (Theorem A, §4).
Claim 1 (`towerJacobianNondeg_of_pos`) discharges the rank antecedent of the `Prop`. The closure
of §6.3 (free steps up to a full ELA field) is not formalised here. -/
theorem ordered_theoremB_base_step_conditional (N : ℕ) {t : ℝ} (ht3 : 3 < t) (ht4 : t < 4)
    (hP : OrderedGenericTowerGermProp (Real.log t) t (PiTower.FrozenRound4.tetration t 2)
      (PiTower.FrozenRound4.tetration t 3) N) :
    Module.finrank ℚ (vRel t (PiTower.FrozenRound4.tetration t 2)
      (PiTower.FrozenRound4.tetration t 3)) ≤ 1 ∧
    ∃ (R : Type) (_ : Field R) (_ : LinearOrder R) (_ : IsStrictOrderedRing R)
      (D : Submodule ℚ R) (E : R → R) (ℓ w₁ w₂ w₃ : R),
      IsOrderedPartialExp D E ∧
      D = Submodule.span ℚ (Set.range (towerY (germX ℓ w₁ w₂ w₃))) ∧
      E ℓ = w₁ ∧ E (w₁ * ℓ) = w₂ ∧ E (w₂ * ℓ) = w₃ ∧ E (w₃ * ℓ) = (N : R) ∧
      3 < w₁ ∧ w₁ < 4 ∧
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
        (Set.range (towerY (germX ℓ w₁ w₂ w₃)) ∪ Set.range (towerZ N (germX ℓ w₁ w₂ w₃)))) = 4 ∧
      (∀ (k : ℕ) (q : Fin k → Fin 4 → ℚ), LinearIndependent ℚ q → ∀ a : Fin k → Fin 4 → ℤ,
        (k : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
          (Set.range (towerF (germX ℓ w₁ w₂ w₃) q) ∪
            Set.range (towerG N (germX ℓ w₁ w₂ w₃) a)))) ∧
      ((∃ q ∈ vRel t (PiTower.FrozenRound4.tetration t 2) (PiTower.FrozenRound4.tetration t 3),
          q ≠ 0) → ∃ ε : R, ε ≠ 0 ∧ ∀ n : ℕ, (n : R) * |ε| < 1) ∧
      (∀ E' C S : R → R, E' 0 = 1 → (∀ x y : R, E' (x + y) = E' x * E' y) → StrictMono E' →
        (∀ z ∈ D, E' z = E z) → C 0 = 1 → S 0 = 0 →
        (∀ x y : R, C (x + y) = C x * C y - S x * S y) →
        (∀ x y : R, S (x + y) = S x * C y + C x * S y) →
        (∀ x : R, C x ^ 2 + S x ^ 2 = 1) →
        (∀ x : R, |x| ≤ 1 → (C x - 1) ^ 2 + (S x - x) ^ 2 ≤ x ^ 4) →
        C w₁ = -1 → S w₁ = 0 → PiTower.FrozenRound4.tetration Real.pi 4 = ((N : ℤ) : ℝ)) := by
  have ht1 : 1 < t := by linarith
  have hnonint : ¬ ∃ m : ℤ, t = (m : ℝ) := by
    rintro ⟨m, rfl⟩
    have h3m : (3 : ℤ) < m := by exact_mod_cast ht3
    have hm4 : m < (4 : ℤ) := by exact_mod_cast ht4
    omega
  refine ⟨finrank_vRel_le_one ht1 hnonint, ?_⟩
  obtain ⟨_, hΛ, h₁, h₂, h₃⟩ := nuQ_base_superroot ht1 (0 : Fin 4 → ℝ)
  obtain ⟨R, iF, iL, iS, ⟨G⟩⟩ := hP (towerJacobianNondeg_of_pos hΛ h₁ h₂ h₃)
  obtain ⟨e0, e1, e2, e3⟩ := G.E_tower
  obtain ⟨hw3, hw4⟩ := G.w₁_mem ht3 ht4
  refine ⟨R, iF, iL, iS, LinearMap.range (yMap G.x), G.E, G.ℓ, G.w₁, G.w₂, G.w₃,
    G.isOrderedPartialExp hΛ.ne', range_yMap _, e0, e1, e2, e3, hw3, hw4,
    generic_real_tower_full_trdeg_eq_four N G.algIndep,
    fun k q hq a => generic_real_tower_predim_nonneg N G.algIndep q hq a, ?_, ?_⟩
  · rintro ⟨q, hq, hq0⟩
    exact G.nonarchimedean_of_vRel_ne_bot hq hq0
  · intro E' C S hE0 hEadd hEmono hext hC0 hS0 hCadd hSadd hunit hTtrig hCπ hSπ
    exact G.trig_collapse ht3 ht4 E' C S hE0 hEadd hEmono hext hC0 hS0 hCadd hSadd hunit
      hTtrig hCπ hSπ

/-- Every real number is finite in `ℝ`. -/
theorem real_mem_finSubring (x : ℝ) : x ∈ FinSubring ℝ := ⟨⌈|x|⌉₊, Nat.le_ceil _⟩

/-- In `ℝ` the standard part is the identity. -/
theorem standardPart_real (x : ℝ) (hx : x ∈ FinSubring ℝ) : standardPart ℝ ⟨x, hx⟩ = x :=
  standardPart_eq_of_rat_enclosure _ x (fun _ hr => hr.le) (fun _ hr => hr.le)

/-- **Consistency of the packaged input (archimedean case, Remark 1).** If the real tower data
`(Λ, W₁, W₂, W₃ Λ)` were algebraically independent over `ℚ` (open; it implies `V_rel = 0`), the
germ structure is inhabited in `ℝ` itself with `η = 0`, `ν = 0`, `expS = Real.exp`. -/
noncomputable def germOfRealAlgebraicIndependent {Λ W₁ W₂ W₃ : ℝ} {N : ℕ}
    (h₁ : Real.exp Λ = W₁) (h₂ : Real.exp (W₁ * Λ) = W₂) (h₃ : Real.exp (W₂ * Λ) = W₃)
    (hN : Real.exp (W₃ * Λ) = (N : ℝ)) (hind : AlgebraicIndependent ℚ (germX Λ W₁ W₂ W₃)) :
    OrderedGenericTowerGerm ℝ Λ W₁ W₂ W₃ N where
  expS := Real.exp
  expS_add := Real.exp_add
  expS_zero := Real.exp_zero
  expS_taylor := fun x hx => by linarith [Real.add_one_lt_exp hx]
  expS_fin := fun x _ => real_mem_finSubring _
  expS_st := fun x hx => by rw [standardPart_real, standardPart_real]
  ℓ := Λ
  w₁ := W₁
  w₂ := W₂
  w₃ := W₃
  ℓ_fin := real_mem_finSubring _
  w₁_fin := real_mem_finSubring _
  w₂_fin := real_mem_finSubring _
  w₃_fin := real_mem_finSubring _
  st_ℓ := standardPart_real _ _
  st_w₁ := standardPart_real _ _
  st_w₂ := standardPart_real _ _
  st_w₃ := standardPart_real _ _
  ν := 0
  ν_fin := fun _ => real_mem_finSubring _
  ν_infinitesimal := fun _ => standardPart_real _ _
  ν_vRel := fun _ _ => rfl
  val₀ := by simpa using h₁
  val₁ := by simpa using h₂
  val₂ := by simpa using h₃
  val₃ := by simpa using hN
  algIndep := hind

/-- The packaged `Prop` holds at the real tower of `t > 1` **if** `(log t, t, ^2t, ^3t · log t)`
is algebraically independent over `ℚ` (an open Schanuel-type statement). -/
theorem germProp_of_real_algebraicIndependent {t : ℝ} (ht1 : 1 < t) {N : ℕ}
    (htet : PiTower.FrozenRound4.tetration t 4 = (N : ℝ))
    (hind : AlgebraicIndependent ℚ (germX (Real.log t) t (PiTower.FrozenRound4.tetration t 2)
      (PiTower.FrozenRound4.tetration t 3))) :
    OrderedGenericTowerGermProp (Real.log t) t (PiTower.FrozenRound4.tetration t 2)
      (PiTower.FrozenRound4.tetration t 3) N := by
  have ht0 : 0 < t := by linarith
  have hT : ∀ n : ℕ, Real.exp (PiTower.FrozenRound4.tetration t n * Real.log t) =
      PiTower.FrozenRound4.tetration t (n + 1) := by
    intro n
    change _ = t ^ PiTower.FrozenRound4.tetration t n
    rw [Real.rpow_def_of_pos ht0, mul_comm]
  have h1 : PiTower.FrozenRound4.tetration t 1 = t := by
    change t ^ (1 : ℝ) = t; exact Real.rpow_one t
  intro _
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance, ⟨germOfRealAlgebraicIndependent
    (Real.exp_log ht0) ?_ (hT 2) ?_ hind⟩⟩
  · have := hT 1; rw [h1] at this; exact this
  · rw [hT 3]; exact htet

end Final

/-! ## Section 7: O3 hypothesis-necessity witnesses -/

section Witnesses

/-- **O3 (Claim 1 needs `W_j > 0`).** At `(Λ, W₁, W₂, W₃) = (1, -1, 1, 1)` the kernel vector
`(-1, 1, 1, 1)` pairs to `0` with `(1, W₁, W₂, W₃)`, so it is a nonzero rational relation with
**all three** coordinate derivatives zero: the rank condition fails. -/
theorem W_claim1_needs_pos_W :
    pairR (-1) 1 1 (kerVec 1 (-1) 1 1) = 0 ∧ kerVec 1 (-1) 1 1 = ![-1, 1, 1, 1] ∧
      jac 1 (-1) 1 1 (kerVec 1 (-1) 1 1) = 0 ∧ ¬ TowerJacobianNondeg 1 (-1) 1 1 := by
  refine ⟨by norm_num [pairR, kerVec], by norm_num [kerVec], jac_kerVec (by norm_num)
    (by norm_num) (by norm_num), ?_⟩
  intro h
  obtain ⟨j, hj⟩ := h ![-1, 1, 1, 1] (by rw [mem_vRel_iff]; norm_num) (by
    intro h0; have := congrFun h0 0; norm_num at this)
  fin_cases j <;> norm_num [jac] at hj

/-- **O3 (Claim 1 needs `Λ > 0`).** At `(Λ, W) = (-1, 1, 1, 1)` the relation `(-1, 1, -1, 1)`
has all coordinate derivatives zero. -/
theorem W_claim1_needs_pos_Λ :
    pairR 1 1 1 (kerVec (-1) 1 1 1) = 0 ∧ ¬ TowerJacobianNondeg (-1) 1 1 1 := by
  refine ⟨by norm_num [pairR, kerVec], ?_⟩
  intro h
  obtain ⟨j, hj⟩ := h ![-1, 1, -1, 1] (by rw [mem_vRel_iff]; norm_num) (by
    intro h0; have := congrFun h0 0; norm_num at this)
  fin_cases j <;> norm_num [jac] at hj

/-- **O3 (only `∃ j`).** At `Λ = W_j = 1`, `q = (1, 1, -1, -1) ∈ V_rel` has coordinate
derivatives `(0, 2, 0)`: Claim 1 gives *some* nonzero derivative, not all. -/
theorem W_jac_some_coordinate_vanishes :
    (![1, 1, -1, -1] : Fin 4 → ℚ) ∈ vRel 1 1 1 ∧
      jac 1 1 1 1 (fun i => (((![1, 1, -1, -1] : Fin 4 → ℚ) i : ℚ) : ℝ)) = ![0, 2, 0] := by
  refine ⟨by rw [mem_vRel_iff]; norm_num, ?_⟩
  funext i
  fin_cases i <;> norm_num [jac]

/-- **O3 (Part 2, `a = 1, b = 0` occurs).** `f(t) = t` and `Q ≡ 0`. -/
theorem W_fPow_one_zero (α β : ℝ) :
    (∀ t, fPow 1 0 α β t = t) ∧ ∀ t, fQ 1 0 α β t = 0 := by
  refine ⟨fun t => by simp [fPow], fun t => by simp [fQ]⟩

/-- **O3 (Part 2, `a = b = 1` leaves a pole).** `Q = 2βt(α + βt)`, so
`f''/f = 2β / (t(α + βt)) ≠ 0`: both exponents in `{0, 1}` is not enough. -/
theorem W_fPow_one_one {α β t : ℝ} (hβ : β ≠ 0) (ht : 0 < t) (hu : 0 < α + β * t) :
    fQ 1 1 α β t = 2 * β * t * (α + β * t) ∧
      fQ 1 1 α β t / (t ^ 2 * (α + β * t) ^ 2) = 2 * β / (t * (α + β * t)) ∧
      fQ 1 1 α β t ≠ 0 := by
  have h : fQ 1 1 α β t = 2 * β * t * (α + β * t) := by simp only [fQ]; ring
  refine ⟨h, ?_, ?_⟩
  · rw [h]; field_simp
  · rw [h]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hβ) ht.ne') hu.ne'

/-- **O3 (`α ≠ 0` is needed).** With `α = 0`, `(a, b) = (1/2, 1/2)` has `Q ≡ 0`
(indeed `f = √β · t` is affine), outside the three classified cases. -/
theorem W_classification_needs_alpha_ne_zero (β : ℝ) :
    (∀ t, fQ (1 / 2) (1 / 2) 0 β t = 0) ∧
      ¬ (((1 / 2 : ℝ) = 0 ∧ (1 / 2 : ℝ) = 0) ∨ ((1 / 2 : ℝ) = 0 ∧ (1 / 2 : ℝ) = 1) ∨
        ((1 / 2 : ℝ) = 1 ∧ (1 / 2 : ℝ) = 0)) := by
  refine ⟨fun t => by simp only [fQ]; ring, by norm_num⟩

/-- **O3 (`β ≠ 0` is needed).** With `β = 0`, `Q ≡ 0` for `(a, b) = (0, 2)`: `b` is free. -/
theorem W_classification_needs_beta_ne_zero (α : ℝ) :
    (∀ t, fQ 0 2 α 0 t = 0) ∧
      ¬ (((0 : ℝ) = 0 ∧ (2 : ℝ) = 0) ∨ ((0 : ℝ) = 0 ∧ (2 : ℝ) = 1) ∨
        ((0 : ℝ) = 1 ∧ (2 : ℝ) = 0)) := by
  refine ⟨fun t => by simp only [fQ]; ring, by norm_num⟩

end Witnesses

end PiTower.OrderedTheoremBLemma51AndClaim1
