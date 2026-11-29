import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Analysis.Real.Hyperreal
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Algebra.MonoidAlgebra.Cardinal
import Mathlib.Analysis.Real.Pi.Bounds
import PiTower.Verified.OrderedTheoremBLemma51AndClaim1
import PiTower.Verified.RealSuperRootBarrier

/-!
# Ordered Theorem B, base step, unconditional: generic tower germs in `ℝ*`
(`PiTower.Verified.OrderedExpBarrierTheoremB`, Round 5 task `R5.17c`)

`OrderedTheoremBLemma51AndClaim1` packaged the o-minimal input of the base step of ordered
Theorem B (`ORDERED_EXP_BARRIER_STUDY.md`, §§5–6) as `OrderedGenericTowerGermProp` and proved the
base step conditional on it. This module proves that `Prop` **unconditionally**, in the
hyperreals `ℝ* = Germ (hyperfilter ℕ) ℝ`, and so removes the hypothesis of
`ordered_theoremB_base_step_conditional`. No implicit function theorem, saturation or
o-minimality is used; the only transcendence input is the elementary fact that `log` is not
algebraic over `ℝ[x]` on an interval, proved here.

## Construction

Write `q` for a rational relation spanning `V_rel` (Lemma 5.1 gives `dim V_rel ≤ 1`; if
`V_rel = 0` take `q = e₀`). For `w ∈ (0, ∞)³` put
`F(w) = q₀ log w₀ + q₁ log w₁ + q₂ log w₂ + q₃ log N`, `L(w) = q₀ + q₁ w₀ + q₂ w₁ + q₃ w₂` and
`ℓ(w) = F(w)/L(w)`: exactly the `ℓ` with `Σ q_j ν_j = 0`, where
`ν = (log w₀ - ℓ, log w₁ - w₀ℓ, log w₂ - w₁ℓ, log N - w₂ℓ)`. A sequence of such points converging
to `(Λ, W)` and eventually avoiding every nonzero `P ∈ ℚ[X₀..X₃]` at `(ℓ, w₀, w₁, w₂ℓ)` is a
generic germ in `ℝ*` (`germ_of_sequences`; `expS` is the germ map of `Real.exp`).

1. **Transcendence of `log` (Sections 1–2).** If `S(x, α log x + c) = 0` on an interval with
   `α ≠ 0` then `S = 0` (`eq_zero_of_bev_log`): substitute `x = e^{-u}`, extend by the identity
   theorem for analytic functions, and kill the constant coefficient by `u → ∞`. Clearing the
   denominator gives the same for `(α log x + c)/(γ + δx)` (`eq_zero_of_bev_log_div`).
2. **Genericity (Sections 3, 6).** On every box in `{L ≠ 0}` no nonzero rational polynomial
   vanishes at `(ℓ(w), w₀, w₁, w₂)` (`eq_zero_of_vanish_on_box`, fixing two coordinates and
   using `MvPolynomial.funext_set`), hence none at `(ℓ, w₀, w₁, w₂ℓ)` (`mulTrans`). Prefix
   products of an enumeration of `ℚ[X₀..X₃]` give the diagonal sequence
   (`exists_generic_sequence`).
3. **Centres (Sections 7–8).** If `L(W) ≠ 0` the centre is `W`. If `L(W) = 0` (a genuine
   relation), `F/L` has a `0/0` singularity at `W`. With `J = jac Λ W q` (nonzero by Claim 1) and
   `dL = (q₁, q₂, q₃)`: if `J` is not proportional to `dL`, a line `W + tδ` with `J·δ = 0`,
   `dL·δ ≠ 0` works (`centres_B1`); if `J = c·dL` (`c ≠ 0`), every such line gives the limit
   `Λ + c` (`o3_proportional_jac_line_limit_shifts`) and the parabola `W + tδ + t²γ` with
   `δ = (0, q₃, -q₂)` is used (`centres_B2`), the second-order coefficient being nonzero because
   `1 + mW₂ ≠ 0` (`m = Λ + c`, `W₂ > 1`).

## Main results

* `orderedGenericTowerGerm_nonempty`: for `Λ > 0`, `W₁ = e^Λ`, `W₂ = e^{W₁Λ}`, `W₃ = e^{W₂Λ}`,
  `N = e^{W₃Λ}` and `dim V_rel ≤ 1`, `OrderedGenericTowerGerm ℝ* Λ W₁ W₂ W₃ N` is inhabited.
* `ordered_generic_tower_germ_unconditional`: `OrderedGenericTowerGermProp` at the real tower of
  every non-integer `t > 1` with `^4 t = N`; `ordered_generic_tower_germ_superroot` at the
  super-root `t_N ∈ (3, 4)` for `^4 3 < N < ^4 4`.
* `ordered_theoremB_base_step_unconditional`: the full conclusion of
  `ordered_theoremB_base_step_conditional` with no hypothesis beyond `t ∈ (3, 4)`, `^4 t = N`.

## O3 witnesses

* `o3_ordered_germ_requires_tet4_eq_N`, `orderedGenericTowerGermProp_iff`, `o3_pi_germ_iff`: the
  `Prop` holds at the tower of `t` iff `^4 t = N`; at `t = π` it is equivalent to the open
  equation `^4 π = N`, so the germ must be centred at `t_N`.
* `o3_proportional_jac_line_limit_shifts`, `o3_proportional_jac_instance`: when `J ∥ dL`, first-order
  lines miss `Λ` (explicit rational instance `W = (2, 4, 2)`, `q = (-2, 2, -1, 1)`, limit `-1/2`).

The closure of §6.3 (free steps up to a full ELA field) is still out of scope.
-/

namespace PiTower.OrderedExpBarrierTheoremB

/-! ## Section 1: `log` is transcendental over `ℝ[x]` on intervals (Lemma T1) -/

section SA1

open Filter Topology Polynomial

/-- Bivariate evaluation: the outer variable at `x`, the inner variable at `y`. -/
noncomputable def bev (x y : ℝ) (S : Polynomial (Polynomial ℝ)) : ℝ :=
  S.eval₂ (Polynomial.evalRingHom y) x

theorem bev_add (x y : ℝ) (S T : Polynomial (Polynomial ℝ)) :
    bev x y (S + T) = bev x y S + bev x y T := by
  simp [bev, eval₂_add]

theorem bev_monomial (x y : ℝ) (n : ℕ) (p : Polynomial ℝ) :
    bev x y (monomial n p) = p.eval y * x ^ n := by
  simp [bev, eval₂_monomial]

/-- `exp(-u) · r(u) → 0` for every real polynomial `r`. -/
theorem tendsto_exp_neg_mul_eval (r : Polynomial ℝ) :
    Tendsto (fun u => Real.exp (-u) * r.eval u) atTop (𝓝 0) := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa [mul_add] using hp.add hq
  | monomial k b =>
    have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).const_mul b
    simp only [mul_zero] at this
    refine this.congr (fun u => ?_)
    simp only [eval_monomial]; ring

theorem tendsto_exp_neg_mul_eval_affine (p : Polynomial ℝ) (a c : ℝ) :
    Tendsto (fun u => Real.exp (-u) * p.eval (a * u + c)) atTop (𝓝 0) := by
  have := tendsto_exp_neg_mul_eval (p.comp (C a * X + C c))
  refine this.congr (fun u => ?_)
  simp [eval_comp]

/-- `exp(-u) · S(exp(-u), au + c) → 0` for every bivariate `S`. -/
theorem tendsto_exp_neg_mul_bev (S : Polynomial (Polynomial ℝ)) (a c : ℝ) :
    Tendsto (fun u => Real.exp (-u) * bev (Real.exp (-u)) (a * u + c) S) atTop (𝓝 0) := by
  induction S using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa [bev_add, mul_add] using hp.add hq
  | monomial n p =>
    have h1 := tendsto_exp_neg_mul_eval_affine p a c
    have h2 : Tendsto (fun u => Real.exp (-u) ^ n) atTop (𝓝 (0 ^ n)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero).pow n
    have := h1.mul h2
    rw [zero_mul] at this
    refine this.congr (fun u => ?_)
    rw [bev_monomial]; ring

theorem eq_zero_of_comp_affine {p : Polynomial ℝ} {a c : ℝ} (ha : a ≠ 0)
    (h : p.comp (C a * X + C c) = 0) : p = 0 := by
  have hdeg : (C a * X + C c).natDegree = 1 := by
    rw [natDegree_add_C, natDegree_C_mul_X a ha]
  have hlc := leadingCoeff_comp (p := p) (q := C a * X + C c) (by rw [hdeg]; exact one_ne_zero)
  rw [h, leadingCoeff_zero] at hlc
  have hlcq : (C a * X + C c).leadingCoeff = a := by
    rw [leadingCoeff, hdeg]; simp
  rw [hlcq] at hlc
  have : p.leadingCoeff = 0 := by
    rcases mul_eq_zero.mp hlc.symm with h | h
    · exact h
    · exact absurd (pow_eq_zero_iff'.mp h).1 ha
  exact leadingCoeff_eq_zero.mp this

/-- **Lemma E (asymptotic).** If `S(e^{-u}, au + c) = 0` for all real `u` with `a ≠ 0`, then `S = 0`. -/
theorem eq_zero_of_bev_exp_affine {a c : ℝ} (ha : a ≠ 0) :
    ∀ S : Polynomial (Polynomial ℝ),
      (∀ u : ℝ, bev (Real.exp (-u)) (a * u + c) S = 0) → S = 0 := by
  intro S
  induction hn : S.natDegree using Nat.strong_induction_on generalizing S with
  | _ n ih =>
  intro hS
  have hsplit : ∀ u, bev (Real.exp (-u)) (a * u + c) S =
      bev (Real.exp (-u)) (a * u + c) S.divX * Real.exp (-u) + (S.coeff 0).eval (a * u + c) := by
    intro u
    conv_lhs => rw [← divX_mul_X_add S]
    simp [bev, eval₂_add, eval₂_mul, eval₂_X, eval₂_C]
  by_cases h0 : S.coeff 0 = 0
  · -- `S = X · S.divX`
    by_cases hS0 : S.natDegree = 0
    · rw [natDegree_eq_zero] at hS0
      obtain ⟨p, rfl⟩ := hS0
      rw [coeff_C_zero] at h0
      rw [h0, map_zero]
    have hdiv : S.divX = 0 := by
      refine ih (S.divX.natDegree) (by rw [natDegree_divX_eq_natDegree_tsub_one]; omega) S.divX rfl
        (fun u => ?_)
      have := hsplit u
      rw [hS u, h0, eval_zero, add_zero] at this
      exact (mul_eq_zero.mp this.symm).resolve_right (Real.exp_pos _).ne'
    rw [← divX_mul_X_add S, hdiv, h0]; simp
  · exfalso
    apply h0
    have hlim : Tendsto (fun u => (S.coeff 0).eval (a * u + c)) atTop (𝓝 0) := by
      have := (tendsto_exp_neg_mul_bev S.divX a c).neg
      rw [neg_zero] at this
      refine this.congr (fun u => ?_)
      have := hsplit u
      rw [hS u] at this
      linarith
    set q := (S.coeff 0).comp (C a * X + C c)
    have hq : Tendsto q.eval atTop (𝓝 0) := hlim.congr (fun u => by simp [q, eval_comp])
    rw [Polynomial.tendsto_nhds_iff] at hq
    have : q = 0 := leadingCoeff_eq_zero.mp hq.1
    exact eq_zero_of_comp_affine ha this

/-- The curve function is analytic everywhere. -/
theorem analyticAt_bev_exp_affine (S : Polynomial (Polynomial ℝ)) (a c u₀ : ℝ) :
    AnalyticAt ℝ (fun u => bev (Real.exp (-u)) (a * u + c) S) u₀ := by
  induction S using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [bev_add]; exact hp.add hq
  | monomial n p =>
    simp only [bev_monomial]
    have haff : AnalyticAt ℝ (fun u : ℝ => a * u + c) u₀ := by fun_prop
    have h1 := haff.aeval_polynomial (A := ℝ) p
    simp only [Polynomial.coe_aeval_eq_eval] at h1
    have h2 : AnalyticAt ℝ (fun u : ℝ => Real.exp (-u)) u₀ := by
      apply AnalyticAt.rexp'; fun_prop
    exact h1.mul (h2.pow n)

/-- **Lemma T1 (`log` is transcendental over `ℝ[x]` on intervals).** If `S(x, α log x + c) = 0`
for all `x` in a nonempty open interval of `(0, ∞)` and `α ≠ 0`, then `S = 0`. -/
theorem eq_zero_of_bev_log {α c x₁ x₂ : ℝ} (hα : α ≠ 0) (h0 : 0 < x₁) (h12 : x₁ < x₂)
    (S : Polynomial (Polynomial ℝ))
    (h : ∀ x ∈ Set.Ioo x₁ x₂, bev x (α * Real.log x + c) S = 0) : S = 0 := by
  refine eq_zero_of_bev_exp_affine (a := -α) (c := c) (neg_ne_zero.mpr hα) S ?_
  set g := fun u : ℝ => bev (Real.exp (-u)) (-α * u + c) S
  have hzero : ∀ u ∈ Set.Ioo (-Real.log x₂) (-Real.log x₁), g u = 0 := by
    intro u hu
    have hx : Real.exp (-u) ∈ Set.Ioo x₁ x₂ := by
      constructor
      · rw [← Real.exp_log h0]; exact Real.exp_lt_exp.2 (by linarith [hu.2])
      · rw [← Real.exp_log (h0.trans h12)]; exact Real.exp_lt_exp.2 (by linarith [hu.1])
    have := h _ hx
    rw [Real.log_exp] at this
    simpa [g, mul_neg, neg_mul] using this
  have hlt : -Real.log x₂ < -Real.log x₁ := neg_lt_neg (Real.log_lt_log h0 h12)
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, u₀ ∈ Set.Ioo (-Real.log x₂) (-Real.log x₁) :=
    ⟨(-Real.log x₂ + -Real.log x₁) / 2, by constructor <;> linarith⟩
  have hev : g =ᶠ[𝓝 u₀] 0 := by
    filter_upwards [Ioo_mem_nhds hu₀.1 hu₀.2] with u hu
    exact hzero u hu
  have hall := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (f := g) (U := Set.univ) (fun u _ => analyticAt_bev_exp_affine S (-α) c u)
    isPreconnected_univ (Set.mem_univ u₀) hev
  intro u
  exact hall (Set.mem_univ u)

end SA1

/-! ## Section 2: clearing the denominator `γ + δx` (Lemma T2) -/

section SA2

open Filter Topology Polynomial

theorem bev_eq_sum (x y : ℝ) (S : Polynomial (Polynomial ℝ)) {J K : ℕ} (hJ : S.natDegree < J)
    (hK : ∀ j, (S.coeff j).natDegree < K) :
    bev x y S = ∑ j ∈ Finset.range J, ∑ k ∈ Finset.range K,
      (S.coeff j).coeff k * y ^ k * x ^ j := by
  rw [bev, eval₂_eq_sum_range' _ hJ]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [coe_evalRingHom, eval_eq_sum_range' (hK j), Finset.sum_mul]

/-- The denominator-cleared polynomial `Σ r_{jk} X^j Y^k (γ + δX)^(K-1-k)`. -/
noncomputable def clearDen (S : Polynomial (Polynomial ℝ)) (J K : ℕ) (γ δ : ℝ) :
    Polynomial (Polynomial ℝ) :=
  ∑ j ∈ Finset.range J, ∑ k ∈ Finset.range K,
    C (C ((S.coeff j).coeff k)) * X ^ j * (C Polynomial.X) ^ k * (C (C γ) + C (C δ) * X) ^ (K - 1 - k)

theorem bev_clearDen (S : Polynomial (Polynomial ℝ)) (J K : ℕ) (γ δ x y : ℝ) :
    bev x y (clearDen S J K γ δ) = ∑ j ∈ Finset.range J, ∑ k ∈ Finset.range K,
      (S.coeff j).coeff k * x ^ j * y ^ k * (γ + δ * x) ^ (K - 1 - k) := by
  simp [clearDen, bev, eval₂_finsetSum, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, eval₂_add]

theorem bev_clearDen_mul (S : Polynomial (Polynomial ℝ)) {J K : ℕ} (hJ : S.natDegree < J)
    (hK : ∀ j, (S.coeff j).natDegree < K) (γ δ x z : ℝ) :
    bev x (z * (γ + δ * x)) (clearDen S J K γ δ) = (γ + δ * x) ^ (K - 1) * bev x z S := by
  rw [bev_clearDen, bev_eq_sum x z S hJ hK, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk' : k ≤ K - 1 := by rw [Finset.mem_range] at hk; omega
  have : (γ + δ * x) ^ (K - 1) = (γ + δ * x) ^ k * (γ + δ * x) ^ (K - 1 - k) := by
    rw [← pow_add]; congr 1; omega
  rw [this, mul_pow]; ring

/-- A bivariate polynomial vanishing on `I × ℝ` (with `I` infinite) is zero. -/
theorem eq_zero_of_bev_vanish {I : Set ℝ} (hI : I.Infinite) (S : Polynomial (Polynomial ℝ))
    (h : ∀ x ∈ I, ∀ z : ℝ, bev x z S = 0) : S = 0 := by
  have hz : ∀ z : ℝ, S.map (evalRingHom z) = 0 := by
    intro z
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine hI.mono (fun x hx => ?_)
    simp only [Set.mem_ofPred_eq, IsRoot.def, eval_map]
    exact h x hx z
  have hc : ∀ j, S.coeff j = 0 := by
    intro j
    apply Polynomial.funext
    intro z
    have := congrArg (fun p => p.coeff j) (hz z)
    simpa [coeff_map] using this
  by_contra hS
  exact leadingCoeff_ne_zero.mpr hS (hc _)

/-- **Lemma T2.** If `S(x, (α log x + c)/(γ + δx)) = 0` on an interval of `(0, ∞)` where
`γ + δx ≠ 0` and `α ≠ 0`, then `S = 0`. -/
theorem eq_zero_of_bev_log_div {α c γ δ x₁ x₂ : ℝ} (hα : α ≠ 0) (h0 : 0 < x₁) (h12 : x₁ < x₂)
    (hL : ∀ x ∈ Set.Ioo x₁ x₂, γ + δ * x ≠ 0) (S : Polynomial (Polynomial ℝ))
    (h : ∀ x ∈ Set.Ioo x₁ x₂, bev x ((α * Real.log x + c) / (γ + δ * x)) S = 0) : S = 0 := by
  set J := S.natDegree + 1
  set K := (Finset.range J).sup (fun j => (S.coeff j).natDegree) + 1
  have hJ : S.natDegree < J := Nat.lt_succ_self _
  have hK : ∀ j, (S.coeff j).natDegree < K := by
    intro j
    by_cases hj : j < J
    · exact Nat.lt_succ_of_le (Finset.le_sup (f := fun j => (S.coeff j).natDegree)
        (Finset.mem_range.mpr hj))
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), natDegree_zero]; omega
  have hC : clearDen S J K γ δ = 0 := by
    refine eq_zero_of_bev_log (c := c) hα h0 h12 _ (fun x hx => ?_)
    have hLx := hL x hx
    have := bev_clearDen_mul S hJ hK γ δ x ((α * Real.log x + c) / (γ + δ * x))
    rw [div_mul_cancel₀ _ hLx, h x hx, mul_zero] at this
    exact this
  refine eq_zero_of_bev_vanish (Set.Ioo_infinite h12) S (fun x hx z => ?_)
  have := bev_clearDen_mul S hJ hK γ δ x z
  rw [hC] at this
  simp only [bev, eval₂_zero] at this
  exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero _ (hL x hx))

end SA2

/-! ## Section 3: genericity on a box in `(0, ∞)³` -/

section SA3

open Filter Topology Polynomial

/-- A rational polynomial vanishing on a product of infinite real sets is zero. -/
theorem mv_eq_zero_of_vanish {σ : Type} (P : MvPolynomial σ ℚ) (s : σ → Set ℝ)
    (hs : ∀ i, (s i).Infinite) (h : ∀ v : σ → ℝ, (∀ i, v i ∈ s i) → MvPolynomial.aeval v P = 0) :
    P = 0 := by
  have hmap : MvPolynomial.map (algebraMap ℚ ℝ) P = 0 := by
    refine MvPolynomial.funext_set s hs (fun v hv => ?_)
    rw [MvPolynomial.eval_map, map_zero, ← MvPolynomial.aeval_def]
    exact h v (fun i => hv i (Set.mem_univ i))
  exact (MvPolynomial.map_injective _ (algebraMap ℚ ℝ).injective) (by rw [hmap, map_zero])

/-- The specialization `X₀ ↦ Y` (inner), `X_{i₀+1} ↦ X` (outer), other `X_{k+1} ↦ w k`. -/
noncomputable def specVec (i₀ : Fin 3) (w : Fin 3 → ℝ) : Fin 4 → Polynomial (Polynomial ℝ) :=
  Fin.cons (C Polynomial.X) (fun k => if k = i₀ then X else C (C (w k)))

theorem bev_aeval_specVec (i₀ : Fin 3) (w : Fin 3 → ℝ) (P : MvPolynomial (Fin 4) ℚ) (x y : ℝ) :
    bev x y (MvPolynomial.aeval (specVec i₀ w) P) =
      MvPolynomial.aeval (Fin.cons y (Function.update w i₀ x) : Fin 4 → ℝ) P := by
  set ψ : Polynomial (Polynomial ℝ) →+* ℝ := eval₂RingHom (evalRingHom y) x
  have h1 : bev x y (MvPolynomial.aeval (specVec i₀ w) P) =
      ψ.toRatAlgHom (MvPolynomial.aeval (specVec i₀ w) P) := rfl
  rw [h1, MvPolynomial.comp_aeval_apply]
  congr 2
  funext m
  refine Fin.cases ?_ (fun k => ?_) m
  · simp [ψ, specVec]
  · by_cases hk : k = i₀
    · subst hk; simp [ψ, specVec]
    · simp [ψ, specVec, hk]

/-- The log-linear form `F(w) = q₀ log w₀ + q₁ log w₁ + q₂ log w₂ + q₃ λ`. -/
noncomputable def Fq (qr : Fin 4 → ℝ) (lN : ℝ) (w : Fin 3 → ℝ) : ℝ :=
  qr 0 * Real.log (w 0) + qr 1 * Real.log (w 1) + qr 2 * Real.log (w 2) + qr 3 * lN

/-- The affine form `L(w) = q₀ + q₁ w₀ + q₂ w₁ + q₃ w₂`. -/
def Lq (qr : Fin 4 → ℝ) (w : Fin 3 → ℝ) : ℝ := qr 0 + qr 1 * w 0 + qr 2 * w 1 + qr 3 * w 2

/-- `ℓ(w) = F(w) / L(w)`: the unique `ℓ` with `Σ q_j ν_j = 0`. -/
noncomputable def ellq (qr : Fin 4 → ℝ) (lN : ℝ) (w : Fin 3 → ℝ) : ℝ := Fq qr lN w / Lq qr w

theorem Fq_update (qr : Fin 4 → ℝ) (lN : ℝ) (w : Fin 3 → ℝ) (i₀ : Fin 3) (x : ℝ) :
    Fq qr lN (Function.update w i₀ x) =
      qr (Fin.castSucc i₀) * Real.log x + Fq qr lN (Function.update w i₀ 1) := by
  fin_cases i₀ <;> simp [Fq, Function.update] <;> ring

theorem Lq_update (qr : Fin 4 → ℝ) (w : Fin 3 → ℝ) (i₀ : Fin 3) (x : ℝ) :
    Lq qr (Function.update w i₀ x) = Lq qr (Function.update w i₀ 0) + qr (Fin.succ i₀) * x := by
  fin_cases i₀ <;> simp [Lq, Function.update] <;> ring

/-- **Genericity on a box (one log coordinate).** If `q_{i₀} ≠ 0` and `L ≠ 0` on an open box in
`(0, ∞)³`, no nonzero rational polynomial vanishes on `(ℓ(w), w₀, w₁, w₂)` over the box. -/
theorem eq_zero_of_vanish_on_box (qr : Fin 4 → ℝ) (lN : ℝ) (i₀ : Fin 3)
    (hq : qr (Fin.castSucc i₀) ≠ 0) (lo hi : Fin 3 → ℝ) (hlo : ∀ i, 0 < lo i)
    (hlohi : ∀ i, lo i < hi i)
    (hL : ∀ w : Fin 3 → ℝ, (∀ i, w i ∈ Set.Ioo (lo i) (hi i)) → Lq qr w ≠ 0)
    (P : MvPolynomial (Fin 4) ℚ)
    (hP : ∀ w : Fin 3 → ℝ, (∀ i, w i ∈ Set.Ioo (lo i) (hi i)) →
      MvPolynomial.aeval (Fin.cons (ellq qr lN w) w : Fin 4 → ℝ) P = 0) : P = 0 := by
  -- Step 1: for `w` in the box, the specialization vanishes identically.
  have hspec : ∀ w : Fin 3 → ℝ, (∀ i, w i ∈ Set.Ioo (lo i) (hi i)) → ∀ x y : ℝ,
      MvPolynomial.aeval (Fin.cons y (Function.update w i₀ x) : Fin 4 → ℝ) P = 0 := by
    intro w hw x y
    rw [← bev_aeval_specVec]
    revert x y
    suffices MvPolynomial.aeval (specVec i₀ w) P = 0 by
      intro x y; rw [this]; simp [bev]
    have hbox : ∀ x ∈ Set.Ioo (lo i₀) (hi i₀), ∀ i, Function.update w i₀ x i ∈ Set.Ioo (lo i) (hi i) := by
      intro x hx i
      by_cases hi : i = i₀
      · subst hi; simpa using hx
      · rw [Function.update_of_ne hi]; exact hw i
    refine eq_zero_of_bev_log_div (α := qr (Fin.castSucc i₀))
      (c := Fq qr lN (Function.update w i₀ 1)) (γ := Lq qr (Function.update w i₀ 0))
      (δ := qr (Fin.succ i₀)) hq (hlo i₀) (hlohi i₀) ?_ _ ?_
    · intro x hx
      rw [← Lq_update]; exact hL _ (hbox x hx)
    · intro x hx
      rw [bev_aeval_specVec]
      have := hP _ (hbox x hx)
      rw [ellq, Fq_update qr lN w i₀ x, Lq_update] at this
      exact this
  -- Step 2: vanishing on a product of infinite sets.
  refine mv_eq_zero_of_vanish P
    (Fin.cons Set.univ (fun k => if k = i₀ then Set.univ else Set.Ioo (lo k) (hi k)))
    ?_ ?_
  · intro m
    refine Fin.cases ?_ (fun k => ?_) m
    · simpa using Set.infinite_univ
    · by_cases hk : k = i₀
      · simpa [hk] using Set.infinite_univ
      · simpa [hk] using Set.Ioo_infinite (hlohi k)
  · intro v hv
    set w : Fin 3 → ℝ := fun k => if k = i₀ then (lo i₀ + hi i₀) / 2 else v k.succ with hw_def
    have hw : ∀ i, w i ∈ Set.Ioo (lo i) (hi i) := by
      intro i
      by_cases hi : i = i₀
      · subst hi; simp only [hw_def, ite_true]
        constructor <;> linarith [hlohi i]
      · have := hv i.succ
        simp only [Fin.cons_succ, hi, ite_false] at this
        simpa [hw_def, hi] using this
    have hv' : v = (Fin.cons (v 0) (Function.update w i₀ (v i₀.succ)) : Fin 4 → ℝ) := by
      funext m
      refine Fin.cases ?_ (fun k => ?_) m
      · simp
      · by_cases hk : k = i₀
        · subst hk; simp
        · simp [hw_def, hk]
    rw [hv']
    exact hspec w hw _ _

end SA3

/-! ## Section 4: the exponential of `ℝ*` and standard parts of sequences -/

section SH1

open Filter Topology PiTower.OrderedTheoremBLemma51AndClaim1 PiTower.OrderedTrigCollapse
open Hyperreal
open Hyperreal

theorem ofSeq_add' (f g : ℕ → ℝ) : ofSeq (f + g) = ofSeq f + ofSeq g := rfl
theorem ofSeq_mul' (f g : ℕ → ℝ) : ofSeq (f * g) = ofSeq f * ofSeq g := rfl
theorem ofSeq_sub' (f g : ℕ → ℝ) : ofSeq (f - g) = ofSeq f - ofSeq g := rfl
theorem ofSeq_zero' : ofSeq 0 = 0 := rfl
theorem ofSeq_const (r : ℝ) : ofSeq (fun _ => r) = (r : ℝ*) := rfl

theorem ratCast_eq_ofSeq (r : ℚ) : ((r : ℚ) : ℝ*) = ofSeq (fun _ => ((r : ℚ) : ℝ)) := by
  rw [ofSeq_const, ← map_ratCast Hyperreal.coeRingHom]; rfl

theorem natCast_eq_ofSeq (k : ℕ) : ((k : ℕ) : ℝ*) = ofSeq (fun _ => ((k : ℕ) : ℝ)) := by
  rw [ofSeq_const, ← map_natCast Hyperreal.coeRingHom]; rfl

theorem abs_ofSeq (f : ℕ → ℝ) : |ofSeq f| = ofSeq (fun n => |f n|) := rfl

theorem ofSeq_eq_zero_iff (f : ℕ → ℝ) : ofSeq f = 0 ↔ ∀ᶠ n in hyperfilter ℕ, f n = 0 :=
  Germ.coe_eq

theorem ratCast_lt_ofSeq_iff (r : ℚ) (f : ℕ → ℝ) :
    ((r : ℚ) : ℝ*) < ofSeq f ↔ ∀ᶠ n in hyperfilter ℕ, ((r : ℚ) : ℝ) < f n := by
  rw [ratCast_eq_ofSeq, ofSeq_lt_ofSeq]

theorem ofSeq_lt_ratCast_iff (r : ℚ) (f : ℕ → ℝ) :
    ofSeq f < ((r : ℚ) : ℝ*) ↔ ∀ᶠ n in hyperfilter ℕ, f n < ((r : ℚ) : ℝ) := by
  rw [ratCast_eq_ofSeq, ofSeq_lt_ofSeq]

/-- A sequence eventually bounded along the hyperfilter is finite. -/
theorem ofSeq_mem_fin {f : ℕ → ℝ} (M : ℕ) (h : ∀ᶠ n in hyperfilter ℕ, |f n| ≤ M) :
    ofSeq f ∈ FinSubring ℝ* := by
  refine ⟨M, ?_⟩
  rw [abs_ofSeq, natCast_eq_ofSeq]
  exact ofSeq_le_ofSeq.2 h

/-- Standard part from an ultrafilter limit. -/
theorem standardPart_ofSeq {f : ℕ → ℝ} {L : ℝ} (hx : ofSeq f ∈ FinSubring ℝ*)
    (h : ∀ η > 0, ∀ᶠ n in hyperfilter ℕ, |f n - L| < η) :
    standardPart ℝ* ⟨ofSeq f, hx⟩ = L := by
  apply standardPart_eq_of_rat_enclosure
  · intro r hr
    refine ((ratCast_lt_ofSeq_iff r f).2 ?_).le
    filter_upwards [h (L - r) (by linarith)] with n hn
    have := (abs_lt.mp hn).1; linarith
  · intro r hr
    refine ((ofSeq_lt_ratCast_iff r f).2 ?_).le
    filter_upwards [h (r - L) (by linarith)] with n hn
    have := (abs_lt.mp hn).2; linarith

/-- Converse: the standard part is an ultrafilter limit. -/
theorem eventually_of_standardPart {f : ℕ → ℝ} (hx : ofSeq f ∈ FinSubring ℝ*) :
    ∀ η > 0, ∀ᶠ n in hyperfilter ℕ, |f n - standardPart ℝ* ⟨ofSeq f, hx⟩| < η := by
  intro η hηpos
  set s := standardPart ℝ* ⟨ofSeq f, hx⟩ with hs
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show s - η < s by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show s < s + η by linarith)
  have hlo : ((a : ℚ) : ℝ*) < ofSeq f := rat_lt_of_lt_stVal (x := ⟨ofSeq f, hx⟩) ha2
  have hhi : ofSeq f < ((b : ℚ) : ℝ*) := lt_rat_of_stVal_lt (x := ⟨ofSeq f, hx⟩) hb1
  rw [ratCast_lt_ofSeq_iff] at hlo
  rw [ofSeq_lt_ratCast_iff] at hhi
  filter_upwards [hlo, hhi] with n h1 h2
  rw [abs_lt]; constructor <;> linarith

theorem tendsto_hyper_of_tendsto {f : ℕ → ℝ} {L : ℝ} (hf : Tendsto f atTop (𝓝 L)) :
    ∀ η > 0, ∀ᶠ n in hyperfilter ℕ, |f n - L| < η := by
  intro η hηpos
  have := hf.eventually (Metric.ball_mem_nhds L hηpos)
  filter_upwards [this.filter_mono Nat.hyperfilter_le_atTop] with n hn
  simpa [Metric.mem_ball, Real.dist_eq] using hn

theorem ofSeq_mem_fin_of_tendsto {f : ℕ → ℝ} {L : ℝ} (hf : Tendsto f atTop (𝓝 L)) :
    ofSeq f ∈ FinSubring ℝ* := by
  refine ofSeq_mem_fin ⌈|L| + 1⌉₊ ?_
  filter_upwards [tendsto_hyper_of_tendsto hf 1 one_pos] with n hn
  have := Nat.le_ceil (|L| + 1)
  have h2 : |f n| ≤ |L| + |f n - L| := by
    have := abs_add_le L (f n - L); simpa using this
  linarith

/-! ### The exponential of `ℝ*` -/

/-- `expS = *exp`, the germ map of `Real.exp`. -/
noncomputable def expS (x : ℝ*) : ℝ* := Germ.map Real.exp x

theorem expS_ofSeq (f : ℕ → ℝ) : expS (ofSeq f) = ofSeq (fun n => Real.exp (f n)) := rfl

theorem expS_add (x y : ℝ*) : expS (x + y) = expS x * expS y := by
  obtain ⟨f, rfl⟩ := ofSeq_surjective x
  obtain ⟨g, rfl⟩ := ofSeq_surjective y
  rw [← ofSeq_add', expS_ofSeq, expS_ofSeq, expS_ofSeq, ← ofSeq_mul']
  congr 1; funext n; simp [Real.exp_add]

theorem expS_zero : expS 0 = 1 := by
  rw [← ofSeq_zero', expS_ofSeq]
  simp only [Pi.zero_apply, Real.exp_zero]; rfl

theorem expS_taylor (x : ℝ*) (hx : x ≠ 0) : 1 + x < expS x := by
  obtain ⟨f, rfl⟩ := ofSeq_surjective x
  rw [Ne, ofSeq_eq_zero_iff] at hx
  have hne : ∀ᶠ n in hyperfilter ℕ, f n ≠ 0 := Ultrafilter.eventually_not.2 hx
  rw [expS_ofSeq, show (1 : ℝ*) = ofSeq (fun _ => 1) from rfl, ← ofSeq_add', ofSeq_lt_ofSeq]
  filter_upwards [hne] with n hn
  have := Real.add_one_lt_exp hn
  simp only [Pi.add_apply]; linarith

theorem expS_fin (x : ℝ*) (hx : x ∈ FinSubring ℝ*) : expS x ∈ FinSubring ℝ* := by
  obtain ⟨f, rfl⟩ := ofSeq_surjective x
  obtain ⟨M, hM⟩ := hx
  rw [abs_ofSeq, natCast_eq_ofSeq, ofSeq_le_ofSeq] at hM
  rw [expS_ofSeq]
  refine ofSeq_mem_fin ⌈Real.exp M⌉₊ ?_
  filter_upwards [hM] with n hn
  rw [abs_of_pos (Real.exp_pos _)]
  exact (Real.exp_le_exp.2 (le_trans (le_abs_self _) hn)).trans (Nat.le_ceil _)

theorem expS_st (x : ℝ*) (hx : x ∈ FinSubring ℝ*) :
    standardPart ℝ* ⟨expS x, expS_fin x hx⟩ = Real.exp (standardPart ℝ* ⟨x, hx⟩) := by
  obtain ⟨f, rfl⟩ := ofSeq_surjective x
  have hev := eventually_of_standardPart hx
  set s := standardPart ℝ* ⟨ofSeq f, hx⟩
  have hfin : ofSeq (fun n => Real.exp (f n)) ∈ FinSubring ℝ* := expS_fin _ hx
  have : standardPart ℝ* ⟨ofSeq (fun n => Real.exp (f n)), hfin⟩ = Real.exp s := by
    apply standardPart_ofSeq
    intro η hηpos
    obtain ⟨δ, hδ, hδη⟩ := Metric.continuousAt_iff.mp Real.continuous_exp.continuousAt η hηpos
    filter_upwards [hev δ hδ] with n hn
    have := hδη (x := f n) (by rw [Real.dist_eq]; exact hn)
    rwa [Real.dist_eq] at this
  exact this

end SH1

/-! ## Section 5: the germ builder (sequences to `OrderedGenericTowerGerm ℝ*`) -/

section SH2

open Filter Topology PiTower.OrderedTheoremBLemma51AndClaim1 PiTower.OrderedTrigCollapse
open Hyperreal
open Hyperreal

/-- The real defect vector `(log w₁ - ℓ, log w₂ - w₁ℓ, log w₃ - w₂ℓ, log N - w₃ℓ)`. -/
noncomputable def nuVec (N : ℕ) (ℓ : ℝ) (w : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![Real.log (w 0) - ℓ, Real.log (w 1) - w 0 * ℓ, Real.log (w 2) - w 1 * ℓ,
    Real.log N - w 2 * ℓ]

/-- The real germ-coordinate point `(ℓ, w₁, w₂, w₃ ℓ)`. -/
noncomputable def germPt (ℓ : ℝ) (w : Fin 3 → ℝ) : Fin 4 → ℝ := germX ℓ (w 0) (w 1) (w 2)

theorem aeval_germ (f : Fin 4 → ℕ → ℝ) (p : MvPolynomial (Fin 4) ℚ) :
    MvPolynomial.aeval (fun i => ofSeq (f i)) p =
      ofSeq (fun n => MvPolynomial.aeval (fun i => f i n) p) := by
  have h1 : MvPolynomial.aeval (fun i => ofSeq (f i)) p =
      (Germ.coeRingHom (hyperfilter ℕ : Filter ℕ) : (ℕ → ℝ) →+* ℝ*).toRatAlgHom
        (MvPolynomial.aeval f p) := by
    rw [MvPolynomial.comp_aeval_apply]; rfl
  rw [h1]
  have h2 : ∀ n, MvPolynomial.aeval (fun i => f i n) p =
      (Pi.evalRingHom (fun _ => ℝ) n).toRatAlgHom (MvPolynomial.aeval f p) := by
    intro n; rw [MvPolynomial.comp_aeval_apply]; rfl
  simp_rw [h2]
  rfl

/-- The `ℚ`-linear defect map of a family of sequences. -/
noncomputable def nuLin (νs : Fin 4 → ℕ → ℝ) : (Fin 4 → ℚ) →ₗ[ℚ] ℝ* where
  toFun q := ofSeq (fun n => ∑ j, ((q j : ℚ) : ℝ) * νs j n)
  map_add' q q' := by
    rw [← ofSeq_add']; congr 1; funext n
    simp only [Pi.add_apply, Rat.cast_add, add_mul, Finset.sum_add_distrib]
  map_smul' c q := by
    rw [RingHom.id_apply, Rat.smul_def, ratCast_eq_ofSeq, ← ofSeq_mul']; congr 1; funext n
    simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul, Pi.mul_apply, Finset.mul_sum, mul_assoc]

theorem nuLin_apply (νs : Fin 4 → ℕ → ℝ) (q : Fin 4 → ℚ) :
    nuLin νs q = ofSeq (fun n => ∑ j, ((q j : ℚ) : ℝ) * νs j n) := rfl

theorem nuLin_single (νs : Fin 4 → ℕ → ℝ) (j : Fin 4) : nuLin νs (Pi.single j 1) = ofSeq (νs j) := by
  rw [nuLin_apply]; congr 1; funext n
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-- **Germ builder.** Positive real sequences converging to the real tower data, satisfying the
`V_rel` relations exactly and avoiding every nonzero polynomial eventually, give a generic germ in
`ℝ*`. -/
theorem germ_of_sequences {Λ W₁ W₂ W₃ : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (h₁ : Real.log W₁ = Λ) (h₂ : Real.log W₂ = W₁ * Λ) (h₃ : Real.log W₃ = W₂ * Λ)
    (hNΛ : Real.log N = W₃ * Λ) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (hW₃ : 0 < W₃)
    (ℓs : ℕ → ℝ) (ws : ℕ → Fin 3 → ℝ) (hpos : ∀ n i, 0 < ws n i)
    (hℓ : Tendsto ℓs atTop (𝓝 Λ)) (hw₁ : Tendsto (fun n => ws n 0) atTop (𝓝 W₁))
    (hw₂ : Tendsto (fun n => ws n 1) atTop (𝓝 W₂)) (hw₃ : Tendsto (fun n => ws n 2) atTop (𝓝 W₃))
    (hrel : ∀ q ∈ vRel W₁ W₂ W₃, ∀ n, ∑ j, ((q j : ℚ) : ℝ) * nuVec N (ℓs n) (ws n) j = 0)
    (hgen : ∀ p : MvPolynomial (Fin 4) ℚ, p ≠ 0 →
      ∀ᶠ n in atTop, MvPolynomial.aeval (germPt (ℓs n) (ws n)) p ≠ 0) :
    Nonempty (OrderedGenericTowerGerm ℝ* Λ W₁ W₂ W₃ N) := by
  set νs : Fin 4 → ℕ → ℝ := fun j n => nuVec N (ℓs n) (ws n) j with hνs
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hl : ∀ {W : ℝ} {g : ℕ → ℝ}, 0 < W → Tendsto g atTop (𝓝 W) →
      Tendsto (fun n => Real.log (g n)) atTop (𝓝 (Real.log W)) :=
    fun hW hg => (Real.continuousAt_log hW.ne').tendsto.comp hg
  have hν : ∀ j, Tendsto (νs j) atTop (𝓝 0) := by
    intro j
    fin_cases j
    · have := (hl hW₁ hw₁).sub hℓ
      rw [h₁, sub_self] at this
      simpa [hνs, nuVec] using this
    · have := (hl hW₂ hw₂).sub (hw₁.mul hℓ)
      rw [h₂, sub_self] at this
      simpa [hνs, nuVec] using this
    · have := (hl hW₃ hw₃).sub (hw₂.mul hℓ)
      rw [h₃, sub_self] at this
      simpa [hνs, nuVec] using this
    · have := (tendsto_const_nhds (x := Real.log N)).sub (hw₃.mul hℓ)
      rw [show Real.log N - W₃ * Λ = 0 by rw [hNΛ, sub_self]] at this
      simpa [hνs, nuVec] using this
  have hνq : ∀ q : Fin 4 → ℚ, Tendsto (fun n => ∑ j, ((q j : ℚ) : ℝ) * νs j n) atTop (𝓝 0) := by
    intro q
    have := tendsto_finsetSum (Finset.univ : Finset (Fin 4))
      (fun j _ => (hν j).const_mul ((q j : ℚ) : ℝ))
    simpa using this
  set ν := nuLin νs with hν_def
  have ν_fin : ∀ q, ν q ∈ FinSubring ℝ* := fun q => ofSeq_mem_fin_of_tendsto (hνq q)
  have hstd : ∀ {f : ℕ → ℝ} {L : ℝ} (hf : Tendsto f atTop (𝓝 L)),
      standardPart ℝ* ⟨ofSeq f, ofSeq_mem_fin_of_tendsto hf⟩ = L :=
    fun hf => standardPart_ofSeq _ (tendsto_hyper_of_tendsto hf)
  have hexplog : ∀ {g : ℕ → ℝ}, (∀ n, 0 < g n) →
      expS (ofSeq (fun n => Real.log (g n))) = ofSeq g := by
    intro g hg
    rw [expS_ofSeq]; congr 1; funext n; exact Real.exp_log (hg n)
  refine ⟨{
    expS := expS
    expS_add := expS_add
    expS_zero := expS_zero
    expS_taylor := expS_taylor
    expS_fin := expS_fin
    expS_st := expS_st
    ℓ := ofSeq ℓs
    w₁ := ofSeq (fun n => ws n 0)
    w₂ := ofSeq (fun n => ws n 1)
    w₃ := ofSeq (fun n => ws n 2)
    ℓ_fin := ofSeq_mem_fin_of_tendsto hℓ
    w₁_fin := ofSeq_mem_fin_of_tendsto hw₁
    w₂_fin := ofSeq_mem_fin_of_tendsto hw₂
    w₃_fin := ofSeq_mem_fin_of_tendsto hw₃
    st_ℓ := hstd hℓ
    st_w₁ := hstd hw₁
    st_w₂ := hstd hw₂
    st_w₃ := hstd hw₃
    ν := ν
    ν_fin := ν_fin
    ν_infinitesimal := fun q => hstd (hνq q)
    ν_vRel := fun q hq => by
      rw [hν_def, nuLin_apply, ofSeq_eq_zero_iff]
      exact Eventually.of_forall (fun n => hrel q hq n)
    val₀ := by
      rw [hν_def, nuLin_single, ← ofSeq_add']
      convert hexplog (g := fun n => ws n 0) (fun n => hpos n 0) using 3
      funext n; simp [hνs, nuVec]
    val₁ := by
      rw [hν_def, nuLin_single, ← ofSeq_mul', ← ofSeq_add']
      convert hexplog (g := fun n => ws n 1) (fun n => hpos n 1) using 3
      funext n; simp [hνs, nuVec]
    val₂ := by
      rw [hν_def, nuLin_single, ← ofSeq_mul', ← ofSeq_add']
      convert hexplog (g := fun n => ws n 2) (fun n => hpos n 2) using 3
      funext n; simp [hνs, nuVec]
    val₃ := by
      rw [hν_def, nuLin_single, ← ofSeq_mul', ← ofSeq_add', natCast_eq_ofSeq]
      convert hexplog (g := fun _ => (N : ℝ)) (fun _ => hN0) using 3
      funext n; simp [hνs, nuVec]
    algIndep := by
      rw [algebraicIndependent_iff]
      intro p hp
      by_contra hp0
      have hx : germX (ofSeq ℓs) (ofSeq (fun n => ws n 0)) (ofSeq (fun n => ws n 1))
          (ofSeq (fun n => ws n 2)) =
          fun i => ofSeq ((![ℓs, fun n => ws n 0, fun n => ws n 1,
            fun n => ws n 2 * ℓs n] : Fin 4 → ℕ → ℝ) i) := by
        funext i; fin_cases i <;> rfl
      rw [hx, aeval_germ, ofSeq_eq_zero_iff] at hp
      have hg := (hgen p hp0).filter_mono Nat.hyperfilter_le_atTop
      obtain ⟨n, h1, h2⟩ := (hp.and hg).exists
      apply h2
      have hpt : germPt (ℓs n) (ws n) = fun i => (![ℓs, fun n => ws n 0, fun n => ws n 1,
          fun n => ws n 2 * ℓs n] : Fin 4 → ℕ → ℝ) i n := by
        funext i; fin_cases i <;> rfl
      rw [hpt]; exact h1 }⟩

end SH2

/-! ## Section 6: the transform `X₃ ↦ X₃X₀`, genericity near a centre, the diagonal sequence -/

section SA4

open Filter Topology Polynomial PiTower.OrderedTheoremBLemma51AndClaim1

/-- `P ↦ P(X₀, X₁, X₂, X₃ X₀)`. -/
noncomputable def mulTrans (P : MvPolynomial (Fin 4) ℚ) : MvPolynomial (Fin 4) ℚ :=
  MvPolynomial.aeval (![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2,
    MvPolynomial.X 3 * MvPolynomial.X 0] : Fin 4 → MvPolynomial (Fin 4) ℚ) P

theorem aeval_mulTrans (v : Fin 4 → ℝ) (P : MvPolynomial (Fin 4) ℚ) :
    MvPolynomial.aeval v (mulTrans P) = MvPolynomial.aeval ![v 0, v 1, v 2, v 3 * v 0] P := by
  rw [mulTrans, MvPolynomial.comp_aeval_apply]
  congr 2
  funext i; fin_cases i <;> simp

theorem aeval_mulTrans_cons (ℓ : ℝ) (w : Fin 3 → ℝ) (P : MvPolynomial (Fin 4) ℚ) :
    MvPolynomial.aeval (Fin.cons ℓ w : Fin 4 → ℝ) (mulTrans P) =
      MvPolynomial.aeval (germPt ℓ w) P := by
  rw [aeval_mulTrans]
  rfl

theorem eq_zero_of_mulTrans_eq_zero {P : MvPolynomial (Fin 4) ℚ} (h : mulTrans P = 0) : P = 0 := by
  refine mv_eq_zero_of_vanish P (Fin.cons ({0}ᶜ : Set ℝ) (fun _ => Set.univ)) ?_ ?_
  · intro m
    refine Fin.cases ?_ (fun k => ?_) m
    · simpa using (Set.finite_singleton (0 : ℝ)).infinite_compl
    · simpa using Set.infinite_univ
  · intro v hv
    have hv0 : v 0 ≠ 0 := by simpa using hv 0
    have := aeval_mulTrans ![v 0, v 1, v 2, v 3 / v 0] P
    rw [h, map_zero] at this
    have hpt : (![![v 0, v 1, v 2, v 3 / v 0] 0, ![v 0, v 1, v 2, v 3 / v 0] 1,
        ![v 0, v 1, v 2, v 3 / v 0] 2,
        ![v 0, v 1, v 2, v 3 / v 0] 3 * ![v 0, v 1, v 2, v 3 / v 0] 0] : Fin 4 → ℝ) = v := by
      funext i; fin_cases i <;> simp [div_mul_cancel₀ _ hv0]
    rw [hpt] at this
    exact this.symm

theorem continuousAt_Lq (qr : Fin 4 → ℝ) (w₀ : Fin 3 → ℝ) : ContinuousAt (Lq qr) w₀ := by
  unfold Lq; fun_prop

theorem continuousAt_ellq (qr : Fin 4 → ℝ) (lN : ℝ) {w₀ : Fin 3 → ℝ} (hw₀ : ∀ i, 0 < w₀ i)
    (hL : Lq qr w₀ ≠ 0) : ContinuousAt (ellq qr lN) w₀ := by
  have hlog : ∀ i : Fin 3, ContinuousAt (fun w : Fin 3 → ℝ => Real.log (w i)) w₀ :=
    fun i => ContinuousAt.comp (g := Real.log) (f := fun w : Fin 3 → ℝ => w i)
      (Real.continuousAt_log (hw₀ i).ne') (continuous_apply i).continuousAt
  have hF : ContinuousAt (Fq qr lN) w₀ := by
    unfold Fq
    exact ((((hlog 0).const_mul _).add ((hlog 1).const_mul _)).add
      ((hlog 2).const_mul _)).add continuousAt_const
  exact hF.div (continuousAt_Lq qr w₀) hL

/-- **Genericity near a centre.** Around any centre `w₀ ∈ (0,∞)³` with `L(w₀) ≠ 0`, every
neighbourhood contains a point avoiding a given nonzero polynomial. -/
theorem exists_generic_near (qr : Fin 4 → ℝ) (lN : ℝ) (i₀ : Fin 3)
    (hq : qr (Fin.castSucc i₀) ≠ 0) {w₀ : Fin 3 → ℝ} (hw₀ : ∀ i, 0 < w₀ i)
    (hL₀ : Lq qr w₀ ≠ 0) {P : MvPolynomial (Fin 4) ℚ} (hP : P ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∃ w : Fin 3 → ℝ, (∀ i, 0 < w i) ∧ Lq qr w ≠ 0 ∧ (∀ i, |w i - w₀ i| < η) ∧
      |ellq qr lN w - ellq qr lN w₀| < η ∧
      MvPolynomial.aeval (germPt (ellq qr lN w) w) P ≠ 0 := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuousAt_iff.mp (continuousAt_ellq qr lN hw₀ hL₀) η hη
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.continuousAt_iff.mp (continuousAt_Lq qr w₀) (|Lq qr w₀|)
    (abs_pos.mpr hL₀)
  obtain ⟨m, hm, hmw⟩ : ∃ m : ℝ, 0 < m ∧ ∀ i, m ≤ w₀ i := by
    refine ⟨Finset.univ.inf' Finset.univ_nonempty w₀, ?_, fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
    rw [Finset.lt_inf'_iff]; exact fun i _ => hw₀ i
  set r : ℝ := min (min δ₁ δ₂) (min η m) / 2 with hr
  have hr0 : 0 < r := by rw [hr]; positivity
  have hrδ₁ : r < δ₁ := by rw [hr]; linarith [min_le_left (min δ₁ δ₂) (min η m), min_le_left δ₁ δ₂]
  have hrδ₂ : r < δ₂ := by rw [hr]; linarith [min_le_left (min δ₁ δ₂) (min η m), min_le_right δ₁ δ₂]
  have hrη : r < η := by rw [hr]; linarith [min_le_right (min δ₁ δ₂) (min η m), min_le_left η m]
  have hrm : r < m := by rw [hr]; linarith [min_le_right (min δ₁ δ₂) (min η m), min_le_right η m]
  have hdist : ∀ w : Fin 3 → ℝ, (∀ i, w i ∈ Set.Ioo (w₀ i - r) (w₀ i + r)) → ∀ δ, r < δ →
      dist w w₀ < δ := by
    intro w hw δ hδ
    rw [dist_pi_lt_iff (hr0.trans hδ)]
    intro i
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [(hw i).1, (hw i).2]
  have hLbox : ∀ w : Fin 3 → ℝ, (∀ i, w i ∈ Set.Ioo (w₀ i - r) (w₀ i + r)) → Lq qr w ≠ 0 := by
    intro w hw h0
    have := h₂ (hdist w hw δ₂ hrδ₂)
    rw [Real.dist_eq, h0, zero_sub, abs_neg] at this
    exact lt_irrefl _ this
  by_contra hcon
  push Not at hcon
  apply hP
  apply eq_zero_of_mulTrans_eq_zero
  refine eq_zero_of_vanish_on_box qr lN i₀ hq (fun i => w₀ i - r) (fun i => w₀ i + r)
    (fun i => by linarith [hmw i]) (fun i => by linarith) hLbox _ (fun w hw => ?_)
  rw [aeval_mulTrans_cons]
  refine hcon w (fun i => by linarith [hmw i, (hw i).1]) (hLbox w hw) (fun i => ?_) ?_
  · rw [abs_lt]; constructor <;> linarith [(hw i).1, (hw i).2]
  · have := h₁ (hdist w hw δ₁ hrδ₁)
    rwa [Real.dist_eq] at this

theorem tendsto_of_abs_lt_inv {f : ℕ → ℝ} {A : ℝ} (h : ∀ n, |f n - A| < 1 / ((n : ℝ) + 1)) :
    Tendsto f atTop (𝓝 A) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  rw [Real.dist_eq]; exact (h n).le

/-- **Diagonal sequence.** From centres approaching `(Λ, W)` inside `L ≠ 0`, build a sequence of
points converging to `(Λ, W)` that eventually avoids every nonzero rational polynomial. -/
theorem exists_generic_sequence (qr : Fin 4 → ℝ) (lN Λ : ℝ) (Wv : Fin 3 → ℝ) (i₀ : Fin 3)
    (hq : qr (Fin.castSucc i₀) ≠ 0)
    (hcentre : ∀ η > 0, ∃ w₀ : Fin 3 → ℝ, (∀ i, 0 < w₀ i) ∧ Lq qr w₀ ≠ 0 ∧
      (∀ i, |w₀ i - Wv i| < η) ∧ |ellq qr lN w₀ - Λ| < η) :
    ∃ ws : ℕ → Fin 3 → ℝ, (∀ n i, 0 < ws n i) ∧ (∀ n, Lq qr (ws n) ≠ 0) ∧
      (∀ i, Tendsto (fun n => ws n i) atTop (𝓝 (Wv i))) ∧
      Tendsto (fun n => ellq qr lN (ws n)) atTop (𝓝 Λ) ∧
      ∀ P : MvPolynomial (Fin 4) ℚ, P ≠ 0 →
        ∀ᶠ n in atTop, MvPolynomial.aeval (germPt (ellq qr lN (ws n)) (ws n)) P ≠ 0 := by
  obtain ⟨e, he⟩ := exists_surjective_nat (MvPolynomial (Fin 4) ℚ)
  set Q : ℕ → MvPolynomial (Fin 4) ℚ := fun n =>
    ∏ k ∈ Finset.range (n + 1), (if e k = 0 then 1 else e k) with hQ
  have hQ0 : ∀ n, Q n ≠ 0 := by
    intro n
    rw [hQ, Finset.prod_ne_zero_iff]
    intro k _
    by_cases hk : e k = 0
    · simp [hk]
    · simp [hk]
  have hη : ∀ n : ℕ, (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := fun n => by positivity
  have hpt : ∀ n : ℕ, ∃ w : Fin 3 → ℝ, (∀ i, 0 < w i) ∧ Lq qr w ≠ 0 ∧
      (∀ i, |w i - Wv i| < 1 / ((n : ℝ) + 1)) ∧ |ellq qr lN w - Λ| < 1 / ((n : ℝ) + 1) ∧
      MvPolynomial.aeval (germPt (ellq qr lN w) w) (Q n) ≠ 0 := by
    intro n
    obtain ⟨w₀, hw₀, hL₀, hW₀, hΛ₀⟩ := hcentre _ (hη n)
    obtain ⟨w, hw, hL, hww, hℓw, hgen⟩ := exists_generic_near qr lN i₀ hq hw₀ hL₀ (hQ0 n) (hη n)
    have hsplit : 1 / (2 * ((n : ℝ) + 1)) + 1 / (2 * ((n : ℝ) + 1)) = 1 / ((n : ℝ) + 1) := by
      field_simp; ring
    refine ⟨w, hw, hL, fun i => ?_, ?_, hgen⟩
    · calc |w i - Wv i| ≤ |w i - w₀ i| + |w₀ i - Wv i| := by
            have := abs_add_le (w i - w₀ i) (w₀ i - Wv i); simpa using this
        _ < 1 / (2 * ((n : ℝ) + 1)) + 1 / (2 * ((n : ℝ) + 1)) := add_lt_add (hww i) (hW₀ i)
        _ = _ := hsplit
    · calc |ellq qr lN w - Λ| ≤ |ellq qr lN w - ellq qr lN w₀| + |ellq qr lN w₀ - Λ| := by
            have := abs_add_le (ellq qr lN w - ellq qr lN w₀) (ellq qr lN w₀ - Λ)
            simpa using this
        _ < 1 / (2 * ((n : ℝ) + 1)) + 1 / (2 * ((n : ℝ) + 1)) := add_lt_add hℓw hΛ₀
        _ = _ := hsplit
  choose ws hpos hL hW hΛ hgen using hpt
  refine ⟨ws, hpos, hL, fun i => tendsto_of_abs_lt_inv (fun n => hW n i),
    tendsto_of_abs_lt_inv hΛ, fun P hP => ?_⟩
  obtain ⟨k, rfl⟩ := he P
  rw [eventually_atTop]
  refine ⟨k, fun n hn => ?_⟩
  have := hgen n
  rw [hQ, map_prod, Finset.prod_ne_zero_iff] at this
  have hk := this k (Finset.mem_range.mpr (by omega))
  simpa [hP] using hk

end SA4

/-! ## Section 7: the second-order expansion of `G = F - ΛL` along `W + tδ + t²γ` -/

section SA5

open Filter Topology Polynomial PiTower.OrderedTheoremBLemma51AndClaim1

/-- `(log(1 + u) - u)/t² → -A²/2` along `u = tA + t²B`. -/
theorem tendsto_log_second_order (A B : ℝ) :
    Tendsto (fun t : ℝ => (Real.log (1 + (t * A + t ^ 2 * B)) - (t * A + t ^ 2 * B)) / t ^ 2)
      (𝓝[≠] 0) (𝓝 (-(A ^ 2) / 2)) := by
  set u : ℝ → ℝ := fun t => t * A + t ^ 2 * B with hu
  have hu0 : Tendsto u (𝓝 0) (𝓝 0) := by
    have : Continuous u := by rw [hu]; fun_prop
    simpa [hu] using this.tendsto 0
  have hmain : Tendsto (fun t : ℝ => -((A + t * B) ^ 2) / 2) (𝓝[≠] 0) (𝓝 (-(A ^ 2) / 2)) := by
    have : Continuous (fun t : ℝ => -((A + t * B) ^ 2) / 2) := by fun_prop
    have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa using this
  have hbound : Tendsto (fun t : ℝ => 2 * |t| * |A + t * B| ^ 3) (𝓝[≠] 0) (𝓝 0) := by
    have : Continuous (fun t : ℝ => 2 * |t| * |A + t * B| ^ 3) := by fun_prop
    have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa using this
  have hsmall : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |u t| < 1 / 2 := by
    have := (hu0.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))).eventually
      (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0:ℝ) < 1 / 2))
    filter_upwards [this] with t ht
    simpa [Metric.mem_ball, Real.dist_eq] using ht
  have hdiff : Tendsto (fun t : ℝ => (Real.log (1 + u t) - u t) / t ^ 2 - (-((A + t * B) ^ 2) / 2))
      (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [hsmall, self_mem_nhdsWithin] with t ht ht0
    have ht0' : t ≠ 0 := ht0
    have key : |Real.log (1 + u t) - u t + u t ^ 2 / 2| ≤ |u t| ^ 3 / (1 - |u t|) := by
      have key := Real.abs_log_sub_add_sum_range_le (x := -u t) (by rw [abs_neg]; linarith) 2
      norm_num [Finset.sum_range_succ] at key
      convert key using 2; ring
    have hut : u t = t * (A + t * B) := by rw [hu]; ring
    have hpos : 0 < 1 - |u t| := by linarith
    have hle : |u t| ^ 3 / (1 - |u t|) ≤ 2 * |u t| ^ 3 := by
      rw [div_le_iff₀ hpos]
      have : 0 ≤ |u t| ^ 3 := by positivity
      nlinarith
    have heq : (Real.log (1 + u t) - u t) / t ^ 2 - (-((A + t * B) ^ 2) / 2) =
        (Real.log (1 + u t) - u t + u t ^ 2 / 2) / t ^ 2 := by
      rw [hut]; field_simp; ring
    rw [Real.norm_eq_abs, heq, abs_div, abs_of_pos (by positivity : (0:ℝ) < t ^ 2)]
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ |u t| ^ 3 / (1 - |u t|) := key
      _ ≤ 2 * |u t| ^ 3 := hle
      _ = 2 * |t| * |A + t * B| ^ 3 * t ^ 2 := by
          rw [hut, abs_mul, mul_pow, ← sq_abs t]; ring
  have := hdiff.add hmain
  simp only [sub_add_cancel, zero_add] at this
  exact this

/-- The curve `t ↦ W + tδ + t²γ`. -/
def curve (Wv δ γ : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ := fun i => Wv i + t * δ i + t ^ 2 * γ i

/-- The three-term dot product. -/
def dot3 (a b : Fin 3 → ℝ) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

/-- The linear part `dL = (q₁, q₂, q₃)` of `L`. -/
def dLv (qr : Fin 4 → ℝ) : Fin 3 → ℝ := ![qr 1, qr 2, qr 3]

/-- The Jacobian row `J = jac Λ W q` as a vector. -/
noncomputable def Jv (Λ : ℝ) (Wv : Fin 3 → ℝ) (qr : Fin 4 → ℝ) : Fin 3 → ℝ :=
  fun i => jac Λ (Wv 0) (Wv 1) (Wv 2) qr i

theorem Lq_curve (qr : Fin 4 → ℝ) (Wv δ γ : Fin 3 → ℝ) (t : ℝ) :
    Lq qr (curve Wv δ γ t) = Lq qr Wv + t * dot3 (dLv qr) δ + t ^ 2 * dot3 (dLv qr) γ := by
  simp only [Lq, curve, dot3, dLv]
  simp
  ring

/-- **Second-order expansion of `G = F - ΛL` along the curve.** -/
theorem tendsto_G_curve (qr : Fin 4 → ℝ) {Λ lN : ℝ} {Wv : Fin 3 → ℝ} (hW : ∀ i, 0 < Wv i)
    (hbase : Fq qr lN Wv = Λ * Lq qr Wv) (δ γ : Fin 3 → ℝ) :
    Tendsto (fun t => (Fq qr lN (curve Wv δ γ t) - Λ * Lq qr (curve Wv δ γ t) -
        t * dot3 (Jv Λ Wv qr) δ - t ^ 2 * dot3 (Jv Λ Wv qr) γ) / t ^ 2) (𝓝[≠] 0)
      (𝓝 (qr 0 * (-(δ 0 / Wv 0) ^ 2 / 2) + qr 1 * (-(δ 1 / Wv 1) ^ 2 / 2) +
        qr 2 * (-(δ 2 / Wv 2) ^ 2 / 2))) := by
  have hi := fun i => tendsto_log_second_order (δ i / Wv i) (γ i / Wv i)
  have hsum := (((hi 0).const_mul (qr 0)).add ((hi 1).const_mul (qr 1))).add
    ((hi 2).const_mul (qr 2))
  refine hsum.congr' ?_
  -- eventually `1 + u_i > 0`
  have hu : ∀ i, ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < 1 + (t * (δ i / Wv i) + t ^ 2 * (γ i / Wv i)) := by
    intro i
    have hc : Continuous (fun t : ℝ => 1 + (t * (δ i / Wv i) + t ^ 2 * (γ i / Wv i))) := by
      fun_prop
    have := ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))).eventually
      (lt_mem_nhds (show (0 : ℝ) < 1 + (0 * (δ i / Wv i) + 0 ^ 2 * (γ i / Wv i)) by simp))
    exact this
  filter_upwards [hu 0, hu 1, hu 2, self_mem_nhdsWithin] with t hu0 hu1 hu2 ht
  have ht0 : t ≠ 0 := ht
  have hlog : ∀ i, 0 < 1 + (t * (δ i / Wv i) + t ^ 2 * (γ i / Wv i)) →
      Real.log (curve Wv δ γ t i) =
        Real.log (Wv i) + Real.log (1 + (t * (δ i / Wv i) + t ^ 2 * (γ i / Wv i))) := by
    intro i hpos
    rw [← Real.log_mul (hW i).ne' hpos.ne']
    congr 1
    have := (hW i).ne'
    simp only [curve]; field_simp; ring
  have hj0 : jac Λ (Wv 0) (Wv 1) (Wv 2) qr 0 = qr 0 / Wv 0 - Λ * qr 1 := rfl
  have hj1 : jac Λ (Wv 0) (Wv 1) (Wv 2) qr 1 = qr 1 / Wv 1 - Λ * qr 2 := rfl
  have hj2 : jac Λ (Wv 0) (Wv 1) (Wv 2) qr 2 = qr 2 / Wv 2 - Λ * qr 3 := rfl
  have hl : qr 3 * lN = Λ * (qr 0 + qr 1 * Wv 0 + qr 2 * Wv 1 + qr 3 * Wv 2) -
      (qr 0 * Real.log (Wv 0) + qr 1 * Real.log (Wv 1) + qr 2 * Real.log (Wv 2)) := by
    simp only [Fq, Lq] at hbase; linarith
  simp only [Fq, Lq, Jv, dot3, hj0, hj1, hj2]
  rw [hlog 0 hu0, hlog 1 hu1, hlog 2 hu2, hl]
  simp only [curve]
  generalize Real.log (Wv 0) = a0
  generalize Real.log (Wv 1) = a1
  generalize Real.log (Wv 2) = a2
  generalize Real.log (1 + (t * (δ 0 / Wv 0) + t ^ 2 * (γ 0 / Wv 0))) = l0
  generalize Real.log (1 + (t * (δ 1 / Wv 1) + t ^ 2 * (γ 1 / Wv 1))) = l1
  generalize Real.log (1 + (t * (δ 2 / Wv 2) + t ^ 2 * (γ 2 / Wv 2))) = l2
  have hW0 := (hW 0).ne'; have hW1 := (hW 1).ne'; have hW2 := (hW 2).ne'
  field_simp
  ring

end SA5

/-! ## Section 8: centres at the blow-up locus `L(W) = 0` (Subcases B1 and B2) -/

section SA6

open Filter Topology Polynomial PiTower.OrderedTheoremBLemma51AndClaim1

/-- Centres from a curve along which `ℓ → Λ` and `L ≠ 0`. -/
theorem centres_of_curve (qr : Fin 4 → ℝ) {Λ lN : ℝ} {Wv : Fin 3 → ℝ} (hW : ∀ i, 0 < Wv i)
    (δ γ : Fin 3 → ℝ)
    (hlim : Tendsto (fun t => ellq qr lN (curve Wv δ γ t)) (𝓝[>] 0) (𝓝 Λ))
    (hL : ∀ᶠ t in 𝓝[>] (0 : ℝ), Lq qr (curve Wv δ γ t) ≠ 0) :
    ∀ η > 0, ∃ w₀ : Fin 3 → ℝ, (∀ i, 0 < w₀ i) ∧ Lq qr w₀ ≠ 0 ∧
      (∀ i, |w₀ i - Wv i| < η) ∧ |ellq qr lN w₀ - Λ| < η := by
  intro η hη
  have hc : ∀ i, Tendsto (fun t => curve Wv δ γ t i) (𝓝[>] 0) (𝓝 (Wv i)) := by
    intro i
    have : Continuous (fun t : ℝ => curve Wv δ γ t i) := by unfold curve; fun_prop
    have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa [curve] using this
  have hci : ∀ i, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 < curve Wv δ γ t i ∧ |curve Wv δ γ t i - Wv i| < η := by
    intro i
    have hb := (hc i).eventually (Metric.ball_mem_nhds (Wv i) (lt_min hη (hW i)))
    filter_upwards [hb] with t ht
    rw [Real.dist_eq] at ht
    have h1 := lt_of_lt_of_le ht (min_le_left _ _)
    have h2 := lt_of_lt_of_le ht (min_le_right _ _)
    refine ⟨?_, h1⟩
    have := (abs_lt.mp h2).1; linarith
  have hℓ := hlim.eventually (Metric.ball_mem_nhds Λ hη)
  obtain ⟨t, h0, h1, h2, hLt, hℓt⟩ := ((hci 0).and ((hci 1).and ((hci 2).and (hL.and hℓ)))).exists
  refine ⟨curve Wv δ γ t, fun i => ?_, hLt, fun i => ?_, ?_⟩
  · fin_cases i
    exacts [h0.1, h1.1, h2.1]
  · fin_cases i
    exacts [h0.2, h1.2, h2.2]
  · rw [Real.dist_eq] at hℓt; exact hℓt

/-- `ℓ - Λ = G / L` where `G = F - ΛL`. -/
theorem ellq_sub (qr : Fin 4 → ℝ) (lN Λ : ℝ) {w : Fin 3 → ℝ} (hL : Lq qr w ≠ 0) :
    ellq qr lN w - Λ = (Fq qr lN w - Λ * Lq qr w) / Lq qr w := by
  rw [ellq]; field_simp

/-- **Subcase B1 (a first-order line).** If `J · δ = 0` and `dL · δ ≠ 0`, then along `W + tδ`,
`ℓ → Λ`. -/
theorem centres_B1 (qr : Fin 4 → ℝ) {Λ lN : ℝ} {Wv : Fin 3 → ℝ} (hW : ∀ i, 0 < Wv i)
    (hbase : Fq qr lN Wv = Λ * Lq qr Wv) (hpair : Lq qr Wv = 0)
    (δ : Fin 3 → ℝ) (hJδ : dot3 (Jv Λ Wv qr) δ = 0) (hLδ : dot3 (dLv qr) δ ≠ 0) :
    ∀ η > 0, ∃ w₀ : Fin 3 → ℝ, (∀ i, 0 < w₀ i) ∧ Lq qr w₀ ≠ 0 ∧
      (∀ i, |w₀ i - Wv i| < η) ∧ |ellq qr lN w₀ - Λ| < η := by
  have hLc : ∀ t, Lq qr (curve Wv δ 0 t) = t * dot3 (dLv qr) δ := by
    intro t; rw [Lq_curve, hpair]; simp [dot3]
  refine centres_of_curve qr hW δ 0 ?_ ?_
  · have hG := (tendsto_G_curve qr hW hbase δ 0).mono_left
      (nhdsWithin_mono _ (fun t (ht : t ∈ Set.Ioi (0:ℝ)) => (ne_of_gt ht : t ≠ 0)))
    have ht : Tendsto (fun t : ℝ => t / dot3 (dLv qr) δ) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous (fun t : ℝ => t / dot3 (dLv qr) δ) := by fun_prop
      have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using this
    have := (hG.mul ht).const_add Λ
    rw [mul_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (htpos : 0 < t)
    have hLt : Lq qr (curve Wv δ 0 t) ≠ 0 := by rw [hLc]; exact mul_ne_zero htpos.ne' hLδ
    rw [eq_comm, ← sub_eq_iff_eq_add', ellq_sub qr lN Λ hLt, hLc, hJδ]
    have : dot3 (Jv Λ Wv qr) 0 = 0 := by simp [dot3]
    rw [this]
    field_simp
    ring
  · filter_upwards [self_mem_nhdsWithin] with t (htpos : 0 < t)
    rw [hLc]; exact mul_ne_zero htpos.ne' hLδ

/-- **Subcase B2 (a parabola).** If `dL · δ = 0 = J · δ`, `dL · γ = κ ≠ 0` and the second-order
coefficient cancels (`K + J · γ = 0`), then along `W + tδ + t²γ`, `ℓ → Λ`. -/
theorem centres_B2 (qr : Fin 4 → ℝ) {Λ lN : ℝ} {Wv : Fin 3 → ℝ} (hW : ∀ i, 0 < Wv i)
    (hbase : Fq qr lN Wv = Λ * Lq qr Wv) (hpair : Lq qr Wv = 0)
    (δ γ : Fin 3 → ℝ) (hLδ : dot3 (dLv qr) δ = 0) (hJδ : dot3 (Jv Λ Wv qr) δ = 0)
    (hLγ : dot3 (dLv qr) γ ≠ 0)
    (hK : qr 0 * (-(δ 0 / Wv 0) ^ 2 / 2) + qr 1 * (-(δ 1 / Wv 1) ^ 2 / 2) +
        qr 2 * (-(δ 2 / Wv 2) ^ 2 / 2) + dot3 (Jv Λ Wv qr) γ = 0) :
    ∀ η > 0, ∃ w₀ : Fin 3 → ℝ, (∀ i, 0 < w₀ i) ∧ Lq qr w₀ ≠ 0 ∧
      (∀ i, |w₀ i - Wv i| < η) ∧ |ellq qr lN w₀ - Λ| < η := by
  have hLc : ∀ t, Lq qr (curve Wv δ γ t) = t ^ 2 * dot3 (dLv qr) γ := by
    intro t; rw [Lq_curve, hpair, hLδ]; ring
  refine centres_of_curve qr hW δ γ ?_ ?_
  · have hG := (tendsto_G_curve qr hW hbase δ γ).mono_left
      (nhdsWithin_mono _ (fun t (ht : t ∈ Set.Ioi (0:ℝ)) => (ne_of_gt ht : t ≠ 0)))
    have := ((hG.add_const (dot3 (Jv Λ Wv qr) γ)).div_const (dot3 (dLv qr) γ)).const_add Λ
    rw [hK, zero_div, add_zero] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (htpos : 0 < t)
    have hLt : Lq qr (curve Wv δ γ t) ≠ 0 := by
      rw [hLc]; exact mul_ne_zero (pow_ne_zero _ htpos.ne') hLγ
    rw [eq_comm, ← sub_eq_iff_eq_add', ellq_sub qr lN Λ hLt, hLc, hJδ]
    have ht0 : t ≠ 0 := htpos.ne'
    field_simp
    ring
  · filter_upwards [self_mem_nhdsWithin] with t (htpos : 0 < t)
    rw [hLc]; exact mul_ne_zero (pow_ne_zero _ htpos.ne') hLγ

/-- **Centres at the blow-up locus.** If `q ≠ 0` lies on the relation hyperplane (`L(W) = 0`) of a
real tower with `W₂ > 1` and its Jacobian row is nonzero, then points of `{L ≠ 0}` with
`ℓ(w) = F(w)/L(w)` approach `(Λ, W)`. -/
theorem centres_of_rel (qr : Fin 4 → ℝ) {Λ lN : ℝ} {Wv : Fin 3 → ℝ} (hW : ∀ i, 0 < Wv i)
    (hW1 : 1 < Wv 1)
    (hbase : Fq qr lN Wv = Λ * Lq qr Wv) (hpair : Lq qr Wv = 0)
    (hqne : qr ≠ 0) (hJne : Jv Λ Wv qr ≠ 0) :
    ∀ η > 0, ∃ w₀ : Fin 3 → ℝ, (∀ i, 0 < w₀ i) ∧ Lq qr w₀ ≠ 0 ∧
      (∀ i, |w₀ i - Wv i| < η) ∧ |ellq qr lN w₀ - Λ| < η := by
  set J := Jv Λ Wv qr with hJdef
  set D := dLv qr with hDdef
  have hD0 : D 0 = qr 1 := rfl
  have hD1 : D 1 = qr 2 := rfl
  have hD2 : D 2 = qr 3 := rfl
  have hJ0 : J 0 = qr 0 / Wv 0 - Λ * qr 1 := rfl
  have hJ1 : J 1 = qr 1 / Wv 1 - Λ * qr 2 := rfl
  have hJ2 : J 2 = qr 2 / Wv 2 - Λ * qr 3 := rfl
  have hpair' : qr 0 + qr 1 * Wv 0 + qr 2 * Wv 1 + qr 3 * Wv 2 = 0 := hpair
  have hW0' := (hW 0).ne'; have hW1' := (hW 1).ne'; have hW2' := (hW 2).ne'
  -- `D ≠ 0`
  have hDne : D ≠ 0 := by
    intro hD
    apply hqne
    have e1 : qr 1 = 0 := by rw [← hD0, hD]; rfl
    have e2 : qr 2 = 0 := by rw [← hD1, hD]; rfl
    have e3 : qr 3 = 0 := by rw [← hD2, hD]; rfl
    have e0 : qr 0 = 0 := by rw [e1, e2, e3] at hpair'; linarith
    funext i; fin_cases i <;> simp [e0, e1, e2, e3]
  by_cases hB2 : ∃ c : ℝ, ∀ i, J i = c * D i
  · obtain ⟨c, hc⟩ := hB2
    have hc0 : c ≠ 0 := by
      rintro rfl; apply hJne; funext i; simpa using hc i
    set m := Λ + c with hm
    have hq0 : qr 0 = m * Wv 0 * qr 1 := by
      have := hc 0; rw [hJ0, hD0] at this; field_simp at this; rw [hm]; linarith
    have hq1 : qr 1 = m * Wv 1 * qr 2 := by
      have := hc 1; rw [hJ1, hD1] at this; field_simp at this; rw [hm]; linarith
    have hq2 : qr 2 = m * Wv 2 * qr 3 := by
      have := hc 2; rw [hJ2, hD2] at this; field_simp at this; rw [hm]; linarith
    have hq3 : qr 3 ≠ 0 := by
      intro h3
      apply hqne
      have e2 : qr 2 = 0 := by rw [hq2, h3, mul_zero]
      have e1 : qr 1 = 0 := by rw [hq1, e2, mul_zero]
      have e0 : qr 0 = 0 := by rw [hq0, e1, mul_zero]
      funext i; fin_cases i <;> simp [e0, e1, e2, h3]
    have hcubic : qr 3 * Wv 2 * (m ^ 3 * Wv 0 * Wv 1 + m ^ 2 * Wv 0 * Wv 1 + m * Wv 1 + 1) = 0 := by
      rw [← hpair']; rw [hq0, hq1, hq2]; ring
    have hcub : m ^ 3 * Wv 0 * Wv 1 + m ^ 2 * Wv 0 * Wv 1 + m * Wv 1 + 1 = 0 :=
      (mul_eq_zero.mp hcubic).resolve_left (mul_ne_zero hq3 hW2')
    have hm0 : m ≠ 0 := by
      intro h; rw [h] at hcub; norm_num at hcub
    have hmW : 1 + m * Wv 1 ≠ 0 := by
      intro h
      have hm1 : m ^ 2 * Wv 0 * Wv 1 * (m + 1) = 0 := by linear_combination hcub - h
      have : m + 1 = 0 := by
        rcases mul_eq_zero.mp hm1 with h' | h'
        · exfalso
          have : m ^ 2 * Wv 0 * Wv 1 ≠ 0 := by positivity
          exact this h'
        · exact h'
      have hm' : m = -1 := by linarith
      rw [hm'] at h; linarith
    have hq2' : qr 2 ≠ 0 := by rw [hq2]; exact mul_ne_zero (mul_ne_zero hm0 hW2') hq3
    set Q := (qr 1 * (qr 3 / Wv 1) ^ 2 + qr 2 * (qr 2 / Wv 2) ^ 2) / 2 with hQ
    have hQval : Q = qr 2 * qr 3 ^ 2 * m * (1 + m * Wv 1) / (2 * Wv 1) := by
      rw [hQ, hq1]
      have e : qr 2 / Wv 2 = m * qr 3 := by rw [hq2]; field_simp
      rw [e]; field_simp
    have hQ0 : Q ≠ 0 := by
      rw [hQval]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hq2' (pow_ne_zero _ hq3)) hm0) hmW)
        (mul_ne_zero two_ne_zero hW1')
    have hLδ : dot3 (dLv qr) ![0, qr 3, -qr 2] = 0 := by simp [dot3, dLv]; ring
    refine centres_B2 qr hW hbase hpair ![0, qr 3, -qr 2] ![0, 0, Q / c / qr 3]
      hLδ ?_ ?_ ?_
    · have e : dot3 J ![0, qr 3, -qr 2] = c * dot3 D ![0, qr 3, -qr 2] := by
        simp only [dot3, hc 0, hc 1, hc 2]; ring
      rw [e, hDdef, hLδ, mul_zero]
    · simp only [dot3, dLv]; simp
      field_simp
      exact ⟨hq3, ⟨hQ0, hc0⟩, hq3⟩
    · have e : dot3 J ![0, 0, Q / c / qr 3] = Q := by
        simp only [dot3, hc 0, hc 1, hc 2, hD2]
        simp
        field_simp
      rw [e, hQ]
      simp
      ring
  · push Not at hB2
    have hex : ∃ δ : Fin 3 → ℝ, dot3 J δ = 0 ∧ dot3 D δ ≠ 0 := by
      by_contra hno
      push Not at hno
      have ha := hno ![J 1, -J 0, 0] (by simp [dot3]; ring)
      have hb := hno ![J 2, 0, -J 0] (by simp [dot3]; ring)
      have hcc := hno ![0, J 2, -J 1] (by simp [dot3]; ring)
      simp [dot3] at ha hb hcc
      obtain ⟨k, hk⟩ : ∃ k, D k ≠ 0 := by
        by_contra h; push Not at h; exact hDne (funext h)
      obtain ⟨i, hi⟩ := hB2 (J k / D k)
      apply hi
      field_simp
      fin_cases k <;> fin_cases i <;> simp at hk ⊢ <;> linarith
    obtain ⟨δ, hJδ, hDδ⟩ := hex
    exact centres_B1 qr hW hbase hpair δ hJδ hDδ

end SA6

/-! ## Section 9: the engine and the unconditional existence of generic germs -/

section SE1

open Filter Topology PiTower.OrderedTheoremBLemma51AndClaim1
open Hyperreal
open Hyperreal

theorem sum_nuVec (qr : Fin 4 → ℝ) (N : ℕ) (ℓ : ℝ) (w : Fin 3 → ℝ) :
    ∑ j, qr j * nuVec N ℓ w j = Fq qr (Real.log N) w - ℓ * Lq qr w := by
  simp [Fin.sum_univ_four, nuVec, Fq, Lq]; ring

/-- **The engine.** A rational relation `q` spanning `V_rel`, with a nonzero log coefficient and
centres approaching the tower, yields a generic germ in `ℝ*`. -/
theorem germ_of_spanning_relation {Λ W₁ W₂ W₃ : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (h₁ : Real.log W₁ = Λ) (h₂ : Real.log W₂ = W₁ * Λ) (h₃ : Real.log W₃ = W₂ * Λ)
    (hNΛ : Real.log N = W₃ * Λ) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (hW₃ : 0 < W₃)
    (q : Fin 4 → ℚ) (hspan : ∀ q' ∈ vRel W₁ W₂ W₃, ∃ c : ℚ, q' = c • q) (i₀ : Fin 3)
    (hq : ((q (Fin.castSucc i₀) : ℚ) : ℝ) ≠ 0)
    (hcentre : ∀ η > 0, ∃ w₀ : Fin 3 → ℝ, (∀ i, 0 < w₀ i) ∧ Lq (fun j => (q j : ℝ)) w₀ ≠ 0 ∧
      (∀ i, |w₀ i - (![W₁, W₂, W₃] : Fin 3 → ℝ) i| < η) ∧
      |ellq (fun j => (q j : ℝ)) (Real.log N) w₀ - Λ| < η) :
    Nonempty (OrderedGenericTowerGerm ℝ* Λ W₁ W₂ W₃ N) := by
  set qr : Fin 4 → ℝ := fun j => (q j : ℝ) with hqr
  obtain ⟨ws, hpos, hL, hW, hℓ, hgen⟩ :=
    exists_generic_sequence qr (Real.log N) Λ ![W₁, W₂, W₃] i₀ hq hcentre
  refine germ_of_sequences hN h₁ h₂ h₃ hNΛ hW₁ hW₂ hW₃ (fun n => ellq qr (Real.log N) (ws n)) ws
    hpos hℓ (hW 0) (hW 1) (hW 2) ?_ hgen
  intro q' hq' n
  obtain ⟨c, rfl⟩ := hspan q' hq'
  have h0 : ∑ j, qr j * nuVec N (ellq qr (Real.log N) (ws n)) (ws n) j = 0 := by
    rw [sum_nuVec, ellq, div_mul_cancel₀ _ (hL n), sub_self]
  have : ∑ j, (((c • q) j : ℚ) : ℝ) * nuVec N (ellq qr (Real.log N) (ws n)) (ws n) j =
      (c : ℝ) * ∑ j, qr j * nuVec N (ellq qr (Real.log N) (ws n)) (ws n) j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [hqr, Pi.smul_apply, smul_eq_mul, Rat.cast_mul]; ring
  rw [this, h0, mul_zero]

/-- **Generic germs exist for every ordered real tower with `dim V_rel ≤ 1`.** For `Λ > 0` and
`W₁ = e^Λ`, `W₂ = e^{W₁Λ}`, `W₃ = e^{W₂Λ}`, `N = e^{W₃Λ}`, the structure
`OrderedGenericTowerGerm ℝ* Λ W₁ W₂ W₃ N` is inhabited (no transcendence hypothesis). -/
theorem orderedGenericTowerGerm_nonempty {Λ W₁ W₂ W₃ : ℝ} {N : ℕ} (hΛ : 0 < Λ)
    (hW₁ : W₁ = Real.exp Λ) (hW₂ : W₂ = Real.exp (W₁ * Λ)) (hW₃ : W₃ = Real.exp (W₂ * Λ))
    (hN : (N : ℝ) = Real.exp (W₃ * Λ)) (hdim : Module.finrank ℚ (vRel W₁ W₂ W₃) ≤ 1) :
    Nonempty (OrderedGenericTowerGerm ℝ* Λ W₁ W₂ W₃ N) := by
  have hW₁p : 0 < W₁ := by rw [hW₁]; exact Real.exp_pos _
  have hW₂p : 0 < W₂ := by rw [hW₂]; exact Real.exp_pos _
  have hW₃p : 0 < W₃ := by rw [hW₃]; exact Real.exp_pos _
  have hNp : (0 : ℝ) < N := by rw [hN]; exact Real.exp_pos _
  have hN1 : 1 ≤ N := by
    have : (0 : ℕ) < N := by exact_mod_cast hNp
    omega
  have h₁ : Real.log W₁ = Λ := by rw [hW₁, Real.log_exp]
  have h₂ : Real.log W₂ = W₁ * Λ := by rw [hW₂, Real.log_exp]
  have h₃ : Real.log W₃ = W₂ * Λ := by rw [hW₃, Real.log_exp]
  have hNΛ : Real.log N = W₃ * Λ := by rw [hN, Real.log_exp]
  have hWv : ∀ i, 0 < (![W₁, W₂, W₃] : Fin 3 → ℝ) i := by
    intro i; fin_cases i <;> simp [hW₁p, hW₂p, hW₃p]
  have hbase : ∀ qr : Fin 4 → ℝ, Fq qr (Real.log N) ![W₁, W₂, W₃] =
      Λ * Lq qr ![W₁, W₂, W₃] := by
    intro qr; simp [Fq, Lq, h₁, h₂, h₃, hNΛ]; ring
  by_cases hrel : ∃ q ∈ vRel W₁ W₂ W₃, q ≠ 0
  · obtain ⟨q, hqV, hq0⟩ := hrel
    -- `q` spans `V_rel`
    have hspan : ∀ q' ∈ vRel W₁ W₂ W₃, ∃ c : ℚ, q' = c • q := by
      obtain ⟨v, hv⟩ := (finrank_le_one_iff (K := ℚ) (V := vRel W₁ W₂ W₃)).mp hdim
      obtain ⟨a, ha⟩ := hv ⟨q, hqV⟩
      have ha0 : a ≠ 0 := by
        rintro rfl; apply hq0; rw [zero_smul] at ha; exact (congrArg Subtype.val ha).symm
      intro q' hq'
      obtain ⟨b, hb⟩ := hv ⟨q', hq'⟩
      refine ⟨b / a, ?_⟩
      have e1 : q = a • (v : Fin 4 → ℚ) := (congrArg Subtype.val ha).symm
      have e2 : q' = b • (v : Fin 4 → ℚ) := (congrArg Subtype.val hb).symm
      rw [e2, e1, smul_smul, div_mul_cancel₀ _ ha0]
    have hpairQ := (mem_vRel_iff W₁ W₂ W₃ q).mp hqV
    set qr : Fin 4 → ℝ := fun j => (q j : ℝ) with hqr
    have hpair : Lq qr ![W₁, W₂, W₃] = 0 := by simpa [Lq, hqr] using hpairQ
    have hqr0 : qr ≠ 0 := by
      intro h; apply hq0; funext j; have := congrFun h j; simpa [hqr] using this
    -- a nonzero log coefficient
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 3, qr (Fin.castSucc i₀) ≠ 0 := by
      by_contra h
      push Not at h
      have e0 : qr 0 = 0 := h 0
      have e1 : qr 1 = 0 := h 1
      have e2 : qr 2 = 0 := h 2
      have e3 : qr 3 = 0 := by
        have : qr 3 * W₃ = 0 := by
          have := hpair; simp [Lq, e0, e1, e2] at this; simpa using this
        exact (mul_eq_zero.mp this).resolve_right hW₃p.ne'
      apply hqr0; funext j; fin_cases j <;> simp [e0, e1, e2, e3]
    -- the Jacobian row is nonzero (Claim 1)
    have hJne : Jv Λ ![W₁, W₂, W₃] qr ≠ 0 := by
      obtain ⟨j, hj⟩ := towerJacobianNondeg_of_pos hΛ hW₁p hW₂p hW₃p q hqV hq0
      intro h
      apply hj
      have := congrFun h j
      simpa [Jv] using this
    have hW₂1 : 1 < (![W₁, W₂, W₃] : Fin 3 → ℝ) 1 := by
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hW₂]; exact Real.one_lt_exp_iff.mpr (mul_pos hW₁p hΛ)
    exact germ_of_spanning_relation hN1 h₁ h₂ h₃ hNΛ hW₁p hW₂p hW₃p q hspan i₀ hi₀
      (centres_of_rel qr hWv hW₂1 (hbase qr) hpair hqr0 hJne)
  · push Not at hrel
    -- `V_rel = 0`: impose the harmless relation `ν e₀ = 0`
    refine germ_of_spanning_relation hN1 h₁ h₂ h₃ hNΛ hW₁p hW₂p hW₃p (Pi.single 0 1)
      (fun q' hq' => ⟨0, by rw [zero_smul]; exact hrel q' hq'⟩) 0 (by simp) ?_
    intro η hη
    have hL : Lq (fun j => ((Pi.single 0 1 : Fin 4 → ℚ) j : ℝ)) ![W₁, W₂, W₃] = 1 := by
      simp [Lq]
    refine ⟨![W₁, W₂, W₃], hWv, by rw [hL]; exact one_ne_zero, fun i => by simpa using hη, ?_⟩
    rw [ellq, hL, div_one, hbase, hL, mul_one, sub_self, abs_zero]
    exact hη

end SE1

/-! ## Section 10: ordered Theorem B base step, unconditional, and O3 witnesses -/

section SE2

open Filter Topology PiTower.OrderedTheoremBLemma51AndClaim1 PiTower.OrderedFourPointPredim

/-- The real tower relations at `t > 0`. -/
theorem tower_exp_relations {t : ℝ} (ht : 0 < t) :
    t = Real.exp (Real.log t) ∧
      PiTower.FrozenRound4.tetration t 2 = Real.exp (t * Real.log t) ∧
      PiTower.FrozenRound4.tetration t 3 =
        Real.exp (PiTower.FrozenRound4.tetration t 2 * Real.log t) ∧
      PiTower.FrozenRound4.tetration t 4 =
        Real.exp (PiTower.FrozenRound4.tetration t 3 * Real.log t) := by
  have h := PiTower.RealSuperRootBarrier.exp_tetration_mul_log ht
  have h1 : PiTower.FrozenRound4.tetration t 1 = t := PiTower.RealSuperRootBarrier.tetration_one t
  refine ⟨(Real.exp_log ht).symm, ?_, (h 2).symm, (h 3).symm⟩
  have := h 1; rw [h1] at this; exact this.symm

/-- **`OrderedGenericTowerGermProp` holds unconditionally at the real tower of `N`.** For every
non-integer `t > 1` with `^4 t = N`, the packaged generic-germ input of ordered Theorem B is
inhabited in `ℝ*` (no Schanuel-type, transcendence or o-minimality hypothesis). -/
theorem ordered_generic_tower_germ_unconditional {t : ℝ} (ht1 : 1 < t)
    (hnonint : ¬ ∃ m : ℤ, t = (m : ℝ)) {N : ℕ}
    (htet : PiTower.FrozenRound4.tetration t 4 = (N : ℝ)) :
    OrderedGenericTowerGermProp (Real.log t) t (PiTower.FrozenRound4.tetration t 2)
      (PiTower.FrozenRound4.tetration t 3) N := by
  intro _
  obtain ⟨e1, e2, e3, e4⟩ := tower_exp_relations (by linarith : (0 : ℝ) < t)
  exact ⟨ℝ*, inferInstance, inferInstance, inferInstance,
    orderedGenericTowerGerm_nonempty (Real.log_pos ht1) e1 e2 e3 (htet ▸ e4)
      (finrank_vRel_le_one ht1 hnonint)⟩

theorem not_int_of_three_four {t : ℝ} (ht3 : 3 < t) (ht4 : t < 4) : ¬ ∃ m : ℤ, t = (m : ℝ) := by
  rintro ⟨m, rfl⟩
  have h3m : (3 : ℤ) < m := by exact_mod_cast ht3
  have hm4 : m < (4 : ℤ) := by exact_mod_cast ht4
  omega

/-- The super-root form: for `^4 3 < N < ^4 4` the unique `t_N ∈ (3, 4)` with `^4 t_N = N`
carries an unconditional generic germ. -/
theorem ordered_generic_tower_germ_superroot (N : ℕ)
    (h3 : PiTower.FrozenRound4.tetration 3 4 < (N : ℝ))
    (h4 : (N : ℝ) < PiTower.FrozenRound4.tetration 4 4) :
    ∃ t : ℝ, 3 < t ∧ t < 4 ∧ PiTower.FrozenRound4.tetration t 4 = (N : ℝ) ∧
      OrderedGenericTowerGermProp (Real.log t) t (PiTower.FrozenRound4.tetration t 2)
        (PiTower.FrozenRound4.tetration t 3) N := by
  obtain ⟨t, ⟨ht3, ht4, htet⟩, -⟩ :=
    PiTower.RealSuperRootBarrier.existsUnique_superroot_in_three_four (N : ℤ)
      (by exact_mod_cast h3) (by exact_mod_cast h4)
  have htet' : PiTower.FrozenRound4.tetration t 4 = (N : ℝ) := by exact_mod_cast htet
  exact ⟨t, ht3, ht4, htet', ordered_generic_tower_germ_unconditional (by linarith)
    (not_int_of_three_four ht3 ht4) htet'⟩

/-- **Ordered Theorem B, base step, unconditional.** For `t ∈ (3, 4)` with `^4 t = N`, there is an
ordered field `R` (namely `ℝ*`) with an ordered partial exponential `E` on
`D₀ = span(ℓ, w₁ℓ, w₂ℓ, w₃ℓ)` whose height-4 tower along `ℓ` ends at `N`, with `w₁ ∈ (3, 4)`,
transcendence degree `4`, all predimensions `≥ 0`, Remark 1, and the `(T_trig)` collapse.
This discharges the hypothesis of `ordered_theoremB_base_step_conditional`. -/
theorem ordered_theoremB_base_step_unconditional (N : ℕ) {t : ℝ} (ht3 : 3 < t) (ht4 : t < 4)
    (htet : PiTower.FrozenRound4.tetration t 4 = (N : ℝ)) :
    Module.finrank ℚ (vRel t (PiTower.FrozenRound4.tetration t 2)
      (PiTower.FrozenRound4.tetration t 3)) ≤ 1 ∧
    ∃ (R : Type) (_ : Field R) (_ : LinearOrder R) (_ : IsStrictOrderedRing R)
      (D : Submodule ℚ R) (E : R → R) (ℓ w₁ w₂ w₃ : R),
      IsOrderedPartialExp D E ∧
      D = Submodule.span ℚ (Set.range (towerY
        (germX ℓ w₁ w₂ w₃))) ∧
      E ℓ = w₁ ∧ E (w₁ * ℓ) = w₂ ∧ E (w₂ * ℓ) = w₃ ∧ E (w₃ * ℓ) = (N : R) ∧
      3 < w₁ ∧ w₁ < 4 ∧
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
        (Set.range (towerY (germX ℓ w₁ w₂ w₃)) ∪
          Set.range (towerZ N (germX ℓ w₁ w₂ w₃)))) = 4 ∧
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
        C w₁ = -1 → S w₁ = 0 → PiTower.FrozenRound4.tetration Real.pi 4 = ((N : ℤ) : ℝ)) :=
  ordered_theoremB_base_step_conditional N ht3 ht4
    (ordered_generic_tower_germ_unconditional (by linarith) (not_int_of_three_four ht3 ht4) htet)

/-! ### O3 witnesses -/

/-- **O3 (the germ must sit at the super-root).** If the packaged `Prop` holds at the real tower of
`t > 1`, then `^4 t = N`: the germ pins its data to the real tower. -/
theorem o3_ordered_germ_requires_tet4_eq_N {t : ℝ} (ht1 : 1 < t) {N : ℕ}
    (hP : OrderedGenericTowerGermProp (Real.log t) t (PiTower.FrozenRound4.tetration t 2)
      (PiTower.FrozenRound4.tetration t 3) N) :
    PiTower.FrozenRound4.tetration t 4 = (N : ℝ) := by
  obtain ⟨_, hΛ, h₁, h₂, h₃⟩ := nuQ_base_superroot ht1 (0 : Fin 4 → ℝ)
  obtain ⟨R, iF, iL, iS, ⟨G⟩⟩ := hP (towerJacobianNondeg_of_pos hΛ h₁ h₂ h₃)
  obtain ⟨-, -, -, hN⟩ := G.real_tower_relations
  rw [hN, ← (tower_exp_relations (by linarith : (0 : ℝ) < t)).2.2.2]

/-- **O3 (exact characterization).** For non-integer `t > 1`, the `Prop` holds iff `^4 t = N`. -/
theorem orderedGenericTowerGermProp_iff {t : ℝ} (ht1 : 1 < t) (hnonint : ¬ ∃ m : ℤ, t = (m : ℝ))
    (N : ℕ) :
    OrderedGenericTowerGermProp (Real.log t) t (PiTower.FrozenRound4.tetration t 2)
      (PiTower.FrozenRound4.tetration t 3) N ↔ PiTower.FrozenRound4.tetration t 4 = (N : ℝ) :=
  ⟨o3_ordered_germ_requires_tet4_eq_N ht1, ordered_generic_tower_germ_unconditional ht1 hnonint⟩

/-- At `t = π` the `Prop` holds iff `^4 π = N` (open), so the base germ has to be centred at the
super-root `t_N`, not at `π`. -/
theorem o3_pi_germ_iff (N : ℕ) :
    OrderedGenericTowerGermProp (Real.log Real.pi) Real.pi
        (PiTower.FrozenRound4.tetration Real.pi 2) (PiTower.FrozenRound4.tetration Real.pi 3) N ↔
      PiTower.FrozenRound4.tetration Real.pi 4 = (N : ℝ) :=
  orderedGenericTowerGermProp_iff (by linarith [Real.pi_gt_three])
    (not_int_of_three_four Real.pi_gt_three Real.pi_lt_four) N

/-- **First-order line limit.** Along `W + tδ` with `dL · δ ≠ 0`, `ℓ = F/L` tends to
`Λ + (J · δ)/(dL · δ)`. -/
theorem tendsto_ellq_line (qr : Fin 4 → ℝ) {Λ lN : ℝ} {Wv : Fin 3 → ℝ} (hW : ∀ i, 0 < Wv i)
    (hbase : Fq qr lN Wv = Λ * Lq qr Wv) (hpair : Lq qr Wv = 0) (δ : Fin 3 → ℝ)
    (hLδ : dot3 (dLv qr) δ ≠ 0) :
    Tendsto (fun t => ellq qr lN (curve Wv δ 0 t)) (𝓝[>] 0)
      (𝓝 (Λ + dot3 (Jv Λ Wv qr) δ / dot3 (dLv qr) δ)) := by
  have hLc : ∀ t, Lq qr (curve Wv δ 0 t) = t * dot3 (dLv qr) δ := by
    intro t; rw [Lq_curve, hpair]; simp [dot3]
  have hG := (tendsto_G_curve qr hW hbase δ 0).mono_left
    (nhdsWithin_mono _ (fun t (ht : t ∈ Set.Ioi (0:ℝ)) => (ne_of_gt ht : t ≠ 0)))
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    (continuous_id.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have := (((hG.mul ht).add_const (dot3 (Jv Λ Wv qr) δ)).div_const (dot3 (dLv qr) δ)).const_add Λ
  rw [mul_zero, zero_add] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (htpos : 0 < t)
  have hLt : Lq qr (curve Wv δ 0 t) ≠ 0 := by rw [hLc]; exact mul_ne_zero htpos.ne' hLδ
  rw [eq_comm, ← sub_eq_iff_eq_add', ellq_sub qr lN Λ hLt, hLc]
  have : dot3 (Jv Λ Wv qr) 0 = 0 := by simp [dot3]
  rw [this]
  have ht0 : t ≠ 0 := htpos.ne'
  field_simp
  ring

/-- **O3 (why Subcase B2 needs the parabola).** If `J = c · dL` with `c ≠ 0`, then along every
first-order line `W + tδ` with `dL · δ ≠ 0`, `ℓ → Λ + c ≠ Λ`. -/
theorem o3_proportional_jac_line_limit_shifts (qr : Fin 4 → ℝ) {Λ lN c : ℝ} {Wv : Fin 3 → ℝ}
    (hW : ∀ i, 0 < Wv i) (hbase : Fq qr lN Wv = Λ * Lq qr Wv) (hpair : Lq qr Wv = 0)
    (hc : ∀ i, Jv Λ Wv qr i = c * dLv qr i) (hc0 : c ≠ 0) (δ : Fin 3 → ℝ)
    (hLδ : dot3 (dLv qr) δ ≠ 0) :
    Tendsto (fun t => ellq qr lN (curve Wv δ 0 t)) (𝓝[>] 0) (𝓝 (Λ + c)) ∧ Λ + c ≠ Λ := by
  refine ⟨?_, fun h => hc0 (by linarith)⟩
  have e : dot3 (Jv Λ Wv qr) δ = c * dot3 (dLv qr) δ := by
    simp only [dot3, hc 0, hc 1, hc 2]; ring
  have := tendsto_ellq_line qr hW hbase hpair δ hLδ
  rwa [e, mul_div_cancel_right₀ _ hLδ] at this

/-- **O3 instance (non-vacuity).** At `W = (2, 4, 2)`, `q = (-2, 2, -1, 1)`, `Λ = 1`,
`λ = -log 2`: the base relation and `L(W) = 0` hold, `J = -(3/2) · dL`, and along `W + t e₀` the
limit of `ℓ` is `-1/2 ≠ Λ`. -/
theorem o3_proportional_jac_instance :
    Fq ![-2, 2, -1, 1] (-Real.log 2) ![2, 4, 2] = 1 * Lq ![-2, 2, -1, 1] ![2, 4, 2] ∧
      Lq ![-2, 2, -1, 1] ![2, 4, 2] = 0 ∧
      (∀ i, Jv 1 ![2, 4, 2] ![-2, 2, -1, 1] i = (-3 / 2) * dLv ![-2, 2, -1, 1] i) ∧
      Tendsto (fun t => ellq ![-2, 2, -1, 1] (-Real.log 2) (curve ![2, 4, 2] ![1, 0, 0] 0 t))
        (𝓝[>] 0) (𝓝 (-1 / 2)) ∧ (-1 / 2 : ℝ) ≠ 1 := by
  have hbase : Fq ![-2, 2, -1, 1] (-Real.log 2) ![2, 4, 2] = 1 * Lq ![-2, 2, -1, 1] ![2, 4, 2] := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    simp [Fq, Lq, h4]; ring
  have hpair : Lq ![-2, 2, -1, 1] ![2, 4, 2] = 0 := by simp [Lq]; norm_num
  have hc : ∀ i, Jv 1 ![2, 4, 2] ![-2, 2, -1, 1] i = (-3 / 2) * dLv ![-2, 2, -1, 1] i := by
    intro i; fin_cases i <;> simp [Jv, jac, dLv] <;> norm_num
  have hW : ∀ i, (0 : ℝ) < (![2, 4, 2] : Fin 3 → ℝ) i := by
    intro i; fin_cases i <;> simp
  have hLδ : dot3 (dLv ![-2, 2, -1, 1]) ![1, 0, 0] ≠ 0 := by simp [dot3, dLv]
  have := (o3_proportional_jac_line_limit_shifts _ hW hbase hpair hc (by norm_num) _ hLδ).1
  refine ⟨hbase, hpair, hc, ?_, by norm_num⟩
  convert this using 2; norm_num

end SE2

end PiTower.OrderedExpBarrierTheoremB
