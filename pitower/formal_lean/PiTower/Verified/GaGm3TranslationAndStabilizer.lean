import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.Polynomial.Taylor
import PiTower.Verified.ZeroEstimateGaGm3TwoVar
import PiTower.Verified.GaGm3TorusAndSubgroupZeroEstimate

/-!
# Translations, `D_W`-commutation and ideal stabilizers on `𝔾_a × 𝔾_m³` (Track R6.5E-B)

Group-translation infrastructure on `G = 𝔾_a × 𝔾_m³` for the Chardin–Philippon Stage-2B zero
estimate `GaGm3ZeroEstimateOnScaleStatement` (`ZeroEstimateGaGm3TwoVar`). Everything here is
unconditional.

* **S1 (translations).** `GaGm3Elem` is the commutative group of points `(u, w₁, w₂, w₃)`; it
  acts on `ℂ⁴` by `(u, w) • x = (x₀ + u, w₁ x₁, w₂ x₂, w₃ x₃)`. `translatePoly g` is the
  `ℂ`-algebra automorphism `X₀ ↦ X₀ + u`, `Xᵢ ↦ wᵢ Xᵢ` of `ℂ[X₀,X₁,X₂,X₃]`, with
  `translatePoly_one`, `translatePoly_mul` and `eval_translatePoly`
  (`(g · P)(x) = P(g • x)`). `gridElem a b γ τ k₁ k₂` is the lattice element `φ(k₁, k₂ τ)`;
  `gridHom` bundles it as a homomorphism `Multiplicative (ℤ × ℤ) →* GaGm3Elem`
  (a `ℤ × ℤ →+ GaGm3Elem` does not typecheck, `GaGm3Elem` being multiplicative), and
  `gridElem_smul_base`, `gridElem_smul_gridPoint` identify its orbit with `gridPoint`.
* **S2 (invariance).** `dW_translatePoly_comm` and `iterate_dW_translatePoly_comm`: `D_W`
  commutes with every translation. `degreeOf_translatePoly_eq`: all four partial degrees are
  translation invariant. `eval_iterate_dW_translate_gridPoint` moves jets along the lattice.
* **S3 (stabilizers).** `idealStabilizer I` is a subgroup. `mem_stabilizer_span_iff`:
  `g` stabilizes `(Q)` iff `g · Q = c Q` with `c ≠ 0`. The key rigidity
  `u_eq_zero_of_mem_principal_stabilizer_posX0`: if `1 ≤ degreeOf 0 Q`, every stabilizer
  element of `(Q)` has additive part `0`, whatever its torus part (compare the `X₀`-top and
  `X₀`-sub-top coefficients at one `(X₁,X₂,X₃)`-exponent of the leading part; the torus
  eigenvalue cancels and `(deg₀ Q) · u · α = 0` remains). `ideal_stabilizer_x0_dichotomy`: if
  `(u, 1, 1, 1)` with `u ≠ 0` stabilizes `I`, every nonzero `P ∈ I` gives a nonzero `X₀`-free
  `Q ∈ I` with partial degrees bounded by those of `P` (finite differences, via Taylor shift
  under `MvPolynomial.finSuccEquiv`).
* **S4 (lattice orbits).** `principal_posX0_translates_ne`, `card_principal_posX0_translates_ge_S`:
  `S` pairwise distinct translates of `(Q)` along `k₁`, with no hypothesis on `a, b, γ, τ`;
  `isRelPrime_translates_of_irreducible` (relatively prime, not comaximal);
  `card_principal_posX0_translates_eq_sq`: `S²` distinct translates when no `(0, l₂)` with
  `0 < |l₂| < S` stabilizes `(Q)`; `torus12_injective_on_int_grid`;
  `support_diff_proportional_of_torus_stabilizer`: if `(0, l₂)`, `l₂ ≠ 0`, stabilizes `(Q)` and
  `a, b, γ` are `ℚ`-independent, all exponent differences of `Q` in `(X₁,X₂,X₃)` are pairwise
  `ℤ`-proportional (via `lattice_rank_two_mod_subtorus`).
* **S5 (O3 witnesses).** `o3_torsion_stabilizes_x0_x3_poly` (`γ = i`, `τ = π`: `(0, 2)`
  stabilizes `(X₀ - X₃)`, so the `S²` count needs its hypothesis), `o3_S_translates_sharp`
  (`γ = 2i`, `τ = π`: exactly `S` distinct translates among `S²`), `o3_posX0_necessary`,
  `o3_dichotomy_u_ne_zero_necessary`, `o3_torus12_tau_rational`, `o3_torus12_ab_dependent`.

Deviations from the brief: the brief's "`Q ∈ ℂ[X₀][M]`" conclusion is false as stated (for
`Q = X₀ X₁ + X₂` the element with `w₁ = w₂` stabilizes `(Q)`, and `Q = X₂ (X₀ M + 1)` with
`M = X₁ / X₂` Laurent); the proved form is the rank-one statement on exponent differences.
"Pairwise coprime" is proved as `IsRelPrime`.
-/

namespace PiTower.GaGm3TranslationAndStabilizer

open Complex Finset
open PiTower.ZeroEstimateGaGm3TwoVar

/-- A point `(u, w₁, w₂, w₃)` of `G = 𝔾_a × 𝔾_m³` over `ℂ`. -/
@[ext]
structure GaGm3Elem where
  /-- The additive (`𝔾_a`) coordinate. -/
  u : ℂ
  /-- The three multiplicative (`𝔾_m`) coordinates. -/
  w : Fin 3 → ℂˣ

instance : CommGroup GaGm3Elem where
  mul g h := ⟨g.u + h.u, g.w * h.w⟩
  one := ⟨0, 1⟩
  inv g := ⟨-g.u, g.w⁻¹⟩
  mul_assoc a b c := by
    apply GaGm3Elem.ext
    · exact add_assoc a.u b.u c.u
    · exact mul_assoc a.w b.w c.w
  one_mul a := by
    apply GaGm3Elem.ext
    · exact zero_add a.u
    · exact one_mul a.w
  mul_one a := by
    apply GaGm3Elem.ext
    · exact add_zero a.u
    · exact mul_one a.w
  inv_mul_cancel a := by
    apply GaGm3Elem.ext
    · exact neg_add_cancel a.u
    · exact inv_mul_cancel a.w
  mul_comm a b := by
    apply GaGm3Elem.ext
    · exact add_comm a.u b.u
    · exact mul_comm a.w b.w

@[simp] theorem gaGm3_mul_u (g h : GaGm3Elem) : (g * h).u = g.u + h.u := rfl
@[simp] theorem gaGm3_mul_w (g h : GaGm3Elem) : (g * h).w = g.w * h.w := rfl
@[simp] theorem gaGm3_one_u : (1 : GaGm3Elem).u = 0 := rfl
@[simp] theorem gaGm3_one_w : (1 : GaGm3Elem).w = 1 := rfl
@[simp] theorem gaGm3_inv_u (g : GaGm3Elem) : g⁻¹.u = -g.u := rfl
@[simp] theorem gaGm3_inv_w (g : GaGm3Elem) : g⁻¹.w = g.w⁻¹ := rfl

instance : SMul GaGm3Elem (Fin 4 → ℂ) :=
  ⟨fun g x => ![x 0 + g.u, (g.w 0 : ℂ) * x 1, (g.w 1 : ℂ) * x 2, (g.w 2 : ℂ) * x 3]⟩

theorem gaGm3_smul_def (g : GaGm3Elem) (x : Fin 4 → ℂ) :
    g • x = ![x 0 + g.u, (g.w 0 : ℂ) * x 1, (g.w 1 : ℂ) * x 2, (g.w 2 : ℂ) * x 3] := rfl

/-- The group acts on `ℂ⁴ ⊇ G` by `(u, w) • x = (x₀ + u, w₁ x₁, w₂ x₂, w₃ x₃)`. -/
instance : MulAction GaGm3Elem (Fin 4 → ℂ) where
  one_smul x := by
    rw [gaGm3_smul_def]
    funext i
    fin_cases i <;> simp
  mul_smul g h x := by
    rw [gaGm3_smul_def, gaGm3_smul_def, gaGm3_smul_def]
    funext i
    fin_cases i <;> simp [mul_assoc, add_assoc, add_comm]

open MvPolynomial

/-! ## S1: translation action on `ℂ[X₀, X₁, X₂, X₃]` -/

/-- Images of the four variables under translation by `g`. -/
noncomputable def transVar (g : GaGm3Elem) : Fin 4 → MvPolynomial (Fin 4) ℂ :=
  ![X 0 + C g.u, C (g.w 0 : ℂ) * X 1, C (g.w 1 : ℂ) * X 2, C (g.w 2 : ℂ) * X 3]

/-- Translation by `g` as an algebra endomorphism (substitution). -/
noncomputable def translateHom (g : GaGm3Elem) :
    MvPolynomial (Fin 4) ℂ →ₐ[ℂ] MvPolynomial (Fin 4) ℂ :=
  aeval (transVar g)

theorem translateHom_comp (g h : GaGm3Elem) :
    (translateHom h).comp (translateHom g) = translateHom (g * h) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;>
    simp [translateHom, transVar, map_add, map_mul, MvPolynomial.algebraMap_eq] <;>
    ring

theorem translateHom_one : translateHom 1 = AlgHom.id ℂ (MvPolynomial (Fin 4) ℂ) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [translateHom, transVar]

/-- Translation by `g ∈ 𝔾_a × 𝔾_m³` as a `ℂ`-algebra automorphism of `ℂ[X₀, X₁, X₂, X₃]`:
`X₀ ↦ X₀ + u`, `Xᵢ ↦ wᵢ Xᵢ`. -/
noncomputable def translatePoly (g : GaGm3Elem) :
    MvPolynomial (Fin 4) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ :=
  AlgEquiv.ofAlgHom (translateHom g) (translateHom g⁻¹)
    (by rw [translateHom_comp, inv_mul_cancel, translateHom_one])
    (by rw [translateHom_comp, mul_inv_cancel, translateHom_one])

theorem translatePoly_apply (g : GaGm3Elem) (P : MvPolynomial (Fin 4) ℂ) :
    translatePoly g P = aeval (transVar g) P := rfl

theorem translatePoly_X (g : GaGm3Elem) (i : Fin 4) :
    translatePoly g (X i) = transVar g i := by
  simp [translatePoly_apply]

theorem translatePoly_C (g : GaGm3Elem) (c : ℂ) : translatePoly g (C c) = C c := by
  simp [translatePoly_apply, MvPolynomial.algebraMap_eq]

theorem translatePoly_one : translatePoly 1 = AlgEquiv.refl := by
  refine AlgEquiv.ext (fun P => ?_)
  change translateHom 1 P = P
  rw [translateHom_one]
  rfl

theorem translatePoly_mul (g h : GaGm3Elem) :
    translatePoly (g * h) = (translatePoly g).trans (translatePoly h) := by
  refine AlgEquiv.ext (fun P => ?_)
  change translateHom (g * h) P = translateHom h (translateHom g P)
  rw [← translateHom_comp]
  rfl

theorem translatePoly_mul_apply (g h : GaGm3Elem) (P : MvPolynomial (Fin 4) ℂ) :
    translatePoly (g * h) P = translatePoly h (translatePoly g P) := by
  rw [translatePoly_mul]
  rfl

theorem translatePoly_inv_apply (g : GaGm3Elem) (P : MvPolynomial (Fin 4) ℂ) :
    translatePoly g⁻¹ (translatePoly g P) = P := by
  rw [← translatePoly_mul_apply, mul_inv_cancel, translatePoly_one]
  rfl

/-- **Evaluation equivariance.** `(g · P)(x) = P(g • x)`. -/
theorem eval_translatePoly (g : GaGm3Elem) (x : Fin 4 → ℂ) (P : MvPolynomial (Fin 4) ℂ) :
    eval x (translatePoly g P) = eval (g • x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [translatePoly_C]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p n hp =>
    rw [map_mul, map_mul, map_mul, hp, translatePoly_X]
    congr 1
    fin_cases n <;> simp [transVar, gaGm3_smul_def]

/-! ## S2: partial degrees and `D_W` are translation invariant -/

theorem degreeOf_transVar_le (g : GaGm3Elem) (i j : Fin 4) :
    (transVar g j).degreeOf i ≤ if j = i then 1 else 0 := by
  have hX : ∀ k : Fin 4, (X k : MvPolynomial (Fin 4) ℂ).degreeOf i = if k = i then 1 else 0 := by
    intro k
    rw [degreeOf_X]
    by_cases h : k = i
    · simp [h]
    · simp [h, Ne.symm h]
  have hCX : ∀ (c : ℂ) (k : Fin 4),
      (C c * X k : MvPolynomial (Fin 4) ℂ).degreeOf i ≤ if k = i then 1 else 0 := by
    intro c k
    exact (degreeOf_C_mul_le _ _ _).trans (hX k).le
  fin_cases j
  · refine (degreeOf_add_le _ _ _).trans ?_
    simp only [degreeOf_C]
    have := hX 0
    simp only [Fin.zero_eta] at this ⊢
    rw [this]
    simp
  · exact hCX _ 1
  · exact hCX _ 2
  · exact hCX _ 3

theorem degreeOf_translatePoly_monomial_le (g : GaGm3Elem) (i : Fin 4) (m : Fin 4 →₀ ℕ) (c : ℂ) :
    (translatePoly g (monomial m c)).degreeOf i ≤ m i := by
  rw [translatePoly_apply, aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  refine (degreeOf_C_mul_le _ _ _).trans ?_
  refine (degreeOf_prod_le _ _ _).trans ?_
  calc ∑ j ∈ m.support, ((transVar g j) ^ (m j)).degreeOf i
      ≤ ∑ j ∈ m.support, (if j = i then m j else 0) := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        refine (degreeOf_pow_le _ _ _).trans ?_
        have := degreeOf_transVar_le g i j
        split_ifs at this ⊢ with h
        · simpa using Nat.mul_le_mul_left (m j) this
        · simp at this; simp [this]
    _ ≤ m i := by
        rw [Finset.sum_ite_eq']
        split_ifs <;> simp

theorem degreeOf_translatePoly_le (g : GaGm3Elem) (i : Fin 4) (P : MvPolynomial (Fin 4) ℂ) :
    (translatePoly g P).degreeOf i ≤ P.degreeOf i := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine (degreeOf_sum_le _ _ _).trans ?_
  refine Finset.sup_le (fun m hm => ?_)
  exact (degreeOf_translatePoly_monomial_le g i m _).trans (monomial_le_degreeOf i hm)

/-- **All four partial degrees are translation invariant** on `𝔾_a × 𝔾_m³` (no
homogenization is needed). -/
theorem degreeOf_translatePoly_eq (g : GaGm3Elem) (i : Fin 4) (P : MvPolynomial (Fin 4) ℂ) :
    (translatePoly g P).degreeOf i = P.degreeOf i := by
  refine le_antisymm (degreeOf_translatePoly_le g i P) ?_
  calc P.degreeOf i = (translatePoly g⁻¹ (translatePoly g P)).degreeOf i := by
        rw [translatePoly_inv_apply]
    _ ≤ (translatePoly g P).degreeOf i := degreeOf_translatePoly_le _ _ _

/-- A derivation commuting with translation on the four variables commutes everywhere. -/
theorem derivation_translatePoly_comm (g : GaGm3Elem)
    (D : Derivation ℂ (MvPolynomial (Fin 4) ℂ) (MvPolynomial (Fin 4) ℂ))
    (hD : ∀ i, D (translatePoly g (X i)) = translatePoly g (D (X i)))
    (P : MvPolynomial (Fin 4) ℂ) : D (translatePoly g P) = translatePoly g (D P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [translatePoly_C, ← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap, map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p n hp =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, hp, hD]
    simp only [smul_eq_mul, map_add, map_mul]

theorem dW_transVar (γ : ℂ) (g : GaGm3Elem) (i : Fin 4) :
    dW γ (translatePoly g (X i)) = translatePoly g (dW γ (X i)) := by
  have hCX : ∀ (c : ℂ) (k : Fin 4), dW γ (C c * X k) = C c * dW γ (X k) := by
    intro c k
    rw [← smul_eq_C_mul, (dW γ).map_smul, smul_eq_C_mul]
  rw [translatePoly_X]
  fin_cases i
  · show dW γ (X 0 + C g.u) = translatePoly g (dW γ (X 0))
    rw [map_add, ← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap, dW_X0, map_one, add_zero]
  · show dW γ (C (g.w 0 : ℂ) * X 1) = translatePoly g (dW γ (X 1))
    rw [hCX, dW_X1, mul_zero, map_zero]
  · show dW γ (C (g.w 1 : ℂ) * X 2) = translatePoly g (dW γ (X 2))
    rw [hCX, dW_X2, mul_zero, map_zero]
  · show dW γ (C (g.w 2 : ℂ) * X 3) = translatePoly g (dW γ (X 3))
    rw [hCX, dW_X3, map_neg, map_mul, translatePoly_C, translatePoly_X]
    show _ = -(C γ * (C (g.w 2 : ℂ) * X 3))
    ring

/-- **Exact translation invariance of `D_W`.** -/
theorem dW_translatePoly_comm (γ : ℂ) (g : GaGm3Elem) (P : MvPolynomial (Fin 4) ℂ) :
    dW γ (translatePoly g P) = translatePoly g (dW γ P) :=
  derivation_translatePoly_comm g (dW γ) (dW_transVar γ g) P

theorem iterate_dW_translatePoly_comm (γ : ℂ) (g : GaGm3Elem) (t : ℕ)
    (P : MvPolynomial (Fin 4) ℂ) :
    (⇑(dW γ))^[t] (translatePoly g P) = translatePoly g ((⇑(dW γ))^[t] P) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, dW_translatePoly_comm]

/-! ## S3a: coefficient calculus — torus scaling and `X₀`-shift -/

/-- The pure torus element `(0, w)`. -/
def scale (w : Fin 3 → ℂˣ) : GaGm3Elem := ⟨0, w⟩

/-- The pure additive element `(u, 1, 1, 1)`. -/
def shift (u : ℂ) : GaGm3Elem := ⟨u, 1⟩

theorem scale_mul_shift (g : GaGm3Elem) : g = scale g.w * shift g.u := by
  apply GaGm3Elem.ext
  · simp [scale, shift]
  · simp [scale, shift]

/-- The torus character `w^m = w₁^{m₁} w₂^{m₂} w₃^{m₃}` (independent of `m₀`). -/
noncomputable def wpow (w : Fin 3 → ℂˣ) (m : Fin 4 →₀ ℕ) : ℂ :=
  ∏ i : Fin 3, (w i : ℂ) ^ (m i.succ)

theorem wpow_ne_zero (w : Fin 3 → ℂˣ) (m : Fin 4 →₀ ℕ) : wpow w m ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (w i).ne_zero)

theorem wpow_cons (w : Fin 3 → ℂˣ) (k : ℕ) (n : Fin 3 →₀ ℕ) :
    wpow w (Finsupp.cons k n) = ∏ i : Fin 3, (w i : ℂ) ^ (n i) := by
  simp [wpow, Finsupp.cons_succ]

/-- Scalars by which the pure torus element `(0, w)` multiplies the four variables. -/
noncomputable def scaleVec (w : Fin 3 → ℂˣ) : Fin 4 → ℂ := Fin.cons 1 (fun i => (w i : ℂ))

theorem transVar_scale (w : Fin 3 → ℂˣ) (i : Fin 4) :
    transVar (scale w) i = C (scaleVec w i) * X i := by
  fin_cases i <;> simp [transVar, scale, scaleVec] <;> rfl

theorem prod_scaleVec (w : Fin 3 → ℂˣ) (m : Fin 4 →₀ ℕ) :
    (m.prod fun i k => scaleVec w i ^ k) = wpow w m := by
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_succ]
  simp [scaleVec, wpow]

theorem translatePoly_scale_monomial (w : Fin 3 → ℂˣ) (m : Fin 4 →₀ ℕ) (c : ℂ) :
    translatePoly (scale w) (monomial m c) = monomial m (wpow w m * c) := by
  rw [translatePoly_apply, aeval_monomial, MvPolynomial.algebraMap_eq]
  simp_rw [transVar_scale, mul_pow]
  rw [Finsupp.prod_mul, ← prod_scaleVec]
  rw [monomial_eq, C_mul]
  have : (m.prod fun i k => (C (scaleVec w i) : MvPolynomial (Fin 4) ℂ) ^ k) =
      C (m.prod fun i k => scaleVec w i ^ k) := by
    rw [map_finsuppProd]
    simp [map_pow]
  rw [this]
  ring

/-- **Torus scaling is diagonal**: `coeff m ((0, w) · P) = w^m · coeff m P`. -/
theorem coeff_translatePoly_scale (w : Fin 3 → ℂˣ) (P : MvPolynomial (Fin 4) ℂ)
    (m : Fin 4 →₀ ℕ) : (translatePoly (scale w) P).coeff m = wpow w m * P.coeff m := by
  induction P using MvPolynomial.induction_on' with
  | monomial n c =>
    rw [translatePoly_scale_monomial, coeff_monomial, coeff_monomial]
    split_ifs with h
    · rw [h]
    · simp
  | add p q hp hq => simp [hp, hq, mul_add]

/-- The `X₀`-shift becomes the Taylor shift under `ℂ[X₀,…,X₃] ≃ ℂ[X₁,X₂,X₃][X₀]`. -/
theorem finSuccEquiv_translatePoly_shift (u : ℂ) (P : MvPolynomial (Fin 4) ℂ) :
    MvPolynomial.finSuccEquiv ℂ 3 (translatePoly (shift u) P) =
      Polynomial.taylor (MvPolynomial.C u : MvPolynomial (Fin 3) ℂ) (MvPolynomial.finSuccEquiv ℂ 3 P) := by
  have hC : ∀ c : ℂ, MvPolynomial.finSuccEquiv ℂ 3 (C c) = Polynomial.C (MvPolynomial.C c : MvPolynomial (Fin 3) ℂ) := by
    intro c
    simp [MvPolynomial.finSuccEquiv_apply]
  have hvar : ∀ n : Fin 4, MvPolynomial.finSuccEquiv ℂ 3 (transVar (shift u) n) =
      Polynomial.taylor (MvPolynomial.C u : MvPolynomial (Fin 3) ℂ)
        (MvPolynomial.finSuccEquiv ℂ 3 (X n)) := by
    intro n
    fin_cases n
    · show MvPolynomial.finSuccEquiv ℂ 3 (X 0 + C u) =
        Polynomial.taylor _ (MvPolynomial.finSuccEquiv ℂ 3 (X 0))
      rw [map_add, MvPolynomial.finSuccEquiv_X_zero, hC, Polynomial.taylor_X]
    · show MvPolynomial.finSuccEquiv ℂ 3 (C (((1 : Fin 3 → ℂˣ) 0 : ℂˣ) : ℂ) * X (Fin.succ 0)) =
        Polynomial.taylor _ (MvPolynomial.finSuccEquiv ℂ 3 (X (Fin.succ 0)))
      rw [map_mul, hC, MvPolynomial.finSuccEquiv_X_succ, Polynomial.taylor_C]
      simp
    · show MvPolynomial.finSuccEquiv ℂ 3 (C (((1 : Fin 3 → ℂˣ) 1 : ℂˣ) : ℂ) * X (Fin.succ 1)) =
        Polynomial.taylor _ (MvPolynomial.finSuccEquiv ℂ 3 (X (Fin.succ 1)))
      rw [map_mul, hC, MvPolynomial.finSuccEquiv_X_succ, Polynomial.taylor_C]
      simp
    · show MvPolynomial.finSuccEquiv ℂ 3 (C (((1 : Fin 3 → ℂˣ) 2 : ℂˣ) : ℂ) * X (Fin.succ 2)) =
        Polynomial.taylor _ (MvPolynomial.finSuccEquiv ℂ 3 (X (Fin.succ 2)))
      rw [map_mul, hC, MvPolynomial.finSuccEquiv_X_succ, Polynomial.taylor_C]
      simp
  induction P using MvPolynomial.induction_on with
  | C a => rw [translatePoly_C, hC, Polynomial.taylor_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p n hp =>
    rw [map_mul, map_mul, hp, map_mul, Polynomial.taylor_mul, translatePoly_X, hvar]

section Taylor

variable {A : Type*} [CommRing A]

theorem taylor_coeff_top {f : Polynomial A} {e : ℕ} (hf : f.natDegree ≤ e + 1) (r : A) :
    (Polynomial.taylor r f).coeff (e + 1) = f.coeff (e + 1) := by
  rw [Polynomial.taylor_coeff]
  have hd : (Polynomial.hasseDeriv (e + 1) f).natDegree ≤ 0 :=
    (Polynomial.natDegree_hasseDeriv_le f (e + 1)).trans (by omega)
  rw [Polynomial.eq_C_of_natDegree_le_zero hd, Polynomial.eval_C, Polynomial.hasseDeriv_coeff]
  simp

theorem taylor_coeff_subtop {f : Polynomial A} {e : ℕ} (hf : f.natDegree ≤ e + 1) (r : A) :
    (Polynomial.taylor r f).coeff e = f.coeff e + ((e + 1 : ℕ) : A) * r * f.coeff (e + 1) := by
  rw [Polynomial.taylor_coeff]
  have hd : (Polynomial.hasseDeriv e f).natDegree ≤ 1 :=
    (Polynomial.natDegree_hasseDeriv_le f e).trans (by omega)
  rw [Polynomial.eq_X_add_C_of_natDegree_le_one hd]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.hasseDeriv_coeff]
  rw [show 1 + e = e + 1 by omega, Nat.choose_succ_self_right, zero_add, Nat.choose_self]
  push_cast
  ring

theorem taylor_coeff_above {f : Polynomial A} {e k : ℕ} (hf : f.natDegree ≤ e + 1)
    (hk : e + 1 < k) (r : A) : (Polynomial.taylor r f).coeff k = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Polynomial.natDegree_taylor]; omega)

end Taylor

theorem coeff_natCast_mul_C_mul (e : ℕ) (u : ℂ) (x : MvPolynomial (Fin 3) ℂ)
    (n : Fin 3 →₀ ℕ) :
    (((e : ℕ) : MvPolynomial (Fin 3) ℂ) * C u * x).coeff n = (e : ℂ) * u * x.coeff n := by
  rw [← map_natCast (C : ℂ →+* MvPolynomial (Fin 3) ℂ), ← C_mul, coeff_C_mul]

theorem finSuccEquiv_C_mul (c : ℂ) (P : MvPolynomial (Fin 4) ℂ) :
    MvPolynomial.finSuccEquiv ℂ 3 (C c * P) = Polynomial.C (MvPolynomial.C c : MvPolynomial (Fin 3) ℂ) * MvPolynomial.finSuccEquiv ℂ 3 P := by
  rw [map_mul]
  congr 1
  simp [MvPolynomial.finSuccEquiv_apply]

/-- Top and sub-top `X₀`-coefficients of an arbitrary translate `g · P` with
`degreeOf 0 P = e + 1`, at an `(X₁,X₂,X₃)`-exponent `n`: the top coefficient is multiplied by
`w^n`, and the sub-top one picks up `(e+1) u w^n` times the top coefficient. -/
theorem coeff_translatePoly_top_subtop (g : GaGm3Elem) {P : MvPolynomial (Fin 4) ℂ} {e : ℕ}
    (hP : P.degreeOf 0 = e + 1) (n : Fin 3 →₀ ℕ) :
    (translatePoly g P).coeff (Finsupp.cons (e + 1) n) =
        (∏ i : Fin 3, (g.w i : ℂ) ^ (n i)) * P.coeff (Finsupp.cons (e + 1) n) ∧
      (translatePoly g P).coeff (Finsupp.cons e n) =
        (∏ i : Fin 3, (g.w i : ℂ) ^ (n i)) *
          (P.coeff (Finsupp.cons e n) + ((e + 1 : ℕ) : ℂ) * g.u * P.coeff (Finsupp.cons (e + 1) n)) := by
  set R := translatePoly (scale g.w) P with hR
  have hg : translatePoly g P = translatePoly (shift g.u) R := by
    rw [hR, ← translatePoly_mul_apply, ← scale_mul_shift]
  have hRdeg : (MvPolynomial.finSuccEquiv ℂ 3 R).natDegree ≤ e + 1 := by
    rw [MvPolynomial.natDegree_finSuccEquiv, hR, degreeOf_translatePoly_eq, hP]
  have hRc : ∀ k, R.coeff (Finsupp.cons k n) =
      (∏ i : Fin 3, (g.w i : ℂ) ^ (n i)) * P.coeff (Finsupp.cons k n) := by
    intro k
    rw [hR, coeff_translatePoly_scale, wpow_cons]
  constructor
  · rw [hg, ← finSuccEquiv_coeff_coeff, finSuccEquiv_translatePoly_shift, taylor_coeff_top hRdeg,
      finSuccEquiv_coeff_coeff, hRc]
  · rw [hg, ← finSuccEquiv_coeff_coeff, finSuccEquiv_translatePoly_shift,
      taylor_coeff_subtop hRdeg]
    have hadd : ((MvPolynomial.finSuccEquiv ℂ 3 R).coeff e +
        ((e + 1 : ℕ) : MvPolynomial (Fin 3) ℂ) * C g.u * (MvPolynomial.finSuccEquiv ℂ 3 R).coeff (e + 1)).coeff n
        = ((MvPolynomial.finSuccEquiv ℂ 3 R).coeff e).coeff n +
          (((e + 1 : ℕ) : MvPolynomial (Fin 3) ℂ) * C g.u * (MvPolynomial.finSuccEquiv ℂ 3 R).coeff (e + 1)).coeff n := by
      simp
    rw [hadd, coeff_natCast_mul_C_mul, finSuccEquiv_coeff_coeff, finSuccEquiv_coeff_coeff, hRc, hRc]
    ring

/-- **The gem.** If `g · Q = c Q` and `Q` genuinely involves `X₀`, then `g.u = 0`, whatever the
torus part of `g` is. -/
theorem u_eq_zero_of_translatePoly_eq_C_mul {g : GaGm3Elem} {Q : MvPolynomial (Fin 4) ℂ} {c : ℂ}
    (hQ : 1 ≤ Q.degreeOf 0) (h : translatePoly g Q = C c * Q) : g.u = 0 := by
  obtain ⟨e, he⟩ : ∃ e, Q.degreeOf 0 = e + 1 := ⟨Q.degreeOf 0 - 1, by omega⟩
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    simp at he
  have hlead : (MvPolynomial.finSuccEquiv ℂ 3 Q).coeff (e + 1) ≠ 0 := by
    have hnd : (MvPolynomial.finSuccEquiv ℂ 3 Q).natDegree = e + 1 := by rw [MvPolynomial.natDegree_finSuccEquiv, he]
    rw [← hnd]
    refine Polynomial.leadingCoeff_ne_zero.mpr ?_
    exact (EmbeddingLike.map_ne_zero_iff).mpr hQ0
  obtain ⟨n, hn⟩ := MvPolynomial.ne_zero_iff.mp hlead
  rw [MvPolynomial.finSuccEquiv_coeff_coeff] at hn
  obtain ⟨htop, hsub⟩ := coeff_translatePoly_top_subtop g he n
  rw [h, coeff_C_mul] at htop hsub
  set ω := ∏ i : Fin 3, (g.w i : ℂ) ^ (n i)
  have hω : ω = c := by
    have := htop
    exact (mul_right_cancel₀ hn this).symm
  rw [hω] at hsub
  have hc : c ≠ 0 := by
    rw [← hω]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (g.w i).ne_zero)
  have h2 : c * (((e + 1 : ℕ) : ℂ) * g.u * Q.coeff (Finsupp.cons (e + 1) n)) = 0 := by
    linear_combination -hsub
  have he1 : ((e + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero e
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 hc
  · rcases mul_eq_zero.mp h3 with h4 | h4
    · rcases mul_eq_zero.mp h4 with h5 | h5
      · exact absurd h5 he1
      · exact h5
    · exact absurd h4 hn

/-! ## S3b: ideal stabilizers -/

/-- Translation by `g` as a ring homomorphism (for `Ideal.map`). -/
noncomputable def trHom (g : GaGm3Elem) : MvPolynomial (Fin 4) ℂ →+* MvPolynomial (Fin 4) ℂ :=
  (translatePoly g).toRingEquiv.toRingHom

theorem trHom_apply (g : GaGm3Elem) (P : MvPolynomial (Fin 4) ℂ) :
    trHom g P = translatePoly g P := rfl

theorem trHom_one : trHom 1 = RingHom.id _ := by
  refine RingHom.ext (fun P => ?_)
  rw [trHom_apply, translatePoly_one]
  rfl

theorem trHom_mul (g h : GaGm3Elem) : trHom (g * h) = (trHom h).comp (trHom g) := by
  refine RingHom.ext (fun P => ?_)
  rw [RingHom.comp_apply, trHom_apply, trHom_apply, trHom_apply, translatePoly_mul_apply]

/-- The stabilizer of an ideal under the translation action of `𝔾_a × 𝔾_m³`. -/
noncomputable def idealStabilizer (I : Ideal (MvPolynomial (Fin 4) ℂ)) : Subgroup GaGm3Elem where
  carrier := {g | I.map (trHom g) = I}
  one_mem' := by
    change I.map (trHom 1) = I
    rw [trHom_one, Ideal.map_id]
  mul_mem' := by
    intro g h hg hh
    change I.map (trHom g) = I at hg
    change I.map (trHom h) = I at hh
    change I.map (trHom (g * h)) = I
    rw [trHom_mul, ← Ideal.map_map, hg, hh]
  inv_mem' := by
    intro g hg
    change I.map (trHom g) = I at hg
    change I.map (trHom g⁻¹) = I
    conv_lhs => rw [← hg]
    rw [Ideal.map_map, ← trHom_mul, mul_inv_cancel, trHom_one, Ideal.map_id]

theorem mem_idealStabilizer_iff {I : Ideal (MvPolynomial (Fin 4) ℂ)} {g : GaGm3Elem} :
    g ∈ idealStabilizer I ↔ I.map (trHom g) = I := Iff.rfl

theorem translatePoly_mem_of_mem_stabilizer {I : Ideal (MvPolynomial (Fin 4) ℂ)} {g : GaGm3Elem}
    (hg : g ∈ idealStabilizer I) {P : MvPolynomial (Fin 4) ℂ} (hP : P ∈ I) :
    translatePoly g P ∈ I := by
  rw [← mem_idealStabilizer_iff.mp hg]
  exact Ideal.mem_map_of_mem (trHom g) hP

/-- Two translates of `I` agree iff the quotient element stabilizes `I`. -/
theorem mul_inv_mem_stabilizer_of_map_eq {I : Ideal (MvPolynomial (Fin 4) ℂ)} {g h : GaGm3Elem}
    (hgh : I.map (trHom g) = I.map (trHom h)) : g * h⁻¹ ∈ idealStabilizer I := by
  rw [mem_idealStabilizer_iff, trHom_mul, ← Ideal.map_map, hgh, Ideal.map_map, ← trHom_mul,
    mul_inv_cancel, trHom_one, Ideal.map_id]

theorem map_trHom_mul_of_mem_stabilizer {I : Ideal (MvPolynomial (Fin 4) ℂ)} {s : GaGm3Elem}
    (hs : s ∈ idealStabilizer I) (g : GaGm3Elem) :
    I.map (trHom (s * g)) = I.map (trHom g) := by
  rw [trHom_mul, ← Ideal.map_map, mem_idealStabilizer_iff.mp hs]

theorem map_span_singleton_trHom (g : GaGm3Elem) (Q : MvPolynomial (Fin 4) ℂ) :
    (Ideal.span {Q}).map (trHom g) = Ideal.span {translatePoly g Q} := by
  rw [Ideal.map_span, Set.image_singleton, trHom_apply]

/-- Stabilizing a principal ideal means being an eigenvector up to a nonzero constant. -/
theorem exists_C_of_mem_stabilizer_span {g : GaGm3Elem} {Q : MvPolynomial (Fin 4) ℂ}
    (hg : g ∈ idealStabilizer (Ideal.span {Q})) :
    ∃ c : ℂ, c ≠ 0 ∧ translatePoly g Q = C c * Q := by
  have h' : Ideal.span {translatePoly g Q} = Ideal.span {Q} := by
    rw [← map_span_singleton_trHom]
    exact hg
  obtain ⟨v, hv⟩ := (Ideal.span_singleton_eq_span_singleton.mp h').symm
  obtain ⟨r, hr, hrv⟩ := (isUnit_iff_eq_C_of_isReduced).mp v.isUnit
  refine ⟨r, hr.ne_zero, ?_⟩
  rw [← hv, hrv, mul_comm]

theorem mem_stabilizer_span_of_eq_C_mul {g : GaGm3Elem} {Q : MvPolynomial (Fin 4) ℂ} {c : ℂ}
    (hc : c ≠ 0) (h : translatePoly g Q = C c * Q) : g ∈ idealStabilizer (Ideal.span {Q}) := by
  rw [mem_idealStabilizer_iff, map_span_singleton_trHom, h]
  exact Ideal.span_singleton_mul_left_unit ((Ne.isUnit hc).map (C : ℂ →+* MvPolynomial (Fin 4) ℂ)) Q

theorem mem_stabilizer_span_iff {g : GaGm3Elem} {Q : MvPolynomial (Fin 4) ℂ} :
    g ∈ idealStabilizer (Ideal.span {Q}) ↔ ∃ c : ℂ, c ≠ 0 ∧ translatePoly g Q = C c * Q :=
  ⟨exists_C_of_mem_stabilizer_span, fun ⟨_, hc, h⟩ => mem_stabilizer_span_of_eq_C_mul hc h⟩

/-- **Principal `X₀`-rigidity (the gem).** Every element of the stabilizer of `(Q)` has
additive part `0` as soon as `Q` involves `X₀`, regardless of its torus part. -/
theorem u_eq_zero_of_mem_principal_stabilizer_posX0 {Q : MvPolynomial (Fin 4) ℂ}
    (hQ : 1 ≤ Q.degreeOf 0) {g : GaGm3Elem} (hg : g ∈ idealStabilizer (Ideal.span {Q})) :
    g.u = 0 := by
  obtain ⟨c, -, h⟩ := exists_C_of_mem_stabilizer_span hg
  exact u_eq_zero_of_translatePoly_eq_C_mul hQ h

/-- Elements of the stabilizer of `(Q)` are determined by their torus part. -/
theorem principal_stabilizer_unique_u {Q : MvPolynomial (Fin 4) ℂ} (hQ : 1 ≤ Q.degreeOf 0)
    {g h : GaGm3Elem} (hg : g ∈ idealStabilizer (Ideal.span {Q}))
    (hh : h ∈ idealStabilizer (Ideal.span {Q})) (hw : g.w = h.w) : g.u = h.u ∧ g = h := by
  have hgu := u_eq_zero_of_mem_principal_stabilizer_posX0 hQ hg
  have hhu := u_eq_zero_of_mem_principal_stabilizer_posX0 hQ hh
  exact ⟨by rw [hgu, hhu], GaGm3Elem.ext (by rw [hgu, hhu]) hw⟩

/-! ## S3c: the general `X₀`-dichotomy -/

@[simp] theorem shift_u (u : ℂ) : (shift u).u = u := rfl
@[simp] theorem shift_w (u : ℂ) : (shift u).w = 1 := rfl
@[simp] theorem scale_u (w : Fin 3 → ℂˣ) : (scale w).u = 0 := rfl
@[simp] theorem scale_w (w : Fin 3 → ℂˣ) : (scale w).w = w := rfl

theorem prod_one_pow (n : Fin 3 →₀ ℕ) :
    (∏ i : Fin 3, (((1 : Fin 3 → ℂˣ) i : ℂˣ) : ℂ) ^ (n i)) = 1 := by
  simp

/-- One finite difference `Δ_u P = P(X₀ + u, …) - P` with `u ≠ 0` is nonzero and drops the
`X₀`-degree. -/
theorem shift_sub_ne_zero_and_degreeOf_le {u : ℂ} (hu : u ≠ 0) {P : MvPolynomial (Fin 4) ℂ}
    {e : ℕ} (hP : P.degreeOf 0 = e + 1) :
    translatePoly (shift u) P - P ≠ 0 ∧ (translatePoly (shift u) P - P).degreeOf 0 ≤ e := by
  have hP0 : P ≠ 0 := by
    rintro rfl
    simp at hP
  have hlead : (MvPolynomial.finSuccEquiv ℂ 3 P).coeff (e + 1) ≠ 0 := by
    have hnd : (MvPolynomial.finSuccEquiv ℂ 3 P).natDegree = e + 1 := by
      rw [MvPolynomial.natDegree_finSuccEquiv, hP]
    rw [← hnd]
    exact Polynomial.leadingCoeff_ne_zero.mpr ((EmbeddingLike.map_ne_zero_iff).mpr hP0)
  have hts := fun n => coeff_translatePoly_top_subtop (shift u) hP n
  simp only [shift_u, shift_w, prod_one_pow, one_mul] at hts
  constructor
  · obtain ⟨n, hn⟩ := MvPolynomial.ne_zero_iff.mp hlead
    rw [MvPolynomial.finSuccEquiv_coeff_coeff] at hn
    intro h0
    rw [sub_eq_zero] at h0
    have := congrArg (fun p => p.coeff (Finsupp.cons e n)) h0
    simp only [(hts n).2] at this
    have he1 : ((e + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero e
    have h2 : ((e + 1 : ℕ) : ℂ) * u * P.coeff (Finsupp.cons (e + 1) n) = 0 := by
      linear_combination this
    exact mul_ne_zero (mul_ne_zero he1 hu) hn h2
  · have hle : (translatePoly (shift u) P - P).degreeOf 0 ≤ e + 1 := by
      refine (degreeOf_sub_le _ _ _).trans ?_
      rw [degreeOf_translatePoly_eq, hP, max_self]
    rw [← Nat.lt_succ_iff, degreeOf_lt_iff (Nat.succ_pos e)]
    intro m hm
    have hm1 : m 0 ≤ e + 1 := (monomial_le_degreeOf 0 hm).trans hle
    rcases Nat.lt_or_ge (m 0) (e + 1) with h | h
    · exact h
    · exfalso
      have hm0 : m 0 = e + 1 := le_antisymm hm1 h
      have hmc : m = Finsupp.cons (e + 1) (Finsupp.tail m) := by
        rw [← hm0, Finsupp.cons_tail]
      rw [mem_support_iff, hmc, coeff_sub, (hts _).1, sub_self] at hm
      exact hm rfl

/-- Repeated finite differences stay in any ideal stabilized by `(u, 1, 1, 1)`. -/
theorem iterate_shift_sub_mem {I : Ideal (MvPolynomial (Fin 4) ℂ)} {u : ℂ}
    (hI : shift u ∈ idealStabilizer I) (k : ℕ) {P : MvPolynomial (Fin 4) ℂ} (hP : P ∈ I) :
    (fun R => translatePoly (shift u) R - R)^[k] P ∈ I := by
  induction k with
  | zero => exact hP
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact I.sub_mem (translatePoly_mem_of_mem_stabilizer hI ih) ih

/-- **General ideal `X₀`-dichotomy.** If some `(u, 1, 1, 1)` with `u ≠ 0` stabilizes `I`, then
every nonzero `P ∈ I` yields a nonzero `X₀`-free `Q ∈ I` with all partial degrees bounded by
those of `P` (discrete analogue of the `D_W`-stable case). -/
theorem ideal_stabilizer_x0_dichotomy {I : Ideal (MvPolynomial (Fin 4) ℂ)} {u : ℂ} (hu : u ≠ 0)
    (hI : shift u ∈ idealStabilizer I) {P : MvPolynomial (Fin 4) ℂ} (hP : P ∈ I) (hP0 : P ≠ 0) :
    ∃ Q ∈ I, Q ≠ 0 ∧ Q.degreeOf 0 = 0 ∧ ∀ i, Q.degreeOf i ≤ P.degreeOf i := by
  induction hd : P.degreeOf 0 using Nat.strong_induction_on generalizing P with
  | _ d ih =>
    rcases d with _ | e
    · exact ⟨P, hP, hP0, hd, fun _ => le_rfl⟩
    · obtain ⟨hne, hdeg⟩ := shift_sub_ne_zero_and_degreeOf_le hu hd
      obtain ⟨Q, hQI, hQ0, hQd, hQle⟩ :=
        ih _ (Nat.lt_succ_of_le hdeg) (I.sub_mem (translatePoly_mem_of_mem_stabilizer hI hP) hP)
          hne rfl
      refine ⟨Q, hQI, hQ0, hQd, fun i => (hQle i).trans ?_⟩
      refine (degreeOf_sub_le _ _ _).trans ?_
      rw [degreeOf_translatePoly_eq, max_self]

/-! ## S1b: the lattice `Γ = ℤ (1,0) + ℤ (0,τ)` inside `G` -/

/-- `exp z` as a unit. -/
noncomputable def expUnit (z : ℂ) : ℂˣ := Units.mk0 (Complex.exp z) (Complex.exp_ne_zero z)

@[simp] theorem expUnit_val (z : ℂ) : (expUnit z : ℂ) = Complex.exp z := rfl

/-- The lattice element `φ(k₁, k₂ τ) = (k₁, e^{a(k₁+k₂τ)}, e^{b(k₁+k₂τ)}, e^{γ k₂ τ}) ∈ G`. -/
noncomputable def gridElem (a b γ τ : ℂ) (k₁ k₂ : ℤ) : GaGm3Elem :=
  ⟨(k₁ : ℂ), ![expUnit (a * ((k₁ : ℂ) + (k₂ : ℂ) * τ)), expUnit (b * ((k₁ : ℂ) + (k₂ : ℂ) * τ)),
    expUnit (γ * ((k₂ : ℂ) * τ))]⟩

@[simp] theorem gridElem_u (a b γ τ : ℂ) (k₁ k₂ : ℤ) : (gridElem a b γ τ k₁ k₂).u = k₁ := rfl

theorem gridElem_add (a b γ τ : ℂ) (k₁ k₂ l₁ l₂ : ℤ) :
    gridElem a b γ τ (k₁ + l₁) (k₂ + l₂) = gridElem a b γ τ k₁ k₂ * gridElem a b γ τ l₁ l₂ := by
  apply GaGm3Elem.ext
  · simp
  · funext i
    apply Units.ext
    fin_cases i <;>
      simp [gridElem, ← Complex.exp_add] <;> ring_nf

theorem gridElem_zero (a b γ τ : ℂ) : gridElem a b γ τ 0 0 = 1 := by
  apply GaGm3Elem.ext
  · simp
  · funext i
    apply Units.ext
    fin_cases i <;> simp [gridElem]

/-- `(k₁, k₂) ↦ φ(k₁, k₂ τ)` is a group homomorphism `ℤ² → G`. -/
noncomputable def gridHom (a b γ τ : ℂ) : Multiplicative (ℤ × ℤ) →* GaGm3Elem where
  toFun k := gridElem a b γ τ (Multiplicative.toAdd k).1 (Multiplicative.toAdd k).2
  map_one' := gridElem_zero a b γ τ
  map_mul' _ _ := gridElem_add a b γ τ _ _ _ _

theorem gridElem_sub (a b γ τ : ℂ) (k₁ k₂ l₁ l₂ : ℤ) :
    gridElem a b γ τ k₁ k₂ * (gridElem a b γ τ l₁ l₂)⁻¹ = gridElem a b γ τ (k₁ - l₁) (k₂ - l₂) := by
  rw [mul_inv_eq_iff_eq_mul, ← gridElem_add]
  congr 1 <;> ring

/-- The orbit of the identity point `(0, 1, 1, 1)` is the lattice `gridPoint`. -/
theorem gridElem_smul_base (a b γ τ : ℂ) (k₁ k₂ : ℕ) :
    gridElem a b γ τ k₁ k₂ • ![0, 1, 1, 1] = gridPoint a b γ τ k₁ k₂ := by
  rw [gaGm3_smul_def]
  funext i
  fin_cases i <;> simp [gridElem, gridPoint]

/-- Translating a lattice point by a lattice element adds the indices. -/
theorem gridElem_smul_gridPoint (a b γ τ : ℂ) (k₁ k₂ l₁ l₂ : ℕ) :
    gridElem a b γ τ l₁ l₂ • gridPoint a b γ τ k₁ k₂ = gridPoint a b γ τ (k₁ + l₁) (k₂ + l₂) := by
  rw [gaGm3_smul_def]
  funext i
  fin_cases i <;> simp [gridElem, gridPoint, ← Complex.exp_add] <;> ring_nf

/-- **Jets transport along the lattice.** The `t`-th `D_W`-derivative of the translate
`φ(l) · P` at `φ(k)` is that of `P` at `φ(k + l)`: vanishing conditions on a grid move with
the translation. -/
theorem eval_iterate_dW_translate_gridPoint (a b γ τ : ℂ) (P : MvPolynomial (Fin 4) ℂ)
    (t k₁ k₂ l₁ l₂ : ℕ) :
    eval (gridPoint a b γ τ k₁ k₂) ((⇑(dW γ))^[t] (translatePoly (gridElem a b γ τ l₁ l₂) P)) =
      eval (gridPoint a b γ τ (k₁ + l₁) (k₂ + l₂)) ((⇑(dW γ))^[t] P) := by
  rw [iterate_dW_translatePoly_comm, eval_translatePoly, gridElem_smul_gridPoint]

/-! ## S4a: distinct translates of a principal ideal -/

/-- **Additive part forces distinct translates.** If `Q` involves `X₀`, two lattice translates
of `(Q)` with different `k₁` are different ideals (no hypothesis on `a, b, γ, τ`). -/
theorem principal_posX0_translates_ne {Q : MvPolynomial (Fin 4) ℂ} (hQ : 1 ≤ Q.degreeOf 0)
    (a b γ τ : ℂ) {k₁ k₁' : ℤ} (hk : k₁ ≠ k₁') (k₂ k₂' : ℤ) :
    (Ideal.span {Q}).map (trHom (gridElem a b γ τ k₁ k₂)) ≠
      (Ideal.span {Q}).map (trHom (gridElem a b γ τ k₁' k₂')) := by
  intro h
  have hm := mul_inv_mem_stabilizer_of_map_eq h
  rw [gridElem_sub] at hm
  have hu := u_eq_zero_of_mem_principal_stabilizer_posX0 hQ hm
  rw [gridElem_u] at hu
  apply hk
  have : ((k₁ - k₁' : ℤ) : ℂ) = 0 := hu
  exact sub_eq_zero.mp (by exact_mod_cast this)

/-- A lattice element in the stabilizer of `(Q)` has `l₁ = 0` when `Q` involves `X₀`. -/
theorem principal_posX0_stabilizer_l1_eq_zero {Q : MvPolynomial (Fin 4) ℂ}
    (hQ : 1 ≤ Q.degreeOf 0) {a b γ τ : ℂ} {l₁ l₂ : ℤ}
    (h : gridElem a b γ τ l₁ l₂ ∈ idealStabilizer (Ideal.span {Q})) : l₁ = 0 := by
  have hu := u_eq_zero_of_mem_principal_stabilizer_posX0 hQ h
  rw [gridElem_u] at hu
  exact_mod_cast hu

/-- **`S` pairwise distinct translates.** -/
theorem card_principal_posX0_translates_ge_S {Q : MvPolynomial (Fin 4) ℂ}
    (hQ : 1 ≤ Q.degreeOf 0) (a b γ τ : ℂ) (S : ℕ) :
    ((range S).image fun k₁ : ℕ =>
        (Ideal.span {Q}).map (trHom (gridElem a b γ τ k₁ 0))).card = S := by
  rw [Finset.card_image_of_injOn, card_range]
  intro k _ k' _ h
  by_contra hne
  exact principal_posX0_translates_ne hQ a b γ τ (by exact_mod_cast hne) 0 0 h

/-- For irreducible `Q` involving `X₀`, lattice translates with different `k₁` are relatively
prime (no common non-unit factor). This is `IsRelPrime`, not comaximality: for
`Q = X₀ X₁ - 1` a translate and `Q` have common zeros. -/
theorem isRelPrime_translates_of_irreducible {Q : MvPolynomial (Fin 4) ℂ} (hirr : Irreducible Q)
    (hQ : 1 ≤ Q.degreeOf 0) (a b γ τ : ℂ) {k₁ k₁' : ℤ} (hk : k₁ ≠ k₁') (k₂ k₂' : ℤ) :
    IsRelPrime (translatePoly (gridElem a b γ τ k₁ k₂) Q)
      (translatePoly (gridElem a b γ τ k₁' k₂') Q) := by
  have hi : ∀ g, Irreducible (translatePoly g Q) := fun g =>
    (MulEquiv.irreducible_iff (translatePoly g).toMulEquiv).mpr hirr
  rw [(hi _).isRelPrime_iff_not_dvd]
  intro hdvd
  have hass := (hi _).associated_of_dvd (hi _) hdvd
  apply principal_posX0_translates_ne hQ a b γ τ hk k₂ k₂'
  rw [map_span_singleton_trHom, map_span_singleton_trHom]
  exact Ideal.span_singleton_eq_span_singleton.mpr hass

/-- **`S²` pairwise distinct translates** when no lattice element `(0, l₂)`, `0 < |l₂| < S`,
stabilizes `(Q)`. -/
theorem card_principal_posX0_translates_eq_sq {Q : MvPolynomial (Fin 4) ℂ}
    (hQ : 1 ≤ Q.degreeOf 0) (a b γ τ : ℂ) (S : ℕ)
    (hno : ∀ l₂ : ℤ, l₂ ≠ 0 → |l₂| < S →
      gridElem a b γ τ 0 l₂ ∉ idealStabilizer (Ideal.span {Q})) :
    ((range S ×ˢ range S).image fun k : ℕ × ℕ =>
        (Ideal.span {Q}).map (trHom (gridElem a b γ τ k.1 k.2))).card = S ^ 2 := by
  rw [Finset.card_image_of_injOn, card_product, card_range, sq]
  rintro ⟨k₁, k₂⟩ hk ⟨k₁', k₂'⟩ hk' h
  simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hk hk'
  simp only at h
  by_cases h1 : k₁ = k₁'
  · subst h1
    by_contra hne
    have h2 : k₂ ≠ k₂' := fun h2 => hne (by rw [h2])
    have hm := mul_inv_mem_stabilizer_of_map_eq h
    rw [gridElem_sub, sub_self] at hm
    refine hno ((k₂ : ℤ) - k₂') (sub_ne_zero.mpr (by exact_mod_cast h2)) ?_ hm
    rw [abs_lt]
    constructor <;> omega
  · exact absurd h (principal_posX0_translates_ne hQ a b γ τ (by exact_mod_cast h1) _ _)

/-! ## S4b: injectivity of the `(X₁, X₂)`-projection on the whole lattice -/

/-- **`(k₁, k₂) ↦ (e^{a(k₁+k₂τ)}, e^{b(k₁+k₂τ)})` is injective on `ℤ²`** when `a, b` are
`ℚ`-independent and `τ ∉ ℚ`. -/
theorem torus12_injective_on_int_grid {a b τ : ℂ} (hab : LinearIndependent ℚ ![a, b])
    (hτ : ¬ ∃ q : ℚ, τ = (q : ℂ)) :
    Function.Injective (fun k : ℤ × ℤ =>
      (Complex.exp (a * ((k.1 : ℂ) + (k.2 : ℂ) * τ)), Complex.exp (b * ((k.1 : ℂ) + (k.2 : ℂ) * τ)))) := by
  rintro ⟨k₁, k₂⟩ ⟨k₁', k₂'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h1
  obtain ⟨n', hn'⟩ := Complex.exp_eq_exp_iff_exists_int.mp h2
  set δ : ℂ := ((k₁ - k₁' : ℤ) : ℂ) + ((k₂ - k₂' : ℤ) : ℂ) * τ with hδ
  have ea : a * δ = (n : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hδ]; push_cast; linear_combination hn
  have eb : b * δ = (n' : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hδ]; push_cast; linear_combination hn'
  have hδ0 : δ = 0 := by
    by_contra hδ0
    have hrel : ((n' : ℂ) * a - (n : ℂ) * b) * δ = 0 := by
      linear_combination (n' : ℂ) * ea - (n : ℂ) * eb
    have hrel' : (n' : ℂ) * a - (n : ℂ) * b = 0 := (mul_eq_zero.mp hrel).resolve_right hδ0
    have hpair := (LinearIndependent.pair_iff.mp hab) (n' : ℚ) (-(n : ℚ)) (by
      simp only [Rat.smul_def]
      push_cast
      linear_combination hrel')
    have hn0 : n = 0 := by
      have : (n : ℚ) = 0 := by linarith [hpair.2]
      exact_mod_cast this
    rw [hn0] at ea
    have ha0 : a = 0 := by
      have : a * δ = 0 := by simpa using ea
      exact (mul_eq_zero.mp this).resolve_right hδ0
    exact (by simpa using hab.ne_zero 0 : a ≠ 0) ha0
  by_contra hne
  have hk : k₁ - k₁' ≠ 0 ∨ k₂ - k₂' ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (Prod.ext (by simp; omega) (by simp; omega))
  exact lattice_sum_ne_zero hτ hk hδ0

/-! ## S4c: torus-type stabilizers of `(Q)` force a rank-one exponent pattern -/

/-- Exponent difference of two monomials in the torus coordinates `(X₁, X₂, X₃)`. -/
def supportDiff (m m' : Fin 4 →₀ ℕ) : Fin 3 → ℤ := fun j => (m j.succ : ℤ) - (m' j.succ : ℤ)

theorem gridElem_w0 (a b γ τ : ℂ) (k₁ k₂ : ℤ) :
    (gridElem a b γ τ k₁ k₂).w 0 = expUnit (a * ((k₁ : ℂ) + (k₂ : ℂ) * τ)) := rfl
theorem gridElem_w1 (a b γ τ : ℂ) (k₁ k₂ : ℤ) :
    (gridElem a b γ τ k₁ k₂).w 1 = expUnit (b * ((k₁ : ℂ) + (k₂ : ℂ) * τ)) := rfl
theorem gridElem_w2 (a b γ τ : ℂ) (k₁ k₂ : ℤ) :
    (gridElem a b γ τ k₁ k₂).w 2 = expUnit (γ * ((k₂ : ℂ) * τ)) := rfl

theorem wpow_gridElem_zero (a b γ τ : ℂ) (l₂ : ℤ) (m : Fin 4 →₀ ℕ) :
    wpow (gridElem a b γ τ 0 l₂).w m =
      Complex.exp ((l₂ : ℂ) * τ * ((m 1 : ℂ) * a + (m 2 : ℂ) * b + (m 3 : ℂ) * γ)) := by
  have h3 : (Fin.succ (2 : Fin 3)) = (3 : Fin 4) := rfl
  rw [wpow, Fin.prod_univ_three, gridElem_w0, gridElem_w1, gridElem_w2, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, h3, expUnit_val, expUnit_val, expUnit_val, ← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem gridElem_zero_eq_scale (a b γ τ : ℂ) (l₂ : ℤ) :
    gridElem a b γ τ 0 l₂ = scale (gridElem a b γ τ 0 l₂).w := by
  apply GaGm3Elem.ext
  · simp
  · rfl

/-- **Rank-one exponent pattern.** If `a, b, γ` are `ℚ`-independent, `τ ≠ 0`, and a lattice
element `(0, l₂)` with `l₂ ≠ 0` stabilizes `(Q)`, then any two exponent differences of
monomials of `Q` in `(X₁, X₂, X₃)` are `ℤ`-proportional: the torus exponents of `Q` lie on one
line. (By `principal_posX0_stabilizer_l1_eq_zero`, `l₁ = 0` is automatic when `Q` involves
`X₀`.) -/
theorem support_diff_proportional_of_torus_stabilizer {a b γ τ : ℂ}
    (h3 : LinearIndependent ℚ ![a, b, γ]) (hτ0 : τ ≠ 0) {l₂ : ℤ} (hl : l₂ ≠ 0)
    {Q : MvPolynomial (Fin 4) ℂ} (hst : gridElem a b γ τ 0 l₂ ∈ idealStabilizer (Ideal.span {Q}))
    {m₁ m₂ m₃ m₄ : Fin 4 →₀ ℕ} (h1 : m₁ ∈ Q.support) (h2 : m₂ ∈ Q.support)
    (h3' : m₃ ∈ Q.support) (h4 : m₄ ∈ Q.support) :
    ∃ r r' : ℤ, (r ≠ 0 ∨ r' ≠ 0) ∧ r • supportDiff m₁ m₂ = r' • supportDiff m₃ m₄ := by
  obtain ⟨c, -, hc⟩ := exists_C_of_mem_stabilizer_span hst
  have heig : ∀ m ∈ Q.support, wpow (gridElem a b γ τ 0 l₂).w m = c := by
    intro m hm
    have := congrArg (fun P => P.coeff m) hc
    rw [gridElem_zero_eq_scale, coeff_translatePoly_scale, coeff_C_mul] at this
    exact mul_right_cancel₀ (mem_support_iff.mp hm) this
  have hone : ∀ m m', m ∈ Q.support → m' ∈ Q.support →
      Complex.exp ((l₂ : ℂ) * τ * (((supportDiff m m' 0 : ℤ) : ℂ) * a +
        ((supportDiff m m' 1 : ℤ) : ℂ) * b + ((supportDiff m m' 2 : ℤ) : ℂ) * γ)) = 1 := by
    intro m m' hm hm'
    have e := (heig m hm).trans (heig m' hm').symm
    rw [wpow_gridElem_zero, wpow_gridElem_zero] at e
    have : (l₂ : ℂ) * τ * (((supportDiff m m' 0 : ℤ) : ℂ) * a +
        ((supportDiff m m' 1 : ℤ) : ℂ) * b + ((supportDiff m m' 2 : ℤ) : ℂ) * γ) =
        (l₂ : ℂ) * τ * ((m 1 : ℂ) * a + (m 2 : ℂ) * b + (m 3 : ℂ) * γ) -
          (l₂ : ℂ) * τ * ((m' 1 : ℂ) * a + (m' 2 : ℂ) * b + (m' 3 : ℂ) * γ) := by
      simp only [supportDiff]
      push_cast
      ring
    rw [this, Complex.exp_sub, e, div_self (Complex.exp_ne_zero _)]
  by_contra hcon
  push Not at hcon
  have hnn' : ∀ r r' : ℤ, r • supportDiff m₁ m₂ = r' • supportDiff m₃ m₄ → r = 0 ∧ r' = 0 := by
    intro r r' h
    by_contra hne
    exact hcon r r' (by tauto) h
  exact lattice_rank_two_mod_subtorus h3 hτ0 hnn' hl ⟨hone m₁ m₂ h1 h2, hone m₃ m₄ h3' h4⟩

/-! ## S5: O3 witnesses -/

theorem exp_I_mul_two_pi : Complex.exp (Complex.I * (((2 : ℤ) : ℂ) * (Real.pi : ℂ))) = 1 := by
  have h := PiTower.GaGm3TorusAndSubgroupZeroEstimate.exp_I_mul_pi_sq
  rw [← h, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- **O3 (torsion).** With `γ = i`, `τ = π` the lattice element `(0, 2)` stabilizes
`(X₀ - X₃)`, although `X₀ - X₃` involves `X₀`; so a nontrivial `l₂` can stabilize, and the
translates by `(k₁, k₂)` and `(k₁, k₂ + 2)` coincide: the `S²` count needs its hypothesis. -/
theorem o3_torsion_stabilizes_x0_x3_poly (a b : ℂ) :
    gridElem a b Complex.I Real.pi 0 2 ∈ idealStabilizer (Ideal.span {X 0 - X 3}) ∧
      ∀ k₁ k₂ : ℤ,
        (Ideal.span {(X 0 - X 3 : MvPolynomial (Fin 4) ℂ)}).map
            (trHom (gridElem a b Complex.I Real.pi k₁ (k₂ + 2))) =
          (Ideal.span {(X 0 - X 3 : MvPolynomial (Fin 4) ℂ)}).map
            (trHom (gridElem a b Complex.I Real.pi k₁ k₂)) := by
  have hmem : gridElem a b Complex.I Real.pi 0 2 ∈
      idealStabilizer (Ideal.span {(X 0 - X 3 : MvPolynomial (Fin 4) ℂ)}) := by
    refine mem_stabilizer_span_of_eq_C_mul one_ne_zero ?_
    rw [map_sub, translatePoly_X, translatePoly_X]
    show X 0 + C (((0 : ℤ) : ℂ)) -
        C (Complex.exp (Complex.I * (((2 : ℤ) : ℂ) * (Real.pi : ℂ)))) * X 3 = C 1 * (X 0 - X 3)
    rw [exp_I_mul_two_pi]
    simp
  refine ⟨hmem, fun k₁ k₂ => ?_⟩
  have : gridElem a b Complex.I Real.pi k₁ (k₂ + 2) =
      gridElem a b Complex.I Real.pi 0 2 * gridElem a b Complex.I Real.pi k₁ k₂ := by
    rw [← gridElem_add]
    congr 1 <;> ring
  rw [this, map_trHom_mul_of_mem_stabilizer hmem]

theorem one_le_degreeOf_zero_X0_sub_X3 :
    1 ≤ (X 0 - X 3 : MvPolynomial (Fin 4) ℂ).degreeOf 0 := by
  have hm : (Finsupp.single (0 : Fin 4) 1) ∈ (X 0 - X 3 : MvPolynomial (Fin 4) ℂ).support := by
    rw [mem_support_iff, coeff_sub, coeff_X_same, coeff_X]
    simp [Finsupp.single_eq_single_iff]
  have := monomial_le_degreeOf 0 hm
  simpa using this

/-- **O3 (`S` is sharp).** With `γ = 2i`, `τ = π` every lattice element `(0, k₂)` stabilizes
`(X₀ - X₃)`, so among the `S²` lattice translates there are exactly `S` distinct ideals: the
lower bound `card_principal_posX0_translates_ge_S` cannot be improved without a hypothesis on the
`(0, l₂)`-stabilizer. -/
theorem o3_S_translates_sharp (a b : ℂ) (S : ℕ) :
    ((range S ×ˢ range S).image fun k : ℕ × ℕ =>
        (Ideal.span {(X 0 - X 3 : MvPolynomial (Fin 4) ℂ)}).map
          (trHom (gridElem a b (2 * Complex.I) Real.pi k.1 k.2))).card = S := by
  set J := Ideal.span {(X 0 - X 3 : MvPolynomial (Fin 4) ℂ)}
  have hst : ∀ k₂ : ℤ, gridElem a b (2 * Complex.I) Real.pi 0 k₂ ∈ idealStabilizer J := by
    intro k₂
    refine mem_stabilizer_span_of_eq_C_mul one_ne_zero ?_
    rw [map_sub, translatePoly_X, translatePoly_X]
    show X 0 + C (((0 : ℤ) : ℂ)) -
        C (Complex.exp (2 * Complex.I * ((k₂ : ℂ) * (Real.pi : ℂ)))) * X 3 = C 1 * (X 0 - X 3)
    rw [Complex.exp_eq_one_iff.mpr ⟨k₂, by ring⟩]
    simp
  have hF : ∀ k₁ k₂ : ℕ, J.map (trHom (gridElem a b (2 * Complex.I) Real.pi k₁ k₂)) =
      J.map (trHom (gridElem a b (2 * Complex.I) Real.pi k₁ 0)) := by
    intro k₁ k₂
    have : gridElem a b (2 * Complex.I) Real.pi k₁ k₂ =
        gridElem a b (2 * Complex.I) Real.pi 0 k₂ * gridElem a b (2 * Complex.I) Real.pi k₁ 0 := by
      rw [← gridElem_add, zero_add, add_zero]
    rw [this, map_trHom_mul_of_mem_stabilizer (hst _)]
  have himg : ((range S ×ˢ range S).image fun k : ℕ × ℕ =>
        J.map (trHom (gridElem a b (2 * Complex.I) Real.pi k.1 k.2))) =
      (range S).image fun k₁ : ℕ => J.map (trHom (gridElem a b (2 * Complex.I) Real.pi k₁ 0)) := by
    apply Finset.Subset.antisymm
    · intro I hI
      obtain ⟨⟨k₁, k₂⟩, hk, rfl⟩ := Finset.mem_image.mp hI
      rw [Finset.mem_product] at hk
      exact Finset.mem_image.mpr ⟨k₁, hk.1, (hF k₁ k₂).symm⟩
    · intro I hI
      obtain ⟨k₁, hk, rfl⟩ := Finset.mem_image.mp hI
      exact Finset.mem_image.mpr ⟨(k₁, k₁), Finset.mem_product.mpr ⟨hk, hk⟩, hF k₁ k₁⟩
  rw [himg]
  exact card_principal_posX0_translates_ge_S one_le_degreeOf_zero_X0_sub_X3 a b _ _ S

/-- **O3 (`1 ≤ degreeOf 0` is necessary for the gem).** `(1, 1, 1, 1)` stabilizes `(X₁)`. -/
theorem o3_posX0_necessary :
    shift 1 ∈ idealStabilizer (Ideal.span {(X 1 : MvPolynomial (Fin 4) ℂ)}) ∧
      (shift 1).u ≠ 0 ∧ (X 1 : MvPolynomial (Fin 4) ℂ).degreeOf 0 = 0 := by
  refine ⟨mem_stabilizer_span_of_eq_C_mul one_ne_zero ?_, by simp, ?_⟩
  · rw [translatePoly_X]
    show C (((1 : Fin 3 → ℂˣ) 0 : ℂˣ) : ℂ) * X 1 = C 1 * X 1
    simp
  · rw [degreeOf_X]
    simp

/-- **O3 (`u ≠ 0` is necessary for the dichotomy).** The identity `(0, 1, 1, 1)` stabilizes
`(X₀)`, which contains no nonzero `X₀`-free polynomial. -/
theorem o3_dichotomy_u_ne_zero_necessary :
    shift 0 ∈ idealStabilizer (Ideal.span {(X 0 : MvPolynomial (Fin 4) ℂ)}) ∧
      ∀ Q ∈ Ideal.span {(X 0 : MvPolynomial (Fin 4) ℂ)}, Q ≠ 0 → 1 ≤ Q.degreeOf 0 := by
  refine ⟨?_, ?_⟩
  · have : shift 0 = 1 := by
      apply GaGm3Elem.ext <;> rfl
    rw [this]
    exact (idealStabilizer _).one_mem
  · intro Q hQ hQ0
    obtain ⟨R, rfl⟩ := Ideal.mem_span_singleton.mp hQ
    have hR : R ≠ 0 := by
      rintro rfl
      simp at hQ0
    rw [degreeOf_mul_eq (X_ne_zero 0) hR, degreeOf_X]
    simp

/-- **O3 (`τ ∉ ℚ` is necessary for `torus12_injective_on_int_grid`).** -/
theorem o3_torus12_tau_rational (a b : ℂ) :
    ¬ Function.Injective (fun k : ℤ × ℤ =>
      (Complex.exp (a * ((k.1 : ℂ) + (k.2 : ℂ) * 1)), Complex.exp (b * ((k.1 : ℂ) + (k.2 : ℂ) * 1)))) := by
  intro h
  have := @h (1, -1) (0, 0) (by simp)
  simp at this

/-- **O3 (`ℚ`-independence of `a, b` is necessary).** -/
theorem o3_torus12_ab_dependent (τ : ℂ) :
    ¬ Function.Injective (fun k : ℤ × ℤ =>
      (Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℂ) + (k.2 : ℂ) * τ)),
        Complex.exp (4 * Real.pi * Complex.I * ((k.1 : ℂ) + (k.2 : ℂ) * τ)))) := by
  intro h
  have h1 : Complex.exp (2 * Real.pi * Complex.I) = 1 := Complex.exp_two_pi_mul_I
  have h2 : Complex.exp (4 * Real.pi * Complex.I) = 1 :=
    Complex.exp_eq_one_iff.mpr ⟨2, by push_cast; ring⟩
  have := @h (1, 0) (0, 0) (by simp [h1, h2])
  simp at this

end PiTower.GaGm3TranslationAndStabilizer
