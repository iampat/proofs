import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.Polynomial.FieldDivision
import PiTower.Verified.GaGm3TranslationAndStabilizer
import PiTower.Verified.GaGm3TorusAndSubgroupZeroEstimate

/-!
# Codimension `≥ 2` on `𝔾_a × 𝔾_m³`: translation eigenvectors, the lattice dichotomy in all
codimensions, and `X₀`-elimination by resultants (Track R6.5E-E)

## Scope (read first)

**Neither `FrozenRound5.T_R5_five_exponentials` nor the Stage-2 targets
`GaGm3ZeroEstimateOnScaleStatement` (`ZeroEstimateGaGm3TwoVar`) and
`GaGm3JetRankOnScaleStatement` (`GaGm3BigradedHilbertAndDescent`) are proved here, and no
implication into them is proved.** No declaration of this module mentions either target, and no
new `Prop` is defined. Every theorem is unconditional: its hypotheses are conditions on
`a, b, γ, τ`, on numerical parameters, or on the polynomials and ideals in question.

## Phase-1 audit (why the codimension `2 → 4` step is not closed here)

* The descent of modules 108-110 reaches an irreducible `Q` with `1 ≤ deg₀ Q`, relatively prime
  to `D_W Q`. Going on to codimension `3, 4` requires, at each step, a component of
  `V(Q, D_W Q, …)` and a degree (Hilbert function) for it that grows linearly
  (multi-homogeneous Bézout on `(ℙ¹)⁴`). The Masser-Wüstholz and Philippon arguments do this
  with prime / unmixed ideals and their degrees; neither primary decomposition nor degrees of
  positive-dimensional ideals in `ℂ[X₀, X₁, X₂, X₃]` are available here (this verdict on the
  papers is from recollection, not from a reading of the sources in this session).
* Elementary elimination does not replace them. `elimX0_dW_degree_onScale`: one Sylvester step
  in `X₀` gives an `X₀`-free eliminant of torus degree `≤ 2 N²⁵`, and the bound is attained
  (`o3_elimX0_sharp`; random instances in the sympy falsification run recorded in the contract
  JSON `r6_gagm3_multihomogeneous_chow_and_elimination.json` reach `2 d₀ d_j`).
  The 2D grid can only see torus degrees `D` with `S² > (5/2)(D+1)²`, `S = N¹¹`
  (`scale_eliminant_bound_exceeds_grid`). A second elimination squares the degrees.
* The stabilizer route: a stabilizer with `u ≠ 0` gives `X₀`-free elements of the ideal with
  the **same** torus degrees `≤ D₁` (S2 below; the degree comes from `Q ∈ I`, not from the
  degree of `V(I)`). But such an element need not be nonzero on the grid at order `0`:
  `o3_jet_order_necessary` (`γ = i`, `τ = π`, `X₃² - 1`). It is excluded only if all elements of
  the ideal have vanishing `D_W`-jets of order `≥ D₁ + 1` on the grid (S4). For the actual
  obstruction ideals (components of `V(Q, D_W Q)` through grid points) no such jet hypothesis
  is available, and a component need not have a nontrivial stabilizer at all.

## Results (all unconditional)

* **S1 (eigenvectors).** `exists_translate_eigenvector_of_stable`: a subspace mapped into
  itself by a translation `g` and containing `P ≠ 0` contains an eigenvector `Q ≠ 0` of `g`
  (eigenvalue `≠ 0`) with `deg_i Q ≤ deg_i P` for all four variables (`Module.End.exists_eigenvalue`
  on `U ∩ B(deg P)`); ideal form `exists_translate_eigenvector_mem_ideal`.
* **S2 (`X₀`-dichotomy, any torus part, any codimension).**
  `exists_x0Free_eigenvector_of_u_ne_zero`: if `g.u ≠ 0` maps the ideal `I` into itself, every
  nonzero `P ∈ I` gives a nonzero `X₀`-free `Q ∈ I`, `deg_i Q ≤ deg_i P`, which is an
  eigenvector of the torus part `(0, g.w)`. This extends
  `GaGm3TranslationAndStabilizer.ideal_stabilizer_x0_dichotomy` (there `g.w = 1`).
  Box form `degBox_x0Free_ne_bot_of_mem_stabilizer`; prime form
  `prime_contains_x0Free_prime` (a prime `𝔭 ∋ Q` stabilized by `g`, `g.u ≠ 0`, contains a prime
  `X₀`-free `F` with `deg_i F ≤ deg_i Q`). Helpers `translatePoly_shift_of_degreeOf_zero`,
  `translatePoly_eq_scale_of_degreeOf_zero`, `exists_prime_factor_mem`.
* **S3 (torus weights, lattice dichotomy).** `wpow_eq_of_scale_eigen`, `wpow_gridElem`,
  `exp_supportDiff_eq_one_of_lattice_eigen` (an `X₀`-free eigenvector of `(l₁, l₂)` satisfies
  `exp((l₁ + l₂τ)(δ₁ a + δ₂ b) + l₂ τ δ₃ γ) = 1` for every exponent difference `δ`).
  `lattice_stabilizer_dichotomy`: for ANY ideal `I` stabilized by a lattice element
  `(l₁, l₂) ≠ 0` and nonzero `P ∈ I`, there is a nonzero eigenvector `Q ∈ I` with
  `deg_i Q ≤ deg_i P` whose principal ideal is stabilized too, and either `l₁ ≠ 0` and `Q` is
  `X₀`-free, or `l₁ = 0` and the torus exponent differences of `Q` are pairwise
  `ℤ`-proportional (for `ℚ`-independent `a, b, γ`, `τ ≠ 0`).
* **S4 (grid).** `eq_zero_of_mem_of_u_ne_zero_stable_of_jets`,
  `eq_zero_of_mem_of_lattice_stable_of_jets`: under the 2D-grid hypotheses of
  `pureTorus_eq_zero_of_vanishing` and `D₁ + 1 ≤ T`, an ideal stabilized by `g` with `g.u ≠ 0`
  (e.g. a lattice element with `l₁ ≠ 0`) whose elements all vanish to order `≥ T` along `D_W`
  at the `S²` lattice points contains no nonzero polynomial of degree `≤ D₁` in `X₁, X₂, X₃`,
  whatever its `X₀`-degree. **Caveat (near-vacuity of the lattice form).** If `g` stabilizes
  `I`, every element of `I` also vanishes on the `⟨g⟩`-orbit of the grid. When the torus part
  `w` of a lattice element satisfies no relation `w^m = 1`, `m ≠ 0` (the generic case), that
  orbit is Zariski-dense in the torus (a recollection, not proved here), so the `X₀`-free
  element produced by S2 vanishes identically and the hypotheses already force `I = ⊥`
  without `T` or `D₁`. The lattice form therefore has content only on the torsion locus
  (where `o3_jet_order_necessary` lives); the general-`g` form is not vacuous (a pure shift
  and `I = (F)`, `F ∈ ℂ[X₁, X₂]`).
* **S5 (`X₀`-elimination).** `resX0 Q R = Res_{X₀}(Q, R) ∈ ℂ[X₁, X₂, X₃]` and its image
  `elimX0 Q R` in `ℂ[X₀, …, X₃]` (by `rename Fin.succ`). `elimX0_mem_span` (in `(Q, R)` when
  `Q` or `R` involves `X₀`), `eval_elimX0_eq_zero` (vanishes on common zeros),
  `degreeOf_resX0_le` (Sylvester bound `deg_j ≤ deg₀ Q · deg_j R + deg₀ R · deg_j Q`, via
  `degreeOf_det_le`), `resX0_ne_zero` (nonzero for irreducible `Q` involving `X₀` with
  `Q ∤ R`, from the general `resultant_ne_zero_of_irreducible` over a GCD domain and Gauss's
  lemma). `elimX0_dW_of_isRelPrime`: for the pair `(Q, D_W Q)` of module 108 the eliminant is a
  nonzero `X₀`-free element of `(Q, D_W Q)` with `deg_j ≤ 2 deg₀ Q deg_j Q`;
  `elimX0_dW_degree_onScale` (`≤ 2 N²⁵` on the scale).
* **S6 (O3 witnesses).** `o3_lattice_l1_ne_zero_necessary` (every `(0, l₂)` stabilizes `(X₀)`,
  which has no nonzero `X₀`-free element), `o3_jet_order_necessary` (`γ = i`, `τ = π`:
  `(X₃² - 1)` is stabilized by every lattice element and vanishes at every lattice point, so S4
  fails at `T = 1`), `o3_elimX0_sharp` (`Res_{X₀}(X₀ - X₁, X₀ⁿ - X₂) = X₁ⁿ - X₂`: the Sylvester
  bound is attained), `o3_elimX0_mem_needs_x0` (`Res_{X₀}(X₁, X₂) = 1 ∉ (X₁, X₂)`).
  `scale_eliminant_bound_exceeds_grid` is bookkeeping, not an O3 witness.
-/

namespace PiTower.GaGm3MultiHomogeneousChowAndElimination

open Complex Finset MvPolynomial
open PiTower.ZeroEstimateGaGm3TwoVar
open PiTower.GaGm3TorusAndSubgroupZeroEstimate
open PiTower.GaGm3TranslationAndStabilizer

/-! ## S1: translation eigenvectors in every stable subspace -/

/-- **Translation eigenvectors with controlled degrees.** If a `ℂ`-subspace `U` of
`ℂ[X₀, X₁, X₂, X₃]` is mapped into itself by the translation `g` and contains `P ≠ 0`, it
contains an eigenvector `Q ≠ 0` of `g` (with nonzero eigenvalue) whose partial degrees are
bounded by those of `P`. -/
theorem exists_translate_eigenvector_of_stable (g : GaGm3Elem)
    (U : Submodule ℂ (MvPolynomial (Fin 4) ℂ)) (hU : ∀ R ∈ U, translatePoly g R ∈ U)
    {P : MvPolynomial (Fin 4) ℂ} (hP : P ≠ 0) (hPU : P ∈ U) :
    ∃ Q ∈ U, Q ≠ 0 ∧ (∀ i, Q.degreeOf i ≤ P.degreeOf i) ∧
      ∃ c : ℂ, c ≠ 0 ∧ translatePoly g Q = C c * Q := by
  let V : Submodule ℂ (MvPolynomial (Fin 4) ℂ) := degBox (fun i => P.degreeOf i) ⊓ U
  let f : MvPolynomial (Fin 4) ℂ →ₗ[ℂ] MvPolynomial (Fin 4) ℂ := (translatePoly g).toLinearMap
  have hV : ∀ R ∈ V, f R ∈ V := by
    intro R hR
    exact ⟨fun i => (degreeOf_translatePoly_eq g i R).le.trans (hR.1 i), hU R hR.2⟩
  have : FiniteDimensional ℂ (degBox (fun i => P.degreeOf i)) := finiteDimensional_degBox _
  have : FiniteDimensional ℂ V := Submodule.finiteDimensional_of_le inf_le_left
  have : Nontrivial V :=
    ⟨⟨⟨P, fun i => le_rfl, hPU⟩, 0, fun h => hP (congrArg Subtype.val h)⟩⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (f.restrict hV)
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  have hv0 : v.1 ≠ 0 := fun h => hv.2 (Subtype.ext h)
  have h1 : translatePoly g v.1 = c • v.1 := congrArg Subtype.val hv.apply_eq_smul
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at h1
    exact hv0 ((translatePoly g).injective (h1.trans (map_zero _).symm))
  refine ⟨v.1, v.2.2, hv0, v.2.1, c, hc0, ?_⟩
  rw [← smul_eq_C_mul]
  exact h1

/-- Ideal form of `exists_translate_eigenvector_of_stable`: it suffices that `g` maps `I` into
itself (for instance `g ∈ idealStabilizer I`). -/
theorem exists_translate_eigenvector_mem_ideal {I : Ideal (MvPolynomial (Fin 4) ℂ)}
    {g : GaGm3Elem} (hg : ∀ R ∈ I, translatePoly g R ∈ I) {P : MvPolynomial (Fin 4) ℂ}
    (hP : P ≠ 0) (hPI : P ∈ I) :
    ∃ Q ∈ I, Q ≠ 0 ∧ (∀ i, Q.degreeOf i ≤ P.degreeOf i) ∧
      ∃ c : ℂ, c ≠ 0 ∧ translatePoly g Q = C c * Q :=
  exists_translate_eigenvector_of_stable g (I.restrictScalars ℂ) (fun R hR => hg R hR) hP hPI

theorem translatePoly_mem_of_stabilizer {I : Ideal (MvPolynomial (Fin 4) ℂ)} {g : GaGm3Elem}
    (hg : g ∈ idealStabilizer I) : ∀ R ∈ I, translatePoly g R ∈ I :=
  fun _ hR => translatePoly_mem_of_mem_stabilizer hg hR

/-- An eigenvector `Q` of `g` generates an ideal stabilized by `g`. -/
theorem mem_stabilizer_span_of_eigen {g : GaGm3Elem} {Q : MvPolynomial (Fin 4) ℂ} {c : ℂ}
    (hc : c ≠ 0) (h : translatePoly g Q = C c * Q) : g ∈ idealStabilizer (Ideal.span {Q}) :=
  mem_stabilizer_span_of_eq_C_mul hc h

/-! ## S2: the `X₀`-dichotomy for an arbitrary torus part -/

/-- The `X₀`-shift fixes every `X₀`-free polynomial. -/
theorem translatePoly_shift_of_degreeOf_zero (u : ℂ) {Q : MvPolynomial (Fin 4) ℂ}
    (h0 : Q.degreeOf 0 = 0) : translatePoly (shift u) Q = Q := by
  apply (MvPolynomial.finSuccEquiv ℂ 3).injective
  rw [finSuccEquiv_translatePoly_shift]
  have hnd : (MvPolynomial.finSuccEquiv ℂ 3 Q).natDegree = 0 := by
    rw [MvPolynomial.natDegree_finSuccEquiv, h0]
  rw [Polynomial.eq_C_of_natDegree_eq_zero hnd, Polynomial.taylor_C]

/-- On `X₀`-free polynomials a translation acts through its torus part. -/
theorem translatePoly_eq_scale_of_degreeOf_zero (g : GaGm3Elem) {Q : MvPolynomial (Fin 4) ℂ}
    (h0 : Q.degreeOf 0 = 0) : translatePoly g Q = translatePoly (scale g.w) Q := by
  conv_lhs => rw [scale_mul_shift g, mul_comm, translatePoly_mul_apply,
    translatePoly_shift_of_degreeOf_zero g.u h0]

/-- **`X₀`-dichotomy in all codimensions, for any torus part.** If `g` with additive part
`g.u ≠ 0` maps an ideal `I` into itself, every nonzero `P ∈ I` yields a nonzero `X₀`-free
`Q ∈ I` with partial degrees bounded by those of `P`, which is moreover an eigenvector of the
torus part `(0, g.w)`. (Module `GaGm3TranslationAndStabilizer` has this only for `g.w = 1`.)
Proof: an eigenvector of `g` on `I ∩ B(deg P)` involving `X₀` would force `g.u = 0`
(`u_eq_zero_of_translatePoly_eq_C_mul`). -/
theorem exists_x0Free_eigenvector_of_u_ne_zero {I : Ideal (MvPolynomial (Fin 4) ℂ)}
    {g : GaGm3Elem} (hu : g.u ≠ 0) (hg : ∀ R ∈ I, translatePoly g R ∈ I)
    {P : MvPolynomial (Fin 4) ℂ} (hP : P ≠ 0) (hPI : P ∈ I) :
    ∃ Q ∈ I, Q ≠ 0 ∧ Q.degreeOf 0 = 0 ∧ (∀ i, Q.degreeOf i ≤ P.degreeOf i) ∧
      ∃ c : ℂ, c ≠ 0 ∧ translatePoly (scale g.w) Q = C c * Q := by
  obtain ⟨Q, hQI, hQ0, hdeg, c, hc, hgc⟩ := exists_translate_eigenvector_mem_ideal hg hP hPI
  have h0 : Q.degreeOf 0 = 0 := by
    by_contra hne
    exact hu (u_eq_zero_of_translatePoly_eq_C_mul (Nat.one_le_iff_ne_zero.mpr hne) hgc)
  refine ⟨Q, hQI, hQ0, h0, hdeg, c, hc, ?_⟩
  rw [← translatePoly_eq_scale_of_degreeOf_zero g h0]
  exact hgc

/-- Stabilizer form of `exists_x0Free_eigenvector_of_u_ne_zero`. -/
theorem exists_x0Free_mem_of_mem_stabilizer {I : Ideal (MvPolynomial (Fin 4) ℂ)}
    {g : GaGm3Elem} (hu : g.u ≠ 0) (hg : g ∈ idealStabilizer I)
    {P : MvPolynomial (Fin 4) ℂ} (hP : P ≠ 0) (hPI : P ∈ I) :
    ∃ Q ∈ I, Q ≠ 0 ∧ Q.degreeOf 0 = 0 ∧ ∀ i, Q.degreeOf i ≤ P.degreeOf i := by
  obtain ⟨Q, hQI, hQ0, h0, hdeg, -⟩ :=
    exists_x0Free_eigenvector_of_u_ne_zero hu (translatePoly_mem_of_stabilizer hg) hP hPI
  exact ⟨Q, hQI, hQ0, h0, hdeg⟩

/-- **Degree-box form.** If `g.u ≠ 0` and `g` stabilizes `I`, and `I` meets the box
`B(D₀, D₁, D₂, D₃)` nontrivially, then `I` meets `B(0, D₁, D₂, D₃)` nontrivially: the
`(X₁, X₂, X₃)`-degrees do not grow. -/
theorem degBox_x0Free_ne_bot_of_mem_stabilizer {I : Ideal (MvPolynomial (Fin 4) ℂ)}
    {g : GaGm3Elem} (hu : g.u ≠ 0) (hg : g ∈ idealStabilizer I) {d : Fin 4 → ℕ}
    (hne : I.restrictScalars ℂ ⊓ degBox d ≠ ⊥) :
    I.restrictScalars ℂ ⊓ degBox (Function.update d 0 0) ≠ ⊥ := by
  obtain ⟨P, hP, hP0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨Q, hQI, hQ0, h0, hdeg⟩ := exists_x0Free_mem_of_mem_stabilizer hu hg hP0 hP.1
  refine (Submodule.ne_bot_iff _).mpr ⟨Q, ⟨hQI, fun i => ?_⟩, hQ0⟩
  by_cases hi : i = 0
  · subst hi
    rw [Function.update_self, h0]
  · rw [Function.update_of_ne hi]
    exact (hdeg i).trans (hP.2 i)

theorem degreeOf_le_of_dvd {F P : MvPolynomial (Fin 4) ℂ} (hdvd : F ∣ P) (hP : P ≠ 0) (i : Fin 4) :
    F.degreeOf i ≤ P.degreeOf i := by
  obtain ⟨r, rfl⟩ := hdvd
  have hF : F ≠ 0 := left_ne_zero_of_mul hP
  have hr : r ≠ 0 := right_ne_zero_of_mul hP
  rw [degreeOf_mul_eq hF hr]
  exact Nat.le_add_right _ _

/-- A prime ideal of `ℂ[X₀, X₁, X₂, X₃]` containing a nonzero `P` contains a prime factor of
`P`. -/
theorem exists_prime_factor_mem {𝔭 : Ideal (MvPolynomial (Fin 4) ℂ)} (h𝔭 : 𝔭.IsPrime)
    {P : MvPolynomial (Fin 4) ℂ} (hP : P ≠ 0) (hPp : P ∈ 𝔭) :
    ∃ F ∈ 𝔭, Prime F ∧ F ∣ P := by
  have h1 : (UniqueFactorizationMonoid.factors P).prod ∈ 𝔭 := by
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hP
    rwa [← hu, Ideal.mul_unit_mem_iff_mem _ u.isUnit] at hPp
  obtain ⟨F, hF, hFp⟩ := (h𝔭.multiset_prod_mem_iff_exists_mem _).1 h1
  exact ⟨F, hFp, UniqueFactorizationMonoid.prime_of_factor F hF,
    UniqueFactorizationMonoid.dvd_of_mem_factors hF⟩

/-- **Prime-ideal form.** A prime ideal `𝔭` containing `Q ≠ 0` and stabilized by some `g` with
`g.u ≠ 0` contains a prime (hence irreducible) `X₀`-free polynomial whose partial degrees are
bounded by those of `Q`. The degree bound comes from `Q ∈ 𝔭`, not from the degree of `V(𝔭)`. -/
theorem prime_contains_x0Free_prime {𝔭 : Ideal (MvPolynomial (Fin 4) ℂ)} (h𝔭 : 𝔭.IsPrime)
    {g : GaGm3Elem} (hu : g.u ≠ 0) (hg : g ∈ idealStabilizer 𝔭)
    {Q : MvPolynomial (Fin 4) ℂ} (hQ : Q ≠ 0) (hQp : Q ∈ 𝔭) :
    ∃ F ∈ 𝔭, Prime F ∧ F.degreeOf 0 = 0 ∧ ∀ i, F.degreeOf i ≤ Q.degreeOf i := by
  obtain ⟨F₀, hF₀p, hF₀, h0, hdeg⟩ := exists_x0Free_mem_of_mem_stabilizer hu hg hQ hQp
  obtain ⟨F, hFp, hF, hdvd⟩ := exists_prime_factor_mem h𝔭 hF₀ hF₀p
  refine ⟨F, hFp, hF, ?_, fun i => (degreeOf_le_of_dvd hdvd hF₀ i).trans (hdeg i)⟩
  have := degreeOf_le_of_dvd hdvd hF₀ 0
  omega

/-! ## S3: torus weights and the lattice dichotomy in all codimensions -/

/-- **Torus eigenvectors are weight-homogeneous.** If `(0, w) · Q = c Q`, every monomial of `Q`
has torus weight `w^m = c`. -/
theorem wpow_eq_of_scale_eigen {w : Fin 3 → ℂˣ} {Q : MvPolynomial (Fin 4) ℂ} {c : ℂ}
    (h : translatePoly (scale w) Q = C c * Q) {m : Fin 4 →₀ ℕ} (hm : m ∈ Q.support) :
    wpow w m = c := by
  have := congrArg (fun P => P.coeff m) h
  simp only [coeff_translatePoly_scale, coeff_C_mul] at this
  exact mul_right_cancel₀ (mem_support_iff.mp hm) this

/-- The torus weight of a general lattice element. -/
theorem wpow_gridElem (a b γ τ : ℂ) (l₁ l₂ : ℤ) (m : Fin 4 →₀ ℕ) :
    wpow (gridElem a b γ τ l₁ l₂).w m =
      Complex.exp (((l₁ : ℂ) + (l₂ : ℂ) * τ) * ((m 1 : ℂ) * a + (m 2 : ℂ) * b) +
        (l₂ : ℂ) * τ * ((m 3 : ℂ) * γ)) := by
  have h3 : (Fin.succ (2 : Fin 3)) = (3 : Fin 4) := rfl
  rw [wpow, Fin.prod_univ_three, gridElem_w0, gridElem_w1, gridElem_w2, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, h3, expUnit_val, expUnit_val, expUnit_val, ← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

/-- **Exponential relations forced on an `X₀`-free lattice eigenvector.** If `Q` is `X₀`-free
and an eigenvector of the lattice element `(l₁, l₂)`, then for any two monomials `m, m'` of `Q`
the exponent difference `δ = m - m'` satisfies
`exp((l₁ + l₂ τ)(δ₁ a + δ₂ b) + l₂ τ δ₃ γ) = 1`. -/
theorem exp_supportDiff_eq_one_of_lattice_eigen {a b γ τ : ℂ} {l₁ l₂ : ℤ}
    {Q : MvPolynomial (Fin 4) ℂ} (h0 : Q.degreeOf 0 = 0) {c : ℂ}
    (h : translatePoly (gridElem a b γ τ l₁ l₂) Q = C c * Q) {m m' : Fin 4 →₀ ℕ}
    (hm : m ∈ Q.support) (hm' : m' ∈ Q.support) :
    Complex.exp (((l₁ : ℂ) + (l₂ : ℂ) * τ) *
        (((supportDiff m m' 0 : ℤ) : ℂ) * a + ((supportDiff m m' 1 : ℤ) : ℂ) * b) +
      (l₂ : ℂ) * τ * (((supportDiff m m' 2 : ℤ) : ℂ) * γ)) = 1 := by
  rw [translatePoly_eq_scale_of_degreeOf_zero _ h0] at h
  have e := (wpow_eq_of_scale_eigen h hm).trans (wpow_eq_of_scale_eigen h hm').symm
  rw [wpow_gridElem, wpow_gridElem] at e
  have : ((l₁ : ℂ) + (l₂ : ℂ) * τ) *
        (((supportDiff m m' 0 : ℤ) : ℂ) * a + ((supportDiff m m' 1 : ℤ) : ℂ) * b) +
      (l₂ : ℂ) * τ * (((supportDiff m m' 2 : ℤ) : ℂ) * γ) =
      (((l₁ : ℂ) + (l₂ : ℂ) * τ) * ((m 1 : ℂ) * a + (m 2 : ℂ) * b) +
        (l₂ : ℂ) * τ * ((m 3 : ℂ) * γ)) -
      (((l₁ : ℂ) + (l₂ : ℂ) * τ) * ((m' 1 : ℂ) * a + (m' 2 : ℂ) * b) +
        (l₂ : ℂ) * τ * ((m' 3 : ℂ) * γ)) := by
    simp only [supportDiff]
    push_cast
    ring
  rw [this, Complex.exp_sub, e, div_self (Complex.exp_ne_zero _)]

/-- **Lattice-stabilizer dichotomy in all codimensions.** Let `I` be any ideal stabilized by a
lattice element `(l₁, l₂)` and let `P ∈ I` be nonzero. Then `I` contains a nonzero eigenvector
`Q` of `(l₁, l₂)` with partial degrees bounded by those of `P` (so `(l₁, l₂)` stabilizes the
principal ideal `(Q)`), and

* if `l₁ ≠ 0`, `Q` is `X₀`-free;
* if `l₁ = 0`, `l₂ ≠ 0`, `a, b, γ` are `ℚ`-independent and `τ ≠ 0`, any two exponent
  differences of `Q` in `(X₁, X₂, X₃)` are `ℤ`-proportional (rank-one torus pattern).

Both alternatives come from principal-ideal results of `GaGm3TranslationAndStabilizer`, applied
to the eigenvector `Q`; no primary decomposition of `I` is used. -/
theorem lattice_stabilizer_dichotomy {a b γ τ : ℂ} (h3 : LinearIndependent ℚ ![a, b, γ])
    (hτ0 : τ ≠ 0) {l₁ l₂ : ℤ} (hl : l₁ ≠ 0 ∨ l₂ ≠ 0) {I : Ideal (MvPolynomial (Fin 4) ℂ)}
    (hg : gridElem a b γ τ l₁ l₂ ∈ idealStabilizer I) {P : MvPolynomial (Fin 4) ℂ}
    (hP : P ≠ 0) (hPI : P ∈ I) :
    ∃ Q ∈ I, Q ≠ 0 ∧ (∀ i, Q.degreeOf i ≤ P.degreeOf i) ∧
      gridElem a b γ τ l₁ l₂ ∈ idealStabilizer (Ideal.span {Q}) ∧
      ((l₁ ≠ 0 ∧ Q.degreeOf 0 = 0) ∨
        (l₁ = 0 ∧ ∀ m₁ ∈ Q.support, ∀ m₂ ∈ Q.support, ∀ m₃ ∈ Q.support, ∀ m₄ ∈ Q.support,
          ∃ r r' : ℤ, (r ≠ 0 ∨ r' ≠ 0) ∧ r • supportDiff m₁ m₂ = r' • supportDiff m₃ m₄)) := by
  obtain ⟨Q, hQI, hQ0, hdeg, c, hc, hgc⟩ :=
    exists_translate_eigenvector_mem_ideal (translatePoly_mem_of_stabilizer hg) hP hPI
  have hst := mem_stabilizer_span_of_eigen hc hgc
  refine ⟨Q, hQI, hQ0, hdeg, hst, ?_⟩
  by_cases h1 : l₁ = 0
  · right
    subst h1
    have hl2 : l₂ ≠ 0 := hl.resolve_left (fun h => h rfl)
    exact ⟨rfl, fun m₁ hm₁ m₂ hm₂ m₃ hm₃ m₄ hm₄ =>
      support_diff_proportional_of_torus_stabilizer h3 hτ0 hl2 hst hm₁ hm₂ hm₃ hm₄⟩
  · left
    refine ⟨h1, ?_⟩
    by_contra hne
    exact h1 (principal_posX0_stabilizer_l1_eq_zero (Nat.one_le_iff_ne_zero.mpr hne) hst)

/-! ## S4: what a stabilizer with `u ≠ 0` gives on the lattice grid -/

/-- **Jet form on the grid.** Let `a, b` be `ℚ`-independent, `γ ≠ 0`, `τ ∉ ℚ`,
`D₁ + 1 ≤ T` and `S² > (5/2)(D₁+1)² + 9 S (1+‖τ‖) D₁ (‖a‖+‖b‖)`. If an ideal `I` is mapped into
itself by some `g` with `g.u ≠ 0`, and every element of `I` vanishes to order `≥ T` along
`D_W` at the `S²` lattice points, then `I` contains no nonzero polynomial of degree `≤ D₁` in
each of `X₁, X₂, X₃`, whatever its degree in `X₀`. -/
theorem eq_zero_of_mem_of_u_ne_zero_stable_of_jets {a b γ τ : ℂ}
    (hab : LinearIndependent ℚ ![a, b]) (hγ : γ ≠ 0) (hτ : ¬ ∃ q : ℚ, τ = (q : ℂ))
    {D₁ T S : ℕ} (hT : D₁ + 1 ≤ T)
    (hS : (5 / 2 : ℝ) * ((D₁ : ℝ) + 1) ^ 2 +
      9 * (S : ℝ) * (1 + ‖τ‖) * (D₁ : ℝ) * (‖a‖ + ‖b‖) < (S : ℝ) ^ 2)
    {I : Ideal (MvPolynomial (Fin 4) ℂ)} {g : GaGm3Elem} (hu : g.u ≠ 0)
    (hg : ∀ R ∈ I, translatePoly g R ∈ I)
    (hvan : ∀ R ∈ I, ∀ t < T, ∀ k₁ < S, ∀ k₂ < S,
      eval (gridPoint a b γ τ k₁ k₂) ((⇑(dW γ))^[t] R) = 0)
    {P : MvPolynomial (Fin 4) ℂ} (hPI : P ∈ I) (h1 : P.degreeOf 1 ≤ D₁)
    (h2 : P.degreeOf 2 ≤ D₁) (h3 : P.degreeOf 3 ≤ D₁) : P = 0 := by
  by_contra hP
  obtain ⟨Q, hQI, hQ0, h0, hdeg, -⟩ := exists_x0Free_eigenvector_of_u_ne_zero hu hg hP hPI
  exact hQ0 (pureTorus_eq_zero_of_vanishing hab hγ hτ hT hS h0 ((hdeg 1).trans h1)
    ((hdeg 2).trans h2) ((hdeg 3).trans h3) (hvan Q hQI))

/-- Lattice form of `eq_zero_of_mem_of_u_ne_zero_stable_of_jets`: the stabilizing element is a
lattice element `(l₁, l₂)` with `l₁ ≠ 0`. -/
theorem eq_zero_of_mem_of_lattice_stable_of_jets {a b γ τ : ℂ}
    (hab : LinearIndependent ℚ ![a, b]) (hγ : γ ≠ 0) (hτ : ¬ ∃ q : ℚ, τ = (q : ℂ))
    {D₁ T S : ℕ} (hT : D₁ + 1 ≤ T)
    (hS : (5 / 2 : ℝ) * ((D₁ : ℝ) + 1) ^ 2 +
      9 * (S : ℝ) * (1 + ‖τ‖) * (D₁ : ℝ) * (‖a‖ + ‖b‖) < (S : ℝ) ^ 2)
    {I : Ideal (MvPolynomial (Fin 4) ℂ)} {l₁ l₂ : ℤ} (hl₁ : l₁ ≠ 0)
    (hg : gridElem a b γ τ l₁ l₂ ∈ idealStabilizer I)
    (hvan : ∀ R ∈ I, ∀ t < T, ∀ k₁ < S, ∀ k₂ < S,
      eval (gridPoint a b γ τ k₁ k₂) ((⇑(dW γ))^[t] R) = 0)
    {P : MvPolynomial (Fin 4) ℂ} (hPI : P ∈ I) (h1 : P.degreeOf 1 ≤ D₁)
    (h2 : P.degreeOf 2 ≤ D₁) (h3 : P.degreeOf 3 ≤ D₁) : P = 0 := by
  have hu : (gridElem a b γ τ l₁ l₂).u ≠ 0 := by
    rw [gridElem_u]
    exact_mod_cast hl₁
  exact eq_zero_of_mem_of_u_ne_zero_stable_of_jets hab hγ hτ hT hS hu
    (translatePoly_mem_of_stabilizer hg) hvan hPI h1 h2 h3

/-! ## S5: eliminating `X₀` by the Sylvester resultant -/

/-- Partial degrees of a determinant: if every entry of column `j` has degree `≤ b j` in the
variable `v`, the determinant has degree `≤ ∑ⱼ b j` in `v`. -/
theorem degreeOf_det_le {σ : Type*} {k : ℕ} (M : Matrix (Fin k) (Fin k) (MvPolynomial σ ℂ))
    (v : σ) (b : Fin k → ℕ) (h : ∀ i j, (M i j).degreeOf v ≤ b j) :
    M.det.degreeOf v ≤ ∑ j, b j := by
  rw [Matrix.det_apply]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun s _ => ?_)
  have hprod : (∏ i, M (s i) i).degreeOf v ≤ ∑ i, b i :=
    (degreeOf_prod_le _ _ _).trans (Finset.sum_le_sum fun i _ => h _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign s) with hs | hs
  · rw [hs, one_smul]
    exact hprod
  · rw [hs, Units.neg_smul, one_smul, degreeOf_neg]
    exact hprod

/-- The polynomial `Res_{X₀}(Q, R) ∈ ℂ[X₁, X₂, X₃]` (variables renumbered `0, 1, 2`): the
Sylvester resultant of `Q, R` viewed as polynomials in `X₀`, with the sizes `deg₀ Q`,
`deg₀ R`. -/
noncomputable def resX0 (Q R : MvPolynomial (Fin 4) ℂ) : MvPolynomial (Fin 3) ℂ :=
  Polynomial.resultant (MvPolynomial.finSuccEquiv ℂ 3 Q) (MvPolynomial.finSuccEquiv ℂ 3 R)

/-- `Res_{X₀}(Q, R)` back in `ℂ[X₀, X₁, X₂, X₃]` (an `X₀`-free polynomial). -/
noncomputable def elimX0 (Q R : MvPolynomial (Fin 4) ℂ) : MvPolynomial (Fin 4) ℂ :=
  rename Fin.succ (resX0 Q R)

theorem finSuccEquiv_rename_succ (r : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial.finSuccEquiv ℂ 3 (rename Fin.succ r) = Polynomial.C r := by
  induction r using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, MvPolynomial.finSuccEquiv_X_succ]

theorem degreeOf_zero_elimX0 (Q R : MvPolynomial (Fin 4) ℂ) : (elimX0 Q R).degreeOf 0 = 0 := by
  rw [← MvPolynomial.natDegree_finSuccEquiv, elimX0, finSuccEquiv_rename_succ,
    Polynomial.natDegree_C]

theorem degreeOf_succ_elimX0 (Q R : MvPolynomial (Fin 4) ℂ) (j : Fin 3) :
    (elimX0 Q R).degreeOf j.succ = (resX0 Q R).degreeOf j :=
  degreeOf_rename_of_injective (Fin.succ_injective 3) j

theorem elimX0_eq_zero_iff {Q R : MvPolynomial (Fin 4) ℂ} : elimX0 Q R = 0 ↔ resX0 Q R = 0 := by
  rw [elimX0, ← map_zero (rename (Fin.succ : Fin 3 → Fin 4) (R := ℂ)),
    (rename_injective _ (Fin.succ_injective 3)).eq_iff]

/-- **Membership.** `Res_{X₀}(Q, R) ∈ (Q, R)` as soon as `Q` or `R` involves `X₀`. -/
theorem elimX0_mem_span {Q R : MvPolynomial (Fin 4) ℂ}
    (h : Q.degreeOf 0 ≠ 0 ∨ R.degreeOf 0 ≠ 0) :
    elimX0 Q R ∈ Ideal.span {Q, R} := by
  set f := MvPolynomial.finSuccEquiv ℂ 3 Q
  set g := MvPolynomial.finSuccEquiv ℂ 3 R
  have hf : f.natDegree = Q.degreeOf 0 := MvPolynomial.natDegree_finSuccEquiv Q
  have hg : g.natDegree = R.degreeOf 0 := MvPolynomial.natDegree_finSuccEquiv R
  obtain ⟨p, q, -, -, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant (m := f.natDegree)
    (n := g.natDegree) f g le_rfl le_rfl (by rw [hf, hg]; exact h)
  have key : Q * (MvPolynomial.finSuccEquiv ℂ 3).symm p +
      R * (MvPolynomial.finSuccEquiv ℂ 3).symm q = elimX0 Q R := by
    apply (MvPolynomial.finSuccEquiv ℂ 3).injective
    rw [map_add, map_mul, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply,
      elimX0, finSuccEquiv_rename_succ]
    exact hpq
  rw [← key]
  refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span ?_))
    (Ideal.mul_mem_right _ _ (Ideal.subset_span ?_))
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ rfl

/-- **Sylvester degree bound.** In each torus variable,
`deg_j Res_{X₀}(Q, R) ≤ deg₀ Q · deg_j R + deg₀ R · deg_j Q`. -/
theorem degreeOf_resX0_le (Q R : MvPolynomial (Fin 4) ℂ) (j : Fin 3) :
    (resX0 Q R).degreeOf j ≤
      Q.degreeOf 0 * R.degreeOf j.succ + R.degreeOf 0 * Q.degreeOf j.succ := by
  set f := MvPolynomial.finSuccEquiv ℂ 3 Q
  set g := MvPolynomial.finSuccEquiv ℂ 3 R
  have hf : f.natDegree = Q.degreeOf 0 := MvPolynomial.natDegree_finSuccEquiv Q
  have hg : g.natDegree = R.degreeOf 0 := MvPolynomial.natDegree_finSuccEquiv R
  rw [resX0, Polynomial.resultant]
  refine (degreeOf_det_le _ j
    (Fin.addCases (fun _ => R.degreeOf j.succ) (fun _ => Q.degreeOf j.succ)) ?_).trans ?_
  · intro i c
    induction c using Fin.addCases with
    | left c =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs
      · exact degreeOf_coeff_finSuccEquiv R j _
      · simp
    | right c =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs
      · exact degreeOf_coeff_finSuccEquiv Q j _
      · simp
  · rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    rw [MvPolynomial.natDegree_finSuccEquiv, MvPolynomial.natDegree_finSuccEquiv]

theorem degreeOf_succ_elimX0_le (Q R : MvPolynomial (Fin 4) ℂ) (j : Fin 3) :
    (elimX0 Q R).degreeOf j.succ ≤
      Q.degreeOf 0 * R.degreeOf j.succ + R.degreeOf 0 * Q.degreeOf j.succ := by
  rw [degreeOf_succ_elimX0]
  exact degreeOf_resX0_le Q R j

/-- **Resultant of an irreducible polynomial (Gauss's lemma).** Over a GCD domain `A` with
fraction field `K`, if `f ∈ A[X]` is irreducible of positive degree and `f ∤ g`, then
`Res(f, g) ≠ 0`. -/
theorem resultant_ne_zero_of_irreducible {A K : Type*} [CommRing A] [IsDomain A] [IsGCDMonoid A]
    [Field K] [Algebra A K] [IsFractionRing A K] {f g : Polynomial A} (hf : Irreducible f)
    (h0 : f.natDegree ≠ 0) (hdvd : ¬ f ∣ g) : f.resultant g ≠ 0 := by
  have hprim : f.IsPrimitive := hf.isPrimitive h0
  have hinj : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
  have hfK : Irreducible (f.map (algebraMap A K)) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map).mp hf
  intro hres
  have hresK : (f.map (algebraMap A K)).resultant (g.map (algebraMap A K)) = 0 := by
    rw [Polynomial.natDegree_map_eq_of_injective hinj, Polynomial.natDegree_map_eq_of_injective hinj,
      Polynomial.resultant_map_map, hres, map_zero]
  obtain ⟨-, hnc⟩ := Polynomial.resultant_eq_zero_iff.mp hresK
  rw [hfK.coprime_iff_not_dvd, not_not] at hnc
  exact hdvd (hprim.dvd_of_fraction_map_dvd_fraction_map hnc)

/-- **Nonvanishing.** If `Q` is irreducible and involves `X₀`, and `Q ∤ R`, then
`Res_{X₀}(Q, R) ≠ 0`. -/
theorem resX0_ne_zero {Q R : MvPolynomial (Fin 4) ℂ} (hQ : Irreducible Q)
    (h0 : Q.degreeOf 0 ≠ 0) (hdvd : ¬ Q ∣ R) : resX0 Q R ≠ 0 := by
  have hfirr : Irreducible (MvPolynomial.finSuccEquiv ℂ 3 Q) :=
    (MulEquiv.irreducible_iff (MvPolynomial.finSuccEquiv ℂ 3).toMulEquiv).mpr hQ
  refine resultant_ne_zero_of_irreducible (K := FractionRing (MvPolynomial (Fin 3) ℂ)) hfirr
    (by rw [MvPolynomial.natDegree_finSuccEquiv]; exact h0) ?_
  rintro ⟨r, hr⟩
  apply hdvd
  refine ⟨(MvPolynomial.finSuccEquiv ℂ 3).symm r, ?_⟩
  apply (MvPolynomial.finSuccEquiv ℂ 3).injective
  rw [map_mul, AlgEquiv.apply_symm_apply]
  exact hr

/-- Common zeros of `Q` and `R` are zeros of the eliminant. -/
theorem eval_elimX0_eq_zero {Q R : MvPolynomial (Fin 4) ℂ}
    (h : Q.degreeOf 0 ≠ 0 ∨ R.degreeOf 0 ≠ 0) {x : Fin 4 → ℂ} (hQ : eval x Q = 0)
    (hR : eval x R = 0) : eval x (elimX0 Q R) = 0 := by
  have hmem := elimX0_mem_span h
  have hle : Ideal.span {Q, R} ≤ RingHom.ker (eval x) := by
    rw [Ideal.span_le]
    intro F hF
    rcases hF with rfl | hF
    · exact hQ
    · rw [Set.mem_singleton_iff] at hF
      subst hF
      exact hR
  exact hle hmem

/-- **Codimension-two elimination for the `D_W`-pair.** Let `Q` be irreducible, involve `X₀`,
and be relatively prime to `D_W Q` (the situation produced by module
`GaGm3IrreducibleWeightedReduction`). Then `E = Res_{X₀}(Q, D_W Q)` is a nonzero `X₀`-free
element of `(Q, D_W Q)`, vanishing on `V(Q, D_W Q)`, with
`deg_j E ≤ 2 · deg₀ Q · deg_j Q` in each torus variable. -/
theorem elimX0_dW_of_isRelPrime {γ : ℂ} {Q : MvPolynomial (Fin 4) ℂ} (hQ : Irreducible Q)
    (h0 : Q.degreeOf 0 ≠ 0) (hrel : IsRelPrime Q (dW γ Q)) :
    elimX0 Q (dW γ Q) ≠ 0 ∧ elimX0 Q (dW γ Q) ∈ Ideal.span {Q, dW γ Q} ∧
      (elimX0 Q (dW γ Q)).degreeOf 0 = 0 ∧
      ∀ j : Fin 3, (elimX0 Q (dW γ Q)).degreeOf j.succ ≤ 2 * (Q.degreeOf 0 * Q.degreeOf j.succ) := by
  have hnd : ¬ Q ∣ dW γ Q := (hQ.isRelPrime_iff_not_dvd).mp hrel
  refine ⟨fun h => resX0_ne_zero hQ h0 hnd (elimX0_eq_zero_iff.mp h), elimX0_mem_span (Or.inl h0),
    degreeOf_zero_elimX0 _ _, fun j => ?_⟩
  refine (degreeOf_succ_elimX0_le Q (dW γ Q) j).trans ?_
  have h1 := degreeOf_dW_le γ Q j.succ
  have h2 := degreeOf_dW_le γ Q 0
  calc Q.degreeOf 0 * (dW γ Q).degreeOf j.succ + (dW γ Q).degreeOf 0 * Q.degreeOf j.succ
      ≤ Q.degreeOf 0 * Q.degreeOf j.succ + Q.degreeOf 0 * Q.degreeOf j.succ :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_right _ h2)
    _ = 2 * (Q.degreeOf 0 * Q.degreeOf j.succ) := by ring

/-- The same on the Five-Exponentials scale: `deg₀ Q ≤ N¹⁸`, `deg_j Q ≤ N⁷` give an eliminant of
torus degree `≤ 2 N²⁵`. -/
theorem elimX0_dW_degree_onScale {γ : ℂ} {N : ℕ} {Q : MvPolynomial (Fin 4) ℂ}
    (hQ0 : Q.degreeOf 0 ≤ N ^ 18) (hQj : ∀ j : Fin 3, Q.degreeOf j.succ ≤ N ^ 7) (j : Fin 3) :
    (elimX0 Q (dW γ Q)).degreeOf j.succ ≤ 2 * N ^ 25 := by
  refine (degreeOf_succ_elimX0_le Q (dW γ Q) j).trans ?_
  have h1 := (degreeOf_dW_le γ Q j.succ).trans (hQj j)
  have h2 := (degreeOf_dW_le γ Q 0).trans hQ0
  calc Q.degreeOf 0 * (dW γ Q).degreeOf j.succ + (dW γ Q).degreeOf 0 * Q.degreeOf j.succ
      ≤ N ^ 18 * N ^ 7 + N ^ 18 * N ^ 7 :=
        Nat.add_le_add (Nat.mul_le_mul hQ0 h1) (Nat.mul_le_mul h2 (hQj j))
    _ = 2 * N ^ 25 := by ring

/-- **Bookkeeping (not an O3 witness).** On the scale, the eliminant's torus-degree bound
`2 N²⁵` exceeds the grid side `S = N¹¹`, so the 2D grid estimate
(`pureTorus_eq_zero_of_vanishing`, which needs `S² > (5/2)(D+1)²`) cannot be applied to it with
`D = 2 N²⁵`: one elimination step already overshoots by a factor `> N¹⁴`. -/
theorem scale_eliminant_bound_exceeds_grid {N : ℕ} (hN : 1 ≤ N) :
    (N ^ 11) ^ 2 < (5 / 2 : ℝ) * ((2 * N ^ 25 : ℕ) + 1 : ℝ) ^ 2 := by
  have h1 : (N ^ 11) ^ 2 ≤ (2 * N ^ 25) ^ 2 := by
    apply Nat.pow_le_pow_left
    calc N ^ 11 ≤ N ^ 25 := Nat.pow_le_pow_right hN (by norm_num)
      _ ≤ 2 * N ^ 25 := Nat.le_mul_of_pos_left _ (by norm_num)
  have h2 : (((N ^ 11) ^ 2 : ℕ) : ℝ) ≤ (((2 * N ^ 25) ^ 2 : ℕ) : ℝ) := by exact_mod_cast h1
  push_cast at h2 ⊢
  have hy : 0 ≤ (2 : ℝ) * (N : ℝ) ^ 25 := by positivity
  have h3 : ((2 : ℝ) * (N : ℝ) ^ 25) ^ 2 < ((2 : ℝ) * (N : ℝ) ^ 25 + 1) ^ 2 := by nlinarith
  have h4 : 0 ≤ ((2 : ℝ) * (N : ℝ) ^ 25 + 1) ^ 2 := sq_nonneg _
  linarith

/-! ## S6: O3 witnesses -/

/-- **O3 (`l₁ ≠ 0` is necessary for the `X₀`-free alternative).** For all data, every lattice
element `(0, l₂)` stabilizes `(X₀)`, and `(X₀)` contains no nonzero `X₀`-free polynomial. -/
theorem o3_lattice_l1_ne_zero_necessary (a b γ τ : ℂ) (l₂ : ℤ) :
    gridElem a b γ τ 0 l₂ ∈ idealStabilizer (Ideal.span {(X 0 : MvPolynomial (Fin 4) ℂ)}) ∧
      ∀ Q ∈ Ideal.span {(X 0 : MvPolynomial (Fin 4) ℂ)}, Q ≠ 0 → 1 ≤ Q.degreeOf 0 := by
  refine ⟨mem_stabilizer_span_of_eq_C_mul one_ne_zero ?_, o3_dichotomy_u_ne_zero_necessary.2⟩
  rw [translatePoly_X]
  show X 0 + C (((0 : ℤ) : ℂ)) = C 1 * X 0
  simp

/-- The torsion polynomial `X₃² - 1` is an eigenvector (eigenvalue `1`) of every lattice
element when `γ = i`, `τ = π`. -/
theorem translatePoly_gridElem_torsion (a b : ℂ) (l₁ l₂ : ℤ) :
    translatePoly (gridElem a b Complex.I Real.pi l₁ l₂)
        (X 3 ^ 2 + C (-1) : MvPolynomial (Fin 4) ℂ) = C 1 * (X 3 ^ 2 + C (-1)) := by
  rw [map_add, map_pow, translatePoly_X, translatePoly_C]
  show (C (Complex.exp (Complex.I * ((l₂ : ℂ) * (Real.pi : ℂ)))) * X 3) ^ 2 + C (-1) = _
  have he : Complex.exp (Complex.I * ((l₂ : ℂ) * (Real.pi : ℂ))) ^ 2 = 1 := by
    rw [← Complex.exp_nat_mul]
    exact Complex.exp_eq_one_iff.mpr ⟨l₂, by push_cast; ring⟩
  rw [mul_pow, ← map_pow, he, map_one, one_mul, one_mul]

/-- **O3 (some lower bound on the jet order `T` is necessary in
`eq_zero_of_mem_of_lattice_stable_of_jets`).** With `γ = i`, `τ = π` (for any `a, b`), the
ideal `J = (X₃² - 1)` is stabilized by every lattice element, every element of `J` vanishes at
every lattice point (jets of order `< 1`), and `J` contains the nonzero `X₃² - 1` of degree
`≤ 2` in each torus variable. So the conclusion fails at `T = 1` for every `D₁ ≥ 2`: an
"order-0" version of the grid consequence is false. This does not show that `D₁ + 1` is the
threshold, and the statement does not record the other hypotheses (`τ = π ∉ ℚ` etc.). -/
theorem o3_jet_order_necessary (a b : ℂ) :
    (∀ l₁ l₂ : ℤ, gridElem a b Complex.I Real.pi l₁ l₂ ∈
      idealStabilizer (Ideal.span {(X 3 ^ 2 + C (-1) : MvPolynomial (Fin 4) ℂ)})) ∧
    (∀ R ∈ Ideal.span {(X 3 ^ 2 + C (-1) : MvPolynomial (Fin 4) ℂ)}, ∀ t < 1, ∀ k₁ k₂ : ℕ,
      eval (gridPoint a b Complex.I Real.pi k₁ k₂) ((⇑(dW Complex.I))^[t] R) = 0) ∧
    (X 3 ^ 2 + C (-1) : MvPolynomial (Fin 4) ℂ) ≠ 0 ∧
    ∀ i, (X 3 ^ 2 + C (-1) : MvPolynomial (Fin 4) ℂ).degreeOf i ≤ 2 := by
  refine ⟨fun l₁ l₂ => mem_stabilizer_span_of_eq_C_mul one_ne_zero
    (translatePoly_gridElem_torsion a b l₁ l₂), ?_, X3_pow_sub_one_ne_zero (by norm_num),
    fun i => (degreeOf_X3_pow_sub_one_le 2 i).trans (by split_ifs <;> norm_num)⟩
  intro R hR t ht k₁ k₂
  obtain rfl : t = 0 := by omega
  obtain ⟨A, rfl⟩ := Ideal.mem_span_singleton'.mp hR
  have h := eval_iterate_dW_torsion_poly (a := a) (b := b) (n := 2) (T := 1) (t := 0)
    PiTower.GaGm3TorusAndSubgroupZeroEstimate.exp_I_mul_pi_sq (by norm_num) k₁ k₂
  simp only [Function.iterate_zero, id_eq, pow_one] at h ⊢
  rw [map_mul, h, mul_zero]

/-- **O3 (the Sylvester bound is attained).** For `Q = X₀ - X₁` and `R = X₀ⁿ - X₂`,
`Res_{X₀}(Q, R) = X₁ⁿ - X₂`, whose `X₁`-degree is `n = deg₀ Q · deg₁ R + deg₀ R · deg₁ Q`. -/
theorem o3_elimX0_sharp (n : ℕ) :
    elimX0 (X 0 - X 1) (X 0 ^ n - X 2) = (X 1 ^ n - X 2 : MvPolynomial (Fin 4) ℂ) ∧
      n ≤ (X 1 ^ n - X 2 : MvPolynomial (Fin 4) ℂ).degreeOf 1 := by
  have h1 : MvPolynomial.finSuccEquiv ℂ 3 (X 0 - X 1 : MvPolynomial (Fin 4) ℂ) =
      Polynomial.X - Polynomial.C (X 0) := by
    rw [map_sub, MvPolynomial.finSuccEquiv_X_zero]
    exact congrArg _ (MvPolynomial.finSuccEquiv_X_succ (j := (0 : Fin 3)))
  have h2 : MvPolynomial.finSuccEquiv ℂ 3 (X 0 ^ n - X 2 : MvPolynomial (Fin 4) ℂ) =
      Polynomial.X ^ n - Polynomial.C (X 1) := by
    rw [map_sub, map_pow, MvPolynomial.finSuccEquiv_X_zero]
    exact congrArg _ (MvPolynomial.finSuccEquiv_X_succ (j := (1 : Fin 3)))
  refine ⟨?_, ?_⟩
  · rw [elimX0, resX0, h1, h2, Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_pow_sub_C,
      Polynomial.resultant_X_sub_C_left _ _ _ (le_of_eq (Polynomial.natDegree_X_pow_sub_C _))]
    simp [Polynomial.eval_sub, Polynomial.eval_pow]
  · have hm : (Finsupp.single (1 : Fin 4) n) ∈ (X 1 ^ n - X 2 : MvPolynomial (Fin 4) ℂ).support := by
      rw [mem_support_iff, coeff_sub, coeff_X_pow, coeff_X]
      simp [Finsupp.single_eq_single_iff]
    simpa using monomial_le_degreeOf 1 hm

/-- **O3 (`X₀` must occur for the membership `Res_{X₀}(Q, R) ∈ (Q, R)`).** For `Q = X₁`,
`R = X₂` the resultant of the two constants is `1`, which is not in `(X₁, X₂)`. -/
theorem o3_elimX0_mem_needs_x0 :
    elimX0 (X 1) (X 2) = (1 : MvPolynomial (Fin 4) ℂ) ∧
      (1 : MvPolynomial (Fin 4) ℂ) ∉ Ideal.span {X 1, X 2} := by
  refine ⟨?_, ?_⟩
  · have h1 : MvPolynomial.finSuccEquiv ℂ 3 (X 1 : MvPolynomial (Fin 4) ℂ) = Polynomial.C (X 0) :=
      MvPolynomial.finSuccEquiv_X_succ (j := (0 : Fin 3))
    have h2 : MvPolynomial.finSuccEquiv ℂ 3 (X 2 : MvPolynomial (Fin 4) ℂ) = Polynomial.C (X 1) :=
      MvPolynomial.finSuccEquiv_X_succ (j := (1 : Fin 3))
    rw [elimX0, resX0, h1, h2, Polynomial.natDegree_C, Polynomial.natDegree_C,
      Polynomial.resultant_C_zero_left, pow_zero, map_one]
  · intro h
    have hle : Ideal.span {(X 1 : MvPolynomial (Fin 4) ℂ), X 2} ≤
        RingHom.ker (eval (fun _ : Fin 4 => (0 : ℂ))) := by
      rw [Ideal.span_le]
      intro F hF
      rcases hF with rfl | hF
      · simp
      · rw [Set.mem_singleton_iff] at hF
        subst hF
        simp
    have := hle h
    simp at this

end PiTower.GaGm3MultiHomogeneousChowAndElimination
