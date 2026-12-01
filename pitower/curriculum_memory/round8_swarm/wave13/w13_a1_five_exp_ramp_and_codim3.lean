import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.GroupTheory.CosetCover
import PiTower.Verified.GaGm3RankOneStabilizerClosure

/-!
# W13-A1 (Wave 13, slot 1): box Hilbert differences, the ramp-summed Bézout bound and the
codimension 3 and 4 step on `𝔾_a × 𝔾_m³` (`PiTower.Staging.W13A1FiveExpRampCodim3`)

## Scope (read first)

**The residual hypothesis `hirr` of
`GaGm3RankOneStabilizerClosure.eq_zero_onScale_of_zero_stabilizer_irreducible` is NOT proved
here, and neither is `FrozenRound5.T_R5_five_exponentials`.** No declaration of this file mentions
either target, and no new `Prop` is defined. Every theorem is unconditional: its hypotheses are
conditions on the polynomials, ideals, points and numerical parameters in question. The route
note `w13_a1_route_note.md` (same directory) records what is still missing and why.

Symbols as in `GaGm3BigradedHilbertAndDescent`: `D_W = ∂/∂X₀ - γ X₃ ∂/∂X₃` (`dW γ`), the box
`B(D)` of polynomials with partial degrees `≤ D` (`degBox D`), `JetVanish γ x n P` for
`(D_W^t P)(x) = 0`, `t < n`. New here: `boxPart I D = I ∩ B(D)` and the box Hilbert function
`H(I; D) = dim B(D) - dim (I ∩ B(D))` (`boxHilb I D`).

## Results

* **Lemma 1 (box Hilbert difference).** `boxHilb_sup_span_add_le`: if `P ≠ 0` has partial
  degrees `≤ δ` and is a non-zero-divisor modulo `I`, then for every box `D`
  `H(I + (P); D + δ) + H(I; D) ≤ H(I; D + δ)`. Subtraction form
  `boxHilb_sup_span_add_sub_le`: `H(I + (P); D) + H(I; D - δ) ≤ H(I; D)` for `δ ≤ D`.
  No primary decomposition and no homogenization are used.
* **Lemma 2 (ramp sum).** For ideals `J₂ ≤ J₃ ≤ J₄` with `P₃ ∈ J₃` a non-zero-divisor modulo
  `J₂`, `P₄ ∈ J₄` a non-zero-divisor modulo `J₃`, both of degree `≤ δ`, and `m ≤ H(J₄; D)` for
  every box `D ≥ L`: `ramp_codim_three` (`n m ≤ H(J₃; L + n δ)`), `ramp_codim_two`
  (`m n (n + 1) ≤ 2 H(J₂; L + n δ)`), `ramp_codim_two_sq` (`n² m ≤ H(J₂; L + 2 n δ)`).
  With relatively prime `Q, R ∈ J₂` the Koszul count of `GaGm3BigradedHilbertAndDescent` bounds
  `H(J₂; D)` from above (`boxHilb_add_le_koszul`, polynomial form `boxHilb_le_pairSum`), and
  letting `n → ∞` gives `ramp_bezout_bound_chain`:
  `m ≤ bezoutNumber (deg Q) (deg R) δ`, the intersection number
  `∑_σ q_{σ0} r_{σ1} δ_{σ2} δ_{σ3}` of four divisors on `(ℙ¹)⁴`. On the box `(D₀, D₁, D₁, D₁)`
  this is `≤ 24 D₀ D₁³` (`bezoutNumber_le_box`). No lower bound for an intermediate Hilbert
  function and no Hilbert polynomial are used.
* **Multiplicity Bézout inequality in four variables.** `sum_jet_orders_le_bezout`: if every
  element of `J₄` vanishes to order `≥ n i` along `D_W` at pairwise distinct points `pts i`,
  then `∑ n i ≤ bezoutNumber (deg Q) (deg R) δ`. Regular-sequence form
  `sum_jet_orders_le_bezout_of_regular` (`J₂ = (Q, R)`, `J₃ = (Q, R, P₃)`,
  `J₄ = (Q, R, P₃, P₄)`). The chain form allows any larger ideals on which the jets still
  vanish (for instance saturations at the points).
* **Lemma 3 (codimension 3 and 4 by avoidance).** `exists_nzd_mem_of_not_le_associatedPrimes`:
  a `ℂ`-subspace `V` contained in no associated prime of `R/I` contains a non-zero-divisor
  modulo `I` (finitely many associated primes; a vector space over an infinite field is not a
  finite union of proper subspaces). `regular_chain_or_obstruction`: for relatively prime
  `Q, R ∈ J₂` and a subspace `V ≤ B(δ)`, either an associated prime of `J₂` contains `V`, or
  for some non-zero-divisor `P₃ ∈ V` an associated prime of `J₂ + (P₃)` contains `V`, or the
  multiplicity Bézout inequality holds for all jets vanishing on `J₂` and on `V`.
* **Lattice grid.** `gridJetSum_le_of_chain`: `gridJetSum T S Q ≤ S² t + bezoutNumber …` as
  soon as a chain for `(Q, D_W Q)` vanishes to order `jetOrder - t` at the grid points;
  `gridJetSum_le_of_dW_regular_chain` (generators in the span of `D_W^s Q`, `s ≤ t`);
  `weighted_estimate_of_chain`: for one `Q` and `N ≥ 384`, such a chain with
  `16 t ≤ N¹¹ (deg₁ Q + deg₂ Q + deg₃ Q)` and intersection number `≤ 24 deg₀ Q · N²¹` gives the
  weighted inequality that `hirr` asks for.
* **O3 controls.** `o3_hilbert_difference_needs_nzd` (`I = (X₀)`, `P = X₀`: Lemma 1 fails
  without the non-zero-divisor hypothesis). `o3_trivial_stabilizer_obstruction`
  (`Q = X₁ X₀ + X₂`): `Q` satisfies the hypotheses that `hirr` puts on a polynomial, apart from
  the upper degree bounds, which are not part of the statement (all partial degrees are `≤ 1`)
  (irreducible, involves `X₀` and `X₁`, relatively prime to `D_W Q`, trivial lattice stabilizer
  when `e^{a l τ} ≠ e^{b l τ}` for `l ≠ 0`), yet the proper ideal `(Q, D_W Q) = (X₁, X₂)`
  contains every translate and every `D_W`-iterate of `Q`, so none of them is a
  non-zero-divisor modulo it. The component `{X₁ = X₂ = 0}` contains no lattice point: the
  control refutes only the form of the codimension-3 step that is not localized at the grid.
* **Positive control (one corollary).** `weighted_estimate_obsPoly`: for the same
  `Q = X₁ X₀ + X₂` the unit chain `J₂ = J₃ = J₄ = ⊤`, `t = 1` meets the hypotheses of
  `weighted_estimate_of_chain`, so the weighted inequality of `hirr` holds for this `Q` and all
  `N ≥ 384`. It exercises only the term `S² t`; the intersection number is `0` there.

## What is still missing for `hirr`

Chain data as in `weighted_estimate_of_chain` for every admissible `Q` and all large `N`. This is
a sufficient condition; it is not known to hold, and no falsification run was made on it or on
`hirr`. See the route note for the obstruction (components of `V(Q, D_W Q)` through lattice
points along which `Q` has large contact order, and the non-uniform orders in `gridJetSum`).

## O5

`routine`: the bookkeeping lemmas, the scale arithmetic and the O3 controls. `first
formalization` (within this repository and the pinned Mathlib only; no literature search was
made): Lemma 1, the ramp sum, `ramp_bezout_bound_chain`, `sum_jet_orders_le_bezout`,
`exists_nzd_mem_of_not_le_associatedPrimes`, `regular_chain_or_obstruction`. The statements are
elementary companions of known results (Bézout's theorem on `(ℙ¹)⁴`, prime avoidance); nothing
here is new mathematics. Evidence class: Lean elaboration by the staging check only (no
`lake build`, no Gate 5 replay, no CI run). Bearing on the primary target: `none`; `tool` for
`T_R5_five_exponentials`.
-/

namespace PiTower.Staging.W13A1FiveExpRampCodim3

open Complex Finset MvPolynomial
open PiTower.ZeroEstimateGaGm3TwoVar
open PiTower.GaGm3TorusAndSubgroupZeroEstimate
open PiTower.GaGm3IrreducibleWeightedReduction
open PiTower.GaGm3TranslationAndStabilizer
open PiTower.GaGm3BigradedHilbertAndDescent
open PiTower.GaGm3RankOneStabilizerClosure

/-! ## Section 1: the box Hilbert function and Lemma 1 -/

/-- `I ∩ B(D)`: the elements of the ideal `I` with partial degrees `≤ D`. -/
noncomputable def boxPart (I : Ideal (MvPolynomial (Fin 4) ℂ)) (D : Fin 4 → ℕ) :
    Submodule ℂ (MvPolynomial (Fin 4) ℂ) :=
  I.restrictScalars ℂ ⊓ degBox D

theorem mem_boxPart {I : Ideal (MvPolynomial (Fin 4) ℂ)} {D : Fin 4 → ℕ}
    {f : MvPolynomial (Fin 4) ℂ} : f ∈ boxPart I D ↔ f ∈ I ∧ f ∈ degBox D := Iff.rfl

theorem boxPart_le_degBox (I : Ideal (MvPolynomial (Fin 4) ℂ)) (D : Fin 4 → ℕ) :
    boxPart I D ≤ degBox D := inf_le_right

theorem finiteDimensional_boxPart (I : Ideal (MvPolynomial (Fin 4) ℂ)) (D : Fin 4 → ℕ) :
    FiniteDimensional ℂ (boxPart I D) := by
  have := finiteDimensional_degBox D
  exact Submodule.finiteDimensional_of_le (boxPart_le_degBox I D)

theorem finrank_boxPart_le (I : Ideal (MvPolynomial (Fin 4) ℂ)) (D : Fin 4 → ℕ) :
    Module.finrank ℂ (boxPart I D) ≤ ∏ i, (D i + 1) := by
  have := finiteDimensional_degBox D
  rw [← finrank_degBox D]
  exact Submodule.finrank_mono (boxPart_le_degBox I D)

/-- **Box Hilbert function** `H(I; D) = dim B(D) - dim (I ∩ B(D))`, the dimension of the image of
`B(D)` in the quotient by `I`. -/
noncomputable def boxHilb (I : Ideal (MvPolynomial (Fin 4) ℂ)) (D : Fin 4 → ℕ) : ℕ :=
  ∏ i, (D i + 1) - Module.finrank ℂ (boxPart I D)

theorem boxHilb_add_finrank (I : Ideal (MvPolynomial (Fin 4) ℂ)) (D : Fin 4 → ℕ) :
    boxHilb I D + Module.finrank ℂ (boxPart I D) = ∏ i, (D i + 1) := by
  have := finrank_boxPart_le I D
  unfold boxHilb
  omega

theorem boxHilb_anti {I J : Ideal (MvPolynomial (Fin 4) ℂ)} (h : I ≤ J) (D : Fin 4 → ℕ) :
    boxHilb J D ≤ boxHilb I D := by
  have := finiteDimensional_boxPart J D
  have h1 : Module.finrank ℂ (boxPart I D) ≤ Module.finrank ℂ (boxPart J D) :=
    Submodule.finrank_mono fun f hf => ⟨h hf.1, hf.2⟩
  have h2 := boxHilb_add_finrank I D
  have h3 := boxHilb_add_finrank J D
  omega

theorem boxHilb_top (D : Fin 4 → ℕ) : boxHilb ⊤ D = 0 := by
  have h : boxPart ⊤ D = degBox D := le_antisymm (boxPart_le_degBox ⊤ D) fun f hf => ⟨trivial, hf⟩
  unfold boxHilb
  rw [h, finrank_degBox, Nat.sub_self]

/-- **Lemma 1 (box Hilbert difference, forward form).** If `P ≠ 0` has partial degrees `≤ δ` and
is a non-zero-divisor modulo `I`, then `H(I + (P); D + δ) + H(I; D) ≤ H(I; D + δ)`: inside
`B(D + δ)` the spaces `I ∩ B(D + δ)` and `P · B(D)` both lie in `I + (P)`, and their
intersection is `P · (I ∩ B(D))`. -/
theorem boxHilb_sup_span_add_le {I : Ideal (MvPolynomial (Fin 4) ℂ)}
    {P : MvPolynomial (Fin 4) ℂ} {δ : Fin 4 → ℕ} (hP : P ≠ 0) (hPδ : P ∈ degBox δ)
    (hnzd : ∀ g, P * g ∈ I → g ∈ I) (D : Fin 4 → ℕ) :
    boxHilb (I ⊔ Ideal.span {P}) (fun i => D i + δ i) + boxHilb I D ≤
      boxHilb I (fun i => D i + δ i) := by
  have hVle : mulBox P D ≤ degBox (fun i => D i + δ i) :=
    mulBox_le_degBox P fun i => by have := hPδ i; omega
  have hsup : boxPart I (fun i => D i + δ i) ⊔ mulBox P D ≤
      boxPart (I ⊔ Ideal.span {P}) (fun i => D i + δ i) := by
    refine sup_le (fun f hf => ⟨Ideal.mem_sup_left hf.1, hf.2⟩) fun f hf => ⟨?_, hVle hf⟩
    obtain ⟨A, -, rfl⟩ := mem_mulBox.mp hf
    exact Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self P))
  have hinf : boxPart I (fun i => D i + δ i) ⊓ mulBox P D ≤
      (boxPart I D).map (LinearMap.mulLeft ℂ P) := by
    rintro f ⟨hfI, hfV⟩
    obtain ⟨A, hA, rfl⟩ := mem_mulBox.mp hfV
    exact Submodule.mem_map.mpr ⟨A, ⟨hnzd A hfI.1, hA⟩, rfl⟩
  have i1 := finiteDimensional_boxPart I (fun i => D i + δ i)
  have i2 := finiteDimensional_mulBox P D
  have i3 := finiteDimensional_boxPart (I ⊔ Ideal.span {P}) (fun i => D i + δ i)
  have i4 := finiteDimensional_boxPart I D
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (boxPart I (fun i => D i + δ i)) (mulBox P D)
  have h2 : Module.finrank ℂ ↥(boxPart I (fun i => D i + δ i) ⊓ mulBox P D) ≤
      Module.finrank ℂ (boxPart I D) :=
    (Submodule.finrank_mono hinf).trans (Submodule.finrank_map_le _ _)
  have h3 := Submodule.finrank_mono hsup
  rw [finrank_mulBox hP] at h1
  have e1 := boxHilb_add_finrank (I ⊔ Ideal.span {P}) (fun i => D i + δ i)
  have e2 := boxHilb_add_finrank I D
  have e3 := boxHilb_add_finrank I (fun i => D i + δ i)
  omega

/-- **Lemma 1 (subtraction form)**: `H(I + (P); D) + H(I; D - δ) ≤ H(I; D)` for `δ ≤ D`. -/
theorem boxHilb_sup_span_add_sub_le {I : Ideal (MvPolynomial (Fin 4) ℂ)}
    {P : MvPolynomial (Fin 4) ℂ} {δ D : Fin 4 → ℕ} (hP : P ≠ 0) (hPδ : P ∈ degBox δ)
    (hδD : ∀ i, δ i ≤ D i) (hnzd : ∀ g, P * g ∈ I → g ∈ I) :
    boxHilb (I ⊔ Ideal.span {P}) D + boxHilb I (fun i => D i - δ i) ≤ boxHilb I D := by
  have h := boxHilb_sup_span_add_le hP hPδ hnzd (fun i => D i - δ i)
  have e : (fun i => D i - δ i + δ i) = D := funext fun i => Nat.sub_add_cancel (hδD i)
  rwa [e] at h

/-! ## Section 2 (Lemma 2, first half): summing Lemma 1 along a ramp of boxes -/

/-- The ramp box `L + n δ`. -/
def rampBox (L δ : Fin 4 → ℕ) (n : ℕ) : Fin 4 → ℕ := fun i => L i + n * δ i

theorem rampBox_succ (L δ : Fin 4 → ℕ) (n : ℕ) :
    rampBox L δ (n + 1) = fun i => rampBox L δ n i + δ i := by
  funext i
  simp only [rampBox]
  ring

theorem le_rampBox (L δ : Fin 4 → ℕ) (n : ℕ) (i : Fin 4) : L i ≤ rampBox L δ n i :=
  Nat.le_add_right _ _

/-- **Ramp sum, codimension 3.** If `P₄ ∈ J₄` is a non-zero-divisor modulo `J₃ ≤ J₄` and every
box `D ≥ L` has `m ≤ H(J₄; D)`, then `n m ≤ H(J₃; L + n δ)`. -/
theorem ramp_codim_three {J₃ J₄ : Ideal (MvPolynomial (Fin 4) ℂ)} {P₄ : MvPolynomial (Fin 4) ℂ}
    {δ : Fin 4 → ℕ} (hP₄ : P₄ ≠ 0) (hP₄δ : P₄ ∈ degBox δ)
    (hnzd₄ : ∀ g, P₄ * g ∈ J₃ → g ∈ J₃) (h34 : J₃ ≤ J₄) (hP₄J : P₄ ∈ J₄) {m : ℕ}
    {L : Fin 4 → ℕ} (hm : ∀ D : Fin 4 → ℕ, (∀ i, L i ≤ D i) → m ≤ boxHilb J₄ D) (n : ℕ) :
    n * m ≤ boxHilb J₃ (rampBox L δ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := boxHilb_sup_span_add_le hP₄ hP₄δ hnzd₄ (rampBox L δ n)
    rw [← rampBox_succ] at h1
    have h2 : boxHilb J₄ (rampBox L δ (n + 1)) ≤
        boxHilb (J₃ ⊔ Ideal.span {P₄}) (rampBox L δ (n + 1)) :=
      boxHilb_anti (sup_le h34 ((Ideal.span_singleton_le_iff_mem _).mpr hP₄J)) _
    have h3 := hm (rampBox L δ (n + 1)) (le_rampBox L δ (n + 1))
    have h4 : (n + 1) * m = n * m + m := by ring
    omega

/-- **Ramp sum, codimension 2.** One more summation: `m n (n + 1) ≤ 2 H(J₂; L + n δ)`. -/
theorem ramp_codim_two {J₂ J₃ J₄ : Ideal (MvPolynomial (Fin 4) ℂ)}
    {P₃ P₄ : MvPolynomial (Fin 4) ℂ} {δ : Fin 4 → ℕ} (hP₃ : P₃ ≠ 0) (hP₃δ : P₃ ∈ degBox δ)
    (hP₄ : P₄ ≠ 0) (hP₄δ : P₄ ∈ degBox δ) (hnzd₃ : ∀ g, P₃ * g ∈ J₂ → g ∈ J₂)
    (hnzd₄ : ∀ g, P₄ * g ∈ J₃ → g ∈ J₃) (h23 : J₂ ≤ J₃) (h34 : J₃ ≤ J₄) (hP₃J : P₃ ∈ J₃)
    (hP₄J : P₄ ∈ J₄) {m : ℕ} {L : Fin 4 → ℕ}
    (hm : ∀ D : Fin 4 → ℕ, (∀ i, L i ≤ D i) → m ≤ boxHilb J₄ D) (n : ℕ) :
    m * (n * (n + 1)) ≤ 2 * boxHilb J₂ (rampBox L δ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := boxHilb_sup_span_add_le hP₃ hP₃δ hnzd₃ (rampBox L δ n)
    rw [← rampBox_succ] at h1
    have h2 : boxHilb J₃ (rampBox L δ (n + 1)) ≤
        boxHilb (J₂ ⊔ Ideal.span {P₃}) (rampBox L δ (n + 1)) :=
      boxHilb_anti (sup_le h23 ((Ideal.span_singleton_le_iff_mem _).mpr hP₃J)) _
    have h3 := ramp_codim_three hP₄ hP₄δ hnzd₄ h34 hP₄J hm (n + 1)
    have h4 : m * ((n + 1) * (n + 1 + 1)) = m * (n * (n + 1)) + 2 * ((n + 1) * m) := by ring
    omega

/-- The ramp sum in the form `n² m ≤ H(J₂; L + 2 n δ)`. -/
theorem ramp_codim_two_sq {J₂ J₃ J₄ : Ideal (MvPolynomial (Fin 4) ℂ)}
    {P₃ P₄ : MvPolynomial (Fin 4) ℂ} {δ : Fin 4 → ℕ} (hP₃ : P₃ ≠ 0) (hP₃δ : P₃ ∈ degBox δ)
    (hP₄ : P₄ ≠ 0) (hP₄δ : P₄ ∈ degBox δ) (hnzd₃ : ∀ g, P₃ * g ∈ J₂ → g ∈ J₂)
    (hnzd₄ : ∀ g, P₄ * g ∈ J₃ → g ∈ J₃) (h23 : J₂ ≤ J₃) (h34 : J₃ ≤ J₄) (hP₃J : P₃ ∈ J₃)
    (hP₄J : P₄ ∈ J₄) {m : ℕ} {L : Fin 4 → ℕ}
    (hm : ∀ D : Fin 4 → ℕ, (∀ i, L i ≤ D i) → m ≤ boxHilb J₄ D) (n : ℕ) :
    n ^ 2 * m ≤ boxHilb J₂ (rampBox L δ (2 * n)) := by
  have h := ramp_codim_two hP₃ hP₃δ hP₄ hP₄δ hnzd₃ hnzd₄ h23 h34 hP₃J hP₄J hm (2 * n)
  nlinarith [Nat.zero_le (m * n)]

/-! ## Section 3: Koszul upper bound in polynomial form, and the limit along the ramp -/

/-- Second difference of the product of four linear forms. -/
theorem koszul_poly_bound (q0 q1 q2 q3 r0 r1 r2 r3 s0 s1 s2 s3 : ℕ) :
    (q0 + r0 + s0) * (q1 + r1 + s1) * (q2 + r2 + s2) * (q3 + r3 + s3) + s0 * s1 * s2 * s3 ≤
      (r0 + s0) * (r1 + s1) * (r2 + s2) * (r3 + s3) +
        (q0 + s0) * (q1 + s1) * (q2 + s2) * (q3 + s3) +
        ((q0 * r1 + q1 * r0) * ((q2 + r2 + s2) * (q3 + r3 + s3)) +
          (q0 * r2 + q2 * r0) * ((q1 + r1 + s1) * (q3 + r3 + s3)) +
          (q0 * r3 + q3 * r0) * ((q1 + r1 + s1) * (q2 + r2 + s2)) +
          (q1 * r2 + q2 * r1) * ((q0 + r0 + s0) * (q3 + r3 + s3)) +
          (q1 * r3 + q3 * r1) * ((q0 + r0 + s0) * (q2 + r2 + s2)) +
          (q2 * r3 + q3 * r2) * ((q0 + r0 + s0) * (q1 + r1 + s1))) := by
  have h : (0 : ℤ) ≤ ((r0 + s0) * (r1 + s1) * (r2 + s2) * (r3 + s3) +
        (q0 + s0) * (q1 + s1) * (q2 + s2) * (q3 + s3) +
        ((q0 * r1 + q1 * r0) * ((q2 + r2 + s2) * (q3 + r3 + s3)) +
          (q0 * r2 + q2 * r0) * ((q1 + r1 + s1) * (q3 + r3 + s3)) +
          (q0 * r3 + q3 * r0) * ((q1 + r1 + s1) * (q2 + r2 + s2)) +
          (q1 * r2 + q2 * r1) * ((q0 + r0 + s0) * (q3 + r3 + s3)) +
          (q1 * r3 + q3 * r1) * ((q0 + r0 + s0) * (q2 + r2 + s2)) +
          (q2 * r3 + q3 * r2) * ((q0 + r0 + s0) * (q1 + r1 + s1))) : ℤ) -
      ((q0 + r0 + s0) * (q1 + r1 + s1) * (q2 + r2 + s2) * (q3 + r3 + s3) + s0 * s1 * s2 * s3) := by
    ring_nf
    positivity
  exact_mod_cast sub_nonneg.mp h

/-- A quadratic lower bound valid for every `k` bounds the leading coefficient. -/
theorem le_of_forall_quadratic {m A B C : ℕ}
    (h : ∀ k : ℕ, m * (k * (k + 1)) ≤ A * k ^ 2 + B * k + C) : m ≤ A := by
  by_contra hlt
  push Not at hlt
  have hk := h (B + C + 1)
  have h1 : (A + 1) * ((B + C + 1) * (B + C + 1 + 1)) ≤ m * ((B + C + 1) * (B + C + 1 + 1)) :=
    Nat.mul_le_mul_right _ hlt
  nlinarith [Nat.zero_le (A * (B + C + 1)), Nat.zero_le (B * C), Nat.zero_le (C * C),
    Nat.zero_le (B * B)]

/-- The six mixed terms `∑_{i<j} (qᵢ rⱼ + qⱼ rᵢ) y_k y_l`, `{k, l}` the complement of `{i, j}`. -/
def pairSum (q r y : Fin 4 → ℕ) : ℕ :=
  (q 0 * r 1 + q 1 * r 0) * (y 2 * y 3) + (q 0 * r 2 + q 2 * r 0) * (y 1 * y 3) +
    (q 0 * r 3 + q 3 * r 0) * (y 1 * y 2) + (q 1 * r 2 + q 2 * r 1) * (y 0 * y 3) +
    (q 1 * r 3 + q 3 * r 1) * (y 0 * y 2) + (q 2 * r 3 + q 3 * r 2) * (y 0 * y 1)

/-- The intersection number on `(ℙ¹)⁴` of four divisors of multidegrees `q, r, δ, δ`:
`∑_σ q_{σ0} r_{σ1} δ_{σ2} δ_{σ3}` over the 24 permutations. The definition is `2 * pairSum`; that
this equals the sum over permutations is a hand computation and is not proved in this file. -/
def bezoutNumber (q r δ : Fin 4 → ℕ) : ℕ := 2 * pairSum q r δ

theorem pairSum_mono {q r y q' r' y' : Fin 4 → ℕ} (hq : ∀ i, q i ≤ q' i) (hr : ∀ i, r i ≤ r' i)
    (hy : ∀ i, y i ≤ y' i) : pairSum q r y ≤ pairSum q' r' y' := by
  unfold pairSum
  gcongr <;> first | exact hq _ | exact hr _ | exact hy _

/-- On the box `(D₀, D₁, D₁, D₁)` the intersection number is at most `24 D₀ D₁³`. -/
theorem bezoutNumber_le_box {q r δ : Fin 4 → ℕ} {D₀ D₁ : ℕ}
    (hq : ∀ i, q i ≤ ![D₀, D₁, D₁, D₁] i) (hr : ∀ i, r i ≤ ![D₀, D₁, D₁, D₁] i)
    (hδ : ∀ i, δ i ≤ ![D₀, D₁, D₁, D₁] i) : bezoutNumber q r δ ≤ 24 * D₀ * D₁ ^ 3 := by
  have h := pairSum_mono hq hr hδ
  unfold bezoutNumber
  have e : pairSum ![D₀, D₁, D₁, D₁] ![D₀, D₁, D₁, D₁] ![D₀, D₁, D₁, D₁] = 12 * D₀ * D₁ ^ 3 := by
    simp [pairSum]
    ring
  rw [e] at h
  linarith

/-- **Koszul upper bound.** For relatively prime `Q, R ∈ J₂` and a box `D ≥ deg Q + deg R`:
`H(J₂; D) + N(D - deg Q) + N(D - deg R) ≤ N(D) + N(D - deg Q - deg R)`, `N(e) = ∏ (eᵢ + 1)`.
Only an upper bound: the ideal may meet the box in more than `Q · B + R · B`. -/
theorem boxHilb_add_le_koszul {Q R : MvPolynomial (Fin 4) ℂ} (hQ : Q ≠ 0) (hR : R ≠ 0)
    (hrel : IsRelPrime Q R) {J₂ : Ideal (MvPolynomial (Fin 4) ℂ)} (hQJ : Q ∈ J₂) (hRJ : R ∈ J₂)
    (D : Fin 4 → ℕ) (hD : ∀ i, Q.degreeOf i + R.degreeOf i ≤ D i) :
    boxHilb J₂ D + (∏ i, (D i - Q.degreeOf i + 1) + ∏ i, (D i - R.degreeOf i + 1)) ≤
      ∏ i, (D i + 1) + ∏ i, (D i - Q.degreeOf i - R.degreeOf i + 1) := by
  have hle : mulBox Q (fun i => D i - Q.degreeOf i) ⊔ mulBox R (fun i => D i - R.degreeOf i) ≤
      boxPart J₂ D := by
    refine sup_le (fun f hf => ⟨?_, mulBox_le_degBox Q (fun i => by have := hD i; omega) hf⟩)
      fun f hf => ⟨?_, mulBox_le_degBox R (fun i => by have := hD i; omega) hf⟩
    · obtain ⟨A, -, rfl⟩ := mem_mulBox.mp hf
      exact J₂.mul_mem_right _ hQJ
    · obtain ⟨A, -, rfl⟩ := mem_mulBox.mp hf
      exact J₂.mul_mem_right _ hRJ
  have := finiteDimensional_boxPart J₂ D
  have h1 := Submodule.finrank_mono hle
  have h2 := finrank_mulBox_sup_add hQ hR hrel D hD
  have h3 := boxHilb_add_finrank J₂ D
  omega

/-- **Koszul upper bound, polynomial form**: `H(J₂; D) ≤ ∑_{i<j} (qᵢ rⱼ + qⱼ rᵢ) (D_k+1)(D_l+1)`. -/
theorem boxHilb_le_pairSum {Q R : MvPolynomial (Fin 4) ℂ} (hQ : Q ≠ 0) (hR : R ≠ 0)
    (hrel : IsRelPrime Q R) {J₂ : Ideal (MvPolynomial (Fin 4) ℂ)} (hQJ : Q ∈ J₂) (hRJ : R ∈ J₂)
    (D : Fin 4 → ℕ) (hD : ∀ i, Q.degreeOf i + R.degreeOf i ≤ D i) :
    boxHilb J₂ D ≤
      pairSum (fun i => Q.degreeOf i) (fun i => R.degreeOf i) (fun i => D i + 1) := by
  have h := boxHilb_add_le_koszul hQ hR hrel hQJ hRJ D hD
  simp only [Fin.prod_univ_four] at h
  have key := koszul_poly_bound (Q.degreeOf 0) (Q.degreeOf 1) (Q.degreeOf 2) (Q.degreeOf 3)
    (R.degreeOf 0) (R.degreeOf 1) (R.degreeOf 2) (R.degreeOf 3)
    (D 0 - Q.degreeOf 0 - R.degreeOf 0 + 1) (D 1 - Q.degreeOf 1 - R.degreeOf 1 + 1)
    (D 2 - Q.degreeOf 2 - R.degreeOf 2 + 1) (D 3 - Q.degreeOf 3 - R.degreeOf 3 + 1)
  have e : ∀ i, R.degreeOf i + (D i - Q.degreeOf i - R.degreeOf i + 1) = D i - Q.degreeOf i + 1 ∧
      Q.degreeOf i + (D i - Q.degreeOf i - R.degreeOf i + 1) = D i - R.degreeOf i + 1 ∧
      Q.degreeOf i + R.degreeOf i + (D i - Q.degreeOf i - R.degreeOf i + 1) = D i + 1 :=
    fun i => by have := hD i; omega
  simp only [(e 0).1, (e 1).1, (e 2).1, (e 3).1, (e 0).2.1, (e 1).2.1, (e 2).2.1, (e 3).2.1,
    (e 0).2.2, (e 1).2.2, (e 2).2.2, (e 3).2.2] at key
  simp only [pairSum]
  omega

/-- Along a ramp the mixed sum is a quadratic polynomial in `n` with leading coefficient
`pairSum q r δ`. -/
theorem pairSum_ramp (q r l δ : Fin 4 → ℕ) : ∃ B : ℕ, ∀ n : ℕ,
    pairSum q r (fun i => l i + n * δ i) = pairSum q r δ * n ^ 2 + B * n + pairSum q r l := by
  refine ⟨(q 0 * r 1 + q 1 * r 0) * (δ 2 * l 3 + δ 3 * l 2) +
    (q 0 * r 2 + q 2 * r 0) * (δ 1 * l 3 + δ 3 * l 1) +
    (q 0 * r 3 + q 3 * r 0) * (δ 1 * l 2 + δ 2 * l 1) +
    (q 1 * r 2 + q 2 * r 1) * (δ 0 * l 3 + δ 3 * l 0) +
    (q 1 * r 3 + q 3 * r 1) * (δ 0 * l 2 + δ 2 * l 0) +
    (q 2 * r 3 + q 3 * r 2) * (δ 0 * l 1 + δ 1 * l 0), fun n => ?_⟩
  simp only [pairSum]
  ring

/-- **Lemma 2 (ramp-summed Bézout bound, chain form).** Let `Q, R ∈ J₂` be relatively prime,
`J₂ ≤ J₃ ≤ J₄`, `P₃ ∈ J₃` a non-zero-divisor modulo `J₂`, `P₄ ∈ J₄` a non-zero-divisor modulo
`J₃`, both with partial degrees `≤ δ`. If every box `D ≥ L` has `m ≤ H(J₄; D)`, then
`m ≤ ∑_σ q_{σ0} r_{σ1} δ_{σ2} δ_{σ3}`, the intersection number on `(ℙ¹)⁴`. -/
theorem ramp_bezout_bound_chain {Q R P₃ P₄ : MvPolynomial (Fin 4) ℂ} (hQ : Q ≠ 0) (hR : R ≠ 0)
    (hrel : IsRelPrime Q R) {δ : Fin 4 → ℕ} (hP₃δ : P₃ ∈ degBox δ) (hP₄δ : P₄ ∈ degBox δ)
    {J₂ J₃ J₄ : Ideal (MvPolynomial (Fin 4) ℂ)} (hQJ : Q ∈ J₂) (hRJ : R ∈ J₂)
    (h23 : J₂ ≤ J₃) (h34 : J₃ ≤ J₄) (hP₃J : P₃ ∈ J₃) (hP₄J : P₄ ∈ J₄)
    (hnzd₃ : ∀ g, P₃ * g ∈ J₂ → g ∈ J₂) (hnzd₄ : ∀ g, P₄ * g ∈ J₃ → g ∈ J₃)
    {m : ℕ} {L : Fin 4 → ℕ} (hm : ∀ D : Fin 4 → ℕ, (∀ i, L i ≤ D i) → m ≤ boxHilb J₄ D) :
    m ≤ bezoutNumber (fun i => Q.degreeOf i) (fun i => R.degreeOf i) δ := by
  have htop : ∀ J : Ideal (MvPolynomial (Fin 4) ℂ), J = ⊤ → J ≤ J₄ → m = 0 := by
    intro J hJ hle
    have h1 := hm L fun _ => le_rfl
    have h2 := boxHilb_anti hle L
    rw [hJ, boxHilb_top] at h2
    omega
  by_cases hP₃ : P₃ = 0
  · rw [htop J₂ (Ideal.eq_top_of_isUnit_mem _ (hnzd₃ 1 (by simp [hP₃])) isUnit_one)
      (h23.trans h34)]
    exact Nat.zero_le _
  by_cases hP₄ : P₄ = 0
  · rw [htop J₃ (Ideal.eq_top_of_isUnit_mem _ (hnzd₄ 1 (by simp [hP₄])) isUnit_one) h34]
    exact Nat.zero_le _
  have hm' : ∀ D : Fin 4 → ℕ, (∀ i, L i + Q.degreeOf i + R.degreeOf i ≤ D i) →
      m ≤ boxHilb J₄ D := fun D hD => hm D fun i => by have := hD i; omega
  have h2 := fun n => ramp_codim_two hP₃ hP₃δ hP₄ hP₄δ hnzd₃ hnzd₄ h23 h34 hP₃J hP₄J hm' n
  have hk : ∀ n, boxHilb J₂ (rampBox (fun i => L i + Q.degreeOf i + R.degreeOf i) δ n) ≤
      pairSum (fun i => Q.degreeOf i) (fun i => R.degreeOf i)
        (fun i => (L i + Q.degreeOf i + R.degreeOf i + 1) + n * δ i) := fun n => by
    have h := boxHilb_le_pairSum hQ hR hrel hQJ hRJ
      (rampBox (fun i => L i + Q.degreeOf i + R.degreeOf i) δ n)
      fun i => by simp only [rampBox]; omega
    have e : (fun i => rampBox (fun i => L i + Q.degreeOf i + R.degreeOf i) δ n i + 1) =
        fun i => (L i + Q.degreeOf i + R.degreeOf i + 1) + n * δ i :=
      funext fun i => by simp only [rampBox]; omega
    rwa [e] at h
  obtain ⟨B, hB⟩ := pairSum_ramp (fun i => Q.degreeOf i) (fun i => R.degreeOf i)
    (fun i => L i + Q.degreeOf i + R.degreeOf i + 1) δ
  unfold bezoutNumber
  refine le_of_forall_quadratic (B := 2 * B)
    (C := 2 * pairSum (fun i => Q.degreeOf i) (fun i => R.degreeOf i)
      (fun i => L i + Q.degreeOf i + R.degreeOf i + 1)) fun n => ?_
  have h3 := h2 n
  have h4 := hk n
  rw [hB n] at h4
  linarith

/-! ## Section 4: the multiplicity Bézout inequality for `D_W`-jets -/

/-- The polynomials vanishing to order `≥ n` along `D_W` at `x`: an ideal, by the Leibniz rule. -/
def jetIdeal (γ : ℂ) (x : Fin 4 → ℂ) (n : ℕ) : Ideal (MvPolynomial (Fin 4) ℂ) where
  carrier := {f | JetVanish γ x n f}
  add_mem' := fun hf hg => jetVanish_add hf hg
  zero_mem' := jetVanish_zero γ x n
  smul_mem' := fun A _ hf => jetVanish_mul_left hf A

theorem mem_jetIdeal {γ : ℂ} {x : Fin 4 → ℂ} {n : ℕ} {f : MvPolynomial (Fin 4) ℂ} :
    f ∈ jetIdeal γ x n ↔ JetVanish γ x n f := Iff.rfl

/-- **Four-variable multiplicity Bézout inequality along `D_W` (chain form).** In the setting of
`ramp_bezout_bound_chain`, if every element of `J₄` vanishes to order `≥ n i` along `D_W` at the
pairwise distinct points `pts i`, then `∑ n i` is at most the intersection number. The Hermite
jet lower bound of `GaGm3BigradedHilbertAndDescent` supplies `∑ n i ≤ H(J₄; D)` on large boxes. -/
theorem sum_jet_orders_le_bezout {ι : Type*} [Fintype ι] [DecidableEq ι] (γ : ℂ)
    {Q R P₃ P₄ : MvPolynomial (Fin 4) ℂ} (hQ : Q ≠ 0) (hR : R ≠ 0) (hrel : IsRelPrime Q R)
    {δ : Fin 4 → ℕ} (hP₃δ : P₃ ∈ degBox δ) (hP₄δ : P₄ ∈ degBox δ)
    {J₂ J₃ J₄ : Ideal (MvPolynomial (Fin 4) ℂ)} (hQJ : Q ∈ J₂) (hRJ : R ∈ J₂)
    (h23 : J₂ ≤ J₃) (h34 : J₃ ≤ J₄) (hP₃J : P₃ ∈ J₃) (hP₄J : P₄ ∈ J₄)
    (hnzd₃ : ∀ g, P₃ * g ∈ J₂ → g ∈ J₂) (hnzd₄ : ∀ g, P₄ * g ∈ J₃ → g ∈ J₃)
    (pts : ι → Fin 4 → ℂ) (hpts : Function.Injective pts) (n : ι → ℕ)
    (hjet : ∀ i, J₄ ≤ jetIdeal γ (pts i) (n i)) :
    ∑ i, n i ≤ bezoutNumber (fun i => Q.degreeOf i) (fun i => R.degreeOf i) δ := by
  refine ramp_bezout_bound_chain hQ hR hrel hP₃δ hP₄δ hQJ hRJ h23 h34 hP₃J hP₄J hnzd₃ hnzd₄
    (L := fun _ => ∑ i, n i) fun D hD => ?_
  have h := sum_add_finrank_le_of_jetVanish γ pts n D (hD 0)
    (fun i j hij => by
      obtain ⟨e, he⟩ := Function.ne_iff.mp (hpts.ne hij)
      exact ⟨e, hD e, he⟩)
    (boxPart J₄ D) (boxPart_le_degBox J₄ D) (fun f hf i => hjet i hf.1)
  have := boxHilb_add_finrank J₄ D
  omega

/-- **The same for a regular sequence `Q, R, P₃, P₄`** (`J₂ = (Q, R)`, `J₃ = (Q, R, P₃)`,
`J₄ = (Q, R, P₃, P₄)`). -/
theorem sum_jet_orders_le_bezout_of_regular {ι : Type*} [Fintype ι] [DecidableEq ι] (γ : ℂ)
    {Q R P₃ P₄ : MvPolynomial (Fin 4) ℂ} (hQ : Q ≠ 0) (hR : R ≠ 0) (hrel : IsRelPrime Q R)
    {δ : Fin 4 → ℕ} (hP₃δ : P₃ ∈ degBox δ) (hP₄δ : P₄ ∈ degBox δ)
    (hnzd₃ : ∀ g, P₃ * g ∈ Ideal.span {Q, R} → g ∈ Ideal.span {Q, R})
    (hnzd₄ : ∀ g, P₄ * g ∈ Ideal.span {Q, R} ⊔ Ideal.span {P₃} →
      g ∈ Ideal.span {Q, R} ⊔ Ideal.span {P₃})
    (pts : ι → Fin 4 → ℂ) (hpts : Function.Injective pts) (n : ι → ℕ)
    (hjQ : ∀ i, JetVanish γ (pts i) (n i) Q) (hjR : ∀ i, JetVanish γ (pts i) (n i) R)
    (hjP₃ : ∀ i, JetVanish γ (pts i) (n i) P₃) (hjP₄ : ∀ i, JetVanish γ (pts i) (n i) P₄) :
    ∑ i, n i ≤ bezoutNumber (fun i => Q.degreeOf i) (fun i => R.degreeOf i) δ :=
  sum_jet_orders_le_bezout γ hQ hR hrel hP₃δ hP₄δ
    (J₄ := Ideal.span {Q, R} ⊔ Ideal.span {P₃} ⊔ Ideal.span {P₄})
    (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)) le_sup_left le_sup_left
    (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) hnzd₃ hnzd₄ pts hpts n
    fun i => sup_le (sup_le (Ideal.span_le.mpr (by
        rintro f (rfl | rfl)
        exacts [hjQ i, hjR i]))
      ((Ideal.span_singleton_le_iff_mem _).mpr (hjP₃ i)))
      ((Ideal.span_singleton_le_iff_mem _).mpr (hjP₄ i))

/-! ## Section 5 (Lemma 3): non-zero-divisors by avoidance, and the obstruction trichotomy -/

/-- **Non-zero-divisor in a given `ℂ`-subspace.** If no associated prime of `R/I` contains the
subspace `V`, some element of `V` is a non-zero-divisor modulo `I`. -/
theorem exists_nzd_mem_of_not_le_associatedPrimes (I : Ideal (MvPolynomial (Fin 4) ℂ))
    (V : Submodule ℂ (MvPolynomial (Fin 4) ℂ))
    (hV : ∀ 𝔭 ∈ associatedPrimes (MvPolynomial (Fin 4) ℂ) (MvPolynomial (Fin 4) ℂ ⧸ I),
      ¬ V ≤ 𝔭.restrictScalars ℂ) :
    ∃ P ∈ V, ∀ g, P * g ∈ I → g ∈ I := by
  classical
  have hfin := associatedPrimes.finite (MvPolynomial (Fin 4) ℂ) (MvPolynomial (Fin 4) ℂ ⧸ I)
  have hs : (⊤ : Subspace ℂ V) ∉ hfin.toFinset.image
      (fun 𝔭 : Ideal (MvPolynomial (Fin 4) ℂ) => (𝔭.restrictScalars ℂ).comap V.subtype) := by
    intro h
    obtain ⟨𝔭, h𝔭, htop⟩ := Finset.mem_image.mp h
    refine hV 𝔭 (hfin.mem_toFinset.mp h𝔭) fun v hv => ?_
    have hmem : (⟨v, hv⟩ : V) ∈ (𝔭.restrictScalars ℂ).comap V.subtype := by
      rw [htop]
      trivial
    exact hmem
  have hne := Subspace.biUnion_ne_univ_of_top_notMem hs
  obtain ⟨v, hv⟩ : ∃ v : V, v ∉ ⋃ p ∈ hfin.toFinset.image
      (fun 𝔭 : Ideal (MvPolynomial (Fin 4) ℂ) => (𝔭.restrictScalars ℂ).comap V.subtype),
      (p : Set V) := by
    by_contra hall
    push Not at hall
    exact hne (Set.eq_univ_of_forall hall)
  refine ⟨v.1, v.2, fun g hg => ?_⟩
  by_contra hgI
  have hz : v.1 ∈ {r : MvPolynomial (Fin 4) ℂ |
      ∃ x : MvPolynomial (Fin 4) ℂ ⧸ I, x ≠ 0 ∧ r • x = 0} :=
    ⟨Ideal.Quotient.mk I g, fun h0 => hgI (Ideal.Quotient.eq_zero_iff_mem.mp h0),
      Ideal.Quotient.eq_zero_iff_mem.mpr hg⟩
  rw [← biUnion_associatedPrimes_eq_zero_divisors] at hz
  obtain ⟨𝔭, h𝔭, hmem⟩ := Set.mem_iUnion₂.mp hz
  exact hv (Set.mem_iUnion₂.mpr
    ⟨_, Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr h𝔭), hmem⟩)

/-- **Lemma 3 (codimension 3 and 4: regular sequence or obstruction prime).** Let `Q, R ∈ J₂` be
relatively prime and `V ≤ B(δ)` a `ℂ`-subspace. Then one of the following holds: an associated
prime of `J₂` contains `V`; or for some non-zero-divisor `P₃ ∈ V` modulo `J₂` an associated prime
of `J₂ + (P₃)` contains `V`; or the multiplicity Bézout inequality holds for all jets that vanish
on `J₂` and on `V`. -/
theorem regular_chain_or_obstruction {Q R : MvPolynomial (Fin 4) ℂ} (hQ : Q ≠ 0) (hR : R ≠ 0)
    (hrel : IsRelPrime Q R) {J₂ : Ideal (MvPolynomial (Fin 4) ℂ)} (hQJ : Q ∈ J₂) (hRJ : R ∈ J₂)
    {δ : Fin 4 → ℕ} (V : Submodule ℂ (MvPolynomial (Fin 4) ℂ)) (hVδ : V ≤ degBox δ) :
    (∃ 𝔭 ∈ associatedPrimes (MvPolynomial (Fin 4) ℂ) (MvPolynomial (Fin 4) ℂ ⧸ J₂),
        V ≤ 𝔭.restrictScalars ℂ) ∨
    (∃ P₃ ∈ V, (∀ g, P₃ * g ∈ J₂ → g ∈ J₂) ∧
      ∃ 𝔭 ∈ associatedPrimes (MvPolynomial (Fin 4) ℂ)
        (MvPolynomial (Fin 4) ℂ ⧸ (J₂ ⊔ Ideal.span {P₃})), V ≤ 𝔭.restrictScalars ℂ) ∨
    (∀ (γ : ℂ) (S : ℕ) (pts : Fin S → Fin 4 → ℂ), Function.Injective pts → ∀ n : Fin S → ℕ,
      (∀ i, J₂ ≤ jetIdeal γ (pts i) (n i)) → (∀ f ∈ V, ∀ i, JetVanish γ (pts i) (n i) f) →
      ∑ i, n i ≤ bezoutNumber (fun i => Q.degreeOf i) (fun i => R.degreeOf i) δ) := by
  by_cases h1 : ∃ 𝔭 ∈ associatedPrimes (MvPolynomial (Fin 4) ℂ) (MvPolynomial (Fin 4) ℂ ⧸ J₂),
      V ≤ 𝔭.restrictScalars ℂ
  · exact Or.inl h1
  push Not at h1
  obtain ⟨P₃, hP₃V, hnzd₃⟩ := exists_nzd_mem_of_not_le_associatedPrimes _ V h1
  by_cases h2 : ∃ 𝔭 ∈ associatedPrimes (MvPolynomial (Fin 4) ℂ)
      (MvPolynomial (Fin 4) ℂ ⧸ (J₂ ⊔ Ideal.span {P₃})), V ≤ 𝔭.restrictScalars ℂ
  · exact Or.inr (Or.inl ⟨P₃, hP₃V, hnzd₃, h2⟩)
  push Not at h2
  obtain ⟨P₄, hP₄V, hnzd₄⟩ := exists_nzd_mem_of_not_le_associatedPrimes _ V h2
  exact Or.inr (Or.inr fun γ S pts hpts n hjJ hjV =>
    sum_jet_orders_le_bezout γ hQ hR hrel (hVδ hP₃V) (hVδ hP₄V)
      (J₄ := J₂ ⊔ Ideal.span {P₃} ⊔ Ideal.span {P₄}) hQJ hRJ le_sup_left le_sup_left
      (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
      (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) hnzd₃ hnzd₄ pts hpts n
      fun i => sup_le (sup_le (hjJ i) ((Ideal.span_singleton_le_iff_mem _).mpr (hjV P₃ hP₃V i)))
        ((Ideal.span_singleton_le_iff_mem _).mpr (hjV P₄ hP₄V i)))

/-! ## Section 6: the lattice grid — `gridJetSum` from a chain, and the weighted inequality -/

/-- **`gridJetSum` from a chain.** If a chain for `(Q, D_W Q)` vanishes at every point of the
`S × S` lattice grid to the truncated order of `Q` there minus `t`, then
`gridJetSum T S Q ≤ S² t + bezoutNumber (deg Q) (deg D_W Q) δ`. -/
theorem gridJetSum_le_of_chain {a b γ τ : ℂ} (hab : LinearIndependent ℚ ![a, b]) (hτ0 : τ ≠ 0)
    {Q P₃ P₄ : MvPolynomial (Fin 4) ℂ} (hQ : Q ≠ 0) (hR : dW γ Q ≠ 0)
    (hrel : IsRelPrime Q (dW γ Q)) {δ : Fin 4 → ℕ} (hP₃δ : P₃ ∈ degBox δ) (hP₄δ : P₄ ∈ degBox δ)
    {J₂ J₃ J₄ : Ideal (MvPolynomial (Fin 4) ℂ)} (hQJ : Q ∈ J₂) (hRJ : dW γ Q ∈ J₂)
    (h23 : J₂ ≤ J₃) (h34 : J₃ ≤ J₄) (hP₃J : P₃ ∈ J₃) (hP₄J : P₄ ∈ J₄)
    (hnzd₃ : ∀ g, P₃ * g ∈ J₂ → g ∈ J₂) (hnzd₄ : ∀ g, P₄ * g ∈ J₃ → g ∈ J₃) (T S t : ℕ)
    (hjet : ∀ k₁ < S, ∀ k₂ < S, J₄ ≤ jetIdeal γ (gridPoint a b γ τ k₁ k₂)
      (jetOrder γ (gridPoint a b γ τ k₁ k₂) T Q - t)) :
    gridJetSum a b γ τ T S Q ≤ S ^ 2 * t +
      bezoutNumber (fun i => Q.degreeOf i) (fun i => (dW γ Q).degreeOf i) δ := by
  have h := sum_jet_orders_le_bezout γ hQ hR hrel hP₃δ hP₄δ hQJ hRJ h23 h34 hP₃J hP₄J hnzd₃ hnzd₄
    (fun x : Fin S × Fin S => gridPoint a b γ τ (x.1 : ℕ) (x.2 : ℕ))
    (fun x y hxy => by
      obtain ⟨h1, h2⟩ := gridPoint_injective hab hτ0 hxy
      exact Prod.ext (Fin.ext h1) (Fin.ext h2))
    (fun x => jetOrder γ (gridPoint a b γ τ (x.1 : ℕ) (x.2 : ℕ)) T Q - t)
    (fun x => hjet x.1 x.1.2 x.2 x.2.2)
  have hsum : gridJetSum a b γ τ T S Q =
      ∑ x : Fin S × Fin S, jetOrder γ (gridPoint a b γ τ (x.1 : ℕ) (x.2 : ℕ)) T Q := by
    unfold gridJetSum
    rw [Fintype.sum_prod_type, Finset.sum_range]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_range _
  have hle : ∑ x : Fin S × Fin S, jetOrder γ (gridPoint a b γ τ (x.1 : ℕ) (x.2 : ℕ)) T Q ≤
      ∑ x : Fin S × Fin S,
        ((jetOrder γ (gridPoint a b γ τ (x.1 : ℕ) (x.2 : ℕ)) T Q - t) + t) :=
    Finset.sum_le_sum fun x _ => by omega
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, smul_eq_mul, ← sq] at hle
  rw [hsum]
  omega

/-- The `ℂ`-span of the iterates `D_W^s Q`, `s ≤ t`. -/
noncomputable def dWSpan (γ : ℂ) (t : ℕ) (Q : MvPolynomial (Fin 4) ℂ) :
    Submodule ℂ (MvPolynomial (Fin 4) ℂ) :=
  Submodule.span ℂ (Set.range fun s : Fin (t + 1) => (⇑(dW γ))^[(s : ℕ)] Q)

theorem dWSpan_le_degBox (γ : ℂ) (t : ℕ) (Q : MvPolynomial (Fin 4) ℂ) :
    dWSpan γ t Q ≤ degBox (fun i => Q.degreeOf i) := by
  rw [dWSpan, Submodule.span_le]
  rintro _ ⟨s, rfl⟩ i
  exact degreeOf_iterate_dW_le γ Q i s

theorem jetVanish_iterate_dW {γ : ℂ} {x : Fin 4 → ℂ} {m : ℕ} {Q : MvPolynomial (Fin 4) ℂ}
    (h : JetVanish γ x m Q) (s : ℕ) : JetVanish γ x (m - s) ((⇑(dW γ))^[s] Q) := by
  intro j hj
  rw [← Function.iterate_add_apply]
  exact h (j + s) (by omega)

theorem dWSpan_le_jetIdeal {γ : ℂ} {x : Fin 4 → ℂ} {m : ℕ} {Q : MvPolynomial (Fin 4) ℂ}
    (h : JetVanish γ x m Q) (t : ℕ) :
    dWSpan γ t Q ≤ (jetIdeal γ x (m - t)).restrictScalars ℂ := by
  rw [dWSpan, Submodule.span_le]
  rintro _ ⟨s, rfl⟩
  exact jetVanish_mono (jetVanish_iterate_dW h s) (by have := s.2; omega)

/-- **`gridJetSum` from a `D_W`-regular chain of depth `t ≥ 1`**: `P₃, P₄` in the span of the
iterates `D_W^s Q`, `s ≤ t`, forming a regular sequence with `Q, D_W Q`. -/
theorem gridJetSum_le_of_dW_regular_chain {a b γ τ : ℂ} (hab : LinearIndependent ℚ ![a, b])
    (hτ0 : τ ≠ 0) {Q P₃ P₄ : MvPolynomial (Fin 4) ℂ} (hQ : Q ≠ 0) (hR : dW γ Q ≠ 0)
    (hrel : IsRelPrime Q (dW γ Q)) {t : ℕ} (ht : 1 ≤ t) (hP₃ : P₃ ∈ dWSpan γ t Q)
    (hP₄ : P₄ ∈ dWSpan γ t Q)
    (hnzd₃ : ∀ g, P₃ * g ∈ Ideal.span {Q, dW γ Q} → g ∈ Ideal.span {Q, dW γ Q})
    (hnzd₄ : ∀ g, P₄ * g ∈ Ideal.span {Q, dW γ Q} ⊔ Ideal.span {P₃} →
      g ∈ Ideal.span {Q, dW γ Q} ⊔ Ideal.span {P₃}) (T S : ℕ) :
    gridJetSum a b γ τ T S Q ≤ S ^ 2 * t +
      bezoutNumber (fun i => Q.degreeOf i) (fun i => (dW γ Q).degreeOf i)
        (fun i => Q.degreeOf i) := by
  refine gridJetSum_le_of_chain hab hτ0 hQ hR hrel (dWSpan_le_degBox γ t Q hP₃)
    (dWSpan_le_degBox γ t Q hP₄)
    (J₄ := Ideal.span {Q, dW γ Q} ⊔ Ideal.span {P₃} ⊔ Ideal.span {P₄})
    (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)) le_sup_left le_sup_left
    (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) hnzd₃ hnzd₄ T S t
    fun k₁ _ k₂ _ => ?_
  have hm := jetVanish_jetOrder γ (gridPoint a b γ τ k₁ k₂) T Q
  refine sup_le (sup_le (Ideal.span_le.mpr ?_)
    ((Ideal.span_singleton_le_iff_mem _).mpr (dWSpan_le_jetIdeal hm t hP₃)))
    ((Ideal.span_singleton_le_iff_mem _).mpr (dWSpan_le_jetIdeal hm t hP₄))
  rintro f (rfl | rfl)
  · exact jetVanish_mono hm (Nat.sub_le _ _)
  · exact jetVanish_mono (jetVanish_dW_pred hm) (by omega)

/-- Scale arithmetic behind the weighted inequality, with `x = N⁷`, `y = N¹¹`. -/
theorem weighted_scale_arith {x y q₀ qT t G : ℕ} (hx : 1 ≤ x)
    (hxy : 192 * (x * y + 1) * x ^ 2 ≤ y ^ 3) (ht : 16 * t ≤ y * qT)
    (hG : G ≤ y ^ 2 * t + 24 * q₀ * x ^ 3) :
    8 * (x * y + 1) * (x + 1) * G ≤ ((x + 1) * q₀ + (x * y + 1) * qT) * (x * y * y ^ 2) := by
  have a1 : 8 * (x + 1) * t ≤ x * y * qT := by nlinarith
  have a2 : 192 * (x * y + 1) * x ^ 2 * (x * (x + 1) * q₀) ≤ y ^ 3 * (x * (x + 1) * q₀) :=
    Nat.mul_le_mul_right _ hxy
  have a3 : 8 * (x * y + 1) * (x + 1) * G ≤
      8 * (x * y + 1) * (x + 1) * (y ^ 2 * t + 24 * q₀ * x ^ 3) := Nat.mul_le_mul_left _ hG
  have a4 : 8 * (x + 1) * t * ((x * y + 1) * y ^ 2) ≤ x * y * qT * ((x * y + 1) * y ^ 2) :=
    Nat.mul_le_mul_right _ a1
  linarith

theorem scale_arith_384 {N : ℕ} (hN : 384 ≤ N) :
    192 * (N ^ 7 * N ^ 11 + 1) * (N ^ 7) ^ 2 ≤ (N ^ 11) ^ 3 := by
  have h1 : 1 ≤ N ^ 7 * N ^ 11 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have e : (N ^ 11) ^ 3 = N * (N ^ 7 * N ^ 11 * (N ^ 7) ^ 2) := by ring
  rw [e]
  have h2 : 192 * (N ^ 7 * N ^ 11 + 1) * (N ^ 7) ^ 2 ≤ 384 * (N ^ 7 * N ^ 11 * (N ^ 7) ^ 2) := by
    nlinarith [Nat.zero_le ((N ^ 7) ^ 2)]
  exact h2.trans (Nat.mul_le_mul_right _ hN)

/-- **The weighted inequality of the residual goal, for one `Q`, from a chain.** For `N ≥ 384`,
a chain for `(Q, D_W Q)` that vanishes at the grid points to the truncated order of `Q` minus
`t`, with `16 t ≤ N¹¹ (deg₁ Q + deg₂ Q + deg₃ Q)` and intersection number
`≤ 24 deg₀ Q · (N⁷)³`, gives the inequality of `hirr` for this `Q`. The existence of such a
chain is NOT proved in this file. -/
theorem weighted_estimate_of_chain {a b γ τ : ℂ} (hab : LinearIndependent ℚ ![a, b])
    (hτ0 : τ ≠ 0) {N : ℕ} (hN : 384 ≤ N) {Q P₃ P₄ : MvPolynomial (Fin 4) ℂ} (hQ : Q ≠ 0)
    (hR : dW γ Q ≠ 0) (hrel : IsRelPrime Q (dW γ Q)) {δ : Fin 4 → ℕ}
    (hbez : bezoutNumber (fun i => Q.degreeOf i) (fun i => (dW γ Q).degreeOf i) δ ≤
      24 * Q.degreeOf 0 * (N ^ 7) ^ 3)
    (hP₃δ : P₃ ∈ degBox δ) (hP₄δ : P₄ ∈ degBox δ)
    {J₂ J₃ J₄ : Ideal (MvPolynomial (Fin 4) ℂ)} (hQJ : Q ∈ J₂) (hRJ : dW γ Q ∈ J₂)
    (h23 : J₂ ≤ J₃) (h34 : J₃ ≤ J₄) (hP₃J : P₃ ∈ J₃) (hP₄J : P₄ ∈ J₄)
    (hnzd₃ : ∀ g, P₃ * g ∈ J₂ → g ∈ J₂) (hnzd₄ : ∀ g, P₄ * g ∈ J₃ → g ∈ J₃) {t : ℕ}
    (ht : 16 * t ≤ N ^ 11 * (Q.degreeOf 1 + Q.degreeOf 2 + Q.degreeOf 3))
    (hjet : ∀ k₁ < N ^ 11, ∀ k₂ < N ^ 11, J₄ ≤ jetIdeal γ (gridPoint a b γ τ k₁ k₂)
      (jetOrder γ (gridPoint a b γ τ k₁ k₂) (N ^ 18) Q - t)) :
    8 * (N ^ 18 + 1) * (N ^ 7 + 1) * gridJetSum a b γ τ (N ^ 18) (N ^ 11) Q ≤
      polyDegWeight (N ^ 18) (N ^ 7) Q * (N ^ 18 * (N ^ 11) ^ 2) := by
  have hG := gridJetSum_le_of_chain hab hτ0 hQ hR hrel hP₃δ hP₄δ hQJ hRJ h23 h34 hP₃J hP₄J
    hnzd₃ hnzd₄ (N ^ 18) (N ^ 11) t hjet
  have h := weighted_scale_arith (x := N ^ 7) (y := N ^ 11) (q₀ := Q.degreeOf 0)
    (qT := Q.degreeOf 1 + Q.degreeOf 2 + Q.degreeOf 3) (t := t)
    (G := gridJetSum a b γ τ (N ^ 18) (N ^ 11) Q)
    (Nat.one_le_iff_ne_zero.mpr (by positivity)) (scale_arith_384 hN) ht (by omega)
  have e : N ^ 18 = N ^ 7 * N ^ 11 := by rw [← pow_add]
  rw [← e] at h
  exact h

/-! ## Section 7: O3 controls -/

/-- **O3 control 1 (the non-zero-divisor hypothesis of Lemma 1 is necessary).** For `I = (X₀)`,
`P = X₀` and `δ = D = (1, 0, 0, 0)`: `I + (P) = I`, so `H(I + (P); D) = H(I; D)`, while
`H(I; D - δ) > 0`; the inequality of Lemma 1 fails. -/
theorem o3_hilbert_difference_needs_nzd :
    ∃ (I : Ideal (MvPolynomial (Fin 4) ℂ)) (P : MvPolynomial (Fin 4) ℂ) (δ D : Fin 4 → ℕ),
      P ≠ 0 ∧ P ∈ degBox δ ∧ (∀ i, δ i ≤ D i) ∧
      boxHilb (I ⊔ Ideal.span {P}) D = boxHilb I D ∧ 0 < boxHilb I (fun i => D i - δ i) ∧
      boxHilb I D < boxHilb (I ⊔ Ideal.span {P}) D + boxHilb I (fun i => D i - δ i) := by
  have hpos : 0 < boxHilb (Ideal.span {(X 0 : MvPolynomial (Fin 4) ℂ)})
      (fun i => ![1, 0, 0, 0] i - ![1, 0, 0, 0] i) := by
    have h1 : (1 : MvPolynomial (Fin 4) ℂ) ∉ Ideal.span {(X 0 : MvPolynomial (Fin 4) ℂ)} :=
      fun h => (irreducible_X_coord 0).not_isUnit
        (isUnit_of_dvd_one (Ideal.mem_span_singleton.mp h))
    have h2 : (1 : MvPolynomial (Fin 4) ℂ) ∈
        degBox (fun i => ![1, 0, 0, 0] i - ![1, 0, 0, 0] i) := fun i => by simp
    have hlt : boxPart (Ideal.span {(X 0 : MvPolynomial (Fin 4) ℂ)})
        (fun i => ![1, 0, 0, 0] i - ![1, 0, 0, 0] i) <
        degBox (fun i => ![1, 0, 0, 0] i - ![1, 0, 0, 0] i) :=
      lt_of_le_of_ne (boxPart_le_degBox _ _) fun h => h1 (h ▸ h2 : _ ∈ boxPart _ _).1
    have := finiteDimensional_degBox (fun i => ![1, 0, 0, 0] i - ![1, 0, 0, 0] i)
    have h3 := Submodule.finrank_lt_finrank_of_lt hlt
    rw [finrank_degBox] at h3
    have h4 := boxHilb_add_finrank (Ideal.span {(X 0 : MvPolynomial (Fin 4) ℂ)})
      (fun i => ![1, 0, 0, 0] i - ![1, 0, 0, 0] i)
    omega
  have hsup : Ideal.span {(X 0 : MvPolynomial (Fin 4) ℂ)} ⊔ Ideal.span {X 0} =
      Ideal.span {X 0} := sup_idem _
  refine ⟨Ideal.span {X 0}, X 0, ![1, 0, 0, 0], ![1, 0, 0, 0], X_ne_zero 0, ?_,
    fun _ => le_rfl, by rw [hsup], hpos, by rw [hsup]; omega⟩
  intro i
  fin_cases i <;> simp [degreeOf_X]

/-- The witness polynomial of O3 control 2: `Q = X₁ X₀ + X₂`. -/
noncomputable def obsPoly : MvPolynomial (Fin 4) ℂ := X 1 * X 0 + X 2

theorem dW_obsPoly (γ : ℂ) : dW γ obsPoly = X 1 := by
  simp [obsPoly, Derivation.leibniz, dW_X0, dW_X1, dW_X2]

theorem obsPoly_support :
    (Finsupp.single (1 : Fin 4) 1 + Finsupp.single 0 1) ∈ obsPoly.support := by
  have hne : (Finsupp.single (2 : Fin 4) 1 : Fin 4 →₀ ℕ) ≠
      Finsupp.single 1 1 + Finsupp.single 0 1 := fun h => by
    simpa using DFunLike.congr_fun h 2
  rw [mem_support_iff, obsPoly]
  simp [coeff_X, hne]

theorem not_X1_dvd_obsPoly : ¬ (X 1 : MvPolynomial (Fin 4) ℂ) ∣ obsPoly := by
  rintro ⟨c, hc⟩
  have := congrArg (eval ![(0 : ℂ), 0, 1, 0]) hc
  simp [obsPoly] at this

theorem isRelPrime_obsPoly (γ : ℂ) : IsRelPrime obsPoly (dW γ obsPoly) := by
  rw [dW_obsPoly]
  exact ((irreducible_X_coord 1).isRelPrime_iff_not_dvd.mpr not_X1_dvd_obsPoly).symm

/-- **O3 control 2 (trivial stabilizer does not give a regular sequence).** `Q = X₁ X₀ + X₂`
is irreducible, involves `X₀` and `X₁`, is relatively prime to `D_W Q = X₁`, and has trivial
lattice stabilizer whenever `e^{a l τ} ≠ e^{b l τ}` for all `l ≠ 0`. Nevertheless the proper
ideal `(Q, D_W Q) = (X₁, X₂)` contains every translate and every `D_W`-iterate of `Q`, and no
element of it is a non-zero-divisor modulo it. The component `{X₁ = X₂ = 0}` contains no lattice
point. -/
theorem o3_trivial_stabilizer_obstruction (a b γ τ : ℂ)
    (hne : ∀ l₂ : ℤ, l₂ ≠ 0 →
      Complex.exp (a * ((l₂ : ℂ) * τ)) ≠ Complex.exp (b * ((l₂ : ℂ) * τ))) :
    Irreducible obsPoly ∧ 1 ≤ obsPoly.degreeOf 0 ∧ 1 ≤ obsPoly.degreeOf 1 + obsPoly.degreeOf 2 ∧
      IsRelPrime obsPoly (dW γ obsPoly) ∧
      (∀ l₁ l₂ : ℤ, (l₁ ≠ 0 ∨ l₂ ≠ 0) →
        gridElem a b γ τ l₁ l₂ ∉ idealStabilizer (Ideal.span {obsPoly})) ∧
      (∀ g : GaGm3Elem, translatePoly g obsPoly ∈ Ideal.span {obsPoly, dW γ obsPoly}) ∧
      (∀ t : ℕ, (⇑(dW γ))^[t] obsPoly ∈ Ideal.span {obsPoly, dW γ obsPoly}) ∧
      ∀ P ∈ Ideal.span {obsPoly, dW γ obsPoly},
        ¬ ∀ g, P * g ∈ Ideal.span {obsPoly, dW γ obsPoly} →
          g ∈ Ideal.span {obsPoly, dW γ obsPoly} := by
  have hX1 : (X 1 : MvPolynomial (Fin 4) ℂ) ∈ Ideal.span {obsPoly, dW γ obsPoly} :=
    Ideal.subset_span (by simp [dW_obsPoly])
  have hX2 : (X 2 : MvPolynomial (Fin 4) ℂ) ∈ Ideal.span {obsPoly, dW γ obsPoly} := by
    have h : (X 2 : MvPolynomial (Fin 4) ℂ) = obsPoly - X 1 * X 0 := by simp [obsPoly]
    rw [h]
    exact Ideal.sub_mem _ (Ideal.subset_span (by simp)) (Ideal.mul_mem_right _ _ hX1)
  have hproper : (1 : MvPolynomial (Fin 4) ℂ) ∉ Ideal.span {obsPoly, dW γ obsPoly} := by
    intro h1
    have hle : Ideal.span {obsPoly, dW γ obsPoly} ≤
        RingHom.ker (eval (0 : Fin 4 → ℂ)) := by
      rw [Ideal.span_le]
      rintro f (rfl | rfl)
      · simp [obsPoly, RingHom.mem_ker]
      · simp [dW_obsPoly, RingHom.mem_ker]
    simpa [RingHom.mem_ker] using hle h1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine irreducible_mul_X0_add (X_ne_zero 1) (by simp [degreeOf_X]) (by simp [degreeOf_X]) ?_
    refine (irreducible_X_coord 1).isRelPrime_iff_not_dvd.mpr ?_
    rintro ⟨c, hc⟩
    have := congrArg (eval ![(0 : ℂ), 0, 1, 0]) hc
    simp at this
  · simpa using monomial_le_degreeOf 0 obsPoly_support
  · have := monomial_le_degreeOf 1 obsPoly_support
    simp at this
    omega
  · exact isRelPrime_obsPoly γ
  · intro l₁ l₂ hl hmem
    obtain ⟨c, -, hEq⟩ := mem_stabilizer_span_iff.mp hmem
    have e1 := congrArg (eval ![(0 : ℂ), 1, 0, 0]) hEq
    have e2 := congrArg (eval ![(1 : ℂ), 1, 0, 0]) hEq
    have e3 := congrArg (eval ![(0 : ℂ), 0, 1, 0]) hEq
    rw [eval_translatePoly] at e1 e2 e3
    simp [obsPoly, gaGm3_smul_def] at e1 e2 e3
    subst e1
    have hl2 : l₂ ≠ 0 := hl.resolve_left (by simp)
    rw [← e3, gridElem_w0, gridElem_w1] at e2
    simp at e2
    exact hne l₂ hl2 e2
  · intro g
    have e1 : translatePoly g (X 1) = C (g.w 0 : ℂ) * X 1 := by
      rw [translatePoly_X]
      simp [transVar]
    have e2 : translatePoly g (X 2) = C (g.w 1 : ℂ) * X 2 := by
      rw [translatePoly_X]
      simp [transVar]
    have e3 : translatePoly g obsPoly =
        C (g.w 0 : ℂ) * X 1 * translatePoly g (X 0) + C (g.w 1 : ℂ) * X 2 := by
      rw [obsPoly, map_add, map_mul, e1, e2]
    rw [e3]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hX1))
      (Ideal.mul_mem_left _ _ hX2)
  · intro t
    rcases t with _ | _ | t
    · exact Ideal.subset_span (by simp)
    · exact Ideal.subset_span (by simp)
    · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, dW_obsPoly, dW_X1,
        GaGm3BigradedHilbertAndDescent.iterate_dW_zero]
      exact Ideal.zero_mem _
  · intro P hP hnzd
    exact hproper (hnzd 1 (by simpa using hP))

/-! ## Section 8: a positive control for `weighted_estimate_of_chain` -/

/-- **Corollary (the hypotheses of `weighted_estimate_of_chain` can be met).** For the witness
`Q = X₁ X₀ + X₂` of O3 control 2 the unit chain `J₂ = J₃ = J₄ = ⊤`, `P₃ = P₄ = 1`, `t = 1` works,
because `D_W Q = X₁` does not vanish at any lattice point: the weighted inequality of `hirr`
holds for this `Q` and every `N ≥ 384`. Only the term `S² t` of `gridJetSum_le_of_chain` is
exercised (the intersection number is `0` here). -/
theorem weighted_estimate_obsPoly {a b γ τ : ℂ} (hab : LinearIndependent ℚ ![a, b])
    (hτ0 : τ ≠ 0) {N : ℕ} (hN : 384 ≤ N) :
    8 * (N ^ 18 + 1) * (N ^ 7 + 1) * gridJetSum a b γ τ (N ^ 18) (N ^ 11) obsPoly ≤
      polyDegWeight (N ^ 18) (N ^ 7) obsPoly * (N ^ 18 * (N ^ 11) ^ 2) := by
  have hQ : obsPoly ≠ 0 := fun h => by
    have := obsPoly_support
    rw [h] at this
    simp at this
  have hR : dW γ obsPoly ≠ 0 := by
    rw [dW_obsPoly]
    exact X_ne_zero 1
  have hdeg : 1 ≤ obsPoly.degreeOf 1 := by simpa using monomial_le_degreeOf 1 obsPoly_support
  have hN11 : 16 ≤ N ^ 11 := le_trans (by omega) (Nat.le_self_pow (by norm_num) N)
  refine weighted_estimate_of_chain hab hτ0 hN hQ hR (isRelPrime_obsPoly γ) (δ := fun _ => 0)
    (P₃ := 1) (P₄ := 1) (J₂ := ⊤) (J₃ := ⊤) (J₄ := ⊤) (t := 1) (by simp [bezoutNumber, pairSum])
    (fun i => by simp) (fun i => by simp) trivial trivial le_rfl le_rfl trivial trivial
    (fun _ _ => trivial) (fun _ _ => trivial) (by nlinarith) fun k₁ _ k₂ _ f _ => ?_
  have hle : jetOrder γ (gridPoint a b γ τ k₁ k₂) (N ^ 18) obsPoly ≤ 1 := by
    by_contra hlt
    push Not at hlt
    have hv := jetVanish_mono (jetVanish_jetOrder γ (gridPoint a b γ τ k₁ k₂) (N ^ 18) obsPoly) hlt
    have h1 := hv 1 (by norm_num)
    rw [Function.iterate_one, dW_obsPoly] at h1
    simp [gridPoint, Complex.exp_ne_zero] at h1
  rw [mem_jetIdeal, Nat.sub_eq_zero_of_le hle]
  exact jetVanish_zero_order γ _ f

end PiTower.Staging.W13A1FiveExpRampCodim3
