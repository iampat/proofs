import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Data.Nat.Pairing
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Localization.FractionRing
import PiTower.Verified.FrozenRound3
import PiTower.Verified.ExponentialFieldBarrier
import PiTower.Verified.BarrierSchanuelDefectAndEulerGs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.Polynomial.SumIteratedDerivative
import Mathlib.Topology.Algebra.Order.Floor

/-!
# R5.13b: the height-uniform defect-1 Schanuel barrier, and a clean-room proof that `e^q` is irrational

## Part I: `O2` barrier at every height `h ≥ 2`

Height convention. `w : Fin h → K` with `w 0 = π_K`, `E (w j · ℓ) = w (j + 1)` for
`j + 1 < h`, and `w (h - 1) = N`, so `w j = ^(j+1) π_K` and the tower is `^h π_K = N`. At
`h = 2` this is `E (π_K ℓ) = N`. The track brief states the top step as
`E (w (h - 1) · ℓ) = N`, which with `w : Fin h` would be `^(h+1) π_K = N`. That contradicts the
brief's own `h = 2` reading, its counts (`dim D₀ = h + 1`, `trdeg = h`) and the `h = 1` sharpness
claim, so this file uses `w (h - 1) = N`.

* Sections `S1`–`S3`: partial derivations on `FracN nv B = Frac (B[X₀, …, X_{nv-1}])`, the
  Jacobian lower bound on `trdeg` and rational kernel base change. These are textual
  generalizations of the `Fin 4` / `Fin 5` versions in `ExponentialFieldBarrier`.
  `tower_jacobian_rank_ge`: at height `m + 2` the `2k` functions `F_s = ∑ⱼ a_{sj} yⱼ`,
  `G_s = ∏ⱼ (E yⱼ)^{a_{sj}}` (`towerY`, `towerEv`) have Jacobian rank `≥ k` for every
  `k < m + 3` independent rows. The `h = 4` case analysis becomes an induction on the
  coordinate (`β`-coordinate `j` vanishes ⇒ `v_j = 0` ⇒ `x_{j+1} = 0`).
* Section `S4`: `exists_tower_seed` builds a countable relatively algebraically closed
  `PartialExpSubfield` of `ℂ` with `D₀ = span_ℚ {i X₁, X₀, X₁ X₀, …, X_{m+1} X₀}`
  (`linearIndependent_towerY`, by evaluation at indicator points), for generators
  algebraically independent over `ℚ̄`.
* Sections `S5`–`S6`: `tower_predim_proper` gives `dim W ≤ trdeg_ℚ ℚ(W ∪ E W)` for every proper
  `W < D₀`. `ela_predim_avoiding` transfers this through the free ELA closure (`S3` chain of
  `ExponentialFieldBarrier`) to `δ_{ℚ̄}(V) ≥ 0` for every `V` with `¬ D₀ ≤ V`.
* Sections `S7`–`S8`: `tower_barrier_core` (needs only `N ≠ 0`) and
  `height_uniform_barrier_schanuel_defect_one`. For every `h ≥ 2` and `N ≥ 2` there is a
  countable algebraically closed char-0 `(K, E)` with surjective `E`, `i_K² = -1`,
  `E (i_K π_K) = -1`, `π_K` transcendental and `^h π_K = N`, such that:
  * `D₀ = span_ℚ {i_K π_K, ℓ, w₀ ℓ, …, w_{h-2} ℓ}` has dimension `h + 1`;
  * defect-1 Schanuel holds in both forms at every tuple size, and defect 0 fails in both forms;
  * `δ ≥ 0` holds on every subspace of dimension `≤ h` (`SatisfiesSchanuelPredimUpTo K E h`);
  * `trdeg_{ℚ̄} ℚ̄(D₀ ∪ E D₀) + 1 = h + 1`;
  * LW holds over `ℚ̄` and over `ℚ`, together with AIL, HL, GS, Baker, 4E, 5E and 6E.

  These are statements about abstract exponential fields, not about `(ℂ, exp)`. The kernel of
  `E` is not claimed to be `2 i_K π_K ℤ`.
* Section `S9`: the instances `height_two_barrier_schanuel_defect_one` (`E (π_K ℓ) = N`) and
  `height_three_barrier_schanuel_defect_one`. O3: `o3_height_one_barrier_impossible`. At
  `h = 1`, `π_K = N ≠ 0` makes `a = i_K N` a non-zero algebraic number with `E a = -1`, so
  Hermite–Lindemann fails. Hence `h ≥ 2` is sharp, and excluding `^2 π, ^3 π ∈ ℤ` needs ordered
  or analytic input (`IntervalBounds`, `Tet2Tet3NonInt`), not these abstract properties.

## Part II: clean-room `Irrational (exp q)` (classical; Hermite–Niven integral method)

`nivenInt a n = ∫₀¹ a^{2n+1} (xⁿ (1 - x)ⁿ / n!) e^{a x} dx`. The integer telescoping polynomial
`nivenTele` gives `n! · nivenInt a n = e^a T(1) - T(0)`. Every derivative of `Xⁿ (1 - X)ⁿ`
takes values divisible by `n!` at `0` and `1`, so `exists_int_nivenInt` holds:
`nivenInt a n = A e^a - B` with `A, B ∈ ℤ`. Also `nivenInt_ne_zero` (its sign is that of `a`) and
`abs_nivenInt_le`: `|nivenInt a n| ≤ |a|^{2n+1} e^{|a|} / n! → 0`. Consequences:
`niven_irrational_exp_int`, `niven_irrational_exp_one`, `niven_irrational_exp_rat`,
`niven_irrational_log_pos_nat` (`log m`, `m ≥ 2`) and `niven_irrational_log_rat`
(`log q`, `0 < q ≠ 1`). O3 witnesses: `q = 0`, `m = 1` and `q = 1`. The transitive constant
closure of these theorems contains nothing from `PiTower.Verified.{HermiteLindemann,
LogTranscendence, PiTranscendental}`, `Mathlib.NumberTheory.Transcendental.Lindemann` or any
weak-PNT module (checked in-process with the Gate 5 C1/C3/C3b predicates and a positive control).
This holds even though the file imports Part I's dependencies. The name refers to Niven's
integral; it is unrelated to Mathlib's `Mathlib.NumberTheory.Niven` (rational values of `cos`).

## O5 (dated check 2026-11-29)

Pinned Mathlib `fc4f59e5`:
* No `Irrational (Real.exp …)` or irrationality-of-`e` lemma (grep of `Mathlib/`).
* `Mathlib.NumberTheory.Niven` is the cosine theorem.

Repository at `a62a435`:
* `exp q` and `log m` irrationality follow only through Hermite–Lindemann
  (`LogTranscendence`), which is banned for C3b roots.
* `UniformAlladiRobinsonRatLogs` covers only `log ((a + 1) / a)`.
* No barrier at heights other than 4 (`T4.2`, `R4.1b`).

Tags:
* Part I, the height-uniform family and its engines: first formalization. The `h = 4` model is
  `ExponentialFieldBarrier.S4_countable_ela_barrier`. The method is Zilber's free
  ELA-construction (B. Zilber, Ann. Pure Appl. Logic 132 (2005); J. Kirby, Bull. LMS 42 (2010)).
* Part II: re-formalization (prior: J. H. Lambert (1768), continued fractions; in-repo via
  `LogTranscendence`). The integral method follows Hermite (1873, transcendence of `e`) and adapts
  I. Niven, Bull. AMS 53 (1947), which treats `π`. Clean-room elementary route.
* O3 and helper lemmas: routine.

Evidence class: Lean kernel. No `new mathematics` claim.
-/

namespace PiTower.HeightUniformBarrierAndNivenExp

section S1_FracDerivations

open scoped Cardinal Polynomial Matrix

section FractionDerivN

variable {B : Type} [Field B] {nv : ℕ}

abbrev MvPolyN (nv : ℕ) (B : Type) [Field B] := MvPolynomial (Fin nv) B
abbrev FracN (nv : ℕ) (B : Type) [Field B] := FractionRing (MvPolyN nv B)

/-- Lift `MvPolynomial.pderiv r` via the quotient rule to a `B`-derivation on `FracN nv B`. -/
noncomputable def pderivFracFunN (r : Fin nv) : FracN nv B → FracN nv B :=
  fun x => Localization.liftOn x
    (fun (p : MvPolyN nv B) (q : nonZeroDivisors (MvPolyN nv B)) =>
      (algebraMap (MvPolyN nv B) (FracN nv B) (q.1 * MvPolynomial.pderiv r p - p * MvPolynomial.pderiv r q.1)) /
      (algebraMap (MvPolyN nv B) (FracN nv B) (q.1 * q.1)))
    (by
      intro p₁ p₂ q₁ q₂ hr
      rw [Localization.r_iff_exists] at hr
      rcases hr with ⟨u, hu⟩
      have hu_ne : (u : MvPolyN nv B) ≠ 0 := nonZeroDivisors.ne_zero u.2
      have hcross : (q₂ : MvPolyN nv B) * p₁ = (q₁ : MvPolyN nv B) * p₂ :=
        mul_left_cancel₀ hu_ne (by linear_combination hu)
      have hderiv : MvPolynomial.pderiv r ((q₂ : MvPolyN nv B) * p₁) =
          MvPolynomial.pderiv r ((q₁ : MvPolyN nv B) * p₂) := congrArg (MvPolynomial.pderiv r) hcross
      simp only [Derivation.leibniz, smul_eq_mul] at hderiv
      have hnum : (q₂.1 * q₂.1) * (q₁.1 * MvPolynomial.pderiv r p₁ - p₁ * MvPolynomial.pderiv r q₁.1) =
          (q₁.1 * q₁.1) * (q₂.1 * MvPolynomial.pderiv r p₂ - p₂ * MvPolynomial.pderiv r q₂.1) := by
        linear_combination (q₁.1 * q₂.1) * hderiv -
          (q₂.1 * MvPolynomial.pderiv r q₁.1 + q₁.1 * MvPolynomial.pderiv r q₂.1) * hcross
      have hq1_ne : algebraMap (MvPolyN nv B) (FracN nv B) q₁.1 ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors q₁.2
      have hq2_ne : algebraMap (MvPolyN nv B) (FracN nv B) q₂.1 ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors q₂.2
      have hq1sq_ne : algebraMap (MvPolyN nv B) (FracN nv B) (q₁.1 * q₁.1) ≠ 0 := by
        rw [map_mul]; exact mul_ne_zero hq1_ne hq1_ne
      have hq2sq_ne : algebraMap (MvPolyN nv B) (FracN nv B) (q₂.1 * q₂.1) ≠ 0 := by
        rw [map_mul]; exact mul_ne_zero hq2_ne hq2_ne
      rw [div_eq_div_iff hq1sq_ne hq2sq_ne]
      have hmap := congrArg (algebraMap (MvPolyN nv B) (FracN nv B)) hnum
      simp only [map_mul] at hmap ⊢
      linear_combination hmap)

theorem pderivFracFunN_mk (r : Fin nv) (p : MvPolyN nv B) (q : nonZeroDivisors (MvPolyN nv B)) :
    pderivFracFunN r (Localization.mk p q : FracN nv B) =
      (algebraMap (MvPolyN nv B) (FracN nv B) (q.1 * MvPolynomial.pderiv r p - p * MvPolynomial.pderiv r q.1)) /
      (algebraMap (MvPolyN nv B) (FracN nv B) (q.1 * q.1)) := rfl

private theorem pderivFracFunN_add (r : Fin nv) (x y : FracN nv B) :
    pderivFracFunN r (x + y) = pderivFracFunN r x + pderivFracFunN r y := by
  induction x using Localization.induction_on with
  | H a =>
    induction y using Localization.induction_on with
    | H b =>
      rcases a with ⟨p₁, q₁⟩
      rcases b with ⟨p₂, q₂⟩
      rw [Localization.add_mk, pderivFracFunN_mk, pderivFracFunN_mk, pderivFracFunN_mk]
      have hq1 : algebraMap (MvPolyN nv B) (FracN nv B) q₁.1 ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors q₁.2
      have hq2 : algebraMap (MvPolyN nv B) (FracN nv B) q₂.1 ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors q₂.2
      simp only [Submonoid.coe_mul, map_add, map_sub, map_mul, Derivation.leibniz, smul_eq_mul]
      field_simp [hq1, hq2]
      ring

private theorem pderivFracFunN_smul (r : Fin nv) (c : B) (x : FracN nv B) :
    pderivFracFunN r (c • x) = c • pderivFracFunN r x := by
  induction x using Localization.induction_on with
  | H a =>
    rcases a with ⟨p, q⟩
    have hsmul : c • (Localization.mk p q : FracN nv B) =
        Localization.mk (MvPolynomial.C c * p) q := by
      rw [Algebra.smul_def, show algebraMap B (FracN nv B) c =
        Localization.mk (MvPolynomial.C c) 1 from rfl, Localization.mk_mul]
      simp
    rw [hsmul, pderivFracFunN_mk, pderivFracFunN_mk]
    have hq : algebraMap (MvPolyN nv B) (FracN nv B) q.1 ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors q.2
    have hC : MvPolynomial.pderiv r (MvPolynomial.C c) = 0 := MvPolynomial.pderiv_C
    simp only [Derivation.leibniz, hC, smul_eq_mul, mul_zero, add_zero, map_sub, map_mul,
      Algebra.smul_def]
    have hCc : algebraMap (MvPolyN nv B) (FracN nv B) (MvPolynomial.C c) = algebraMap B (FracN nv B) c := rfl
    rw [hCc]
    field_simp [hq]

private theorem pderivFracFunN_mul (r : Fin nv) (x y : FracN nv B) :
    pderivFracFunN r (x * y) = x * pderivFracFunN r y + y * pderivFracFunN r x := by
  induction x using Localization.induction_on with
  | H a =>
    induction y using Localization.induction_on with
    | H b =>
      rcases a with ⟨p₁, q₁⟩
      rcases b with ⟨p₂, q₂⟩
      rw [Localization.mk_mul, pderivFracFunN_mk, pderivFracFunN_mk, pderivFracFunN_mk]
      let ι : MvPolyN nv B →+* FracN nv B := algebraMap (MvPolyN nv B) (FracN nv B)
      have hq1 : ι q₁.1 ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors q₁.2
      have hq2 : ι q₂.1 ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors q₂.2
      have hmk : ∀ (u : MvPolyN nv B) (v : nonZeroDivisors (MvPolyN nv B)),
          (Localization.mk u v : FracN nv B) = ι u / ι v.1 := fun u v => by
        rw [Localization.mk_eq_mk', IsFractionRing.mk'_eq_div]
      rw [hmk p₁ q₁, hmk p₂ q₂]
      change (ι ((q₁.1 * q₂.1) * MvPolynomial.pderiv r (p₁ * p₂) -
          (p₁ * p₂) * MvPolynomial.pderiv r (q₁.1 * q₂.1))) /
          (ι ((q₁.1 * q₂.1) * (q₁.1 * q₂.1))) =
        ι p₁ / ι q₁.1 * (ι (q₂.1 * MvPolynomial.pderiv r p₂ - p₂ * MvPolynomial.pderiv r q₂.1) /
          ι (q₂.1 * q₂.1)) +
        ι p₂ / ι q₂.1 * (ι (q₁.1 * MvPolynomial.pderiv r p₁ - p₁ * MvPolynomial.pderiv r q₁.1) /
          ι (q₁.1 * q₁.1))
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_sub, map_mul]
      have hden1 : ι q₁.1 * ι q₂.1 * (ι q₁.1 * ι q₂.1) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hq1 hq2) (mul_ne_zero hq1 hq2)
      have hden2 : ι q₁.1 * (ι q₂.1 * ι q₂.1) ≠ 0 := mul_ne_zero hq1 (mul_ne_zero hq2 hq2)
      have hden3 : ι q₂.1 * (ι q₁.1 * ι q₁.1) ≠ 0 := mul_ne_zero hq2 (mul_ne_zero hq1 hq1)
      rw [div_mul_div_comm, div_mul_div_comm, div_add_div _ _ hden2 hden3,
        div_eq_div_iff hden1 (mul_ne_zero hden2 hden3)]
      ring

/-- The `r`-th partial derivation on `FracN nv B` over `B`. -/
noncomputable def pderivFracN (r : Fin nv) : Derivation B (FracN nv B) (FracN nv B) where
  toFun := pderivFracFunN r
  map_add' := pderivFracFunN_add r
  map_smul' := pderivFracFunN_smul r
  map_one_eq_zero' := by
    show pderivFracFunN r 1 = 0
    have h1 : (1 : FracN nv B) = Localization.mk 1 1 :=
      (Localization.mk_self (1 : nonZeroDivisors (MvPolyN nv B))).symm
    rw [h1, pderivFracFunN_mk]
    simp
  leibniz' x y := by
    simpa [smul_eq_mul] using pderivFracFunN_mul r x y

theorem pderivFracN_algebraMap (r : Fin nv) (p : MvPolyN nv B) :
    pderivFracN r (algebraMap (MvPolyN nv B) (FracN nv B) p) =
      algebraMap (MvPolyN nv B) (FracN nv B) (MvPolynomial.pderiv r p) := by
  change pderivFracFunN r (Localization.mk p 1 : FracN nv B) = _
  rw [pderivFracFunN_mk]
  simp

theorem pderivFracN_X (r s : Fin nv) :
    pderivFracN r (algebraMap (MvPolyN nv B) (FracN nv B) (MvPolynomial.X s)) =
      if r = s then 1 else 0 := by
  rw [pderivFracN_algebraMap, MvPolynomial.pderiv_X, Pi.single_apply]
  split_ifs <;> simp_all [eq_comm]

/-- Chain rule for any `B`-derivation `D` evaluated on a multivariate polynomial `P`. -/
theorem derivationN_aeval_mvPolynomial {σ : Type*} [Fintype σ] [DecidableEq σ]
    (D : Derivation B (FracN nv B) (FracN nv B)) (h : σ → FracN nv B) (P : MvPolynomial σ B) :
    D (MvPolynomial.aeval h P) =
      ∑ i : σ, MvPolynomial.aeval h (MvPolynomial.pderiv i P) * D (h i) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have hlhs : D (MvPolynomial.aeval h (p * MvPolynomial.X j)) =
        MvPolynomial.aeval h p * D (h j) +
        h j * ∑ i : σ, MvPolynomial.aeval h (MvPolynomial.pderiv i p) * D (h i) := by
      rw [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp]
    rw [hlhs]
    have hsplit : ∑ i : σ, MvPolynomial.aeval h (MvPolynomial.pderiv i (p * MvPolynomial.X j)) * D (h i) =
        ∑ i : σ, (MvPolynomial.aeval h (MvPolynomial.pderiv i p) * h j * D (h i) +
          MvPolynomial.aeval h p * (if j = i then 1 else 0) * D (h i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, smul_eq_mul, map_add,
        map_mul, MvPolynomial.aeval_X]
      split_ifs with hji
      · simp only [map_one, mul_one]; ring
      · simp only [map_zero, mul_zero, zero_mul, add_zero]; ring
    rw [hsplit, Finset.sum_add_distrib, Finset.mul_sum, add_comm (MvPolynomial.aeval h p * D (h j))]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => by ring
    · symm
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Logarithmic derivative of an integer power `z ^ k` (`z ≠ 0`) under any derivation `D`. -/
theorem derivationN_zpow (D : Derivation B (FracN nv B) (FracN nv B)) {z : FracN nv B} (hz : z ≠ 0) :
    ∀ k : ℤ, D (z ^ k) = z ^ k * ((k : FracN nv B) * (D z / z)) := by
  have hnat : ∀ {w : FracN nv B} (_hw : w ≠ 0) (n : ℕ),
      D (w ^ n) = w ^ n * ((n : FracN nv B) * (D w / w)) := by
    intro w hw n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih]
      push_cast
      field_simp [hw]
      ring
  have hinv : D z⁻¹ = -D z / z ^ 2 := by
    have h1 : D (z * z⁻¹) = 0 := by rw [mul_inv_cancel₀ hz, D.map_one_eq_zero]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
    have h2 : z ^ 2 * D z⁻¹ = -D z := by
      have hzinv : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
      linear_combination z * h1 - D z * hzinv
    rw [eq_div_iff (pow_ne_zero 2 hz), mul_comm]
    exact h2
  intro k
  cases k with
  | ofNat n =>
    simpa [Int.ofNat_eq_natCast, zpow_natCast] using hnat hz n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, hnat (inv_ne_zero hz) (n + 1), hinv]
    push_cast
    field_simp [hz]

/-- **Fact 2.3 (Jacobian Rank Lower Bound on Transcendence Degree):**
If `h : Fin r → FracN nv B` has Jacobian matrix `M i j = pderivFracN j (h i)` of row-span dimension `ρ`,
then `(ρ : Cardinal) ≤ Algebra.trdeg B (IntermediateField.adjoin B (Set.range h))`. -/
theorem jacobianN_rank_le_trdeg [CharZero B] {r : ℕ} (h : Fin r → FracN nv B) :
    (Module.finrank (FracN nv B)
      (Submodule.span (FracN nv B) (Set.range fun i : Fin r => fun j : Fin nv => pderivFracN j (h i))) :
      Cardinal) ≤
      Algebra.trdeg B (IntermediateField.adjoin B (Set.range h)) := by
  classical
  let valid : Finset (Finset (Fin r)) :=
    Finset.univ.filter (fun I : Finset (Fin r) => AlgebraicIndependent B (fun i : I => h i.1))
  have hvalid_ne : valid.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [algebraicIndependent_iff]
    intro P hP
    have hP_const : P = MvPolynomial.C (P.coeff 0) := by
      ext d
      have hd : d = 0 := by ext i; exact Fin.elim0 (absurd i.2 (Finset.notMem_empty i.1))
      subst hd; simp
    rw [hP_const] at hP ⊢
    simp only [MvPolynomial.aeval_C, map_eq_zero] at hP
    simp [hP]
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image valid Finset.card hvalid_ne
  have hI_ind : AlgebraicIndependent B (fun i : I => h i.1) := (Finset.mem_filter.mp hI_mem).2
  let Kh := IntermediateField.adjoin B (Set.range h)
  have hI_ind_Kh : AlgebraicIndependent B
      (fun i : I => (⟨h i.1, IntermediateField.subset_adjoin B _ ⟨i.1, rfl⟩⟩ : ↥Kh)) := by
    rw [algebraicIndependent_iff] at hI_ind ⊢
    intro P hP
    apply hI_ind P
    have hcomp : Kh.val.comp
        (MvPolynomial.aeval (fun i : I => (⟨h i.1, IntermediateField.subset_adjoin B _ ⟨i.1, rfl⟩⟩ : ↥Kh))) =
        MvPolynomial.aeval (fun i : I => h i.1) :=
      MvPolynomial.algHom_ext fun i => by simp
    have h1 := congrArg (fun f => f P) hcomp
    change Kh.val (MvPolynomial.aeval _ P) = MvPolynomial.aeval (fun i : I => h i.1) P at h1
    rw [← h1, hP, map_zero]
  have hcard_le_trdeg : (I.card : Cardinal) ≤ Algebra.trdeg B ↥Kh := by
    simpa using hI_ind_Kh.cardinalMk_le_trdeg
  let grad : Fin r → (Fin nv → FracN nv B) := fun i j => pderivFracN j (h i)
  let W_I : Submodule (FracN nv B) (Fin nv → FracN nv B) :=
    Submodule.span (FracN nv B) (Set.range fun i : I => grad i.1)
  have hgrad_mem : ∀ j : Fin r, grad j ∈ W_I := by
    intro j
    by_cases hj : j ∈ I
    · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
    · let J : Finset (Fin r) := insert j I
      have hJ_not_ind : ¬ AlgebraicIndependent B (fun i : J => h i.1) := by
        intro hJ_ind
        have hJ_mem : J ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ_ind⟩
        have hle := hI_max J hJ_mem
        rw [Finset.card_insert_of_notMem hj] at hle
        omega
      have hex_deg : ∃ d : ℕ, ∃ P : MvPolynomial J B,
          P ≠ 0 ∧ P.totalDegree = d ∧ MvPolynomial.aeval (fun i : J => h i.1) P = 0 := by
        rw [algebraicIndependent_iff] at hJ_not_ind
        push Not at hJ_not_ind
        rcases hJ_not_ind with ⟨P, hP_eval, hP_ne⟩
        exact ⟨P.totalDegree, P, hP_ne, rfl, hP_eval⟩
      let d_min : ℕ := Nat.find hex_deg
      obtain ⟨P, hP_ne, hP_deg, hP_eval⟩ := Nat.find_spec hex_deg
      let jJ : J := ⟨j, Finset.mem_insert_self j I⟩
      have hpderiv_ne : MvPolynomial.pderiv jJ P ≠ 0 := by
        intro hpd0
        have hno_j : ∀ m : J →₀ ℕ, m jJ ≠ 0 → P.coeff m = 0 := by
          intro m hm
          have hpos : 0 < m jJ := Nat.pos_of_ne_zero hm
          let m' : J →₀ ℕ := m - Finsupp.single jJ 1
          have hm_eq : m' + Finsupp.single jJ 1 = m := by
            ext x
            by_cases hx : x = jJ
            · subst hx; simp [m']; omega
            · simp [m', hx]
          have hc := congrArg (fun q : MvPolynomial J B => q.coeff m') hpd0
          rw [MvPolynomial.coeff_pderiv, hm_eq, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
          have hnz : ((m' jJ : B) + 1) ≠ 0 := by
            have : (((m' jJ + 1 : ℕ) : B)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
            simpa using this
          exact (mul_eq_zero.mp hc).resolve_right hnz
        let emb : I → J := fun i => ⟨i.1, Finset.mem_insert_of_mem i.2⟩
        let P_I : MvPolynomial I B :=
          MvPolynomial.aeval (fun x : J => if hx : x.1 ∈ I then MvPolynomial.X ⟨x.1, hx⟩ else 0) P
        have hPI_rename : MvPolynomial.rename emb P_I = P := by
          have hterm : ∀ m ∈ P.support,
              MvPolynomial.rename emb (MvPolynomial.aeval
                (fun x : J => if hx : x.1 ∈ I then MvPolynomial.X ⟨x.1, hx⟩ else (0 : MvPolynomial I B))
                (MvPolynomial.monomial m (P.coeff m))) = MvPolynomial.monomial m (P.coeff m) := by
            intro m hm
            have hm_j0 : m jJ = 0 := by
              by_contra hne
              exact (MvPolynomial.mem_support_iff.mp hm) (hno_j m hne)
            rw [MvPolynomial.aeval_monomial, map_mul, (MvPolynomial.rename emb).commutes,
              map_finsuppProd]
            have hprod : m.prod (fun x e =>
                MvPolynomial.rename emb
                  ((if hx : x.1 ∈ I then MvPolynomial.X ⟨x.1, hx⟩ else (0 : MvPolynomial I B)) ^ e)) =
                m.prod (fun x e => (MvPolynomial.X x : MvPolynomial J B) ^ e) := by
              refine Finsupp.prod_congr fun x hx => ?_
              have hx_ne_j : x ≠ jJ := by
                intro hxj
                subst hxj
                exact (Finsupp.mem_support_iff.mp hx) hm_j0
              have hxI : x.1 ∈ I := (Finset.mem_insert.mp x.2).resolve_left
                (fun hxj => hx_ne_j (Subtype.ext hxj))
              simp only [hxI, ↓reduceDIte, map_pow, MvPolynomial.rename_X, emb]
            rw [hprod, show algebraMap B (MvPolynomial J B) (P.coeff m) = MvPolynomial.C (P.coeff m) from rfl,
              ← MvPolynomial.monomial_eq]
          conv_rhs => rw [P.as_sum]
          dsimp only [P_I]
          conv_lhs => rw [P.as_sum]
          rw [map_sum, map_sum]
          exact Finset.sum_congr rfl hterm
        have hPI_ne : P_I ≠ 0 := by
          intro h0
          apply hP_ne
          rw [← hPI_rename, h0, map_zero]
        have hPI_eval : MvPolynomial.aeval (fun i : I => h i.1) P_I = 0 := by
          have h1 : MvPolynomial.aeval (fun i : J => h i.1) (MvPolynomial.rename emb P_I) =
              MvPolynomial.aeval (fun i : I => h i.1) P_I := by
            rw [MvPolynomial.aeval_rename]; rfl
          rw [← h1, hPI_rename, hP_eval]
        exact hPI_ne ((algebraicIndependent_iff.mp hI_ind) P_I hPI_eval)
      have hpderiv_lt : (MvPolynomial.pderiv jJ P).totalDegree < P.totalDegree := by
        rw [MvPolynomial.totalDegree]
        have hsup_lt : ∀ m ∈ (MvPolynomial.pderiv jJ P).support, m.sum (fun _ e => e) < P.totalDegree := by
          intro m hm
          have hcoeff_ne : ((MvPolynomial.pderiv jJ P).coeff m) ≠ 0 :=
            MvPolynomial.mem_support_iff.mp hm
          rw [MvPolynomial.coeff_pderiv] at hcoeff_ne
          have hP_coeff_ne : P.coeff (m + Finsupp.single jJ 1) ≠ 0 :=
            left_ne_zero_of_mul hcoeff_ne
          have hmem_P : m + Finsupp.single jJ 1 ∈ P.support :=
            MvPolynomial.mem_support_iff.mpr hP_coeff_ne
          have hle_deg := Finset.le_sup (f := fun s : J →₀ ℕ => s.sum fun _ e => e) hmem_P
          have hsum_add : (m + Finsupp.single jJ 1).sum (fun _ e => e) =
              m.sum (fun _ e => e) + 1 := by
            rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
            simp
          rw [hsum_add] at hle_deg
          change _ < P.totalDegree
          unfold MvPolynomial.totalDegree
          omega
        by_cases hemp : (MvPolynomial.pderiv jJ P).support = ∅
        · exact absurd (MvPolynomial.support_eq_empty.mp hemp) hpderiv_ne
        · have hne : (MvPolynomial.pderiv jJ P).support.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
          have hP_pos : 0 < P.totalDegree := by
            rcases hne with ⟨m, hm⟩
            have := hsup_lt m hm
            omega
          exact (Finset.sup_lt_iff hP_pos).mpr hsup_lt
      have hcj_ne : MvPolynomial.aeval (fun i : J => h i.1) (MvPolynomial.pderiv jJ P) ≠ 0 := by
        intro h0
        exact Nat.find_min hex_deg (by omega : (MvPolynomial.pderiv jJ P).totalDegree < d_min)
          ⟨MvPolynomial.pderiv jJ P, hpderiv_ne, rfl, h0⟩
      let c : J → FracN nv B := fun i => MvPolynomial.aeval (fun x : J => h x.1) (MvPolynomial.pderiv i P)
      have hgrad_eq : grad j =
          ∑ i : I, (-(c ⟨i.1, Finset.mem_insert_of_mem i.2⟩ / c jJ)) • grad i.1 := by
        funext u
        have hch := derivationN_aeval_mvPolynomial (pderivFracN u) (fun x : J => h x.1) P
        rw [hP_eval, map_zero] at hch
        have hsplit := Finset.add_sum_erase Finset.univ
          (fun x : J => c x * pderivFracN u (h x.1)) (Finset.mem_univ jJ)
        have herase_eq : ∑ x ∈ Finset.univ.erase jJ, c x * pderivFracN u (h x.1) =
            ∑ i : I, c ⟨i.1, Finset.mem_insert_of_mem i.2⟩ * pderivFracN u (h i.1) := by
          symm
          refine Finset.sum_bij (fun (i : I) _ => (⟨i.1, Finset.mem_insert_of_mem i.2⟩ : J))
            (fun i _ => Finset.mem_erase.mpr ⟨fun hEq => hj (by
              have hv : i.1 = j := congrArg Subtype.val hEq
              rw [← hv]; exact i.2), Finset.mem_univ _⟩)
            (fun _ _ _ _ hEq => Subtype.ext (congrArg (fun z : J => z.1) hEq))
            (fun x hx => by
              have hne : x ≠ jJ := (Finset.mem_erase.mp hx).1
              have hxI : x.1 ∈ I := (Finset.mem_insert.mp x.2).resolve_left
                (fun hEq => hne (Subtype.ext hEq))
              exact ⟨⟨x.1, hxI⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
            (fun _ _ => rfl)
        rw [herase_eq] at hsplit
        have hzero_sum : c jJ * pderivFracN u (h j) +
            ∑ i : I, c ⟨i.1, Finset.mem_insert_of_mem i.2⟩ * pderivFracN u (h i.1) = 0 := by
          simpa [c, jJ] using hsplit.trans hch.symm
        simp only [grad, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hdiv : pderivFracN u (h j) =
            -(∑ i : I, c ⟨i.1, Finset.mem_insert_of_mem i.2⟩ * pderivFracN u (h i.1)) / c jJ := by
          rw [eq_div_iff hcj_ne]
          linear_combination hzero_sum
        rw [hdiv, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        field_simp [hcj_ne]
      rw [hgrad_eq]
      exact Submodule.sum_mem W_I fun i _ =>
        Submodule.smul_mem W_I _ (Submodule.subset_span ⟨i, rfl⟩)
  have hspan_le : Submodule.span (FracN nv B) (Set.range grad) ≤ W_I := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact hgrad_mem j
  have hfin_le : Module.finrank (FracN nv B) (Submodule.span (FracN nv B) (Set.range grad)) ≤ I.card := by
    have hWI_eq : W_I = Submodule.span (FracN nv B) (I.image grad : Set (Fin nv → FracN nv B)) := by
      dsimp only [W_I]
      congr 1
      ext w
      simp
    calc Module.finrank (FracN nv B) (Submodule.span (FracN nv B) (Set.range grad))
        ≤ Module.finrank (FracN nv B) W_I := Submodule.finrank_mono hspan_le
      _ = Module.finrank (FracN nv B) (Submodule.span (FracN nv B) (I.image grad : Set (Fin nv → FracN nv B))) := by
          rw [hWI_eq]
      _ ≤ (I.image grad).card := by
          simpa [Fintype.card_coe] using finrank_span_le_card (I.image grad : Set (Fin nv → FracN nv B))
      _ ≤ I.card := Finset.card_image_le
  exact (Nat.cast_le.mpr hfin_le).trans hcard_le_trdeg

end FractionDerivN

/-! ### Rational kernel base change -/

/-- Base-change kernel dimension lemma: for any `k` linearly independent vectors `q : Fin k → Fin dd → ℚ`
and any characteristic-0 field `K`, the orthogonal complement `U_K = {x : Fin dd → K | ∀ s, q s · x = 0}`
has dimension `dd - k` and is spanned over `K` by the rational orthogonal complement `U_Q`. -/
theorem ratN_kernel_base_change {K : Type} [Field K] [CharZero K] {k dd : ℕ}
    (q : Fin k → Fin dd → ℚ) (hq : LinearIndependent ℚ q) :
    let U_Q : Submodule ℚ (Fin dd → ℚ) :=
      LinearMap.ker (Matrix.mulVecLin (Matrix.of q))
    let U_K : Submodule K (Fin dd → K) :=
      LinearMap.ker (Matrix.mulVecLin (Matrix.of fun s j => (q s j : K)))
    Module.finrank ℚ U_Q = dd - k ∧
    Module.finrank K U_K = dd - k ∧
    U_K = Submodule.span K ((fun (x : Fin dd → ℚ) (j : Fin dd) => (x j : K)) '' (U_Q : Set (Fin dd → ℚ))) := by
  intro U_Q U_K
  let Q : Matrix (Fin k) (Fin dd) ℚ := Matrix.of q
  let QK : Matrix (Fin k) (Fin dd) K := Matrix.of fun s j => (q s j : K)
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
  have hex_R : ∃ R : Matrix (Fin dd) (Fin k) ℚ, Q * R = 1 := by
    choose g hg using fun s : Fin k => hQ_surj (Pi.single s (1 : ℚ))
    refine ⟨Matrix.of (fun j s => g s j), ?_⟩
    ext a b
    have h1 := congrFun (hg b) a
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Pi.single_apply, eq_comm] using h1
  rcases hex_R with ⟨R, hQR⟩
  let RK : Matrix (Fin dd) (Fin k) K := Matrix.of fun j s => (R j s : K)
  have hQKRK : QK * RK = 1 := by
    ext a b
    have h1 := congrArg (fun M : Matrix (Fin k) (Fin k) ℚ => (M a b : K)) hQR
    simpa [QK, RK, Q, Matrix.mul_apply, Matrix.one_apply, apply_ite (Rat.cast (K := K))] using h1
  have hQK_surj : Function.Surjective QK.mulVecLin := by
    intro w
    refine ⟨RK.mulVec w, ?_⟩
    change QK.mulVec (RK.mulVec w) = w
    rw [Matrix.mulVec_mulVec, hQKRK, Matrix.one_mulVec]
  have hfin_UQ : Module.finrank ℚ U_Q = dd - k := by
    have h := LinearMap.finrank_range_add_finrank_ker Q.mulVecLin
    rw [LinearMap.range_eq_top.mpr hQ_surj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at h
    change k + Module.finrank ℚ U_Q = dd at h
    omega
  have hfin_UK : Module.finrank K U_K = dd - k := by
    have h := LinearMap.finrank_range_add_finrank_ker QK.mulVecLin
    rw [LinearMap.range_eq_top.mpr hQK_surj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at h
    change k + Module.finrank K U_K = dd at h
    omega
  let uB := Module.finBasisOfFinrankEq ℚ U_Q hfin_UQ
  let Umat : Matrix (Fin (dd - k)) (Fin dd) ℚ := Matrix.of fun r j => (uB r : Fin dd → ℚ) j
  have hU_ind : LinearIndependent ℚ (fun r : Fin (dd - k) => (uB r : Fin dd → ℚ)) :=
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
    have hrank_T : Umatᵀ.rank = dd - k := by
      have h := LinearMap.finrank_range_add_finrank_ker Umatᵀ.mulVecLin
      rw [LinearMap.ker_eq_bot.mpr htrans_inj, finrank_bot, add_zero, Module.finrank_fin_fun] at h
      exact h
    have hrank_U : Module.finrank ℚ (LinearMap.range Umat.mulVecLin) = dd - k := by
      change Umat.rank = dd - k
      rw [← Matrix.rank_transpose]
      exact hrank_T
    exact LinearMap.range_eq_top.mp
      (Submodule.eq_top_of_finrank_eq (by simpa [Module.finrank_fin_fun] using hrank_U))
  obtain ⟨Smat, hUS⟩ : ∃ Smat : Matrix (Fin dd) (Fin (dd - k)) ℚ, Umat * Smat = 1 := by
    choose g hg using fun r : Fin (dd - k) => hU_surj (Pi.single r (1 : ℚ))
    refine ⟨Matrix.of (fun j r => g r j), ?_⟩
    ext a b
    have h1 := congrFun (hg b) a
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Pi.single_apply, eq_comm] using h1
  let uK : Fin (dd - k) → (Fin dd → K) := fun r j => ((uB r : Fin dd → ℚ) j : K)
  have huK_ind : LinearIndependent K uK := by
    rw [Fintype.linearIndependent_iff]
    intro c hc r
    have hUSK : (Matrix.of uK) * (Matrix.of fun j a => (Smat j a : K)) = 1 := by
      ext a b
      have h1 := congrArg (fun M : Matrix (Fin (dd - k)) (Fin (dd - k)) ℚ => (M a b : K)) hUS
      simpa [Umat, uK, Matrix.mul_apply, Matrix.one_apply, apply_ite (Rat.cast (K := K))] using h1
    have hdot : ∀ j : Fin dd, ∑ a : Fin (dd - k), c a * uK a j = 0 := by
      intro j
      simpa [Finset.sum_apply] using congrFun hc j
    calc c r = ∑ a : Fin (dd - k), c a * ((1 : Matrix (Fin (dd - k)) (Fin (dd - k)) K) a r) := by
          simp [Matrix.one_apply]
      _ = ∑ a : Fin (dd - k), c a * (∑ j : Fin dd, uK a j * (Smat j r : K)) := by
          rw [← hUSK]; simp [Matrix.mul_apply]
      _ = ∑ j : Fin dd, (∑ a : Fin (dd - k), c a * uK a j) * (Smat j r : K) := by
          simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
      _ = 0 := by simp [hdot]
  let span_UQ : Submodule K (Fin dd → K) :=
    Submodule.span K ((fun (x : Fin dd → ℚ) (j : Fin dd) => (x j : K)) '' (U_Q : Set (Fin dd → ℚ)))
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
    exact Submodule.subset_span ⟨(uB r : Fin dd → ℚ), (uB r).2, rfl⟩
  have hfin_span_ge : dd - k ≤ Module.finrank K span_UQ := by
    have h1 : Module.finrank K (Submodule.span K (Set.range uK)) = dd - k := by
      rw [finrank_span_eq_card huK_ind, Fintype.card_fin]
    rw [← h1]
    exact Submodule.finrank_mono huK_span_le
  have hspan_eq : span_UQ = U_K :=
    Submodule.eq_of_le_of_finrank_eq hspan_le
      (le_antisymm (Submodule.finrank_mono hspan_le) (hfin_UK.symm ▸ hfin_span_ge))
  exact ⟨hfin_UQ, hfin_UK, hspan_eq.symm⟩

end S1_FracDerivations

section S2_TowerCoordinates

open scoped Cardinal Polynomial Matrix

/-! ## Height-`(m + 2)` tower coordinates -/

section TowerDefs

variable {R : Type*}

/-- `ℕ`-indexed access to `X : Fin n → R`, with value `0` out of range. -/
def towerXn [Zero R] {n : ℕ} (X : Fin n → R) (t : ℕ) : R :=
  if ht : t < n then X ⟨t, ht⟩ else 0

/-- The `m + 3` spanning points of `D₀` at height `h = m + 2`, in the generators
`X₀ = ℓ`, `X₁ = π`, `X_r = w_{r-1}` (`2 ≤ r ≤ m + 1`):
`y₀ = i X₁`, `y₁ = X₀`, `y_j = X_{j-1} X₀` (`2 ≤ j ≤ m + 2`). -/
def towerY [CommRing R] {m : ℕ} (i : R) (X : Fin (m + 2) → R) (j : Fin (m + 3)) : R :=
  if j.val = 0 then i * towerXn X 1
  else if j.val = 1 then towerXn X 0
  else towerXn X (j.val - 1) * towerXn X 0

/-- The exponential values on the spanning points: `E y₀ = -1`, `E y_j = X_j` (`1 ≤ j ≤ m + 1`),
`E y_{m+2} = N`. -/
def towerEv [CommRing R] {m : ℕ} (N : R) (X : Fin (m + 2) → R) (j : Fin (m + 3)) : R :=
  if j.val = 0 then -1 else if j.val = m + 2 then N else towerXn X j.val

theorem towerXn_of_lt [Zero R] {n : ℕ} (X : Fin n → R) {t : ℕ} (ht : t < n) :
    towerXn X t = X ⟨t, ht⟩ := by
  simp [towerXn, ht]

theorem towerXn_of_ge [Zero R] {n : ℕ} (X : Fin n → R) {t : ℕ} (ht : n ≤ t) :
    towerXn X t = 0 := by
  simp [towerXn, show ¬ t < n by omega]

theorem towerXn_add [AddZeroClass R] {n : ℕ} (u v : Fin n → R) (t : ℕ) :
    towerXn (u + v) t = towerXn u t + towerXn v t := by
  unfold towerXn; split_ifs <;> simp

theorem towerXn_smul [MulZeroClass R] {n : ℕ} (c : R) (v : Fin n → R) (t : ℕ) :
    towerXn (c • v) t = c * towerXn v t := by
  unfold towerXn; split_ifs <;> simp

theorem towerXn_map {S F : Type*} [Zero R] [Zero S] [FunLike F R S] [ZeroHomClass F R S]
    (f : F) {n : ℕ} (X : Fin n → R) (t : ℕ) :
    f (towerXn X t) = towerXn (fun r => f (X r)) t := by
  unfold towerXn; split_ifs <;> simp

theorem towerY_map {S F : Type*} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S]
    (f : F) {m : ℕ} (i : R) (X : Fin (m + 2) → R) (j : Fin (m + 3)) :
    f (towerY i X j) = towerY (f i) (fun r => f (X r)) j := by
  unfold towerY; split_ifs <;> simp [towerXn_map]

theorem towerEv_map {S F : Type*} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S]
    (f : F) {m : ℕ} (N : R) (X : Fin (m + 2) → R) (j : Fin (m + 3)) :
    f (towerEv N X j) = towerEv (f N) (fun r => f (X r)) j := by
  unfold towerEv; split_ifs <;> simp [towerXn_map]

end TowerDefs

/-! ## The generic tower Jacobian on `FracN (m + 2) B` -/

section TowerJacobian

variable {B : Type} [Field B] {m : ℕ}

/-- The generators `X r` of `FracN (m + 2) B`. -/
noncomputable def towerXF (B : Type) [Field B] (m : ℕ) : Fin (m + 2) → FracN (m + 2) B :=
  fun r => algebraMap (MvPolyN (m + 2) B) (FracN (m + 2) B) (MvPolynomial.X r)

theorem towerXF_ne_zero (r : Fin (m + 2)) : towerXF B m r ≠ 0 := by
  intro h0
  have hinj := IsFractionRing.injective (MvPolyN (m + 2) B) (FracN (m + 2) B)
  have h1 : (MvPolynomial.X r : MvPolyN (m + 2) B) = 0 := hinj (by simp [towerXF] at h0)
  exact MvPolynomial.X_ne_zero r h1

/-- Directional derivation `∑ᵣ vᵣ ∂ᵣ` on `FracN nv B`. -/
noncomputable def dirDerivN {nv : ℕ} (v : Fin nv → FracN nv B) :
    Derivation B (FracN nv B) (FracN nv B) :=
  ∑ r, v r • pderivFracN r

theorem dirDerivN_apply {nv : ℕ} (v : Fin nv → FracN nv B) (z : FracN nv B) :
    dirDerivN v z = ∑ r, v r * pderivFracN r z := by
  unfold dirDerivN
  induction (Finset.univ : Finset (Fin nv)) using Finset.induction_on with
  | empty => simp
  | insert r S hr ih =>
    rw [Finset.sum_insert hr, Finset.sum_insert hr, add_apply, ih, smul_apply,
      smul_eq_mul]

theorem dirDerivN_X (v : Fin (m + 2) → FracN (m + 2) B) (r : Fin (m + 2)) :
    dirDerivN v (towerXF B m r) = v r := by
  rw [dirDerivN_apply]
  simp only [towerXF, pderivFracN_X, mul_ite, mul_one, mul_zero]
  simp

theorem dirDerivN_Xn (v : Fin (m + 2) → FracN (m + 2) B) (t : ℕ) :
    dirDerivN v (towerXn (towerXF B m) t) = towerXn v t := by
  by_cases ht : t < m + 2
  · rw [towerXn_of_lt _ ht, towerXn_of_lt _ ht, dirDerivN_X]
  · rw [towerXn_of_ge _ (by omega), towerXn_of_ge _ (by omega), map_zero]

theorem dirDerivN_algebraMap (v : Fin (m + 2) → FracN (m + 2) B) (c : B) :
    dirDerivN v (algebraMap B (FracN (m + 2) B) c) = 0 :=
  Derivation.map_algebraMap _ _

theorem dirDerivN_intCast (v : Fin (m + 2) → FracN (m + 2) B) (z : ℤ) :
    dirDerivN v (z : FracN (m + 2) B) = 0 := by
  have : (z : FracN (m + 2) B) = algebraMap B (FracN (m + 2) B) (z : B) := by simp
  rw [this, dirDerivN_algebraMap]

/-- The directional derivative of the spanning points, in closed form. -/
noncomputable def towerAlpha (iF : FracN (m + 2) B) (v : Fin (m + 2) → FracN (m + 2) B)
    (j : Fin (m + 3)) : FracN (m + 2) B :=
  if j.val = 0 then iF * towerXn v 1
  else if j.val = 1 then towerXn v 0
  else towerXn (towerXF B m) (j.val - 1) * towerXn v 0 +
    towerXn (towerXF B m) 0 * towerXn v (j.val - 1)

/-- The logarithmic directional derivative of the exponential values, in closed form. -/
noncomputable def towerBeta (v : Fin (m + 2) → FracN (m + 2) B) (j : Fin (m + 3)) :
    FracN (m + 2) B :=
  if j.val = 0 then 0 else if j.val = m + 2 then 0
  else towerXn v j.val / towerXn (towerXF B m) j.val

theorem dirDerivN_towerY (i_B : B) (v : Fin (m + 2) → FracN (m + 2) B) (j : Fin (m + 3)) :
    dirDerivN v (towerY (algebraMap B (FracN (m + 2) B) i_B) (towerXF B m) j) =
      towerAlpha (algebraMap B (FracN (m + 2) B) i_B) v j := by
  unfold towerY towerAlpha
  split_ifs <;>
    simp only [Derivation.leibniz, smul_eq_mul, dirDerivN_Xn, dirDerivN_algebraMap, mul_zero,
      add_zero]

instance instCharZeroFracN {nv : ℕ} [CharZero B] : CharZero (FracN nv B) :=
  charZero_of_injective_algebraMap (algebraMap B (FracN nv B)).injective

theorem towerEv_ne_zero [CharZero B] {N : ℤ} (hN : N ≠ 0) (j : Fin (m + 3)) :
    towerEv (N : FracN (m + 2) B) (towerXF B m) j ≠ 0 := by
  unfold towerEv
  split_ifs with h0 h1
  · exact neg_ne_zero.mpr one_ne_zero
  · exact Int.cast_ne_zero.mpr hN
  · rw [towerXn_of_lt _ (by omega)]
    exact towerXF_ne_zero _

theorem dirDerivN_towerEv_div (N : ℤ) (v : Fin (m + 2) → FracN (m + 2) B) (j : Fin (m + 3)) :
    dirDerivN v (towerEv (N : FracN (m + 2) B) (towerXF B m) j) /
        towerEv (N : FracN (m + 2) B) (towerXF B m) j = towerBeta v j := by
  unfold towerEv towerBeta
  split_ifs
  · rw [map_neg, Derivation.map_one_eq_zero, neg_zero, zero_div]
  · rw [dirDerivN_intCast, zero_div]
  · rw [dirDerivN_Xn]

/-- Logarithmic derivative of a finite product of integer powers. -/
theorem derivation_prod_zpow {nv d : ℕ} (D : Derivation B (FracN nv B) (FracN nv B))
    (e : Fin d → FracN nv B) (he : ∀ j, e j ≠ 0) (a : Fin d → ℤ) :
    D (∏ j, e j ^ a j) = (∏ j, e j ^ a j) * ∑ j, (a j : FracN nv B) * (D (e j) / e j) := by
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      ih, derivationN_zpow D (he j)]
    ring

/-- `F_s = ∑ⱼ a_{s j} y_j` in `FracN (m + 2) B`. -/
noncomputable def towerF (i_B : B) {k : ℕ} (a : Fin k → Fin (m + 3) → ℤ) (s : Fin k) :
    FracN (m + 2) B :=
  ∑ j, (a s j : FracN (m + 2) B) * towerY (algebraMap B (FracN (m + 2) B) i_B) (towerXF B m) j

/-- `G_s = ∏ⱼ (E y_j)^{a_{s j}}` in `FracN (m + 2) B`. -/
noncomputable def towerG (N : ℤ) {k : ℕ} (a : Fin k → Fin (m + 3) → ℤ) (s : Fin k) :
    FracN (m + 2) B :=
  ∏ j, (towerEv (N : FracN (m + 2) B) (towerXF B m) j) ^ (a s j)

theorem dirDerivN_towerF (i_B : B) {k : ℕ} (a : Fin k → Fin (m + 3) → ℤ) (s : Fin k)
    (v : Fin (m + 2) → FracN (m + 2) B) :
    dirDerivN v (towerF i_B a s) =
      ∑ j, (a s j : FracN (m + 2) B) * towerAlpha (algebraMap B (FracN (m + 2) B) i_B) v j := by
  unfold towerF
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, dirDerivN_intCast, mul_zero, add_zero,
    dirDerivN_towerY]

theorem dirDerivN_towerG [CharZero B] {N : ℤ} (hN : N ≠ 0) {k : ℕ} (a : Fin k → Fin (m + 3) → ℤ) (s : Fin k)
    (v : Fin (m + 2) → FracN (m + 2) B) :
    dirDerivN v (towerG (B := B) N a s) =
      towerG N a s * ∑ j, (a s j : FracN (m + 2) B) * towerBeta v j := by
  unfold towerG
  rw [derivation_prod_zpow _ _ (towerEv_ne_zero hN)]
  simp only [dirDerivN_towerEv_div]

theorem towerG_ne_zero [CharZero B] {N : ℤ} (hN : N ≠ 0) {k : ℕ} (a : Fin k → Fin (m + 3) → ℤ) (s : Fin k) :
    towerG (B := B) (m := m) N a s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (towerEv_ne_zero hN j)

theorem tower_jac_step1_aux [CharZero B]
    {i_B : B} (hi_sq : i_B ^ 2 = -1) (x : Fin (m + 3) → ℚ) (v : Fin (m + 2) → FracN (m + 2) B)
    (h0 : algebraMap B (FracN (m + 2) B) i_B * v 1 = (x 0 : FracN (m + 2) B))
    (h1 : v 0 = (x 1 : FracN (m + 2) B))
    (h2 : towerXF B m 1 * v 0 + towerXF B m 0 * v 1 = (x 2 : FracN (m + 2) B)) :
    x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 := by
  let X : Fin (m + 2) → FracN (m + 2) B := towerXF B m
  let iF : FracN (m + 2) B := algebraMap B (FracN (m + 2) B) i_B
  have hiF_sq : iF ^ 2 = -1 := by
    dsimp only [iF]; rw [← map_pow, hi_sq, map_neg, map_one]
  have hv1 : v 1 = -iF * (x 0 : FracN (m + 2) B) := by
    calc v 1 = -(iF ^ 2) * v 1 := by rw [hiF_sq]; ring
      _ = -iF * (iF * v 1) := by ring
      _ = -iF * (x 0 : FracN (m + 2) B) := by rw [h0]
  rw [h1, hv1] at h2
  let P_lin : MvPolyN (m + 2) B :=
    MvPolynomial.C (x 1 : B) * MvPolynomial.X 1 -
    MvPolynomial.C (i_B * (x 0 : B)) * MvPolynomial.X 0 -
    MvPolynomial.C (x 2 : B)
  have hP0 : P_lin = 0 := by
    apply IsFractionRing.injective (MvPolyN (m + 2) B) (FracN (m + 2) B)
    have hmap : algebraMap (MvPolyN (m + 2) B) (FracN (m + 2) B) P_lin =
        (x 1 : FracN (m + 2) B) * X 1 - (iF * (x 0 : FracN (m + 2) B)) * X 0 -
          (x 2 : FracN (m + 2) B) := by
      have hC : ∀ c : B, algebraMap (MvPolyN (m + 2) B) (FracN (m + 2) B) (MvPolynomial.C c) =
          algebraMap B (FracN (m + 2) B) c := fun _ => rfl
      simp only [P_lin, X, iF, towerXF, map_sub, map_mul, hC, map_ratCast]
    rw [map_zero, hmap]
    linear_combination h2
  have h01 : (0 : Fin (m + 2)) ≠ 1 := by
    intro h; have := congrArg Fin.val h; simp at this
  have hx2 : x 2 = 0 := by
    have h := congrArg (MvPolynomial.eval (fun _ : Fin (m + 2) => (0 : B))) hP0
    simp [P_lin] at h
    exact h
  have hx1 : x 1 = 0 := by
    have h := congrArg (MvPolynomial.eval (Pi.single (1 : Fin (m + 2)) (1 : B))) hP0
    simp [P_lin, hx2, h01] at h
    exact h
  have hiB_ne : i_B ≠ 0 := by
    intro h0'
    have h00 : i_B ^ 2 = 0 := by rw [h0', sq, mul_zero]
    rw [h00] at hi_sq
    exact one_ne_zero (neg_eq_zero.mp hi_sq.symm)
  have hx0 : x 0 = 0 := by
    have h := congrArg (MvPolynomial.eval (Pi.single (0 : Fin (m + 2)) (1 : B))) hP0
    simp [P_lin, hx2, hiB_ne, h01.symm] at h
    exact h
  exact ⟨hx0, hx1, hx2⟩

end TowerJacobian

end S2_TowerCoordinates

section S3_TowerJacobianRank

open scoped Cardinal Polynomial Matrix

section TowerJacobianRank

variable {B : Type} [Field B] {m : ℕ}

/-- **Generic tower Jacobian rank.** For any `k < m + 3` independent rational rows
`q : Fin k → Fin (m + 3) → ℚ` (cleared to integers `a = mm • q`), the `2k` functions
`F_s = ∑ⱼ a_{s j} yⱼ` and `G_s = ∏ⱼ (E yⱼ)^{a_{s j}}` in `m + 2` variables have Jacobian rank
`≥ k`. -/
theorem tower_jacobian_rank_ge [CharZero B] {i_B : B} (hi_sq : i_B ^ 2 = -1) (N : ℤ)
    (hN : N ≠ 0) {k : ℕ} (hk : k < m + 3) (q : Fin k → Fin (m + 3) → ℚ)
    (hq : LinearIndependent ℚ q) (mm : ℕ) (hm : 0 < mm) (a : Fin k → Fin (m + 3) → ℤ)
    (ha : ∀ s j, (a s j : ℚ) = (mm : ℚ) * q s j) :
    k ≤ Module.finrank (FracN (m + 2) B)
      (Submodule.span (FracN (m + 2) B)
        (Set.range fun idx : Fin (k + k) => fun r : Fin (m + 2) =>
          pderivFracN r (Fin.append (towerF (m := m) i_B a) (towerG (B := B) (m := m) N a)
            idx))) := by
  classical
  let X : Fin (m + 2) → FracN (m + 2) B := towerXF B m
  let iF : FracN (m + 2) B := algebraMap B (FracN (m + 2) B) i_B
  let F_fn : Fin k → FracN (m + 2) B := towerF (m := m) i_B a
  let G_fn : Fin k → FracN (m + 2) B := towerG (B := B) (m := m) N a
  let h_all : Fin (k + k) → FracN (m + 2) B := Fin.append F_fn G_fn
  have hiF_sq : iF ^ 2 = -1 := by
    dsimp only [iF]
    rw [← map_pow, hi_sq, map_neg, map_one]
  have hiF_ne : iF ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hiF_sq
    norm_num at hiF_sq
  have hX_ne : ∀ r : Fin (m + 2), X r ≠ 0 := towerXF_ne_zero
  have hm_ne : (mm : FracN (m + 2) B) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hG_ne : ∀ s : Fin k, G_fn s ≠ 0 := towerG_ne_zero hN a
  let α_lin : (Fin (m + 2) → FracN (m + 2) B) →ₗ[FracN (m + 2) B] (Fin (m + 3) → FracN (m + 2) B) :=
    { toFun := fun v => towerAlpha iF v
      map_add' := fun u v => by
        funext j
        simp only [towerAlpha, Pi.add_apply, towerXn_add]
        split_ifs <;> ring
      map_smul' := fun c v => by
        funext j
        simp only [towerAlpha, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, towerXn_smul]
        split_ifs <;> ring }
  let β_lin : (Fin (m + 2) → FracN (m + 2) B) →ₗ[FracN (m + 2) B] (Fin (m + 3) → FracN (m + 2) B) :=
    { toFun := fun v => towerBeta v
      map_add' := fun u v => by
        funext j
        simp only [towerBeta, Pi.add_apply, towerXn_add]
        split_ifs <;> simp [add_div]
      map_smul' := fun c v => by
        funext j
        simp only [towerBeta, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, towerXn_smul]
        split_ifs <;> simp [mul_div_assoc] }
  have hα_apply : ∀ v j, α_lin v j = towerAlpha iF v j := fun _ _ => rfl
  have hβ_apply : ∀ v j, β_lin v j = towerBeta v j := fun _ _ => rfl
  have hα1 : ∀ v, α_lin v 1 = v 0 := by
    intro v
    simp [hα_apply, towerAlpha, towerXn]
  have hα0 : ∀ v, α_lin v 0 = iF * v 1 := by
    intro v
    simp [hα_apply, towerAlpha, towerXn]
  have e0 : (0 : Fin (m + 3)) = ⟨0, by omega⟩ := rfl
  have e1 : (1 : Fin (m + 3)) = ⟨1, by omega⟩ := rfl
  have e2 : (2 : Fin (m + 3)) = ⟨2, by omega⟩ := rfl
  have hα_succ : ∀ (v : Fin (m + 2) → FracN (m + 2) B) (t : ℕ) (ht : t + 3 < m + 3),
      α_lin v ⟨t + 3, ht⟩ =
      X ⟨t + 2, by omega⟩ * v 0 + X 0 * v ⟨t + 2, by omega⟩ := by
    intro v t ht
    simp only [hα_apply, towerAlpha]
    simp [towerXn, show t + 2 < m + 2 by omega, X]
  have hα2 : ∀ v, α_lin v 2 = X 1 * v 0 + X 0 * v 1 := by
    intro v
    rw [e2]
    simp only [hα_apply, towerAlpha]
    simp [towerXn, X]
  have hβ_mid : ∀ (t : ℕ) (ht : t + 2 < m + 2) (v : Fin (m + 2) → FracN (m + 2) B),
      β_lin v ⟨t + 2, by omega⟩ = v ⟨t + 2, ht⟩ / X ⟨t + 2, ht⟩ := by
    intro t ht v
    simp only [hβ_apply, towerBeta]
    simp [towerXn, ht, X, show t ≠ m by omega]
  have hα_inj : Function.Injective α_lin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h1 : v 0 = 0 := by rw [← hα1 v, hv]; rfl
    have h0 : iF * v 1 = 0 := by rw [← hα0 v, hv]; rfl
    have hv1 : v 1 = 0 := (mul_eq_zero.mp h0).resolve_left hiF_ne
    funext r
    rcases r with ⟨r, hr⟩
    match r, hr with
    | 0, _ => exact h1
    | 1, _ => exact hv1
    | t + 2, hr =>
      have h3 := hα_succ v t (by omega)
      rw [hv, h1, mul_zero, zero_add] at h3
      exact ((mul_eq_zero.mp h3.symm).resolve_left (hX_ne 0))
  let M : Matrix (Fin (k + k)) (Fin (m + 2)) (FracN (m + 2) B) :=
    Matrix.of fun idx r => pderivFracN r (h_all idx)
  let N_ker : Submodule (FracN (m + 2) B) (Fin (m + 2) → FracN (m + 2) B) :=
    LinearMap.ker M.mulVecLin
  obtain ⟨hfin_UQ, hfin_UK, hUK_span⟩ :=
    ratN_kernel_base_change (K := FracN (m + 2) B) (dd := m + 3) q hq
  let U_Q : Submodule ℚ (Fin (m + 3) → ℚ) := LinearMap.ker (Matrix.mulVecLin (Matrix.of q))
  let U_K : Submodule (FracN (m + 2) B) (Fin (m + 3) → FracN (m + 2) B) :=
    LinearMap.ker (Matrix.mulVecLin (Matrix.of fun s j => (q s j : FracN (m + 2) B)))
  have ha_F : ∀ s j, (a s j : FracN (m + 2) B) = (mm : FracN (m + 2) B) * (q s j : FracN (m + 2) B) := by
    intro s j
    have h1 := congrArg (Rat.cast (K := FracN (m + 2) B)) (ha s j)
    simpa using h1
  have hMv : ∀ v idx, M.mulVec v idx = dirDerivN v (h_all idx) := by
    intro v idx
    simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, dirDerivN_apply]
    exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  have hN_ker_iff : ∀ v : Fin (m + 2) → FracN (m + 2) B,
      v ∈ N_ker ↔ α_lin v ∈ U_K ∧ β_lin v ∈ U_K := by
    intro v
    have hF_dot : ∀ s : Fin k,
        (M.mulVec v) (Fin.castAdd k s) =
          (mm : FracN (m + 2) B) * ∑ j : Fin (m + 3), (q s j : FracN (m + 2) B) * α_lin v j := by
      intro s
      rw [hMv, show h_all (Fin.castAdd k s) = F_fn s from Fin.append_left F_fn G_fn s,
        dirDerivN_towerF, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [ha_F, hα_apply]
      ring
    have hG_dot : ∀ s : Fin k,
        (M.mulVec v) (Fin.natAdd k s) =
          G_fn s * (mm : FracN (m + 2) B) *
            ∑ j : Fin (m + 3), (q s j : FracN (m + 2) B) * β_lin v j := by
      intro s
      rw [hMv, show h_all (Fin.natAdd k s) = G_fn s from Fin.append_right F_fn G_fn s,
        dirDerivN_towerG hN, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [ha_F, hβ_apply]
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
        change (∑ j : Fin (m + 3), (q s j : FracN (m + 2) B) * α_lin v j) = 0 at h0
        rw [h0, mul_zero]
      · intro s
        change (M.mulVec v) (Fin.natAdd k s) = 0
        rw [hG_dot s]
        have h0 := congrFun (LinearMap.mem_ker.mp hβU) s
        change (∑ j : Fin (m + 3), (q s j : FracN (m + 2) B) * β_lin v j) = 0 at h0
        rw [h0, mul_zero]
  have hmap_le : N_ker.map α_lin ≤ U_K := by
    rintro _ ⟨v, hv, rfl⟩
    exact (hN_ker_iff v).mp hv |>.1
  have hfin_map : Module.finrank (FracN (m + 2) B) (N_ker.map α_lin) =
      Module.finrank (FracN (m + 2) B) N_ker := by
    rw [← LinearMap.range_domRestrict]
    exact (LinearEquiv.ofInjective (α_lin.domRestrict N_ker)
      (fun a b h => Subtype.ext (hα_inj h))).finrank_eq.symm
  have hker_le : Module.finrank (FracN (m + 2) B) N_ker ≤ m + 3 - k := by
    rw [← hfin_map, ← hfin_UK]
    exact Submodule.finrank_mono hmap_le
  have hker_lt : Module.finrank (FracN (m + 2) B) N_ker < m + 3 - k := by
    by_contra hnot_lt
    have hker_eq : Module.finrank (FracN (m + 2) B) N_ker = m + 3 - k := by omega
    have hmap_eq : N_ker.map α_lin = U_K :=
      Submodule.eq_of_le_of_finrank_eq hmap_le (by rw [hfin_map, hker_eq, hfin_UK])
    have hex_v : ∀ x ∈ U_Q, ∃ v ∈ N_ker, α_lin v = (fun j => (x j : FracN (m + 2) B)) := by
      intro x hx
      have hxK : (fun j => (x j : FracN (m + 2) B)) ∈ U_K := by
        change (fun j => (x j : FracN (m + 2) B)) ∈
          LinearMap.ker (Matrix.mulVecLin (Matrix.of fun s j => (q s j : FracN (m + 2) B)))
        rw [hUK_span]
        exact Submodule.subset_span ⟨x, hx, rfl⟩
      rw [← hmap_eq] at hxK
      exact hxK
    have hstep1_Q : ∀ x ∈ U_Q, x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 := by
      intro x hx
      obtain ⟨v, _, hv⟩ := hex_v x hx
      refine tower_jac_step1_aux hi_sq x v ?_ ?_ ?_
      · rw [← hα0 v, hv]
      · rw [← hα1 v, hv]
      · rw [← hα2 v, hv]
    have hUK_coord : ∀ j : Fin (m + 3), (∀ x ∈ U_Q, x j = 0) → ∀ z ∈ U_K, z j = 0 := by
      intro j hj z hz
      change z ∈ LinearMap.ker (Matrix.mulVecLin (Matrix.of fun s j => (q s j : FracN (m + 2) B))) at hz
      rw [hUK_span] at hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨x, hx, rfl⟩
        simp [hj x hx]
      · simp
      · intro u v _ _ hu hv; simp [hu, hv]
      · intro c u _ hu; simp [hu]
    have hind : ∀ (t : ℕ) (ht : t + 2 < m + 3), ∀ x ∈ U_Q, x ⟨t + 2, ht⟩ = 0 := by
      intro t
      induction t with
      | zero =>
        intro ht x hx
        have := (hstep1_Q x hx).2.2
        rwa [e2] at this
      | succ t ih =>
        intro ht x hx
        obtain ⟨v, hv_ker, hv⟩ := hex_v x hx
        have h1 : v 0 = 0 := by
          have := hα1 v
          rw [hv] at this
          have h11 := (hstep1_Q x hx).2.1
          rw [← this]
          simp [h11]
        have hβz := hUK_coord ⟨t + 2, by omega⟩ (ih (by omega)) (β_lin v)
          ((hN_ker_iff v).mp hv_ker).2
        rw [hβ_mid t (by omega) v] at hβz
        have hvt : v ⟨t + 2, by omega⟩ = 0 :=
          (div_eq_zero_iff.mp hβz).resolve_right (hX_ne _)
        have h3 := hα_succ v t (by omega)
        rw [hv, h1, hvt, mul_zero, mul_zero, add_zero] at h3
        exact Rat.cast_eq_zero.mp h3
    have hUQ_bot : U_Q = ⊥ := by
      ext x
      simp only [Submodule.mem_bot]
      constructor
      · intro hx
        funext j
        rcases j with ⟨j, hj⟩
        match j, hj with
        | 0, _ => have := (hstep1_Q x hx).1; rwa [e0] at this
        | 1, _ => have := (hstep1_Q x hx).2.1; rwa [e1] at this
        | t + 2, hj => exact hind t hj x hx
      · rintro rfl; exact U_Q.zero_mem
    change Module.finrank ℚ U_Q = m + 3 - k at hfin_UQ
    rw [hUQ_bot, finrank_bot] at hfin_UQ
    omega
  have hrank_M : m + 2 - Module.finrank (FracN (m + 2) B) N_ker = M.rank := by
    have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Module.finrank_fin_fun] at h
    change Module.finrank (FracN (m + 2) B) (LinearMap.range M.mulVecLin) +
      Module.finrank (FracN (m + 2) B) N_ker = m + 2 at h
    dsimp only [Matrix.rank]
    omega
  have hrow_eq : Module.finrank (FracN (m + 2) B)
      (Submodule.span (FracN (m + 2) B)
        (Set.range fun idx : Fin (k + k) => fun r : Fin (m + 2) => pderivFracN r (h_all idx))) =
        M.rank := by
    have hspan_eq_range : Submodule.span (FracN (m + 2) B)
        (Set.range fun idx : Fin (k + k) => fun r : Fin (m + 2) => pderivFracN r (h_all idx)) =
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
  change k ≤ Module.finrank (FracN (m + 2) B)
      (Submodule.span (FracN (m + 2) B)
        (Set.range fun idx : Fin (k + k) => fun r : Fin (m + 2) => pderivFracN r (h_all idx)))
  omega

/-- Transfer of the tower Jacobian bound through an algebra map `φ : FracN (m + 2) B →ₐ[B] Ω`
into any intermediate field `L_W` containing every `φ F_s` and `φ G_s`. -/
theorem tower_trdeg_of_lift {Ω : Type} [CharZero B] [Field Ω] [Algebra B Ω]
    (φ : FracN (m + 2) B →ₐ[B] Ω) {i_B : B} (hi_sq : i_B ^ 2 = -1) (N : ℤ) (hN : N ≠ 0)
    {k : ℕ} (hk : k < m + 3) (q : Fin k → Fin (m + 3) → ℚ) (hq : LinearIndependent ℚ q)
    (mm : ℕ) (hm : 0 < mm) (a : Fin k → Fin (m + 3) → ℤ)
    (ha : ∀ s j, (a s j : ℚ) = (mm : ℚ) * q s j)
    (L_W : IntermediateField B Ω)
    (hφ_F : ∀ s : Fin k, φ (towerF (m := m) i_B a s) ∈ L_W)
    (hφ_G : ∀ s : Fin k, φ (towerG (B := B) (m := m) N a s) ∈ L_W) :
    (k : Cardinal) ≤ Algebra.trdeg B ↥L_W := by
  let h_all : Fin (k + k) → FracN (m + 2) B :=
    Fin.append (towerF (m := m) i_B a) (towerG (B := B) (m := m) N a)
  have hjac_k := tower_jacobian_rank_ge hi_sq N hN hk q hq mm hm a ha
  let Kh_frac : IntermediateField B (FracN (m + 2) B) := IntermediateField.adjoin B (Set.range h_all)
  have htr_frac : (k : Cardinal) ≤ Algebra.trdeg B ↥Kh_frac :=
    (Nat.cast_le.mpr hjac_k).trans (jacobianN_rank_le_trdeg h_all)
  have hmap_le : Kh_frac.map φ ≤ L_W := by
    rintro _ ⟨x, hx, rfl⟩
    have hsub : Kh_frac ≤ L_W.comap φ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨idx, rfl⟩
      change φ (h_all idx) ∈ L_W
      refine Fin.addCases ?_ ?_ idx
      · intro s
        rw [show h_all (Fin.castAdd k s) = towerF (m := m) i_B a s from Fin.append_left _ _ s]
        exact hφ_F s
      · intro s
        rw [show h_all (Fin.natAdd k s) = towerG (B := B) (m := m) N a s from
          Fin.append_right _ _ s]
        exact hφ_G s
    exact hsub hx
  let ψ : ↥Kh_frac →ₐ[B] ↥L_W :=
    (IntermediateField.inclusion hmap_le).comp (Kh_frac.equivMap φ).toAlgHom
  have hψ_inj : Function.Injective ψ :=
    (IntermediateField.inclusion_injective hmap_le).comp (Kh_frac.equivMap φ).injective
  exact htr_frac.trans (trdeg_le_of_injective ψ hψ_inj)

end TowerJacobianRank

end S3_TowerJacobianRank

section S4_TowerSeed

open PiTower.ExponentialFieldBarrier
open scoped Cardinal

/-! ## The height-`(m + 2)` partial exponential configuration inside `ℂ` -/

section TowerConfig

theorem countable_algCl_bot : Countable ↥(algCl (⊥ : IntermediateField ℚ ℂ)) := by
  have : Countable ↥(⊥ : IntermediateField ℚ ℂ) := by
    have hsurj : Function.Surjective
        (fun q : ℚ => (algebraMap ℚ ↥(⊥ : IntermediateField ℚ ℂ) q)) := by
      rintro ⟨x, hx⟩
      rw [IntermediateField.mem_bot] at hx
      rcases hx with ⟨q, rfl⟩
      exact ⟨q, rfl⟩
    exact hsurj.countable
  exact countable_algCl ⊥

theorem isAlgebraic_rat_of_mem_algCl_bot {z : ℂ} (hz : z ∈ algCl (⊥ : IntermediateField ℚ ℂ)) :
    IsAlgebraic ℚ z := by
  rw [mem_algCl_iff] at hz
  rcases hz with ⟨p, hp, hpeval⟩
  let e : ↥(⊥ : IntermediateField ℚ ℂ) ≃+* ℚ := (IntermediateField.botEquiv ℚ ℂ).toRingEquiv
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

instance isAlgebraic_algCl_bot : Algebra.IsAlgebraic ℚ ↥(algCl (⊥ : IntermediateField ℚ ℂ)) := by
  constructor
  intro x
  rcases isAlgebraic_rat_of_mem_algCl_bot x.2 with ⟨p, hp, hpeval⟩
  refine ⟨p, hp, Subtype.ext ?_⟩
  have hcomp : ((Polynomial.aeval x p : ↥(algCl ⊥)) : ℂ) = Polynomial.aeval (x : ℂ) p := by
    rw [Polynomial.aeval_def, Polynomial.aeval_def]
    exact (Polynomial.hom_eval₂ p (algebraMap ℚ ↥(algCl ⊥)) (algCl ⊥).val.toRingHom x)
  rw [hcomp, hpeval]
  rfl

theorem I_mem_algCl_bot : Complex.I ∈ algCl (⊥ : IntermediateField ℚ ℂ) :=
  algCl_relAlgClosed ⊥ _ ⟨Polynomial.X ^ 2 + 1, by
    intro h0
    have hc := congrArg (fun p : Polynomial ↥(algCl (⊥ : IntermediateField ℚ ℂ)) => p.eval 0) h0
    simp at hc, by simp⟩

/-- `ℂ` contains `n` complex numbers algebraically independent over `ℚ̄`, for every `n`. -/
theorem exists_algebraicIndependent_algCl_bot (n : ℕ) :
    ∃ g : Fin n → ℂ, AlgebraicIndependent ↥(algCl (⊥ : IntermediateField ℚ ℂ)) g := by
  induction n with
  | zero => exact ⟨Fin.elim0, algebraicIndependent_empty_type⟩
  | succ n ih =>
    obtain ⟨g, hg⟩ := ih
    let B₀ : IntermediateField ℚ ℂ := algCl ⊥
    have hB₀_count : Countable ↥B₀ := countable_algCl_bot
    let F : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ((B₀ : Set ℂ) ∪ Set.range g)
    have : Countable ↥F :=
      countable_adjoin_rat ((Set.countable_coe_iff.mp hB₀_count).union (Set.countable_range g))
    obtain ⟨t, ht⟩ := exists_transcendental_over_countable F
    refine ⟨Fin.snoc g t, algebraicIndependent_snoc_of_not_isAlgebraic hg ?_⟩
    intro halg
    apply ht
    let L : IntermediateField ↥B₀ ℂ := IntermediateField.adjoin ↥B₀ (Set.range g)
    have hle : L.restrictScalars ℚ ≤ F := by
      rw [IntermediateField.restrictScalars_adjoin, IntermediateField.adjoin_le_iff]
      rintro x (hx | ⟨i, rfl⟩)
      · exact IntermediateField.subset_adjoin ℚ _ (Or.inl hx)
      · exact IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨i, rfl⟩)
    rcases halg with ⟨p, hp_ne, hp_eval⟩
    let ι : ↥L →+* ↥F :=
      { toFun := fun x => ⟨x.1, hle x.2⟩
        map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
    refine ⟨p.map ι, Polynomial.map_ne_zero hp_ne, ?_⟩
    have hcomp : (algebraMap ↥F ℂ).comp ι = algebraMap ↥L ℂ := rfl
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
    exact hp_eval

theorem towerXn_mem {n : ℕ} {F : IntermediateField ℚ ℂ} {X : Fin n → ℂ} (hX : ∀ r, X r ∈ F)
    (t : ℕ) : towerXn X t ∈ F := by
  unfold towerXn
  split_ifs
  · exact hX _
  · exact F.zero_mem

theorem towerY_mem {m : ℕ} {F : IntermediateField ℚ ℂ} {i : ℂ} (hi : i ∈ F)
    {X : Fin (m + 2) → ℂ} (hX : ∀ r, X r ∈ F) (j : Fin (m + 3)) : towerY i X j ∈ F := by
  unfold towerY
  split_ifs
  · exact F.mul_mem hi (towerXn_mem hX 1)
  · exact towerXn_mem hX 0
  · exact F.mul_mem (towerXn_mem hX _) (towerXn_mem hX 0)

theorem towerEv_mem {m : ℕ} {F : IntermediateField ℚ ℂ} (N : ℤ)
    {X : Fin (m + 2) → ℂ} (hX : ∀ r, X r ∈ F) (j : Fin (m + 3)) :
    towerEv (N : ℂ) X j ∈ F := by
  unfold towerEv
  split_ifs
  · exact F.neg_mem F.one_mem
  · exact F.intCast_mem N
  · exact towerXn_mem hX _

theorem towerEv_ne_zero_C {m : ℕ} {N : ℤ} (hN : N ≠ 0) {X : Fin (m + 2) → ℂ}
    (hX : ∀ r, X r ≠ 0) (j : Fin (m + 3)) : towerEv (N : ℂ) X j ≠ 0 := by
  unfold towerEv
  split_ifs with h0 h1
  · exact neg_ne_zero.mpr one_ne_zero
  · exact Int.cast_ne_zero.mpr hN
  · rw [towerXn_of_lt _ (by omega)]
    exact hX _

/-- Indicator point `x_r = [r ∈ {a, b}]`. -/
def towerPt {B : Type*} [Zero B] [One B] (n a b : ℕ) : Fin n → B :=
  fun r => if r.val = a ∨ r.val = b then 1 else 0

theorem towerXn_towerPt {B : Type*} [Zero B] [One B] (n a b t : ℕ) :
    towerXn (towerPt (B := B) n a b) t = if t < n ∧ (t = a ∨ t = b) then 1 else 0 := by
  unfold towerXn towerPt
  by_cases ht : t < n <;> simp [ht]

/-- The spanning points `towerY i X` are `ℚ`-independent when `X` is algebraically independent
over `ℚ̄` and `i ≠ 0` is algebraic. -/
theorem linearIndependent_towerY {m : ℕ} {gen : Fin (m + 2) → ℂ}
    (hgen : AlgebraicIndependent ↥(algCl (⊥ : IntermediateField ℚ ℂ)) gen) :
    LinearIndependent ℚ (towerY Complex.I gen) := by
  classical
  let B₀ : IntermediateField ℚ ℂ := algCl ⊥
  let iB : ↥B₀ := ⟨Complex.I, I_mem_algCl_bot⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let P : MvPolynomial (Fin (m + 2)) ↥B₀ :=
    ∑ j, MvPolynomial.C ((c j : ↥B₀)) * towerY (MvPolynomial.C iB) MvPolynomial.X j
  have hP_eval : MvPolynomial.aeval gen P = 0 := by
    have h1 : MvPolynomial.aeval gen P = ∑ j, (c j : ℂ) * towerY Complex.I gen j := by
      simp only [P, map_sum, map_mul, MvPolynomial.aeval_C]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [towerY_map]
      simp [iB]
    rw [h1, ← hc]
    simp [Rat.smul_def]
  have hP0 : P = 0 := (algebraicIndependent_iff.mp hgen) P hP_eval
  have hev : ∀ x : Fin (m + 2) → ↥B₀,
      ∑ j, (c j : ↥B₀) * towerY iB x j = 0 := by
    intro x
    have h := congrArg (MvPolynomial.eval x) hP0
    simp only [P, map_sum, map_mul, MvPolynomial.eval_C, map_zero] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [towerY_map]
    simp
  have hiB : iB ≠ 0 := by
    intro h; have := congrArg Subtype.val h; simp [iB] at this
  have hc_cast : ∀ j, (c j : ↥B₀) = 0 → c j = 0 := fun j h => by exact_mod_cast h
  -- `x = e₀`: only `y₁` survives.
  have hc1 : c 1 = 0 := by
    have h := hev (towerPt (m + 2) 0 0)
    rw [Finset.sum_eq_single (1 : Fin (m + 3))] at h
    · apply hc_cast
      simpa [towerY, towerXn_towerPt] using h
    · intro j _ hj
      obtain ⟨jv, hjv⟩ := j
      have hj1 : jv ≠ 1 := fun h' => hj (Fin.ext h')
      clear hj
      simp only [towerY, towerXn_towerPt]
      split_ifs <;> simp_all; omega
    · simp
  -- `x = e₁`: only `y₀` survives.
  have hc0 : c 0 = 0 := by
    have h := hev (towerPt (m + 2) 1 1)
    rw [Finset.sum_eq_single (0 : Fin (m + 3))] at h
    · apply hc_cast
      have : (c 0 : ↥B₀) * iB = 0 := by simpa [towerY, towerXn_towerPt] using h
      exact (mul_eq_zero.mp this).resolve_right hiB
    · intro j _ hj
      obtain ⟨jv, hjv⟩ := j
      have hj0 : jv ≠ 0 := fun h' => hj (Fin.ext h')
      clear hj
      simp only [towerY, towerXn_towerPt]
      split_ifs <;> simp_all
    · simp
  -- `x = e₀ + e_r`: only `y_{r+1}` survives once `c₀ = c₁ = 0`.
  have hcr : ∀ (r : ℕ) (hr : r + 2 < m + 3), c ⟨r + 2, hr⟩ = 0 := by
    intro r hr
    have h := hev (towerPt (m + 2) 0 (r + 1))
    rw [Finset.sum_eq_single (⟨r + 2, hr⟩ : Fin (m + 3))] at h
    · apply hc_cast
      simpa [towerY, towerXn_towerPt, show r + 1 < m + 2 by omega] using h
    · intro j _ hj
      obtain ⟨jv, hjv⟩ := j
      have hjr : jv ≠ r + 2 := fun h' => hj (Fin.ext h')
      clear hj
      by_cases hj0 : jv = 0
      · subst hj0
        rw [show (⟨0, hjv⟩ : Fin (m + 3)) = 0 from rfl, hc0]; simp
      by_cases hj1 : jv = 1
      · subst hj1
        rw [show (⟨1, hjv⟩ : Fin (m + 3)) = 1 from rfl, hc1]; simp
      simp only [towerY, towerXn_towerPt, hj0, hj1, ite_false]
      split_ifs <;> simp_all; omega
    · simp
  intro j
  rcases j with ⟨j, hj⟩
  match j, hj with
  | 0, _ => exact hc0
  | 1, _ => exact hc1
  | r + 2, hr => exact hcr r hr

/-- **The height-`(m + 2)` seed.** A countable relatively algebraically closed partial
exponential subfield `P₀` of `ℂ` with `P₀.D = span_ℚ (towerY i gen)` (dimension `m + 3`) and
`E (towerY i gen j) = towerEv N gen j`, for `gen` algebraically independent over `ℚ̄`. -/
theorem exists_tower_seed (m : ℕ) (N : ℤ) (hN : N ≠ 0) :
    ∃ (gen : Fin (m + 2) → ℂ) (P₀ : PartialExpSubfield)
      (hy : ∀ j, towerY Complex.I gen j ∈ P₀.D),
      AlgebraicIndependent ↥(algCl (⊥ : IntermediateField ℚ ℂ)) gen ∧
      P₀.F = algCl (IntermediateField.adjoin ℚ (Set.range gen)) ∧
      LinearIndependent ℚ (towerY Complex.I gen) ∧
      P₀.D = Submodule.span ℚ (Set.range (towerY Complex.I gen)) ∧
      ∀ j, ((P₀.E ⟨_, hy j⟩ : ℂˣ) : ℂ) = towerEv (N : ℂ) gen j := by
  classical
  obtain ⟨gen, hgen⟩ := exists_algebraicIndependent_algCl_bot (m + 2)
  let Ω_sub : IntermediateField ℚ ℂ := algCl (IntermediateField.adjoin ℚ (Set.range gen))
  have hΩ_count : Countable ↥Ω_sub := by
    have : Countable ↥(IntermediateField.adjoin ℚ (Set.range gen)) :=
      countable_adjoin_rat (Set.countable_range gen)
    exact countable_algCl _
  have hΩ_algCl : ∀ z : ℂ, IsAlgebraic ↥Ω_sub z → z ∈ Ω_sub := algCl_relAlgClosed _
  have hgen_mem : ∀ r, gen r ∈ Ω_sub := fun r =>
    le_algCl _ (IntermediateField.subset_adjoin ℚ _ ⟨r, rfl⟩)
  have hgen_ne : ∀ r, gen r ≠ 0 := by
    intro r h0
    exact hgen.transcendental r (by rw [h0]; exact isAlgebraic_zero)
  have hI_mem : Complex.I ∈ Ω_sub := by
    apply hΩ_algCl
    refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
    · intro h0; have := congrArg (fun p : Polynomial ↥Ω_sub => p.eval 0) h0; simp at this
    · simp
  let y_C : Fin (m + 3) → ℂ := towerY Complex.I gen
  have hy_mem : ∀ j, y_C j ∈ Ω_sub := towerY_mem hI_mem hgen_mem
  have hy_ind : LinearIndependent ℚ y_C := linearIndependent_towerY hgen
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
  let bD₀ : Module.Basis (Fin (m + 3)) ℚ D₀ := Module.Basis.span hy_ind
  let U : Fin (m + 3) → ℚ → ℂˣ := fun j t =>
    if j.val = 0 then qRootUnit t else qPowUnit (towerEv (N : ℂ) gen j) t
  have hU_zero : ∀ j, U j 0 = 1 := by
    intro j
    apply Units.ext
    simp only [U]
    split_ifs <;> simp [qRootUnit, qPowUnit, qRoot_zero, qPow_zero]
  have hU_add : ∀ j t₁ t₂, U j (t₁ + t₂) = U j t₁ * U j t₂ := by
    intro j t₁ t₂
    apply Units.ext
    simp only [U]
    split_ifs <;> simp [qRootUnit, qPowUnit, qRoot_add, qPow_add]
  have hU_one : ∀ j, ((U j 1 : ℂˣ) : ℂ) = towerEv (N : ℂ) gen j := by
    intro j
    simp only [U]
    split_ifs with h0
    · simp [qRootUnit, qRoot_one, towerEv, h0]
    · simp [qPowUnit, qPow_one (towerEv_ne_zero_C hN hgen_ne j)]
  have hU_mem : ∀ j t, ((U j t : ℂˣ) : ℂ) ∈ Ω_sub := by
    intro j t
    simp only [U]
    split_ifs
    · exact qRoot_mem_of_relAlgClosed hΩ_algCl t
    · exact qPow_mem_of_relAlgClosed hΩ_algCl (towerEv_mem N hgen_mem j)
        (towerEv_ne_zero_C hN hgen_ne j) t
  let E₀ : D₀ → ℂˣ := fun d => ∏ j, U j (bD₀.repr d j)
  have hE₀_zero : E₀ 0 = 1 := by
    simp [E₀, hU_zero]
  have hE₀_add : ∀ a b : D₀, E₀ (a + b) = E₀ a * E₀ b := by
    intro a b
    simp only [E₀, map_add, Finsupp.add_apply, hU_add]
    exact Finset.prod_mul_distrib
  have hE₀_mem : ∀ d : D₀, ((E₀ d : ℂˣ) : ℂ) ∈ Ω_sub := by
    intro d
    simp only [E₀, Units.coe_prod]
    exact prod_mem fun j _ => hU_mem j _
  have hE₀_single : ∀ (j : Fin (m + 3)) (t : ℚ), E₀ (t • bD₀ j) = U j t := by
    intro j t
    simp only [E₀, map_smul, bD₀.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    rw [Finset.prod_eq_single j]
    · simp
    · intro i _ hij
      simp [Ne.symm hij, hU_zero]
    · simp
  have hE₀_roots : ∀ ζ : ℂˣ, IsOfFinOrder ζ → ∃ d : D₀, E₀ d = ζ := by
    intro ζ hζ
    rcases exists_qRootUnit_of_isOfFinOrder hζ with ⟨q0, hq0⟩
    refine ⟨q0 • bD₀ 0, ?_⟩
    rw [hE₀_single, ← hq0]
    simp [U]
  let P₀ : PartialExpSubfield :=
    { F := Ω_sub
      hF_count := hΩ_count
      hF_algCl := hΩ_algCl
      D := D₀
      hD_le := hD₀_le
      E := E₀
      hE_zero := hE₀_zero
      hE_add := hE₀_add
      hE_mem := hE₀_mem
      hE_roots := hE₀_roots }
  have hy : ∀ j, towerY Complex.I gen j ∈ P₀.D := fun j => Submodule.subset_span ⟨j, rfl⟩
  refine ⟨gen, P₀, hy, hgen, rfl, hy_ind, rfl, ?_⟩
  intro j
  have hbj : (⟨towerY Complex.I gen j, hy j⟩ : D₀) = (1 : ℚ) • bD₀ j := by
    rw [one_smul]
    exact (Module.Basis.span_apply hy_ind j).symm
  change ((E₀ ⟨towerY Complex.I gen j, hy j⟩ : ℂˣ) : ℂ) = _
  rw [hbj, hE₀_single, hU_one]

end TowerConfig

end S4_TowerSeed

section S5_TowerPredimProper

open PiTower.ExponentialFieldBarrier
open scoped Cardinal

section TowerPredim

theorem PartialExpSubfield.map_sum' (P : PartialExpSubfield) {ι : Type*} (S : Finset ι)
    (f : ι → P.D) : P.E (∑ j ∈ S, f j) = ∏ j ∈ S, P.E (f j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [P.hE_zero]
  | insert j S hj ih => rw [Finset.sum_insert hj, P.hE_add, Finset.prod_insert hj, ih]

/-- **Proper-subspace predimension on the height-`(m + 2)` seed.** Every proper `ℚ`-subspace
`W < P₀.D` satisfies `dim_ℚ W ≤ trdeg_ℚ ℚ(W ∪ E W)`. -/
theorem tower_predim_proper (m : ℕ) (N : ℤ) (hN : N ≠ 0) (gen : Fin (m + 2) → ℂ)
    (P₀ : PartialExpSubfield) (hy : ∀ j, towerY Complex.I gen j ∈ P₀.D)
    (hgen : AlgebraicIndependent ↥(algCl (⊥ : IntermediateField ℚ ℂ)) gen)
    (hy_ind : LinearIndependent ℚ (towerY Complex.I gen))
    (hD : P₀.D = Submodule.span ℚ (Set.range (towerY Complex.I gen)))
    (hE : ∀ j, ((P₀.E ⟨_, hy j⟩ : ℂˣ) : ℂ) = towerEv (N : ℂ) gen j) :
    ∀ (W : Submodule ℚ ℂ) (hW : W ≤ P₀.D), W ≠ P₀.D →
      (Module.finrank ℚ W : Cardinal) ≤
        Algebra.trdeg ℚ ↥(IntermediateField.adjoin ℚ (expGraphSetC P₀ W hW)) := by
  classical
  intro W hW hne
  let B₀ : IntermediateField ℚ ℂ := algCl ⊥
  rw [← trdeg_adjoin_of_isAlgebraic_base B₀]
  let bD : Module.Basis (Fin (m + 3)) ℚ P₀.D :=
    (Module.Basis.span hy_ind).map (LinearEquiv.ofEq _ _ hD.symm)
  have hbD : ∀ j, (bD j : ℂ) = towerY Complex.I gen j := by
    intro j
    simp [bD, Module.Basis.span_apply]
  have hbD' : ∀ j, bD j = ⟨_, hy j⟩ := fun j => Subtype.ext (hbD j)
  have hD_fin : Module.finrank ℚ P₀.D = m + 3 := by
    rw [Module.finrank_eq_card_basis bD, Fintype.card_fin]
  have : FiniteDimensional ℚ P₀.D := Module.Finite.of_basis bD
  have : FiniteDimensional ℚ W := Submodule.finiteDimensional_of_le hW
  have hk : Module.finrank ℚ W < m + 3 :=
    hD_fin ▸ Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hW hne)
  let k : ℕ := Module.finrank ℚ W
  let vB : Module.Basis (Fin k) ℚ W := Module.finBasis ℚ W
  let incl : W →ₗ[ℚ] P₀.D := Submodule.inclusion hW
  let f : W →ₗ[ℚ] (Fin (m + 3) → ℚ) :=
    (Finsupp.linearEquivFunOnFinite ℚ ℚ (Fin (m + 3))).toLinearMap ∘ₗ
      bD.repr.toLinearMap ∘ₗ incl
  have hf_inj : Function.Injective f := by
    intro x y hxy
    apply Submodule.inclusion_injective hW
    apply bD.repr.injective
    exact (Finsupp.linearEquivFunOnFinite ℚ ℚ (Fin (m + 3))).injective hxy
  let q : Fin k → Fin (m + 3) → ℚ := fun s => f (vB s)
  have hq_ind : LinearIndependent ℚ q :=
    vB.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr hf_inj)
  have hq_apply : ∀ s j, q s j = bD.repr (incl (vB s)) j := fun _ _ => rfl
  let mm : ℕ := ∏ s : Fin k, ∏ j : Fin (m + 3), (q s j).den
  have hm_pos : 0 < mm :=
    Finset.prod_pos fun s _ => Finset.prod_pos fun j _ => (q s j).pos
  have hex_a : ∀ s j, ∃ z : ℤ, (z : ℚ) = (mm : ℚ) * q s j := by
    intro s j
    have hdvd : (q s j).den ∣ mm :=
      dvd_trans (Finset.dvd_prod_of_mem (fun j' => (q s j').den) (Finset.mem_univ j))
        (Finset.dvd_prod_of_mem (fun s' => ∏ j' : Fin (m + 3), (q s' j').den) (Finset.mem_univ s))
    rcases hdvd with ⟨c, hc⟩
    refine ⟨(c : ℤ) * (q s j).num, ?_⟩
    rw [hc]
    have hqj := Rat.mul_den_eq_num (q s j)
    push_cast
    linear_combination (c : ℚ) * hqj.symm
  choose a ha using hex_a
  let i_B : ↥B₀ := ⟨Complex.I, I_mem_algCl_bot⟩
  have hi_sq : i_B ^ 2 = -1 := by
    apply Subtype.ext
    change Complex.I ^ 2 = -1
    exact Complex.I_sq
  let φ : FracN (m + 2) ↥B₀ →ₐ[↥B₀] ℂ :=
    IsFractionRing.liftAlgHom (algebraicIndependent_iff_injective_aeval.mp hgen)
  have hφ_X : ∀ r, φ (towerXF (↥B₀) m r) = gen r := by
    intro r
    dsimp only [φ, towerXF]
    rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    exact MvPolynomial.aeval_X gen r
  have hφ_X' : (fun r => φ (towerXF (↥B₀) m r)) = gen := funext hφ_X
  have hφ_i : φ (algebraMap (↥B₀) (FracN (m + 2) ↥B₀) i_B) = Complex.I := by
    rw [AlgHom.commutes]
    rfl
  let L_W : IntermediateField ↥B₀ ℂ := IntermediateField.adjoin ↥B₀ (expGraphSetC P₀ W hW)
  have hv_repr : ∀ s, incl (vB s) = ∑ j, q s j • bD j := fun s => (bD.sum_repr _).symm
  have hv_sum : ∀ s, ((vB s : W) : ℂ) = ∑ j, (q s j : ℂ) * towerY Complex.I gen j := by
    intro s
    have h1 := congrArg (fun x : P₀.D => (x : ℂ)) (hv_repr s)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h1
    change ((vB s : W) : ℂ) = _ at h1
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Rat.smul_def, hbD j]
  refine tower_trdeg_of_lift φ hi_sq N hN hk q hq_ind mm hm_pos a ha L_W ?_ ?_
  · intro s
    have hEq : φ (towerF i_B a s) = (mm : ℂ) * ((vB s : W) : ℂ) := by
      simp only [towerF, map_sum, map_mul, map_intCast]
      simp only [towerY_map, hφ_i, hφ_X']
      rw [hv_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have haC : (a s j : ℂ) = (mm : ℂ) * (q s j : ℂ) := by exact_mod_cast ha s j
      rw [haC]
      ring
    rw [hEq]
    exact L_W.mul_mem (L_W.natCast_mem mm)
      (IntermediateField.subset_adjoin ↥B₀ _ (Or.inl (vB s).2))
  · intro s
    have hEv : ∀ j, ((P₀.E (bD j) : ℂˣ) : ℂ) = towerEv (N : ℂ) gen j := by
      intro j; rw [hbD']; exact hE j
    have hmd : mm • incl (vB s) = ∑ j, a s j • bD j := by
      rw [hv_repr, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Int.cast_smul_eq_zsmul ℚ (a s j), ha s j, ← Nat.cast_smul_eq_nsmul ℚ mm, smul_smul]
    have hunit : P₀.E (incl (vB s)) ^ mm = ∏ j, P₀.E (bD j) ^ (a s j) := by
      rw [← P₀.map_nsmul, hmd, PartialExpSubfield.map_sum']
      exact Finset.prod_congr rfl fun j _ => P₀.map_zsmul (bD j) (a s j)
    have hEq : φ (towerG N a s) = ((P₀.E (incl (vB s)) : ℂˣ) : ℂ) ^ mm := by
      simp only [towerG, map_prod, map_zpow₀, towerEv_map, map_intCast, hφ_X']
      have h1 := congrArg (fun u : ℂˣ => (u : ℂ)) hunit
      simp only [Units.val_pow_eq_pow_val, Units.coe_prod, Units.val_zpow_eq_zpow_val, hEv] at h1
      exact h1.symm
    rw [hEq]
    exact L_W.pow_mem (IntermediateField.subset_adjoin ↥B₀ _ (Or.inr ⟨vB s, rfl⟩)) mm

end TowerPredim

end S5_TowerPredimProper

section S6_ElaClosure

open PiTower.ExponentialFieldBarrier
open scoped Cardinal

section ElaPredim

/-- **Predimension off `D₀` in the free ELA-closure of any seed.** If every proper subspace
`W < P₀.D` has `dim_ℚ W ≤ trdeg_ℚ ℚ(W ∪ E W)`, then in `K = elaField P₀` every
finite-dimensional `V` with `¬ D₀ ≤ V` satisfies `δ_{ℚ̄}(V) ≥ 0`. -/
theorem ela_predim_avoiding (P₀ : PartialExpSubfield)
    (hprop : ∀ (W : Submodule ℚ ℂ) (hW : W ≤ P₀.D), W ≠ P₀.D →
      (Module.finrank ℚ W : Cardinal) ≤
        Algebra.trdeg ℚ ↥(IntermediateField.adjoin ℚ (expGraphSetC P₀ W hW)))
    (V : Submodule ℚ ↥(elaField P₀)) (hV_fd : FiniteDimensional ℚ V)
    (hnot_D₀ : ¬ P₀.D.comap (Submodule.subtype (elaField P₀).toSubmodule) ≤ V) :
    ZilberPredimNonnegOverQBar (D := ⊤) (fun x => elaExp P₀ x.1) V le_top := by
  classical
  let K_sub := elaField P₀
  let K := ↥K_sub
  have hF_le_K : P₀.F ≤ K_sub := elaChain_F_le_elaField P₀ 0
  unfold ZilberPredimNonnegOverQBar
  rw [trdeg_adjoin_algCl_eq]
  rw [← Module.finrank_eq_rank ℚ V]
  let emb : K →ₗ[ℚ] ℂ := Submodule.subtype K_sub.toSubmodule
  have hemb_inj : Function.Injective emb := Subtype.val_injective
  let V_C : Submodule ℚ ℂ := V.map emb
  have hVC_eq : V_C = LinearMap.range (emb.domRestrict V) :=
    (LinearMap.range_domRestrict V emb).symm
  have hV_fin_eq : Module.finrank ℚ V_C = Module.finrank ℚ V := by
    rw [hVC_eq]
    exact (LinearEquiv.ofInjective (emb.domRestrict V)
      (fun a b h => Subtype.ext (hemb_inj h))).finrank_eq.symm
  have hV_C_fd : FiniteDimensional ℚ V_C := by
    rw [hVC_eq]
    exact (LinearEquiv.ofInjective (emb.domRestrict V)
      (fun a b h => Subtype.ext (hemb_inj h))).finiteDimensional
  -- Push a finite basis of `V_C` into a single stage `M` of `elaChain P₀`.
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
  -- Step A: relative predimension along `elaChain P₀` up to stage `M`.
  have hS3 := S3_relative_predim_chain (elaChain P₀) (elaChain_isFreeStep P₀) M V_C hV_C_fd hVM
  -- Step B: `W_C := V_C ⊓ P₀.D` is a proper subspace of `P₀.D`.
  let W_C : Submodule ℚ ℂ := V_C ⊓ P₀.D
  have hW_ne : W_C ≠ P₀.D := by
    intro hEq
    apply hnot_D₀
    intro u huD₀
    have huW : (u : ℂ) ∈ W_C := by rw [hEq]; exact huD₀
    rcases huW.1 with ⟨v, hvV, hvu⟩
    have hv_eq : v = u := Subtype.ext hvu
    exact hv_eq ▸ hvV
  have hW_C_fd : FiniteDimensional ℚ W_C := Submodule.finiteDimensional_of_le inf_le_left
  -- Step C: the proper-subspace hypothesis.
  let L₀_C : IntermediateField ℚ ℂ :=
    IntermediateField.adjoin ℚ (expGraphSetC P₀ W_C inf_le_right)
  have hW_C_le_trL0 : (Module.finrank ℚ W_C : Cardinal) ≤ Algebra.trdeg ℚ ↥L₀_C :=
    hprop W_C inf_le_right hW_ne
  -- Step E: `trdeg_add_base_le` in `ℂ` with `L₀_C ≤ P₀.F` and `L₀_C ≤ L_V_C`.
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
  -- Step F: transport `trdeg ℚ (adjoin ℚ S_V_C)` from `ℂ` back into `K`.
  let L_V_C : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ S_V_C
  let L_V_K : IntermediateField ℚ K :=
    IntermediateField.adjoin ℚ (expGraphSet (D := ⊤) (fun x => elaExp P₀ x.1) V le_top)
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
      ((L_V_K.equivMap K_sub.val).symm.injective.comp (IntermediateField.inclusion_injective hsub))
  calc (Module.finrank ℚ V : Cardinal)
      = (Module.finrank ℚ V_C : Cardinal) := by rw [hV_fin_eq]
    _ ≤ Algebra.trdeg ↥(elaChain P₀ 0).F (IntermediateField.adjoin ↥(elaChain P₀ 0).F S_V_C) +
          (Module.finrank ℚ W_C : Cardinal) := hS3
    _ ≤ Algebra.trdeg ↥(elaChain P₀ 0).F (IntermediateField.adjoin ↥(elaChain P₀ 0).F S_V_C) +
          Algebra.trdeg ℚ ↥L₀_C := by gcongr
    _ = Algebra.trdeg ℚ ↥L₀_C +
          Algebra.trdeg ↥P₀.F (IntermediateField.adjoin ↥P₀.F S_V_C) := add_comm _ _
    _ ≤ Algebra.trdeg ℚ ↥L_V_C := hadd_base
    _ ≤ Algebra.trdeg ℚ ↥L_V_K := htr_LV

end ElaPredim

end S6_ElaClosure

section S7_BarrierCore

open PiTower.ExponentialFieldBarrier
open PiTower.FrozenRound4 PiTower.BarrierModelsSatisfyAil PiTower.AsymmetricGelfondAndBarrierLw
  PiTower.BarrierSchanuelDefectAndEulerGs
open scoped Cardinal

section HeightUniformBarrier

/-- **Core height-`(m + 2)` barrier model.** A countable algebraically closed char-0
exponential field `(K, E)` with generators `g : Fin (m + 2) → K` algebraically independent over
`ℚ`, `E (towerY i_K g j) = towerEv N g j` on the `m + 3` independent points `towerY i_K g`, and
`δ_{ℚ̄}(V) ≥ 0` for every finite-dimensional `V` not containing `D₀ = span_ℚ (towerY i_K g)`. -/
theorem tower_barrier_core (m : ℕ) (N : ℤ) (hN : N ≠ 0) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (i_K : K) (g : Fin (m + 2) → K) (D₀ : Submodule ℚ K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
      i_K ^ 2 = -1 ∧ AlgebraicIndependent ℚ g ∧
      (∀ j, ((E (towerY i_K g j) : Kˣ) : K) = towerEv (N : K) g j) ∧
      LinearIndependent ℚ (towerY i_K g) ∧
      D₀ = Submodule.span ℚ (Set.range (towerY i_K g)) ∧
      (∀ V : Submodule ℚ K, FiniteDimensional ℚ V → ¬ D₀ ≤ V →
        PiTower.FrozenRound4.ZilberPredimNonnegOverQBar (D := ⊤) (fun x => E x.1) V le_top) := by
  classical
  obtain ⟨gen, P₀, hy, hgen, hF, hy_ind, hD, hE⟩ := exists_tower_seed m N hN
  let K_sub : IntermediateField ℚ ℂ := elaField P₀
  have hF_le : P₀.F ≤ K_sub := elaChain_F_le_elaField P₀ 0
  have hgenF : ∀ r, gen r ∈ P₀.F := by
    rw [hF]
    exact fun r => le_algCl _ (IntermediateField.subset_adjoin ℚ _ ⟨r, rfl⟩)
  have hIF : Complex.I ∈ P₀.F := by
    apply P₀.hF_algCl
    refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
    · intro h0; have := congrArg (fun p : Polynomial ↥P₀.F => p.eval 0) h0; simp at this
    · simp
  let i_K : ↥K_sub := ⟨Complex.I, hF_le hIF⟩
  let g : Fin (m + 2) → ↥K_sub := fun r => ⟨gen r, hF_le (hgenF r)⟩
  let f : ↥K_sub →ₗ[ℚ] ℂ := Submodule.subtype K_sub.toSubalgebra.toSubmodule
  have hf_inj : Function.Injective f := Subtype.val_injective
  have hval : ∀ j, ((towerY i_K g j : ↥K_sub) : ℂ) = towerY Complex.I gen j := by
    intro j
    exact towerY_map K_sub.val i_K g j
  have hfy : f ∘ towerY i_K g = towerY Complex.I gen := funext hval
  have hDspan : P₀.D = (Submodule.span ℚ (Set.range (towerY i_K g))).map f := by
    rw [hD, Submodule.map_span, ← Set.range_comp, hfy]
  let D₀ : Submodule ℚ ↥K_sub := P₀.D.comap (Submodule.subtype (elaField P₀).toSubmodule)
  refine ⟨↥K_sub, inferInstance, inferInstance, isAlgClosed_elaField P₀, countable_elaField P₀,
    elaExp P₀, i_K, g, D₀, elaExp_zero P₀, elaExp_add P₀, elaExp_surjective P₀, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · apply Subtype.ext
    change Complex.I ^ 2 = -1
    exact Complex.I_sq
  · have hQ : AlgebraicIndependent ℚ gen :=
      hgen.restrictScalars (algebraMap ℚ ↥(algCl (⊥ : IntermediateField ℚ ℂ))).injective
    exact AlgebraicIndependent.of_comp K_sub.val hQ
  · intro j
    apply Subtype.ext
    have hx : ((towerY i_K g j : ↥K_sub) : ℂ) ∈ (elaChain P₀ 0).D := by
      rw [hval]; exact hy j
    change ((elaExpC P₀ (towerY i_K g j) : ℂˣ) : ℂ) = _
    rw [elaExpC_eq_stage P₀ _ 0 hx]
    have h1 : ((elaChain P₀ 0).E ⟨_, hx⟩ : ℂˣ) = P₀.E ⟨_, hy j⟩ := by
      congr 1
      exact Subtype.ext (hval j)
    rw [h1, hE j]
    have h2 := towerEv_map K_sub.val (N : ↥K_sub) g j
    simp only [map_intCast] at h2
    exact h2.symm
  · exact LinearIndependent.of_comp f (hfy ▸ hy_ind)
  · change P₀.D.comap f = _
    rw [hDspan]
    exact Submodule.comap_map_eq_of_injective hf_inj _
  · intro V hV hnot
    exact ela_predim_avoiding P₀ (tower_predim_proper m N hN gen P₀ hy hgen hy_ind hD hE) V hV hnot

end HeightUniformBarrier

end S7_BarrierCore

section S8_BarrierMain

open PiTower.FrozenRound4 PiTower.BarrierModelsSatisfyAil PiTower.AsymmetricGelfondAndBarrierLw
  PiTower.BarrierSchanuelDefectAndEulerGs
open scoped Cardinal

section HeightUniformBarrierMain

/-- **`O2` height-uniform defect-1 Schanuel barrier.** For every height `h ≥ 2` and every
integer `N ≥ 2` there is a countable algebraically closed char-0 exponential field `(K, E)`
with `i_K² = -1`, `E (i_K π_K) = -1`, `π_K` transcendental, and the tower
`w 0 = π_K = E ℓ`, `E (w j · ℓ) = w (j + 1)`, `w (h - 1) = N`, i.e. `^h π_K = N`, such that
`D₀ = span_ℚ {i_K π_K, ℓ, w₀ ℓ, …, w_{h-2} ℓ}` has dimension `h + 1`, defect-1 Schanuel holds
at every tuple size, defect 0 fails, `δ ≥ 0` for every subspace of dimension `≤ h`,
`trdeg_{ℚ̄} ℚ̄(D₀ ∪ E D₀) + 1 = h + 1`, and LW and the full AIL suite hold. -/
theorem height_uniform_barrier_schanuel_defect_one :
    ∀ (h : ℕ) (hh : 2 ≤ h) (N : ℤ), 2 ≤ N →
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (i_K π_K ℓ : K) (w : Fin h → K) (y : Fin (h + 1) → K) (D₀ : Submodule ℚ K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
      i_K ^ 2 = -1 ∧ ((E (i_K * π_K) : Kˣ) : K) = -1 ∧ Transcendental ℚ π_K ∧
      ((E ℓ : Kˣ) : K) = π_K ∧ w ⟨0, by omega⟩ = π_K ∧
      (∀ (j : ℕ) (hj : j + 1 < h), ((E (w ⟨j, by omega⟩ * ℓ) : Kˣ) : K) = w ⟨j + 1, hj⟩) ∧
      w ⟨h - 1, by omega⟩ = (N : K) ∧
      y 0 = i_K * π_K ∧ y 1 = ℓ ∧
      (∀ (j : ℕ) (hj : j + 1 < h), y ⟨j + 2, by omega⟩ = w ⟨j, by omega⟩ * ℓ) ∧
      LinearIndependent ℚ y ∧ D₀ = Submodule.span ℚ (Set.range y) ∧
      Module.finrank ℚ D₀ = h + 1 ∧
      SatisfiesSchanuelDefect K E 1 ∧ SatisfiesSchanuelDefectSubspace K E 1 ∧
      ¬ SatisfiesSchanuelDefect K E 0 ∧ ¬ SatisfiesSchanuelDefectSubspace K E 0 ∧
      SatisfiesSchanuelPredimUpTo K E h ∧
      Algebra.trdeg ↥(algebraicClosure ℚ K)
          (IntermediateField.adjoin ↥(algebraicClosure ℚ K)
            (PiTower.FrozenRound4.expGraphSet (D := ⊤) (fun x => E x.1) D₀ le_top)) + 1 =
        ((h + 1 : ℕ) : Cardinal) ∧
      SatisfiesLWOverQBar K E ∧ SatisfiesLW K E ∧
      SatisfiesAIL K E ∧ SatisfiesHermiteLindemann K E ∧ SatisfiesGelfondSchneider K E ∧
      SatisfiesBaker K E ∧ SatisfiesFourExp K E ∧ SatisfiesFiveExp K E ∧
      SatisfiesSixExp K E := by
  intro h hh N hN
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 2 := ⟨h - 2, by omega⟩
  obtain ⟨K, _, _, _, _, E, i_K, g, D₀, h0, hadd, hsurj, hi, hg_ind, hEv, hy_ind, hD, hpred⟩ :=
    tower_barrier_core m N (by omega)
  let ℓ : K := g 0
  let π_K : K := g 1
  let w : Fin (m + 2) → K := fun j => towerEv (N : K) g ⟨j.val + 1, by omega⟩
  let y : Fin (m + 2 + 1) → K := towerY i_K g
  have hy0 : y 0 = i_K * π_K := by simp [y, towerY, towerXn, π_K]
  have hy1 : y 1 = ℓ := by simp [y, towerY, towerXn, ℓ]
  have hwj : ∀ (j : ℕ) (hj : j + 1 < m + 2), w ⟨j, by omega⟩ = g ⟨j + 1, hj⟩ := by
    intro j hj
    simp [w, towerEv, towerXn, show j ≠ m + 1 by omega, show j ≤ m by omega]
  have hyj : ∀ (j : ℕ) (hj : j + 1 < m + 2), y ⟨j + 2, by omega⟩ = w ⟨j, by omega⟩ * ℓ := by
    intro j hj
    rw [hwj j hj]
    simp [y, towerY, towerXn, ℓ, hj]
  have hEy : ∀ j, ((E (y j) : Kˣ) : K) = towerEv (N : K) g j := hEv
  have hEiπ : ((E (i_K * π_K) : Kˣ) : K) = -1 := by
    rw [← hy0, hEy]; simp [towerEv]
  have hEℓ : ((E ℓ : Kˣ) : K) = π_K := by
    rw [← hy1, hEy]; simp [towerEv, towerXn, π_K]
  have hw0 : w ⟨0, by omega⟩ = π_K := by
    rw [hwj 0 (by omega)]
    rfl
  have hwstep : ∀ (j : ℕ) (hj : j + 1 < m + 2),
      ((E (w ⟨j, by omega⟩ * ℓ) : Kˣ) : K) = w ⟨j + 1, hj⟩ := by
    intro j hj
    rw [← hyj j hj, hEy]
  have hwtop : w ⟨m + 2 - 1, by omega⟩ = (N : K) := by
    simp [w, towerEv]
  have hπ : Transcendental ℚ π_K := hg_ind.transcendental 1
  have hrank : Module.finrank ℚ D₀ = m + 2 + 1 := by
    rw [hD, finrank_span_eq_card hy_ind, Fintype.card_fin]
  have : FiniteDimensional ℚ D₀ := Module.finite_of_finrank_pos (by omega)
  have hD₀ : D₀ ≠ ⊥ := by
    rw [Submodule.ne_bot_iff]
    exact ⟨y 0, hD ▸ Submodule.subset_span ⟨0, rfl⟩, hy_ind.ne_zero 0⟩
  have hS1 : SatisfiesSchanuelDefectSubspace K E 1 :=
    satisfiesSchanuelDefectSubspace_one_of_predim_avoiding E D₀ hD₀ hpred
  have hT1 : SatisfiesSchanuelDefect K E 1 :=
    satisfiesSchanuelDefect_of_satisfiesSchanuelDefectSubspace h0 hadd hS1
  -- Every point of `y ∪ E y` is algebraic over `ℚ(g)`.
  let G : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range g)
  have hgG : ∀ t, towerXn g t ∈ G := by
    intro t
    unfold towerXn
    split_ifs
    · exact IntermediateField.subset_adjoin ℚ _ ⟨_, rfl⟩
    · exact G.zero_mem
  have hialg : IsAlgebraic ℚ i_K := by
    refine IsAlgebraic.of_pow (n := 2) two_pos ?_
    rw [hi]
    exact isAlgebraic_one.neg
  have hialgG : IsAlgebraic ↥G i_K := hialg.tower_top _
  have halg : ∀ x ∈ Set.range y ∪ Set.range (fun j => ((E (y j) : Kˣ) : K)),
      IsAlgebraic ↥G x := by
    rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · change IsAlgebraic ↥G (towerY i_K g j)
      unfold towerY
      split_ifs
      · exact hialgG.mul (isAlgebraic_algebraMap (R := ↥G) (A := K) ⟨_, hgG 1⟩)
      · exact isAlgebraic_algebraMap (R := ↥G) (A := K) ⟨_, hgG 0⟩
      · exact isAlgebraic_algebraMap (R := ↥G) (A := K) ⟨_, G.mul_mem (hgG _) (hgG 0)⟩
    · change IsAlgebraic ↥G ((E (y j) : Kˣ) : K)
      rw [hEy]
      unfold towerEv
      split_ifs
      · exact isAlgebraic_algebraMap (R := ↥G) (A := K) ⟨-1, G.neg_mem G.one_mem⟩
      · exact isAlgebraic_algebraMap (R := ↥G) (A := K) ⟨_, G.intCast_mem N⟩
      · exact isAlgebraic_algebraMap (R := ↥G) (A := K) ⟨_, hgG _⟩
  have hT0 : ¬ SatisfiesSchanuelDefect K E 0 :=
    not_satisfiesSchanuelDefect_of_isAlgebraic E 0 y hy_ind g halg (by omega)
  have hS0 : ¬ SatisfiesSchanuelDefectSubspace K E 0 := fun h' =>
    hT0 (satisfiesSchanuelDefect_of_satisfiesSchanuelDefectSubspace h0 hadd h')
  have htr_le : Algebra.trdeg ↥(algebraicClosure ℚ K)
      (IntermediateField.adjoin ↥(algebraicClosure ℚ K)
        (PiTower.FrozenRound4.expGraphSet (D := ⊤) (fun x => E x.1) D₀ le_top)) ≤ (m + 2 : ℕ) := by
    rw [hD, trdeg_expGraphSet_span_eq E h0 hadd y]
    exact trdeg_tupleSet_le_of_isAlgebraic E y g halg
  have hneg' : ¬ ((Module.finrank ℚ D₀ : ℕ) : Cardinal) ≤
      Algebra.trdeg ↥(algebraicClosure ℚ K)
        (IntermediateField.adjoin ↥(algebraicClosure ℚ K)
          (PiTower.FrozenRound4.expGraphSet (D := ⊤) (fun x => E x.1) D₀ le_top)) := by
    intro hle
    have h2 := hle.trans htr_le
    rw [hrank] at h2
    have : m + 2 + 1 ≤ m + 2 := by exact_mod_cast h2
    omega
  have hexact := cardinal_add_one_eq_of_le_of_not_le (hS1 D₀ inferInstance) hneg'
  rw [hrank] at hexact
  have hUpTo : SatisfiesSchanuelPredimUpTo K E (m + 2) :=
    satisfiesSchanuelPredimUpTo_of_predim_avoiding_subspace E D₀ (by omega) hpred
  have hi0 : i_K ≠ 0 := by
    rintro rfl
    norm_num at hi
  have hanchor : ∃ d₁ ∈ D₀, Transcendental ℚ d₁ :=
    ⟨y 0, hD ▸ Submodule.subset_span ⟨0, rfl⟩,
      by rw [hy0]; exact transcendental_mul_of_isAlgebraic hialg hi0 hπ⟩
  have hLWQ : SatisfiesLWOverQBar K E :=
    satisfiesLWOverQBar_of_predim_avoiding_subspace E h0 hadd D₀ hanchor hpred
  have hAIL : SatisfiesAIL K E := by
    refine satisfiesAIL_of_predim_avoiding_subspace E h0 hadd D₀
      ⟨y 1, hD ▸ Submodule.subset_span ⟨1, rfl⟩, ?_⟩ hpred
    rw [hy1, hEℓ]
    exact hπ
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := fullSuite_of_satisfiesAIL hadd hAIL
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, E, i_K, π_K, ℓ, w, y, D₀,
    h0, hadd, hsurj, hi, hEiπ, hπ, hEℓ, hw0, hwstep, hwtop, hy0, hy1, hyj, hy_ind, hD, hrank,
    hT1, hS1, hT0, hS0, hUpTo, hexact, hLWQ, satisfiesLW_of_satisfiesLWOverQBar hLWQ,
    h1, h2, h3, h4, h5, h6, h7⟩

end HeightUniformBarrierMain

end S8_BarrierMain

section S9_BarrierInstancesAndO3

open PiTower.FrozenRound4 PiTower.BarrierModelsSatisfyAil PiTower.AsymmetricGelfondAndBarrierLw
  PiTower.BarrierSchanuelDefectAndEulerGs
open scoped Cardinal

section HeightInstances

/-- **Height 2 (`^2 π_K = π_K^{π_K} = N`).** -/
theorem height_two_barrier_schanuel_defect_one : ∀ N : ℤ, 2 ≤ N →
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (i_K π_K ℓ : K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
      i_K ^ 2 = -1 ∧ ((E (i_K * π_K) : Kˣ) : K) = -1 ∧ Transcendental ℚ π_K ∧
      ((E ℓ : Kˣ) : K) = π_K ∧ ((E (π_K * ℓ) : Kˣ) : K) = (N : K) ∧
      SatisfiesSchanuelDefect K E 1 ∧ ¬ SatisfiesSchanuelDefect K E 0 ∧
      SatisfiesLW K E ∧ SatisfiesAIL K E ∧ SatisfiesHermiteLindemann K E ∧
      SatisfiesGelfondSchneider K E ∧ SatisfiesBaker K E ∧ SatisfiesSixExp K E := by
  intro N hN
  obtain ⟨K, i1, i2, i3, i4, E, i_K, π_K, ℓ, w, y, D₀, h0, hadd, hsurj, hi, hEiπ, hπ, hEℓ, hw0,
    hwstep, hwtop, -, -, -, -, -, -, hT1, -, hT0, -, -, -, -, hLW, hAIL, hHL, hGS, hB, -, -, h6⟩ :=
    height_uniform_barrier_schanuel_defect_one 2 le_rfl N hN
  have htop : ((E (π_K * ℓ) : Kˣ) : K) = (N : K) := by
    have h1 := hwstep 0 (by omega)
    rw [hw0] at h1
    rw [h1]
    exact hwtop
  exact ⟨K, i1, i2, i3, i4, E, i_K, π_K, ℓ, h0, hadd, hsurj, hi, hEiπ, hπ, hEℓ, htop, hT1, hT0,
    hLW, hAIL, hHL, hGS, hB, h6⟩

/-- **Height 3 (`^3 π_K = π_K^{π_K^{π_K}} = N`).** -/
theorem height_three_barrier_schanuel_defect_one : ∀ N : ℤ, 2 ≤ N →
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (i_K π_K ℓ w₁ : K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
      i_K ^ 2 = -1 ∧ ((E (i_K * π_K) : Kˣ) : K) = -1 ∧ Transcendental ℚ π_K ∧
      ((E ℓ : Kˣ) : K) = π_K ∧ ((E (π_K * ℓ) : Kˣ) : K) = w₁ ∧
      ((E (w₁ * ℓ) : Kˣ) : K) = (N : K) ∧
      SatisfiesSchanuelDefect K E 1 ∧ ¬ SatisfiesSchanuelDefect K E 0 ∧
      SatisfiesLW K E ∧ SatisfiesAIL K E ∧ SatisfiesHermiteLindemann K E ∧
      SatisfiesGelfondSchneider K E ∧ SatisfiesBaker K E ∧ SatisfiesSixExp K E := by
  intro N hN
  obtain ⟨K, i1, i2, i3, i4, E, i_K, π_K, ℓ, w, y, D₀, h0, hadd, hsurj, hi, hEiπ, hπ, hEℓ, hw0,
    hwstep, hwtop, -, -, -, -, -, -, hT1, -, hT0, -, -, -, -, hLW, hAIL, hHL, hGS, hB, -, -, h6⟩ :=
    height_uniform_barrier_schanuel_defect_one 3 (by norm_num) N hN
  have hs0 := hwstep 0 (by omega)
  have hs1 := hwstep 1 (by omega)
  rw [hw0] at hs0
  refine ⟨K, i1, i2, i3, i4, E, i_K, π_K, ℓ, w ⟨1, by omega⟩, h0, hadd, hsurj, hi, hEiπ, hπ, hEℓ,
    hs0, ?_, hT1, hT0, hLW, hAIL, hHL, hGS, hB, h6⟩
  rw [hs1]
  exact hwtop

end HeightInstances

section HeightOneO3

/-- **O3: height 1 admits no Hermite–Lindemann barrier.** If `i_K² = -1`, `E (i_K π_K) = -1`
and `π_K = N` for an integer `N ≠ 0`, then `a = i_K N` is a non-zero algebraic number with
algebraic `E a = -1`, so `(K, E)` violates Hermite–Lindemann. Hence `h ≥ 2` is sharp in
`height_uniform_barrier_schanuel_defect_one`. -/
theorem o3_height_one_barrier_impossible (K : Type) [Field K] [CharZero K] (E : K → Kˣ)
    (i_K π_K : K) (N : ℤ) (hN : N ≠ 0) (hi : i_K ^ 2 = -1)
    (hE : ((E (i_K * π_K) : Kˣ) : K) = -1) (hπ : π_K = (N : K)) :
    ¬ SatisfiesHermiteLindemann K E := by
  intro hHL
  have hi0 : i_K ≠ 0 := by
    rintro rfl
    norm_num at hi
  have hialg : IsAlgebraic ℚ i_K := by
    refine IsAlgebraic.of_pow (n := 2) two_pos ?_
    rw [hi]
    exact isAlgebraic_one.neg
  have ha0 : i_K * π_K ≠ 0 := mul_ne_zero hi0 (by rw [hπ]; exact_mod_cast hN)
  have haalg : IsAlgebraic ℚ (i_K * π_K) := by
    rw [hπ]
    exact hialg.mul (isAlgebraic_intCast N)
  apply hHL (i_K * π_K) ha0 haalg
  rw [hE]
  exact isAlgebraic_one.neg

/-- O3 at height 1, existential form: no `(K, E)` carries `i_K² = -1`, `E (i_K π_K) = -1`,
`^1 π_K = π_K = N` (`N ≥ 2`) and Hermite–Lindemann. -/
theorem o3_height_one_barrier_impossible' :
    ¬ ∃ (K : Type) (_ : Field K) (_ : CharZero K) (E : K → Kˣ) (i_K π_K : K) (N : ℤ),
      2 ≤ N ∧ i_K ^ 2 = -1 ∧ ((E (i_K * π_K) : Kˣ) : K) = -1 ∧ π_K = (N : K) ∧
      SatisfiesHermiteLindemann K E := by
  rintro ⟨K, _, _, E, i_K, π_K, N, hN, hi, hE, hπ, hHL⟩
  exact o3_height_one_barrier_impossible K E i_K π_K N (by omega) hi hE hπ hHL

end HeightOneO3

end S9_BarrierInstancesAndO3

section S10_NivenExp

open Polynomial

/-- Niven's polynomial `X^n (1 - X)^n` over `ℤ`. -/
noncomputable def nivenPoly (n : ℕ) : ℤ[X] := X ^ n * (1 - X) ^ n

/-- Telescoping antiderivative polynomial: `T 0 = 0`, `T (m+1) = a T m + (-1)^m p^{(m)}`. -/
noncomputable def nivenTele (a : ℤ) (p : ℤ[X]) : ℕ → ℤ[X]
  | 0 => 0
  | m + 1 => C a * nivenTele a p m + C ((-1) ^ m) * derivative^[m] p

theorem nivenTele_spec (a : ℤ) (p : ℤ[X]) (m : ℕ) :
    C a * nivenTele a p m + derivative (nivenTele a p m) =
      C (a ^ m) * p - C ((-1) ^ m) * derivative^[m] p := by
  induction m with
  | zero => simp [nivenTele]
  | succ m ih =>
    simp only [nivenTele, derivative_add, derivative_C_mul]
    rw [Function.iterate_succ_apply',
      show (C (a ^ (m + 1)) : ℤ[X]) = C a * C (a ^ m) by rw [← C_mul, pow_succ', mul_comm],
      show (C ((-1 : ℤ) ^ (m + 1)) : ℤ[X]) = -C ((-1) ^ m) by rw [pow_succ, mul_neg_one, C_neg]]
    linear_combination C a * ih

theorem natDegree_nivenPoly_le (n : ℕ) : (nivenPoly n).natDegree ≤ 2 * n := by
  unfold nivenPoly
  refine (natDegree_mul_le).trans ?_
  have h1 : (X ^ n : ℤ[X]).natDegree ≤ n := natDegree_X_pow_le n
  have h2 : ((1 - X) ^ n : ℤ[X]).natDegree ≤ n := by
    refine (natDegree_pow_le).trans ?_
    have : (1 - X : ℤ[X]).natDegree ≤ 1 := by
      refine (natDegree_sub_le _ _).trans ?_
      simp
    nlinarith
  omega

theorem iterate_derivative_nivenPoly_eq_zero (n : ℕ) :
    derivative^[2 * n + 1] (nivenPoly n) = 0 :=
  iterate_derivative_eq_zero (by have := natDegree_nivenPoly_le n; omega)

/-- Every derivative of `X^n (1 - X)^n` takes values divisible by `n!` at `0` and at `1`. -/
theorem factorial_dvd_eval_iterate_derivative_nivenPoly (n j : ℕ) :
    ((n.factorial : ℕ) : ℤ) ∣ (derivative^[j] (nivenPoly n)).eval 0 ∧
      ((n.factorial : ℕ) : ℤ) ∣ (derivative^[j] (nivenPoly n)).eval 1 := by
  by_cases hj : j < n
  · have h0 : (nivenPoly n).map (algebraMap ℤ ℤ) = (X - C 0) ^ n * (1 - X) ^ n := by
      simp [nivenPoly]
    have h1 : (nivenPoly n).map (algebraMap ℤ ℤ) = (X - C 1) ^ n * ((-1) ^ n * X ^ n) := by
      rw [Algebra.algebraMap_self, Polynomial.map_id, nivenPoly, map_one,
        show (1 - X : ℤ[X]) = (-1) * (X - 1) by ring, mul_pow]
      ring
    have e0 := aeval_iterate_derivative_of_lt (nivenPoly n) n (0 : ℤ) h0 hj
    have e1 := aeval_iterate_derivative_of_lt (nivenPoly n) n (1 : ℤ) h1 hj
    rw [coe_aeval_eq_eval] at e0 e1
    rw [e0, e1]
    exact ⟨dvd_zero _, dvd_zero _⟩
  · obtain ⟨gp, -, hgp⟩ := exists_iterate_derivative_eq_factorial_smul (nivenPoly n) j
    have hdvd : ((n.factorial : ℕ) : ℤ) ∣ ((j.factorial : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.factorial_dvd_factorial (by omega))
    rw [hgp, eval_smul, eval_smul, nsmul_eq_mul, nsmul_eq_mul]
    exact ⟨dvd_mul_of_dvd_left hdvd _, dvd_mul_of_dvd_left hdvd _⟩

theorem factorial_dvd_eval_nivenTele (a : ℤ) (n m : ℕ) :
    ((n.factorial : ℕ) : ℤ) ∣ (nivenTele a (nivenPoly n) m).eval 0 ∧
      ((n.factorial : ℕ) : ℤ) ∣ (nivenTele a (nivenPoly n) m).eval 1 := by
  induction m with
  | zero => simp [nivenTele]
  | succ m ih =>
    obtain ⟨d0, d1⟩ := factorial_dvd_eval_iterate_derivative_nivenPoly n m
    simp only [nivenTele, eval_add, eval_mul, eval_C]
    exact ⟨(dvd_mul_of_dvd_right ih.1 _).add (dvd_mul_of_dvd_right d0 _),
      (dvd_mul_of_dvd_right ih.2 _).add (dvd_mul_of_dvd_right d1 _)⟩

/-- Niven's integral `∫₀¹ a^{2n+1} (x^n (1-x)^n / n!) e^{a x} dx`. -/
noncomputable def nivenInt (a : ℤ) (n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, (a : ℝ) ^ (2 * n + 1) * (x ^ n * (1 - x) ^ n / (n.factorial : ℝ)) *
    Real.exp ((a : ℝ) * x)

/-- The mapped telescoping identity, evaluated at a real point. -/
theorem nivenTele_eval_real (a : ℤ) (n : ℕ) (x : ℝ) :
    let T : ℝ[X] := (nivenTele a (nivenPoly n) (2 * n + 1)).map (Int.castRingHom ℝ)
    (a : ℝ) * T.eval x + (derivative T).eval x =
      (a : ℝ) ^ (2 * n + 1) * (x ^ n * (1 - x) ^ n) := by
  intro T
  have h := congrArg (fun p : ℤ[X] => (p.map (Int.castRingHom ℝ)).eval x)
    (nivenTele_spec a (nivenPoly n) (2 * n + 1))
  simp only [iterate_derivative_nivenPoly_eq_zero, mul_zero, sub_zero, Polynomial.map_add,
    Polynomial.map_mul, Polynomial.map_C, eval_add, eval_mul, eval_C] at h
  simpa [T, nivenPoly] using h

/-- FTC: `n! · nivenInt a n = e^a · T(1) - T(0)` with `T` the integer telescoping polynomial. -/
theorem factorial_mul_nivenInt (a : ℤ) (n : ℕ) :
    (n.factorial : ℝ) * nivenInt a n =
      Real.exp a * ((nivenTele a (nivenPoly n) (2 * n + 1)).eval 1 : ℤ) -
        ((nivenTele a (nivenPoly n) (2 * n + 1)).eval 0 : ℤ) := by
  set T : ℝ[X] := (nivenTele a (nivenPoly n) (2 * n + 1)).map (Int.castRingHom ℝ) with hT
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => Real.exp ((a : ℝ) * t) * T.eval t)
        (Real.exp ((a : ℝ) * x) * ((a : ℝ) ^ (2 * n + 1) * (x ^ n * (1 - x) ^ n))) x := by
    intro x _
    have he : HasDerivAt (fun t => Real.exp ((a : ℝ) * t)) (Real.exp ((a : ℝ) * x) * (a : ℝ)) x := by
      have := ((hasDerivAt_id x).const_mul (a : ℝ)).exp
      simpa using this
    have hp := T.hasDerivAt x
    convert he.mul hp using 1
    rw [← nivenTele_eval_real a n x]
    ring
  have hcont : Continuous fun x : ℝ =>
      Real.exp ((a : ℝ) * x) * ((a : ℝ) ^ (2 * n + 1) * (x ^ n * (1 - x) ^ n)) := by
    fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)
  have hint : (n.factorial : ℝ) * nivenInt a n =
      ∫ x in (0 : ℝ)..1, Real.exp ((a : ℝ) * x) * ((a : ℝ) ^ (2 * n + 1) * (x ^ n * (1 - x) ^ n)) := by
    rw [nivenInt, ← intervalIntegral.integral_const_mul]
    congr 1
    funext x
    field_simp
  rw [hint, hFTC]
  simp [hT]

/-- **Exact `ℤ · e^a + ℤ` linear form.** -/
theorem exists_int_nivenInt (a : ℤ) (n : ℕ) :
    ∃ A B : ℤ, nivenInt a n = (A : ℝ) * Real.exp a - (B : ℝ) := by
  obtain ⟨⟨B, hB⟩, ⟨A, hA⟩⟩ := factorial_dvd_eval_nivenTele a n (2 * n + 1)
  refine ⟨A, B, ?_⟩
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h := factorial_mul_nivenInt a n
  rw [hA, hB] at h
  push_cast at h
  apply mul_left_cancel₀ hfac
  rw [h]
  ring

/-- The positive integral `J = ∫₀¹ (x^n (1-x)^n / n!) e^{a x} dx`, with `nivenInt = a^{2n+1} J`. -/
noncomputable def nivenJ (a : ℤ) (n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ n / (n.factorial : ℝ) * Real.exp ((a : ℝ) * x)

theorem nivenInt_eq (a : ℤ) (n : ℕ) : nivenInt a n = (a : ℝ) ^ (2 * n + 1) * nivenJ a n := by
  rw [nivenInt, nivenJ, ← intervalIntegral.integral_const_mul]
  congr 1
  funext x
  ring

theorem nivenJ_pos (a : ℤ) (n : ℕ) : 0 < nivenJ a n := by
  have hcont : Continuous fun x : ℝ =>
      x ^ n * (1 - x) ^ n / (n.factorial : ℝ) * Real.exp ((a : ℝ) * x) := by fun_prop
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (hcont.intervalIntegrable _ _) ?_ one_pos
  intro x hx
  have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have h1 : 0 < x ^ n := pow_pos hx.1 n
  have h2 : 0 < (1 - x) ^ n := pow_pos (by linarith [hx.2]) n
  positivity

theorem nivenJ_le (a : ℤ) (n : ℕ) :
    nivenJ a n ≤ Real.exp |(a : ℝ)| / (n.factorial : ℝ) := by
  have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hcont : Continuous fun x : ℝ =>
      x ^ n * (1 - x) ^ n / (n.factorial : ℝ) * Real.exp ((a : ℝ) * x) := by fun_prop
  have hmono := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1)
    (f := fun x : ℝ => x ^ n * (1 - x) ^ n / (n.factorial : ℝ) * Real.exp ((a : ℝ) * x))
    (g := fun _ => Real.exp |(a : ℝ)| / (n.factorial : ℝ)) (μ := MeasureTheory.volume) zero_le_one
    (hcont.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) ?_
  · simpa [nivenJ] using hmono
  · intro x hx
    have hx0 : 0 ≤ x := hx.1
    have hx1 : x ≤ 1 := hx.2
    have hp : x ^ n * (1 - x) ^ n ≤ 1 := by
      calc x ^ n * (1 - x) ^ n ≤ 1 * 1 :=
            mul_le_mul (pow_le_one₀ hx0 hx1) (pow_le_one₀ (by linarith) (by linarith))
              (pow_nonneg (by linarith) n) zero_le_one
        _ = 1 := one_mul 1
    have hexp : Real.exp ((a : ℝ) * x) ≤ Real.exp |(a : ℝ)| := by
      apply Real.exp_le_exp.mpr
      calc (a : ℝ) * x ≤ |(a : ℝ) * x| := le_abs_self _
        _ = |(a : ℝ)| * x := by rw [abs_mul, abs_of_nonneg hx0]
        _ ≤ |(a : ℝ)| * 1 := by gcongr
        _ = |(a : ℝ)| := mul_one _
    have hpos : 0 ≤ x ^ n * (1 - x) ^ n := mul_nonneg (pow_nonneg hx0 n) (pow_nonneg (by linarith) n)
    calc x ^ n * (1 - x) ^ n / (n.factorial : ℝ) * Real.exp ((a : ℝ) * x)
        ≤ 1 / (n.factorial : ℝ) * Real.exp |(a : ℝ)| := by
          gcongr
      _ = Real.exp |(a : ℝ)| / (n.factorial : ℝ) := by ring

/-- **Non-vanishing and sign of Niven's integral.** -/
theorem nivenInt_pos {a : ℤ} (ha : 0 < a) (n : ℕ) : 0 < nivenInt a n := by
  rw [nivenInt_eq]
  have : (0 : ℝ) < a := by exact_mod_cast ha
  exact mul_pos (pow_pos this _) (nivenJ_pos a n)

theorem nivenInt_neg {a : ℤ} (ha : a < 0) (n : ℕ) : nivenInt a n < 0 := by
  rw [nivenInt_eq]
  have : (a : ℝ) < 0 := by exact_mod_cast ha
  exact mul_neg_of_neg_of_pos (Odd.pow_neg (by exact odd_two_mul_add_one n) this) (nivenJ_pos a n)

theorem nivenInt_ne_zero {a : ℤ} (ha : a ≠ 0) (n : ℕ) : nivenInt a n ≠ 0 := by
  rcases lt_or_gt_of_ne ha with h | h
  · exact (nivenInt_neg h n).ne
  · exact (nivenInt_pos h n).ne'

theorem abs_nivenInt_le (a : ℤ) (n : ℕ) :
    |nivenInt a n| ≤ |(a : ℝ)| ^ (2 * n + 1) * Real.exp |(a : ℝ)| / (n.factorial : ℝ) := by
  rw [nivenInt_eq, abs_mul, abs_pow, abs_of_pos (nivenJ_pos a n), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (nivenJ_le a n) (pow_nonneg (abs_nonneg _) _)

theorem tendsto_nivenBound (a : ℤ) (c : ℝ) :
    Filter.Tendsto (fun n : ℕ => c * (|(a : ℝ)| ^ (2 * n + 1) * Real.exp |(a : ℝ)| /
      (n.factorial : ℝ))) Filter.atTop (nhds 0) := by
  have h := (FloorSemiring.tendsto_pow_div_factorial_atTop ((a : ℝ) ^ 2)).const_mul
    (c * |(a : ℝ)| * Real.exp |(a : ℝ)|)
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  have e : |(a : ℝ)| ^ (2 * n + 1) = ((a : ℝ) ^ 2) ^ n * |(a : ℝ)| := by
    rw [pow_succ, pow_mul, sq_abs]
  rw [e]
  ring

/-- **Niven / Hermite: `e^a` is irrational for every nonzero integer `a`** (elementary proof). -/
theorem niven_irrational_exp_int {a : ℤ} (ha : a ≠ 0) : Irrational (Real.exp a) := by
  rintro ⟨r, hr⟩
  have hd : (0 : ℝ) < r.den := Nat.cast_pos.mpr r.pos
  obtain ⟨n, hn⟩ := ((tendsto_nivenBound a (r.den : ℝ)).eventually
    (gt_mem_nhds one_pos)).exists
  obtain ⟨A, B, hAB⟩ := exists_int_nivenInt a n
  have hrd : (r.den : ℝ) * Real.exp a = r.num := by
    rw [← hr]
    have := Rat.mul_den_eq_num r
    exact_mod_cast (by rw [mul_comm]; exact this)
  have hz : (r.den : ℝ) * nivenInt a n = ((A * r.num - r.den * B : ℤ) : ℝ) := by
    rw [hAB]
    push_cast
    linear_combination (A : ℝ) * hrd
  have hz0 : (A * r.num - r.den * B : ℤ) ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hz
    exact nivenInt_ne_zero ha n ((mul_eq_zero.mp hz).resolve_left hd.ne')
  have h1 : (1 : ℝ) ≤ |((A * r.num - r.den * B : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hz0
  rw [← hz, abs_mul, abs_of_pos hd] at h1
  have h2 := mul_le_mul_of_nonneg_left (abs_nivenInt_le a n) hd.le
  linarith

theorem niven_irrational_exp_one : Irrational (Real.exp 1) := by
  simpa using niven_irrational_exp_int (a := 1) one_ne_zero

/-- **`e^q` is irrational for every nonzero rational `q`.** -/
theorem niven_irrational_exp_rat {q : ℚ} (hq : q ≠ 0) : Irrational (Real.exp q) := by
  rintro ⟨r, hr⟩
  apply niven_irrational_exp_int (Rat.num_ne_zero.mpr hq)
  refine ⟨r ^ q.den, ?_⟩
  have hnum : ((q.num : ℤ) : ℝ) = (q.den : ℝ) * (q : ℝ) := by
    have := Rat.mul_den_eq_num q
    rw [mul_comm] at this
    exact_mod_cast this.symm
  rw [hnum, Real.exp_nat_mul, ← hr]
  push_cast
  ring

/-- **`log m` is irrational for every integer `m ≥ 2`.** -/
theorem niven_irrational_log_pos_nat {m : ℕ} (hm : 2 ≤ m) : Irrational (Real.log m) := by
  rintro ⟨q, hq⟩
  have hm1 : (1 : ℝ) < m := by exact_mod_cast hm
  have hq0 : q ≠ 0 := by
    rintro rfl
    have := Real.log_pos hm1
    rw [← hq] at this
    simp at this
  apply niven_irrational_exp_rat hq0
  refine ⟨m, ?_⟩
  rw [hq, Real.exp_log (by linarith)]
  simp

/-- **`log q` is irrational for every positive rational `q ≠ 1`.** -/
theorem niven_irrational_log_rat {q : ℚ} (hq : 0 < q) (hq1 : q ≠ 1) :
    Irrational (Real.log q) := by
  rintro ⟨r, hr⟩
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1R : (q : ℝ) ≠ 1 := by exact_mod_cast hq1
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact Real.log_ne_zero_of_pos_of_ne_one hqR hq1R (by rw [← hr]; simp)
  apply niven_irrational_exp_rat hr0
  exact ⟨q, by rw [hr, Real.exp_log hqR]⟩

/-- O3 witness: the hypothesis `q ≠ 0` is necessary (`e^0 = 1`). -/
theorem o3_niven_exp_rat_zero : ¬ Irrational (Real.exp ((0 : ℚ) : ℝ)) := by
  intro h
  exact h ⟨1, by simp⟩

/-- O3 witness: the hypothesis `2 ≤ m` is necessary (`log 1 = 0`). -/
theorem o3_niven_log_nat_one : ¬ Irrational (Real.log ((1 : ℕ) : ℝ)) := by
  intro h
  exact h ⟨0, by simp⟩

/-- O3 witness: the hypothesis `q ≠ 1` is necessary for the rational form. -/
theorem o3_niven_log_rat_one : ¬ Irrational (Real.log ((1 : ℚ) : ℝ)) := by
  intro h
  exact h ⟨0, by simp⟩

end S10_NivenExp

end PiTower.HeightUniformBarrierAndNivenExp
