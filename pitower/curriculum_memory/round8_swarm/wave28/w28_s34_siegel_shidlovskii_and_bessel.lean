import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.NumberField.House
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PiTower.Verified.Round8BesselEFunAndCorollaries
import PiTower.Verified.Round8DopHeightsAndTails
import PiTower.Verified.Round8EFunAlgebra
import PiTower.Verified.Round8MonomialSystemAndCount
import PiTower.Verified.Round8RowwiseLiouvilleAndExchange
import PiTower.Verified.Round8ShidlovskiiLemma
import PiTower.Verified.Round8SiegelPadeForms
import PiTower.Verified.SchneiderEngine
import PiTower.Verified.ZeroEstimateGaGm3TwoVar

/-
# The Siegel–Shidlovskii theorem and Siegel's theorem on Bessel values

Staging module of Strike 3 (Wave 28, nodes S3 and S4, Target A).

Scope. `E`-functions in the strict sense with rational coefficients (`IsEFunQ`), values at
algebraic points.

Main results.
* `siegel_shidlovskii_relation_count`: let `α` be a nonzero algebraic number with `T(α) ≠ 0`.
  If `sr` vectors over `ℚ(α)`, linearly independent, are relations among the values at `α` of
  `m` strict `E`-functions that are linearly independent over `ℚ[X]`, solve `T y' = A y` and do
  not all vanish at `α`, then `m ≤ d (m - sr)` with `d = [ℚ(α) : ℚ]`.
* `siegel_shidlovskii_rank`: the values span a space of dimension `ρ` over `ℚ(α)` with
  `m ≤ d ρ`.
* `siegel_shidlovskii_linear_indep_rat`: at a nonzero rational point the values are linearly
  independent over `ℚ`.
* `siegel_shidlovskii_alg_indep`: the Siegel–Shidlovskii theorem (1959). Functions algebraically
  independent over `ℚ[X]` and solving `T f' = b + A f` have algebraically independent values at
  every nonzero algebraic `α` with `T(α) ≠ 0`.
* `siegel_1929_bessel_algIndep`: Siegel (1929). `J_0(α)` and `J_1(α)` are algebraically
  independent over `ℚ` for every nonzero algebraic `α`; with corollaries for `J_0(α)`,
  `J_1(α)`, their ratio, `J_n(α)` and the real case.
* O3, `o3_siegel_shidlovskii_needs_ne_zero`: the point `α = 0` must be excluded (for the Bessel
  pair with `T = X`; there both `α ≠ 0` and `T(α) ≠ 0` fail).

Proof of the relation count. Clear the denominators of `(T, A)`. For `n = s u` take Siegel's
auxiliary forms (`siegel_pade_forms`) vanishing to order `m n - u`; Shidlovskii's lemma gives
`m` of their first `2u` iterates whose values at `α` are linearly independent. Complete the
`sr` relation vectors by `m - sr` of these rows to a nonsingular matrix over `ℚ(α)`. By Cramer's
rule its determinant, times a nonzero value `f_j(α)`, is a combination of cofactors and of the
small numbers `R_k(α)`; the row-wise Liouville inequality bounds the determinant from below.
With form rows of house `H`, the two bounds give `1 ≤ G^u H^(d (m - sr) - 1) R`, where
`H ≈ u^((s + 2) u)` and `R ≈ u^((s + 2 q) u) / u^((m s - 4) u)`. If `d (m - sr) < m`, the choice
`s = 2 m + 2 q + 4` makes the right-hand side tend to `0`. The bookkeeping uses the class `GP a`
of sequences bounded by `G^u u^(a u)`.

Proof of algebraic independence. A relation `Q` of degree `D` among the values gives, among the
monomials of degree at most `N = d D r`, the relations `Q Y^v` with `|v| ≤ N - D`, which are
linearly independent; the relation count for the monomial system and `monomial_count` give a
contradiction.
-/

namespace PiTower.Staging.W28S34SiegelShidlovskiiAndBessel

noncomputable section

open scoped Polynomial PowerSeries
open PiTower.Round8ShidlovskiiLemma (Dop Rform)
open PiTower.Round8EFunAlgebra (evalC IsEFunQ)

/- ### Base change from `ℚ` to `ℂ` -/

private theorem map_derivative (g : ℚ⟦X⟧) :
    PowerSeries.map (algebraMap ℚ ℂ) (PowerSeries.derivative g) =
      PowerSeries.derivative (PowerSeries.map (algebraMap ℚ ℂ) g) := by
  ext n
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_derivative, map_mul, map_add, map_natCast,
    map_one]

private theorem map_coe (p : ℚ[X]) :
    PowerSeries.map (algebraMap ℚ ℂ) (p : ℚ⟦X⟧) = ((p.map (algebraMap ℚ ℂ) : ℂ[X]) : ℂ⟦X⟧) := by
  ext n
  simp only [PowerSeries.coeff_map, Polynomial.coeff_coe, Polynomial.coeff_map]

private theorem ode_base_change {m : ℕ} (f : Fin m → ℚ⟦X⟧) (T : ℚ[X])
    (A : Matrix (Fin m) (Fin m) ℚ[X])
    (hode : ∀ i, (T : ℚ⟦X⟧) * PowerSeries.derivative (f i) = ∑ j, (A i j : ℚ⟦X⟧) * f j)
    (i : Fin m) :
    ((T.map (algebraMap ℚ ℂ) : ℂ[X]) : ℂ⟦X⟧) *
        PowerSeries.derivative ((f i).map (algebraMap ℚ ℂ)) =
      ∑ j, (((A.map (Polynomial.map (algebraMap ℚ ℂ))) i j : ℂ[X]) : ℂ⟦X⟧) *
        (f j).map (algebraMap ℚ ℂ) := by
  have h := congrArg (PowerSeries.map (algebraMap ℚ ℂ)) (hode i)
  rw [map_mul, map_sum, map_coe, map_derivative] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_coe, Matrix.map_apply]

private theorem Rform_base_change {m : ℕ} (f : Fin m → ℚ⟦X⟧) (P : Fin m → ℚ[X]) :
    Rform (fun j => (f j).map (algebraMap ℚ ℂ)) (fun j => (P j).map (algebraMap ℚ ℂ)) =
      PowerSeries.map (algebraMap ℚ ℂ) (Rform f P) := by
  simp only [Rform, map_sum, map_mul, map_coe]

private theorem eval_map_map (α : ℂ) (p : ℤ[X]) :
    Polynomial.eval α ((p.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ)) =
      Polynomial.aeval α p := by
  rw [Polynomial.map_map, Polynomial.eval_map, Polynomial.aeval_def]
  congr 1

/- ### Clearing denominators of the system -/

private theorem exists_int_poly (p : ℚ[X]) (δ : ℤ) (h : ∀ k, ∃ z : ℤ, (δ : ℚ) * p.coeff k = z) :
    ∃ pz : ℤ[X], pz.map (Int.castRingHom ℚ) = Polynomial.C (δ : ℚ) * p := by
  refine ⟨∑ k ∈ p.support, Polynomial.monomial k ⌊(δ : ℚ) * p.coeff k⌋, ?_⟩
  have hp : Polynomial.C (δ : ℚ) * p =
      ∑ k ∈ p.support, Polynomial.monomial k ((δ : ℚ) * p.coeff k) := by
    conv_lhs => rw [p.as_sum_support]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => Polynomial.C_mul_monomial
  rw [hp, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨z, hz⟩ := h k
  rw [Polynomial.map_monomial, hz, Int.floor_intCast, eq_intCast]

private theorem exists_int_system {m : ℕ} (f : Fin m → ℚ⟦X⟧) (T : ℚ[X])
    (A : Matrix (Fin m) (Fin m) ℚ[X])
    (hode : ∀ i, (T : ℚ⟦X⟧) * PowerSeries.derivative (f i) = ∑ j, (A i j : ℚ⟦X⟧) * f j)
    (α : ℂ) (hTα : Polynomial.aeval α T ≠ 0) :
    ∃ (Ti : ℤ[X]) (Ai : Matrix (Fin m) (Fin m) ℤ[X]),
      (∀ i, ((Ti.map (Int.castRingHom ℚ) : ℚ[X]) : ℚ⟦X⟧) * PowerSeries.derivative (f i) =
        ∑ j, (((Ai.map (Polynomial.map (Int.castRingHom ℚ))) i j : ℚ[X]) : ℚ⟦X⟧) * f j) ∧
      Polynomial.aeval α (Ti.map (Int.castRingHom ℚ)) ≠ 0 := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors ℤ)
    (T.coeffs ∪ Finset.univ.biUnion fun i => Finset.univ.biUnion fun j => (A i j).coeffs)
  have hmem : ∀ p : ℚ[X], p.coeffs ⊆ (T.coeffs ∪ Finset.univ.biUnion fun i =>
      Finset.univ.biUnion fun j => (A i j).coeffs) →
      ∀ k, ∃ z : ℤ, (((b : ℤ) : ℤ) : ℚ) * p.coeff k = z := by
    intro p hp k
    by_cases hk : p.coeff k = 0
    · exact ⟨0, by rw [hk, mul_zero, Int.cast_zero]⟩
    · obtain ⟨z, hz⟩ := hb (p.coeff k) (hp (Polynomial.coeff_mem_coeffs hk))
      refine ⟨z, ?_⟩
      rw [← eq_intCast (algebraMap ℤ ℚ) z, hz, zsmul_eq_mul]
  obtain ⟨Ti, hTi⟩ := exists_int_poly T b (hmem T Finset.subset_union_left)
  have hA : ∀ i j, ∃ pz : ℤ[X],
      pz.map (Int.castRingHom ℚ) = Polynomial.C (((b : ℤ) : ℤ) : ℚ) * A i j := fun i j =>
    exists_int_poly (A i j) b (hmem (A i j) fun c hc => Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hc⟩⟩))
  choose Ai hAi using hA
  refine ⟨Ti, Matrix.of Ai, fun i => ?_, ?_⟩
  · rw [hTi, Polynomial.coe_mul, mul_assoc, hode i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.map_apply, Matrix.of_apply, hAi, Polynomial.coe_mul, mul_assoc]
  · rw [hTi, map_mul, Polynomial.aeval_C]
    refine mul_ne_zero ?_ hTα
    have hb0 : ((b : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.coe_ne_zero b)
    exact (map_ne_zero (algebraMap ℚ ℂ)).mpr hb0

private theorem abs_coeff_le_len (p : ℤ[X]) (l : ℕ) :
    |p.coeff l| ≤ ((∑ k ∈ p.support, (p.coeff k).natAbs : ℕ) : ℤ) := by
  by_cases hl : l ∈ p.support
  · have h := Finset.single_le_sum (f := fun k => (p.coeff k).natAbs)
      (fun _ _ => Nat.zero_le _) hl
    rw [← Int.natCast_natAbs]
    exact_mod_cast h
  · rw [Polynomial.notMem_support_iff.mp hl, abs_zero]
    exact Int.natCast_nonneg _

private theorem exists_bounds {m : ℕ} (Ti : ℤ[X]) (Ai : Matrix (Fin m) (Fin m) ℤ[X]) :
    ∃ qd L : ℕ, 1 ≤ L ∧ Ti.natDegree ≤ qd ∧ (∀ l, |Ti.coeff l| ≤ (L : ℤ)) ∧
      (∀ i j, (Ai i j).natDegree ≤ qd) ∧ ∀ i j l, |(Ai i j).coeff l| ≤ (L : ℤ) := by
  refine ⟨Ti.natDegree + ∑ i, ∑ j, (Ai i j).natDegree,
    1 + ∑ k ∈ Ti.support, (Ti.coeff k).natAbs +
      ∑ i, ∑ j, ∑ k ∈ (Ai i j).support, ((Ai i j).coeff k).natAbs,
    by omega, Nat.le_add_right _ _, fun l => ?_, fun i j => ?_, fun i j l => ?_⟩
  · refine (abs_coeff_le_len Ti l).trans ?_
    exact_mod_cast (Nat.le_add_left _ 1).trans (Nat.le_add_right _ _)
  · have h1 := Finset.single_le_sum (f := fun j => (Ai i j).natDegree)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have h2 := Finset.single_le_sum (f := fun i => ∑ j, (Ai i j).natDegree)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact (h1.trans h2).trans (Nat.le_add_left _ _)
  · refine (abs_coeff_le_len (Ai i j) l).trans ?_
    have h1 := Finset.single_le_sum
      (f := fun j => ∑ k ∈ (Ai i j).support, ((Ai i j).coeff k).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have h2 := Finset.single_le_sum
      (f := fun i => ∑ j, ∑ k ∈ (Ai i j).support, ((Ai i j).coeff k).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact_mod_cast (h1.trans h2).trans (Nat.le_add_left _ _)

/- ### Values of integer polynomials at an algebraic number -/

private theorem isIntegral_intCast' {K : Type*} [Field K] (z : ℤ) : IsIntegral ℤ (z : K) := by
  have h : IsIntegral ℤ (algebraMap ℤ K z) := isIntegral_algebraMap
  rwa [eq_intCast] at h

private theorem isIntegral_pow_mul_aeval {K : Type*} [Field K] (θ : K) (q : ℕ)
    (hq : IsIntegral ℤ ((q : K) * θ)) (p : ℤ[X]) (D : ℕ) (hD : p.natDegree ≤ D) :
    IsIntegral ℤ ((q : K) ^ D * Polynomial.aeval θ p) := by
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hD), Finset.mul_sum]
  refine IsIntegral.sum _ fun l hl => ?_
  have hl' : l ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have e : (q : K) ^ D * (p.coeff l • θ ^ l) =
      ((p.coeff l : ℤ) : K) * ((((q : ℤ) : K)) ^ (D - l) * ((q : K) * θ) ^ l) := by
    rw [zsmul_eq_mul, mul_pow, ← pow_sub_mul_pow (q : K) hl', Int.cast_natCast]
    ring
  rw [e]
  exact (isIntegral_intCast' _).mul (((isIntegral_intCast' _).pow _).mul (hq.pow _))

private theorem house_aeval_le {K : Type*} [Field K] [NumberField K] (θ : K) (Ah : ℝ) (hAh1 : 1 ≤ Ah)
    (hAh : NumberField.house θ ≤ Ah) (p : ℤ[X]) (D Hc : ℕ) (hD : p.natDegree ≤ D)
    (hc : ∀ l, |p.coeff l| ≤ (Hc : ℤ)) :
    NumberField.house (Polynomial.aeval θ p) ≤ ((D : ℝ) + 1) * Hc * Ah ^ D := by
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hD)]
  refine (NumberField.house_sum_le_sum_house _ _).trans ?_
  have hterm : ∀ l ∈ Finset.range (D + 1),
      NumberField.house (p.coeff l • θ ^ l) ≤ (Hc : ℝ) * Ah ^ D := by
    intro l hl
    have hl' : l ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [zsmul_eq_mul]
    refine (NumberField.house_mul_le _ _).trans ?_
    rw [NumberField.house_intCast, NumberField.house_pow]
    have h1 : ((|p.coeff l| : ℤ) : ℝ) ≤ (Hc : ℝ) := by exact_mod_cast hc l
    have h2 : NumberField.house θ ^ l ≤ Ah ^ D :=
      (pow_le_pow_left₀ (NumberField.house_nonneg θ) hAh l).trans (pow_le_pow_right₀ hAh1 hl')
    exact mul_le_mul h1 h2 (pow_nonneg (NumberField.house_nonneg θ) l) (Nat.cast_nonneg _)
  calc ∑ l ∈ Finset.range (D + 1), NumberField.house (p.coeff l • θ ^ l)
      ≤ ∑ _l ∈ Finset.range (D + 1), (Hc : ℝ) * Ah ^ D := Finset.sum_le_sum hterm
    _ = ((D : ℝ) + 1) * Hc * Ah ^ D := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

/- ### An elementary bound for powers -/

private theorem pow_le_factorial_mul_two_pow (N a : ℕ) : N ^ a ≤ a.factorial * 2 ^ (N + a) := by
  have h1 : N.factorial * (N + 1) ^ a ≤ (N + a).factorial := Nat.factorial_mul_pow_le_factorial
  have h2 := Nat.add_choose_mul_factorial_mul_factorial N a
  have h3 : (N + a).choose a ≤ 2 ^ (N + a) := Nat.choose_le_two_pow _ _
  have h4 : N.factorial * N ^ a ≤ N.factorial * (a.factorial * 2 ^ (N + a)) :=
    calc N.factorial * N ^ a ≤ N.factorial * (N + 1) ^ a :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ N) a)
      _ ≤ (N + a).factorial := h1
      _ = (N + a).choose a * N.factorial * a.factorial := h2.symm
      _ ≤ 2 ^ (N + a) * N.factorial * a.factorial :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3)
      _ = N.factorial * (a.factorial * 2 ^ (N + a)) := by ring
  exact Nat.le_of_mul_le_mul_left h4 (Nat.factorial_pos N)

/- ### Growth calculus: bounds of the form `G^u · u^(a u)` -/

/-- `g` is nonnegative and bounded by `G^u · u^(a u)` for some `G ≥ 1`, for all `u ≥ 1`. -/
private def GP (a : ℕ) (g : ℕ → ℝ) : Prop :=
  ∃ G : ℝ, 1 ≤ G ∧ ∀ u : ℕ, 1 ≤ u → 0 ≤ g u ∧ g u ≤ G ^ u * (u : ℝ) ^ (a * u)

private theorem GP.mul {a b : ℕ} {g h : ℕ → ℝ} (hg : GP a g) (hh : GP b h) :
    GP (a + b) (fun u => g u * h u) := by
  obtain ⟨G, hG, hg⟩ := hg
  obtain ⟨H, hH, hh⟩ := hh
  refine ⟨G * H, one_le_mul_of_one_le_of_one_le hG hH, fun u hu => ?_⟩
  obtain ⟨g0, g1⟩ := hg u hu
  obtain ⟨h0, h1⟩ := hh u hu
  have _ : (0 : ℝ) ≤ G := zero_le_one.trans hG
  refine ⟨mul_nonneg g0 h0, ?_⟩
  calc g u * h u ≤ (G ^ u * (u : ℝ) ^ (a * u)) * (H ^ u * (u : ℝ) ^ (b * u)) :=
        mul_le_mul g1 h1 h0 (by positivity)
    _ = (G * H) ^ u * (u : ℝ) ^ ((a + b) * u) := by
        rw [mul_pow, add_mul, pow_add]
        ring

private theorem GP.pow {a : ℕ} {g : ℕ → ℝ} (hg : GP a g) (k : ℕ) : GP (a * k) (fun u => g u ^ k) := by
  obtain ⟨G, hG, hg⟩ := hg
  refine ⟨G ^ k, one_le_pow₀ hG, fun u hu => ?_⟩
  obtain ⟨g0, g1⟩ := hg u hu
  refine ⟨pow_nonneg g0 k, ?_⟩
  calc g u ^ k ≤ (G ^ u * (u : ℝ) ^ (a * u)) ^ k := pow_le_pow_left₀ g0 g1 k
    _ = (G ^ k) ^ u * (u : ℝ) ^ (a * k * u) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
        congr 2 <;> ring

private theorem GP.mono {a : ℕ} {g h : ℕ → ℝ} (hh : GP a h) (h0 : ∀ u, 1 ≤ u → 0 ≤ g u)
    (hle : ∀ u, 1 ≤ u → g u ≤ h u) : GP a g := by
  obtain ⟨H, hH, hh⟩ := hh
  exact ⟨H, hH, fun u hu => ⟨h0 u hu, (hle u hu).trans (hh u hu).2⟩⟩

private theorem GP.mono_exp {a b : ℕ} {g : ℕ → ℝ} (hg : GP a g) (hab : a ≤ b) : GP b g := by
  obtain ⟨G, hG, hg⟩ := hg
  refine ⟨G, hG, fun u hu => ⟨(hg u hu).1, (hg u hu).2.trans ?_⟩⟩
  have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1 (Nat.mul_le_mul_right u hab))
    (by positivity)

private theorem gp_const (c : ℝ) (hc : 0 ≤ c) : GP 0 (fun _ => c) := by
  refine ⟨max 1 c, le_max_left _ _, fun u hu => ⟨hc, ?_⟩⟩
  rw [zero_mul, pow_zero, mul_one]
  exact (le_max_right 1 c).trans (le_self_pow₀ (le_max_left _ _) (by omega))

private theorem gp_geom (c : ℝ) (hc : 0 ≤ c) (e : ℕ) : GP 0 (fun u => c ^ (e * u)) := by
  refine ⟨max 1 (c ^ e), le_max_left _ _, fun u _ => ⟨pow_nonneg hc _, ?_⟩⟩
  change c ^ (e * u) ≤ _
  rw [zero_mul, pow_zero, mul_one, pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg hc e) (le_max_right _ _) u

private theorem gp_lin_pow (c : ℝ) (hc : 0 ≤ c) (k : ℕ) : GP k (fun u => (c * u) ^ (k * u)) := by
  refine ⟨max 1 (c ^ k), le_max_left _ _, fun u _ => ⟨by positivity, ?_⟩⟩
  change (c * u) ^ (k * u) ≤ _
  rw [mul_pow, pow_mul c]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (pow_nonneg hc k) (le_max_right _ _) u) (by positivity)

private theorem gp_lin (c : ℝ) (hc : 0 ≤ c) : GP 0 (fun u => c * u) := by
  refine ⟨2 * max 1 c, by nlinarith [le_max_left 1 c], fun u hu => ⟨by positivity, ?_⟩⟩
  change c * u ≤ _
  rw [zero_mul, pow_zero, mul_one, mul_pow]
  have h1 : (u : ℝ) ≤ 2 ^ u := by exact_mod_cast Nat.lt_two_pow_self.le
  have h2 : c ≤ max 1 c ^ u := (le_max_right 1 c).trans (le_self_pow₀ (le_max_left _ _) (by omega))
  calc c * u ≤ max 1 c ^ u * 2 ^ u := mul_le_mul h2 h1 (by positivity) (by positivity)
    _ = 2 ^ u * max 1 c ^ u := mul_comm _ _

private theorem gp_factorial (c : ℕ) : GP c (fun u => ((c * u).factorial : ℝ)) := by
  refine (gp_lin_pow (c : ℝ) (Nat.cast_nonneg c) c).mono (fun u _ => by positivity) fun u _ => ?_
  exact_mod_cast Nat.factorial_le_pow (c * u)

private theorem GP.exists_lt {a : ℕ} {g : ℕ → ℝ} (hg : GP a g) (u₀ : ℕ) :
    ∃ u, u₀ ≤ u ∧ 1 ≤ u ∧ g u < (u : ℝ) ^ ((a + 1) * u) := by
  obtain ⟨G, hG, hg⟩ := hg
  refine ⟨max (max u₀ 1) (⌈G⌉₊ + 1), (le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _), ?_⟩
  set u := max (max u₀ 1) (⌈G⌉₊ + 1)
  have hu1 : 1 ≤ u := (le_max_right _ _).trans (le_max_left _ _)
  have hGu : G < (u : ℝ) := by
    have h1 : ⌈G⌉₊ + 1 ≤ u := le_max_right _ _
    have h2 : ((⌈G⌉₊ + 1 : ℕ) : ℝ) ≤ (u : ℝ) := by exact_mod_cast h1
    have h3 := Nat.le_ceil G
    push_cast at h2
    linarith
  have _ : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu1
  calc g u ≤ G ^ u * (u : ℝ) ^ (a * u) := (hg u hu1).2
    _ < (u : ℝ) ^ u * (u : ℝ) ^ (a * u) :=
        mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hGu (zero_le_one.trans hG) (by omega))
          (by positivity)
    _ = (u : ℝ) ^ ((a + 1) * u) := by
        rw [← pow_add]
        congr 1
        ring

/- ### The analytic tail of an iterated form -/

private theorem tail_bound (T : ℚ[X]) (qd L : ℕ) (hTq : T.natDegree ≤ qd)
    (hTL : ∀ l, |T.coeff l| ≤ (L : ℚ)) (φ : ℚ⟦X⟧) (B : ℚ) (hB : 0 ≤ B) (C : ℕ) (hC : 1 ≤ C)
    (hφ : ∀ ν : ℕ, |PowerSeries.coeff ν φ| ≤ B * (C : ℚ) ^ ν / (ν.factorial : ℚ)) (k ν₀ : ℕ)
    (hvan : (PowerSeries.X : ℚ⟦X⟧) ^ ν₀ ∣
      (fun ψ : ℚ⟦X⟧ => (T : ℚ⟦X⟧) * PowerSeries.derivative ψ)^[k] φ) (z : ℂ) :
    ‖evalC ((fun ψ : ℚ⟦X⟧ => (T : ℚ⟦X⟧) * PowerSeries.derivative ψ)^[k] φ) z‖ ≤
      ((B : ℝ) * ((L * (qd + 1) * C : ℕ) : ℝ) ^ k * ((qd * k).factorial : ℝ) *
          2 ^ (k + qd * k)) *
        (((2 * C : ℕ) : ℝ) * ‖z‖) ^ ν₀ / (ν₀.factorial : ℝ) *
          Real.exp (((2 * C : ℕ) : ℝ) * ‖z‖) := by
  have hBr : (0 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  refine PiTower.Round8EFunAlgebra.norm_evalC_le_of_coeff_le _ _
    (mul_nonneg (mul_nonneg (mul_nonneg hBr (by positivity)) (by positivity)) (by positivity))
    (2 * C) ν₀ hvan (fun ν => ?_) z
  have h1 := PiTower.Round8DopHeightsAndTails.coeff_iterate_T_derivative_le T qd L hTq hTL φ B hB
    C hC hφ k ν
  have h2 : (((ν + k : ℕ) : ℚ)) ^ (qd * k) ≤
      ((qd * k).factorial : ℚ) * 2 ^ (ν + k + qd * k) := by
    exact_mod_cast pow_le_factorial_mul_two_pow (ν + k) (qd * k)
  have hν : (0 : ℚ) < (ν.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos ν
  have h3 : |PowerSeries.coeff ν
        ((fun ψ : ℚ⟦X⟧ => (T : ℚ⟦X⟧) * PowerSeries.derivative ψ)^[k] φ)| ≤
      (B * ((L * (qd + 1) * C : ℕ) : ℚ) ^ k * ((qd * k).factorial : ℚ) * 2 ^ (k + qd * k)) *
        ((2 * C : ℕ) : ℚ) ^ ν / (ν.factorial : ℚ) := by
    refine h1.trans (div_le_div_of_nonneg_right ?_ hν.le)
    have h4 : (0 : ℚ) ≤ B * ((L * (qd + 1) * C : ℕ) : ℚ) ^ k := mul_nonneg hB (by positivity)
    calc B * ((L * (qd + 1) * C : ℕ) : ℚ) ^ k * ((ν + k : ℕ) : ℚ) ^ (qd * k) * (C : ℚ) ^ ν
        ≤ B * ((L * (qd + 1) * C : ℕ) : ℚ) ^ k *
            (((qd * k).factorial : ℚ) * 2 ^ (ν + k + qd * k)) * (C : ℚ) ^ ν :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 h4) (by positivity)
      _ = (B * ((L * (qd + 1) * C : ℕ) : ℚ) ^ k * ((qd * k).factorial : ℚ) *
            2 ^ (k + qd * k)) * ((2 * C : ℕ) : ℚ) ^ ν := by
          push_cast
          rw [mul_pow, pow_add, pow_add, pow_add]
          ring
  exact_mod_cast h3

/- ### Cramer's rule with one small column -/

private theorem prod_ite_ne_pow {a : ℕ} (i : Fin a) (c : ℝ) :
    ∏ i' : Fin a, (if i' = i then (1 : ℝ) else c) = c ^ (a - 1) := by
  classical
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, Finset.filter_ne',
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]

private theorem cramer_small {a b : ℕ} (N : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℂ) (Hf Bb : ℝ)
    (hHf : 0 ≤ Hf) (hBb : 0 ≤ Bb) (hNf : ∀ i y, ‖N (Sum.inl i) y‖ ≤ Hf)
    (hNb : ∀ l y, ‖N (Sum.inr l) y‖ ≤ Bb) (w : Fin a ⊕ Fin b → ℂ) (Rm : ℝ)
    (hr1 : ∀ i, ‖(N.mulVec w) (Sum.inl i)‖ ≤ Rm)
    (hr2 : ∀ l, (N.mulVec w) (Sum.inr l) = 0) (y₁ : Fin a ⊕ Fin b) :
    ‖N.det‖ * ‖w y₁‖ ≤
      (a : ℝ) * (((a + b).factorial : ℝ) * (Hf ^ (a - 1) * Bb ^ b)) * Rm := by
  classical
  have h1 : N.det • w = N.adjugate.mulVec (N.mulVec w) := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have h2 : N.det * w y₁ =
      ∑ i : Fin a, N.adjugate y₁ (Sum.inl i) * (N.mulVec w) (Sum.inl i) := by
    have h3 := congrFun h1 y₁
    rw [Pi.smul_apply, smul_eq_mul] at h3
    rw [h3]
    change ∑ x, N.adjugate y₁ x * (N.mulVec w) x = _
    rw [Fintype.sum_sum_type]
    simp only [hr2, mul_zero, Finset.sum_const_zero, add_zero]
  have hadj : ∀ i : Fin a, ‖N.adjugate y₁ (Sum.inl i)‖ ≤
      ((a + b).factorial : ℝ) * (Hf ^ (a - 1) * Bb ^ b) := by
    intro i
    have hent : ∀ x y, ‖(N.updateRow (Sum.inl i) (Pi.single y₁ 1)) x y‖ ≤
        Sum.elim (fun i' : Fin a => if i' = i then (1 : ℝ) else Hf) (fun _ : Fin b => Bb) x := by
      intro x y
      rw [Matrix.updateRow_apply]
      rcases x with i' | l
      · by_cases h : i' = i
        · subst h
          simp only [↓reduceIte, Sum.elim_inl]
          rw [Pi.single_apply]
          split_ifs <;> simp
        · have h' : (Sum.inl i' : Fin a ⊕ Fin b) ≠ Sum.inl i := fun e => h (Sum.inl.inj e)
          simp only [h', h, ↓reduceIte, Sum.elim_inl]
          exact hNf i' y
      · simp only [reduceCtorEq, ↓reduceIte, Sum.elim_inr]
        exact hNb l y
    have h4 := PiTower.ZeroEstimateGaGm3TwoVar.norm_det_le_factorial_mul_prod _ _ hent
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.prod_sum_type] at h4
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, prod_ite_ne_pow] at h4
    rw [Matrix.adjugate_apply]
    exact h4
  have hb0 : (0 : ℝ) ≤ ((a + b).factorial : ℝ) * (Hf ^ (a - 1) * Bb ^ b) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg hHf _) (pow_nonneg hBb _))
  calc ‖N.det‖ * ‖w y₁‖ = ‖N.det * w y₁‖ := (norm_mul _ _).symm
    _ = ‖∑ i : Fin a, N.adjugate y₁ (Sum.inl i) * (N.mulVec w) (Sum.inl i)‖ := by rw [h2]
    _ ≤ ∑ i : Fin a, ‖N.adjugate y₁ (Sum.inl i)‖ * ‖(N.mulVec w) (Sum.inl i)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_mul _ _).le)
    _ ≤ ∑ _i : Fin a, ((a + b).factorial : ℝ) * (Hf ^ (a - 1) * Bb ^ b) * Rm :=
        Finset.sum_le_sum fun i _ => mul_le_mul (hadj i) (hr1 i) (norm_nonneg _) hb0
    _ = (a : ℝ) * (((a + b).factorial : ℝ) * (Hf ^ (a - 1) * Bb ^ b)) * Rm := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/- ### The Liouville inequality against Cramer's rule -/

private theorem nf_ineq {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ) {a b : ℕ}
    (N : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) K) (q : ℕ) (hq : 1 ≤ q) (eD : ℕ) (Hf Bb : ℝ)
    (hHf : 0 ≤ Hf) (hBb : 0 ≤ Bb)
    (hintf : ∀ i y, IsIntegral ℤ ((q : K) ^ eD * N (Sum.inl i) y))
    (hintb : ∀ l y, IsIntegral ℤ ((q : K) * N (Sum.inr l) y))
    (hhf : ∀ i y, NumberField.house (N (Sum.inl i) y) ≤ Hf)
    (hhb : ∀ l y, NumberField.house (N (Sum.inr l) y) ≤ Bb) (hdet : N.det ≠ 0)
    (w : Fin a ⊕ Fin b → ℂ) (Rm : ℝ)
    (hr1 : ∀ i, ‖((σ.mapMatrix N).mulVec w) (Sum.inl i)‖ ≤ Rm)
    (hr2 : ∀ l, ((σ.mapMatrix N).mulVec w) (Sum.inr l) = 0) (y₁ : Fin a ⊕ Fin b) :
    ‖w y₁‖ ≤ (q : ℝ) ^ (a * eD + b) *
        ((a : ℝ) * (((a + b).factorial : ℝ) * (Hf ^ (a - 1) * Bb ^ b)) * Rm) *
      (((a + b).factorial : ℝ) * (((q : ℝ) ^ eD * Hf) ^ a * ((q : ℝ) * Bb) ^ b)) ^
        (Module.finrank ℚ K - 1) := by
  classical
  have hL := PiTower.Round8RowwiseLiouvilleAndExchange.one_le_norm_det_mul_house_rowwise σ N hq
    (Sum.elim (fun _ : Fin a => eD) (fun _ : Fin b => 1))
    (Sum.elim (fun _ : Fin a => Hf) (fun _ : Fin b => Bb))
    (fun x y => by
      rcases x with i | l
      · exact hintf i y
      · simpa using hintb l y)
    (fun x y => by
      rcases x with i | l
      · exact hhf i y
      · exact hhb l y) hdet
  rw [Fintype.sum_sum_type, Fintype.prod_sum_type, Fintype.card_sum] at hL
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one, pow_one] at hL
  have hC := cramer_small (σ.mapMatrix N) Hf Bb hHf hBb
    (fun i y => (NumberField.norm_embedding_le_house _ σ).trans (hhf i y))
    (fun l y => (NumberField.norm_embedding_le_house _ σ).trans (hhb l y)) w Rm hr1 hr2 y₁
  rw [← RingHom.map_det] at hC
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hX : (0 : ℝ) ≤ ((a + b).factorial : ℝ) * (((q : ℝ) ^ eD * Hf) ^ a * ((q : ℝ) * Bb) ^ b) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg (mul_nonneg (pow_nonneg hq0 _) hHf) _)
      (pow_nonneg (mul_nonneg hq0 hBb) _))
  calc ‖w y₁‖ = 1 * ‖w y₁‖ := (one_mul _).symm
    _ ≤ ((q : ℝ) ^ (a * eD + b) * ‖σ N.det‖ *
          (((a + b).factorial : ℝ) * (((q : ℝ) ^ eD * Hf) ^ a * ((q : ℝ) * Bb) ^ b)) ^
            (Module.finrank ℚ K - 1)) * ‖w y₁‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg _)
    _ = (q : ℝ) ^ (a * eD + b) * (‖σ N.det‖ * ‖w y₁‖) *
          (((a + b).factorial : ℝ) * (((q : ℝ) ^ eD * Hf) ^ a * ((q : ℝ) * Bb) ^ b)) ^
            (Module.finrank ℚ K - 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hC (pow_nonneg hq0 _)) (pow_nonneg hX _)

/- ### The auxiliary forms and their iterates at `α` -/

/-- Bound for the coefficients of the first `2u` iterates of a Pade form of degree `s u`. -/
private def HcB (m s qd L C u : ℕ) : ℕ :=
  (s * u).factorial * C ^ (s * u) * ((qd + 1) * L * (s + 2 * qd + m) * u) ^ (2 * u)

/-- Bound for the values at a point of modulus `x` of the first `2u` iterated forms. -/
private def RB (m s qd L C : ℕ) (x : ℝ) (u : ℕ) : ℝ :=
  (((s * u).factorial : ℝ) * (C : ℝ) ^ (s * u) * ((L * (qd + 1) * C : ℕ) : ℝ) ^ (2 * u) *
      ((2 * qd * u).factorial : ℝ) * 2 ^ ((2 + 2 * qd) * u)) *
    (max 1 (((2 * C : ℕ) : ℝ) * x)) ^ (m * s * u) / (u : ℝ) ^ (m * s * u - 4 * u) *
      Real.exp (((2 * C : ℕ) : ℝ) * x)

private theorem aeval_map_int (α : ℂ) (p : ℤ[X]) :
    Polynomial.aeval α (p.map (Int.castRingHom ℚ)) = Polynomial.aeval α p := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.aeval_def]
  congr 1

private theorem pade_forms_pos {m : ℕ} (hm : 1 ≤ m) (f : Fin m → ℚ⟦X⟧) (hE : ∀ j, IsEFunQ (f j))
    (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ u : ℕ, 1 ≤ u → ∃ P : Fin m → ℤ[X], P ≠ 0 ∧
      (∀ j, (P j).natDegree ≤ s * u) ∧
      (∀ j l, |(P j).coeff l| ≤ (((s * u).factorial * C ^ (s * u) : ℕ) : ℤ)) ∧
      (PowerSeries.X : ℚ⟦X⟧) ^ (m * (s * u) - u) ∣
        Rform f (fun j => (P j).map (Int.castRingHom ℚ)) ∧
      ∀ ν : ℕ, |PowerSeries.coeff ν (Rform f (fun j => (P j).map (Int.castRingHom ℚ)))| ≤
        (((s * u).factorial : ℚ) * (C : ℚ) ^ (s * u)) * (C : ℚ) ^ ν / (ν.factorial : ℚ) := by
  obtain ⟨C, hC⟩ := PiTower.Round8SiegelPadeForms.siegel_pade_forms hm f hE s hs
  refine ⟨C + 1, Nat.le_add_left 1 C, fun u hu => ?_⟩
  obtain ⟨P, hP0, hdeg, hht, hvan, htail⟩ := hC u hu
  have hCC : (C : ℚ) ≤ ((C + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.le_succ C
  refine ⟨P, hP0, hdeg, fun j l => (hht j l).trans ?_, hvan, fun ν => (htail ν).trans ?_⟩
  · have h1 : (s * u).factorial * C ^ (s * u) ≤ (s * u).factorial * (C + 1) ^ (s * u) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ C) _)
    exact_mod_cast h1
  · have hν : (0 : ℚ) < (ν.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos ν
    refine div_le_div_of_nonneg_right ?_ hν.le
    rw [mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg C) hCC _)
      (Nat.cast_nonneg _)

private theorem tail_le_RB (m s qd L C : ℕ) (hL : 1 ≤ L) (hC : 1 ≤ C) (x : ℝ) (hx : 0 ≤ x)
    (B : ℝ) (hB : 0 ≤ B) (u k ν₀ : ℕ) (hu : 1 ≤ u) (hk : k ≤ 2 * u) (hν₀u : u ≤ ν₀)
    (hν₀l : m * s * u - 4 * u ≤ ν₀ - u) (hν₀m : ν₀ ≤ m * s * u) :
    (B * ((L * (qd + 1) * C : ℕ) : ℝ) ^ k * ((qd * k).factorial : ℝ) * 2 ^ (k + qd * k)) *
        (((2 * C : ℕ) : ℝ) * x) ^ ν₀ / (ν₀.factorial : ℝ) *
          Real.exp (((2 * C : ℕ) : ℝ) * x) ≤
      (B * ((L * (qd + 1) * C : ℕ) : ℝ) ^ (2 * u) * ((2 * qd * u).factorial : ℝ) *
          2 ^ ((2 + 2 * qd) * u)) *
        (max 1 (((2 * C : ℕ) : ℝ) * x)) ^ (m * s * u) / (u : ℝ) ^ (m * s * u - 4 * u) *
          Real.exp (((2 * C : ℕ) : ℝ) * x) := by
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
  have hc2 : (1 : ℝ) ≤ ((L * (qd + 1) * C : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hy0 : (0 : ℝ) ≤ ((2 * C : ℕ) : ℝ) * x := mul_nonneg (Nat.cast_nonneg _) hx
  have hqk : qd * k ≤ 2 * qd * u := by
    calc qd * k ≤ qd * (2 * u) := Nat.mul_le_mul_left qd hk
      _ = 2 * qd * u := by ring
  have h1 : B * ((L * (qd + 1) * C : ℕ) : ℝ) ^ k * ((qd * k).factorial : ℝ) *
        2 ^ (k + qd * k) ≤
      B * ((L * (qd + 1) * C : ℕ) : ℝ) ^ (2 * u) * ((2 * qd * u).factorial : ℝ) *
        2 ^ ((2 + 2 * qd) * u) := by
    have ha : ((L * (qd + 1) * C : ℕ) : ℝ) ^ k ≤ ((L * (qd + 1) * C : ℕ) : ℝ) ^ (2 * u) :=
      pow_le_pow_right₀ hc2 hk
    have hb : ((qd * k).factorial : ℝ) ≤ ((2 * qd * u).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le hqk
    have hc : (2 : ℝ) ^ (k + qd * k) ≤ 2 ^ ((2 + 2 * qd) * u) :=
      pow_le_pow_right₀ (by norm_num) (by rw [add_mul]; omega)
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ha hB) hb (Nat.cast_nonneg _)
      (mul_nonneg hB (by positivity))) hc (by positivity)
      (mul_nonneg (mul_nonneg hB (by positivity)) (Nat.cast_nonneg _))
  have h2 : (((2 * C : ℕ) : ℝ) * x) ^ ν₀ ≤ (max 1 (((2 * C : ℕ) : ℝ) * x)) ^ (m * s * u) :=
    (pow_le_pow_left₀ hy0 (le_max_right _ _) _).trans (pow_le_pow_right₀ (le_max_left _ _) hν₀m)
  have h3 : (u : ℝ) ^ (m * s * u - 4 * u) ≤ (ν₀.factorial : ℝ) := by
    have h4 := Nat.factorial_mul_pow_sub_le_factorial hν₀u
    have h5 : u ^ (m * s * u - 4 * u) ≤ ν₀.factorial :=
      calc u ^ (m * s * u - 4 * u) ≤ u ^ (ν₀ - u) := Nat.pow_le_pow_right hu hν₀l
        _ ≤ u.factorial * u ^ (ν₀ - u) := Nat.le_mul_of_pos_left _ (Nat.factorial_pos u)
        _ ≤ ν₀.factorial := h4
    exact_mod_cast h5
  have hu0 : (0 : ℝ) < (u : ℝ) ^ (m * s * u - 4 * u) := by
    have : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
    positivity
  exact div_le_div₀ (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hB (by positivity))
    (Nat.cast_nonneg _)) (by positivity)) (by positivity))
    (mul_le_mul h1 h2 (pow_nonneg hy0 _) (mul_nonneg (mul_nonneg (mul_nonneg hB (by positivity))
      (Nat.cast_nonneg _)) (by positivity))) hu0 h3

private theorem form_rows {m : ℕ} (f : Fin m → ℚ⟦X⟧) (hE : ∀ j, IsEFunQ (f j))
    (Ti : ℤ[X]) (Ai : Matrix (Fin m) (Fin m) ℤ[X])
    (hodeZ : ∀ i, ((Ti.map (Int.castRingHom ℚ) : ℚ[X]) : ℚ⟦X⟧) * PowerSeries.derivative (f i) =
      ∑ j, (((Ai.map (Polynomial.map (Int.castRingHom ℚ))) i j : ℚ[X]) : ℚ⟦X⟧) * f j)
    (qd L : ℕ) (hL : 1 ≤ L) (hTq : Ti.natDegree ≤ qd) (hTL : ∀ l, |Ti.coeff l| ≤ (L : ℤ))
    (hAq : ∀ i j, (Ai i j).natDegree ≤ qd) (hAL : ∀ i j l, |(Ai i j).coeff l| ≤ (L : ℤ))
    (hli : ∀ g : Fin m → ℚ[X], Rform f g = 0 → g = 0)
    (α : ℂ) (hα0 : α ≠ 0) (hTα : Polynomial.aeval α (Ti.map (Int.castRingHom ℚ)) ≠ 0)
    (s : ℕ) (hs : 4 ≤ s) (hm : 1 ≤ m) (C : ℕ) (hC : 1 ≤ C)
    (hpade : ∀ u : ℕ, 1 ≤ u → ∃ P : Fin m → ℤ[X], P ≠ 0 ∧
      (∀ j, (P j).natDegree ≤ s * u) ∧
      (∀ j l, |(P j).coeff l| ≤ (((s * u).factorial * C ^ (s * u) : ℕ) : ℤ)) ∧
      (PowerSeries.X : ℚ⟦X⟧) ^ (m * (s * u) - u) ∣
        Rform f (fun j => (P j).map (Int.castRingHom ℚ)) ∧
      ∀ ν : ℕ, |PowerSeries.coeff ν (Rform f (fun j => (P j).map (Int.castRingHom ℚ)))| ≤
        (((s * u).factorial : ℚ) * (C : ℚ) ^ (s * u)) * (C : ℚ) ^ ν / (ν.factorial : ℚ)) :
    ∃ c₀ : ℕ, ∀ u : ℕ, c₀ < u → ∃ rowsZ : Fin m → Fin m → ℤ[X],
      (∀ i j, (rowsZ i j).natDegree ≤ (s + 2 * qd) * u) ∧
      (∀ i j l, |(rowsZ i j).coeff l| ≤ ((HcB m s qd L C u : ℕ) : ℤ)) ∧
      Matrix.det (Matrix.of fun i j => Polynomial.aeval α (rowsZ i j)) ≠ 0 ∧
      ∀ i, ‖∑ j, Polynomial.aeval α (rowsZ i j) * evalC (f j) α‖ ≤ RB m s qd L C ‖α‖ u := by
  obtain ⟨c₀, hsh⟩ := PiTower.Round8ShidlovskiiLemma.shidlovskii_lemma
    ((Ti.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ))
    ((Ai.map (Polynomial.map (Int.castRingHom ℚ))).map (Polynomial.map (algebraMap ℚ ℂ)))
    (fun j => (f j).map (algebraMap ℚ ℂ)) (ode_base_change f _ _ hodeZ)
    (PiTower.Round8MonomialSystemAndCount.linear_independence_base_change f hli) α hα0
    (by rw [Polynomial.eval_map_algebraMap]; exact hTα)
  refine ⟨c₀, fun u hu => ?_⟩
  have hu1 : 1 ≤ u := by omega
  obtain ⟨P, hP0, hdeg, hht, hvan, htail⟩ := hpade u hu1
  have h4u : 4 * u ≤ s * u := Nat.mul_le_mul_right u hs
  have hsm : s * u ≤ m * (s * u) := Nat.le_mul_of_pos_left _ hm
  have hPc0 : (fun j => ((P j).map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ)) ≠ 0 := by
    intro h
    apply hP0
    funext j
    have h1 := congrFun h j
    rw [Pi.zero_apply, Polynomial.map_map] at h1
    exact Polynomial.map_injective _ (RingHom.injective_int _)
      (by rw [h1]; exact (Polynomial.map_zero _).symm)
  have hvanc : (PowerSeries.X : ℂ⟦X⟧) ^ (m * (s * u) - u) ∣
      Rform (fun j => (f j).map (algebraMap ℚ ℂ))
        (fun j => ((P j).map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ)) := by
    rw [Rform_base_change]
    have h1 := map_dvd (PowerSeries.map (algebraMap ℚ ℂ)) hvan
    rwa [map_pow, PowerSeries.map_X] at h1
  have harith : (m - 1) * (s * u) + c₀ < m * (s * u) - u := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.succ_mul]
    omega
  obtain ⟨-, κ, hκ, hdet⟩ := hsh (s * u) _ hPc0
    (fun j => (Polynomial.natDegree_map_le).trans ((Polynomial.natDegree_map_le).trans (hdeg j)))
    (m * (s * u) - u) u hvanc harith (by omega)
  have hκ2 : ∀ i, κ i ≤ 2 * u := fun i => (hκ i).trans (by omega)
  have hH := fun k => PiTower.Round8DopHeightsAndTails.iterate_Dop_int_height Ti Ai qd L hTq hTL
    hAq hAL P (s * u) ((s * u).factorial * C ^ (s * u)) hdeg hht k
  choose Pk hPkmap hPkdeg hPkht using hH
  have hkq : ∀ i, κ i * qd ≤ 2 * qd * u := fun i =>
    calc κ i * qd ≤ 2 * u * qd := Nat.mul_le_mul_right qd (hκ2 i)
      _ = 2 * qd * u := by ring
  refine ⟨fun i j => Pk (κ i) j, fun i j => ?_, fun i j l => ?_, ?_, fun i => ?_⟩
  · refine (hPkdeg (κ i) j).trans ?_
    rw [add_mul]
    exact Nat.add_le_add_left (hkq i) _
  · refine (hPkht (κ i) j l).trans ?_
    have hbase : (qd + 1) * L * (s * u + κ i * qd + m) ≤ (qd + 1) * L * (s + 2 * qd + m) * u := by
      rw [mul_assoc ((qd + 1) * L)]
      refine Nat.mul_le_mul_left _ ?_
      have hmu : m ≤ m * u := Nat.le_mul_of_pos_right m hu1
      have := hkq i
      rw [add_mul, add_mul]
      omega
    have hb1 : 1 ≤ (qd + 1) * L * (s + 2 * qd + m) * u :=
      Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hnat : (s * u).factorial * C ^ (s * u) * ((qd + 1) * L * (s * u + κ i * qd + m)) ^ κ i ≤
        HcB m s qd L C u :=
      Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hbase _).trans
        (Nat.pow_le_pow_right hb1 (hκ2 i)))
    exact_mod_cast hnat
  · have hent : (Matrix.of fun i j => Polynomial.aeval α (Pk (κ i) j)) =
        Matrix.of fun (i j : Fin m) => Polynomial.eval α
          ((Dop ((Ti.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ))
            ((Ai.map (Polynomial.map (Int.castRingHom ℚ))).map
              (Polynomial.map (algebraMap ℚ ℂ))))^[κ i]
            (fun j => ((P j).map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ)) j) := by
      ext i j
      have h1 := congrFun (PiTower.Round8ShidlovskiiLemma.iterate_Dop_map (algebraMap ℚ ℂ)
        (Ti.map (Int.castRingHom ℚ)) (Ai.map (Polynomial.map (Int.castRingHom ℚ)))
        (fun j => (P j).map (Int.castRingHom ℚ)) (κ i)) j
      have h2 := congrFun (hPkmap (κ i)) j
      rw [Matrix.of_apply, Matrix.of_apply, ← h1, ← h2, eval_map_map]
    rw [hent]
    exact hdet
  · have hev : ∑ j, Polynomial.aeval α (Pk (κ i) j) * evalC (f j) α =
        evalC ((fun ψ : ℚ⟦X⟧ => ((Ti.map (Int.castRingHom ℚ) : ℚ[X]) : ℚ⟦X⟧) *
          PowerSeries.derivative ψ)^[κ i]
            (Rform f (fun j => (P j).map (Int.castRingHom ℚ)))) α := by
      rw [← PiTower.Round8DopHeightsAndTails.Rform_iterate_Dop _ _ f hodeZ, ← hPkmap (κ i),
        PiTower.Round8EFunAlgebra.evalC_Rform hE]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [aeval_map_int]
    have hvk : (PowerSeries.X : ℚ⟦X⟧) ^ (m * (s * u) - u - κ i) ∣
        (fun ψ : ℚ⟦X⟧ => ((Ti.map (Int.castRingHom ℚ) : ℚ[X]) : ℚ⟦X⟧) *
          PowerSeries.derivative ψ)^[κ i]
            (Rform f (fun j => (P j).map (Int.castRingHom ℚ))) := by
      rw [← PiTower.Round8DopHeightsAndTails.Rform_iterate_Dop _ _ f hodeZ]
      exact PiTower.Round8ShidlovskiiLemma.X_pow_dvd_Rform_iterate _ _ f hodeZ _ hvan (κ i)
    have hTLq : ∀ l, |(Ti.map (Int.castRingHom ℚ)).coeff l| ≤ (L : ℚ) := by
      intro l
      rw [Polynomial.coeff_map, eq_intCast]
      exact_mod_cast hTL l
    have hB0 : (0 : ℚ) ≤ ((s * u).factorial : ℚ) * (C : ℚ) ^ (s * u) := by positivity
    have ht := tail_bound (Ti.map (Int.castRingHom ℚ)) qd L
      ((Polynomial.natDegree_map_le).trans hTq) hTLq _ _ hB0 C hC htail (κ i) _ hvk α
    rw [hev]
    refine ht.trans ?_
    have hmsu : m * (s * u) = m * s * u := (mul_assoc m s u).symm
    have hcast : (((((s * u).factorial : ℚ) * (C : ℚ) ^ (s * u) : ℚ)) : ℝ) =
        ((s * u).factorial : ℝ) * (C : ℝ) ^ (s * u) := by push_cast; rfl
    rw [hcast, RB]
    have := hκ2 i
    exact tail_le_RB m s qd L C hL hC ‖α‖ (norm_nonneg α) _ (by positivity) u (κ i)
      (m * (s * u) - u - κ i) hu1 (hκ2 i) (by omega) (by omega) (by omega)

/- ### Growth of the bounds -/

/-- House bound for the entries of the form rows. -/
private def HfB (m s qd L C : ℕ) (Ah : ℝ) (u : ℕ) : ℝ :=
  ((((s + 2 * qd) * u : ℕ) : ℝ) + 1) * ((HcB m s qd L C u : ℕ) : ℝ) * Ah ^ ((s + 2 * qd) * u)

/-- Numerator of `RB`. -/
private def RN (m s qd L C : ℕ) (x : ℝ) (u : ℕ) : ℝ :=
  (((s * u).factorial : ℝ) * (C : ℝ) ^ (s * u) * ((L * (qd + 1) * C : ℕ) : ℝ) ^ (2 * u) *
      ((2 * qd * u).factorial : ℝ) * 2 ^ ((2 + 2 * qd) * u)) *
    (max 1 (((2 * C : ℕ) : ℝ) * x)) ^ (m * s * u) * Real.exp (((2 * C : ℕ) : ℝ) * x)

private theorem RB_eq (m s qd L C : ℕ) (x : ℝ) (u : ℕ) :
    RB m s qd L C x u = RN m s qd L C x u / (u : ℝ) ^ (m * s * u - 4 * u) := by
  unfold RB RN
  ring

/-- The right-hand side of the Liouville inequality, as a function of `u`. -/
private def Fb (a sr dd q D : ℕ) (Bb : ℝ) (Hf Rn : ℕ → ℝ) (u : ℕ) : ℝ :=
  (q : ℝ) ^ (a * (D * u) + sr) *
      ((a : ℝ) * (((a + sr).factorial : ℝ) * (Hf u ^ (a - 1) * Bb ^ sr)) * Rn u) *
    (((a + sr).factorial : ℝ) * (((q : ℝ) ^ (D * u) * Hf u) ^ a * ((q : ℝ) * Bb) ^ sr)) ^ dd

private theorem gp_HfB (m s qd L C : ℕ) (Ah : ℝ) (hAh : 0 ≤ Ah) : GP (s + 2) (HfB m s qd L C Ah) := by
  have h1 : GP 0 (fun u : ℕ => (((s + 2 * qd) * u : ℕ) : ℝ) + 1) := by
    refine (gp_lin (((s + 2 * qd : ℕ) : ℝ) + 1) (by positivity)).mono (fun u _ => by positivity)
      fun u hu => ?_
    have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
    push_cast
    nlinarith
  have h2 : GP (s + 2) (fun u : ℕ => ((HcB m s qd L C u : ℕ) : ℝ)) := by
    have h := ((gp_factorial s).mul (gp_geom (C : ℝ) (Nat.cast_nonneg C) s)).mul
      (gp_lin_pow ((((qd + 1) * L * (s + 2 * qd + m) : ℕ)) : ℝ) (Nat.cast_nonneg _) 2)
    refine (h.mono_exp (b := s + 2) (by omega)).mono (fun u _ => Nat.cast_nonneg _)
      fun u _ => le_of_eq ?_
    unfold HcB
    push_cast
    ring
  exact ((h1.mul h2).mul (gp_geom Ah hAh (s + 2 * qd))).mono_exp (by omega)

private theorem gp_RN (m s qd L C : ℕ) (x : ℝ) : GP (s + 2 * qd) (RN m s qd L C x) := by
  have hy : (0 : ℝ) ≤ max 1 (((2 * C : ℕ) : ℝ) * x) := zero_le_one.trans (le_max_left _ _)
  have h := ((((((gp_factorial s).mul (gp_geom (C : ℝ) (Nat.cast_nonneg C) s)).mul
    (gp_geom (((L * (qd + 1) * C : ℕ)) : ℝ) (Nat.cast_nonneg _) 2)).mul
    (gp_factorial (2 * qd))).mul (gp_geom (2 : ℝ) (by norm_num) (2 + 2 * qd))).mul
    (gp_geom _ hy (m * s))).mul (gp_const (Real.exp (((2 * C : ℕ) : ℝ) * x)) (Real.exp_nonneg _))
  exact h.mono_exp (by omega)

private theorem gp_Fb (a sr dd q D : ℕ) (Bb : ℝ) (hBb : 0 ≤ Bb) {eH eR : ℕ} {Hf Rn : ℕ → ℝ}
    (hHf : GP eH Hf) (hRn : GP eR Rn) :
    GP (eH * (a - 1) + eR + eH * a * dd) (Fb a sr dd q D Bb Hf Rn) := by
  have hq : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have h1 : GP 0 (fun u : ℕ => (q : ℝ) ^ (a * (D * u) + sr)) := by
    refine ((gp_geom (q : ℝ) hq (a * D)).mul (gp_const ((q : ℝ) ^ sr) (pow_nonneg hq _))).mono
      (fun u _ => pow_nonneg hq _) fun u _ => le_of_eq ?_
    rw [pow_add, mul_assoc]
  have h2 := ((gp_const (a : ℝ) (Nat.cast_nonneg a)).mul
    ((gp_const (((a + sr).factorial : ℝ)) (Nat.cast_nonneg _)).mul
      ((hHf.pow (a - 1)).mul (gp_const (Bb ^ sr) (pow_nonneg hBb _))))).mul hRn
  have h3 := ((gp_const (((a + sr).factorial : ℝ)) (Nat.cast_nonneg _)).mul
    ((((gp_geom (q : ℝ) hq D).mul hHf).pow a).mul
      (gp_const (((q : ℝ) * Bb) ^ sr) (pow_nonneg (mul_nonneg hq hBb) _)))).pow dd
  refine ((h1.mul h2).mul h3).mono_exp ?_
  simp only [zero_add, add_zero]
  exact le_of_eq (by ring)

private theorem exp_arith (m qd a d s : ℕ) (hs : s = 2 * m + 2 * qd + 4) (ha : 1 ≤ a) (hd : 1 ≤ d)
    (h : d * a < m) :
    (s + 2) * (a - 1) + (s + 2 * qd) + (s + 2) * a * (d - 1) ≤ m * s - 5 := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t, m = a' + (a' + 1) * d' + 2 + t := by
    refine ⟨m - (a' + (a' + 1) * d' + 2), ?_⟩
    have h1 : (d' + 1) * (a' + 1) = a' + (a' + 1) * d' + 1 := by ring
    omega
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
  have key : (s + 2) * a' + (s + 2 * qd) + (s + 2) * (a' + 1) * d' + 5 ≤ m * s := by
    subst hs
    subst ht
    nlinarith [Nat.zero_le t, Nat.zero_le a', Nat.zero_le d', Nat.zero_le qd,
      Nat.zero_le (a' * t), Nat.zero_le ((a' + 1) * d' * t), Nat.zero_le (qd * t),
      Nat.zero_le (t * t)]
  omega

/- ### Denominators in the number field -/

private theorem isIntegral_natCast' {K : Type*} [Field K] (n : ℕ) : IsIntegral ℤ (n : K) := by
  have h := isIntegral_intCast' (K := K) (n : ℤ)
  rwa [Int.cast_natCast] at h

private theorem exists_common_den {K : IntermediateField ℚ ℂ} {ι : Type*} [Fintype ι] (x : ι → K)
    (hx : ∀ i, IsAlgebraic ℚ ((x i : K) : ℂ)) :
    ∃ q : ℕ, 1 ≤ q ∧ ∀ i, IsIntegral ℤ ((q : K) * x i) := by
  classical
  choose qi h1 hint using fun i =>
    PiTower.SchneiderEngine.exists_pos_nat_mul_isIntegral (x i) (hx i)
  refine ⟨∏ i, qi i, Nat.succ_le_of_lt (Finset.prod_pos fun i _ => h1 i), fun i => ?_⟩
  have e : ((∏ i, qi i : ℕ) : K) * x i =
      ((∏ i' ∈ Finset.univ.erase i, qi i' : ℕ) : K) * ((qi i : K) * x i) := by
    rw [← Finset.mul_prod_erase Finset.univ qi (Finset.mem_univ i)]
    push_cast
    ring
  rw [e]
  exact (isIntegral_natCast' _).mul (hint i)

/- ### The inequality for one value of `u` -/

private theorem per_u_ineq {K : IntermediateField ℚ ℂ} [NumberField K] {m sr : ℕ} (v : Fin m → ℂ)
    (b : Fin sr → Fin m → K) (hb : LinearIndependent K b)
    (hrel : ∀ l, ∑ j, algebraMap K ℂ (b l j) * v j = 0)
    (rowsK : Fin m → Fin m → K) (hdet : Matrix.det (Matrix.of rowsK) ≠ 0) (q : ℕ) (hq : 1 ≤ q)
    (eD : ℕ) (Hf Bb : ℝ) (hHf : 0 ≤ Hf) (hBb : 0 ≤ Bb)
    (hintf : ∀ i j, IsIntegral ℤ ((q : K) ^ eD * rowsK i j))
    (hintb : ∀ l j, IsIntegral ℤ ((q : K) * b l j))
    (hhf : ∀ i j, NumberField.house (rowsK i j) ≤ Hf)
    (hhb : ∀ l j, NumberField.house (b l j) ≤ Bb) (Rm : ℝ)
    (hsmall : ∀ i, ‖∑ j, algebraMap K ℂ (rowsK i j) * v j‖ ≤ Rm) (j₁ : Fin m) :
    ‖v j₁‖ ≤ (q : ℝ) ^ ((m - sr) * eD + sr) *
        (((m - sr : ℕ) : ℝ) * (((m - sr + sr).factorial : ℝ) * (Hf ^ (m - sr - 1) * Bb ^ sr)) *
          Rm) *
      (((m - sr + sr).factorial : ℝ) *
        (((q : ℝ) ^ eD * Hf) ^ (m - sr) * ((q : ℝ) * Bb) ^ sr)) ^ (Module.finrank ℚ K - 1) := by
  classical
  have hsr : sr ≤ m := by
    have h := hb.fintype_card_le_finrank
    rwa [Fintype.card_fin, Module.finrank_fin_fun] at h
  obtain ⟨sel, -, hLI⟩ :=
    PiTower.Round8RowwiseLiouvilleAndExchange.exists_completion b hb rowsK hdet
  let e : Fin (m - sr) ⊕ Fin sr ≃ Fin m := finSumFinEquiv.trans (finCongr (by omega))
  let fam : Fin (m - sr) ⊕ Fin sr → Fin m → K := Sum.elim (fun i => rowsK (sel i)) b
  let N : Matrix (Fin (m - sr) ⊕ Fin sr) (Fin (m - sr) ⊕ Fin sr) K :=
    Matrix.of fun x y => fam x (e y)
  have hNdet : N.det ≠ 0 := by
    have h1 : LinearIndependent K (fun x => fam x ∘ e) :=
      hLI.map' (LinearMap.funLeft K K e) (LinearMap.ker_eq_bot.mpr
        (LinearMap.funLeft_injective_of_surjective K K e e.surjective))
    have h2 : IsUnit N := Matrix.linearIndependent_row_iff_isUnit.mp h1
    exact ((Matrix.isUnit_iff_isUnit_det N).mp h2).ne_zero
  have hmul : ∀ x, (((algebraMap K ℂ).mapMatrix N).mulVec (fun y => v (e y))) x =
      ∑ j, algebraMap K ℂ (fam x j) * v j := fun x =>
    Equiv.sum_comp e (fun j => algebraMap K ℂ (fam x j) * v j)
  have h := nf_ineq (algebraMap K ℂ) N q hq eD Hf Bb hHf hBb
    (fun i y => hintf (sel i) (e y)) (fun l y => hintb l (e y))
    (fun i y => hhf (sel i) (e y)) (fun l y => hhb l (e y)) hNdet (fun y => v (e y)) Rm
    (fun i => by rw [hmul]; exact hsmall (sel i)) (fun l => by rw [hmul]; exact hrel l)
    (e.symm j₁)
  have h' : ‖v j₁‖ = ‖(fun y => v (e y)) (e.symm j₁)‖ := by
    simp only [Equiv.apply_symm_apply]
  rw [h']
  exact h

/- ### The rank bound in terms of independent relations -/

/-- Let `f_1, …, f_m` be strict `E`-functions with rational coefficients, linearly independent
over `ℚ[X]` and solving `T y' = A y`, and let `α` be a nonzero algebraic number with `T(α) ≠ 0`
at which some `f_j` does not vanish. If `sr` linearly independent vectors over `ℚ(α)` are
relations among the values `f_j(α)`, then `m ≤ d (m - sr)`, where `d = [ℚ(α) : ℚ]`. -/
theorem siegel_shidlovskii_relation_count {m : ℕ} (f : Fin m → ℚ⟦X⟧) (hE : ∀ j, IsEFunQ (f j))
    (T : ℚ[X]) (A : Matrix (Fin m) (Fin m) ℚ[X])
    (hode : ∀ i, (T : ℚ⟦X⟧) * PowerSeries.derivative (f i) = ∑ j, (A i j : ℚ⟦X⟧) * f j)
    (hli : ∀ g : Fin m → ℚ[X], Rform f g = 0 → g = 0)
    (α : ℂ) (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0) (hTα : Polynomial.aeval α T ≠ 0)
    (j₁ : Fin m) (hv : evalC (f j₁) α ≠ 0) (sr : ℕ)
    (b : Fin sr → Fin m → IntermediateField.adjoin ℚ {α})
    (hb : LinearIndependent (IntermediateField.adjoin ℚ {α}) b)
    (hrel : ∀ l, ∑ j, algebraMap (IntermediateField.adjoin ℚ {α}) ℂ (b l j) * evalC (f j) α = 0) :
    m ≤ (minpoly ℚ α).natDegree * (m - sr) := by
  classical
  by_contra hcon
  push Not at hcon
  have hfd : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {α}) :=
    IntermediateField.adjoin.finiteDimensional hα.isIntegral
  have hnf : NumberField (IntermediateField.adjoin ℚ {α}) :=
    { to_charZero := inferInstance, to_finiteDimensional := hfd }
  have hd : Module.finrank ℚ (IntermediateField.adjoin ℚ {α}) = (minpoly ℚ α).natDegree :=
    IntermediateField.adjoin.finrank hα.isIntegral
  have hd1 : 1 ≤ (minpoly ℚ α).natDegree := minpoly.natDegree_pos hα.isIntegral
  have hm : 1 ≤ m := Fin.pos j₁
  obtain ⟨Ti, Ai, hodeZ, hTαZ⟩ := exists_int_system f T A hode α hTα
  obtain ⟨qd, L, hL, hTq, hTL, hAq, hAL⟩ := exists_bounds Ti Ai
  obtain ⟨s, hs⟩ : ∃ s, s = 2 * m + 2 * qd + 4 := ⟨_, rfl⟩
  obtain ⟨C, hC, hpade⟩ := pade_forms_pos hm f hE s (by omega)
  obtain ⟨c₀, hrows⟩ := form_rows f hE Ti Ai hodeZ qd L hL hTq hTL hAq hAL hli α hα0 hTαZ s
    (by omega) hm C hC hpade
  let θ : IntermediateField.adjoin ℚ {α} := ⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩
  have halg : ∀ x : IntermediateField.adjoin ℚ {α}, IsAlgebraic ℚ (x : ℂ) := fun x =>
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algebraMap
  obtain ⟨qa, hqa1, hqa⟩ := PiTower.SchneiderEngine.exists_pos_nat_mul_isIntegral θ hα
  obtain ⟨qb, hqb1, hqb⟩ := exists_common_den (fun p : Fin sr × Fin m => b p.1 p.2)
    (fun p => halg _)
  have hq1 : 1 ≤ qa * qb := Nat.mul_pos hqa1 hqb1
  have hqθ : IsIntegral ℤ (((qa * qb : ℕ) : IntermediateField.adjoin ℚ {α}) * θ) := by
    rw [Nat.cast_mul, mul_right_comm]
    exact hqa.mul (isIntegral_natCast' _)
  have hqbb : ∀ l j, IsIntegral ℤ (((qa * qb : ℕ) : IntermediateField.adjoin ℚ {α}) * b l j) := by
    intro l j
    rw [Nat.cast_mul, mul_assoc]
    exact (isIntegral_natCast' _).mul (hqb (l, j))
  obtain ⟨Ah, hAh⟩ : ∃ Ah : ℝ, Ah = max 1 (NumberField.house θ) := ⟨_, rfl⟩
  have hAh1 : 1 ≤ Ah := hAh ▸ le_max_left _ _
  have hAhθ : NumberField.house θ ≤ Ah := hAh ▸ le_max_right _ _
  obtain ⟨Bb, hBbdef⟩ : ∃ Bb : ℝ, Bb = ∑ l, ∑ j, NumberField.house (b l j) := ⟨_, rfl⟩
  have hBb0 : 0 ≤ Bb := hBbdef ▸
    Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun j _ => NumberField.house_nonneg _
  have hBbj : ∀ l j, NumberField.house (b l j) ≤ Bb := by
    intro l j
    have h1 := Finset.single_le_sum (f := fun j => NumberField.house (b l j))
      (fun _ _ => NumberField.house_nonneg _) (Finset.mem_univ j)
    have h2 := Finset.single_le_sum (f := fun l => ∑ j, NumberField.house (b l j))
      (fun l _ => Finset.sum_nonneg fun j _ => NumberField.house_nonneg _) (Finset.mem_univ l)
    rw [hBbdef]
    exact h1.trans h2
  have hHf0 : ∀ u, 0 ≤ HfB m s qd L C Ah u := fun u => by
    unfold HfB
    positivity
  have hper : ∀ u : ℕ, c₀ < u → ‖evalC (f j₁) α‖ * (u : ℝ) ^ (m * s * u - 4 * u) ≤
      Fb (m - sr) sr (Module.finrank ℚ (IntermediateField.adjoin ℚ {α}) - 1) (qa * qb)
        (s + 2 * qd) Bb (HfB m s qd L C Ah) (RN m s qd L C ‖α‖) u := by
    intro u hu
    obtain ⟨rowsZ, hdeg, hht, hdet, htail⟩ := hrows u hu
    have hσ : ∀ p : ℤ[X], algebraMap (IntermediateField.adjoin ℚ {α}) ℂ (Polynomial.aeval θ p) =
        Polynomial.aeval α p := fun p => (Polynomial.aeval_algebraMap_apply ℂ θ p).symm
    have hdetK : Matrix.det (Matrix.of fun i j => Polynomial.aeval θ (rowsZ i j)) ≠ 0 := by
      intro h0
      apply hdet
      have h1 := congrArg (algebraMap (IntermediateField.adjoin ℚ {α}) ℂ) h0
      rw [RingHom.map_det, map_zero] at h1
      rw [← h1]
      congr 1
      ext i j
      exact (hσ _).symm
    have h := per_u_ineq (fun j => evalC (f j) α) b hb hrel
      (fun i j => Polynomial.aeval θ (rowsZ i j)) hdetK (qa * qb) hq1 ((s + 2 * qd) * u)
      (HfB m s qd L C Ah u) Bb (hHf0 u) hBb0
      (fun i j => isIntegral_pow_mul_aeval θ _ hqθ _ _ (hdeg i j)) hqbb
      (fun i j => house_aeval_le θ Ah hAh1 hAhθ _ _ _ (hdeg i j) (hht i j)) hBbj
      (RB m s qd L C ‖α‖ u) (fun i => by simp only [hσ]; exact htail i) j₁
    rw [RB_eq] at h
    have hu0 : (0 : ℝ) < (u : ℝ) := by
      have : 0 < u := by omega
      exact_mod_cast this
    have hU : (0 : ℝ) < (u : ℝ) ^ (m * s * u - 4 * u) := pow_pos hu0 _
    rw [← le_div_iff₀ hU]
    refine h.trans (le_of_eq ?_)
    unfold Fb
    ring
  have hFgp := gp_Fb (m - sr) sr (Module.finrank ℚ (IntermediateField.adjoin ℚ {α}) - 1)
    (qa * qb) (s + 2 * qd) Bb hBb0 (gp_HfB m s qd L C Ah (zero_le_one.trans hAh1))
    (gp_RN m s qd L C ‖α‖)
  have hvpos : 0 < ‖evalC (f j₁) α‖ := norm_pos_iff.mpr hv
  rcases Nat.eq_zero_or_pos (m - sr) with ha0 | ha1
  · have h1 := hper (c₀ + 1) (Nat.lt_succ_self c₀)
    have h2 : Fb (m - sr) sr (Module.finrank ℚ (IntermediateField.adjoin ℚ {α}) - 1) (qa * qb)
        (s + 2 * qd) Bb (HfB m s qd L C Ah) (RN m s qd L C ‖α‖) (c₀ + 1) = 0 := by
      unfold Fb
      rw [ha0]
      simp
    rw [h2] at h1
    have h3 : (0 : ℝ) < ((c₀ + 1 : ℕ) : ℝ) ^ (m * s * (c₀ + 1) - 4 * (c₀ + 1)) :=
      pow_pos (by exact_mod_cast Nat.succ_pos c₀) _
    nlinarith [mul_pos hvpos h3]
  · have hexp := exp_arith m qd (m - sr) (minpoly ℚ α).natDegree s hs ha1 hd1 hcon
    rw [← hd] at hexp
    have hG := (hFgp.mul (gp_const ‖evalC (f j₁) α‖⁻¹ (inv_nonneg.mpr hvpos.le))).mono_exp
      (b := m * s - 5) (by omega)
    obtain ⟨u, hu0, -, hlt⟩ := hG.exists_lt (c₀ + 1)
    have h1 := hper u (by omega)
    have h5 : 5 ≤ m * s := by
      have : s ≤ m * s := Nat.le_mul_of_pos_left s hm
      omega
    have hUeq : (m * s - 5 + 1) * u = m * s * u - 4 * u := by
      have : m * s - 5 + 1 = m * s - 4 := by omega
      rw [this, Nat.sub_mul]
    rw [hUeq] at hlt
    have h2 : (u : ℝ) ^ (m * s * u - 4 * u) ≤
        Fb (m - sr) sr (Module.finrank ℚ (IntermediateField.adjoin ℚ {α}) - 1) (qa * qb)
          (s + 2 * qd) Bb (HfB m s qd L C Ah) (RN m s qd L C ‖α‖) u * ‖evalC (f j₁) α‖⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hvpos, mul_comm]
      exact h1
    exact absurd (h2.trans_lt hlt) (lt_irrefl _)

/- ### Node S3: the rank bound and linear independence at rational points -/

/-- **Siegel–Shidlovskii, linear form.** Let `f_1, …, f_m` be strict `E`-functions with rational
coefficients, linearly independent over `ℚ[X]` and solving `T y' = A y`, and let `α` be a nonzero
algebraic number with `T(α) ≠ 0` at which some `f_j` does not vanish. Then the values `f_j(α)`
span a space of dimension `ρ` over `ℚ(α)` with `m ≤ d ρ`, where `d = [ℚ(α) : ℚ]`. -/
theorem siegel_shidlovskii_rank {m : ℕ} (f : Fin m → ℚ⟦X⟧) (hE : ∀ j, IsEFunQ (f j))
    (T : ℚ[X]) (A : Matrix (Fin m) (Fin m) ℚ[X])
    (hode : ∀ i, (T : ℚ⟦X⟧) * PowerSeries.derivative (f i) = ∑ j, (A i j : ℚ⟦X⟧) * f j)
    (hli : ∀ g : Fin m → ℚ[X], Rform f g = 0 → g = 0)
    (α : ℂ) (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0) (hTα : Polynomial.aeval α T ≠ 0)
    (hv : ∃ j, evalC (f j) α ≠ 0) :
    m ≤ (minpoly ℚ α).natDegree *
      Module.finrank (IntermediateField.adjoin ℚ {α})
        (Submodule.span (IntermediateField.adjoin ℚ {α}) (Set.range fun j => evalC (f j) α)) := by
  classical
  obtain ⟨j₁, hj₁⟩ := hv
  let Φ : (Fin m → IntermediateField.adjoin ℚ {α}) →ₗ[IntermediateField.adjoin ℚ {α}] ℂ :=
    Fintype.linearCombination (IntermediateField.adjoin ℚ {α}) (fun j => evalC (f j) α)
  have hrange : LinearMap.range Φ =
      Submodule.span (IntermediateField.adjoin ℚ {α}) (Set.range fun j => evalC (f j) α) :=
    Fintype.range_linearCombination _ _
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rw [Module.finrank_fin_fun, hrange] at hrn
  let B := Module.finBasis (IntermediateField.adjoin ℚ {α}) (LinearMap.ker Φ)
  have hb : LinearIndependent (IntermediateField.adjoin ℚ {α})
      (fun l => ((B l : LinearMap.ker Φ) : Fin m → IntermediateField.adjoin ℚ {α})) :=
    B.linearIndependent.map' (LinearMap.ker Φ).subtype (Submodule.ker_subtype _)
  have hrel : ∀ l, ∑ j, algebraMap (IntermediateField.adjoin ℚ {α}) ℂ
      (((B l : LinearMap.ker Φ) : Fin m → IntermediateField.adjoin ℚ {α}) j) *
        evalC (f j) α = 0 := by
    intro l
    have h1 : Φ (B l : LinearMap.ker Φ) = 0 := LinearMap.mem_ker.mp (B l).2
    rw [Fintype.linearCombination_apply] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun j _ => (Algebra.smul_def _ _).symm
  have h := siegel_shidlovskii_relation_count f hE T A hode hli α hα hα0 hTα j₁ hj₁ _ _ hb hrel
  have e : m - Module.finrank (IntermediateField.adjoin ℚ {α}) (LinearMap.ker Φ) =
      Module.finrank (IntermediateField.adjoin ℚ {α})
        (Submodule.span (IntermediateField.adjoin ℚ {α})
          (Set.range fun j => evalC (f j) α)) := by omega
  rwa [e] at h

/-- **Siegel–Shidlovskii at rational points.** The values at a nonzero rational point `q` with
`T(q) ≠ 0` of linearly independent strict `E`-functions solving `T y' = A y` are linearly
independent over `ℚ`. -/
theorem siegel_shidlovskii_linear_indep_rat {m : ℕ} (f : Fin m → ℚ⟦X⟧)
    (hE : ∀ j, IsEFunQ (f j)) (T : ℚ[X]) (A : Matrix (Fin m) (Fin m) ℚ[X])
    (hode : ∀ i, (T : ℚ⟦X⟧) * PowerSeries.derivative (f i) = ∑ j, (A i j : ℚ⟦X⟧) * f j)
    (hli : ∀ g : Fin m → ℚ[X], Rform f g = 0 → g = 0)
    (q : ℚ) (hq : q ≠ 0) (hTq : T.eval q ≠ 0) (hv : ∃ j, evalC (f j) (q : ℂ) ≠ 0) :
    LinearIndependent ℚ (fun j => evalC (f j) (q : ℂ)) := by
  classical
  obtain ⟨j₁, hj₁⟩ := hv
  have hqc : (q : ℂ) = algebraMap ℚ ℂ q := (eq_ratCast (algebraMap ℚ ℂ) q).symm
  have hα : IsAlgebraic ℚ (q : ℂ) := hqc ▸ isAlgebraic_algebraMap q
  have hα0 : (q : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hq
  have hTα : Polynomial.aeval (q : ℂ) T ≠ 0 := by
    rw [hqc, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
    exact (map_ne_zero (algebraMap ℚ ℂ)).mpr hTq
  have hdeg : (minpoly ℚ (q : ℂ)).natDegree = 1 := by
    rw [hqc, minpoly.eq_X_sub_C, Polynomial.natDegree_X_sub_C]
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  push Not at hne
  obtain ⟨i₀, hi₀⟩ := hne
  have hb : LinearIndependent (IntermediateField.adjoin ℚ {(q : ℂ)})
      (fun _ : Fin 1 => fun j => algebraMap ℚ (IntermediateField.adjoin ℚ {(q : ℂ)}) (g j)) := by
    rw [linearIndependent_unique_iff]
    intro h0
    have h1 := congrFun h0 i₀
    exact hi₀ ((map_eq_zero (algebraMap ℚ (IntermediateField.adjoin ℚ {(q : ℂ)}))).mp h1)
  have hrel : ∀ _l : Fin 1, ∑ j, algebraMap (IntermediateField.adjoin ℚ {(q : ℂ)}) ℂ
      (algebraMap ℚ (IntermediateField.adjoin ℚ {(q : ℂ)}) (g j)) * evalC (f j) (q : ℂ) = 0 := by
    intro _
    rw [← hg]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← IsScalarTower.algebraMap_apply, ← Algebra.smul_def]
  have h := siegel_shidlovskii_relation_count f hE T A hode hli (q : ℂ) hα hα0 hTα j₁ hj₁ 1 _ hb hrel
  have hm : 1 ≤ m := Fin.pos j₁
  rw [hdeg] at h
  omega

/- ### Node S4: the monomial lift -/

/-- Exponent vector of the `μ`-th monomial as a finitely supported function. -/
private def tfun {r N M : ℕ} (e : Fin M ≃ {v : Fin r → ℕ // ∑ i, v i ≤ N}) (μ : Fin M) : Fin r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (e μ).1

private theorem tfun_apply {r N M : ℕ} (e : Fin M ≃ {v : Fin r → ℕ // ∑ i, v i ≤ N}) (μ : Fin M)
    (i : Fin r) : tfun e μ i = (e μ).1 i := rfl

private theorem tfun_injective {r N M : ℕ} (e : Fin M ≃ {v : Fin r → ℕ // ∑ i, v i ≤ N}) :
    Function.Injective (tfun e) := fun _ _ h =>
  e.injective (Subtype.ext (Finsupp.equivFunOnFinite.symm.injective h))

private theorem tfun_surj {r N M : ℕ} (e : Fin M ≃ {v : Fin r → ℕ // ∑ i, v i ≤ N}) (t : Fin r →₀ ℕ)
    (ht : ∑ i, t i ≤ N) : ∃ μ, tfun e μ = t := by
  refine ⟨e.symm ⟨fun i => t i, ht⟩, ?_⟩
  ext i
  rw [tfun_apply, Equiv.apply_symm_apply]

private theorem coeff_sum_monomial_of_injective {R ι σ : Type*} [CommSemiring R] [Fintype ι]
    (t : ι → (σ →₀ ℕ)) (ht : Function.Injective t) (c : ι → R) (μ : ι) :
    (∑ μ', MvPolynomial.monomial (t μ') (c μ')).coeff (t μ) = c μ := by
  classical
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single μ]
  · simp only [MvPolynomial.coeff_monomial, ↓reduceIte]
  · intro μ' _ hne
    have h' : t μ' ≠ t μ := fun h => hne (ht h)
    simp only [MvPolynomial.coeff_monomial, h', ↓reduceIte]
  · intro h
    exact absurd (Finset.mem_univ μ) h

private theorem sum_coeff_mul_values {r N M : ℕ} (e : Fin M ≃ {v : Fin r → ℕ // ∑ i, v i ≤ N})
    (w : Fin r → ℂ) (P : MvPolynomial (Fin r) ℚ) (hP : P.totalDegree ≤ N) :
    ∑ μ, algebraMap ℚ ℂ (P.coeff (tfun e μ)) * ∏ i, w i ^ (e μ).1 i =
      MvPolynomial.aeval w P := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  have h1 : ∑ μ, algebraMap ℚ ℂ (P.coeff (tfun e μ)) * ∏ i, w i ^ (e μ).1 i =
      ∑ t ∈ Finset.univ.image (tfun e), algebraMap ℚ ℂ (P.coeff t) * ∏ i, w i ^ t i := by
    rw [Finset.sum_image fun a _ b _ h => tfun_injective e h]
    rfl
  rw [h1]
  symm
  refine Finset.sum_subset (fun t ht => ?_) (fun t _ ht => ?_)
  · have hdeg : ∑ i, t i ≤ N := by
      have h2 := MvPolynomial.le_totalDegree ht
      rw [Finsupp.sum_fintype t (fun _ k => k) (fun _ => rfl)] at h2
      exact h2.trans hP
    obtain ⟨μ, hμ⟩ := tfun_surj e t hdeg
    exact Finset.mem_image.mpr ⟨μ, Finset.mem_univ _, hμ⟩
  · rw [MvPolynomial.notMem_support_iff.mp ht, map_zero, zero_mul]

private theorem monomial_forms_independent {r N M : ℕ} (f : Fin r → ℚ⟦X⟧)
    (hfun : AlgebraicIndependent ℚ[X] f) (e : Fin M ≃ {v : Fin r → ℕ // ∑ i, v i ≤ N})
    (g : Fin M → ℚ[X]) (hg : Rform (fun μ => ∏ i, f i ^ (e μ).1 i) g = 0) : g = 0 := by
  classical
  have hcoe : ∀ p : ℚ[X], algebraMap ℚ[X] ℚ⟦X⟧ p = (p : ℚ⟦X⟧) := fun p => by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.smul_def, mul_one]
    rfl
  have h1 : MvPolynomial.aeval f (∑ μ, MvPolynomial.monomial (tfun e μ) (g μ)) = 0 := by
    rw [map_sum, ← hg, Rform]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [MvPolynomial.aeval_monomial, hcoe, Finsupp.prod_fintype _ _ fun i => pow_zero _]
    rfl
  have h2 := (algebraicIndependent_iff.mp hfun) _ h1
  funext μ
  have h3 := coeff_sum_monomial_of_injective (tfun e) (tfun_injective e) g μ
  rw [h2] at h3
  simpa using h3.symm

private theorem relations_independent {K : Type*} [Field K] [Algebra ℚ K] {r N D M M₂ : ℕ}
    (hDN : D ≤ N) (e : Fin M ≃ {v : Fin r → ℕ // ∑ i, v i ≤ N})
    (e₂ : Fin M₂ ≃ {v : Fin r → ℕ // ∑ i, v i ≤ N - D}) (Q : MvPolynomial (Fin r) ℚ)
    (hQ : Q ≠ 0) (hQD : Q.totalDegree ≤ D) :
    LinearIndependent K (fun μ₂ : Fin M₂ => fun μ : Fin M =>
      algebraMap ℚ K ((Q * MvPolynomial.monomial (tfun e₂ μ₂) 1).coeff (tfun e μ))) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro lam hlam
  have hQK : MvPolynomial.map (algebraMap ℚ K) Q ≠ 0 := fun h => hQ
    (MvPolynomial.map_injective _ (algebraMap ℚ K).injective (by rw [h, map_zero]))
  have hdegR : (∑ μ₂, MvPolynomial.monomial (tfun e₂ μ₂) (lam μ₂)).totalDegree ≤ N - D := by
    refine MvPolynomial.totalDegree_finsetSum_le fun μ₂ _ => ?_
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    exact (e₂ μ₂).2
  have hmapdeg : (MvPolynomial.map (algebraMap ℚ K) Q).totalDegree ≤ D :=
    (Finset.sup_mono (MvPolynomial.support_map_subset (algebraMap ℚ K) Q)).trans hQD
  have hall : ∀ t : Fin r →₀ ℕ, (MvPolynomial.map (algebraMap ℚ K) Q *
      ∑ μ₂, MvPolynomial.monomial (tfun e₂ μ₂) (lam μ₂)).coeff t = 0 := by
    intro t
    by_cases ht : ∑ i, t i ≤ N
    · obtain ⟨μ, rfl⟩ := tfun_surj e t ht
      have h1 := congrFun hlam μ
      rw [Finset.sum_apply, Pi.zero_apply] at h1
      rw [← h1, Finset.mul_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun μ₂ _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, MvPolynomial.coeff_mul_monomial',
        MvPolynomial.coeff_mul_monomial']
      split_ifs
      · rw [MvPolynomial.coeff_map, mul_one, mul_comm]
      · rw [map_zero, mul_zero]
    · refine MvPolynomial.coeff_eq_zero_of_totalDegree_lt ?_
      have h2 : (MvPolynomial.map (algebraMap ℚ K) Q *
          ∑ μ₂, MvPolynomial.monomial (tfun e₂ μ₂) (lam μ₂)).totalDegree ≤ D + (N - D) :=
        (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hmapdeg hdegR)
      have h3 : ∑ i ∈ t.support, t i = ∑ i, t i :=
        Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi
      omega
  have hprod : MvPolynomial.map (algebraMap ℚ K) Q *
      ∑ μ₂, MvPolynomial.monomial (tfun e₂ μ₂) (lam μ₂) = 0 :=
    MvPolynomial.ext _ _ fun t => by rw [hall t]; simp
  have hR := (mul_eq_zero.mp hprod).resolve_left hQK
  intro μ₂
  have h3 := coeff_sum_monomial_of_injective (tfun e₂) (tfun_injective e₂) lam μ₂
  rw [hR] at h3
  simpa using h3.symm

/-- **Siegel–Shidlovskii theorem (1959)** for strict `E`-functions with rational coefficients.
If `f_1, …, f_r` solve `T f' = b + A f` and are algebraically independent over `ℚ[X]`, then for
every nonzero algebraic `α` with `T(α) ≠ 0` the values `f_1(α), …, f_r(α)` are algebraically
independent over `ℚ`. -/
theorem siegel_shidlovskii_alg_indep {r : ℕ} (f : Fin r → ℚ⟦X⟧) (hE : ∀ i, IsEFunQ (f i))
    (T : ℚ[X]) (A : Matrix (Fin r) (Fin r) ℚ[X]) (b : Fin r → ℚ[X])
    (hode : ∀ i, (T : ℚ⟦X⟧) * PowerSeries.derivative (f i) =
      (b i : ℚ⟦X⟧) + ∑ j, (A i j : ℚ⟦X⟧) * f j)
    (hfun : AlgebraicIndependent ℚ[X] f)
    (α : ℂ) (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0) (hTα : Polynomial.aeval α T ≠ 0) :
    AlgebraicIndependent ℚ (fun i => evalC (f i) α) := by
  classical
  rw [algebraicIndependent_iff]
  intro Q hQ0
  by_contra hQ
  have hconst : ∀ c : ℚ, Q ≠ MvPolynomial.C c := by
    intro c hc
    rw [hc, MvPolynomial.aeval_C] at hQ0
    have hc0 : c = 0 := (map_eq_zero (algebraMap ℚ ℂ)).mp hQ0
    exact hQ (by rw [hc, hc0, map_zero])
  have hr : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · subst h0
      exact absurd (MvPolynomial.eq_C_of_isEmpty Q) (hconst _)
    · exact h0
  have hD : 1 ≤ Q.totalDegree := by
    rcases Nat.eq_zero_or_pos Q.totalDegree with h0 | h0
    · exact absurd (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0) (hconst _)
    · exact h0
  have hd1 : 1 ≤ (minpoly ℚ α).natDegree := minpoly.natDegree_pos hα.isIntegral
  obtain ⟨d, hd⟩ : ∃ d, d = (minpoly ℚ α).natDegree := ⟨_, rfl⟩
  obtain ⟨D, hDdef⟩ : ∃ D, D = Q.totalDegree := ⟨_, rfl⟩
  rw [← hd] at hd1
  rw [← hDdef] at hD
  have hDN : D ≤ d * D * r := by
    calc D = 1 * D * 1 := by ring
      _ ≤ d * D * r := Nat.mul_le_mul (Nat.mul_le_mul_right D hd1) hr
  obtain ⟨M, e, AN, hodeN⟩ :=
    PiTower.Round8MonomialSystemAndCount.monomial_system f T A b hode (d * D * r)
  obtain ⟨M₂, e₂, -, -⟩ :=
    PiTower.Round8MonomialSystemAndCount.monomial_system f T A b hode (d * D * r - D)
  have hM : M = (d * D * r + r).choose r := by
    rw [← PiTower.Round8MonomialSystemAndCount.nat_card_monomials_le r (d * D * r),
      ← Nat.card_congr e, Nat.card_fin]
  have hM₂ : M₂ = (d * D * r - D + r).choose r := by
    rw [← PiTower.Round8MonomialSystemAndCount.nat_card_monomials_le r (d * D * r - D),
      ← Nat.card_congr e₂, Nat.card_fin]
  have hEF : ∀ μ, IsEFunQ (∏ i, f i ^ (e μ).1 i) := fun μ =>
    PiTower.Round8EFunAlgebra.IsEFunQ.prod_pow hE _
  have hval : ∀ μ, evalC (∏ i, f i ^ (e μ).1 i) α = ∏ i, evalC (f i) α ^ (e μ).1 i := fun μ =>
    PiTower.Round8EFunAlgebra.evalC_prod_pow hE _ α
  have hv0 : evalC (∏ i, f i ^ (e (e.symm ⟨0, by simp⟩)).1 i) α ≠ 0 := by
    rw [hval, Equiv.apply_symm_apply]
    simp
  have hrel : ∀ μ₂ : Fin M₂, ∑ μ, algebraMap (IntermediateField.adjoin ℚ {α}) ℂ
      (algebraMap ℚ (IntermediateField.adjoin ℚ {α})
        ((Q * MvPolynomial.monomial (tfun e₂ μ₂) 1).coeff (tfun e μ))) *
          evalC (∏ i, f i ^ (e μ).1 i) α = 0 := by
    intro μ₂
    have hdeg : (Q * MvPolynomial.monomial (tfun e₂ μ₂) (1 : ℚ)).totalDegree ≤ d * D * r := by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h1 : (MvPolynomial.monomial (tfun e₂ μ₂) (1 : ℚ)).totalDegree ≤ d * D * r - D := by
        refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
        rw [Finsupp.sum_fintype _ _ fun _ => rfl]
        exact (e₂ μ₂).2
      omega
    have h2 := sum_coeff_mul_values e (fun i => evalC (f i) α) _ hdeg
    rw [map_mul, hQ0, zero_mul] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [hval, ← IsScalarTower.algebraMap_apply]
  have h := siegel_shidlovskii_relation_count (fun μ => ∏ i, f i ^ (e μ).1 i) hEF T AN hodeN
    (monomial_forms_independent f hfun e) α hα hα0 hTα _ hv0 M₂ _
    (relations_independent hDN e e₂ Q hQ hDdef.ge) hrel
  have hcount := PiTower.Round8MonomialSystemAndCount.monomial_count r D d hr hD hd1
  rw [← hM, ← hM₂] at hcount
  rw [← hd] at h
  omega

/- ### Target A: Siegel's theorem on Bessel values -/

open PiTower.Round8BesselEFunAndCorollaries in
/-- **Siegel (1929).** For every nonzero algebraic number `α`, the values `J_0(α)` and `J_1(α)`
of the Bessel functions are algebraically independent over `ℚ`. -/
theorem siegel_1929_bessel_algIndep :
    ∀ α : ℂ, α ≠ 0 → IsAlgebraic ℚ α →
      AlgebraicIndependent ℚ
        (Matrix.vecCons (Complex.besselJ 0 α)
          (Matrix.vecCons (Complex.besselJ 1 α) Matrix.vecEmpty)) := by
  intro α hα0 hα
  have h := siegel_shidlovskii_alg_indep bG isEFunQ_bG Polynomial.X bA2 0 bessel_pair_ode
    bG_algIndep α hα hα0 (by simpa using hα0)
  apply algebraicIndependent_neg_snd
  have e : (fun i : Fin 2 => evalC (bG i) α) =
      fun i : Fin 2 => if i = 0 then Complex.besselJ 0 α else -Complex.besselJ 1 α := by
    funext i
    fin_cases i
    · exact evalC_bG_zero α
    · exact evalC_bG_one α
  rwa [e] at h

/-- `J_0(α)` is transcendental for every nonzero algebraic `α`. -/
theorem transcendental_besselJ_zero_of_isAlgebraic_ne_zero (α : ℂ) (hα0 : α ≠ 0)
    (hα : IsAlgebraic ℚ α) : Transcendental ℚ (Complex.besselJ 0 α) :=
  (siegel_1929_bessel_algIndep α hα0 hα).transcendental 0

/-- `J_1(α)` is transcendental for every nonzero algebraic `α`. -/
theorem transcendental_besselJ_one_of_isAlgebraic_ne_zero (α : ℂ) (hα0 : α ≠ 0)
    (hα : IsAlgebraic ℚ α) : Transcendental ℚ (Complex.besselJ 1 α) :=
  (siegel_1929_bessel_algIndep α hα0 hα).transcendental 1

/-- The ratio `J_1(α) / J_0(α)` is transcendental for every nonzero algebraic `α`. -/
theorem transcendental_besselJ_ratio_of_isAlgebraic_ne_zero (α : ℂ) (hα0 : α ≠ 0)
    (hα : IsAlgebraic ℚ α) :
    Transcendental ℚ (Complex.besselJ 1 α / Complex.besselJ 0 α) :=
  PiTower.Round8BesselEFunAndCorollaries.transcendental_besselJ_ratio_of_algIndep α
    (siegel_1929_bessel_algIndep α hα0 hα)

/-- `J_n(α)` is transcendental for every natural number `n` and every nonzero algebraic `α`. -/
theorem transcendental_besselJ_nat_of_isAlgebraic_ne_zero (n : ℕ) (α : ℂ) (hα0 : α ≠ 0)
    (hα : IsAlgebraic ℚ α) : Transcendental ℚ (Complex.besselJ n α) :=
  PiTower.Round8BesselEFunAndCorollaries.transcendental_besselJ_nat_of_algIndep n α hα0 hα
    (siegel_1929_bessel_algIndep α hα0 hα)

/-- Real form of Siegel's theorem: for every nonzero real algebraic `x`, the real numbers
`J_0(x)` and `J_1(x)` are algebraically independent over `ℚ`. -/
theorem siegel_1929_bessel_real_algIndep (x : ℝ) (hx0 : x ≠ 0) (hx : IsAlgebraic ℚ x) :
    AlgebraicIndependent ℚ
      (Matrix.vecCons (Complex.besselJ 0 (x : ℂ)).re
        (Matrix.vecCons (Complex.besselJ 1 (x : ℂ)).re Matrix.vecEmpty)) :=
  PiTower.Round8BesselEFunAndCorollaries.bessel_real_algIndep_of_algIndep x
    (siegel_1929_bessel_algIndep (x : ℂ) (Complex.ofReal_ne_zero.mpr hx0)
      (hx.algebraMap (A := ℂ)))

/- ### Control -/

open PiTower.Round8BesselEFunAndCorollaries in
/-- True negative: the point `α = 0` must be excluded in `siegel_shidlovskii_alg_indep`. For the
Bessel pair `(J_0, J_0')` with `T = X`, the values at `0` are `1` and `0`, which are not
algebraically independent. At this witness both hypotheses on the point fail (`α ≠ 0` and
`T(α) ≠ 0`, since `T(0) = 0`), so it does not separate the two. -/
theorem o3_siegel_shidlovskii_needs_ne_zero :
    ¬ AlgebraicIndependent ℚ (fun i => evalC (bG i) 0) := by
  intro h
  apply o3_bessel_algIndep_needs_ne_zero
  apply algebraicIndependent_neg_snd
  have e : (fun i : Fin 2 => evalC (bG i) 0) =
      fun i : Fin 2 => if i = 0 then Complex.besselJ 0 0 else -Complex.besselJ 1 0 := by
    funext i
    fin_cases i
    · exact evalC_bG_zero 0
    · exact evalC_bG_one 0
  rwa [e] at h

end

end PiTower.Staging.W28S34SiegelShidlovskiiAndBessel
