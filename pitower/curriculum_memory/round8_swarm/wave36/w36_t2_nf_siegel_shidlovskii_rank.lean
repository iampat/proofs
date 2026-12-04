import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.NumberField.House
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PiTower.Verified.Round8DopHeightsAndTails
import PiTower.Verified.Round8NfDopHousesAndTails
import PiTower.Verified.Round8NfEFunAlgebra
import PiTower.Verified.Round8NfMonomialAndBaseChange
import PiTower.Verified.Round8NfSiegelAndPade
import PiTower.Verified.Round8RowwiseLiouvilleAndExchange
import PiTower.Verified.Round8ShidlovskiiLemma
import PiTower.Verified.ZeroEstimateGaGm3TwoVar

/-
# Siegel-Shidlovskii over a number field: the relation count and the rank form

Staging module for Strike 7, leaf W36-T2.

Scope. `E`-functions in the strict sense with coefficients in a number field `K` (`IsEFunK`),
values through an embedding `φ : K →+* ℂ` at a point `a` of `K`.

Main results.
* `siegel_shidlovskii_relation_count_K`: let `a ≠ 0` in `K` with `T(a) ≠ 0`. If `sr` vectors over
  `K`, linearly independent, are relations among the values at `a` of `m` strict `E`-functions
  that are linearly independent over `K[X]`, solve `T y' = A y` and do not all vanish at `a`, then
  `m ≤ [K:ℚ] (m - sr)`.
* `siegel_shidlovskii_rank_K`: the values span a space of dimension `ρ` over `φ(K)` with
  `m ≤ [K:ℚ] ρ`.

Proof of the relation count. It is the proof of
`Round8SiegelShidlovskiiAndBessel.siegel_shidlovskii_relation_count` with `ℚ(α)` replaced by `K`
and integer polynomials replaced by polynomials over `𝓞 K`. Clear the denominators of `(T, A)`
(`exists_integral_multiple_system`). For `n = s u` take the auxiliary forms over `𝓞 K`
(`siegel_pade_forms_K`) vanishing to order `m n - u`; Shidlovskii's lemma, applied over `K` at the
point `a`, gives `m` of their first `2u` iterates whose values at `a` are linearly independent,
and `iterate_Dop_house` bounds their houses. Complete the `sr` relation vectors by `m - sr` of
these rows to a nonsingular matrix over `K`. By Cramer's rule its determinant, times a nonzero
value `f_j(a)`, is a combination of cofactors and of the small numbers `R_k(a)`; the row-wise
Liouville inequality in `K` bounds the determinant from below. With form rows of house `H`, the
two bounds give `1 ≤ G^u H^([K:ℚ] (m - sr) - 1) R`, where `H ≈ u^((s + 2) u)` and
`R ≈ u^((s + 2 q) u) / u^((m s - 4) u)`. If `[K:ℚ] (m - sr) < m`, the choice `s = 2 m + 2 q + 4`
makes the right-hand side tend to `0`.

The small side uses the embedding `φ` only: the tails are bounded through
`norm_evalK_le_of_coeff_le` and `coeff_iterate_T_derivative_le_complex`, with
`map_iterate_T_derivative` between them.

The growth calculus `GP`, the Cramer and Liouville steps and the bounds `HcB`, `RB`, `RN`, `HfB`,
`Fb` are copies of the internal declarations of `Round8SiegelShidlovskiiAndBessel` with the same
names.
-/

namespace PiTower.Staging.W36T2NfSiegelShidlovskiiRank

noncomputable section

open scoped Polynomial PowerSeries NumberField
open NumberField
open PiTower.Round8ShidlovskiiLemma (Dop Rform)
open PiTower.Round8NfEFunAlgebra (evalK IsEFunK)

/- ### An elementary bound for powers, and the growth calculus `G^u · u^(a u)` -/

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

/- ### Cramer's rule with one small column, against the Liouville inequality -/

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

/- ### The bounds as functions of `u` -/

/-- Bound for the coefficients of the first `2u` iterates of a Pade form of degree `s u`. -/
private def HcB (m s qd L C u : ℕ) : ℕ :=
  (s * u).factorial * C ^ (s * u) * ((qd + 1) * L * (s + 2 * qd + m) * u) ^ (2 * u)

/-- Bound for the values at a point of modulus `x` of the first `2u` iterated forms. -/
private def RB (m s qd L C : ℕ) (x : ℝ) (u : ℕ) : ℝ :=
  (((s * u).factorial : ℝ) * (C : ℝ) ^ (s * u) * ((L * (qd + 1) * C : ℕ) : ℝ) ^ (2 * u) *
      ((2 * qd * u).factorial : ℝ) * 2 ^ ((2 + 2 * qd) * u)) *
    (max 1 (((2 * C : ℕ) : ℝ) * x)) ^ (m * s * u) / (u : ℝ) ^ (m * s * u - 4 * u) *
      Real.exp (((2 * C : ℕ) : ℝ) * x)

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

/- ### Integrality and denominators in the number field -/

private theorem isIntegral_intCast' {K : Type*} [Field K] (z : ℤ) : IsIntegral ℤ (z : K) := by
  have h : IsIntegral ℤ (algebraMap ℤ K z) := isIntegral_algebraMap
  rwa [eq_intCast] at h

private theorem isIntegral_natCast' {K : Type*} [Field K] (n : ℕ) : IsIntegral ℤ (n : K) := by
  have h := isIntegral_intCast' (K := K) (n : ℤ)
  rwa [Int.cast_natCast] at h

private theorem exists_pos_nat_mul_isIntegral_K {K : Type*} [Field K] [NumberField K] (x : K) :
    ∃ d : ℕ, 0 < d ∧ IsIntegral ℤ ((d : K) * x) := by
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors ℤ) x hx
  have hm_ne : (m : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero m
  have hmx : IsIntegral ℤ (((m : ℤ) : K) * x) := by
    simpa [Submonoid.smul_def, zsmul_eq_mul] using hm
  refine ⟨(m : ℤ).natAbs, Int.natAbs_pos.mpr hm_ne, ?_⟩
  rcases Int.natAbs_eq (m : ℤ) with h | h
  · have hcast : (((m : ℤ).natAbs : ℕ) : K) = ((m : ℤ) : K) := by
      rw [← Int.cast_natCast, h.symm]
    rwa [hcast]
  · have h1 : (((m : ℤ).natAbs : ℕ) : ℤ) = -(m : ℤ) := by omega
    have hcast : (((m : ℤ).natAbs : ℕ) : K) = -((m : ℤ) : K) := by
      rw [← Int.cast_natCast, h1, Int.cast_neg]
    rw [hcast, neg_mul]
    exact hmx.neg

private theorem exists_common_den {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
    (x : ι → K) : ∃ q : ℕ, 1 ≤ q ∧ ∀ i, IsIntegral ℤ ((q : K) * x i) := by
  classical
  choose qi h1 hint using fun i => exists_pos_nat_mul_isIntegral_K (x i)
  refine ⟨∏ i, qi i, Nat.succ_le_of_lt (Finset.prod_pos fun i _ => h1 i), fun i => ?_⟩
  have e : ((∏ i, qi i : ℕ) : K) * x i =
      ((∏ i' ∈ Finset.univ.erase i, qi i' : ℕ) : K) * ((qi i : K) * x i) := by
    rw [← Finset.mul_prod_erase Finset.univ qi (Finset.mem_univ i)]
    push_cast
    ring
  rw [e]
  exact (isIntegral_natCast' _).mul (hint i)

/- ### Houses of coefficients and of values at a point of `K` -/

private theorem house_zero_K {K : Type*} [Field K] [NumberField K] : house (0 : K) = 0 := by
  have h := house_intCast (K := K) 0
  simpa using h

private theorem house_coeff_le_len {K : Type*} [Field K] [NumberField K] (p : (𝓞 K)[X]) (l : ℕ) :
    house (algebraMap (𝓞 K) K (p.coeff l)) ≤
      ∑ k ∈ p.support, house (algebraMap (𝓞 K) K (p.coeff k)) := by
  by_cases hl : l ∈ p.support
  · exact Finset.single_le_sum (f := fun k => house (algebraMap (𝓞 K) K (p.coeff k)))
      (fun _ _ => house_nonneg _) hl
  · rw [Polynomial.notMem_support_iff.mp hl, map_zero, house_zero_K]
    exact Finset.sum_nonneg fun _ _ => house_nonneg _

private theorem exists_bounds {K : Type*} [Field K] [NumberField K] {m : ℕ} (Ti : (𝓞 K)[X])
    (Ai : Matrix (Fin m) (Fin m) (𝓞 K)[X]) :
    ∃ qd L : ℕ, 1 ≤ L ∧ Ti.natDegree ≤ qd ∧
      (∀ l, house (algebraMap (𝓞 K) K (Ti.coeff l)) ≤ (L : ℝ)) ∧
      (∀ i j, (Ai i j).natDegree ≤ qd) ∧
      ∀ i j l, house (algebraMap (𝓞 K) K ((Ai i j).coeff l)) ≤ (L : ℝ) := by
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ k ∈ Ti.support, house (algebraMap (𝓞 K) K (Ti.coeff k)) +
      ∑ i, ∑ j, ∑ k ∈ (Ai i j).support, house (algebraMap (𝓞 K) K ((Ai i j).coeff k)) := ⟨_, rfl⟩
  have hlen0 : ∀ p : (𝓞 K)[X], 0 ≤ ∑ k ∈ p.support, house (algebraMap (𝓞 K) K (p.coeff k)) :=
    fun p => Finset.sum_nonneg fun _ _ => house_nonneg _
  have hA0 : 0 ≤ ∑ i, ∑ j, ∑ k ∈ (Ai i j).support,
      house (algebraMap (𝓞 K) K ((Ai i j).coeff k)) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hlen0 _
  have hSL : S ≤ ((1 + ⌈S⌉₊ : ℕ) : ℝ) := by
    have h1 := Nat.le_ceil S
    push_cast
    linarith
  refine ⟨Ti.natDegree + ∑ i, ∑ j, (Ai i j).natDegree, 1 + ⌈S⌉₊, by omega, Nat.le_add_right _ _,
    fun l => ?_, fun i j => ?_, fun i j l => ?_⟩
  · refine ((house_coeff_le_len Ti l).trans ?_).trans hSL
    rw [hS]
    linarith
  · have h1 := Finset.single_le_sum (f := fun j => (Ai i j).natDegree)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have h2 := Finset.single_le_sum (f := fun i => ∑ j, (Ai i j).natDegree)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact (h1.trans h2).trans (Nat.le_add_left _ _)
  · refine ((house_coeff_le_len (Ai i j) l).trans ?_).trans hSL
    have h1 := Finset.single_le_sum
      (f := fun j => ∑ k ∈ (Ai i j).support, house (algebraMap (𝓞 K) K ((Ai i j).coeff k)))
      (fun j _ => hlen0 _) (Finset.mem_univ j)
    have h2 := Finset.single_le_sum
      (f := fun i => ∑ j, ∑ k ∈ (Ai i j).support, house (algebraMap (𝓞 K) K ((Ai i j).coeff k)))
      (fun i _ => Finset.sum_nonneg fun j _ => hlen0 _) (Finset.mem_univ i)
    rw [hS]
    linarith [hlen0 Ti]

private theorem isIntegral_pow_mul_eval {K : Type*} [Field K] [NumberField K] (θ : K) (q : ℕ)
    (hq : IsIntegral ℤ ((q : K) * θ)) (p : (𝓞 K)[X]) (D : ℕ) (hD : p.natDegree ≤ D) :
    IsIntegral ℤ ((q : K) ^ D * (p.map (algebraMap (𝓞 K) K)).eval θ) := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le ((Polynomial.natDegree_map_le).trans hD)),
    Finset.mul_sum]
  refine IsIntegral.sum _ fun l hl => ?_
  have hl' : l ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have e : (q : K) ^ D * ((p.map (algebraMap (𝓞 K) K)).coeff l * θ ^ l) =
      algebraMap (𝓞 K) K (p.coeff l) * ((q : K) ^ (D - l) * ((q : K) * θ) ^ l) := by
    rw [Polynomial.coeff_map, mul_pow, ← pow_sub_mul_pow (q : K) hl']
    ring
  rw [e]
  exact (RingOfIntegers.isIntegral_coe _).mul (((isIntegral_natCast' _).pow _).mul (hq.pow _))

private theorem house_eval_le {K : Type*} [Field K] [NumberField K] (θ : K) (Ah : ℝ)
    (hAh1 : 1 ≤ Ah) (hAh : house θ ≤ Ah) (p : (𝓞 K)[X]) (D Hc : ℕ) (hD : p.natDegree ≤ D)
    (hc : ∀ l, house (algebraMap (𝓞 K) K (p.coeff l)) ≤ (Hc : ℝ)) :
    house ((p.map (algebraMap (𝓞 K) K)).eval θ) ≤ ((D : ℝ) + 1) * Hc * Ah ^ D := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le ((Polynomial.natDegree_map_le).trans hD))]
  refine (house_sum_le_sum_house _ _).trans ?_
  have hterm : ∀ l ∈ Finset.range (D + 1),
      house ((p.map (algebraMap (𝓞 K) K)).coeff l * θ ^ l) ≤ (Hc : ℝ) * Ah ^ D := by
    intro l hl
    have hl' : l ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    refine (house_mul_le _ _).trans ?_
    rw [Polynomial.coeff_map, house_pow]
    have h2 : house θ ^ l ≤ Ah ^ D :=
      (pow_le_pow_left₀ (house_nonneg θ) hAh l).trans (pow_le_pow_right₀ hAh1 hl')
    exact mul_le_mul (hc l) h2 (pow_nonneg (house_nonneg θ) l) (Nat.cast_nonneg _)
  calc ∑ l ∈ Finset.range (D + 1), house ((p.map (algebraMap (𝓞 K) K)).coeff l * θ ^ l)
      ≤ ∑ _l ∈ Finset.range (D + 1), (Hc : ℝ) * Ah ^ D := Finset.sum_le_sum hterm
    _ = ((D : ℝ) + 1) * Hc * Ah ^ D := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

/- ### The analytic tail of an iterated form, through one embedding -/

private theorem tail_bound {K : Type*} [Field K] (φ : K →+* ℂ) (T : K[X]) (qd L : ℕ)
    (hTq : T.natDegree ≤ qd) (hTL : ∀ l, ‖φ (T.coeff l)‖ ≤ (L : ℝ)) (ψ : K⟦X⟧) (B : ℝ)
    (hB : 0 ≤ B) (C : ℕ) (hC : 1 ≤ C)
    (hψ : ∀ ν : ℕ, ‖φ (PowerSeries.coeff ν ψ)‖ ≤ B * (C : ℝ) ^ ν / (ν.factorial : ℝ)) (k ν₀ : ℕ)
    (hvan : (PowerSeries.X : K⟦X⟧) ^ ν₀ ∣
      (fun χ : K⟦X⟧ => (T : K⟦X⟧) * PowerSeries.derivative χ)^[k] ψ) (z : ℂ) :
    ‖evalK φ ((fun χ : K⟦X⟧ => (T : K⟦X⟧) * PowerSeries.derivative χ)^[k] ψ) z‖ ≤
      (B * ((L * (qd + 1) * C : ℕ) : ℝ) ^ k * ((qd * k).factorial : ℝ) * 2 ^ (k + qd * k)) *
        (((2 * C : ℕ) : ℝ) * ‖z‖) ^ ν₀ / (ν₀.factorial : ℝ) *
          Real.exp (((2 * C : ℕ) : ℝ) * ‖z‖) := by
  refine PiTower.Round8NfEFunAlgebra.norm_evalK_le_of_coeff_le φ _ _
    (mul_nonneg (mul_nonneg (mul_nonneg hB (by positivity)) (by positivity)) (by positivity))
    (2 * C) ν₀ hvan (fun ν => ?_) z
  have hmap : φ (PowerSeries.coeff ν
        ((fun χ : K⟦X⟧ => (T : K⟦X⟧) * PowerSeries.derivative χ)^[k] ψ)) =
      PowerSeries.coeff ν ((fun χ : ℂ⟦X⟧ => ((T.map φ : ℂ[X]) : ℂ⟦X⟧) *
        PowerSeries.derivative χ)^[k] (PowerSeries.map φ ψ)) := by
    rw [← PiTower.Round8NfMonomialAndBaseChange.map_iterate_T_derivative, PowerSeries.coeff_map]
  rw [hmap]
  have h1 := PiTower.Round8NfDopHousesAndTails.coeff_iterate_T_derivative_le_complex (T.map φ)
    qd L ((Polynomial.natDegree_map_le).trans hTq)
    (fun l => by rw [Polynomial.coeff_map]; exact hTL l) (PowerSeries.map φ ψ) B hB C hC
    (fun ν => by rw [PowerSeries.coeff_map]; exact hψ ν) k ν
  have h2 : (((ν + k : ℕ) : ℝ)) ^ (qd * k) ≤
      ((qd * k).factorial : ℝ) * 2 ^ (ν + k + qd * k) := by
    exact_mod_cast pow_le_factorial_mul_two_pow (ν + k) (qd * k)
  have hν : (0 : ℝ) < (ν.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos ν
  refine h1.trans (div_le_div_of_nonneg_right ?_ hν.le)
  have h4 : (0 : ℝ) ≤ B * ((L * (qd + 1) * C : ℕ) : ℝ) ^ k := mul_nonneg hB (by positivity)
  calc B * ((L * (qd + 1) * C : ℕ) : ℝ) ^ k * ((ν + k : ℕ) : ℝ) ^ (qd * k) * (C : ℝ) ^ ν
      ≤ B * ((L * (qd + 1) * C : ℕ) : ℝ) ^ k *
          (((qd * k).factorial : ℝ) * 2 ^ (ν + k + qd * k)) * (C : ℝ) ^ ν :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 h4) (by positivity)
    _ = (B * ((L * (qd + 1) * C : ℕ) : ℝ) ^ k * ((qd * k).factorial : ℝ) *
          2 ^ (k + qd * k)) * ((2 * C : ℕ) : ℝ) ^ ν := by
        push_cast
        rw [mul_pow, pow_add, pow_add, pow_add]
        ring

/- ### The auxiliary forms and their iterates at the point `a` -/

private theorem pade_forms_pos {K : Type*} [Field K] [NumberField K] {m : ℕ} (hm : 1 ≤ m)
    (f : Fin m → K⟦X⟧) (hE : ∀ j, IsEFunK (f j)) (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ u : ℕ, 1 ≤ u → ∃ P : Fin m → (𝓞 K)[X], P ≠ 0 ∧
      (∀ j, (P j).natDegree ≤ s * u) ∧
      (∀ j l, house (algebraMap (𝓞 K) K ((P j).coeff l)) ≤
        (((s * u).factorial * C ^ (s * u) : ℕ) : ℝ)) ∧
      (PowerSeries.X : K⟦X⟧) ^ (m * (s * u) - u) ∣
        Rform f (fun j => (P j).map (algebraMap (𝓞 K) K)) ∧
      ∀ ν : ℕ, house (PowerSeries.coeff ν (Rform f (fun j => (P j).map (algebraMap (𝓞 K) K)))) ≤
        (((s * u).factorial : ℝ) * (C : ℝ) ^ (s * u)) * (C : ℝ) ^ ν / (ν.factorial : ℝ) := by
  obtain ⟨C, hC⟩ := PiTower.Round8NfSiegelAndPade.siegel_pade_forms_K hm f hE s hs
  refine ⟨C + 1, Nat.le_add_left 1 C, fun u hu => ?_⟩
  obtain ⟨P, hP0, hdeg, hht, hvan, htail⟩ := hC u hu
  have hCC : (C : ℝ) ≤ ((C + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ C
  refine ⟨P, hP0, hdeg, fun j l => (hht j l).trans ?_, hvan, fun ν => (htail ν).trans ?_⟩
  · have h1 : (s * u).factorial * C ^ (s * u) ≤ (s * u).factorial * (C + 1) ^ (s * u) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ C) _)
    exact_mod_cast h1
  · have hν : (0 : ℝ) < (ν.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos ν
    refine div_le_div_of_nonneg_right ?_ hν.le
    rw [mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg C) hCC _)
      (Nat.cast_nonneg _)

private theorem form_rows {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ) {m : ℕ}
    (f : Fin m → K⟦X⟧) (hE : ∀ j, IsEFunK (f j))
    (Ti : (𝓞 K)[X]) (Ai : Matrix (Fin m) (Fin m) (𝓞 K)[X])
    (hodeZ : ∀ i, ((Ti.map (algebraMap (𝓞 K) K) : K[X]) : K⟦X⟧) * PowerSeries.derivative (f i) =
      ∑ j, (((Ai.map (Polynomial.map (algebraMap (𝓞 K) K))) i j : K[X]) : K⟦X⟧) * f j)
    (qd L : ℕ) (hL : 1 ≤ L) (hTq : Ti.natDegree ≤ qd)
    (hTL : ∀ l, house (algebraMap (𝓞 K) K (Ti.coeff l)) ≤ (L : ℝ))
    (hAq : ∀ i j, (Ai i j).natDegree ≤ qd)
    (hAL : ∀ i j l, house (algebraMap (𝓞 K) K ((Ai i j).coeff l)) ≤ (L : ℝ))
    (hli : ∀ g : Fin m → K[X], Rform f g = 0 → g = 0)
    (a : K) (ha0 : a ≠ 0) (hTa : (Ti.map (algebraMap (𝓞 K) K)).eval a ≠ 0)
    (s : ℕ) (hs : 4 ≤ s) (hm : 1 ≤ m) (C : ℕ) (hC : 1 ≤ C)
    (hpade : ∀ u : ℕ, 1 ≤ u → ∃ P : Fin m → (𝓞 K)[X], P ≠ 0 ∧
      (∀ j, (P j).natDegree ≤ s * u) ∧
      (∀ j l, house (algebraMap (𝓞 K) K ((P j).coeff l)) ≤
        (((s * u).factorial * C ^ (s * u) : ℕ) : ℝ)) ∧
      (PowerSeries.X : K⟦X⟧) ^ (m * (s * u) - u) ∣
        Rform f (fun j => (P j).map (algebraMap (𝓞 K) K)) ∧
      ∀ ν : ℕ, house (PowerSeries.coeff ν (Rform f (fun j => (P j).map (algebraMap (𝓞 K) K)))) ≤
        (((s * u).factorial : ℝ) * (C : ℝ) ^ (s * u)) * (C : ℝ) ^ ν / (ν.factorial : ℝ)) :
    ∃ c₀ : ℕ, ∀ u : ℕ, c₀ < u → ∃ rowsZ : Fin m → Fin m → (𝓞 K)[X],
      (∀ i j, (rowsZ i j).natDegree ≤ (s + 2 * qd) * u) ∧
      (∀ i j l, house (algebraMap (𝓞 K) K ((rowsZ i j).coeff l)) ≤
        ((HcB m s qd L C u : ℕ) : ℝ)) ∧
      Matrix.det (Matrix.of fun i j => ((rowsZ i j).map (algebraMap (𝓞 K) K)).eval a) ≠ 0 ∧
      ∀ i, ‖∑ j, φ (((rowsZ i j).map (algebraMap (𝓞 K) K)).eval a) * evalK φ (f j) (φ a)‖ ≤
        RB m s qd L C ‖φ a‖ u := by
  obtain ⟨c₀, hsh⟩ := PiTower.Round8ShidlovskiiLemma.shidlovskii_lemma
    (Ti.map (algebraMap (𝓞 K) K)) (Ai.map (Polynomial.map (algebraMap (𝓞 K) K))) f hodeZ hli a
    ha0 hTa
  refine ⟨c₀, fun u hu => ?_⟩
  have hu1 : 1 ≤ u := by omega
  obtain ⟨P, hP0, hdeg, hht, hvan, htail⟩ := hpade u hu1
  have h4u : 4 * u ≤ s * u := Nat.mul_le_mul_right u hs
  have hsm : s * u ≤ m * (s * u) := Nat.le_mul_of_pos_left _ hm
  have hPK0 : (fun j => (P j).map (algebraMap (𝓞 K) K)) ≠ 0 := by
    intro h
    apply hP0
    funext j
    have h1 := congrFun h j
    rw [Pi.zero_apply] at h1
    exact Polynomial.map_injective _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)
      (by rw [h1]; exact (Polynomial.map_zero _).symm)
  have harith : (m - 1) * (s * u) + c₀ < m * (s * u) - u := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.succ_mul]
    omega
  obtain ⟨-, κ, hκ, hdet⟩ := hsh (s * u) _ hPK0
    (fun j => (Polynomial.natDegree_map_le).trans (hdeg j))
    (m * (s * u) - u) u hvan harith (by omega)
  have hκ2 : ∀ i, κ i ≤ 2 * u := fun i => (hκ i).trans (by omega)
  have hH := fun k => PiTower.Round8NfDopHousesAndTails.iterate_Dop_house Ti Ai qd L hTq hTL
    hAq hAL P (s * u) (((s * u).factorial * C ^ (s * u) : ℕ) : ℝ) hdeg hht k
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
  · have hent : (Matrix.of fun i j => ((Pk (κ i) j).map (algebraMap (𝓞 K) K)).eval a) =
        Matrix.of fun (i j : Fin m) => Polynomial.eval a
          ((Dop (Ti.map (algebraMap (𝓞 K) K))
            (Ai.map (Polynomial.map (algebraMap (𝓞 K) K))))^[κ i]
            (fun j => (P j).map (algebraMap (𝓞 K) K)) j) := by
      ext i j
      have h2 := congrFun (hPkmap (κ i)) j
      rw [Matrix.of_apply, Matrix.of_apply, ← h2]
    rw [hent]
    exact hdet
  · have hev : ∑ j, φ (((Pk (κ i) j).map (algebraMap (𝓞 K) K)).eval a) * evalK φ (f j) (φ a) =
        evalK φ ((fun ψ : K⟦X⟧ => ((Ti.map (algebraMap (𝓞 K) K) : K[X]) : K⟦X⟧) *
          PowerSeries.derivative ψ)^[κ i]
            (Rform f (fun j => (P j).map (algebraMap (𝓞 K) K)))) (φ a) := by
      rw [← PiTower.Round8DopHeightsAndTails.Rform_iterate_Dop _ _ f hodeZ, ← hPkmap (κ i),
        PiTower.Round8NfEFunAlgebra.evalK_Rform φ hE]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.eval_map (f := φ), Polynomial.eval₂_at_apply]
    have hvk : (PowerSeries.X : K⟦X⟧) ^ (m * (s * u) - u - κ i) ∣
        (fun ψ : K⟦X⟧ => ((Ti.map (algebraMap (𝓞 K) K) : K[X]) : K⟦X⟧) *
          PowerSeries.derivative ψ)^[κ i]
            (Rform f (fun j => (P j).map (algebraMap (𝓞 K) K))) := by
      rw [← PiTower.Round8DopHeightsAndTails.Rform_iterate_Dop _ _ f hodeZ]
      exact PiTower.Round8ShidlovskiiLemma.X_pow_dvd_Rform_iterate _ _ f hodeZ _ hvan (κ i)
    have hTLφ : ∀ l, ‖φ ((Ti.map (algebraMap (𝓞 K) K)).coeff l)‖ ≤ (L : ℝ) := by
      intro l
      rw [Polynomial.coeff_map]
      exact (norm_embedding_le_house _ φ).trans (hTL l)
    have hB0 : (0 : ℝ) ≤ ((s * u).factorial : ℝ) * (C : ℝ) ^ (s * u) := by positivity
    have ht := tail_bound φ (Ti.map (algebraMap (𝓞 K) K)) qd L
      ((Polynomial.natDegree_map_le).trans hTq) hTLφ _ _ hB0 C hC
      (fun ν => (norm_embedding_le_house _ φ).trans (htail ν)) (κ i) _ hvk (φ a)
    rw [hev]
    refine ht.trans ?_
    have hmsu : m * (s * u) = m * s * u := (mul_assoc m s u).symm
    rw [RB]
    have := hκ2 i
    exact tail_le_RB m s qd L C hL hC ‖φ a‖ (norm_nonneg _) _ (by positivity) u (κ i)
      (m * (s * u) - u - κ i) hu1 (hκ2 i) (by omega) (by omega) (by omega)

/- ### The inequality for one value of `u` -/

private theorem per_u_ineq {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ) {m sr : ℕ}
    (v : Fin m → ℂ) (b : Fin sr → Fin m → K) (hb : LinearIndependent K b)
    (hrel : ∀ l, ∑ j, φ (b l j) * v j = 0)
    (rowsK : Fin m → Fin m → K) (hdet : Matrix.det (Matrix.of rowsK) ≠ 0) (q : ℕ) (hq : 1 ≤ q)
    (eD : ℕ) (Hf Bb : ℝ) (hHf : 0 ≤ Hf) (hBb : 0 ≤ Bb)
    (hintf : ∀ i j, IsIntegral ℤ ((q : K) ^ eD * rowsK i j))
    (hintb : ∀ l j, IsIntegral ℤ ((q : K) * b l j))
    (hhf : ∀ i j, house (rowsK i j) ≤ Hf)
    (hhb : ∀ l j, house (b l j) ≤ Bb) (Rm : ℝ)
    (hsmall : ∀ i, ‖∑ j, φ (rowsK i j) * v j‖ ≤ Rm) (j₁ : Fin m) :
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
  have hmul : ∀ x, ((φ.mapMatrix N).mulVec (fun y => v (e y))) x =
      ∑ j, φ (fam x j) * v j := fun x =>
    Equiv.sum_comp e (fun j => φ (fam x j) * v j)
  have h := nf_ineq φ N q hq eD Hf Bb hHf hBb
    (fun i y => hintf (sel i) (e y)) (fun l y => hintb l (e y))
    (fun i y => hhf (sel i) (e y)) (fun l y => hhb l (e y)) hNdet (fun y => v (e y)) Rm
    (fun i => by rw [hmul]; exact hsmall (sel i)) (fun l => by rw [hmul]; exact hrel l)
    (e.symm j₁)
  have h' : ‖v j₁‖ = ‖(fun y => v (e y)) (e.symm j₁)‖ := by
    simp only [Equiv.apply_symm_apply]
  rw [h']
  exact h

/- ### The relation count -/

/-- Let `f_1, …, f_m` be strict `E`-functions with coefficients in a number field `K`, linearly
independent over `K[X]` and solving `T y' = A y`, and let `a ≠ 0` in `K` with `T(a) ≠ 0` be a point
at which some `f_j` does not vanish. If `sr` linearly independent vectors over `K` are relations
among the values `f_j(a)`, then `m ≤ [K:ℚ] (m - sr)`. -/
theorem siegel_shidlovskii_relation_count_K {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ)
    {m : ℕ} (f : Fin m → K⟦X⟧)
    (hE : ∀ j, IsEFunK (f j)) (T : K[X]) (A : Matrix (Fin m) (Fin m) K[X])
    (hode : ∀ i, (T : K⟦X⟧) * PowerSeries.derivative (f i) = ∑ j, (A i j : K⟦X⟧) * f j)
    (hli : ∀ g : Fin m → K[X], Rform f g = 0 → g = 0)
    (a : K) (ha0 : a ≠ 0) (hTa : T.eval a ≠ 0)
    (j₁ : Fin m) (hv : evalK φ (f j₁) (φ a) ≠ 0) (sr : ℕ)
    (b : Fin sr → Fin m → K) (hb : LinearIndependent K b)
    (hrel : ∀ l, ∑ j, φ (b l j) * evalK φ (f j) (φ a) = 0) :
    m ≤ Module.finrank ℚ K * (m - sr) := by
  classical
  by_contra hcon
  push Not at hcon
  have hd1 : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hm : 1 ≤ m := Fin.pos j₁
  obtain ⟨d, Ti, Ai, hd, hTi, hAi⟩ :=
    PiTower.Round8NfDopHousesAndTails.exists_integral_multiple_system T A
  have hodeZ : ∀ i, ((Ti.map (algebraMap (𝓞 K) K) : K[X]) : K⟦X⟧) *
      PowerSeries.derivative (f i) =
      ∑ j, (((Ai.map (Polynomial.map (algebraMap (𝓞 K) K))) i j : K[X]) : K⟦X⟧) * f j := by
    intro i
    rw [hTi, Polynomial.coe_mul, mul_assoc, hode i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.map_apply, hAi, Polynomial.coe_mul, mul_assoc]
  have hTaZ : (Ti.map (algebraMap (𝓞 K) K)).eval a ≠ 0 := by
    rw [hTi, Polynomial.eval_mul, Polynomial.eval_C]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') hTa
  obtain ⟨qd, L, hL, hTq, hTL, hAq, hAL⟩ := exists_bounds Ti Ai
  obtain ⟨s, hs⟩ : ∃ s, s = 2 * m + 2 * qd + 4 := ⟨_, rfl⟩
  obtain ⟨C, hC, hpade⟩ := pade_forms_pos hm f hE s (by omega)
  obtain ⟨c₀, hrows⟩ := form_rows φ f hE Ti Ai hodeZ qd L hL hTq hTL hAq hAL hli a ha0 hTaZ s
    (by omega) hm C hC hpade
  obtain ⟨qa, hqa1, hqa⟩ := exists_pos_nat_mul_isIntegral_K a
  obtain ⟨qb, hqb1, hqb⟩ := exists_common_den (fun p : Fin sr × Fin m => b p.1 p.2)
  have hq1 : 1 ≤ qa * qb := Nat.mul_pos hqa1 hqb1
  have hqθ : IsIntegral ℤ (((qa * qb : ℕ) : K) * a) := by
    rw [Nat.cast_mul, mul_right_comm]
    exact hqa.mul (isIntegral_natCast' _)
  have hqbb : ∀ l j, IsIntegral ℤ (((qa * qb : ℕ) : K) * b l j) := by
    intro l j
    rw [Nat.cast_mul, mul_assoc]
    exact (isIntegral_natCast' _).mul (hqb (l, j))
  obtain ⟨Ah, hAh⟩ : ∃ Ah : ℝ, Ah = max 1 (house a) := ⟨_, rfl⟩
  have hAh1 : 1 ≤ Ah := hAh ▸ le_max_left _ _
  have hAhθ : house a ≤ Ah := hAh ▸ le_max_right _ _
  obtain ⟨Bb, hBbdef⟩ : ∃ Bb : ℝ, Bb = ∑ l, ∑ j, house (b l j) := ⟨_, rfl⟩
  have hBb0 : 0 ≤ Bb := hBbdef ▸
    Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun j _ => house_nonneg _
  have hBbj : ∀ l j, house (b l j) ≤ Bb := by
    intro l j
    have h1 := Finset.single_le_sum (f := fun j => house (b l j))
      (fun _ _ => house_nonneg _) (Finset.mem_univ j)
    have h2 := Finset.single_le_sum (f := fun l => ∑ j, house (b l j))
      (fun l _ => Finset.sum_nonneg fun j _ => house_nonneg _) (Finset.mem_univ l)
    rw [hBbdef]
    exact h1.trans h2
  have hHf0 : ∀ u, 0 ≤ HfB m s qd L C Ah u := fun u => by
    unfold HfB
    positivity
  have hper : ∀ u : ℕ, c₀ < u → ‖evalK φ (f j₁) (φ a)‖ * (u : ℝ) ^ (m * s * u - 4 * u) ≤
      Fb (m - sr) sr (Module.finrank ℚ K - 1) (qa * qb)
        (s + 2 * qd) Bb (HfB m s qd L C Ah) (RN m s qd L C ‖φ a‖) u := by
    intro u hu
    obtain ⟨rowsZ, hdeg, hht, hdet, htail⟩ := hrows u hu
    have h := per_u_ineq φ (fun j => evalK φ (f j) (φ a)) b hb hrel
      (fun i j => ((rowsZ i j).map (algebraMap (𝓞 K) K)).eval a) hdet (qa * qb) hq1
      ((s + 2 * qd) * u) (HfB m s qd L C Ah u) Bb (hHf0 u) hBb0
      (fun i j => isIntegral_pow_mul_eval a _ hqθ _ _ (hdeg i j)) hqbb
      (fun i j => house_eval_le a Ah hAh1 hAhθ _ _ _ (hdeg i j) (hht i j)) hBbj
      (RB m s qd L C ‖φ a‖ u) htail j₁
    rw [RB_eq] at h
    have hu0 : (0 : ℝ) < (u : ℝ) := by
      have : 0 < u := by omega
      exact_mod_cast this
    have hU : (0 : ℝ) < (u : ℝ) ^ (m * s * u - 4 * u) := pow_pos hu0 _
    rw [← le_div_iff₀ hU]
    refine h.trans (le_of_eq ?_)
    unfold Fb
    ring
  have hFgp := gp_Fb (m - sr) sr (Module.finrank ℚ K - 1)
    (qa * qb) (s + 2 * qd) Bb hBb0 (gp_HfB m s qd L C Ah (zero_le_one.trans hAh1))
    (gp_RN m s qd L C ‖φ a‖)
  have hvpos : 0 < ‖evalK φ (f j₁) (φ a)‖ := norm_pos_iff.mpr hv
  rcases Nat.eq_zero_or_pos (m - sr) with ha0' | ha1
  · have h1 := hper (c₀ + 1) (Nat.lt_succ_self c₀)
    have h2 : Fb (m - sr) sr (Module.finrank ℚ K - 1) (qa * qb)
        (s + 2 * qd) Bb (HfB m s qd L C Ah) (RN m s qd L C ‖φ a‖) (c₀ + 1) = 0 := by
      unfold Fb
      rw [ha0']
      simp
    rw [h2] at h1
    have h3 : (0 : ℝ) < ((c₀ + 1 : ℕ) : ℝ) ^ (m * s * (c₀ + 1) - 4 * (c₀ + 1)) :=
      pow_pos (by exact_mod_cast Nat.succ_pos c₀) _
    nlinarith [mul_pos hvpos h3]
  · have hexp := exp_arith m qd (m - sr) (Module.finrank ℚ K) s hs ha1 hd1 hcon
    have hG := (hFgp.mul (gp_const ‖evalK φ (f j₁) (φ a)‖⁻¹ (inv_nonneg.mpr hvpos.le))).mono_exp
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
        Fb (m - sr) sr (Module.finrank ℚ K - 1) (qa * qb)
          (s + 2 * qd) Bb (HfB m s qd L C Ah) (RN m s qd L C ‖φ a‖) u *
            ‖evalK φ (f j₁) (φ a)‖⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hvpos, mul_comm]
      exact h1
    exact absurd (h2.trans_lt hlt) (lt_irrefl _)

/- ### The rank form -/

/-- **Siegel-Shidlovskii, linear form over a number field.** Let `f_1, …, f_m` be strict
`E`-functions over `K`, linearly independent over `K[X]` and solving `T y' = A y`, and let
`a ≠ 0` in `K` with `T(a) ≠ 0` be a point at which some `f_j` does not vanish. Then the values
`f_j(a)` span a space of dimension `ρ` over `φ(K)` with `m ≤ [K:ℚ] ρ`. Full linear independence
over `K` is not claimed. -/
theorem siegel_shidlovskii_rank_K {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ) {m : ℕ}
    (f : Fin m → K⟦X⟧)
    (hE : ∀ j, IsEFunK (f j)) (T : K[X]) (A : Matrix (Fin m) (Fin m) K[X])
    (hode : ∀ i, (T : K⟦X⟧) * PowerSeries.derivative (f i) = ∑ j, (A i j : K⟦X⟧) * f j)
    (hli : ∀ g : Fin m → K[X], Rform f g = 0 → g = 0)
    (a : K) (ha0 : a ≠ 0) (hTa : T.eval a ≠ 0) (hv : ∃ j, evalK φ (f j) (φ a) ≠ 0) :
    m ≤ Module.finrank ℚ K *
      Module.finrank φ.fieldRange
        (Submodule.span φ.fieldRange (Set.range fun j => evalK φ (f j) (φ a))) := by
  classical
  obtain ⟨j₁, hj₁⟩ := hv
  let Φ : (Fin m → φ.fieldRange) →ₗ[φ.fieldRange] ℂ :=
    Fintype.linearCombination φ.fieldRange (fun j => evalK φ (f j) (φ a))
  have hrange : LinearMap.range Φ =
      Submodule.span φ.fieldRange (Set.range fun j => evalK φ (f j) (φ a)) :=
    Fintype.range_linearCombination _ _
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rw [Module.finrank_fin_fun, hrange] at hrn
  let B := Module.finBasis φ.fieldRange (LinearMap.ker Φ)
  have hmem : ∀ l j, ∃ x : K, φ x = (((B l : LinearMap.ker Φ) : Fin m → φ.fieldRange) j : ℂ) :=
    fun l j => RingHom.mem_fieldRange.mp (((B l : LinearMap.ker Φ) : Fin m → φ.fieldRange) j).2
  choose c hc using hmem
  have hb : LinearIndependent K c := by
    rw [Fintype.linearIndependent_iff]
    intro g hg l
    have hBli : LinearIndependent φ.fieldRange
        (fun l => ((B l : LinearMap.ker Φ) : Fin m → φ.fieldRange)) :=
      B.linearIndependent.map' (LinearMap.ker Φ).subtype (Submodule.ker_subtype _)
    have hsum : ∑ l, (⟨φ (g l), RingHom.mem_fieldRange.mpr ⟨g l, rfl⟩⟩ : φ.fieldRange) •
        ((B l : LinearMap.ker Φ) : Fin m → φ.fieldRange) = 0 := by
      funext j
      apply Subtype.ext
      have h1 := congrArg φ (congrFun hg j)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, map_zero,
        Pi.zero_apply] at h1
      rw [Finset.sum_apply, Pi.zero_apply]
      push_cast
      rw [← h1]
      exact Finset.sum_congr rfl fun l _ => by
        rw [Pi.smul_apply, smul_eq_mul, hc]
        rfl
    have h2 := Fintype.linearIndependent_iff.mp hBli _ hsum l
    have h3 : φ (g l) = 0 := congrArg Subtype.val h2
    exact (map_eq_zero φ).mp h3
  have hrel : ∀ l, ∑ j, φ (c l j) * evalK φ (f j) (φ a) = 0 := by
    intro l
    have h1 : Φ (B l : LinearMap.ker Φ) = 0 := LinearMap.mem_ker.mp (B l).2
    rw [Fintype.linearCombination_apply] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun j _ => by
      rw [hc]
      rfl
  have h := siegel_shidlovskii_relation_count_K φ f hE T A hode hli a ha0 hTa j₁ hj₁ _ c hb hrel
  have e : m - Module.finrank φ.fieldRange (LinearMap.ker Φ) =
      Module.finrank φ.fieldRange
        (Submodule.span φ.fieldRange (Set.range fun j => evalK φ (f j) (φ a))) := by omega
  rwa [e] at h

end

end PiTower.Staging.W36T2NfSiegelShidlovskiiRank
