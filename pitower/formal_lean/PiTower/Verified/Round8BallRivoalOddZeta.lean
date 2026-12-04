import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PiTower.Verified.Round8BallRivoalKernelBounds
import PiTower.Verified.Round8BallRivoalLagrangeBrick
import PiTower.Verified.Round8BallRivoalLcmBddAndLagrangeCoeffs
import PiTower.Verified.Round8BallRivoalPartialFractionsAndSymmetry
import PiTower.Verified.Round8BallRivoalSandwichAndWrappers
import PiTower.Verified.Round8BallRivoalTsumPartialFractions

/-
# Ball-Rivoal: infinitely many odd zeta values are irrational

Verified module of Strike 4A (Ball-Rivoal 2000/2001). `Library` mode, bearing `none` on the
primary target of the project.

Kernel. For `a` odd, `n` even, `1 ≤ r` and `2 r < a`,

  `R_n(t) = n.factorial^(a - 2r) ∏_{j=1}^{rn} (t - j) ∏_{j=1}^{rn} (t + n + j)
      / ∏_{j=0}^{n} (t + j)^a`

and `S_n = ∑_{k ≥ 1} R_n(k)` (`brKernel`, `brSum` of `Round8BallRivoalKernelBounds`).

Part 1, the linear forms (`br_linear_form`). With `d_n = lcm(1, …, n)`,

  `d_n^a S_n = p_0 + ∑_{3 ≤ i ≤ a, i odd} p_i ζ(i)`,   `p_i ∈ ℤ`,
  `|p_i| ≤ a^(a + 3) 4^r d_n^a (4 · 2^a · 4^(r (r + 3)))^n`.

Proof. The numerator `brNum` is a product of `a - 2r` constant bricks `n.factorial` and of `2r`
blocks of `n` consecutive linear factors. Each brick divided by `∏_{i ≠ k} (t + i)` has, at the
pole `t = -k`, a power series expansion whose `m`-th coefficient has denominator dividing
`d_n^m` (`exists_brick`, with the integer Lagrange coefficients of
`Round8BallRivoalLcmBddAndLagrangeCoeffs`). The product of the `a` brick series is the local
series `T_k` of the kernel (`exists_local_series`); its truncation gives the partial fraction
coefficients (`partial_fractions_of_local_series`). Summation over `t = k ≥ 1` turns the
partial fractions into zeta values (`tsum_partial_fractions`; the residues sum to zero by the
degree of `brNum`). The symmetry `t ↦ -n - t` of `brNum` kills the coefficients of the even
zeta values when `a` is odd and `n` is even (`local_series_symmetry`).

Part 2, parity sanity control (`o3_even_a_gives_even_zeta`). At the degenerate even-`a` instance
`(a, r, n) = (2, 0, 0)`, `brSum 2 0 0 = ζ(2)`. Hypothesis necessity of `Odd a` and `Even n` in
`br_linear_form` remains open.

Part 3, rank growth (`ball_rivoal_rank_growth`). For `M ≥ 1` take `U = 220`,
`W = 144 U^2 = 6969600`, `r = W^M`, `a = 2 r^2 + 4 r + 1` and the forms `L_m = d_{2m}^a S_{2m}`
in `1, ζ(3), ζ(5), …, ζ(a)`. Then, with `β = (U^a · 4 · 2^a · 4^(r (r + 3)))^2`,
`α₂ = (U^a 3^r / r^(a - 2r))^2 < 1` and `α₁ = (18 r)^(-2a)`,

  heights `≤ a^(a + 3) 4^r β^m`,   `(2r + 1)^(-a) α₁^m ≤ |L_m| ≤ 2 α₂^m`,
  `β α₂ / α₁ ≤ W^(2a)`,   `β / α₁ ≥ r^(2a) = W^(2aM)`,

so the sandwich criterion `sandwich_rank` gives rank at least `M`. The only bounds on `d_n`
that are used are `1 ≤ d_n` and `d_n ≤ 220^n` (`lcmUpto_le_220_pow`, from Chebyshev's `ψ`
bound of Mathlib); no form of the prime number theorem is used. All inequalities of the
schedule are stated with powers, without logarithms.

Part 4, the final statements, through the wrappers of `Round8BallRivoalSandwichAndWrappers`:
* `infinite_irrational_at_odd`: the statement of `google-deepmind/formal-conjectures`
  (`FormalConjectures/Wikipedia/RiemannZetaValues.lean`);
* `infinite_irrational_zeta_odd_real`: the real series form;
* `ball_rivoal_finrank_riemannZeta_odd_unbounded`: the rank form for `riemannZeta`.

References. K. Ball and T. Rivoal, Irrationalite d'une infinite de valeurs de la fonction zeta
aux entiers impairs, Invent. Math. 146 (2001). Yu. V. Nesterenko, On the linear independence
of numbers, Moscow Univ. Math. Bull. 40 (1985).
-/

namespace PiTower.Round8BallRivoalOddZeta

open Finset Polynomial

open PiTower.Round8BallRivoalSandwichAndWrappers
open PiTower.Round8BallRivoalLcmBddAndLagrangeCoeffs
open PiTower.Round8BallRivoalLagrangeBrick
open PiTower.Round8BallRivoalPartialFractionsAndSymmetry
open PiTower.Round8BallRivoalTsumPartialFractions
open PiTower.Round8BallRivoalKernelBounds

/-- The numerator polynomial of the Ball-Rivoal kernel over `ℚ`:
`n.factorial^(a - 2r) ∏_{j=1}^{rn} (X - j) ∏_{j=1}^{rn} (X + n + j)`. -/
noncomputable def brNum (a r n : ℕ) : ℚ[X] :=
  C ((n.factorial : ℚ) ^ (a - 2 * r)) * (∏ j ∈ Finset.Icc 1 (r * n), (X - C (j : ℚ))) *
    ∏ j ∈ Finset.Icc 1 (r * n), (X + C ((n : ℚ) + j))

private theorem lcmBdd_mono' {d : ℕ} {M M' : ℝ} {e e' : ℕ} {f : PowerSeries ℚ} (h : LcmBdd d M e f)
    (hM0 : 0 ≤ M) (hM : M ≤ M') (he : e ≤ e') : LcmBdd d M' e' f := fun m => by
  refine ⟨(h m).1, (h m).2.trans ?_⟩
  have h1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  exact mul_le_mul hM (pow_le_pow_right₀ h1 he) (by positivity) (hM0.trans hM)

/-- A block of `n` consecutive linear factors `∏_{i < n} (X + c + i + 1)`. -/
private noncomputable def blockPoly (n : ℕ) (c : ℤ) : ℚ[X] :=
  ∏ i ∈ Finset.range n, (X + C ((c : ℚ) + ((i : ℚ) + 1)))

private theorem prod_Icc_one_eq_prod_range {M : Type*} [CommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∏ j ∈ Finset.Icc 1 N, f j = ∏ j ∈ Finset.range N, f (j + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.prod_Icc_succ_top (by omega), ih, Finset.prod_range_succ]

private theorem prod_range_mul_block {M : Type*} [CommMonoid M] (f : ℕ → M) (r n : ℕ) :
    ∏ j ∈ Finset.range (r * n), f j =
      ∏ l ∈ Finset.range r, ∏ i ∈ Finset.range n, f (l * n + i) := by
  induction r with
  | zero => simp
  | succ r ih => rw [Nat.succ_mul, Finset.prod_range_add, ih, Finset.prod_range_succ]

private theorem blockPoly_natDegree_le (n : ℕ) (c : ℤ) : (blockPoly n c).natDegree ≤ n := by
  unfold blockPoly
  have h := natDegree_prod_le (Finset.range n)
    (fun i : ℕ => (X + C ((c : ℚ) + ((i : ℚ) + 1)) : ℚ[X]))
  have h1 : ∀ i ∈ Finset.range n,
      (X + C ((c : ℚ) + ((i : ℚ) + 1)) : ℚ[X]).natDegree ≤ 1 :=
    fun i _ => (natDegree_X_add_C ((c : ℚ) + ((i : ℚ) + 1))).le
  have h2 : ∑ _i ∈ Finset.range n, 1 = n := by simp
  exact h.trans ((Finset.sum_le_sum h1).trans h2.le)

private theorem blockPoly_eval (n : ℕ) (c : ℤ) (j : ℕ) :
    (blockPoly n c).eval (-(j : ℚ)) = ∏ i ∈ Finset.Icc 1 n, ((c : ℚ) - j + i) := by
  rw [prod_Icc_one_eq_prod_range]
  unfold blockPoly
  rw [eval_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [eval_add, eval_X, eval_C]
  push_cast
  ring

/-- The local series of a block brick. -/
private theorem block_brick (n k : ℕ) (hk : k ≤ n) (c : ℤ) :
    ∃ B : PowerSeries ℚ,
      B * ((localDen n k : ℚ[X]) : PowerSeries ℚ) =
        (((blockPoly n c).comp (X - C (k : ℚ)) : ℚ[X]) : PowerSeries ℚ) ∧
      LcmBdd (Nat.lcmUpto n) ((2 : ℝ) ^ n * 2 ^ (c.natAbs + 2 * n)) 0 B := by
  have h : ∀ j : ℕ, ∃ b : ℤ, j ≤ n →
      ((∏ i ∈ Finset.Icc 1 n, ((c : ℚ) - j + i)) =
        b * ∏ i ∈ (Finset.range (n + 1)).erase j, ((i : ℚ) - j) ∧
      |(b : ℝ)| ≤ (n.choose j : ℝ) * 2 ^ (c.natAbs + 2 * n)) := fun j => by
    by_cases hj : j ≤ n
    · obtain ⟨b, hb⟩ := block_lagrange_coeff n c j hj
      exact ⟨b, fun _ => hb⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose b hb using h
  obtain ⟨B, hB, hbdd⟩ := exists_brick n k hk (blockPoly n c) (blockPoly_natDegree_le n c) b
    (fun j hj => by rw [blockPoly_eval]; exact (hb j hj).1)
  refine ⟨B, hB, lcmBdd_mono' hbdd (Finset.sum_nonneg fun _ _ => abs_nonneg _) ?_ le_rfl⟩
  calc ∑ j ∈ Finset.range (n + 1), |(b j : ℝ)|
      ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * 2 ^ (c.natAbs + 2 * n) :=
        Finset.sum_le_sum fun j hj => (hb j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).2
    _ = (2 : ℝ) ^ n * 2 ^ (c.natAbs + 2 * n) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose n

/-- The local series of the constant brick `n.factorial`. -/
private theorem const_brick (n k : ℕ) (hk : k ≤ n) :
    ∃ B : PowerSeries ℚ,
      B * ((localDen n k : ℚ[X]) : PowerSeries ℚ) =
        (((C (n.factorial : ℚ)).comp (X - C (k : ℚ)) : ℚ[X]) : PowerSeries ℚ) ∧
      LcmBdd (Nat.lcmUpto n) ((2 : ℝ) ^ n) 0 B := by
  have h : ∀ j : ℕ, ∃ b : ℤ, j ≤ n →
      ((n.factorial : ℚ) = b * ∏ i ∈ (Finset.range (n + 1)).erase j, ((i : ℚ) - j) ∧
      |(b : ℝ)| = (n.choose j : ℝ)) := fun j => by
    by_cases hj : j ≤ n
    · obtain ⟨b, hb⟩ := const_lagrange_coeff n j hj
      exact ⟨b, fun _ => hb⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose b hb using h
  obtain ⟨B, hB, hbdd⟩ := exists_brick n k hk (C (n.factorial : ℚ))
    (by rw [natDegree_C]; exact Nat.zero_le n) b
    (fun j hj => by rw [eval_C]; exact (hb j hj).1)
  refine ⟨B, hB, lcmBdd_mono' hbdd (Finset.sum_nonneg fun _ _ => abs_nonneg _) (le_of_eq ?_) le_rfl⟩
  calc ∑ j ∈ Finset.range (n + 1), |(b j : ℝ)|
      = ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) :=
        Finset.sum_congr rfl fun j hj => (hb j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).2
    _ = (2 : ℝ) ^ n := by exact_mod_cast Nat.sum_range_choose n

/-- Left blocks: `c = -(l n + n) - 1`, `l < r`. -/
private def cL (n l : ℕ) : ℤ := -((l * n + n : ℕ) : ℤ) - 1

/-- Right blocks: `c = l n + n`, `l < r`. -/
private def cR (n l : ℕ) : ℤ := ((l * n + n : ℕ) : ℤ)

private theorem prod_left_eq (r n : ℕ) :
    ∏ j ∈ Finset.Icc 1 (r * n), (X - C (j : ℚ)) = ∏ l ∈ Finset.range r, blockPoly n (cL n l) := by
  rw [prod_Icc_one_eq_prod_range, prod_range_mul_block]
  refine Finset.prod_congr rfl fun l _ => ?_
  unfold blockPoly
  rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi' : i < n := Finset.mem_range.mp hi
  have h1 : ((l * n + (n - 1 - i) + 1 : ℕ) : ℚ) = (l : ℚ) * n + n - i := by
    have : l * n + (n - 1 - i) + 1 + i = l * n + n := by omega
    have h2 : ((l * n + (n - 1 - i) + 1 + i : ℕ) : ℚ) = ((l * n + n : ℕ) : ℚ) := by rw [this]
    push_cast at h2
    push_cast
    linarith
  rw [h1, cL]
  push_cast
  rw [sub_eq_add_neg, ← C_neg]
  congr 2
  ring

private theorem prod_right_eq (r n : ℕ) :
    ∏ j ∈ Finset.Icc 1 (r * n), (X + C ((n : ℚ) + j)) =
      ∏ l ∈ Finset.range r, blockPoly n (cR n l) := by
  rw [prod_Icc_one_eq_prod_range, prod_range_mul_block]
  refine Finset.prod_congr rfl fun l _ => ?_
  unfold blockPoly
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [cR]
  push_cast
  congr 2
  ring

private theorem brNum_eq (a r n : ℕ) :
    brNum a r n = (C (n.factorial : ℚ)) ^ (a - 2 * r) *
      (∏ l ∈ Finset.range r, blockPoly n (cL n l)) *
        ∏ l ∈ Finset.range r, blockPoly n (cR n l) := by
  rw [brNum, prod_left_eq, prod_right_eq, C_pow]

private theorem coe_prod_ps {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) :
    ((∏ l ∈ s, f l : ℚ[X]) : PowerSeries ℚ) = ∏ l ∈ s, ((f l : ℚ[X]) : PowerSeries ℚ) :=
  map_prod (Polynomial.coeToPowerSeries.ringHom (R := ℚ)) f s

/-- The size of the local series of the kernel. -/
private noncomputable def brM (a r n : ℕ) : ℝ :=
  ((2 : ℝ) ^ n) ^ (a - 2 * r) *
    (∏ l ∈ Finset.range r, (2 : ℝ) ^ n * 2 ^ ((cL n l).natAbs + 2 * n)) *
    ∏ l ∈ Finset.range r, (2 : ℝ) ^ n * 2 ^ ((cR n l).natAbs + 2 * n)

private theorem brM_nonneg (a r n : ℕ) : 0 ≤ brM a r n := by
  unfold brM
  positivity

/-- **Local series of the Ball-Rivoal kernel** at the pole `-k`. -/
private theorem exists_local_series (a r n k : ℕ) (hk : k ≤ n) (hra : 2 * r ≤ a) :
    ∃ T : PowerSeries ℚ,
      T * ((localDen n k ^ a : ℚ[X]) : PowerSeries ℚ) =
        (((brNum a r n).comp (X - C (k : ℚ)) : ℚ[X]) : PowerSeries ℚ) ∧
      LcmBdd (Nat.lcmUpto n) (brM a r n) (a + 2) T := by
  obtain ⟨B0, hB0, hb0⟩ := const_brick n k hk
  choose BL hBL hbL using fun l : ℕ => block_brick n k hk (cL n l)
  choose BR hBR hbR using fun l : ℕ => block_brick n k hk (cR n l)
  obtain ⟨D, hD⟩ : ∃ D : PowerSeries ℚ, D = ((localDen n k : ℚ[X]) : PowerSeries ℚ) := ⟨_, rfl⟩
  rw [← hD] at hB0 hBL hBR
  refine ⟨B0 ^ (a - 2 * r) * (∏ l ∈ Finset.range r, BL l) * ∏ l ∈ Finset.range r, BR l, ?_, ?_⟩
  · have hDa : ((localDen n k ^ a : ℚ[X]) : PowerSeries ℚ) =
        D ^ (a - 2 * r) * D ^ r * D ^ r := by
      rw [Polynomial.coe_pow, ← hD, ← pow_add, ← pow_add]
      congr 1
      omega
    have hL : (∏ l ∈ Finset.range r, BL l) * D ^ r =
        ∏ l ∈ Finset.range r,
          (((blockPoly n (cL n l)).comp (X - C (k : ℚ)) : ℚ[X]) : PowerSeries ℚ) := by
      rw [← Finset.prod_congr rfl fun l _ => hBL l, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_range]
    have hR : (∏ l ∈ Finset.range r, BR l) * D ^ r =
        ∏ l ∈ Finset.range r,
          (((blockPoly n (cR n l)).comp (X - C (k : ℚ)) : ℚ[X]) : PowerSeries ℚ) := by
      rw [← Finset.prod_congr rfl fun l _ => hBR l, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_range]
    rw [hDa, brNum_eq, mul_comp, mul_comp, pow_comp, Polynomial.prod_comp, Polynomial.prod_comp,
      Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_pow, coe_prod_ps, coe_prod_ps, ← hB0,
      ← hL, ← hR, mul_pow]
    ring
  · have h0 := lcmBdd_pow (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n) hb0 (a - 2 * r)
    have hL := lcmBdd_prod (Finset.range r)
      (fun l => (2 : ℝ) ^ n * 2 ^ ((cL n l).natAbs + 2 * n)) BL (fun _ _ => by positivity)
      (fun l _ => hbL l)
    have hR := lcmBdd_prod (Finset.range r)
      (fun l => (2 : ℝ) ^ n * 2 ^ ((cR n l).natAbs + 2 * n)) BR (fun _ _ => by positivity)
      (fun l _ => hbR l)
    have h1 := lcmBdd_mul (by positivity) (Finset.prod_nonneg fun _ _ => by positivity) h0 hL
    have h2 := lcmBdd_mul (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity))
      (Finset.prod_nonneg fun _ _ => by positivity) h1 hR
    refine lcmBdd_mono' h2 (brM_nonneg a r n) le_rfl ?_
    rw [Finset.card_range]
    omega

private theorem brNum_natDegree_le (a r n : ℕ) : (brNum a r n).natDegree ≤ 2 * (r * n) := by
  rw [brNum_eq]
  have h1 : ((C (n.factorial : ℚ)) ^ (a - 2 * r)).natDegree = 0 := by
    rw [← C_pow, natDegree_C]
  have h2 : ∀ c : ℕ → ℤ, (∏ l ∈ Finset.range r, blockPoly n (c l)).natDegree ≤ r * n := fun c =>
    (natDegree_prod_le _ _).trans
      ((Finset.sum_le_sum fun l _ => blockPoly_natDegree_le n (c l)).trans (by simp))
  have h3 := natDegree_mul_le
    (p := (C (n.factorial : ℚ)) ^ (a - 2 * r) * ∏ l ∈ Finset.range r, blockPoly n (cL n l))
    (q := ∏ l ∈ Finset.range r, blockPoly n (cR n l))
  have h4 := natDegree_mul_le (p := (C (n.factorial : ℚ)) ^ (a - 2 * r))
    (q := ∏ l ∈ Finset.range r, blockPoly n (cL n l))
  have h5 := h2 (cL n)
  have h6 := h2 (cR n)
  omega

private theorem brNum_symm (a r n : ℕ) : (brNum a r n).comp (-X - C (n : ℚ)) = brNum a r n := by
  unfold brNum
  rw [mul_assoc, ← Finset.prod_mul_distrib, mul_comp, C_comp, Polynomial.prod_comp]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [mul_comp, sub_comp, add_comp, X_comp, C_comp]
  rw [C_add]
  ring

private theorem brNum_eval (a r n : ℕ) (t : ℝ) :
    ((brNum a r n).map (algebraMap ℚ ℝ)).eval t =
      (n.factorial : ℝ) ^ (a - 2 * r) * (∏ j ∈ Finset.Icc 1 (r * n), (t - j)) *
        ∏ j ∈ Finset.Icc 1 (r * n), (t + n + j) := by
  unfold brNum
  simp only [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_C, eval_mul, eval_prod, eval_sub, eval_add, eval_X, eval_C]
  simp [add_assoc]

private theorem brKernel_eq (a r n : ℕ) (t : ℝ) :
    brKernel a r n t = ((brNum a r n).map (algebraMap ℚ ℝ)).eval t /
      ∏ j ∈ Finset.range (n + 1), (t + (j : ℝ)) ^ a := by
  rw [brNum_eval, brKernel, Finset.prod_pow]

private theorem brM_le (a r n : ℕ) :
    brM a r n ≤ (4 : ℝ) ^ r * ((2 : ℝ) ^ a * 4 ^ (r * (r + 3))) ^ n := by
  unfold brM
  have h1 : ((2 : ℝ) ^ n) ^ (a - 2 * r) ≤ ((2 : ℝ) ^ a) ^ n := by
    rw [← pow_mul, ← pow_mul]
    refine pow_le_pow_right₀ (by norm_num) ?_
    calc n * (a - 2 * r) ≤ n * a := Nat.mul_le_mul_left n (Nat.sub_le a (2 * r))
      _ = a * n := Nat.mul_comm n a
  have hblock : ∀ c : ℕ → ℤ, (∀ l ∈ Finset.range r, (c l).natAbs ≤ r * n + 1) →
      ∏ l ∈ Finset.range r, (2 : ℝ) ^ n * 2 ^ ((c l).natAbs + 2 * n) ≤
        (2 : ℝ) ^ (((r + 3) * n + 1) * r) := fun c hc => by
    calc ∏ l ∈ Finset.range r, (2 : ℝ) ^ n * 2 ^ ((c l).natAbs + 2 * n)
        ≤ ∏ _l ∈ Finset.range r, (2 : ℝ) ^ ((r + 3) * n + 1) := by
          refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun l hl => ?_
          rw [← pow_add]
          refine pow_le_pow_right₀ (by norm_num) ?_
          have h := hc l hl
          have e : (r + 3) * n = r * n + 3 * n := by ring
          omega
      _ = (2 : ℝ) ^ (((r + 3) * n + 1) * r) := by
          rw [Finset.prod_const, Finset.card_range, ← pow_mul]
  have hln : ∀ l ∈ Finset.range r, l * n + n ≤ r * n := fun l hl => by
    have hl' : l + 1 ≤ r := Finset.mem_range.mp hl
    calc l * n + n = (l + 1) * n := by ring
      _ ≤ r * n := Nat.mul_le_mul_right n hl'
  have hL := hblock (cL n) (fun l hl => by
    have := hln l hl
    unfold cL
    omega)
  have hR := hblock (cR n) (fun l hl => by
    have := hln l hl
    unfold cR
    omega)
  calc ((2 : ℝ) ^ n) ^ (a - 2 * r) *
        (∏ l ∈ Finset.range r, (2 : ℝ) ^ n * 2 ^ ((cL n l).natAbs + 2 * n)) *
        ∏ l ∈ Finset.range r, (2 : ℝ) ^ n * 2 ^ ((cR n l).natAbs + 2 * n)
      ≤ ((2 : ℝ) ^ a) ^ n * (2 : ℝ) ^ (((r + 3) * n + 1) * r) *
          (2 : ℝ) ^ (((r + 3) * n + 1) * r) :=
        mul_le_mul (mul_le_mul h1 hL (Finset.prod_nonneg fun _ _ => by positivity) (by positivity))
          hR (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
    _ = (4 : ℝ) ^ r * ((2 : ℝ) ^ a * 4 ^ (r * (r + 3))) ^ n := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, mul_pow]
        simp only [← pow_mul, ← pow_add]
        congr 1
        ring

private theorem succ_mul_self_le_four_pow (n : ℕ) : ((n : ℝ) + 1) * n ≤ (4 : ℝ) ^ n := by
  have h1 : n < 2 ^ n := Nat.lt_two_pow_self
  have h2 : (n + 1) * n ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul h1 h1.le
  have h3 : (2 : ℕ) ^ n * 2 ^ n = 4 ^ n := by
    rw [← mul_pow]
    norm_num
  rw [h3] at h2
  exact_mod_cast h2

/-- A real number that is an integer. -/
private def IsIntR (x : ℝ) : Prop := ∃ z : ℤ, x = z

private theorem isIntR_add {x y : ℝ} (hx : IsIntR x) (hy : IsIntR y) : IsIntR (x + y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a + b, by push_cast; rfl⟩

private theorem isIntR_mul {x y : ℝ} (hx : IsIntR x) (hy : IsIntR y) : IsIntR (x * y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a * b, by push_cast; rfl⟩

private theorem isIntR_neg {x : ℝ} (hx : IsIntR x) : IsIntR (-x) := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨-a, by push_cast; rfl⟩

private theorem isIntR_natCast (m : ℕ) : IsIntR (m : ℝ) := ⟨m, by push_cast; rfl⟩

private theorem isIntR_pow {x : ℝ} (hx : IsIntR x) (m : ℕ) : IsIntR (x ^ m) := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨a ^ m, by push_cast; rfl⟩

private theorem isIntR_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ s, IsIntR (f i)) :
    IsIntR (∑ i ∈ s, f i) :=
  Finset.sum_induction f IsIntR (fun _ _ => isIntR_add) ⟨0, by simp⟩ h

/-- `d^i / l^i` is an integer for `1 ≤ l ≤ n`, `d = lcm(1..n)`. -/
private theorem isIntR_lcm_pow_div (n l i : ℕ) (hl1 : 1 ≤ l) (hln : l ≤ n) :
    IsIntR ((Nat.lcmUpto n : ℝ) ^ i * (1 / (l : ℝ) ^ i)) := by
  obtain ⟨e, he⟩ : l ∣ Nat.lcmUpto n := by
    unfold Nat.lcmUpto
    exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hl1, hln⟩)
  have hl0 : (l : ℝ) ≠ 0 := by
    have : 0 < l := hl1
    exact_mod_cast this.ne'
  refine ⟨(e : ℤ) ^ i, ?_⟩
  rw [he]
  push_cast
  rw [mul_pow, mul_one_div]
  exact mul_div_cancel_left₀ _ (pow_ne_zero i hl0)

/-- **The Ball-Rivoal linear forms.**  For `a` odd, `n` even, `1 ≤ r`, `2 r < a` the number
`d_n^a S_n` is an integer combination of `1` and the odd zeta values `ζ(3), …, ζ(a)`, with
explicitly bounded coefficients. -/
theorem br_linear_form (a r n : ℕ) (ha : Odd a) (hr : 1 ≤ r) (hra : 2 * r < a) (hn : Even n)
    (hn1 : 1 ≤ n) :
    ∃ p : ℕ → ℤ,
      (Nat.lcmUpto n : ℝ) ^ a * brSum a r n =
        p 0 + ∑ i ∈ (Finset.Icc 3 a).filter Odd, (p i : ℝ) * zetaR i ∧
      ∀ i, |(p i : ℝ)| ≤ (a : ℝ) ^ (a + 3) * 4 ^ r * (Nat.lcmUpto n : ℝ) ^ a *
        (4 * 2 ^ a * 4 ^ (r * (r + 3))) ^ n := by
  classical
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (Nat.lcmUpto n : ℝ) := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := by rw [hd]; positivity
  have hdI : IsIntR d := by rw [hd]; exact isIntR_natCast _
  -- local series at every pole
  have hex : ∀ k : ℕ, ∃ T : PowerSeries ℚ, k ≤ n →
      (T * ((localDen n k ^ a : ℚ[X]) : PowerSeries ℚ) =
        (((brNum a r n).comp (X - C (k : ℚ)) : ℚ[X]) : PowerSeries ℚ) ∧
      LcmBdd (Nat.lcmUpto n) (brM a r n) (a + 2) T) := fun k => by
    by_cases hk : k ≤ n
    · obtain ⟨T, hT⟩ := exists_local_series a r n k hk hra.le
      exact ⟨T, fun _ => hT⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose T hT using hex
  have hdeg0 := brNum_natDegree_le a r n
  have hmul : (2 * r + 1) * (n + 1) ≤ a * (n + 1) := Nat.mul_le_mul_right _ (by omega)
  have hexp : (2 * r + 1) * (n + 1) = 2 * (r * n) + 2 * r + n + 1 := by ring
  have hdeg : (brNum a r n).natDegree + 1 < a * (n + 1) := by omega
  obtain ⟨hpf, hres⟩ := partial_fractions_of_local_series n a (brNum a r n) (by omega) T
    (fun k hk => (hT k hk).1)
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ → ℝ,
      ∀ i k, c i k = ((PowerSeries.coeff (a - i) (T k) : ℚ) : ℝ) := ⟨fun i k => _, fun _ _ => rfl⟩
  have hc1 : ∑ k ∈ Finset.range (n + 1), c 1 k = 0 := by
    simp only [hc]
    exact_mod_cast hres hdeg
  obtain ⟨-, htsum⟩ := tsum_partial_fractions n a (by omega) c hc1
  have hS : brSum a r n =
      ∑ i ∈ Finset.Icc 2 a, (∑ k ∈ Finset.range (n + 1), c i k) * zetaR i -
        ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.Icc 1 a,
          c i k * ∑ l ∈ Finset.Icc 1 k, 1 / (l : ℝ) ^ i := by
    rw [← htsum, brSum]
    refine tsum_congr fun m => ?_
    rw [brKernel_eq, hpf ((m : ℝ) + 1) (fun j _ => by positivity)]
    simp only [hc]
  -- symmetry: even coefficients vanish
  have hsymm : ∀ m : ℕ, ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff m (T k) =
      (-1 : ℚ) ^ (n * a + m) * ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff m (T k) := fun m => by
    rw [Finset.mul_sum]
    conv_lhs => rw [← Finset.sum_range_reflect (fun k => PowerSeries.coeff m (T k)) (n + 1)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h := local_series_symmetry n a k hk' (brNum a r n) (brNum_symm a r n) (T k) (T (n - k))
      (hT k hk').1 (hT (n - k) (Nat.sub_le n k)).1 m
    rw [Nat.add_sub_cancel]
    exact h
  have heven : ∀ i ∈ Finset.Icc 1 a, Even i → ∑ k ∈ Finset.range (n + 1), c i k = 0 :=
    fun i hi hie => by
    have hia := (Finset.mem_Icc.mp hi).2
    have hodd : Odd (n * a + (a - i)) := (hn.mul_right a).add_odd (Nat.Odd.sub_even hia ha hie)
    have h := hsymm (a - i)
    rw [hodd.neg_one_pow] at h
    have h0 : ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff (a - i) (T k) = 0 := by linarith
    simp only [hc]
    exact_mod_cast h0
  -- integrality
  have hcI : ∀ i ∈ Finset.Icc 1 a, ∀ k ∈ Finset.range (n + 1), IsIntR (d ^ (a - i) * c i k) :=
    fun i _ k hk => by
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    obtain ⟨z, hz⟩ := ((hT k hk').2 (a - i)).1
    refine ⟨z, ?_⟩
    rw [hc, hd]
    exact_mod_cast hz
  have hsplit : ∀ i ∈ Finset.Icc 1 a, d ^ a = d ^ i * d ^ (a - i) := fun i hi => by
    rw [← pow_add]
    congr 1
    have := (Finset.mem_Icc.mp hi).2
    omega
  have hQI : ∀ i ∈ Finset.Icc 1 a, IsIntR (d ^ a * ∑ k ∈ Finset.range (n + 1), c i k) :=
    fun i hi => by
    rw [hsplit i hi, mul_assoc, Finset.mul_sum]
    exact isIntR_mul (isIntR_pow hdI i) (isIntR_sum _ _ fun k hk => hcI i hi k hk)
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = d ^ a * -(∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.Icc 1 a,
      c i k * ∑ l ∈ Finset.Icc 1 k, 1 / (l : ℝ) ^ i) := ⟨_, rfl⟩
  have hHI : IsIntR H := by
    rw [hH, mul_neg, Finset.mul_sum]
    refine isIntR_neg (isIntR_sum _ _ fun k hk => ?_)
    rw [Finset.mul_sum]
    refine isIntR_sum _ _ fun i hi => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have e : d ^ a * (c i k * ∑ l ∈ Finset.Icc 1 k, 1 / (l : ℝ) ^ i) =
        (d ^ (a - i) * c i k) * ∑ l ∈ Finset.Icc 1 k, d ^ i * (1 / (l : ℝ) ^ i) := by
      rw [hsplit i hi, ← Finset.mul_sum]
      ring
    rw [e]
    refine isIntR_mul (hcI i hi k hk) (isIntR_sum _ _ fun l hl => ?_)
    obtain ⟨hl1, hlk⟩ := Finset.mem_Icc.mp hl
    rw [hd]
    exact isIntR_lcm_pow_div n l i hl1 (hlk.trans hk')
  have hz : ∀ i : ℕ, ∃ z : ℤ, (i = 0 → (z : ℝ) = H) ∧
      (i ∈ Finset.Icc 1 a → (z : ℝ) = d ^ a * ∑ k ∈ Finset.range (n + 1), c i k) ∧
      (i ≠ 0 → i ∉ Finset.Icc 1 a → z = 0) := fun i => by
    by_cases h0 : i = 0
    · obtain ⟨z, hz⟩ := hHI
      refine ⟨z, fun _ => hz.symm, fun hi => ?_, fun h => absurd h0 h⟩
      rw [h0] at hi
      simp at hi
    · by_cases hi : i ∈ Finset.Icc 1 a
      · obtain ⟨z, hz⟩ := hQI i hi
        exact ⟨z, fun h => absurd h h0, fun _ => hz.symm, fun _ h => absurd hi h⟩
      · exact ⟨0, fun h => absurd h h0, fun h => absurd h hi, fun _ _ => rfl⟩
  choose p hp0 hp1 hp2 using hz
  refine ⟨p, ?_, ?_⟩
  · have hsub : ∑ i ∈ (Finset.Icc 3 a).filter Odd, (p i : ℝ) * zetaR i =
        ∑ i ∈ Finset.Icc 2 a, d ^ a * ((∑ k ∈ Finset.range (n + 1), c i k) * zetaR i) := by
      have hss : (Finset.Icc 3 a).filter Odd ⊆ Finset.Icc 2 a := fun i hi => by
        have := Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1
        exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
      rw [← Finset.sum_subset hss]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have := Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1
        rw [hp1 i (Finset.mem_Icc.mpr ⟨by omega, this.2⟩)]
        ring
      · intro i hi hni
        obtain ⟨hi2, hia⟩ := Finset.mem_Icc.mp hi
        have hev : Even i := by
          by_contra hne
          have hodd : Odd i := Nat.not_even_iff_odd.mp hne
          have hi3 : 3 ≤ i := by
            rcases hodd with ⟨q, hq⟩
            omega
          exact hni (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi3, hia⟩, hodd⟩)
        rw [heven i (Finset.mem_Icc.mpr ⟨by omega, hia⟩) hev]
        ring
    rw [← hd, hS, hp0 0 rfl, hH, hsub, mul_sub, Finset.mul_sum]
    ring
  · intro i
    obtain ⟨K, hK⟩ : ∃ K : ℝ, K = brM a r n * (a : ℝ) ^ (a + 2) := ⟨_, rfl⟩
    have hK0 : 0 ≤ K := by
      rw [hK]
      exact mul_nonneg (brM_nonneg a r n) (by positivity)
    have hcabs : ∀ i ∈ Finset.Icc 1 a, ∀ k ∈ Finset.range (n + 1), |c i k| ≤ K :=
      fun i hi k hk => by
      have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      obtain ⟨hi1, hia⟩ := Finset.mem_Icc.mp hi
      have h := ((hT k hk').2 (a - i)).2
      rw [hc, hK]
      refine h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _)
        (brM_nonneg a r n))
      have : a - i + 1 ≤ a := by omega
      exact_mod_cast this
    have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have ha0 : (1 : ℝ) ≤ a := by
      have : 1 ≤ a := by omega
      exact_mod_cast this
    have hnum : ((n : ℝ) + 1) * (a * (K * n)) ≤
        (a : ℝ) ^ (a + 3) * 4 ^ r * (4 * 2 ^ a * 4 ^ (r * (r + 3))) ^ n := by
      have h1 := brM_le a r n
      have h2 := succ_mul_self_le_four_pow n
      calc ((n : ℝ) + 1) * (a * (K * n))
          = (a : ℝ) ^ (a + 3) * (brM a r n * (((n : ℝ) + 1) * n)) := by
            rw [hK]
            ring
        _ ≤ (a : ℝ) ^ (a + 3) *
              ((4 : ℝ) ^ r * ((2 : ℝ) ^ a * 4 ^ (r * (r + 3))) ^ n * 4 ^ n) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul h1 h2 (by positivity) (by positivity)) (by positivity)
        _ = (a : ℝ) ^ (a + 3) * 4 ^ r * (4 * 2 ^ a * 4 ^ (r * (r + 3))) ^ n := by ring
    have hfin : ∀ x : ℝ, |x| ≤ d ^ a * (((n : ℝ) + 1) * (a * (K * n))) →
        |x| ≤ (a : ℝ) ^ (a + 3) * 4 ^ r * (Nat.lcmUpto n : ℝ) ^ a *
          (4 * 2 ^ a * 4 ^ (r * (r + 3))) ^ n := fun x hx => by
      refine hx.trans ?_
      rw [← hd]
      calc d ^ a * (((n : ℝ) + 1) * (a * (K * n)))
          ≤ d ^ a * ((a : ℝ) ^ (a + 3) * 4 ^ r * (4 * 2 ^ a * 4 ^ (r * (r + 3))) ^ n) :=
            mul_le_mul_of_nonneg_left hnum (by positivity)
        _ = (a : ℝ) ^ (a + 3) * 4 ^ r * d ^ a * (4 * 2 ^ a * 4 ^ (r * (r + 3))) ^ n := by ring
    have hda : 0 ≤ d ^ a := by positivity
    by_cases h0 : i = 0
    · refine hfin _ ?_
      rw [h0, hp0 0 rfl, hH, abs_mul, abs_neg, abs_of_nonneg hda]
      refine mul_le_mul_of_nonneg_left ?_ hda
      calc |∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.Icc 1 a,
              c i k * ∑ l ∈ Finset.Icc 1 k, 1 / (l : ℝ) ^ i|
          ≤ ∑ k ∈ Finset.range (n + 1), |∑ i ∈ Finset.Icc 1 a,
              c i k * ∑ l ∈ Finset.Icc 1 k, 1 / (l : ℝ) ^ i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.range (n + 1), (a : ℝ) * (K * n) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            calc |∑ i ∈ Finset.Icc 1 a, c i k * ∑ l ∈ Finset.Icc 1 k, 1 / (l : ℝ) ^ i|
                ≤ ∑ i ∈ Finset.Icc 1 a, |c i k * ∑ l ∈ Finset.Icc 1 k, 1 / (l : ℝ) ^ i| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _i ∈ Finset.Icc 1 a, K * n := by
                  refine Finset.sum_le_sum fun j hj => ?_
                  rw [abs_mul]
                  refine mul_le_mul (hcabs j hj k hk) ?_ (abs_nonneg _) hK0
                  have hterm : ∀ l ∈ Finset.Icc 1 k, (0 : ℝ) ≤ 1 / (l : ℝ) ^ j ∧
                      1 / (l : ℝ) ^ j ≤ 1 := fun l hl => by
                    have hl1 : (1 : ℝ) ≤ l := by
                      exact_mod_cast (Finset.mem_Icc.mp hl).1
                    have hp : (1 : ℝ) ≤ (l : ℝ) ^ j := one_le_pow₀ hl1
                    exact ⟨by positivity, by rw [div_le_one (by positivity)]; exact hp⟩
                  rw [abs_of_nonneg (Finset.sum_nonneg fun l hl => (hterm l hl).1)]
                  calc ∑ l ∈ Finset.Icc 1 k, 1 / (l : ℝ) ^ j
                      ≤ ∑ _l ∈ Finset.Icc 1 k, (1 : ℝ) :=
                        Finset.sum_le_sum fun l hl => (hterm l hl).2
                    _ = k := by simp
                    _ ≤ n := by exact_mod_cast hk'
              _ = (a : ℝ) * (K * n) := by simp
        _ = ((n : ℝ) + 1) * (a * (K * n)) := by simp
    · by_cases hi : i ∈ Finset.Icc 1 a
      · refine hfin _ ?_
        rw [hp1 i hi, abs_mul, abs_of_nonneg hda]
        refine mul_le_mul_of_nonneg_left ?_ hda
        calc |∑ k ∈ Finset.range (n + 1), c i k|
            ≤ ∑ k ∈ Finset.range (n + 1), |c i k| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k ∈ Finset.range (n + 1), K := Finset.sum_le_sum fun k hk => hcabs i hi k hk
          _ = ((n : ℝ) + 1) * K := by simp
          _ ≤ ((n : ℝ) + 1) * (a * (K * n)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              nlinarith [mul_nonneg hK0 (sub_nonneg.mpr hn0),
                mul_nonneg (mul_nonneg hK0 (le_trans zero_le_one hn0)) (sub_nonneg.mpr ha0)]
      · refine hfin _ ?_
        rw [hp2 i h0 hi]
        simp only [Int.cast_zero, abs_zero]
        positivity

/-- O3 control (wrong parity), smallest instance: with `a` even the same kernel produces an even
zeta value and no odd one. For `a = 2`, `r = 0`, `n = 0` the kernel is `1 / t^2` and the sum is
`ζ(2)`. -/
theorem o3_even_a_gives_even_zeta : brSum 2 0 0 = zetaR 2 := by
  unfold brSum zetaR brKernel
  refine tsum_congr fun k => ?_
  simp

private theorem pow_two_mul_le_four_pow (r : ℕ) : r ^ (2 * r) ≤ 4 ^ (r * r) := by
  have h : r ≤ 2 ^ r := Nat.lt_two_pow_self.le
  calc r ^ (2 * r) ≤ (2 ^ r) ^ (2 * r) := Nat.pow_le_pow_left h _
    _ = 4 ^ (r * r) := by
        rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
        congr 1
        ring

private theorem schedule_num (r : ℕ) :
    4 * 4 ^ (r * (r + 3)) * 3 ^ r * r ^ (2 * r) ≤ 4 ^ (2 * (r * r) + 4 * r + 1) := by
  have h1 : 3 ^ r ≤ 4 ^ r := Nat.pow_le_pow_left (by norm_num) r
  have h2 := pow_two_mul_le_four_pow r
  calc 4 * 4 ^ (r * (r + 3)) * 3 ^ r * r ^ (2 * r)
      ≤ 4 * 4 ^ (r * (r + 3)) * 4 ^ r * 4 ^ (r * r) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
    _ = 4 ^ (2 * (r * r) + 4 * r + 1) := by
        rw [show 2 * (r * r) + 4 * r + 1 = 1 + r * (r + 3) + r + r * r by ring, pow_add, pow_add,
          pow_add, pow_one]

private theorem schedule_decay (r a : ℕ) (hr : 3 * 220 ^ 2 ≤ r) (ha : a = 2 * (r * r) + 4 * r + 1) :
    220 ^ a * 3 ^ r < r ^ (a - 2 * r) := by
  have e1 : r ≤ a - 2 * r := by omega
  have e2 : a < 2 * (a - 2 * r) := by omega
  calc 220 ^ a * 3 ^ r < 220 ^ (2 * (a - 2 * r)) * 3 ^ (a - 2 * r) :=
        mul_lt_mul (Nat.pow_lt_pow_right (by norm_num) e2) (Nat.pow_le_pow_right (by norm_num) e1)
          (by positivity) (by positivity)
    _ = (3 * 220 ^ 2) ^ (a - 2 * r) := by rw [mul_pow, ← pow_mul, mul_comm]
    _ ≤ r ^ (a - 2 * r) := Nat.pow_le_pow_left hr _

private theorem sum_odd_reindex (g : ℕ → ℝ) (s : ℕ) :
    ∑ j ∈ Finset.range s, g (2 * j + 3) = ∑ i ∈ (Finset.Icc 3 (2 * s + 1)).filter Odd, g i := by
  refine Finset.sum_bij (fun j _ => 2 * j + 3) (fun j hj => ?_) (fun j _ j' _ h => by omega)
    (fun i hi => ?_) (fun _ _ => rfl)
  · have := Finset.mem_range.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨j + 1, by ring⟩⟩
  · obtain ⟨hi1, q, hq⟩ := Finset.mem_filter.mp hi
    have := Finset.mem_Icc.mp hi1
    exact ⟨q - 1, Finset.mem_range.mpr (by omega), by omega⟩

/-- Explicit rank lower bound: for `M ≥ 1`, with `W = 6969600` and `s = (W ^ M) ^ 2 + 2 * W ^ M`,
the `ℚ`-span of `{1, ζ(3), ζ(5), …, ζ(2s + 1)}` has dimension at least `M`. -/
theorem ball_rivoal_rank_at_explicit_s (M : ℕ) (hM : 1 ≤ M) :
    ∃ s : ℕ, s = 6969600 ^ M * 6969600 ^ M + 2 * 6969600 ^ M ∧ M ≤ Module.finrank ℚ
      (Submodule.span ℚ (insert (1 : ℝ) (Set.range fun j : Fin s => zetaR (2 * j.1 + 3)))) := by
  obtain ⟨W, hW⟩ : ∃ W : ℕ, W = 6969600 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = W ^ M := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = r * r + 2 * r := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = 2 * (r * r) + 4 * r + 1 := ⟨_, rfl⟩
  have hW1 : 3 * 220 ^ 2 ≤ W := by rw [hW]; norm_num
  have hWr : W ≤ r := by
    rw [hr]
    exact Nat.le_self_pow (by omega) W
  have hr3 : 3 * 220 ^ 2 ≤ r := hW1.trans hWr
  have hr1 : 1 ≤ r := le_trans (by norm_num) hr3
  have hra : 2 * r < a := by omega
  have haodd : Odd a := ⟨r * r + 2 * r, by rw [ha]; ring⟩
  have has : a = 2 * s + 1 := by omega
  refine ⟨s, by rw [hs, hr, hW], ?_⟩
  -- the real parameters
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (r : ℝ) := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by rw [hR]; exact_mod_cast hr1
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR1
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (220 : ℝ) ^ a := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 4 * 2 ^ a * 4 ^ (r * (r + 3)) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = P * (3 ^ r / R ^ (a - 2 * r)) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (18 * R) ^ a := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by rw [hP]; exact one_le_pow₀ (by norm_num)
  have hE4 : 4 ≤ E := by
    rw [hE]
    have h1 : (1 : ℝ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ 4 ^ (r * (r + 3)) := one_le_pow₀ (by norm_num)
    nlinarith
  have hY0 : 0 < Y := by rw [hY]; positivity
  have hZ0 : 0 < Z := by rw [hZ]; positivity
  have hZ1 : Z < 1 := by
    have h := schedule_decay r a hr3 ha
    have h' : P * 3 ^ r < R ^ (a - 2 * r) := by
      rw [hP, hR]
      exact_mod_cast h
    rw [hZ, ← mul_div_assoc, div_lt_one (by positivity)]
    exact h'
  have hA1 : (1 / (18 * R)) ^ a ≤ Z := by
    rw [hZ, ← mul_div_assoc, one_div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have h1 : R ^ (a - 2 * r) ≤ R ^ a := pow_le_pow_right₀ hR1 (Nat.sub_le _ _)
    have h2 : R ^ a ≤ (18 * R) ^ a := pow_le_pow_left₀ hR0.le (by linarith) a
    have h3 : (1 : ℝ) ≤ P * 3 ^ r :=
      one_le_mul_of_one_le_of_one_le hP1 (one_le_pow₀ (by norm_num))
    calc R ^ (a - 2 * r) ≤ (18 * R) ^ a := h1.trans h2
      _ = 1 * (18 * R) ^ a := (one_mul _).symm
      _ ≤ P * 3 ^ r * (18 * R) ^ a := mul_le_mul_of_nonneg_right h3 (by positivity)
  have hK3 : P * E * Y * Z ≤ (W : ℝ) ^ a := by
    have hsplit : Y = (18 : ℝ) ^ a * R ^ (2 * r) * R ^ (a - 2 * r) := by
      rw [hY, mul_pow, mul_assoc, ← pow_add]
      congr 2
      omega
    have hZR : R ^ (a - 2 * r) * Z = P * 3 ^ r := by
      rw [hZ]
      field_simp
    have hnum : E * 3 ^ r * R ^ (2 * r) ≤ (2 : ℝ) ^ a * 4 ^ a := by
      have h := schedule_num r
      rw [← ha] at h
      have h' : (4 : ℝ) * 4 ^ (r * (r + 3)) * 3 ^ r * R ^ (2 * r) ≤ 4 ^ a := by
        rw [hR]
        exact_mod_cast h
      calc E * 3 ^ r * R ^ (2 * r)
          = (2 : ℝ) ^ a * ((4 : ℝ) * 4 ^ (r * (r + 3)) * 3 ^ r * R ^ (2 * r)) := by
            rw [hE]
            ring
        _ ≤ (2 : ℝ) ^ a * 4 ^ a := mul_le_mul_of_nonneg_left h' (by positivity)
    have hW' : (220 : ℝ) ^ 2 * 18 * 2 * 4 = W := by
      rw [hW]
      norm_num
    calc P * E * Y * Z = (P * P * 18 ^ a) * (E * 3 ^ r * R ^ (2 * r)) := by
          rw [hsplit]
          linear_combination (P * E * 18 ^ a * R ^ (2 * r)) * hZR
      _ ≤ (P * P * 18 ^ a) * ((2 : ℝ) ^ a * 4 ^ a) := mul_le_mul_of_nonneg_left hnum (by positivity)
      _ = (W : ℝ) ^ a := by
          rw [hP, ← hW', mul_pow, mul_pow, mul_pow, ← pow_mul, two_mul, pow_add]
          ring
  have hK4 : R ^ a ≤ P * E * Y := by
    have h2 : R ^ a ≤ Y := by
      rw [hY]
      exact pow_le_pow_left₀ hR0.le (by linarith) a
    have h3 : (1 : ℝ) ≤ P * E := one_le_mul_of_one_le_of_one_le hP1 (by linarith)
    calc R ^ a = 1 * R ^ a := (one_mul _).symm
      _ ≤ P * E * Y := mul_le_mul h3 h2 (by positivity) (by positivity)
  -- the linear forms on even indices
  have hforms : ∀ m : ℕ, ∃ p : ℕ → ℤ, 1 ≤ m →
      ((Nat.lcmUpto (2 * m) : ℝ) ^ a * brSum a r (2 * m) =
        p 0 + ∑ i ∈ (Finset.Icc 3 a).filter Odd, (p i : ℝ) * zetaR i ∧
      ∀ i, |(p i : ℝ)| ≤ (a : ℝ) ^ (a + 3) * 4 ^ r * (Nat.lcmUpto (2 * m) : ℝ) ^ a *
        (4 * 2 ^ a * 4 ^ (r * (r + 3))) ^ (2 * m)) := fun m => by
    by_cases hm : 1 ≤ m
    · obtain ⟨p, hp⟩ := br_linear_form a r (2 * m) haodd hr1 hra (even_two_mul m) (by omega)
      exact ⟨p, fun _ => hp⟩
    · exact ⟨fun _ => 0, fun h => absurd h hm⟩
  choose p hp using hforms
  obtain ⟨ξ, hξ⟩ : ∃ ξ : Fin (s + 1) → ℝ,
      ξ = Fin.cons 1 (fun j : Fin s => zetaR (2 * j.1 + 3)) := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : ℕ → Fin (s + 1) → ℤ,
      ∀ m, l m = Fin.cons (p m 0) (fun j : Fin s => p m (2 * j.1 + 3)) := ⟨fun m => _, fun _ => rfl⟩
  have hval : ∀ m, 1 ≤ m → ∑ j, (l m j : ℝ) * ξ j =
      (Nat.lcmUpto (2 * m) : ℝ) ^ a * brSum a r (2 * m) := fun m hm => by
    rw [(hp m hm).1, hl m, hξ, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, mul_one]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun j => (p m (2 * j + 3) : ℝ) * zetaR (2 * j + 3)) s]
    have h := sum_odd_reindex (fun i => (p m i : ℝ) * zetaR i) s
    rw [← has] at h
    exact h
  have hlcm : ∀ m, (Nat.lcmUpto (2 * m) : ℝ) ^ a ≤ P ^ (2 * m) := fun m => by
    have e : P ^ (2 * m) = ((220 : ℝ) ^ (2 * m)) ^ a := by
      rw [hP, ← pow_mul, ← pow_mul, mul_comm]
    rw [e]
    exact pow_le_pow_left₀ (by positivity) (lcmUpto_le_220_pow (2 * m)) a
  have hS0 : ∀ m, 1 ≤ m → 0 < brSum a r (2 * m) := fun m hm => by
    have hlow := brSum_lower a r (2 * m) hr1 hra (by omega)
    rw [← hR] at hlow
    exact lt_of_lt_of_le (by positivity) hlow
  have hl_bd : ∀ᶠ m in Filter.atTop, ∀ j,
      |(l m j : ℝ)| ≤ ((a : ℝ) ^ (a + 3) * 4 ^ r) * ((P * E) ^ 2) ^ m := by
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm j
    have key : ∀ i, |(p m i : ℝ)| ≤ ((a : ℝ) ^ (a + 3) * 4 ^ r) * ((P * E) ^ 2) ^ m := fun i => by
      refine ((hp m hm).2 i).trans ?_
      rw [← hE, (pow_mul (P * E) 2 m).symm, mul_pow]
      calc (a : ℝ) ^ (a + 3) * 4 ^ r * (Nat.lcmUpto (2 * m) : ℝ) ^ a * E ^ (2 * m)
          ≤ (a : ℝ) ^ (a + 3) * 4 ^ r * P ^ (2 * m) * E ^ (2 * m) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hlcm m) (by positivity)) (by positivity)
        _ = (a : ℝ) ^ (a + 3) * 4 ^ r * (P ^ (2 * m) * E ^ (2 * m)) := by ring
    rw [hl m]
    refine Fin.cases ?_ (fun j' => ?_) j
    · simpa using key 0
    · simpa using key (2 * j'.1 + 3)
  have hhi : ∀ᶠ m in Filter.atTop, |∑ j, (l m j : ℝ) * ξ j| ≤ 2 * (Z ^ 2) ^ m := by
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hup := brSum_upper a r (2 * m) hr1 hra (by omega)
    rw [← hR] at hup
    rw [hval m hm, abs_of_nonneg (mul_nonneg (by positivity) (hS0 m hm).le),
      (pow_mul Z 2 m).symm, hZ, mul_pow]
    calc (Nat.lcmUpto (2 * m) : ℝ) ^ a * brSum a r (2 * m)
        ≤ P ^ (2 * m) * (2 * (3 ^ r / R ^ (a - 2 * r)) ^ (2 * m)) :=
          mul_le_mul (hlcm m) hup (hS0 m hm).le (by positivity)
      _ = 2 * (P ^ (2 * m) * (3 ^ r / R ^ (a - 2 * r)) ^ (2 * m)) := by ring
  have hlo : ∀ᶠ m in Filter.atTop,
      (1 / (2 * R + 1)) ^ a * (((1 / (18 * R)) ^ a) ^ 2) ^ m ≤ |∑ j, (l m j : ℝ) * ξ j| := by
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hlow := brSum_lower a r (2 * m) hr1 hra (by omega)
    rw [← hR] at hlow
    have hd1 : (1 : ℝ) ≤ (Nat.lcmUpto (2 * m) : ℝ) ^ a :=
      one_le_pow₀ (by exact_mod_cast Nat.lcmUpto_pos (2 * m))
    rw [hval m hm, abs_of_nonneg (mul_nonneg (by positivity) (hS0 m hm).le),
      (pow_mul ((1 / (18 * R)) ^ a) 2 m).symm]
    calc (1 / (2 * R + 1)) ^ a * ((1 / (18 * R)) ^ a) ^ (2 * m) ≤ brSum a r (2 * m) := hlow
      _ = 1 * brSum a r (2 * m) := (one_mul _).symm
      _ ≤ (Nat.lcmUpto (2 * m) : ℝ) ^ a * brSum a r (2 * m) :=
          mul_le_mul_of_nonneg_right hd1 (hS0 m hm).le
  -- the criterion
  have hcrit := sandwich_rank ξ l (α₁ := ((1 / (18 * R)) ^ a) ^ 2) (α₂ := Z ^ 2)
    (β := (P * E) ^ 2) (C := (a : ℝ) ^ (a + 3) * 4 ^ r) (c₁ := (1 / (2 * R + 1)) ^ a) (c₂ := 2)
    (by positivity) (pow_le_pow_left₀ (by positivity) hA1 2)
    (pow_lt_one₀ hZ0.le hZ1 two_ne_zero)
    (one_lt_pow₀ (by nlinarith : (1 : ℝ) < P * E) two_ne_zero)
    (by
      have : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
      positivity)
    (by positivity) two_pos hl_bd hlo hhi
  have hrange : Set.range ξ = insert (1 : ℝ) (Set.range fun j : Fin s => zetaR (2 * j.1 + 3)) := by
    rw [hξ, Fin.range_cons]
  rw [hrange] at hcrit
  have hYinv : (1 / (18 * R)) ^ a = 1 / Y := by rw [hY, one_div_pow]
  have e1 : (P * E) ^ 2 / ((1 / (18 * R)) ^ a) ^ 2 = (P * E * Y) ^ 2 := by
    rw [hYinv]
    field_simp
  have e2 : (P * E) ^ 2 * Z ^ 2 / ((1 / (18 * R)) ^ a) ^ 2 = (P * E * Y * Z) ^ 2 := by
    rw [hYinv]
    field_simp
  rw [e1, e2] at hcrit
  have hW2 : (1 : ℝ) < ((W : ℝ) ^ a) ^ 2 := by
    have hWr1 : (1 : ℝ) < W := by
      have : 1 < W := lt_of_lt_of_le (by norm_num) hW1
      exact_mod_cast this
    exact one_lt_pow₀ (one_lt_pow₀ hWr1 (by omega)) two_ne_zero
  have hleft : (((W : ℝ) ^ a) ^ 2) ^ M ≤ (P * E * Y) ^ 2 := by
    have e : (((W : ℝ) ^ a) ^ 2) ^ M = (R ^ a) ^ 2 := by
      rw [hR, hr]
      push_cast
      ring
    rw [e]
    exact pow_le_pow_left₀ (by positivity) hK4 2
  have hright : ((P * E * Y * Z) ^ 2) ^ Module.finrank ℚ (Submodule.span ℚ
      (insert (1 : ℝ) (Set.range fun j : Fin s => zetaR (2 * j.1 + 3)))) ≤
      (((W : ℝ) ^ a) ^ 2) ^ Module.finrank ℚ (Submodule.span ℚ
        (insert (1 : ℝ) (Set.range fun j : Fin s => zetaR (2 * j.1 + 3)))) :=
    pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hK3 2) _
  exact (pow_le_pow_iff_right₀ hW2).mp (hleft.trans (hcrit.trans hright))

/-- **Ball-Rivoal rank growth.** The dimension over `ℚ` of the span of
`1, ζ(3), ζ(5), …, ζ(2s + 1)` is unbounded in `s`. -/
theorem ball_rivoal_rank_growth : RankGrowth := by
  intro M
  rcases Nat.eq_zero_or_pos M with h0 | hpos
  · exact ⟨0, by rw [h0]; exact Nat.zero_le _⟩
  · obtain ⟨s, _, hs⟩ := ball_rivoal_rank_at_explicit_s M hpos
    exact ⟨s, hs⟩

/-- **Ball-Rivoal (2000/2001), the statement `infinite_irrational_at_odd` of
`google-deepmind/formal-conjectures`.** Infinitely many odd zeta values are irrational. The
value at `n = 0` is Mathlib's convention for `riemannZeta 1` and plays no role. -/
theorem infinite_irrational_at_odd :
    { n : ℕ | ∃ x : ℝ, Irrational x ∧ riemannZeta (2 * n + 1) = x }.Infinite :=
  infinite_irrational_at_odd_of_rankGrowth ball_rivoal_rank_growth

/-- Conformance check: the text of the upstream statement, written there with `∃ x,` and no
type ascription, is proved by the same term. -/
example : { n : ℕ | ∃ x, Irrational x ∧ riemannZeta (2 * n + 1) = x }.Infinite :=
  infinite_irrational_at_odd

/-- **Ball-Rivoal, real series form.** The series `∑ 1 / (k + 1)^(2n + 1)` is irrational for
infinitely many `n`. -/
theorem infinite_irrational_zeta_odd_real :
    { n : ℕ | Irrational (∑' k : ℕ, (1 : ℝ) / ((k + 1 : ℝ) ^ (2 * n + 1))) }.Infinite :=
  infinite_irrational_zetaR_odd ball_rivoal_rank_growth

/-- **Ball-Rivoal, rank form.** The dimension over `ℚ` of the span of `1` and the values
`riemannZeta 3, riemannZeta 5, …, riemannZeta (2s + 1)` is unbounded in `s`. -/
theorem ball_rivoal_finrank_riemannZeta_odd_unbounded :
    ∀ M : ℕ, ∃ s : ℕ, M ≤ Module.finrank ℚ (Submodule.span ℚ
      (insert (1 : ℝ) ((fun j : Fin s => (riemannZeta (2 * j.1 + 3)).re) '' Set.univ))) :=
  finrank_riemannZeta_odd_unbounded ball_rivoal_rank_growth

end PiTower.Round8BallRivoalOddZeta
