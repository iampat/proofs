import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Analytic.Order
import Mathlib.Data.Nat.Choose.Sum
import PiTower.Verified.IteratedExpGrowthWall

/-!
# Multi-Term Iterated-Exponential Growth Wall Closure
(`PiTower.Verified.IteratedExpGrowthWallClosure`, Round 5 Track `R5.15d`)

Closes the multi-term cancellation question left open in `WAVE3_HANKEL_AND_ITERATED_EXP_AUDIT.md`
Section 4.7 and `PiTower.Verified.IteratedExpGrowthWall`, for general `N`-term polynomial-exponential
auxiliary sums
$$F(u) := \sum_{j = 0}^{N} P_j(u) \, (\mathrm{tetU}\; h\; u)^j, \qquad
  P_j \in \mathbb{C}[X],\; h \ge 2,\; N \ge 1,\; P_N \ne 0$$
(in particular `towerU 2 u = exp (u * exp u)` at `h = 2`), as well as general multivariate
polynomials `Q ∈ ℂ[u, e^u, z^z, ^3 z, ^4 z]` depending nontrivially on at least one infinite-order
tower generator (`z^z`, `^3 z`, or `^4 z`).

## Main Results

1. **Height-free Lagrange lower bound & quantitative multi-term dominance (Section 2).**
   - `leadingCoeff_eq_sum_lagrange` and `prod_abs_sub_fin_eq_factorial`: exact Lagrange
     interpolation leading-coefficient identity on `d + 1` equally spaced real nodes.
   - `exists_eval_norm_ge_lagrange`: for every `P : ℂ[X]` and `a < b`, there is `x ∈ [a, b]` with
     `‖P.leadingCoeff‖ * (d! / 2^d) * ((b - a) / max d 1)^d ≤ ‖P.eval x‖`, completely independent
     of the lower coefficients (height) of `P`.
   - `exists_multiTermTet_norm_ge_quantitative` and
     `exists_multiTermTet_norm_ge_of_coeff_bound`: explicit, effective lower bound on
     `[log π + R / 2, log π + R]` whenever the double-exponential leading term beats the lower-term
     polynomial bound, applicable even to varying Siegel auxiliary families whose degrees and
     logarithmic heights grow polynomially in `T`.
2. **Exact-ray asymptotic dominance, algebraic linear independence & full tower lift (Section 3).**
   - `multiTermTet_eventually_norm_ge`: along the positive real ray `u = log π + R`, the leading
     term dominates with full exponent `exp (N * (log π + R) * π * e^R)` (no `R / 2` loss).
   - `tetU_powers_poly_linearIndependent` (`h ≥ 1`) and `towerU2_powers_poly_linearIndependent`:
     self-contained proof that `1, tetU h, ..., (tetU h)^N` are `ℂ[X]`-linearly independent as
     functions `ℂ → ℂ`.
   - `mvPoly_realTowerDesc_eventually_norm_ge_pow` and `towerUPolyEval_eventually_ge_exp_exp`:
     inductive dominance for arbitrary-height `MvPolynomial (Fin r) ℂ` in the real tower scales,
     proving that EVERY `Q ∈ ℂ[u, e^u, z^z, ^3 z, ^4 z] \ ℂ[u, e^u]` eventually satisfies
     `exp (e^R) ≤ ‖Q(towerU 0..4 (log π + R))‖`.
3. **Infinite entire order (Section 4).**
   - `multiTermTet_infinite_order`, `multiTerm_towerU_infinite_order`, and
     `towerUPolyEval_infinite_order`: every non-polynomial `F ∈ ℂ[u, tetU h u] \ ℂ[u]` (`h ≥ 2`)
     and every `Q ∈ ℂ[u, e^u, z^z, ^3 z, ^4 z] \ ℂ[u, e^u]` beats `exp (A * R^k)` for EVERY
     finite order `k : ℕ` and constant `A : ℝ`.
4. **Uniform all-radius Cauchy-ratio growth wall (Section 5).**
   - `exists_lower_bound_on_closedBall_of_entire_ne_zero`: any nonzero entire `f : ℂ → ℂ` satisfies
     `a * R^m ≤ max_{|u - c| ≤ R} ‖f u‖` for all `R > 0`, via analytic order and Cauchy's estimate.
   - `entire_infinite_order_cauchy_wall_uniform`, `multiTermTet_growth_wall_uniform`,
     `multiTerm_towerU_growth_wall_uniform`, and `towerUPolyEval_growth_wall_uniform`: eventually
     in `T : ℕ`, for EVERY radius `R > 0`, there exists `u` with `‖u - log π‖ ≤ R` and
     `(T / (e log T))^T * R^T ≤ T! * ‖F u‖`.
5. **Multi-point Schwarz-lemma extrapolation & deficit wall (Section 6).**
   - `exists_entire_factor_of_vanishing_at_finset` and `multipoint_schwarz_lemma`: kernel-checked
     complex-analytic multi-point Schwarz lemma for an entire function vanishing to order `T` at
     `S` distinct points in `closedBall c r` (`2r < R`), yielding
     `‖F w‖ ≤ (2r / (R - r))^(S * T) * M`.
   - `multiTerm_towerU_schwarz_deficit`, `multiTerm_towerU_schwarz_deficit_tendsto`,
     `multiTerm_towerU_schwarz_extrapolation_wall`, and `towerUPolyEval_schwarz_deficit`: for
     sufficiently large `S * T`, uniformly for ALL `r ≥ 1/2` and ALL `R > 2r`, the Schwarz gain
     `S T log (R / (2r)) - log M_F(R)` is capped at `S T log log (S T)`, so the Schwarz upper
     bound `(2r / (R - r))^(S T) * M` never drops below `(log (S T))^{-(S T)}`.
6. **O3 necessity and finite-order separation witnesses (Section 7).**
   - `o3_deg_zero_finite_order`: `N = 0` (`F = P₀`) has finite order `1` (necessity of `N ≥ 1`).
   - `o3_height_one_finite_order`: `h = 1` (`tetU 1 u = e^u`) has finite order `1` (necessity of
     `h ≥ 2`).
   - `o3_two_var_towerU_finite_order`: every `Q ∈ ℂ[u, e^u]` has finite order `1` (exact dichotomy
     on `ℂ[u, e^u, z^z, ^3 z, ^4 z]`).
   - `o3_finite_order_beats_cauchy_wall` and `o3_finite_order_beats_schwarz_cap`: EVERY finite-order
     entire function (for ANY order `k ≥ 1`, `C ≥ 1`, `A > 0`) strictly beats BOTH the uniform
     Cauchy-ratio wall and the Schwarz-gain cap, certifying full order-sensitivity.

## O5 Honest Framing & Scope
Novelty tag: `first formalization` (Lean 4) of these elementary multi-term growth, Lagrange
dominance, and Schwarz-deficit closure theorems; the mathematics is routine complex analysis and
polynomial algebra. Evidence class: `Lean kernel`. External / Human Gate: `no`.
Scope note (Audit §4.7): for fixed `P` (or `Q`), the thresholds `R₀(P)` and `T₀(P)` depend on `P`;
for varying Siegel auxiliary families `F_T` with polynomial degrees and exponential heights,
`exists_multiTermTet_norm_ge_of_coeff_bound` gives an explicit height-free threshold on `R`.
No claim is made here that methods outside the auxiliary-function Schwarz/Cauchy architecture
cannot succeed.
-/

namespace PiTower.IteratedExpGrowthWallClosure

open Filter Topology Polynomial Metric
open PiTower.IteratedExpGrowthWall
open PiTower.FunctionalTowerAndModularDenom

/-! ## Section 1: Definitions & Entirety of Multi-Term Tower Auxiliary Sums -/

/-- General `N`-term polynomial-exponential auxiliary sum at tetration height `h`:
`F(u) = ∑_{j = 0}^N P_j(u) * (tetU h u)^j`. -/
noncomputable def multiTermTet (h N : ℕ) (P : Fin (N + 1) → Polynomial ℂ) (u : ℂ) : ℂ :=
  ∑ j : Fin (N + 1), (P j).eval u * (tetU h u) ^ j.1

/-- General `N`-term `z^z` (`towerU 2`) polynomial-exponential auxiliary sum:
`F(u) = ∑_{j = 0}^N P_j(u) * (towerU 2 u)^j`. -/
noncomputable def multiTermTowerU2 (N : ℕ) (P : Fin (N + 1) → Polynomial ℂ) (u : ℂ) : ℂ :=
  ∑ j : Fin (N + 1), (P j).eval u * (towerU 2 u) ^ j.1

/-- Evaluation of a 5-variable complex polynomial on `(u, e^u, z^z, ^3 z, ^4 z)`. -/
noncomputable def towerUPolyEval (Q : MvPolynomial (Fin 5) ℂ) (u : ℂ) : ℂ :=
  MvPolynomial.eval (fun j => towerU j u) Q

theorem multiTermTowerU2_eq_multiTermTet (N : ℕ) (P : Fin (N + 1) → Polynomial ℂ) :
    multiTermTowerU2 N P = multiTermTet 2 N P := by
  funext u
  simp [multiTermTowerU2, multiTermTet, towerU, tetU]

/-- Polynomial evaluation on `ℂ` is entire. -/
theorem differentiable_poly_eval (p : Polynomial ℂ) : Differentiable ℂ (fun u : ℂ => p.eval u) := by
  simp_rw [Polynomial.eval_eq_sum_range]
  exact Differentiable.fun_sum fun m _ => (differentiable_const _).mul (differentiable_id.pow m)

/-- Every multi-term `tetU h` auxiliary sum is entire. -/
theorem differentiable_multiTermTet (h N : ℕ) (P : Fin (N + 1) → Polynomial ℂ) :
    Differentiable ℂ (multiTermTet h N P) := by
  unfold multiTermTet
  exact Differentiable.fun_sum fun j _ =>
    (differentiable_poly_eval (P j)).mul ((differentiable_tetU h).pow j.1)

/-- Every multi-term `towerU 2` auxiliary sum is entire. -/
theorem differentiable_multiTermTowerU2 (N : ℕ) (P : Fin (N + 1) → Polynomial ℂ) :
    Differentiable ℂ (multiTermTowerU2 N P) := by
  rw [multiTermTowerU2_eq_multiTermTet]
  exact differentiable_multiTermTet 2 N P

/-- Every multivariate polynomial in the five entire `u`-chart tower functions is entire. -/
theorem differentiable_towerUPolyEval (Q : MvPolynomial (Fin 5) ℂ) :
    Differentiable ℂ (towerUPolyEval Q) := by
  unfold towerUPolyEval
  induction Q using MvPolynomial.induction_on with
  | C a =>
    simp [MvPolynomial.eval_C]
  | add p q hp hq =>
    simp only [map_add]
    exact hp.fun_add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.fun_mul (differentiable_towerU i)

/-! ## Section 2: Height-Free Lagrange Lower Bound & Quantitative Dominance -/

/-- **Lagrange leading-coefficient identity.** For any `P : ℂ[X]` and any injective family of
`P.natDegree + 1` nodes `v : Fin (P.natDegree + 1) → ℂ`,
`P.leadingCoeff = ∑ i, P.eval (v i) * (∏ j ≠ i, (v i - v j))⁻¹`. -/
theorem leadingCoeff_eq_sum_lagrange (P : Polynomial ℂ)
    (v : Fin (P.natDegree + 1) → ℂ) (hv : Function.Injective v) :
    P.leadingCoeff =
      ∑ i : Fin (P.natDegree + 1),
        P.eval (v i) * (∏ j ∈ Finset.univ.erase i, (v i - v j))⁻¹ := by
  have hvs : Set.InjOn v (Finset.univ : Finset (Fin (P.natDegree + 1))) := fun a _ b _ h => hv h
  have hdeg : P.degree < ((Finset.univ : Finset (Fin (P.natDegree + 1))).card : WithBot ℕ) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self P.natDegree))
  have hinterp := Lagrange.eq_interpolate (v := v) (s := Finset.univ) hvs hdeg
  have hcoeff := congrArg (fun q : Polynomial ℂ => q.coeff P.natDegree) hinterp
  rw [Polynomial.coeff_natDegree] at hcoeff
  rw [hcoeff, Lagrange.interpolate_apply,
    show (∑ i : Fin (P.natDegree + 1),
      Polynomial.C (P.eval (v i)) * Lagrange.basis Finset.univ v i).coeff P.natDegree =
      ∑ i : Fin (P.natDegree + 1),
        (Polynomial.C (P.eval (v i)) * Lagrange.basis Finset.univ v i).coeff P.natDegree from
      map_sum (Polynomial.lcoeff ℂ P.natDegree) _ _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_C_mul]
  have hnd : (Lagrange.basis Finset.univ v i).natDegree = P.natDegree := by
    rw [Lagrange.natDegree_basis hvs (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  rw [← Lagrange.leadingCoeff_basis hvs (Finset.mem_univ i), Polynomial.leadingCoeff, hnd]

/-- Product of integer distances from node `i` to all other nodes in `{0, ..., d}` equals
`i! * (d - i)!`. -/
theorem prod_abs_sub_fin_eq_factorial (d : ℕ) (i : Fin (d + 1)) :
    ∏ j ∈ Finset.univ.erase i, |(i.1 : ℝ) - (j.1 : ℝ)| =
      (i.1.factorial : ℝ) * ((d - i.1).factorial : ℝ) := by
  have hpart : Finset.univ.erase i =
      (Finset.univ.filter fun j : Fin (d + 1) => j.1 < i.1) ∪
      (Finset.univ.filter fun j : Fin (d + 1) => i.1 < j.1) := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
      true_and]
    constructor
    · intro hne
      have hne' : j.1 ≠ i.1 := fun h => hne (Fin.ext h)
      omega
    · intro h hji
      subst hji
      omega
  have hdisj : Disjoint (Finset.univ.filter fun j : Fin (d + 1) => j.1 < i.1)
      (Finset.univ.filter fun j : Fin (d + 1) => i.1 < j.1) := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2
    omega
  rw [hpart, Finset.prod_union hdisj]
  congr 1
  · -- Left factor: `∏_{j < i} (i - j) = i!`
    have hbij :
        ∏ j ∈ Finset.univ.filter (fun j : Fin (d + 1) => j.1 < i.1), |(i.1 : ℝ) - (j.1 : ℝ)| =
          ∏ k ∈ Finset.range i.1, ((k + 1 : ℕ) : ℝ) := by
      refine Finset.prod_bij (fun j hj => i.1 - 1 - j.1) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter] at hj
        rw [Finset.mem_range]
        omega
      · intro a ha b hb hab
        rw [Finset.mem_filter] at ha hb
        exact Fin.ext (by omega)
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨⟨i.1 - 1 - k, by omega⟩, ?_, by dsimp; omega⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by dsimp; omega⟩
      · intro j hj
        rw [Finset.mem_filter] at hj
        have hle : (j.1 : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast hj.2.le
        rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        have hnat : i.1 = (i.1 - 1 - j.1 + 1) + j.1 := by omega
        have hcast : (i.1 : ℝ) = ((i.1 - 1 - j.1 + 1 : ℕ) : ℝ) + (j.1 : ℝ) := by
          exact_mod_cast hnat
        linarith
    rw [hbij]
    have hfac : ∀ n : ℕ, ∏ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) = (n.factorial : ℝ) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
        push_cast
        ring
    exact hfac i.1
  · -- Right factor: `∏_{i < j} (j - i) = (d - i)!`
    have hbij :
        ∏ j ∈ Finset.univ.filter (fun j : Fin (d + 1) => i.1 < j.1), |(i.1 : ℝ) - (j.1 : ℝ)| =
          ∏ k ∈ Finset.range (d - i.1), ((k + 1 : ℕ) : ℝ) := by
      refine Finset.prod_bij (fun j _ => j.1 - i.1 - 1) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter] at hj
        rw [Finset.mem_range]
        omega
      · intro a ha b hb hab
        rw [Finset.mem_filter] at ha hb
        exact Fin.ext (by omega)
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨⟨i.1 + k + 1, by omega⟩, ?_, by dsimp; omega⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by dsimp; omega⟩
      · intro j hj
        rw [Finset.mem_filter] at hj
        have hle : (i.1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast hj.2.le
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
        have hnat : j.1 = (j.1 - i.1 - 1 + 1) + i.1 := by omega
        have hcast : (j.1 : ℝ) = ((j.1 - i.1 - 1 + 1 : ℕ) : ℝ) + (i.1 : ℝ) := by
          exact_mod_cast hnat
        linarith
    rw [hbij]
    have hfac : ∀ n : ℕ, ∏ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) = (n.factorial : ℝ) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
        push_cast
        ring
    exact hfac (d - i.1)

/-- Sum of inverse node-product weights over `d + 1` integer nodes equals `2^d / d!`. -/
theorem sum_inv_factorial_mul_sub_factorial (d : ℕ) :
    ∑ i : Fin (d + 1), ((i.1.factorial : ℝ) * ((d - i.1).factorial : ℝ))⁻¹ =
      (2 : ℝ) ^ d / (d.factorial : ℝ) := by
  have hd_ne : (d.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
  have hterm : ∀ i : Fin (d + 1),
      ((i.1.factorial : ℝ) * ((d - i.1).factorial : ℝ))⁻¹ =
        (d.choose i.1 : ℝ) / (d.factorial : ℝ) := by
    intro i
    have hhi : i.1 ≤ d := Nat.lt_succ_iff.mp i.2
    have hch : (d.choose i.1 : ℝ) * ((i.1.factorial : ℝ) * ((d - i.1).factorial : ℝ)) =
        (d.factorial : ℝ) := by
      have hnat : d.choose i.1 * (i.1.factorial * (d - i.1).factorial) = d.factorial := by
        rw [← mul_assoc]
        exact Nat.choose_mul_factorial_mul_factorial hhi
      exact_mod_cast hnat
    have hden_ne : (i.1.factorial : ℝ) * ((d - i.1).factorial : ℝ) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero i.1)
        (by exact_mod_cast Nat.factorial_ne_zero (d - i.1))
    rw [eq_div_iff hd_ne, inv_mul_eq_iff_eq_mul₀ hden_ne, mul_comm, hch]
  simp_rw [hterm, ← Finset.sum_div]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun k => (d.choose k : ℝ)) (d + 1)]
  exact_mod_cast Nat.sum_range_choose d

/-- **Height-free Lagrange lower bound on any real interval `[a, b]` (`a < b`).**
For ANY complex polynomial `P : ℂ[X]` of degree `d = P.natDegree`, there exists a real point
`x ∈ [a, b]` (chosen among `d + 1` equally spaced points) such that
`‖P.leadingCoeff‖ * (d! / 2^d) * ((b - a) / max d 1)^d ≤ ‖P.eval (x : ℂ)‖`.
This bound depends ONLY on `‖P.leadingCoeff‖` and `d`, with ZERO dependence on the remaining
coefficients (height) of `P`. -/
theorem exists_eval_norm_ge_lagrange (P : Polynomial ℂ) {a b : ℝ} (hab : a < b) :
    ∃ x : ℝ, a ≤ x ∧ x ≤ b ∧
      ‖P.leadingCoeff‖ * ((P.natDegree.factorial : ℝ) / (2 : ℝ) ^ P.natDegree) *
        ((b - a) / (max P.natDegree 1 : ℕ)) ^ P.natDegree ≤ ‖P.eval (x : ℂ)‖ := by
  set d := P.natDegree
  by_cases hd0 : d = 0
  · refine ⟨a, le_rfl, hab.le, ?_⟩
    have hPeq : P = Polynomial.C P.leadingCoeff := by
      rw [Polynomial.leadingCoeff, show P.natDegree = 0 from hd0]
      exact Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hev : P.eval (a : ℂ) = P.leadingCoeff := by
      conv_lhs => rw [hPeq]
      simp
    rw [hev, hd0]
    simp
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    have hmax : max d 1 = d := Nat.max_eq_left hd_pos
    set h : ℝ := (b - a) / (d : ℝ) with hh_def
    have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) (by exact_mod_cast hd_pos)
    let xr : Fin (d + 1) → ℝ := fun i => a + (i.1 : ℝ) * h
    let v : Fin (d + 1) → ℂ := fun i => (xr i : ℂ)
    have hv_inj : Function.Injective v := by
      intro i j hij
      have hreal : xr i = xr j := Complex.ofReal_injective hij
      have hmul : (i.1 : ℝ) * h = (j.1 : ℝ) * h := by linarith [hreal]
      have hnat : (i.1 : ℝ) = (j.1 : ℝ) := mul_right_cancel₀ hh_pos.ne' hmul
      exact Fin.ext (by exact_mod_cast hnat)
    have hxr_mem : ∀ i : Fin (d + 1), a ≤ xr i ∧ xr i ≤ b := by
      intro i
      constructor
      · have hi0 : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg i.1
        dsimp [xr]
        nlinarith
      · have hid : (i.1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp i.2
        have hhd : (d : ℝ) * h = b - a := mul_div_cancel₀ (b - a) (by exact_mod_cast hd_pos.ne')
        dsimp [xr]
        nlinarith
    have hlead := leadingCoeff_eq_sum_lagrange P v hv_inj
    have hprod : ∀ i : Fin (d + 1),
        ‖∏ j ∈ Finset.univ.erase i, (v i - v j)‖ =
          h ^ d * ((i.1.factorial : ℝ) * ((d - i.1).factorial : ℝ)) := by
      intro i
      rw [norm_prod]
      have hfac_eq : ∀ j ∈ Finset.univ.erase i, ‖v i - v j‖ = h * |(i.1 : ℝ) - (j.1 : ℝ)| := by
        intro j _
        dsimp [v, xr]
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have hsub : a + (i.1 : ℝ) * h - (a + (j.1 : ℝ) * h) = h * ((i.1 : ℝ) - (j.1 : ℝ)) := by
          ring
        rw [hsub, abs_mul, abs_of_pos hh_pos]
      rw [Finset.prod_congr rfl hfac_eq, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        Nat.add_sub_cancel, prod_abs_sub_fin_eq_factorial]
    -- Maximize `‖P.eval (v i)‖` over `i : Fin (d + 1)`
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (d + 1)))
      (fun i => ‖P.eval (v i)‖) Finset.univ_nonempty
    refine ⟨xr i₀, (hxr_mem i₀).1, (hxr_mem i₀).2, ?_⟩
    have hnorm_lead : ‖P.leadingCoeff‖ ≤
        ‖P.eval (v i₀)‖ * ((2 : ℝ) ^ d / (h ^ d * (d.factorial : ℝ))) := by
      calc ‖P.leadingCoeff‖
          = ‖∑ i : Fin (d + 1),
              P.eval (v i) * (∏ j ∈ Finset.univ.erase i, (v i - v j))⁻¹‖ := by
            rw [hlead]
        _ ≤ ∑ i : Fin (d + 1),
              ‖P.eval (v i) * (∏ j ∈ Finset.univ.erase i, (v i - v j))⁻¹‖ :=
            norm_sum_le _ _
        _ = ∑ i : Fin (d + 1),
              ‖P.eval (v i)‖ * (h ^ d * ((i.1.factorial : ℝ) * ((d - i.1).factorial : ℝ)))⁻¹ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [norm_mul, norm_inv, hprod i]
        _ ≤ ∑ i : Fin (d + 1),
              ‖P.eval (v i₀)‖ * (h ^ d * ((i.1.factorial : ℝ) * ((d - i.1).factorial : ℝ)))⁻¹ := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact mul_le_mul_of_nonneg_right (hi₀ i (Finset.mem_univ i)) (by positivity)
        _ = ‖P.eval (v i₀)‖ * (h ^ d)⁻¹ *
              ∑ i : Fin (d + 1), ((i.1.factorial : ℝ) * ((d - i.1).factorial : ℝ))⁻¹ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [mul_inv, mul_assoc]
        _ = ‖P.eval (v i₀)‖ * (h ^ d)⁻¹ * ((2 : ℝ) ^ d / (d.factorial : ℝ)) := by
            rw [sum_inv_factorial_mul_sub_factorial d]
        _ = ‖P.eval (v i₀)‖ * ((2 : ℝ) ^ d / (h ^ d * (d.factorial : ℝ))) := by
            ring
    have hfac_pos : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    have hhd_pos : (0 : ℝ) < h ^ d := pow_pos hh_pos d
    rw [hmax]
    have hgoal : ‖P.leadingCoeff‖ * ((d.factorial : ℝ) / (2 : ℝ) ^ d) * h ^ d ≤ ‖P.eval (v i₀)‖ := by
      have hmul := mul_le_mul_of_nonneg_right hnorm_lead
        (show 0 ≤ h ^ d * (d.factorial : ℝ) / (2 : ℝ) ^ d by positivity)
      have hrhs : ‖P.eval (v i₀)‖ * ((2 : ℝ) ^ d / (h ^ d * (d.factorial : ℝ))) *
          (h ^ d * (d.factorial : ℝ) / (2 : ℝ) ^ d) = ‖P.eval (v i₀)‖ := by
        field_simp
      rw [hrhs] at hmul
      linarith [show ‖P.leadingCoeff‖ * ((d.factorial : ℝ) / (2 : ℝ) ^ d) * h ^ d =
        ‖P.leadingCoeff‖ * (h ^ d * (d.factorial : ℝ) / (2 : ℝ) ^ d) by ring]
    simpa [v, hh_def] using hgoal

/-- Elementary coefficient-sum upper bound on polynomial evaluation for `‖z‖ ≤ M`, `1 ≤ M`. -/
theorem poly_norm_le_sum_coeffs (P : Polynomial ℂ) {z : ℂ} {M : ℝ} (hM1 : 1 ≤ M)
    (hz : ‖z‖ ≤ M) :
    ‖P.eval z‖ ≤ (∑ m ∈ Finset.range (P.natDegree + 1), ‖P.coeff m‖) * M ^ P.natDegree := by
  rw [Polynomial.eval_eq_sum_range]
  calc ‖∑ m ∈ Finset.range (P.natDegree + 1), P.coeff m * z ^ m‖
      ≤ ∑ m ∈ Finset.range (P.natDegree + 1), ‖P.coeff m * z ^ m‖ := norm_sum_le _ _
    _ = ∑ m ∈ Finset.range (P.natDegree + 1), ‖P.coeff m‖ * ‖z‖ ^ m := by
        refine Finset.sum_congr rfl fun m _ => by rw [norm_mul, norm_pow]
    _ ≤ ∑ m ∈ Finset.range (P.natDegree + 1), ‖P.coeff m‖ * M ^ P.natDegree := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hmd : m ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hpow : ‖z‖ ^ m ≤ M ^ P.natDegree :=
          (pow_le_pow_left₀ (norm_nonneg z) hz m).trans (pow_le_pow_right₀ hM1 hmd)
        exact mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    _ = (∑ m ∈ Finset.range (P.natDegree + 1), ‖P.coeff m‖) * M ^ P.natDegree := by
        rw [Finset.sum_mul]

/-- Explicit real-ray tail dominance for any nonzero polynomial `P : ℂ[X]`:
for all real `u ≥ max 1 (2 * (∑ m < deg P, ‖P.coeff m‖) / ‖P.leadingCoeff‖)`,
`(1 / 2) * ‖P.leadingCoeff‖ * u ^ P.natDegree ≤ ‖P.eval (u : ℂ)‖`. -/
theorem poly_norm_ge_half_leading_of_ge {P : Polynomial ℂ} (hP : P ≠ 0) {u : ℝ}
    (hu1 : 1 ≤ u)
    (hu2 : 2 * (∑ m ∈ Finset.range P.natDegree, ‖P.coeff m‖) / ‖P.leadingCoeff‖ ≤ u) :
    (1 / 2 : ℝ) * ‖P.leadingCoeff‖ * u ^ P.natDegree ≤ ‖P.eval (u : ℂ)‖ := by
  set d := P.natDegree
  have hlc_pos : 0 < ‖P.leadingCoeff‖ := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP)
  have hu0 : 0 ≤ u := by linarith
  have hsum_le : ∑ m ∈ Finset.range d, ‖P.coeff m * (u : ℂ) ^ m‖ ≤
      (1 / 2 : ℝ) * ‖P.leadingCoeff‖ * u ^ d := by
    cases hd : d with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, pow_zero, mul_one]
      positivity
    | succ k =>
      have hu2' : 2 * (∑ m ∈ Finset.range (k + 1), ‖P.coeff m‖) ≤ ‖P.leadingCoeff‖ * u := by
        have h := (div_le_iff₀ hlc_pos).mp (hd ▸ hu2)
        linarith
      calc ∑ m ∈ Finset.range (k + 1), ‖P.coeff m * (u : ℂ) ^ m‖
          = ∑ m ∈ Finset.range (k + 1), ‖P.coeff m‖ * u ^ m := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu0]
        _ ≤ ∑ m ∈ Finset.range (k + 1), ‖P.coeff m‖ * u ^ k := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1 hmk) (norm_nonneg _)
        _ = (∑ m ∈ Finset.range (k + 1), ‖P.coeff m‖) * u ^ k := by rw [Finset.sum_mul]
        _ ≤ ((1 / 2 : ℝ) * ‖P.leadingCoeff‖ * u) * u ^ k := by
            exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hu0 k)
        _ = (1 / 2 : ℝ) * ‖P.leadingCoeff‖ * u ^ (k + 1) := by rw [pow_succ']; ring
  have hev : P.eval (u : ℂ) =
      P.leadingCoeff * (u : ℂ) ^ d + ∑ m ∈ Finset.range d, P.coeff m * (u : ℂ) ^ m := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree, add_comm]
  rw [hev]
  have htri : ‖P.leadingCoeff * (u : ℂ) ^ d‖ -
      ‖∑ m ∈ Finset.range d, P.coeff m * (u : ℂ) ^ m‖ ≤
      ‖P.leadingCoeff * (u : ℂ) ^ d + ∑ m ∈ Finset.range d, P.coeff m * (u : ℂ) ^ m‖ := by
    have h := norm_add_le
      (P.leadingCoeff * (u : ℂ) ^ d + ∑ m ∈ Finset.range d, P.coeff m * (u : ℂ) ^ m)
      (-(∑ m ∈ Finset.range d, P.coeff m * (u : ℂ) ^ m))
    simp only [add_neg_cancel_right, norm_neg] at h
    linarith
  have hlead_norm : ‖P.leadingCoeff * (u : ℂ) ^ d‖ = ‖P.leadingCoeff‖ * u ^ d := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu0]
  have htail_norm : ‖∑ m ∈ Finset.range d, P.coeff m * (u : ℂ) ^ m‖ ≤
      (1 / 2 : ℝ) * ‖P.leadingCoeff‖ * u ^ d :=
    (norm_sum_le _ _).trans hsum_le
  linarith

/-- On `u = log π + R` (`R ≥ 0`), `tetU h u` is positive real and equals `tetration (π e^R) h`. -/
theorem tetU_ofReal_shift_eq_tetration (h : ℕ) {R : ℝ} :
    tetU h ((Real.log Real.pi + R : ℝ) : ℂ) =
      (PiTower.tetration (Real.pi * Real.exp R) h : ℂ) := by
  rw [log_pi_add_eq]
  exact tetU_ofReal_log (mul_pos Real.pi_pos (Real.exp_pos R)) h

/-- For `h ≥ 2` and `R ≥ 0`, `‖tetU h (log π + R)‖ ≥ exp ((log π + R) π e^R)`. -/
theorem exp_towerU2_le_norm_tetU_shift {h : ℕ} (hh : 2 ≤ h) {R : ℝ} (hR : 0 ≤ R) :
    Real.exp ((Real.log Real.pi + R) * Real.pi * Real.exp R) ≤
      ‖tetU h ((Real.log Real.pi + R : ℝ) : ℂ)‖ := by
  have hmono := norm_tetU_shift_mono hR hh
  have h2 : ‖tetU 2 ((Real.log Real.pi + R : ℝ) : ℂ)‖ =
      Real.exp ((Real.log Real.pi + R) * Real.pi * Real.exp R) := by
    simpa [towerU] using norm_towerU_two_shift R
  linarith

/-- For `h ≥ 1` and `0 ≤ R₁ ≤ R₂`, `‖tetU h (log π + R₁)‖ ≤ ‖tetU h (log π + R₂)‖`. -/
theorem norm_tetU_shift_mono_radius (h : ℕ) {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (h12 : R₁ ≤ R₂) :
    ‖tetU h ((Real.log Real.pi + R₁ : ℝ) : ℂ)‖ ≤ ‖tetU h ((Real.log Real.pi + R₂ : ℝ) : ℂ)‖ := by
  have hx1 : 1 < Real.pi * Real.exp R₁ := one_lt_pi_mul_exp hR₁
  have hx2 : 1 < Real.pi * Real.exp R₂ := one_lt_pi_mul_exp (hR₁.trans h12)
  have hx1_pos : 0 < Real.pi * Real.exp R₁ := lt_trans zero_lt_one hx1
  have hx2_pos : 0 < Real.pi * Real.exp R₂ := lt_trans zero_lt_one hx2
  have hle : Real.pi * Real.exp R₁ ≤ Real.pi * Real.exp R₂ :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h12) Real.pi_pos.le
  rw [tetU_ofReal_shift_eq_tetration, tetU_ofReal_shift_eq_tetration,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (PiTower.tetration_nonneg hx1_pos h),
    Real.norm_of_nonneg (PiTower.tetration_nonneg hx2_pos h)]
  induction h with
  | zero => simp [PiTower.tetration_zero]
  | succ n ih =>
    rw [PiTower.tetration_exp_log hx1_pos n, PiTower.tetration_exp_log hx2_pos n]
    apply Real.exp_le_exp.mpr
    exact mul_le_mul ih (Real.log_le_log hx1_pos hle)
      (Real.log_nonneg hx1.le) (PiTower.tetration_nonneg hx2_pos n)

/-- **Quantitative height-free multi-term dominance on `[log π + R / 2, log π + R]`:**
If `h ≥ 2`, `N ≥ 1`, `P_N ≠ 0` of degree `d`, `R > 0`, and `B` upper-bounds the lower-term sum
`∑_{j < N} ‖(P j).eval x‖` on `[log π + R / 2, log π + R]`, then whenever
`2 * B ≤ ‖P_N.leadingCoeff‖ * (d! / 2^d) * ((R / 2) / max d 1)^d * exp ((log π + R / 2) π e^{R/2})`,
there exists a real point `x ∈ [log π + R / 2, log π + R]` (hence `‖x - log π‖ ≤ R`) at which
`‖multiTermTet h N P x‖ ≥ (1 / 2) * ‖P_N.leadingCoeff‖ * (d! / 2^d) * ((R / 2) / max d 1)^d * (exp ((log π + R / 2) π e^{R/2}))^N`. -/
theorem exists_multiTermTet_norm_ge_quantitative {h N : ℕ} (hh : 2 ≤ h) (hN : 1 ≤ N)
    (P : Fin (N + 1) → Polynomial ℂ) {R B : ℝ} (hR : 0 < R)
    (hB : ∀ x : ℝ, Real.log Real.pi + R / 2 ≤ x → x ≤ Real.log Real.pi + R →
      ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) => j.1 < N), ‖(P j).eval (x : ℂ)‖ ≤ B)
    (hdom : 2 * B ≤
      ‖(P (Fin.last N)).leadingCoeff‖ *
        (((P (Fin.last N)).natDegree.factorial : ℝ) / (2 : ℝ) ^ (P (Fin.last N)).natDegree) *
        ((R / 2) / (max (P (Fin.last N)).natDegree 1 : ℕ)) ^ (P (Fin.last N)).natDegree *
        Real.exp ((Real.log Real.pi + R / 2) * Real.pi * Real.exp (R / 2))) :
    ∃ x : ℝ, Real.log Real.pi + R / 2 ≤ x ∧ x ≤ Real.log Real.pi + R ∧
      ‖(x : ℂ) - (Real.log Real.pi : ℂ)‖ ≤ R ∧
      (1 / 2 : ℝ) * ‖(P (Fin.last N)).leadingCoeff‖ *
        (((P (Fin.last N)).natDegree.factorial : ℝ) / (2 : ℝ) ^ (P (Fin.last N)).natDegree) *
        ((R / 2) / (max (P (Fin.last N)).natDegree 1 : ℕ)) ^ (P (Fin.last N)).natDegree *
        (Real.exp ((Real.log Real.pi + R / 2) * Real.pi * Real.exp (R / 2))) ^ N ≤
          ‖multiTermTet h N P (x : ℂ)‖ := by
  set a := Real.log Real.pi + R / 2
  set b := Real.log Real.pi + R
  set PN := P (Fin.last N)
  set d := PN.natDegree
  set L : ℝ := ‖PN.leadingCoeff‖ * ((d.factorial : ℝ) / (2 : ℝ) ^ d) *
    ((R / 2) / (max d 1 : ℕ)) ^ d
  set E : ℝ := Real.exp ((Real.log Real.pi + R / 2) * Real.pi * Real.exp (R / 2))
  have hab : a < b := by dsimp [a, b]; linarith
  obtain ⟨x, hxa, hxb, hxPN⟩ := exists_eval_norm_ge_lagrange PN hab
  have hba : b - a = R / 2 := by dsimp [a, b]; ring
  rw [hba] at hxPN
  have hdist : ‖(x : ℂ) - (Real.log Real.pi : ℂ)‖ ≤ R := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by dsimp [a] at hxa; linarith)]
    dsimp [b] at hxb
    linarith
  have hE_ge_one : 1 ≤ E := by
    apply Real.one_le_exp
    have hLpi := log_pi_pos
    have hpi := Real.pi_pos
    have hexp := Real.exp_pos (R / 2)
    positivity
  have hE_pos : 0 < E := lt_of_lt_of_le zero_lt_one hE_ge_one
  set r' := x - Real.log Real.pi
  have hr'_ge : R / 2 ≤ r' := by dsimp [r', a] at hxa ⊢; linarith
  have hx_eq : x = Real.log Real.pi + r' := by dsimp [r']; ring
  have htet_ge : E ≤ ‖tetU h (x : ℂ)‖ := by
    rw [hx_eq]
    exact (exp_towerU2_le_norm_tetU_shift hh (by linarith)).trans
      (norm_tetU_shift_mono_radius h (by linarith) hr'_ge)
  have htet_ge_one : 1 ≤ ‖tetU h (x : ℂ)‖ := hE_ge_one.trans htet_ge
  have htet_pos : 0 < ‖tetU h (x : ℂ)‖ := lt_of_lt_of_le zero_lt_one htet_ge_one
  -- Split the sum into `j = Fin.last N` and `j.1 < N`
  have hsplit : multiTermTet h N P (x : ℂ) =
      PN.eval (x : ℂ) * (tetU h (x : ℂ)) ^ N +
        ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) => j.1 < N),
          (P j).eval (x : ℂ) * (tetU h (x : ℂ)) ^ j.1 := by
    unfold multiTermTet
    have hfilt : Finset.univ.filter (fun j : Fin (N + 1) => j.1 < N) =
        Finset.univ.erase (Fin.last N) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor
      · intro hj hlast
        rw [hlast, Fin.val_last] at hj
        exact lt_irrefl N hj
      · intro hne
        have hlt := j.2
        have hne' : j.1 ≠ N := fun h => hne (Fin.ext (by simpa [Fin.val_last] using h))
        omega
    rw [hfilt, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Fin.last N))]
    simp [PN]
  have hlow_bound : ‖∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) => j.1 < N),
      (P j).eval (x : ℂ) * (tetU h (x : ℂ)) ^ j.1‖ ≤
      B * ‖tetU h (x : ℂ)‖ ^ (N - 1) := by
    calc ‖∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) => j.1 < N),
            (P j).eval (x : ℂ) * (tetU h (x : ℂ)) ^ j.1‖
        ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) => j.1 < N),
            ‖(P j).eval (x : ℂ) * (tetU h (x : ℂ)) ^ j.1‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) => j.1 < N),
            ‖(P j).eval (x : ℂ)‖ * ‖tetU h (x : ℂ)‖ ^ (N - 1) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [norm_mul, norm_pow]
          have hjN : j.1 ≤ N - 1 := by
            have := (Finset.mem_filter.mp hj).2
            omega
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ htet_ge_one hjN) (norm_nonneg _)
      _ = (∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) => j.1 < N), ‖(P j).eval (x : ℂ)‖) *
            ‖tetU h (x : ℂ)‖ ^ (N - 1) := by rw [Finset.sum_mul]
      _ ≤ B * ‖tetU h (x : ℂ)‖ ^ (N - 1) :=
          mul_le_mul_of_nonneg_right (hB x hxa hxb) (pow_nonneg htet_pos.le _)
  have hB_le : B ≤ (1 / 2 : ℝ) * L * ‖tetU h (x : ℂ)‖ := by
    have hL0 : 0 ≤ L := by positivity
    have h1 : 2 * B ≤ L * E := hdom
    have h2 : L * E ≤ L * ‖tetU h (x : ℂ)‖ := mul_le_mul_of_nonneg_left htet_ge hL0
    linarith
  have hpow_succ : ‖tetU h (x : ℂ)‖ * ‖tetU h (x : ℂ)‖ ^ (N - 1) = ‖tetU h (x : ℂ)‖ ^ N := by
    rw [← pow_succ', Nat.sub_add_cancel hN]
  have htri : ‖PN.eval (x : ℂ) * (tetU h (x : ℂ)) ^ N‖ -
      ‖∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) => j.1 < N),
          (P j).eval (x : ℂ) * (tetU h (x : ℂ)) ^ j.1‖ ≤
      ‖multiTermTet h N P (x : ℂ)‖ := by
    rw [hsplit]
    have h := norm_add_le
      (PN.eval (x : ℂ) * (tetU h (x : ℂ)) ^ N +
        ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) => j.1 < N),
          (P j).eval (x : ℂ) * (tetU h (x : ℂ)) ^ j.1)
      (-(∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) => j.1 < N),
          (P j).eval (x : ℂ) * (tetU h (x : ℂ)) ^ j.1))
    simp only [add_neg_cancel_right, norm_neg] at h
    linarith
  refine ⟨x, hxa, hxb, hdist, ?_⟩
  have hlead_ge : L * ‖tetU h (x : ℂ)‖ ^ N ≤ ‖PN.eval (x : ℂ) * (tetU h (x : ℂ)) ^ N‖ := by
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right hxPN (pow_nonneg htet_pos.le N)
  have hlow_le_half : B * ‖tetU h (x : ℂ)‖ ^ (N - 1) ≤ (1 / 2 : ℝ) * L * ‖tetU h (x : ℂ)‖ ^ N := by
    calc B * ‖tetU h (x : ℂ)‖ ^ (N - 1)
        ≤ ((1 / 2 : ℝ) * L * ‖tetU h (x : ℂ)‖) * ‖tetU h (x : ℂ)‖ ^ (N - 1) :=
          mul_le_mul_of_nonneg_right hB_le (pow_nonneg htet_pos.le _)
      _ = (1 / 2 : ℝ) * L * (‖tetU h (x : ℂ)‖ * ‖tetU h (x : ℂ)‖ ^ (N - 1)) := by ring
      _ = (1 / 2 : ℝ) * L * ‖tetU h (x : ℂ)‖ ^ N := by rw [hpow_succ]
  have hE_pow : E ^ N ≤ ‖tetU h (x : ℂ)‖ ^ N := pow_le_pow_left₀ hE_pos.le htet_ge N
  have hL0 : 0 ≤ L := by positivity
  have hfinal : (1 / 2 : ℝ) * L * E ^ N ≤ (1 / 2 : ℝ) * L * ‖tetU h (x : ℂ)‖ ^ N :=
    mul_le_mul_of_nonneg_left hE_pow (by positivity)
  have hmul_assoc : (1 / 2 : ℝ) * ‖PN.leadingCoeff‖ * ((d.factorial : ℝ) / (2 : ℝ) ^ d) *
      ((R / 2) / (max d 1 : ℕ)) ^ d * E ^ N = (1 / 2 : ℝ) * L * E ^ N := by
    dsimp [L]; ring
  rw [hmul_assoc]
  linarith

/-- Effective corollary for Siegel-type auxiliary polynomials whose lower-order terms `P_j`
(`j < N`) have degree `≤ D` and coefficient norms `≤ H`. -/
theorem exists_multiTermTet_norm_ge_of_coeff_bound {h N D : ℕ} (hh : 2 ≤ h) (hN : 1 ≤ N)
    (P : Fin (N + 1) → Polynomial ℂ) {R H : ℝ} (hR : 0 < R) (hH : 0 ≤ H)
    (hdeg : ∀ j : Fin (N + 1), j.1 < N → (P j).natDegree ≤ D)
    (hcoeff : ∀ j : Fin (N + 1), j.1 < N → ∀ m, ‖(P j).coeff m‖ ≤ H)
    (hdom : 2 * ((N : ℝ) * ((D + 1 : ℕ) : ℝ) * H * (Real.log Real.pi + R) ^ D) ≤
      ‖(P (Fin.last N)).leadingCoeff‖ *
        (((P (Fin.last N)).natDegree.factorial : ℝ) / (2 : ℝ) ^ (P (Fin.last N)).natDegree) *
        ((R / 2) / (max (P (Fin.last N)).natDegree 1 : ℕ)) ^ (P (Fin.last N)).natDegree *
        Real.exp ((Real.log Real.pi + R / 2) * Real.pi * Real.exp (R / 2))) :
    ∃ x : ℝ, Real.log Real.pi + R / 2 ≤ x ∧ x ≤ Real.log Real.pi + R ∧
      ‖(x : ℂ) - (Real.log Real.pi : ℂ)‖ ≤ R ∧
      (1 / 2 : ℝ) * ‖(P (Fin.last N)).leadingCoeff‖ *
        (((P (Fin.last N)).natDegree.factorial : ℝ) / (2 : ℝ) ^ (P (Fin.last N)).natDegree) *
        ((R / 2) / (max (P (Fin.last N)).natDegree 1 : ℕ)) ^ (P (Fin.last N)).natDegree *
        (Real.exp ((Real.log Real.pi + R / 2) * Real.pi * Real.exp (R / 2))) ^ N ≤
          ‖multiTermTet h N P (x : ℂ)‖ := by
  refine exists_multiTermTet_norm_ge_quantitative hh hN P hR ?_ hdom
  intro x hxa hxb
  have hM1 : 1 ≤ Real.log Real.pi + R := by linarith [one_lt_log_pi]
  have hx0 : 0 ≤ x := by linarith [log_pi_pos]
  have hxnorm : ‖(x : ℂ)‖ ≤ Real.log Real.pi + R := by
    rw [Complex.norm_real, Real.norm_of_nonneg hx0]
    exact hxb
  have hcard : (Finset.univ.filter (fun j : Fin (N + 1) => j.1 < N)).card = N := by
    have heq : Finset.univ.filter (fun j : Fin (N + 1) => j.1 < N) =
        Finset.univ.erase (Fin.last N) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor
      · intro hj hlast; rw [hlast, Fin.val_last] at hj; exact lt_irrefl N hj
      · intro hne
        have hlt := j.2
        have hne' : j.1 ≠ N := fun h => hne (Fin.ext (by simpa [Fin.val_last] using h))
        omega
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  calc ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) => j.1 < N), ‖(P j).eval (x : ℂ)‖
      ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin (N + 1) => j.1 < N),
          ((D + 1 : ℕ) : ℝ) * H * (Real.log Real.pi + R) ^ D := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjN : j.1 < N := (Finset.mem_filter.mp hj).2
        have hdj : (P j).natDegree ≤ D := hdeg j hjN
        have h1 := poly_norm_le_sum_coeffs (P j) hM1 hxnorm
        have h2 : ∑ m ∈ Finset.range ((P j).natDegree + 1), ‖(P j).coeff m‖ ≤
            ((D + 1 : ℕ) : ℝ) * H := by
          calc ∑ m ∈ Finset.range ((P j).natDegree + 1), ‖(P j).coeff m‖
              ≤ ∑ _m ∈ Finset.range ((P j).natDegree + 1), H :=
                Finset.sum_le_sum fun m _ => hcoeff j hjN m
            _ = (((P j).natDegree + 1 : ℕ) : ℝ) * H := by simp
            _ ≤ ((D + 1 : ℕ) : ℝ) * H := by
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hdj 1) hH
        have h3 : (Real.log Real.pi + R) ^ (P j).natDegree ≤ (Real.log Real.pi + R) ^ D :=
          pow_le_pow_right₀ hM1 hdj
        exact h1.trans (mul_le_mul h2 h3 (pow_nonneg (by linarith) _) (by positivity))
    _ = (N : ℝ) * (((D + 1 : ℕ) : ℝ) * H * (Real.log Real.pi + R) ^ D) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
    _ = (N : ℝ) * ((D + 1 : ℕ) : ℝ) * H * (Real.log Real.pi + R) ^ D := by ring

/-! ## Section 3: Exact-Ray Asymptotic Dominance, Algebraic Linear Independence & Full Tower Lift -/

/-- Finite sum of real functions tending to `0` along `atTop` tends to `0`. -/
theorem tendsto_finset_sum_zero_real {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → ℝ → ℝ) (hf : ∀ a ∈ s, Tendsto (f a) atTop (nhds 0)) :
    Tendsto (fun x => ∑ a ∈ s, f a x) atTop (nhds 0) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- For every `h ≥ 1` and `d : ℕ`, `(log π + R)^d / ‖tetU h (log π + R)‖ → 0` as `R → +∞`. -/
theorem tendsto_pow_div_tetU_shift {h : ℕ} (hh : 1 ≤ h) (d : ℕ) :
    Tendsto (fun R : ℝ => (Real.log Real.pi + R) ^ d /
      ‖tetU h ((Real.log Real.pi + R : ℝ) : ℂ)‖) atTop (nhds 0) := by
  have hcomp : Tendsto (fun R : ℝ => (Real.log (Real.pi * Real.exp R)) ^ d /
      (Real.pi * Real.exp R)) atTop (nhds 0) := by
    have hx : Tendsto (fun R : ℝ => Real.pi * Real.exp R) atTop atTop :=
      Tendsto.const_mul_atTop Real.pi_pos Real.tendsto_exp_atTop
    exact (tendsto_log_pow_div_id d).comp hx
  refine squeeze_zero' ?_ ?_ hcomp
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact div_nonneg (pow_nonneg (by linarith [log_pi_pos]) d) (norm_nonneg _)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    have h1 := norm_tetU_shift_mono hR hh
    have ht1 : ‖tetU 1 ((Real.log Real.pi + R : ℝ) : ℂ)‖ = Real.pi * Real.exp R := by
      rw [tetU_ofReal_shift_eq_tetration, PiTower.tetration_one, Complex.norm_real,
        Real.norm_of_nonneg (mul_pos Real.pi_pos (Real.exp_pos R)).le]
    rw [ht1] at h1
    rw [← log_pi_add_eq R]
    exact div_le_div_of_nonneg_left (pow_nonneg (by linarith [log_pi_pos]) d)
      (mul_pos Real.pi_pos (Real.exp_pos R)) h1

/-- **Exact-ray asymptotic dominance for `multiTermTet h N P`** (`h ≥ 1`, `P_N ≠ 0`):
along the positive real ray `u = log π + R`, the leading `j = N` term strictly dominates with NO
loss in the exponent. -/
theorem multiTermTet_eventually_norm_ge {h N : ℕ} (hh : 1 ≤ h)
    {P : Fin (N + 1) → Polynomial ℂ} (hPN : P (Fin.last N) ≠ 0) :
    ∀ᶠ R : ℝ in atTop,
      (1 / 4 : ℝ) * ‖(P (Fin.last N)).leadingCoeff‖ *
        (Real.log Real.pi + R) ^ (P (Fin.last N)).natDegree *
        ‖tetU h ((Real.log Real.pi + R : ℝ) : ℂ)‖ ^ N ≤
          ‖multiTermTet h N P ((Real.log Real.pi + R : ℝ) : ℂ)‖ := by
  set PN := P (Fin.last N)
  set d := PN.natDegree
  have hlc_pos : 0 < ‖PN.leadingCoeff‖ := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hPN)
  -- Eventual lower bound on `‖PN(log π + R)‖`
  set R_poly : ℝ := max 1 (2 * (∑ m ∈ Finset.range d, ‖PN.coeff m‖) / ‖PN.leadingCoeff‖)
  have hPN_ev : ∀ᶠ R : ℝ in atTop,
      (1 / 2 : ℝ) * ‖PN.leadingCoeff‖ * (Real.log Real.pi + R) ^ d ≤
        ‖PN.eval ((Real.log Real.pi + R : ℝ) : ℂ)‖ := by
    filter_upwards [eventually_ge_atTop (max 0 R_poly)] with R hR
    have hR0 : 0 ≤ R := le_trans (le_max_left _ _) hR
    have hRpoly : R_poly ≤ R := le_trans (le_max_right _ _) hR
    have hu_ge : R_poly ≤ Real.log Real.pi + R := by linarith [log_pi_pos]
    exact poly_norm_ge_half_leading_of_ge hPN
      (le_trans (le_max_left _ _) hu_ge) (le_trans (le_max_right _ _) hu_ge)
  -- Eventual upper bound on the lower-term sum divided by `‖tetU h (log π + R)‖^N`
  have hlow_zero : Tendsto (fun R : ℝ =>
      ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) => j.1 < N),
        (∑ m ∈ Finset.range ((P j).natDegree + 1), ‖(P j).coeff m‖) *
          ((Real.log Real.pi + R) ^ (P j).natDegree /
            ‖tetU h ((Real.log Real.pi + R : ℝ) : ℂ)‖)) atTop (nhds 0) := by
    have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin (N + 1) => j.1 < N),
        Tendsto (fun R : ℝ =>
          (∑ m ∈ Finset.range ((P j).natDegree + 1), ‖(P j).coeff m‖) *
            ((Real.log Real.pi + R) ^ (P j).natDegree /
              ‖tetU h ((Real.log Real.pi + R : ℝ) : ℂ)‖)) atTop (nhds 0) := by
      intro j _
      simpa using (tendsto_pow_div_tetU_shift hh (P j).natDegree).const_mul
        (∑ m ∈ Finset.range ((P j).natDegree + 1), ‖(P j).coeff m‖)
    exact tendsto_finset_sum_zero_real _ _ hterm
  have hlow_ev : ∀ᶠ R : ℝ in atTop,
      ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) => j.1 < N),
        (∑ m ∈ Finset.range ((P j).natDegree + 1), ‖(P j).coeff m‖) *
          ((Real.log Real.pi + R) ^ (P j).natDegree /
            ‖tetU h ((Real.log Real.pi + R : ℝ) : ℂ)‖) <
        (1 / 4 : ℝ) * ‖PN.leadingCoeff‖ :=
    hlow_zero.eventually (gt_mem_nhds (by positivity))
  filter_upwards [eventually_ge_atTop (0 : ℝ), hPN_ev, hlow_ev] with R hR hPN_ge hlow_lt
  set u : ℝ := Real.log Real.pi + R
  have hu1 : 1 ≤ u := by dsimp [u]; linarith [one_lt_log_pi]
  have hu_pow_ge_one : 1 ≤ u ^ d := one_le_pow₀ hu1
  have htet_ge_one : 1 ≤ ‖tetU h (u : ℂ)‖ := by
    have h1 := norm_tetU_shift_mono hR hh
    have ht1 : ‖tetU 1 (u : ℂ)‖ = Real.pi * Real.exp R := by
      rw [tetU_ofReal_shift_eq_tetration, PiTower.tetration_one, Complex.norm_real,
        Real.norm_of_nonneg (mul_pos Real.pi_pos (Real.exp_pos R)).le]
    have hpi := one_lt_pi_mul_exp hR
    linarith
  have htet_pos : 0 < ‖tetU h (u : ℂ)‖ := lt_of_lt_of_le zero_lt_one htet_ge_one
  -- Split `multiTermTet` into `j = Fin.last N` and `j.1 < N`
  have hsplit : multiTermTet h N P (u : ℂ) =
      PN.eval (u : ℂ) * (tetU h (u : ℂ)) ^ N +
        ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) => j.1 < N),
          (P j).eval (u : ℂ) * (tetU h (u : ℂ)) ^ j.1 := by
    unfold multiTermTet
    have hfilt : Finset.univ.filter (fun j : Fin (N + 1) => j.1 < N) =
        Finset.univ.erase (Fin.last N) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor
      · intro hj hlast; rw [hlast, Fin.val_last] at hj; exact lt_irrefl N hj
      · intro hne
        have hlt := j.2
        have hne' : j.1 ≠ N := fun h => hne (Fin.ext (by simpa [Fin.val_last] using h))
        omega
    rw [hfilt, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Fin.last N))]
    simp [PN]
  have htail_le : ‖∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) => j.1 < N),
      (P j).eval (u : ℂ) * (tetU h (u : ℂ)) ^ j.1‖ ≤
      (1 / 4 : ℝ) * ‖PN.leadingCoeff‖ * u ^ d * ‖tetU h (u : ℂ)‖ ^ N := by
    have hunorm : ‖(u : ℂ)‖ ≤ u := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    calc ‖∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) => j.1 < N),
            (P j).eval (u : ℂ) * (tetU h (u : ℂ)) ^ j.1‖
        ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) => j.1 < N),
            ‖(P j).eval (u : ℂ)‖ * ‖tetU h (u : ℂ)‖ ^ j.1 := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [norm_mul, norm_pow]
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) => j.1 < N),
            ((∑ m ∈ Finset.range ((P j).natDegree + 1), ‖(P j).coeff m‖) *
              (u ^ (P j).natDegree / ‖tetU h (u : ℂ)‖)) * ‖tetU h (u : ℂ)‖ ^ N := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjN : j.1 + 1 ≤ N := (Finset.mem_filter.mp hj).2
          have hpj := poly_norm_le_sum_coeffs (P j) hu1 hunorm
          have hpow : ‖tetU h (u : ℂ)‖ ^ j.1 ≤ ‖tetU h (u : ℂ)‖ ^ N / ‖tetU h (u : ℂ)‖ := by
            rw [le_div_iff₀ htet_pos, ← pow_succ]
            exact pow_le_pow_right₀ htet_ge_one hjN
          calc ‖(P j).eval (u : ℂ)‖ * ‖tetU h (u : ℂ)‖ ^ j.1
              ≤ ((∑ m ∈ Finset.range ((P j).natDegree + 1), ‖(P j).coeff m‖) *
                  u ^ (P j).natDegree) * (‖tetU h (u : ℂ)‖ ^ N / ‖tetU h (u : ℂ)‖) :=
                mul_le_mul hpj hpow (pow_nonneg htet_pos.le _) (by positivity)
            _ = ((∑ m ∈ Finset.range ((P j).natDegree + 1), ‖(P j).coeff m‖) *
                  (u ^ (P j).natDegree / ‖tetU h (u : ℂ)‖)) * ‖tetU h (u : ℂ)‖ ^ N := by ring
      _ = (∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) => j.1 < N),
            (∑ m ∈ Finset.range ((P j).natDegree + 1), ‖(P j).coeff m‖) *
              (u ^ (P j).natDegree / ‖tetU h (u : ℂ)‖)) * ‖tetU h (u : ℂ)‖ ^ N := by
          rw [Finset.sum_mul]
      _ ≤ ((1 / 4 : ℝ) * ‖PN.leadingCoeff‖) * ‖tetU h (u : ℂ)‖ ^ N :=
          mul_le_mul_of_nonneg_right hlow_lt.le (pow_nonneg htet_pos.le N)
      _ ≤ ((1 / 4 : ℝ) * ‖PN.leadingCoeff‖ * u ^ d) * ‖tetU h (u : ℂ)‖ ^ N := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg htet_pos.le N)
          nlinarith
  have htri : ‖PN.eval (u : ℂ) * (tetU h (u : ℂ)) ^ N‖ -
      ‖∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) => j.1 < N),
          (P j).eval (u : ℂ) * (tetU h (u : ℂ)) ^ j.1‖ ≤
      ‖multiTermTet h N P (u : ℂ)‖ := by
    rw [hsplit]
    have h := norm_add_le
      (PN.eval (u : ℂ) * (tetU h (u : ℂ)) ^ N +
        ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) => j.1 < N),
          (P j).eval (u : ℂ) * (tetU h (u : ℂ)) ^ j.1)
      (-(∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) => j.1 < N),
          (P j).eval (u : ℂ) * (tetU h (u : ℂ)) ^ j.1))
    simp only [add_neg_cancel_right, norm_neg] at h
    linarith
  have hlead_ge : (1 / 2 : ℝ) * ‖PN.leadingCoeff‖ * u ^ d * ‖tetU h (u : ℂ)‖ ^ N ≤
      ‖PN.eval (u : ℂ) * (tetU h (u : ℂ)) ^ N‖ := by
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right hPN_ge (pow_nonneg htet_pos.le N)
  linarith

/-- For `h ≥ 2`, `N ≥ 1`, `P_N ≠ 0`, eventually `exp (e^R) ≤ ‖multiTermTet h N P (log π + R)‖`
(and even `exp ((N / 2) * (log π + R) * π * e^R) ≤ ‖multiTermTet h N P (log π + R)‖`). -/
theorem multiTermTet_eventually_ge_exp_towerU2_half {h N : ℕ} (hh : 2 ≤ h) (hN : 1 ≤ N)
    {P : Fin (N + 1) → Polynomial ℂ} (hPN : P (Fin.last N) ≠ 0) :
    ∀ᶠ R : ℝ in atTop,
      Real.exp (((N : ℝ) / 2) * (Real.log Real.pi + R) * Real.pi * Real.exp R) ≤
        ‖multiTermTet h N P ((Real.log Real.pi + R : ℝ) : ℂ)‖ := by
  set c : ℝ := (1 / 4 : ℝ) * ‖(P (Fin.last N)).leadingCoeff‖
  have hc_pos : 0 < c := by
    dsimp [c]
    have := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hPN)
    positivity
  have hbig : ∀ᶠ R : ℝ in atTop,
      1 ≤ c * Real.exp (((N : ℝ) / 2) * (Real.log Real.pi + R) * Real.pi * Real.exp R) := by
    have htend : Tendsto (fun R : ℝ =>
        c * Real.exp (((N : ℝ) / 2) * (Real.log Real.pi + R) * Real.pi * Real.exp R))
        atTop atTop := by
      refine Tendsto.const_mul_atTop hc_pos (Real.tendsto_exp_atTop.comp ?_)
      refine tendsto_atTop_mono' atTop ?_ Real.tendsto_exp_atTop
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hL := one_lt_log_pi
      have h3 := Real.pi_gt_three
      have he := Real.exp_pos R
      have hLR : 1 ≤ Real.log Real.pi + R := by linarith
      have hhalf : (1 / 2 : ℝ) ≤ (N : ℝ) / 2 := by linarith
      have hcoef1 : (1 / 2 : ℝ) ≤ ((N : ℝ) / 2) * (Real.log Real.pi + R) := by nlinarith
      have hcoef : 1 ≤ ((N : ℝ) / 2) * (Real.log Real.pi + R) * Real.pi := by nlinarith
      nlinarith
    exact htend.eventually_ge_atTop 1
  filter_upwards [eventually_ge_atTop (0 : ℝ), multiTermTet_eventually_norm_ge (by omega : 1 ≤ h) hPN,
    hbig] with R hR hdom h1
  have hu1 : 1 ≤ (Real.log Real.pi + R) ^ (P (Fin.last N)).natDegree :=
    one_le_pow₀ (by linarith [one_lt_log_pi])
  have htet := exp_towerU2_le_norm_tetU_shift hh hR
  have hpow : Real.exp ((N : ℝ) * (Real.log Real.pi + R) * Real.pi * Real.exp R) ≤
      ‖tetU h ((Real.log Real.pi + R : ℝ) : ℂ)‖ ^ N := by
    rw [show (N : ℝ) * (Real.log Real.pi + R) * Real.pi * Real.exp R =
      (N : ℝ) * ((Real.log Real.pi + R) * Real.pi * Real.exp R) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le htet N
  have hexp_split : Real.exp ((N : ℝ) * (Real.log Real.pi + R) * Real.pi * Real.exp R) =
      Real.exp (((N : ℝ) / 2) * (Real.log Real.pi + R) * Real.pi * Real.exp R) *
      Real.exp (((N : ℝ) / 2) * (Real.log Real.pi + R) * Real.pi * Real.exp R) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc Real.exp (((N : ℝ) / 2) * (Real.log Real.pi + R) * Real.pi * Real.exp R)
      ≤ (c * Real.exp (((N : ℝ) / 2) * (Real.log Real.pi + R) * Real.pi * Real.exp R)) *
          Real.exp (((N : ℝ) / 2) * (Real.log Real.pi + R) * Real.pi * Real.exp R) :=
        le_mul_of_one_le_left (Real.exp_pos _).le h1
    _ = c * Real.exp ((N : ℝ) * (Real.log Real.pi + R) * Real.pi * Real.exp R) := by
        rw [hexp_split]; ring
    _ ≤ c * ‖tetU h ((Real.log Real.pi + R : ℝ) : ℂ)‖ ^ N :=
        mul_le_mul_of_nonneg_left hpow hc_pos.le
    _ ≤ c * (Real.log Real.pi + R) ^ (P (Fin.last N)).natDegree *
          ‖tetU h ((Real.log Real.pi + R : ℝ) : ℂ)‖ ^ N := by
        have hstep : c * ‖tetU h ((Real.log Real.pi + R : ℝ) : ℂ)‖ ^ N ≤
            c * ((Real.log Real.pi + R) ^ (P (Fin.last N)).natDegree *
              ‖tetU h ((Real.log Real.pi + R : ℝ) : ℂ)‖ ^ N) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (pow_nonneg (norm_nonneg _) N) hu1)
            hc_pos.le
        linarith
    _ ≤ ‖multiTermTet h N P ((Real.log Real.pi + R : ℝ) : ℂ)‖ := hdom

/-- For `h ≥ 2`, `N ≥ 1`, `P_N ≠ 0`, eventually `exp (e^R) ≤ ‖multiTermTet h N P (log π + R)‖`. -/
theorem multiTermTet_eventually_ge_exp_exp {h N : ℕ} (hh : 2 ≤ h) (hN : 1 ≤ N)
    {P : Fin (N + 1) → Polynomial ℂ} (hPN : P (Fin.last N) ≠ 0) :
    ∀ᶠ R : ℝ in atTop,
      Real.exp (Real.exp R) ≤ ‖multiTermTet h N P ((Real.log Real.pi + R : ℝ) : ℂ)‖ := by
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    multiTermTet_eventually_ge_exp_towerU2_half hh hN hPN] with R hR hdom
  refine le_trans (Real.exp_le_exp.mpr ?_) hdom
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hL := one_lt_log_pi
  have h3 := Real.pi_gt_three
  have he := Real.exp_pos R
  have hLR : 1 ≤ Real.log Real.pi + R := by linarith
  have hhalf : (1 / 2 : ℝ) ≤ (N : ℝ) / 2 := by linarith
  have hcoef1 : (1 / 2 : ℝ) ≤ ((N : ℝ) / 2) * (Real.log Real.pi + R) := by nlinarith
  have hcoef : 1 ≤ ((N : ℝ) / 2) * (Real.log Real.pi + R) * Real.pi := by nlinarith
  nlinarith

/-- **Algebraic linear independence of `{1, tetU h, ..., (tetU h)^N}` over `ℂ[X]`** (`h ≥ 1`):
if `∑_{j = 0}^N P_j(u) (tetU h u)^j = 0` for all `u : ℂ`, then `P_j = 0` for all `j`.
Proved directly from exact-ray asymptotic dominance (completely self-contained). -/
theorem tetU_powers_poly_linearIndependent {h : ℕ} (hh : 1 ≤ h) :
    ∀ (N : ℕ) (P : Fin (N + 1) → Polynomial ℂ),
      (∀ u : ℂ, multiTermTet h N P u = 0) → ∀ j : Fin (N + 1), P j = 0 := by
  intro N
  induction N with
  | zero =>
    intro P hzero j
    have hj0 : j = 0 := Fin.ext (by omega)
    subst hj0
    by_contra hP0
    have hev := multiTermTet_eventually_norm_ge hh (N := 0) (P := P) (by simpa using hP0)
    obtain ⟨R, hR⟩ := (hev.and (eventually_ge_atTop (0 : ℝ))).exists
    have hval := hzero ((Real.log Real.pi + R : ℝ) : ℂ)
    rw [hval, norm_zero] at hR
    have hlc_pos : 0 < ‖(P 0).leadingCoeff‖ :=
      norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP0)
    have hpos : 0 < (1 / 4 : ℝ) * ‖(P 0).leadingCoeff‖ *
        (Real.log Real.pi + R) ^ (P 0).natDegree *
        ‖tetU h ((Real.log Real.pi + R : ℝ) : ℂ)‖ ^ 0 := by
      have hu_pos : 0 < Real.log Real.pi + R := by linarith [log_pi_pos, hR.2]
      positivity
    simp only [Fin.last_zero] at hR
    linarith
  | succ N ih =>
    intro P hzero
    -- First show `P (Fin.last (N + 1)) = 0`
    have hlast : P (Fin.last (N + 1)) = 0 := by
      by_contra hPN
      have hev := multiTermTet_eventually_norm_ge hh (N := N + 1) (P := P) hPN
      obtain ⟨R, hR⟩ := (hev.and (eventually_ge_atTop (0 : ℝ))).exists
      have hval := hzero ((Real.log Real.pi + R : ℝ) : ℂ)
      rw [hval, norm_zero] at hR
      have hlc_pos : 0 < ‖(P (Fin.last (N + 1))).leadingCoeff‖ :=
        norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hPN)
      have hu_pos : 0 < Real.log Real.pi + R := by linarith [log_pi_pos, hR.2]
      have htet_pos : 0 < ‖tetU h ((Real.log Real.pi + R : ℝ) : ℂ)‖ := by
        have h1 := norm_tetU_shift_mono hR.2 hh
        have ht1 : ‖tetU 1 ((Real.log Real.pi + R : ℝ) : ℂ)‖ = Real.pi * Real.exp R := by
          rw [tetU_ofReal_shift_eq_tetration, PiTower.tetration_one, Complex.norm_real,
            Real.norm_of_nonneg (mul_pos Real.pi_pos (Real.exp_pos R)).le]
        have hpi := one_lt_pi_mul_exp hR.2
        linarith
      have hpos : 0 < (1 / 4 : ℝ) * ‖(P (Fin.last (N + 1))).leadingCoeff‖ *
          (Real.log Real.pi + R) ^ (P (Fin.last (N + 1))).natDegree *
          ‖tetU h ((Real.log Real.pi + R : ℝ) : ℂ)‖ ^ (N + 1) := by positivity
      linarith
    -- Reduce to `N`
    let P' : Fin (N + 1) → Polynomial ℂ := fun j => P j.castSucc
    have hzero' : ∀ u : ℂ, multiTermTet h N P' u = 0 := by
      intro u
      have hu := hzero u
      unfold multiTermTet at hu ⊢
      rw [Fin.sum_univ_castSucc, hlast, Polynomial.eval_zero, zero_mul, add_zero] at hu
      exact hu
    have hih := ih P' hzero'
    intro j
    refine Fin.lastCases hlast (fun k => hih k) j

/-- **Algebraic linear independence of `{1, towerU 2, ..., (towerU 2)^N}` over `ℂ[X]`.** -/
theorem towerU2_powers_poly_linearIndependent (N : ℕ) (P : Fin (N + 1) → Polynomial ℂ)
    (hzero : ∀ u : ℂ, multiTermTowerU2 N P u = 0) :
    ∀ j : Fin (N + 1), P j = 0 := by
  rw [multiTermTowerU2_eq_multiTermTet] at hzero
  exact tetU_powers_poly_linearIndependent (by norm_num : 1 ≤ 2) N P hzero

/-- Nonzero coefficient tuple implies `multiTermTet h N P ≠ 0` (`h ≥ 1`). -/
theorem multiTermTet_ne_zero {h N : ℕ} (hh : 1 ≤ h) {P : Fin (N + 1) → Polynomial ℂ}
    (hPN : ∃ j, P j ≠ 0) :
    multiTermTet h N P ≠ 0 := by
  intro h0
  obtain ⟨j, hj⟩ := hPN
  exact hj (tetU_powers_poly_linearIndependent hh N P (fun u => congrFun h0 u) j)

/-! ### Full Multivariate Tower Dominance (`MvPolynomial (Fin r) ℂ` & `towerUPolyEval`) -/

/-- Upper bound for any `MvPolynomial (Fin r) ℂ` evaluated on the descending real tower scales
`realTowerDesc r`: bounded by `C * (realTowerScale (r - 1) x)^D` for `r ≥ 1`, and constant for
`r = 0`. -/
theorem mvPoly_realTowerDesc_eventually_norm_le (r : ℕ) (q : MvPolynomial (Fin r) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ D : ℕ,
      ∀ᶠ x : ℝ in atTop,
        ‖MvPolynomial.eval (fun i => realTowerDesc r i x) q‖ ≤
          C * (match r with | 0 => (1 : ℝ) | k + 1 => realTowerScale k x) ^ D := by
  cases r with
  | zero =>
    have hqC : q = MvPolynomial.C (MvPolynomial.constantCoeff q) := by
      ext m
      rw [Subsingleton.elim m 0, MvPolynomial.coeff_C]
      simp [MvPolynomial.constantCoeff]
    refine ⟨‖MvPolynomial.constantCoeff q‖, norm_nonneg _, 0, Eventually.of_forall fun _ => ?_⟩
    conv_lhs => rw [hqC]
    rw [MvPolynomial.eval_C, pow_zero, mul_one]
  | succ k =>
    induction q using MvPolynomial.induction_on with
    | C a =>
      refine ⟨‖a‖, norm_nonneg a, 0, Eventually.of_forall fun _ => ?_⟩
      simp
    | add p q hp hq =>
      rcases hp with ⟨Cp, hCp, dp, hp⟩
      rcases hq with ⟨Cq, hCq, dq, hq⟩
      refine ⟨Cp + Cq, add_nonneg hCp hCq, dp + dq, ?_⟩
      filter_upwards [realTowerScale_eventually_ge_one k, hp, hq] with x hx1 hpx hqx
      calc ‖MvPolynomial.eval (fun i => realTowerDesc (k + 1) i x) (p + q)‖
          ≤ ‖MvPolynomial.eval (fun i => realTowerDesc (k + 1) i x) p‖ +
              ‖MvPolynomial.eval (fun i => realTowerDesc (k + 1) i x) q‖ := by
            rw [map_add]; exact norm_add_le _ _
        _ ≤ Cp * (realTowerScale k x) ^ dp + Cq * (realTowerScale k x) ^ dq :=
            add_le_add hpx hqx
        _ ≤ Cp * (realTowerScale k x) ^ (dp + dq) + Cq * (realTowerScale k x) ^ (dp + dq) :=
            add_le_add
              (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 (Nat.le_add_right dp dq)) hCp)
              (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 (Nat.le_add_left dq dp)) hCq)
        _ = (Cp + Cq) * (realTowerScale k x) ^ (dp + dq) := by ring
    | mul_X p i hp =>
      rcases hp with ⟨Cp, hCp, dp, hp⟩
      refine ⟨Cp, hCp, dp + 1, ?_⟩
      have hle_i : ∀ᶠ x : ℝ in atTop, realTowerScale (k - i.1) x ≤ realTowerScale k x :=
        realTowerScale_eventually_le (Nat.sub_le k i.1)
      have h1_i : ∀ᶠ x : ℝ in atTop, 1 ≤ realTowerScale (k - i.1) x :=
        realTowerScale_eventually_ge_one (k - i.1)
      filter_upwards [realTowerScale_eventually_ge_one k, hp, hle_i, h1_i] with x hx1 hpx hle hi1
      have hxi : ‖realTowerDesc (k + 1) i x‖ ≤ realTowerScale k x := by
        simp only [realTowerDesc, Nat.add_sub_cancel, Complex.norm_real,
          Real.norm_of_nonneg (by linarith : 0 ≤ realTowerScale (k - i.1) x)]
        exact hle
      calc ‖MvPolynomial.eval (fun j => realTowerDesc (k + 1) j x) (p * MvPolynomial.X i)‖
          = ‖MvPolynomial.eval (fun j => realTowerDesc (k + 1) j x) p‖ *
              ‖realTowerDesc (k + 1) i x‖ := by
            rw [map_mul, MvPolynomial.eval_X, norm_mul]
        _ ≤ (Cp * (realTowerScale k x) ^ dp) * realTowerScale k x :=
            mul_le_mul hpx hxi (norm_nonneg _) (mul_nonneg hCp (pow_nonneg (by linarith) dp))
        _ = Cp * (realTowerScale k x) ^ (dp + 1) := by rw [pow_succ]; ring

/-- Every `MvPolynomial (Fin r) ℂ` evaluated on `realTowerDesc r x` is `o(realTowerScale r x)` as
`x → +∞`. -/
theorem mvPoly_realTowerDesc_div_next_tendsto_zero (r : ℕ) (q : MvPolynomial (Fin r) ℂ) :
    Tendsto (fun x : ℝ =>
      ‖MvPolynomial.eval (fun i => realTowerDesc r i x) q‖ / realTowerScale r x)
      atTop (nhds 0) := by
  obtain ⟨C, hC, D, hq⟩ := mvPoly_realTowerDesc_eventually_norm_le r q
  cases r with
  | zero =>
    have hinv : Tendsto (fun x : ℝ => C * (1 / realTowerScale 0 x)) atTop (nhds 0) := by
      have h0 := tendsto_inv_atTop_zero.comp (realTowerScale_tendsto_atTop 0)
      simpa [one_div] using h0.const_mul C
    refine squeeze_zero' ?_ ?_ hinv
    · filter_upwards [realTowerScale_eventually_ge_one 0] with x hx1
      exact div_nonneg (norm_nonneg _) (by linarith)
    · filter_upwards [realTowerScale_eventually_ge_one 0, hq] with x hx1 hqx
      rw [one_pow, mul_one] at hqx
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right hqx (by linarith)
  | succ k =>
    have hlim : Tendsto (fun x : ℝ =>
        C * ((realTowerScale k x) ^ D / realTowerScale (k + 1) x)) atTop (nhds 0) := by
      simpa using (realTowerScale_pow_div_succ_tendsto_zero k D).const_mul C
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [realTowerScale_eventually_ge_one (k + 1)] with x hx1
      exact div_nonneg (norm_nonneg _) (by linarith)
    · filter_upwards [realTowerScale_eventually_ge_one (k + 1), hq] with x hx1 hqx
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hqx (by linarith)

/-- **Inductive real-ray dominance for arbitrary-height tower polynomials:**
for every `r : ℕ` and EVERY nonzero `P : MvPolynomial (Fin r) ℂ`, there exists `c > 0` such that
eventually along `x → +∞`, `‖P(realTowerDesc r x)‖ ≥ c`, and for `r = k + 1` even
`‖P(realTowerDesc (k + 1) x)‖ ≥ c * (realTowerScale k x) ^ (degreeOf 0 P)`. -/
theorem mvPoly_realTowerDesc_eventually_norm_ge :
    ∀ (r : ℕ) (P : MvPolynomial (Fin r) ℂ), P ≠ 0 →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
        c * (match r with
          | 0 => (1 : ℝ)
          | k + 1 => (realTowerScale k x) ^ (MvPolynomial.degreeOf 0 P)) ≤
          ‖MvPolynomial.eval (fun i => realTowerDesc r i x) P‖ := by
  intro r
  induction r with
  | zero =>
    intro P hP
    have hPC : P = MvPolynomial.C (MvPolynomial.constantCoeff P) := by
      ext m
      rw [Subsingleton.elim m 0, MvPolynomial.coeff_C]
      simp [MvPolynomial.constantCoeff]
    have hc_ne : MvPolynomial.constantCoeff P ≠ 0 := by
      intro h0
      apply hP
      rw [hPC, h0, map_zero]
    refine ⟨‖MvPolynomial.constantCoeff P‖, norm_pos_iff.mpr hc_ne, Eventually.of_forall fun _ => ?_⟩
    conv_rhs => rw [hPC]
    rw [MvPolynomial.eval_C, mul_one]
  | succ k ih =>
    intro P hP
    set Q : Polynomial (MvPolynomial (Fin k) ℂ) := MvPolynomial.finSuccEquiv ℂ k P
    set D : ℕ := Q.natDegree
    have hD_eq : D = MvPolynomial.degreeOf 0 P := MvPolynomial.natDegree_finSuccEquiv P
    have hQ_ne : Q ≠ 0 := fun h0 => hP ((MvPolynomial.finSuccEquiv ℂ k).injective (by simpa [Q] using h0))
    have hlead_ne : Q.coeff D ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
    obtain ⟨c₀, hc₀_pos, hlead_ev⟩ := ih (Q.coeff D) hlead_ne
    have hlead_const : ∀ᶠ x : ℝ in atTop,
        c₀ ≤ ‖MvPolynomial.eval (fun i => realTowerDesc k i x) (Q.coeff D)‖ := by
      cases k with
      | zero =>
        filter_upwards [hlead_ev] with x hx
        simpa using hx
      | succ k' =>
        filter_upwards [hlead_ev, realTowerScale_eventually_ge_one k'] with x hx hk1
        have hpow1 : (1 : ℝ) ≤ (realTowerScale k' x) ^ (MvPolynomial.degreeOf 0 (Q.coeff D)) :=
          one_le_pow₀ hk1
        nlinarith
    have hlow_zero : Tendsto (fun x : ℝ =>
        ∑ m ∈ Finset.range D,
          ‖MvPolynomial.eval (fun i => realTowerDesc k i x) (Q.coeff m)‖ / realTowerScale k x)
        atTop (nhds 0) :=
      tendsto_finset_sum_zero_real (Finset.range D) _ fun m _ =>
        mvPoly_realTowerDesc_div_next_tendsto_zero k (Q.coeff m)
    have hlow_ev : ∀ᶠ x : ℝ in atTop,
        ∑ m ∈ Finset.range D,
          ‖MvPolynomial.eval (fun i => realTowerDesc k i x) (Q.coeff m)‖ / realTowerScale k x <
          c₀ / 2 :=
      hlow_zero.eventually (gt_mem_nhds (by positivity))
    refine ⟨c₀ / 2, by positivity, ?_⟩
    filter_upwards [realTowerScale_eventually_ge_one k, hlead_const, hlow_ev] with x hx1 hlead hlow
    have hy_pos : 0 < realTowerScale k x := by linarith
    have hcons : (fun i => realTowerDesc (k + 1) i x) =
        Fin.cons (realTowerScale k x : ℂ) (fun i => realTowerDesc k i x) := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [realTowerDesc]
      · simp only [Fin.cons_succ, realTowerDesc, Fin.val_succ]
        have hsub : k + 1 - 1 - (j.1 + 1) = k - 1 - j.1 := by omega
        rw [hsub]
    have heval : MvPolynomial.eval (fun i => realTowerDesc (k + 1) i x) P =
        MvPolynomial.eval (fun i => realTowerDesc k i x) (Q.coeff D) *
          (realTowerScale k x : ℂ) ^ D +
          ∑ m ∈ Finset.range D,
            MvPolynomial.eval (fun i => realTowerDesc k i x) (Q.coeff m) *
              (realTowerScale k x : ℂ) ^ m := by
      rw [hcons, MvPolynomial.eval_eq_eval_mv_eval', Polynomial.eval_map,
        Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, add_comm]
    have htail_le : ‖∑ m ∈ Finset.range D,
        MvPolynomial.eval (fun i => realTowerDesc k i x) (Q.coeff m) *
          (realTowerScale k x : ℂ) ^ m‖ ≤
        (c₀ / 2) * (realTowerScale k x) ^ D := by
      calc ‖∑ m ∈ Finset.range D,
              MvPolynomial.eval (fun i => realTowerDesc k i x) (Q.coeff m) *
                (realTowerScale k x : ℂ) ^ m‖
          ≤ ∑ m ∈ Finset.range D,
              ‖MvPolynomial.eval (fun i => realTowerDesc k i x) (Q.coeff m)‖ *
                (realTowerScale k x) ^ m := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hy_pos.le]
        _ ≤ ∑ m ∈ Finset.range D,
              (‖MvPolynomial.eval (fun i => realTowerDesc k i x) (Q.coeff m)‖ /
                realTowerScale k x) * (realTowerScale k x) ^ D := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hmD : m + 1 ≤ D := Finset.mem_range.mp hm
            have hpow : (realTowerScale k x) ^ m ≤
                (realTowerScale k x) ^ D / realTowerScale k x := by
              rw [le_div_iff₀ hy_pos, ← pow_succ]
              exact pow_le_pow_right₀ hx1 hmD
            calc ‖MvPolynomial.eval (fun i => realTowerDesc k i x) (Q.coeff m)‖ *
                    (realTowerScale k x) ^ m
                ≤ ‖MvPolynomial.eval (fun i => realTowerDesc k i x) (Q.coeff m)‖ *
                    ((realTowerScale k x) ^ D / realTowerScale k x) :=
                  mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
              _ = (‖MvPolynomial.eval (fun i => realTowerDesc k i x) (Q.coeff m)‖ /
                    realTowerScale k x) * (realTowerScale k x) ^ D := by ring
        _ = (∑ m ∈ Finset.range D,
              ‖MvPolynomial.eval (fun i => realTowerDesc k i x) (Q.coeff m)‖ /
                realTowerScale k x) * (realTowerScale k x) ^ D := by rw [Finset.sum_mul]
        _ ≤ (c₀ / 2) * (realTowerScale k x) ^ D :=
            mul_le_mul_of_nonneg_right hlow.le (pow_nonneg hy_pos.le D)
    have htri : ‖MvPolynomial.eval (fun i => realTowerDesc k i x) (Q.coeff D) *
          (realTowerScale k x : ℂ) ^ D‖ -
        ‖∑ m ∈ Finset.range D,
          MvPolynomial.eval (fun i => realTowerDesc k i x) (Q.coeff m) *
            (realTowerScale k x : ℂ) ^ m‖ ≤
        ‖MvPolynomial.eval (fun i => realTowerDesc (k + 1) i x) P‖ := by
      rw [heval]
      have h := norm_add_le
        (MvPolynomial.eval (fun i => realTowerDesc k i x) (Q.coeff D) *
            (realTowerScale k x : ℂ) ^ D +
          ∑ m ∈ Finset.range D,
            MvPolynomial.eval (fun i => realTowerDesc k i x) (Q.coeff m) *
              (realTowerScale k x : ℂ) ^ m)
        (-(∑ m ∈ Finset.range D,
            MvPolynomial.eval (fun i => realTowerDesc k i x) (Q.coeff m) *
              (realTowerScale k x : ℂ) ^ m))
      simp only [add_neg_cancel_right, norm_neg] at h
      linarith
    have hlead_ge : c₀ * (realTowerScale k x) ^ D ≤
        ‖MvPolynomial.eval (fun i => realTowerDesc k i x) (Q.coeff D) *
          (realTowerScale k x : ℂ) ^ D‖ := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hy_pos.le]
      exact mul_le_mul_of_nonneg_right hlead (pow_nonneg hy_pos.le D)
    rw [← hD_eq]
    linarith

/-- Any `P : MvPolynomial (Fin r) ℂ` depending nontrivially on some tower rung `≥ 2` eventually
dominates `c * realTowerScale 2 x` (`c * x^x`) along `x → +∞`. -/
theorem mvPoly_realTowerDesc_eventually_ge_scale_two :
    ∀ (r : ℕ) (P : MvPolynomial (Fin r) ℂ),
      (∃ i : Fin r, 2 ≤ r - 1 - i.1 ∧ MvPolynomial.degreeOf i P ≠ 0) →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
        c * realTowerScale 2 x ≤ ‖MvPolynomial.eval (fun i => realTowerDesc r i x) P‖ := by
  intro r
  induction r with
  | zero =>
    intro P ⟨i, _⟩
    exact Fin.elim0 i
  | succ k ih =>
    intro P ⟨i, hi_rung, hi_deg⟩
    have hP_ne : P ≠ 0 := by
      intro h0
      rw [h0, MvPolynomial.degreeOf_zero] at hi_deg
      exact hi_deg rfl
    by_cases h0 : MvPolynomial.degreeOf 0 P ≠ 0
    · obtain ⟨c, hc_pos, hev⟩ := mvPoly_realTowerDesc_eventually_norm_ge (k + 1) P hP_ne
      have hk2 : 2 ≤ k := by omega
      refine ⟨c, hc_pos, ?_⟩
      filter_upwards [hev, realTowerScale_eventually_ge_one k,
        realTowerScale_eventually_le hk2] with x hx hk1 h2k
      have hdeg1 : 1 ≤ MvPolynomial.degreeOf 0 P := Nat.pos_of_ne_zero h0
      have hpow : realTowerScale k x ≤ (realTowerScale k x) ^ (MvPolynomial.degreeOf 0 P) := by
        simpa [pow_one] using pow_le_pow_right₀ hk1 hdeg1
      have hmul : c * realTowerScale 2 x ≤ c * (realTowerScale k x) ^ (MvPolynomial.degreeOf 0 P) :=
        mul_le_mul_of_nonneg_left (h2k.trans hpow) hc_pos.le
      exact hmul.trans hx
    · push Not at h0
      set Q := MvPolynomial.finSuccEquiv ℂ k P
      set P' : MvPolynomial (Fin k) ℂ := Q.coeff 0
      have hQdeg : Q.natDegree = 0 := (MvPolynomial.natDegree_finSuccEquiv P).trans h0
      have hQC : Q = Polynomial.C P' := Polynomial.eq_C_of_natDegree_eq_zero hQdeg
      have hrename_finSucc : ∀ R : MvPolynomial (Fin k) ℂ,
          MvPolynomial.finSuccEquiv ℂ k (MvPolynomial.rename Fin.succ R) = Polynomial.C R := by
        intro R
        induction R using MvPolynomial.induction_on with
        | C a =>
          apply (MvPolynomial.finSuccEquiv ℂ k).symm.injective
          rw [AlgEquiv.symm_apply_apply]
          simpa using (congrArg (fun f => f a) (MvPolynomial.finSuccEquiv_comp_C_eq_C (R := ℂ) k)).symm
        | add p q hp hq => simp [map_add, hp, hq]
        | mul_X p j hp => simp [map_mul, hp, MvPolynomial.finSuccEquiv_X_succ]
      have hP_eq : P = MvPolynomial.rename Fin.succ P' := by
        apply (MvPolynomial.finSuccEquiv ℂ k).injective
        change Q = MvPolynomial.finSuccEquiv ℂ k (MvPolynomial.rename Fin.succ P')
        rw [hQC, hrename_finSucc P']
      have hi_ne : i ≠ 0 := by
        intro hi0
        subst hi0
        exact hi_deg h0
      obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hi_ne
      have hj_deg : MvPolynomial.degreeOf j P' ≠ 0 := by
        rw [hP_eq, MvPolynomial.degreeOf_rename_of_injective (Fin.succ_injective k)] at hi_deg
        exact hi_deg
      have hj_rung : 2 ≤ k - 1 - j.1 := by
        simp only [Fin.val_succ] at hi_rung
        omega
      obtain ⟨c, hc_pos, hev⟩ := ih P' ⟨j, hj_rung, hj_deg⟩
      refine ⟨c, hc_pos, ?_⟩
      filter_upwards [hev] with x hx
      have heval_eq : MvPolynomial.eval (fun m => realTowerDesc (k + 1) m x) P =
          MvPolynomial.eval (fun m => realTowerDesc k m x) P' := by
        rw [hP_eq, MvPolynomial.eval_rename]
        congr 2
        funext m
        simp only [Function.comp_apply, realTowerDesc, Fin.val_succ]
        have hsub : k + 1 - 1 - (m.1 + 1) = k - 1 - m.1 := by omega
        rw [hsub]
      rw [heval_eq]
      exact hx

/-- **Full 5-generator tower dominance:** every polynomial `Q ∈ ℂ[u, e^u, z^z, ^3 z, ^4 z]`
depending nontrivially on at least one of `z^z` (`X 2`), `^3 z` (`X 3`), or `^4 z` (`X 4`)
eventually satisfies `exp ((1 / 2) * (log π + R) * π * e^R) ≤ ‖towerUPolyEval Q (log π + R)‖`. -/
theorem towerUPolyEval_eventually_ge_exp_towerU2_half (Q : MvPolynomial (Fin 5) ℂ)
    (hQ : MvPolynomial.degreeOf 2 Q ≠ 0 ∨ MvPolynomial.degreeOf 3 Q ≠ 0 ∨
      MvPolynomial.degreeOf 4 Q ≠ 0) :
    ∀ᶠ R : ℝ in atTop,
      Real.exp ((1 / 2 : ℝ) * (Real.log Real.pi + R) * Real.pi * Real.exp R) ≤
        ‖towerUPolyEval Q ((Real.log Real.pi + R : ℝ) : ℂ)‖ := by
  let P : MvPolynomial (Fin 5) ℂ := MvPolynomial.rename Fin.rev Q
  have hP_has : ∃ i : Fin 5, 2 ≤ 5 - 1 - i.1 ∧ MvPolynomial.degreeOf i P ≠ 0 := by
    have hdeg_rev : ∀ j : Fin 5, MvPolynomial.degreeOf j.rev P = MvPolynomial.degreeOf j Q :=
      fun j => MvPolynomial.degreeOf_rename_of_injective Fin.rev_injective j
    rcases hQ with h2 | h3 | h4
    · exact ⟨(2 : Fin 5).rev, by decide, by rwa [hdeg_rev]⟩
    · exact ⟨(3 : Fin 5).rev, by decide, by rwa [hdeg_rev]⟩
    · exact ⟨(4 : Fin 5).rev, by decide, by rwa [hdeg_rev]⟩
  obtain ⟨c, hc_pos, hev_x⟩ := mvPoly_realTowerDesc_eventually_ge_scale_two 5 P hP_has
  have hx_tend : Tendsto (fun R : ℝ => Real.pi * Real.exp R) atTop atTop :=
    Tendsto.const_mul_atTop Real.pi_pos Real.tendsto_exp_atTop
  have hev_R : ∀ᶠ R : ℝ in atTop,
      c * realTowerScale 2 (Real.pi * Real.exp R) ≤
        ‖MvPolynomial.eval (fun i => realTowerDesc 5 i (Real.pi * Real.exp R)) P‖ :=
    hx_tend.eventually hev_x
  have hbig : ∀ᶠ R : ℝ in atTop,
      1 ≤ c * Real.exp ((1 / 2 : ℝ) * (Real.log Real.pi + R) * Real.pi * Real.exp R) := by
    have htend : Tendsto (fun R : ℝ =>
        c * Real.exp ((1 / 2 : ℝ) * (Real.log Real.pi + R) * Real.pi * Real.exp R))
        atTop atTop := by
      refine Tendsto.const_mul_atTop hc_pos (Real.tendsto_exp_atTop.comp ?_)
      refine tendsto_atTop_mono' atTop ?_ Real.tendsto_exp_atTop
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      have hL := one_lt_log_pi
      have h3 := Real.pi_gt_three
      have he := Real.exp_pos R
      have hcoef : 1 ≤ (1 / 2 : ℝ) * (Real.log Real.pi + R) * Real.pi := by nlinarith
      nlinarith
    exact htend.eventually_ge_atTop 1
  filter_upwards [eventually_ge_atTop (0 : ℝ), hev_R, hbig] with R hR hdom h1
  have hx_pos : 0 < Real.pi * Real.exp R := mul_pos Real.pi_pos (Real.exp_pos R)
  have heval_eq : MvPolynomial.eval (fun i => realTowerDesc 5 i (Real.pi * Real.exp R)) P =
      towerUPolyEval Q ((Real.log Real.pi + R : ℝ) : ℂ) := by
    dsimp [P, towerUPolyEval]
    rw [MvPolynomial.eval_rename, log_pi_add_eq R]
    congr 2
    funext j
    rw [towerU_ofReal_log_eq_scale hx_pos j]
    simp only [Function.comp_apply, realTowerDesc]
    fin_cases j <;> rfl
  rw [heval_eq] at hdom
  have hscale2 : realTowerScale 2 (Real.pi * Real.exp R) =
      Real.exp ((Real.log Real.pi + R) * Real.pi * Real.exp R) := by
    have h2 : (realTowerScale 2 (Real.pi * Real.exp R) : ℂ) =
        towerU 2 ((Real.log Real.pi + R : ℝ) : ℂ) := by
      rw [log_pi_add_eq R]
      simpa using (towerU_ofReal_log_eq_scale hx_pos 2).symm
    have hnorm := congrArg (fun z : ℂ => ‖z‖) h2
    rw [norm_towerU_two_shift, Complex.norm_real] at hnorm
    have hnonneg : 0 ≤ realTowerScale 2 (Real.pi * Real.exp R) := by
      simpa [realTowerScale] using PiTower.tetration_nonneg hx_pos 2
    rwa [Real.norm_of_nonneg hnonneg] at hnorm
  rw [hscale2] at hdom
  have hexp_split : Real.exp ((Real.log Real.pi + R) * Real.pi * Real.exp R) =
      Real.exp ((1 / 2 : ℝ) * (Real.log Real.pi + R) * Real.pi * Real.exp R) *
      Real.exp ((1 / 2 : ℝ) * (Real.log Real.pi + R) * Real.pi * Real.exp R) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp ((1 / 2 : ℝ) * (Real.log Real.pi + R) * Real.pi * Real.exp R)
      ≤ (c * Real.exp ((1 / 2 : ℝ) * (Real.log Real.pi + R) * Real.pi * Real.exp R)) *
          Real.exp ((1 / 2 : ℝ) * (Real.log Real.pi + R) * Real.pi * Real.exp R) :=
        le_mul_of_one_le_left (Real.exp_pos _).le h1
    _ = c * Real.exp ((Real.log Real.pi + R) * Real.pi * Real.exp R) := by rw [hexp_split]; ring
    _ ≤ ‖towerUPolyEval Q ((Real.log Real.pi + R : ℝ) : ℂ)‖ := hdom

/-- Every `Q ∈ ℂ[u, e^u, z^z, ^3 z, ^4 z] \ ℂ[u, e^u]` eventually satisfies
`exp (e^R) ≤ ‖towerUPolyEval Q (log π + R)‖`. -/
theorem towerUPolyEval_eventually_ge_exp_exp (Q : MvPolynomial (Fin 5) ℂ)
    (hQ : MvPolynomial.degreeOf 2 Q ≠ 0 ∨ MvPolynomial.degreeOf 3 Q ≠ 0 ∨
      MvPolynomial.degreeOf 4 Q ≠ 0) :
    ∀ᶠ R : ℝ in atTop,
      Real.exp (Real.exp R) ≤ ‖towerUPolyEval Q ((Real.log Real.pi + R : ℝ) : ℂ)‖ := by
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    towerUPolyEval_eventually_ge_exp_towerU2_half Q hQ] with R hR hdom
  refine le_trans (Real.exp_le_exp.mpr ?_) hdom
  have hL := one_lt_log_pi
  have h3 := Real.pi_gt_three
  have he := Real.exp_pos R
  have hcoef : 1 ≤ (1 / 2 : ℝ) * (Real.log Real.pi + R) * Real.pi := by nlinarith
  nlinarith

/-! ## Section 4: Infinite Entire Order (Beating Every Finite Order `exp (A * R^k)`) -/

/-- Double-exponential `exp (e^R)` eventually beats `exp (A * R^k)` for EVERY `k : ℕ` and
`A : ℝ`. -/
theorem eventually_exp_poly_le_exp_exp (k : ℕ) (A : ℝ) :
    ∀ᶠ R : ℝ in atTop, Real.exp (A * R ^ k) ≤ Real.exp (Real.exp R) := by
  have hlim : Tendsto (fun R : ℝ => A * (R ^ k * Real.exp (-R))) atTop (nhds 0) := by
    simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).const_mul A
  have hev : ∀ᶠ R : ℝ in atTop, A * (R ^ k * Real.exp (-R)) < 1 :=
    hlim.eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [hev] with R hR
  apply Real.exp_le_exp.mpr
  have hmul := mul_le_mul_of_nonneg_right hR.le (Real.exp_pos R).le
  have hcancel : A * (R ^ k * Real.exp (-R)) * Real.exp R = A * R ^ k := by
    rw [mul_assoc, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  linarith

/-- **Infinite entire order for arbitrary height `h ≥ 2`, `N ≥ 1`, `P_N ≠ 0`:**
for EVERY finite order `k : ℕ` and EVERY constant `A : ℝ`, eventually for all `R`, there exists
`z ∈ closedBall (log π) R` (specifically `z = log π + R`) with `exp (A * R^k) ≤ ‖F z‖`. -/
theorem multiTermTet_infinite_order {h N : ℕ} (hh : 2 ≤ h) (hN : 1 ≤ N)
    {P : Fin (N + 1) → Polynomial ℂ} (hPN : P (Fin.last N) ≠ 0) (k : ℕ) (A : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∃ z : ℂ, ‖z - (Real.log Real.pi : ℂ)‖ ≤ R ∧
      Real.exp (A * R ^ k) ≤ ‖multiTermTet h N P z‖ := by
  filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_exp_poly_le_exp_exp k A,
    multiTermTet_eventually_ge_exp_exp hh hN hPN] with R hR hpoly hdom
  refine ⟨((Real.log Real.pi + R : ℝ) : ℂ), ?_, hpoly.trans hdom⟩
  rw [Complex.ofReal_add, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hR]

/-- **Infinite entire order for every non-polynomial `F ∈ ℂ[u, towerU 2 u] \ ℂ[u]`:**
for EVERY `N ≥ 1`, `P_N ≠ 0`, `k : ℕ`, and `A : ℝ`, eventually for all `R` there exists `z` with
`‖z - log π‖ ≤ R` and `exp (A * R^k) ≤ ‖multiTermTowerU2 N P z‖`. -/
theorem multiTerm_towerU_infinite_order {N : ℕ} (hN : 1 ≤ N)
    {P : Fin (N + 1) → Polynomial ℂ} (hPN : P (Fin.last N) ≠ 0) (k : ℕ) (A : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∃ z : ℂ, ‖z - (Real.log Real.pi : ℂ)‖ ≤ R ∧
      Real.exp (A * R ^ k) ≤ ‖multiTermTowerU2 N P z‖ := by
  rw [multiTermTowerU2_eq_multiTermTet]
  exact multiTermTet_infinite_order (by norm_num : 2 ≤ 2) hN hPN k A

/-- **Infinite entire order for every `Q ∈ ℂ[u, e^u, z^z, ^3 z, ^4 z] \ ℂ[u, e^u]`.** -/
theorem towerUPolyEval_infinite_order (Q : MvPolynomial (Fin 5) ℂ)
    (hQ : MvPolynomial.degreeOf 2 Q ≠ 0 ∨ MvPolynomial.degreeOf 3 Q ≠ 0 ∨
      MvPolynomial.degreeOf 4 Q ≠ 0) (k : ℕ) (A : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∃ z : ℂ, ‖z - (Real.log Real.pi : ℂ)‖ ≤ R ∧
      Real.exp (A * R ^ k) ≤ ‖towerUPolyEval Q z‖ := by
  filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_exp_poly_le_exp_exp k A,
    towerUPolyEval_eventually_ge_exp_exp Q hQ] with R hR hpoly hdom
  refine ⟨((Real.log Real.pi + R : ℝ) : ℂ), ?_, hpoly.trans hdom⟩
  rw [Complex.ofReal_add, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hR]

/-! ## Section 5: Uniform All-Radius Cauchy-Ratio Growth Wall (`∀ R > 0`) -/

/-- Every nonzero entire function `f : ℂ → ℂ` has a nonvanishing `m`-th derivative at every
center `c : ℂ`. -/
theorem exists_iteratedDeriv_ne_zero_of_entire_ne_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf0 : f ≠ 0) (c : ℂ) :
    ∃ m : ℕ, iteratedDeriv m f c ≠ 0 := by
  have hne_top : analyticOrderAt f c ≠ ⊤ :=
    mt (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero c fun z => hf.analyticAt z).mp hf0
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne_top
  by_contra hall
  push Not at hall
  have hle : ((m + 1 : ℕ) : ENat) ≤ analyticOrderAt f c :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf.analyticAt c)).mpr fun i _ => hall i
  rw [← hm] at hle
  have hnat : m + 1 ≤ m := by exact_mod_cast hle
  omega

/-- **Cauchy lower bound on every closed ball `closedBall c R` (`R > 0`) for any nonzero entire
function `f : ℂ → ℂ`:** there exist `m : ℕ` and `a > 0` such that for ALL `R > 0`, there is
`u ∈ closedBall c R` with `a * R^m ≤ ‖f u‖`. -/
theorem exists_lower_bound_on_closedBall_of_entire_ne_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf0 : f ≠ 0) (c : ℂ) :
    ∃ (m : ℕ) (a : ℝ), 0 < a ∧ ∀ R : ℝ, 0 < R →
      ∃ u : ℂ, ‖u - c‖ ≤ R ∧ a * R ^ m ≤ ‖f u‖ := by
  obtain ⟨m, hm⟩ := exists_iteratedDeriv_ne_zero_of_entire_ne_zero hf hf0 c
  refine ⟨m, ‖iteratedDeriv m f c‖ / (m.factorial : ℝ),
    div_pos (norm_pos_iff.mpr hm) (by exact_mod_cast Nat.factorial_pos m), fun R hR => ?_⟩
  have hcomp : IsCompact (Metric.closedBall c R) := isCompact_closedBall c R
  have hne : (Metric.closedBall c R).Nonempty := ⟨c, Metric.mem_closedBall_self hR.le⟩
  have hcont : ContinuousOn (fun z => ‖f z‖) (Metric.closedBall c R) :=
    hf.continuous.norm.continuousOn
  obtain ⟨u, hu_mem, hu_max⟩ := hcomp.exists_isMaxOn hne hcont
  refine ⟨u, by simpa [Metric.mem_closedBall, dist_eq_norm] using hu_mem, ?_⟩
  have hC : ∀ z ∈ Metric.sphere c R, ‖f z‖ ≤ ‖f u‖ := fun z hz =>
    hu_max (Metric.sphere_subset_closedBall hz)
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hR
    (hf.diffContOnCl (s := Metric.ball c R)) hC
  have hfac_pos : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hRm_pos : 0 < R ^ m := pow_pos hR m
  rw [le_div_iff₀ hRm_pos] at hcauchy
  rw [div_mul_eq_mul_div, div_le_iff₀ hfac_pos]
  linarith

/-- **General entire-function uniform all-radius Cauchy-ratio wall:**
if `f : ℂ → ℂ` is entire and eventually satisfies `exp (e^R) ≤ ‖f (log π + R)‖`, then eventually
in `T : ℕ`, for EVERY radius `R > 0`, there exists `u` with `‖u - log π‖ ≤ R` and
`(T / (e log T))^T * R^T ≤ T! * ‖f u‖`. -/
theorem entire_infinite_order_cauchy_wall_uniform {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hgrow : ∀ᶠ R : ℝ in atTop, Real.exp (Real.exp R) ≤ ‖f ((Real.log Real.pi + R : ℝ) : ℂ)‖) :
    ∀ᶠ T : ℕ in atTop, ∀ R : ℝ, 0 < R →
      ∃ u : ℂ, ‖u - (Real.log Real.pi : ℂ)‖ ≤ R ∧
        ((T : ℝ) / (Real.exp 1 * Real.log T)) ^ T * R ^ T ≤ (T.factorial : ℝ) * ‖f u‖ := by
  obtain ⟨R₀_raw, hR₀_raw⟩ := eventually_atTop.mp hgrow
  set R₀ : ℝ := max 1 R₀_raw
  have hR₀_ge_one : 1 ≤ R₀ := le_max_left 1 R₀_raw
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one hR₀_ge_one
  have hf0 : f ≠ 0 := by
    intro h0
    have h := hR₀_raw R₀ (le_max_right 1 R₀_raw)
    rw [h0, Pi.zero_apply, norm_zero] at h
    linarith [Real.exp_pos (Real.exp R₀)]
  obtain ⟨m, a, ha_pos, hball⟩ :=
    exists_lower_bound_on_closedBall_of_entire_ne_zero hf hf0 (Real.log Real.pi : ℂ)
  -- Choose `T` large enough that `T ≥ max 3 m`, `2 * R₀ ≤ log T`, and `1 ≤ a * R₀^m * 2^T`
  have hlog_ev : ∀ᶠ T : ℕ in atTop, 2 * R₀ ≤ Real.log (T : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 * R₀)
  have h2pow_ev : ∀ᶠ T : ℕ in atTop, 1 / (a * R₀ ^ m) ≤ (2 : ℝ) ^ T :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop (1 / (a * R₀ ^ m))
  filter_upwards [eventually_ge_atTop (max 3 m), hlog_ev, h2pow_ev] with T hT hlogT h2pow R hR
  have hT3 : 3 ≤ T := le_trans (le_max_left 3 m) hT
  have hTm : m ≤ T := le_trans (le_max_right 3 m) hT
  by_cases hRR₀ : R₀ ≤ R
  · -- Large radius `R ≥ R₀`: use the real-ray point `u = log π + R`
    refine ⟨((Real.log Real.pi + R : ℝ) : ℂ), ?_, ?_⟩
    · rw [Complex.ofReal_add, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hR.le]
    · have hdom : Real.exp (Real.exp R) ≤ ‖f ((Real.log Real.pi + R : ℝ) : ℂ)‖ :=
        hR₀_raw R ((le_max_right 1 R₀_raw).trans hRR₀)
      exact (pow_le_factorial_mul_exp_exp hT3 hR).trans
        (mul_le_mul_of_nonneg_left hdom (by positivity))
  · -- Small radius `0 < R < R₀`: use the Cauchy lower bound `a * R^m ≤ ‖f u‖`
    push Not at hRR₀
    obtain ⟨u, hu_ball, hu_ge⟩ := hball R hR
    refine ⟨u, hu_ball, ?_⟩
    have hT0 : (0 : ℝ) < T := by
      have : (3 : ℝ) ≤ T := by exact_mod_cast hT3
      linarith
    have hlog_pos : 0 < Real.log (T : ℝ) := by linarith
    -- Stirling-free lower bound `T^T / e^T ≤ T!`
    have hfac : (T : ℝ) ^ T / Real.exp 1 ^ T ≤ (T.factorial : ℝ) := by
      have h := Real.pow_div_factorial_le_exp (T : ℝ) hT0.le T
      have hfpos : (0 : ℝ) < T.factorial := by exact_mod_cast Nat.factorial_pos T
      rw [div_le_iff₀ hfpos] at h
      rw [← Real.exp_nat_mul, mul_one, div_le_iff₀ (Real.exp_pos _)]
      linarith
    -- `R^T / R₀^T ≤ R^m / R₀^m` since `0 < R < R₀` and `m ≤ T`
    have hpow_ratio : R ^ T / R₀ ^ T ≤ R ^ m / R₀ ^ m := by
      have hsub : T = m + (T - m) := (Nat.add_sub_cancel' hTm).symm
      rw [hsub, pow_add, pow_add, mul_div_mul_comm]
      have hle1 : R ^ (T - m) / R₀ ^ (T - m) ≤ 1 := by
        rw [div_le_one (pow_pos hR₀_pos _)]
        exact pow_le_pow_left₀ hR.le hRR₀.le _
      exact mul_le_of_le_one_right (div_nonneg (pow_nonneg hR.le m) (pow_nonneg hR₀_pos.le m)) hle1
    have hR0m_pos : 0 < a * R₀ ^ m := mul_pos ha_pos (pow_pos hR₀_pos m)
    have hge1 : 1 ≤ a * R₀ ^ m * (Real.log (T : ℝ) / R₀) ^ T := by
      have h2le : (2 : ℝ) ≤ Real.log (T : ℝ) / R₀ := by
        rw [le_div_iff₀ hR₀_pos]; linarith
      have h2pow' : 1 ≤ a * R₀ ^ m * (2 : ℝ) ^ T := by
        have := mul_le_mul_of_nonneg_left h2pow hR0m_pos.le
        rwa [mul_one_div_cancel hR0m_pos.ne'] at this
      exact h2pow'.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_two h2le T) hR0m_pos.le)
    have hstep1 : ((T : ℝ) / (Real.exp 1 * Real.log T)) ^ T * R ^ T ≤
        ((T : ℝ) ^ T / Real.exp 1 ^ T) * (a * R₀ ^ m * (R ^ T / R₀ ^ T)) := by
      have hlhs_nonneg : 0 ≤ ((T : ℝ) / (Real.exp 1 * Real.log T)) ^ T * R ^ T := by positivity
      calc ((T : ℝ) / (Real.exp 1 * Real.log T)) ^ T * R ^ T
          ≤ (((T : ℝ) / (Real.exp 1 * Real.log T)) ^ T * R ^ T) *
              (a * R₀ ^ m * (Real.log (T : ℝ) / R₀) ^ T) :=
            le_mul_of_one_le_right hlhs_nonneg hge1
        _ = ((T : ℝ) ^ T / Real.exp 1 ^ T) * (a * R₀ ^ m * (R ^ T / R₀ ^ T)) := by
            rw [div_pow, mul_pow, div_pow]
            field_simp [hlog_pos.ne', hR₀_pos.ne', (Real.exp_pos 1).ne']
    have hstep2 : a * R₀ ^ m * (R ^ T / R₀ ^ T) ≤ ‖f u‖ := by
      calc a * R₀ ^ m * (R ^ T / R₀ ^ T)
          ≤ a * R₀ ^ m * (R ^ m / R₀ ^ m) := mul_le_mul_of_nonneg_left hpow_ratio hR0m_pos.le
        _ = a * R ^ m := by field_simp [hR₀_pos.ne']
        _ ≤ ‖f u‖ := hu_ge
    exact hstep1.trans (mul_le_mul hfac hstep2 (by positivity) (by positivity))

/-- **Uniform all-radius Cauchy-ratio wall for `multiTermTet h N P`** (`h ≥ 2`, `N ≥ 1`, `P_N ≠ 0`). -/
theorem multiTermTet_growth_wall_uniform {h N : ℕ} (hh : 2 ≤ h) (hN : 1 ≤ N)
    {P : Fin (N + 1) → Polynomial ℂ} (hPN : P (Fin.last N) ≠ 0) :
    ∀ᶠ T : ℕ in atTop, ∀ R : ℝ, 0 < R →
      ∃ u : ℂ, ‖u - (Real.log Real.pi : ℂ)‖ ≤ R ∧
        ((T : ℝ) / (Real.exp 1 * Real.log T)) ^ T * R ^ T ≤
          (T.factorial : ℝ) * ‖multiTermTet h N P u‖ :=
  entire_infinite_order_cauchy_wall_uniform (differentiable_multiTermTet h N P)
    (multiTermTet_eventually_ge_exp_exp hh hN hPN)

/-- **Uniform all-radius Cauchy-ratio wall for `multiTermTowerU2 N P`** (`N ≥ 1`, `P_N ≠ 0`). -/
theorem multiTerm_towerU_growth_wall_uniform {N : ℕ} (hN : 1 ≤ N)
    {P : Fin (N + 1) → Polynomial ℂ} (hPN : P (Fin.last N) ≠ 0) :
    ∀ᶠ T : ℕ in atTop, ∀ R : ℝ, 0 < R →
      ∃ u : ℂ, ‖u - (Real.log Real.pi : ℂ)‖ ≤ R ∧
        ((T : ℝ) / (Real.exp 1 * Real.log T)) ^ T * R ^ T ≤
          (T.factorial : ℝ) * ‖multiTermTowerU2 N P u‖ := by
  rw [multiTermTowerU2_eq_multiTermTet]
  exact multiTermTet_growth_wall_uniform (by norm_num : 2 ≤ 2) hN hPN

/-- **Uniform all-radius Cauchy-ratio wall for `towerUPolyEval Q`**
(`Q ∈ ℂ[u, e^u, z^z, ^3 z, ^4 z] \ ℂ[u, e^u]`). -/
theorem towerUPolyEval_growth_wall_uniform (Q : MvPolynomial (Fin 5) ℂ)
    (hQ : MvPolynomial.degreeOf 2 Q ≠ 0 ∨ MvPolynomial.degreeOf 3 Q ≠ 0 ∨
      MvPolynomial.degreeOf 4 Q ≠ 0) :
    ∀ᶠ T : ℕ in atTop, ∀ R : ℝ, 0 < R →
      ∃ u : ℂ, ‖u - (Real.log Real.pi : ℂ)‖ ≤ R ∧
        ((T : ℝ) / (Real.exp 1 * Real.log T)) ^ T * R ^ T ≤
          (T.factorial : ℝ) * ‖towerUPolyEval Q u‖ :=
  entire_infinite_order_cauchy_wall_uniform (differentiable_towerUPolyEval Q)
    (towerUPolyEval_eventually_ge_exp_exp Q hQ)

/-! ## Section 6: Multi-Point Schwarz-Lemma Extrapolation & Deficit Wall -/

/-- One-point order-`T` entire factorization: if `F : ℂ → ℂ` is entire and vanishes to order `T`
at `c`, then `F u = G u * (u - c)^T` for an entire `G : ℂ → ℂ`. -/
theorem exists_entire_factor_of_vanishing_at {F : ℂ → ℂ} (hF : Differentiable ℂ F) (c : ℂ) (T : ℕ)
    (hvan : ∀ k < T, iteratedDeriv k F c = 0) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ u : ℂ, F u = G u * (u - c) ^ T := by
  induction T generalizing F with
  | zero =>
    exact ⟨F, hF, fun u => by simp⟩
  | succ T ih =>
    have hFc : F c = 0 := by simpa [iteratedDeriv_zero] using hvan 0 (Nat.zero_lt_succ T)
    let H : ℂ → ℂ := dslope F c
    have hH : Differentiable ℂ H := fun z =>
      ((hF.analyticAt z).dslope c).differentiableAt
    have hFH : ∀ u : ℂ, F u = (u - c) * H u := by
      intro u
      have hs := sub_smul_dslope F c u
      rw [hFc, sub_zero, smul_eq_mul] at hs
      exact hs.symm
    have hordF : ((T + 1 : ℕ) : ENat) ≤ analyticOrderAt F c :=
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hF.analyticAt c)).mpr hvan
    have hord_mul : analyticOrderAt F c = 1 + analyticOrderAt H c := by
      have hFeq : F = (fun u => u - c) * H := funext hFH
      have hlin_an : AnalyticAt ℂ (fun u : ℂ => u - c) c := analyticAt_id.sub analyticAt_const
      rw [hFeq, analyticOrderAt_mul hlin_an (hH.analyticAt c)]
      have hlin : analyticOrderAt (fun u : ℂ => u - c) c = 1 :=
        (analyticAt_id (𝕜 := ℂ)).analyticOrderAt_sub_eq_one_of_deriv_ne_zero (by simp)
      rw [hlin]
    have hordH : (T : ENat) ≤ analyticOrderAt H c := by
      rw [hord_mul, Nat.cast_add, Nat.cast_one, add_comm (T : ENat) 1] at hordF
      exact (ENat.add_le_add_iff_left (by simp : (1 : ENat) ≠ ⊤)).mp hordF
    have hvanH : ∀ k < T, iteratedDeriv k H c = 0 :=
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hH.analyticAt c)).mp hordH
    obtain ⟨G, hG, hHG⟩ := ih hH hvanH
    refine ⟨G, hG, fun u => ?_⟩
    rw [hFH u, hHG u, pow_succ]
    ring

/-- Multi-point order-`T` entire factorization: if `F : ℂ → ℂ` is entire and vanishes to order `T`
at every point of a finite injective family `z : ι → ℂ` over `s : Finset ι`, then
`F u = G u * ∏ i ∈ s, (u - z i)^T` for an entire `G : ℂ → ℂ`. -/
theorem exists_entire_factor_of_vanishing_at_finset {ι : Type*} [DecidableEq ι]
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) (s : Finset ι) (z : ι → ℂ) (hz : Set.InjOn z s) (T : ℕ)
    (hvan : ∀ i ∈ s, ∀ k < T, iteratedDeriv k F (z i) = 0) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ u : ℂ, F u = G u * ∏ i ∈ s, (u - z i) ^ T := by
  induction s using Finset.induction_on generalizing F with
  | empty =>
    exact ⟨F, hF, fun u => by simp⟩
  | @insert a s ha ih =>
    have hvan_a : ∀ k < T, iteratedDeriv k F (z a) = 0 := hvan a (Finset.mem_insert_self a s)
    obtain ⟨H, hH, hFH⟩ := exists_entire_factor_of_vanishing_at hF (z a) T hvan_a
    have hvan_s : ∀ i ∈ s, ∀ k < T, iteratedDeriv k H (z i) = 0 := by
      intro i hi
      have hne : z i - z a ≠ 0 := by
        intro h0
        have heq : z i = z a := sub_eq_zero.mp h0
        have hia := hz (Finset.mem_insert_of_mem hi) (Finset.mem_insert_self a s) heq
        exact ha (hia ▸ hi)
      have hordF : (T : ENat) ≤ analyticOrderAt F (z i) :=
        (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hF.analyticAt (z i))).mpr
          (hvan i (Finset.mem_insert_of_mem hi))
      have hFeq : F = H * (fun u => (u - z a) ^ T) := funext hFH
      have hpow_an : AnalyticAt ℂ (fun u : ℂ => (u - z a) ^ T) (z i) :=
        ((differentiable_id.sub_const (z a)).pow T).analyticAt (z i)
      have hpow_ord : analyticOrderAt (fun u : ℂ => (u - z a) ^ T) (z i) = 0 :=
        analyticOrderAt_eq_zero.mpr (Or.inr (pow_ne_zero T hne))
      rw [hFeq, analyticOrderAt_mul (hH.analyticAt (z i)) hpow_an, hpow_ord, add_zero] at hordF
      exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hH.analyticAt (z i))).mp hordF
    have hzs : Set.InjOn z s := hz.mono (Finset.subset_insert a s)
    obtain ⟨G, hG, hHG⟩ := ih hH hzs hvan_s
    refine ⟨G, hG, fun u => ?_⟩
    rw [hFH u, hHG u, Finset.prod_insert ha]
    ring

/-- **Complex-analytic multi-point Schwarz lemma:**
if an entire function `F : ℂ → ℂ` vanishes to order `T` at `s.card` distinct points `z i` inside
`closedBall c r` (`0 < r`), `2 * r < R`, and `‖F u‖ ≤ M` on `sphere c R` (`0 ≤ M`), then for
EVERY `w ∈ closedBall c r`:
`‖F w‖ ≤ (2 * r / (R - r)) ^ (s.card * T) * M`. -/
theorem multipoint_schwarz_lemma {ι : Type*} [DecidableEq ι]
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) (s : Finset ι) (z : ι → ℂ) (hz : Set.InjOn z s)
    (T : ℕ) {c : ℂ} {r R M : ℝ} (hr : 0 < r) (hR : 2 * r < R) (hM : 0 ≤ M)
    (hz_ball : ∀ i ∈ s, ‖z i - c‖ ≤ r)
    (hvan : ∀ i ∈ s, ∀ k < T, iteratedDeriv k F (z i) = 0)
    (hbound : ∀ u ∈ Metric.sphere c R, ‖F u‖ ≤ M) :
    ∀ w : ℂ, ‖w - c‖ ≤ r → ‖F w‖ ≤ (2 * r / (R - r)) ^ (s.card * T) * M := by
  obtain ⟨G, hG, hFG⟩ := exists_entire_factor_of_vanishing_at_finset hF s z hz T hvan
  have hRr_pos : 0 < R - r := by linarith
  have hR_pos : 0 < R := by linarith
  have hG_frontier : ∀ u ∈ frontier (Metric.ball c R), ‖G u‖ ≤ M / (R - r) ^ (s.card * T) := by
    intro u hu
    have hu_sph : u ∈ Metric.sphere c R := frontier_ball_subset_sphere hu
    have hu_norm : ‖u - c‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hu_sph
    have hprod_ge : (R - r) ^ (s.card * T) ≤ ‖∏ i ∈ s, (u - z i) ^ T‖ := by
      rw [norm_prod]
      calc (R - r) ^ (s.card * T)
          = ∏ _i ∈ s, (R - r) ^ T := by rw [Finset.prod_const, ← pow_mul, mul_comm T s.card]
        _ ≤ ∏ i ∈ s, ‖(u - z i) ^ T‖ := by
            refine Finset.prod_le_prod₀ (fun _ _ => pow_nonneg hRr_pos.le T) fun i hi => ?_
            rw [norm_pow]
            apply pow_le_pow_left₀ hRr_pos.le
            have htri : ‖u - c‖ ≤ ‖u - z i‖ + ‖z i - c‖ := by
              have h := norm_add_le (u - z i) (z i - c)
              simpa [sub_add_sub_cancel] using h
            linarith [hz_ball i hi]
    have hprod_pos : 0 < ‖∏ i ∈ s, (u - z i) ^ T‖ :=
      lt_of_lt_of_le (pow_pos hRr_pos _) hprod_ge
    have hFu : ‖G u‖ * ‖∏ i ∈ s, (u - z i) ^ T‖ ≤ M := by
      rw [← norm_mul, ← hFG u]
      exact hbound u hu_sph
    rw [le_div_iff₀ (pow_pos hRr_pos _)]
    exact (mul_le_mul_of_nonneg_left hprod_ge (norm_nonneg (G u))).trans hFu
  intro w hw
  have hw_cl : w ∈ closure (Metric.ball c R) := by
    rw [closure_ball c hR_pos.ne', Metric.mem_closedBall, dist_eq_norm]
    linarith
  have hGw : ‖G w‖ ≤ M / (R - r) ^ (s.card * T) :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (hG.diffContOnCl (s := Metric.ball c R)) hG_frontier hw_cl
  have hprod_le : ‖∏ i ∈ s, (w - z i) ^ T‖ ≤ (2 * r) ^ (s.card * T) := by
    rw [norm_prod]
    calc ∏ i ∈ s, ‖(w - z i) ^ T‖
        ≤ ∏ _i ∈ s, (2 * r) ^ T := by
          refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i hi => ?_
          rw [norm_pow]
          apply pow_le_pow_left₀ (norm_nonneg _)
          have htri : ‖w - z i‖ ≤ ‖w - c‖ + ‖z i - c‖ := by
            have h := norm_add_le (w - c) (c - z i)
            rw [norm_sub_rev c (z i)] at h
            simpa [sub_add_sub_cancel] using h
          linarith [hz_ball i hi]
      _ = (2 * r) ^ (s.card * T) := by rw [Finset.prod_const, ← pow_mul, mul_comm T s.card]
  rw [hFG w, norm_mul]
  calc ‖G w‖ * ‖∏ i ∈ s, (w - z i) ^ T‖
      ≤ (M / (R - r) ^ (s.card * T)) * (2 * r) ^ (s.card * T) :=
        mul_le_mul hGw hprod_le (norm_nonneg _) (div_nonneg hM (pow_nonneg hRr_pos.le _))
    _ = (2 * r / (R - r)) ^ (s.card * T) * M := by rw [div_pow]; ring

/-- **General entire-function uniform Schwarz-gain deficit wall:**
for ANY entire `f : ℂ → ℂ` with `∀ᶠ R, exp (e^R) ≤ ‖f (log π + R)‖`, eventually as `M → +∞`,
uniformly for ALL `r ≥ 1/2` and ALL `R > 2r`, there exists `u ∈ closedBall (log π) R` with
`0 < ‖f u‖` and `M * log (R / (2r)) - log ‖f u‖ ≤ M * log (log M)`. -/
theorem entire_infinite_order_schwarz_cap_uniform {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hgrow : ∀ᶠ R : ℝ in atTop, Real.exp (Real.exp R) ≤ ‖f ((Real.log Real.pi + R : ℝ) : ℂ)‖) :
    ∀ᶠ M : ℝ in atTop, ∀ r : ℝ, 1 / 2 ≤ r → ∀ R : ℝ, 2 * r < R →
      ∃ u : ℂ, ‖u - (Real.log Real.pi : ℂ)‖ ≤ R ∧ 0 < ‖f u‖ ∧
        M * Real.log (R / (2 * r)) - Real.log ‖f u‖ ≤ M * Real.log (Real.log M) := by
  obtain ⟨R₀_raw, hR₀_raw⟩ := eventually_atTop.mp hgrow
  set R₀ : ℝ := max 1 R₀_raw
  have hR₀_ge_one : 1 ≤ R₀ := le_max_left 1 R₀_raw
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one hR₀_ge_one
  have hf0 : f ≠ 0 := by
    intro h0
    have h := hR₀_raw R₀ (le_max_right 1 R₀_raw)
    rw [h0, Pi.zero_apply, norm_zero] at h
    linarith [Real.exp_pos (Real.exp R₀)]
  obtain ⟨m, a, ha_pos, hball⟩ :=
    exists_lower_bound_on_closedBall_of_entire_ne_zero hf hf0 (Real.log Real.pi : ℂ)
  set M₀ : ℝ := max (Real.exp (2 * R₀)) (|Real.log a| / Real.log 2)
  filter_upwards [eventually_ge_atTop M₀] with M hM r hr R hR
  have hM_exp : Real.exp (2 * R₀) ≤ M := le_trans (le_max_left _ _) hM
  have hM_log2 : |Real.log a| / Real.log 2 ≤ M := le_trans (le_max_right _ _) hM
  have hM_ge_e : Real.exp 1 ≤ M :=
    (Real.exp_le_exp.mpr (by linarith : (1 : ℝ) ≤ 2 * R₀)).trans hM_exp
  have hM_pos : 0 < M := lt_of_lt_of_le (Real.exp_pos 1) hM_ge_e
  have hR_gt_one : 1 < R := by linarith
  have hR_pos : 0 < R := lt_trans zero_lt_one hR_gt_one
  by_cases hRR₀ : R₀ ≤ R
  · -- Large radius `R ≥ R₀`: use `u = log π + R` and `schwarz_gain_cap_of_half_le`
    refine ⟨((Real.log Real.pi + R : ℝ) : ℂ), ?_, ?_, ?_⟩
    · rw [Complex.ofReal_add, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
    · exact lt_of_lt_of_le (Real.exp_pos _) (hR₀_raw R ((le_max_right 1 R₀_raw).trans hRR₀))
    · have hdom := hR₀_raw R ((le_max_right 1 R₀_raw).trans hRR₀)
      have hlog_ge : Real.exp R ≤ Real.log ‖f ((Real.log Real.pi + R : ℝ) : ℂ)‖ := by
        rw [← Real.log_exp (Real.exp R)]
        exact Real.log_le_log (Real.exp_pos _) hdom
      have hcap := schwarz_gain_cap_of_half_le (S := M) (D := 1) one_pos
        (by rwa [div_one]) hR_pos hr
      rw [div_one, one_mul] at hcap
      linarith
  · -- Small radius `2r < R < R₀`: use `a * R^m ≤ ‖f u‖` and `1 < R`
    push Not at hRR₀
    obtain ⟨u, hu_ball, hu_ge⟩ := hball R hR_pos
    have hRm_ge_one : 1 ≤ R ^ m := one_le_pow₀ hR_gt_one.le
    have ha_le : a ≤ ‖f u‖ := (le_mul_of_one_le_right ha_pos.le hRm_ge_one).trans hu_ge
    have hfu_pos : 0 < ‖f u‖ := lt_of_lt_of_le ha_pos ha_le
    refine ⟨u, hu_ball, hfu_pos, ?_⟩
    have hlog_fu : Real.log a ≤ Real.log ‖f u‖ := Real.log_le_log ha_pos ha_le
    have hratio_le : R / (2 * r) ≤ R₀ :=
      (div_le_self hR_pos.le (by linarith : (1 : ℝ) ≤ 2 * r)).trans hRR₀.le
    have hlog_ratio : Real.log (R / (2 * r)) ≤ Real.log R₀ :=
      Real.log_le_log (div_pos hR_pos (by linarith)) hratio_le
    have hlogM_ge : 2 * R₀ ≤ Real.log M := (Real.le_log_iff_exp_le hM_pos).mpr hM_exp
    have hloglogM : Real.log R₀ + Real.log 2 ≤ Real.log (Real.log M) := by
      rw [← Real.log_mul hR₀_pos.ne' (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
      exact Real.log_le_log (by positivity) hlogM_ge
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hneg_loga : -Real.log a ≤ M * Real.log 2 := by
      have h1 := (div_le_iff₀ hlog2_pos).mp hM_log2
      have h2 : -Real.log a ≤ |Real.log a| := neg_le_abs (Real.log a)
      linarith
    have hmul1 : M * Real.log (R / (2 * r)) ≤ M * Real.log R₀ :=
      mul_le_mul_of_nonneg_left hlog_ratio hM_pos.le
    have hmul2 : M * (Real.log R₀ + Real.log 2) ≤ M * Real.log (Real.log M) :=
      mul_le_mul_of_nonneg_left hloglogM hM_pos.le
    linarith

/-- **Schwarz-Lemma Gain vs. Maximum-Modulus Loss Wall (`multiTerm_towerU_schwarz_deficit`):**
for ANY `N ≥ 1`, `P_N ≠ 0`, there exists `M₀ : ℕ` such that for ALL `S, T : ℕ` with `M₀ ≤ S * T`,
ALL `r ≥ 1/2`, and ALL `R > 2r`, there exists `u ∈ closedBall (log π) R` with `0 < ‖F u‖` and
`S * T * log (R / (2r)) - log ‖F u‖ ≤ S * T * log (log (S * T))`. -/
theorem multiTerm_towerU_schwarz_deficit {N : ℕ} (hN : 1 ≤ N)
    {P : Fin (N + 1) → Polynomial ℂ} (hPN : P (Fin.last N) ≠ 0) :
    ∃ M₀ : ℕ, ∀ S T : ℕ, M₀ ≤ S * T → ∀ r : ℝ, 1 / 2 ≤ r → ∀ R : ℝ, 2 * r < R →
      ∃ u : ℂ, ‖u - (Real.log Real.pi : ℂ)‖ ≤ R ∧ 0 < ‖multiTermTowerU2 N P u‖ ∧
        ((S * T : ℕ) : ℝ) * Real.log (R / (2 * r)) - Real.log ‖multiTermTowerU2 N P u‖ ≤
          ((S * T : ℕ) : ℝ) * Real.log (Real.log ((S * T : ℕ) : ℝ)) := by
  rw [multiTermTowerU2_eq_multiTermTet]
  have hev := entire_infinite_order_schwarz_cap_uniform
    (differentiable_multiTermTet 2 N P)
    (multiTermTet_eventually_ge_exp_exp (by norm_num : 2 ≤ 2) hN hPN)
  obtain ⟨M_real, hM_real⟩ := eventually_atTop.mp hev
  obtain ⟨M₀, hM₀⟩ := exists_nat_ge M_real
  refine ⟨M₀, fun S T hST r hr R hR => hM_real ((S * T : ℕ) : ℝ) ?_ r hr R hR⟩
  exact hM₀.trans (by exact_mod_cast hST)

/-- **Fixed-`(S, T, r)` divergence of the Schwarz deficit to `-∞` as `R → +∞`** for every
non-polynomial `F ∈ ℂ[u, towerU 2 u] \ ℂ[u]`. -/
theorem multiTerm_towerU_schwarz_deficit_tendsto {N : ℕ} (hN : 1 ≤ N)
    {P : Fin (N + 1) → Polynomial ℂ} (hPN : P (Fin.last N) ≠ 0)
    (S T : ℕ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun R : ℝ =>
      ((S * T : ℕ) : ℝ) * Real.log (R / (2 * r)) -
        Real.log ‖multiTermTowerU2 N P ((Real.log Real.pi + R : ℝ) : ℂ)‖) atTop atBot := by
  rw [multiTermTowerU2_eq_multiTermTet]
  -- Show `log ‖F(log π + R)‖ - S*T*log(R/(2r)) → +∞`, i.e., its negation `→ -∞`
  have hneg : Tendsto (fun R : ℝ =>
      Real.log ‖multiTermTet 2 N P ((Real.log Real.pi + R : ℝ) : ℂ)‖ -
        ((S * T : ℕ) : ℝ) * Real.log (R / (2 * r))) atTop atTop := by
    have hcomp : Tendsto (fun R : ℝ =>
        Real.exp R - ((S * T : ℕ) : ℝ) * Real.log (R / (2 * r))) atTop atTop := by
      have hdiv : Tendsto (fun R : ℝ =>
          ((S * T : ℕ) : ℝ) * Real.log R / Real.exp R) atTop (nhds 0) := by
        have h1 : Tendsto (fun R : ℝ => Real.log R / R) atTop (nhds 0) := by
          simpa using tendsto_log_pow_div_id 1
        have h2 : Tendsto (fun R : ℝ => R * Real.exp (-R)) atTop (nhds 0) := by
          simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        have h3 := (h1.mul h2).const_mul ((S * T : ℕ) : ℝ)
        rw [mul_zero, mul_zero] at h3
        refine h3.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
        rw [Real.exp_neg]
        field_simp [hR.ne', (Real.exp_pos R).ne']
      have hev1 : ∀ᶠ R : ℝ in atTop,
          ((S * T : ℕ) : ℝ) * Real.log R / Real.exp R < 1 / 4 :=
        hdiv.eventually (gt_mem_nhds (by norm_num))
      have hev2 : ∀ᶠ R : ℝ in atTop,
          |((S * T : ℕ) : ℝ) * Real.log (2 * r)| / Real.exp R < 1 / 4 := by
        have h0 := (tendsto_inv_atTop_zero.comp Real.tendsto_exp_atTop).const_mul
          |((S * T : ℕ) : ℝ) * Real.log (2 * r)|
        rw [mul_zero] at h0
        simpa [div_eq_mul_inv] using h0.eventually (gt_mem_nhds (by norm_num))
      refine tendsto_atTop_mono' atTop ?_ (Real.tendsto_exp_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
      filter_upwards [eventually_gt_atTop (0 : ℝ), hev1, hev2] with R hR h1 h2
      have hepos := Real.exp_pos R
      have h1' : ((S * T : ℕ) : ℝ) * Real.log R ≤ (1 / 4 : ℝ) * Real.exp R := by
        have := (div_lt_iff₀ hepos).mp h1; linarith
      have h2' : -(((S * T : ℕ) : ℝ) * Real.log (2 * r)) ≤ (1 / 4 : ℝ) * Real.exp R := by
        have h2a := (div_lt_iff₀ hepos).mp h2
        have h2b := neg_le_abs (((S * T : ℕ) : ℝ) * Real.log (2 * r))
        linarith
      rw [Real.log_div hR.ne' (by positivity), mul_sub]
      linarith
    refine tendsto_atTop_mono' atTop ?_ hcomp
    filter_upwards [multiTermTet_eventually_ge_exp_exp (by norm_num : 2 ≤ 2) hN hPN] with R hR
    have hlog : Real.exp R ≤ Real.log ‖multiTermTet 2 N P ((Real.log Real.pi + R : ℝ) : ℂ)‖ := by
      rw [← Real.log_exp (Real.exp R)]
      exact Real.log_le_log (Real.exp_pos _) hR
    linarith
  have hneg' := Filter.tendsto_neg_atTop_atBot.comp hneg
  refine hneg'.congr fun R => by simp [Function.comp_apply]

/-- **Unexponentiated multi-point Schwarz extrapolation ceiling:**
for `F = multiTermTowerU2 N P` (`N ≥ 1`, `P_N ≠ 0`), once the total vanishing count `S * T ≥ M₀`,
for EVERY `r ≥ 1/2`, EVERY `R > 2r`, and EVERY upper bound `M` on `‖F‖` on the boundary circle
`sphere (log π) R` (matching `multipoint_schwarz_lemma`), the Schwarz extrapolation RHS
`(2r / (R - r))^(S * T) * M` satisfies
`((log (S * T))^(S * T))⁻¹ ≤ (2r / (R - r))^(S * T) * M`.
Thus no Schwarz extrapolation on any disk can achieve smallness `exp (-c S T log (S T))`. -/
theorem multiTerm_towerU_schwarz_extrapolation_wall {N : ℕ} (hN : 1 ≤ N)
    {P : Fin (N + 1) → Polynomial ℂ} (hPN : P (Fin.last N) ≠ 0) :
    ∃ M₀ : ℕ, ∀ S T : ℕ, M₀ ≤ S * T → ∀ r R M : ℝ, 1 / 2 ≤ r → 2 * r < R →
      (∀ u ∈ Metric.sphere (Real.log Real.pi : ℂ) R, ‖multiTermTowerU2 N P u‖ ≤ M) →
      ((Real.log ((S * T : ℕ) : ℝ)) ^ (S * T))⁻¹ ≤ (2 * r / (R - r)) ^ (S * T) * M := by
  obtain ⟨M₀_raw, hM₀_raw⟩ := multiTerm_towerU_schwarz_deficit hN hPN
  refine ⟨max 3 M₀_raw, fun S T hST r R M hr hR hMsph => ?_⟩
  have hST3 : 3 ≤ S * T := le_trans (le_max_left 3 M₀_raw) hST
  have hST_raw : M₀_raw ≤ S * T := le_trans (le_max_right 3 M₀_raw) hST
  obtain ⟨u, hu_ball, hfu_pos, hcap⟩ := hM₀_raw S T hST_raw r hr R hR
  have hR_pos : 0 < R := by linarith
  have hM_disc : ‖multiTermTowerU2 N P u‖ ≤ M := by
    have hu_cl : u ∈ closure (Metric.ball (Real.log Real.pi : ℂ) R) := by
      rw [closure_ball _ hR_pos.ne', Metric.mem_closedBall, dist_eq_norm]
      exact hu_ball
    exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      ((differentiable_multiTermTowerU2 N P).diffContOnCl
        (s := Metric.ball (Real.log Real.pi : ℂ) R))
      (fun z hz => hMsph z (frontier_ball_subset_sphere hz)) hu_cl
  have hM_pos : 0 < M := lt_of_lt_of_le hfu_pos hM_disc
  have hST_real : (3 : ℝ) ≤ ((S * T : ℕ) : ℝ) := by exact_mod_cast hST3
  have hlogST_pos : 0 < Real.log ((S * T : ℕ) : ℝ) := Real.log_pos (by linarith)
  have hRr_pos : 0 < R - r := by linarith
  -- Step 1: `((log (ST))^(ST))⁻¹ ≤ (2r / R)^(ST) * ‖F u‖` by exponentiating `hcap`
  have h1 : ((Real.log ((S * T : ℕ) : ℝ)) ^ (S * T))⁻¹ ≤
      (2 * r / R) ^ (S * T) * ‖multiTermTowerU2 N P u‖ := by
    have hlog_lhs : Real.log (((Real.log ((S * T : ℕ) : ℝ)) ^ (S * T))⁻¹) =
        -(((S * T : ℕ) : ℝ) * Real.log (Real.log ((S * T : ℕ) : ℝ))) := by
      rw [Real.log_inv, Real.log_pow]
    have hlog_rhs : Real.log ((2 * r / R) ^ (S * T) * ‖multiTermTowerU2 N P u‖) =
        -(((S * T : ℕ) : ℝ) * Real.log (R / (2 * r))) + Real.log ‖multiTermTowerU2 N P u‖ := by
      rw [Real.log_mul (pow_ne_zero _ (div_ne_zero (by linarith) hR_pos.ne')) hfu_pos.ne',
        Real.log_pow, Real.log_div (by linarith) hR_pos.ne', Real.log_div hR_pos.ne' (by linarith)]
      ring
    rw [← Real.exp_log (inv_pos.mpr (pow_pos hlogST_pos (S * T))),
      ← Real.exp_log (mul_pos (pow_pos (div_pos (by linarith) hR_pos) (S * T)) hfu_pos),
      hlog_lhs, hlog_rhs]
    exact Real.exp_le_exp.mpr (by linarith)
  -- Step 2: `(2r / R) ≤ (2r / (R - r))` and `‖F u‖ ≤ M`
  have h2 : (2 * r / R) ^ (S * T) * ‖multiTermTowerU2 N P u‖ ≤
      (2 * r / (R - r)) ^ (S * T) * M := by
    have hfrac : 2 * r / R ≤ 2 * r / (R - r) :=
      div_le_div_of_nonneg_left (by linarith) hRr_pos (by linarith)
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hfrac (S * T)) hM_disc
      hfu_pos.le (pow_nonneg (by positivity) (S * T))
  exact h1.trans h2

/-- Uniform Schwarz-gain deficit wall lifted to arbitrary height `h ≥ 2` (`multiTermTet h N P`). -/
theorem multiTermTet_schwarz_deficit {h N : ℕ} (hh : 2 ≤ h) (hN : 1 ≤ N)
    {P : Fin (N + 1) → Polynomial ℂ} (hPN : P (Fin.last N) ≠ 0) :
    ∃ M₀ : ℕ, ∀ S T : ℕ, M₀ ≤ S * T → ∀ r : ℝ, 1 / 2 ≤ r → ∀ R : ℝ, 2 * r < R →
      ∃ u : ℂ, ‖u - (Real.log Real.pi : ℂ)‖ ≤ R ∧ 0 < ‖multiTermTet h N P u‖ ∧
        ((S * T : ℕ) : ℝ) * Real.log (R / (2 * r)) - Real.log ‖multiTermTet h N P u‖ ≤
          ((S * T : ℕ) : ℝ) * Real.log (Real.log ((S * T : ℕ) : ℝ)) := by
  have hev := entire_infinite_order_schwarz_cap_uniform
    (differentiable_multiTermTet h N P) (multiTermTet_eventually_ge_exp_exp hh hN hPN)
  obtain ⟨M_real, hM_real⟩ := eventually_atTop.mp hev
  obtain ⟨M₀, hM₀⟩ := exists_nat_ge M_real
  refine ⟨M₀, fun S T hST r hr R hR => hM_real ((S * T : ℕ) : ℝ) ?_ r hr R hR⟩
  exact hM₀.trans (by exact_mod_cast hST)

/-- Uniform Schwarz-gain deficit wall lifted to the full 5-generator tower ring
`ℂ[u, e^u, z^z, ^3 z, ^4 z] \ ℂ[u, e^u]`. -/
theorem towerUPolyEval_schwarz_deficit (Q : MvPolynomial (Fin 5) ℂ)
    (hQ : MvPolynomial.degreeOf 2 Q ≠ 0 ∨ MvPolynomial.degreeOf 3 Q ≠ 0 ∨
      MvPolynomial.degreeOf 4 Q ≠ 0) :
    ∃ M₀ : ℕ, ∀ S T : ℕ, M₀ ≤ S * T → ∀ r : ℝ, 1 / 2 ≤ r → ∀ R : ℝ, 2 * r < R →
      ∃ u : ℂ, ‖u - (Real.log Real.pi : ℂ)‖ ≤ R ∧ 0 < ‖towerUPolyEval Q u‖ ∧
        ((S * T : ℕ) : ℝ) * Real.log (R / (2 * r)) - Real.log ‖towerUPolyEval Q u‖ ≤
          ((S * T : ℕ) : ℝ) * Real.log (Real.log ((S * T : ℕ) : ℝ)) := by
  have hev := entire_infinite_order_schwarz_cap_uniform
    (differentiable_towerUPolyEval Q) (towerUPolyEval_eventually_ge_exp_exp Q hQ)
  obtain ⟨M_real, hM_real⟩ := eventually_atTop.mp hev
  obtain ⟨M₀, hM₀⟩ := exists_nat_ge M_real
  refine ⟨M₀, fun S T hST r hr R hR => hM_real ((S * T : ℕ) : ℝ) ?_ r hr R hR⟩
  exact hM₀.trans (by exact_mod_cast hST)

/-! ## Section 7: `O3` Necessity & Finite-Order Separation Witnesses -/

/-- **O3 necessity of `N ≥ 1`:** when `N = 0`, `multiTermTowerU2 0 P u = (P 0).eval u` is a
polynomial and therefore has finite order `1` (in fact `‖F u‖ ≤ exp (A * R)` eventually for EVERY
`A > 0`). -/
theorem o3_deg_zero_finite_order (P : Fin 1 → Polynomial ℂ) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ R : ℝ in atTop, ∀ u : ℂ, ‖u - (Real.log Real.pi : ℂ)‖ ≤ R →
      ‖multiTermTowerU2 0 P u‖ ≤ Real.exp (A * R) := by
  set C : ℝ := ∑ m ∈ Finset.range ((P 0).natDegree + 1), ‖(P 0).coeff m‖
  set d : ℕ := (P 0).natDegree
  have hlim : Tendsto (fun R : ℝ =>
      C * (Real.log Real.pi + R) ^ d * Real.exp (-(A * R))) atTop (nhds 0) := by
    have hshift : Tendsto (fun R : ℝ =>
        (C * Real.exp (A * Real.log Real.pi) / A ^ d) *
          ((A * (Real.log Real.pi + R)) ^ d * Real.exp (-(A * (Real.log Real.pi + R)))))
        atTop (nhds 0) := by
      have hlin : Tendsto (fun R : ℝ => A * (Real.log Real.pi + R)) atTop atTop :=
        Tendsto.const_mul_atTop hA (tendsto_atTop_add_const_left atTop (Real.log Real.pi) tendsto_id)
      simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp hlin).const_mul
        (C * Real.exp (A * Real.log Real.pi) / A ^ d)
    refine hshift.congr' (Eventually.of_forall fun R => ?_)
    have hA_ne : A ^ d ≠ 0 := pow_ne_zero d hA.ne'
    have hexp_eq : Real.exp (A * Real.log Real.pi) * Real.exp (-(A * (Real.log Real.pi + R))) =
        Real.exp (-(A * R)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc C * Real.exp (A * Real.log Real.pi) / A ^ d *
          ((A * (Real.log Real.pi + R)) ^ d * Real.exp (-(A * (Real.log Real.pi + R))))
        = C * (Real.log Real.pi + R) ^ d *
            (Real.exp (A * Real.log Real.pi) * Real.exp (-(A * (Real.log Real.pi + R)))) := by
          rw [mul_pow]; field_simp [hA_ne]
      _ = C * (Real.log Real.pi + R) ^ d * Real.exp (-(A * R)) := by rw [hexp_eq]
  filter_upwards [eventually_ge_atTop (0 : ℝ), hlim.eventually (gt_mem_nhds zero_lt_one)] with
      R hR hlt u hu
  have hL := log_pi_pos
  have hu_norm : ‖u‖ ≤ Real.log Real.pi + R := by
    have hnormL : ‖(Real.log Real.pi : ℂ)‖ = Real.log Real.pi := by
      rw [Complex.norm_real, Real.norm_of_nonneg hL.le]
    calc ‖u‖ = ‖(u - (Real.log Real.pi : ℂ)) + (Real.log Real.pi : ℂ)‖ := by ring_nf
      _ ≤ ‖u - (Real.log Real.pi : ℂ)‖ + ‖(Real.log Real.pi : ℂ)‖ := norm_add_le _ _
      _ ≤ R + Real.log Real.pi := by rw [hnormL]; linarith
      _ = Real.log Real.pi + R := by ring
  have hpoly : ‖multiTermTowerU2 0 P u‖ ≤ C * (Real.log Real.pi + R) ^ d := by
    have heq : multiTermTowerU2 0 P u = (P 0).eval u := by
      simp [multiTermTowerU2]
    rw [heq]
    exact poly_norm_le_sum_coeffs (P 0) (by linarith [one_lt_log_pi]) hu_norm
  have hmul := mul_le_mul_of_nonneg_right hlt.le (Real.exp_pos (A * R)).le
  have hcancel : C * (Real.log Real.pi + R) ^ d * Real.exp (-(A * R)) * Real.exp (A * R) =
      C * (Real.log Real.pi + R) ^ d := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  linarith

/-- **O3 necessity of `h ≥ 2`:** at height `h = 1` (`tetU 1 u = exp u`), EVERY multi-term sum
`multiTermTet 1 N P` has finite order `≤ 1` (`‖F u‖ ≤ exp ((N + 1) * R)` eventually). -/
theorem o3_height_one_finite_order (N : ℕ) (P : Fin (N + 1) → Polynomial ℂ) :
    ∀ᶠ R : ℝ in atTop, ∀ u : ℂ, ‖u - (Real.log Real.pi : ℂ)‖ ≤ R →
      ‖multiTermTet 1 N P u‖ ≤ Real.exp (((N + 1 : ℕ) : ℝ) * R) := by
  have hev_j : ∀ j : Fin (N + 1), ∀ᶠ R : ℝ in atTop,
      ∀ u : ℂ, ‖u - (Real.log Real.pi : ℂ)‖ ≤ R →
        ‖(P j).eval u‖ ≤ (1 / ((N + 1 : ℕ) : ℝ) / Real.pi ^ N) * Real.exp R := by
    intro j
    have h0 := o3_deg_zero_finite_order (fun _ => P j) (A := (1 / 2 : ℝ)) (by norm_num)
    have hbig : ∀ᶠ R : ℝ in atTop,
        Real.exp ((1 / 2 : ℝ) * R) ≤ (1 / ((N + 1 : ℕ) : ℝ) / Real.pi ^ N) * Real.exp R := by
      have htend : Tendsto (fun R : ℝ =>
          (1 / ((N + 1 : ℕ) : ℝ) / Real.pi ^ N) * Real.exp ((1 / 2 : ℝ) * R)) atTop atTop :=
        Tendsto.const_mul_atTop (by positivity)
          (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)))
      filter_upwards [htend.eventually_ge_atTop 1] with R hR
      calc Real.exp ((1 / 2 : ℝ) * R)
          ≤ ((1 / ((N + 1 : ℕ) : ℝ) / Real.pi ^ N) * Real.exp ((1 / 2 : ℝ) * R)) *
              Real.exp ((1 / 2 : ℝ) * R) := le_mul_of_one_le_left (Real.exp_pos _).le hR
        _ = (1 / ((N + 1 : ℕ) : ℝ) / Real.pi ^ N) * Real.exp R := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    filter_upwards [h0, hbig] with R hR1 hR2 u hu
    have h1 := hR1 u hu
    have heq : multiTermTowerU2 0 (fun _ => P j) u = (P j).eval u := by
      simp [multiTermTowerU2]
    rw [heq] at h1
    exact h1.trans hR2
  have hev_all : ∀ᶠ R : ℝ in atTop, ∀ j : Fin (N + 1), ∀ u : ℂ,
      ‖u - (Real.log Real.pi : ℂ)‖ ≤ R →
      ‖(P j).eval u‖ ≤ (1 / ((N + 1 : ℕ) : ℝ) / Real.pi ^ N) * Real.exp R :=
    eventually_all.mpr hev_j
  filter_upwards [eventually_ge_atTop (0 : ℝ), hev_all] with R hR hP u hu
  have hre : u.re ≤ Real.log Real.pi + R := by
    have h1 : (u - (Real.log Real.pi : ℂ)).re ≤ ‖u - (Real.log Real.pi : ℂ)‖ :=
      Complex.re_le_norm _
    simp only [Complex.sub_re, Complex.ofReal_re] at h1
    linarith
  have hexp_u : ‖tetU 1 u‖ ≤ Real.pi * Real.exp R := by
    rw [show tetU 1 u = Complex.exp u by simp [tetU], Complex.norm_exp]
    calc Real.exp u.re ≤ Real.exp (Real.log Real.pi + R) := Real.exp_le_exp.mpr hre
      _ = Real.pi * Real.exp R := by rw [Real.exp_add, Real.exp_log Real.pi_pos]
  have hpi_exp_ge_one : 1 ≤ Real.pi * Real.exp R := (one_lt_pi_mul_exp hR).le
  unfold multiTermTet
  calc ‖∑ j : Fin (N + 1), (P j).eval u * (tetU 1 u) ^ j.1‖
      ≤ ∑ j : Fin (N + 1), ‖(P j).eval u‖ * ‖tetU 1 u‖ ^ j.1 := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul, norm_pow]
    _ ≤ ∑ _j : Fin (N + 1),
          ((1 / ((N + 1 : ℕ) : ℝ) / Real.pi ^ N) * Real.exp R) * (Real.pi * Real.exp R) ^ N := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hjN : j.1 ≤ N := Nat.lt_succ_iff.mp j.2
        have hpow : ‖tetU 1 u‖ ^ j.1 ≤ (Real.pi * Real.exp R) ^ N :=
          (pow_le_pow_left₀ (norm_nonneg _) hexp_u j.1).trans (pow_le_pow_right₀ hpi_exp_ge_one hjN)
        exact mul_le_mul (hP j u hu) hpow (pow_nonneg (norm_nonneg _) j.1) (by positivity)
    _ = ((N + 1 : ℕ) : ℝ) * (((1 / ((N + 1 : ℕ) : ℝ) / Real.pi ^ N) * Real.exp R) *
          (Real.pi * Real.exp R) ^ N) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = Real.exp (((N + 1 : ℕ) : ℝ) * R) := by
        have hN1_ne : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hpiN_ne : Real.pi ^ N ≠ 0 := pow_ne_zero N Real.pi_ne_zero
        rw [mul_pow, ← Real.exp_nat_mul]
        calc ((N + 1 : ℕ) : ℝ) *
              (1 / ((N + 1 : ℕ) : ℝ) / Real.pi ^ N * Real.exp R *
                (Real.pi ^ N * Real.exp ((N : ℝ) * R)))
            = Real.exp R * Real.exp ((N : ℝ) * R) := by field_simp [hN1_ne, hpiN_ne]
          _ = Real.exp (((N + 1 : ℕ) : ℝ) * R) := by
              rw [← Real.exp_add]; congr 1; push_cast; ring

/-- **O3 exact dichotomy on `ℂ[u, e^u, z^z, ^3 z, ^4 z]`:**
if `Q : MvPolynomial (Fin 5) ℂ` has degree `0` in `X 2, X 3, X 4`, then `towerUPolyEval Q` has
finite order `≤ 1`: `∃ A : ℝ, ∀ᶠ R, ∀ u ∈ closedBall (log π) R, ‖towerUPolyEval Q u‖ ≤ exp (A * R)`. -/
theorem o3_two_var_towerU_finite_order (Q : MvPolynomial (Fin 5) ℂ)
    (h2 : MvPolynomial.degreeOf 2 Q = 0)
    (h3 : MvPolynomial.degreeOf 3 Q = 0)
    (h4 : MvPolynomial.degreeOf 4 Q = 0) :
    ∃ A : ℝ, ∀ᶠ R : ℝ in atTop, ∀ u : ℂ, ‖u - (Real.log Real.pi : ℂ)‖ ≤ R →
      ‖towerUPolyEval Q u‖ ≤ Real.exp (A * R) := by
  -- Every monomial `m ∈ Q.support` has `m 2 = m 3 = m 4 = 0`, so `eval Q u` is bounded by
  -- `C * (log π + R)^D * (π e^R)^E ≤ exp ((E + 1) * R)` for large `R`.
  have hm_zero : ∀ m ∈ Q.support, m 2 = 0 ∧ m 3 = 0 ∧ m 4 = 0 := by
    intro m hm
    refine ⟨?_, ?_, ?_⟩
    · have hle : m 2 ≤ MvPolynomial.degreeOf 2 Q := MvPolynomial.monomial_le_degreeOf 2 hm
      omega
    · have hle : m 3 ≤ MvPolynomial.degreeOf 3 Q := MvPolynomial.monomial_le_degreeOf 3 hm
      omega
    · have hle : m 4 ≤ MvPolynomial.degreeOf 4 Q := MvPolynomial.monomial_le_degreeOf 4 hm
      omega
  set D : ℕ := MvPolynomial.degreeOf 0 Q
  set E : ℕ := MvPolynomial.degreeOf 1 Q
  set C : ℝ := ∑ m ∈ Q.support, ‖Q.coeff m‖
  refine ⟨((E + 1 : ℕ) : ℝ), ?_⟩
  have hpoly_ev : ∀ᶠ R : ℝ in atTop,
      C * Real.pi ^ E * (Real.log Real.pi + R) ^ D ≤ Real.exp R := by
    have hlim : Tendsto (fun R : ℝ =>
        (C * Real.pi ^ E * Real.exp (Real.log Real.pi)) *
          ((Real.log Real.pi + R) ^ D * Real.exp (-(Real.log Real.pi + R)))) atTop (nhds 0) := by
      have hlin : Tendsto (fun R : ℝ => Real.log Real.pi + R) atTop atTop :=
        tendsto_atTop_add_const_left atTop (Real.log Real.pi) tendsto_id
      simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero D).comp hlin).const_mul
        (C * Real.pi ^ E * Real.exp (Real.log Real.pi))
    filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one)] with R hlt
    have hexp_eq : Real.exp (Real.log Real.pi) * Real.exp (-(Real.log Real.pi + R)) =
        Real.exp (-R) := by
      rw [← Real.exp_add]; congr 1; ring
    have h1 : C * Real.pi ^ E * (Real.log Real.pi + R) ^ D * Real.exp (-R) < 1 := by
      calc C * Real.pi ^ E * (Real.log Real.pi + R) ^ D * Real.exp (-R)
          = C * Real.pi ^ E * Real.exp (Real.log Real.pi) *
              ((Real.log Real.pi + R) ^ D * Real.exp (-(Real.log Real.pi + R))) := by
            rw [← hexp_eq]; ring
        _ < 1 := hlt
    have h2 := mul_le_mul_of_nonneg_right h1.le (Real.exp_pos R).le
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h2
    linarith
  filter_upwards [eventually_ge_atTop (0 : ℝ), hpoly_ev] with R hR hC_le u hu
  have hL := log_pi_pos
  have hu_norm : ‖u‖ ≤ Real.log Real.pi + R := by
    have hnormL : ‖(Real.log Real.pi : ℂ)‖ = Real.log Real.pi := by
      rw [Complex.norm_real, Real.norm_of_nonneg hL.le]
    calc ‖u‖ = ‖(u - (Real.log Real.pi : ℂ)) + (Real.log Real.pi : ℂ)‖ := by ring_nf
      _ ≤ ‖u - (Real.log Real.pi : ℂ)‖ + ‖(Real.log Real.pi : ℂ)‖ := norm_add_le _ _
      _ ≤ R + Real.log Real.pi := by rw [hnormL]; linarith
      _ = Real.log Real.pi + R := by ring
  have hre : u.re ≤ Real.log Real.pi + R := by
    have h1 : (u - (Real.log Real.pi : ℂ)).re ≤ ‖u - (Real.log Real.pi : ℂ)‖ :=
      Complex.re_le_norm _
    simp only [Complex.sub_re, Complex.ofReal_re] at h1
    linarith
  have hexp_u : ‖towerU 1 u‖ ≤ Real.pi * Real.exp R := by
    rw [towerU_one_apply, Complex.norm_exp]
    calc Real.exp u.re ≤ Real.exp (Real.log Real.pi + R) := Real.exp_le_exp.mpr hre
      _ = Real.pi * Real.exp R := by rw [Real.exp_add, Real.exp_log Real.pi_pos]
  have hu1 : 1 ≤ Real.log Real.pi + R := by linarith [one_lt_log_pi]
  have hpi1 : 1 ≤ Real.pi * Real.exp R := (one_lt_pi_mul_exp hR).le
  unfold towerUPolyEval
  rw [MvPolynomial.eval_eq']
  calc ‖∑ m ∈ Q.support, Q.coeff m * ∏ i : Fin 5, (towerU i u) ^ m i‖
      ≤ ∑ m ∈ Q.support, ‖Q.coeff m‖ * ∏ i : Fin 5, ‖towerU i u‖ ^ m i := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
        rw [norm_mul, norm_prod]
        refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (norm_nonneg _)
        exact Finset.prod_congr rfl fun i _ => norm_pow _ _
    _ ≤ ∑ m ∈ Q.support, ‖Q.coeff m‖ *
          ((Real.log Real.pi + R) ^ D * (Real.pi * Real.exp R) ^ E) := by
        refine Finset.sum_le_sum fun m hm => ?_
        obtain ⟨hm2, hm3, hm4⟩ := hm_zero m hm
        have hm0 : m 0 ≤ D := MvPolynomial.monomial_le_degreeOf 0 hm
        have hm1 : m 1 ≤ E := MvPolynomial.monomial_le_degreeOf 1 hm
        have hprod_eq : ∏ i : Fin 5, ‖towerU i u‖ ^ m i = ‖u‖ ^ m 0 * ‖towerU 1 u‖ ^ m 1 := by
          rw [Fin.prod_univ_five, hm2, hm3, hm4]
          simp [towerU_zero_apply]
        rw [hprod_eq]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact mul_le_mul
          ((pow_le_pow_left₀ (norm_nonneg u) hu_norm (m 0)).trans (pow_le_pow_right₀ hu1 hm0))
          ((pow_le_pow_left₀ (norm_nonneg _) hexp_u (m 1)).trans (pow_le_pow_right₀ hpi1 hm1))
          (pow_nonneg (norm_nonneg _) _) (pow_nonneg (by linarith) D)
    _ = C * Real.pi ^ E * (Real.log Real.pi + R) ^ D * Real.exp ((E : ℝ) * R) := by
        rw [← Finset.sum_mul, mul_pow, ← Real.exp_nat_mul]
        ring
    _ ≤ Real.exp R * Real.exp ((E : ℝ) * R) :=
        mul_le_mul_of_nonneg_right hC_le (Real.exp_pos _).le
    _ = Real.exp (((E + 1 : ℕ) : ℝ) * R) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring

/-- **O3 order-sensitivity of the Cauchy-ratio wall against EVERY finite order `k ≥ 1`:**
for ANY finite order `k ≥ 1`, `C, A : ℝ`, and ANY function `G : ℂ → ℂ` with
`‖G u‖ ≤ C * exp (A * R^k)` on `closedBall (log π) R` (`R ≥ 1`), eventually in `T : ℕ` there
EXISTS a radius `R > 0` (namely `R = T^(1 / k)`) where EVERY `u ∈ closedBall (log π) R` strictly
beats the infinite-order wall: `T! * ‖G u‖ < (T / (e log T))^T * R^T`. -/
theorem o3_finite_order_beats_cauchy_wall {k : ℕ} (hk : 1 ≤ k) (C A : ℝ)
    {G : ℂ → ℂ}
    (hG : ∀ R : ℝ, 1 ≤ R → ∀ u : ℂ, ‖u - (Real.log Real.pi : ℂ)‖ ≤ R →
      ‖G u‖ ≤ C * Real.exp (A * R ^ k)) :
    ∀ᶠ T : ℕ in atTop, ∃ R : ℝ, 0 < R ∧ ∀ u : ℂ, ‖u - (Real.log Real.pi : ℂ)‖ ≤ R →
      (T.factorial : ℝ) * ‖G u‖ < ((T : ℝ) / (Real.exp 1 * Real.log T)) ^ T * R ^ T := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  -- Key limit: `log T / T^(1/k) → 0` as `T → ∞`
  have hlim : Tendsto (fun T : ℕ =>
      (Real.exp (A + 1) * Real.log (T : ℝ)) / ((T : ℝ) ^ ((1 : ℝ) / (k : ℝ)))) atTop (nhds 0) := by
    have hlog_pow : Tendsto (fun x : ℝ => Real.log x / x ^ ((1 : ℝ) / (k : ℝ))) atTop (nhds 0) := by
      have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have hr : Tendsto (fun x : ℝ => x ^ ((1 : ℝ) / (k : ℝ))) atTop atTop :=
        tendsto_rpow_atTop (div_pos one_pos hk_pos)
      have h2 := (h1.comp hr).const_mul (k : ℝ)
      rw [mul_zero] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      simp only [Function.comp_apply, pow_one, one_mul, add_zero]
      rw [Real.log_rpow hx]
      field_simp [hk_pos.ne']
    simpa [mul_div_assoc] using (hlog_pow.comp tendsto_natCast_atTop_atTop).const_mul
      (Real.exp (A + 1))
  have hC_ev : ∀ᶠ T : ℕ in atTop, C < (2 : ℝ) ^ T :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_gt_atTop C
  have hratio_ev : ∀ᶠ T : ℕ in atTop,
      (Real.exp (A + 1) * Real.log (T : ℝ)) / ((T : ℝ) ^ ((1 : ℝ) / (k : ℝ))) < 1 / 2 :=
    hlim.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [eventually_ge_atTop 3, hC_ev, hratio_ev] with T hT3 hC2 hrat
  have hT3' : (3 : ℝ) ≤ T := by exact_mod_cast hT3
  have hT_pos : (0 : ℝ) < T := by linarith
  have hlogT_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by linarith)
  set R : ℝ := (T : ℝ) ^ ((1 : ℝ) / (k : ℝ))
  have hR_ge_one : 1 ≤ R := Real.one_le_rpow (by linarith) (div_nonneg zero_le_one hk_pos.le)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge_one
  have hRk : R ^ k = (T : ℝ) := by
    rw [← Real.rpow_natCast R k]
    dsimp [R]
    rw [← Real.rpow_mul hT_pos.le, one_div_mul_cancel hk_pos.ne', Real.rpow_one]
  refine ⟨R, hR_pos, fun u hu => ?_⟩
  have hGu : ‖G u‖ ≤ C * Real.exp (A * (T : ℝ)) := by
    simpa [hRk] using hG R hR_ge_one u hu
  have hfac_le : (T.factorial : ℝ) ≤ (T : ℝ) ^ T := by exact_mod_cast Nat.factorial_le_pow T
  have hbase_le : Real.exp (A + 1) * Real.log (T : ℝ) ≤ (1 / 2 : ℝ) * R := by
    have := (div_lt_iff₀ hR_pos).mp hrat
    linarith
  have hbase_pow : (Real.exp (A + 1) * Real.log (T : ℝ)) ^ T ≤ ((1 / 2 : ℝ) * R) ^ T :=
    pow_le_pow_left₀ (by positivity) hbase_le T
  have hAT_eq : Real.exp (A * (T : ℝ)) * (Real.exp 1 * Real.log (T : ℝ)) ^ T =
      (Real.exp (A + 1) * Real.log (T : ℝ)) ^ T := by
    rw [mul_pow, mul_pow, ← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 2
    ring
  have hden_pos : 0 < (Real.exp 1 * Real.log (T : ℝ)) ^ T := by positivity
  calc (T.factorial : ℝ) * ‖G u‖
      ≤ (T : ℝ) ^ T * (C * Real.exp (A * (T : ℝ))) :=
        mul_le_mul hfac_le hGu (norm_nonneg _) (by positivity)
    _ < (T : ℝ) ^ T * ((2 : ℝ) ^ T * Real.exp (A * (T : ℝ))) := by
        refine mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hC2 (Real.exp_pos _)) (by positivity)
    _ ≤ ((T : ℝ) / (Real.exp 1 * Real.log T)) ^ T * R ^ T := by
        rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hden_pos]
        have hlhs : (T : ℝ) ^ T * ((2 : ℝ) ^ T * Real.exp (A * (T : ℝ))) *
            (Real.exp 1 * Real.log (T : ℝ)) ^ T =
            (T : ℝ) ^ T * (2 : ℝ) ^ T * (Real.exp (A + 1) * Real.log (T : ℝ)) ^ T := by
          rw [← hAT_eq]; ring
        have hrhs : (T : ℝ) ^ T * (2 : ℝ) ^ T * ((1 / 2 : ℝ) * R) ^ T = (T : ℝ) ^ T * R ^ T := by
          rw [mul_pow, ← mul_assoc, mul_assoc ((T : ℝ) ^ T), ← mul_pow]
          norm_num
        rw [hlhs, ← hrhs]
        exact mul_le_mul_of_nonneg_left hbase_pow (by positivity)

/-- **O3 order-sensitivity of the Schwarz-gain cap against EVERY finite order `k ≥ 1`:**
for ANY finite order `k ≥ 1`, `C ≥ 1`, `A > 0`, and ANY `G : ℂ → ℂ` with
`‖G u‖ ≤ C * exp (A * R^k)` on `closedBall (log π) R` (`R ≥ 1`), eventually in `M` there EXISTS
a radius `R > 1` (so `r = 1/2`, `2r = 1`, `2r < R`) such that EVERY `u ∈ closedBall (log π) R`
strictly EXCEEDS the infinite-order Schwarz cap: `M * log (log M) < M * log R - log ‖G u‖`. -/
theorem o3_finite_order_beats_schwarz_cap {k : ℕ} (hk : 1 ≤ k) {C A : ℝ} (hC : 1 ≤ C) (hA : 0 < A)
    {G : ℂ → ℂ}
    (hG : ∀ R : ℝ, 1 ≤ R → ∀ u : ℂ, ‖u - (Real.log Real.pi : ℂ)‖ ≤ R →
      ‖G u‖ ≤ C * Real.exp (A * R ^ k)) :
    ∀ᶠ M : ℝ in atTop, ∃ R : ℝ, 1 < R ∧ ∀ u : ℂ, ‖u - (Real.log Real.pi : ℂ)‖ ≤ R →
      M * Real.log (Real.log M) < M * Real.log R - Real.log ‖G u‖ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hloglog : Tendsto (fun M : ℝ => Real.log (Real.log M) / Real.log M) atTop (nhds 0) :=
    (by simpa using tendsto_log_pow_div_id 1 : Tendsto (fun y : ℝ => Real.log y / y) atTop (nhds 0)).comp
      Real.tendsto_log_atTop
  have hconst_div : Tendsto (fun M : ℝ =>
      (Real.log A / (k : ℝ) + 1 + Real.log C / M) / Real.log M) atTop (nhds 0) := by
    have hnum : Tendsto (fun M : ℝ => Real.log A / (k : ℝ) + 1 + Real.log C / M)
        atTop (nhds (Real.log A / (k : ℝ) + 1 + 0)) := by
      refine Tendsto.add tendsto_const_nhds ?_
      have h0 : Tendsto (fun M : ℝ => Real.log C * M⁻¹) atTop (nhds 0) := by
        simpa using tendsto_inv_atTop_zero.const_mul (Real.log C)
      exact h0.congr fun M => (div_eq_mul_inv (Real.log C) M).symm
    have hinv : Tendsto (fun M : ℝ => (Real.log M)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
    simpa [div_eq_mul_inv] using hnum.mul hinv
  have hsum_zero : Tendsto (fun M : ℝ =>
      Real.log (Real.log M) / Real.log M +
        (Real.log A / (k : ℝ) + 1 + Real.log C / M) / Real.log M) atTop (nhds 0) := by
    simpa using hloglog.add hconst_div
  have hev_lt : ∀ᶠ M : ℝ in atTop,
      Real.log (Real.log M) / Real.log M +
        (Real.log A / (k : ℝ) + 1 + Real.log C / M) / Real.log M < 1 / (k : ℝ) :=
    hsum_zero.eventually (gt_mem_nhds (div_pos one_pos hk_pos))
  filter_upwards [eventually_gt_atTop (max (Real.exp 1) (2 * A)), hev_lt] with M hM hlt
  have hMe : Real.exp 1 < M := lt_of_le_of_lt (le_max_left _ _) hM
  have hM2A : 2 * A < M := lt_of_le_of_lt (le_max_right _ _) hM
  have hM_pos : 0 < M := lt_trans (Real.exp_pos 1) hMe
  have hlogM_pos : 0 < Real.log M := lt_trans zero_lt_one ((Real.lt_log_iff_exp_lt hM_pos).mpr hMe)
  have hMA_gt_one : 1 < M / A := by rw [one_lt_div hA]; linarith
  set R : ℝ := (M / A) ^ ((1 : ℝ) / (k : ℝ))
  have hR_gt_one : 1 < R := Real.one_lt_rpow hMA_gt_one (div_pos one_pos hk_pos)
  have hRk : R ^ k = M / A := by
    rw [← Real.rpow_natCast R k]
    dsimp [R]
    rw [← Real.rpow_mul (div_pos hM_pos hA).le, one_div_mul_cancel hk_pos.ne', Real.rpow_one]
  refine ⟨R, hR_gt_one, fun u hu => ?_⟩
  have hGu : ‖G u‖ ≤ C * Real.exp M := by
    have h1 := hG R hR_gt_one.le u hu
    rw [hRk, mul_div_cancel₀ M hA.ne'] at h1
    exact h1
  have hlogGu : Real.log ‖G u‖ ≤ Real.log C + M := by
    by_cases h0 : ‖G u‖ = 0
    · rw [h0, Real.log_zero]
      linarith [Real.log_nonneg hC]
    · have hpos : 0 < ‖G u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      calc Real.log ‖G u‖ ≤ Real.log (C * Real.exp M) := Real.log_le_log hpos hGu
        _ = Real.log C + M := by
            rw [Real.log_mul (by linarith) (Real.exp_ne_zero M), Real.log_exp]
  have hlogR : Real.log R = (Real.log M - Real.log A) / (k : ℝ) := by
    dsimp [R]
    rw [Real.log_rpow (div_pos hM_pos hA), Real.log_div hM_pos.ne' hA.ne']
    ring
  have hineq1 : Real.log (Real.log M) + Real.log A / (k : ℝ) + 1 + Real.log C / M <
      Real.log M / (k : ℝ) := by
    have hmul := mul_lt_mul_of_pos_right hlt hlogM_pos
    rw [add_mul, div_mul_cancel₀ _ hlogM_pos.ne', div_mul_cancel₀ _ hlogM_pos.ne'] at hmul
    linarith [show (1 : ℝ) / (k : ℝ) * Real.log M = Real.log M / (k : ℝ) by ring]
  have hineq2 := mul_lt_mul_of_pos_left hineq1 hM_pos
  have hM_mul : M * (Real.log (Real.log M) + Real.log A / (k : ℝ) + 1 + Real.log C / M) =
      M * Real.log (Real.log M) + M * (Real.log A / (k : ℝ)) + M + Real.log C := by
    field_simp [hM_pos.ne']
  have hM_rhs : M * (Real.log M / (k : ℝ)) - M * (Real.log A / (k : ℝ)) = M * Real.log R := by
    rw [hlogR]; ring
  linarith

/-- **Direct Cauchy-ratio separation between multi-term `z^z` sums and EVERY finite-order function:**
for any `N ≥ 1`, `P_N ≠ 0`, and any finite-order function `G` of order `k ≥ 1` (`‖G u‖ ≤ C exp(A R^k)`),
eventually in `T` there is a radius `R_G > 0` where `T! * ‖G v‖ / R_G^T` for EVERY `v ∈ closedBall (log π) R_G`
is strictly smaller than `T! * ‖multiTermTowerU2 N P u‖ / R^T` at some `u ∈ closedBall (log π) R`,
simultaneously for ALL `R > 0`. -/
theorem o3_multiTerm_separates_all_finite_orders {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k)
    {P : Fin (N + 1) → Polynomial ℂ} (hPN : P (Fin.last N) ≠ 0) (C A : ℝ) {G : ℂ → ℂ}
    (hG : ∀ R : ℝ, 1 ≤ R → ∀ u : ℂ, ‖u - (Real.log Real.pi : ℂ)‖ ≤ R →
      ‖G u‖ ≤ C * Real.exp (A * R ^ k)) :
    ∀ᶠ T : ℕ in atTop, ∃ R_G : ℝ, 0 < R_G ∧
      ∀ v : ℂ, ‖v - (Real.log Real.pi : ℂ)‖ ≤ R_G →
      ∀ R : ℝ, 0 < R →
      ∃ u : ℂ, ‖u - (Real.log Real.pi : ℂ)‖ ≤ R ∧
        (T.factorial : ℝ) * ‖G v‖ / R_G ^ T <
          (T.factorial : ℝ) * ‖multiTermTowerU2 N P u‖ / R ^ T := by
  filter_upwards [multiTerm_towerU_growth_wall_uniform hN hPN,
    o3_finite_order_beats_cauchy_wall hk C A hG] with T hwall hfin
  obtain ⟨R_G, hRG_pos, hRG_lt⟩ := hfin
  refine ⟨R_G, hRG_pos, fun v hv R hR => ?_⟩
  obtain ⟨u, hu_ball, hu_ge⟩ := hwall R hR
  refine ⟨u, hu_ball, ?_⟩
  have h1 : (T.factorial : ℝ) * ‖G v‖ / R_G ^ T < ((T : ℝ) / (Real.exp 1 * Real.log T)) ^ T := by
    rw [div_lt_iff₀ (pow_pos hRG_pos T)]
    exact hRG_lt v hv
  have h2 : ((T : ℝ) / (Real.exp 1 * Real.log T)) ^ T ≤
      (T.factorial : ℝ) * ‖multiTermTowerU2 N P u‖ / R ^ T := by
    rw [le_div_iff₀ (pow_pos hR T)]
    exact hu_ge
  exact lt_of_lt_of_le h1 h2

end PiTower.IteratedExpGrowthWallClosure
