import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.NormNum.Prime
import PiTower.Verified.FrozenRound5
import PiTower.Verified.FrozenRound4Check
import PiTower.Verified.BarrierModelsSatisfyAil
import PiTower.Verified.BarrierSchanuelDefectAndEulerGs

/-!
# R6.M2a: rational-base height-4 towers, super-roots, and Galois branches inside Lock 1
(`PiTower.Verified.MoonshotRationalTowerGaloisAndBounds`)

Round 6 moonshot track `R6.M2a` (search space M2, deliverable row `R6.M1`). Every statement is
about the frozen Round 5 definition `PiTower.FrozenRound5.tetration`. The frozen targets
`T_R5_4a` (a positive rational `r` with `^4 r ∈ ℤ` is an integer) and `T_R5_4b`
(`^4(22/7) ∉ ℤ`) stay OPEN: nothing here proves either of them. The module proves exact
reductions of them, the unconditional regimes around them, the exact algebraic structure of
`^2(a/p)`, and a negative result on multi-branch Galois coupling.

## §0–§2 Sub-unit regime, monotonicity, real super-roots, exact reductions

* `tetration_mem_Ioo_of_lt_one`, `tetration_not_int_of_lt_one`, `tetration_four_sub_unit`,
  `rat_tetration_four_not_int_of_lt_one`: for every real `0 < x < 1` and every height `h ≥ 1`,
  `0 < ^h x < 1`, so `^h x ∉ ℤ` (all rationals in `(0, 1)` at once).
* `tetration_strictMonoOn_Ici_one`, `tetration_injOn_Ici_one`, `continuousOn_tetration_Ioi_zero`,
  `existsUnique_superRoot`: for every height `h ≥ 1`, `x ↦ ^h x` is strictly increasing and
  injective on `[1, ∞)`, and every real `y ≥ 1` has exactly one `h`-th super-root `t ≥ 1`.
* `superRoot h y` (a total definition, `sSup {t ≥ 1 | ^h t ≤ y}`), `superRoot4 N`,
  `superRoot_spec`, `superRoot_eq_of_tetration_eq`, `eq_superRoot_of_pos` (uniqueness among all
  positive bases), `superRoot4_strictMonoOn`, `tetration_four_int_iff_eq_superRoot4`
  (for `x > 1`: `^4 x ∈ ℤ ↔ x = t_N` for some `N ≥ 2`).
* `T_R5_4a_iff_superRoot4_irrational` (unfolded twin `rational_tower_iff_superRoot4_irrational`):
  `T_R5_4a ↔ ∀ N ≥ 2, (∀ m : ℕ, ^4 m ≠ N) → Irrational (superRoot4 N)`.
  `T_R5_4a_iff_gt_one` (twin `rational_tower_iff_gt_one`): `T_R5_4a` is equivalent to its
  `1 < r` half. `T_R5_4b_iff_superRoot4_ne`: `T_R5_4b ↔ ∀ N, superRoot4 N ≠ 22/7`.

## §3 Certified height-4 brackets for rational bases `r > 1`

A bracket `k < ^4 x < k + 1` is reduced by `tetration_four_lt_of_cert` and
`lt_tetration_four_of_cert` to three comparisons of natural powers of rationals, which
`norm_num` evaluates in exact arithmetic (kernel-checked, no floating point).

| base | bracket | value (for orientation only) |
|---|---|---|
| every real `1 < x ≤ 13/9` (so `4/3`, `5/4`) | `(1, 2)` | |
| every real `29/20 ≤ x ≤ 39/25` | `(2, 3)` | |
| `3/2` | `(2, 3)` | `2.349` |
| `8/5` | `(3, 4)` | `3.574` |
| `5/3` | `(5, 6)` | `5.423` |
| `7/4` | `(11, 12)` | `11.980` |
| `9/5` | `(24, 25)` | `24.428` |
| `11/6` | `(45, 46)` | `45.714` |

`tetration_four_bracket_of_mem_Icc` transfers brackets at two rational endpoints to every real
base in between (monotonicity). `superRoot4_two_mem_Ioo` localizes the first super-root,
`13/9 < t_2 < 29/20`; `farey_gap_den_ge` (a rational strictly between Farey neighbours `a/b`,
`c/d` has denominator `≥ b + d`) then gives `den_ge_of_tetration_four_eq_two`: a positive rational
solution of `^4 r = 2` has denominator at least `29`.

### §3c Certificate checker and Farey ladder (bounded-height regime)

`Cert` packages a certificate as seven natural numbers; `Cert.UpperOK` and `Cert.LowerOK` are
decidable natural-number conditions (the three power comparisons, cleared of denominators), with
soundness theorems `tetration_lt_of_upperOK` and `lt_tetration_of_lowerOK`. `Gap`,
`ladderCheck` and `exists_gap_of_ladder` chain certificates along a ladder of Farey gaps: between
two consecutive gaps the tower is trapped between consecutive integers.

The data `fareyLadder` consists of 44 gaps around the super-roots `t_2, …, t_45`; the endpoints
of each gap are the neighbours of `t_N` in the Farey sequence of order `20000`.
`fareyLadder_check` evaluates the whole check by `decide` (264 comparisons of natural powers,
exponents up to `471073`; the kernel recomputes them on natural-number literals).
* `exists_fareyGap_of_tetration_four_int`: a real `1 < x ≤ 11/6` with `^4 x ∈ ℤ` lies in one of
  the 44 gaps.
* `den_ge_of_tetration_four_int`, `rat_tetration_four_not_int_of_den_le`,
  `rational_tower_bounded_height`: a rational `1 < r ≤ 11/6` with `^4 r ∈ ℤ` has denominator at
  least `20028`. So the statement of `T_R5_4a` holds for every positive rational `r ≤ 11/6` with
  denominator at most `20000`.
* Isolated brackets by the same checker: `19/10 → (281, 282)`, and above the integer base `2`:
  `201/100 → (155224, 155225)`, `41/20 → (12865825, 12865826)`.

How high the method goes: the hand-written chains stop at `11/6`; the checker reaches
`^4(41/20) ≈ 1.29 * 10^7` (exponents up to `407063` there, up to `471073` in the ladder). An exact certificate for `21/10`
(`^4 ≈ 8.49 * 10^10`, exponents up to `33463573`) was found and verified outside Lean with
`gmpy2`, but the Lean kernel refuses the `Nat.pow` (the result exceeds its default numeral-size
limit), so it is not included. The certificate shape needs exponents of the size of `^4 r`, so
`5/2` (`^4` has about `3400` digits) and `22/7` (about `7.6 * 10^17` digits) are out of reach.
`^4 2 = 65536` is an integer.

## §4 Exact radical structure of `^2(a/p)` for a prime denominator

For a prime `p` and `a > 0` coprime to `p`:
* `padicValRat_div_prime_pow`, `pow_ne_div_prime_pow`: `v_p((a/p)^a) = -a`, so `(a/p)^a` has no
  rational `p`-th root.
* `irreducible_X_pow_sub_C_div_prime`: `X^p - (a/p)^a` is irreducible over `ℚ` (Mathlib's
  prime-degree criterion `irreducible_X_pow_sub_C_iff_of_prime`).
* `minpoly_tetration_two_div_prime`, `natDegree_minpoly_tetration_two_div_prime`,
  `finrank_adjoin_tetration_two_div_prime`, `irrational_tetration_two_div_prime`:
  `[ℚ(^2(a/p)) : ℚ] = p`. `minpoly_tetration_two_22_div_7`: degree `7` for `22/7`.
* `eisenstein_generator_pow`: with `u a + v p = 1` and `α^p = (a/p)^a`, the element
  `γ = a (α^u (a/p)^v)⁻¹` has `γ^p = a^(p-1) p`; `isEisensteinAt_X_pow_sub_C` and
  `irreducible_X_pow_sub_C_eisenstein`: `X^p - a^(p-1) p` is Eisenstein at `p`, hence irreducible
  over `ℚ` (a second, independent route to the degree).

## §5 Multi-branch Galois torus law

* `sum_galois_conjugates_eq_zero`, `prod_exp_galois_branches_eq_one`: for a primitive `p`-th
  root of unity `ζ` (`p ≥ 2`), `∑_{j<p} ζ^j β = 0` and `∏_{j<p} exp(ζ^j β L) = 1`.
* `galoisBranch r ζ j = exp(ζ^j * ^2 r * log r)`: `galoisBranch_zero` (`γ_0 = ^3 r`),
  `prod_galoisBranch_eq_one`, `norm_galoisBranch` (`‖γ_j‖ = (^3 r)^(Re ζ^j)`),
  `aroots_minpoly_tetration_two_div_prime` (the branch exponents `ζ^j * ^2(a/p)` are exactly the
  complex roots of the minimal polynomial), `tetration_four_eq_exp_inv_prod_branches`
  (`^4 r = exp((∏_{0<j<p} γ_j)⁻¹ log r)`), `galois_branches_22_div_7`.
* `prod_exp_geom_eq_one`, `prod_exp_primitiveRoot_eq_one`: the torus law holds in every
  exponential ring `E : K → Kˣ`; only `E (x + y) = E x * E y` is used.

## §6–§7 Step-1 result: multi-branch Galois coupling stays inside Lock 1 (negative result)

Question of the brief: does coupling the `b` Galois-conjugate exponentials
`γ_j = (a/b)^(ζ^j * ^2(a/b))` with `^4(a/b) = N` change the Schanuel-type dimension count, or does
the unordered barrier field of `FrozenRound4.T_R4_1b` accommodate all branches?

Answer: it accommodates all of them. The torus law is the `E`-image of the `ℚ`-linear relation
`∑ ζ^j β = 0`, so it adds one linear relation and one multiplicative relation at the same time and
the count does not move.
* `barrier_realizes_galois_branches`: for every non-integer rational `r > 1` and `N ≥ 2` the
  `R4.1b` field satisfies, in ONE model, `^4_lam r = N`, the torus law for every root of unity,
  defect `0` on every finite-dimensional space of algebraic multiples of `lam = log r` (subspace
  and tuple form, written out in the statement; all branch exponents lie on this line), defect `1`
  globally, and failure of defect `0`. `barrier_schanuelOnAlgebraicLine` restates the subspace
  clause with the named predicate `SchanuelOnAlgebraicLine K E lam`.
* `barrier_galois_branches_free`, `barrier_22_div_7_galois_branches_free`: for a prime `p` and
  `a > p` coprime to `p`, in such a model the `p` elements `lam, γ_0, …, γ_{p-2}` generate a field
  of transcendence degree exactly `p` over `ℚ̄` (the last branch is fixed by the torus law). Uses
  `linearIndependent_cons_one_conjugates` (`1, β, ζβ, …, ζ^(p-2) β` are `ℚ`-independent since `β`
  has degree `p` and `[ℚ(ζ_p):ℚ] = p - 1`).

So an argument that uses only the exponential-field structure of the branches, the torus law,
and transcendence-degree counts on algebraic multiples of `log r` cannot refute `^4 r ∈ ℤ`.
That the defect is exactly `1` is a statement about the barrier model; for `(ℂ, exp)` only the
upper bound on the transcendence degree under the hypothesis `^4 r = N` is known. Not done: the
brief also asked for a Laurent / Philippon interpolation-determinant parameter count on the
multi-branch group; no such count was computed, the question is answered through the barrier
model only.

Scratch exploration (Python, not committed, run 2026-11-29 before the Lean proofs): at 80 digits
`|∏ γ_j - 1| < 4 * 10^-79` for `r = 3/2, 4/3, 7/5, 22/7`; PSLQ probes at `r = 4/3` returned only
`|γ_1| = |γ_2|` and `γ_0 |γ_1|^2 = 1`. The dimension table printed by that script was computed
from the formulas `dim = p + 1`, `trdeg ≤ p`, so it is an illustration, not evidence; the
evidence is the two Lean theorems above.

## §8 O3 hypothesis-necessity witnesses

`o3_tetration_one_four` (`^4 1 = 1`), `o3_tetration_two_four` (`^4 2 = 65536`),
`o3_superRoot4_65536_rational` (`t_65536 = 2`), `o3_superRoot4_zero` (`2 ≤ N` is needed),
`o3_minpoly_tetration_two_nine_fourths` (`[ℚ(^2(9/4)) : ℚ] = 2 < 4`),
`o3_X_pow_four_sub_C_nine_fourths_reducible`, `o3_pow_eq_div_prime_pow_of_not_coprime`,
`o3_torus_law_needs_primitive_root`.

## Relation to the sibling Round 6 modules

This module is based on `b840ab9` and imports nothing from Round 6. While it was being written,
the Coordinator branch `pitower/round-6` (HEAD `bba349e` at the last check) received
`MoonshotSuperRootDichotomyAndBounds` (track `R6.M2c`), `MoonshotGaloisEquivariantBarrier`
(track `R6.M2b`) and `MoonshotFareySuperRootAndRationalExclusion` (track `R6.M2d`), written
independently. The overlap is as follows.
* `R6.M2c` (stated for `PiTower.tetration`): monotonicity, unique super-roots,
  `1446/1000 < t_2 < 1447/1000`, brackets for `5/4`, `4/3`, `3/2`, and the windows
  `(1, 1446/1000]`, `[1447/1000, 3/2]`.
* `R6.M2d` (stated for `PiTower.tetration`): the Farey gap lemma, `27497/19008 < t_2 < 149/103`,
  non-integrality for every rational in `(1, 3/2]` with denominator at most `19110`, and brackets
  for `5/3`, `7/4`, `9/5`.
* `R6.M2b` (stated for an abstract root `β` of `X^p - (a/p)^a`): the Eisenstein normal form,
  degree `p`, the torus law in the barrier field, defect `1` of the full `p`-branch tuple and
  defect `0` without the top rung.
* `MoonshotFourExpAndTowerReductions` (track `R6.M3a`) has the conditional implications from real
  Schanuel to `T_R5_4a`, `T_R5_4b` and Lock-1 insufficiency statements for them.
* Only here: the exact reductions of `T_R5_4a` and `T_R5_4b`; the decidable certificate checker;
  the ladder over all 44 super-roots `t_2, …, t_45`, i.e. the whole interval `(1, 11/6]`, with the
  uniform denominator bound `20028`; the brackets for `8/5`, `11/6`, `19/10`, `201/100`, `41/20`;
  the minimal polynomial and the Galois conjugates of the real number `^2(a/p)`; the torus law
  for the true exponential `Complex.exp`; and `SchanuelOnAlgebraicLine` (defect `0` on all
  algebraic multiples of `lam`, not only on the conjugate branches).

## O5 ledger (evidence class for every row: Lean kernel; external gate: no)

* §0–§2 sub-unit regime, monotonicity, continuity, unique super-roots: re-formalization (prior:
  `RationalTowers.t2_1a_i` for the Round 3 definition,
  `RealSuperRootBarrier.tetration_strictMonoOn_Ici_one` for the Round 4 definition; in parallel
  `R6.M2c`). The three reductions of `T_R5_4a`, `T_R5_4b`: routine; they restate open problems
  and carry no tier credit.
* §3 brackets for `3/2`, `4/3`, `5/4`, `5/3`, `7/4`, `9/5`, the window near `t_2` and the Farey
  gap lemma: re-formalization (in parallel `R6.M2c`, `R6.M2d`). Other brackets, certificate
  checker, Farey ladder, denominator bounds: routine (exact computation checked by the kernel). All values are bounded,
  so these are not `O2` structural theorems. Prior art of a weaker evidence class (certified
  computation): track `R6.M1b` (`curriculum_memory/MOONSHOT_ZERO_DEFECT_REPORT.md` at `bba349e`)
  reports interval-arithmetic non-integrality for 68 rationals with denominator at most `12` up
  to `5/2`, and `q > 10^480` for a rational `t_2`.
* §4: routine (classical: Eisenstein's criterion; the prime-degree case of the
  Vahlen–Capelli criterion is in Mathlib). In parallel `R6.M2b` for the Eisenstein route.
* §5: routine.
* §6–§7: routine corollaries of `FrozenRound4.frozen_R4_1b` (no new mathematics; a negative
  result). In parallel `R6.M2b`; `R6.M1b` reported the same conclusion from a Jacobian-rank
  computation.
* Prior-art check 2026-11-29: Mathlib `fc4f59e5` has no file matching `tetration`, `super-root`
  or `power tower` (case-insensitive grep); the repository at `b840ab9` has no use of
  `padicValRat`, `IsEisensteinAt`, `irreducible_X_pow_sub_C` or Farey fractions in `Verified/`.
  No search of the external literature was run for this module.
-/

namespace PiTower.MoonshotRationalTowerGaloisAndBounds

open Polynomial
open scoped Cardinal

/-! ## Section 0: the Round 5 tetration recursion -/

theorem tetration_zero (x : ℝ) : FrozenRound5.tetration x 0 = 1 := rfl

theorem tetration_succ (x : ℝ) (h : ℕ) : FrozenRound5.tetration x (h + 1) = x ^ FrozenRound5.tetration x h := rfl

theorem tetration_one (x : ℝ) : FrozenRound5.tetration x 1 = x := by
  rw [tetration_succ, tetration_zero, Real.rpow_one]

theorem tetration_two (x : ℝ) : FrozenRound5.tetration x 2 = x ^ x := by
  rw [tetration_succ, tetration_one]

theorem tetration_three (x : ℝ) : FrozenRound5.tetration x 3 = x ^ (x ^ x) := by
  rw [tetration_succ, tetration_two]

theorem tetration_four (x : ℝ) : FrozenRound5.tetration x 4 = x ^ (x ^ (x ^ x)) := by
  rw [tetration_succ, tetration_three]

theorem tetration_pos {x : ℝ} (hx : 0 < x) : ∀ h : ℕ, 0 < FrozenRound5.tetration x h
  | 0 => by rw [tetration_zero]; exact one_pos
  | h + 1 => by rw [tetration_succ]; exact Real.rpow_pos_of_pos hx _

theorem tetration_base_one (h : ℕ) : FrozenRound5.tetration 1 h = 1 := by
  induction h with
  | zero => rfl
  | succ h _ => rw [tetration_succ, Real.one_rpow]

theorem tetration_base_zero_four : FrozenRound5.tetration 0 4 = 1 := by
  rw [tetration_four, Real.rpow_zero, Real.rpow_one, Real.rpow_zero]

/-- A real number strictly between two consecutive integers is not an integer. -/
theorem not_int_of_strict_bracket {y : ℝ} {k : ℤ} (h1 : (k : ℝ) < y) (h2 : y < (k : ℝ) + 1) :
    ¬ ∃ N : ℤ, y = (N : ℝ) := by
  rintro ⟨N, rfl⟩
  have h1' : k < N := by exact_mod_cast h1
  have h2' : N < k + 1 := by exact_mod_cast h2
  omega

/-! ## Section 1: the sub-unit regime `0 < x < 1` -/

/-- For `0 < x < 1` every tower of height `h ≥ 1` lies strictly between `0` and `1`. -/
theorem tetration_mem_Ioo_of_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ∀ h : ℕ, 1 ≤ h → 0 < FrozenRound5.tetration x h ∧ FrozenRound5.tetration x h < 1
  | 0, hh => absurd hh (by decide)
  | 1, _ => by rw [tetration_one]; exact ⟨hx0, hx1⟩
  | h + 2, _ => by
    rw [tetration_succ]
    exact ⟨Real.rpow_pos_of_pos hx0 _,
      Real.rpow_lt_one hx0.le hx1 (tetration_pos hx0 (h + 1))⟩

/-- Uniform non-integrality on `(0, 1)` at every height `h ≥ 1`. -/
theorem tetration_not_int_of_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {h : ℕ} (hh : 1 ≤ h) :
    ¬ ∃ N : ℤ, FrozenRound5.tetration x h = (N : ℝ) := by
  obtain ⟨h0, h1⟩ := tetration_mem_Ioo_of_lt_one hx0 hx1 h hh
  exact not_int_of_strict_bracket (k := 0) (by simpa using h0) (by simpa using h1)

/-- **Sub-unit regime at height 4 (O2-uniform over all real `0 < x < 1`).** -/
theorem tetration_four_sub_unit {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < FrozenRound5.tetration x 4 ∧ FrozenRound5.tetration x 4 < 1 ∧ ¬ ∃ N : ℤ, FrozenRound5.tetration x 4 = (N : ℝ) :=
  ⟨(tetration_mem_Ioo_of_lt_one hx0 hx1 4 (by norm_num)).1,
    (tetration_mem_Ioo_of_lt_one hx0 hx1 4 (by norm_num)).2,
    tetration_not_int_of_lt_one hx0 hx1 (by norm_num)⟩

/-- Rational form: every rational `0 < r < 1` has `^4 r ∉ ℤ`. -/
theorem rat_tetration_four_not_int_of_lt_one (r : ℚ) (hr0 : 0 < r) (hr1 : r < 1) :
    ¬ ∃ N : ℤ, FrozenRound5.tetration (r : ℝ) 4 = (N : ℝ) :=
  tetration_not_int_of_lt_one (by exact_mod_cast hr0) (by exact_mod_cast hr1) (by norm_num)

/-! ## Section 2: monotonicity, continuity and real super-roots on `[1, ∞)` -/

theorem one_le_tetration {x : ℝ} (hx : 1 ≤ x) : ∀ h : ℕ, 1 ≤ FrozenRound5.tetration x h
  | 0 => by rw [tetration_zero]
  | h + 1 => by
    rw [tetration_succ]
    exact Real.one_le_rpow hx (zero_le_one.trans (one_le_tetration hx h))

theorem one_lt_tetration {x : ℝ} (hx : 1 < x) : ∀ h : ℕ, 1 ≤ h → 1 < FrozenRound5.tetration x h
  | 0, hh => absurd hh (by decide)
  | h + 1, _ => by
    rw [tetration_succ]
    exact Real.one_lt_rpow hx (tetration_pos (zero_lt_one.trans hx) h)

/-- `x ↦ tetration x h` is strictly increasing on `[1, ∞)` for every height `h ≥ 1`. -/
theorem tetration_strictMonoOn_Ici_one :
    ∀ h : ℕ, 1 ≤ h → StrictMonoOn (fun x : ℝ => FrozenRound5.tetration x h) (Set.Ici 1)
  | 0, hh => absurd hh (by decide)
  | 1, _ => by
    intro x _ y _ hxy
    simpa only [tetration_one] using hxy
  | h + 2, _ => by
    intro x hx y hy hxy
    have ih := tetration_strictMonoOn_Ici_one (h + 1) (Nat.succ_pos h) hx hy hxy
    have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one hx
    have hy_gt1 : (1 : ℝ) < y := lt_of_le_of_lt hx hxy
    have htx_pos : 0 < FrozenRound5.tetration x (h + 1) := tetration_pos hx_pos _
    show x ^ FrozenRound5.tetration x (h + 1) < y ^ FrozenRound5.tetration y (h + 1)
    calc x ^ FrozenRound5.tetration x (h + 1) < y ^ FrozenRound5.tetration x (h + 1) :=
          Real.rpow_lt_rpow hx_pos.le hxy htx_pos
      _ < y ^ FrozenRound5.tetration y (h + 1) := Real.rpow_lt_rpow_of_exponent_lt hy_gt1 ih

/-- Injectivity of `x ↦ tetration x h` on `[1, ∞)` for every height `h ≥ 1`. -/
theorem tetration_injOn_Ici_one {h : ℕ} (hh : 1 ≤ h) :
    Set.InjOn (fun x : ℝ => FrozenRound5.tetration x h) (Set.Ici 1) :=
  (tetration_strictMonoOn_Ici_one h hh).injOn

theorem continuousOn_tetration_Ioi_zero :
    ∀ h : ℕ, ContinuousOn (fun x : ℝ => FrozenRound5.tetration x h) (Set.Ioi 0)
  | 0 => continuousOn_const
  | h + 1 => by
    have ih := continuousOn_tetration_Ioi_zero h
    exact ContinuousOn.rpow continuousOn_id ih (fun x hx => Or.inl (ne_of_gt hx))

theorem le_tetration_self {y : ℝ} (hy : 1 ≤ y) : ∀ h : ℕ, 1 ≤ h → y ≤ FrozenRound5.tetration y h
  | 0, hh => absurd hh (by decide)
  | h + 1, _ => by
    rw [tetration_succ]
    calc y = y ^ (1 : ℝ) := (Real.rpow_one y).symm
      _ ≤ y ^ FrozenRound5.tetration y h := Real.rpow_le_rpow_of_exponent_le hy (one_le_tetration hy h)

/-- **Unique real super-roots.** For every height `h ≥ 1` and every real `y ≥ 1` there is exactly
one real `t ≥ 1` with `tetration t h = y`. -/
theorem existsUnique_superRoot {h : ℕ} (hh : 1 ≤ h) {y : ℝ} (hy : 1 ≤ y) :
    ∃! t : ℝ, 1 ≤ t ∧ FrozenRound5.tetration t h = y := by
  have hcont : ContinuousOn (fun x : ℝ => FrozenRound5.tetration x h) (Set.Icc 1 y) :=
    (continuousOn_tetration_Ioi_zero h).mono (fun x hx => lt_of_lt_of_le zero_lt_one hx.1)
  have hmem : y ∈ Set.Icc ((fun x : ℝ => FrozenRound5.tetration x h) 1) ((fun x : ℝ => FrozenRound5.tetration x h) y) := by
    show y ∈ Set.Icc (FrozenRound5.tetration 1 h) (FrozenRound5.tetration y h)
    rw [tetration_base_one]
    exact ⟨hy, le_tetration_self hy h hh⟩
  obtain ⟨t, ht, hty⟩ := intermediate_value_Icc hy hcont hmem
  refine ⟨t, ⟨ht.1, hty⟩, ?_⟩
  rintro s ⟨hs1, hs⟩
  exact tetration_injOn_Ici_one hh hs1 ht.1 (hs.trans hty.symm)

/-- The real `h`-th super-root of `y` (the largest `t ≥ 1` with `tetration t h ≤ y`). -/
noncomputable def superRoot (h : ℕ) (y : ℝ) : ℝ :=
  sSup {t : ℝ | 1 ≤ t ∧ FrozenRound5.tetration t h ≤ y}

/-- The real fourth super-root `t_N` of a natural number `N`. -/
noncomputable def superRoot4 (N : ℕ) : ℝ := superRoot 4 (N : ℝ)

theorem superRoot_eq_of_tetration_eq {h : ℕ} (hh : 1 ≤ h) {t y : ℝ} (ht : 1 ≤ t)
    (hty : FrozenRound5.tetration t h = y) : superRoot h y = t := by
  have hmono := tetration_strictMonoOn_Ici_one h hh
  have hset : {s : ℝ | 1 ≤ s ∧ FrozenRound5.tetration s h ≤ y} = Set.Icc 1 t := by
    ext s
    constructor
    · rintro ⟨hs1, hsy⟩
      refine ⟨hs1, (hmono.le_iff_le hs1 ht).mp ?_⟩
      show FrozenRound5.tetration s h ≤ FrozenRound5.tetration t h
      rw [hty]; exact hsy
    · rintro ⟨hs1, hst⟩
      refine ⟨hs1, ?_⟩
      rw [← hty]
      exact (hmono.le_iff_le hs1 ht).mpr hst
  unfold superRoot
  rw [hset, csSup_Icc ht]

theorem superRoot_spec {h : ℕ} (hh : 1 ≤ h) {y : ℝ} (hy : 1 ≤ y) :
    1 ≤ superRoot h y ∧ FrozenRound5.tetration (superRoot h y) h = y := by
  obtain ⟨t, ⟨ht1, hty⟩, -⟩ := existsUnique_superRoot hh hy
  rw [superRoot_eq_of_tetration_eq hh ht1 hty]
  exact ⟨ht1, hty⟩

/-- Uniqueness among all positive bases: a positive `t` with `tetration t h = y ≥ 1` is the
super-root (bases in `(0, 1)` are excluded by the sub-unit regime). -/
theorem eq_superRoot_of_pos {h : ℕ} (hh : 1 ≤ h) {t y : ℝ} (ht : 0 < t) (hy : 1 ≤ y)
    (hty : FrozenRound5.tetration t h = y) : t = superRoot h y := by
  rcases lt_or_ge t 1 with hlt | hge
  · have := (tetration_mem_Ioo_of_lt_one ht hlt h hh).2
    linarith
  · exact (superRoot_eq_of_tetration_eq hh hge hty).symm

theorem superRoot4_spec {N : ℕ} (hN : 1 ≤ N) :
    1 ≤ superRoot4 N ∧ FrozenRound5.tetration (superRoot4 N) 4 = (N : ℝ) :=
  superRoot_spec (by norm_num) (by exact_mod_cast hN)

/-- `1 < t_N` for `N ≥ 2`. -/
theorem one_lt_superRoot4 {N : ℕ} (hN : 2 ≤ N) : 1 < superRoot4 N := by
  obtain ⟨h1, h2⟩ := superRoot4_spec (N := N) (by omega)
  rcases eq_or_lt_of_le h1 with h | h
  · rw [← h, tetration_base_one] at h2
    have : (N : ℝ) = 1 := h2.symm
    have : N = 1 := by exact_mod_cast this
    omega
  · exact h

/-! ## Section 2b: exact reductions of the frozen rational target `T_R5_4a` -/

/-- **Unfolded form of the super-root reduction.** Height-4 integrality of positive rationals
is confined to integers iff every fourth super-root `t_N` (`N ≥ 2` not of the form `^4 m`) is
irrational. -/
theorem rational_tower_iff_superRoot4_irrational :
    (∀ r : ℚ, 0 < r → (∃ N : ℤ, FrozenRound5.tetration (r : ℝ) 4 = (N : ℝ)) → ∃ m : ℤ, r = (m : ℚ)) ↔
    (∀ N : ℕ, 2 ≤ N → (∀ m : ℕ, FrozenRound5.tetration (m : ℝ) 4 ≠ (N : ℝ)) → Irrational (superRoot4 N)) := by
  constructor
  · intro H N hN hm
    obtain ⟨ht1, htN⟩ := superRoot4_spec (N := N) (by omega)
    rintro ⟨q, hq⟩
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by rw [hq]; exact ht1
    have hqpos : (0 : ℚ) < q := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hq1)
    obtain ⟨m, hm'⟩ := H q hqpos ⟨(N : ℤ), by rw [hq, htN]; norm_cast⟩
    have hm1 : (1 : ℤ) ≤ m := by
      have h1 : (1 : ℚ) ≤ (m : ℚ) := by rw [← hm']; exact_mod_cast hq1
      exact_mod_cast h1
    have hnat : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg (by omega)
    have hcast : ((m.toNat : ℕ) : ℝ) = superRoot4 N := by
      rw [← hq, hm']
      have h2 : ((m.toNat : ℕ) : ℝ) = ((m : ℤ) : ℝ) := by exact_mod_cast hnat
      rw [h2]; norm_cast
    exact hm m.toNat (by rw [hcast, htN])
  · intro H r hr hN'
    obtain ⟨N, hN⟩ := hN'
    have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    rcases lt_trichotomy (r : ℝ) 1 with hlt | heq | hgt
    · exact absurd ⟨N, hN⟩ (tetration_not_int_of_lt_one hrR hlt (by norm_num))
    · exact ⟨1, by exact_mod_cast heq⟩
    · have h1 : 1 < FrozenRound5.tetration (r : ℝ) 4 := one_lt_tetration hgt 4 (by norm_num)
      rw [hN] at h1
      have hN1 : (1 : ℤ) < N := by exact_mod_cast h1
      have hNn : ((N.toNat : ℕ) : ℤ) = N := Int.toNat_of_nonneg (by omega)
      have hNr : ((N.toNat : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast hNn
      have hn2 : 2 ≤ N.toNat := by omega
      have hroot : (r : ℝ) = superRoot4 N.toNat :=
        eq_superRoot_of_pos (by norm_num) hrR (by rw [hNr]; exact h1.le) (by rw [hNr]; exact hN)
      by_contra hno
      have hall : ∀ m : ℕ, FrozenRound5.tetration (m : ℝ) 4 ≠ ((N.toNat : ℕ) : ℝ) := by
        intro m hm
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · rw [Nat.cast_zero, tetration_base_zero_four, hNr] at hm
          rw [← hm] at h1
          exact lt_irrefl _ h1
        · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmpos
          have hmr : (m : ℝ) = (r : ℝ) :=
            tetration_injOn_Ici_one (h := 4) (by norm_num) hm1 hgt.le
              (show FrozenRound5.tetration (m : ℝ) 4 = FrozenRound5.tetration (r : ℝ) 4 by rw [hm, hNr, hN])
          exact hno ⟨(m : ℤ), by exact_mod_cast hmr.symm⟩
      exact (H N.toNat hn2 hall) ⟨r, hroot⟩

/-- **Exact super-root form of the frozen Round 5 target `T_R5_4a`.** -/
theorem T_R5_4a_iff_superRoot4_irrational :
    PiTower.FrozenRound5.T_R5_4a ↔
    (∀ N : ℕ, 2 ≤ N → (∀ m : ℕ, FrozenRound5.tetration (m : ℝ) 4 ≠ (N : ℝ)) → Irrational (superRoot4 N)) :=
  rational_tower_iff_superRoot4_irrational

/-- Unfolded form: the sub-unit regime and `r = 1` are discharged, so only `1 < r` remains. -/
theorem rational_tower_iff_gt_one :
    (∀ r : ℚ, 0 < r → (∃ N : ℤ, FrozenRound5.tetration (r : ℝ) 4 = (N : ℝ)) → ∃ m : ℤ, r = (m : ℚ)) ↔
    (∀ r : ℚ, 1 < r → (∃ N : ℤ, FrozenRound5.tetration (r : ℝ) 4 = (N : ℝ)) → ∃ m : ℤ, r = (m : ℚ)) := by
  constructor
  · intro H r hr
    exact H r (zero_lt_one.trans hr)
  · intro H r hr hN
    rcases lt_trichotomy r 1 with hlt | heq | hgt
    · exact absurd hN (rat_tetration_four_not_int_of_lt_one r hr hlt)
    · exact ⟨1, by rw [heq]; norm_num⟩
    · exact H r hgt hN

/-- **`T_R5_4a` reduces exactly to its `1 < r` half.** -/
theorem T_R5_4a_iff_gt_one :
    PiTower.FrozenRound5.T_R5_4a ↔
    (∀ r : ℚ, 1 < r → (∃ N : ℤ, FrozenRound5.tetration (r : ℝ) 4 = (N : ℝ)) → ∃ m : ℤ, r = (m : ℚ)) :=
  rational_tower_iff_gt_one

/-- Unfolded super-root form of the `22/7` target. -/
theorem tetration_22_div_7_not_int_iff :
    (¬ ∃ N : ℤ, FrozenRound5.tetration ((22 : ℝ) / 7) 4 = (N : ℝ)) ↔ ∀ N : ℕ, superRoot4 N ≠ (22 : ℝ) / 7 := by
  have h227 : (1 : ℝ) < (22 : ℝ) / 7 := by norm_num
  constructor
  · intro H N hN
    rcases Nat.eq_zero_or_pos N with rfl | hpos
    · -- `superRoot4 0 = sSup ∅ = 0`
      have hempty : {t : ℝ | 1 ≤ t ∧ FrozenRound5.tetration t 4 ≤ ((0 : ℕ) : ℝ)} = ∅ := by
        refine Set.eq_empty_of_forall_notMem ?_
        rintro t ⟨ht, ht0⟩
        have h1 := one_le_tetration ht 4
        rw [Nat.cast_zero] at ht0
        linarith
      have h0 : superRoot4 0 = 0 := by
        unfold superRoot4 superRoot
        rw [hempty, Real.sSup_empty]
      rw [h0] at hN
      norm_num at hN
    · obtain ⟨-, h2⟩ := superRoot4_spec (N := N) hpos
      rw [hN] at h2
      exact H ⟨(N : ℤ), by rw [h2]; norm_cast⟩
  · rintro H ⟨N, hN⟩
    have h1 : 1 < FrozenRound5.tetration ((22 : ℝ) / 7) 4 := one_lt_tetration h227 4 (by norm_num)
    rw [hN] at h1
    have hN1 : (1 : ℤ) < N := by exact_mod_cast h1
    have hNn : ((N.toNat : ℕ) : ℤ) = N := Int.toNat_of_nonneg (by omega)
    have hNr : ((N.toNat : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast hNn
    exact H N.toNat (eq_superRoot_of_pos (by norm_num) (by norm_num)
      (by rw [hNr]; exact h1.le) (by rw [hNr]; exact hN)).symm

/-- **Super-root form of the frozen Round 5 target `T_R5_4b`.** -/
theorem T_R5_4b_iff_superRoot4_ne :
    PiTower.FrozenRound5.T_R5_4b ↔ ∀ N : ℕ, superRoot4 N ≠ (22 : ℝ) / 7 :=
  tetration_22_div_7_not_int_iff

/-! ## Section 3: certified height-4 brackets for rational bases `r > 1` -/

/-- `x ^ (m / n) < c` follows from the natural-power comparison `x ^ m < c ^ n`. -/
theorem rpow_natCast_div_lt {x c : ℝ} (hx : 0 < x) (hc : 0 < c) {m n : ℕ} (hn : 0 < n)
    (h : x ^ m < c ^ n) : x ^ ((m : ℝ) / (n : ℝ)) < c := by
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  calc x ^ ((m : ℝ) / (n : ℝ)) = (x ^ m) ^ ((n : ℝ)⁻¹) := by
        rw [div_eq_mul_inv, Real.rpow_mul hx.le, Real.rpow_natCast]
    _ < (c ^ n) ^ ((n : ℝ)⁻¹) := Real.rpow_lt_rpow (pow_nonneg hx.le m) h (inv_pos.mpr hn')
    _ = c := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le, mul_inv_cancel₀ hn'.ne', Real.rpow_one]

/-- `c < x ^ (m / n)` follows from the natural-power comparison `c ^ n < x ^ m`. -/
theorem lt_rpow_natCast_div {x c : ℝ} (hx : 0 < x) (hc : 0 < c) {m n : ℕ} (hn : 0 < n)
    (h : c ^ n < x ^ m) : c < x ^ ((m : ℝ) / (n : ℝ)) := by
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  calc c = (c ^ n) ^ ((n : ℝ)⁻¹) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le, mul_inv_cancel₀ hn'.ne', Real.rpow_one]
    _ < (x ^ m) ^ ((n : ℝ)⁻¹) := Real.rpow_lt_rpow (pow_nonneg hc.le n) h (inv_pos.mpr hn')
    _ = x ^ ((m : ℝ) / (n : ℝ)) := by
        rw [div_eq_mul_inv, Real.rpow_mul hx.le, Real.rpow_natCast]

theorem rpow_lt_of_le_div {x y c : ℝ} (hx : 1 ≤ x) (hc : 0 < c) {m n : ℕ} (hn : 0 < n)
    (hy : y ≤ (m : ℝ) / (n : ℝ)) (h : x ^ m < c ^ n) : x ^ y < c :=
  lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hx hy)
    (rpow_natCast_div_lt (lt_of_lt_of_le zero_lt_one hx) hc hn h)

theorem lt_rpow_of_div_le {x y c : ℝ} (hx : 1 ≤ x) (hc : 0 < c) {m n : ℕ} (hn : 0 < n)
    (hy : (m : ℝ) / (n : ℝ) ≤ y) (h : c ^ n < x ^ m) : c < x ^ y :=
  lt_of_lt_of_le (lt_rpow_natCast_div (lt_of_lt_of_le zero_lt_one hx) hc hn h)
    (Real.rpow_le_rpow_of_exponent_le hx hy)

/-- **Upper certificate at height 4.** Three comparisons of natural powers of rationals
(`x ≤ m₁/n₁`, `x^m₁ < (m₂/n₂)^n₁`, `x^m₂ < (m₃/n₃)^n₂`, `x^m₃ < c^n₃`) give `^4 x < c`. -/
theorem tetration_four_lt_of_cert {x c : ℝ} (hx : 1 ≤ x) (hc : 0 < c)
    {m₁ n₁ m₂ n₂ m₃ n₃ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn₃ : 0 < n₃)
    (hm₂ : 0 < m₂) (hm₃ : 0 < m₃)
    (h₁ : x ≤ (m₁ : ℝ) / (n₁ : ℝ))
    (h₂ : x ^ m₁ < ((m₂ : ℝ) / (n₂ : ℝ)) ^ n₁)
    (h₃ : x ^ m₂ < ((m₃ : ℝ) / (n₃ : ℝ)) ^ n₂)
    (h₄ : x ^ m₃ < c ^ n₃) : FrozenRound5.tetration x 4 < c := by
  have hpos₂ : (0 : ℝ) < (m₂ : ℝ) / (n₂ : ℝ) :=
    div_pos (by exact_mod_cast hm₂) (by exact_mod_cast hn₂)
  have hpos₃ : (0 : ℝ) < (m₃ : ℝ) / (n₃ : ℝ) :=
    div_pos (by exact_mod_cast hm₃) (by exact_mod_cast hn₃)
  have e₂ : x ^ x < (m₂ : ℝ) / (n₂ : ℝ) := rpow_lt_of_le_div hx hpos₂ hn₁ h₁ h₂
  have e₃ : x ^ (x ^ x) < (m₃ : ℝ) / (n₃ : ℝ) := rpow_lt_of_le_div hx hpos₃ hn₂ e₂.le h₃
  rw [tetration_four]
  exact rpow_lt_of_le_div hx hc hn₃ e₃.le h₄

/-- **Lower certificate at height 4.** -/
theorem lt_tetration_four_of_cert {x c : ℝ} (hx : 1 ≤ x) (hc : 0 < c)
    {m₁ n₁ m₂ n₂ m₃ n₃ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn₃ : 0 < n₃)
    (hm₂ : 0 < m₂) (hm₃ : 0 < m₃)
    (h₁ : (m₁ : ℝ) / (n₁ : ℝ) ≤ x)
    (h₂ : ((m₂ : ℝ) / (n₂ : ℝ)) ^ n₁ < x ^ m₁)
    (h₃ : ((m₃ : ℝ) / (n₃ : ℝ)) ^ n₂ < x ^ m₂)
    (h₄ : c ^ n₃ < x ^ m₃) : c < FrozenRound5.tetration x 4 := by
  have hpos₂ : (0 : ℝ) < (m₂ : ℝ) / (n₂ : ℝ) :=
    div_pos (by exact_mod_cast hm₂) (by exact_mod_cast hn₂)
  have hpos₃ : (0 : ℝ) < (m₃ : ℝ) / (n₃ : ℝ) :=
    div_pos (by exact_mod_cast hm₃) (by exact_mod_cast hn₃)
  have e₂ : (m₂ : ℝ) / (n₂ : ℝ) < x ^ x := lt_rpow_of_div_le hx hpos₂ hn₁ h₁ h₂
  have e₃ : (m₃ : ℝ) / (n₃ : ℝ) < x ^ (x ^ x) := lt_rpow_of_div_le hx hpos₃ hn₂ e₂.le h₃
  rw [tetration_four]
  exact lt_rpow_of_div_le hx hc hn₃ e₃.le h₄

/-- Monotone transfer: brackets at two rational endpoints `1 ≤ a ≤ b` cover every real base in
`[a, b]`. -/
theorem tetration_four_bracket_of_mem_Icc {a b : ℝ} {k : ℤ} (ha : 1 ≤ a)
    (hka : (k : ℝ) < FrozenRound5.tetration a 4) (hkb : FrozenRound5.tetration b 4 < (k : ℝ) + 1) {x : ℝ}
    (hx : x ∈ Set.Icc a b) :
    (k : ℝ) < FrozenRound5.tetration x 4 ∧ FrozenRound5.tetration x 4 < (k : ℝ) + 1 ∧
      ¬ ∃ N : ℤ, FrozenRound5.tetration x 4 = (N : ℝ) := by
  have hmono := (tetration_strictMonoOn_Ici_one 4 (by norm_num)).monotoneOn
  have hx1 : (1 : ℝ) ≤ x := ha.trans hx.1
  have hb1 : (1 : ℝ) ≤ b := hx1.trans hx.2
  have h1 : FrozenRound5.tetration a 4 ≤ FrozenRound5.tetration x 4 := hmono ha hx1 hx.1
  have h2 : FrozenRound5.tetration x 4 ≤ FrozenRound5.tetration b 4 := hmono hx1 hb1 hx.2
  have hlo : (k : ℝ) < FrozenRound5.tetration x 4 := lt_of_lt_of_le hka h1
  have hhi : FrozenRound5.tetration x 4 < (k : ℝ) + 1 := lt_of_le_of_lt h2 hkb
  exact ⟨hlo, hhi, not_int_of_strict_bracket hlo hhi⟩

theorem tetration_thirteen_ninths_four_lt : FrozenRound5.tetration ((13 : ℝ) / 9) 4 < 2 :=
  tetration_four_lt_of_cert (x := ((13 : ℝ) / 9)) (c := 2) (m₁ := 13) (n₁ := 9) (m₂ := 29) (n₂ := 17) (m₃ := 15) (n₃ := 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem lt_tetration_twentynine_twentieths_four : (2 : ℝ) < FrozenRound5.tetration ((29 : ℝ) / 20) 4 :=
  lt_tetration_four_of_cert (x := ((29 : ℝ) / 20)) (c := 2) (m₁ := 29) (n₁ := 20) (m₂ := 17) (n₂ := 10) (m₃ := 15) (n₃ := 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem tetration_thirtynine_twentyfifths_four_lt : FrozenRound5.tetration ((39 : ℝ) / 25) 4 < 3 :=
  tetration_four_lt_of_cert (x := ((39 : ℝ) / 25)) (c := 3) (m₁ := 39) (n₁ := 25) (m₂ := 67) (n₂ := 33) (m₃ := 37) (n₃ := 15)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem lt_tetration_three_halves_four : (2 : ℝ) < FrozenRound5.tetration ((3 : ℝ) / 2) 4 :=
  lt_tetration_four_of_cert (x := ((3 : ℝ) / 2)) (c := 2) (m₁ := 3) (n₁ := 2) (m₂ := 7) (n₂ := 4) (m₃ := 2) (n₃ := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem tetration_three_halves_four_lt : FrozenRound5.tetration ((3 : ℝ) / 2) 4 < 3 :=
  tetration_four_lt_of_cert (x := ((3 : ℝ) / 2)) (c := 3) (m₁ := 3) (n₁ := 2) (m₂ := 2) (n₂ := 1) (m₃ := 5) (n₃ := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `2 < ^4(3/2) < 3` (`^4(3/2) ≈ 2.349`). -/
theorem tetration_three_halves_four_not_int :
    ¬ ∃ N : ℤ, FrozenRound5.tetration ((3 : ℝ) / 2) 4 = (N : ℝ) :=
  not_int_of_strict_bracket (k := 2) (by exact_mod_cast lt_tetration_three_halves_four)
    (by have h := tetration_three_halves_four_lt; norm_num at h ⊢; exact h)

theorem lt_tetration_eight_fifths_four : (3 : ℝ) < FrozenRound5.tetration ((8 : ℝ) / 5) 4 :=
  lt_tetration_four_of_cert (x := ((8 : ℝ) / 5)) (c := 3) (m₁ := 8) (n₁ := 5) (m₂ := 2) (n₂ := 1) (m₃ := 5) (n₃ := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem tetration_eight_fifths_four_lt : FrozenRound5.tetration ((8 : ℝ) / 5) 4 < 4 :=
  tetration_four_lt_of_cert (x := ((8 : ℝ) / 5)) (c := 4) (m₁ := 8) (n₁ := 5) (m₂ := 13) (n₂ := 6) (m₃ := 14) (n₃ := 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `3 < ^4(8/5) < 4` (`^4(8/5) ≈ 3.574`). -/
theorem tetration_eight_fifths_four_not_int :
    ¬ ∃ N : ℤ, FrozenRound5.tetration ((8 : ℝ) / 5) 4 = (N : ℝ) :=
  not_int_of_strict_bracket (k := 3) (by exact_mod_cast lt_tetration_eight_fifths_four)
    (by have h := tetration_eight_fifths_four_lt; norm_num at h ⊢; exact h)

theorem lt_tetration_five_thirds_four : (5 : ℝ) < FrozenRound5.tetration ((5 : ℝ) / 3) 4 :=
  lt_tetration_four_of_cert (x := ((5 : ℝ) / 3)) (c := 5) (m₁ := 5) (n₁ := 3) (m₂ := 7) (n₂ := 3) (m₃ := 13) (n₃ := 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem tetration_five_thirds_four_lt : FrozenRound5.tetration ((5 : ℝ) / 3) 4 < 6 :=
  tetration_four_lt_of_cert (x := ((5 : ℝ) / 3)) (c := 6) (m₁ := 5) (n₁ := 3) (m₂ := 12) (n₂ := 5) (m₃ := 7) (n₃ := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `5 < ^4(5/3) < 6` (`^4(5/3) ≈ 5.423`). -/
theorem tetration_five_thirds_four_not_int :
    ¬ ∃ N : ℤ, FrozenRound5.tetration ((5 : ℝ) / 3) 4 = (N : ℝ) :=
  not_int_of_strict_bracket (k := 5) (by exact_mod_cast lt_tetration_five_thirds_four)
    (by have h := tetration_five_thirds_four_lt; norm_num at h ⊢; exact h)

theorem lt_tetration_seven_fourths_four : (11 : ℝ) < FrozenRound5.tetration ((7 : ℝ) / 4) 4 :=
  lt_tetration_four_of_cert (x := ((7 : ℝ) / 4)) (c := 11) (m₁ := 7) (n₁ := 4) (m₂ := 21) (n₂ := 8) (m₃ := 13) (n₃ := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem tetration_seven_fourths_four_lt : FrozenRound5.tetration ((7 : ℝ) / 4) 4 < 12 :=
  tetration_four_lt_of_cert (x := ((7 : ℝ) / 4)) (c := 12) (m₁ := 7) (n₁ := 4) (m₂ := 237) (n₂ := 89) (m₃ := 111) (n₃ := 25)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `11 < ^4(7/4) < 12` (`^4(7/4) ≈ 11.980`). -/
theorem tetration_seven_fourths_four_not_int :
    ¬ ∃ N : ℤ, FrozenRound5.tetration ((7 : ℝ) / 4) 4 = (N : ℝ) :=
  not_int_of_strict_bracket (k := 11) (by exact_mod_cast lt_tetration_seven_fourths_four)
    (by have h := tetration_seven_fourths_four_lt; norm_num at h ⊢; exact h)

theorem lt_tetration_nine_fifths_four : (24 : ℝ) < FrozenRound5.tetration ((9 : ℝ) / 5) 4 :=
  lt_tetration_four_of_cert (x := ((9 : ℝ) / 5)) (c := 24) (m₁ := 9) (n₁ := 5) (m₂ := 23) (n₂ := 8) (m₃ := 65) (n₃ := 12)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem tetration_nine_fifths_four_lt : FrozenRound5.tetration ((9 : ℝ) / 5) 4 < 25 :=
  tetration_four_lt_of_cert (x := ((9 : ℝ) / 5)) (c := 25) (m₁ := 9) (n₁ := 5) (m₂ := 49) (n₂ := 17) (m₃ := 60) (n₃ := 11)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `24 < ^4(9/5) < 25` (`^4(9/5) ≈ 24.428`). -/
theorem tetration_nine_fifths_four_not_int :
    ¬ ∃ N : ℤ, FrozenRound5.tetration ((9 : ℝ) / 5) 4 = (N : ℝ) :=
  not_int_of_strict_bracket (k := 24) (by exact_mod_cast lt_tetration_nine_fifths_four)
    (by have h := tetration_nine_fifths_four_lt; norm_num at h ⊢; exact h)

theorem lt_tetration_eleven_sixths_four : (45 : ℝ) < FrozenRound5.tetration ((11 : ℝ) / 6) 4 :=
  lt_tetration_four_of_cert (x := ((11 : ℝ) / 6)) (c := 45) (m₁ := 11) (n₁ := 6) (m₂ := 82) (n₂ := 27) (m₃ := 44) (n₃ := 7)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem tetration_eleven_sixths_four_lt : FrozenRound5.tetration ((11 : ℝ) / 6) 4 < 46 :=
  tetration_four_lt_of_cert (x := ((11 : ℝ) / 6)) (c := 46) (m₁ := 11) (n₁ := 6) (m₂ := 76) (n₂ := 25) (m₃ := 120) (n₃ := 19)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `45 < ^4(11/6) < 46` (`^4(11/6) ≈ 45.714`). -/
theorem tetration_eleven_sixths_four_not_int :
    ¬ ∃ N : ℤ, FrozenRound5.tetration ((11 : ℝ) / 6) 4 = (N : ℝ) :=
  not_int_of_strict_bracket (k := 45) (by exact_mod_cast lt_tetration_eleven_sixths_four)
    (by have h := tetration_eleven_sixths_four_lt; norm_num at h ⊢; exact h)

/-! ## Section 3b: windows, super-root localization and the Farey gap lemma -/

/-- **Uniform window `(1, 13/9]`.** Every real base `1 < x ≤ 13/9` has `1 < ^4 x < 2`. -/
theorem tetration_four_window_one_two {x : ℝ} (hx1 : 1 < x) (hx2 : x ≤ 13 / 9) :
    1 < FrozenRound5.tetration x 4 ∧ FrozenRound5.tetration x 4 < 2 ∧
      ¬ ∃ N : ℤ, FrozenRound5.tetration x 4 = (N : ℝ) := by
  have h1 : 1 < FrozenRound5.tetration x 4 := one_lt_tetration hx1 4 (by norm_num)
  have hmono := (tetration_strictMonoOn_Ici_one 4 (by norm_num)).monotoneOn
  have h2 : FrozenRound5.tetration x 4 ≤ FrozenRound5.tetration ((13 : ℝ) / 9) 4 :=
    hmono (show x ∈ Set.Ici (1 : ℝ) from hx1.le) (show (13 : ℝ) / 9 ∈ Set.Ici (1 : ℝ) by
      rw [Set.mem_Ici]; norm_num) hx2
  have hlt : FrozenRound5.tetration x 4 < 2 := lt_of_le_of_lt h2 tetration_thirteen_ninths_four_lt
  exact ⟨h1, hlt, not_int_of_strict_bracket (k := 1) (by rw [Int.cast_one]; exact h1)
    (by rw [Int.cast_one]; linarith)⟩

/-- **Infinite rational family:** every rational `1 < r ≤ 13/9` has `^4 r ∉ ℤ`. -/
theorem rat_tetration_four_not_int_of_le_thirteen_ninths (r : ℚ) (h1 : 1 < r) (h2 : r ≤ 13 / 9) :
    ¬ ∃ N : ℤ, FrozenRound5.tetration (r : ℝ) 4 = (N : ℝ) :=
  (tetration_four_window_one_two (x := (r : ℝ)) (by exact_mod_cast h1)
    (by have h : (r : ℝ) ≤ ((13 / 9 : ℚ) : ℝ) := by exact_mod_cast h2
        simpa using h)).2.2

theorem tetration_four_thirds_four_not_int :
    ¬ ∃ N : ℤ, FrozenRound5.tetration ((4 : ℝ) / 3) 4 = (N : ℝ) :=
  (tetration_four_window_one_two (by norm_num) (by norm_num)).2.2

theorem tetration_five_fourths_four_not_int :
    ¬ ∃ N : ℤ, FrozenRound5.tetration ((5 : ℝ) / 4) 4 = (N : ℝ) :=
  (tetration_four_window_one_two (by norm_num) (by norm_num)).2.2

/-- **Uniform window `[29/20, 39/25]`.** Every real base in this interval has `2 < ^4 x < 3`. -/
theorem tetration_four_window_two_three {x : ℝ} (hx1 : 29 / 20 ≤ x) (hx2 : x ≤ 39 / 25) :
    2 < FrozenRound5.tetration x 4 ∧ FrozenRound5.tetration x 4 < 3 ∧
      ¬ ∃ N : ℤ, FrozenRound5.tetration x 4 = (N : ℝ) := by
  have h := tetration_four_bracket_of_mem_Icc (a := 29 / 20) (b := 39 / 25) (k := 2)
    (by norm_num)
    (by rw [Int.cast_ofNat]; exact lt_tetration_twentynine_twentieths_four)
    (by rw [Int.cast_ofNat]; linarith [tetration_thirtynine_twentyfifths_four_lt])
    (x := x) ⟨hx1, hx2⟩
  rw [Int.cast_ofNat] at h
  exact ⟨h.1, by linarith [h.2.1], h.2.2⟩

/-- **Integrality is a super-root condition.** For a real base `x > 1`, `^4 x` is an integer
iff `x` is the fourth super-root `t_N` of some natural number `N ≥ 2`. -/
theorem tetration_four_int_iff_eq_superRoot4 {x : ℝ} (hx : 1 < x) :
    (∃ N : ℤ, FrozenRound5.tetration x 4 = (N : ℝ)) ↔ ∃ N : ℕ, 2 ≤ N ∧ x = superRoot4 N := by
  constructor
  · rintro ⟨N, hN⟩
    have h1 : 1 < FrozenRound5.tetration x 4 := one_lt_tetration hx 4 (by norm_num)
    rw [hN] at h1
    have hN1 : (1 : ℤ) < N := by exact_mod_cast h1
    have hNn : ((N.toNat : ℕ) : ℤ) = N := Int.toNat_of_nonneg (by omega)
    have hNr : ((N.toNat : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast hNn
    exact ⟨N.toNat, by omega, eq_superRoot_of_pos (by norm_num) (by linarith)
      (by rw [hNr]; exact h1.le) (by rw [hNr]; exact hN)⟩
  · rintro ⟨N, hN, rfl⟩
    exact ⟨(N : ℤ), by rw [(superRoot4_spec (by omega)).2]; norm_cast⟩

/-- The super-roots are strictly increasing in `N ≥ 1`. -/
theorem superRoot4_strictMonoOn : StrictMonoOn superRoot4 (Set.Ici 1) := by
  intro M hM N hN hMN
  obtain ⟨hM1, hM2⟩ := superRoot4_spec (N := M) hM
  obtain ⟨hN1, hN2⟩ := superRoot4_spec (N := N) hN
  have hmono := tetration_strictMonoOn_Ici_one 4 (by norm_num)
  refine (hmono.lt_iff_lt hM1 hN1).mp ?_
  show FrozenRound5.tetration (superRoot4 M) 4 < FrozenRound5.tetration (superRoot4 N) 4
  rw [hM2, hN2]
  exact_mod_cast hMN

/-- **Localization of the first super-root:** `13/9 < t_2 < 29/20`. -/
theorem superRoot4_two_mem_Ioo : (13 : ℝ) / 9 < superRoot4 2 ∧ superRoot4 2 < 29 / 20 := by
  obtain ⟨h1, h2⟩ := superRoot4_spec (N := 2) (by norm_num)
  rw [Nat.cast_ofNat] at h2
  have hmono := tetration_strictMonoOn_Ici_one 4 (by norm_num)
  constructor
  · refine (hmono.lt_iff_lt (show (13 : ℝ) / 9 ∈ Set.Ici (1 : ℝ) by
      rw [Set.mem_Ici]; norm_num) h1).mp ?_
    show FrozenRound5.tetration ((13 : ℝ) / 9) 4 < FrozenRound5.tetration (superRoot4 2) 4
    rw [h2]
    exact tetration_thirteen_ninths_four_lt
  · refine (hmono.lt_iff_lt h1 (show (29 : ℝ) / 20 ∈ Set.Ici (1 : ℝ) by
      rw [Set.mem_Ici]; norm_num)).mp ?_
    show FrozenRound5.tetration (superRoot4 2) 4 < FrozenRound5.tetration ((29 : ℝ) / 20) 4
    rw [h2]
    exact lt_tetration_twentynine_twentieths_four

/-- **Farey gap lemma.** A rational strictly between two Farey neighbours `a/b < c/d`
(`b * c = a * d + 1`) has denominator at least `b + d`. -/
theorem farey_gap_den_ge {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d) (hdet : b * c = a * d + 1)
    (r : ℚ) (h1 : (a : ℚ) / b < r) (h2 : r < (c : ℚ) / d) : b + d ≤ r.den := by
  have hbQ : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  have hdQ : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  have hqQ : (0 : ℚ) < (r.den : ℚ) := by exact_mod_cast r.pos
  have hnum : r * (r.den : ℚ) = (r.num : ℚ) := Rat.mul_den_eq_num r
  have e1 : (a : ℚ) * r.den < r.num * b := by
    have h := (div_lt_iff₀ hbQ).mp h1
    calc (a : ℚ) * r.den < r * b * r.den := mul_lt_mul_of_pos_right h hqQ
      _ = r.num * b := by rw [← hnum]; ring
  have e2 : (r.num : ℚ) * d < c * r.den := by
    have h := (lt_div_iff₀ hdQ).mp h2
    calc (r.num : ℚ) * d = r * d * r.den := by rw [← hnum]; ring
      _ < c * r.den := mul_lt_mul_of_pos_right h hqQ
  have i1 : (a : ℤ) * r.den < r.num * b := by exact_mod_cast e1
  have i2 : r.num * (d : ℤ) < c * r.den := by exact_mod_cast e2
  have hdet' : (b : ℤ) * c = a * d + 1 := by exact_mod_cast hdet
  have key : (r.den : ℤ) =
      b * (c * r.den - r.num * d) + d * (r.num * b - a * r.den) := by
    linear_combination (-(r.den : ℤ)) * hdet'
  have hu : (1 : ℤ) ≤ c * r.den - r.num * d := by linarith
  have hv : (1 : ℤ) ≤ r.num * b - a * r.den := by linarith
  have hbu : (b : ℤ) ≤ b * (c * r.den - r.num * d) :=
    le_mul_of_one_le_right (by positivity) hu
  have hdv : (d : ℤ) ≤ d * (r.num * b - a * r.den) :=
    le_mul_of_one_le_right (by positivity) hv
  have hfin : ((b + d : ℕ) : ℤ) ≤ (r.den : ℤ) := by
    push_cast
    linarith
  exact_mod_cast hfin

/-- **Denominator bound for the simplest open instance.** A positive rational `r` with
`^4 r = 2` (a rational first super-root) has denominator at least `29`. -/
theorem den_ge_of_tetration_four_eq_two (r : ℚ) (hr0 : 0 < r)
    (hr : FrozenRound5.tetration (r : ℝ) 4 = 2) : 29 ≤ r.den := by
  have hroot : (r : ℝ) = superRoot4 2 :=
    eq_superRoot_of_pos (by norm_num) (by exact_mod_cast hr0) (by norm_num)
      (by rw [hr]; norm_num)
  obtain ⟨hlo, hhi⟩ := superRoot4_two_mem_Ioo
  rw [← hroot] at hlo hhi
  have h1 : ((13 : ℕ) : ℚ) / ((9 : ℕ) : ℚ) < r := by
    have h : (((13 : ℚ) / 9 : ℚ) : ℝ) < (r : ℝ) := by push_cast; exact hlo
    have h' : (13 : ℚ) / 9 < r := by exact_mod_cast h
    simpa using h'
  have h2 : r < ((29 : ℕ) : ℚ) / ((20 : ℕ) : ℚ) := by
    have h : (r : ℝ) < (((29 : ℚ) / 20 : ℚ) : ℝ) := by push_cast; exact hhi
    have h' : r < (29 : ℚ) / 20 := by exact_mod_cast h
    simpa using h'
  exact farey_gap_den_ge (a := 13) (b := 9) (c := 29) (d := 20) (by norm_num) (by norm_num)
    (by norm_num) r h1 h2

/-! ## Section 3c: a kernel-evaluated certificate checker and the Farey ladder on `(1, 11/6]` -/

/-- Data of one height-4 comparison at the rational base `p / q` against the integer `K`, with
intermediate rationals `m₂ / n₂` (for `^2`) and `m₃ / n₃` (for `^3`). -/
structure Cert where
  p : ℕ
  q : ℕ
  m₂ : ℕ
  n₂ : ℕ
  m₃ : ℕ
  n₃ : ℕ
  K : ℕ

/-- Natural-number conditions certifying `^4(p/q) < K`: `(p/q)^p < (m₂/n₂)^q`,
`(p/q)^m₂ < (m₃/n₃)^n₂`, `(p/q)^m₃ < K^n₃`, cleared of denominators. -/
def Cert.UpperOK (c : Cert) : Prop :=
  0 < c.q ∧ c.q ≤ c.p ∧ 0 < c.n₂ ∧ 0 < c.n₃ ∧ 0 < c.m₂ ∧ 0 < c.m₃ ∧ 0 < c.K ∧
    c.p ^ c.p * c.n₂ ^ c.q < c.m₂ ^ c.q * c.q ^ c.p ∧
    c.p ^ c.m₂ * c.n₃ ^ c.n₂ < c.m₃ ^ c.n₂ * c.q ^ c.m₂ ∧
    c.p ^ c.m₃ < c.K ^ c.n₃ * c.q ^ c.m₃

/-- Natural-number conditions certifying `K < ^4(p/q)`. -/
def Cert.LowerOK (c : Cert) : Prop :=
  0 < c.q ∧ c.q ≤ c.p ∧ 0 < c.n₂ ∧ 0 < c.n₃ ∧ 0 < c.m₂ ∧ 0 < c.m₃ ∧ 0 < c.K ∧
    c.m₂ ^ c.q * c.q ^ c.p < c.p ^ c.p * c.n₂ ^ c.q ∧
    c.m₃ ^ c.n₂ * c.q ^ c.m₂ < c.p ^ c.m₂ * c.n₃ ^ c.n₂ ∧
    c.K ^ c.n₃ * c.q ^ c.m₃ < c.p ^ c.m₃

instance Cert.decidableUpperOK (c : Cert) : Decidable c.UpperOK := by
  unfold Cert.UpperOK; infer_instance

instance Cert.decidableLowerOK (c : Cert) : Decidable c.LowerOK := by
  unfold Cert.LowerOK; infer_instance

theorem cert_one_le_base {c : Cert} (hq : 0 < c.q) (hqp : c.q ≤ c.p) :
    (1 : ℝ) ≤ (c.p : ℝ) / (c.q : ℝ) := by
  have hqR : (0 : ℝ) < (c.q : ℝ) := by exact_mod_cast hq
  rw [le_div_iff₀ hqR, one_mul]
  exact_mod_cast hqp

/-- **Soundness of the upper check.** -/
theorem tetration_lt_of_upperOK {c : Cert} (h : c.UpperOK) :
    FrozenRound5.tetration ((c.p : ℝ) / (c.q : ℝ)) 4 < (c.K : ℝ) := by
  obtain ⟨hq, hqp, hn₂, hn₃, hm₂, hm₃, hK, h₂, h₃, h₄⟩ := h
  have hqR : (0 : ℝ) < (c.q : ℝ) := by exact_mod_cast hq
  have hn₂R : (0 : ℝ) < (c.n₂ : ℝ) := by exact_mod_cast hn₂
  have hn₃R : (0 : ℝ) < (c.n₃ : ℝ) := by exact_mod_cast hn₃
  refine tetration_four_lt_of_cert (cert_one_le_base hq hqp) (by exact_mod_cast hK)
    hq hn₂ hn₃ hm₂ hm₃ le_rfl ?_ ?_ ?_
  · rw [div_pow, div_pow, div_lt_div_iff₀ (pow_pos hqR _) (pow_pos hn₂R _)]
    exact_mod_cast h₂
  · rw [div_pow, div_pow, div_lt_div_iff₀ (pow_pos hqR _) (pow_pos hn₃R _)]
    exact_mod_cast h₃
  · rw [div_pow, div_lt_iff₀ (pow_pos hqR _)]
    exact_mod_cast h₄

/-- **Soundness of the lower check.** -/
theorem lt_tetration_of_lowerOK {c : Cert} (h : c.LowerOK) :
    (c.K : ℝ) < FrozenRound5.tetration ((c.p : ℝ) / (c.q : ℝ)) 4 := by
  obtain ⟨hq, hqp, hn₂, hn₃, hm₂, hm₃, hK, h₂, h₃, h₄⟩ := h
  have hqR : (0 : ℝ) < (c.q : ℝ) := by exact_mod_cast hq
  have hn₂R : (0 : ℝ) < (c.n₂ : ℝ) := by exact_mod_cast hn₂
  have hn₃R : (0 : ℝ) < (c.n₃ : ℝ) := by exact_mod_cast hn₃
  refine lt_tetration_four_of_cert (cert_one_le_base hq hqp) (by exact_mod_cast hK)
    hq hn₂ hn₃ hm₂ hm₃ le_rfl ?_ ?_ ?_
  · rw [div_pow, div_pow, div_lt_div_iff₀ (pow_pos hn₂R _) (pow_pos hqR _)]
    exact_mod_cast h₂
  · rw [div_pow, div_pow, div_lt_div_iff₀ (pow_pos hn₃R _) (pow_pos hqR _)]
    exact_mod_cast h₃
  · rw [div_pow, lt_div_iff₀ (pow_pos hqR _)]
    exact_mod_cast h₄

/-- An open interval `(lo.p/lo.q, hi.p/hi.q)` with certificates `^4(lo.p/lo.q) < lo.K` at its
left endpoint and `hi.K < ^4(hi.p/hi.q)` at its right endpoint. -/
structure Gap where
  lo : Cert
  hi : Cert

/-- Left endpoint of a gap. -/
noncomputable def Gap.left (g : Gap) : ℝ := (g.lo.p : ℝ) / (g.lo.q : ℝ)

/-- Right endpoint of a gap. -/
noncomputable def Gap.right (g : Gap) : ℝ := (g.hi.p : ℝ) / (g.hi.q : ℝ)

/-- A gap is valid when both certificates check and its endpoints are Farey neighbours. -/
def Gap.OK (g : Gap) : Prop :=
  g.lo.UpperOK ∧ g.hi.LowerOK ∧ g.lo.q * g.hi.p = g.lo.p * g.hi.q + 1

/-- Consecutive gaps: the right endpoint of `g` is at most the left endpoint of `g'`, and the
integer certified below `g'` is the successor of the integer certified above `g`. -/
def Gap.Link (g g' : Gap) : Prop :=
  g.hi.p * g'.lo.q ≤ g'.lo.p * g.hi.q ∧ g'.lo.K = g.hi.K + 1

instance Gap.decidableOK (g : Gap) : Decidable g.OK := by
  unfold Gap.OK; infer_instance

instance Gap.decidableLink (g g' : Gap) : Decidable (g.Link g') := by
  unfold Gap.Link; infer_instance

/-- Boolean check of a ladder of gaps: every gap is valid and consecutive gaps are linked. -/
def ladderCheck : List Gap → Bool
  | [] => true
  | [g] => decide g.OK
  | g :: g' :: rest => decide g.OK && (decide (g.Link g') && ladderCheck (g' :: rest))

/-- Last gap of the nonempty ladder `g :: rest`. -/
def ladderLast : Gap → List Gap → Gap
  | g, [] => g
  | _, g' :: rest => ladderLast g' rest

theorem ladderCheck_cons_cons {g g' : Gap} {rest : List Gap}
    (h : ladderCheck (g :: g' :: rest) = true) :
    g.OK ∧ g.Link g' ∧ ladderCheck (g' :: rest) = true := by
  simp only [ladderCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

theorem ladderCheck_head_ok {g : Gap} {rest : List Gap} (h : ladderCheck (g :: rest) = true) :
    g.OK := by
  cases rest with
  | nil => simpa [ladderCheck] using h
  | cons g' rest => exact (ladderCheck_cons_cons h).1

theorem ladderCheck_forall_ok (gs : List Gap) (h : ladderCheck gs = true) : ∀ g ∈ gs, g.OK := by
  induction gs with
  | nil => intro g hg; cases hg
  | cons g₀ rest ih =>
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg'
    · exact ladderCheck_head_ok h
    · cases rest with
      | nil => cases hg'
      | cons g' rest' => exact ih (ladderCheck_cons_cons h).2.2 g hg'

theorem ladderLast_mem (g : Gap) (rest : List Gap) : ladderLast g rest ∈ g :: rest := by
  induction rest generalizing g with
  | nil => exact List.mem_cons_self
  | cons g' rest ih => exact List.mem_cons_of_mem _ (ih g')

/-- **Ladder theorem.** Along a checked ladder `g :: rest`, a real base strictly between the
left endpoint of the first gap and the right endpoint of the last gap whose height-4 tower is an
integer lies inside one of the gaps: between consecutive gaps the tower is trapped strictly
between two consecutive integers. -/
theorem exists_gap_of_ladder (g : Gap) (rest : List Gap)
    (hok : ladderCheck (g :: rest) = true) {x : ℝ} (hL : g.left < x)
    (hU : x < (ladderLast g rest).right)
    (hN : ∃ N : ℤ, FrozenRound5.tetration x 4 = (N : ℝ)) :
    ∃ g' ∈ g :: rest, g'.left < x ∧ x < g'.right := by
  induction rest generalizing g with
  | nil => exact ⟨g, List.mem_cons_self, hL, hU⟩
  | cons g' rest ih =>
    obtain ⟨hgOK, hlink, hrest⟩ := ladderCheck_cons_cons hok
    rcases lt_or_ge x g.right with hxU | hxU
    · exact ⟨g, List.mem_cons_self, hL, hxU⟩
    · rcases le_or_gt x g'.left with hxL | hxL
      · exfalso
        have hg'OK : g'.OK := ladderCheck_head_ok hrest
        have hlow := lt_tetration_of_lowerOK hgOK.2.1
        have hupp := tetration_lt_of_upperOK hg'OK.1
        have h1 : (1 : ℝ) ≤ g.right := cert_one_le_base hgOK.2.1.1 hgOK.2.1.2.1
        have hK : (g'.lo.K : ℝ) = (g.hi.K : ℝ) + 1 := by exact_mod_cast hlink.2
        exact (tetration_four_bracket_of_mem_Icc (a := g.right) (b := g'.left)
          (k := (g.hi.K : ℤ)) h1 (by rw [Int.cast_natCast]; exact hlow)
          (by rw [Int.cast_natCast, ← hK]; exact hupp) ⟨hxU, hxL⟩).2.2 hN
      · obtain ⟨g'', hmem, h1, h2⟩ := ih g' hrest hxL hU
        exact ⟨g'', List.mem_cons_of_mem _ hmem, h1, h2⟩

/-- First gap of the Farey ladder, around the first super-root `t_2`. A gap is written
`⟨⟨p, q, m₂, n₂, m₃, n₃, K⟩, ⟨p, q, m₂, n₂, m₃, n₃, K⟩⟩` (left certificate, right certificate). -/
def fareyHead : Gap := ⟨⟨27497, 19008, 15077, 8838, 27734, 14773, 2⟩, ⟨27646, 19111, 17235, 10103, 30137, 16053, 2⟩⟩

/-- The remaining 43 gaps, around the super-roots `t_3, …, t_45`. The endpoints are
the neighbours of each `t_N` in the Farey sequence of order `20000`. -/
def fareyTail : List Gap := [
  ⟨⟨30239, 19339, 15886, 7897, 50110, 20389, 3⟩, ⟨16809, 10750, 15886, 7897, 24169, 9834, 3⟩⟩,
  ⟨⟨32328, 19951, 1469, 672, 9329, 3248, 4⟩, ⟨175, 108, 1469, 672, 2203, 767, 4⟩⟩,
  ⟨⟨31613, 19097, 24994, 10851, 29220, 9151, 5⟩, ⟨16198, 9785, 24994, 10851, 33751, 10570, 5⟩⟩,
  ⟨⟨33299, 19823, 7507, 3141, 2729, 790, 6⟩, ⟨11710, 6971, 52310, 21887, 81908, 23711, 6⟩⟩,
  ⟨⟨16917, 9962, 36028, 14659, 16143, 4393, 7⟩, ⟨20135, 11857, 26374, 10731, 16143, 4393, 7⟩⟩,
  ⟨⟨22204, 12965, 56127, 22336, 46121, 11933, 8⟩, ⟨27609, 16121, 56127, 22336, 35786, 9259, 8⟩⟩,
  ⟨⟨22833, 13241, 9998, 3907, 45264, 11225, 9⟩, ⟨20912, 12127, 9998, 3907, 40663, 10084, 9⟩⟩,
  ⟨⟨32945, 18996, 471073, 181287, 204435, 48886, 10⟩, ⟨31646, 18247, 2414, 929, 28190, 6741, 10⟩⟩,
  ⟨⟨26363, 15127, 179315, 68106, 127039, 29429, 11⟩, ⟨23226, 13327, 3299, 1253, 47161, 10925, 11⟩⟩,
  ⟨⟨34945, 19967, 32100, 12053, 7259, 1635, 12⟩, ⟨6353, 3630, 20451, 7679, 22514, 5071, 12⟩⟩,
  ⟨⟨19697, 11213, 24926, 9265, 19745, 4337, 13⟩, ⟨27788, 15819, 24926, 9265, 19745, 4337, 13⟩⟩,
  ⟨⟨29818, 16919, 31361, 11552, 2594, 557, 14⟩, ⟨5793, 3287, 41012, 15107, 2594, 557, 14⟩⟩,
  ⟨⟨28087, 15890, 29811, 10892, 13711, 2884, 15⟩, ⟨24193, 13687, 84657, 30931, 58557, 12317, 15⟩⟩,
  ⟨⟨2981, 1682, 14415, 5228, 14021, 2894, 16⟩, ⟨33725, 19029, 24752, 8977, 20891, 4312, 16⟩⟩,
  ⟨⟨26878, 15129, 72347, 26062, 93807, 19028, 17⟩, ⟨9789, 5510, 14063, 5066, 17171, 3483, 17⟩⟩,
  ⟨⟨28768, 16157, 20603, 7376, 29299, 5848, 18⟩, ⟨17045, 9573, 20603, 7376, 37741, 7533, 18⟩⟩,
  ⟨⟨30263, 16962, 23028, 8197, 22637, 4451, 19⟩, ⟨7977, 4471, 23028, 8197, 22637, 4451, 19⟩⟩,
  ⟨⟨35479, 19848, 11125, 3939, 6545, 1269, 20⟩, ⟨631, 353, 11961, 4235, 9392, 1821, 20⟩⟩,
  ⟨⟨5107, 2852, 14172, 4993, 34966, 6691, 21⟩, ⟨32370, 18077, 14172, 4993, 8701, 1665, 21⟩⟩,
  ⟨⟨28721, 16013, 41827, 14668, 13772, 2603, 22⟩, ⟨9368, 5223, 52375, 18367, 56125, 10608, 22⟩⟩,
  ⟨⟨14387, 8009, 36757, 12834, 13880, 2593, 23⟩, ⟨32223, 17938, 30522, 10657, 13880, 2593, 23⟩⟩,
  ⟨⟨33239, 18477, 21928, 7625, 9991, 1846, 24⟩, ⟨3731, 2074, 17899, 6224, 23960, 4427, 24⟩⟩,
  ⟨⟨18574, 10311, 25743, 8917, 20121, 3679, 25⟩, ⟨33747, 18734, 25411, 8802, 35101, 6418, 25⟩⟩,
  ⟨⟨28509, 15806, 31366, 10825, 11727, 2123, 26⟩, ⟨18908, 10483, 48647, 16789, 58751, 10636, 26⟩⟩,
  ⟨⟨28874, 15989, 15079, 5186, 53477, 9590, 27⟩, ⟨8065, 4466, 21438, 7373, 37222, 6675, 27⟩⟩,
  ⟨⟨30462, 16849, 58911, 20194, 57209, 10167, 28⟩, ⟨22357, 12366, 17839, 6115, 29879, 5310, 28⟩⟩,
  ⟨⟨7484, 4135, 35407, 12099, 20881, 3679, 29⟩, ⟨30155, 16661, 15595, 5329, 11902, 2097, 29⟩⟩,
  ⟨⟨28534, 15749, 45546, 15517, 55792, 9749, 30⟩, ⟨29179, 16105, 18445, 6284, 163267, 28529, 30⟩⟩,
  ⟨⟨32603, 17977, 29363, 9975, 25877, 4486, 31⟩, ⟨6003, 3310, 14786, 5023, 17957, 3113, 31⟩⟩,
  ⟨⟨24347, 13412, 13091, 4435, 11747, 2021, 32⟩, ⟨12375, 6817, 24408, 8269, 11747, 2021, 32⟩⟩,
  ⟨⟨3385, 1863, 11625, 3928, 15686, 2679, 33⟩, ⟨34257, 18854, 26467, 8943, 90316, 15425, 33⟩⟩,
  ⟨⟨14221, 7820, 27964, 9425, 40309, 6836, 34⟩, ⟨34405, 18919, 27964, 9425, 32213, 5463, 34⟩⟩,
  ⟨⟨30830, 16939, 6689, 2249, 22720, 3827, 35⟩, ⟨17529, 9631, 94684, 31835, 94917, 15988, 35⟩⟩,
  ⟨⟨29811, 16366, 17884, 5999, 18770, 3141, 36⟩, ⟨9226, 5065, 17884, 5999, 18770, 3141, 36⟩⟩,
  ⟨⟨28259, 15502, 10105, 3382, 24043, 3998, 37⟩, ⟨34302, 18817, 162173, 54277, 103166, 17155, 37⟩⟩,
  ⟨⟨571, 313, 13286, 4437, 3104, 513, 38⟩, ⟨36108, 19793, 28168, 9407, 13729, 2269, 38⟩⟩,
  ⟨⟨30920, 16937, 23309, 7768, 37025, 6083, 39⟩, ⟨22473, 12310, 23309, 7768, 37025, 6083, 39⟩⟩,
  ⟨⟨8409, 4603, 34439, 11454, 21787, 3559, 40⟩, ⟨31663, 17332, 29072, 9669, 21787, 3559, 40⟩⟩,
  ⟨⟨33653, 18409, 36064, 11971, 53414, 8677, 41⟩, ⟨10484, 5735, 40363, 13398, 40179, 6527, 41⟩⟩,
  ⟨⟨29976, 16387, 26679, 8839, 65023, 10506, 42⟩, ⟨23323, 12750, 26679, 8839, 33935, 5483, 42⟩⟩,
  ⟨⟨32960, 18007, 10006, 3309, 31438, 5053, 43⟩, ⟨4263, 2329, 10006, 3309, 27817, 4471, 43⟩⟩,
  ⟨⟨35295, 19271, 11284, 3725, 10537, 1685, 44⟩, ⟨3011, 1644, 11284, 3725, 10537, 1685, 44⟩⟩,
  ⟨⟨19167, 10459, 6597, 2174, 33383, 5312, 45⟩, ⟨17536, 9569, 98867, 32581, 38354, 6103, 45⟩⟩]

/-- The Farey ladder: 44 gaps around the fourth super-roots `t_2, …, t_45`. -/
def fareyLadder : List Gap := fareyHead :: fareyTail

set_option exponentiation.threshold 2000000 in
/-- The whole ladder passes the check: all 264 comparisons of natural powers, the Farey
determinants and the links are evaluated on natural-number literals (`decide`, checked by the
kernel; exponents up to `471073`). -/
theorem fareyLadder_check : ladderCheck fareyLadder = true := by decide

/-- Every gap of the ladder has denominator sum at least `20028`. -/
theorem fareyLadder_den : ∀ g ∈ fareyLadder, 20028 ≤ g.lo.q + g.hi.q := by decide

theorem fareyHead_lo_K : fareyHead.lo.K = 2 := rfl

theorem fareyLadder_last_hi_K : (ladderLast fareyHead fareyTail).hi.K = 45 := by decide

/-- **Farey ladder on `(1, 11/6]`.** A real base `1 < x ≤ 11/6` whose height-4 tower is an
integer lies in one of the 44 open gaps of `fareyLadder`; outside the gaps `^4 x` is trapped
strictly between two consecutive integers. -/
theorem exists_fareyGap_of_tetration_four_int {x : ℝ} (h1 : 1 < x) (h2 : x ≤ 11 / 6)
    (hN : ∃ N : ℤ, FrozenRound5.tetration x 4 = (N : ℝ)) :
    ∃ g ∈ fareyLadder, g.left < x ∧ x < g.right := by
  have hcheck : ladderCheck (fareyHead :: fareyTail) = true := fareyLadder_check
  have hmono := (tetration_strictMonoOn_Ici_one 4 (by norm_num)).monotoneOn
  rcases le_or_gt x fareyHead.left with hx | hx
  · exfalso
    have hOK : fareyHead.OK := ladderCheck_head_ok hcheck
    have hupp : FrozenRound5.tetration fareyHead.left 4 < (fareyHead.lo.K : ℝ) :=
      tetration_lt_of_upperOK hOK.1
    have hK : (fareyHead.lo.K : ℝ) = 2 := by rw [fareyHead_lo_K]; norm_num
    rw [hK] at hupp
    have hlo : 1 < FrozenRound5.tetration x 4 := one_lt_tetration h1 4 (by norm_num)
    have hle : FrozenRound5.tetration x 4 ≤ FrozenRound5.tetration fareyHead.left 4 :=
      hmono (show x ∈ Set.Ici (1 : ℝ) from h1.le)
        (show fareyHead.left ∈ Set.Ici (1 : ℝ) from h1.le.trans hx) hx
    exact not_int_of_strict_bracket (k := 1) (by rw [Int.cast_one]; exact hlo)
      (by rw [Int.cast_one]; linarith) hN
  · rcases lt_or_ge x (ladderLast fareyHead fareyTail).right with hxU | hxU
    · exact exists_gap_of_ladder fareyHead fareyTail hcheck hx hxU hN
    · exfalso
      have hOK := ladderCheck_forall_ok _ hcheck _ (ladderLast_mem fareyHead fareyTail)
      have hlow : ((ladderLast fareyHead fareyTail).hi.K : ℝ) <
          FrozenRound5.tetration (ladderLast fareyHead fareyTail).right 4 :=
        lt_tetration_of_lowerOK hOK.2.1
      have h1' : (1 : ℝ) ≤ (ladderLast fareyHead fareyTail).right :=
        cert_one_le_base hOK.2.1.1 hOK.2.1.2.1
      have hK : ((ladderLast fareyHead fareyTail).hi.K : ℝ) = 45 := by
        rw [fareyLadder_last_hi_K]; norm_num
      rw [hK] at hlow
      exact (tetration_four_bracket_of_mem_Icc (a := (ladderLast fareyHead fareyTail).right)
        (b := 11 / 6) (k := 45) h1' (by rw [Int.cast_ofNat]; exact hlow)
        (by rw [Int.cast_ofNat]; linarith [tetration_eleven_sixths_four_lt]) ⟨hxU, h2⟩).2.2 hN

/-- **Denominator bound on `(1, 11/6]`.** A rational `1 < r ≤ 11/6` whose height-4 tower is an
integer has denominator at least `20028`. -/
theorem den_ge_of_tetration_four_int (r : ℚ) (h1 : 1 < r) (h2 : r ≤ 11 / 6)
    (hN : ∃ N : ℤ, FrozenRound5.tetration (r : ℝ) 4 = (N : ℝ)) : 20028 ≤ r.den := by
  have h2' : (r : ℝ) ≤ 11 / 6 := by
    have h : (r : ℝ) ≤ ((11 / 6 : ℚ) : ℝ) := by exact_mod_cast h2
    simpa using h
  obtain ⟨g, hg, hl, hr⟩ :=
    exists_fareyGap_of_tetration_four_int (x := (r : ℝ)) (by exact_mod_cast h1) h2' hN
  have hOK := ladderCheck_forall_ok fareyLadder fareyLadder_check g hg
  have hD := fareyLadder_den g hg
  have hl' : (g.lo.p : ℚ) / (g.lo.q : ℚ) < r := by
    have h : (((g.lo.p : ℚ) / (g.lo.q : ℚ) : ℚ) : ℝ) < (r : ℝ) := by push_cast; exact hl
    exact_mod_cast h
  have hr' : r < (g.hi.p : ℚ) / (g.hi.q : ℚ) := by
    have h : (r : ℝ) < (((g.hi.p : ℚ) / (g.hi.q : ℚ) : ℚ) : ℝ) := by push_cast; exact hr
    exact_mod_cast h
  have hfg := farey_gap_den_ge hOK.1.1 hOK.2.1.1 hOK.2.2 r hl' hr'
  omega

/-- **Bounded-height regime of `T_R5_4a`.** A positive rational `r ≤ 11/6` with denominator at
most `20000` whose height-4 tower is an integer is an integer (namely `r = 1`). -/
theorem rational_tower_bounded_height (r : ℚ) (hr : 0 < r) (h2 : r ≤ 11 / 6)
    (hden : r.den ≤ 20000) (hN : ∃ N : ℤ, FrozenRound5.tetration (r : ℝ) 4 = (N : ℝ)) :
    ∃ m : ℤ, r = (m : ℚ) := by
  rcases lt_trichotomy r 1 with hlt | heq | hgt
  · exact absurd hN (rat_tetration_four_not_int_of_lt_one r hr hlt)
  · exact ⟨1, by rw [heq]; norm_num⟩
  · have := den_ge_of_tetration_four_int r hgt h2 hN
    omega

/-- Every rational `1 < r ≤ 11/6` with denominator at most `20000` has `^4 r ∉ ℤ`. -/
theorem rat_tetration_four_not_int_of_den_le (r : ℚ) (h1 : 1 < r) (h2 : r ≤ 11 / 6)
    (hden : r.den ≤ 20000) : ¬ ∃ N : ℤ, FrozenRound5.tetration (r : ℝ) 4 = (N : ℝ) := by
  intro hN
  have := den_ge_of_tetration_four_int r h1 h2 hN
  omega

/-! ### Isolated certified brackets up to and beyond the integer base `2` -/

set_option exponentiation.threshold 1000000 in
/-- `281 < ^4(19/10) < 282` (`^4(19/10) ≈ 281.0865`). -/
theorem tetration_nineteen_tenths_four_bracket :
    (281 : ℝ) < FrozenRound5.tetration ((19 : ℝ) / 10) 4 ∧
      FrozenRound5.tetration ((19 : ℝ) / 10) 4 < 282 := by
  have h1 := lt_tetration_of_lowerOK (c := ⟨19, 10, 281, 83, 571, 65, 281⟩) (by decide)
  have h2 := tetration_lt_of_upperOK (c := ⟨19, 10, 149, 44, 167, 19, 282⟩) (by decide)
  simp only [Nat.cast_ofNat] at h1 h2
  exact ⟨h1, h2⟩

theorem tetration_nineteen_tenths_four_not_int :
    ¬ ∃ N : ℤ, FrozenRound5.tetration ((19 : ℝ) / 10) 4 = (N : ℝ) :=
  not_int_of_strict_bracket (k := 281)
    (by rw [Int.cast_ofNat]; exact tetration_nineteen_tenths_four_bracket.1)
    (by rw [Int.cast_ofNat]; linarith [tetration_nineteen_tenths_four_bracket.2])

set_option exponentiation.threshold 1000000 in
/-- **Above the integer base `2`:** `155224 < ^4(201/100) < 155225`
(`^4(201/100) ≈ 155224.0962`). -/
theorem tetration_201_div_100_four_bracket :
    (155224 : ℝ) < FrozenRound5.tetration ((201 : ℝ) / 100) 4 ∧
      FrozenRound5.tetration ((201 : ℝ) / 100) 4 < 155225 := by
  have h1 := lt_tetration_of_lowerOK
    (c := ⟨201, 100, 130669, 32118, 40251, 2351, 155224⟩) (by decide)
  have h2 := tetration_lt_of_upperOK
    (c := ⟨201, 100, 24504, 6023, 2551, 149, 155225⟩) (by decide)
  simp only [Nat.cast_ofNat] at h1 h2
  exact ⟨h1, h2⟩

theorem tetration_201_div_100_four_not_int :
    ¬ ∃ N : ℤ, FrozenRound5.tetration ((201 : ℝ) / 100) 4 = (N : ℝ) :=
  not_int_of_strict_bracket (k := 155224)
    (by rw [Int.cast_ofNat]; exact tetration_201_div_100_four_bracket.1)
    (by rw [Int.cast_ofNat]; linarith [tetration_201_div_100_four_bracket.2])

set_option exponentiation.threshold 1000000 in
/-- **Above the integer base `2`:** `12865825 < ^4(41/20) < 12865826`
(`^4(41/20) ≈ 12865825.1702`). -/
theorem tetration_41_div_20_four_bracket :
    (12865825 : ℝ) < FrozenRound5.tetration ((41 : ℝ) / 20) 4 ∧
      FrozenRound5.tetration ((41 : ℝ) / 20) 4 < 12865826 := by
  have h1 := lt_tetration_of_lowerOK
    (c := ⟨41, 20, 297973, 68404, 407063, 17850, 12865825⟩) (by decide)
  have h2 := tetration_lt_of_upperOK
    (c := ⟨41, 20, 162107, 37214, 85335, 3742, 12865826⟩) (by decide)
  simp only [Nat.cast_ofNat] at h1 h2
  exact ⟨h1, h2⟩

theorem tetration_41_div_20_four_not_int :
    ¬ ∃ N : ℤ, FrozenRound5.tetration ((41 : ℝ) / 20) 4 = (N : ℝ) :=
  not_int_of_strict_bracket (k := 12865825)
    (by rw [Int.cast_ofNat]; exact tetration_41_div_20_four_bracket.1)
    (by rw [Int.cast_ofNat]; linarith [tetration_41_div_20_four_bracket.2])

/-! ## Section 4: exact radical structure of `^2(a/p)` for a prime denominator `p` -/

/-- `v_p((a/p)^k) = -k` for a prime `p` not dividing `a`. -/
theorem padicValRat_div_prime_pow {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (hcop : Nat.Coprime a p)
    (k : ℕ) : padicValRat p (((a : ℚ) / p) ^ k) = -(k : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpa : ¬ p ∣ a := fun h => hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hcop h dvd_rfl)
  have h1 : padicValRat p (a : ℚ) = 0 := by
    rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hpa]; rfl
  rw [padicValRat.pow, padicValRat.div ha0 hp0, h1, padicValRat.self hp.one_lt]
  ring

/-- For a prime `p`, `a > 0` coprime to `p` and an exponent `k` not divisible by `p`, the
rational number `(a/p)^k` is not a `p`-th power in `ℚ` (its `p`-adic valuation is `-k`). -/
theorem pow_ne_div_prime_pow_of_not_dvd {p a k : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hcop : Nat.Coprime a p) (hk : ¬ p ∣ k) (b : ℚ) : b ^ p ≠ ((a : ℚ) / p) ^ k := by
  have : Fact p.Prime := ⟨hp⟩
  intro h
  have hv := congrArg (padicValRat p) h
  rw [padicValRat.pow, padicValRat_div_prime_pow hp ha hcop] at hv
  have hdvd : (p : ℤ) ∣ (k : ℤ) := ⟨-padicValRat p b, by linarith⟩
  exact hk (Int.natCast_dvd_natCast.mp hdvd)

/-- **No rational `p`-th root.** For a prime `p` and `a > 0` coprime to `p`, the rational
number `(a/p)^a` is not a `p`-th power in `ℚ`. -/
theorem pow_ne_div_prime_pow {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (hcop : Nat.Coprime a p)
    (b : ℚ) : b ^ p ≠ ((a : ℚ) / p) ^ a :=
  pow_ne_div_prime_pow_of_not_dvd hp ha hcop
    (fun h => hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hcop h dvd_rfl)) b

/-- **Degree-`p` irreducibility.** `X^p - (a/p)^a` is irreducible over `ℚ` for every prime `p`
and every `a > 0` coprime to `p`. -/
theorem irreducible_X_pow_sub_C_div_prime {p a : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hcop : Nat.Coprime a p) : Irreducible (X ^ p - C (((a : ℚ) / p) ^ a) : ℚ[X]) :=
  (irreducible_X_pow_sub_C_iff_of_prime hp).mpr (pow_ne_div_prime_pow hp ha hcop)

/-- `(^2(a/b))^b = (a/b)^a`: the height-2 tower of a positive rational is a pure radical. -/
theorem tetration_two_pow_den {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    FrozenRound5.tetration ((a : ℝ) / b) 2 ^ b = ((a : ℝ) / b) ^ a := by
  have hpos : (0 : ℝ) < (a : ℝ) / b := div_pos (by exact_mod_cast ha) (by exact_mod_cast hb)
  rw [tetration_two, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le,
    div_mul_cancel₀ _ (by exact_mod_cast hb.ne' : (b : ℝ) ≠ 0), Real.rpow_natCast]

/-- **Minimal polynomial of `^2(a/p)`.** -/
theorem minpoly_tetration_two_div_prime {p a : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hcop : Nat.Coprime a p) :
    minpoly ℚ (FrozenRound5.tetration ((a : ℝ) / p) 2) = X ^ p - C (((a : ℚ) / p) ^ a) := by
  symm
  refine minpoly.eq_of_irreducible_of_monic (irreducible_X_pow_sub_C_div_prime hp ha hcop) ?_
    (monic_X_pow_sub_C _ hp.ne_zero)
  simp only [map_sub, map_pow, aeval_X, aeval_C]
  rw [tetration_two_pow_den ha hp.pos]
  simp

/-- **`[ℚ(^2(a/p)) : ℚ] = p`** (degree of the minimal polynomial). -/
theorem natDegree_minpoly_tetration_two_div_prime {p a : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hcop : Nat.Coprime a p) : (minpoly ℚ (FrozenRound5.tetration ((a : ℝ) / p) 2)).natDegree = p := by
  rw [minpoly_tetration_two_div_prime hp ha hcop, natDegree_X_pow_sub_C]

theorem isIntegral_tetration_two_div {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    IsIntegral ℚ (FrozenRound5.tetration ((a : ℝ) / b) 2) := by
  refine ⟨X ^ b - C (((a : ℚ) / b) ^ a), monic_X_pow_sub_C _ hb.ne', ?_⟩
  simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
  rw [tetration_two_pow_den ha hb]
  simp

/-- **`[ℚ(^2(a/p)) : ℚ] = p`** (dimension of the simple extension). -/
theorem finrank_adjoin_tetration_two_div_prime {p a : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hcop : Nat.Coprime a p) :
    Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {FrozenRound5.tetration ((a : ℝ) / p) 2}) = p := by
  rw [IntermediateField.adjoin.finrank (isIntegral_tetration_two_div ha hp.pos),
    natDegree_minpoly_tetration_two_div_prime hp ha hcop]

/-- `^2(a/p)` is irrational (degree `p ≥ 2`). -/
theorem irrational_tetration_two_div_prime {p a : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hcop : Nat.Coprime a p) : Irrational (FrozenRound5.tetration ((a : ℝ) / p) 2) := by
  rintro ⟨q, hq⟩
  have h := tetration_two_pow_den (a := a) (b := p) ha hp.pos
  rw [← hq] at h
  have h' : ((q ^ p : ℚ) : ℝ) = ((((a : ℚ) / p) ^ a : ℚ) : ℝ) := by push_cast; exact h
  exact pow_ne_div_prime_pow hp ha hcop q (by exact_mod_cast h')

/-- **The `22/7` instance:** `^2(22/7)` has minimal polynomial `X^7 - (22/7)^22` and degree `7`. -/
theorem minpoly_tetration_two_22_div_7 :
    minpoly ℚ (FrozenRound5.tetration ((22 : ℝ) / 7) 2) = X ^ 7 - C (((22 : ℚ) / 7) ^ 22) ∧
      (minpoly ℚ (FrozenRound5.tetration ((22 : ℝ) / 7) 2)).natDegree = 7 ∧
      Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {FrozenRound5.tetration ((22 : ℝ) / 7) 2}) = 7 := by
  have hp : Nat.Prime 7 := by norm_num
  have hcop : Nat.Coprime 22 7 := by decide
  have h1 := minpoly_tetration_two_div_prime hp (a := 22) (by norm_num) hcop
  have h2 := natDegree_minpoly_tetration_two_div_prime hp (a := 22) (by norm_num) hcop
  have h3 := finrank_adjoin_tetration_two_div_prime hp (a := 22) (by norm_num) hcop
  simp only [Nat.cast_ofNat] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-! ### The Eisenstein normal form `γ^p = a^(p-1) * p` -/

/-- **Bezout change of generator.** If `α^p = (a/p)^a` and `u * a + v * p = 1`, then
`γ = a * (α^u * (a/p)^v)⁻¹` satisfies `γ^p = a^(p-1) * p`. -/
theorem eisenstein_generator_pow {p a : ℕ} (hp : 0 < p) (ha : 0 < a) {u v : ℤ}
    (huv : u * a + v * p = 1) {α : ℝ} (hα : α ^ p = ((a : ℝ) / p) ^ a) :
    ((a : ℝ) * (α ^ u * ((a : ℝ) / p) ^ v)⁻¹) ^ p = (a : ℝ) ^ (p - 1) * p := by
  have ha' : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hp' : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hr : (0 : ℝ) < (a : ℝ) / p := div_pos ha' hp'
  have h1 : (α ^ u * ((a : ℝ) / p) ^ v) ^ p = (a : ℝ) / p := by
    have e1 : (α ^ u) ^ p = ((a : ℝ) / p) ^ ((a : ℤ) * u) := by
      rw [← zpow_natCast (α ^ u) p, ← zpow_mul, mul_comm u (p : ℤ), zpow_mul, zpow_natCast, hα,
        ← zpow_natCast ((a : ℝ) / p) a, ← zpow_mul]
    have e2 : (((a : ℝ) / p) ^ v) ^ p = ((a : ℝ) / p) ^ (v * (p : ℤ)) := by
      rw [← zpow_natCast (((a : ℝ) / p) ^ v) p, ← zpow_mul]
    rw [mul_pow, e1, e2, ← zpow_add₀ hr.ne',
      show (a : ℤ) * u + v * (p : ℤ) = 1 by linarith, zpow_one]
  have h2 : (a : ℝ) ^ p = (a : ℝ) ^ (p - 1) * a := by
    rw [← pow_succ, Nat.sub_add_cancel hp]
  rw [mul_pow, inv_pow, h1, h2]
  field_simp

/-- `X^p - a^(p-1) * p` is Eisenstein at the prime `p` when `p ∤ a`. -/
theorem isEisensteinAt_X_pow_sub_C {p a : ℕ} (hp : p.Prime) (hcop : Nat.Coprime a p) :
    (X ^ p - C ((a : ℤ) ^ (p - 1) * (p : ℤ)) : ℤ[X]).IsEisensteinAt (Ideal.span {(p : ℤ)}) := by
  have hpa : ¬ p ∣ a := fun h => hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hcop h dvd_rfl)
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  refine ⟨?_, ?_, ?_⟩
  · rw [(monic_X_pow_sub_C _ hp.ne_zero).leadingCoeff, Ideal.mem_span_singleton]
    exact hpZ.not_dvd_one
  · intro n hn
    rw [natDegree_X_pow_sub_C] at hn
    rw [Ideal.mem_span_singleton, coeff_sub, coeff_X_pow, coeff_C]
    simp only [hn.ne, ↓reduceIte, zero_sub]
    by_cases h0 : n = 0
    · simp only [h0, ↓reduceIte]; exact (dvd_mul_left _ _).neg_right
    · simp only [h0, ↓reduceIte, neg_zero]; exact dvd_zero _
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, coeff_sub, coeff_X_pow, coeff_C]
    simp only [hp.ne_zero.symm, ↓reduceIte, zero_sub, dvd_neg, pow_two]
    intro h
    have h1 : (p : ℤ) ∣ (a : ℤ) ^ (p - 1) :=
      (mul_dvd_mul_iff_right hpZ.ne_zero).mp (by simpa [mul_comm] using h)
    have h2 : (p : ℤ) ∣ (a : ℤ) := hpZ.dvd_of_dvd_pow h1
    exact hpa (Int.natCast_dvd_natCast.mp h2)

/-- **Eisenstein irreducibility over `ℚ`** of the normal form `X^p - a^(p-1) * p`. -/
theorem irreducible_X_pow_sub_C_eisenstein {p a : ℕ} (hp : p.Prime) (hcop : Nat.Coprime a p) :
    Irreducible (X ^ p - C ((a : ℚ) ^ (p - 1) * (p : ℚ)) : ℚ[X]) := by
  have hmonic : (X ^ p - C ((a : ℤ) ^ (p - 1) * (p : ℤ)) : ℤ[X]).Monic :=
    monic_X_pow_sub_C _ hp.ne_zero
  have hirr : Irreducible (X ^ p - C ((a : ℤ) ^ (p - 1) * (p : ℤ)) : ℤ[X]) :=
    (isEisensteinAt_X_pow_sub_C hp hcop).irreducible
      ((Ideal.span_singleton_prime (Nat.prime_iff_prime_int.mp hp).ne_zero).mpr
        (Nat.prime_iff_prime_int.mp hp))
      hmonic.isPrimitive (by rw [natDegree_X_pow_sub_C]; exact hp.pos)
  have h := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmonic.isPrimitive).mp hirr
  simpa using h

/-! ## Section 5: the multi-branch Galois torus law -/

/-- **Torus law in an arbitrary exponential ring.** If `E : K → Kˣ` turns sums into products and
`∑_{j<n} ζ^j = 0`, then `∏_{j<n} E(ζ^j * x) = 1` for every `x`. Only the homomorphism property of
`E` is used. -/
theorem prod_exp_geom_eq_one {K : Type*} [CommRing K] (E : K → Kˣ) (h0 : E 0 = 1)
    (hadd : ∀ a b : K, E (a + b) = E a * E b) {n : ℕ} {ζ : K}
    (hζ : ∑ j ∈ Finset.range n, ζ ^ j = 0) (x : K) :
    ∏ j ∈ Finset.range n, E (ζ ^ j * x) = 1 := by
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → K), E (∑ j ∈ s, f j) = ∏ j ∈ s, E (f j) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [h0]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, hadd, ih]
  rw [← hsum, ← Finset.sum_mul, hζ, zero_mul, h0]

/-- `Fin n` form of the abstract torus law, for a primitive `n`-th root of unity in a field. -/
theorem prod_exp_primitiveRoot_eq_one {K : Type*} [Field K] (E : K → Kˣ) (h0 : E 0 = 1)
    (hadd : ∀ a b : K, E (a + b) = E a * E b) {n : ℕ} (hn : 1 < n) {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) (x : K) :
    ∏ j : Fin n, ((E (ζ ^ (j : ℕ) * x) : Kˣ) : K) = 1 := by
  have h := prod_exp_geom_eq_one E h0 hadd (hζ.geom_sum_eq_zero hn) x
  have h' := congrArg (fun u : Kˣ => (u : K)) h
  simp only [Units.coe_prod, Units.val_one] at h'
  rw [← Finset.prod_range (fun j => ((E (ζ ^ j * x) : Kˣ) : K))]
  exact h'

/-- **Trace-zero relation of the Galois conjugates** `ζ^j β` of a pure radical `β`. -/
theorem sum_galois_conjugates_eq_zero {p : ℕ} (hp : 1 < p) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)
    (β : ℂ) : ∑ j : Fin p, ζ ^ (j : ℕ) * β = 0 := by
  rw [← Finset.sum_mul, ← Finset.sum_range (fun j => ζ ^ j), hζ.geom_sum_eq_zero hp, zero_mul]

/-- **Multi-branch torus law over `ℂ`.** For a primitive `p`-th root of unity `ζ` (`p ≥ 2`) the
`p` branch values `exp(ζ^j β L)` multiply to `1`. -/
theorem prod_exp_galois_branches_eq_one {p : ℕ} (hp : 1 < p) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)
    (β L : ℂ) : ∏ j : Fin p, Complex.exp (ζ ^ (j : ℕ) * β * L) = 1 := by
  rw [← Complex.exp_sum, ← Finset.sum_mul, sum_galois_conjugates_eq_zero hp hζ, zero_mul,
    Complex.exp_zero]

/-- The `j`-th Gelfond–Schneider branch `r ^ (ζ^j * r^r) = exp(ζ^j * r^r * log r)` of the
height-3 tower of a positive real base `r` along a root of unity `ζ`. -/
noncomputable def galoisBranch (r : ℝ) (ζ : ℂ) (j : ℕ) : ℂ :=
  Complex.exp (ζ ^ j * ((FrozenRound5.tetration r 2 : ℝ) : ℂ) * ((Real.log r : ℝ) : ℂ))

/-- The principal branch `j = 0` is the real height-3 tower. -/
theorem galoisBranch_zero {r : ℝ} (hr : 0 < r) (ζ : ℂ) :
    galoisBranch r ζ 0 = ((FrozenRound5.tetration r 3 : ℝ) : ℂ) := by
  unfold galoisBranch
  rw [pow_zero, one_mul, ← Complex.ofReal_mul, ← Complex.ofReal_exp, tetration_succ r 2,
    Real.rpow_def_of_pos hr, mul_comm]

/-- **Torus law for the `p` Galois branches of `^3 r`:** `∏_{j<p} γ_j = 1`. -/
theorem prod_galoisBranch_eq_one {p : ℕ} (hp : 1 < p) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)
    (r : ℝ) : ∏ j : Fin p, galoisBranch r ζ (j : ℕ) = 1 :=
  prod_exp_galois_branches_eq_one hp hζ _ _

/-- **Archimedean size of the branches:** `‖γ_j‖ = (^3 r) ^ Re(ζ^j)`. -/
theorem norm_galoisBranch {r : ℝ} (hr : 0 < r) (ζ : ℂ) (j : ℕ) :
    ‖galoisBranch r ζ j‖ = FrozenRound5.tetration r 3 ^ (ζ ^ j).re := by
  unfold galoisBranch
  rw [Complex.norm_exp, mul_assoc, ← Complex.ofReal_mul, Complex.re_mul_ofReal,
    tetration_succ r 2, ← Real.rpow_mul hr.le, Real.rpow_def_of_pos hr]
  congr 1
  ring

/-- The exponents `ζ^j * ^2(a/b)` of the branches are roots of `X^b - (a/b)^a`. -/
theorem galois_conjugate_pow {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {ζ : ℂ} (hζ : ζ ^ b = 1)
    (j : ℕ) :
    (ζ ^ j * ((FrozenRound5.tetration ((a : ℝ) / b) 2 : ℝ) : ℂ)) ^ b = ((a : ℂ) / b) ^ a := by
  rw [mul_pow, ← pow_mul, mul_comm j b, pow_mul, hζ, one_pow, one_mul, ← Complex.ofReal_pow,
    tetration_two_pow_den ha hb]
  push_cast
  rfl

/-- **The branch exponents are exactly the complex roots of the minimal polynomial**
`X^p - (a/p)^a` of `^2(a/p)`: its `p` Galois conjugates are `ζ^j * ^2(a/p)`, `j < p`. -/
theorem aroots_minpoly_tetration_two_div_prime {p a : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hcop : Nat.Coprime a p) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) :
    (minpoly ℚ (FrozenRound5.tetration ((a : ℝ) / p) 2)).aroots ℂ =
      (Multiset.range p).map (fun j => ζ ^ j * ((FrozenRound5.tetration ((a : ℝ) / p) 2 : ℝ) : ℂ)) := by
  have hroot : (((FrozenRound5.tetration ((a : ℝ) / p) 2 : ℝ) : ℂ)) ^ p = ((a : ℂ) / p) ^ a := by
    have h := galois_conjugate_pow ha hp.pos (hζ.pow_eq_one) 0
    rwa [pow_zero, one_mul] at h
  rw [minpoly_tetration_two_div_prime hp ha hcop, ← hζ.nthRoots_eq hroot]
  unfold aroots nthRoots
  congr 1
  simp

/-- **Coupled form of `^4 r`.** By the torus law the principal branch is the inverse of the
product of the `p - 1` non-principal branches, so `^4 r = exp((∏_{0<j<p} γ_j)⁻¹ * log r)`. -/
theorem tetration_four_eq_exp_inv_prod_branches {p : ℕ} (hp : 1 < p) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) {r : ℝ} (hr : 0 < r) :
    ((FrozenRound5.tetration r 4 : ℝ) : ℂ) =
      Complex.exp ((∏ j ∈ Finset.Ico 1 p, galoisBranch r ζ j)⁻¹ * ((Real.log r : ℝ) : ℂ)) := by
  have hprod : ∏ j ∈ Finset.range p, galoisBranch r ζ j = 1 := by
    rw [Finset.prod_range (fun j => galoisBranch r ζ j)]
    exact prod_galoisBranch_eq_one hp hζ r
  have hsplit : galoisBranch r ζ 0 * ∏ j ∈ Finset.Ico 1 p, galoisBranch r ζ j = 1 := by
    rw [← hprod, Finset.range_eq_Ico]
    exact (Finset.prod_eq_prod_Ico_succ_bot (by omega : 0 < p) _).symm
  have hinv : (∏ j ∈ Finset.Ico 1 p, galoisBranch r ζ j)⁻¹ = galoisBranch r ζ 0 :=
    (eq_inv_of_mul_eq_one_left hsplit).symm
  rw [hinv, galoisBranch_zero hr, ← Complex.ofReal_mul, ← Complex.ofReal_exp, tetration_succ r 3,
    Real.rpow_def_of_pos hr, mul_comm]

/-! ## Section 6: multi-branch Galois coupling stays inside Lock 1 -/

/-- **Schanuel with defect `0` on the algebraic line `ℚ̄ · lam`** (subspace form): every
finite-dimensional `ℚ`-subspace `V` consisting of algebraic multiples `c * lam` satisfies
`dim_ℚ V ≤ trdeg_{ℚ̄} ℚ̄(V ∪ E V)`. All Galois-conjugate branch exponents `ζ^j * β * lam` lie on
this line. -/
def SchanuelOnAlgebraicLine (K : Type) [Field K] [CharZero K] (E : K → Kˣ) (lam : K) : Prop :=
  ∀ V : Submodule ℚ K, FiniteDimensional ℚ V →
    (∀ v ∈ V, ∃ c : K, IsAlgebraic ℚ c ∧ v = c * lam) →
    (Module.finrank ℚ V : Cardinal) ≤
      Algebra.trdeg ↥(algebraicClosure ℚ K)
        (IntermediateField.adjoin ↥(algebraicClosure ℚ K)
          (PiTower.FrozenRound4.expGraphSet (D := ⊤) (fun x => E x.1) V le_top))

/-- **Multi-branch Galois coupling is realized inside the Lock-1 barrier field.** For every
non-integer rational `r > 1` and every integer `N ≥ 2` there is a countable algebraically closed
exponential field `(K, E)` of characteristic `0` with standard kernel `τ ℤ` in which
`E lam = r`, `β = E (r * lam)` is a root of `X^b - r^a` (`r = a/b`), `E (β * lam) = γ`,
`E (γ * lam) = N` (so `^4_lam r = N`), and simultaneously
* every family of root-of-unity conjugate branches obeys the torus law
  `∏_{j<n} E (ζ^j * β * lam) = 1`,
* Schanuel holds with defect `0` on the whole algebraic line `ℚ̄ · lam` (subspace and tuple
  forms; the subspace clause is `SchanuelOnAlgebraicLine K E lam` written out), which contains
  every branch exponent `ζ^j * β * lam`,
* Schanuel holds with defect `1` globally, and fails with defect `0`.

Hence no argument that uses only the exponential-field structure of the Galois branches, their
torus law, and Schanuel-type transcendence-degree counts on algebraic multiples of `log r` can
refute `^4 r ∈ ℤ`. -/
theorem barrier_realizes_galois_branches :
    ∀ r : ℚ, 1 < r → (¬ ∃ m : ℤ, r = (m : ℚ)) → ∀ N : ℤ, 2 ≤ N →
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (τ lam β γ : K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
      (∀ z : K, E z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ) ∧
      ((E lam : Kˣ) : K) = (r : K) ∧
      ((E ((r : K) * lam) : Kˣ) : K) = β ∧
      β ^ r.den = (r : K) ^ r.num.toNat ∧
      IsAlgebraic ℚ β ∧ ¬ (∃ q : ℚ, (q : K) = β) ∧
      ((E (β * lam) : Kˣ) : K) = γ ∧ ((E (γ * lam) : Kˣ) : K) = (N : K) ∧
      Transcendental ℚ γ ∧
      (∀ (n : ℕ) (ζ : K), 1 < n → IsPrimitiveRoot ζ n →
        ∏ j : Fin n, ((E (ζ ^ (j : ℕ) * β * lam) : Kˣ) : K) = 1) ∧
      (∀ V : Submodule ℚ K, FiniteDimensional ℚ V →
        (∀ v ∈ V, ∃ c : K, IsAlgebraic ℚ c ∧ v = c * lam) →
        (Module.finrank ℚ V : Cardinal) ≤
          Algebra.trdeg ↥(algebraicClosure ℚ K)
            (IntermediateField.adjoin ↥(algebraicClosure ℚ K)
              (PiTower.FrozenRound4.expGraphSet (D := ⊤) (fun x => E x.1) V le_top))) ∧
      (∀ (n : ℕ) (c : Fin n → K), (∀ i, IsAlgebraic ℚ (c i)) →
        LinearIndependent ℚ (fun i => c i * lam) →
        (n : Cardinal) ≤
          Algebra.trdeg ↥(algebraicClosure ℚ K)
            (IntermediateField.adjoin ↥(algebraicClosure ℚ K)
              (Set.range (fun i => c i * lam) ∪
                Set.range (fun i => ((E (c i * lam) : Kˣ) : K))))) ∧
      PiTower.BarrierSchanuelDefectAndEulerGs.SatisfiesSchanuelDefect K E 1 ∧
      ¬ PiTower.BarrierSchanuelDefectAndEulerGs.SatisfiesSchanuelDefect K E 0 := by
  intro r hr hnint N hN
  obtain ⟨K, _, _, _, _, E, τ, lam, β, γ, T_r, t, h0, hadd, hsurj, hτ, hβ, hβirr, hγ, ht0, ht1,
    ht2, hE1, hE2, hE3, hE4, hli, hspan, hker, hpred⟩ :=
    PiTower.FrozenRound4.frozen_R4_1b r hr hnint N hN
  have hlam0 : lam ≠ 0 := by
    rintro rfl
    rw [h0, Units.val_one] at hE1
    have : r = 1 := by exact_mod_cast hE1.symm
    linarith
  -- the radical equation `β ^ den = r ^ num`
  have hnum : (0 : ℤ) < r.num := Rat.num_pos.mpr (by linarith)
  have hrad : β ^ r.den = (r : K) ^ r.num.toNat := by
    have hmul : (r : K) * (r.den : K) = (r.num.toNat : K) := by
      have h1 := congrArg (fun q : ℚ => (q : K)) (Rat.mul_den_eq_num r)
      have h2 : ((r.num.toNat : ℕ) : ℤ) = r.num := Int.toNat_of_nonneg hnum.le
      have h3 : ((r.num : ℤ) : K) = ((r.num.toNat : ℕ) : K) := by
        rw [← h2]; push_cast; rfl
      push_cast at h1
      rw [h1, h3]
    have e1 := PiTower.BarrierModelsSatisfyAil.E_nsmul h0 hadd r.den ((r : K) * lam)
    have e2 := PiTower.BarrierModelsSatisfyAil.E_nsmul h0 hadd r.num.toNat lam
    have e3 : r.den • ((r : K) * lam) = r.num.toNat • lam := by
      rw [nsmul_eq_mul, nsmul_eq_mul, ← hmul]; ring
    rw [e3, e2] at e1
    have e4 := congrArg (fun u : Kˣ => (u : K)) e1
    simp only [Units.val_pow_eq_pow_val] at e4
    rw [hE1, hE2] at e4
    exact e4.symm
  -- Schanuel on the algebraic line: `γ * lam ∈ T_r` is not an algebraic multiple of `lam`
  have hlineS : SchanuelOnAlgebraicLine K E lam := by
    intro V hV hline
    have hnot : ¬ T_r ≤ V := by
      intro hle
      have h2 : (t 2 : K) ∈ V := hle (t 2).2
      rw [ht2] at h2
      obtain ⟨c, hc, hcv⟩ := hline _ h2
      have hγc : γ = c := mul_right_cancel₀ hlam0 hcv
      exact hγ (hγc ▸ hc)
    have hP := hpred V hV hnot
    unfold PiTower.FrozenRound4.ZilberPredimNonnegOverQBar at hP
    rw [← Module.finrank_eq_rank] at hP
    exact hP
  -- defect 1 globally, defect 0 fails on `T_r`
  have hD₀ : T_r ≠ ⊥ :=
    PiTower.BarrierSchanuelDefectAndEulerGs.ne_bot_of_linearIndependent_subtype hli
  have hT1 : PiTower.BarrierSchanuelDefectAndEulerGs.SatisfiesSchanuelDefect K E 1 :=
    PiTower.BarrierSchanuelDefectAndEulerGs.satisfiesSchanuelDefect_one_of_predim_avoiding
      E h0 hadd T_r hD₀ hpred
  let lamt : Fin 3 → K := fun j => (t j : K)
  have hlit : LinearIndependent ℚ lamt := hli.map' T_r.subtype T_r.ker_subtype
  let g : Fin 2 → K := ![lam, γ]
  let G : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range g)
  have hlamG : lam ∈ G := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
  have hγG : γ ∈ G := IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩
  have hmemAlg : ∀ z ∈ G, IsAlgebraic ↥G z := fun z hz =>
    isAlgebraic_algebraMap (R := ↥G) (A := K) ⟨z, hz⟩
  have hβG : IsAlgebraic ↥G β := hβ.tower_top ↥G
  have key : ∀ j : Fin 3, IsAlgebraic ↥G (lamt j) ∧ IsAlgebraic ↥G ((E (lamt j) : Kˣ) : K) := by
    intro j
    fin_cases j
    · show IsAlgebraic ↥G (t 0 : K) ∧ IsAlgebraic ↥G ((E (t 0 : K) : Kˣ) : K)
      rw [ht0, hE1]
      exact ⟨hmemAlg _ hlamG, hmemAlg _ (SubfieldClass.ratCast_mem G r)⟩
    · show IsAlgebraic ↥G (t 1 : K) ∧ IsAlgebraic ↥G ((E (t 1 : K) : Kˣ) : K)
      rw [ht1, hE3]
      exact ⟨hβG.mul (hmemAlg _ hlamG), hmemAlg _ hγG⟩
    · show IsAlgebraic ↥G (t 2 : K) ∧ IsAlgebraic ↥G ((E (t 2 : K) : Kˣ) : K)
      rw [ht2, hE4]
      exact ⟨hmemAlg _ (G.mul_mem hγG hlamG), hmemAlg _ (G.intCast_mem N)⟩
  have halg : ∀ x ∈ Set.range lamt ∪ Set.range (fun i => ((E (lamt i) : Kˣ) : K)),
      IsAlgebraic ↥G x := by
    rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact (key j).1
    · exact (key j).2
  have hT0 : ¬ PiTower.BarrierSchanuelDefectAndEulerGs.SatisfiesSchanuelDefect K E 0 :=
    PiTower.BarrierSchanuelDefectAndEulerGs.not_satisfiesSchanuelDefect_of_isAlgebraic
      E 0 lamt hlit g halg (by norm_num)
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, E, τ, lam, β, γ,
    h0, hadd, hsurj, hker, hE1, hE2, hrad, hβ, hβirr, hE3, hE4, hγ, ?_, hlineS, ?_, hT1, hT0⟩
  · intro n ζ hn hζ
    have h := prod_exp_primitiveRoot_eq_one E h0 hadd hn hζ (β * lam)
    simpa only [mul_assoc] using h
  · intro n c hc hlic
    have hV : FiniteDimensional ℚ (Submodule.span ℚ (Set.range (fun i => c i * lam))) :=
      FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
    have hline : ∀ v ∈ Submodule.span ℚ (Set.range (fun i => c i * lam)),
        ∃ d : K, IsAlgebraic ℚ d ∧ v = d * lam := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨i, rfl⟩ := hz
        exact ⟨c i, hc i, rfl⟩
      | zero => exact ⟨0, isAlgebraic_zero, (zero_mul lam).symm⟩
      | add a b _ _ ha hb =>
        obtain ⟨da, hda, rfl⟩ := ha
        obtain ⟨db, hdb, rfl⟩ := hb
        exact ⟨da + db, hda.add hdb, (add_mul da db lam).symm⟩
      | smul q a _ ha =>
        obtain ⟨da, hda, rfl⟩ := ha
        refine ⟨algebraMap ℚ K q * da, (isAlgebraic_algebraMap q).mul hda, ?_⟩
        rw [Algebra.smul_def, mul_assoc]
    have h1 := hlineS _ hV hline
    rw [finrank_span_eq_card hlic, Fintype.card_fin,
      PiTower.BarrierSchanuelDefectAndEulerGs.trdeg_expGraphSet_span_eq E h0 hadd] at h1
    exact h1

/-- Named form of the subspace clause: the barrier field satisfies `SchanuelOnAlgebraicLine` at
`lam` while `^4_lam r = N`. -/
theorem barrier_schanuelOnAlgebraicLine :
    ∀ r : ℚ, 1 < r → (¬ ∃ m : ℤ, r = (m : ℚ)) → ∀ N : ℤ, 2 ≤ N →
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (lam β γ : K),
      ((E lam : Kˣ) : K) = (r : K) ∧ ((E (β * lam) : Kˣ) : K) = γ ∧
      ((E (γ * lam) : Kˣ) : K) = (N : K) ∧ SchanuelOnAlgebraicLine K E lam := by
  intro r hr hnint N hN
  obtain ⟨K, i1, i2, i3, i4, E, τ, lam, β, γ, -, -, -, -, hE1, -, -, -, -, hE3, hE4, -, -, hline,
    -, -, -⟩ := barrier_realizes_galois_branches r hr hnint N hN
  exact ⟨K, i1, i2, i3, i4, E, lam, β, γ, hE1, hE3, hE4, hline⟩

/-! ## Section 7: the `p` Galois branches are free in the barrier field -/

/-- `1, ζ, …, ζ^(p-2)` are `ℚ`-linearly independent for a primitive `p`-th root of unity `ζ`
(`p` prime) in a field of characteristic `0`. -/
theorem linearIndependent_primitiveRoot_pow {K : Type} [Field K] [CharZero K] {p : ℕ}
    (hp : p.Prime) {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    LinearIndependent ℚ (fun j : Fin (p - 1) => ζ ^ (j : ℕ)) := by
  have hdeg : (minpoly ℚ ζ).natDegree = p - 1 := by
    rw [← cyclotomic_eq_minpoly_rat hζ hp.pos, natDegree_cyclotomic, Nat.totient_prime hp]
  exact (linearIndependent_pow (K := ℚ) ζ).comp (Fin.cast hdeg.symm) (Fin.cast_injective _)

/-- `[ℚ(ζ_p) : ℚ] = p - 1`. -/
theorem finrank_adjoin_primitiveRoot {K : Type} [Field K] [CharZero K] {p : ℕ} (hp : p.Prime)
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {ζ}) = p - 1 := by
  have hint : IsIntegral ℚ ζ :=
    IsIntegral.of_pow hp.pos (by rw [hζ.pow_eq_one]; exact isIntegral_one)
  rw [IntermediateField.adjoin.finrank hint, ← cyclotomic_eq_minpoly_rat hζ hp.pos,
    natDegree_cyclotomic, Nat.totient_prime hp]

/-- **Linear disjointness of a degree-`p` element from `ℚ(ζ_p)`.** If `β` has degree `p` over
`ℚ`, then `1, β, ζ β, …, ζ^(p-2) β` are `ℚ`-linearly independent (`β ∉ ℚ(ζ_p)` because
`p ∤ p - 1`). -/
theorem linearIndependent_cons_one_conjugates {K : Type} [Field K] [CharZero K] {p : ℕ}
    (hp : p.Prime) {ζ β : K} (hζ : IsPrimitiveRoot ζ p) (hβint : IsIntegral ℚ β)
    (hβdeg : (minpoly ℚ β).natDegree = p) :
    LinearIndependent ℚ
      (Fin.cons (1 : K) (fun j : Fin (p - 1) => ζ ^ (j : ℕ) * β) : Fin (p - 1 + 1) → K) := by
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [minpoly.zero, natDegree_X] at hβdeg
    exact hp.one_lt.ne hβdeg
  have hpow := linearIndependent_primitiveRoot_pow hp hζ
  refine LinearIndependent.finCons ?_ ?_
  · exact hpow.map' (LinearMap.mulRight ℚ β)
      (LinearMap.ker_eq_bot.mpr (mul_left_injective₀ hβ0))
  · intro hmem
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hmem
    have hsβ : (∑ j : Fin (p - 1), c j • ζ ^ (j : ℕ)) * β = 1 := by
      rw [Finset.sum_mul, ← hc]
      exact Finset.sum_congr rfl (fun j _ => smul_mul_assoc _ _ _)
    have hζL : ζ ∈ IntermediateField.adjoin ℚ {ζ} :=
      IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton ζ)
    have hsL : (∑ j : Fin (p - 1), c j • ζ ^ (j : ℕ)) ∈ IntermediateField.adjoin ℚ {ζ} := by
      refine sum_mem (fun j _ => ?_)
      rw [Algebra.smul_def]
      exact mul_mem (IntermediateField.algebraMap_mem _ _) (pow_mem hζL _)
    have hβL : β ∈ IntermediateField.adjoin ℚ {ζ} := by
      rw [eq_inv_of_mul_eq_one_right hsβ]
      exact inv_mem hsL
    have hdvd := minpoly.degree_dvd (K := ℚ) (L := ↥(IntermediateField.adjoin ℚ {ζ}))
      (x := ⟨β, hβL⟩) (IntermediateField.isIntegral_iff.mpr hβint)
    rw [IntermediateField.minpoly_eq, hβdeg, finrank_adjoin_primitiveRoot hp hζ] at hdvd
    have h1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hdvd
    have h2 := hp.one_lt
    omega

/-- **All `p` Galois branches are free in the barrier field.** For a prime `p`, `a > p` coprime
to `p` and `N ≥ 2` there is a countable algebraically closed exponential field in which
`^4_lam (a/p) = N`, the `p` conjugate branch values `γ_j = E (ζ^j * β * lam)` (`β` of degree `p`
over `ℚ`, `ζ` a primitive `p`-th root of unity) satisfy the torus law `∏_{j<p} γ_j = 1`, and
the `p` elements `lam, γ_0, …, γ_{p-2}` generate a field of transcendence degree exactly `p`
over `ℚ̄`. Apart from the torus law the branches carry no algebraic relation, as Schanuel's
conjecture predicts for `ℂ`. -/
theorem barrier_galois_branches_free {p a : ℕ} (hp : p.Prime) (hcop : Nat.Coprime a p)
    (hpa : p < a) (N : ℤ) (hN : 2 ≤ N) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (lam β γ ζ : K),
      E 0 = 1 ∧ (∀ x y : K, E (x + y) = E x * E y) ∧
      IsPrimitiveRoot ζ p ∧
      ((E lam : Kˣ) : K) = (a : K) / (p : K) ∧
      β ^ p = ((a : K) / (p : K)) ^ a ∧
      (minpoly ℚ β).natDegree = p ∧
      ((E (β * lam) : Kˣ) : K) = γ ∧ ((E (γ * lam) : Kˣ) : K) = (N : K) ∧
      ∏ j : Fin p, ((E (ζ ^ (j : ℕ) * β * lam) : Kˣ) : K) = 1 ∧
      Algebra.trdeg ↥(algebraicClosure ℚ K)
          (IntermediateField.adjoin ↥(algebraicClosure ℚ K)
            ({lam} ∪ Set.range (fun j : Fin (p - 1) =>
              ((E (ζ ^ (j : ℕ) * β * lam) : Kˣ) : K)))) = (p : Cardinal) := by
  have ha : 0 < a := lt_trans hp.pos hpa
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hr1 : 1 < (a : ℚ) / p := by
    rw [one_lt_div (by exact_mod_cast hp.pos)]
    exact_mod_cast hpa
  have hnint : ¬ ∃ m : ℤ, (a : ℚ) / p = (m : ℚ) := by
    rintro ⟨m, hm⟩
    have h1 : (a : ℚ) = (m : ℚ) * p := by rw [← hm]; field_simp
    have h2 : (a : ℤ) = m * (p : ℤ) := by exact_mod_cast h1
    have h3 : (p : ℤ) ∣ (a : ℤ) := ⟨m, by rw [h2]; ring⟩
    exact hp.one_lt.ne'
      (Nat.eq_one_of_dvd_coprimes hcop (Int.natCast_dvd_natCast.mp h3) dvd_rfl)
  obtain ⟨K, _, _, _, _, E, τ, lam, β, γ, h0, hadd, -, -, hE1, hE2, -, hβalg, -, hE3, hE4, -,
    htorus, -, htuple, -, -⟩ := barrier_realizes_galois_branches _ hr1 hnint N hN
  have hrK : (((a : ℚ) / p : ℚ) : K) = (a : K) / (p : K) := by push_cast; rfl
  have hpK : (p : K) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [hrK] at hE1 hE2
  have hlam0 : lam ≠ 0 := by
    rintro rfl
    rw [h0, Units.val_one] at hE1
    have h1 : (p : K) = (a : K) := by
      field_simp at hE1
      exact hE1
    have h2 : p = a := by exact_mod_cast h1
    omega
  -- the radical equation `β ^ p = (a / p) ^ a`
  have hrad : β ^ p = ((a : K) / (p : K)) ^ a := by
    have e1 := PiTower.BarrierModelsSatisfyAil.E_nsmul h0 hadd p ((a : K) / (p : K) * lam)
    have e2 := PiTower.BarrierModelsSatisfyAil.E_nsmul h0 hadd a lam
    have e3 : p • ((a : K) / (p : K) * lam) = a • lam := by
      rw [nsmul_eq_mul, nsmul_eq_mul]
      field_simp
    rw [e3, e2] at e1
    have e4 := congrArg (fun u : Kˣ => (u : K)) e1
    simp only [Units.val_pow_eq_pow_val] at e4
    rw [hE1, hE2] at e4
    exact e4.symm
  have hmin : minpoly ℚ β = X ^ p - C (((a : ℚ) / p) ^ a) := by
    symm
    refine minpoly.eq_of_irreducible_of_monic (irreducible_X_pow_sub_C_div_prime hp ha hcop) ?_
      (monic_X_pow_sub_C _ hp.ne_zero)
    simp only [map_sub, map_pow, aeval_X, aeval_C]
    rw [hrad]
    simp
  have hdeg : (minpoly ℚ β).natDegree = p := by rw [hmin, natDegree_X_pow_sub_C]
  have : NeZero ((p : ℕ) : K) := ⟨hpK⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K p
  have hζint : IsIntegral ℚ ζ :=
    IsIntegral.of_pow hp.pos (by rw [hζ.pow_eq_one]; exact isIntegral_one)
  -- the `p`-tuple of algebraic directions `1, β, ζ β, …, ζ^(p-2) β`
  have hc_alg : ∀ i : Fin (p - 1 + 1),
      IsAlgebraic ℚ ((Fin.cons (1 : K) (fun j : Fin (p - 1) => ζ ^ (j : ℕ) * β) :
        Fin (p - 1 + 1) → K) i) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cons_zero]; exact isAlgebraic_one
    · rw [Fin.cons_succ]
      exact ((hζint.pow _).mul hβalg.isIntegral).isAlgebraic
  have hc_li := linearIndependent_cons_one_conjugates hp hζ hβalg.isIntegral hdeg
  have hc_li' : LinearIndependent ℚ (fun i : Fin (p - 1 + 1) =>
      (Fin.cons (1 : K) (fun j : Fin (p - 1) => ζ ^ (j : ℕ) * β) : Fin (p - 1 + 1) → K) i * lam) :=
    hc_li.map' (LinearMap.mulRight ℚ lam) (LinearMap.ker_eq_bot.mpr (mul_left_injective₀ hlam0))
  have h1 := htuple (p - 1 + 1) _ hc_alg hc_li'
  have hle : IntermediateField.adjoin ↥(algebraicClosure ℚ K)
      (Set.range (fun i : Fin (p - 1 + 1) =>
          (Fin.cons (1 : K) (fun j : Fin (p - 1) => ζ ^ (j : ℕ) * β) :
            Fin (p - 1 + 1) → K) i * lam) ∪
        Set.range (fun i : Fin (p - 1 + 1) =>
          ((E ((Fin.cons (1 : K) (fun j : Fin (p - 1) => ζ ^ (j : ℕ) * β) :
            Fin (p - 1 + 1) → K) i * lam) : Kˣ) : K))) ≤
      IntermediateField.adjoin ↥(algebraicClosure ℚ K)
        ({lam} ∪ Set.range (fun j : Fin (p - 1) =>
          ((E (ζ ^ (j : ℕ) * β * lam) : Kˣ) : K))) := by
    rw [IntermediateField.adjoin_le_iff]
    have hlamS : lam ∈ IntermediateField.adjoin ↥(algebraicClosure ℚ K)
        ({lam} ∪ Set.range (fun j : Fin (p - 1) =>
          ((E (ζ ^ (j : ℕ) * β * lam) : Kˣ) : K))) :=
      IntermediateField.subset_adjoin _ _ (Or.inl rfl)
    have halgmem : ∀ z : K, IsAlgebraic ℚ z →
        z ∈ IntermediateField.adjoin ↥(algebraicClosure ℚ K)
          ({lam} ∪ Set.range (fun j : Fin (p - 1) =>
            ((E (ζ ^ (j : ℕ) * β * lam) : Kˣ) : K))) := fun z hz =>
      IntermediateField.algebraMap_mem _
        (⟨z, mem_algebraicClosure_iff.mpr hz⟩ : ↥(algebraicClosure ℚ K))
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact mul_mem (halgmem _ (hc_alg i)) hlamS
    · refine Fin.cases ?_ (fun j => ?_) i
      · show ((E ((Fin.cons (1 : K) (fun j : Fin (p - 1) => ζ ^ (j : ℕ) * β) :
            Fin (p - 1 + 1) → K) 0 * lam) : Kˣ) : K) ∈ _
        rw [Fin.cons_zero, one_mul, hE1]
        refine halgmem _ ?_
        rw [div_eq_mul_inv]
        exact (isAlgebraic_natCast a).mul (isAlgebraic_natCast p).inv
      · show ((E ((Fin.cons (1 : K) (fun j : Fin (p - 1) => ζ ^ (j : ℕ) * β) :
            Fin (p - 1 + 1) → K) j.succ * lam) : Kˣ) : K) ∈ _
        rw [Fin.cons_succ]
        exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨j, rfl⟩)
  have h2 := trdeg_le_of_injective (IntermediateField.inclusion hle)
    (IntermediateField.inclusion_injective hle)
  have hcast : ((p - 1 + 1 : ℕ) : Cardinal) = (p : Cardinal) := by
    rw [Nat.sub_add_cancel hp.one_lt.le]
  have hupper : Algebra.trdeg ↥(algebraicClosure ℚ K)
      (IntermediateField.adjoin ↥(algebraicClosure ℚ K)
        ({lam} ∪ Set.range (fun j : Fin (p - 1) =>
          ((E (ζ ^ (j : ℕ) * β * lam) : Kˣ) : K)))) ≤ (p : Cardinal) := by
    refine (PiTower.ExponentialFieldBarrier.trdeg_adjoin_le_card
      (K := ↥(algebraicClosure ℚ K)) (E := K) _).trans ?_
    refine (Cardinal.mk_union_le _ _).trans ?_
    have hs : Cardinal.mk ({lam} : Set K) = 1 := Cardinal.mk_singleton lam
    have hr : Cardinal.mk (Set.range (fun j : Fin (p - 1) =>
        ((E (ζ ^ (j : ℕ) * β * lam) : Kˣ) : K))) ≤ ((p - 1 : ℕ) : Cardinal) := by
      refine Cardinal.mk_range_le.trans ?_
      rw [Cardinal.mk_fin]
    calc Cardinal.mk ({lam} : Set K) + Cardinal.mk (Set.range (fun j : Fin (p - 1) =>
          ((E (ζ ^ (j : ℕ) * β * lam) : Kˣ) : K)))
        ≤ 1 + ((p - 1 : ℕ) : Cardinal) := by rw [hs]; exact add_le_add le_rfl hr
      _ = (p : Cardinal) := by
          rw [← hcast, Nat.cast_add, Nat.cast_one, add_comm]
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, E, lam, β, γ, ζ, h0, hadd,
    hζ, hE1, hrad, hdeg, hE3, hE4, htorus p ζ hp.one_lt hζ,
    le_antisymm hupper ((hcast.symm.trans_le h1).trans h2)⟩

/-! ## Section 8: specializations to `22/7` and O3 hypothesis-necessity witnesses -/

/-- **`22/7` branches over `ℂ`.** With `ζ₇ = exp(2πi/7)`, the seven Gelfond–Schneider branches
`γ_j = (22/7)^(ζ₇^j * ^2(22/7))` multiply to `1`, the principal one is the real tower `^3(22/7)`,
and the seven exponents are exactly the complex roots of `X^7 - (22/7)^22`. -/
theorem galois_branches_22_div_7 :
    IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (7 : ℕ))) 7 ∧
    (∏ j : Fin 7, galoisBranch ((22 : ℝ) / 7) (Complex.exp (2 * Real.pi * Complex.I / (7 : ℕ)))
      (j : ℕ)) = 1 ∧
    galoisBranch ((22 : ℝ) / 7) (Complex.exp (2 * Real.pi * Complex.I / (7 : ℕ))) 0 =
      ((FrozenRound5.tetration ((22 : ℝ) / 7) 3 : ℝ) : ℂ) ∧
    (minpoly ℚ (FrozenRound5.tetration ((22 : ℝ) / 7) 2)).aroots ℂ =
      (Multiset.range 7).map (fun j =>
        Complex.exp (2 * Real.pi * Complex.I / (7 : ℕ)) ^ j *
          ((FrozenRound5.tetration ((22 : ℝ) / 7) 2 : ℝ) : ℂ)) := by
  have hζ := Complex.isPrimitiveRoot_exp 7 (by norm_num)
  have hp : Nat.Prime 7 := by norm_num
  have hroots := aroots_minpoly_tetration_two_div_prime hp (a := 22) (by norm_num) (by decide) hζ
  simp only [Nat.cast_ofNat] at hroots
  exact ⟨hζ, prod_galoisBranch_eq_one (by norm_num) hζ _, galoisBranch_zero (by norm_num) _,
    hroots⟩

/-- **`22/7` inside Lock 1.** For every integer `N ≥ 2` there is a countable algebraically
closed exponential field in which `^4_lam (22/7) = N`, the seven Galois branches obey the torus
law, and `lam, γ_0, …, γ_5` have transcendence degree exactly `7` over `ℚ̄`. -/
theorem barrier_22_div_7_galois_branches_free (N : ℤ) (hN : 2 ≤ N) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (lam β γ ζ : K),
      E 0 = 1 ∧ (∀ x y : K, E (x + y) = E x * E y) ∧
      IsPrimitiveRoot ζ 7 ∧
      ((E lam : Kˣ) : K) = (22 : K) / 7 ∧
      β ^ 7 = ((22 : K) / 7) ^ 22 ∧
      (minpoly ℚ β).natDegree = 7 ∧
      ((E (β * lam) : Kˣ) : K) = γ ∧ ((E (γ * lam) : Kˣ) : K) = (N : K) ∧
      ∏ j : Fin 7, ((E (ζ ^ (j : ℕ) * β * lam) : Kˣ) : K) = 1 ∧
      Algebra.trdeg ↥(algebraicClosure ℚ K)
          (IntermediateField.adjoin ↥(algebraicClosure ℚ K)
            ({lam} ∪ Set.range (fun j : Fin 6 =>
              ((E (ζ ^ (j : ℕ) * β * lam) : Kˣ) : K)))) = ((7 : ℕ) : Cardinal) := by
  obtain ⟨K, i1, i2, i3, i4, E, lam, β, γ, ζ, h⟩ :=
    barrier_galois_branches_free (p := 7) (a := 22) (by norm_num) (by decide) (by norm_num) N hN
  refine ⟨K, i1, i2, i3, i4, E, lam, β, γ, ζ, ?_⟩
  simpa only [Nat.cast_ofNat] using h

/-! ### O3 witnesses -/

/-- `^4 1 = 1`: the bound `x < 1` of the sub-unit regime is sharp, and the integer escape
`∃ m, r = m` in `T_R5_4a` is needed. -/
theorem o3_tetration_one_four : FrozenRound5.tetration ((1 : ℚ) : ℝ) 4 = ((1 : ℤ) : ℝ) := by
  rw [Rat.cast_one, tetration_base_one, Int.cast_one]

theorem tetration_two_four : FrozenRound5.tetration 2 4 = 65536 := by
  rw [tetration_four]
  norm_num

/-- `^4 2 = 65536 ∈ ℤ`: height-4 integrality does occur at integer bases, so the non-integrality
of the base is needed. -/
theorem o3_tetration_two_four : ∃ N : ℤ, FrozenRound5.tetration ((2 : ℚ) : ℝ) 4 = (N : ℝ) :=
  ⟨65536, by rw [Rat.cast_ofNat, tetration_two_four]; norm_num⟩

theorem superRoot4_65536 : superRoot4 65536 = 2 :=
  superRoot_eq_of_tetration_eq (by norm_num) (by norm_num)
    (by rw [tetration_two_four]; norm_num)

/-- `t_65536 = 2` is rational: the hypothesis `∀ m, ^4 m ≠ N` of the super-root form is
needed. -/
theorem o3_superRoot4_65536_rational : ¬ Irrational (superRoot4 65536) := by
  rw [superRoot4_65536]
  intro h
  exact h ⟨2, by norm_num⟩

theorem superRoot4_zero : superRoot4 0 = 0 := by
  have hempty : {t : ℝ | 1 ≤ t ∧ FrozenRound5.tetration t 4 ≤ ((0 : ℕ) : ℝ)} = ∅ := by
    refine Set.eq_empty_of_forall_notMem ?_
    rintro t ⟨ht, ht0⟩
    have h1 := one_le_tetration ht 4
    rw [Nat.cast_zero] at ht0
    linarith
  unfold superRoot4 superRoot
  rw [hempty, Real.sSup_empty]

/-- `N = 0` is not of the form `^4 m`, yet `t_0 = 0` is rational: the hypothesis `2 ≤ N` of the
super-root form is needed. -/
theorem o3_superRoot4_zero :
    (∀ m : ℕ, FrozenRound5.tetration (m : ℝ) 4 ≠ ((0 : ℕ) : ℝ)) ∧ ¬ Irrational (superRoot4 0) := by
  refine ⟨fun m hm => ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · rw [Nat.cast_zero, tetration_base_zero_four] at hm
      norm_num at hm
    · have h1 := one_le_tetration (x := (m : ℝ)) (by exact_mod_cast hmpos) 4
      rw [hm, Nat.cast_zero] at h1
      linarith
  · rw [superRoot4_zero]
    intro h
    exact h ⟨0, by norm_num⟩

theorem tetration_two_nine_fourths_sq : FrozenRound5.tetration ((9 : ℝ) / 4) 2 ^ 2 = ((3 : ℝ) / 2) ^ 9 := by
  have h4 := tetration_two_pow_den (a := 9) (b := 4) (by norm_num) (by norm_num)
  simp only [Nat.cast_ofNat] at h4
  have hpos : 0 < FrozenRound5.tetration ((9 : ℝ) / 4) 2 := tetration_pos (by norm_num) 2
  refine (pow_left_inj₀ (by positivity) (by positivity) (two_ne_zero)).mp ?_
  rw [← pow_mul, h4]
  norm_num

/-- **`r = 9/4`: composite denominators can lose degree.** `^2(9/4)` has minimal polynomial
`X^2 - (3/2)^9` of degree `2 < 4`, so primality of the denominator is needed for the
degree-`b` statement. -/
theorem o3_minpoly_tetration_two_nine_fourths :
    minpoly ℚ (FrozenRound5.tetration ((9 : ℝ) / 4) 2) = X ^ 2 - C (((3 : ℚ) / 2) ^ 9) ∧
      (minpoly ℚ (FrozenRound5.tetration ((9 : ℝ) / 4) 2)).natDegree = 2 := by
  have hirr : Irreducible (X ^ 2 - C (((3 : ℚ) / 2) ^ 9) : ℚ[X]) := by
    refine (irreducible_X_pow_sub_C_iff_of_prime Nat.prime_two).mpr (fun b => ?_)
    have h := pow_ne_div_prime_pow_of_not_dvd (p := 2) (a := 3) (k := 9) Nat.prime_two
      (by norm_num) (by decide) (by decide) b
    simpa only [Nat.cast_ofNat] using h
  have hmin : minpoly ℚ (FrozenRound5.tetration ((9 : ℝ) / 4) 2) = X ^ 2 - C (((3 : ℚ) / 2) ^ 9) := by
    symm
    refine minpoly.eq_of_irreducible_of_monic hirr ?_ (monic_X_pow_sub_C _ two_ne_zero)
    simp only [map_sub, map_pow, aeval_X, aeval_C]
    rw [tetration_two_nine_fourths_sq]
    simp
  exact ⟨hmin, by rw [hmin, natDegree_X_pow_sub_C]⟩

/-- For `r = 9/4` the radical polynomial `X^4 - (9/4)^9` is reducible over `ℚ`. -/
theorem o3_X_pow_four_sub_C_nine_fourths_reducible :
    ¬ Irreducible (X ^ 4 - C (((9 : ℚ) / 4) ^ 9) : ℚ[X]) := by
  have hfac : (X ^ 4 - C (((9 : ℚ) / 4) ^ 9) : ℚ[X]) =
      (X ^ 2 - C (((3 : ℚ) / 2) ^ 9)) * (X ^ 2 + C (((3 : ℚ) / 2) ^ 9)) := by
    have hc : ((9 : ℚ) / 4) ^ 9 = ((3 : ℚ) / 2) ^ 9 * ((3 : ℚ) / 2) ^ 9 := by norm_num
    rw [hc, C_mul]
    ring
  intro hirr
  rw [hfac] at hirr
  rcases hirr.isUnit_or_isUnit rfl with h | h
  · have h0 := natDegree_eq_zero_of_isUnit h
    rw [natDegree_X_pow_sub_C] at h0
    norm_num at h0
  · have h0 := natDegree_eq_zero_of_isUnit h
    rw [natDegree_X_pow_add_C] at h0
    norm_num at h0

/-- Coprimality of numerator and denominator is needed for the no-root lemma: `(2/2)^2 = 1^2`. -/
theorem o3_pow_eq_div_prime_pow_of_not_coprime :
    ∃ b : ℚ, b ^ 2 = (((2 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) ^ 2 :=
  ⟨1, by norm_num⟩

/-- The torus law needs a primitive root: for `ζ = 1` and `p = 2` the product is `e^2 ≠ 1`. -/
theorem o3_torus_law_needs_primitive_root :
    ∏ j : Fin 2, Complex.exp ((1 : ℂ) ^ (j : ℕ) * 1 * 1) ≠ 1 := by
  rw [Fin.prod_univ_two]
  simp only [one_pow, mul_one]
  rw [← Complex.exp_add]
  intro h
  have h2 : Complex.exp (1 + 1) = ((Real.exp 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    norm_num
  rw [h2] at h
  have h3 : Real.exp 2 = 1 := by exact_mod_cast h
  have h4 := Real.add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num)
  linarith

end PiTower.MoonshotRationalTowerGaloisAndBounds
