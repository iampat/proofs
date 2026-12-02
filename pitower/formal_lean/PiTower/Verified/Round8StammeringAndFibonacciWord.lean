import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Int.GCD
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Infix
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import PiTower.Verified.Round8RidoutFiniteSet

/-
# Stammering Criterion, Dyadic Block Parity, and Fibonacci Word Transcendence

This module proves:
- `exists_periodic_approximant`: periodic digit approximant bound for base-`b` expansions
  that stammer on `[u, L)` with period `v`.
- `transcendental_of_stammering_digits`: stammering criterion in the range of Ridout's theorem
  (repetition exponent above `2`) for irrational base-`b` digit series, via `ridout_finite_set`.
- `irrational_digitSeries_of_not_eventually_periodic`: irrationality of non-eventually-periodic
  base-`b` digit series.
- `transcendental_stammering_base_series`: ratio-form stammering criterion.
- `transcendental_dyadic_block_parity_series`: transcendence of the dyadic block parity
  series in every integer base `b ≥ 2`.
- `transcendental_fibonacci_word_all_bases`: transcendence of the Fibonacci Sturmian word
  digit series in every integer base `b ≥ 2`.
- O3 specification controls `o3_stammering_needs_irrational`,
  `o3_dyadic_block_parity_stammers`, and `o3_fibWord_prefix_eight`.
-/

namespace PiTower.Round8StammeringAndFibonacciWord

/- Section 1: Definitions and Seed Lemmas -/

/-- Base-`b` digit series `∑' n : ℕ, (a n : ℝ) / (b : ℝ) ^ (n + 1)`. -/
noncomputable def digitSeries (b : ℕ) (a : ℕ → ℕ) : ℝ :=
  ∑' n : ℕ, (a n : ℝ) / (b : ℝ) ^ (n + 1)

/-- Finite Fibonacci words: `[0]`, `[0, 1]`, then `W (k + 2) = W (k + 1) ++ W k`. -/
def fibWordAux : ℕ → List ℕ
  | 0 => [0]
  | 1 => [0, 1]
  | k + 2 => fibWordAux (k + 1) ++ fibWordAux k

/-- The infinite Fibonacci word, read off the finite words. -/
def fibWord (n : ℕ) : ℕ := (fibWordAux (n + 2)).getD n 0

/-- Cell inequality behind the grid of exponents of the stammering criterion. -/
theorem stammer_cell_inequality :
    ∀ δ x s y : ℝ, 0 < δ → 0 < s → s ≤ y → (1 + δ) * y + x ≤ 1 →
      1 + min 1 (x / s) + δ ≤ 1 / s := by
  intro δ x s y hδ hs hsy hyp
  rw [le_div_iff₀ hs]
  rcases le_total (x / s) 1 with h | h
  · rw [min_eq_right h]
    have hxs : x / s * s = x := div_mul_cancel₀ x hs.ne'
    have h1 : (1 + x / s + δ) * s = s + x + δ * s := by rw [add_mul, add_mul, hxs]; ring
    rw [h1]
    nlinarith
  · rw [min_eq_left h]
    have hsx : s ≤ x := by
      have := (le_div_iff₀ hs).mp h
      linarith
    nlinarith

/-- The ratio form of the stammering hypothesis (initial segment at most `C_u` periods, match at
least `(1 + ε)` periods) implies the window form with `δ = ε / (1 + C_u)`. -/
theorem stammer_ratio_form_implies_window_form :
    ∀ (C_u : ℕ) (ε : ℝ) (u v m : ℕ), 0 < ε → u ≤ C_u * v → (1 + ε) * (v : ℝ) ≤ (m : ℝ) →
      (2 + ε / (1 + (C_u : ℝ))) * (v : ℝ) + (1 + ε / (1 + (C_u : ℝ))) * (u : ℝ) ≤
        ((u + v + m : ℕ) : ℝ) := by
  intro C ε u v m hε hu hm
  have hC : (0 : ℝ) < 1 + (C : ℝ) := by positivity
  have hu' : (u : ℝ) ≤ (C : ℝ) * (v : ℝ) := by exact_mod_cast hu
  set δ : ℝ := ε / (1 + (C : ℝ)) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδC : δ * (1 + (C : ℝ)) = ε := by rw [hδ]; field_simp
  have h1 : δ * (u : ℝ) ≤ δ * ((C : ℝ) * (v : ℝ)) := mul_le_mul_of_nonneg_left hu' hδ0
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) v]

/-- The window inequality of the Fibonacci word with `δ = 1 / 5`: initial segment `fib (k + 4)`,
period `fib (k + 3)`, window `fib (k + 6)`. -/
theorem o3_fib_window_inequality :
    ∀ k : ℕ, (2 + (1 / 5 : ℝ)) * (Nat.fib (k + 3) : ℝ) +
        (1 + (1 / 5 : ℝ)) * (Nat.fib (k + 4) : ℝ) ≤
      (Nat.fib (k + 6) : ℝ) := by
  intro k
  have h6 : Nat.fib (k + 6) = Nat.fib (k + 4) + Nat.fib (k + 5) := Nat.fib_add_two
  have h5 : Nat.fib (k + 5) = Nat.fib (k + 3) + Nat.fib (k + 4) := Nat.fib_add_two
  have h4 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
  have h3 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
  have hle : Nat.fib (k + 1) ≤ Nat.fib (k + 2) := Nat.fib_le_fib_succ
  have e6 : (Nat.fib (k + 6) : ℝ) = Nat.fib (k + 4) + Nat.fib (k + 5) := by exact_mod_cast h6
  have e5 : (Nat.fib (k + 5) : ℝ) = Nat.fib (k + 3) + Nat.fib (k + 4) := by exact_mod_cast h5
  have e4 : (Nat.fib (k + 4) : ℝ) = Nat.fib (k + 2) + Nat.fib (k + 3) := by exact_mod_cast h4
  have e3 : (Nat.fib (k + 3) : ℝ) = Nat.fib (k + 1) + Nat.fib (k + 2) := by exact_mod_cast h3
  have el : (Nat.fib (k + 1) : ℝ) ≤ Nat.fib (k + 2) := by exact_mod_cast hle
  linarith

/-- The finite word `W k` has length `fib (k + 2)`. -/
theorem fibWordAux_length : ∀ k : ℕ, (fibWordAux k).length = Nat.fib (k + 2)
  | 0 => by decide
  | 1 => by decide
  | k + 2 => by
    have h1 := fibWordAux_length (k + 1)
    have h0 := fibWordAux_length k
    have hf : Nat.fib (k + 2 + 2) = Nat.fib (k + 2) + Nat.fib (k + 1 + 2) := Nat.fib_add_two
    show (fibWordAux (k + 1) ++ fibWordAux k).length = Nat.fib (k + 2 + 2)
    rw [List.length_append, h1, h0, hf]
    exact Nat.add_comm _ _

/-- Each finite word is a prefix of the next one. -/
theorem fibWordAux_prefix_succ : ∀ k : ℕ, fibWordAux k <+: fibWordAux (k + 1)
  | 0 => ⟨[1], rfl⟩
  | k + 1 => List.prefix_append (fibWordAux (k + 1)) (fibWordAux k)

/-- The finite words form a chain of prefixes. -/
theorem fibWordAux_prefix_of_le {j k : ℕ} (h : j ≤ k) : fibWordAux j <+: fibWordAux k := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (fibWordAux_prefix_succ _)

/-- Entries agree along a prefix. -/
theorem getD_of_prefix {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) {n : ℕ} (hn : n < l₁.length) :
    l₂.getD n 0 = l₁.getD n 0 := by
  obtain ⟨t, rfl⟩ := h
  exact List.getD_append _ _ _ _ hn

/-- `n + 2 ≤ fib (n + 4)`. -/
theorem add_two_le_fib : ∀ n : ℕ, n + 2 ≤ Nat.fib (n + 4)
  | 0 => by decide
  | n + 1 => by
    have ih := add_two_le_fib n
    have hf : Nat.fib (n + 3 + 2) = Nat.fib (n + 3) + Nat.fib (n + 4) := Nat.fib_add_two
    have hpos : 0 < Nat.fib (n + 3) := Nat.fib_pos.mpr (by omega)
    show n + 1 + 2 ≤ Nat.fib (n + 3 + 2)
    omega

/-- The infinite word can be read off any finite word that is long enough. -/
theorem fibWord_eq_getD (j n : ℕ) (hn : n < (fibWordAux j).length) :
    fibWord n = (fibWordAux j).getD n 0 := by
  unfold fibWord
  have hn2 : n < (fibWordAux (n + 2)).length := by
    rw [fibWordAux_length]
    have := add_two_le_fib n
    show n < Nat.fib (n + 4)
    omega
  rcases le_total j (n + 2) with h | h
  · exact getD_of_prefix (fibWordAux_prefix_of_le h) hn
  · exact (getD_of_prefix (fibWordAux_prefix_of_le h) hn2).symm

/-- The identity behind the repetition: `W (k + 4) = (W (k + 1) W k) W (k + 1) W (k + 1) W k`. -/
theorem fibWordAux_add_four (k : ℕ) :
    fibWordAux (k + 4) =
      (fibWordAux (k + 1) ++ fibWordAux k) ++ fibWordAux (k + 1) ++
        fibWordAux (k + 1) ++ fibWordAux k := by
  show fibWordAux (k + 2 + 1) ++ fibWordAux (k + 2) = _
  show (fibWordAux (k + 2) ++ fibWordAux (k + 1)) ++ fibWordAux (k + 2) = _
  show ((fibWordAux (k + 1) ++ fibWordAux k) ++ fibWordAux (k + 1)) ++
    (fibWordAux (k + 1) ++ fibWordAux k) = _
  simp [List.append_assoc]

/-- O3 control: the Fibonacci word stammers. After an initial segment of length `fib (k + 4)` it
has period `fib (k + 3)` up to position `fib (k + 6)`. -/
theorem o3_fibWord_window :
    ∀ k i : ℕ, Nat.fib (k + 4) ≤ i → i + Nat.fib (k + 3) < Nat.fib (k + 6) →
      fibWord (i + Nat.fib (k + 3)) = fibWord i := by
  intro k i hi hiv
  have hL : (fibWordAux (k + 4)).length = Nat.fib (k + 6) := fibWordAux_length (k + 4)
  have hA : (fibWordAux (k + 1)).length = Nat.fib (k + 3) := fibWordAux_length (k + 1)
  have hB : (fibWordAux k).length = Nat.fib (k + 2) := fibWordAux_length k
  have h6 : Nat.fib (k + 6) = Nat.fib (k + 4) + Nat.fib (k + 5) := Nat.fib_add_two
  have h5 : Nat.fib (k + 5) = Nat.fib (k + 3) + Nat.fib (k + 4) := Nat.fib_add_two
  have h4 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
  have h3 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
  have hBA : fibWordAux k <+: fibWordAux (k + 1) := fibWordAux_prefix_succ k
  rw [fibWord_eq_getD (k + 4) (i + Nat.fib (k + 3)) (by omega), fibWord_eq_getD (k + 4) i (by omega),
    fibWordAux_add_four]
  generalize fibWordAux (k + 1) = A at hA hBA ⊢
  generalize fibWordAux k = B at hB hBA ⊢
  have hX : (A ++ B).length = Nat.fib (k + 4) := by rw [List.length_append, hA, hB]; omega
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
  have ht : t < Nat.fib (k + 3) + Nat.fib (k + 2) := by omega
  have e1 : (A ++ B) ++ A ++ A ++ B = (A ++ B) ++ (A ++ (A ++ B)) := by simp [List.append_assoc]
  rw [e1]
  have i1 : Nat.fib (k + 4) + t + Nat.fib (k + 3) - Nat.fib (k + 4) = t + Nat.fib (k + 3) := by omega
  have i2 : Nat.fib (k + 4) + t - Nat.fib (k + 4) = t := by omega
  have i3 : t + Nat.fib (k + 3) - Nat.fib (k + 3) = t := by omega
  have hl : ((A ++ B) ++ (A ++ (A ++ B))).getD (Nat.fib (k + 4) + t + Nat.fib (k + 3)) 0 =
      (A ++ B).getD t 0 := by
    rw [List.getD_append_right _ _ _ _ (by omega), hX, i1,
      List.getD_append_right _ _ _ _ (by omega), hA, i3]
  have hr : ((A ++ B) ++ (A ++ (A ++ B))).getD (Nat.fib (k + 4) + t) 0 =
      (A ++ (A ++ B)).getD t 0 := by
    rw [List.getD_append_right _ _ _ _ (by omega), hX, i2]
  rw [hl, hr]
  rcases lt_or_ge t (Nat.fib (k + 3)) with hlt | hge
  · rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
  · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega),
      List.getD_append _ _ _ _ (by omega)]
    exact (getD_of_prefix hBA (by omega)).symm

/-- First digits of the Fibonacci word. -/
theorem o3_fibWord_prefix_eight :
    List.map fibWord [0, 1, 2, 3, 4, 5, 6, 7] = [0, 1, 0, 0, 1, 0, 1, 0] := by decide

/- Section 2: Digit Series Helpers and the Periodic Approximant -/

/-- Summability of a base-`b` digit series with digits below `b`, for `2 ≤ b`. -/
lemma summable_digitSeries {b : ℕ} (hb : 2 ≤ b) {a : ℕ → ℕ} (ha : ∀ n, a n < b) :
    Summable (fun n : ℕ => (a n : ℝ) / (b : ℝ) ^ (n + 1)) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hinv_nonneg : (0 : ℝ) ≤ (b : ℝ)⁻¹ := inv_nonneg.mpr hb_pos.le
  have hinv_lt_one : (b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < b))
  have hgeom : Summable (fun n : ℕ => ((b : ℝ)⁻¹) ^ n) :=
    summable_geometric_of_lt_one hinv_nonneg hinv_lt_one
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hgeom
  have ha_le : (a n : ℝ) ≤ (b : ℝ) := by exact_mod_cast (ha n).le
  calc
    (a n : ℝ) / (b : ℝ) ^ (n + 1) ≤ (b : ℝ) / (b : ℝ) ^ (n + 1) :=
      div_le_div_of_nonneg_right ha_le (by positivity)
    _ = ((b : ℝ)⁻¹) ^ n := by
      rw [inv_pow, pow_succ]
      field_simp [hb_pos.ne']

private lemma tsum_digit_max_tail {b : ℕ} (hb : 2 ≤ b) (L : ℕ) :
    (∑' j : ℕ, ((b - 1 : ℕ) : ℝ) / (b : ℝ) ^ (j + L + 1)) = 1 / (b : ℝ) ^ L := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hinv_nonneg : (0 : ℝ) ≤ (b : ℝ)⁻¹ := inv_nonneg.mpr hb_pos.le
  have hinv_lt_one : (b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < b))
  have hterm : (fun j : ℕ => ((b - 1 : ℕ) : ℝ) / (b : ℝ) ^ (j + L + 1)) =
      fun j : ℕ => (((b - 1 : ℕ) : ℝ) / (b : ℝ) ^ (L + 1)) * ((b : ℝ)⁻¹) ^ j := by
    ext j
    have hexp : j + L + 1 = (L + 1) + j := by omega
    rw [hexp, pow_add, inv_pow]
    ring
  rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one hinv_nonneg hinv_lt_one]
  have hb1 : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
  have hsub_ne : (b : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    linarith
  have hgeom_val : (1 - (b : ℝ)⁻¹)⁻¹ = (b : ℝ) / ((b : ℝ) - 1) := by
    field_simp [hb_pos.ne', hsub_ne]
  rw [hb1, hgeom_val, pow_succ]
  field_simp [hb_pos.ne', hsub_ne]

private lemma digitSeries_tail_bounds {b : ℕ} (hb : 2 ≤ b) {a : ℕ → ℕ}
    (ha : ∀ n, a n < b) (L : ℕ) :
    0 ≤ (∑' j : ℕ, (a (j + L) : ℝ) / (b : ℝ) ^ (j + L + 1)) ∧
      (∑' j : ℕ, (a (j + L) : ℝ) / (b : ℝ) ^ (j + L + 1)) ≤ 1 / (b : ℝ) ^ L := by
  have hsum_a : Summable (fun j : ℕ => (a (j + L) : ℝ) / (b : ℝ) ^ (j + L + 1)) :=
    (summable_nat_add_iff L).mpr (summable_digitSeries hb ha)
  have hsum_max : Summable (fun j : ℕ => ((b - 1 : ℕ) : ℝ) / (b : ℝ) ^ (j + L + 1)) :=
    (summable_nat_add_iff L).mpr (summable_digitSeries hb (fun _ => Nat.sub_lt (by omega) zero_lt_one))
  refine ⟨tsum_nonneg (fun j => by positivity), ?_⟩
  calc
    (∑' j : ℕ, (a (j + L) : ℝ) / (b : ℝ) ^ (j + L + 1))
        ≤ ∑' j : ℕ, ((b - 1 : ℕ) : ℝ) / (b : ℝ) ^ (j + L + 1) := by
          refine hsum_a.tsum_le_tsum (fun j => ?_) hsum_max
          exact div_le_div_of_nonneg_right
            (by exact_mod_cast Nat.le_pred_of_lt (ha (j + L))) (by positivity)
    _ = 1 / (b : ℝ) ^ L := tsum_digit_max_tail hb L

private lemma finset_digit_sum_eq_div {b : ℕ} (hb : 2 ≤ b) (c : ℕ → ℕ) (m : ℕ) :
    ∑ n ∈ Finset.range m, (c n : ℝ) / (b : ℝ) ^ (n + 1) =
      ((∑ n ∈ Finset.range m, c n * b ^ (m - 1 - n) : ℕ) : ℝ) / (b : ℝ) ^ m := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn_lt : n < m := Finset.mem_range.mp hn
  have hm_eq : m = (m - 1 - n) + (n + 1) := by omega
  have hpow : (b : ℝ) ^ m = (b : ℝ) ^ (m - 1 - n) * (b : ℝ) ^ (n + 1) := by
    rw [← pow_add, ← hm_eq]
  have hp1 : (b : ℝ) ^ (m - 1 - n) ≠ 0 := pow_ne_zero _ hb_pos.ne'
  have hp2 : (b : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero _ hb_pos.ne'
  rw [hpow]
  field_simp [hp1, hp2]

/-- Periodic rational approximant for a base-`b` digit series that stammers on `[u, L)` with
period `v`. -/
theorem exists_periodic_approximant :
    ∀ (b : ℕ), 2 ≤ b → ∀ a : ℕ → ℕ, (∀ n : ℕ, a n < b) →
      ∀ u v L : ℕ, 1 ≤ v → u + v ≤ L →
        (∀ i : ℕ, u ≤ i → i + v < L → a (i + v) = a i) →
        ∃ p : ℤ, |digitSeries b a - (p : ℝ) / ((b ^ u * (b ^ v - 1) : ℕ) : ℝ)| ≤ 1 / (b : ℝ) ^ L := by
  intro b hb a ha u v L hv _ hper
  let a' : ℕ → ℕ := fun n => if n < u then a n else a (u + (n - u) % v)
  have ha' : ∀ n : ℕ, a' n < b := fun n => by dsimp [a']; split_ifs <;> exact ha _
  have heq : ∀ n : ℕ, n < L → a' n = a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hnL
      rcases lt_or_ge n u with hnu | hun
      · dsimp [a']
        split_ifs
        · rfl
        · omega
      · rcases lt_or_ge n (u + v) with hnuv | huvn
        · dsimp [a']
          split_ifs
          · omega
          · rw [Nat.mod_eq_of_lt (by omega : n - u < v)]
            congr 1
            omega
        · let m : ℕ := n - v
          have ih_m : a' m = a m := ih m (by omega) (by omega)
          have hper_m : a (m + v) = a m := hper m (by omega) (by omega)
          have hnm : m + v = n := by omega
          have ha_eq : a n = a' m := by rw [← hnm, hper_m, ih_m]
          have ha'_eq : a' n = a' m := by
            dsimp [a']
            split_ifs
            · omega
            · omega
            · omega
            · have hsub : n - u = (m - u) + v := by omega
              rw [hsub, Nat.add_mod_right]
          rw [ha'_eq, ha_eq]
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hsum_a : Summable (fun n : ℕ => (a n : ℝ) / (b : ℝ) ^ (n + 1)) := summable_digitSeries hb ha
  have hsum_a' : Summable (fun n : ℕ => (a' n : ℝ) / (b : ℝ) ^ (n + 1)) := summable_digitSeries hb ha'
  have hsplit_u := hsum_a'.sum_add_tsum_nat_add u
  let T : ℝ := ∑' k : ℕ, (a' (k + u) : ℝ) / (b : ℝ) ^ (k + 1)
  have hsum_tail_u : Summable (fun k : ℕ => (a' (k + u) : ℝ) / (b : ℝ) ^ (k + 1)) :=
    summable_digitSeries hb (fun k => ha' (k + u))
  have htail_u_eq :
      (∑' k : ℕ, (a' (k + u) : ℝ) / (b : ℝ) ^ (k + u + 1)) = T / (b : ℝ) ^ u := by
    have hfn : (fun k : ℕ => (a' (k + u) : ℝ) / (b : ℝ) ^ (k + u + 1)) =
        fun k : ℕ => ((a' (k + u) : ℝ) / (b : ℝ) ^ (k + 1)) / (b : ℝ) ^ u := by
      ext k
      rw [show k + u + 1 = (k + 1) + u by omega, pow_add, div_div]
    rw [hfn, tsum_div_const]
  have hsplit_v := hsum_tail_u.sum_add_tsum_nat_add v
  have htail_v_eq :
      (∑' k : ℕ, (a' (k + v + u) : ℝ) / (b : ℝ) ^ (k + v + 1)) = T / (b : ℝ) ^ v := by
    have ha'_per : ∀ k : ℕ, a' (k + v + u) = a' (k + u) := by
      intro k
      dsimp [a']
      split_ifs
      · omega
      · omega
      · omega
      · have h1 : k + v + u - u = k + v := by omega
        have h2 : k + u - u = k := by omega
        rw [h1, h2, Nat.add_mod_right]
    have hfn : (fun k : ℕ => (a' (k + v + u) : ℝ) / (b : ℝ) ^ (k + v + 1)) =
        fun k : ℕ => ((a' (k + u) : ℝ) / (b : ℝ) ^ (k + 1)) / (b : ℝ) ^ v := by
      ext k
      rw [ha'_per k, show k + v + 1 = (k + 1) + v by omega, pow_add, div_div]
    rw [hfn, tsum_div_const]
  let P_per : ℕ := ∑ r ∈ Finset.range v, a' (r + u) * b ^ (v - 1 - r)
  let P_pre : ℕ := ∑ n ∈ Finset.range u, a' n * b ^ (u - 1 - n)
  have hfin_v : (∑ r ∈ Finset.range v, (a' (r + u) : ℝ) / (b : ℝ) ^ (r + 1)) =
      (P_per : ℝ) / (b : ℝ) ^ v := finset_digit_sum_eq_div hb (fun r => a' (r + u)) v
  have hfin_u : (∑ n ∈ Finset.range u, (a' n : ℝ) / (b : ℝ) ^ (n + 1)) =
      (P_pre : ℝ) / (b : ℝ) ^ u := finset_digit_sum_eq_div hb a' u
  have hbv_ge2 : 2 ≤ b ^ v := by
    calc 2 ≤ b := hb
      _ = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ v := Nat.pow_le_pow_right (by omega) hv
  have hbv_sub_pos : (0 : ℝ) < ((b ^ v - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < b ^ v - 1)
  have hbv_sub_cast : ((b ^ v - 1 : ℕ) : ℝ) = (b : ℝ) ^ v - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ b ^ v), Nat.cast_pow, Nat.cast_one]
  have hT_eq : T = (P_per : ℝ) / ((b ^ v - 1 : ℕ) : ℝ) := by
    have hT_rel : (P_per : ℝ) / (b : ℝ) ^ v + T / (b : ℝ) ^ v = T := by
      rw [← hfin_v, ← htail_v_eq]
      exact hsplit_v
    have hbv_ne : (b : ℝ) ^ v ≠ 0 := pow_ne_zero _ hb_pos.ne'
    have hmul : T * ((b : ℝ) ^ v - 1) = (P_per : ℝ) := by
      have h1 : (P_per : ℝ) + T = T * (b : ℝ) ^ v := by
        calc (P_per : ℝ) + T = ((P_per : ℝ) / (b : ℝ) ^ v + T / (b : ℝ) ^ v) * (b : ℝ) ^ v := by
              field_simp [hbv_ne]
          _ = T * (b : ℝ) ^ v := by rw [hT_rel]
      linarith
    rw [hbv_sub_cast]
    exact eq_div_of_mul_eq (by linarith [hbv_sub_cast]) hmul
  let p : ℤ := ((P_pre * (b ^ v - 1) + P_per : ℕ) : ℤ)
  have ha'_eq_frac : digitSeries b a' = (p : ℝ) / ((b ^ u * (b ^ v - 1) : ℕ) : ℝ) := by
    change (∑' n : ℕ, (a' n : ℝ) / (b : ℝ) ^ (n + 1)) = _
    rw [← hsplit_u, hfin_u, htail_u_eq, hT_eq]
    dsimp [p]
    push_cast
    field_simp [pow_ne_zero u hb_pos.ne', hbv_sub_pos.ne']
  refine ⟨p, ?_⟩
  rw [← ha'_eq_frac]
  have hsplit_a_L := hsum_a.sum_add_tsum_nat_add L
  have hsplit_a'_L := hsum_a'.sum_add_tsum_nat_add L
  have hpref_eq : (∑ n ∈ Finset.range L, (a n : ℝ) / (b : ℝ) ^ (n + 1)) =
      ∑ n ∈ Finset.range L, (a' n : ℝ) / (b : ℝ) ^ (n + 1) :=
    Finset.sum_congr rfl fun n hn => by rw [heq n (Finset.mem_range.mp hn)]
  have hdiff_eq : digitSeries b a - digitSeries b a' =
      (∑' j : ℕ, (a (j + L) : ℝ) / (b : ℝ) ^ (j + L + 1)) -
        (∑' j : ℕ, (a' (j + L) : ℝ) / (b : ℝ) ^ (j + L + 1)) := by
    change (∑' n : ℕ, (a n : ℝ) / (b : ℝ) ^ (n + 1)) -
        (∑' n : ℕ, (a' n : ℝ) / (b : ℝ) ^ (n + 1)) = _
    rw [← hsplit_a_L, ← hsplit_a'_L, hpref_eq]
    ring
  have hta := digitSeries_tail_bounds hb ha L
  have hta' := digitSeries_tail_bounds hb ha' L
  rw [hdiff_eq, abs_sub_le_iff]
  constructor <;> linarith [hta.1, hta.2, hta'.1, hta'.2]

/- Section 3: Fraction Reduction and Stammering Criterion -/

private lemma exists_prod_pow_of_dvd_pow {b : ℕ} (hb : 2 ≤ b) :
    ∀ n : ℕ, 1 ≤ n → (∃ u : ℕ, n ∣ b ^ u) →
      ∃ σ : ℕ → ℕ,
        n = ∏ ℓ ∈ (Finset.range (b + 1)).filter (fun ℓ => ℓ.Prime ∧ ℓ ∣ b), ℓ ^ σ ℓ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn1 ⟨u, hu⟩
    let T : Finset ℕ := (Finset.range (b + 1)).filter (fun ℓ => ℓ.Prime ∧ ℓ ∣ b)
    rcases eq_or_lt_of_le hn1 with rfl | hn2
    · exact ⟨fun _ => 0, (Finset.prod_eq_one (fun _ _ => pow_zero _)).symm⟩
    · let q : ℕ := n.minFac
      have hq_prime : q.Prime := Nat.minFac_prime (by omega)
      obtain ⟨m, hm_eq⟩ := Nat.minFac_dvd n
      have hm_pos : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with hm0 | hm_gt
        · rw [hm0, mul_zero] at hm_eq
          omega
        · exact hm_gt
      have hm_lt : m < n := by
        calc m < 2 * m := by omega
          _ ≤ q * m := Nat.mul_le_mul_right m hq_prime.two_le
          _ = n := hm_eq.symm
      have hq_dvd_b : q ∣ b := hq_prime.dvd_of_dvd_pow (Nat.dvd_trans ⟨m, hm_eq⟩ hu)
      have hq_le_b : q ≤ b := Nat.le_of_dvd (by omega) hq_dvd_b
      have hq_mem : q ∈ T := by
        dsimp [T]
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hq_prime, hq_dvd_b⟩
      obtain ⟨σ, hσ⟩ := ih m hm_lt hm_pos ⟨u, Nat.dvd_trans ⟨q, by rw [hm_eq, mul_comm]⟩ hu⟩
      let σ' : ℕ → ℕ := fun ℓ => if ℓ = q then σ q + 1 else σ ℓ
      refine ⟨σ', ?_⟩
      have hprod_erase : (∏ ℓ ∈ T, ℓ ^ σ' ℓ) = q ^ (σ q + 1) * ∏ ℓ ∈ T.erase q, ℓ ^ σ' ℓ := by
        rw [← Finset.mul_prod_erase T (fun ℓ => ℓ ^ σ' ℓ) hq_mem]
        simp [σ']
      have hprod_erase_old : (∏ ℓ ∈ T, ℓ ^ σ ℓ) = q ^ σ q * ∏ ℓ ∈ T.erase q, ℓ ^ σ ℓ := by
        rw [← Finset.mul_prod_erase T (fun ℓ => ℓ ^ σ ℓ) hq_mem]
      have hcongr : (∏ ℓ ∈ T.erase q, ℓ ^ σ' ℓ) = ∏ ℓ ∈ T.erase q, ℓ ^ σ ℓ := by
        refine Finset.prod_congr rfl fun ℓ hℓ => ?_
        have hne : ℓ ≠ q := (Finset.mem_erase.mp hℓ).1
        simp [σ', hne]
      calc n = q * m := hm_eq
        _ = q * ∏ ℓ ∈ T, ℓ ^ σ ℓ := by rw [hσ]
        _ = q * (q ^ σ q * ∏ ℓ ∈ T.erase q, ℓ ^ σ ℓ) := by rw [hprod_erase_old]
        _ = (q ^ σ q * q) * ∏ ℓ ∈ T.erase q, ℓ ^ σ ℓ := by ring
        _ = q ^ (σ q + 1) * ∏ ℓ ∈ T.erase q, ℓ ^ σ' ℓ := by rw [← pow_succ, hcongr]
        _ = ∏ ℓ ∈ T, ℓ ^ σ' ℓ := hprod_erase.symm

private lemma reduce_stammer_frac {b : ℕ} (hb : 2 ≤ b) (p : ℤ) (u v : ℕ) (hv : 1 ≤ v) :
    ∃ (p' : ℤ) (q' w : ℕ) (σ : ℕ → ℕ),
      1 ≤ q' ∧ q' ≤ b ^ (u + v) ∧ IsCoprime p' (q' : ℤ) ∧
      q' = w * ∏ ℓ ∈ (Finset.range (b + 1)).filter (fun ℓ => ℓ.Prime ∧ ℓ ∣ b), ℓ ^ σ ℓ ∧
      1 ≤ w ∧ w ≤ b ^ v ∧
      (p : ℝ) / ((b ^ u * (b ^ v - 1) : ℕ) : ℝ) = (p' : ℝ) / (q' : ℝ) := by
  let D : ℕ := b ^ u * (b ^ v - 1)
  have hbv_ge2 : 2 ≤ b ^ v := by
    calc 2 ≤ b := hb
      _ = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ v := Nat.pow_le_pow_right (by omega) hv
  have hD_pos : 0 < D := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  let g : ℕ := Nat.gcd p.natAbs D
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right p.natAbs hD_pos
  obtain ⟨p', hp'⟩ := Int.natCast_dvd.mpr (Nat.gcd_dvd_left p.natAbs D)
  obtain ⟨q', hq'⟩ := Nat.gcd_dvd_right p.natAbs D
  have hq'_pos : 1 ≤ q' := by
    rcases Nat.eq_zero_or_pos q' with h0 | hpos
    · rw [h0, mul_zero] at hq'
      omega
    · exact hpos
  have hq'_le_D : q' ≤ D := by
    calc q' = 1 * q' := (one_mul q').symm
      _ ≤ g * q' := Nat.mul_le_mul_right q' hg_pos
      _ = D := hq'.symm
  have hD_le : D ≤ b ^ (u + v) := by
    calc D = b ^ u * (b ^ v - 1) := rfl
      _ ≤ b ^ u * b ^ v := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = b ^ (u + v) := (pow_add b u v).symm
  have hp_abs : p.natAbs = g * p'.natAbs := by
    have h := congr_arg Int.natAbs hp'
    rwa [Int.natAbs_mul, Int.natAbs_natCast] at h
  have hgcd_eq : g * 1 = g * Nat.gcd p'.natAbs q' := by
    calc g * 1 = g := Nat.mul_one g
      _ = Nat.gcd p.natAbs D := rfl
      _ = Nat.gcd (g * p'.natAbs) (g * q') := by rw [hp_abs, hq']
      _ = g * Nat.gcd p'.natAbs q' := Nat.gcd_mul_left g p'.natAbs q'
  have hcop : IsCoprime p' (q' : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    exact (Nat.eq_of_mul_eq_mul_left hg_pos hgcd_eq).symm
  have hq'_dvd_D : q' ∣ b ^ u * (b ^ v - 1) := ⟨g, by dsimp [D] at hq'; rw [hq', mul_comm]⟩
  obtain ⟨q₁, w, hq₁_dvd, hw_dvd, hq'_eq⟩ := Nat.dvd_mul.mp hq'_dvd_D
  have hq₁_pos : 1 ≤ q₁ := by
    rcases Nat.eq_zero_or_pos q₁ with h0 | hpos
    · rw [h0, zero_mul] at hq'_eq
      omega
    · exact hpos
  have hw_pos : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h0 | hpos
    · rw [h0, mul_zero] at hq'_eq
      omega
    · exact hpos
  have hw_le : w ≤ b ^ v := (Nat.le_of_dvd (by omega) hw_dvd).trans (Nat.sub_le _ _)
  obtain ⟨σ, hσ⟩ := exists_prod_pow_of_dvd_pow hb q₁ hq₁_pos ⟨u, hq₁_dvd⟩
  have hq'_fac : q' = w * ∏ ℓ ∈ (Finset.range (b + 1)).filter (fun ℓ => ℓ.Prime ∧ ℓ ∣ b), ℓ ^ σ ℓ := by
    rw [← hq'_eq, mul_comm, hσ]
  have hfrac : (p : ℝ) / ((b ^ u * (b ^ v - 1) : ℕ) : ℝ) = (p' : ℝ) / (q' : ℝ) := by
    have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    have hD_cast : ((b ^ u * (b ^ v - 1) : ℕ) : ℝ) = (g : ℝ) * (q' : ℝ) := by
      change (D : ℝ) = (g : ℝ) * (q' : ℝ)
      exact_mod_cast hq'
    have hp_cast : (p : ℝ) = (g : ℝ) * (p' : ℝ) := by exact_mod_cast hp'
    rw [hp_cast, hD_cast]
    exact mul_div_mul_left (p' : ℝ) (q' : ℝ) hg_ne
  exact ⟨p', q', w, σ, hq'_pos, hq'_le_D.trans hD_le, hcop, hq'_fac, hw_pos, hw_le, hfrac⟩

/-- Stammering criterion in the range of Ridout's theorem (repetition exponent above `2`; the
Adamczewski-Bugeaud criterion, which rests on the Subspace Theorem, allows every exponent above `1`
and is not proved here): an irrational base-`b` digit series with
arbitrarily long repeating windows `(2 + δ) * v + (1 + δ) * u ≤ L` is transcendental over `ℚ`. -/
theorem transcendental_of_stammering_digits :
    ∀ (b : ℕ), 2 ≤ b → ∀ a : ℕ → ℕ, (∀ n : ℕ, a n < b) →
      Irrational (digitSeries b a) →
      ∀ δ : ℝ, 0 < δ →
        (∀ N : ℕ, ∃ u v L : ℕ, N ≤ L ∧ 1 ≤ v ∧
          (∀ i : ℕ, u ≤ i → i + v < L → a (i + v) = a i) ∧
          (2 + δ) * (v : ℝ) + (1 + δ) * (u : ℝ) ≤ (L : ℝ)) →
        Transcendental ℚ (digitSeries b a) := by
  intro b hb a ha hirr δ hδ hstamm hAlg
  set α : ℝ := digitSeries b a
  have hα0 : α ≠ 0 := fun h0 => hirr ⟨0, by simpa using h0.symm⟩
  have hdist_pos : ∀ z : ℤ × ℕ, 1 ≤ z.2 → 0 < |α - (z.1 : ℝ) / (z.2 : ℝ)| := by
    intro z _
    refine abs_pos.mpr (sub_ne_zero.mpr fun heq => hirr ?_)
    refine ⟨(z.1 : ℚ) / (z.2 : ℚ), ?_⟩
    push_cast
    exact heq.symm
  let T : Finset ℕ := (Finset.range (b + 1)).filter (fun ℓ => ℓ.Prime ∧ ℓ ∣ b)
  have hS : ∀ P ∈ (∅ : Finset ℕ), 2 ≤ P := by simp
  have hT : ∀ Q ∈ T, 2 ≤ Q := fun Q hQ => (Finset.mem_filter.mp hQ).2.1.two_le
  let M : ℕ := Nat.ceil (3 / δ)
  let ν : Fin (M + 1) → ℝ := fun j => min 1 ((j : ℝ) * (δ / 3))
  let κ : Fin (M + 1) → ℝ := fun j => 1 + ν j + δ / 3
  let cellSet : Fin (M + 1) → Set (ℤ × ℕ) := fun j =>
    {z : ℤ × ℕ | 1 ≤ z.2 ∧ IsCoprime z.1 (z.2 : ℤ) ∧
      (∃ (u₀ : ℤ) (ρ : ℕ → ℕ), z.1 = u₀ * ∏ P ∈ (∅ : Finset ℕ), (P : ℤ) ^ ρ P ∧
        |(u₀ : ℝ)| ≤ 1 * |(z.1 : ℝ)| ^ (1 : ℝ)) ∧
      (∃ (w₀ : ℕ) (σ : ℕ → ℕ), z.2 = w₀ * ∏ Q ∈ T, Q ^ σ Q ∧
        (w₀ : ℝ) ≤ 1 * (z.2 : ℝ) ^ ν j) ∧
      |α - (z.1 : ℝ) / (z.2 : ℝ)| < (z.2 : ℝ) ^ (-(κ j))}
  have hcell_fin : ∀ j : Fin (M + 1), (cellSet j).Finite := fun j =>
    PiTower.Round8RidoutFiniteSet.ridout_finite_set α hAlg hα0 ∅ T hS hT
      1 (ν j) 1 (κ j) zero_le_one (le_min zero_le_one (by positivity)) le_rfl (by dsimp [κ]; linarith)
  have hU_fin : (⋃ j : Fin (M + 1), cellSet j).Finite := Set.finite_iUnion hcell_fin
  let F : Finset (ℤ × ℕ) := hU_fin.toFinset
  have hb_ge2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by linarith
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos hb_gt1
  have happrox_mem : ∀ N : ℕ, ∃ z ∈ F, |α - (z.1 : ℝ) / (z.2 : ℝ)| ≤ 1 / (b : ℝ) ^ N := by
    intro N
    obtain ⟨u, v, L, hNL, hv, hper, hineq⟩ := hstamm N
    have hL_real_gt : (u : ℝ) + (v : ℝ) + 1 ≤ (L : ℝ) := by
      have hv_real : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
      have hu_nonneg : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u
      nlinarith
    have huvL : u + v ≤ L := by exact_mod_cast (by linarith : (u : ℝ) + (v : ℝ) ≤ (L : ℝ))
    have hL_ge1 : 1 ≤ L := by omega
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    obtain ⟨p, hp⟩ := exists_periodic_approximant b hb a ha u v L hv huvL hper
    obtain ⟨p', q', w, σ, hq'_pos, hq'_le_pow, hcop, hq'_fac, _, hw_le_bv, hfrac⟩ :=
      reduce_stammer_frac hb p u v hv
    have happrox_L : |α - (p' : ℝ) / (q' : ℝ)| ≤ 1 / (b : ℝ) ^ L := by rw [← hfrac]; exact hp
    have hmem_U : (p', q') ∈ ⋃ j : Fin (M + 1), cellSet j := by
      have hnum : ∃ (u₀ : ℤ) (ρ : ℕ → ℕ),
          p' = u₀ * ∏ P ∈ (∅ : Finset ℕ), (P : ℤ) ^ ρ P ∧
            |(u₀ : ℝ)| ≤ 1 * |(p' : ℝ)| ^ (1 : ℝ) :=
        ⟨p', fun _ => 0, by simp, by simp [Real.rpow_one]⟩
      rcases eq_or_lt_of_le hq'_pos with hq'_one | hq'_ge2
      · have hq'_eq1 : q' = 1 := hq'_one.symm
        let j : Fin (M + 1) := ⟨0, Nat.zero_lt_succ M⟩
        refine Set.mem_iUnion.mpr ⟨j, hq'_pos, hcop, hnum, ?_, ?_⟩
        · have hw_eq1 : w = 1 := by
            have hprod_ge1 : 1 ≤ ∏ Q ∈ T, Q ^ σ Q :=
              Finset.one_le_prod fun Q hQ => Nat.one_le_pow _ _ (by have := hT Q hQ; omega)
            have h1 : w * ∏ Q ∈ T, Q ^ σ Q = 1 := hq'_fac.symm.trans hq'_eq1
            nlinarith
          refine ⟨w, σ, hq'_fac, ?_⟩
          rw [hq'_eq1, hw_eq1]
          simp [Real.one_rpow]
        · have hbL_gt1 : (1 : ℝ) < (b : ℝ) ^ L := by
            calc (1 : ℝ) < (b : ℝ) := hb_gt1
              _ = (b : ℝ) ^ 1 := (pow_one _).symm
              _ ≤ (b : ℝ) ^ L := pow_le_pow_right₀ hb_gt1.le hL_ge1
          have h1_div_lt : 1 / (b : ℝ) ^ L < 1 := (div_lt_one (by positivity)).mpr hbL_gt1
          have hq'_R : (q' : ℝ) = 1 := by exact_mod_cast hq'_eq1
          change |α - (p' : ℝ) / (q' : ℝ)| < (q' : ℝ) ^ (-(κ j))
          rw [hq'_R, Real.one_rpow]
          rw [hq'_R, div_one] at happrox_L
          simpa [hq'_R] using happrox_L.trans_lt h1_div_lt
      · have hq'_gt1 : (1 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'_ge2
        have hq'_real_pos : (0 : ℝ) < (q' : ℝ) := by linarith
        have hlogq'_pos : 0 < Real.log (q' : ℝ) := Real.log_pos hq'_gt1
        let x : ℝ := (v : ℝ) / (L : ℝ)
        let y : ℝ := ((u : ℝ) + (v : ℝ)) / (L : ℝ)
        let s : ℝ := Real.log (q' : ℝ) / ((L : ℝ) * Real.log (b : ℝ))
        have hx0 : 0 ≤ x := by positivity
        have hxy : x ≤ y :=
          div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) u]) hL_pos.le
        have hs0 : 0 < s := by positivity
        have hsy : s ≤ y := by
          have hq'_real_le : (q' : ℝ) ≤ (b : ℝ) ^ (u + v) := by exact_mod_cast hq'_le_pow
          have hlog_le : Real.log (q' : ℝ) ≤ ((u : ℝ) + (v : ℝ)) * Real.log (b : ℝ) := by
            have h1 := Real.log_le_log hq'_real_pos hq'_real_le
            rwa [Real.log_pow, Nat.cast_add] at h1
          dsimp [s, y]
          rw [div_le_div_iff₀ (by positivity) hL_pos]
          calc Real.log (q' : ℝ) * (L : ℝ) ≤ ((u : ℝ) + (v : ℝ)) * Real.log (b : ℝ) * (L : ℝ) :=
              mul_le_mul_of_nonneg_right hlog_le hL_pos.le
            _ = ((u : ℝ) + (v : ℝ)) * ((L : ℝ) * Real.log (b : ℝ)) := by ring
        have hcell_hyp : (1 + δ) * y + x ≤ 1 := by
          have hmul_L : ((1 + δ) * y + x) * (L : ℝ) ≤ 1 * (L : ℝ) := by
            have hid : ((1 + δ) * y + x) * (L : ℝ) = (2 + δ) * (v : ℝ) + (1 + δ) * (u : ℝ) := by
              dsimp [x, y]
              field_simp [hL_pos.ne']
              ring
            rw [hid, one_mul]
            exact hineq
          exact le_of_mul_le_mul_right hmul_L hL_pos
        have hcell : 1 + min 1 (x / s) + δ ≤ 1 / s :=
          stammer_cell_inequality δ x s y hδ hs0 hsy hcell_hyp
        let t : ℝ := min 1 (x / s)
        have ht0 : 0 ≤ t := le_min zero_le_one (by positivity)
        have ht1 : t ≤ 1 := min_le_left _ _
        let k : ℕ := Nat.ceil (3 * t / δ)
        have hk_le_M : k ≤ M := Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) hδ.le)
        let j : Fin (M + 1) := ⟨k, Nat.lt_succ_of_le hk_le_M⟩
        have ht_le_k : t ≤ (k : ℝ) * (δ / 3) := by
          have hmul := mul_le_mul_of_nonneg_right (Nat.le_ceil (3 * t / δ)) (by positivity : 0 ≤ δ / 3)
          have hlhs : 3 * t / δ * (δ / 3) = t := by field_simp [hδ.ne']
          change t ≤ (k : ℝ) * (δ / 3)
          linarith
        have hk_lt_t : (k : ℝ) * (δ / 3) < t + δ / 3 := by
          have hmul := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (by positivity : 0 ≤ 3 * t / δ))
            (by positivity : 0 < δ / 3)
          have hrhs : (3 * t / δ + 1) * (δ / 3) = t + δ / 3 := by field_simp [hδ.ne']
          change (k : ℝ) * (δ / 3) < _
          linarith
        have ht_le_ν : t ≤ ν j := le_min ht1 ht_le_k
        have hν_lt_t : ν j < t + δ / 3 := (min_le_right 1 _).trans_lt hk_lt_t
        have hw_le_t : (w : ℝ) ≤ (q' : ℝ) ^ t := by
          rcases le_total 1 (x / s) with h1xs | hxs1
          · have ht_eq : t = 1 := min_eq_left h1xs
            rw [ht_eq, Real.rpow_one]
            have hprod_ge1 : 1 ≤ ∏ Q ∈ T, Q ^ σ Q :=
              Finset.one_le_prod fun Q hQ => Nat.one_le_pow _ _ (by have := hT Q hQ; omega)
            have hw_le_q' : w ≤ q' := by
              calc w = w * 1 := (mul_one w).symm
                _ ≤ w * ∏ Q ∈ T, Q ^ σ Q := Nat.mul_le_mul_left w hprod_ge1
                _ = q' := hq'_fac.symm
            exact_mod_cast hw_le_q'
          · have ht_eq : t = x / s := min_eq_right hxs1
            have hq'_xs : (q' : ℝ) ^ (x / s) = (b : ℝ) ^ v := by
              have hxs_eq : Real.log (q' : ℝ) * (x / s) = (v : ℝ) * Real.log (b : ℝ) := by
                dsimp [x, s]
                field_simp [hL_pos.ne', hlogb_pos.ne', hlogq'_pos.ne']
              rw [Real.rpow_def_of_pos hq'_real_pos, hxs_eq, ← Real.log_pow,
                Real.exp_log (pow_pos hb_pos v)]
            rw [ht_eq, hq'_xs]
            exact_mod_cast hw_le_bv
        have hw_le_ν : (w : ℝ) ≤ 1 * (q' : ℝ) ^ ν j := by
          rw [one_mul]
          exact hw_le_t.trans (Real.rpow_le_rpow_of_exponent_le hq'_gt1.le ht_le_ν)
        have hκ_lt : κ j < 1 / s := by dsimp [κ]; linarith
        have hq'_inv_s : (q' : ℝ) ^ (-(1 / s)) = 1 / (b : ℝ) ^ L := by
          have hs_eq : Real.log (q' : ℝ) * (-(1 / s)) = -((L : ℝ) * Real.log (b : ℝ)) := by
            dsimp [s]
            field_simp [hL_pos.ne', hlogb_pos.ne', hlogq'_pos.ne']
          rw [Real.rpow_def_of_pos hq'_real_pos, hs_eq, Real.exp_neg, ← Real.log_pow,
            Real.exp_log (pow_pos hb_pos L), one_div]
        have happrox_q' : |α - (p' : ℝ) / (q' : ℝ)| < (q' : ℝ) ^ (-(κ j)) := by
          calc |α - (p' : ℝ) / (q' : ℝ)| ≤ 1 / (b : ℝ) ^ L := happrox_L
            _ = (q' : ℝ) ^ (-(1 / s)) := hq'_inv_s.symm
            _ < (q' : ℝ) ^ (-(κ j)) := Real.rpow_lt_rpow_of_exponent_lt hq'_gt1 (by linarith)
        exact Set.mem_iUnion.mpr ⟨j, hq'_pos, hcop, hnum, ⟨w, σ, hq'_fac, hw_le_ν⟩, happrox_q'⟩
    have hpow_le : (b : ℝ) ^ N ≤ (b : ℝ) ^ L := pow_le_pow_right₀ hb_gt1.le hNL
    have hdiv_le : 1 / (b : ℝ) ^ L ≤ 1 / (b : ℝ) ^ N :=
      div_le_div_of_nonneg_left zero_le_one (pow_pos hb_pos N) hpow_le
    exact ⟨(p', q'), hU_fin.mem_toFinset.mpr hmem_U, happrox_L.trans hdiv_le⟩
  obtain ⟨z₀, hz₀_mem, _⟩ := happrox_mem 0
  have hne : F.Nonempty := ⟨z₀, hz₀_mem⟩
  let η : ℝ := F.inf' hne (fun z => |α - (z.1 : ℝ) / (z.2 : ℝ)|)
  have hη_pos : 0 < η := by
    dsimp [η]
    rw [Finset.lt_inf'_iff]
    intro z hz
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hU_fin.mem_toFinset.mp hz)
    exact hdist_pos z hj.1
  let N : ℕ := Nat.ceil (1 / η) + 1
  obtain ⟨z, hz_mem, hz_bd⟩ := happrox_mem N
  have hη_le : η ≤ |α - (z.1 : ℝ) / (z.2 : ℝ)| := Finset.inf'_le _ hz_mem
  have hN_gt : 1 / η < (N : ℝ) := by
    have h1 : 1 / η ≤ (Nat.ceil (1 / η) : ℝ) := Nat.le_ceil (1 / η)
    push_cast [N]
    linarith
  have hN_lt_bN : N < b ^ N := (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hb N)
  have h1_lt : 1 < η * (b : ℝ) ^ N := by
    have h1 : 1 / η < (b : ℝ) ^ N := hN_gt.trans (by exact_mod_cast hN_lt_bN)
    have := mul_lt_mul_of_pos_left h1 hη_pos
    rwa [mul_one_div_cancel hη_pos.ne'] at this
  have hdiv_lt : 1 / (b : ℝ) ^ N < η := by
    rw [div_lt_iff₀ (pow_pos hb_pos N)]
    linarith
  linarith

/- Section 4: Irrationality of Non-Eventually-Periodic Digit Series -/

private noncomputable def digitTail (b : ℕ) (a : ℕ → ℕ) (N : ℕ) : ℝ :=
  ∑' j : ℕ, (a (N + j) : ℝ) / (b : ℝ) ^ (j + 1)

private lemma digitTail_rec {b : ℕ} (hb : 2 ≤ b) {a : ℕ → ℕ} (ha : ∀ n, a n < b) (N : ℕ) :
    (b : ℝ) * digitTail b a N = (a N : ℝ) + digitTail b a (N + 1) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hsum : Summable (fun j : ℕ => (a (N + j) : ℝ) / (b : ℝ) ^ (j + 1)) :=
    summable_digitSeries hb (fun j => ha (N + j))
  have hsplit := hsum.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one] at hsplit
  have hshift :
      (∑' j : ℕ, (a (N + (j + 1)) : ℝ) / (b : ℝ) ^ (j + 1 + 1)) = digitTail b a (N + 1) / (b : ℝ) := by
    have hfn : (fun j : ℕ => (a (N + (j + 1)) : ℝ) / (b : ℝ) ^ (j + 1 + 1)) =
        fun j : ℕ => ((a (N + 1 + j) : ℝ) / (b : ℝ) ^ (j + 1)) / (b : ℝ) := by
      ext j
      rw [show N + (j + 1) = N + 1 + j by omega, pow_succ, div_div]
    rw [hfn, tsum_div_const]
    rfl
  have hrN_eq : (a N : ℝ) / (b : ℝ) + digitTail b a (N + 1) / (b : ℝ) = digitTail b a N := by
    calc (a N : ℝ) / (b : ℝ) + digitTail b a (N + 1) / (b : ℝ)
        = (a (N + 0) : ℝ) / (b : ℝ) ^ (0 + 1) +
            ∑' j : ℕ, (a (N + (j + 1)) : ℝ) / (b : ℝ) ^ (j + 1 + 1) := by rw [hshift]; simp
      _ = digitTail b a N := hsplit
  calc (b : ℝ) * digitTail b a N
      = (b : ℝ) * ((a N : ℝ) / (b : ℝ) + digitTail b a (N + 1) / (b : ℝ)) := by rw [hrN_eq]
    _ = (a N : ℝ) + digitTail b a (N + 1) := by field_simp [hb_pos.ne']

private lemma digitTail_lt_one {b : ℕ} (hb : 2 ≤ b) {a : ℕ → ℕ} (ha : ∀ n, a n < b)
    (hnotper : ¬ ∃ p N : ℕ, 1 ≤ p ∧ ∀ n : ℕ, N ≤ n → a (n + p) = a n) (N : ℕ) :
    digitTail b a N < 1 := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hsum_tail : Summable (fun j : ℕ => (a (N + j) : ℝ) / (b : ℝ) ^ (j + 1)) :=
    summable_digitSeries hb (fun j => ha (N + j))
  have hsum_max : Summable (fun j : ℕ => ((b - 1 : ℕ) : ℝ) / (b : ℝ) ^ (j + 1)) :=
    summable_digitSeries hb (fun _ => Nat.sub_lt (by omega) zero_lt_one)
  have htsum_max : (∑' j : ℕ, ((b - 1 : ℕ) : ℝ) / (b : ℝ) ^ (j + 1)) = 1 := by
    simpa using tsum_digit_max_tail hb 0
  have hex_lt : ∃ j : ℕ, a (N + j) < b - 1 := by
    by_contra hnone
    push Not at hnone
    refine hnotper ⟨1, N, le_rfl, fun n hn => ?_⟩
    have h1 : a (N + (n - N)) = b - 1 := Nat.le_antisymm (Nat.le_pred_of_lt (ha _)) (hnone (n - N))
    have h2 : a (N + (n + 1 - N)) = b - 1 := Nat.le_antisymm (Nat.le_pred_of_lt (ha _)) (hnone (n + 1 - N))
    rw [show N + (n - N) = n by omega] at h1
    rw [show N + (n + 1 - N) = n + 1 by omega] at h2
    rw [h1, h2]
  obtain ⟨j₀, hj₀⟩ := hex_lt
  have hsplit_r := hsum_tail.sum_add_tsum_nat_add (j₀ + 1)
  have hsplit_m := hsum_max.sum_add_tsum_nat_add (j₀ + 1)
  have hfin_lt :
      (∑ j ∈ Finset.range (j₀ + 1), (a (N + j) : ℝ) / (b : ℝ) ^ (j + 1)) <
        ∑ j ∈ Finset.range (j₀ + 1), ((b - 1 : ℕ) : ℝ) / (b : ℝ) ^ (j + 1) := by
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨j₀, Finset.mem_range.mpr (Nat.lt_succ_self j₀), ?_⟩
    · exact div_le_div_of_nonneg_right
        (by exact_mod_cast Nat.le_pred_of_lt (ha (N + j))) (by positivity)
    · exact div_lt_div_of_pos_right (by exact_mod_cast hj₀) (pow_pos hb_pos _)
  have htail_le :
      (∑' k : ℕ, (a (N + (k + (j₀ + 1))) : ℝ) / (b : ℝ) ^ (k + (j₀ + 1) + 1)) ≤
        ∑' k : ℕ, ((b - 1 : ℕ) : ℝ) / (b : ℝ) ^ (k + (j₀ + 1) + 1) := by
    refine ((summable_nat_add_iff (j₀ + 1)).mpr hsum_tail).tsum_le_tsum (fun k => ?_)
      ((summable_nat_add_iff (j₀ + 1)).mpr hsum_max)
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.le_pred_of_lt (ha (N + (k + (j₀ + 1))))) (by positivity)
  calc digitTail b a N
      = (∑ j ∈ Finset.range (j₀ + 1), (a (N + j) : ℝ) / (b : ℝ) ^ (j + 1)) +
          ∑' k : ℕ, (a (N + (k + (j₀ + 1))) : ℝ) / (b : ℝ) ^ (k + (j₀ + 1) + 1) := hsplit_r.symm
    _ < (∑ j ∈ Finset.range (j₀ + 1), ((b - 1 : ℕ) : ℝ) / (b : ℝ) ^ (j + 1)) +
          ∑' k : ℕ, ((b - 1 : ℕ) : ℝ) / (b : ℝ) ^ (k + (j₀ + 1) + 1) :=
        add_lt_add_of_lt_of_le hfin_lt htail_le
    _ = ∑' j : ℕ, ((b - 1 : ℕ) : ℝ) / (b : ℝ) ^ (j + 1) := hsplit_m
    _ = 1 := htsum_max

/-- A base-`b` digit series whose digit sequence is not eventually periodic is irrational. -/
theorem irrational_digitSeries_of_not_eventually_periodic :
    ∀ (b : ℕ), 2 ≤ b → ∀ a : ℕ → ℕ, (∀ n : ℕ, a n < b) →
      (¬ ∃ p N : ℕ, 1 ≤ p ∧ ∀ n : ℕ, N ≤ n → a (n + p) = a n) →
      Irrational (digitSeries b a) := by
  intro b hb a ha hnotper ⟨q, hq⟩
  let P : ℤ := q.num
  let Q : ℕ := q.den
  have hQ_pos : 0 < Q := q.pos
  have hds_eq : digitSeries b a = (P : ℝ) / (Q : ℝ) := by
    rw [← hq]
    exact_mod_cast (Rat.num_div_den q).symm
  have hr0 : digitTail b a 0 = digitSeries b a := by simp [digitTail, digitSeries]
  have hr_nonneg : ∀ N : ℕ, 0 ≤ digitTail b a N := fun N => tsum_nonneg fun j => by positivity
  have hr_lt_one : ∀ N : ℕ, digitTail b a N < 1 := digitTail_lt_one hb ha hnotper
  have hr_rec : ∀ N : ℕ, (b : ℝ) * digitTail b a N = (a N : ℝ) + digitTail b a (N + 1) :=
    digitTail_rec hb ha
  have hr_int : ∀ N : ℕ, ∃ m : ℤ, (Q : ℝ) * digitTail b a N = (m : ℝ) := by
    intro N
    induction N with
    | zero =>
      refine ⟨P, ?_⟩
      rw [hr0, hds_eq]
      field_simp [Nat.cast_ne_zero.mpr hQ_pos.ne']
    | succ N ih =>
      obtain ⟨m, hm⟩ := ih
      refine ⟨(b : ℤ) * m - (Q : ℤ) * (a N : ℤ), ?_⟩
      have hrec : digitTail b a (N + 1) = (b : ℝ) * digitTail b a N - (a N : ℝ) := by
        linarith [hr_rec N]
      rw [hrec]
      push_cast
      calc (Q : ℝ) * ((b : ℝ) * digitTail b a N - (a N : ℝ))
          = (b : ℝ) * ((Q : ℝ) * digitTail b a N) - (Q : ℝ) * (a N : ℝ) := by ring
        _ = (b : ℝ) * (m : ℝ) - (Q : ℝ) * (a N : ℝ) := by rw [hm]
  have hr_floor : ∀ N : ℕ,
      ((Nat.floor ((Q : ℝ) * digitTail b a N) : ℕ) : ℝ) = (Q : ℝ) * digitTail b a N ∧
        Nat.floor ((Q : ℝ) * digitTail b a N) < Q := by
    intro N
    obtain ⟨m, hm⟩ := hr_int N
    have hm_nonneg : 0 ≤ m := by
      have : (0 : ℝ) ≤ (m : ℝ) := hm ▸ mul_nonneg (Nat.cast_nonneg Q) (hr_nonneg N)
      exact_mod_cast this
    have hcast : ((m.toNat : ℕ) : ℝ) = (Q : ℝ) * digitTail b a N := by
      rw [hm, ← Int.cast_natCast, Int.toNat_of_nonneg hm_nonneg]
    have hfl : Nat.floor ((Q : ℝ) * digitTail b a N) = m.toNat := by
      rw [← hcast, Nat.floor_natCast]
    rw [hfl, hcast]
    refine ⟨rfl, ?_⟩
    have hlt_R : ((m.toNat : ℕ) : ℝ) < (Q : ℝ) := by
      rw [hcast]
      have hQ_real : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
      nlinarith [hr_lt_one N]
    exact_mod_cast hlt_R
  have hstep_eq : ∀ M₁ M₂ : ℕ, digitTail b a M₁ = digitTail b a M₂ →
      a M₁ = a M₂ ∧ digitTail b a (M₁ + 1) = digitTail b a (M₂ + 1) := by
    intro M₁ M₂ hM
    have hsum_eq : (a M₁ : ℝ) + digitTail b a (M₁ + 1) = (a M₂ : ℝ) + digitTail b a (M₂ + 1) := by
      rw [← hr_rec M₁, ← hr_rec M₂, hM]
    have ha_eq : a M₁ = a M₂ := by
      rcases lt_trichotomy (a M₁) (a M₂) with hlt | heq | hgt
      · have hle : (a M₁ : ℝ) + 1 ≤ (a M₂ : ℝ) := by exact_mod_cast hlt
        linarith [hr_nonneg (M₂ + 1), hr_lt_one (M₁ + 1)]
      · exact heq
      · have hle : (a M₂ : ℝ) + 1 ≤ (a M₁ : ℝ) := by exact_mod_cast hgt
        linarith [hr_nonneg (M₁ + 1), hr_lt_one (M₂ + 1)]
    refine ⟨ha_eq, ?_⟩
    rw [ha_eq] at hsum_eq
    linarith
  have hper_contra : ∀ N₁ p : ℕ, 1 ≤ p → digitTail b a N₁ = digitTail b a (N₁ + p) → False := by
    intro N₁ p hp hr_eq
    have hr_shift : ∀ k : ℕ, digitTail b a (N₁ + k) = digitTail b a (N₁ + k + p) := by
      intro k
      induction k with
      | zero => simpa using hr_eq
      | succ k ih =>
        have heq1 : N₁ + (k + 1) = N₁ + k + 1 := by omega
        rw [heq1, show N₁ + k + 1 + p = N₁ + k + p + 1 by omega]
        exact (hstep_eq _ _ ih).2
    refine hnotper ⟨p, N₁, hp, fun n hn => ?_⟩
    have ha_eq := (hstep_eq (N₁ + (n - N₁)) (N₁ + (n - N₁) + p) (hr_shift (n - N₁))).1
    rw [show N₁ + (n - N₁) = n by omega] at ha_eq
    exact ha_eq.symm
  let f : Fin (Q + 1) → Fin Q := fun i => ⟨Nat.floor ((Q : ℝ) * digitTail b a i.1), (hr_floor i.1).2⟩
  obtain ⟨i₁, i₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hr_pair : digitTail b a i₁.1 = digitTail b a i₂.1 := by
    have hfl_eq : Nat.floor ((Q : ℝ) * digitTail b a i₁.1) =
        Nat.floor ((Q : ℝ) * digitTail b a i₂.1) := congrArg Fin.val heq
    have hQ_eq : (Q : ℝ) * digitTail b a i₁.1 = (Q : ℝ) * digitTail b a i₂.1 := by
      rw [← (hr_floor i₁.1).1, ← (hr_floor i₂.1).1, hfl_eq]
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hQ_pos.ne') hQ_eq
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact hper_contra i₁.1 (i₂.1 - i₁.1) (by omega)
      (by rw [show i₁.1 + (i₂.1 - i₁.1) = i₂.1 by omega]; exact hr_pair)
  · exact hper_contra i₂.1 (i₁.1 - i₂.1) (by omega)
      (by rw [show i₂.1 + (i₁.1 - i₂.1) = i₁.1 by omega]; exact hr_pair.symm)

/- Section 5: Ratio-Form Corollary, Dyadic Block Parity, and Fibonacci Word -/

/-- Ratio-form stammering criterion for non-eventually-periodic base-`b` digit series. -/
theorem transcendental_stammering_base_series :
    ∀ (b : ℕ), 2 ≤ b → ∀ d : ℕ → ℕ, (∀ n : ℕ, d n < b) →
      (¬ ∃ p N : ℕ, 1 ≤ p ∧ ∀ n : ℕ, N ≤ n → d (n + p) = d n) →
      ∀ (C_u : ℕ) (ε : ℝ), 0 < ε →
        (∀ B : ℕ, ∃ u v m : ℕ, B ≤ v ∧ u ≤ C_u * v ∧ (1 + ε) * (v : ℝ) ≤ (m : ℝ) ∧
          ∀ n : ℕ, u ≤ n → n < u + m → d (n + v) = d n) →
        Transcendental ℚ (digitSeries b d) := by
  intro b hb d hd hnotper C_u ε hε hratio
  have hirr : Irrational (digitSeries b d) :=
    irrational_digitSeries_of_not_eventually_periodic b hb d hd hnotper
  let δ : ℝ := ε / (1 + (C_u : ℝ))
  refine transcendental_of_stammering_digits b hb d hd hirr δ (by positivity) ?_
  intro N
  obtain ⟨u, v, m, hvB, huC, hm, hmatch⟩ := hratio (max N 1)
  have hNL : N ≤ u + v + m := by have : N ≤ v := (le_max_left N 1).trans hvB; omega
  have hv1 : 1 ≤ v := (le_max_right N 1).trans hvB
  refine ⟨u, v, u + v + m, hNL, hv1, fun i hi hiv => hmatch i hi (by omega),
    stammer_ratio_form_implies_window_form C_u ε u v m hε huC hm⟩

private lemma nat_log_two_eq_of_bounds {k n : ℕ} (hlo : 2 ^ k ≤ n) (hhi : n < 2 ^ (k + 1)) :
    Nat.log 2 n = k := by
  have hge : k ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by omega : 1 < 2) hlo
  have hne : n ≠ 0 := by have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega); omega
  have hlt : Nat.log 2 n < k + 1 := Nat.log_lt_of_lt_pow hne hhi
  omega

/-- O3 control: the dyadic block parity word `n ↦ Nat.log 2 (n + 1) % 2` stammers with
`u = 2 ^ k - 1`, `v = 1`, `L = 2 ^ (k + 1) - 1`, and `δ = 1 / 2`. -/
theorem o3_dyadic_block_parity_stammers :
    ∀ k : ℕ, 2 ≤ k →
      (∀ i : ℕ, 2 ^ k - 1 ≤ i → i + 1 < 2 ^ (k + 1) - 1 →
        Nat.log 2 (i + 1 + 1) % 2 = Nat.log 2 (i + 1) % 2) ∧
      (2 + (1 / 2 : ℝ)) * ((1 : ℕ) : ℝ) + (1 + (1 / 2 : ℝ)) * ((2 ^ k - 1 : ℕ) : ℝ) ≤
        ((2 ^ (k + 1) - 1 : ℕ) : ℝ) := by
  intro k hk
  have h2k_ge4 : 4 ≤ 2 ^ k := (by decide : 4 = 2 ^ 2) ▸ Nat.pow_le_pow_right (by omega) hk
  have h2k1_eq : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
  refine ⟨fun i hi hil => ?_, ?_⟩
  · have hl1 : Nat.log 2 (i + 1) = k := nat_log_two_eq_of_bounds (by omega) (by omega)
    have hl2 : Nat.log 2 (i + 1 + 1) = k := nat_log_two_eq_of_bounds (by omega) (by omega)
    rw [hl1, hl2]
  · have hc1 : ((2 ^ k - 1 : ℕ) : ℝ) = (2 ^ k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ k), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    have hc2 : ((2 ^ (k + 1) - 1 : ℕ) : ℝ) = 2 * (2 ^ k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ (k + 1)), h2k1_eq, Nat.cast_mul,
        Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    have h4R : (4 : ℝ) ≤ (2 ^ k : ℝ) := by exact_mod_cast h2k_ge4
    rw [hc1, hc2, Nat.cast_one]
    linarith

/-- Transcendence of the dyadic block parity series in every integer base `b ≥ 2`. -/
theorem transcendental_dyadic_block_parity_series :
    ∀ b : ℕ, 2 ≤ b → Transcendental ℚ (digitSeries b (fun i : ℕ => Nat.log 2 (i + 1) % 2)) := by
  intro b hb
  let d : ℕ → ℕ := fun i => Nat.log 2 (i + 1) % 2
  have hd : ∀ n : ℕ, d n < b := fun n => (Nat.mod_lt _ (by omega : 0 < 2)).trans_le hb
  have hnotper : ¬ ∃ p N : ℕ, 1 ≤ p ∧ ∀ n : ℕ, N ≤ n → d (n + p) = d n := by
    rintro ⟨p, N, hp, hper⟩
    let k : ℕ := max N p + 1
    have hp_lt_2k : p < 2 ^ k := (by omega : p < k).trans Nat.lt_two_pow_self
    have hN_lt_2k : N < 2 ^ k := (by omega : N < k).trans Nat.lt_two_pow_self
    have h2k_eq : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
    have h2k2_eq : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ, mul_comm]
    let n : ℕ := 2 ^ (k + 1) - 1 - p
    have hl1 : Nat.log 2 (n + 1) = k := nat_log_two_eq_of_bounds (by omega) (by omega)
    have hl2 : Nat.log 2 (n + p + 1) = k + 1 := nat_log_two_eq_of_bounds (by omega) (by omega)
    have hmod_eq := hper n (by omega)
    dsimp [d] at hmod_eq
    rw [hl1, hl2] at hmod_eq
    omega
  have hirr : Irrational (digitSeries b d) :=
    irrational_digitSeries_of_not_eventually_periodic b hb d hd hnotper
  refine transcendental_of_stammering_digits b hb d hd hirr (1 / 2) (by norm_num) ?_
  intro N
  let k : ℕ := max N 2
  have hN_le_L : N ≤ 2 ^ (k + 1) - 1 := by
    have h1 : N ≤ k := le_max_left N 2
    have h2 : k < 2 ^ k := Nat.lt_two_pow_self
    have h3 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
    omega
  obtain ⟨hwin, hineq⟩ := o3_dyadic_block_parity_stammers k (le_max_right N 2)
  exact ⟨2 ^ k - 1, 1, 2 ^ (k + 1) - 1, hN_le_L, le_rfl, hwin, hineq⟩

private lemma fibWordAux_mem_lt_two : ∀ k : ℕ, ∀ x ∈ fibWordAux k, x < 2
  | 0 => fun x hx => by simp [fibWordAux] at hx; omega
  | 1 => fun x hx => by simp [fibWordAux] at hx; omega
  | k + 2 => fun x hx => by
    change x ∈ fibWordAux (k + 1) ++ fibWordAux k at hx
    rcases List.mem_append.mp hx with h1 | h0
    · exact fibWordAux_mem_lt_two (k + 1) x h1
    · exact fibWordAux_mem_lt_two k x h0

private lemma fibWord_lt_two (n : ℕ) : fibWord n < 2 := by
  unfold fibWord
  have hn : n < (fibWordAux (n + 2)).length := by
    rw [fibWordAux_length]
    have := add_two_le_fib n
    show n < Nat.fib (n + 4)
    omega
  rw [List.getD_eq_getElem _ _ hn]
  exact fibWordAux_mem_lt_two (n + 2) _ (List.getElem_mem hn)

private lemma fibWordAux_count_zero : ∀ k : ℕ, (fibWordAux k).count 0 = Nat.fib (k + 1)
  | 0 => by decide
  | 1 => by decide
  | k + 2 => by
    have h1 := fibWordAux_count_zero (k + 1)
    have h0 := fibWordAux_count_zero k
    have hf : Nat.fib (k + 2 + 1) = Nat.fib (k + 1) + Nat.fib (k + 1 + 1) := Nat.fib_add_two
    show (fibWordAux (k + 1) ++ fibWordAux k).count 0 = Nat.fib (k + 2 + 1)
    rw [List.count_append, h1, h0, hf]
    exact Nat.add_comm _ _

private lemma list_count_eq_sum_range_getD (l : List ℕ) (a d : ℕ) :
    l.count a = ∑ i ∈ Finset.range l.length, if l.getD i d = a then 1 else 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.count_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp [beq_iff_eq]

private lemma sum_fibWord_zero_range (k : ℕ) :
    (∑ i ∈ Finset.range (Nat.fib (k + 2)), if fibWord i = 0 then 1 else 0) = Nat.fib (k + 1) := by
  rw [← fibWordAux_length k]
  calc (∑ i ∈ Finset.range (fibWordAux k).length, if fibWord i = 0 then 1 else 0)
      = ∑ i ∈ Finset.range (fibWordAux k).length, if (fibWordAux k).getD i 0 = 0 then 1 else 0 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [fibWord_eq_getD k i (Finset.mem_range.mp hi)]
    _ = (fibWordAux k).count 0 := (list_count_eq_sum_range_getD (fibWordAux k) 0 0).symm
    _ = Nat.fib (k + 1) := fibWordAux_count_zero k

private lemma fib_rec_pos_grows (e : ℕ → ℤ) (hrec : ∀ k, e (k + 2) = e (k + 1) + e k)
    (m : ℕ) (h0 : 0 ≤ e m) (h1 : 1 ≤ e (m + 1)) :
    ∀ n : ℕ, 1 ≤ e (m + n + 1) ∧ (n : ℤ) + 1 ≤ e (m + n + 2) := by
  intro n
  induction n with
  | zero =>
    refine ⟨h1, ?_⟩
    have h2 : e (m + 0 + 2) = e (m + 1) + e m := by simpa using hrec m
    omega
  | succ n ih =>
    have hstep : e (m + (n + 1) + 2) = e (m + (n + 1) + 1) + e (m + n + 1) := by
      rw [show m + (n + 1) + 2 = (m + n + 1) + 2 by omega,
        show m + (n + 1) + 1 = (m + n + 1) + 1 by omega]
      exact hrec (m + n + 1)
    have he2 : m + (n + 1) + 1 = m + n + 2 := by omega
    refine ⟨?_, ?_⟩ <;> [rw [he2]; rw [hstep, he2]] <;> omega

private lemma eq_zero_of_fib_rec_bounded (e : ℕ → ℤ) (B : ℤ)
    (hrec : ∀ k, e (k + 2) = e (k + 1) + e k) (hbdd : ∀ k, |e k| ≤ B) :
    ∀ k, e k = 0 := by
  have hB_le : B ≤ (B.natAbs : ℤ) := Int.le_natAbs
  have h_not_nn : ∀ m : ℕ, ¬ (0 ≤ e m ∧ 1 ≤ e (m + 1)) := by
    intro m ⟨hm0, hm1⟩
    have hgrow := fib_rec_pos_grows e hrec m hm0 hm1 (B.natAbs + 1)
    have hbd := (abs_le.mp (hbdd (m + (B.natAbs + 1) + 2))).2
    have hlb : ((B.natAbs + 1 : ℕ) : ℤ) + 1 ≤ e (m + (B.natAbs + 1) + 2) := hgrow.2
    push_cast at hlb
    omega
  have h_not_pp : ∀ m : ℕ, ¬ (e m ≤ 0 ∧ e (m + 1) ≤ -1) := by
    intro m ⟨hm0, hm1⟩
    have hrec' : ∀ j, (-e (j + 2)) = (-e (j + 1)) + (-e j) := fun j => by
      have := hrec j; omega
    have hgrow := fib_rec_pos_grows (fun j => -e j) hrec' m (by omega) (by omega) (B.natAbs + 1)
    have hbd := (abs_le.mp (hbdd (m + (B.natAbs + 1) + 2))).1
    have hlb : ((B.natAbs + 1 : ℕ) : ℤ) + 1 ≤ -e (m + (B.natAbs + 1) + 2) := hgrow.2
    push_cast at hlb
    omega
  have halt : ∀ k : ℕ, ¬ (e k = 0 ∧ e (k + 1) = 0) →
      (0 < e k ∧ e (k + 1) < 0) ∨ (e k < 0 ∧ 0 < e (k + 1)) := by
    intro k hne
    have hr : e (k + 1 + 1) = e (k + 1) + e k := hrec k
    rcases lt_trichotomy (e k) 0 with hk_neg | hk_zero | hk_pos
    · rcases le_or_gt (e (k + 1)) 0 with hk1 | hk1
      · exact False.elim (h_not_pp (k + 1) ⟨hk1, by omega⟩)
      · exact Or.inr ⟨hk_neg, hk1⟩
    · rcases lt_trichotomy (e (k + 1)) 0 with hk1 | hk1 | hk1
      · exact False.elim (h_not_pp k ⟨by omega, by omega⟩)
      · exact False.elim (hne ⟨hk_zero, hk1⟩)
      · exact False.elim (h_not_nn k ⟨by omega, by omega⟩)
    · rcases le_or_gt (e (k + 1)) 0 with hk1 | hk1
      · exact Or.inl ⟨hk_pos, lt_of_le_of_ne hk1 (fun h0 => h_not_nn (k + 1) ⟨by omega, by omega⟩)⟩
      · exact False.elim (h_not_nn k ⟨by omega, by omega⟩)
  by_cases h01 : e 0 = 0 ∧ e 1 = 0
  · intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | k
      · exact h01.1
      · rcases k with _ | k
        · exact h01.2
        · rw [hrec k, ih (k + 1) (by omega), ih k (by omega), add_zero]
  · exfalso
    have halt_all : ∀ k : ℕ, (0 < e k ∧ e (k + 1) < 0) ∨ (e k < 0 ∧ 0 < e (k + 1)) := by
      intro k
      induction k with
      | zero => exact halt 0 h01
      | succ k ih =>
        refine halt (k + 1) (fun hzero => ?_)
        rcases ih with ⟨_, hlt⟩ | ⟨_, hgt⟩ <;> omega
    have hdrop : ∀ k : ℕ, |e (k + 1)| + 1 ≤ |e k| := by
      intro k
      have hk := halt_all k
      have hk1 := halt_all (k + 1)
      have hr : e (k + 1 + 1) = e (k + 1) + e k := hrec k
      rcases hk with ⟨hkp, hk1n⟩ | ⟨hkn, hk1p⟩
      · rcases hk1 with ⟨hk1p, _⟩ | ⟨_, hk2p⟩
        · omega
        · rw [abs_of_neg hk1n, abs_of_pos hkp]
          omega
      · rcases hk1 with ⟨_, hk2n⟩ | ⟨hk1n, _⟩
        · rw [abs_of_pos hk1p, abs_of_neg hkn]
          omega
        · omega
    have hdesc : ∀ k : ℕ, (k : ℤ) + |e k| ≤ |e 0| := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hd := hdrop k
        push_cast
        omega
    have hbad := hdesc ((|e 0|).natAbs + 1)
    have habs_nn : 0 ≤ |e ((|e 0|).natAbs + 1)| := abs_nonneg _
    have he0_lt : |e 0| < (((|e 0|).natAbs + 1 : ℕ) : ℤ) :=
      lt_of_le_of_lt Int.le_natAbs (by exact_mod_cast Nat.lt_succ_self _)
    omega

private lemma abs_sub_le_of_nonneg_le {x y B : ℤ} (hx0 : 0 ≤ x) (hxB : x ≤ B)
    (hy0 : 0 ≤ y) (hyB : y ≤ B) : |x - y| ≤ B := by
  rw [abs_sub_le_iff]
  constructor <;> omega

private lemma not_eventually_periodic_fibWord :
    ¬ ∃ p N : ℕ, 1 ≤ p ∧ ∀ n : ℕ, N ≤ n → fibWord (n + p) = fibWord n := by
  rintro ⟨p, N, hp, hper⟩
  let f : ℕ → ℕ := fun i => if fibWord i = 0 then 1 else 0
  let S : ℕ → ℕ := fun M => ∑ i ∈ Finset.range M, f i
  let c : ℕ := ∑ j ∈ Finset.range p, f (N + j)
  have hf_le1 : ∀ i : ℕ, f i ≤ 1 := fun i => by dsimp [f]; split_ifs <;> omega
  have hc_le_p : c ≤ p := by
    calc c = ∑ j ∈ Finset.range p, f (N + j) := rfl
      _ ≤ ∑ _ ∈ Finset.range p, 1 := Finset.sum_le_sum fun j _ => hf_le1 (N + j)
      _ = p := by simp
  have hS_le : ∀ M : ℕ, S M ≤ M := fun M => by
    calc S M = ∑ i ∈ Finset.range M, f i := rfl
      _ ≤ ∑ _ ∈ Finset.range M, 1 := Finset.sum_le_sum fun i _ => hf_le1 i
      _ = M := by simp
  have hf_shift : ∀ q j : ℕ, f (N + q * p + j) = f (N + j) := by
    intro q j
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show N + (q + 1) * p + j = (N + q * p + j) + p by ring]
      dsimp [f] at ih ⊢
      rw [hper _ (by omega)]
      exact ih
  have hsum_qp : ∀ q : ℕ, S (N + q * p) = S N + q * c := by
    intro q
    induction q with
    | zero => simp [S]
    | succ q ih =>
      have hblock : (∑ j ∈ Finset.range p, f (N + q * p + j)) = c :=
        Finset.sum_congr rfl fun j _ => hf_shift q j
      dsimp [S] at ih ⊢
      rw [show N + (q + 1) * p = (N + q * p) + p by ring, Finset.sum_range_add, ih, hblock]
      ring
  have hbound : ∀ M : ℕ,
      |(p : ℤ) * (S M : ℤ) - (c : ℤ) * (M : ℤ)| ≤ (p : ℤ) * ((N + p : ℕ) : ℤ) := by
    intro M
    rcases lt_or_ge M N with hMN | hNM
    · refine abs_sub_le_of_nonneg_le (by positivity) ?_ (by positivity) ?_
      · exact_mod_cast Nat.mul_le_mul_left p ((hS_le M).trans (by omega))
      · exact_mod_cast Nat.mul_le_mul hc_le_p (by omega : M ≤ N + p)
    · let q : ℕ := (M - N) / p
      let rem : ℕ := (M - N) % p
      have hdiv : q * p + rem = M - N := by
        dsimp [q, rem]; rw [Nat.mul_comm]; exact Nat.div_add_mod (M - N) p
      have hM_eq : M = (N + q * p) + rem := by omega
      have hrem_lt : rem < p := Nat.mod_lt (M - N) hp
      let rsum : ℕ := ∑ j ∈ Finset.range rem, f (N + q * p + j)
      have hrsum_le : rsum ≤ rem := by
        calc rsum = ∑ j ∈ Finset.range rem, f (N + q * p + j) := rfl
          _ ≤ ∑ _ ∈ Finset.range rem, 1 := Finset.sum_le_sum fun j _ => hf_le1 _
          _ = rem := by simp
      have hSM_eq : S M = S N + q * c + rsum := by
        dsimp [S]
        rw [hM_eq, Finset.sum_range_add]
        have h1 : (∑ i ∈ Finset.range (N + q * p), f i) = S N + q * c := hsum_qp q
        rw [h1]
      have hdiff_eq :
          (p : ℤ) * (S M : ℤ) - (c : ℤ) * (M : ℤ) =
            (p : ℤ) * ((S N + rsum : ℕ) : ℤ) - (c : ℤ) * ((N + rem : ℕ) : ℤ) := by
        rw [hSM_eq, hM_eq]
        push_cast
        ring
      rw [hdiff_eq]
      refine abs_sub_le_of_nonneg_le (by positivity) ?_ (by positivity) ?_
      · exact_mod_cast Nat.mul_le_mul_left p (by have := hS_le N; omega)
      · exact_mod_cast Nat.mul_le_mul hc_le_p (by omega : N + rem ≤ N + p)
  let e : ℕ → ℤ := fun k => (p : ℤ) * (Nat.fib (k + 1) : ℤ) - (c : ℤ) * (Nat.fib (k + 2) : ℤ)
  have he_rec : ∀ k : ℕ, e (k + 2) = e (k + 1) + e k := by
    intro k
    have hfib_k3 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
    have hfib_k4 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
    dsimp [e]
    rw [show k + 2 + 1 = k + 3 by omega, show k + 2 + 2 = k + 4 by omega,
      show k + 1 + 1 = k + 2 by omega, show k + 1 + 2 = k + 3 by omega,
      hfib_k4, hfib_k3]
    push_cast
    ring
  have he_bdd : ∀ k : ℕ, |e k| ≤ (p : ℤ) * ((N + p : ℕ) : ℤ) := by
    intro k
    have hS_fib : S (Nat.fib (k + 2)) = Nat.fib (k + 1) := sum_fibWord_zero_range k
    simpa [e, hS_fib] using hbound (Nat.fib (k + 2))
  have he_zero := eq_zero_of_fib_rec_bounded e ((p : ℤ) * ((N + p : ℕ) : ℤ)) he_rec he_bdd
  have h0 := he_zero 0
  have h1 := he_zero 1
  have hf3 : Nat.fib 3 = 2 := by decide
  dsimp [e] at h0 h1
  rw [hf3] at h1
  omega

/-- Transcendence of the Fibonacci Sturmian word digit series in every integer base `b ≥ 2`. -/
theorem transcendental_fibonacci_word_all_bases :
    ∀ b : ℕ, 2 ≤ b → Transcendental ℚ (digitSeries b fibWord) := by
  intro b hb
  have hdig : ∀ n : ℕ, fibWord n < b := fun n => (fibWord_lt_two n).trans_le hb
  have hirr : Irrational (digitSeries b fibWord) :=
    irrational_digitSeries_of_not_eventually_periodic b hb fibWord hdig not_eventually_periodic_fibWord
  refine transcendental_of_stammering_digits b hb fibWord hdig hirr (1 / 5) (by norm_num) ?_
  intro N
  have hfib : N + 4 ≤ Nat.fib (N + 6) := by
    simpa [Nat.add_assoc] using add_two_le_fib (N + 2)
  have hv_pos : 1 ≤ Nat.fib (N + 3) := Nat.fib_pos.mpr (by omega)
  exact ⟨Nat.fib (N + 4), Nat.fib (N + 3), Nat.fib (N + 6), by omega, hv_pos,
    o3_fibWord_window N, o3_fib_window_inequality N⟩

/- Section 6: Remaining O3 Controls -/

/-- O3 control: irrationality is essential in `transcendental_of_stammering_digits`, as the
constant digit sequence `fun _ => 1` satisfies the stammering hypothesis with `δ = 1` yet sums in
base `10` to `1 / 9`. -/
theorem o3_stammering_needs_irrational :
    (∀ N : ℕ, ∃ u v L : ℕ, N ≤ L ∧ 1 ≤ v ∧
      (∀ i : ℕ, u ≤ i → i + v < L → (fun _ : ℕ => 1) (i + v) = (fun _ : ℕ => 1) i) ∧
      (2 + (1 : ℝ)) * (v : ℝ) + (1 + (1 : ℝ)) * (u : ℝ) ≤ (L : ℝ)) ∧
    digitSeries 10 (fun _ : ℕ => 1) = 1 / 9 := by
  refine ⟨fun N => ⟨0, 1, max N 3, le_max_left N 3, le_rfl, fun _ _ _ => rfl, ?_⟩, ?_⟩
  · have h3 : (3 : ℝ) ≤ ((max N 3 : ℕ) : ℝ) := by exact_mod_cast le_max_right N 3
    norm_num
  · simpa [digitSeries, one_div] using PiTower.Round8RidoutFiniteSet.o3_geometric_ten_rational

end PiTower.Round8StammeringAndFibonacciWord
