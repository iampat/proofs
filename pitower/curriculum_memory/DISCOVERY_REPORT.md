# PiTower Discovery Report: Investigating ${}^4\pi = \pi^{\pi^{\pi^\pi}} \notin \mathbb{Z}$

_Generated at: `2026-11-28T07:03:11.262223+00:00`_

## 1. Executive Summary

| Metric | Value |
|---|---:|
| Machine-Verified Lean 4 Theorems (Total) | 58 |
| Unconditional Lean 4 Theorems | 47 |
| Conditional Lean 4 Theorems (Explicit `Prop` Hypotheses) | 11 |
| `PiTower/Verified/` Zero-`sorry`/`axiom`/`admit` Audit | PASS (6 files) |
| Redteam Verdicts Audited | 22 |
| Candidates Passed Redteam (`REDTEAM_PASSED`) | 20 |
| Candidates Rejected Missing $\pi$-Identity | 1 |
| Mathematical Obstructions Cataloged | 9 |
| Active Synthesized Negative Constraints | 5 |

## 2. Machine-Verified Lean 4 Theorems (Rungs 2–4)

| Rung | File Path | Theorem | Kind | Explicit Hypotheses |
|---:|---|---|---|---|
| 2 | `formal_lean/PiTower/Verified/ConsecutiveExclusion.lean` | `consecutive_tetration_pi_not_both_int` | Unconditional | _None_ |
| 2 | `formal_lean/PiTower/Verified/ConsecutiveExclusion.lean` | `consecutive_tetration_pi_not_rat_and_algebraic` | Unconditional | _None_ |
| 2 | `formal_lean/PiTower/Verified/ConsecutiveExclusion.lean` | `tet3_and_tet4_pi_not_both_int` | Unconditional | _None_ |
| 2 | `formal_lean/PiTower/Verified/ConsecutiveExclusion.lean` | `tetration_pi_succ_transcendental_of_rat` | Unconditional | _None_ |
| 2 | `formal_lean/PiTower/Verified/Defs.lean` | `one_lt_pi` | Unconditional | _None_ |
| 2 | `formal_lean/PiTower/Verified/Defs.lean` | `one_lt_tetration` | Unconditional | _None_ |
| 2 | `formal_lean/PiTower/Verified/Defs.lean` | `one_lt_tetration_pi` | Unconditional | _None_ |
| 2 | `formal_lean/PiTower/Verified/Defs.lean` | `tetration_exp_log` | Unconditional | _None_ |
| 2 | `formal_lean/PiTower/Verified/Defs.lean` | `tetration_four` | Unconditional | _None_ |
| 2 | `formal_lean/PiTower/Verified/Defs.lean` | `tetration_lt_succ` | Unconditional | _None_ |
| 2 | `formal_lean/PiTower/Verified/Defs.lean` | `tetration_nonneg` | Unconditional | _None_ |
| 2 | `formal_lean/PiTower/Verified/Defs.lean` | `tetration_one` | Unconditional | _None_ |
| 2 | `formal_lean/PiTower/Verified/Defs.lean` | `tetration_pi_gt_one` | Unconditional | _None_ |
| 2 | `formal_lean/PiTower/Verified/Defs.lean` | `tetration_pi_gt_three` | Unconditional | _None_ |
| 2 | `formal_lean/PiTower/Verified/Defs.lean` | `tetration_pi_pos` | Unconditional | _None_ |
| 2 | `formal_lean/PiTower/Verified/Defs.lean` | `tetration_pos` | Unconditional | _None_ |
| 2 | `formal_lean/PiTower/Verified/Defs.lean` | `tetration_strictMono_nat` | Unconditional | _None_ |
| 2 | `formal_lean/PiTower/Verified/Defs.lean` | `tetration_succ` | Unconditional | _None_ |
| 2 | `formal_lean/PiTower/Verified/Defs.lean` | `tetration_three` | Unconditional | _None_ |
| 2 | `formal_lean/PiTower/Verified/Defs.lean` | `tetration_two` | Unconditional | _None_ |
| 2 | `formal_lean/PiTower/Verified/Defs.lean` | `tetration_zero` | Unconditional | _None_ |
| 2 | `formal_lean/PiTower/Verified/PiTranscendental.lean` | `exists_subset_sum_poly` | Unconditional | _None_ |
| 2 | `formal_lean/PiTower/Verified/PiTranscendental.lean` | `transcendental_pi` | Unconditional | _None_ |
| 3 | `formal_lean/PiTower/Verified/SchanuelImpliesTet4.lean` | `algIndep_of_card_le_trdeg_adjoin` | Unconditional | _None_ |
| 3 | `formal_lean/PiTower/Verified/SchanuelImpliesTet4.lean` | `exp_piSchanuelExponents_succ` | Unconditional | _None_ |
| 3 | `formal_lean/PiTower/Verified/SchanuelImpliesTet4.lean` | `exp_piSchanuelExponents_zero` | Unconditional | _None_ |
| 3 | `formal_lean/PiTower/Verified/SchanuelImpliesTet4.lean` | `log_pi_ne_zero` | Unconditional | _None_ |
| 3 | `formal_lean/PiTower/Verified/SchanuelImpliesTet4.lean` | `piSchanuelExponents_succ` | Unconditional | _None_ |
| 3 | `formal_lean/PiTower/Verified/SchanuelImpliesTet4.lean` | `piSchanuelExponents_zero` | Unconditional | _None_ |
| 3 | `formal_lean/PiTower/Verified/SchanuelImpliesTet4.lean` | `schanuelField_le_adjoin_I_piTowerFamily` | Unconditional | _None_ |
| 3 | `formal_lean/PiTower/Verified/SchanuelImpliesTet4.lean` | `schanuel_implies_algIndep_piTowerFamily` | Conditional | `SchanuelConjecture` |
| 3 | `formal_lean/PiTower/Verified/SchanuelImpliesTet4.lean` | `schanuel_implies_not_int_tet4` | Conditional | `SchanuelConjecture` |
| 3 | `formal_lean/PiTower/Verified/SchanuelImpliesTet4.lean` | `schanuel_implies_transcendental_tet4` | Conditional | `SchanuelConjecture` |
| 3 | `formal_lean/PiTower/Verified/SchanuelImpliesTet4.lean` | `schanuel_implies_transcendental_tetration_pi` | Conditional | `SchanuelConjecture` |
| 3 | `formal_lean/PiTower/Verified/SchanuelImpliesTet4.lean` | `trdeg_adjoin_insert_I_le` | Unconditional | _None_ |
| 4 | `formal_lean/PiTower/Verified/ConditionalReductions.lean` | `algIndep_tet3_and_step5_implies_not_int_tet4` | Conditional | `hind3 : AlgebraicIndependent ℚ ![Real.pi, tetration Real.pi 2, tetration Real.pi 3]`, `hS4 : SchanuelAtPiTower 4` |
| 4 | `formal_lean/PiTower/Verified/ConditionalReductions.lean` | `algIndep_tet3_and_step5_implies_transcendental_tet4` | Conditional | `hind3 : AlgebraicIndependent ℚ ![Real.pi, tetration Real.pi 2, tetration Real.pi 3]`, `hS4 : SchanuelAtPiTower 4` |
| 4 | `formal_lean/PiTower/Verified/ConditionalReductions.lean` | `continuousOn_tetration_Ici_one` | Unconditional | _None_ |
| 4 | `formal_lean/PiTower/Verified/ConditionalReductions.lean` | `diophantine_squeeze_not_int` | Unconditional | _None_ |
| 4 | `formal_lean/PiTower/Verified/ConditionalReductions.lean` | `exists_irrational_tet2_eq_two` | Unconditional | _None_ |
| 4 | `formal_lean/PiTower/Verified/ConditionalReductions.lean` | `exists_super_root_tetration` | Unconditional | _None_ |
| 4 | `formal_lean/PiTower/Verified/ConditionalReductions.lean` | `gelfondSchneider_implies_exists_transcendental_tet2_eq_two` | Conditional | `hGS : GelfondSchneiderProp` |
| 4 | `formal_lean/PiTower/Verified/ConditionalReductions.lean` | `linear_form_logs_excludes_tet4_int` | Unconditional | _None_ |
| 4 | `formal_lean/PiTower/Verified/ConditionalReductions.lean` | `schanuel_implies_towerSchanuelUpTo4` | Conditional | `SchanuelConjecture` |
| 4 | `formal_lean/PiTower/Verified/ConditionalReductions.lean` | `self_le_tetration` | Unconditional | _None_ |
| 4 | `formal_lean/PiTower/Verified/ConditionalReductions.lean` | `tet4_int_implies_irrational_tet3` | Unconditional | _None_ |
| 4 | `formal_lean/PiTower/Verified/ConditionalReductions.lean` | `tet4_int_implies_transcendental_tet3_mul_log_pi` | Unconditional | _None_ |
| 4 | `formal_lean/PiTower/Verified/ConditionalReductions.lean` | `tet4_pi_eq_int_gt_three` | Unconditional | _None_ |
| 4 | `formal_lean/PiTower/Verified/ConditionalReductions.lean` | `tet4_pi_eq_int_gt_three_pow_three_pow_27` | Unconditional | _None_ |
| 4 | `formal_lean/PiTower/Verified/ConditionalReductions.lean` | `tet4_pi_eq_int_iff_log` | Unconditional | _None_ |
| 4 | `formal_lean/PiTower/Verified/ConditionalReductions.lean` | `tetration_succ_eq_iff_mul_log_eq` | Unconditional | _None_ |
| 4 | `formal_lean/PiTower/Verified/ConditionalReductions.lean` | `three_pow_27_lt_tet3_pi` | Unconditional | _None_ |
| 4 | `formal_lean/PiTower/Verified/ConditionalReductions.lean` | `three_pow_three_pow_27_lt_tet4_pi` | Unconditional | _None_ |
| 4 | `formal_lean/PiTower/Verified/ConditionalReductions.lean` | `towerSchanuelUpTo4_implies_algIndep_piTowerFamily` | Conditional | `hT : TowerSchanuelUpTo4` |
| 4 | `formal_lean/PiTower/Verified/ConditionalReductions.lean` | `towerSchanuelUpTo4_implies_not_int_tet4` | Conditional | `hT : TowerSchanuelUpTo4` |
| 4 | `formal_lean/PiTower/Verified/ConditionalReductions.lean` | `towerSchanuelUpTo4_implies_transcendental_tet4` | Conditional | `hT : TowerSchanuelUpTo4` |
| 4 | `formal_lean/PiTower/Verified/LogTranscendence.lean` | `transcendental_log_int` | Unconditional | _None_ |
| 4 | `formal_lean/PiTower/Verified/LogTranscendence.lean` | `transcendental_log_nat` | Unconditional | _None_ |

### Formal Theorem Signatures

- **`consecutive_tetration_pi_not_both_int`** (Rung 2, `formal_lean/PiTower/Verified/ConsecutiveExclusion.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem consecutive_tetration_pi_not_both_int (n : ℕ) : ¬ ((∃ a : ℤ, tetration Real.pi n = (a : ℝ)) ∧ (∃ b : ℤ, tetration Real.pi (n + 1) = (b : ℝ)))
  ```
- **`consecutive_tetration_pi_not_rat_and_algebraic`** (Rung 2, `formal_lean/PiTower/Verified/ConsecutiveExclusion.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem consecutive_tetration_pi_not_rat_and_algebraic (n : ℕ) : ¬ ((∃ q : ℚ, tetration Real.pi n = (q : ℝ)) ∧ IsAlgebraic ℚ (tetration Real.pi (n + 1)))
  ```
- **`tet3_and_tet4_pi_not_both_int`** (Rung 2, `formal_lean/PiTower/Verified/ConsecutiveExclusion.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem tet3_and_tet4_pi_not_both_int : ¬ ((∃ a : ℤ, tetration Real.pi 3 = (a : ℝ)) ∧ (∃ b : ℤ, tetration Real.pi 4 = (b : ℝ)))
  ```
- **`tetration_pi_succ_transcendental_of_rat`** (Rung 2, `formal_lean/PiTower/Verified/ConsecutiveExclusion.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem tetration_pi_succ_transcendental_of_rat {n : ℕ} {q : ℚ} (hq : tetration Real.pi n = (q : ℝ)) : Transcendental ℚ (tetration Real.pi (n + 1))
  ```
- **`one_lt_pi`** (Rung 2, `formal_lean/PiTower/Verified/Defs.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem one_lt_pi : (1 : ℝ) < Real.pi
  ```
- **`one_lt_tetration`** (Rung 2, `formal_lean/PiTower/Verified/Defs.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem one_lt_tetration {x : ℝ} (hx : 1 < x) : ∀ {n : ℕ}, 1 ≤ n → 1 < tetration x n
  ```
- **`one_lt_tetration_pi`** (Rung 2, `formal_lean/PiTower/Verified/Defs.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem one_lt_tetration_pi {n : ℕ} (hn : 1 ≤ n) : 1 < tetration Real.pi n
  ```
- **`tetration_exp_log`** (Rung 2, `formal_lean/PiTower/Verified/Defs.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem tetration_exp_log {x : ℝ} (hx : 0 < x) (n : ℕ) : tetration x (n + 1) = Real.exp (tetration x n * Real.log x)
  ```
- **`tetration_four`** (Rung 2, `formal_lean/PiTower/Verified/Defs.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem tetration_four (x : ℝ) : tetration x 4 = x ^ (x ^ (x ^ x))
  ```
- **`tetration_lt_succ`** (Rung 2, `formal_lean/PiTower/Verified/Defs.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem tetration_lt_succ {x : ℝ} (hx : 1 < x) : ∀ n : ℕ, tetration x n < tetration x (n + 1)
  ```
- **`tetration_nonneg`** (Rung 2, `formal_lean/PiTower/Verified/Defs.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem tetration_nonneg {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 ≤ tetration x n
  ```
- **`tetration_one`** (Rung 2, `formal_lean/PiTower/Verified/Defs.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem tetration_one (x : ℝ) : tetration x 1 = x
  ```
- **`tetration_pi_gt_one`** (Rung 2, `formal_lean/PiTower/Verified/Defs.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem tetration_pi_gt_one {n : ℕ} (hn : 1 ≤ n) : 1 < tetration Real.pi n
  ```
- **`tetration_pi_gt_three`** (Rung 2, `formal_lean/PiTower/Verified/Defs.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem tetration_pi_gt_three {n : ℕ} (hn : 1 ≤ n) : (3 : ℝ) < tetration Real.pi n
  ```
- **`tetration_pi_pos`** (Rung 2, `formal_lean/PiTower/Verified/Defs.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem tetration_pi_pos (n : ℕ) : 0 < tetration Real.pi n
  ```
- **`tetration_pos`** (Rung 2, `formal_lean/PiTower/Verified/Defs.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem tetration_pos {x : ℝ} (hx : 0 < x) : ∀ n : ℕ, 0 < tetration x n
  ```
- **`tetration_strictMono_nat`** (Rung 2, `formal_lean/PiTower/Verified/Defs.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem tetration_strictMono_nat {x : ℝ} (hx : 1 < x) : StrictMono (tetration x)
  ```
- **`tetration_succ`** (Rung 2, `formal_lean/PiTower/Verified/Defs.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem tetration_succ (x : ℝ) (n : ℕ) : tetration x (n + 1) = x ^ (tetration x n)
  ```
- **`tetration_three`** (Rung 2, `formal_lean/PiTower/Verified/Defs.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem tetration_three (x : ℝ) : tetration x 3 = x ^ (x ^ x)
  ```
- **`tetration_two`** (Rung 2, `formal_lean/PiTower/Verified/Defs.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem tetration_two (x : ℝ) : tetration x 2 = x ^ x
  ```
- **`tetration_zero`** (Rung 2, `formal_lean/PiTower/Verified/Defs.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem tetration_zero (x : ℝ) : tetration x 0 = 1
  ```
- **`exists_subset_sum_poly`** (Rung 2, `formal_lean/PiTower/Verified/PiTranscendental.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem exists_subset_sum_poly (P : ℤ[X]) (hP : P ≠ 0) : ∃ Q : ℤ[X], Q ≠ 0 ∧ Q.aroots ℂ = (Finset.univ : Finset (Finset (Fin (P.aroots ℂ).card))).val.map (fun s => ∑ i ∈ s, ((P.aroots ℂ).toList.get ⟨i.1, by simp [i.2]⟩))
  ```
- **`transcendental_pi`** (Rung 2, `formal_lean/PiTower/Verified/PiTranscendental.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem transcendental_pi : Transcendental ℚ Real.pi
  ```
- **`algIndep_of_card_le_trdeg_adjoin`** (Rung 3, `formal_lean/PiTower/Verified/SchanuelImpliesTet4.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem algIndep_of_card_le_trdeg_adjoin {m : ℕ} (f : Fin m → ℂ) (hle : (m : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range f))) : AlgebraicIndependent ℚ f
  ```
- **`exp_piSchanuelExponents_succ`** (Rung 3, `formal_lean/PiTower/Verified/SchanuelImpliesTet4.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem exp_piSchanuelExponents_succ (k : ℕ) (j : ℕ) (hj : j + 1 < k + 1) : Complex.exp (piSchanuelExponents k ⟨j + 1, hj⟩) = ((tetration Real.pi (j + 1) : ℝ) : ℂ)
  ```
- **`exp_piSchanuelExponents_zero`** (Rung 3, `formal_lean/PiTower/Verified/SchanuelImpliesTet4.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem exp_piSchanuelExponents_zero (k : ℕ) : Complex.exp (piSchanuelExponents k ⟨0, Nat.succ_pos k⟩) = -1
  ```
- **`log_pi_ne_zero`** (Rung 3, `formal_lean/PiTower/Verified/SchanuelImpliesTet4.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem log_pi_ne_zero : Real.log Real.pi ≠ 0
  ```
- **`piSchanuelExponents_succ`** (Rung 3, `formal_lean/PiTower/Verified/SchanuelImpliesTet4.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem piSchanuelExponents_succ (k : ℕ) (j : Fin k) : piSchanuelExponents k j.succ = ((tetration Real.pi j.1 : ℝ) : ℂ) * ((Real.log Real.pi : ℝ) : ℂ)
  ```
- **`piSchanuelExponents_zero`** (Rung 3, `formal_lean/PiTower/Verified/SchanuelImpliesTet4.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem piSchanuelExponents_zero (k : ℕ) : piSchanuelExponents k 0 = Complex.I * (Real.pi : ℂ)
  ```
- **`schanuelField_le_adjoin_I_piTowerFamily`** (Rung 3, `formal_lean/PiTower/Verified/SchanuelImpliesTet4.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem schanuelField_le_adjoin_I_piTowerFamily (k : ℕ) (hk : 1 ≤ k) : IntermediateField.adjoin ℚ (Set.range (piSchanuelExponents k) ∪ Set.range (Complex.exp ∘ piSchanuelExponents k)) ≤ IntermediateField.adjoin ℚ (insert Complex.I (Set.range (piTowerFamily k)))
  ```
- **`schanuel_implies_algIndep_piTowerFamily`** (Rung 3, `formal_lean/PiTower/Verified/SchanuelImpliesTet4.lean`)
  - Hypotheses: SchanuelConjecture
  ```lean
  theorem schanuel_implies_algIndep_piTowerFamily (hS : SchanuelConjecture) : ∀ k : ℕ, 1 ≤ k → AlgebraicIndependent ℚ (piTowerFamily k)
  ```
- **`schanuel_implies_not_int_tet4`** (Rung 3, `formal_lean/PiTower/Verified/SchanuelImpliesTet4.lean`)
  - Hypotheses: SchanuelConjecture
  ```lean
  theorem schanuel_implies_not_int_tet4 (hS : SchanuelConjecture) : ¬ ∃ N : ℤ, tetration Real.pi 4 = (N : ℝ)
  ```
- **`schanuel_implies_transcendental_tet4`** (Rung 3, `formal_lean/PiTower/Verified/SchanuelImpliesTet4.lean`)
  - Hypotheses: SchanuelConjecture
  ```lean
  theorem schanuel_implies_transcendental_tet4 (hS : SchanuelConjecture) : Transcendental ℚ (tetration Real.pi 4)
  ```
- **`schanuel_implies_transcendental_tetration_pi`** (Rung 3, `formal_lean/PiTower/Verified/SchanuelImpliesTet4.lean`)
  - Hypotheses: SchanuelConjecture
  ```lean
  theorem schanuel_implies_transcendental_tetration_pi (hS : SchanuelConjecture) (k : ℕ) (hk : 1 ≤ k) : Transcendental ℚ (tetration Real.pi k)
  ```
- **`trdeg_adjoin_insert_I_le`** (Rung 3, `formal_lean/PiTower/Verified/SchanuelImpliesTet4.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem trdeg_adjoin_insert_I_le (s : Set ℂ) : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (insert Complex.I s)) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ s)
  ```
- **`algIndep_tet3_and_step5_implies_not_int_tet4`** (Rung 4, `formal_lean/PiTower/Verified/ConditionalReductions.lean`)
  - Hypotheses: hind3 : AlgebraicIndependent ℚ ![Real.pi, tetration Real.pi 2, tetration Real.pi 3], hS4 : SchanuelAtPiTower 4
  ```lean
  theorem algIndep_tet3_and_step5_implies_not_int_tet4 (hind3 : AlgebraicIndependent ℚ ![Real.pi, tetration Real.pi 2, tetration Real.pi 3]) (hS4 : SchanuelAtPiTower 4) : ¬ ∃ N : ℤ, tetration Real.pi 4 = (N : ℝ)
  ```
- **`algIndep_tet3_and_step5_implies_transcendental_tet4`** (Rung 4, `formal_lean/PiTower/Verified/ConditionalReductions.lean`)
  - Hypotheses: hind3 : AlgebraicIndependent ℚ ![Real.pi, tetration Real.pi 2, tetration Real.pi 3], hS4 : SchanuelAtPiTower 4
  ```lean
  theorem algIndep_tet3_and_step5_implies_transcendental_tet4 (hind3 : AlgebraicIndependent ℚ ![Real.pi, tetration Real.pi 2, tetration Real.pi 3]) (hS4 : SchanuelAtPiTower 4) : Transcendental ℚ (tetration Real.pi 4)
  ```
- **`continuousOn_tetration_Ici_one`** (Rung 4, `formal_lean/PiTower/Verified/ConditionalReductions.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem continuousOn_tetration_Ici_one : ∀ n : ℕ, ContinuousOn (fun x : ℝ => tetration x n) (Set.Ici 1)
  ```
- **`diophantine_squeeze_not_int`** (Rung 4, `formal_lean/PiTower/Verified/ConditionalReductions.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem diophantine_squeeze_not_int {p q : ℤ} {x : ℝ} (hndvd : ¬ (q ∣ p)) (hlt : |(q : ℝ) * x - (p : ℝ)| < 1) : ¬ ∃ N : ℤ, x = (N : ℝ)
  ```
- **`exists_irrational_tet2_eq_two`** (Rung 4, `formal_lean/PiTower/Verified/ConditionalReductions.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem exists_irrational_tet2_eq_two : ∃ T : ℝ, 1 < T ∧ Irrational T ∧ tetration T 2 = 2
  ```
- **`exists_super_root_tetration`** (Rung 4, `formal_lean/PiTower/Verified/ConditionalReductions.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem exists_super_root_tetration {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hy : 1 ≤ y) : ∃ x : ℝ, 1 ≤ x ∧ tetration x n = y
  ```
- **`gelfondSchneider_implies_exists_transcendental_tet2_eq_two`** (Rung 4, `formal_lean/PiTower/Verified/ConditionalReductions.lean`)
  - Hypotheses: hGS : GelfondSchneiderProp
  ```lean
  theorem gelfondSchneider_implies_exists_transcendental_tet2_eq_two (hGS : GelfondSchneiderProp) : ∃ T : ℝ, 1 < T ∧ Transcendental ℚ T ∧ tetration T 2 = 2
  ```
- **`linear_form_logs_excludes_tet4_int`** (Rung 4, `formal_lean/PiTower/Verified/ConditionalReductions.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem linear_form_logs_excludes_tet4_int {N p q : ℤ} {ε : ℝ} (hN : 1 ≤ N) (happrox : |(q : ℝ) * tetration Real.pi 3 - (p : ℝ)| * Real.log Real.pi < ε) (hlower : ε ≤ |(q : ℝ) * Real.log (N : ℝ) - (p : ℝ) * Real.log Real.pi|) : tetration Real.pi 4 ≠ (N : ℝ)
  ```
- **`schanuel_implies_towerSchanuelUpTo4`** (Rung 4, `formal_lean/PiTower/Verified/ConditionalReductions.lean`)
  - Hypotheses: SchanuelConjecture
  ```lean
  theorem schanuel_implies_towerSchanuelUpTo4 (hS : SchanuelConjecture) : TowerSchanuelUpTo4
  ```
- **`self_le_tetration`** (Rung 4, `formal_lean/PiTower/Verified/ConditionalReductions.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem self_le_tetration {x : ℝ} (hx : 1 ≤ x) : ∀ {n : ℕ}, 1 ≤ n → x ≤ tetration x n
  ```
- **`tet4_int_implies_irrational_tet3`** (Rung 4, `formal_lean/PiTower/Verified/ConditionalReductions.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem tet4_int_implies_irrational_tet3 : (∃ N : ℤ, tetration Real.pi 4 = (N : ℝ)) → Irrational (tetration Real.pi 3)
  ```
- **`tet4_int_implies_transcendental_tet3_mul_log_pi`** (Rung 4, `formal_lean/PiTower/Verified/ConditionalReductions.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem tet4_int_implies_transcendental_tet3_mul_log_pi : ∀ N : ℤ, tetration Real.pi 4 = (N : ℝ) → Transcendental ℚ (tetration Real.pi 3 * Real.log Real.pi)
  ```
- **`tet4_pi_eq_int_gt_three`** (Rung 4, `formal_lean/PiTower/Verified/ConditionalReductions.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem tet4_pi_eq_int_gt_three (N : ℤ) (h : tetration Real.pi 4 = (N : ℝ)) : (3 : ℤ) < N
  ```
- **`tet4_pi_eq_int_gt_three_pow_three_pow_27`** (Rung 4, `formal_lean/PiTower/Verified/ConditionalReductions.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem tet4_pi_eq_int_gt_three_pow_three_pow_27 (N : ℤ) (h : tetration Real.pi 4 = (N : ℝ)) : (3 : ℤ) ^ ((3 : ℕ) ^ 27) < N
  ```
- **`tet4_pi_eq_int_iff_log`** (Rung 4, `formal_lean/PiTower/Verified/ConditionalReductions.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem tet4_pi_eq_int_iff_log (N : ℤ) (hN : 1 ≤ N) : tetration Real.pi 4 = (N : ℝ) ↔ tetration Real.pi 3 * Real.log Real.pi = Real.log (N : ℝ)
  ```
- **`tetration_succ_eq_iff_mul_log_eq`** (Rung 4, `formal_lean/PiTower/Verified/ConditionalReductions.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem tetration_succ_eq_iff_mul_log_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (n : ℕ) : tetration x (n + 1) = y ↔ tetration x n * Real.log x = Real.log y
  ```
- **`three_pow_27_lt_tet3_pi`** (Rung 4, `formal_lean/PiTower/Verified/ConditionalReductions.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem three_pow_27_lt_tet3_pi : (((3 : ℕ) ^ 27 : ℕ) : ℝ) < tetration Real.pi 3
  ```
- **`three_pow_three_pow_27_lt_tet4_pi`** (Rung 4, `formal_lean/PiTower/Verified/ConditionalReductions.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem three_pow_three_pow_27_lt_tet4_pi : (3 : ℝ) ^ ((3 : ℕ) ^ 27) < tetration Real.pi 4
  ```
- **`towerSchanuelUpTo4_implies_algIndep_piTowerFamily`** (Rung 4, `formal_lean/PiTower/Verified/ConditionalReductions.lean`)
  - Hypotheses: hT : TowerSchanuelUpTo4
  ```lean
  theorem towerSchanuelUpTo4_implies_algIndep_piTowerFamily (hT : TowerSchanuelUpTo4) : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → AlgebraicIndependent ℚ (piTowerFamily k)
  ```
- **`towerSchanuelUpTo4_implies_not_int_tet4`** (Rung 4, `formal_lean/PiTower/Verified/ConditionalReductions.lean`)
  - Hypotheses: hT : TowerSchanuelUpTo4
  ```lean
  theorem towerSchanuelUpTo4_implies_not_int_tet4 (hT : TowerSchanuelUpTo4) : ¬ ∃ N : ℤ, tetration Real.pi 4 = (N : ℝ)
  ```
- **`towerSchanuelUpTo4_implies_transcendental_tet4`** (Rung 4, `formal_lean/PiTower/Verified/ConditionalReductions.lean`)
  - Hypotheses: hT : TowerSchanuelUpTo4
  ```lean
  theorem towerSchanuelUpTo4_implies_transcendental_tet4 (hT : TowerSchanuelUpTo4) : Transcendental ℚ (tetration Real.pi 4)
  ```
- **`transcendental_log_int`** (Rung 4, `formal_lean/PiTower/Verified/LogTranscendence.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem transcendental_log_int {N : ℤ} (hN : 2 ≤ N) : Transcendental ℚ (Real.log (N : ℝ))
  ```
- **`transcendental_log_nat`** (Rung 4, `formal_lean/PiTower/Verified/LogTranscendence.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem transcendental_log_nat {N : ℕ} (hN : 2 ≤ N) : Transcendental ℚ (Real.log (N : ℝ))
  ```

## 3. Empirical Evolutionary Curves (Rung 1 & Rung 4)

### 3.1 Rung 1 Calibration Curve ($^2\pi$ & $^3\pi$)

- Recorded at: `2026-11-28T06:46:22.716395+00:00` | Baseline `tet2`/`tet3` proof: `PASS` | Candidates evaluated: `6` | Passed: `6` | Rejected: `0`

| Gen | Best Margin | Mean Margin | Evaluated | Finite / Emitted |
|---:|---:|---:|---:|---:|
| 0 | -8.91538 | -6.60176 | 8 | 8 |
| 1 | -11.1442 | -7.18981 | 8 | 8 |
| 2 | -15.6019 | -9.00807 | 8 | 8 |
| 3 | -20.0596 | -12.328 | 8 | 8 |
| 4 | -22.2885 | -15.8805 | 8 | 8 |
| 5 | -22.2885 | -15.0557 | 8 | 8 |
| 6 | -22.2885 | -13.9007 | 8 | 8 |
| 7 | -22.2885 | -17.006 | 8 | 8 |

### 3.2 Rung 4 Open Discovery Batches ($^4\pi$)

#### Batch 1: `rung4_batch1_exploratory` (Generations: 18, Negative Constraints Fed: 0)

- Recorded at: `2026-11-28T06:58:07.945619+00:00` | Candidates evaluated: `7` | Passed redteam: `5` | Rejected: `2` | Obstructions logged: `7`

| Gen | Best Margin | Mean Margin | Evaluated | Finite / Emitted |
|---:|---:|---:|---:|---:|
| 0 | 0 | 5.45126e+19 | 10 | 9 |
| 1 | 0 | 6.1365e+17 | 10 | 10 |
| 2 | 0 | 4.11754e+18 | 10 | 9 |
| 3 | 0 | 0.4 | 10 | 10 |
| 4 | 0 | 8.27293e+18 | 10 | 8 |
| 5 | 0 | 0.2 | 10 | 10 |
| 6 | 0 | 0.333333 | 10 | 9 |
| 7 | 0 | 0.2 | 10 | 10 |
| 8 | 0 | 1.53413e+17 | 10 | 10 |
| 9 | 0 | 0.4 | 10 | 10 |
| 10 | 0 | 1.58083e+19 | 10 | 10 |
| 11 | 0 | 1.17489e+19 | 10 | 10 |
| 12 | 0 | 0.2 | 10 | 10 |
| 13 | 0 | 9.14171e+18 | 10 | 10 |
| 14 | 0 | 9.64537e+18 | 10 | 10 |
| 15 | 0 | 0.2 | 10 | 10 |
| 16 | 0 | 4.3585e+18 | 10 | 10 |
| 17 | 0 | 0.2 | 10 | 10 |

#### Batch 2: `rung4_batch2_constrained` (Generations: 25, Negative Constraints Fed: 5)

- Recorded at: `2026-11-28T06:59:41.892804+00:00` | Candidates evaluated: `9` | Passed redteam: `9` | Rejected: `0` | Obstructions logged: `2`

| Gen | Best Margin | Mean Margin | Evaluated | Finite / Emitted |
|---:|---:|---:|---:|---:|
| 0 | -1 | 3.84592e+18 | 12 | 12 |
| 1 | -1 | -1 | 12 | 12 |
| 2 | -1 | 2.55688e+17 | 12 | 12 |
| 3 | -1 | 2.55688e+17 | 12 | 12 |
| 4 | -1 | 1.91479e+18 | 12 | 12 |
| 5 | -1 | -0.921729 | 12 | 12 |
| 6 | -1 | 1.91479e+18 | 12 | 12 |
| 7 | -1 | 5.11375e+17 | 12 | 12 |
| 8 | -1 | 1.91479e+18 | 12 | 12 |
| 9 | -1 | 1.27844e+17 | 12 | 12 |
| 10 | -1 | 1.27844e+17 | 12 | 12 |
| 11 | -1 | 2.17048e+18 | 12 | 12 |
| 12 | -1 | 1.27844e+17 | 12 | 12 |
| 13 | -1 | -0.810612 | 12 | 12 |
| 14 | -1 | 5.87222e+18 | 12 | 12 |
| 15 | -1 | -0.958333 | 12 | 12 |
| 16 | -1 | 1.91479e+18 | 12 | 12 |
| 17 | -1 | 2.17048e+18 | 12 | 12 |
| 18 | -1 | 1.27844e+17 | 12 | 12 |
| 19 | -1 | 1.91479e+18 | 12 | 12 |
| 20 | -1 | -1 | 12 | 12 |
| 21 | -1 | -0.838396 | 12 | 12 |
| 22 | -1 | -0.958333 | 12 | 12 |
| 23 | -1 | -0.958333 | 12 | 12 |
| 24 | -1 | -0.822558 | 12 | 12 |

## 4. Fake-$\pi$ Decoy-Gate & 500-Digit Interval Audit Statistics

- Total verdicts: **22** | Mean runtime: **0.045s** | Max runtime: **0.259s** (SLA: `< 5.0s`)

### Verdict Breakdown

| Verdict Status | Count |
|---|---:|
| `REDTEAM_PASSED` | 20 |
| `REJECTED_MISSING_PI_IDENTITY` | 1 |
| `REJECTED_INTERVAL_FAILURE` | 0 |
| `REJECTED_ZERO_ESTIMATE` | 1 |
| `REJECTED_MALFORMED` | 0 |

### Decoy Family Audit Breakdown

| Decoy Family | Substitutions | Proof Broke (Expected) | Proof Survived (Caught!) |
|---|---:|---:|---:|
| `T_power_T_eq_2` | 22 | 21 | 1 |
| `fourth_super_root` | 132 | 126 | 6 |
| `near_pi_fourth_super_root` | 22 | 21 | 1 |
| `third_super_root` | 88 | 84 | 4 |

## 5. Catalog of Mathematical Obstructions Mapped

### 5.1 Obstruction Distribution

| Failure Category | Count |
|---|---:|
| `ASYMPTOTIC_SQUEEZE_FAILURE` | 7 |
| `MISSING_PI_IDENTITY` | 1 |
| `ZERO_ESTIMATE_FAILURE` | 1 |

| Search Track | Count |
|---|---:|
| `A_auxiliary_squeeze` | 2 |
| `B_algebraic_independence` | 3 |
| `C_sublinear_fractional` | 4 |

### 5.2 Active Synthesized Negative Constraints

- [A_auxiliary_squeeze | ASYMPTOTIC_SQUEEZE_FAILURE | count=1, best_margin=3.706e+19, worst_margin=3.706e+19] For A_auxiliary_squeeze targeting tet4_pi, asymptotic squeeze failed (margin=3.70579e+19, log_upper=3.70579e+19, log_lower=0); explore parameter regimes where analytic upper-bound decay outpaces Siegel/Liouville integrality lower bounds.
- [A_auxiliary_squeeze | ZERO_ESTIMATE_FAILURE | count=1] For A_auxiliary_squeeze targeting tet4_pi, reject trivial/identically vanishing constructions (A_m == 0); attach an explicit non-vanishing certificate (Wronskian / multiplicity zero estimate or 500-dps interval lower bound > 0) before emitting.
- [B_algebraic_independence | ASYMPTOTIC_SQUEEZE_FAILURE | count=2, best_margin=1, worst_margin=1] For B_algebraic_independence targeting tet4_pi, hypothesis rank/transcendence-degree deficit remains non-negative (margin=1); pivot from rank-deficient 4/6-exponentials templates toward restricted 5-tuple Tower-Schanuel, single-step lift from AlgebraicIndependent {pi, tet2, tet3}, or unconditional Lindemann-Weierstrass consequences (Irrational tet3_pi, Transcendental(tet3_pi*ln pi)).
- [B_algebraic_independence | MISSING_PI_IDENTITY | count=1, best_margin=0, worst_margin=0] For B_algebraic_independence targeting tet4_pi, require an explicit defining analytic identity of pi (uses_pi_identity=True, non-empty residual_expr_sympy such as 'exp(I*x) + 1' vanishing at x=pi, step_depends_on_euler_period=True) and forbid transcendence-only arguments that ignore exp(i*pi) = -1.
- [C_sublinear_fractional | ASYMPTOTIC_SQUEEZE_FAILURE | count=4, best_margin=1.534e+18, worst_margin=1.534e+18] For C_sublinear_fractional targeting tet4_pi, sublinear continued-fraction / fractional resolution barrier persists (margin=1.53413e+18 vs tet3*ln(pi) ~ 1.534e18); pair convergents of tet3_pi with conditional linear-forms-in-logarithms exclusion bridges |q*ln(N) - p*ln(pi)| or unconditional height/digit enclosures.

### 5.3 Detailed Obstruction Log

| Entry ID | Candidate | Rung | Track | Category | Margin | Asymptotic / Decoy Detail |
|---|---|---:|---|---|---:|---|
| `obs_trackA_hermite_pade_tower_tet4_pi_g00_fd6bc81049_4b391e38` | `trackA_hermite_pade_tower_tet4_pi_g00_fd6bc81049` | 4 | `A_auxiliary_squeeze` | `ZERO_ESTIMATE_FAILURE` | — | verdict=REJECTED_ZERO_ESTIMATE \| target=tet4_pi \| fitness(margin=None(+inf), log_upper=9.191e+19, log_lower=0, vanished=True, inf_penalty=True) \| interval_failures(1/4@500dps... |
| `obs_trackA_hermite_pade_tower_tet4_pi_g02_1e18583543_72765f79` | `trackA_hermite_pade_tower_tet4_pi_g02_1e18583543` | 4 | `A_auxiliary_squeeze` | `ASYMPTOTIC_SQUEEZE_FAILURE` | 3.70579e+19 | title=Hermite-Siegel auxiliary tower profile for tet4_pi (L=2, M=5, R=2.3) \| target=tet4_pi \| margin=3.70579e+19 \| log_upper=3.70579e+19 \| log_lower=0 \| vanished=False \| i... |
| `obs_trackB_four_exponentials_alg_tet3_g00_e95b058e4f_86a9451c` | `trackB_four_exponentials_alg_tet3_g00_e95b058e4f` | 4 | `B_algebraic_independence` | `ASYMPTOTIC_SQUEEZE_FAILURE` | 1 | title=Four-Exponentials / Waldschmidt Subgroup Probe for degree-2 algebraic tet3 \| target=tet4_pi \| margin=1 \| log_upper=3 \| log_lower=2 \| vanished=False \| inf_penalty=False |
| `obs_trackB_roy_strong_six_exp_matrix_g00_3fe1f01365_0d34ae00` | `trackB_roy_strong_six_exp_matrix_g00_3fe1f01365` | 4 | `B_algebraic_independence` | `ASYMPTOTIC_SQUEEZE_FAILURE` | 1 | title=Roy's Strong Six-Exponentials Matrix Probe (dim=3, deg=2) \| target=tet4_pi \| margin=1 \| log_upper=4 \| log_lower=3 \| vanished=False \| inf_penalty=False |
| `obs_trackB_transcendence_only_tet4_probe_g00_7752b45b13_a71adaf9` | `trackB_transcendence_only_tet4_probe_g00_7752b45b13` | 4 | `B_algebraic_independence` | `MISSING_PI_IDENTITY` | 0 | verdict=REJECTED_MISSING_PI_IDENTITY \| target=tet4_pi \| fitness(margin=0, log_upper=4, log_lower=4, vanished=False, inf_penalty=False) \| survived_decoys=[T_power_T_eq_2[T_pow... |
| `obs_trackC_continued_fraction_convergent_bound_tet4_pi_g00_9d7fbf5236_efe56236` | `trackC_continued_fraction_convergent_bound_tet4_pi_g00_9d7fbf5236` | 4 | `C_sublinear_fractional` | `ASYMPTOTIC_SQUEEZE_FAILURE` | 1.53413e+18 | title=Modular-logarithmic continued-fraction linear-form bound for tet4_pi (cf_depth=10) \| target=tet4_pi \| margin=1.53413e+18 \| log_upper=1.53413e+18 \| log_lower=0 \| vanis... |
| `obs_trackC_hypergeometric_modular_log_tet4_pi_g00_f76270f7ea_2ad3dad1` | `trackC_hypergeometric_modular_log_tet4_pi_g00_f76270f7ea` | 4 | `C_sublinear_fractional` | `ASYMPTOTIC_SQUEEZE_FAILURE` | 1.53413e+18 | title=Modular-logarithmic continued-fraction linear-form bound for tet4_pi (cf_depth=14) \| target=tet4_pi \| margin=1.53413e+18 \| log_upper=1.53413e+18 \| log_lower=0 \| vanis... |
| `obs_trackC_continued_fraction_convergent_bound_tet4_pi_g00_b03dc9944f_bceb4aeb` | `trackC_continued_fraction_convergent_bound_tet4_pi_g00_b03dc9944f` | 4 | `C_sublinear_fractional` | `ASYMPTOTIC_SQUEEZE_FAILURE` | 1.53413e+18 | title=Modular-logarithmic continued-fraction linear-form bound for tet4_pi (cf_depth=14) \| target=tet4_pi \| margin=1.53413e+18 \| log_upper=1.53413e+18 \| log_lower=0 \| vanis... |
| `obs_trackC_hypergeometric_modular_log_tet4_pi_g03_b261452f78_40cd880b` | `trackC_hypergeometric_modular_log_tet4_pi_g03_b261452f78` | 4 | `C_sublinear_fractional` | `ASYMPTOTIC_SQUEEZE_FAILURE` | 1.53413e+18 | title=Modular-logarithmic continued-fraction linear-form bound for tet4_pi (cf_depth=18) \| target=tet4_pi \| margin=1.53413e+18 \| log_upper=1.53413e+18 \| log_lower=0 \| vanis... |

## 6. Mandatory Acceptance Gates

```bash
pytest witness_search/ redteam_filter/ curriculum_memory/ contracts/ -v
python -m redteam_filter.self_test
(cd formal_lean && lake build)
! grep -rnE "\b(sorry|axiom|admit)\b" formal_lean/PiTower/Verified/
```
