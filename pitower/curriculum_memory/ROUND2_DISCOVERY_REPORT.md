# PiTower Round 2 Discovery Report: Complete Rung 1–8 Frontier Map for ${}^4\pi = \pi^{\pi^{\pi^\pi}} \notin \mathbb{Z}$

_Generated at: `2026-11-28T15:19:02.819804+00:00`_

## 1. Executive Summary & Rung 1–8 Frontier Map

| Metric | Value |
|---|---:|
| Machine-Verified Lean 4 Theorems (Rungs 2–8 Total) | 147 |
| Unconditional Lean 4 Theorems | 116 |
| Conditional Lean 4 Theorems (Explicit `Prop` Hypotheses) | 31 |
| Round 1 Lean 4 Theorems (Rungs 2–4) | 58 |
| Round 2 New Lean 4 Theorems (Rungs 5–8) | 89 |
| `PiTower/Verified/` Zero-Forbidden-Token Audit (`sorry`/`axiom`/`admit`/`unsafe`/`native_decide`/`implemented_by`) | PASS (13 files) |
| Total Candidate Witnesses & Reductions Emitted | 40 |
| Synthesized Executable AST Proof-Kernel Candidates | 18 |
| Explicit Branch-Pinned Candidates (`3 < x < 4`) | 17 |
| Redteam Verdicts Audited | 40 |
| Candidates Passed Redteam (`REDTEAM_PASSED`) | 37 |
| Rejected Missing $\pi$-Identity (`REJECTED_MISSING_PI_IDENTITY`) | 1 |
| Rejected Ambiguous $(2k+1)\pi$ Branch (`REJECTED_AMBIGUOUS_PERIOD_BRANCH`) | 1 |
| Rejected Sandbox Timeout (`REJECTED_SANDBOX_TIMEOUT`) | 0 |
| High-Precision Diophantine & PSLQ Reports Indexed | 4 |
| Mathematical Obstructions Cataloged (Append-Only JSONL) | 14 |
| Active Synthesized Negative-Constraint Groups | 9 |

### 1.1 Rung 1–8 Curriculum Frontier Map

| Rung | Track / Domain | Core Mathematical Frontier Deliverable | Verified Lean Theorems | Obstructions Logged |
|---:|---|---|---:|---:|
| 1 | Calibration (`mpmath.iv`) | $36 < {}^2\pi < 37$ and $1340164183006357435 < {}^3\pi < 1340164183006357436$ at 500 dps | 0 | 0 |
| 2 | Unconditional Consecutive Exclusion | $\forall n,\; \neg({}^n\pi \in \mathbb{Z} \wedge {}^{n+1}\pi \in \mathbb{Z})$ & `Transcendental ℚ Real.pi` | 23 | 0 |
| 3 | Full Schanuel Reduction | `SchanuelConjecture` $\Rightarrow$ `Transcendental ℚ (tetration Real.pi 4)` $\Rightarrow {}^4\pi \notin \mathbb{Z}$ | 12 | 0 |
| 4 | Bounded Open Discovery (Round 1) | `TowerSchanuelUpTo4`, single-step `SchanuelAtPiTower 4`, $3^{3^{27}} < N$, `Irrational ({}^3\pi)` | 23 | 9 |
| 5 | Track I: Unconditional Lean 4 Closure (Gold Milestone) | Kernel-checked Taylor/Machin bounds (`tet2_pi_not_int`, `tet3_pi_not_int`, `tet4_pi_decimal_digit_bounds`), General Hermite–Lindemann & Full Unconditional Gelfond–Schneider (`gelfond_schneider_complex`, `exists_transcendental_tet2_eq_two`, `transcendental_exp_pi`) | 36 | 0 |
| 6 | Track II: Minimal Hypothesis Lattice & Obstruction Theory | `LinearIndependent` downgrade, $(\pi, {}^5\pi)$ collapse, 2/3-tuple Schanuel, ultra-close super-root & $(2k+1)\pi$ meta-theorems, Dim-5 sharpness & Matrix Vacuum | 38 | 0 |
| 7 | Tracks III & IV: MAP-Elites AST Synthesis & Deep Diophantine Lab | Executable SymPy/mpmath proof-kernel synthesis (`x`-parameterized + branch-pinned) & 25k–50k-digit CF / 2,000-dps PSLQ certificates | 0 | 4 |
| 8 | Track V: Moonshot Beyond $e^{i\pi}=-1$ | Nesterenko modular algebra $\mathbb{Q}(\pi, e^\pi, \Gamma(1/4))$ (`transcendental_modular_nome_q`, `nesterenko_modular_lift_implies_not_int_tet4`) & proved `nesterenko_modular_decoupling_obstruction` ($\mathrm{trdeg} \le 3 < 4$) | 15 | 1 |

## 2. Machine-Verified Lean 4 Theorems (Rungs 2–8)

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
| 5 | `formal_lean/PiTower/Verified/GelfondSchneider.lean` | `exists_transcendental_tet2_eq_two` | Unconditional | _None_ |
| 5 | `formal_lean/PiTower/Verified/GelfondSchneider.lean` | `gelfond_schneider_complex` | Unconditional | _None_ |
| 5 | `formal_lean/PiTower/Verified/GelfondSchneider.lean` | `gelfond_schneider_real` | Unconditional | _None_ |
| 5 | `formal_lean/PiTower/Verified/GelfondSchneider.lean` | `transcendental_exp_pi` | Unconditional | _None_ |
| 5 | `formal_lean/PiTower/Verified/GelfondSchneider.lean` | `transcendental_two_rpow_sqrt_two` | Unconditional | _None_ |
| 5 | `formal_lean/PiTower/Verified/HermiteLindemann.lean` | `isAlgebraic_int_of_isAlgebraic_rat` | Unconditional | _None_ |
| 5 | `formal_lean/PiTower/Verified/HermiteLindemann.lean` | `transcendental_exp_of_isAlgebraic_ne_zero` | Unconditional | _None_ |
| 5 | `formal_lean/PiTower/Verified/HermiteLindemann.lean` | `transcendental_exp_one` | Unconditional | _None_ |
| 5 | `formal_lean/PiTower/Verified/HermiteLindemann.lean` | `transcendental_log_of_isAlgebraic_pos_ne_one` | Unconditional | _None_ |
| 5 | `formal_lean/PiTower/Verified/HermiteLindemann.lean` | `transcendental_pi_of_hermite_lindemann` | Unconditional | _None_ |
| 5 | `formal_lean/PiTower/Verified/HermiteLindemann.lean` | `transcendental_real_exp_of_isAlgebraic_ne_zero` | Unconditional | _None_ |
| 5 | `formal_lean/PiTower/Verified/IntervalBounds.lean` | `arctan_le_sum_range_odd` | Unconditional | _None_ |
| 5 | `formal_lean/PiTower/Verified/IntervalBounds.lean` | `exp_add_mul_bounds` | Unconditional | _None_ |
| 5 | `formal_lean/PiTower/Verified/IntervalBounds.lean` | `exp_sq_step` | Unconditional | _None_ |
| 5 | `formal_lean/PiTower/Verified/IntervalBounds.lean` | `exp_taylor_bounds` | Unconditional | _None_ |
| 5 | `formal_lean/PiTower/Verified/IntervalBounds.lean` | `hasDerivAt_arctan_sub_sum_range` | Unconditional | _None_ |
| 5 | `formal_lean/PiTower/Verified/IntervalBounds.lean` | `log_five_div_four_bounds` | Unconditional | _None_ |
| 5 | `formal_lean/PiTower/Verified/IntervalBounds.lean` | `log_four_div_three_bounds` | Unconditional | _None_ |
| 5 | `formal_lean/PiTower/Verified/IntervalBounds.lean` | `log_nine_div_eight_bounds` | Unconditional | _None_ |
| 5 | `formal_lean/PiTower/Verified/IntervalBounds.lean` | `log_one_add_div_one_sub_bounds` | Unconditional | _None_ |
| 5 | `formal_lean/PiTower/Verified/IntervalBounds.lean` | `log_pi_bounds_d27` | Unconditional | _None_ |
| 5 | `formal_lean/PiTower/Verified/IntervalBounds.lean` | `log_ratio_bounds` | Unconditional | _None_ |
| 5 | `formal_lean/PiTower/Verified/IntervalBounds.lean` | `log_ten_bounds_d27` | Unconditional | _None_ |
| 5 | `formal_lean/PiTower/Verified/IntervalBounds.lean` | `pi_bounds_d28` | Unconditional | _None_ |
| 5 | `formal_lean/PiTower/Verified/IntervalBounds.lean` | `pi_eq_machin` | Unconditional | _None_ |
| 5 | `formal_lean/PiTower/Verified/IntervalBounds.lean` | `sum_range_even_le_arctan` | Unconditional | _None_ |
| 5 | `formal_lean/PiTower/Verified/Tet2Tet3NonInt.lean` | `not_exists_int_of_strict_bracket` | Unconditional | _None_ |
| 5 | `formal_lean/PiTower/Verified/Tet2Tet3NonInt.lean` | `tet2_pi_bounds` | Unconditional | _None_ |
| 5 | `formal_lean/PiTower/Verified/Tet2Tet3NonInt.lean` | `tet2_pi_bounds_d25` | Unconditional | _None_ |
| 5 | `formal_lean/PiTower/Verified/Tet2Tet3NonInt.lean` | `tet2_pi_not_int` | Unconditional | _None_ |
| 5 | `formal_lean/PiTower/Verified/Tet2Tet3NonInt.lean` | `tet3_pi_bounds` | Unconditional | _None_ |
| 5 | `formal_lean/PiTower/Verified/Tet2Tet3NonInt.lean` | `tet3_pi_bounds_d6` | Unconditional | _None_ |
| 5 | `formal_lean/PiTower/Verified/Tet2Tet3NonInt.lean` | `tet3_pi_not_int` | Unconditional | _None_ |
| 5 | `formal_lean/PiTower/Verified/Tet2Tet3NonInt.lean` | `tet4_pi_decimal_digit_bounds` | Unconditional | _None_ |
| 5 | `formal_lean/PiTower/Verified/Tet2Tet3NonInt.lean` | `tet4_pi_exact_digit_bounds` | Unconditional | _None_ |
| 5 | `formal_lean/PiTower/Verified/Tet2Tet3NonInt.lean` | `tet4_pi_log10_bounds` | Unconditional | _None_ |
| 6 | `formal_lean/PiTower/Verified/MinimalHypotheses.lean` | `algIndep_real_of_ofReal` | Unconditional | _None_ |
| 6 | `formal_lean/PiTower/Verified/MinimalHypotheses.lean` | `algIndep_tet3_implies_linIndep_one_pi_tet2_tet3` | Conditional | `hind : AlgebraicIndependent ℚ ![Real.pi, tetration Real.pi 2, tetration Real.pi 3]` |
| 6 | `formal_lean/PiTower/Verified/MinimalHypotheses.lean` | `linIndep_tet3_and_step5_implies_algIndep_piTowerFamily_four` | Conditional | `hlin : LinearIndependent ℚ ![1, Real.pi, tetration Real.pi 2, tetration Real.pi 3]`, `hS4 : SchanuelAtPiTower 4` |
| 6 | `formal_lean/PiTower/Verified/MinimalHypotheses.lean` | `linIndep_tet3_and_step5_implies_not_int_tet4` | Conditional | `hlin : LinearIndependent ℚ ![1, Real.pi, tetration Real.pi 2, tetration Real.pi 3]`, `hS4 : SchanuelAtPiTower 4` |
| 6 | `formal_lean/PiTower/Verified/MinimalHypotheses.lean` | `linIndep_tet3_and_step5_implies_transcendental_tet4` | Conditional | `hlin : LinearIndependent ℚ ![1, Real.pi, tetration Real.pi 2, tetration Real.pi 3]`, `hS4 : SchanuelAtPiTower 4` |
| 6 | `formal_lean/PiTower/Verified/MinimalHypotheses.lean` | `linIndep_three_tuple_of_tet4_int` | Unconditional | _None_ |
| 6 | `formal_lean/PiTower/Verified/MinimalHypotheses.lean` | `linIndep_two_tuple_of_int_ge_two` | Unconditional | _None_ |
| 6 | `formal_lean/PiTower/Verified/MinimalHypotheses.lean` | `linearIndependent_piTowerExponents_four_of_linIndep_tet3` | Conditional | `hlin : LinearIndependent ℚ ![1, Real.pi, tetration Real.pi 2, tetration Real.pi 3]` |
| 6 | `formal_lean/PiTower/Verified/MinimalHypotheses.lean` | `linear_form_logs_excludes_tet4_pow` | Unconditional | _None_ |
| 6 | `formal_lean/PiTower/Verified/MinimalHypotheses.lean` | `schanuel2_and_tet4_int_implies_algIndep_pi_tet3_mul_log_pi` | Conditional | `hS2 : SchanuelAt (piLogIntTwoTuple N)` |
| 6 | `formal_lean/PiTower/Verified/MinimalHypotheses.lean` | `schanuel3_and_tet4_int_implies_algIndep_pi_log_pi_tet3` | Conditional | `hS3 : SchanuelAt piTet4ThreeTuple` |
| 6 | `formal_lean/PiTower/Verified/MinimalHypotheses.lean` | `schanuel_implies_schanuelAt` | Conditional | `SchanuelConjecture` |
| 6 | `formal_lean/PiTower/Verified/MinimalHypotheses.lean` | `tet4_int_implies_exp_two_pi_I_mul_eq_one` | Unconditional | _None_ |
| 6 | `formal_lean/PiTower/Verified/MinimalHypotheses.lean` | `tet4_int_implies_sin_pi_mul_eq_zero` | Unconditional | _None_ |
| 6 | `formal_lean/PiTower/Verified/MinimalHypotheses.lean` | `tet4_not_int_of_algIndep_pi_tet5` | Conditional | `hind : AlgebraicIndependent ℚ ![Real.pi, tetration Real.pi 5]` |
| 6 | `formal_lean/PiTower/Verified/MinimalHypotheses.lean` | `tet4_not_int_of_tet5_not_mem_adjoin_pi` | Conditional | `hnot : ¬ (tetration Real.pi 5 ∈ Algebra.adjoin ℚ ({Real.pi} : Set ℝ))` |
| 6 | `formal_lean/PiTower/Verified/MinimalHypotheses.lean` | `tet4_not_rat_of_algIndep_pi_tet5` | Conditional | `hind : AlgebraicIndependent ℚ ![Real.pi, tetration Real.pi 5]` |
| 6 | `formal_lean/PiTower/Verified/MinimalHypotheses.lean` | `tet4_pi_eq_pow_iff_div_log` | Unconditional | _None_ |
| 6 | `formal_lean/PiTower/Verified/MinimalHypotheses.lean` | `transcendental_real_of_ofReal` | Unconditional | _None_ |
| 6 | `formal_lean/PiTower/Verified/ObstructionTheory.lean` | `euler_eq_zero_and_branch_pin_eq_pi` | Unconditional | _None_ |
| 6 | `formal_lean/PiTower/Verified/ObstructionTheory.lean` | `exists_fourth_super_root_decoy_within_inv_floor` | Unconditional | _None_ |
| 6 | `formal_lean/PiTower/Verified/ObstructionTheory.lean` | `exists_ultra_close_fourth_super_root_decoy` | Unconditional | _None_ |
| 6 | `formal_lean/PiTower/Verified/ObstructionTheory.lean` | `exp_matrix_vacuum_of_entry_eq_exp_log_pi` | Unconditional | _None_ |
| 6 | `formal_lean/PiTower/Verified/ObstructionTheory.lean` | `fourExponentials_implies_sixExponentials` | Conditional | `h4 : FourExponentialsConjecture` |
| 6 | `formal_lean/PiTower/Verified/ObstructionTheory.lean` | `four_exponentials_vacuum_of_exp_log_pi` | Unconditional | _None_ |
| 6 | `formal_lean/PiTower/Verified/ObstructionTheory.lean` | `odd_multiple_period_decoy` | Unconditional | _None_ |
| 6 | `formal_lean/PiTower/Verified/ObstructionTheory.lean` | `odd_multiple_pi_euler_eq_zero` | Unconditional | _None_ |
| 6 | `formal_lean/PiTower/Verified/ObstructionTheory.lean` | `odd_multiple_pi_tet4_gt` | Unconditional | _None_ |
| 6 | `formal_lean/PiTower/Verified/ObstructionTheory.lean` | `schanuelField_four_le_of_tet4_int` | Unconditional | _None_ |
| 6 | `formal_lean/PiTower/Verified/ObstructionTheory.lean` | `schanuel_dim5_rank_gap_of_tet4_int` | Unconditional | _None_ |
| 6 | `formal_lean/PiTower/Verified/ObstructionTheory.lean` | `six_exponentials_vacuum_of_exp_log_pi` | Unconditional | _None_ |
| 6 | `formal_lean/PiTower/Verified/ObstructionTheory.lean` | `tetration_mono_base` | Unconditional | _None_ |
| 6 | `formal_lean/PiTower/Verified/ObstructionTheory.lean` | `tetration_strictMono_base` | Unconditional | _None_ |
| 6 | `formal_lean/PiTower/Verified/ObstructionTheory.lean` | `transcendental_exp_log_pi_C` | Unconditional | _None_ |
| 6 | `formal_lean/PiTower/Verified/ObstructionTheory.lean` | `transcendental_pi_C` | Unconditional | _None_ |
| 6 | `formal_lean/PiTower/Verified/ObstructionTheory.lean` | `trdeg_adjoin_range_le` | Unconditional | _None_ |
| 6 | `formal_lean/PiTower/Verified/ObstructionTheory.lean` | `trdeg_schanuelField_eq_of_schanuelAt` | Conditional | `hSk : SchanuelAtPiTower k`, `hlin : LinearIndependent ℚ (piTowerExponents k)` |
| 6 | `formal_lean/PiTower/Verified/ObstructionTheory.lean` | `trdeg_schanuelField_le` | Unconditional | _None_ |
| 8 | `formal_lean/PiTower/Verified/NesterenkoModular.lean` | `modular_nome_mem_nesterenkoField` | Unconditional | _None_ |
| 8 | `formal_lean/PiTower/Verified/NesterenkoModular.lean` | `nesterenko_field_unchanged_of_tet4_int` | Unconditional | _None_ |
| 8 | `formal_lean/PiTower/Verified/NesterenkoModular.lean` | `nesterenko_field_unchanged_of_tet4_rat` | Unconditional | _None_ |
| 8 | `formal_lean/PiTower/Verified/NesterenkoModular.lean` | `nesterenko_modular_decoupling_obstruction` | Unconditional | _None_ |
| 8 | `formal_lean/PiTower/Verified/NesterenkoModular.lean` | `nesterenko_modular_lift_implies_nesterenko` | Conditional | `h : NesterenkoModularTowerLift` |
| 8 | `formal_lean/PiTower/Verified/NesterenkoModular.lean` | `nesterenko_modular_lift_implies_not_int_tet4` | Conditional | `h : NesterenkoModularTowerLift` |
| 8 | `formal_lean/PiTower/Verified/NesterenkoModular.lean` | `nesterenko_modular_lift_implies_relative_transcendental` | Conditional | `h : NesterenkoModularTowerLift` |
| 8 | `formal_lean/PiTower/Verified/NesterenkoModular.lean` | `nesterenko_modular_lift_implies_transcendental_tet4` | Conditional | `h : NesterenkoModularTowerLift` |
| 8 | `formal_lean/PiTower/Verified/NesterenkoModular.lean` | `relative_transcendental_nesterenko_implies_not_int_tet4` | Conditional | `h : Transcendental (IntermediateField.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)} : Set ℝ)) (tetration Real.pi 4)` |
| 8 | `formal_lean/PiTower/Verified/NesterenkoModular.lean` | `relative_transcendental_nesterenko_implies_transcendental_tet4` | Conditional | `h : Transcendental (IntermediateField.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)} : Set ℝ)) (tetration Real.pi 4)` |
| 8 | `formal_lean/PiTower/Verified/NesterenkoModular.lean` | `transcendental_exp_two_pi` | Unconditional | _None_ |
| 8 | `formal_lean/PiTower/Verified/NesterenkoModular.lean` | `transcendental_modular_nome_q` | Unconditional | _None_ |
| 8 | `formal_lean/PiTower/Verified/NesterenkoModular.lean` | `trdeg_adjoin_range_real_le` | Unconditional | _None_ |
| 8 | `formal_lean/PiTower/Verified/NesterenkoModular.lean` | `trdeg_nesterenkoField_eq_three_of_nesterenko` | Conditional | `hN : NesterenkoTheoremProp` |
| 8 | `formal_lean/PiTower/Verified/NesterenkoModular.lean` | `trdeg_nesterenkoField_le_three` | Unconditional | _None_ |

### 2.1 Track I (Rung 5): Unconditional Interval & Transcendence Closure

- **`exists_transcendental_tet2_eq_two`** (`formal_lean/PiTower/Verified/GelfondSchneider.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem exists_transcendental_tet2_eq_two : ∃ T : ℝ, 1 < T ∧ Transcendental ℚ T ∧ tetration T 2 = 2
  ```
- **`gelfond_schneider_complex`** (`formal_lean/PiTower/Verified/GelfondSchneider.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem gelfond_schneider_complex {α β lam : ℂ} (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β) (hβ_irr : ¬ ∃ q : ℚ, β = (q : ℂ)) (hlam : lam ≠ 0) (hexp : Complex.exp lam = α) : Transcendental ℚ (Complex.exp (β * lam))
  ```
- **`gelfond_schneider_real`** (`formal_lean/PiTower/Verified/GelfondSchneider.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem gelfond_schneider_real : GelfondSchneiderProp
  ```
- **`transcendental_exp_pi`** (`formal_lean/PiTower/Verified/GelfondSchneider.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem transcendental_exp_pi : Transcendental ℚ (Real.exp Real.pi)
  ```
- **`transcendental_two_rpow_sqrt_two`** (`formal_lean/PiTower/Verified/GelfondSchneider.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem transcendental_two_rpow_sqrt_two : Transcendental ℚ ((2 : ℝ) ^ Real.sqrt 2)
  ```
- **`isAlgebraic_int_of_isAlgebraic_rat`** (`formal_lean/PiTower/Verified/HermiteLindemann.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem isAlgebraic_int_of_isAlgebraic_rat {z : ℂ} (hz : IsAlgebraic ℚ z) : IsAlgebraic ℤ z
  ```
- **`transcendental_exp_of_isAlgebraic_ne_zero`** (`formal_lean/PiTower/Verified/HermiteLindemann.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem transcendental_exp_of_isAlgebraic_ne_zero {α : ℂ} (hα : IsAlgebraic ℚ α) (hne : α ≠ 0) : Transcendental ℚ (Complex.exp α)
  ```
- **`transcendental_exp_one`** (`formal_lean/PiTower/Verified/HermiteLindemann.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem transcendental_exp_one : Transcendental ℚ (Real.exp 1)
  ```
- **`transcendental_log_of_isAlgebraic_pos_ne_one`** (`formal_lean/PiTower/Verified/HermiteLindemann.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem transcendental_log_of_isAlgebraic_pos_ne_one {x : ℝ} (hx_pos : 0 < x) (hx_ne1 : x ≠ 1) (hx_alg : IsAlgebraic ℚ x) : Transcendental ℚ (Real.log x)
  ```
- **`transcendental_pi_of_hermite_lindemann`** (`formal_lean/PiTower/Verified/HermiteLindemann.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem transcendental_pi_of_hermite_lindemann : Transcendental ℚ Real.pi
  ```
- **`transcendental_real_exp_of_isAlgebraic_ne_zero`** (`formal_lean/PiTower/Verified/HermiteLindemann.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem transcendental_real_exp_of_isAlgebraic_ne_zero {x : ℝ} (hx : IsAlgebraic ℚ x) (hne : x ≠ 0) : Transcendental ℚ (Real.exp x)
  ```
- **`arctan_le_sum_range_odd`** (`formal_lean/PiTower/Verified/IntervalBounds.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem arctan_le_sum_range_odd {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : Real.arctan x ≤ ∑ i ∈ range (2 * k + 1), (-1 : ℝ) ^ i * x ^ (2 * i + 1) / (2 * i + 1)
  ```
- **`exp_add_mul_bounds`** (`formal_lean/PiTower/Verified/IntervalBounds.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem exp_add_mul_bounds {a b lo1 hi1 lo2 hi2 lo hi : ℝ} (hlo1 : 0 ≤ lo1) (hlo2 : 0 ≤ lo2) (h1 : lo1 ≤ Real.exp a ∧ Real.exp a ≤ hi1) (h2 : lo2 ≤ Real.exp b ∧ Real.exp b ≤ hi2) (hlo : lo ≤ lo1 * lo2) (hhi : hi1 * hi2 ≤ hi) : lo ≤ Real.exp (a + b) ∧ Real.exp (a + b) ≤ hi
  ```
- **`exp_sq_step`** (`formal_lean/PiTower/Verified/IntervalBounds.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem exp_sq_step {x lo hi lo' hi' : ℝ} (hlo : 0 ≤ lo) (h : lo ≤ Real.exp x ∧ Real.exp x ≤ hi) (hlo' : lo' ≤ lo * lo) (hhi' : hi * hi ≤ hi') : lo' ≤ Real.exp (2 * x) ∧ Real.exp (2 * x) ≤ hi'
  ```
- **`exp_taylor_bounds`** (`formal_lean/PiTower/Verified/IntervalBounds.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem exp_taylor_bounds {x : ℝ} (hx : |x| ≤ 1) {n : ℕ} (hn : 0 < n) : (∑ m ∈ range n, x ^ m / m.factorial) - |x| ^ n * (n.succ / (n.factorial * n)) ≤ Real.exp x ∧ Real.exp x ≤ (∑ m ∈ range n, x ^ m / m.factorial) + |x| ^ n * (n.succ / (n.factorial * n))
  ```
- **`hasDerivAt_arctan_sub_sum_range`** (`formal_lean/PiTower/Verified/IntervalBounds.lean`) — Hypotheses: None (unconditional)
  ```lean
  lemma hasDerivAt_arctan_sub_sum_range (n : ℕ) (y : ℝ) : HasDerivAt (fun x : ℝ => Real.arctan x - ∑ i ∈ range n, (-1 : ℝ) ^ i * x ^ (2 * i + 1) / (2 * i + 1)) ((-y ^ 2) ^ n / (1 + y ^ 2)) y
  ```
- **`log_five_div_four_bounds`** (`formal_lean/PiTower/Verified/IntervalBounds.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem log_five_div_four_bounds : (22314355131420975576629509030 / 10 ^ 29 : ℝ) ≤ Real.log (5 / 4) ∧ Real.log (5 / 4) ≤ (22314355131420975576629509031 / 10 ^ 29 : ℝ)
  ```
- **`log_four_div_three_bounds`** (`formal_lean/PiTower/Verified/IntervalBounds.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem log_four_div_three_bounds : (28768207245178092743921900599 / 10 ^ 29 : ℝ) ≤ Real.log (4 / 3) ∧ Real.log (4 / 3) ≤ (28768207245178092743921900600 / 10 ^ 29 : ℝ)
  ```
- **`log_nine_div_eight_bounds`** (`formal_lean/PiTower/Verified/IntervalBounds.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem log_nine_div_eight_bounds : (11778303565638345453879410947 / 10 ^ 29 : ℝ) ≤ Real.log (9 / 8) ∧ Real.log (9 / 8) ≤ (11778303565638345453879410948 / 10 ^ 29 : ℝ)
  ```
- **`log_one_add_div_one_sub_bounds`** (`formal_lean/PiTower/Verified/IntervalBounds.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem log_one_add_div_one_sub_bounds {u : ℝ} (h₀ : 0 ≤ u) (h₁ : u < 1) (n : ℕ) : 2 * (∑ i ∈ range n, u ^ (2 * i + 1) / (2 * i + 1)) ≤ Real.log ((1 + u) / (1 - u)) ∧ Real.log ((1 + u) / (1 - u)) ≤ 2 * ((∑ i ∈ range n, u ^ (2 * i + 1) / (2 * i + 1)) + u ^ (2 * n + 1) / (1 - u ^ 2))
  ```
- **`log_pi_bounds_d27`** (`formal_lean/PiTower/Verified/IntervalBounds.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem log_pi_bounds_d27 : (1144729885849400174143427351 / 10 ^ 27 : ℝ) < Real.log Real.pi ∧ Real.log Real.pi < (1144729885849400174143427352 / 10 ^ 27 : ℝ)
  ```
- **`log_ratio_bounds`** (`formal_lean/PiTower/Verified/IntervalBounds.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem log_ratio_bounds {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) (n : ℕ) : let u := (a - b) / (a + b) 2 * (∑ i ∈ range n, u ^ (2 * i + 1) / (2 * i + 1)) ≤ Real.log (a / b) ∧ Real.log (a / b) ≤ 2 * ((∑ i ∈ range n, u ^ (2 * i + 1) / (2 * i + 1)) + u ^ (2 * n + 1) / (1 - u ^ 2))
  ```
- **`log_ten_bounds_d27`** (`formal_lean/PiTower/Verified/IntervalBounds.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem log_ten_bounds_d27 : (2302585092994045684017991454 / 10 ^ 27 : ℝ) < Real.log 10 ∧ Real.log 10 < (2302585092994045684017991455 / 10 ^ 27 : ℝ)
  ```
- **`pi_bounds_d28`** (`formal_lean/PiTower/Verified/IntervalBounds.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem pi_bounds_d28 : (31415926535897932384626433832 / 10 ^ 28 : ℝ) < Real.pi ∧ Real.pi < (31415926535897932384626433833 / 10 ^ 28 : ℝ)
  ```
- **`pi_eq_machin`** (`formal_lean/PiTower/Verified/IntervalBounds.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem pi_eq_machin : Real.pi = 16 * Real.arctan (1 / 5) - 4 * Real.arctan (1 / 239)
  ```
- **`sum_range_even_le_arctan`** (`formal_lean/PiTower/Verified/IntervalBounds.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem sum_range_even_le_arctan {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : ∑ i ∈ range (2 * k), (-1 : ℝ) ^ i * x ^ (2 * i + 1) / (2 * i + 1) ≤ Real.arctan x
  ```
- **`not_exists_int_of_strict_bracket`** (`formal_lean/PiTower/Verified/Tet2Tet3NonInt.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem not_exists_int_of_strict_bracket {x : ℝ} {k : ℤ} (hlo : (k : ℝ) < x) (hhi : x < ((k + 1 : ℤ) : ℝ)) : ¬ ∃ N : ℤ, x = (N : ℝ)
  ```
- **`tet2_pi_bounds`** (`formal_lean/PiTower/Verified/Tet2Tet3NonInt.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem tet2_pi_bounds : (36 : ℝ) < tetration Real.pi 2 ∧ tetration Real.pi 2 < 37
  ```
- **`tet2_pi_bounds_d25`** (`formal_lean/PiTower/Verified/Tet2Tet3NonInt.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem tet2_pi_bounds_d25 : (364621596072079117709908257 / 10 ^ 25 : ℝ) < tetration Real.pi 2 ∧ tetration Real.pi 2 < (364621596072079117709908265 / 10 ^ 25 : ℝ)
  ```
- **`tet2_pi_not_int`** (`formal_lean/PiTower/Verified/Tet2Tet3NonInt.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem tet2_pi_not_int : ¬ ∃ N : ℤ, tetration Real.pi 2 = (N : ℝ)
  ```
- **`tet3_pi_bounds`** (`formal_lean/PiTower/Verified/Tet2Tet3NonInt.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem tet3_pi_bounds : (1340164183006357435 : ℝ) < tetration Real.pi 3 ∧ tetration Real.pi 3 < (1340164183006357436 : ℝ)
  ```
- **`tet3_pi_bounds_d6`** (`formal_lean/PiTower/Verified/Tet2Tet3NonInt.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem tet3_pi_bounds_d6 : (1340164183006357435297439 / 10 ^ 6 : ℝ) < tetration Real.pi 3 ∧ tetration Real.pi 3 < (1340164183006357435297453 / 10 ^ 6 : ℝ)
  ```
- **`tet3_pi_not_int`** (`formal_lean/PiTower/Verified/Tet2Tet3NonInt.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem tet3_pi_not_int : ¬ ∃ N : ℤ, tetration Real.pi 3 = (N : ℝ)
  ```
- **`tet4_pi_decimal_digit_bounds`** (`formal_lean/PiTower/Verified/Tet2Tet3NonInt.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem tet4_pi_decimal_digit_bounds (N : ℤ) (hN : tetration Real.pi 4 = (N : ℝ)) : (10 : ℤ) ^ 666262452970848503 < N ∧ N < (10 : ℤ) ^ 666262452970848504
  ```
- **`tet4_pi_exact_digit_bounds`** (`formal_lean/PiTower/Verified/Tet2Tet3NonInt.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem tet4_pi_exact_digit_bounds (N : ℤ) (hN : tetration Real.pi 4 = (N : ℝ)) : (1340164183006357435 : ℝ) * Real.log Real.pi < Real.log (N : ℝ) ∧ Real.log (N : ℝ) < (1340164183006357436 : ℝ) * Real.log Real.pi
  ```
- **`tet4_pi_log10_bounds`** (`formal_lean/PiTower/Verified/Tet2Tet3NonInt.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem tet4_pi_log10_bounds (N : ℤ) (hN : tetration Real.pi 4 = (N : ℝ)) : (666262452970848503 : ℝ) * Real.log 10 < Real.log (N : ℝ) ∧ Real.log (N : ℝ) < (666262452970848504 : ℝ) * Real.log 10
  ```

### 2.2 Track II (Rung 6): Minimal Hypothesis Lattice & Formal Obstruction Meta-Theorems

- **`algIndep_real_of_ofReal`** (`formal_lean/PiTower/Verified/MinimalHypotheses.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem algIndep_real_of_ofReal {m : ℕ} {v : Fin m → ℝ} (hind : AlgebraicIndependent ℚ (fun i : Fin m => ((v i : ℝ) : ℂ))) : AlgebraicIndependent ℚ v
  ```
- **`algIndep_tet3_implies_linIndep_one_pi_tet2_tet3`** (`formal_lean/PiTower/Verified/MinimalHypotheses.lean`) — Hypotheses: hind : AlgebraicIndependent ℚ ![Real.pi, tetration Real.pi 2, tetration Real.pi 3]
  ```lean
  theorem algIndep_tet3_implies_linIndep_one_pi_tet2_tet3 (hind : AlgebraicIndependent ℚ ![Real.pi, tetration Real.pi 2, tetration Real.pi 3]) : LinearIndependent ℚ ![1, Real.pi, tetration Real.pi 2, tetration Real.pi 3]
  ```
- **`linIndep_tet3_and_step5_implies_algIndep_piTowerFamily_four`** (`formal_lean/PiTower/Verified/MinimalHypotheses.lean`) — Hypotheses: hlin : LinearIndependent ℚ ![1, Real.pi, tetration Real.pi 2, tetration Real.pi 3], hS4 : SchanuelAtPiTower 4
  ```lean
  theorem linIndep_tet3_and_step5_implies_algIndep_piTowerFamily_four (hlin : LinearIndependent ℚ ![1, Real.pi, tetration Real.pi 2, tetration Real.pi 3]) (hS4 : SchanuelAtPiTower 4) : AlgebraicIndependent ℚ (piTowerFamily 4)
  ```
- **`linIndep_tet3_and_step5_implies_not_int_tet4`** (`formal_lean/PiTower/Verified/MinimalHypotheses.lean`) — Hypotheses: hlin : LinearIndependent ℚ ![1, Real.pi, tetration Real.pi 2, tetration Real.pi 3], hS4 : SchanuelAtPiTower 4
  ```lean
  theorem linIndep_tet3_and_step5_implies_not_int_tet4 (hlin : LinearIndependent ℚ ![1, Real.pi, tetration Real.pi 2, tetration Real.pi 3]) (hS4 : SchanuelAtPiTower 4) : ¬ ∃ N : ℤ, tetration Real.pi 4 = (N : ℝ)
  ```
- **`linIndep_tet3_and_step5_implies_transcendental_tet4`** (`formal_lean/PiTower/Verified/MinimalHypotheses.lean`) — Hypotheses: hlin : LinearIndependent ℚ ![1, Real.pi, tetration Real.pi 2, tetration Real.pi 3], hS4 : SchanuelAtPiTower 4
  ```lean
  theorem linIndep_tet3_and_step5_implies_transcendental_tet4 (hlin : LinearIndependent ℚ ![1, Real.pi, tetration Real.pi 2, tetration Real.pi 3]) (hS4 : SchanuelAtPiTower 4) : Transcendental ℚ (tetration Real.pi 4)
  ```
- **`linIndep_three_tuple_of_tet4_int`** (`formal_lean/PiTower/Verified/MinimalHypotheses.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem linIndep_three_tuple_of_tet4_int {N : ℤ} (hN : tetration Real.pi 4 = (N : ℝ)) : LinearIndependent ℚ piTet4ThreeTuple
  ```
- **`linIndep_two_tuple_of_int_ge_two`** (`formal_lean/PiTower/Verified/MinimalHypotheses.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem linIndep_two_tuple_of_int_ge_two {N : ℤ} (hN : 2 ≤ N) : LinearIndependent ℚ (piLogIntTwoTuple N)
  ```
- **`linearIndependent_piTowerExponents_four_of_linIndep_tet3`** (`formal_lean/PiTower/Verified/MinimalHypotheses.lean`) — Hypotheses: hlin : LinearIndependent ℚ ![1, Real.pi, tetration Real.pi 2, tetration Real.pi 3]
  ```lean
  theorem linearIndependent_piTowerExponents_four_of_linIndep_tet3 (hlin : LinearIndependent ℚ ![1, Real.pi, tetration Real.pi 2, tetration Real.pi 3]) : LinearIndependent ℚ (piTowerExponents 4)
  ```
- **`linear_form_logs_excludes_tet4_pow`** (`formal_lean/PiTower/Verified/MinimalHypotheses.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem linear_form_logs_excludes_tet4_pow {m k : ℕ} {p q : ℤ} {ε : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ k) (happrox : |(q : ℝ) * (tetration Real.pi 3 / (k : ℝ)) - (p : ℝ)| * Real.log Real.pi < ε) (hlower : ε ≤ |(q : ℝ) * Real.log (m : ℝ) - (p : ℝ) * Real.log Real.pi|) : tetration Real.pi 4 ≠ (m : ℝ) ^ k
  ```
- **`schanuel2_and_tet4_int_implies_algIndep_pi_tet3_mul_log_pi`** (`formal_lean/PiTower/Verified/MinimalHypotheses.lean`) — Hypotheses: hS2 : SchanuelAt (piLogIntTwoTuple N)
  ```lean
  theorem schanuel2_and_tet4_int_implies_algIndep_pi_tet3_mul_log_pi {N : ℤ} (hN : tetration Real.pi 4 = (N : ℝ)) (hS2 : SchanuelAt (piLogIntTwoTuple N)) : AlgebraicIndependent ℚ ![Real.pi, tetration Real.pi 3 * Real.log Real.pi]
  ```
- **`schanuel3_and_tet4_int_implies_algIndep_pi_log_pi_tet3`** (`formal_lean/PiTower/Verified/MinimalHypotheses.lean`) — Hypotheses: hS3 : SchanuelAt piTet4ThreeTuple
  ```lean
  theorem schanuel3_and_tet4_int_implies_algIndep_pi_log_pi_tet3 {N : ℤ} (hN : tetration Real.pi 4 = (N : ℝ)) (hS3 : SchanuelAt piTet4ThreeTuple) : AlgebraicIndependent ℚ ![Real.pi, Real.log Real.pi, tetration Real.pi 3]
  ```
- **`schanuel_implies_schanuelAt`** (`formal_lean/PiTower/Verified/MinimalHypotheses.lean`) — Hypotheses: SchanuelConjecture
  ```lean
  theorem schanuel_implies_schanuelAt (hS : SchanuelConjecture) {n : ℕ} (z : Fin n → ℂ) : SchanuelAt z
  ```
- **`tet4_int_implies_exp_two_pi_I_mul_eq_one`** (`formal_lean/PiTower/Verified/MinimalHypotheses.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem tet4_int_implies_exp_two_pi_I_mul_eq_one (h : ∃ N : ℤ, tetration Real.pi 4 = (N : ℝ)) : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((tetration Real.pi 4 : ℝ) : ℂ)) = 1
  ```
- **`tet4_int_implies_sin_pi_mul_eq_zero`** (`formal_lean/PiTower/Verified/MinimalHypotheses.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem tet4_int_implies_sin_pi_mul_eq_zero (h : ∃ N : ℤ, tetration Real.pi 4 = (N : ℝ)) : Real.sin (Real.pi * tetration Real.pi 4) = 0
  ```
- **`tet4_not_int_of_algIndep_pi_tet5`** (`formal_lean/PiTower/Verified/MinimalHypotheses.lean`) — Hypotheses: hind : AlgebraicIndependent ℚ ![Real.pi, tetration Real.pi 5]
  ```lean
  theorem tet4_not_int_of_algIndep_pi_tet5 (hind : AlgebraicIndependent ℚ ![Real.pi, tetration Real.pi 5]) : ¬ ∃ N : ℤ, tetration Real.pi 4 = (N : ℝ)
  ```
- **`tet4_not_int_of_tet5_not_mem_adjoin_pi`** (`formal_lean/PiTower/Verified/MinimalHypotheses.lean`) — Hypotheses: hnot : ¬ (tetration Real.pi 5 ∈ Algebra.adjoin ℚ ({Real.pi} : Set ℝ))
  ```lean
  theorem tet4_not_int_of_tet5_not_mem_adjoin_pi (hnot : ¬ (tetration Real.pi 5 ∈ Algebra.adjoin ℚ ({Real.pi} : Set ℝ))) : ¬ ∃ N : ℤ, tetration Real.pi 4 = (N : ℝ)
  ```
- **`tet4_not_rat_of_algIndep_pi_tet5`** (`formal_lean/PiTower/Verified/MinimalHypotheses.lean`) — Hypotheses: hind : AlgebraicIndependent ℚ ![Real.pi, tetration Real.pi 5]
  ```lean
  theorem tet4_not_rat_of_algIndep_pi_tet5 (hind : AlgebraicIndependent ℚ ![Real.pi, tetration Real.pi 5]) : ¬ ∃ q : ℚ, tetration Real.pi 4 = (q : ℝ)
  ```
- **`tet4_pi_eq_pow_iff_div_log`** (`formal_lean/PiTower/Verified/MinimalHypotheses.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem tet4_pi_eq_pow_iff_div_log {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) : tetration Real.pi 4 = (m : ℝ) ^ k ↔ (tetration Real.pi 3 / (k : ℝ)) * Real.log Real.pi = Real.log (m : ℝ)
  ```
- **`transcendental_real_of_ofReal`** (`formal_lean/PiTower/Verified/MinimalHypotheses.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem transcendental_real_of_ofReal {x : ℝ} (htrans : Transcendental ℚ ((x : ℝ) : ℂ)) : Transcendental ℚ x
  ```
- **`euler_eq_zero_and_branch_pin_eq_pi`** (`formal_lean/PiTower/Verified/ObstructionTheory.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem euler_eq_zero_and_branch_pin_eq_pi {x : ℝ} (hlo : 3 < x) (hhi : x < 4) (heuler : Complex.exp (Complex.I * (x : ℂ)) + 1 = 0) : x = Real.pi
  ```
- **`exists_fourth_super_root_decoy_within_inv_floor`** (`formal_lean/PiTower/Verified/ObstructionTheory.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem exists_fourth_super_root_decoy_within_inv_floor : ∃ (t : ℝ) (N : ℤ), Real.pi < t ∧ t - Real.pi < (1 : ℝ) / (Nat.floor (tetration Real.pi 4) : ℝ) ∧ tetration t 4 = (N : ℝ) ∧ Complex.exp (Complex.I * (t : ℂ)) ≠ -1
  ```
- **`exists_ultra_close_fourth_super_root_decoy`** (`formal_lean/PiTower/Verified/ObstructionTheory.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem exists_ultra_close_fourth_super_root_decoy : ∃ (t : ℝ) (N : ℤ), Real.pi < t ∧ t - Real.pi < (1 : ℝ) / ((3 : ℝ) ^ ((3 : ℕ) ^ 27)) ∧ tetration t 4 = (N : ℝ) ∧ Complex.exp (Complex.I * (t : ℂ)) ≠ -1
  ```
- **`exp_matrix_vacuum_of_entry_eq_exp_log_pi`** (`formal_lean/PiTower/Verified/ObstructionTheory.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem exp_matrix_vacuum_of_entry_eq_exp_log_pi {ι κ : Type*} (x : ι → ℂ) (y : κ → ℂ) (hmem : ∃ (i : ι) (j : κ), Complex.exp (x i * y j) = Complex.exp ((Real.log Real.pi : ℝ) : ℂ)) : ∃ (i : ι) (j : κ), Transcendental ℚ (Complex.exp (x i * y j))
  ```
- **`fourExponentials_implies_sixExponentials`** (`formal_lean/PiTower/Verified/ObstructionTheory.lean`) — Hypotheses: h4 : FourExponentialsConjecture
  ```lean
  theorem fourExponentials_implies_sixExponentials (h4 : FourExponentialsConjecture) : SixExponentialsTheorem
  ```
- **`four_exponentials_vacuum_of_exp_log_pi`** (`formal_lean/PiTower/Verified/ObstructionTheory.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem four_exponentials_vacuum_of_exp_log_pi (x : Fin 2 → ℂ) (y : Fin 2 → ℂ) (hmem : ∃ (i : Fin 2) (j : Fin 2), Complex.exp (x i * y j) = Complex.exp ((Real.log Real.pi : ℝ) : ℂ)) : ∃ (i : Fin 2) (j : Fin 2), Transcendental ℚ (Complex.exp (x i * y j))
  ```
- **`odd_multiple_period_decoy`** (`formal_lean/PiTower/Verified/ObstructionTheory.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem odd_multiple_period_decoy (k : ℤ) (hk : 1 ≤ k) : let α : ℝ
  ```
- **`odd_multiple_pi_euler_eq_zero`** (`formal_lean/PiTower/Verified/ObstructionTheory.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem odd_multiple_pi_euler_eq_zero (k : ℤ) : Complex.exp (Complex.I * (((2 * (k : ℝ) + 1) * Real.pi : ℝ) : ℂ)) + 1 = 0
  ```
- **`odd_multiple_pi_tet4_gt`** (`formal_lean/PiTower/Verified/ObstructionTheory.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem odd_multiple_pi_tet4_gt (k : ℤ) (hk : 1 ≤ k) : tetration Real.pi 4 < tetration ((2 * (k : ℝ) + 1) * Real.pi) 4
  ```
- **`schanuelField_four_le_of_tet4_int`** (`formal_lean/PiTower/Verified/ObstructionTheory.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem schanuelField_four_le_of_tet4_int {N : ℤ} (hN : tetration Real.pi 4 = (N : ℝ)) : schanuelField 4 ≤ IntermediateField.adjoin ℚ ({Complex.I, (Real.pi : ℂ), ((Real.log Real.pi : ℝ) : ℂ), ((tetration Real.pi 2 : ℝ) : ℂ), ((tetration Real.pi 3 : ℝ) : ℂ)} : Set ℂ)
  ```
- **`schanuel_dim5_rank_gap_of_tet4_int`** (`formal_lean/PiTower/Verified/ObstructionTheory.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem schanuel_dim5_rank_gap_of_tet4_int {N : ℤ} (hN : tetration Real.pi 4 = (N : ℝ)) : Algebra.trdeg ℚ (schanuelField 4) ≤ ((4 : ℕ) : Cardinal) ∧ Algebra.trdeg ℚ (schanuelField 4) < ((5 : ℕ) : Cardinal)
  ```
- **`six_exponentials_vacuum_of_exp_log_pi`** (`formal_lean/PiTower/Verified/ObstructionTheory.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem six_exponentials_vacuum_of_exp_log_pi (x : Fin 2 → ℂ) (y : Fin 3 → ℂ) (hmem : ∃ (i : Fin 2) (j : Fin 3), Complex.exp (x i * y j) = Complex.exp ((Real.log Real.pi : ℝ) : ℂ)) : ∃ (i : Fin 2) (j : Fin 3), Transcendental ℚ (Complex.exp (x i * y j))
  ```
- **`tetration_mono_base`** (`formal_lean/PiTower/Verified/ObstructionTheory.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem tetration_mono_base {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) {n : ℕ} (hn : 1 ≤ n) : tetration x n ≤ tetration y n
  ```
- **`tetration_strictMono_base`** (`formal_lean/PiTower/Verified/ObstructionTheory.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem tetration_strictMono_base {x y : ℝ} (hx : 1 ≤ x) (hxy : x < y) : ∀ {n : ℕ}, 1 ≤ n → tetration x n < tetration y n
  ```
- **`transcendental_exp_log_pi_C`** (`formal_lean/PiTower/Verified/ObstructionTheory.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem transcendental_exp_log_pi_C : Transcendental ℚ (Complex.exp ((Real.log Real.pi : ℝ) : ℂ))
  ```
- **`transcendental_pi_C`** (`formal_lean/PiTower/Verified/ObstructionTheory.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem transcendental_pi_C : Transcendental ℚ (Real.pi : ℂ)
  ```
- **`trdeg_adjoin_range_le`** (`formal_lean/PiTower/Verified/ObstructionTheory.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem trdeg_adjoin_range_le {m : ℕ} (f : Fin m → ℂ) : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range f)) ≤ (m : Cardinal)
  ```
- **`trdeg_schanuelField_eq_of_schanuelAt`** (`formal_lean/PiTower/Verified/ObstructionTheory.lean`) — Hypotheses: hSk : SchanuelAtPiTower k, hlin : LinearIndependent ℚ (piTowerExponents k)
  ```lean
  theorem trdeg_schanuelField_eq_of_schanuelAt {k : ℕ} (hk : 1 ≤ k) (hSk : SchanuelAtPiTower k) (hlin : LinearIndependent ℚ (piTowerExponents k)) : Algebra.trdeg ℚ (schanuelField k) = ((k + 1 : ℕ) : Cardinal)
  ```
- **`trdeg_schanuelField_le`** (`formal_lean/PiTower/Verified/ObstructionTheory.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem trdeg_schanuelField_le (k : ℕ) (hk : 1 ≤ k) : Algebra.trdeg ℚ (schanuelField k) ≤ ((k + 1 : ℕ) : Cardinal)
  ```

### 2.3 Track V (Rung 8): Nesterenko Modular Reductions & Formal Decoupling Obstructions

- **`modular_nome_mem_nesterenkoField`** (`formal_lean/PiTower/Verified/NesterenkoModular.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem modular_nome_mem_nesterenkoField : Real.exp (-2 * Real.pi) ∈ IntermediateField.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)} : Set ℝ)
  ```
- **`nesterenko_field_unchanged_of_tet4_int`** (`formal_lean/PiTower/Verified/NesterenkoModular.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem nesterenko_field_unchanged_of_tet4_int {N : ℤ} (hN : tetration Real.pi 4 = (N : ℝ)) : IntermediateField.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4), tetration Real.pi 4} : Set ℝ) = IntermediateField.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)} : Set ℝ)
  ```
- **`nesterenko_field_unchanged_of_tet4_rat`** (`formal_lean/PiTower/Verified/NesterenkoModular.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem nesterenko_field_unchanged_of_tet4_rat {q : ℚ} (hq : tetration Real.pi 4 = (q : ℝ)) : IntermediateField.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4), tetration Real.pi 4} : Set ℝ) = IntermediateField.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)} : Set ℝ)
  ```
- **`nesterenko_modular_decoupling_obstruction`** (`formal_lean/PiTower/Verified/NesterenkoModular.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem nesterenko_modular_decoupling_obstruction {N : ℤ} (hN : tetration Real.pi 4 = (N : ℝ)) : IntermediateField.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4), tetration Real.pi 4} : Set ℝ) = IntermediateField.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)} : Set ℝ) ∧ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4), tetration Real.pi 4} : Set ℝ)) ≤ ((3 : ℕ) : Cardinal) ∧ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4), tetration Real.pi 4} : Set ℝ)) < ((4 : ℕ) : Cardinal)
  ```
- **`nesterenko_modular_lift_implies_nesterenko`** (`formal_lean/PiTower/Verified/NesterenkoModular.lean`) — Hypotheses: h : NesterenkoModularTowerLift
  ```lean
  theorem nesterenko_modular_lift_implies_nesterenko (h : NesterenkoModularTowerLift) : NesterenkoTheoremProp
  ```
- **`nesterenko_modular_lift_implies_not_int_tet4`** (`formal_lean/PiTower/Verified/NesterenkoModular.lean`) — Hypotheses: h : NesterenkoModularTowerLift
  ```lean
  theorem nesterenko_modular_lift_implies_not_int_tet4 (h : NesterenkoModularTowerLift) : ¬ ∃ N : ℤ, tetration Real.pi 4 = (N : ℝ)
  ```
- **`nesterenko_modular_lift_implies_relative_transcendental`** (`formal_lean/PiTower/Verified/NesterenkoModular.lean`) — Hypotheses: h : NesterenkoModularTowerLift
  ```lean
  theorem nesterenko_modular_lift_implies_relative_transcendental (h : NesterenkoModularTowerLift) : Transcendental (IntermediateField.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)} : Set ℝ)) (tetration Real.pi 4)
  ```
- **`nesterenko_modular_lift_implies_transcendental_tet4`** (`formal_lean/PiTower/Verified/NesterenkoModular.lean`) — Hypotheses: h : NesterenkoModularTowerLift
  ```lean
  theorem nesterenko_modular_lift_implies_transcendental_tet4 (h : NesterenkoModularTowerLift) : Transcendental ℚ (tetration Real.pi 4)
  ```
- **`relative_transcendental_nesterenko_implies_not_int_tet4`** (`formal_lean/PiTower/Verified/NesterenkoModular.lean`) — Hypotheses: h : Transcendental (IntermediateField.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)} : Set ℝ)) (tetration Real.pi 4)
  ```lean
  theorem relative_transcendental_nesterenko_implies_not_int_tet4 (h : Transcendental (IntermediateField.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)} : Set ℝ)) (tetration Real.pi 4)) : ¬ ∃ N : ℤ, tetration Real.pi 4 = (N : ℝ)
  ```
- **`relative_transcendental_nesterenko_implies_transcendental_tet4`** (`formal_lean/PiTower/Verified/NesterenkoModular.lean`) — Hypotheses: h : Transcendental (IntermediateField.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)} : Set ℝ)) (tetration Real.pi 4)
  ```lean
  theorem relative_transcendental_nesterenko_implies_transcendental_tet4 (h : Transcendental (IntermediateField.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)} : Set ℝ)) (tetration Real.pi 4)) : Transcendental ℚ (tetration Real.pi 4)
  ```
- **`transcendental_exp_two_pi`** (`formal_lean/PiTower/Verified/NesterenkoModular.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem transcendental_exp_two_pi : Transcendental ℚ (Real.exp (2 * Real.pi))
  ```
- **`transcendental_modular_nome_q`** (`formal_lean/PiTower/Verified/NesterenkoModular.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem transcendental_modular_nome_q : Transcendental ℚ (Real.exp (-2 * Real.pi))
  ```
- **`trdeg_adjoin_range_real_le`** (`formal_lean/PiTower/Verified/NesterenkoModular.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem trdeg_adjoin_range_real_le {m : ℕ} (f : Fin m → ℝ) : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range f)) ≤ (m : Cardinal)
  ```
- **`trdeg_nesterenkoField_eq_three_of_nesterenko`** (`formal_lean/PiTower/Verified/NesterenkoModular.lean`) — Hypotheses: hN : NesterenkoTheoremProp
  ```lean
  theorem trdeg_nesterenkoField_eq_three_of_nesterenko (hN : NesterenkoTheoremProp) : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)} : Set ℝ)) = ((3 : ℕ) : Cardinal)
  ```
- **`trdeg_nesterenkoField_le_three`** (`formal_lean/PiTower/Verified/NesterenkoModular.lean`) — Hypotheses: None (unconditional)
  ```lean
  theorem trdeg_nesterenkoField_le_three : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)} : Set ℝ)) ≤ ((3 : ℕ) : Cardinal)
  ```

### 2.4 Complete Formal Theorem Signatures (Rungs 2–8)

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
- **`exists_transcendental_tet2_eq_two`** (Rung 5, `formal_lean/PiTower/Verified/GelfondSchneider.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem exists_transcendental_tet2_eq_two : ∃ T : ℝ, 1 < T ∧ Transcendental ℚ T ∧ tetration T 2 = 2
  ```
- **`gelfond_schneider_complex`** (Rung 5, `formal_lean/PiTower/Verified/GelfondSchneider.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem gelfond_schneider_complex {α β lam : ℂ} (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β) (hβ_irr : ¬ ∃ q : ℚ, β = (q : ℂ)) (hlam : lam ≠ 0) (hexp : Complex.exp lam = α) : Transcendental ℚ (Complex.exp (β * lam))
  ```
- **`gelfond_schneider_real`** (Rung 5, `formal_lean/PiTower/Verified/GelfondSchneider.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem gelfond_schneider_real : GelfondSchneiderProp
  ```
- **`transcendental_exp_pi`** (Rung 5, `formal_lean/PiTower/Verified/GelfondSchneider.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem transcendental_exp_pi : Transcendental ℚ (Real.exp Real.pi)
  ```
- **`transcendental_two_rpow_sqrt_two`** (Rung 5, `formal_lean/PiTower/Verified/GelfondSchneider.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem transcendental_two_rpow_sqrt_two : Transcendental ℚ ((2 : ℝ) ^ Real.sqrt 2)
  ```
- **`isAlgebraic_int_of_isAlgebraic_rat`** (Rung 5, `formal_lean/PiTower/Verified/HermiteLindemann.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem isAlgebraic_int_of_isAlgebraic_rat {z : ℂ} (hz : IsAlgebraic ℚ z) : IsAlgebraic ℤ z
  ```
- **`transcendental_exp_of_isAlgebraic_ne_zero`** (Rung 5, `formal_lean/PiTower/Verified/HermiteLindemann.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem transcendental_exp_of_isAlgebraic_ne_zero {α : ℂ} (hα : IsAlgebraic ℚ α) (hne : α ≠ 0) : Transcendental ℚ (Complex.exp α)
  ```
- **`transcendental_exp_one`** (Rung 5, `formal_lean/PiTower/Verified/HermiteLindemann.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem transcendental_exp_one : Transcendental ℚ (Real.exp 1)
  ```
- **`transcendental_log_of_isAlgebraic_pos_ne_one`** (Rung 5, `formal_lean/PiTower/Verified/HermiteLindemann.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem transcendental_log_of_isAlgebraic_pos_ne_one {x : ℝ} (hx_pos : 0 < x) (hx_ne1 : x ≠ 1) (hx_alg : IsAlgebraic ℚ x) : Transcendental ℚ (Real.log x)
  ```
- **`transcendental_pi_of_hermite_lindemann`** (Rung 5, `formal_lean/PiTower/Verified/HermiteLindemann.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem transcendental_pi_of_hermite_lindemann : Transcendental ℚ Real.pi
  ```
- **`transcendental_real_exp_of_isAlgebraic_ne_zero`** (Rung 5, `formal_lean/PiTower/Verified/HermiteLindemann.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem transcendental_real_exp_of_isAlgebraic_ne_zero {x : ℝ} (hx : IsAlgebraic ℚ x) (hne : x ≠ 0) : Transcendental ℚ (Real.exp x)
  ```
- **`arctan_le_sum_range_odd`** (Rung 5, `formal_lean/PiTower/Verified/IntervalBounds.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem arctan_le_sum_range_odd {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : Real.arctan x ≤ ∑ i ∈ range (2 * k + 1), (-1 : ℝ) ^ i * x ^ (2 * i + 1) / (2 * i + 1)
  ```
- **`exp_add_mul_bounds`** (Rung 5, `formal_lean/PiTower/Verified/IntervalBounds.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem exp_add_mul_bounds {a b lo1 hi1 lo2 hi2 lo hi : ℝ} (hlo1 : 0 ≤ lo1) (hlo2 : 0 ≤ lo2) (h1 : lo1 ≤ Real.exp a ∧ Real.exp a ≤ hi1) (h2 : lo2 ≤ Real.exp b ∧ Real.exp b ≤ hi2) (hlo : lo ≤ lo1 * lo2) (hhi : hi1 * hi2 ≤ hi) : lo ≤ Real.exp (a + b) ∧ Real.exp (a + b) ≤ hi
  ```
- **`exp_sq_step`** (Rung 5, `formal_lean/PiTower/Verified/IntervalBounds.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem exp_sq_step {x lo hi lo' hi' : ℝ} (hlo : 0 ≤ lo) (h : lo ≤ Real.exp x ∧ Real.exp x ≤ hi) (hlo' : lo' ≤ lo * lo) (hhi' : hi * hi ≤ hi') : lo' ≤ Real.exp (2 * x) ∧ Real.exp (2 * x) ≤ hi'
  ```
- **`exp_taylor_bounds`** (Rung 5, `formal_lean/PiTower/Verified/IntervalBounds.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem exp_taylor_bounds {x : ℝ} (hx : |x| ≤ 1) {n : ℕ} (hn : 0 < n) : (∑ m ∈ range n, x ^ m / m.factorial) - |x| ^ n * (n.succ / (n.factorial * n)) ≤ Real.exp x ∧ Real.exp x ≤ (∑ m ∈ range n, x ^ m / m.factorial) + |x| ^ n * (n.succ / (n.factorial * n))
  ```
- **`hasDerivAt_arctan_sub_sum_range`** (Rung 5, `formal_lean/PiTower/Verified/IntervalBounds.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  lemma hasDerivAt_arctan_sub_sum_range (n : ℕ) (y : ℝ) : HasDerivAt (fun x : ℝ => Real.arctan x - ∑ i ∈ range n, (-1 : ℝ) ^ i * x ^ (2 * i + 1) / (2 * i + 1)) ((-y ^ 2) ^ n / (1 + y ^ 2)) y
  ```
- **`log_five_div_four_bounds`** (Rung 5, `formal_lean/PiTower/Verified/IntervalBounds.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem log_five_div_four_bounds : (22314355131420975576629509030 / 10 ^ 29 : ℝ) ≤ Real.log (5 / 4) ∧ Real.log (5 / 4) ≤ (22314355131420975576629509031 / 10 ^ 29 : ℝ)
  ```
- **`log_four_div_three_bounds`** (Rung 5, `formal_lean/PiTower/Verified/IntervalBounds.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem log_four_div_three_bounds : (28768207245178092743921900599 / 10 ^ 29 : ℝ) ≤ Real.log (4 / 3) ∧ Real.log (4 / 3) ≤ (28768207245178092743921900600 / 10 ^ 29 : ℝ)
  ```
- **`log_nine_div_eight_bounds`** (Rung 5, `formal_lean/PiTower/Verified/IntervalBounds.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem log_nine_div_eight_bounds : (11778303565638345453879410947 / 10 ^ 29 : ℝ) ≤ Real.log (9 / 8) ∧ Real.log (9 / 8) ≤ (11778303565638345453879410948 / 10 ^ 29 : ℝ)
  ```
- **`log_one_add_div_one_sub_bounds`** (Rung 5, `formal_lean/PiTower/Verified/IntervalBounds.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem log_one_add_div_one_sub_bounds {u : ℝ} (h₀ : 0 ≤ u) (h₁ : u < 1) (n : ℕ) : 2 * (∑ i ∈ range n, u ^ (2 * i + 1) / (2 * i + 1)) ≤ Real.log ((1 + u) / (1 - u)) ∧ Real.log ((1 + u) / (1 - u)) ≤ 2 * ((∑ i ∈ range n, u ^ (2 * i + 1) / (2 * i + 1)) + u ^ (2 * n + 1) / (1 - u ^ 2))
  ```
- **`log_pi_bounds_d27`** (Rung 5, `formal_lean/PiTower/Verified/IntervalBounds.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem log_pi_bounds_d27 : (1144729885849400174143427351 / 10 ^ 27 : ℝ) < Real.log Real.pi ∧ Real.log Real.pi < (1144729885849400174143427352 / 10 ^ 27 : ℝ)
  ```
- **`log_ratio_bounds`** (Rung 5, `formal_lean/PiTower/Verified/IntervalBounds.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem log_ratio_bounds {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) (n : ℕ) : let u := (a - b) / (a + b) 2 * (∑ i ∈ range n, u ^ (2 * i + 1) / (2 * i + 1)) ≤ Real.log (a / b) ∧ Real.log (a / b) ≤ 2 * ((∑ i ∈ range n, u ^ (2 * i + 1) / (2 * i + 1)) + u ^ (2 * n + 1) / (1 - u ^ 2))
  ```
- **`log_ten_bounds_d27`** (Rung 5, `formal_lean/PiTower/Verified/IntervalBounds.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem log_ten_bounds_d27 : (2302585092994045684017991454 / 10 ^ 27 : ℝ) < Real.log 10 ∧ Real.log 10 < (2302585092994045684017991455 / 10 ^ 27 : ℝ)
  ```
- **`pi_bounds_d28`** (Rung 5, `formal_lean/PiTower/Verified/IntervalBounds.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem pi_bounds_d28 : (31415926535897932384626433832 / 10 ^ 28 : ℝ) < Real.pi ∧ Real.pi < (31415926535897932384626433833 / 10 ^ 28 : ℝ)
  ```
- **`pi_eq_machin`** (Rung 5, `formal_lean/PiTower/Verified/IntervalBounds.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem pi_eq_machin : Real.pi = 16 * Real.arctan (1 / 5) - 4 * Real.arctan (1 / 239)
  ```
- **`sum_range_even_le_arctan`** (Rung 5, `formal_lean/PiTower/Verified/IntervalBounds.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem sum_range_even_le_arctan {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : ∑ i ∈ range (2 * k), (-1 : ℝ) ^ i * x ^ (2 * i + 1) / (2 * i + 1) ≤ Real.arctan x
  ```
- **`not_exists_int_of_strict_bracket`** (Rung 5, `formal_lean/PiTower/Verified/Tet2Tet3NonInt.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem not_exists_int_of_strict_bracket {x : ℝ} {k : ℤ} (hlo : (k : ℝ) < x) (hhi : x < ((k + 1 : ℤ) : ℝ)) : ¬ ∃ N : ℤ, x = (N : ℝ)
  ```
- **`tet2_pi_bounds`** (Rung 5, `formal_lean/PiTower/Verified/Tet2Tet3NonInt.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem tet2_pi_bounds : (36 : ℝ) < tetration Real.pi 2 ∧ tetration Real.pi 2 < 37
  ```
- **`tet2_pi_bounds_d25`** (Rung 5, `formal_lean/PiTower/Verified/Tet2Tet3NonInt.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem tet2_pi_bounds_d25 : (364621596072079117709908257 / 10 ^ 25 : ℝ) < tetration Real.pi 2 ∧ tetration Real.pi 2 < (364621596072079117709908265 / 10 ^ 25 : ℝ)
  ```
- **`tet2_pi_not_int`** (Rung 5, `formal_lean/PiTower/Verified/Tet2Tet3NonInt.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem tet2_pi_not_int : ¬ ∃ N : ℤ, tetration Real.pi 2 = (N : ℝ)
  ```
- **`tet3_pi_bounds`** (Rung 5, `formal_lean/PiTower/Verified/Tet2Tet3NonInt.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem tet3_pi_bounds : (1340164183006357435 : ℝ) < tetration Real.pi 3 ∧ tetration Real.pi 3 < (1340164183006357436 : ℝ)
  ```
- **`tet3_pi_bounds_d6`** (Rung 5, `formal_lean/PiTower/Verified/Tet2Tet3NonInt.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem tet3_pi_bounds_d6 : (1340164183006357435297439 / 10 ^ 6 : ℝ) < tetration Real.pi 3 ∧ tetration Real.pi 3 < (1340164183006357435297453 / 10 ^ 6 : ℝ)
  ```
- **`tet3_pi_not_int`** (Rung 5, `formal_lean/PiTower/Verified/Tet2Tet3NonInt.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem tet3_pi_not_int : ¬ ∃ N : ℤ, tetration Real.pi 3 = (N : ℝ)
  ```
- **`tet4_pi_decimal_digit_bounds`** (Rung 5, `formal_lean/PiTower/Verified/Tet2Tet3NonInt.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem tet4_pi_decimal_digit_bounds (N : ℤ) (hN : tetration Real.pi 4 = (N : ℝ)) : (10 : ℤ) ^ 666262452970848503 < N ∧ N < (10 : ℤ) ^ 666262452970848504
  ```
- **`tet4_pi_exact_digit_bounds`** (Rung 5, `formal_lean/PiTower/Verified/Tet2Tet3NonInt.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem tet4_pi_exact_digit_bounds (N : ℤ) (hN : tetration Real.pi 4 = (N : ℝ)) : (1340164183006357435 : ℝ) * Real.log Real.pi < Real.log (N : ℝ) ∧ Real.log (N : ℝ) < (1340164183006357436 : ℝ) * Real.log Real.pi
  ```
- **`tet4_pi_log10_bounds`** (Rung 5, `formal_lean/PiTower/Verified/Tet2Tet3NonInt.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem tet4_pi_log10_bounds (N : ℤ) (hN : tetration Real.pi 4 = (N : ℝ)) : (666262452970848503 : ℝ) * Real.log 10 < Real.log (N : ℝ) ∧ Real.log (N : ℝ) < (666262452970848504 : ℝ) * Real.log 10
  ```
- **`algIndep_real_of_ofReal`** (Rung 6, `formal_lean/PiTower/Verified/MinimalHypotheses.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem algIndep_real_of_ofReal {m : ℕ} {v : Fin m → ℝ} (hind : AlgebraicIndependent ℚ (fun i : Fin m => ((v i : ℝ) : ℂ))) : AlgebraicIndependent ℚ v
  ```
- **`algIndep_tet3_implies_linIndep_one_pi_tet2_tet3`** (Rung 6, `formal_lean/PiTower/Verified/MinimalHypotheses.lean`)
  - Hypotheses: hind : AlgebraicIndependent ℚ ![Real.pi, tetration Real.pi 2, tetration Real.pi 3]
  ```lean
  theorem algIndep_tet3_implies_linIndep_one_pi_tet2_tet3 (hind : AlgebraicIndependent ℚ ![Real.pi, tetration Real.pi 2, tetration Real.pi 3]) : LinearIndependent ℚ ![1, Real.pi, tetration Real.pi 2, tetration Real.pi 3]
  ```
- **`linIndep_tet3_and_step5_implies_algIndep_piTowerFamily_four`** (Rung 6, `formal_lean/PiTower/Verified/MinimalHypotheses.lean`)
  - Hypotheses: hlin : LinearIndependent ℚ ![1, Real.pi, tetration Real.pi 2, tetration Real.pi 3], hS4 : SchanuelAtPiTower 4
  ```lean
  theorem linIndep_tet3_and_step5_implies_algIndep_piTowerFamily_four (hlin : LinearIndependent ℚ ![1, Real.pi, tetration Real.pi 2, tetration Real.pi 3]) (hS4 : SchanuelAtPiTower 4) : AlgebraicIndependent ℚ (piTowerFamily 4)
  ```
- **`linIndep_tet3_and_step5_implies_not_int_tet4`** (Rung 6, `formal_lean/PiTower/Verified/MinimalHypotheses.lean`)
  - Hypotheses: hlin : LinearIndependent ℚ ![1, Real.pi, tetration Real.pi 2, tetration Real.pi 3], hS4 : SchanuelAtPiTower 4
  ```lean
  theorem linIndep_tet3_and_step5_implies_not_int_tet4 (hlin : LinearIndependent ℚ ![1, Real.pi, tetration Real.pi 2, tetration Real.pi 3]) (hS4 : SchanuelAtPiTower 4) : ¬ ∃ N : ℤ, tetration Real.pi 4 = (N : ℝ)
  ```
- **`linIndep_tet3_and_step5_implies_transcendental_tet4`** (Rung 6, `formal_lean/PiTower/Verified/MinimalHypotheses.lean`)
  - Hypotheses: hlin : LinearIndependent ℚ ![1, Real.pi, tetration Real.pi 2, tetration Real.pi 3], hS4 : SchanuelAtPiTower 4
  ```lean
  theorem linIndep_tet3_and_step5_implies_transcendental_tet4 (hlin : LinearIndependent ℚ ![1, Real.pi, tetration Real.pi 2, tetration Real.pi 3]) (hS4 : SchanuelAtPiTower 4) : Transcendental ℚ (tetration Real.pi 4)
  ```
- **`linIndep_three_tuple_of_tet4_int`** (Rung 6, `formal_lean/PiTower/Verified/MinimalHypotheses.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem linIndep_three_tuple_of_tet4_int {N : ℤ} (hN : tetration Real.pi 4 = (N : ℝ)) : LinearIndependent ℚ piTet4ThreeTuple
  ```
- **`linIndep_two_tuple_of_int_ge_two`** (Rung 6, `formal_lean/PiTower/Verified/MinimalHypotheses.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem linIndep_two_tuple_of_int_ge_two {N : ℤ} (hN : 2 ≤ N) : LinearIndependent ℚ (piLogIntTwoTuple N)
  ```
- **`linearIndependent_piTowerExponents_four_of_linIndep_tet3`** (Rung 6, `formal_lean/PiTower/Verified/MinimalHypotheses.lean`)
  - Hypotheses: hlin : LinearIndependent ℚ ![1, Real.pi, tetration Real.pi 2, tetration Real.pi 3]
  ```lean
  theorem linearIndependent_piTowerExponents_four_of_linIndep_tet3 (hlin : LinearIndependent ℚ ![1, Real.pi, tetration Real.pi 2, tetration Real.pi 3]) : LinearIndependent ℚ (piTowerExponents 4)
  ```
- **`linear_form_logs_excludes_tet4_pow`** (Rung 6, `formal_lean/PiTower/Verified/MinimalHypotheses.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem linear_form_logs_excludes_tet4_pow {m k : ℕ} {p q : ℤ} {ε : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ k) (happrox : |(q : ℝ) * (tetration Real.pi 3 / (k : ℝ)) - (p : ℝ)| * Real.log Real.pi < ε) (hlower : ε ≤ |(q : ℝ) * Real.log (m : ℝ) - (p : ℝ) * Real.log Real.pi|) : tetration Real.pi 4 ≠ (m : ℝ) ^ k
  ```
- **`schanuel2_and_tet4_int_implies_algIndep_pi_tet3_mul_log_pi`** (Rung 6, `formal_lean/PiTower/Verified/MinimalHypotheses.lean`)
  - Hypotheses: hS2 : SchanuelAt (piLogIntTwoTuple N)
  ```lean
  theorem schanuel2_and_tet4_int_implies_algIndep_pi_tet3_mul_log_pi {N : ℤ} (hN : tetration Real.pi 4 = (N : ℝ)) (hS2 : SchanuelAt (piLogIntTwoTuple N)) : AlgebraicIndependent ℚ ![Real.pi, tetration Real.pi 3 * Real.log Real.pi]
  ```
- **`schanuel3_and_tet4_int_implies_algIndep_pi_log_pi_tet3`** (Rung 6, `formal_lean/PiTower/Verified/MinimalHypotheses.lean`)
  - Hypotheses: hS3 : SchanuelAt piTet4ThreeTuple
  ```lean
  theorem schanuel3_and_tet4_int_implies_algIndep_pi_log_pi_tet3 {N : ℤ} (hN : tetration Real.pi 4 = (N : ℝ)) (hS3 : SchanuelAt piTet4ThreeTuple) : AlgebraicIndependent ℚ ![Real.pi, Real.log Real.pi, tetration Real.pi 3]
  ```
- **`schanuel_implies_schanuelAt`** (Rung 6, `formal_lean/PiTower/Verified/MinimalHypotheses.lean`)
  - Hypotheses: SchanuelConjecture
  ```lean
  theorem schanuel_implies_schanuelAt (hS : SchanuelConjecture) {n : ℕ} (z : Fin n → ℂ) : SchanuelAt z
  ```
- **`tet4_int_implies_exp_two_pi_I_mul_eq_one`** (Rung 6, `formal_lean/PiTower/Verified/MinimalHypotheses.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem tet4_int_implies_exp_two_pi_I_mul_eq_one (h : ∃ N : ℤ, tetration Real.pi 4 = (N : ℝ)) : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((tetration Real.pi 4 : ℝ) : ℂ)) = 1
  ```
- **`tet4_int_implies_sin_pi_mul_eq_zero`** (Rung 6, `formal_lean/PiTower/Verified/MinimalHypotheses.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem tet4_int_implies_sin_pi_mul_eq_zero (h : ∃ N : ℤ, tetration Real.pi 4 = (N : ℝ)) : Real.sin (Real.pi * tetration Real.pi 4) = 0
  ```
- **`tet4_not_int_of_algIndep_pi_tet5`** (Rung 6, `formal_lean/PiTower/Verified/MinimalHypotheses.lean`)
  - Hypotheses: hind : AlgebraicIndependent ℚ ![Real.pi, tetration Real.pi 5]
  ```lean
  theorem tet4_not_int_of_algIndep_pi_tet5 (hind : AlgebraicIndependent ℚ ![Real.pi, tetration Real.pi 5]) : ¬ ∃ N : ℤ, tetration Real.pi 4 = (N : ℝ)
  ```
- **`tet4_not_int_of_tet5_not_mem_adjoin_pi`** (Rung 6, `formal_lean/PiTower/Verified/MinimalHypotheses.lean`)
  - Hypotheses: hnot : ¬ (tetration Real.pi 5 ∈ Algebra.adjoin ℚ ({Real.pi} : Set ℝ))
  ```lean
  theorem tet4_not_int_of_tet5_not_mem_adjoin_pi (hnot : ¬ (tetration Real.pi 5 ∈ Algebra.adjoin ℚ ({Real.pi} : Set ℝ))) : ¬ ∃ N : ℤ, tetration Real.pi 4 = (N : ℝ)
  ```
- **`tet4_not_rat_of_algIndep_pi_tet5`** (Rung 6, `formal_lean/PiTower/Verified/MinimalHypotheses.lean`)
  - Hypotheses: hind : AlgebraicIndependent ℚ ![Real.pi, tetration Real.pi 5]
  ```lean
  theorem tet4_not_rat_of_algIndep_pi_tet5 (hind : AlgebraicIndependent ℚ ![Real.pi, tetration Real.pi 5]) : ¬ ∃ q : ℚ, tetration Real.pi 4 = (q : ℝ)
  ```
- **`tet4_pi_eq_pow_iff_div_log`** (Rung 6, `formal_lean/PiTower/Verified/MinimalHypotheses.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem tet4_pi_eq_pow_iff_div_log {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) : tetration Real.pi 4 = (m : ℝ) ^ k ↔ (tetration Real.pi 3 / (k : ℝ)) * Real.log Real.pi = Real.log (m : ℝ)
  ```
- **`transcendental_real_of_ofReal`** (Rung 6, `formal_lean/PiTower/Verified/MinimalHypotheses.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem transcendental_real_of_ofReal {x : ℝ} (htrans : Transcendental ℚ ((x : ℝ) : ℂ)) : Transcendental ℚ x
  ```
- **`euler_eq_zero_and_branch_pin_eq_pi`** (Rung 6, `formal_lean/PiTower/Verified/ObstructionTheory.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem euler_eq_zero_and_branch_pin_eq_pi {x : ℝ} (hlo : 3 < x) (hhi : x < 4) (heuler : Complex.exp (Complex.I * (x : ℂ)) + 1 = 0) : x = Real.pi
  ```
- **`exists_fourth_super_root_decoy_within_inv_floor`** (Rung 6, `formal_lean/PiTower/Verified/ObstructionTheory.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem exists_fourth_super_root_decoy_within_inv_floor : ∃ (t : ℝ) (N : ℤ), Real.pi < t ∧ t - Real.pi < (1 : ℝ) / (Nat.floor (tetration Real.pi 4) : ℝ) ∧ tetration t 4 = (N : ℝ) ∧ Complex.exp (Complex.I * (t : ℂ)) ≠ -1
  ```
- **`exists_ultra_close_fourth_super_root_decoy`** (Rung 6, `formal_lean/PiTower/Verified/ObstructionTheory.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem exists_ultra_close_fourth_super_root_decoy : ∃ (t : ℝ) (N : ℤ), Real.pi < t ∧ t - Real.pi < (1 : ℝ) / ((3 : ℝ) ^ ((3 : ℕ) ^ 27)) ∧ tetration t 4 = (N : ℝ) ∧ Complex.exp (Complex.I * (t : ℂ)) ≠ -1
  ```
- **`exp_matrix_vacuum_of_entry_eq_exp_log_pi`** (Rung 6, `formal_lean/PiTower/Verified/ObstructionTheory.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem exp_matrix_vacuum_of_entry_eq_exp_log_pi {ι κ : Type*} (x : ι → ℂ) (y : κ → ℂ) (hmem : ∃ (i : ι) (j : κ), Complex.exp (x i * y j) = Complex.exp ((Real.log Real.pi : ℝ) : ℂ)) : ∃ (i : ι) (j : κ), Transcendental ℚ (Complex.exp (x i * y j))
  ```
- **`fourExponentials_implies_sixExponentials`** (Rung 6, `formal_lean/PiTower/Verified/ObstructionTheory.lean`)
  - Hypotheses: h4 : FourExponentialsConjecture
  ```lean
  theorem fourExponentials_implies_sixExponentials (h4 : FourExponentialsConjecture) : SixExponentialsTheorem
  ```
- **`four_exponentials_vacuum_of_exp_log_pi`** (Rung 6, `formal_lean/PiTower/Verified/ObstructionTheory.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem four_exponentials_vacuum_of_exp_log_pi (x : Fin 2 → ℂ) (y : Fin 2 → ℂ) (hmem : ∃ (i : Fin 2) (j : Fin 2), Complex.exp (x i * y j) = Complex.exp ((Real.log Real.pi : ℝ) : ℂ)) : ∃ (i : Fin 2) (j : Fin 2), Transcendental ℚ (Complex.exp (x i * y j))
  ```
- **`odd_multiple_period_decoy`** (Rung 6, `formal_lean/PiTower/Verified/ObstructionTheory.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem odd_multiple_period_decoy (k : ℤ) (hk : 1 ≤ k) : let α : ℝ
  ```
- **`odd_multiple_pi_euler_eq_zero`** (Rung 6, `formal_lean/PiTower/Verified/ObstructionTheory.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem odd_multiple_pi_euler_eq_zero (k : ℤ) : Complex.exp (Complex.I * (((2 * (k : ℝ) + 1) * Real.pi : ℝ) : ℂ)) + 1 = 0
  ```
- **`odd_multiple_pi_tet4_gt`** (Rung 6, `formal_lean/PiTower/Verified/ObstructionTheory.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem odd_multiple_pi_tet4_gt (k : ℤ) (hk : 1 ≤ k) : tetration Real.pi 4 < tetration ((2 * (k : ℝ) + 1) * Real.pi) 4
  ```
- **`schanuelField_four_le_of_tet4_int`** (Rung 6, `formal_lean/PiTower/Verified/ObstructionTheory.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem schanuelField_four_le_of_tet4_int {N : ℤ} (hN : tetration Real.pi 4 = (N : ℝ)) : schanuelField 4 ≤ IntermediateField.adjoin ℚ ({Complex.I, (Real.pi : ℂ), ((Real.log Real.pi : ℝ) : ℂ), ((tetration Real.pi 2 : ℝ) : ℂ), ((tetration Real.pi 3 : ℝ) : ℂ)} : Set ℂ)
  ```
- **`schanuel_dim5_rank_gap_of_tet4_int`** (Rung 6, `formal_lean/PiTower/Verified/ObstructionTheory.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem schanuel_dim5_rank_gap_of_tet4_int {N : ℤ} (hN : tetration Real.pi 4 = (N : ℝ)) : Algebra.trdeg ℚ (schanuelField 4) ≤ ((4 : ℕ) : Cardinal) ∧ Algebra.trdeg ℚ (schanuelField 4) < ((5 : ℕ) : Cardinal)
  ```
- **`six_exponentials_vacuum_of_exp_log_pi`** (Rung 6, `formal_lean/PiTower/Verified/ObstructionTheory.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem six_exponentials_vacuum_of_exp_log_pi (x : Fin 2 → ℂ) (y : Fin 3 → ℂ) (hmem : ∃ (i : Fin 2) (j : Fin 3), Complex.exp (x i * y j) = Complex.exp ((Real.log Real.pi : ℝ) : ℂ)) : ∃ (i : Fin 2) (j : Fin 3), Transcendental ℚ (Complex.exp (x i * y j))
  ```
- **`tetration_mono_base`** (Rung 6, `formal_lean/PiTower/Verified/ObstructionTheory.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem tetration_mono_base {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) {n : ℕ} (hn : 1 ≤ n) : tetration x n ≤ tetration y n
  ```
- **`tetration_strictMono_base`** (Rung 6, `formal_lean/PiTower/Verified/ObstructionTheory.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem tetration_strictMono_base {x y : ℝ} (hx : 1 ≤ x) (hxy : x < y) : ∀ {n : ℕ}, 1 ≤ n → tetration x n < tetration y n
  ```
- **`transcendental_exp_log_pi_C`** (Rung 6, `formal_lean/PiTower/Verified/ObstructionTheory.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem transcendental_exp_log_pi_C : Transcendental ℚ (Complex.exp ((Real.log Real.pi : ℝ) : ℂ))
  ```
- **`transcendental_pi_C`** (Rung 6, `formal_lean/PiTower/Verified/ObstructionTheory.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem transcendental_pi_C : Transcendental ℚ (Real.pi : ℂ)
  ```
- **`trdeg_adjoin_range_le`** (Rung 6, `formal_lean/PiTower/Verified/ObstructionTheory.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem trdeg_adjoin_range_le {m : ℕ} (f : Fin m → ℂ) : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range f)) ≤ (m : Cardinal)
  ```
- **`trdeg_schanuelField_eq_of_schanuelAt`** (Rung 6, `formal_lean/PiTower/Verified/ObstructionTheory.lean`)
  - Hypotheses: hSk : SchanuelAtPiTower k, hlin : LinearIndependent ℚ (piTowerExponents k)
  ```lean
  theorem trdeg_schanuelField_eq_of_schanuelAt {k : ℕ} (hk : 1 ≤ k) (hSk : SchanuelAtPiTower k) (hlin : LinearIndependent ℚ (piTowerExponents k)) : Algebra.trdeg ℚ (schanuelField k) = ((k + 1 : ℕ) : Cardinal)
  ```
- **`trdeg_schanuelField_le`** (Rung 6, `formal_lean/PiTower/Verified/ObstructionTheory.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem trdeg_schanuelField_le (k : ℕ) (hk : 1 ≤ k) : Algebra.trdeg ℚ (schanuelField k) ≤ ((k + 1 : ℕ) : Cardinal)
  ```
- **`modular_nome_mem_nesterenkoField`** (Rung 8, `formal_lean/PiTower/Verified/NesterenkoModular.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem modular_nome_mem_nesterenkoField : Real.exp (-2 * Real.pi) ∈ IntermediateField.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)} : Set ℝ)
  ```
- **`nesterenko_field_unchanged_of_tet4_int`** (Rung 8, `formal_lean/PiTower/Verified/NesterenkoModular.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem nesterenko_field_unchanged_of_tet4_int {N : ℤ} (hN : tetration Real.pi 4 = (N : ℝ)) : IntermediateField.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4), tetration Real.pi 4} : Set ℝ) = IntermediateField.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)} : Set ℝ)
  ```
- **`nesterenko_field_unchanged_of_tet4_rat`** (Rung 8, `formal_lean/PiTower/Verified/NesterenkoModular.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem nesterenko_field_unchanged_of_tet4_rat {q : ℚ} (hq : tetration Real.pi 4 = (q : ℝ)) : IntermediateField.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4), tetration Real.pi 4} : Set ℝ) = IntermediateField.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)} : Set ℝ)
  ```
- **`nesterenko_modular_decoupling_obstruction`** (Rung 8, `formal_lean/PiTower/Verified/NesterenkoModular.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem nesterenko_modular_decoupling_obstruction {N : ℤ} (hN : tetration Real.pi 4 = (N : ℝ)) : IntermediateField.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4), tetration Real.pi 4} : Set ℝ) = IntermediateField.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)} : Set ℝ) ∧ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4), tetration Real.pi 4} : Set ℝ)) ≤ ((3 : ℕ) : Cardinal) ∧ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4), tetration Real.pi 4} : Set ℝ)) < ((4 : ℕ) : Cardinal)
  ```
- **`nesterenko_modular_lift_implies_nesterenko`** (Rung 8, `formal_lean/PiTower/Verified/NesterenkoModular.lean`)
  - Hypotheses: h : NesterenkoModularTowerLift
  ```lean
  theorem nesterenko_modular_lift_implies_nesterenko (h : NesterenkoModularTowerLift) : NesterenkoTheoremProp
  ```
- **`nesterenko_modular_lift_implies_not_int_tet4`** (Rung 8, `formal_lean/PiTower/Verified/NesterenkoModular.lean`)
  - Hypotheses: h : NesterenkoModularTowerLift
  ```lean
  theorem nesterenko_modular_lift_implies_not_int_tet4 (h : NesterenkoModularTowerLift) : ¬ ∃ N : ℤ, tetration Real.pi 4 = (N : ℝ)
  ```
- **`nesterenko_modular_lift_implies_relative_transcendental`** (Rung 8, `formal_lean/PiTower/Verified/NesterenkoModular.lean`)
  - Hypotheses: h : NesterenkoModularTowerLift
  ```lean
  theorem nesterenko_modular_lift_implies_relative_transcendental (h : NesterenkoModularTowerLift) : Transcendental (IntermediateField.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)} : Set ℝ)) (tetration Real.pi 4)
  ```
- **`nesterenko_modular_lift_implies_transcendental_tet4`** (Rung 8, `formal_lean/PiTower/Verified/NesterenkoModular.lean`)
  - Hypotheses: h : NesterenkoModularTowerLift
  ```lean
  theorem nesterenko_modular_lift_implies_transcendental_tet4 (h : NesterenkoModularTowerLift) : Transcendental ℚ (tetration Real.pi 4)
  ```
- **`relative_transcendental_nesterenko_implies_not_int_tet4`** (Rung 8, `formal_lean/PiTower/Verified/NesterenkoModular.lean`)
  - Hypotheses: h : Transcendental (IntermediateField.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)} : Set ℝ)) (tetration Real.pi 4)
  ```lean
  theorem relative_transcendental_nesterenko_implies_not_int_tet4 (h : Transcendental (IntermediateField.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)} : Set ℝ)) (tetration Real.pi 4)) : ¬ ∃ N : ℤ, tetration Real.pi 4 = (N : ℝ)
  ```
- **`relative_transcendental_nesterenko_implies_transcendental_tet4`** (Rung 8, `formal_lean/PiTower/Verified/NesterenkoModular.lean`)
  - Hypotheses: h : Transcendental (IntermediateField.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)} : Set ℝ)) (tetration Real.pi 4)
  ```lean
  theorem relative_transcendental_nesterenko_implies_transcendental_tet4 (h : Transcendental (IntermediateField.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)} : Set ℝ)) (tetration Real.pi 4)) : Transcendental ℚ (tetration Real.pi 4)
  ```
- **`transcendental_exp_two_pi`** (Rung 8, `formal_lean/PiTower/Verified/NesterenkoModular.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem transcendental_exp_two_pi : Transcendental ℚ (Real.exp (2 * Real.pi))
  ```
- **`transcendental_modular_nome_q`** (Rung 8, `formal_lean/PiTower/Verified/NesterenkoModular.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem transcendental_modular_nome_q : Transcendental ℚ (Real.exp (-2 * Real.pi))
  ```
- **`trdeg_adjoin_range_real_le`** (Rung 8, `formal_lean/PiTower/Verified/NesterenkoModular.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem trdeg_adjoin_range_real_le {m : ℕ} (f : Fin m → ℝ) : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range f)) ≤ (m : Cardinal)
  ```
- **`trdeg_nesterenkoField_eq_three_of_nesterenko`** (Rung 8, `formal_lean/PiTower/Verified/NesterenkoModular.lean`)
  - Hypotheses: hN : NesterenkoTheoremProp
  ```lean
  theorem trdeg_nesterenkoField_eq_three_of_nesterenko (hN : NesterenkoTheoremProp) : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)} : Set ℝ)) = ((3 : ℕ) : Cardinal)
  ```
- **`trdeg_nesterenkoField_le_three`** (Rung 8, `formal_lean/PiTower/Verified/NesterenkoModular.lean`)
  - Hypotheses: None (unconditional)
  ```lean
  theorem trdeg_nesterenkoField_le_three : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)} : Set ℝ)) ≤ ((3 : ℕ) : Cardinal)
  ```

## 3. Track IV (Rung 7): 25,000–50,000-Digit Diophantine & 2,000-dps PSLQ Laboratory

| Report ID | Experiment Type | Precision (dps) | Target Quantity | Certified Lower Bound | Summary |
|---|---|---:|---|---|---|
| `cf_lnpi_deep_scan` | `continued_fraction_scan` | 36000 | `ln(pi)` | `Q_max = 2.057376497784208e+18008 (10^18008.31)` | Lehmer interval-certified 36000-digit continued-fraction scan of ln(pi): extracted 35127 exact partial quotients (a_0 = 1, max spike a_20553 = 20384). Empirical Khinchin mean = 2.667172 (rel err 0.6807%), Levy growth rate ln(q_N)/N = 1.180450 (rel err 0.5157%). Unconditional rational denominator exclusion: ln(pi) != p/q for all 1 <= q <= Q_max with Q_max = 2.057376497784208e+18008 (18009 decimal digits, log10(Q_max) = 18008.31). |
| `cf_tet3_deep_scan` | `continued_fraction_scan` | 36000 | `tet3_pi = pi^(pi^pi)` | `Q_max = 1.232904950848513e+18008 (10^18008.09)` | Lehmer interval-certified 36000-digit continued-fraction scan of tet3_pi = pi^(pi^pi): extracted 34750 exact partial quotients (a_0 = 1340164183006357435, max spike a_9467 = 252752). Empirical Khinchin mean = 2.705630 (rel err 0.7514%), Levy growth rate ln(q_N)/N = 1.193242 (rel err 0.5624%). Unconditional rational denominator exclusion: tet3_pi = pi^(pi^pi) != p/q for all 1 <= q <= Q_max with Q_max = 1.232904950848513e+18008 (18009 decimal digits, log10(Q_max) = 18008.09). |
| `prime_power_and_nesterenko_probes` | `prime_power_modular_probe` | 10000 | `tet3_pi / k (k in {2..64}) & Eisenstein E_2, E_4, E_6 at q = exp(-2*pi)` | `tet3_pi/k != p/q for q <= 10^5008.8; PSLQ modular 7-tuple \|\|m\|\|_2 >= 10^12.01` | Prime-power counter-assumption CF scan across 11 exponents k in [2, 3, 4, 5, 6, 8, 10, 12, 16, 32, 64] at 10000 dps (~9577 certified quotients per k; largest spike a_9427(tet3_pi/2) = 126375) plus 1000-dps Ramanujan-Eisenstein modular evaluation at q = exp(-2*pi): verified E_2(q) = 3/pi (residual 10^-1000.0), E_4(q) = 3*Gamma(1/4)^8/(64*pi^6) (residual 10^-1030.25), E_6(q) = 0 (residual 10^-1030.12), and PSLQ norm lower bound \|\|m\|\|_2 >= 10^12.01 on {1, pi, ln(pi), E_4(e^-2pi), e^-2pi, tet2_pi, tet3_pi}. |
| `pslq_pi_tower_relations` | `pslq_relation_bound` | 2000 | `{1, pi, ln(pi), tet2_pi, tet3_pi, exp(pi), Gamma(1/4)} & degree <= 3 monomials` | `\|\|m\|\|_2 >= 10^123.26 on {1, pi, tet2_pi, tet3_pi}; \|\|m\|\|_2 >= 10^36.14 on Nesterenko 7-tuple; \|\|m\|\|_2 >= 10^9.25 on deg<=3 monomials` | 2,000-digit PSLQ integer-relation exclusion across 4 pi-tower & Nesterenko bases (all relations excluded = True): (1) {1, pi, tet2_pi, tet3_pi} certified \|\|m\|\|_2 >= 10^123.26 (supporting Round 2's weakened LinearIndependent Q ![1, pi, tet2, tet3] hypothesis); (2) Nesterenko 7-tuple {1, pi, ln(pi), tet2_pi, tet3_pi, exp(pi), Gamma(1/4)} certified \|\|m\|\|_2 >= 10^36.14; (3) 15-element degree <= 3 monomial basis in (pi, ln(pi), tet2_pi, tet3_pi) certified \|\|m\|\|_2 >= 10^9.25. |

### 3.1 Report `cf_lnpi_deep_scan` (`continued_fraction_scan`)

- **Target Quantity:** `ln(pi)` | **Precision:** `36000` dps
- **Certified Lower Bound:** `Q_max = 2.057376497784208e+18008 (10^18008.31)`
- **Summary:** Lehmer interval-certified 36000-digit continued-fraction scan of ln(pi): extracted 35127 exact partial quotients (a_0 = 1, max spike a_20553 = 20384). Empirical Khinchin mean = 2.667172 (rel err 0.6807%), Levy growth rate ln(q_N)/N = 1.180450 (rel err 0.5157%). Unconditional rational denominator exclusion: ln(pi) != p/q for all 1 <= q <= Q_max with Q_max = 2.057376497784208e+18008 (18009 decimal digits, log10(Q_max) = 18008.31).
- **Key Metrics:**
  - `a0`: `1`
  - `companion_pi_scan`: `{"a0": 3, "first_20_quotients": [3, 7, 15, 1, 292, 1, 1, 1, 2, 1, 3, 1, 14, 2, 1, 1, 2, 2, 2, 2], "khinchin_geometric_mean": 2.69082599, "levy_growth_rate": 1.18775485, "log10_q_max": 18008.8447, "max_partial_quotient...`
  - `elapsed_seconds`: `0.1408`
  - `first_30_quotients`: `[1, 6, 1, 10, 24, 1, 3, 1, 10, 22, 1, 2, 2, 1, 1, 11, 1, 1, 2, 2, 2, 8, 8, 2, 2, 1, 4, 12, 31, 1]`
  - `fractional_bits`: `119654`
  - `gauss_kuzmin_diagnostics`: `{"freq_a_eq_1": {"abs_deviation": 0.000285, "count": 14569, "empirical_prob": 0.414752, "gauss_kuzmin_prob": 0.415037}, "freq_a_eq_2": {"abs_deviation": 0.000798, "count": 5997, "empirical_prob": 0.170723, "gauss_kuzm...`
  - `initial_convergents`: `[{"a_k": 1, "index": 0, "log10_q_k": 0.0, "p_k": "1", "q_k": "1"}, {"a_k": 6, "index": 1, "log10_q_k": 0.778151, "p_k": "7", "q_k": "6"}, {"a_k": 1, "index": 2, "log10_q_k": 0.845098, "p_k": "8", "q_k": "7"}, {"a_k": ...`
  - `khinchin_constant_reference`: `2.68545`
  - `khinchin_geometric_mean`: `2.66717`
  - `khinchin_relative_error`: `0.00680691`
  - `lehmer_interval_certified`: `True`
  - `levy_constant_reference`: `1.18657`
  - `levy_growth_rate`: `1.18045`
  - `levy_relative_error`: `0.00515682`
  - `ln_q_max`: `41465.7`
  - `log10_q_max`: `18008.3`
  - `max_partial_quotient`: `20384`
  - `max_partial_quotient_index`: `20553`
  - `num_certified_partial_quotients`: `35127`
  - `precision_dps`: `36000`
  - `q_max_decimal_digits`: `18009`
  - `q_max_leading_digits`: `2057376497784208592940433`
  - `q_max_scientific`: `2.057376497784208e+18008`
  - `q_max_trailing_digits`: `8579085762322942204006821`
  - `total_quotients_including_a0`: `35128`

#### Top Convergents / Partial Quotient Spikes

| `a_k` | `effective_irrationality_exponent_at_k` | `index` | `ln_linear_form_upper_bound` | `log10_linear_form_upper_bound` | `log10_q_k` |
|---|---|---|---|---|---|
| 20384 | 2.00041 | 20553 | -24230.3 | -10523.1 | 10523.1 |
| 19199 | 2.00032 | 25898 | -30632.6 | -13303.6 | 13303.6 |
| 14801 | 2.00052 | 15670 | -18410.2 | -7995.44 | 7995.44 |
| 12851 | 2.00035 | 23187 | -27365.4 | -11884.6 | 11884.6 |
| 12760 | 2.00214 | 3803 | -4425.64 | -1922.03 | 1922.03 |
| 12486 | 2.00033 | 24226 | -28628.4 | -12433.1 | 12433.1 |
| 12207 | 2.00061 | 13159 | -15442.9 | -6706.76 | 6706.76 |
| 9482 | 2.00057 | 13761 | -16132.8 | -7006.39 | 7006.39 |
| 7774 | 2.00027 | 28303 | -33439.2 | -14522.4 | 14522.4 |
| 6770 | 2.00066 | 11454 | -13411.4 | -5824.52 | 5824.52 |
| 6401 | 2.00035 | 20947 | -24729.1 | -10739.7 | 10739.7 |
| 6350 | 2.00051 | 14669 | -17232.1 | -7483.79 | 7483.79 |
| 6057 | 2.00127 | 5890 | -6874.67 | -2985.63 | 2985.63 |
| 5222 | 2.00066 | 11081 | -12948.9 | -5623.63 | 5623.63 |
| 4643 | 2.00026 | 27548 | -32569.4 | -14144.7 | 14144.7 |

### 3.2 Report `cf_tet3_deep_scan` (`continued_fraction_scan`)

- **Target Quantity:** `tet3_pi = pi^(pi^pi)` | **Precision:** `36000` dps
- **Certified Lower Bound:** `Q_max = 1.232904950848513e+18008 (10^18008.09)`
- **Summary:** Lehmer interval-certified 36000-digit continued-fraction scan of tet3_pi = pi^(pi^pi): extracted 34750 exact partial quotients (a_0 = 1340164183006357435, max spike a_9467 = 252752). Empirical Khinchin mean = 2.705630 (rel err 0.7514%), Levy growth rate ln(q_N)/N = 1.193242 (rel err 0.5624%). Unconditional rational denominator exclusion: tet3_pi = pi^(pi^pi) != p/q for all 1 <= q <= Q_max with Q_max = 1.232904950848513e+18008 (18009 decimal digits, log10(Q_max) = 18008.09).
- **Key Metrics:**
  - `a0`: `1340164183006357435`
  - `companion_log_tet4_scan`: `{"a0": 1534125992232322191, "first_20_quotients": [1534125992232322191, 1, 1, 1, 1, 11, 2, 2, 1, 1, 1, 1, 7, 1, 1, 1, 4, 1, 2, 2], "khinchin_geometric_mean": 2.68406987, "levy_growth_rate": 1.18625486, "log10_q_max": ...`
  - `companion_tet2_pi_scan`: `{"a0": 36, "first_20_quotients": [36, 2, 6, 9, 2, 1, 2, 5, 1, 1, 6, 2, 1, 291, 1, 38, 50, 1, 2, 5], "khinchin_geometric_mean": 2.69744242, "levy_growth_rate": 1.19013018, "log10_q_max": 18008.6789, "max_partial_quotie...`
  - `elapsed_seconds`: `0.1401`
  - `first_30_quotients`: `[1340164183006357435, 3, 2, 1, 3, 4, 1, 1, 5, 1, 1, 1, 4, 14, 1, 2, 5, 2, 3, 1, 2, 1, 50, 785, 1, 1, 2, 34, 1, 2]`
  - `fractional_bits`: `119654`
  - `gauss_kuzmin_diagnostics`: `{"freq_a_eq_1": {"abs_deviation": 0.000275, "count": 14413, "empirical_prob": 0.414763, "gauss_kuzmin_prob": 0.415037}, "freq_a_eq_2": {"abs_deviation": 0.001234, "count": 5862, "empirical_prob": 0.168691, "gauss_kuzm...`
  - `initial_convergents`: `[{"a_k": 1340164183006357435, "index": 0, "log10_q_k": 0.0, "p_k": "1340164183006357435", "q_k": "1"}, {"a_k": 3, "index": 1, "log10_q_k": 0.477121, "p_k": "4020492549019072306", "q_k": "3"}, {"a_k": 2, "index": 2, "l...`
  - `khinchin_constant_reference`: `2.68545`
  - `khinchin_geometric_mean`: `2.70563`
  - `khinchin_relative_error`: `0.00751381`
  - `lehmer_interval_certified`: `True`
  - `levy_constant_reference`: `1.18657`
  - `levy_growth_rate`: `1.19324`
  - `levy_relative_error`: `0.00562374`
  - `ln_q_max`: `41465.2`
  - `log10_q_max`: `18008.1`
  - `max_partial_quotient`: `252752`
  - `max_partial_quotient_index`: `9467`
  - `num_certified_partial_quotients`: `34750`
  - `precision_dps`: `36000`
  - `q_max_decimal_digits`: `18009`
  - `q_max_leading_digits`: `1232904950848513038862864`
  - `q_max_scientific`: `1.232904950848513e+18008`
  - `q_max_trailing_digits`: `2184850655995268009247724`
  - `total_quotients_including_a0`: `34751`

#### Top Convergents / Partial Quotient Spikes

| `a_k` | `effective_irrationality_exponent_at_k` | `index` | `ln_linear_form_upper_bound` | `log10_linear_form_upper_bound` | `log10_q_k` |
|---|---|---|---|---|---|
| 252752 | 2.0011 | 9467 | -11347.8 | -4928.28 | 4928.34 |
| 149700 | 2.00031 | 32046 | -38225.4 | -16601.1 | 16601.1 |
| 37877 | 2.0004 | 22357 | -26601.3 | -11552.8 | 11552.9 |
| 12716 | 2.01692 | 450 | -567.724 | -246.56 | 246.618 |
| 11884 | 2.00475 | 1601 | -1985.84 | -862.439 | 862.498 |
| 11843 | 2.00041 | 19407 | -23161.4 | -10058.9 | 10058.9 |
| 8646 | 2.00033 | 22863 | -27204.9 | -11814.9 | 11815 |
| 7814 | 2.00069 | 10859 | -12983.2 | -5638.52 | 5638.58 |
| 7323 | 2.00022 | 33542 | -40037 | -17387.9 | 17387.9 |
| 7299 | 2.00033 | 22825 | -27141.6 | -11787.5 | 11787.5 |
| 5331 | 2.00029 | 24942 | -29779.7 | -12933.2 | 12933.2 |
| 5076 | 2.00022 | 32307 | -38557.9 | -16745.5 | 16745.5 |
| 4100 | 2.01269 | 523 | -663.638 | -288.214 | 288.273 |
| 3733 | 2.00427 | 1561 | -1932.51 | -839.28 | 839.339 |
| 3116 | 2.00044 | 15202 | -18207.3 | -7907.34 | 7907.4 |

### 3.3 Report `prime_power_and_nesterenko_probes` (`prime_power_modular_probe`)

- **Target Quantity:** `tet3_pi / k (k in {2..64}) & Eisenstein E_2, E_4, E_6 at q = exp(-2*pi)` | **Precision:** `10000` dps
- **Certified Lower Bound:** `tet3_pi/k != p/q for q <= 10^5008.8; PSLQ modular 7-tuple ||m||_2 >= 10^12.01`
- **Summary:** Prime-power counter-assumption CF scan across 11 exponents k in [2, 3, 4, 5, 6, 8, 10, 12, 16, 32, 64] at 10000 dps (~9577 certified quotients per k; largest spike a_9427(tet3_pi/2) = 126375) plus 1000-dps Ramanujan-Eisenstein modular evaluation at q = exp(-2*pi): verified E_2(q) = 3/pi (residual 10^-1000.0), E_4(q) = 3*Gamma(1/4)^8/(64*pi^6) (residual 10^-1030.25), E_6(q) = 0 (residual 10^-1030.12), and PSLQ norm lower bound ||m||_2 >= 10^12.01 on {1, pi, ln(pi), E_4(e^-2pi), e^-2pi, tet2_pi, tet3_pi}.
- **Key Metrics:**
  - `nesterenko_eisenstein_diagnostics`: `{"Delta_at_q_approx": "0.00178536985064215190434305496034", "E2_at_q_approx": "0.954929658551372014613302580235", "E2_cm_3_over_pi_residual_log10": -1000.0, "E4_at_q_approx": "1.4557628922687093224624220036", "E4_cm_g...`
  - `prime_power_cf_probes`: `{"elapsed_seconds": 0.0963, "exponents_probed": [2, 3, 4, 5, 6, 8, 10, 12, 16, 32, 64], "global_max_spike": 126375, "global_max_spike_exponent_k": 2, "global_max_spike_index": 9427, "per_exponent_results": [{"a0": 670...`

#### Top Convergents / Partial Quotient Spikes

| `a0` | `counter_assumption` | `exponent_k` | `khinchin_geometric_mean` | `levy_growth_rate` | `log10_q_max` |
|---|---|---|---|---|---|
| 670082091503178717 | tet4_pi = m^2 <=> (tet3_pi / 2) * ln(pi) = ln(m) | 2 | 2.74126 | 1.20425 | 5008.78 |
| 446721394335452478 | tet4_pi = m^3 <=> (tet3_pi / 3) * ln(pi) = ln(m) | 3 | 2.70571 | 1.19346 | 5008.47 |
| 335041045751589358 | tet4_pi = m^4 <=> (tet3_pi / 4) * ln(pi) = ln(m) | 4 | 2.68159 | 1.18673 | 5009.08 |
| 268032836601271487 | tet4_pi = m^5 <=> (tet3_pi / 5) * ln(pi) = ln(m) | 5 | 2.71472 | 1.19561 | 5009.17 |
| 223360697167726239 | tet4_pi = m^6 <=> (tet3_pi / 6) * ln(pi) = ln(m) | 6 | 2.71176 | 1.19552 | 5008.78 |
| 167520522875794679 | tet4_pi = m^8 <=> (tet3_pi / 8) * ln(pi) = ln(m) | 8 | 2.66623 | 1.18121 | 5009.38 |
| 134016418300635743 | tet4_pi = m^10 <=> (tet3_pi / 10) * ln(pi) = ln(m) | 10 | 2.70038 | 1.19248 | 5009.02 |
| 111680348583863119 | tet4_pi = m^12 <=> (tet3_pi / 12) * ln(pi) = ln(m) | 12 | 2.69108 | 1.18991 | 5009.08 |
| 83760261437897339 | tet4_pi = m^16 <=> (tet3_pi / 16) * ln(pi) = ln(m) | 16 | 2.69564 | 1.18914 | 5009.45 |
| 41880130718948669 | tet4_pi = m^32 <=> (tet3_pi / 32) * ln(pi) = ln(m) | 32 | 2.66441 | 1.18183 | 5009.45 |
| 20940065359474334 | tet4_pi = m^64 <=> (tet3_pi / 64) * ln(pi) = ln(m) | 64 | 2.66149 | 1.18118 | 5009.75 |

### 3.4 Report `pslq_pi_tower_relations` (`pslq_relation_bound`)

- **Target Quantity:** `{1, pi, ln(pi), tet2_pi, tet3_pi, exp(pi), Gamma(1/4)} & degree <= 3 monomials` | **Precision:** `2000` dps
- **Certified Lower Bound:** `||m||_2 >= 10^123.26 on {1, pi, tet2_pi, tet3_pi}; ||m||_2 >= 10^36.14 on Nesterenko 7-tuple; ||m||_2 >= 10^9.25 on deg<=3 monomials`
- **Summary:** 2,000-digit PSLQ integer-relation exclusion across 4 pi-tower & Nesterenko bases (all relations excluded = True): (1) {1, pi, tet2_pi, tet3_pi} certified ||m||_2 >= 10^123.26 (supporting Round 2's weakened LinearIndependent Q ![1, pi, tet2, tet3] hypothesis); (2) Nesterenko 7-tuple {1, pi, ln(pi), tet2_pi, tet3_pi, exp(pi), Gamma(1/4)} certified ||m||_2 >= 10^36.14; (3) 15-element degree <= 3 monomial basis in (pi, ln(pi), tet2_pi, tet3_pi) certified ||m||_2 >= 10^9.25.
- **Key Metrics:**
  - `all_relations_excluded`: `True`
  - `certificates`: `{"degree_le_3_pi_tower_monomials": {"basis_labels": ["1", "pi", "ln(pi)", "tet2_pi", "tet3_pi", "pi^2", "pi*ln(pi)", "ln(pi)^2", "pi*tet2_pi", "ln(pi)*tet2_pi", "tet3_pi*ln(pi)", "pi^3", "pi^2*ln(pi)", "pi*ln(pi)^2", ...`
  - `degree_le_3_monomials_log10_norm_bound`: `9.2507`
  - `elapsed_seconds`: `24.8017`
  - `nesterenko_7tuple_log10_norm_bound`: `36.1435`
  - `num_bases_tested`: `4`
  - `pi_tower_4tuple_log10_norm_bound`: `123.261`
  - `precision_dps`: `2000`

#### Top Convergents / Partial Quotient Spikes

| `basis_labels` | `basis_name` | `best_quasi_relation` | `best_quasi_relation_linf` | `best_residual_log10` | `certified_l2_norm_lower_bound` |
|---|---|---|---|---|---|
| ['1', 'pi', 'tet2_pi', 'tet3_pi'] | pi_tower_linear_4tuple | [-14786068366385426300702451086819490678422399307622844874223800948803101752259209311945819944384183710909692785758298279724066, -38345676133363340629914137842365531347640226085276913865463072227326570677210676461633467799687608913188358109732230852503552, -33746183142990390989198591698615843729689796261013144472414968277110596600003030409911020663623805245711760838056209091385000, 1019062661139033969538349448343931303662756364548476175653262685455271729805342349828686206100440831592295907] | 38345676133363340629914137842365531347640226085276913865463072227326570677210676461633467799687608913188358109732230852503552 | -353.796 | 1.822605e+123 |
| ['1', 'ln(pi)', 'tet3_pi*ln(pi)'] | pi_log_tower_3tuple | [-13349871017891341355940181438310234789776723251440216825417920488589318728512719797731519484050869240472931366526474857026525666846498759342195743262800848169953916203107653146206371064094346884284947560696264704869997415091030488903985843, -4959391432508695561082373284526532097660029471036072009204630861299111133168236336870901402450640032122591516005371397730069699609679959415452763684869865563609146583746968042432050104023046773692992219970663509722015908788337488628622187, 12402524109915564256255445026678375880678838001062311433508033252854109555296839871329512769118022970762636499373600881721297754511578855049491152994018071285256113779253403591771141065708812843898461323404918345582892895] | 13349871017891341355940181438310234789776723251440216825417920488589318728512719797731519484050869240472931366526474857026525666846498759342195743262800848169953916203107653146206371064094346884284947560696264704869997415091030488903985843 | -459.455 | 1.385598e+238 |
| ['1', 'pi', 'ln(pi)', 'tet2_pi', 'tet3_pi', 'exp(pi)', 'Gamma(1/4)'] | nesterenko_modular_7tuple | [-251900293639025553200256329657195085, -302211761227456705897024951873471613, -86082472245254203781472557024601949, 272534729193166037643945343846386735, -18223226646048927034, 335171636947729373296192768813125336, 2214434246944287595944271271022972680] | 2214434246944287595944271271022972680 | -201.017 | 1.391403e+36 |
| ['1', 'pi', 'ln(pi)', 'tet2_pi', 'tet3_pi', 'pi^2', 'pi*ln(pi)', 'ln(pi)^2', 'pi*tet2_pi', 'ln(pi)*tet2_pi', 'tet3_pi*ln(pi)', 'pi^3', 'pi^2*ln(pi)', 'pi*ln(pi)^2', 'ln(pi)^3'] | degree_le_3_pi_tower_monomials | [-2402077533, 3352207735, 3310301932, 24968755, 10921193516, 1397688090, 3518364653, 2481965029, -1471857112, -4831067321, -9540410931, -5518760359, 4929029781, -6323441722, -7790377261] | 10921193516 | -119.856 | 1.781156e+09 |

## 4. Tracks III & V: MAP-Elites AST Synthesis & Evolutionary Curves (Rungs 1, 4, 7, 8)

### 4.1 Rung 1 Calibration Curve ($^2\pi$ & $^3\pi$)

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

### 4.2 Rung 4 Open Discovery Batches (Round 1 Baseline)

#### Rung 4 Batch 1: `rung4_batch1_exploratory` (Generations: 18, Negative Constraints Fed: 0)

- Candidates evaluated: `7` | Passed redteam: `5` | Rejected: `2` | Obstructions logged: `7`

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

#### Rung 4 Batch 2: `rung4_batch2_constrained` (Generations: 25, Negative Constraints Fed: 5)

- Candidates evaluated: `9` | Passed redteam: `9` | Rejected: `0` | Obstructions logged: `2`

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

### 4.3 Rung 7 Open-Ended AST Witness Synthesis Batches (Track III)

#### Rung 7 Batch 1: `rung7_batch1_exploratory` (Generations: 20, Negative Constraints Fed: 5)

- Recorded at: `2026-11-28T14:42:47.900091+00:00` | Candidates evaluated: `5` | Passed redteam: `4` | Rejected: `1` | Obstructions logged: `3`

| Gen | Best Margin | Mean Margin | Evaluated | Finite / Emitted |
|---:|---:|---:|---:|---:|
| 0 | -6.96019 | 2.51452e+19 | 8 | 8 |
| 1 | -8.35223 | -1.92464 | 8 | 8 |
| 2 | -9.74427 | -4.55376 | 8 | 8 |
| 3 | -11.1363 | -4.03439 | 8 | 8 |
| 4 | -11.1363 | -3.83605 | 8 | 8 |
| 5 | -11.1363 | -3.16172 | 8 | 8 |
| 6 | -12.5283 | -3.21338 | 8 | 8 |
| 7 | -12.5283 | -4.78207 | 8 | 8 |
| 8 | -13.9204 | -4.70607 | 8 | 8 |
| 9 | -15.3124 | -6.86748 | 8 | 8 |
| 10 | -16.7045 | -5.8208 | 8 | 8 |
| 11 | -16.7045 | -6.34811 | 8 | 8 |
| 12 | -16.7045 | -7.95786 | 8 | 8 |
| 13 | -16.7045 | -5.9241 | 8 | 8 |
| 14 | -16.7045 | -8.31117 | 8 | 8 |
| 15 | -16.7045 | -5.91881 | 8 | 8 |
| 16 | -16.7045 | -8.47988 | 8 | 8 |
| 17 | -16.7045 | -10.4429 | 8 | 8 |
| 18 | -16.7045 | -10.5706 | 8 | 8 |
| 19 | -16.7045 | -4.38505 | 8 | 8 |

#### Rung 7 Batch 2: `rung7_batch2_constrained` (Generations: 25, Negative Constraints Fed: 7)

- Recorded at: `2026-11-28T14:44:42.105993+00:00` | Candidates evaluated: `9` | Passed redteam: `9` | Rejected: `0` | Obstructions logged: `1`

| Gen | Best Margin | Mean Margin | Evaluated | Finite / Emitted |
|---:|---:|---:|---:|---:|
| 0 | -15.6555 | 6.8236e+18 | 8 | 8 |
| 1 | -15.6555 | -3.2379 | 8 | 8 |
| 2 | -18.7866 | -3.6696 | 8 | 8 |
| 3 | -28.1799 | 3.39286e+19 | 8 | 8 |
| 4 | -15.6555 | -2.74941 | 8 | 8 |
| 5 | -8.35223 | -1.50927 | 8 | 8 |
| 6 | -32.8765 | -11.7083 | 8 | 8 |
| 7 | -32.8765 | -10.6332 | 8 | 8 |
| 8 | -28.1799 | -11.0736 | 8 | 8 |
| 9 | -37.5732 | -19.3412 | 8 | 8 |
| 10 | -25.0488 | -8.40062 | 8 | 8 |
| 11 | -42.2698 | -19.9144 | 8 | 8 |
| 12 | -37.5732 | -13.1989 | 8 | 8 |
| 13 | -46.9665 | -13.4365 | 8 | 8 |
| 14 | -28.1799 | -7.62049 | 8 | 8 |
| 15 | -51.6631 | -29.017 | 8 | 8 |
| 16 | -31.311 | -23.6811 | 8 | 8 |
| 17 | -46.9665 | -16.3724 | 8 | 8 |
| 18 | -51.6631 | 1.64122e+19 | 8 | 8 |
| 19 | -56.3598 | -41.9209 | 8 | 8 |
| 20 | -37.5732 | -13.88 | 8 | 8 |
| 21 | -37.5732 | -14.3666 | 8 | 8 |
| 22 | -51.6631 | -16.1453 | 8 | 8 |
| 23 | -56.3598 | -25.2194 | 8 | 8 |
| 24 | -37.5732 | -18.2597 | 8 | 8 |

### 4.4 Rung 8 Track V Nesterenko Modular Moonshot Batches

#### Rung 8 Batch 1: `rung8_track_v_moonshot` (Generations: 25, Negative Constraints Fed: 7)

- Recorded at: `2026-11-28T14:44:42.106313+00:00` | Candidates evaluated: `4` | Passed redteam: `4` | Rejected: `0` | Obstructions logged: `1`

| Gen | Best Margin | Mean Margin | Evaluated | Finite / Emitted |
|---:|---:|---:|---:|---:|
| 0 | -1 | 1.91766e+17 | 8 | 8 |
| 1 | -1 | -0.510587 | 8 | 8 |
| 2 | -1 | -0.510587 | 8 | 8 |
| 3 | -1 | -0.510587 | 8 | 8 |
| 4 | -1 | 3.83531e+17 | 8 | 8 |
| 5 | -1 | -0.755294 | 8 | 8 |
| 6 | -1 | -0.755294 | 8 | 8 |
| 7 | -1 | 1.91766e+17 | 8 | 8 |
| 8 | -1 | -1 | 8 | 8 |
| 9 | -1 | -0.877647 | 8 | 8 |
| 10 | -1 | 1.91766e+17 | 8 | 8 |
| 11 | -1 | 1.91766e+17 | 8 | 8 |
| 12 | -1 | -0.755294 | 8 | 8 |
| 13 | -1 | -0.877647 | 8 | 8 |
| 14 | -1 | 1.91766e+17 | 8 | 8 |
| 15 | -1 | 1.91766e+17 | 8 | 8 |
| 16 | -1 | 3.83531e+17 | 8 | 8 |
| 17 | -1 | -0.510587 | 8 | 8 |
| 18 | -1 | -0.63294 | 8 | 8 |
| 19 | -1 | 1.91766e+17 | 8 | 8 |
| 20 | -1 | 1.91766e+17 | 8 | 8 |
| 21 | -1 | -0.63294 | 8 | 8 |
| 22 | -1 | -0.63294 | 8 | 8 |
| 23 | -1 | -0.63294 | 8 | 8 |
| 24 | -1 | -0.755294 | 8 | 8 |

### 4.5 Synthesized Round 2 AST Proof-Kernel Candidates

| Candidate ID | Rung | Track | Target | $\pi$-Identity Family | Branch Pin | Margin | Lean Hint |
|---|---:|---|---|---|---|---:|---|
| `astA_hermite_pade_weighted_tet4_barrier_g00_3d3097c1d8` | 7 | `A_auxiliary_squeeze` | `tet4_pi` | `euler_period_pinned` | `3 < x < 4` | 5.45888e+19 | `—` |
| `astA_hermite_pade_weighted_tet4_barrier_g00_7396879532` | 7 | `A_auxiliary_squeeze` | `tet4_pi` | `euler_period_pinned` | `3 < x < 4` | 9.92628e+19 | `—` |
| `astA_pade_legendre_tet2_squeeze_g10_f302ac4811` | 7 | `A_auxiliary_squeeze` | `tet2_pi` | `euler_period_pinned` | `3 < x < 4` | -16.7045 | `theorem tet2_pi_not_int : ¬ ∃ N : ℤ, tetration Real.pi 2 = (N : ℝ)` |
| `astA_pade_legendre_tet2_squeeze_g12_e34f809f0e` | 7 | `A_auxiliary_squeeze` | `tet2_pi` | `gamma_reflection` | `3 < x < 4` | -13.9204 | `theorem tet2_pi_not_int : ¬ ∃ N : ℤ, tetration Real.pi 2 = (N : ℝ)` |
| `astA_pade_legendre_tet3_squeeze_g19_1f58c87615` | 7 | `A_auxiliary_squeeze` | `tet3_pi` | `euler_period_pinned` | `3 < x < 4` | -56.3598 | `theorem tet3_pi_not_int : ¬ ∃ N : ℤ, tetration Real.pi 3 = (N : ℝ)` |
| `astB_linIndep_tet3_step5_g00_977e30ac06` | 7 | `B_algebraic_independence` | `tet4_pi` | `euler_period_pinned` | `3 < x < 4` | -1 | `theorem linIndep_tet3_and_step5_implies_transcendental_tet4 (hlin : LinearIndependent ℚ ![1, Real.pi, tetration Real.pi 2, tetration Real.pi 3]) (hS4 : SchanuelAtPiTower 4) : Transcendental ℚ (tetration Real.pi 4)` |
| `astB_schanuel_3tuple_consequence_g00_f83649a439` | 7 | `B_algebraic_independence` | `tet4_pi` | `euler_period_pinned` | `3 < x < 4` | -1 | `theorem schanuel3_of_tet4_int_implies_algIndep_pi_log_tet3 (N : ℤ) (hN : tetration Real.pi 4 = (N : ℝ)) (hS3 : Schanuel3Prop) : AlgebraicIndependent ℚ ![Real.pi, Real.log Real.pi, tetration Real.pi 3]` |
| `astB_tet5_not_in_poly_pi_g00_744f0ab141` | 7 | `B_algebraic_independence` | `tet4_pi` | `euler_period_pinned` | `3 < x < 4` | -1 | `theorem tet4_not_int_of_tet5_not_mem_poly_pi (h : tetration Real.pi 5 ∉ (Algebra.adjoin ℚ {Real.pi} : Subalgebra ℚ ℝ)) : ¬ ∃ N : ℤ, tetration Real.pi 4 = (N : ℝ)` |
| `astB_unpinned_euler_period_probe_g00_06449d760e` | 7 | `B_algebraic_independence` | `tet4_pi` | `euler_period_unpinned` | `—` | -1 | `—` |
| `astB_waldschmidt_roy_subgroup_probe_g00_1b21cc68c0` | 7 | `B_algebraic_independence` | `tet4_pi` | `euler_period_pinned` | `3 < x < 4` | 1 | `theorem exponential_matrix_vacuum_of_log_pi : SixExponentialsTheorem → True` |
| `astB_waldschmidt_roy_trdeg2_lift_g00_b3bbddc631` | 7 | `B_algebraic_independence` | `tet4_pi` | `gamma_reflection` | `3 < x < 4` | -1 | `theorem waldschmidt_trdeg2_lift_not_int_tet4 : WaldschmidtTrdeg2Lift → ¬ ∃ N : ℤ, tetration Real.pi 4 = (N : ℝ)` |
| `astC_deep_cf_baker_mahler_bridge_g00_045e3ae9a1` | 7 | `C_sublinear_fractional` | `tet4_pi` | `euler_period_pinned` | `3 < x < 4` | -0.0211743 | `theorem deep_cf_baker_mahler_bridge (N : ℤ) (hN : 1 ≤ N) (p q : ℤ) (ε : ℝ) (h_up : \|(q : ℝ) * tetration Real.pi 3 - p\| * Real.log Real.pi < ε) (h_lo : ε ≤ \|(q : ℝ) * Real.log (N : ℝ) - p * Real.log Real.pi\|) : tetration Real.pi 4 ≠ (N : ℝ)` |
| `astC_deep_cf_baker_mahler_bridge_g00_5a7c438c8e` | 7 | `C_sublinear_fractional` | `tet4_pi` | `euler_period_pinned` | `3 < x < 4` | -0.0211743 | `theorem deep_cf_baker_mahler_bridge (N : ℤ) (hN : 1 ≤ N) (p q : ℤ) (ε : ℝ) (h_up : \|(q : ℝ) * tetration Real.pi 3 - p\| * Real.log Real.pi < ε) (h_lo : ε ≤ \|(q : ℝ) * Real.log (N : ℝ) - p * Real.log Real.pi\|) : tetration Real.pi 4 ≠ (N : ℝ)` |
| `astC_prime_power_splitting_bridge_g10_629879b881` | 7 | `C_sublinear_fractional` | `tet4_pi` | `euler_period_pinned` | `3 < x < 4` | -0.582954 | `theorem prime_power_splitting_iff (m : ℤ) (hm : 1 ≤ m) (k : ℕ) (hk : 1 ≤ k) : tetration Real.pi 4 = (m : ℝ) ^ k ↔ (tetration Real.pi 3 / k) * Real.log Real.pi = Real.log (m : ℝ)` |
| `astV_eisenstein_ramanujan_pinning_bridge_g00_7ab5cb4be6` | 8 | `V_nesterenko_modular` | `tet4_pi` | `gamma_reflection` | `3 < x < 4` | -0.0211743 | `theorem eisenstein_pinned_cf_excludes_tet4_int : ModularLinearFormProp → tetration Real.pi 4 ≠ (N : ℝ)` |
| `astV_elliptic_agm_gamma_reduction_g00_39612e768b` | 8 | `V_nesterenko_modular` | `tet4_pi` | `elliptic_agm` | `3 < x < 4` | -1 | `theorem elliptic_agm_period_reduction_not_int_tet4 (hAGM : EllipticPeriodFiberIndepProp) : ¬ ∃ N : ℤ, tetration Real.pi 4 = (N : ℝ)` |
| `astV_nesterenko_eisenstein_conditional_lift_g00_e980f8a561` | 8 | `V_nesterenko_modular` | `tet4_pi` | `nesterenko_modular` | `3 < x < 4` | -1 | `theorem nesterenko_augmented_tower_not_int_tet4 (hNest : AlgebraicIndependent ℚ ![Real.pi, Real.exp Real.pi, Real.Gamma (1/4)]) (hLift : ModularLogTowerLiftProp) : ¬ ∃ N : ℤ, tetration Real.pi 4 = (N : ℝ)` |
| `astV_nesterenko_modular_decoupling_barrier_g00_7d17af7cbf` | 8 | `V_nesterenko_modular` | `tet4_pi` | `nesterenko_modular` | `3 < x < 4` | 1.53413e+18 | `—` |

## 5. Hardened 18-Decoy Gate, $(2k+1)\pi$ Branch-Pinning & 2,000-dps Interval Audit Statistics

- Total verdicts: **40** | Mean runtime: **0.166s** | Max runtime: **2.475s** (SLA: `< 5.0s`) | Interval precisions: `500 dps: 38, 2000 dps: 2`

### 5.1 Verdict Breakdown

| Verdict Status | Count |
|---|---:|
| `REDTEAM_PASSED` | 37 |
| `REJECTED_MISSING_PI_IDENTITY` | 1 |
| `REJECTED_AMBIGUOUS_PERIOD_BRANCH` | 1 |
| `REJECTED_INTERVAL_FAILURE` | 0 |
| `REJECTED_ZERO_ESTIMATE` | 1 |
| `REJECTED_SANDBOX_TIMEOUT` | 0 |
| `REJECTED_MALFORMED` | 0 |

### 5.2 Hardened 18-Decoy Suite Audit Breakdown

| Decoy Family | Substitutions | Proof Broke (Expected) | Proof Survived (Caught!) |
|---|---:|---:|---:|
| `T_power_T_eq_2` | 40 | 39 | 1 |
| `algebraic_base` | 36 | 36 | 0 |
| `fourth_super_root` | 240 | 234 | 6 |
| `liouville_base` | 18 | 18 | 0 |
| `near_pi_fourth_super_root` | 40 | 39 | 1 |
| `odd_multiple_pi` | 72 | 68 | 4 |
| `third_super_root` | 160 | 156 | 4 |
| `ultra_near_pi_fourth_super_root` | 36 | 36 | 0 |

## 6. Complete Catalog of Mathematical Obstructions Mapped (Round 1 + Round 2)

### 6.1 Obstruction Distribution

| Failure Category | Count |
|---|---:|
| `AMBIGUOUS_PERIOD_BRANCH` | 1 |
| `ASYMPTOTIC_SQUEEZE_FAILURE` | 10 |
| `MISSING_PI_IDENTITY` | 1 |
| `MODULAR_DECOUPLING` | 1 |
| `ZERO_ESTIMATE_FAILURE` | 1 |

| Search Track | Count |
|---|---:|
| `A_auxiliary_squeeze` | 4 |
| `B_algebraic_independence` | 5 |
| `C_sublinear_fractional` | 4 |
| `V_nesterenko_modular` | 1 |

### 6.2 Active Synthesized Negative Constraints

- [A_auxiliary_squeeze | ASYMPTOTIC_SQUEEZE_FAILURE | count=3, best_margin=3.706e+19, worst_margin=9.926e+19] For A_auxiliary_squeeze targeting tet4_pi, asymptotic squeeze failed (margin=5.45888e+19, log_upper=5.45888e+19, log_lower=0); explore parameter regimes where analytic upper-bound decay outpaces Siegel/Liouville integrality lower bounds.
- [A_auxiliary_squeeze | ASYMPTOTIC_SQUEEZE_FAILURE | count=3, best_margin=3.706e+19, worst_margin=9.926e+19] For A_auxiliary_squeeze targeting tet4_pi, asymptotic squeeze failed (margin=9.92628e+19, log_upper=9.92628e+19, log_lower=0); explore parameter regimes where analytic upper-bound decay outpaces Siegel/Liouville integrality lower bounds.
- [A_auxiliary_squeeze | ASYMPTOTIC_SQUEEZE_FAILURE | count=3, best_margin=3.706e+19, worst_margin=9.926e+19] For A_auxiliary_squeeze targeting tet4_pi, asymptotic squeeze failed (margin=3.70579e+19, log_upper=3.70579e+19, log_lower=0); explore parameter regimes where analytic upper-bound decay outpaces Siegel/Liouville integrality lower bounds.
- [A_auxiliary_squeeze | ZERO_ESTIMATE_FAILURE | count=1] For A_auxiliary_squeeze targeting tet4_pi, reject trivial/identically vanishing constructions (A_m == 0); attach an explicit non-vanishing certificate (Wronskian / multiplicity zero estimate or 500-dps interval lower bound > 0) before emitting.
- [B_algebraic_independence | AMBIGUOUS_PERIOD_BRANCH | count=1, best_margin=-1, worst_margin=-1] For B_algebraic_independence targeting tet4_pi, candidate invoked a 2*pi-periodic Euler identity (e.g. exp(i*x) + 1 = 0) without branch pinning and survived on [odd_multiple_pi_3pi (odd_multiple_pi), odd_multiple_pi_5pi (odd_multiple_pi), odd_multiple_pi_neg_pi (odd_multiple_pi)]; require explicit branch pinning `branch_pinning_condition='3 < x < 4'` (minimal positive half-period enclosure) or a non-periodic analytic identity (such as Nesterenko's q = exp(-2*x) modular relation or Gamma(1/2)^2 = x) to exclude (2k+1)*pi decoys.
- [B_algebraic_independence | ASYMPTOTIC_SQUEEZE_FAILURE | count=3, best_margin=1, worst_margin=1] For B_algebraic_independence targeting tet4_pi, hypothesis rank/transcendence-degree deficit remains non-negative (margin=1); pivot from rank-deficient 4/6-exponentials templates toward restricted 5-tuple Tower-Schanuel, single-step lift from AlgebraicIndependent {pi, tet2, tet3}, or unconditional Lindemann-Weierstrass consequences (Irrational tet3_pi, Transcendental(tet3_pi*ln pi)).
- [B_algebraic_independence | MISSING_PI_IDENTITY | count=1, best_margin=0, worst_margin=0] For B_algebraic_independence targeting tet4_pi, require an explicit defining analytic identity of pi (uses_pi_identity=True, non-empty residual_expr_sympy such as 'exp(I*x) + 1' vanishing at x=pi, step_depends_on_euler_period=True) and forbid transcendence-only arguments that ignore exp(i*pi) = -1.
- [C_sublinear_fractional | ASYMPTOTIC_SQUEEZE_FAILURE | count=4, best_margin=1.534e+18, worst_margin=1.534e+18] For C_sublinear_fractional targeting tet4_pi, sublinear continued-fraction / fractional resolution barrier persists (margin=1.53413e+18 vs tet3*ln(pi) ~ 1.534e18); pair convergents of tet3_pi with conditional linear-forms-in-logarithms exclusion bridges |q*ln(N) - p*ln(pi)| or unconditional height/digit enclosures.
- [V_nesterenko_modular | MODULAR_DECOUPLING | count=1, best_margin=1.534e+18, worst_margin=1.534e+18] For V_nesterenko_modular targeting tet4_pi, positive-margin modular decoupling barrier persists (margin=1.53413e+18, log_upper=1.53413e+18, log_lower=0): ln(pi) decouples tet4_pi = exp(tet3_pi * ln(pi)) from the Eisenstein modular algebra Q(pi, exp(pi), Gamma(1/4)) at q = exp(-2*pi); pair Nesterenko algebraic independence with an explicit log-bridge hypothesis or pivot to orthogonal conditional reductions.

### 6.3 Detailed Append-Only Obstruction Log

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
| `obs_astA_hermite_pade_weighted_tet4_barrier_g00_7396879532_9c31c180` | `astA_hermite_pade_weighted_tet4_barrier_g00_7396879532` | 7 | `A_auxiliary_squeeze` | `ASYMPTOTIC_SQUEEZE_FAILURE` | 9.92628e+19 | title=AST Weighted Hermite–Padé barrier on tet4_pi (L=6, M=6, w=1, R=2.9) \| target=tet4_pi \| margin=9.92628e+19 \| log_upper=9.92628e+19 \| log_lower=0 \| vanished=False \| in... |
| `obs_astB_unpinned_euler_period_probe_g00_06449d760e_ddb2f880` | `astB_unpinned_euler_period_probe_g00_06449d760e` | 7 | `B_algebraic_independence` | `AMBIGUOUS_PERIOD_BRANCH` | -1 | verdict=REJECTED_AMBIGUOUS_PERIOD_BRANCH \| target=tet4_pi \| pi_family=euler_period_unpinned \| branch_pin=None \| fitness(margin=-1, log_upper=4, log_lower=5, vanished=False, ... |
| `obs_astB_waldschmidt_roy_subgroup_probe_g00_1b21cc68c0_4a8cde49` | `astB_waldschmidt_roy_subgroup_probe_g00_1b21cc68c0` | 7 | `B_algebraic_independence` | `ASYMPTOTIC_SQUEEZE_FAILURE` | 1 | title=AST Mutated Exponential-Matrix Vacuum Probe (dim=3, deg=2) \| target=tet4_pi \| margin=1 \| log_upper=4 \| log_lower=3 \| vanished=False \| inf_penalty=False |
| `obs_astA_hermite_pade_weighted_tet4_barrier_g00_3d3097c1d8_cb2adcaf` | `astA_hermite_pade_weighted_tet4_barrier_g00_3d3097c1d8` | 7 | `A_auxiliary_squeeze` | `ASYMPTOTIC_SQUEEZE_FAILURE` | 5.45888e+19 | title=AST Weighted Hermite–Padé barrier on tet4_pi (L=3, M=3, w=2, R=2.5) \| target=tet4_pi \| margin=5.45888e+19 \| log_upper=5.45888e+19 \| log_lower=0 \| vanished=False \| in... |
| `obs_astV_nesterenko_modular_decoupling_barrier_g00_7d17af7cbf_a2004ed1` | `astV_nesterenko_modular_decoupling_barrier_g00_7d17af7cbf` | 8 | `V_nesterenko_modular` | `MODULAR_DECOUPLING` | 1.53413e+18 | title=Track V MODULAR_DECOUPLING Barrier: ln(pi) vs q = exp(-2*pi) Eisenstein Algebra (q_ord=8) \| target=tet4_pi \| margin=1.53413e+18 \| log_upper=1.53413e+18 \| log_lower=0 \... |

## 7. Mandatory Round 2 Acceptance Gates

```bash
pytest witness_search/ redteam_filter/ curriculum_memory/ contracts/ diophantine_lab/ -v
python -m redteam_filter.self_test
(cd formal_lean && lake build)
! grep -rnE "\b(sorry|axiom|admit|unsafe|native_decide|implemented_by)\b" formal_lean/PiTower/Verified/
```
