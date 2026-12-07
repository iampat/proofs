# Round 8 decoy-break table (built 2026-12-07 for Round 9)

Source: `round8_swarm/eval_log.jsonl`, fields `decoy_broken` and `controls_passed`, recorded by the Round 8 archive scorer. Entries with no decoy broken are omitted (220 of 253). LLM-audited (unrefereed): the scorer's decoy labels were set by the workers' own probes.

Columns: algebraic decoys are Lock 1 and other exponential-field models; analytic decoys are $E_{(\alpha)}$ and real super-roots.

| Wave | Entry | Track | Bucket | Decoys broken | Algebraic | Analytic | Controls passed |
|---|---|---|---|---|---|---|---|
| 1 | `w1_a1_subspace_schanuel` | A_tet4_pi | 2 | `Lock1_T4_2` | yes |  | True |
| 1 | `w1_a2_non_schanuel_reduction` | A_tet4_pi | 2 | `E_alpha`, `t_N_outside_window` |  | yes | True |
| 1 | `w1_a3_exp_deriv_pinning` | A_tet4_pi | 2 | `E_alpha` |  | yes | True |
| 1 | `w1_b1_t2_backward_lean` | B_cousins | 2 | `base_2_65536` |  |  | True |
| 1 | `w1_b2_pipi_backward_lean` | B_cousins | 2 | `base_2` |  |  | True |
| 1 | `w1_a4_integral_residue_probe` | A_tet4_pi | 1 | `E_alpha_t10` |  | yes | True |
| 2 | `w2_a1_ipi_necessity_and_weakening` | A_tet4_pi | 2 | `Lock1_T4_2`, `tet2_rational_model`, `tet3_algebraic_model` | yes |  | True |
| 2 | `w2_a2_n6_mellin_pin` | A_tet4_pi | 2 | `E_alpha`, `superRoot4_two` |  | yes | True |
| 2 | `w2_b1_t2_padic_cliff` | B_cousins | 2 | `base_2_65536`, `rat_9_over_4` |  |  | True |
| 2 | `w2_b2_twosqrt2_sixexp` | B_cousins | 2 | `u_log2_6_decoy` |  |  | True |
| 2 | `w2_a3_borel_coupling_probe` | A_tet4_pi | 1 | `t_2`, `t_3`, `t_10`, `E_alpha_t10` |  | yes | True |
| 3 | `w3_a1_pure_relative_and_classical` | A_tet4_pi | 2 | `Lock1_T4_2`, `degenerate_w3_span_model`, `delta_minus_two_sqrt2_sqrt3_model` | yes |  | True |
| 3 | `w3_a2_tower_fixedpoint_barrier` | A_tet4_pi | 2 | `E_alpha`, `base_2`, `base_3` |  | yes | True |
| 3 | `w3_a3_tet4_int_consequences` | A_tet4_pi | 2 | `base_2_65536`, `fake_pi_two_rpow_inv_sqrt2` |  |  | True |
| 3 | `w3_a6_tower_gen_identities` | A_tet4_pi | 2 | `E_alpha` |  | yes | True |
| 3 | `w3_b1_twosqrt2_trdeg2_family` | B_cousins | 2 | `u_log2_6_decoy` |  |  | True |
| 3 | `w3_b2_pipi_sixexp_and_ipi` | B_cousins | 2 | `decoy_r0_pow_r0_eq_36` |  |  | True |
| 4 | `w4_a1_pure_gm54_tet4_tower` | A_tet4_pi | 2 | `base_2_65536` |  |  | True |
| 4 | `w4_a2_weakening_lattice_tet4` | A_tet4_pi | 2 | `Lock1_T4_2`, `degenerate_w3_span_model`, `ell_eq_pi_model` | yes |  | True |
| 4 | `w4_a6_height_k_duality` | A_tet4_pi | 2 | `superRoot3_two`, `superRoot2_two` |  | yes | True |
| 4 | `w4_b1_pure_gm54_twosqrt2` | B_cousins | 2 | `u_eq_two_decoy` |  |  | True |
| 4 | `w4_b2_t2_duality_and_barriers` | B_cousins | 2 | `base_2`, `Lock1_t2_rank2` | yes |  | True |
| 4 | `w4_b3_pipi_relative_and_barriers` | B_cousins | 2 | `base_2`, `ell_eq_pi_model` | yes |  | True |
| 4 | `w4_b6_shell_thron_bounds` | B_cousins | 2 | `sqrt_two_k5` |  |  | True |
| 5 | `w5_a1_functional_ax_schanuel` | A_tet4_pi | 2 | `f1_sq_dep_control`, `I_mul_pi_spec_drop` |  |  | True |
| 5 | `w5_a2_unified_pure_gm54_engine` | A_tet4_pi | 2 | `theta_eq_two_control` |  |  | True |
| 5 | `w5_a3_non_holonomic_barrier` | A_tet4_pi | 2 | `holonomic_f1_control` |  |  | True |
| 5 | `w5_a6_height23_superroot_class` | A_tet4_pi | 2 | `N4_N27_N16_int_controls` |  |  | True |
| 5 | `w5_b1_t2_general_and_lock3` | B_cousins | 2 | `base_2_65536`, `Lock3_same_field_shear` | yes |  | True |
| 5 | `w5_b2_quad_conjugate_and_func_indep` | B_cousins | 2 | `d_eq_4_square_control`, `Lock1_2pow2sqrt2_eq_6` | yes |  | True |
| 5 | `w5_b3_pipi_func_indep_and_nonholonomic` | B_cousins | 2 | `base_2_int_control`, `holonomic_exp_control` |  |  | True |
| 5 | `w5_b6_cousin_nonint_brackets` | B_cousins | 2 | `base_2_int_control` |  |  | True |
| 6 | `w6_a1` | A_tet4_pi | 2 | `t_2`, `t_3`, `t_10` |  | yes | True |

**Entries breaking an algebraic and an analytic decoy together: 0.**

- The super-roots broken are far ones ($t_2$, $t_3$, $t_{10}$, or $t_N$ outside the window of the nearest one), never the nearest super-root $t_{N_0}$, which agrees with $\pi$ to about $6.6 \times 10^{17}$ digits.
- Entries that broke a Lock 1 model are conditional reductions or algebraic audits; entries that broke $E_{(\alpha)}$ are analytic pinnings that also hold at $t_{N_0}$ to all checkable precision.
