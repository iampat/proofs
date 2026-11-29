# Moonshot Track R6.M3b: Beyond Lock 1B & Lock 4A/4B — Conjecture Taxonomy, Universal Lock 4C, and `GaGm3` Stage-2B Analysis

- **Track / Mission:** `R6.M3b` (`pitower/purposes_round6.md`, Missions M1–M3; **100% Moonshot Scope, 0% classical side tracks**)
- **Date (`O5` Dated Check):** `2026-11-29`
- **Worktree / Base Commit:** Branch `t3/moonshot-beyond-lock4-probe` (base HEAD `1dbd788`)
- **Primary Artifacts:**
  - Probe: [`moonshot_beyond_lock4_probe.py`](file:///Users/ali/workspace/iampat/proofs/pitower/prm_search/moonshot_beyond_lock4_probe.py)
  - Unit Tests: [`test_moonshot_beyond_lock4.py`](file:///Users/ali/workspace/iampat/proofs/pitower/prm_search/test_moonshot_beyond_lock4.py)
- **Verification Commands:**
  - `/Users/ali/workspace/iampat/proofs/pitower/.venv/bin/pytest pitower/prm_search/test_moonshot_beyond_lock4.py -v` (`14 passed`, `< 4s`)
  - `cd pitower && PYTHONPATH=. /Users/ali/workspace/iampat/proofs/pitower/.venv/bin/python -m prm_search.moonshot_beyond_lock4_probe` (`elapsed_seconds < 3s`)
- **Evidence Tags (`O5`):** `[LEAN4-VERIFIED]` (already proved in worktree Lean modules), `[SYMBOLIC / QQ-REG-REP]` (exact SymPy + `DomainMatrix(..., QQ)` regular representation), `[SVD-120DPS]` (row-normalized 120-digit `mpmath` singular values), `[CLOSURE-PLAN]` (formalization blueprint).

---

## Executive Summary

1. **Mission 1 (`Lock 1C` Conjecture Taxonomy):** Every Baker–Waldschmidt–Roy linear-independence, matrix-rank, and $\overline{\mathbb{Q}}$-point subgroup conjecture tested in Waldschmidt (2000, Ch. 11–14) and Roy (1992–2012) — specifically **Ordinary 4E (`VACUOUS`)**, **Strong 4E / 5E / 6E**, **Roy's Structural Rank (`rk(M) = r_str(M)`)**, **Sharp Rank `dl/(d+l)`**, **Wüstholz Analytic Subgroup Theorem with Multiplicities (`Qbar`-defined `T_e phi`)**, and **Non-`Qbar`-defined `T_e phi` on `Qbar`-points** — **HOLDS inside Lock 1 (`δ = 1`)** `[LEAN4-VERIFIED]` + `[SYMBOLIC / QQ-REG-REP]`. Consequently, **none of them can refute `π^π ∈ ℚ`, `2^{2^{√2}} ∈ ℚ`, `^4(22/7) ∈ ℤ`, or `^4 π ∈ ℤ`**. The **only** named mechanism in this landscape that refutes Lock 1 is **Roy (2001) / Pointwise Schanuel with Rule A2 dropped (`trdeg ≤ k < rk_ℚ`)**, requiring minimal lattice rank `(d_0, d_1, m, l) = (1, 1, 1, 3)` (`(3, 3, 1)` single-point form, total dim `6`) for height-2 and rational-base height-4 targets, and `(1, 1, 1, 5)` (`(5, 5, 1)` single-point form, total dim `10 > 6`) for `^4 π`.
2. **Mission 2 (`Universal Lock 4C` Across $\mathbb{G}_a^{d_0} \times \mathbb{G}_m^{d_1}$, $d_0 + d_1 \le 6$):** Using exact $\mathbb{Q}$-vector-space regular representation (`_RegularAlgField` backed by `sympy.polys.matrices.DomainMatrix` over `QQ`) across all **27 `(d_0, d_1)` dimension pairs**, **74 `(d_0, d_1, m)` triples (`1 ≤ m ≤ 3`)**, and **573 group-subalgebra instances** built from `π^π`, `2^{2^{√2}}`, and `^4(22/7)`, **0 counterexamples** exist `[SYMBOLIC / QQ-REG-REP]`. Whenever both **Rule A1** ($\overline{\mathbb{Q}}$-defined Lie subalgebra $W$) and **Rule A2** ($\phi(\Gamma) \subseteq G(\overline{\mathbb{Q}})$) hold, `(AIL)` forces $H_a x_s = 0$ and $H_m Q_s = 0$ independently, trapping $\phi(\Gamma) \subseteq H_{\text{sub}}(\overline{\mathbb{Q}})$ with $\operatorname{Lie}(H_{\text{sub}}) \subseteq W$.
3. **Mission 3 (`Stage-2B` Obstruction & Chardin–Philippon Check for `GaGm3ZeroEstimateOnScaleStatement`):**
   - Naive `Res_{X_0}(P, D_W P)` elimination fails cleanly: vanishing order along $D_W$ drops $T \to T - 1$ (`{1: 0, 2: 1, 3: 2}` verified symbolically), while degree squares to $2 D_0 D_1 \sim 2 N^{25} \gg S^2 = N^{22}$ (requiring grid $N^{50}$, or $N^{100}$ iterated).
   - Across **all 10 Philippon (1986) subgroup regimes** $H = H_a \times H_m \le \mathbb{G}_a \times \mathbb{G}_m^3$ on $(D_0, D_1, T, S) = (N^{18}, N^7, N^{18}, N^{11})$, **every subgroup passes with exponent slack $\ge +1$**: tightest is `{0} × {1}` (`T S^2 = N^40 > D_0 D_1^3 = N^39`, slack `+1`); `{0} × G_2` under torsion drops orbit rank to `1` yet preserves `T` (`T S = N^29 > D_0 D_1 = N^25`, slack `+4`); `G_a × G_2` passes both with $n_3 \ne 0$ even under full lattice collapse (`T = N^18 > D_1 = N^7`, slack `+11`) and with $n_3 = 0$ via $\mathbb{Q} + \mathbb{Q}\tau$ independence (`S = N^11 > D_1 = N^7`, slack `+4`).
   - Concrete **bigraded Chardin (1989) / Philippon (1986) Hilbert-function descent on $\mathbb{P}^1 \times \mathbb{P}^3$** closes `GaGm3ZeroEstimateOnScaleStatement` in Lean 4 using `Ideal.minimalPrimes` and `Submodule.finrank` `[CLOSURE-PLAN]`.

---

## Mission 1 — `Lock 1C` Conjecture Taxonomy

### 1.1 Explicit Defect-1 Lock-1 Countermodels (`verify_lock1_explicit_models`)

All five explicit models maintain exact $\delta(D_0) = \dim_{\mathbb{Q}}(D_0) - \operatorname{trdeg}_{\overline{\mathbb{Q}}}(D_0, E(D_0)) = 1$, non-negative predimension $\delta(V) \ge 0$ on proper subspaces, `(AIL)`, and `(LW_{\overline{\mathbb{Q}}})` `[SYMBOLIC / QQ-REG-REP]` + `[LEAN4-VERIFIED]` (`MoonshotFourExpAndTowerReductions.lean`):

| Model ID | Target Equation | $\dim_{\mathbb{Q}}(D_0)$ | $\operatorname{trdeg}$ | Defect $\delta$ | Zero-Defect Cutoff | Cyclic Kernel | `(AIL)` Holds |
|---|---|---:|---:|---:|---:|---|---|
| `h2_pi_pow_pi` | $\pi_K^{\pi_K} = N$ | 3 | 2 | 1 | 2 | `False` | `True` |
| `h4_tet4_pi` | ${}^4 \pi_K = N$ | 5 | 4 | 1 | 4 | `True` | `True` |
| `R4_1b_tet4_22_div_7` | ${}^4_\lambda(22/7) = N$ | 3 | 2 | 1 | 2 | `True` | `True` |
| `s2_alg_base_sqrt3` | ${}^3_\ell(\sqrt{3}) = 2$ | 3 | 2 | 1 | 2 | `False` | `True` |
| `two_two_sqrt2` | $2^{2^{\sqrt{2}}} = N$ | 3 | 2 | 1 | 2 | `False` | `True` |

Galois conjugation cross-check (`analyze_galois_torus_case(22, 7, prime_split=True)`): core defect `= 1`, non-smooth defect `= 1`, all-branch defect `= 1` (`core_dim = 3`, `core_trdeg = 2`).

### 1.2 Canonical $2 \times 2$ Rank Matrices & O3 Control (`audit_canonical_rank_matrices`)

| Matrix ID | Assumption | Entries | All in $\widetilde{\mathcal{L}}$? | $\operatorname{rk}_K(M)$ | $r_{\text{str}}(M)$ | $\frac{dl}{d+l}$ | $\overline{\mathbb{Q}}$-Col Rank | $\mathbb{Q}$-Col Rank | Violates Strong4EFull? |
|---|---|---|---|---:|---:|---:|---:|---:|---|
| `M_pi_pow_pi` | $\pi^\pi = p/q$ | $\begin{pmatrix}\log\pi & i \\ \pi\log\pi & i\pi\end{pmatrix}$ | `False` ($\log\pi \notin \widetilde{\mathcal{L}}$) | 1 | 2 *(if free)* | 1 | 1 | 2 | `False` |
| `M_two_two_sqrt2` | $2^{2^{\sqrt{2}}} = p/q$ | $\begin{pmatrix}\log 2 & \sqrt{2}\log 2 \\ 2^{\sqrt{2}}\log 2 & \sqrt{2}\,2^{\sqrt{2}}\log 2\end{pmatrix}$ | `True` | 1 | 1 | 1 | 1 | 2 | `False` |
| `M_tet4_22_div_7` | ${}^4(22/7) = N$ | $\begin{pmatrix}\log(22/7) & \beta\log(22/7) \\ \log N & \beta\log N\end{pmatrix}$ | `True` | 1 | 1 | 1 | 1 | 2 | `False` |
| `M_s2_sqrt3` | ${}^3_\ell\sqrt{3} = 2$ | $\begin{pmatrix}\ell & \sqrt{3}\ell \\ \log 2 & \sqrt{3}\log 2\end{pmatrix}$ | `True` | 1 | 1 | 1 | 1 | 2 | `False` |
| `O3_control_ail_violation` | AIL broken ($u_2 = u_1^2$) | $\begin{pmatrix}1 & u_1 \\ u_1 & u_2\end{pmatrix}$ | `True` | 1 | 2 | 1 | 1 | 2 | **`True`** |

*(On `M_tet4_22_div_7`, even the $2 \times 8$ Galois-conjugate matrix extending $\beta$ by $\zeta_7^j \beta_0$ has exact rank $1$ over $\overline{\mathbb{Q}}(X_1, X_2)$ because every column is a $\overline{\mathbb{Q}}$-scalar multiple of column 1.)*

### 1.3 Definitive Conjecture Taxonomy Truth Table (`build_conjecture_taxonomy_table`)

| Conjecture ID | Literature Reference | $\pi^\pi$ | $2^{2^{\sqrt{2}}}$ | ${}^4(22/7)$ | ${}^4\pi$ | Governed by `(AIL)`? | Minimal Escape `(d_0, d_1, m)` / Lattice |
|---|---|---:|---:|---:|---:|---|---|
| `4E` | Alaoglu–Erdős / Lang / Waldschmidt Ch. 1, 11 | `VACUOUS` | `VACUOUS` | `VACUOUS` | `VACUOUS` | `True` | — |
| `Strong4E` | Roy (1992); Waldschmidt Conj. 1.13 & 11.17 | `HOLDS_IN_LOCK_1` | `HOLDS_IN_LOCK_1` | `HOLDS_IN_LOCK_1` | `HOLDS_IN_LOCK_1` | `True` | — |
| `Strong5E` | Waldschmidt (1988, 2000 Ch. 11) | `HOLDS_IN_LOCK_1` | `HOLDS_IN_LOCK_1` | `HOLDS_IN_LOCK_1` | `HOLDS_IN_LOCK_1` | `True` | — |
| `Strong6E` | Roy (1992, Cor. 2); Waldschmidt Cor. 11.16 | `HOLDS_IN_LOCK_1` | `HOLDS_IN_LOCK_1` | `HOLDS_IN_LOCK_1` | `HOLDS_IN_LOCK_1` | `True` | — |
| `RoyStructuralRank` | Roy (1992, 2001); Waldschmidt Sec. 12.4 | `HOLDS_IN_LOCK_1` | `HOLDS_IN_LOCK_1` | `HOLDS_IN_LOCK_1` | `HOLDS_IN_LOCK_1` | `True` | — |
| `SharpRankBound_dl_d_plus_l` | Waldschmidt Thm 11.15; Diaz (1989) | `HOLDS_IN_LOCK_1` | `HOLDS_IN_LOCK_1` | `HOLDS_IN_LOCK_1` | `HOLDS_IN_LOCK_1` | `True` | — |
| `AnalyticSubgroupMult_QbarLie` | Wüstholz (1989); Waldschmidt Ch. 11 (A1+A2) | `HOLDS_IN_LOCK_1` | `HOLDS_IN_LOCK_1` | `HOLDS_IN_LOCK_1` | `HOLDS_IN_LOCK_1` | `True` | — |
| `AnalyticSubgroup_NonQbarLie_RuleA2` | Roy–Waldschmidt (1997); Caveny–Tubbs (2010) | `HOLDS_IN_LOCK_1` | `HOLDS_IN_LOCK_1` | `HOLDS_IN_LOCK_1` | `HOLDS_IN_LOCK_1` | `True` | — |
| **`Roy2001_SchanuelSubgroup_SmallTrdeg`** | **Roy (2001, Acta Arith. 97); Waldschmidt Ch. 15** | **`REFUTES_LOCK_1`** | **`REFUTES_LOCK_1`** | **`REFUTES_LOCK_1`** | **`REFUTES_LOCK_1`** | **`False`** | **`(3, 3, 1)`** *(or `(5, 5, 1)` for ${}^4\pi$)*; lattice **`(1, 1, 1, 3)`** *(or `l=5`)* |

---

## Mission 2 — Universal Lock 4C Across $G = \mathbb{G}_a^{d_0} \times \mathbb{G}_m^{d_1}$ (`d_0 + d_1 ≤ 6`, `1 ≤ m ≤ 3`)

### 2.1 Structural Proof of Universal Lock 4C `[SYMBOLIC / QQ-REG-REP]`

Let $G = \mathbb{G}_a^{d_0} \times \mathbb{G}_m^{d_1}$ and let $\phi : \mathbb{C}^m \to G(\mathbb{C})$ and $\Gamma \subseteq K^m$ satisfy:
- **Rule A1 ($\overline{\mathbb{Q}}$-defined Lie subalgebra):** $W = d\phi_0(K^m) = \ker(H_a \mid H_m) \subseteq K^{d_0 + d_1}$ for a $\overline{\mathbb{Q}}$-matrix $(H_a \mid H_m)$.
- **Rule A2 ($\overline{\mathbb{Q}}$-valued lattice):** $\phi(\Gamma) \subseteq G(\overline{\mathbb{Q}})$, so $d\phi_0(\gamma_s) = (x_s, Q_s u)$ with $x_s \in \overline{\mathbb{Q}}^{d_0}$, $u = (u_1, \dots, u_r)^T \in \mathcal{L}(K)^r$ a $\mathbb{Q}$-basis, and $Q_s \in \mathbb{Q}^{d_1 \times r}$.

Under `(AIL)` (`SatisfiesAIL K E`), $\{1, u_1, \dots, u_r\}$ is $\overline{\mathbb{Q}}$-linearly independent. Consequently, $H_a x_s + H_m Q_s u = 0$ splits identically into:
$$H_a x_s = 0 \quad\text{and}\quad H_m Q_s = 0 \quad (\text{hence } Q_s \text{ columns lie in } \ker_{\mathbb{Q}}(H_m)).$$
Defining $W_a = \ker_{\overline{\mathbb{Q}}}(H_a)$ and the subtorus $T \le \mathbb{G}_m^{d_1}$ with $\operatorname{Lie}(T) = \operatorname{span}_K(\ker_{\mathbb{Q}}(H_m))$, the algebraic subgroup $H_{\text{sub}} = W_a \times T \le G$ satisfies $\operatorname{Lie}(H_{\text{sub}}) \subseteq W$, $\phi(\Gamma) \subseteq H_{\text{sub}}(\overline{\mathbb{Q}})$, and $\operatorname{trdeg}_{\overline{\mathbb{Q}}}(K(\Gamma)) = \operatorname{rk}_{\mathbb{Q}}(\Gamma)$ automatically in every Lock-1 model.

### 2.2 Exhaustive Scan & O3 Positive Controls (`scan_all_groups_universal_lock_4c`)

Implemented via `_RegularAlgField` (`DomainMatrix(..., QQ)` regular representation; setup `0.16s` inside `pytest`):
- **Dimension pairs scanned:** `27` (`1 ≤ d_0 + d_1 ≤ 6`)
- **`(d_0, d_1, m)` triples scanned:** `74` (`1 ≤ m ≤ min(3, d_0 + d_1)`)
- **Explicit Lie-subalgebra / target instances verified:** `573` across `pi_pow_pi`, `two_two_sqrt2`, and `tet4_22_div_7`
- **Counterexamples found:** `0` (`universal_lock_4c_holds: True`)

**O3 Positive Controls:**

| Control ID | Group `(d_0, d_1, m)` | Rule A1? | Rule A2? | $\dim H_{\text{sub}}$ `(a, m)` | $\operatorname{rk}_{\mathbb{Q}}(\Gamma)$ | Governed by `(AIL)`? | Escapes Lock 1? |
|---|---|---|---:|---|---|---:|---:|
| `O3_HermiteLindemann_GaGm` | `(1, 1, 1)` | `True` | `True` | `(0, 0)` | 0 | `True` | `False` |
| `O3_GelfondSchneider_Gm2` | `(0, 2, 1)` | `True` | `True` | `(0, 0)` | 0 | `True` | `False` |
| `O3_FiveExponentials_GaGm3_RuleA1_partial` | `(1, 3, 2)` | `False` *(1D `W^-` only)* | `True` | `(0, 0)` | 2 | `True` | `False` |
| **`O3_Schanuel_n3_GaGm_RuleA2_dropped`** | `(1, 1, 1)` | `True` | **`False`** | `(0, 0)` | 3 | **`False`** | **`True`** |

*(Plus custom coupled `(d_0=2, d_1=3, m=3)` control over $\mathbb{Q}(\sqrt{3}, \beta_{22/7})$ and degree-28 $\mathbb{Q}(i, \sqrt{2}, \beta_{22/7})$ exact rational-nullspace check.)*

---

## Mission 3 — Stage-2B Obstruction & Chardin–Philippon Check for `GaGm3ZeroEstimateOnScaleStatement`

Scale under analysis (`ZeroEstimateGaGm3TwoVar.lean`): $(D_0, D_1, T, S) = (N^{18}, N^7, N^{18}, N^{11})$, $G = \mathbb{G}_a \times \mathbb{G}_m^3$, $v_W = (1, 0, 0, -\gamma)$.

### 3.1 `D_W` Coprimality & Global Resultant Failure (`verify_dw_coprimality_and_resultant_drop`)

- **Darboux eigenvalue & coprimality `[SYMBOLIC / QQ-REG-REP]`:** On $\mathbb{C}[X_0, X_1, X_2, X_3]$, $D_W(Q(X_1, X_2) X_3^j) = (-\gamma j) Q(X_1, X_2) X_3^j$, and $P \mid D_W P \implies \deg_{X_0}(P) = 0$ (verified symbolically via `sp.Poly` leading-coefficient matching). Hence every irreducible $X_0$-dependent factor $P$ is coprime to $D_W P$.
- **Exact `Res_{X_0}(P, D_W P)` order drop & degree blowup:** On a generic quadratic $(2, 1)$ polynomial vanishing to order $T \in \{1, 2, 3\}$ at $(1, 2, 3, 5)$ along $D_W$, $\operatorname{ord}_{D_W}\operatorname{Res}_{X_0}(P, D_W P) = T - 1$ (`{1: 0, 2: 1, 3: 2}`). On scale $(N^{18}, N^7, N^{18}, N^{11})$, eliminating $X_0$ produces a pure-torus polynomial of degree $2 D_0 D_1 \sim 2 N^{25}$ needing grid $S^2 > 4 N^{50}$ vs available $S^2 = N^{22}$ (and iterated elimination needs $N^{100}$).

### 3.2 Complete 10-Regime Philippon (1986) Subgroup Table (`build_philippon_subgroup_table`)

| Subgroup ID | $H = H_a \times H_m$ | $(\text{codim}_a, \text{codim}_m)$ | $v_W \in \operatorname{Lie}(H)$? | $m_W$ | Min Orbit Rank | Asymptotic LHS | $\exp_N$ LHS | Asymptotic Hilbert RHS | $\exp_N$ RHS | Slack |
|---|---|---|---:|---:|---:|---|---:|---|---:|---:|
| `H_0_0_trivial` | $\{0\} \times \{1\}$ | `(1, 3)` | `False` | 1 | 2 | $T S^2$ | **40** | $D_0 D_1^3$ | **39** | **+1** |
| `H_0_1_point_x_G1` | $\{0\} \times G_1$ | `(1, 2)` | `False` | 1 | 2 | $T S^2$ | 40 | $D_0 D_1^2$ | 32 | +8 |
| `H_0_2_point_x_G2_nontorsion` | $\{0\} \times G_2$ (non-torsion) | `(1, 1)` | `False` | 1 | 2 | $T S^2$ | 40 | $D_0 D_1$ | 25 | +15 |
| **`H_0_2_point_x_G2_torsion`** | $\{0\} \times G_2$ (torsion, e.g. $e^{\gamma\tau}=\pm 1$) | `(1, 1)` | `False` | 1 | **1** | **$T S$** | **29** | **$D_0 D_1$** | **25** | **+4** |
| `H_0_3_point_x_Gm3` | $\{0\} \times \mathbb{G}_m^3$ | `(1, 0)` | `False` | 1 | 1 | $T S$ | 29 | $D_0$ | 18 | +11 |
| `H_1_0_Ga_x_1` | $\mathbb{G}_a \times \{1\}$ | `(0, 3)` | `False` | 1 | 2 | $T S^2$ | 40 | $D_1^3$ | 21 | +19 |
| `H_1_1_Ga_x_G1_transverse` | $\mathbb{G}_a \times G_1$ ($n_3 \ne 0$) | `(0, 2)` | `False` | 1 | 1 | $T S$ | 29 | $D_1^2$ | 14 | +15 |
| `H_1_1_Ga_x_G1_W_invariant` | $\mathbb{G}_a \times \{1\}\times\{1\}\times\mathbb{G}_m$ | `(0, 2)` | **`True`** | 0 | 2 | $S^2$ | 22 | $D_1^2$ | 14 | +8 |
| **`H_1_2_Ga_x_G2_transverse`** | $\mathbb{G}_a \times G_2$ ($n_3 \ne 0$, collapsed) | `(0, 1)` | `False` | 1 | **0** | **$T$** | **18** | **$D_1$** | **7** | **+11** |
| **`H_1_2_Ga_x_G2_W_invariant`** | $\mathbb{G}_a \times G_2$ ($n_3 = 0$) | `(0, 1)` | **`True`** | 0 | **1** | **$S$** | **11** | **$D_1$** | **7** | **+4** |

### 3.3 High-Precision `120-dps` Row-Normalized SVD Controls (`run_small_degree_zero_estimate_benchmarks`) `[SVD-120DPS]`

Verified strictly outside Part 2's `(D_0+1)(D_1+1) ≤ T` ODE regime (`dps = 120`, Euclidean row normalization):

- **Positive Controls (`full_row_rank = True`, threshold `1e-40`):**
  - `log2_log3_1_sqrt2_at_1_1_2_4` (`16 × 32`): $\sigma_{\max} = 3.317$, $\sigma_{\min} = 3.355 \times 10^{-4}$, $\kappa = 9.885 \times 10^3$
  - `pi_data_at_1_1_3_4` (`16 × 48`): $\sigma_{\max} = 3.096$, $\sigma_{\min} = 1.836 \times 10^{-18}$, $\kappa = 1.686 \times 10^{18}$
  - `pi_data_at_2_1_3_5` (`24 × 75`): $\sigma_{\max} = 3.754$, $\sigma_{\min} = 8.546 \times 10^{-20}$, $\kappa = 4.393 \times 10^{19}$
  - `generic_nontorsion_at_0_2_1_6` (`27 × 36`): $\sigma_{\max} = 4.882$, $\sigma_{\min} = 1.961 \times 10^{-11}$, $\kappa = 2.489 \times 10^{11}$
- **O3 Degeneracy / Torsion Controls (`num_cols ≥ num_rows`, `full_row_rank = False`):**
  - `tau_zero_1_1_2_3` (`16 × 18`): $\sigma_{\min} = 0.0$
  - `ab_zero_1_1_2_3` (`16 × 18`): $\sigma_{\min} = 0.0$
  - `hl_dependent_triple_2_1_2_4` (`24 × 32`): $\sigma_{\min} = 4.785 \times 10^{-122}$ ($\kappa = 6.239 \times 10^{121}$)
  - `pi_torsion_D1_2_T_1_S_6` (`27 × 36`, exact same shape as `generic_nontorsion_at_0_2_1_6`): $\sigma_{\min} = 2.367 \times 10^{-219}$ ($\kappa = 2.074 \times 10^{219}$), explicitly confirming `o3_torsion_kills_T_eq_one` via $X_3^2 - 1 = 0$.

*(Note also an exact finite-scale obstruction discovered during SVD probing on `π`-data at `(0, 2, 2, 4)`: $Q_1(X_1, X_2)(X_3 - 1)^2$ vanishes to order $T=2$ on $4 \times 4$ grid points using $\le 8 < (D_1+1)^2 = 9$ odd-$k_2$ fibers — ruled out asymptotically by $C(D_1+1) \le S$ and at `S = 6`.)*

### 3.4 Lean 4 Closure Blueprint for `GaGm3ZeroEstimateOnScaleStatement` `[CLOSURE-PLAN]`

1. Elementary resultant chains cannot close `GaGm3ZeroEstimateOnScaleStatement` (`N^{50} \gg N^{22}`).
2. Concrete **bigraded Chardin (1989) / Philippon (1986) Hilbert-function descent on $\mathbb{P}^1 \times \mathbb{P}^3$** closes it directly in Lean 4 without scheme-theoretic Hilbert–Samuel machinery:
   - Induct on codimension `c = 0..4` over ideals generated along the `D_W`-derivation chain using `Ideal.minimalPrimes` (already in Mathlib) and `Submodule.finrank` for bigraded dimensions $\dim_{\mathbb{C}}(S/I)_{(u,v)}$.
   - Separate irreducible components via `GaGm3TorusAndSubgroupZeroEstimate.lean` (Section 10 `dW_stable_prime_ideal` & `exists_gridPoint_ne_zero_of_dW_stable`): either a component translates along $v_W$ ($m_W = 1$ preserving $T$) or is $D_W$-stable ($H = \mathbb{G}_a \times H_m$ falling into the 10-case subgroup table above).
   - Compare summed bigraded multiplicities against the 4 explicit inequalities in `params_zeroEstimate_conditions` (`C(D_0+1)(D_1+1)^3 \le T S^2`, `C(D_0+1)(D_1+1) \le T S`, `C(D_1+1) \le T`, `C(D_1+1) \le S`), covering all 10 subgroup regimes with positive exponent slack $\ge +1$.
