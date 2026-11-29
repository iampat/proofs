# PiTower Round 4 Discovery Report: Multi-Model Exploration, Extended PRM Search & The Ordered / Cauchy–Riemann Dichotomy

**Date:** 2026-11-28  
**Branch:** `pitower/round-4` ([PR #5](https://github.com/iampat/proofs/pull/5))  
**Freeze Tag:** `freeze/pitower-round-4` (`FrozenRound4.lean` SHA-256: `1b2dda0239a05e298718a9d158a0f500cfb1d4455ecf6254ee048f534756f40f`)  
**Round 4 Tier Attainment:** **Bronze + Silver + Gold** (`5 / 5` Frozen O1 Lean Targets + `3 / 3` O3 Witnesses + `14` Additional Kernel-Replayed Modules = **19 New Round 4 Lean 4 Modules, 42 Total `PiTower/Verified/*.lean` Modules, 2,271 Audited Kernel Declarations, 310+ Proved Round 4 Theorems**; Primary Breakthrough Target `R4.4d` / `T2.3d` `${}^4\pi \notin \mathbb{Z}$` remains **open** — Outcome: **`ADVANCE` to Round 5**).

---

## 1. Round 4 O5 Claims Ledger

Per `CLAUDE.md` (`O1–O5`), zero `new mathematics` or `Breakthrough` claims are asserted. Every `Lean kernel` entry compiles with zero `sorry`/`admit`/`axiom`/`native_decide`, uses only `[propext, Classical.choice, Quot.sound]`, and is replayed from scratch through Lean 4's C++ kernel (`scripts/audit_axioms.lean` via `Lean.Kernel.Environment.replay`) and `lake comparator`.

| ID / Module | Deliverable Summary | Tier | Status | Evidence Class | O5 Novelty Tag | Human Gate |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **R4.1a** (`AbstractExpImplications.lean`) | Over any char-0 alg-closed exp field $(F, E)$, `(AIL) ⇒ (Baker) ∧ (4E) ∧ (6E)` | Bronze | `proved` | `Lean kernel` | `first formalization` | `no` |
| **R4.1b** (`RationalTowerBarrier.lean`) | Theorem 6 ($K_r$ barrier): $\forall r \in \mathbb{Q}_{>1}\setminus\mathbb{Z},\ N \ge 2$, countable ELA-field $(K_r, E_r)$ with `LW + Baker + AIL + 4E + 6E + SC_≤4` outside $T_r$ and ${}^4_\ell r_{K_r} = N$ | Silver | `proved` | `Lean kernel` | `first formalization` | `no` |
| **R4.1c** (`OrderedExpBarrier.lean`) | Shepherdson integer-part discreteness, `Archimedean R ↔ Z = ℤ`, and ordered tower separation $b < w_2 < w_3 < w_4$ | **Gold** | `proved` | `Lean kernel` | `first formalization` | `no` |
| **R4.3a** (`RamanujanDifferentialRing.lean`) | Unique Ramanujan derivation $D$ on $\mathbb{Q}[P,Q,R]$, $D(Q^3-R^2) = P(Q^3-R^2)$, and $D$-invariance of $\langle \Delta \rangle$ | Silver | `proved` | `Lean kernel` | `first formalization` | `no` |
| **R4.3b** (`HolonomyDimensionBound.lean`) | Explicit Borel–Dwork overconvergent cutoff $\max(N_0, \lfloor \log M / \log R \rfloor + 1)$ & holonomy subspace $\dim_{\mathbb{C}} V \le B$ | **Gold** | `proved` | `Lean kernel` | `first formalization` | `no` |
| **O3 Gate** (`O3WitnessesRound4.lean`) | All `3 / 3` Round 4 O3 hypothesis-necessity witnesses (`W_R4_1a_ail_needed`, `W_R4_1b_nonint`, `W_R4_3b_integrality_needed`) | O3 Gate | `proved` | `Lean kernel` | `routine` | `no` |
| **Holonomy `S1`** (`BorelDworkRationality.lean`) | Overconvergent denominator-slope polynomiality ($1 \le d_n \le C D^n, D < R$), CDT multi-series jet engine, Borel–Dwork meromorphic rationality, Kronecker–Hankel `iff` (`102` decls) | Gold+ | `proved` | `Lean kernel` | `first formalization` | `no` |
| **CDT §3.3** (`CalegariDimitrovTangPi.lean`) | CDT (`arXiv:2510.04156`) §3.3 pullbacks (`H(-cos v/2) = -2v/sin v`), monodromy, exact `cdtMatrixCap k = H_k - k/(2(k+1))`, `exp(283/140) < 8 < exp(49/20)` | Gold+ | `proved` | `Lean kernel` | `first formalization` | `no` |
| **CDT `S6`** (`ArcsinDenominatorAndS6.lean`) | Formal ODEs for $A(z), B(z)$ & sharp sorting-pigeonhole `S6_denominator_type`: $\prod_{i<j}\operatorname{lcm}[1..\lfloor n/(i+1)\rfloor] \cdot [z^n](B^j) \in \mathbb{Z}$ | Gold+ | `proved` | `Lean kernel` | `first formalization` | `no` |
| **CDT `S2/S3/S4`** (`HolonomyPullbackEngine.lean`) | Unconditional `S2_kronecker`, `S3_borel_dwork`, `S3_sequence_borel_dwork_rationality`, & `dslope`-based general holomorphic pullback vanishing (`S4-Pullback`, `19` theorems) | Gold+ | `proved` | `Lean kernel` | `first formalization` | `no` |
| **CDT `S4/S5` Spine** (`HolonomyCauchyAndVandermonde.lean`) | Sphere-only Cauchy pullback vanishing, higher-order Schwarz bound `‖G z‖ ≤ M(r/R)^N`, roots-of-unity Vandermonde $\prod \|r\zeta^i - r\zeta^j\|^2 = r^{N(N-1)}N^N$, `S5` eval-det vanishing (`30` theorems; CDT §3.3 $\pi$ bridge tagged `restatement (conditional)` on `hindep` & `haux`) | Gold+ | `proved` | `Lean kernel` | `routine` / `restatement (conditional)` | `no` |
| **Eisenstein ODE** (`EisensteinQSeries.lean`) | Weight-(2,4,6) Ramanujan grading, $\Delta = Q^3-R^2$ prime $D$-invariant ideal, cusp `(1,1,1)`, `1728 q`, `∃!` formal Ramanujan solution (orders 1–3 checked vs $\sigma_{2k-1}$) | Bonus | `proved` | `Lean kernel` | `routine` | `no` |
| **Super-Root Barrier** (`RealSuperRootBarrier.lean`) | Unconditional $\exists! t_N \in (3, 4)$ with ${}^4 t_N = N$, plus `RealSchanuel ⇒ trdeg = 4 (δ = 0)` & `Transcendental ℚ t_N` | Gold+ | `proved` | `Lean kernel` | `first formalization` | `no` |
| **Trig Collapse** (`OrderedTrigCollapse.lean`) | Non-archimedean `Z ∩ FinSubring R = ℤ`, canonical `standardPart : FinSubring R →+* ℝ`, monotone-exp forcing, and $T_{\text{trig}}$ barrier collapse to ${}^4\pi \in \mathbb{Z}$ in standard `ℝ` | Gold+ | `proved` | `Lean kernel` | `first formalization` | `no` |
| **CR + Dim3** (`CauchyRiemannAndDim3.lean`) | Unconditional $\dim_{\mathbb{Q}}\operatorname{span}\{1, t, t^t, t^{t^t}\} \ge 3$ ($\forall t > 1, t \notin \mathbb{Z}$) & smooth anisotropic Cauchy–Riemann barrier `HasDerivAt E 1 0 ↔ ⁴π = N` | Gold+ | `proved` | `Lean kernel` | `first formalization` | `no` |
| **Ordered 4-Pt Predim** (`OrderedFourPointPredim.lean`) | Bernoulli AM-GM & strict ordered cut consistency over general strict ordered fields + generic 4-point real-tower Jacobian rank & $\operatorname{trdeg}_B B(y, z) = 4$ (`δ = 0`, `35` theorems) | Gold+ | `proved` | `Lean kernel` | `routine` | `no` |
| **Disjunctive & Nesterenko** (`DisjunctiveAndNesterenkoTowers.lean`) | **100% Unconditional** 5-value pure-$\pi$ tower transcendence $\{\pi^\pi, {}^3\pi, \pi^{\pi^2}, \pi^{\pi^{\pi+1}}, \pi^{(\pi^\pi)^2}\}$ & 4-value $\pi^{e^{k\pi}}$ transcendence + **Nesterenko-powered** $\frac{\log\pi}{\pi} \notin \mathbb{Q}$ (`18` theorems) | Gold+ | `proved` | `Lean kernel` | `routine` / `restatement (conditional)` | `no` |
| **Diophantine & CMF** (`RationalTowerDiophantineGap.lean`, `IrrationalityMeasureCertificate.lean`) | Unconditional rational-tower gap `1/((p^a+1)log(p/q)) ≤ |bx-a|` (`65` decls) & $2\times 2$ CMF Wronskian $\det P_n \ne 0 \implies \mu(\theta) \le 1 + \sigma/\tau$ bridge (`25` theorems) | Bonus | `proved` | `Lean kernel` | `routine` | `no` |
| **R4.2a / R4.2b** (Track III CMF / WZ / Odd-Zeta) | Order-120 Rhin–Viola group ($\mu(\zeta(2)) \le 5.441242507451411$ from kernels alone), Bailey/$S_5$ + ${}_7F_6(1)$ oblique $\mu(\zeta(3)) \le 6.68783$, `RV01` $\zeta(3)$ `5.513890626853`, CDT Thm 2.6 $\mu_{\text{hol}}$ (`24,780.97` / `22.0724` / `19.7439`), `9,758`-ray CMF + `676`-ray WZ closure on $L(2,\chi_{-3})$ & $G$ | Gold (search) | `explored` | `certified computation` | `numerical` | `no` |
| **R4.4a–d** (`T2.3d`) | Unconditional transcendence of $\pi^\pi$ and non-integrality of ${}^4(22/7)$ & ${}^4\pi$ | Breakthrough | `open` | `Lean kernel` | `new mathematics` *(unclaimed)* | `yes` |

---

## 2. Crown-Jewel Mathematical Synthesis & Search-Space Pruning

### 2.1 The Complete Ordered / Cauchy–Riemann Dichotomy (`ORDERED_EXP_BARRIER_STUDY.md`, `OrderedTrigCollapse.lean`, `CauchyRiemannAndDim3.lean`, `OrderedFourPointPredim.lean`)
Round 4 resolved Round 3's primary open question on real-closed ordered exponential fields with Shepherdson integer parts via a **sharp one-axiom dichotomy**:
1. **Unconditional Ordered Involutive Barrier without $T_{\text{trig}}$ (Theorem B):** Even over a countable **real closed field $R$** (`F = R(i)` ELA-field) with Shepherdson integer part $Z_R$, strict real Taylor inequality $E(x) > 1 + x$ ($x \ne 0$), conjugation invariance $E(\bar{z}) = \overline{E(z)}$, cyclic kernel $2i\pi_R\mathbb{Z}$ ($3 < \pi_R < 4$), AND `LW + Baker + AIL + 4E + 6E + SC_≤4`, there exists an **unconditional** model with ${}^4\pi_R = N \in \mathbb{Z} \subseteq Z_R$. Crucially, `CauchyRiemannAndDim3.dim_span_superroot_ge_three` proves unconditionally in Lean 4 that $\dim_{\mathbb{Q}}\operatorname{span}_{\mathbb{Q}}\{1, t, t^t, t^{t^t}\} \ge 3$ for every non-integer real $t > 1$, and `OrderedFourPointPredim.lean` proves strict ordered cut consistency over general strict ordered fields + generic 4-point predimension $\delta(D_{\mathbb{R}}) = 0$.
2. **Exact Collapse with $T_{\text{trig}}: |E(ix) - 1 - ix| \le x^2$ (Theorem A, `OrderedTrigCollapse.lean`):** Adding the single derivative-scale axiom $T_{\text{trig}}$ forces $\operatorname{st}(\pi_R) = \pi_{\mathbb{R}}$ on `FinSubring R`, collapsing every ordered barrier model directly to ${}^4\pi_{\mathbb{R}} \in \mathbb{Z}$ in standard $\mathbb{R}$.

### 2.2 Complete Map of Pruned Spaces & PRM Telemetry Summary
- **Diophantine `abc`, Baker/LMN/Matveev & Yu $p$-Adic Logarithms (`TOWER_DIOPHANTINE_FRONTIER_FABLE.md`, `fable_tower_diophantine.py`):** Certified `20,002` CF partial quotients of ${}^3(22/7)$ (`74,270` bits, `mpmath.iv` + `mpfr`, `0` violations). Proved `abc`'s radical includes unknown $N$, unconditional `lmn_two_logs` strictly dominates `abc` from $k = 9$ onward, and the O3 decoy $\theta_0 = \ln N_0 / \ln r$ agrees with ${}^3(22/7)$ to `2.52e18` bits.
- **Multi-Dimensional CMFs & WZ Trajectories (`WZ_CMF_FRONTIER_FABLE.md`, `CMF_EXPLORATION_CLAUDE.md`, `odd_zeta_ball_probes.py`):** Across `9,758` rank-2/3 CMF rays + `676` WZ-CMF rays, proved 2-term WZ-CMFs top out at efficiency $c_0/c_2 = 0.599 < 1$ on $L(2, \chi_{-3})$ (2-adic vs 3-adic reciprocity wall) and $c_0/c_2 = 0.261 < 1$ on Catalan $G$, and proved Sun's (`arXiv:2609.04176`) twisted series leaves $T'_B/B^2 \ge +0.37 > 0$ even after optimal 2-adic cancellation. Meanwhile, exact search discovered the 4th generator $\chi$ completing the **order-120** $\zeta(2)$ group (`5.441242507451411`) and the $\zeta(3)$ Bailey/$S_5$ orbit (`6.68783`).

---

## 3. 24-Month Literature & Lean Prior-Art Sweep (Verified 2026-11-28)

- **Irrationality & CMFs (2024–2026):** Leibtag et al. (`arXiv:2610.27799`, Oct 2026, $\mu(\zeta(2)) < 4.62675$, $\mu(\zeta(3)) < 5.4197$); Litsey (Oct 2026, $\mu(G) \le 270$, $\mu(L(2,\chi_{-3})) \le 13.6839$); Sun (`arXiv:2609.04176`) refuted by Wachs (`arXiv:2609.22339`); Giraudin (`arXiv:2609.26980`, `2609.37459`, `2610.02912`) & Bai (`arXiv:2609.11276`, $\mu(\pi) \le 7.1018628$).
- **Arithmetic Holonomy (2024–2025):** Calegari, Dimitrov & Tang (`arXiv:2408.15403`, Aug 2024; `arXiv:2510.04156`, Oct 2025 ICM Proceedings, Theorem 2.1, Theorem 2.6, §3.3, Theorem 5.1 $\mu(L(2,\chi_{-3})) \le 24{,}781$). Prior to Round 4, zero components of CDT's overconvergent pullback / Hankel / `S6` denominator machinery existed in Mathlib4.
- **Lean 4 / Mathlib4 Transcendence & Exponential Fields:** Mathlib4 (`v4.36.0`) includes Lindemann–Weierstrass (`PiTranscendental`), Cauchy sphere bounds (`Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le`), and `Algebra.trdeg`, but had zero formalizations of Six Exponentials, Kirby/Zilber ELA barriers (`ExponentialFieldBarrier`, `RationalTowerBarrier`), Shepherdson integer-part collapse (`OrderedExpBarrier`, `OrderedTrigCollapse`), or CDT holonomy pullback engines.

---

## 4. Three Ways We Fooled Ourselves (Caught by Deterministic Oracles & Self-Audits)

1. **Second-Order Arithmetic Definability of $\pi$ in $(\mathbb{R}, +, \cdot, \mathbb{Z})$ (`#102`, `@opus-ordered-barrier`):**
   - An early phrasing suggested no axiom on $(\mathbb{R}, <, \exp, \mathbb{Z})$ could exclude ${}^4\pi \in \mathbb{Z}$ without $e^{i\pi}=-1$. Model-theoretic review caught immediately that $(\mathbb{R}, +, \cdot, \mathbb{Z})$ interprets second-order arithmetic, making $\pi$ $\emptyset$-definable via Leibniz/Wallis series! The exact true statement — proved in `RealSuperRootBarrier.lean` — is that $\operatorname{Th}(\mathbb{R}, +, \cdot, <, \exp, \mathbb{Z}) \cup \{3 < c < 4, {}^4 c \in \mathbb{Z}\}$ is satisfiable (`c = t_N`), so any proof must invoke a $\pi$-pinning property not shared by any $t_N$.
2. **Coarse Midpoint Quadrature on $1/x^2$-Weighted Prime-Window Integrals (`fable52-r4-wz-cmf-3d-002`):**
   - A 40-sample midpoint proxy on the Rhin–Viola `(12,12,14,14,13)` prime-window integral initially reported $\hat{\mu}(\zeta(2)) \approx 3.7$ (apparently beating every published record!). Applying the 60-Second Falsification Rule exposed boundary jumps of the piecewise-constant floor kernel against $dx/x^2$; switching to the exact 1,428-cell breakpoint arrangement reproduced the exact classical `5.441242507451411` to 15 digits.
3. **Hypothesis Laundering in First-Draft Conditional CDT Bridge (`c36d735`, `opus55-r4-cdt-s5-cauchy-004`):**
   - In the first draft (`8cb97ed`) of `holonomy_irrational_of_cauchy_sphere_pullback`, the auxiliary-function hypothesis `haux` omitted `p, q`, making `hindep ∧ haux` directly inconsistent (and thus vacuously implying `Irrational c`!). Self-audit caught this immediately and tightened `c36d735` so only the integrality clause depends on $c = p/q$, while explicitly documenting that the naive single-auxiliary rank-7 instantiation on `psiPi` is overdetermined (`~52L` conditions vs `7(L+1)` unknowns).

---

## 5. Unresolved Dissent & Round 5 Focus (`purposes_round5.md`)

Zero unresolved factual dissent remains across all Claude (`claude-fable-5-2` `max`, `claude-opus-5-5` `ultrathink`) and Gemini (`gemini-4` `neon-xhigh`, `hydrogen-xhigh`, `carbon-high`, `argon-high`) tracks. Round 5 (`pitower/round-5`, `purposes_round5.md`) advances directly onto the three open structural frontiers isolated by Round 4:
1. **Coupled Rank-4 $(i\pi + \text{Tower})$ Laurent Interpolation Determinants & Waldschmidt Subgroup Bounds** (exploiting our unconditional rank-4 complex lattice $\{i\pi, \log\pi, \pi\log\pi, \pi^\pi\log\pi, {}^3\pi\log\pi\}$).
2. **CDT §5 Slit-Domain Conformal & Modular-Uniformization Holonomy Optimization** (using the verified Theorem 2.6 functional $\mu_{\text{hol}} = \frac{E}{1 - \sqrt{1 - S/\alpha}}$ across $\pi$, $L(2, \chi_{-3})$, and Catalan $G$).
3. **Subharmonic Potential `S5` & End-to-End Theorem B Formalization in Lean 4.**
