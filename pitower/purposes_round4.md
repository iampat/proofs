# PART I — MATHEMATICAL PROBLEM, SEARCH SPACES & GUARDRAILS

## 1. Round 4 Mission & Baseline After Round 3

### 1.1 Primary Problem & What Round 3 Permanently Closed
The primary benchmark question remains whether the height-4 right-associative power tower over $\pi$,
$${}^4\pi = \pi^{\pi^{\pi^\pi}},$$
is an integer.

Rounds 1–3 established a sharp mathematical boundary separating **provably barren** approaches from **live** open search spaces:
1. **Brute-Force Computation Closed (Round 3 Track V):** Direct floor certification requires $p^* = \lceil {}^3\pi \log_2 \pi \rceil \approx 2.21328 \times 10^{18}$ bits ($276.66\text{ PB}$ per single raw operand, $2{,}122\times$ the 314-trillion-digit $\pi$ record), calibrated across the 4-rung rational/transcendental ladder ($5/2, 27/10, e, 14/5$ up to $43{,}617{,}952$ decimal digits).
2. **Unordered Algebraic Exponential-Field Methods Closed (Round 3 Track IV):** There exists a countable algebraically closed exponential field $(K, E)$ of characteristic $0$ with surjective exponential and standard cyclic kernel $2 i \pi_K \mathbb{Z}$ satisfying Lindemann–Weierstrass, Baker's theorem, Algebraic Independence of Logarithms of Algebraic Numbers, Four and Six Exponentials over all of $K$, and Schanuel's statement for all tuples of length $\le 4$, in which ${}^4_\ell \pi_K = N$ for any integer $N \ge 2$ (and similarly $K_r$ for ${}^4_\lambda r = N$ satisfying Schanuel for pairs).
3. **1D Salikhov–Zeilberger–Zudilin–Bai Contour Family Closed (Round 3 Track III):** Giraudin's closed-form law and local optimality at $(1857, 1857, 2785)$ ($Q = 3714$, $\mu(\pi) \approx 7.101862832356$) saturate the symmetric rational contour-integral family.
4. **$2\times 2$ Rank-1 Auxiliary Grids Closed (Round 3 Track II):** A single height-4 integrality relation $\log N = u \log r$ supplies only a rank-1 $1\times 2$ or $2\times 2$ grid, falling strictly below unconditional zero-estimate thresholds without Four Exponentials ($n=2$) or 3-tuple Schanuel.

### 1.2 Round 4 Strategic Shift: Search Outside the Unordered Algebraic Barrier
Because unordered exponential-field algebra is provably insufficient, Round 4 redirects **90% of mathematical compute into multi-branch exploration and process-reward-guided search** across the **exact mathematical structures excluded by the Round 3 barrier**:
1. **Order-Theoretic & Real-Closed Exponential-Field Barriers (Mourgues–Ressayre Integer Parts):** Does the Round 3 algebraic barrier survive when equipped with a total field ordering $<$, positivity/monotonicity of $\exp$, the enclosure $3 < \pi < 4$, and a Shepherdson / Mourgues–Ressayre integer part $Z_R \subseteq R$? In parallel, formalize the Round 3 rational-base barrier ($K_r$ for ${}^4 r = N$) and abstract implication chain $(\text{AIL}) \implies (\text{Baker}) \wedge (4\text{E}) \wedge (6\text{E})$.
2. **Multi-Dimensional Conservative Matrix Fields (CMFs) & Period Trajectory Search:** Classical 1D Beukers/Rhin–Viola integrals are special 1D rays inside higher-rank rational matrix cocycles (*Conservative Matrix Fields*, Oct 2026). Expanding multi-trajectory cocycle search scored by dense process rewards ($\mu = 1 + \sigma/\tau$ + $p$-adic valuation slope) targets genuinely tighter certified irrationality bounds for depth-1 periods ($\zeta(2), \zeta(3)$, Catalan's constant $G$, $L(2, \chi_{-3})$).
3. **Arithmetic Holonomy & Modular Differential Rings:** Clean-room formalization of unformalized structural pillars—specifically the Ramanujan $(P, Q, R)$ quasi-modular differential ring closure ($q \frac{d}{dq}$ identities underpinning Nesterenko's theorem) and foundational components of arithmetic holonomy bounds (Calegari–Dimitrov–Tang, 2024–2025).
4. **Non-Algebraic Tower Obstruction Search:** Explore strictly order-coupled, archimedean-$p$-adic, or holonomy-based invariants for ${}^4(22/7)$ and ${}^4\pi$ that provably fail inside the unordered barrier field $K$.

### 1.3 Round 4 Explicit Stop-List
- Do NOT search unordered polynomial-exponential grids generated solely by LW, Baker, AIL, 4E, 6E, or $\mathrm{SC}_{\le 4}$ for ${}^4\pi \notin \mathbb{Z}$.
- Do NOT extend the 4-rung brute-force precision ladder (`T5.1` is permanently retired) or search 1D SZZB contour parameters $(a_0, a_1, b)$ on $\pi$.
- Do NOT spend multi-model compute re-auditing proofs or interval certificates already verified by deterministic machine checks; reserve human/cross-model review strictly for target statement non-vacuity and any `new mathematics` claim.

---

## 2. Canonical Round 4 Mathematical Tracks & Deliverables Matrix

| ID | Tier | Track | Mathematical Deliverable | Evidence Class | Expected O5 Novelty Tag | External / Human Gate |
|---|---|---|---|---|---|---|
| **R4.1a** | **Bronze** | IV | Formalize abstract $(\text{AIL}) \implies (\text{Baker}) \wedge (4\text{E}) \wedge (6\text{E})$ over arbitrary algebraically closed exponential fields of characteristic $0$ | `Lean kernel` | `first formalization` | `no` |
| **R4.1b** | **Silver** | IV | Formalize the **Rational-Base Height-4 Exponential-Field Barrier** ($K_r$ for non-integer $r = p/q > 1$: $\delta(W) < 0 \iff W \supseteq \operatorname{span}_{\mathbb{Q}}(\lambda, r^r\lambda, \gamma\lambda)$, satisfying LW, Baker, AIL, 4E, 6E, and $\mathrm{SC}_2$ while ${}^4_\lambda r = N$) | `Lean kernel` | `first formalization` | `no` |
| **R4.1c** | **Gold** | IV | **Ordered Real-Closed Exponential-Field & Integer-Part Analysis:** Determine (and formalize the finite core of) whether a real-closed exponential field $(R, <, \exp)$ with Shepherdson / Mourgues–Ressayre integer part $Z_R$ and $3 < \pi_R < 4$ satisfying real LW/Baker/6E admits ${}^4\pi_R \in Z_R$ or obstructs it via archimedean/order axioms | `Lean kernel` | `first formalization` *(or `new mathematics` if new theorem)* | `no` *(yes if `new mathematics`)* |
| **R4.2a** | **Bronze** | III | **Conservative Matrix Field (CMF) Trajectory Engine & Benchmark Reproduction:** Implement exact rational cocycle walk + dual-method (`mpmath.iv` Perron–Frobenius spectral radius & exact `mpq` $p$-adic valuation) scorer reproducing Apéry $\zeta(2), \zeta(3)$ and CMF shift baselines from matrix generators alone | `certified computation` | `numerical` | `no` |
| **R4.2b** | **Gold** | III | **Multi-Model + PRM Trajectory Search on Period Measures:** Parallel multi-model cocycle/shift search guided by dense PRM + interval exponent reward targeting certified irrationality bounds on $\zeta(2), \zeta(3), G,$ or $L(2, \chi_{-3})$ against the Nov 2026 baseline (or certified local optimality floor of the searched cocycle family) | `certified computation` | `numerical` *(or `new mathematics` if beating Nov 2026 record)* | `no` *(yes if beating Nov 2026 record)* |
| **R4.3a** | **Silver** | I | **Clean-Room Ramanujan $(P, Q, R)$ Differential Ring Formalization:** Formalize Ramanujan's weight-$(2,4,6)$ differential system ($D E_2 = (E_2^2 - E_4)/12$, $D E_4 = (E_2 E_4 - E_6)/3$, $D E_6 = (E_2 E_6 - E_4^2)/2$) and polynomial ring invariance under $D = q \frac{d}{dq}$ (foundational algebraic core of Nesterenko's theorem) | `Lean kernel` | `first formalization` | `no` |
| **R4.3b** | **Gold (opt.)** | I | **Arithmetic Holonomy / Overconvergent Padé Component:** Formalize the finite-dimensional Siegel–holonomy dimension bound underlying Calegari–Dimitrov–Tang's holonomy transcendence proof of $\pi$ (`arXiv:2510.04156` §3.3) | `Lean kernel` | `first formalization` | `no` |
| **R4.4a–d** | **Breakthrough** | II | Primary unconditional targets carried forward (`R4.4a`: $\forall r \in \mathbb{Q}_{>0}, {}^4 r \in \mathbb{Z} \implies r \in \mathbb{Z}$; `R4.4b`: ${}^4(22/7) \notin \mathbb{Z}$; `R4.4c`: $\pi^\pi \vee 2^{2^{\sqrt{2}}} \notin \mathbb{Q}$; **`R4.4d` Primary**: ${}^4\pi \notin \mathbb{Z}$), searched strictly via order-coupled / holonomy mechanisms outside the unordered barrier | `Lean kernel` | `new mathematics` | `yes` |

**Tier Attainment:** **Bronze** = `{R4.1a, R4.2a}`; **Silver** = Bronze + `{R4.1b, R4.3a}`; **Gold** = Silver + at least one of `{R4.1c, R4.2b, R4.3b}`; **Breakthrough** = any of `{R4.4a–d}`.

## 3. Dated Primary Sources (Verified 2026-11-28)
- Leibtag, Barkan, Kalisch, Weinbaum, Shalyt & Kaminer (20 Oct 2026), *New directions in irrationality* (*Conservative Matrix Fields*), `arXiv:2610.27799` ($\mu(\zeta(2)) < 4.62675$, $\mu(\zeta(3)) < 5.4197$)
- OpenAI (`openai/math` family 017 & 005, Sep 2026); Liu, Jiang & Zhang (`arXiv:2610.10192`, Oct 2026); Zhi-Wei Sun (`arXiv:2609.04176`, Sep 2026) & Wachs (`arXiv:2609.22339`, Sep 2026); Litsey (Oct 2026, $\mu(G) \le 270$, $\mu(L(2,\chi_{-3})) \le 13.6839$)
- Niedbala Giraudin (`arXiv:2609.26980`, `arXiv:2609.37459`, `arXiv:2610.02912`, Sep–Oct 2026); Bai (`arXiv:2609.11276`, Sep 2026)
- Calegari, Dimitrov & Tang (`arXiv:2408.15403`, Aug 2024; `arXiv:2510.04156`, Oct 2025 ICM Proceedings, §3.3 holonomy transcendence of $\pi$ & Theorem 5.1 $\mu(L(2,\chi_{-3})) \le 24{,}781$)
- Kirby (2013), *Finitely presented exponential fields*, *Algebra & Number Theory* 7(4) (`arXiv:0912.4019`); Zilber (2005), *Ann. Pure Appl. Logic* 132
- Mourgues & Ressayre (1993), *Every real closed exponential field has an integer part*, *J. Symbolic Logic* 58(2), 641–647; Shepherdson (1964); Wilkie (1996), *Model completeness results for expansions of the ordered field of real numbers by restricted Pfaffian functions and the exponential function*, *J. Amer. Math. Soc.* 9(4), 1051–1094; Bianconi (1997)
- Nesterenko (1996), *Modular functions and transcendence questions*, *Mat. Sb.* 187(9), 65–96

---

# PART II — MULTI-MODEL EXPLORATION, EXTENDED PRM HARNESS & EXECUTION INSTRUCTIONS

This pipeline instantiates the updated [`../CLAUDE.md`](../CLAUDE.md) for **PiTower Round 4** on branch `pitower/round-4`, shifting **90% of multi-model compute into parallel exploration + Extended PRM / Prover Tree Search** and relying on **automated deterministic verifiers (Gates 1–6 + Linux `lake comparator`)** for verification.

## 4. Extended PRM + Multi-Model Prover Search Architecture (`prm_search/`)

Instead of serial Builder → LLM-Auditor loops, Round 4 introduces `pitower/prm_search/` — an automated **Process-Reward + Deterministic Step-Verifier Beam Search** coordinating multiple heterogeneous models in parallel:

1. **Parallel Multi-Model Proposal Fan-Out (Stage A):**
   - Multiple workers with distinct inductive biases (`gemini-4-neon-xhigh`, `gemini-4-hydrogen-xhigh`, `gemini-4-carbon-high`, plus `claude-fable-5-2` via `delegate_task` whenever online) independently propose:
     - **Lean Subgoal Trees (`Staging/`):** 3–5-step intermediate lemma decompositions for `R4.1a–c` and `R4.3a–b`.
     - **CMF / Holonomy Trajectory Candidates (`prm_search/` + `irrationality_lab/`):** Matrix shift vectors, polynomial cocycle coboundaries, and Padé weight vectors for `R4.2a–b`.
     - **Ordered-Field / Holonomy Obstruction Ansatzes (`R4.1c` / `R4.4`):** Candidate order-coupled invariants tested simultaneously against real-closed exponential models and $\mathbb{C}_{\exp}$.
2. **Extended PRM + Deterministic Step Scorer (Stage B — `<5s` per node):**
   Every candidate step $s_t$ receives a composite process reward $R(s_t) \in [-\infty, 1]$ before deeper expansion:
   - **Hard Gate $G_{\text{decoy}}(s_t) \in \{0, -\infty\}$:** Rejects immediately (`-∞`) if a tower ansatz survives any of the 23 `redteam_filter` super-root decoys OR fails the unordered-barrier filter (i.e., uses only axioms already valid in `T4.1`'s field $K$), or if a period form degenerates (`b_n = 0` or 3-term contamination).
   - **Deterministic Prover / Interval Score $S_{\text{det}}(s_t)$:**
     - For Lean subgoal nodes: `+0.5` if the subgoal signature elaborates cleanly in `lake env lean` + `+0.3` if a 30-second random/symbolic counterexample probe finds zero refutations + `+0.2` fraction of child subgoals closed by automated tactics (`aesop`, `ring_nf`, `linarith`, `norm_num`, `field_simp`).
     - For CMF/period trajectory nodes: certified `mpmath.iv` effective exponent reward $S_{\text{det}} = \max(0, \mu_{\text{baseline}} - \hat{\mu}(s_t))$ computed from exact `gmpy2.mpq` cocycle walk + $p$-adic denominator slope.
   - **Lightweight PRM Ranking Tie-Breaker:** Used strictly to prioritize top-$B$ beam candidates (`B = 4`) for deep `neon-xhigh` / prover expansion.
3. **Deterministic Final Prover Certification (Stage C):**
   - Promoted Lean modules in `formal_lean/PiTower/Verified/` are certified **solely** by `lake build`, Gate 4 forbidden-token grep, Gate 5 `audit_axioms.lean` C++ kernel replay (`Lean.Kernel.Environment.replay`), and Linux CI `lake comparator`.
   - Promoted CMF/period certificates are certified **solely** by dual-method interval enclosures + exact `mpq` / $p$-adic tests in `pytest`.

## 5. Model Roster & Disjoint File Ownership

| Role | Model / Profile | Owned Paths | Primary Focus (90% Exploration / Proving) |
|---|---|---|---|
| **Coordinator** | `gemini-4-carbon-high` | `formal_lean/{PiTower.lean,comparator.json,PiTower/ComparatorChallenge.lean,PiTower/Verified/FrozenRound4*.lean}`, `Makefile`, `scripts/`, `contracts/{schemas.py,frozen_round4.json,signoff_gemini.json}`, `README.md`, `purposes_round5.md`, `curriculum_memory/ROUND4_PARK_MEMO.md` | Fast Phase 0 O1 statement lock (`FrozenRound4.lean`), PRM beam orchestration, CI & merge |
| `@lean-barrier-r4` | `gemini-4-neon-xhigh` | `formal_lean/PiTower/Verified/{AbstractExpImplications,RationalTowerBarrier,OrderedExpBarrier,O3WitnessesRound4}.lean`, `formal_lean/PiTower/Staging/Barrier*`, `contracts/lean_results/r4_track4_*.json` | Prove `R4.1a` (`AIL ⇒ Baker/4E/6E`), `R4.1b` (`K_r` rational-base height-4 barrier), and `R4.1c` (ordered Mourgues–Ressayre integer-part core) |
| `@lean-holonomy-r4` | `gemini-4-neon-xhigh` | `formal_lean/PiTower/Verified/{RamanujanDifferentialRing,HolonomyDimensionBound}.lean`, `formal_lean/PiTower/Staging/Holonomy*`, `contracts/lean_results/r4_track1_*.json` | Prove `R4.3a` (Ramanujan $P, Q, R$ differential ring closure) and attack `R4.3b` (holonomy Siegel dimension bound) |
| `@cmf-explorer-r4` | `gemini-4-hydrogen-xhigh` | `prm_search/`, `irrationality_lab/{cmf_engine,cmf_trajectories,test_cmf}.py`, `contracts/irrationality/r4_*.json` | Build Extended PRM + CMF cocycle search harness (`R4.2a`) and run multi-trajectory period search (`R4.2b`) |
| `@order-explorer-r4` | `gemini-4-carbon-high` *(+ `claude-fable-5-2` parallel branch when online)* | `curriculum_memory/{ORDERED_EXP_BARRIER_STUDY.md,ROUND4_DISCOVERY_REPORT.md,obstruction_log.jsonl,verified_lemmas.json}`, `redteam_filter/` | Parallel exploration of ordered real-closed exponential models (`R4.1c` / `R4.4`), barrier-aware filter, and Round 4 synthesis |

## 6. Fast Execution Lifecycle (Phases 0 – D)

1. **Phase 0 (Fast Statement Lock & Draft PR — `<20 min`):** Branch `pitower/round-4` from `main`, author Mathlib-only `FrozenRound4.lean` + `FrozenRound4Check.lean` + `contracts/frozen_round4.json` (cross-checked quickly for O1/O3 non-vacuity), push tag `freeze/pitower-round-4`, and open a Draft PR targeting `main`.
2. **Phase A (Parallel Search Harness & Bronze/Silver Core):** Run `@lean-barrier-r4` (`R4.1a–b`), `@lean-holonomy-r4` (`R4.3a`), `@cmf-explorer-r4` (`R4.2a` + PRM scorer in `prm_search/`), and `@order-explorer-r4` (`R4.1c` exploration) **100% in parallel**.
3. **Phase B (PRM-Guided Gold & Breakthrough Beam Search):** Expand top-scoring PRM branches on `R4.1c` (ordered integer-part barrier/obstruction), `R4.2b` (multi-dimensional CMF trajectory search across $\zeta(2), \zeta(3), G, L(2,\chi_{-3})$), and `R4.3b` (holonomy dimension bound).
4. **Phase C & D (Automated Gate Certification, CI & Merge):** Update `ROUND4_DISCOVERY_REPORT.md` + `README.md` O5 Claims Ledger + `purposes_round5.md` (or `ROUND4_PARK_MEMO.md`), verify Gates 1–6 locally, record commit-bound `signoff_gemini.json` (plus `signoff_claude.json` if online), pass Linux CI (`lake comparator` + Gate 6 `--mode final`), and merge into `main`.
