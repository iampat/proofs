# PART I — MATHEMATICAL PROBLEM, SEARCH SPACES & GUARDRAILS

## 1. Round 6 Mission & Mathematical Baseline After Round 5

### 1.1 Primary Benchmark Problem & Permanently Closed Search Spaces
The central open question of the program remains whether the height-four right-associative power tower over $\pi$,
$${}^4\pi = \pi^{\pi^{\pi^\pi}},$$
is an integer.

Across Rounds 1 through 5, deterministic algebraic, analytic, and model-theoretic barriers have permanently closed five broad classes of candidate proof mechanisms:
1. **Height-Uniform Defect-One Schanuel Exponential-Field Algebra ($\forall h \ge 2$):** For every integer height $h \ge 2$ and every integer $N \ge 2$, there exists a countable algebraically closed exponential field $(K, E)$ of characteristic zero with cyclic kernel $2\pi_K i\mathbb{Z}$ satisfying ${}^h \pi_K = N$ together with the uniform defect-one Schanuel inequality $\dim_{\mathbb{Q}} V - \operatorname{trdeg}_{\overline{\mathbb{Q}}} \overline{\mathbb{Q}}(V \cup E(V)) \le 1$ across all finite-dimensional $\mathbb{Q}$-subspaces $V \subset K$ (hence Lindemann–Weierstrass, Baker's theorem, Algebraic Independence of Logarithms, Five and Six Exponentials, and zero-defect Schanuel outside the tower locus). Consequently, no pure unordered exponential-field argument consistent with global Schanuel defect one can refute ${}^h \pi \in \mathbb{Z}$ for any $h \ge 2$.
2. **Anisotropic $(1, \kappa)$ Laurent Interpolation Determinants on Free Coupled $(i\pi + \text{Tower})$ Lattices:** On any free coupled $\pi$-tower exponent lattice of arbitrary height, every two-factor product grid $(A, K)$ has anisotropic interpolation growth exponent bounded strictly by $\kappa_{\max}(r) = \frac{r}{r - 1} < 2$ for all ranks $r \ge 2$, strictly below the critical exponent required to force new algebraic relations beyond transcendence degree two without an external arithmetic or analytic relation.
3. **Uncoupled D-Finite Arithmetic Holonomy & Polynomial Mahler Functional Equations on Iterated Exponentials:** Super-polynomial boundary growth $\log\log M(R) \asymp R$ on disks of radius $R$ rules out overconvergent D-finite differential operators and polynomial Mahler $z \mapsto z^d$ functional equations for $z^z$ and multi-term polynomial combinations of iterated exponentials.
4. **Uncoupled Real-Closed Ordered Exponential-Field Algebra Without Unit-Circle Derivative Pinning:** Over real-closed exponential fields $(R, <, E, Z_R)$ with Shepherdson integer part $Z_R$, strict convexity $E(x) > 1 + x$ ($x \ne 0$), and involutive complexification $R(i)$ lacking $|E(ix) - 1 - ix| \le x^2$, both the generic four-point real predimension $\delta(D_{\mathbb{R}}) = 0$ and the differential-algebraic one-dimensional relation bound $\dim_{\mathbb{Q}} V_{\text{rel}} \le 1$ with transverse kernel pairing confirm the absence of algebraic obstructions to ${}^4 \pi_R = N$; adjoining $|E(ix) - 1 - ix| \le x^2$ collapses standard parts directly to standard $\mathbb{R}$.
5. **Convergent-Based `abc`, Two-Logarithm Baker–Matveev, Yu $p$-Adic & Two-Term Hypergeometric Reciprocity Shortcuts:** These remain closed by radical contamination $\operatorname{rad}(pqN)$, $p$-adic valuation walls, nearest-integer super-root decoys $t_N \in (3, 4)$ satisfying ${}^4 t_N = N$, and prime-reciprocity deficits $c_0 / c_2 < 1$.

### 1.2 Round 6 Strategic Pillars Outside Proven Barriers
Round 6 directs mathematical exploration and machine-checked proving strictly at four high-leverage pillars outside every proved barrier:
1. **Unconditional Five Exponentials & Two/Three-Value Coupled Tower Transcendence:** Establish the unconditional Five Exponentials theorem via two-variable directional-derivative interpolation on $\mathbb{G}_a \times \mathbb{G}_m^3$ and deduce unconditional transcendence within the pure-$\pi$ three-element family $\{\pi^{a\pi}, \pi^{a\pi^2}, \pi^{a\pi^3}\}$ ($a \in \mathbb{R} \setminus \{0\}$, in particular $\{\pi^\pi, \pi^{\pi^2}, \pi^{\pi^3}\}$) and the algebraic-base two-element family $\{b^\pi, b^{\pi^2}\}$ ($b > 0$ real algebraic, $b \ne 1$, in particular $\{2^\pi, 2^{\pi^2}\}$) without requiring $\log\pi$ as an auxiliary generator, alongside coupled conditional reductions $\{\pi^\pi, \pi^{\pi^2}, N^{1/\pi}, N^\pi\}$ (and $\{\pi^\pi, \pi^{\pi^2}, N^{1/\pi}\}$ when ${}^3\pi / \pi^2 \notin \mathbb{Q}$) under ${}^4\pi = N$ and boundary $(3, 3)$ Gel'fond–Brownawell–Waldschmidt independence $\operatorname{trdeg}_{\mathbb{Q}}\mathbb{Q}(2^{\sqrt[3]{2}}, 2^{\sqrt[3]{4}}) \ge 2$.
2. **Unconditional Non-Vanishing Single-Place Arithmetic Holonomy & Sharp Diophantine Measures:** Complete the unconditional non-vanishing arithmetic holonomy bridge for $\pi$ on the quadratic Koebe slit domain ($1 - w = i$, $\log(1 - w) = i\pi / 2$) using split-Taylor Hankel determinants and Stieltjes moment positivity without auxiliary non-vanishing hypotheses, while advancing sharp irrationality exponents for $\zeta(2)$ via order-120 hypergeometric transformation groups ($\mu(\zeta(2)) < 5.45$), $\log 2$ via derivative-Legendre Padé approximants ($\mu(\log 2) < 3.9$), and constant-free Sylvester–Hanson least-common-multiple bounds below $2.954^n$.
3. **Nesterenko Modular Multiplicity Estimates on the Ramanujan Differential Ring:** Develop zero and multiplicity estimates for the Ramanujan derivation $D = q\frac{d}{dq}$ on $\mathbb{Q}[E_2, E_4, E_6]$ toward unconditional algebraic independence of $\pi, e^\pi, \Gamma(1/4)$ over $\mathbb{Q}$ — unconditionally discharging $\frac{\log\pi}{\pi} \notin \mathbb{Q}$ and injecting modular algebraic-independence constraints into coupled $(i\pi, \log\pi, e^\pi)$ tower lattices that fail in generic defect-one exponential fields!
4. **Complete Multi-Step Differential-Algebraic Assembly of the Ordered Involutive Barrier:** Discharge the multi-step differential-algebraic tower extension step and countable union construction over real-closed ordered fields with Shepherdson integer parts, completing the full unconditional classification of which axioms on $(R(i), E, <, Z_R)$ can and cannot see ${}^4\pi \notin \mathbb{Z}$.

### 1.3 Round 6 Explicit Stop-List
- Do NOT search inside unordered exponential-field algebra consistent with global Schanuel defect one at any tower height $h \ge 2$.
- Do NOT search two-factor $(A, K)$ product grids on free coupled tower lattices hoping to beat $\kappa_{\max}(r) = r/(r - 1) < 2$.
- Do NOT attempt uncoupled D-finite holonomy or polynomial Mahler functional equations on $z^z$ or finite polynomial sums of iterated exponentials.

---

## 2. Canonical Round 6 Mathematical Tracks & Deliverables Matrix

| ID | Tier | Mathematical Deliverable | Evidence Class | Expected Novelty Tag | External Review Required |
|---|---|---|---|---|---|
| **R6.1a** | **Bronze** | **Unconditional Five Exponentials & Pure Three-Value $\pi$-Tower Transcendence:** Unconditional proof of Five Exponentials via $\mathbb{G}_a \times \mathbb{G}_m^3$ directional-derivative zero estimates and unconditional transcendence in $\{\pi^{a\pi}, \pi^{a\pi^2}, \pi^{a\pi^3}\}$ ($a \in \mathbb{Q}^\times$) and $\{2^\pi, 2^{\pi^2}, 2^{\pi^3}\}$ | `formal proof` | `first formalization` | `no` |
| **R6.1b** | **Silver** | **Unconditional Hypothesis-Free Rank-Two Koebe Holonomy Measure for $\pi$:** Combine split-Taylor Hankel non-vanishing at $1 - w = i$ with Stieltjes positivity and conformal capacity to prove unconditional holonomy bounds $\mu(\pi) < 564/25$ (elementary) and $\mu(\pi) < 1509/100$ (asymptotic prime distribution) with zero unproved auxiliary hypotheses | `formal proof` | `first formalization` | `no` |
| **R6.2a** | **Silver** | **Rhin–Viola Permutation-Group Measure for $\zeta(2)$ & Derivative-Legendre $\log 2$ Bounds:** Machine-checked irrationality exponent $\mu(\zeta(2)) < 5.8$ (sharpening toward $< 5.45$ via hypergeometric group invariance) and $\mu(\log 2) < 4.1$ / $< 3.9$ | `formal proof` | `first formalization` | `no` |
| **R6.3a** | **Gold** | **Ramanujan Differential Multiplicity Estimate & Ordered Involutive Barrier Completion:** Multiplicity estimate for $D$-derivations on $\mathbb{Q}[P, Q, R]$ modulo invariant prime ideals toward Nesterenko's modular independence theorem, paired with the multi-step differential-algebraic completion of the real-closed ordered involutive barrier | `formal proof` | `first formalization` | `no` |
| **R6.4a–d** | **Breakthrough** | Primary unconditional targets carried forward (`R6.4a`: $\forall r \in \mathbb{Q}_{>0}, {}^4 r \in \mathbb{Z} \implies r \in \mathbb{Z}$; `R6.4b`: ${}^4(22/7) \notin \mathbb{Z}$; `R6.4c`: $\pi^\pi \notin \mathbb{Q}$; **`R6.4d` Primary**: ${}^4\pi \notin \mathbb{Z}$) | `formal proof` | `new mathematics` | `yes` |

## 3. Dated Primary Mathematical Sources (Verified 2026-11-29)
- Waldschmidt (2000), *Diophantine Approximation on Linear Algebraic Groups*, Grundlehren 326, Springer, Ch. 9–14; Philippon (1986), *Bull. Soc. Math. France* 114; Nesterenko (1996), *Mat. Sb.* 187(9), 1319–1348
- Calegari, Dimitrov & Tang (2024, 2025), *Algebraic and Arithmetic Properties of Holonomic Functions* & ICM Proceedings (`arXiv:2408.15403`, `arXiv:2510.04156`, Theorems 2.1, 2.6 & §3.2–3.3)
- Zeilberger & Zudilin (2020), *The Irrationality Measure of $\pi$ is at Most $7.103205334137\dots$*, *Moscow J. Comb. Number Theory* 9(4), 407–419; Rhin & Viola (1996), *Acta Arith.* 77(1), 23–56; Rukhadze (1987); Hata (1993), *Acta Arith.* 63(4), 335–349
- Zilber (2005), *Ann. Pure Appl. Logic* 132; Kirby (2010, 2013), *Bull. LMS* 42 & *Algebra & Number Theory* 7(4); Mourgues & Ressayre (1993), *J. Symbolic Logic* 58(2)

---

# PART II — MULTI-MODEL EXPLORATION, EXTENDED PRM HARNESS & EXECUTION INSTRUCTIONS

This pipeline instantiates [`../CLAUDE.md`](../CLAUDE.md) for **PiTower Round 6** on branch `pitower/round-6` (opened immediately as a **Draft PR** upon merging Round 5's [PR #6](https://github.com/iampat/proofs/pull/6) into `main`), streaming verified milestones every **5–10 minutes** with explicit **"What We Have Right Now vs. What Is Missing Right Now"** summaries and hourly independent Claude + Gemini Top-10 theorem guidelines.

## 4. Multi-Model Roster, Disjoint Ownership & Automated Gates

1. **Balanced Parallel Multi-Model Roster (`90/10` Exploration Rule):**
   - **Claude Fable 5.2 (`effort: max`, `isolation: "worktree"`) & Claude Opus 5.5 (`effort: ultrathink`, `isolation: "worktree"`):** `formal_lean/PiTower/Verified/` modules for `R6.1a` (`FiveExponentialsProof.lean`), `R6.2a` (`RukhadzeHataLogTwoMeasure.lean`, `RhinViolaZetaTwoMeasure.lean`), and `R6.3a` (`OrderedExpBarrierTheoremB.lean`, `RamanujanMultiplicityEstimate.lean`).
   - **Gemini 4 Neon (`xhigh`, `isolation: "worktree"`), Gemini 4 Hydrogen (`xhigh`), & Gemini 4 Argon (`high`):** `formal_lean/PiTower/Verified/` modules for `R6.1b` (`CdtKoebeRankTwoMeasure.lean`), `PureCubicGelfondIndependence.lean`, `HansonFiveTupleAndIteratedLcm.lean`, and certified Python PRM search harnesses in `prm_search/`.
   - **Hourly Independent Strategic Advisors (`claude-opus-5-5` `ultrathink` + `gemini-4-hydrogen` `xhigh`, `isolation: "shared"`, read-only):** Zero cross-visibility independent Top-10 concrete theorem rankings recorded in `curriculum_memory/HOURLY_TOP10_GUIDELINES.md` and shared with all provers explicitly as guidelines (not an order).
2. **All 6 Automated Acceptance Gates (`make verify` / `.github/workflows/verify.yml`):**
   - Gate 1: `.venv/bin/pytest witness_search/ redteam_filter/ curriculum_memory/ contracts/ diophantine_lab/ irrationality_lab/ compute_frontier/ prm_search/ -v`
   - Gate 2: `.venv/bin/python -m redteam_filter.self_test`
   - Gate 3: `(cd formal_lean && lake build && lake build PiTower.ComparatorChallenge)`
   - Gate 4: Hardened forbidden-token grep across `formal_lean/PiTower/Verified/` (`test "$rc" -eq 1`)
   - Gate 5: `(cd formal_lean && lake env lean ../scripts/audit_axioms.lean)` + `lake comparator --inadvisably-no-sandbox`
   - Gate 6: `.venv/bin/python scripts/verify_round_integrity.py --mode <draft|final>`
