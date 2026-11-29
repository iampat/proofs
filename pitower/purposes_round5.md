# PART I — MATHEMATICAL PROBLEM, SEARCH SPACES & GUARDRAILS

## 1. Round 5 Mission & Baseline After Round 4

### 1.1 Primary Problem & What Rounds 1–4 Permanently Closed
The primary benchmark question remains whether the height-4 right-associative power tower over $\pi$,
$${}^4\pi = \pi^{\pi^{\pi^\pi}},$$
is an integer.

Rounds 1–4 established a complete structural map of provably barren vs. live mechanisms:
1. **Uncoupled Real-Closed & Involutive Exponential-Field Algebra Closed (Round 4 Track IV):** Even over a countable real closed field $R$ ($F = R(i)$ algebraically closed exponential field) equipped with Shepherdson integer part $Z_R$, strict real convexity $E(x) > 1 + x$ ($x \ne 0$), conjugation symmetry $E(\bar{z}) = \overline{E(z)}$, cyclic kernel $2i\pi_R\mathbb{Z}$ ($3 < \pi_R < 4$), AND Lindemann–Weierstrass, Baker's theorem, Algebraic Independence of Logarithms, Four and Six Exponentials, and Schanuel's statement up to tuple size $4$, there exists an unconditional counterexample model with ${}^4\pi_R = N \in \mathbb{Z} \subseteq Z_R$. Conversely, adjoining the single unit-circle derivative-scale axiom $T_{\text{trig}}: |E(ix) - 1 - ix| \le x^2$ collapses every non-archimedean model directly to ${}^4\pi \in \mathbb{Z}$ in standard $\mathbb{R}$.
2. **Convergent-Based Diophantine, `abc`, Baker–Matveev & $p$-Adic Tower Reductions Closed (Round 4 Track II):** Across $20{,}002$ certified continued-fraction partial quotients of ${}^3(22/7)$, explicit `abc` bounds carry $\operatorname{rad}(pqN)$ (strictly dominated by unconditional two-logarithm linear-form bounds from $k = 9$ onward), $7$-adic valuation $|(22/7)^{b_1} N^{-b_2} - 1|_7 \ge 7^{b_1} > 1$ blocks Yu's $p$-adic squeeze, and the nearest-integer decoy $\theta_0 = \ln N_0 / \ln r$ matches ${}^3(22/7)$ to $2.52 \times 10^{18}$ bits.
3. **Rank-2/3 Hypergeometric CMFs & 2-Term WZ Trajectories on $L(2, \chi_{-3})$ and Catalan's Constant $G$ Closed (Round 4 Track III):** Across $9{,}758$ rank-2/3 CMF rays and $676$ Wilf–Zeilberger rays, 2-term WZ trajectories top out at efficiency $c_0/c_2 = 0.599 < 1$ on $L(2, \chi_{-3})$ (2-adic vs. 3-adic reciprocity wall) and $0.261 < 1$ on Catalan's constant $G$, while Sun's twisted Catalan series retains a strictly positive prime-valuation residual $T'_B / B^2 \in [+0.37, +0.46] > 0$ even after optimal 2-adic cancellation.
4. **Uncoupled Mahler, Arithmetic Holonomy & Single-Point Pila–Wilkie Shortcuts on Power Towers Closed (Round 4 Track I/II):** Power towers violate D-finite holonomy growth, carry no Mahler $z \mapsto z^d$ invariance, and defeat single-point Pila–Wilkie at $(1, N)$ via $[\mathbb{Q}(1, N) : \mathbb{Q}] = 1$.

### 1.2 Round 5 Strategic Focus: Three High-Leverage Structural Pillars
Round 5 directs multi-model exploration and deterministic formalization strictly at the three live frontiers isolated by Round 4:
1. **Coupled Rank-4 $(i\pi + \text{Tower})$ Laurent Interpolation Determinants & Waldschmidt Subgroup Bounds:** Round 4 proved unconditionally that $\dim_{\mathbb{Q}}\operatorname{span}_{\mathbb{Q}}\{1, \pi, \pi^\pi, {}^3\pi\} \ge 3$, forcing the 5-element coupled complex exponent set $\{i\pi,\ \log\pi,\ \pi\log\pi,\ \pi^\pi\log\pi,\ {}^3\pi\log\pi\} \subset \mathbb{C}$ to have $\mathbb{Q}$-rank $\ge 4$ unconditionally while its exponentials $(-1, \pi, \pi^\pi, {}^3\pi, {}^4\pi)$ generate a field of transcendence degree $\le 3$ under ${}^4\pi \in \mathbb{Z}$. Explore Laurent interpolation determinants and Waldschmidt's Subgroup / Large Transcendence Degree Theorems on this coupled rank-4 lattice to prove the sharpest unconditional transcendence-degree lower bounds on $\mathbb{Q}(\pi, \log\pi, \pi^\pi, {}^3\pi, {}^4\pi)$ and isolate the exact analytic zero-estimate/multiplicity threshold needed for ${}^4\pi \notin \mathbb{Z}$.
2. **Slit-Domain Conformal & Modular-Uniformization Optimization in Arithmetic Holonomy:** Optimize slit-avoiding conformal, strip/dihedral, and modular $q$-uniformization pullbacks $\varphi : D(0, R) \to \mathbb{C} \setminus C$ inside Calegari–Dimitrov–Tang's single-place holonomy functional $\mu_{\text{hol}} = \frac{E}{1 - \sqrt{1 - S/\alpha}}$ across $\pi$, $\zeta_2(5)$, $L(2, \chi_{-3})$, and Catalan's constant $G$ (quantifying the multi-slit Koebe $4^{1/d}$ capacity barrier vs. integral modular $q$-expansions).
3. **Subharmonic Potential Bound (`S5`) & Complete Real-Closed Ordered Barrier Assembly:** Formalize the remaining analytic ingredients connecting boundary growth, Vandermonde/Fekete–Szegő potential bounds, and prime-number-theorem denominator asymptotics in arithmetic holonomy alongside the full end-to-end assembly of the real-closed ordered involutive barrier.

### 1.3 Round 5 Explicit Stop-List
- Do NOT re-scan uncoupled unordered or real-closed exponential-field algebra without $T_{\text{trig}}$, convergent-based `abc`/Baker/$p$-adic bounds on ${}^4(p/q)$, or rank-2/3 hypergeometric 2-term WZ-CMFs on $L(2, \chi_{-3})$ and $G$.
- Do NOT claim unconditional irrationality or transcendence from conditional holonomy or Schanuel bridges unless every hypothesis parameter is unconditionally discharged.

---

## 2. Canonical Round 5 Mathematical Tracks & Deliverables Matrix

| ID | Tier | Track | Mathematical Deliverable | Evidence Class | Expected O5 Novelty Tag | External / Human Gate |
|---|---|---|---|---|---|---|
| **R5.1a** | **Bronze** | II | **Coupled Rank-4 $(i\pi + \text{Tower})$ Laurent & Waldschmidt Transcendence Audit:** Exact symbolic/interval audit of Laurent interpolation determinants and Waldschmidt's Subgroup Theorem on $\{i\pi, \log\pi, \pi\log\pi, \pi^\pi\log\pi, {}^3\pi\log\pi\}$, certifying the sharpest unconditional transcendence-degree lower bound and exact zero-estimate residual | `certified computation` | `routine` | `no` |
| **R5.1b** | **Silver** | II | **Formalize Unconditional Coupled Rank-4 Exponent Independence & Large-Transcendence Corollaries:** Machine-check $\dim_{\mathbb{Q}}\operatorname{span}_{\mathbb{Q}}\{i\pi, \log\pi, \pi\log\pi, \pi^\pi\log\pi, {}^3\pi\log\pi\} \ge 4$ and its conditional/unconditional Six-Exponentials & Waldschmidt corollaries | `Lean kernel` | `first formalization` | `no` |
| **R5.2a** | **Silver** | III | **Slit-Domain Conformal & Modular Holonomy Optimizer:** Dual-method interval certification of CDT Theorem 2.6 $\mu_{\text{hol}}$ across $\pi$, $\zeta_2(5)$, $L(2, \chi_{-3})$, and Catalan's constant $G$, including the symmetric multi-slit Koebe $4^{1/d}$ capacity barrier and modular $q$-pullback denominators | `certified computation` | `numerical` | `no` |
| **R5.3a** | **Gold** | I | **Hadamard / Subharmonic Potential & Jet-Determinant Holonomy Formalization:** Machine-check Hadamard's determinant inequality, multi-point jet evaluation bounds, or PNT-free explicit Chebyshev denominator bounds tightening CDT's §3.3 holonomy bridge | `Lean kernel` | `first formalization` | `no` |
| **R5.4a–d** | **Breakthrough** | II | Primary unconditional targets carried forward (`R5.4a`: $\forall r \in \mathbb{Q}_{>0}, {}^4 r \in \mathbb{Z} \implies r \in \mathbb{Z}$; `R5.4b`: ${}^4(22/7) \notin \mathbb{Z}$; `R5.4c`: $\pi^\pi \notin \mathbb{Q}$; **`R5.4d` Primary**: ${}^4\pi \notin \mathbb{Z}$) | `Lean kernel` | `new mathematics` | `yes` |

## 3. Dated Primary Sources (Verified 2026-11-28)
- Calegari, Dimitrov & Tang (`arXiv:2408.15403`, Aug 2024; `arXiv:2510.04156`, Oct 2025 ICM Proceedings, Theorems 2.1, 2.6, 5.1 & §3.3)
- Waldschmidt (2000), *Diophantine Approximation on Linear Algebraic Groups*, Grundlehren 326, Springer, Ch. 9–14; Laurent (1994, 2008); Roy (2001); Brownawell (1974); Diaz (1989)
- Leibtag et al. (`arXiv:2610.27799`, Oct 2026); Litsey (Oct 2026); Wachs (`arXiv:2609.22339`, Sep 2026)
- Kirby (2013), *Algebra & Number Theory* 7(4); Mourgues & Ressayre (1993), *J. Symbolic Logic* 58(2); Nesterenko (1996), *Mat. Sb.* 187(9)

---

# PART II — MULTI-MODEL EXPLORATION, EXTENDED PRM HARNESS & EXECUTION INSTRUCTIONS

This pipeline instantiates [`../CLAUDE.md`](../CLAUDE.md) for **PiTower Round 5** on branch `pitower/round-5` (opened immediately as a **Draft PR** after merging Round 4's PR #5 into `main`), streaming verified milestones every **5–10 minutes** with explicit **"What We Have Right Now vs. What Is Missing Right Now"** summaries.

## 4. Multi-Model Roster, Disjoint Ownership & Automated Gates

1. **Parallel Multi-Model Roster (`90/10` Exploration Rule):**
   - **Claude Fable 5.2 (`effort: max`, isolated worktrees):** `prm_search/fable_conformal_holonomy.py`, `prm_search/double_lock_laurent_probe.py`, `curriculum_memory/{CONFORMAL_HOLONOMY_FABLE,DOUBLE_LOCK_LAURENT_TRANSCENDENCE}.md`.
   - **Claude Opus 5.5 (`effort: ultrathink`, isolated worktrees) & Gemini 4 Neon (`xhigh`, `/swarm`):** `formal_lean/PiTower/Verified/` modules for `R5.1b` (coupled rank-4 complex exponent lattice) and `R5.3a` (Hadamard / jet-determinant holonomy bounds).
   - **Gemini 4 Hydrogen (`xhigh`, `/swarm`):** `prm_search/conformal_holonomy_optimizer.py` & `curriculum_memory/CONFORMAL_HOLONOMY_OPTIMIZATION.md`.
2. **All 6 Automated Acceptance Gates (`make verify` / `.github/workflows/verify.yml`):**
   - Gate 1: `.venv/bin/pytest witness_search/ redteam_filter/ curriculum_memory/ contracts/ diophantine_lab/ irrationality_lab/ compute_frontier/ prm_search/ -v`
   - Gate 2: `.venv/bin/python -m redteam_filter.self_test`
   - Gate 3: `(cd formal_lean && lake build)`
   - Gate 4: Hardened forbidden-token grep across `formal_lean/PiTower/Verified/` (`test "$rc" -eq 1`)
   - Gate 5: `(cd formal_lean && lake env lean ../scripts/audit_axioms.lean)` + Linux `lake comparator`
   - Gate 6: `.venv/bin/python scripts/verify_round_integrity.py --mode <draft|final>`
