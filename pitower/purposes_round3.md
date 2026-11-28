/swarm Advance PiTower (Round 3) under `../CLAUDE.md` — collaborating equally between Gemini 4 and Claude Fable 5.2 across every phase — to wire enforceable O1–O5 CI gates in Phase 0, prove stronger unconditional depth-2/3 corollaries and clean-room Six Exponentials $\pi$-power-tower disjunctions in Lean 4, attack the uniform level-4 rational tower frontier, run an honest orthogonal irrationality-measure engine with Bai/Giraudin audit, rigorously test the model-theoretic exponential-field barrier (and attempt its Lean 4 formalization), and if ${}^4\pi \notin \mathbb{Z}$ remains open complete the dual-model post-mortem and `purposes_round4.md` (or `ROUND3_PARK_MEMO.md`), verify CI, and merge via PR into `main`.

---

# PART I — MATHEMATICAL PROBLEM, FRONTIER & GUARDRAILS

Repository governance, oracle definitions (`O1–O5`), Two Keys, Author-Is-Never-Judge, Protocols 1–4, and Round $N \to N+1$ / `PARK` lifecycle rules are defined in the repository playbook (`CLAUDE.md`) and apply verbatim without restatement here.

## 1. Honest Round 1–2 Baseline & Where the Real Wall Stands

### 1.1 Round 1–2 O5 Claims Ledger (Retrospective Audit, 2026-11-28)
Leading with claims rather than theorem count:

| Round 1–2 Result | O5 Novelty Tag | Evidence Class | External / Human Gate | Dated Notes (2026-11-28) |
|---|---|---|---|---|
| Single-variable Hermite–Lindemann ($\pi, e, \ln\alpha$ transcendental) | `re-formalization (prior: Bernard ITP 2017; Eberl AFP; Mathlib AnalyticalPart)` | `Lean kernel` | `no` | Independent Lean 4 proof |
| Complex/real Gelfond–Schneider ($2^{\sqrt{2}}, e^\pi, e^{-2\pi}$, fake-$\pi$ decoy $T^T=2$) | `re-formalization (prior: Karatarakis–Wiedijk, arXiv:2603.24823)` | `Lean kernel` | `no` | Independent Lean 4 proof ($e^{-2\pi}$ proved via $e^\pi$) |
| Kernel-certified ${}^2\pi \notin \mathbb{Z}$, ${}^3\pi \notin \mathbb{Z}$, exact $666{,}262{,}452{,}970{,}848{,}504$-digit ${}^4\pi$ bounds | `routine` | `Lean kernel` | `no` | Floor-computed rational/dyadic enclosures |
| Ultra-close fourth super-root decoy ($0 < t - \pi < 3^{-3^{27}},\ {}^4 t \in \mathbb{Z},\ e^{it}\neq -1$) & dim-5 rank gap | `routine` | `Lean kernel` | `no` | Finite counting / IVT arguments |
| Conditional Schanuel reductions, ${}^5\pi \notin \mathbb{Q}[\pi]$, Nesterenko modular lift | `restatement (conditional)` | `Lean kernel` | `no` | Last two are hypothesis laundering (retired) |
| 36,000-digit CF scan of ${}^3\pi$ & 2,000-dps PSLQ norm bounds | `numerical` | `certified computation` | `no` | Diagnostic only; excludes ${}^3\pi \in \mathbb{Q}$ which would actually help |

**Critical Lean 4 Prior-Art Finding (verified 2026-11-28):**
- Full **multivariate Lindemann–Weierstrass** is already formalized in Lean 4 in `mathlib4 PR #28013` (Yuyang Zhao, updated 2026-11-24, continuing `#6718`) and in `carlok/diaz-modulus-lean` (Aug–Nov 2026, v4.36.0; absent only from Mathlib `master`), alongside earlier Lean 3 (`astrainfinita/transcendental`), Coq (Bernard, ITP 2017), and Isabelle AFP (Eberl) proofs.
- **Six Exponentials** (Lang 1966; Ramachandra 1967/68), **Five Exponentials** (Waldschmidt 1988), **Brownawell–Waldschmidt / Schneider's 8th problem** (Waldschmidt 1973; Brownawell 1974), **Baker's theorem**, and **Roy's strong six exponentials** (Roy 1992) are also already reported formalized in `carlok/diaz-modulus-lean` (with extracted `carlok/six-exponentials-lean`), `ChironTheCentaur/rh-lab-ca-maximizers`, `LeanPool/lean-pool`, and `telaviv/strong-six-exponentials`.
- None of those results may be claimed as a `first formalization` in Round 3. By contrast, a 2026-11-28 search across Mathlib `master`, open Mathlib PRs, and GitHub found no Lean 4 formalization of **Nesterenko's algebraic independence of $\pi, e^\pi, \Gamma(1/4)$** (only `axiom`/`sorry` stubs) or **Kirby–Zilber abstract partial exponential-field free extensions** (adjacent unlicensed repo `michael-haufschild-gib/hgt` works only with Kirby predimension inside $\mathbb{C}$; keep T4.2 strictly clean-room).

### 1.2 The Real Mathematical Wall Is $\exp/\log$ Nesting Depth, Not $\pi$
Define a syntactic bookkeeping upper bound $E_0 = \overline{\mathbb{Q}}$ and $E_{k+1} = \overline{E_k(\exp(E_k), \log(E_k))}$:

| Constant(s) | Depth Bound | Mathematical Status (checked 2026-11-28; Waldschmidt 2000, Ch. 1) |
|---|---|---|
| $\pi, e, \ln 2$ | 1 | Each transcendental; $1, \pi, \ln 2$ are $\overline{\mathbb{Q}}$-linearly independent (Baker); mixing $\exp$- and $\log$-values (e.g. $e + \pi$) is open even at depth 1 |
| $2^{\sqrt{2}}, e^\pi$ | 2 | Settled by Gelfond–Schneider / Baker ($\exp(\text{alg} \times \log \text{alg})$ only) |
| $\ln\pi, e^e$ | 2 | Irrationality **open** (Waldschmidt 2000, Ch. 1; note $\ln\pi \in \mathbb{Q} \iff \pi = e^r \iff (\exp(i e^r) = -1 \wedge 3 < e^r < 4)$) |
| $\pi^\pi, 2^{2^{\sqrt{2}}}, {}^4(22/7)$ | 3 | Irrationality **open** (Waldschmidt 2000, Ch. 1); only unconditional disjunctions known, and ${}^2\pi \notin \mathbb{Z}$ is known only via its floor |
| ${}^3\pi$ | 4 | Non-integrality proved **only** via computing the floor |
| ${}^4\pi$ | 5 | Primary open target |

Structural **floor-free** reach of "${}^h x \in \mathbb{Z} \implies x \in \mathbb{Z}$":
- **Rational $x = p/q > 0$:** Provable unconditionally for **$h \le 3$**: for $h = 2$, an elementary prime-factorization lemma proves $r^r \notin \mathbb{Q}$ for every non-integer rational $r > 0$; for $h = 3$, **one** application of Gelfond–Schneider (base $r \neq 0, 1$, irrational algebraic exponent $r^r$) proves ${}^3 r$ is transcendental. The first open case is **${}^4(p/q)$** (e.g. ${}^4(22/7)$ with $\approx 7.58 \times 10^{17}$ digits), sitting at the depth-3 wall with **zero $\pi$-identities required**.
- **Algebraic irrational $x$:** Provable for $h \le 2$; ${}^3\alpha$ is open.
- **$\pi, e$:** Provable for $h \le 1$; $\pi^\pi, e^e$ are open.

**Structural Consequence:** Neither Four Exponentials nor Algebraic Independence of Logarithms of Algebraic Numbers yields $\ln\pi \notin \mathbb{Q}$ or $\pi^\pi \notin \mathbb{Q}$. The genuinely on-path statements are families of Schanuel instances: $(i\pi, \ln\pi)$ for $\ln\pi$, $(i\pi, \ln\pi, \pi\ln\pi)$ for $\pi^\pi$, $(\ln r, r^r\ln r, \ln N)$ for ${}^4 r$ ($r > 1$ non-integer, $N \ge 2$), and the 5-tuple for ${}^4\pi$.

### 1.3 Seven Round 1–2 Flaws Retired in Round 3
1. **Inverted `(2k+1)*pi` Gate:** $3\pi, 5\pi$ are sibling true positives; rejecting methods on them punished generality, and $-\pi$ is not a valid real-power base. Replaced with O3 true negatives (non-integer real fourth super-roots $t_N$ and Lean hypothesis-necessity witnesses).
2. **Overstated Exponential-Matrix Vacuum:** Round 2's vacuum lemma only covered matrices containing $e^{\ln\pi} = \pi$. Choosing $x = (a\ln\pi, a\pi\ln\pi)$ and $y = (\pi, \pi^2, \pi^3)$ avoids $e^{\ln\pi}$ completely and yields unconditional transcendence disjunctions on $\pi^{a\pi^k}$. The true obstruction for ${}^4\pi$ is lack of multiplicative grid closure in $\{1, \pi, {}^2\pi, {}^3\pi\}$.
3. **Hypothesis Laundering:** Contrapositives (${}^5\pi \notin \mathbb{Q}[\pi]$) and over-strong ad hoc lifts (Nesterenko modular lift) are retired.
4. **Misaligned CF/PSLQ & AST Search:** Retired; ${}^3\pi \in \mathbb{Q}$ would help prove ${}^4\pi$ transcendental, and finite-precision approximation requires precision $p^* \approx 2.21328 \times 10^{18}$ bits.
5. **Stale $\mu(\pi)$ Benchmark & Literature Corrections:** Within the classical contour-integral family, Duan (`duanjr/pi-irrationality-measure`, Aug 2026) claims $7.102252364091047$, Bai (`arXiv:2609.11276`, 10 Sep 2026; Lean formalization reported in `frenzymath/PiIrrationalityMeasure`) claims $\mu(\pi) < 7.101862832357$, and Niedbala Giraudin (`arXiv:2609.37459`, 28 Sep 2026) proves a closed-form law for the Salikhov–Zeilberger–Zudilin–Bai family with computational evidence of a family floor $\approx 7.101862832356$ at Bai's point. Outside contour integrals, OpenAI (`openai/math` family 017, 24 Sep 2026, unrefereed with public Lean formalization) claims the optimal $\mu(\pi) = 2$, and Liu–Jiang–Zhang (`arXiv:2610.10192`, Oct 2026, plus four public Lean repos) claim $\mu(\log r) = 2$ for positive rational $r \neq 1$. Meanwhile, Calegari–Dimitrov–Tang (`arXiv:2408.15403`, Aug 2024; `arXiv:2510.04156`, Oct 2025, Theorem 5.1 giving a new holonomy proof of transcendence of $\pi$ and $\mu(L(2, \chi_{-3})) \le 24{,}781$ alongside effective $S$-unit / Thue–Mahler bounds) remain at depth 1, strictly orthogonal to $\ln\pi$ and $\pi^\pi$.
6. **Counting Meta-Theorems vs. Model-Theoretic Barriers:** Upgraded via Track IV (Kirby 2010, 2013; Zilber 2005), with explicit scope caveats.
7. **Precision Bound & "Sublinear" Non-Goal:** The precision requirement $p^* = \log_2 |d({}^4 x)/dx|_\pi \approx 2.21328 \times 10^{18}$ bits is already proved within 67.08 bits; Fourier/Poisson/Mellin/CRT are circular, so Track V is strictly a concise brute-force cost model.

### 1.4 Round 3 Explicit Stop-List
- Do NOT require $\ln\pi \notin \mathbb{Q}$ or $\pi^\pi \notin \mathbb{Q}$ below Breakthrough.
- Do NOT run AST search on ${}^4\pi$, add CF/PSLQ digits on ${}^3\pi$, claim `first formalization` credit for `re-formalization` theorems, or add hypothesis-laundering wrappers.
- Do NOT search for "sublinear" algorithms for $\operatorname{frac}(\exp(y))$.

---

## 2. Canonical Mathematical Tracks & Deliverables Table

Exact Lean signatures are **deliberately omitted** from Part I to preserve Protocol 1 blind double derivation in Phase 0.

### Track I (Main Track): Unconditional Transcendence Lattice
- **T1.1 (Bronze — Uniform Rational Towers $h \le 3$, O2):** For every non-integer rational $r > 0$, prove (a) $r^r$ is irrational (elementary prime-factorization lemma), (b) $r^{r^r}$ is transcendental (one Gelfond–Schneider application), and (c) uniformly for all rational $r > 0$ and $h \in \{1, 2, 3\}$, ${}^h r \in \mathbb{Z} \implies r \in \mathbb{Z}$.
- **T1.2 (Bronze — Uniform $\ln\pi$ vs. $\pi^{a\pi}$ Disjunction):** For every nonzero real algebraic $a$, if $\ln\pi$ is algebraic then $\pi^{a\pi}$ is transcendental (via $(-1)^{-i a \ln\pi}$, specializing at $a = 1$ to $\pi^\pi$). *(Hypothesis necessity for "$\ln\pi$ algebraic" is open: `necessity: open`.)*
- **T1.3 (Bronze — Uniform $e^{a\pi}$ Transcendence):** For every nonzero real algebraic $a$, $e^{a\pi}$ is transcendental (uniformly implying $e^{\pi\sqrt{n}} \notin \mathbb{Q}$ for all $n \ge 1$ and $e^{\pi\sqrt{163}} \notin \mathbb{Z}$ with zero numerics).
- **T1.4a (Silver — Clean-Room Six Exponentials):** Clean-room `re-formalization` (no `first formalization` credit) of Lang–Ramachandra's Six Exponentials Theorem using a **1-variable** complex auxiliary function $F(z) = P(e^{x_1 z}, e^{x_2 z})$ vanishing on the rank-3 subgroup $\mathbb{Z} y_1 + \mathbb{Z} y_2 + \mathbb{Z} y_3$ plus extrapolation.
- **T1.4b (Silver — Uniform $\pi$-Power-Tower Disjunctions):** Unconditional corollary of T1.4a: for every nonzero real $a$, at least one of $\pi^{a\pi}, \pi^{a\pi^2}, \pi^{a\pi^3}, \pi^{a\pi^4}$ is transcendental (choosing $x = (a\ln\pi, a\pi\ln\pi)$, $y = (\pi, \pi^2, \pi^3)$; specializing at $a = 1$ to $\pi^{\pi^k}$, $k \in \{1,2,3,4\}$).
- **T1.5 (Optional Gold Slot — Verified Unformalized Track I Target):** Filled during Phase 0 ONLY if both families independently verify zero Lean 4 prior art across Mathlib `master`, open Mathlib PRs, and GitHub (for example, a genuinely unformalized analytic/algebraic component toward Nesterenko's theorem). If no tractable unformalized Track I theorem is selected in Phase 0, this slot remains closed and Gold is determined by `{T3.3, T4.2}`.

### Track II (Breakthrough Frontier): Level-4 Rational Towers & Primary Target
Isolates the depth-3 wall with zero $\pi$-identities alongside the primary ${}^4\pi$ target:
- **T2.1a (Bronze — Unconditional Edge Cases & Linear Independence):** Prove unconditionally: (i) for $0 < r < 1$, ${}^4 r \in (0, 1)$ hence ${}^4 r \notin \mathbb{Z}$; (ii) for $r > 1$, ${}^4 r > 1$ (excluding $N \le 1$); and (iii) for every non-integer rational $r > 1$ and every integer $N \ge 2$, the triple $(\ln r,\ r^r \ln r,\ \ln N)$ is **unconditionally $\mathbb{Q}$-linearly independent** (no ${}^4 r = N$ hypothesis needed; proved via $r^r \notin \mathbb{Q}$, Gelfond–Schneider, and unique prime factorization).
- **T2.1b (Bronze — Technical Evaluation of Roy 2001):** Critical mathematical evaluation of Roy's (2001) small-value algebraic criterion equivalent to Schanuel, identifying concrete obstructions and potential specialization to $(\ln r, r^r \ln r, \ln N)$.
- **T2.2 (Reference Only, No Tier Credit):** For every non-integer rational $r > 1$ and integer $N \ge 2$, the $(r, N)$-indexed 3-tuple Schanuel instance ($\mathbb{Q}$-linear independence of $(\ln r, r^r\ln r, \ln N)$ implies transcendence degree $\ge 3$) excludes ${}^4 r = N$.
- **T2.3a–T2.3d (Breakthrough — All Four Frozen in Phase 0):**
  - **T2.3a:** Unconditional uniform proof of $\forall r \in \mathbb{Q}_{>0},\ {}^4 r \in \mathbb{Z} \implies r \in \mathbb{Z}$ (O2 uniform).
  - **T2.3b:** Unconditional proof of ${}^4(22/7) \notin \mathbb{Z}$ (beyond brute force).
  - **T2.3c:** Unconditional irrationality of $\pi^\pi$ or $2^{2^{\sqrt{2}}}$ (exempt from O2 per `CLAUDE.md` §2.2).
  - **T2.3d (Primary Target):** Unconditional proof of ${}^4\pi \notin \mathbb{Z}$.
  - *Discriminating O3 true negatives for T2.3a/T2.3d:* non-integer real fourth super-roots $t_N$ solving ${}^4 t_N = N$ (irrationality of $t_N$ is itself open, so only non-integrality is asserted).

### Track III (Orthogonal Experimental Mathematics): Irrationality-Measure Engine
Explicitly orthogonal to ${}^4\pi$ (depth-1 periods and $L$-values):
- **T3.1 (Bronze — O4 Blind Reproduction of Peer-Reviewed Benchmarks):** From integrand parameters alone, reproduce Hata (1993: $\mu(\pi) \le 8.016046$), Salikhov (2008: $\mu(\pi) \le 7.606308\dots$), and Zeilberger–Zudilin (2020: $\mu(\pi) \le 7.103205334137\dots$). Every benchmark MUST verify exact rational linear forms $a_n + b_n \pi$ for $n \le 200$ with full $p$-adic denominator valuation checks, compute the asymptotic exponent via two independent methods (saddle points AND recurrence characteristic roots) in interval arithmetic, and reject degenerate 3-term forms in $(1, \pi, \ln 2)$.
- **T3.2a (Silver — Computational Replication of the Bai–Giraudin Contour-Integral Limit):** Independent numerical/exact replication of Bai (`arXiv:2609.11276`, claiming $\mu(\pi) < 7.101862832357$ within the Salikhov–ZZ contour-integral family; superseded globally if `openai/math`'s Sep 2026 $\mu(\pi) = 2$ claim stands) and Niedbala Giraudin (`arXiv:2609.37459`, closed-form law and local family floor $\approx 7.101862832356$). Either confirmation or refutation counts.
- **T3.2b (Silver — Proof-Level Audit of Giraudin's Closed-Form Law & Bai's Chamber):** Independent mathematical and statement-level audit of Niedbala Giraudin's (`arXiv:2609.37459`) closed-form law, Machin-like necessity condition, and local optimality derivation, plus Bai's arithmetic denominator chamber (noting that `frenzymath/PiIrrationalityMeasure` already reports a third-party Lean formalization of Bai's theorem, so `T3.2b` carries tag `routine`, zero formalization credit).
- **T3.3 (Gold — Certified New Bound Against Full Late-2026 Baseline):** Establish a certified irrationality-measure upper bound strictly below the lowest unrefuted public claim swept in Phase 0 (since `openai/math` claims $\mu(\pi) = 2$ and `arXiv:2610.10192` claims $\mu(\log 2) = 2$, the $\pi$ and $\log 2$ branches are closed unless a concrete flaw in those artifacts is exhibited; remaining depth-1 period baselines as of 2026-11-28 include $\zeta(2) < 4.62675$ in `arXiv:2610.27799` after Giraudin's $< 5.0193784$ in `arXiv:2610.02912`, $\zeta(3) < 5.4197$ in `arXiv:2610.27799` / unvetted $< 4.974$, Catalan $G \le 270$, and $L(2, \chi_{-3}) \le 13.6839$ — making `T4.2` the primary unpreempted Gold target).

### Track IV: Model-Theoretic Exponential-Field Barrier
- **T4.1 (Silver — Blind-Audited Paper Proof):** Rigorously prove (using Kirby 2010, 2013 `arXiv:0912.4019` and Zilber 2005 free kernel-preserving extensions) whether there exists an algebraically closed exponential field with surjective $\exp_F$ (an **ELA-field**, per Kirby 2013) of characteristic $0$ with standard cyclic kernel $2\pi_F i \mathbb{Z}$ (fixing $\pi_F$ and $i$ up to sign) satisfying the statements of Lindemann–Weierstrass, Baker's theorem, and the *conjecture* of Algebraic Independence of Logarithms of Algebraic Numbers — and testing whether it also satisfies **Four and Six Exponentials over all of $F$** — while admitting a branch with ${}^4\pi_F \in \mathbb{Z}$. *(Note: an unverified sketch suggests the full-$F$ case may follow routinely from algebraic independence of logarithms over the base, so expect `routine` unless genuinely stronger properties are separated; explicitly document that an algebraic field barrier does NOT rule out order-theoretic or complex-analytic arguments.)*
- **T4.2 (Gold — Lean 4 Finite Partial-Field Barrier, Staged O1 Freeze):** Minimum required mathematical content: formalize a finite partial exponential-field structure with a cyclic-kernel generator $\pi_F$ and a 5-point configuration encoding ${}^4\pi_F \in \mathbb{Z}$, and prove that it embeds into a free kernel-preserving extension preserving non-negativity of Zilber's predimension $\delta$ over $\overline{\mathbb{Q}}$ (verified absent from Lean 4 as of 2026-11-28). Exact Lean signature frozen via Protocol 1 after T4.1 passes Protocol 2.

### Track V (Bronze Only): Brute-Force Computational Cost Model
- **T5.1 (Bronze):** Concise, auditable engineering cost model and two-precision regression ladder calibrating $p^* = \log_2 |d({}^4 x)/dx|_\pi \approx 2.21328 \times 10^{18}$ bits (67.08-bit gap to the Round 2 super-root bound; 276.7 PB per operand), storage/time/verification scaling against the 314-trillion-digit $\pi$ world record (StorageReview & Micron, completed 18 Nov 2025, Guinness World Record; $2{,}122\times$ scale ratio, order $10^4$ server-years and multi-exabyte storage), verified at two distinct guard precisions on the four-rung ladder: $5/2$ ($3{,}407$ digits, `0.26501519…`), $27/10$ ($866{,}028$ digits, `0.57142477…`), $e$ ($1{,}656{,}521$ digits, `0.22120299…`), and $14/5$ ($43{,}617{,}952$ digits, `0.50574803…`).

### Master Mathematical Deliverables & Tier Matrix

| ID | Tier | Track | Evidence Class | Expected O5 Novelty Tag | External / Human Gate |
|---|---|---|---|---|---|
| **T1.1** | **Bronze** | I | `Lean kernel` | `routine` | `no` |
| **T1.2** | **Bronze** | I | `Lean kernel` | `routine` | `no` |
| **T1.3** | **Bronze** | I | `Lean kernel` | `routine` | `no` |
| **T2.1a** | **Bronze** | II | `Lean kernel` | `routine` | `no` |
| **T2.1b** | **Bronze** | II | `LLM-audited (unrefereed)` | `routine` | `no` |
| **T3.1** | **Bronze** | III | `certified computation` | `numerical` | `no` |
| **T5.1** | **Bronze** | V | `certified computation` | `numerical` | `no` |
| **T1.4a** | **Silver** | I | `Lean kernel` | `re-formalization (prior: carlok/diaz-modulus-lean, ChironTheCentaur/rh-lab-ca-maximizers, LeanPool/lean-pool, telaviv/strong-six-exponentials)` | `no` |
| **T1.4b** | **Silver** | I | `Lean kernel` | `routine` | `no` |
| **T3.2a** | **Silver** | III | `certified computation` | `numerical` | `no` |
| **T3.2b** | **Silver** | III | `LLM-audited (unrefereed)` | `routine` | `no` |
| **T4.1** | **Silver** | IV | `LLM-audited (unrefereed)` | `routine` *(or `new mathematics` if beyond base)* | `no` *(yes if `new mathematics`)* |
| **T1.5** | **Gold (opt.)** | I | `Lean kernel` | `first formalization` *(only if Phase 0 confirms zero prior art)* | `no` |
| **T3.3** | **Gold** | III | `certified computation` | `new mathematics` | `yes` |
| **T4.2** | **Gold** | IV | `Lean kernel` | `first formalization` | `no` |
| **T2.3a–d** | **Breakthrough** | II | `Lean kernel` | `new mathematics` | `yes` |
| **T2.2** | *Reference only* | II | `Lean kernel` | `restatement (conditional)` | `no` *(zero tier credit)* |

**Tier Attainment:** **Bronze** = `{T1.1, T1.2, T1.3, T2.1a, T2.1b, T3.1, T5.1}` (after Phase 0 infrastructure gates); **Silver** = Bronze + `{T1.4a, T1.4b, T3.2a, T3.2b, T4.1}`; **Gold** = Silver + at least one of `{T3.3, T4.2}` (plus `T1.5` if opened in Phase 0); **Breakthrough** = any of `{T2.3a, T2.3b, T2.3c, T2.3d}`.

## 3. Dated Primary Sources (Verified 2026-11-28)
- OpenAI (`openai/math` family 017, 24 Sep 2026, unrefereed with Lean 4 formalization), *The irrationality exponent of $\pi$ is $2$*; family 005, *Catalan's constant is irrational*; Liu, Jiang & Zhang (`arXiv:2610.10192`, Oct 2026), *Irrationality exponents of logarithms of positive rational numbers* ($\mu(\log r) = 2$)
- Leibtag, Barkan, Kalisch, Weinbaum, Shalyt & Kaminer (20 Oct 2026), *New directions in irrationality*, [`arXiv:2610.27799`](https://arxiv.org/abs/2610.27799) ($\mu(\zeta(2)) < 4.62675$, $\mu(\zeta(3)) < 5.4197$)
- Niedbala Giraudin (2 Oct 2026), [`arXiv:2610.02912`](https://arxiv.org/abs/2610.02912) ($\mu(\zeta(2)) < 5.0193784$); (28 Sep 2026), *A closed-form law for the Salikhov–Zeilberger–Zudilin–Bai family, and computational evidence that Bai's point is optimal*, [`arXiv:2609.37459`](https://arxiv.org/abs/2609.37459); (22 Sep 2026), *A new upper bound for the irrationality exponent of $\zeta(3)$*, [`arXiv:2609.26980`](https://arxiv.org/abs/2609.26980)
- Bai (10 Sep 2026), *The irrationality measure of $\pi$ is at most $7.101862832357$*, [`arXiv:2609.11276`](https://arxiv.org/abs/2609.11276) (third-party Lean 4 formalization: `frenzymath/PiIrrationalityMeasure`, Sep 2026); Duan (`duanjr/pi-irrationality-measure`, Aug 2026, $< 7.102252364091047$); Litsey (Oct 2026, `slitsey/catalan-irrationality-measure`, $\mu(G) \le 270$, $\mu(L(2,\chi_{-3})) \le 13.6839$)
- Zhao (`mathlib4 PR #28013`, updated 24 Nov 2026, continuing `#6718`): Lean 4 multivariate Lindemann–Weierstrass (`linearIndependent_exp`, `algebraicIndependent_exp`)
- Perassi (`carlok/diaz-modulus-lean`, Apache-2.0; `carlok/six-exponentials-lean`, Aug–Nov 2026), `ChironTheCentaur/rh-lab-ca-maximizers` (Apache-2.0, Nov 2026), `LeanPool/lean-pool`, & `telaviv/strong-six-exponentials` (unlicensed, 2026): Lean 4 formalizations of Lindemann–Weierstrass, Six/Five Exponentials, Brownawell–Waldschmidt, Baker, and Roy's strong six exponentials
- Karatarakis & Wiedijk (Mar 2026), *A formalization of the Gelfond–Schneider theorem*, [`arXiv:2603.24823`](https://arxiv.org/abs/2603.24823)
- Calegari, Dimitrov & Tang (Aug 2024), *Linear independence of $1, \zeta(2), L(2, \chi_{-3})$*, [`arXiv:2408.15403`](https://arxiv.org/abs/2408.15403); (Oct 2025), *Arithmetic holonomy bounds and effective Diophantine approximation*, [`arXiv:2510.04156`](https://arxiv.org/abs/2510.04156) *(effective $S$-unit / Thue–Mahler bounds plus Theorem 5.1: holonomy transcendence of $\pi$ and $\mu(L(2,\chi_{-3})) \le 24{,}781$)*
- Zeilberger & Zudilin (2020), *The irrationality measure of $\pi$ is at most $7.103205334137\dots$*, [`arXiv:1912.06345`](https://arxiv.org/abs/1912.06345)
- Bernard (ITP 2017, Coq) & Eberl (Isabelle AFP): Lindemann–Weierstrass; `astrainfinita/transcendental` (2022, Lean 3)
- Kirby (2013), *Finitely presented exponential fields*, *Algebra & Number Theory* 7(4) ([`arXiv:0912.4019`](https://arxiv.org/abs/0912.4019)); Kirby (2010), *Bull. LMS* 42(5), 879–890 (`arXiv:0810.4285`); Zilber (2005), *Ann. Pure Appl. Logic* 132
- Salikhov (2008), *Uspekhi Mat. Nauk* 63(3), 163–164 ($\mu(\pi) \le 7.606308\dots$); Hata (1993), *Acta Arith.* 63, 335–349 ($\mu(\pi) \le 8.016046$)
- Roy (2001), *Acta Arith.* 97(2), 183–194; Roy (1992), *J. Number Theory* 41, 22–47
- Waldschmidt (2000), *Diophantine Approximation on Linear Algebraic Groups*; Waldschmidt (1988), Five Exponentials; Waldschmidt (1973), *J. Number Theory* 5, 191–202 & Brownawell (1974), *J. Number Theory* 6, 22–31; Ramachandra (1967/68), *Acta Arith.* 14, 65–72 & 73–88; Lang (1966), *Introduction to Transcendental Numbers*
- StorageReview & Micron (completed 18 Nov 2025, Guinness World Record), *314 trillion digits of $\pi$*

---

# PART II — DUAL-MODEL SWARM + CLAUDE FABLE 5.2 PIPELINE & EXECUTION INSTRUCTIONS

This pipeline instantiates [`../CLAUDE.md`](../CLAUDE.md) for `<project> = pitower` and `<Lib> = PiTower`, pairing **Gemini 4** (native `/swarm`) and **Claude Fable 5.2** (`delegate_task` on `providerInstanceId: "claudeAgent"`, `model: "claude-fable-5-2"`) as equal peer collaborators.

## 4. Turn-1 Environment Bootstrap (Coordinator Runs Before Spawning)
Working directory: `/Users/ali/workspace/iampat/proofs/pitower` (git root: `/Users/ali/workspace/iampat/proofs`).
1. Ensure `../CLAUDE.md` and `purposes_round3.md` are already merged on `main`, then branch cleanly: `git checkout -b pitower/round-3`.
2. Confirm `.venv` (Python 3.12 with `mpmath sympy numpy pydantic pytest gmpy2` — **`gmpy2` required**, no `|| true` in CI) and prebuilt Mathlib oleans (`cd formal_lean && lake exe cache get && lake build`).
3. Run `make verify` to confirm the Round 2 baseline passes cleanly.
4. Call `orchestrator_capabilities` once to verify `claudeAgent` / `claude-fable-5-2` availability (`effort: "high" | "max"`). If unavailable, **HALT** per `../CLAUDE.md` §3.1.
5. Load `swarm_pane/SKILL.md` and publish `plan.json` once workers are spawned.

## 5. Dual-Model Accountability & Exhaustive File Ownership

### 5.1 Author-Is-Never-Judge Track Matrix

| Track | Builder | Statement (`O1`) & Oracle / Audit Owner |
|---|---|---|
| **Phase 0 Infra (`I0.1–I0.3`)** | Gemini Coordinator (`carbon-high`) + Claude Fable 5.2 (`max`, `worktree`) for frozen files | Cross-audited under Two Keys (commit-bound sign-offs) |
| **Track I** (`T1.1–T1.5`) | Gemini `@lean-transcendence` (`neon-xhigh`) | **Claude Fable 5.2** (`effort: max`) — freezes `O1`, breaks deadlocks, audits novelty & O3 witnesses |
| **Track II** (`T2.1a–T2.3d`) | `T2.1a, T2.2`: Gemini `@lean-transcendence` (`neon-xhigh`) • `T2.1b`: Claude Fable 5.2 (`max`, `worktree`) • `T2.3a–d`: **Both, blind** | Cross-audited by opposite family + O3 non-integer super-root & hypothesis-necessity witnesses |
| **Track III** (`T3.1–T3.3`) | Gemini `@irrationality-lab` (`hydrogen-high` → `hydrogen-xhigh`) | **Claude Fable 5.2** (`high` / `max`) — blind O4 reproduction & Bai/Giraudin audit |
| **Track IV** (`T4.1–T4.2`) | `T4.1`: Claude Fable 5.2 (`max`, `worktree`) • `T4.2`: Gemini `@lean-transcendence` (`neon-xhigh`) | `T4.1`: Gemini `@redteam-critic` (`carbon-high`) blind falsification • `T4.2`: Protocol 1 blind derivation + Claude Fable 5.2 (`max`) owns staged `O1` freeze |
| **Track V** (`T5.1`) & O3 Refactor | Gemini `@compute-curator` (`argon-high`) & `@redteam-critic` (`hydrogen-high`) | **Claude Fable 5.2** (`effort: high`) — blind two-precision ladder & O3 audit |

### 5.2 Exhaustive Disjoint File Ownership
Every file touched in Round 3 has exactly ONE owner.
- **Clean-Room & Byte-Identical Rule:** `GelfondSchneider.lean` remains **byte-identical** — `@lean-transcendence` copies its 5 private lemmas (`exists_entire_factor_of_zeros`, `schwarz_interpolation_bound`, `exists_pos_nat_mul_isIntegral`, `one_le_norm_algebraNorm_of_ne_zero`, `exists_siegel_const_numberField`) into `SchneiderEngine.lean` under namespace `PiTower.SchneiderEngine`. `T1.4a` (`SixExponentials.lean`) MUST be strictly **clean-room** (never read/copy code from unlicensed `telaviv/strong-six-exponentials` or `michael-haufschild-gib/hgt`, nor vendor/copy Apache-2.0 `carlok/diaz-modulus-lean` without explicit human-owner approval; furthermore, `RamanujanMachine/new-directions-in-irrationality` and `BigO-Hunter/zeta-measure-certificates` are cite-only and MUST NOT be cloned, copied, or depended upon without explicit human-owner approval).
- **Phase 0 Scaffold Hand-Off:** In Phase 0 only, Coordinator creates empty package stubs (`irrationality_lab/__init__.py`, `irrationality_lab/test_smoke.py`, `compute_frontier/__init__.py`, `compute_frontier/test_smoke.py`) so Gate 1 runs from Day 1; upon Phase A kickoff, ownership transfers permanently to `@irrationality-lab` and `@compute-curator`.

| Role | Model / Effort | Owned Files & Directories (Exhaustive) |
|---|---|---|
| **Coordinator** | Gemini `gemini-4-carbon-high` | `formal_lean/PiTower.lean`, `formal_lean/lakefile.toml`, `formal_lean/comparator.json`, `formal_lean/PiTower/ComparatorChallenge.lean` *(outside `Verified/`)*, `pyproject.toml`, `Makefile`, `../.github/workflows/verify.yml`, `scripts/audit_axioms.lean`, `scripts/verify_round_integrity.py`, `contracts/schemas.py`, `contracts/deadlock_log.jsonl`, `contracts/signoff_gemini.json`, `README.md`, `purposes_round4.md`, `curriculum_memory/ROUND3_PARK_MEMO.md` *(all trust-critical files subject to Two Keys!)* |
| **Claude Fable 5.2 Peer** *(fresh `delegate_task` per step)* | `claudeAgent` / `claude-fable-5-2` (`high` default; `max` for Phase 0, deadlocks, T2.1b/T3.2b/T4.1, post-mortem, Two-Keys sign-off) | **`worktree` authoring:** `formal_lean/PiTower/Verified/FrozenRound3.lean`, `formal_lean/PiTower/Verified/FrozenRound3Check.lean`, `contracts/frozen_round3.json`, `curriculum_memory/ROY_2001_EVALUATION.md`, `curriculum_memory/EXPONENTIAL_FIELD_BARRIER.md`, `irrationality_lab/blind_audit/` • **`worktree` Two-Keys sign-off (sign-off file ONLY):** `contracts/signoff_claude.json` • **`shared` (strictly read-only):** non-signing reviews, deadlock handoffs, post-mortem critiques |
| `@lean-transcendence` | Gemini `gemini-4-neon-xhigh` | `formal_lean/PiTower/Verified/{SchneiderEngine,GelfondSchneiderCorollaries,SixExponentials,TrackIGold,RationalTowers,ExponentialFieldBarrier,O3Witnesses}.lean`, `formal_lean/PiTower/Staging/`, `contracts/lean_results/r3_*.json` *(MUST NOT edit `GelfondSchneider.lean` or `FrozenRound3*.lean`)* |
| `@irrationality-lab` | Gemini `gemini-4-hydrogen-high` → `hydrogen-xhigh` | `irrationality_lab/` *(excluding `irrationality_lab/blind_audit/`)*, `contracts/irrationality/` |
| `@redteam-critic` | Gemini `gemini-4-hydrogen-high` → `carbon-high` | `redteam_filter/`, `contracts/verdicts/` |
| `@compute-curator` | Gemini `gemini-4-argon-high` → `carbon-medium` | `compute_frontier/`, `curriculum_memory/{obstruction_log.jsonl,verified_lemmas.json,ROUND3_DISCOVERY_REPORT.md}` *(MUST NOT edit `README.md`, `ROY_2001_EVALUATION.md`, `EXPONENTIAL_FIELD_BARRIER.md`, or `ROUND3_PARK_MEMO.md`)* |
| `@verifier` | Gemini `gemini-4-argon-high` → `carbon-high` | *(Strictly read-only)* — runs all 6 acceptance gates & cross-checks Claims Ledger |

## 6. Execution Phases (Phases 0 – D)

### Phase 0 — Enforceable Infrastructure, O1 Freeze & Draft PR (`I0.1–I0.3`)
1. **Build & Wire All 6 Automated Gates (`I0.1`):** Coordinator implements:
   - `scripts/audit_axioms.lean`: enumerates declarations **by module** across every `PiTower.Verified.*` module (`count > 0`), asserts axioms $\subseteq$ `[propext, Classical.choice, Quot.sound]`, asserts zero `PiTower.Staging.*` modules in `env.header.moduleNames`, asserts every `Verified/*.lean` on disk is transitively imported by `PiTower.lean`, and verifies inside Lean that every `status == "proved"` manifest ID has a compiled `frozen_<id>` declaration of definitionally equal type `T_<id>`.
   - `scripts/verify_round_integrity.py`: walks the ordered `freeze/pitower-round-3*` tag chain (verifying hashes of `FrozenRound3.lean`, `lean-toolchain`, `lake-manifest.json`, Part I of `purposes_round3.md`, and byte-for-byte prefix extension across tags) in both `--mode draft` and `--mode final`, and in `--mode final` enforces the formal commit-bound Two-Keys diff rule (`"verdict": "NO FLAW"`, matching `audited_commit_sha`, only sign-off files touched after `audited_commit_sha`) + end-of-round report & `purposes_round4.md`/`ROUND3_PARK_MEMO.md` existence.
   - `Makefile` & `../.github/workflows/verify.yml`: harden Gate 4 (`grep ...; test "$rc" -eq 1`), wire Gates 5 & 6 + Linux `lake check` / `lake comparator`, require `gmpy2` (no `|| true`), add `types: [opened, synchronize, reopened, ready_for_review]` on `pull_request`, checkout `github.event.pull_request.head.sha || github.sha` with `fetch-depth: 0`, and select `--mode draft` vs `--mode final` automatically.
   - Phase 0 package scaffolds for `irrationality_lab/` and `compute_frontier/`.
   - Checkpoint-commit and obtain Two-Keys audit (Claude Fable 5.2, `effort: max`, `worktree` writing only `signoff_claude.json`) on all trust-critical CI/gate changes.
2. **Protocol 1 Blind Double Derivation & Prior-Art Sweep (`I0.2`):** Using Part I only (zero pre-written Lean code), Gemini Coordinator (`carbon-high`) and Claude Fable 5.2 (`effort: max`, `worktree`) independently:
   - Draft Mathlib-only Lean signatures for `T1.1–T1.4b`, `T2.1a`, `T2.2`, all four `T2.3a–d` targets (marking `T2.3d` primary), and O3 witness / `necessity: "open"` entries;
   - Sweep Mathlib `master`, open Mathlib PRs, and GitHub (including unvetted irrationality-measure repos such as $\mu(\zeta(3)) < 5$) to establish dated baselines for `T3.3` and decide whether to open optional Track I Gold slot `T1.5` (ONLY if genuinely unformalized!).
   - Save both drafts before diffing.
3. **Immutable Freeze Tag & Draft PR (`I0.3`):** Reconcile diffs; Oracle (Claude Fable 5.2, `worktree`) commits `FrozenRound3.lean` (Mathlib-only imports), initial `FrozenRound3Check.lean` (`proved` initially empty), and `contracts/frozen_round3.json` (with `T4.2` marked `status: "staged_freeze"`). Coordinator integrates, pushes `freeze/pitower-round-3` (enable GitHub tag ruleset on `freeze/**`), and opens a **Draft PR** targeting `main` so CI runs Gates 1–5 + Gate 6 `--mode draft` from Day 1.

### Phase A — Parallel Bronze Execution & Reference Reduction (`T1.1–T1.3`, `T2.1a–b`, `T2.2`, `T3.1`, `T5.1`)
Checkpoint-commit before spawning `worktree` delegates, then run in parallel:
- `@lean-transcendence`: Copy the 5 private lemmas from `GelfondSchneider.lean` into `SchneiderEngine.lean` (keeping `GelfondSchneider.lean` byte-identical); prove `T1.1–T1.3` (`GelfondSchneiderCorollaries.lean`), `T2.1a` & reference `T2.2` (`RationalTowers.lean`), and Lean O3 hypothesis-necessity witnesses (`O3Witnesses.lean`).
- `@redteam-critic`: Repair `redteam_filter/` — remove inverted `(2k+1)*pi` rejection and invalid $-\pi$, add non-integer real super-root $t_N$ true negatives, and update `redteam_filter/self_test.py`.
- `@irrationality-lab`: Implement `irrationality_lab/` and deliver `T3.1` (Hata, Salikhov, ZZ with exact $n \le 200$ rational forms, $p$-adic checks, dual saddle/recurrence interval exponents, and 3-term rejection).
- `@compute-curator`: Deliver `T5.1` (`compute_frontier/BRUTE_FORCE_COST_MODEL.md` + `compute_frontier/ladder_check.py` reproducing all four rungs at two guard precisions, with fast CI mode for `5/2, 27/10, e` and `--full` verified locally for `14/5`).
- **Claude Fable 5.2 (`worktree`, `effort: max`):** Independently author `T2.1b` (`curriculum_memory/ROY_2001_EVALUATION.md`), `T4.1` (`curriculum_memory/EXPONENTIAL_FIELD_BARRIER.md`), and blind O4 verification scripts in `irrationality_lab/blind_audit/` for `T3.1`.

### Phase B — Silver & Gold Push (`T1.4a–b`, optional `T1.5`, `T3.2a–b`, `T3.3`, `T4.1–T4.2`, `T2.3a–d`)
1. **Track I Silver → Optional Gold:** `@lean-transcendence` proves clean-room `T1.4a–b` (`SixExponentials.lean`), then attacks `T1.5` (`TrackIGold.lean`) if opened in Phase 0. Enforce **Protocol 3** via `contracts/deadlock_log.jsonl` (max 3 `effort: max` Claude handoffs per track). As targets compile, Oracle (Claude Fable 5.2, `worktree`) updates `contracts/frozen_round3.json` (`status: "proved"`) and `FrozenRound3Check.lean`.
2. **Track III Silver → Gold:** Escalate `@irrationality-lab` to `gemini-4-hydrogen-xhigh` for `T3.2a` (Bai & Giraudin numerical/exact replication) and `T3.3` (new distinct integral or `arXiv:2408.15403` holonomy constructions against Phase 0 dated baselines). Pair with a fresh Claude Fable 5.2 (`effort: max`) proof-level audit for `T3.2b` (Bai's denominator lemma & Giraudin's optimality derivation).
3. **Track IV Silver → Staged Gold Freeze:** `@redteam-critic` (`gemini-4-carbon-high`) executes **Protocol 2 (Blind Falsification)** on `EXPONENTIAL_FIELD_BARRIER.md` (and Coordinator audits `ROY_2001_EVALUATION.md`). Only if `T4.1` earns `NO FLAW` do Gemini Coordinator and Claude Fable 5.2 run **Protocol 1** on `T4.2` (satisfying Part I's minimum mathematical content), after which Oracle appends `T4.2` to `FrozenRound3.lean`, pushes tag `freeze/pitower-round-3-staged-T4_2`, and `@lean-transcendence` attacks `ExponentialFieldBarrier.lean`.
4. **Track II Breakthrough Probe (`T2.3a–d`):** Dedicated blind brainstorm by Gemini (`carbon-high`) + Claude Fable 5.2 (`effort: max`) on `T2.3a–d` and Roy (2001), gated by 60-second numerical falsification and O3 non-integer super-root witnesses.

### Phase C — Mandatory Dual-Model Post-Mortem & `purposes_round4.md` (or `ROUND3_PARK_MEMO.md`)
Per `../CLAUDE.md` §4.2, if `T2.3d` (${}^4\pi \notin \mathbb{Z}$) remains `status != "proved"` at the end of Phase B:
1. Gemini Coordinator (`carbon-high`) and a fresh **Claude Fable 5.2** delegate (`role: "review"`, `effort: "max"`, `shared`) independently write: O5 Claims Ledger (confirming/refuting every `new mathematics` and `first formalization` tag), **"Three Ways We Fooled Ourselves"**, 24-month literature & Lean prior-art sweep, and referee diagnosis (`ADVANCE` vs. `PARK`).
2. `@compute-curator` (`gemini-4-carbon-medium`) merges `curriculum_memory/ROUND3_DISCOVERY_REPORT.md` (with explicit **Unresolved Dissent** section). **Coordinator** updates `pitower/README.md` to lead with the verified **O5 Claims Ledger**.
3. Coordinator drafts `purposes_round4.md` (strict Part I / Part II split, rotating Builder/Oracle roles) OR `curriculum_memory/ROUND3_PARK_MEMO.md`, and submits it to a fresh **Claude Fable 5.2** review (`role: "review"`, `effort: "max"`, `shared`). Repeat revision + fresh re-review until **zero `[BLOCKING]` findings remain**.

### Phase D — Ordered Gates, Final Two Keys, CI Verification & Merge to `main`
1. At the candidate `audited_commit_sha`, escalate `@verifier` to `gemini-4-carbon-high` and verify **Gates 1–5 + Gate 6 `--mode draft`** exit `0`.
2. Obtain final commit-bound **Two Keys** targeting that exact `audited_commit_sha`: Coordinator commits `contracts/signoff_gemini.json` (`"verdict": "NO FLAW"`); a fresh **Claude Fable 5.2** delegate (`effort: max`, `worktree` writing ONLY `contracts/signoff_claude.json`) audits `audited_commit_sha` and commits `contracts/signoff_claude.json` (`"verdict": "NO FLAW"`), integrated by Coordinator with zero other file changes.
3. Verify **Gate 6 `--mode final`** exits `0` locally.
4. Push, mark the Draft PR ready (`gh pr ready`, firing `ready_for_review` in CI), verify `link_pull_request`, and call `watch_pull_request` until every CI check passes green.
5. If any `new mathematics` / `Breakthrough` claim is made or `PARK` is recommended, pause for explicit **human-owner approval**.
6. Merge into `main` (`gh pr merge --merge --delete-branch`), call `unwatch_pull_request`, sync local `main`, and cleanly kill swarm workers.

## 7. Mandatory Automated Acceptance Gates (All 6 Wired in Phase 0)
All 6 gates MUST exit `0` locally AND in GitHub Actions CI:
1. `.venv/bin/pytest witness_search/ redteam_filter/ curriculum_memory/ contracts/ diophantine_lab/ irrationality_lab/ compute_frontier/ -v`
2. `.venv/bin/python -m redteam_filter.self_test`
3. `(cd formal_lean && lake build)` *(builds every `Verified/*.lean` including `FrozenRound3Check.lean` and `O3Witnesses.lean`)*
4. `set +e; grep -rnE "\b(sorry|sorryAx|axiom|admit|admitGoal|unsafe|native_decide|implemented_by|ofReduceBool|skipKernelTC|extern|opaque|run_cmd|run_tac|by_elab|addDecl|addDeclCore|addDeclWithoutChecking|setEnv|modifyEnv)\b|^\s*(local\s+|scoped\s+)?(elab|elab_rules|macro|macro_rules|syntax|notation|infix|infixl|infixr|prefix|postfix|#eval|#eval!)\b|decide\s*\+\s*native" formal_lean/PiTower/Verified/; rc=$?; set -e; test "$rc" -eq 1`
5. `(cd formal_lean && lake env lean ../scripts/audit_axioms.lean)` *(module-indexed `collectAxioms` with `count > 0`, zero `PiTower.Staging.*` imports, every `Verified/*.lean` imported by `PiTower.lean`, every manifest `proved` ID verified in Lean as `frozen_<id> : T_<id>`; plus `lake check` / `lake comparator` in Linux CI)*
6. `.venv/bin/python scripts/verify_round_integrity.py --mode <draft|final>` *(ordered freeze-tag prefix chain & hash check in both modes; commit-bound Two Keys `"NO FLAW"` diff check & end-of-round report + `purposes_round4.md` / `ROUND3_PARK_MEMO.md` existence in `--mode final`)*
