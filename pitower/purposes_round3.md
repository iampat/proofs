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

This pipeline instantiates [`../CLAUDE.md`](../CLAUDE.md) for `<project> = pitower` and `<Lib> = PiTower`, orchestrating **Gemini 4** (`/swarm`: `neon-xhigh`, `hydrogen-xhigh`, `carbon-high`, `argon-high`) and **Claude Fable 5.2** (`delegate_task` on `providerInstanceId: "claudeAgent"`, `model: "claude-fable-5-2"` when quota is online) under the **90% Exploration / 10% Spec Integrity / Deterministic Prover** architecture. Automated formal & interval gates (Gates 1–6 + Linux `lake comparator`) serve as the authoritative verifier, never stalling exploration or PR merges on external API quota limits.

## 4. Turn-1 Environment Bootstrap (Coordinator Runs Before Spawning)
Working directory: `/Users/ali/workspace/iampat/proofs/pitower` (git root: `/Users/ali/workspace/iampat/proofs`).
1. Ensure `../CLAUDE.md` and `purposes_round3.md` are on `main`, then branch cleanly: `git checkout -b pitower/round-3`.
2. Confirm `.venv` (Python 3.12 with `mpmath sympy numpy pydantic pytest gmpy2` — **`gmpy2` required**, no `|| true` in CI) and prebuilt Mathlib oleans (`cd formal_lean && lake exe cache get && lake build`).
3. Run `make verify` to confirm baseline gates pass cleanly.
4. Query `orchestrator_capabilities` once before the first cross-provider `delegate_task`; if `claudeAgent` hits a mid-round quota limit, continue seamlessly across active `/swarm` workers per `../CLAUDE.md` §3.2.
5. Load `swarm_pane/SKILL.md` and publish `plan.json` once workers are spawned.

## 5. Multi-Model Roles & Disjoint File Ownership

### 5.1 Search & Verification Matrix
- **Lean Formalization & Barrier Proving (`Tracks I, II, IV`):** Gemini `@lean-transcendence` (`neon-xhigh`) builds proofs in `Staging/` → `Verified/`, verified mechanically by Lean's C++ kernel replay (`audit_axioms.lean`) and Linux CI `lake comparator` against frozen `O1` statements (`FrozenRound3.lean`, `FrozenRound3Check.lean`, `O3Witnesses.lean`).
- **Experimental Irrationality & Compute Frontier (`Tracks III, V`):** Gemini `@irrationality-lab` (`hydrogen-xhigh`) and `@compute-curator` (`argon-high` / `carbon-medium`) build dual-method interval (`mpmath.iv` / `gmpy2`) and exact `mpq` / $p$-adic engines, cross-checked against `irrationality_lab/blind_audit/`.
- **Fast Falsification & Spec Integrity (`O1` / `O3`):** Gemini `@redteam-critic` (`carbon-high`) maintains `<2s` 23-decoy super-root falsification (`redteam_filter/`) and lightweight spec/claim falsification.
- **Peer Exploration & Spec Partner (`Claude Fable 5.2`, non-blocking on quota limits):** Collaborates on Phase 0 `O1` statement derivation, `EXPONENTIAL_FIELD_BARRIER.md` (`T4.1`), `blind_audit/` (`T3.1`), and parallel breakthrough probes; if external API quota resets are pending mid-round, Coordinator / active `/swarm` specialists complete remaining analytical notes (`ROY_2001_EVALUATION.md`, `T3_2B_BAI_GIRAUDIN_AUDIT.md`), staged `O1` manifest/check wiring (`T4.2`), and end-of-round synthesis without stalling on redundant prose sign-offs.

### 5.2 Disjoint File Ownership & Clean-Room Rule
- **Clean-Room & Byte-Identical Rule:** `GelfondSchneider.lean` remains **byte-identical** — `@lean-transcendence` exports reusable engine lemmas in `SchneiderEngine.lean`. `SixExponentials.lean` (`T1.4a`) MUST be strictly **clean-room** (never read/copy unlicensed `telaviv/strong-six-exponentials` or `michael-haufschild-gib/hgt`, nor vendor `carlok/diaz-modulus-lean`, `RamanujanMachine/new-directions-in-irrationality`, or `BigO-Hunter/zeta-measure-certificates` without explicit human-owner approval).

| Role | Model / Effort | Owned Files & Directories |
|---|---|---|
| **Coordinator** | Gemini `gemini-4-carbon-high` | `formal_lean/PiTower.lean`, `formal_lean/lakefile.toml`, `formal_lean/comparator.json`, `formal_lean/PiTower/ComparatorChallenge.lean`, `pyproject.toml`, `Makefile`, `../.github/workflows/verify.yml`, `scripts/audit_axioms.lean`, `scripts/verify_round_integrity.py`, `contracts/schemas.py`, `contracts/deadlock_log.jsonl`, `contracts/signoff_gemini.json`, `README.md`, `purposes_round4.md`, `curriculum_memory/ROUND3_PARK_MEMO.md` *(plus fallback completion of `FrozenRound3*.lean`, `frozen_round3.json`, `ROY_2001_EVALUATION.md`, `T3_2B_BAI_GIRAUDIN_AUDIT.md` when external peer is rate-limited)* |
| **Claude Fable 5.2 Peer** *(when quota online)* | `claudeAgent` / `claude-fable-5-2` | `formal_lean/PiTower/Verified/FrozenRound3*.lean`, `contracts/frozen_round3.json`, `curriculum_memory/{ROY_2001_EVALUATION,EXPONENTIAL_FIELD_BARRIER}.md`, `irrationality_lab/blind_audit/`, `contracts/signoff_claude.json` |
| `@lean-transcendence` | Gemini `gemini-4-neon-xhigh` | `formal_lean/PiTower/Verified/{SchneiderEngine,GelfondSchneiderCorollaries,SixExponentials,TrackIGold,RationalTowers,ExponentialFieldBarrier,O3Witnesses}.lean`, `formal_lean/PiTower/Staging/`, `contracts/lean_results/r3_*.json` *(never edit `GelfondSchneider.lean`)* |
| `@irrationality-lab` | Gemini `gemini-4-hydrogen-xhigh` | `irrationality_lab/` *(excluding `blind_audit/`)*, `contracts/irrationality/` |
| `@redteam-critic` | Gemini `gemini-4-carbon-high` | `redteam_filter/`, `contracts/verdicts/` |
| `@compute-curator` | Gemini `gemini-4-argon-high` → `carbon-medium` | `compute_frontier/`, `curriculum_memory/{obstruction_log.jsonl,verified_lemmas.json,ROUND3_DISCOVERY_REPORT.md}` |

## 6. Execution Phases (Phases 0 – D)

### Phase 0 — Automated Gates, O1 Freeze & Draft PR (`I0.1–I0.3`)
Wire Gates 1–6 (`audit_axioms.lean` C++ kernel replay, `verify_round_integrity.py` tag-chain & hash pinning, Linux CI `lake check` / `lake comparator`), reconcile `FrozenRound3.lean` + `contracts/frozen_round3.json` (`T4.2` marked `staged_freeze`), push immutable tag `freeze/pitower-round-3`, and open Draft PR targeting `main`.

### Phase A — Parallel Bronze Execution (`T1.1–T1.3`, `T2.1a–b`, `T2.2`, `T3.1`, `T5.1`)
Run in parallel across `/swarm` and peer delegates: `SchneiderEngine.lean`, `GelfondSchneiderCorollaries.lean`, `RationalTowers.lean`, `O3Witnesses.lean`, O3 `redteam_filter/` super-root refactor, `irrationality_lab/` (`T3.1` + `blind_audit/`), `compute_frontier/` (`T5.1` 4-rung two-precision ladder), `EXPONENTIAL_FIELD_BARRIER.md` (`T4.1`), and `ROY_2001_EVALUATION.md` (`T2.1b`).

### Phase B — Silver & Gold Push (`T1.4a–b`, `T3.2a–b`, `T3.3`, `T4.1–T4.2`, `T2.3a–d`)
1. Clean-room `SixExponentials.lean` (`T1.4a–b`).
2. `T3.2a–b` Bai & Giraudin dual-method interval + chamber/law replication and `T3.3` period frontier probe.
3. Verify `T4.1`, append staged `T_T4_2` (+ O3 witnesses) byte-for-byte to `FrozenRound3.lean` under tag `freeze/pitower-round-3-staged-T4_2`, prove `ExponentialFieldBarrier.lean` (`T4.2`), and wire `FrozenRound3Check.lean` + `ComparatorChallenge.lean` + `comparator.json`.
4. Parallel multi-model breakthrough probe on `T2.3a–d`.

### Phase C — Discovery Synthesis & Search-First `purposes_round4.md`
Synthesize `curriculum_memory/ROUND3_DISCOVERY_REPORT.md` (verified O5 Claims Ledger, "Three Ways We Fooled Ourselves", 24-month literature & Lean sweep, closed-space pruning telemetry, and Unresolved Dissent), update `pitower/README.md` to lead with the verified O5 Claims Ledger, sync `obstruction_log.jsonl` & `verified_lemmas.json`, and author `pitower/purposes_round4.md` instantiating the **Multi-Model Exploration + Extended PRM / Prover Tree Search** architecture on spaces outside the `T4.1`/`T4.2` barrier.

### Phase D — Automated Gate Verification, Commit-Bound Sign-Off, CI & Merge to `main`
1. Verify **Gates 1–5 + Gate 6 `--mode draft`** exit `0` locally on clean `audited_commit_sha` (with zero lingering `Staging/*.lean` imports and `GelfondSchneider.lean` byte-identical).
2. Commit `contracts/signoff_gemini.json` (`"verdict": "NO FLAW"`, naming `audited_commit_sha` and `frozen_manifest_sha256`, touching zero non-signoff files after `audited_commit_sha`).
3. Verify **Gate 6 `--mode final`** (`make verify-final`) exits `0` locally.
4. Push, run `gh pr ready`, monitor CI via `watch_pull_request` until both GitHub Actions jobs (`Gates 1-2` and `Gates 3-6` including `lake comparator` + Gate 6 `--mode final`) pass green, merge into `main` (`gh pr merge --merge --delete-branch`), call `unwatch_pull_request`, sync local `main`, and immediately branch `pitower/round-4` to start Round 4!

## 7. Mandatory Automated Acceptance Gates (All 6 Wired in CI)
All 6 gates MUST exit `0` locally AND in GitHub Actions CI:
1. `.venv/bin/pytest witness_search/ redteam_filter/ curriculum_memory/ contracts/ diophantine_lab/ irrationality_lab/ compute_frontier/ -v`
2. `.venv/bin/python -m redteam_filter.self_test`
3. `(cd formal_lean && lake build)` *(builds every `Verified/*.lean` including `FrozenRound3Check.lean` and `O3Witnesses.lean`)*
4. `set +e; grep -rnE "\b(sorry|sorryAx|axiom|admit|admitGoal|unsafe|native_decide|implemented_by|ofReduceBool|skipKernelTC|extern|opaque|run_cmd|run_tac|by_elab|addDecl|addDeclCore|addDeclWithoutChecking|setEnv|modifyEnv)\b|^\s*(local\s+|scoped\s+)?(elab|elab_rules|macro|macro_rules|syntax|notation|infix|infixl|infixr|prefix|postfix|#eval|#eval!)\b|decide\s*\+\s*native" formal_lean/PiTower/Verified/; rc=$?; set -e; test "$rc" -eq 1`
5. `(cd formal_lean && lake env lean ../scripts/audit_axioms.lean)` *(module-indexed `collectAxioms`, C++ kernel replay via `Lean.Kernel.Environment.replay`, zero `PiTower.Staging.*` imports, every `Verified/*.lean` imported by `PiTower.lean`, every manifest `proved` ID & O3 witness verified in `replayedEnv`; plus `lake check` / `lake comparator` in Linux CI)*
6. `.venv/bin/python scripts/verify_round_integrity.py --mode <draft|final>` *(ordered freeze-tag prefix chain & hash check in both modes; commit-bound gate sign-off + end-of-round discovery report & `purposes_round4.md` / `ROUND3_PARK_MEMO.md` existence in `--mode final`)*
