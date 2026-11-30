# Round 7 Crux Brief and Graveyard

- **Deliverable:** `R7.1` (`pitower/purposes_round7.md` Section 8), bearing `tool` (consumer: `R7.2`, the twelve blind lens sessions and all breaking passes).
- **Author:** Gemini 4 Neon (`xhigh`). **Reviewer:** Claude Fable 5.2 (`xhigh`, review archived in `pitower/curriculum_memory/round7_ideas/crux_brief_review.md`; all twelve must-fix items M1–M12 and optional tightenings O1–O14 applied).
- **Date:** `2026-11-30`.
- **Mode:** `Discovery` (owner override in `pitower/ADMISSION.md`, 24-hour single-round limit).
- **Distance before Round 7:** Weakest kernel-checked hypothesis implying ${}^4\pi \notin \mathbb{Z}$ is Schanuel's conjecture at the single 5-tuple $(i\pi, \log\pi, \pi\log\pi, \pi^\pi\log\pi, {}^3\pi\log\pi)$ together with $\mathbb{Q}$-linear independence of $1, \pi, {}^2\pi, {}^3\pi$ (`MinimalHypotheses.linIndep_tet3_and_step5_implies_not_int_tet4`, Round 2).

---

## 1. Target and crux

**Primary target (frozen in Round 5, unchanged).** There is no integer $N$ such that
$${}^4\pi = \pi^{\pi^{\pi^\pi}} = N.$$

**Crux.** An argument, valid in the complex numbers, that excludes the single relation
$${}^3\pi \cdot \log\pi = \log N \qquad (N \in \mathbb{Z}),$$
and fails in every barrier model (Section 4) and at every real fourth super-root $t_N$ (${}^4 t_N = N$).

Three framing facts from `pitower/purposes_round7.md` Section 2:
1. There are only two kinds of proof: a computation reaching the units digit, or an argument using an exact property of $\pi$. For every integer $N$ in range there is a unique real super-root $t_N \in (3, 4)$ with ${}^4 t_N = N$, and the one nearest $\pi$ agrees with $\pi$ to more than $6.66 \times 10^{17}$ decimal digits. Any finite-precision argument valid below that precision holds at $t_N$ as well.
2. The brute-force computation exists if the target is true, but requires working precision above $p^* = \lceil {}^3\pi \log_2 \pi \rceil = 2{,}213{,}275{,}961{,}092{,}431{,}623$ bits plus $67.08$ extra base-sensitivity bits.
3. The structural frontier for base $\pi$ is at height $1$: nothing digit-free is known about any single tower ${}^n\pi$ for $n \ge 2$ (not even $\pi^\pi \notin \mathbb{Z}$ or $\pi^\pi \notin \mathbb{Q}$). Numerics reach height $3$ (${}^3\pi \notin \mathbb{Z}$); the target is at height $4$.

In Schanuel language, the crux is a zero-defect statement at the 5-tuple $(i\pi, \log\pi, \pi\log\pi, \pi^\pi\log\pi, {}^3\pi\log\pi)$: assuming $\mathbb{Q}$-linear independence of $1, \pi, {}^2\pi, {}^3\pi$, the hypothesis ${}^4\pi = N$ forces transcendence degree at most $4$ on five $\mathbb{Q}$-independent exponents (defect at least $1$, and exactly $1$ in the Lock-1 barrier models). Round 7 attacks this crux and nothing downstream of it.

---

## 2. Formulations of the target (F1 to F8)

Forms F1 to F5 are equivalent statements of the target; F6 is a consequence of the negation ${}^4\pi = N$ (refuting it proves the target); F7 is a generating-function identity; and F8 is a decision-problem framing (`pitower/purposes_round7.md` Section 4).

| # | Form | Statement |
|---|---|---|
| **F1** | Power tower | No integer $N$ satisfies $\pi^{\pi^{\pi^\pi}} = N$. |
| **F2** | Kernel | $\exp(2\pi i \cdot {}^4\pi) \ne 1$. |
| **F3** | Super-root | $\pi \ne t_N$ for every integer $N$, where $t_N > 1$ is the unique real solution of ${}^4 x = N$. |
| **F4** | Logarithm | ${}^3\pi \cdot \log\pi$ is not the logarithm of a positive integer. |
| **F5** | Two bits | Put $x = {}^3\pi \cdot \log_2\pi$, $n = \lfloor x \rfloor = 2{,}213{,}275{,}961{,}092{,}431{,}622$ and $f = x - n$. The binary expansion of $2^f \in [1, 2)$ does not terminate within $n$ places. |
| **F6** | One point, all derivatives | If ${}^4\pi = N$, the six functions $x, \log x, e^{ix}, x^x, {}^3x, {}^4x$ (algebraically independent as functions; kernel-checked in the chart $u = \log x$ as `algIndep_towerUSix`) have every derivative at $x = \pi$ in $\mathbb{Q}(i, \pi, \log\pi, \pi^\pi, {}^3\pi)$, a field of transcendence degree at most $4$. |
| **F7** | Trees | With $s = \log x$ ($x = e^s$), define $T_0(s) = s$ and $T_k(s) = s \exp(T_{k-1}(s)) = s \cdot {}^k(e^s)$. Then ${}^4 x = T_4(s)/s$, where $T_k(s) = \sum_{m \ge 1} t_{k,m}\, s^m / m!$ is an entire function of $s$ whose integer coefficient $t_{k,m}$ counts labelled rooted trees on $m$ nodes of height at most $k$. The point $s = 0$ ($x = 1$) is the arithmetic point of the towers. |
| **F8** | Decision problem | The target is semi-decidable: if true, a finite computation proves it. The open question is whether any proof is shorter than that computation. |

---

## 3. Admissibility tests (A1 to A6) and Phase 0 controls

Every Round 7 idea card must pass all six tests (`pitower/purposes_round7.md` Section 5). Quantitative control data come from `pitower/prm_search/round7_controls.py` and `pitower/curriculum_memory/round7_ideas/phase0_controls_benchmark.md`.

### 3.1 The six tests

- **A1 (Complex analysis required):** Uses an estimate, limit, or size in $\mathbb{C}$. Field operations and $\exp$ as an abstract homomorphism are insufficient because countable defect-1 exponential fields satisfy every statement true in all exponential fields with Schanuel defect at most $1$ and contain a $\pi_K$ with ${}^4\pi_K = N$.
- **A2 (Exact property of $\pi$ at full precision):** Uses a property of $\pi$ that every real fourth super-root $t_N$ lacks, at full precision (in practice $e^{i\pi} = -1$ pinned to $3 < \pi < 4$, or an equivalent exact characterization). Ordered real-closed models and super-roots satisfy everything else.
- **A3 (Infinite-order growth respected):** Does not assume tower functions have finite order, satisfy linear differential equations, or satisfy Mahler-type functional equations. Counts that ignore infinite order predict false contradictions.
- **A4 (Outside commutative algebraic groups with algebraic tangent data):** Not an argument inside $\mathbb{G}_a^{d_0} \times \mathbb{G}_m^{d_1}$ with algebraic tangent data (Universal Lock 4C proves all such arguments fail in every dimension without a prior zero-defect input).
- **A5 (Negative controls):** Applied to base $2$ (${}^4 2 = 65536 \in \mathbb{Z}$) and base $3$ (${}^4 3 = 3^{3^{27}} \in \mathbb{Z}$), it must not conclude non-integrality. Applied to any real super-root $t_N$ (${}^4 t_N = N$), it must fail.
- **A6 (Positive controls):** Transplanted to ${}^3\pi$ or ${}^4 e$, it must agree with the certified fractional parts.

### 3.2 Phase 0 certified control data

| Control | Role | Certified data (`phase0_controls_benchmark.md`) |
|---|---|---|
| Base $2$ | A5 (negative) | ${}^3 2 = 16$, ${}^4 2 = 65536 \in \mathbb{Z}$; ${}^3 2 \log 2 - \log 65536 = 0$ identically. |
| Base $3$ | A5 (negative) | ${}^3 3 = 7{,}625{,}597{,}484{,}987$, ${}^4 3 = 3^{3^{27}} \in \mathbb{Z}$ ($3{,}638{,}334{,}640{,}025$ decimal digits; trailing 20 digits `...06738945776100739387`). |
| Small super-roots $t_N$ | A5 (negative) | Certified by sign change of ${}^3 x \log x - \log N$: $t_2 \approx 1.4466014324$, $t_3 \approx 1.5636279033$, $t_{10} \approx 1.7343124870$ (all three in $(1, 2)$), and $t_{65536} = 2$; on all four enclosures $|e^{ix}+1| > 1$. Additional super-root decoys in $(3,4)$ (including two within $10^{-100}$ of $\pi$) live in `pitower/redteam_filter/decoy_bases.py`. |
| Nearest super-root to $\pi$ | A2, A5, L1 | With $f(x) = {}^4 x$ and $g(x) = {}^3 x \log x$: $\log_2 g'(\pi) \approx 67.0761$, $\log_{10} f'(\pi) \approx 666{,}262{,}452{,}970{,}848{,}524.15$. For an integer $N$ nearest ${}^4\pi$, $|t_N - \pi| < 10^{-666{,}262{,}452{,}970{,}848{,}524}$ and $|e^{i t_N} + 1| \le |t_N - \pi| < 10^{-666{,}262{,}452{,}970{,}848{,}524}$. |
| Odd multiples $(2k+1)\pi$ | A2 scope | At $3\pi, 5\pi, -\pi$, $e^{ix} + 1 = 0$ holds while $3 < x < 4$ fails. |
| ${}^3\pi$ | A6 (positive) | Integer part $1{,}340{,}164{,}183{,}006{,}357{,}435$; fractional part $0.29744912964013141509\ldots$; distance to $\mathbb{Z}$ at least $0.2974$ (MPFR and `mpmath.iv` bit-identical). |
| ${}^4 e$ | A6 (positive), L1 benchmark | $p^* = 5{,}502{,}842$ bits, $1{,}656{,}521$ decimal digits (`233150...087021`), fractional part $0.22120299979211765389\ldots$, distance to $\mathbb{Z} \ge 0.2212$. Certified bit-identically by MPFR (`10.0 s`, `103 MiB` RSS at guard 128; `10.8 s`, `109 MiB` at guard 256) and `mpmath.iv` (`55.8 s`, `173 MiB` at guard 128; `55.9 s`, `204 MiB` at guard 256). |
| Bit sensitivity (L1) | L1 | Measured at $b = e$: flipping bit $j$ of $b$ shifts ${}^4 b$ by $\approx 2^{\log_2 f'(b) - j}$ (verified at $j_0 \pm 16$). For $\pi$, flipping bit $j$ moves ${}^4\pi$ by $\approx 2^{2{,}213{,}275{,}961{,}092{,}431{,}690 - j}$. Model extrapolation for direct evaluation of ${}^4\pi$ gives roughly $10^6$ to $10^9$ core-years and $\approx 36\text{ EB}$ RAM under MPFR's measured `~132`-operand footprint (model estimate for this method, not a certificate or universal lower bound). |
| Tree coefficients $t_{k,m}$ (F7) | L5, L11 | $T_k(s) = s \cdot {}^k(e^s) = \sum_{m \ge 1} t_{k,m} s^m / m!$ matches OEIS `A052512` ($k=2$), `A052513` ($k=3$), `A052514` ($k=4$); $t_{k,m} = m F_{k-1}(m-1)$ (always divisible by $m$). Observed for $k \in \{2,3,4\}$, $m \le 30$: $2 \mid t_{k,m} \iff 2 \mid m$ and $3 \mid t_{k,m} \iff 3 \mid m$; the same fails for $7$ at every $k \in \{2, 3, 4\}$ (e.g. $7 \mid t_{k,6}$) and for $5$ at $k = 2$ (e.g. $5 \mid t_{2,4}$; for $k = 3, 4$, $5 \mid t_{k,m} \iff 5 \mid m$ up to $m = 30$). Growth: $\log\log T_k(r) \ge r$ for $k \ge 2$ and $r \ge 1$, confirming infinite order (`A3`). |

---

## 4. Graveyard: stop-list items 1 to 14

Nothing on this list is worked on in Round 7. Any card close to an entry must cite the entry number and state what is structurally different. Entries 1 to 17 of `pitower/curriculum_memory/obstruction_log.jsonl` record Round 1 to 3 obstructions (including Roy's 2001 arithmetic criterion equivalent to Schanuel's conjecture, `ROY_2001_EVALUATION.md` §4, log entry 15: exact restatement of `T2.2` with zero unconditional leverage, and its 1-parameter subgroup specialization collapsing at $z \ge 2$); entries 18 to 31 cover all 14 Round 4 to 6 stop-list items below, mapped in detail in `pitower/curriculum_memory/round7_ideas/phase0_sources_and_log.md`.

### 4.1 Barriers (items 1 to 6)

1. **Exponential-field algebra with Schanuel defect at most 1 (`Lock 1`).**
   - *Ruled out:* Any statement true in all algebraically closed exponential fields $(K, E)$ with standard cyclic kernel $2i\pi_K\mathbb{Z}$ and `SatisfiesSchanuelDefect K E 1` ($\operatorname{trdeg}_{\mathbb{Q}}(V \cup E(V)) \ge \dim_{\mathbb{Q}} V - 1$ for all finite-dimensional $V$). This includes Lindemann–Weierstrass, Baker's theorem, Algebraic Independence of Logarithms (`AIL`), and Ordinary/Strong Four, Five, and Six Exponentials. The model with ${}^4\pi_K = N$ also satisfies Schanuel's conjecture for every tuple of length at most $4$ (`lock1_strongFourExp_insufficient_for_tet4_pi_cyclic_kernel`). A sub-target that is a Schanuel instance on four or fewer points holds in the countermodel; it is a decoy unless its chain contains a statement that is false there.
   - *Kill reason:* For every height $h \ge 2$ and integer $N \ge 2$, the $(h+1)$-point tower configuration has $\delta(D_0) = -1$ and $\delta(W) \ge 0$ on every proper subspace $W \subsetneq D_0$, extending via Kirby–Zilber free closure to a countable ELA field $(K, E)$ with ${}^h\pi_K = N$ and `SatisfiesSchanuelDefect K E 1` (similarly for rational bases ${}^4_\lambda r = N$).
   - *Evidence:* Kernel-checked (`ExponentialFieldBarrier.lean`, `RationalTowerBarrier.lean`, `AbstractExpImplications.lean`, `BarrierSchanuelDefectAndEulerGs.lean`, `HeightUniformBarrierAndNivenExp.lean`, `MoonshotFourExpAndTowerReductions.lean`, `MoonshotStructuralRankAndUniversalLock4c.lean`; report `EXPONENTIAL_FIELD_BARRIER.md`).

2. **Structural rank conjecture and named matrix-rank conjectures (`Lock 1C`).**
   - *Ruled out:* Diaz–Roy's Structural Rank Conjecture (`rk_K(M) = rk_{\overline{\mathbb{Q}}(X)}(M_{\text{str}})`), sharp rank bound $dl/(d+l)$, and every rank statement about matrices over $\overline{\mathbb{Q}}$-linear combinations of logarithms of algebraic numbers that follows from `AIL`.
   - *Kill reason:* `AIL` makes specialization $\overline{\mathbb{Q}}[X_1, \dots, X_r] \to K$ injective on a $\mathbb{Q}$-basis of logarithms of algebraic numbers, so `AIL` implies Structural Rank (`structuralRank_of_ail`). Therefore all these conjectures hold inside the Lock-1 barrier models where $\pi_K^{\pi_K} = N$, ${}^4\pi_K = N$, and ${}^4_\lambda(22/7) = N$.
   - *Evidence:* Kernel-checked (`MoonshotStructuralRankAndUniversalLock4c.lean`: `lock1c_structuralRank_insufficient_all_targets`; report `MOONSHOT_BEYOND_LOCK4_REPORT.md` §1).

3. **Ordered real-closed exponential fields without derivative-scale trigonometric control (`Lock 2`).**
   - *Ruled out:* Ordered real-closed exponential fields $(R, <, E, Z_R)$ with Shepherdson / Mourgues–Ressayre integer parts, strict convexity $E(x) > 1 + x$ ($x \ne 0$), conjugation on $R(i)$, cyclic kernel $2i\pi_R\mathbb{Z}$ ($3 < \pi_R < 4$), and `LW + Baker + AIL + 4E + 6E + SC_≤4`, lacking derivative-scale trigonometric control $|E(ix) - 1 - ix| \le x^2$ ($E'(0) = 1$).
   - *Kill reason:* Any integer part satisfies $Z_R \cap \operatorname{Fin}(R) = \mathbb{Z}$, forcing $\operatorname{st}(\pi_R) = t_N$. Because $\dim_{\mathbb{Q}}\operatorname{span}_{\mathbb{Q}}\{1, t_N, {}^2 t_N, {}^3 t_N\} \ge 3$ unconditionally, an infinitesimal hyperreal germ around $t_N$ builds an ordered involutive barrier model with ${}^4\pi_R = N \in \mathbb{Z} \subseteq Z_R$. On $\mathbb{C}$, the map $E_b(x + iy) = e^{x + iby}$ with $b = \pi/t_N$ is a homomorphism that agrees with $\exp$ on $\mathbb{R}$, commutes with conjugation, has kernel $2i t_N\mathbb{Z}$, and gives ${}^4\pi_{E_b} = N$; it is not complex differentiable (`hasDerivAt_anisoExp_iff`). Whether $E_b$ satisfies Lindemann–Weierstrass or Baker is not known, so the study does not offer $E_b$ as a barrier model (`ORDERED_EXP_BARRIER_STUDY.md` Remark 4.3), though it illustrates what the derivative scale contributes. Adding $|E(ix) - 1 - ix| \le x^2$ forces $\operatorname{st}(\pi_R) = \pi$ and collapses the ordered theory back to the original problem in $\mathbb{R}$. Separately (filed under Lock 4A), a discontinuous field automorphism $\sigma \in \operatorname{Aut}(\mathbb{C})$ with $\sigma(\pi) = \pi + 1$ preserves Schanuel defect at every $k$ (`metric_separation_theorem`); $(\mathbb{C}, E_\sigma)$ is isomorphic to $(\mathbb{C}, \exp)$ (so it is not a countermodel to the target), showing that isomorphism type alone does not see the metric position of $\pi$.
   - *Evidence:* Kernel-checked are $Z_R \cap \operatorname{Fin}(R) = \mathbb{Z}$, standard-part forcing, trigonometric collapse, $\dim \ge 3$, the base step (a generic tower germ in $\mathbb{R}^*$, `ordered_theoremB_base_step_unconditional`), `metric_separation_theorem`, and the statement about $E_b$ (`OrderedExpBarrier.lean`, `OrderedTrigCollapse.lean`, `CauchyRiemannAndDim3.lean`, `OrderedFourPointPredim.lean`, `RealSuperRootBarrier.lean`, `OrderedTheoremBLemma51AndClaim1.lean`, `OrderedExpBarrierTheoremB.lean`, `MoonshotZeroDefectAnalyticRigidity.lean`). The end-to-end ordered model of Theorem 6.1 is `LLM-audited (unrefereed)` (`ORDERED_EXP_BARRIER_STUDY.md`).

4. **Homomorphisms into $\mathbb{G}_a^{d_0} \times \mathbb{G}_m^{d_1}$ with algebraic tangent data (`Locks 4B, 4C`).**
   - *Ruled out:* Analytic subgroup homomorphisms $\phi : \mathbb{C}^m \to \mathbb{G}_a^{d_0} \times \mathbb{G}_m^{d_1}$ whose tangent Lie subalgebra $W = \ker(H_a \mid H_m)$ is defined over $\overline{\mathbb{Q}}$ (the *tangent rule*, called Rule A1 in the Round 6 report) and whose lattice maps into $G(\overline{\mathbb{Q}})$ (the *lattice rule*, called Rule A2 in the Round 6 report), in every dimension $(d_0, d_1, m, l)$.
   - *Kill reason:* Under `AIL`, $H_a x_s + H_m Q_s u = 0$ splits into $H_a x_s = 0$ and $H_m Q_s = 0$, trapping $\phi(\Gamma)$ in a split algebraic subgroup inside every Lock-1 model (`universal_lock4c_holds_in_lock1_models`); single-point Gelfond–Schneider also rules out any nonzero $\overline{\mathbb{Q}}$-tangent derivation on $\mathbb{G}_m^2$ and $\mathbb{G}_a \times \mathbb{G}_m^2$ (`Lock 4B`). The only escapes recorded take a pointwise zero-defect Schanuel instance as an explicit hypothesis (rank $3$ for $\pi^\pi$ and ${}^4(22/7)$, rank $5$ for ${}^4\pi$): the Round 6 report's control drops the lattice rule, and `nonAlgTangent_gm3_escapes_lock1` records tangent directions with a transcendental coordinate.
   - *Evidence:* Kernel-checked (`MoonshotDerivativeObstructionAndKroneckerDrop.lean`, `MoonshotStructuralRankAndUniversalLock4c.lean`; report `MOONSHOT_BEYOND_LOCK4_REPORT.md` §2).

5. **Galois-conjugate branches of a rational base (`Lock 1B`).**
   - *Ruled out:* Adjoining all $p$ Galois conjugates $\beta_j = \zeta_p^j \beta_0$ of $\beta_0 = (a/p)^{a/p}$ (e.g. $r = 22/7$, $p = 7$) and $\gamma_j = \exp(\beta_j \log r)$ to force a multi-branch contradiction on ${}^4(a/p) = N$.
   - *Kill reason:* The multiplicative norm relation $\prod_{j=0}^{p-1} \gamma_j = 1$ drops transcendence degree by $1$ and matches the additive trace relation $\sum_{j=0}^{p-1} \beta_j = 0$ dropping $\dim_{\mathbb{Q}}$ by $1$, leaving the Schanuel defect identically $\delta = 1$.
   - *Evidence:* Kernel-checked (`MoonshotGaloisEquivariantBarrier.lean`, `MoonshotRationalTowerGaloisAndBounds.lean`; report `MOONSHOT_ZERO_DEFECT_REPORT.md` §2).

6. **Linear differential equations and Mahler-type functional equations (`Lock 3`).**
   - *Ruled out:* D-finite / holonomic linear ODEs, $d$-Mahler functional equations $\sum P_j(z) f(z^{d^j}) = 0$, and uncoupled $p$-adic tower contractions for $z^z$, iterated exponentials, or the height generating series $G_x(z) = \sum_{h \ge 0} ({}^h x) z^h$.
   - *Kill reason:* Every non-constant polynomial combination of $u, e^u, z^z, {}^3 z, {}^4 z$ involving height $\ge 2$ has infinite growth order $\log\log M(R) \ge c R$, violating D-finite and Mahler bounds; $G_x(z)$ has zero archimedean convergence radius for all $x > e^{1/e}$ (including all super-roots $t_N$); and $p$-adic contractions (e.g. $p \in \{3, 5\}$ for $22/7$) converge along branches disconnected from transcendental archimedean ${}^3_{\mathbb{R}} r$.
   - *Evidence:* The kernel checks infinite order and the growth walls (`IteratedExpGrowthWall.lean`, `IteratedExpGrowthWallClosure.lean`); the step from infinite order to "no linear differential equation, no Mahler equation" is the standard finite-order fact and is prose (`MAHLER_HOLONOMY_TOWER_STUDY.md`), not formalized in Lean.

### 4.2 Examined and dead written analyses (items 7 to 14)

7. **One-variable auxiliary polynomials in $z, \log z, e^{iz}, z^z, {}^3 z, {}^4 z$ at $z = \pi$ with Philippon's criterion.**
   - *Kill reason:* Multiplicity is not the wall (the six functions form an order-5, degree-7 Pfaffian chain in $u = \log z$ with Gabrielov bound $2^{10} D(D+7)^5 \asymp D^6$). Growth order is the wall: Cauchy's derivative cost is $T\log T$, while an infinite-order function allows only a radius $R = O(\log T)$. Two kernel-checked rate statements carry this: `log_gain_cap` proves that a gain $S\log R$ set against a growth term $D e^R$ ($D > 0$, $S/D \ge e$) satisfies $S\log R - D e^R \le S\log\log(S/D)$ for every $R > 0$; and `towerU_growth_wall` proves that with $M(R) = \max_{|u - \log\pi| \le R}|z^z|$, $T!\,M(R)/R^T \ge (T/(e\log T))^T$ for every $R > 0$ and $T \ge 3$. Thus the Schwarz gain is $O(T\log\log T) = o(T\log T)$. Note that Lemma 4.1 of the Round 5 audit (`towerU_no_smallness`: $T!\,M(R)/R^T \ge 1$) is true but is not the reason: the finite-order function $e^u$ satisfies the same inequality (`o3_exp_no_smallness`), so a breaker must not use Lemma 4.1 alone as a kill test. In the $z$-chart, the branch point at $0$ caps Koebe conformal radius at $4\pi$. Confirmed by the true negative at $u_k = 2\pi i k$ ($z = 1$), where all jets of the five tower functions lie in $\mathbb{Z}[2\pi i k] \subset \mathbb{Q}(i\pi)$ (transcendence degree $1$).
   - *Sources:* `WAVE3_HANKEL_AND_ITERATED_EXP_AUDIT.md` §4.1–4.6; `IteratedExpGrowthWall.lean`, `IteratedExpGrowthWallClosure.lean`.

8. **Several-variable auxiliary polynomials at $(\pi, \dots, \pi)$.**
   - *Kill reason:* Vanishing to total order $T$ at the single diagonal point $(\pi, \dots, \pi) \in \mathbb{C}^m$ imposes $\binom{T+m}{m} \asymp T^m$ linear constraints in Siegel's lemma while restricting to a complex line buys the exact same $o(T\log T)$ Schwarz gain against Cauchy's $T\log T$.
   - *Sources:* `WAVE3_HANKEL_AND_ITERATED_EXP_AUDIT.md` §4.5–4.6.

9. **Two-variable interpolation determinants, $\bar\partial$ estimates, and Arakelov slopes on product grids.**
   - *Kill reason:* In $\mathbb{C}^2$, the dilated $L \times L$ determinant vanishing order drops from $L(L-1)/2$ to $\frac{2\sqrt{2}}{3}L^{3/2}$ (`6 -> 4` for the $4 \times 4$ determinant on the $2 \times 2$ grid $(1, \pi) \times (\log\pi, i)$, $L = 4$, `kronecker_order_drop_six_to_four_pi_grid`); $T \le 7$ stalls ($\sqrt{7} < e$). Across product grids, exact rational LPs for 2-variable determinants (exponent $\le 6/5$) and Bombieri–Hörmander $L^2$ $\bar\partial$ / Arakelov Bost–Charles slopes ($\omega_T(\Gamma) \lesssim T S^{\ell/2}$) fall short of the required transcendence-degree thresholds (e.g. $\eta = 5/2$ vs required $> 4$ on $(1,\pi)\times(\log\pi,i)$ for the height-2 statement $\pi^\pi \in \mathbb{Q}$, gap $3/2$).
   - *Sources:* `MOONSHOT_ZERO_DEFECT_REPORT.md` §4; `MoonshotZeroDefectAnalyticRigidity.lean`, `MoonshotDerivativeObstructionAndKroneckerDrop.lean`, `LaurentAnisotropicCeiling.lean`.

10. **Laurent interpolation determinants on coupled tower lattices.**
    - *Kill reason:* The mixed tower lattice $\Sigma = \mathbb{Z}(i\pi) + \sum_{j=0}^3 \mathbb{Z}({}^j\pi \log\pi)$ has rank $r \ge 4$ (`coupled_pi_tower_logs_finrank_ge_four`) but contains no $2 \times 2$ product grid in the free tower ring (`no_2x2_product_grid_in_free_tower_height`, `132,496` grids checked). On collinear $1 \times r$ lattices, Schneider/Gel'fond exponents $2r/(r+1)$ and $(2r+1)/(r+1)$ stay strictly below $2$ for every rank $r$, the anisotropic ceiling is $\kappa_{\max}(r) = r/(r-1) < 2$ for all $r \ge 3$ (and equals $2$ at $r = 2$), and a single Laurent determinant has exponent $< 4/3$, proving only $\operatorname{trdeg} \ge 1$ (already given by Lindemann).
    - *Sources:* `DOUBLE_LOCK_LAURENT_TRANSCENDENCE.md`; `LaurentAnisotropicCeiling.lean`.

11. **Point counting on definable curves (Pila–Wilkie).**
    - *Kill reason:* On $[2, 4]$, $y = {}^4(2\arcsin u)$ is an order-6, degree-6 Pfaffian curve in $\mathbb{R}_{\text{an},\exp}$ through $(1, {}^4\pi)$, but Bombieri–Pila interpolation requires $\binom{D+2}{2} \ge 3$ points so $C(\varepsilon) H^\varepsilon \ge 1$ can never exclude a single point, and a hypothetical integer point $(1, N) \in \mathbb{Z}^2$ has trivial Galois orbit $[\mathbb{Q}(1, N):\mathbb{Q}] = 1$.
    - *Sources:* `DOUBLE_LOCK_COUPLING_FRONTIER.md` §2; `TOWER_DIOPHANTINE_FRONTIER_FABLE.md` Remark 7.2.

12. **Padé, hypergeometric, and matrix-field constructions for $\pi$-related constants.**
    - *Kill reason:* Beukers/Rhin–Viola/ZZ(2,2,3) box integrals, Wilf–Zeilberger cocycles, Conservative Matrix Fields, CDT conformal holonomy pullbacks, and Nesterenko's Ramanujan $(P, Q, R)$ ring at $q = e^{-2\pi}$ generate periods and modular values decoupled from $\log\pi$ and ${}^h\pi$.
    - *Scope:* This entry covers constructions for $\pi$-related constants (periods and modular values). It does not cover the construction of Section 5 (vanish at $s = 0$, evaluate at $s = \log\pi$, conclude through a criterion for algebraic independence), which is the open item of L11 and the starting point of L5. The Round 5 audit (§4.7) lists "Padé approximation at a rational point followed by evaluation at $\pi$" as not covered and gives one line of reason ("$\pi$ is not algebraic"); it did not audit the Section 5 count.
    - *Sources:* `CMF_EXPLORATION_CLAUDE.md`, `WZ_CMF_FRONTIER_FABLE.md`, `WAVE3_HANKEL_AND_ITERATED_EXP_AUDIT.md` §2 & §4.7, `ROUND5_PARK_MEMO.md` §1.

13. **Linear forms in logarithms, $abc$, and $p$-adic logarithms.**
    - *Kill reason:* In ${}^3 x \log x = \log N$ the coefficient $u = {}^3 x$ is not a known algebraic number. For a rational base such as $22/7$ it is transcendental by Gelfond–Schneider. For $x = \pi$ nothing is proved about ${}^3\pi$ beyond ${}^3\pi \notin \mathbb{Z}$ (digits) and, under the hypothesis ${}^4\pi = N$, ${}^3\pi \notin \mathbb{Q}$ (if ${}^3\pi = a/b$ then $\pi^a = N^b$). In addition, $\log\pi$ is not the logarithm of an algebraic number, so for base $\pi$ the form lies outside Baker's theory before the coefficient is considered. Even for rational bases, replacing $u$ by continued-fraction convergents $a_k/b_k$ turns every lower bound on $|\Lambda(a_k, b_k)|$ into an upper cap on $b_{k+1}$, and the exact integer decoy $\theta_0 = \log N_0 / \log x$ ($x^{\theta_0} = N_0 \in \mathbb{Z}$) shares all convergents with $u$ below brute-force precision ($2.52 \times 10^{18}$ bits for $22/7$), so no valid cap can be broken with fewer bits than direct evaluation.
    - *Sources:* `TOWER_DIOPHANTINE_FRONTIER_FABLE.md`; `RationalTowerDiophantineGap.lean`.

14. **Direct computation with fewer than about $2.2 \times 10^{18}$ bits.**
    - *Kill reason:* Any enclosure of $\pi$ coarser than $p^* + 67.08 \approx 2.213 \times 10^{18}$ bits has width exceeding consecutive super-root spacing $\Delta t_N \approx 10^{-6.6626 \times 10^{17}}$ and therefore contains a true-negative super-root $t_N$ with ${}^4 t_N = N \in \mathbb{Z}$. Also $\mathbb{Z}[\pi] \cong \mathbb{Z}[X]$ admits no archimedean-compatible modular reduction to $\mathbb{Z}/m\mathbb{Z}$.
    - *Scope:* This bounds the precision of $\pi$ that a method working from an enclosure of $\pi$ must use. It is not a bound on the memory a method must hold, and not a lower bound on the length of a proof. Those are the questions of L1 and F8 and they are open.
    - *Sources:* `pitower/compute_frontier/BRUTE_FORCE_COST_MODEL.md`; `ORDERED_EXP_BARRIER_STUDY.md` Theorem 1.3; `phase0_controls_benchmark.md` §2.4 & §4.

---

## 5. Untested item from the Round 5 audit (required reading for L5 and L11)

`pitower/curriculum_memory/WAVE3_HANKEL_AND_ITERATED_EXP_AUDIT.md` Section 4 proved that all $u$-derivatives of $z, z^z, {}^3 z, {}^4 z$ at $u = 0$ (and more generally $u \in 2\pi i\mathbb{Z}$) are integer polynomials in $u$ (§4.3, used there as a true negative; kernel-checked as `towerU_jet_at_period`), and that the tower functions form a Pfaffian chain whose multiplicity bound is not the bottleneck. In the notation of form F7 (`phase0_controls_benchmark.md` §5.3), the $n$-th derivative of ${}^k(e^s)$ at $s = 0$ is $t_{k,n+1}/(n+1)$ (the forest number), while $t_{k,m}$ itself is the $m$-th derivative of $T_k(s) = s \cdot {}^k(e^s)$. Section 4.7 of the Round 5 audit left one specific architecture unaudited:
- Construct an auxiliary polynomial using vanishing at the **arithmetic point** $s = 0$ ($x = 1$) of the towers (where all derivatives of $s, e^s, {}^2(e^s), {}^3(e^s), {}^4(e^s)$ — equivalently $s$ and $T_1, \dots, T_4$ — are integers) and evaluate at $s = \log\pi$ (analogous to Nesterenko constructing at the cusp $q = 0$ of $P, Q, R$ and evaluating at $q = e^{-2\pi}$).
- **Immediate honesty check required by `purposes_round7.md` §7:** Unlike Nesterenko's $P(q), Q(q), R(q)$ — which have integer Taylor coefficients *without* $1/m!$ denominators, finite convergence radius $|q| < 1$, and a single differential ring containing the evaluation data — the tower functions $T_k(s)$ carry $1/m!$ denominators (exponential generating functions), have infinite growth order, and do not share $s = 0$ as an arithmetic point with $e^{i e^s}$ ($e^{i e^0} = e^i$ is transcendental by Lindemann–Weierstrass). L5 and L11 must face those exact obstructions head-on rather than glossing over them.

---

## 6. Primary sources (Section 9; bibliographic data checked by web search on 2026-11-30)

Full bibliographic metadata and summary statements are archived in `pitower/curriculum_memory/round7_ideas/phase0_sources_and_log.md` Part A. Theorem and page numbers below come from metadata and secondary citations; any card that relies on a specific published statement must open and verify the source first.

1. **S. Lang (1966)**, *Introduction to Transcendental Numbers*, Addison-Wesley, Ch. III pp. 30–31 — Schanuel's conjecture.
2. **M. Waldschmidt (2000)**, *Diophantine Approximation on Linear Algebraic Groups*, Grundlehren 326, Springer — Linear Subgroup Theorem (Thm 11.5), Strong 4E/5E/6E, Structural Rank (§12.4), Ch. 14–15.
3. **Yu. V. Nesterenko (1996)**, "Modular functions and transcendence questions", *Sb. Math.* 187(9), 1319–1348 — $\operatorname{trdeg}_{\mathbb{Q}}\mathbb{Q}(q, P(q), Q(q), R(q)) \ge 3$ ($0 < |q| < 1$); algebraic independence of $\pi, e^\pi, \Gamma(1/4)$.
4. **P. Philippon (1986)**, "Critères pour l'indépendance algébrique", *Publ. Math. IHÉS* 64, 5–52 — Algebraic independence criterion, Théorème 2.11 (numbering from a secondary citation, `arXiv:1005.1216`).
5. **G. Pólya (1915)**, "Über ganzwertige ganze Funktionen", *Rend. Circ. Mat. Palermo* 40, 1–16 — Satz I: integer-valued entire function with $r^{1/2} M(r) / 2^r \to 0$ (in particular exponential type $< \log 2$) is a polynomial.
6. **H. Kneser (1950)**, "Reelle analytische Lösungen der Gleichung $\varphi(\varphi(x)) = e^x$ und verwandter Funktionalgleichungen", *J. Reine Angew. Math.* 187, 56–67 — Real-analytic Abel function $\psi(e^x) = \psi(x) + 1$ via complex conjugate fixed points.
7. **D. Richardson (1997)**, "How to recognize zero", *J. Symbolic Comput.* 24(6), 627–645 — Semi-algorithm for zero recognition in elementary constants, terminating conditionally on Schanuel's conjecture.
8. **A. Macintyre and A. Wilkie (1996)**, "On the decidability of the real exponential field", in *Kreiseliana* (ed. P. Odifreddi), A K Peters, 441–467 — Decidability of $\operatorname{Th}(\mathbb{R}_{\exp})$ conditional on Real Schanuel.
9. **B. Zilber (2005)**, "Pseudo-exponentiation on algebraically closed fields of characteristic zero", *Ann. Pure Appl. Logic* 132(1), 67–95 — Categoricity of pseudo-exponential fields with standard cyclic kernel, Schanuel predimension, and strong exponential-algebraic closedness.
10. **J. Pila and A. Wilkie (2006)**, "The rational points of a definable set", *Duke Math. J.* 133(3), 591–616 — Theorem 1.8: $N(X - X^{\text{alg}}, T) \le c(X, \varepsilon) T^\varepsilon$.
11. **M. Kontsevich and D. Zagier (2001)**, "Periods", in *Mathematics Unlimited — 2001 and Beyond*, Springer, 771–808 — Definition of periods (§1.1, p. 772).

---

## 7. Idea card specification, breaking rules, and Lean policy

Every Phase A lens session produces either one or more 1-page idea cards (all 8 fields required, `purposes_round7.md` Section 12) or a written kill proving that the object sought by the lens cannot exist:

1. **Lens and claim**, in one line.
2. **The object that must exist.**
3. **Why it is not on the stop-list.** Name the closest entries from Section 4 and the exact difference.
4. **Lock check.** (a) Property of $\mathbb{C}$ used that countable defect-1 ELA models lack. (b) Exact property of $\pi$ used that super-roots $t_N$ lack. (c) Why infinite-order growth does not block it. (d) Why it is not a commutative algebraic-group argument with algebraic tangent data.
5. **Controls.** What the same argument says for base $2$ and base $3$, at a super-root $t_N$, and at one computable neighbour (${}^3\pi$ or ${}^4 e$).
6. **First lemma: the separating step.** A concrete mathematical statement that is **false at a named decoy** (naming the exact super-root $t_N$ or barrier model) and testable within an hour, with the test procedure. A lemma that also holds at its decoy is not a first lemma.
7. **If the lemma holds:** the next two steps to the target.
8. **Weakest point**, in the author's own words.

**Breaking order (`purposes_round7.md` Section 13):** (1) stop-list match; (2) A1 to A4; (3) controls A5 and A6; (4) whether the first lemma actually fails at its named decoy; (5) quantitative count of conditions against gains; (6) 60-second symbolic or numerical falsification of the first lemma. Verdicts: `KILLED`, `WOUNDED`, or `ALIVE` (requires two breakers, the first from the other model family and the second from the strongest untouched model). An author may appeal a `KILLED` verdict once in writing; the appeal is decided by the strongest model that wrote neither the card nor the verdict.

**Lean policy (`purposes_round7.md` Sections 10 and 16):** No module is added to `pitower/formal_lean/PiTower/Verified/` unless formalizing the first lemma of a survivor (a card that passes A1–A6 and survives two breakers). Any scratch Lean checks go in `pitower/formal_lean/PiTower/Staging/` only.
