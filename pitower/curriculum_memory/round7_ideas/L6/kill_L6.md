# Written Kill of Lens L6: Expansions

- **Lens:** L6 (Expansions — `pitower/purposes_round7.md` Section 7).
- **Round / Phase:** Round 7, Phase A (Generation A).
- **Author:** Gemini 4 Neon (`xhigh`).
- **Date:** `2026-11-30`.
- **Outcome:** `KILL`.
- **Scope:** Base-$b$ and binary expansions (form F5), base-$\pi$ ($\beta$-)expansions, regular and generalized continued fractions, Engel, Sylvester, Pierce, Cantor/factorial, Lüroth, Minkowski question-mark, and $p$-adic Hensel expansions.

## Summary

Lens L6 asks for a provable structural property of base-$b$, base-$\pi$, reciprocal-series, or continued-fraction expansions that forces the binary expansion of $2^f$ in form F5 not to terminate within $n$ places (equivalently ${}^4\pi \notin \mathbb{Z}$), while failing at bases $2$, $3$, and every real fourth super-root $t_N$, and escaping stop-list items 13 and 14.

No such expansion mechanism exists in current mathematics. Three obstructions close the lens:

1. **Wrong logical direction and rational exemption.** Every combinatorial-expansion transcendence theorem (Ridout, Schmidt's Subspace Theorem, Mahler's method, Ferenczi–Mauduit, Adamczewski–Bugeaud) excludes *irrational algebraic* numbers from having low-complexity or structured expansions, while permitting *rational* numbers. Under the negation ${}^4\pi = N$, the target quantity $2^f = N \cdot 2^{-n}$ is rational, and by Lock 1 (stop-list item 1) the hypothesis introduces no new irrational algebraic number. Conversely, no forward theorem extracts infinite-tail digit or continued-fraction properties of an exponential tower from an analytic definition of its base.
2. **Exact finite-prefix indistinguishability at the floor super-root.** For $N_0 = \lfloor {}^4\pi \rfloor$ and the unique real root $t_{N_0} \in (3, 4)$ of ${}^4 t_{N_0} = N_0$, the binary expansion of $2^{f(\pi)}$ agrees bit-for-bit with the terminating expansion of $2^{f(t_{N_0})} = N_0 \cdot 2^{-n}$ on every fractional bit up to position $n$, with zero carry-boundary exceptions. Analogous prefix identities hold in every integer base $b \ge 2$ and across regular continued fractions, $\beta$-expansions, and Engel, Sylvester, Pierce, Cantor, and Lüroth series up to the same precision scale. Any finite-prefix criterion below that scale holds identically at $t_{N_0}$ and collapses into stop-list item 14.
3. **Control failures at base $3$, super-roots $t_N$, and ${}^4 e$.** At base $3$, $f(3)$ is transcendental (by Gelfond–Schneider) and $2^{f(3)}$ has generic-looking leading binary digits before terminating cleanly at bit $n_2(3)$. At the positive control ${}^4 e$, the base $e$ already has an explicit Hurwitz continued fraction, an explicit Engel expansion, an explicit factorial series, irrationality measure $\mu(e) = 2$, and $\log e = 1$, yet no expansion theorem proves even $e^e \notin \mathbb{Q}$ or ${}^4 e \notin \mathbb{Z}$ without computing past the units bit.

---

## 1. The Object Sought by Lens L6

In form F5 (`ROUND7_CRUX_BRIEF.md` Section 2), set
$$x = {}^3\pi \cdot \log_2 \pi, \qquad n = \lfloor x \rfloor = 2{,}213{,}275{,}961{,}092{,}431{,}622, \qquad f = x - n \in [0, 1).$$
Then ${}^4\pi = 2^n \cdot 2^f$ with $2^f \in [1, 2)$, so
$${}^4\pi = N \in \mathbb{Z} \iff 2^f = N \cdot 2^{-n} \iff \text{the binary expansion of } 2^f \text{ terminates within } n \text{ fractional bits.}$$
More generally, Lens L6 seeks an unconditionally provable property $P$ of an expansion representation — base-$b$ digits of $\pi, \log\pi, {}^3\pi, 2^f$, or ${}^4\pi$; base-$\pi$ ($\beta$-)expansions; regular or generalized continued fractions; or Engel, Sylvester, Pierce, Cantor, Lüroth, Minkowski-$?$, or $p$-adic expansions — such that:

- $P$ holds at $\pi$ and forces non-termination of $2^f$ within $n$ bits;
- $P$ passes admissibility tests A1 to A6 (in particular A2: uses an exact property of $\pi$ lacking at every super-root $t_N$; A3: respects infinite growth order of the tower functions; A5: fails at bases $2, 3$ and every $t_N$; A6: agrees with ${}^3\pi$ and ${}^4 e$);
- $P$ does not reduce to linear forms in logarithms with transcendental coefficients (stop-list item 13) or direct computation past $p^* \approx 2.213 \times 10^{18}$ bits (stop-list item 14).

---

## 2. Survey of Provable Expansion Theorems (as of 2026)

### 2.1 Arithmetic Baseline of the Tower Constants

Before surveying expansion theorems, note what is unconditionally proved about the constants appearing in the $\pi$-tower and the $e$-tower:

| Constant | Status (2026) | Proof / Source |
|---|---|---|
| $\pi$, $e$ | Transcendental | Lindemann (1882), Hermite (1873) |
| $\log_2 \pi$ | Irrational; transcendence and finite $\mu$ open | If $\log_2 \pi = p/q$, then $\pi^q = 2^p$, contradicting Lindemann |
| $\log \pi$ | Irrationality open | $\log\pi = p/q \iff \pi^q = e^p$, open |
| $\pi^\pi$, ${}^3\pi$, $e^e$, ${}^3 e$, ${}^4 e$ | Irrationality open; $\notin \mathbb{Z}$ by digits only | No digit-free proof above height 1 for base $\pi$ or base $e$ |
| ${}^3\pi$ (under ${}^4\pi = N$) | Irrational | If ${}^3\pi = a/b$, then $\pi^a = N^b$, contradicting Lindemann |
| $f = \log_2(N/2^n)$ (under ${}^4\pi = N$) | Transcendental | Leading digits give $2^f \approx 1.8433 \notin \{1, 2\}$, so $N$ is not a power of $2$ and $f \notin \mathbb{Q}$; if $f \in \overline{\mathbb{Q}} \setminus \mathbb{Q}$, then $2^f$ is transcendental by Gelfond–Schneider, contradicting $2^f = N/2^n \in \mathbb{Q}$ |

### 2.2 Base-$b$ and Binary Expansions

1. **Exact characterizations of rationals.** A real number lies in $\mathbb{Z}[1/b]$ if and only if its base-$b$ expansion terminates, and lies in $\mathbb{Q}$ if and only if its base-$b$ expansion is eventually periodic. This merely restates F1 as F5.
2. **Algebraic irrationals (lower bounds on complexity and sparsity).**
   - **Ridout (1957)** extended Roth's theorem to restricted prime denominators: for an algebraic irrational $\alpha$ and every $\varepsilon > 0$, $|\alpha - p/b^k| > b^{-(1+\varepsilon)k}$ for large $k$, bounding zero-run lengths after position $k$ by $\varepsilon k$.
   - **Bailey–Borwein–Crandall–Pomerance (2004)** proved that an irrational algebraic number $y$ of degree $D$ has at least $C N^{1/D}$ ones among its first $N$ binary digits.
   - **Adamczewski–Bugeaud (2007, *Ann. Math.* 165)** used Schmidt's Subspace Theorem to prove that every irrational algebraic number satisfies $\liminf_{N \to \infty} p(N)/N = \infty$ for its base-$b$ subword complexity $p(N)$, ruling out all non-periodic automatic and morphic base-$b$ expansions for algebraic numbers. **Bugeaud (2007, 2012)** gave further lower bounds on digit changes using linear forms in logarithms and the Subspace Theorem.
3. **Constructed transcendental numbers (expansion-to-transcendence direction).**
   - **Liouville (1844):** rapid zero runs force transcendence.
   - **Mahler (1929), Nishioka (1996), Adamczewski–Faverjon (2017, *Proc. LMS* 115):** values of $k$-Mahler functions (including base-$b$ numbers with $b$-automatic digit sequences) at nonzero algebraic points are either in the base number field or transcendental, with a decision procedure for linear relations.
   - **Ferenczi–Mauduit (1997)** and **Adamczewski–Bugeaud (2007):** non-periodic Sturmian, Arnoux–Rauzy, stammering, or linear-complexity base-$b$ expansions represent transcendental numbers.
4. **Explicit analytic transcendental constants (analytic-to-expansion direction).**
   - For classical constants such as $\pi, e, \log 2, \zeta(3)$, normality, digit frequencies, and even the infinite occurrence of every decimal digit remain open.
   - The **Bailey–Crandall (2001)** dynamical program (Hypothesis A) links base-$b$ normality of BBP-type polylogarithmic constants $\sum b^{-k} / p(k)$ to equidistribution of $x_m = \{b x_{m-1} + 1/p(m)\}$. Hypothesis A is unproved even for $\log 2$ and $\pi$, and tower values such as ${}^4\pi$ or $2^f$ have no known BBP-type series.
   - The *only* unconditional base-$b$ digit statements proved for explicit analytic transcendental constants beyond non-periodicity are quantitative consequences of an already-proved finite irrationality measure $\mu(\xi)$: if $|\xi - p/q| > c q^{-\mu}$ for $q \ge q_0$, then a block of $0$s (or $(b-1)$s) starting at position $k$ has length at most $(\mu - 1)k + O(1)$, yielding $\Omega(\log N / \log \mu)$ digit changes up to position $N$.
   - Known irrationality measure bounds for $\pi$: Mahler (1953) $\mu(\pi) \le 42$; Hata (1993) $\mu(\pi) \le 8.016045$; Salikhov (2008) $\mu(\pi) \le 7.606308$; Zeilberger–Zudilin (2020) $\mu(\pi) \le 7.103205334137$; Bai (2026) $\mu(\pi) \le 7.101862832357$ (an unrefereed September 2026 preprint claims $\mu(\pi) = 2$; as Section 3 shows, even $\mu(\pi) = 2$ does not alter the obstruction). For $e$: Davis (1978) proved $\mu(e) = 2$ with the exact factor $\frac{\log\log q}{2 q^2 \log q}$.
   - Applying an irrationality-measure zero-run bound to $2^f$ requires an *a priori* irrationality proof and measure for $2^f$, which is strictly stronger than ${}^4\pi \notin \mathbb{Z}$.

### 2.3 Regular and Generalized Continued Fractions

1. **Regular continued fractions (RCF).**
   - **Euler (1737)** and **Hurwitz (1896)** determined explicit quasi-periodic RCFs for $e = [2; 1, 2, 1, 1, 4, 1, 1, 6, \dots]$ and $e^{2/k}, \tan(1/k), \tanh(1/k)$ via Riccati / ${}_0F_1$ recurrences.
   - **Adamczewski–Bugeaud (2005, *Acta Math.* 195)** and **Adamczewski–Bugeaud–Davison (2006)** proved combinatorial transcendence criteria for RCFs via the Subspace Theorem: an irrational number whose RCF has sufficiently repetitive prefixes is either quadratic irrational or transcendental.
   - **What is unknown:** No structural property of the RCF of $\pi$ is known (it is open whether the partial quotients of $\pi$ are bounded or unbounded). Likewise, no structural theorem exists for the RCF of $\log\pi$, $\pi^\pi$, ${}^3\pi$, $2^{f(\pi)}$, or even $e^e$, ${}^3 e$, and ${}^4 e$.
   - **No nonlinear CF propagation:** Finite-state / homographic CF transducers (**Gosper 1972**, **Raney 1973**) act only by $\mathrm{PGL}_2(\mathbb{Z})$ Möbius maps. Neither $x \mapsto e^x$ nor $x \mapsto x^x$ admits an algebraic, finite-state, or Mahlerian action on continued-fraction partial quotients (consistent with stop-list item 6, `Lock 3`).
2. **Generalized continued fractions (GCF).**
   - Unlike its RCF, $\pi$ admits exact GCFs: Brouncker (1655) for $4/\pi$, Lange's GCF for $\pi$, and **Lambert (1761)** for $\tan z = z / (1 - z^2 / (3 - z^2 / (5 - \cdots)))$, where $\tan(\pi/4) = 1$ encodes the exact property $e^{i\pi} = -1$ (test A2). Similarly, $e^z$ admits Euler's GCF, whose convergents are the diagonal Padé approximants $P_n(z)/P_n(-z)$.
   - Classical GCF irrationality criteria (Lambert, Legendre: $b_k \ge |a_k| + 1$ for integer entries) require rational (or controlled algebraic) arguments $z$. At $z = {}^3\pi \log\pi$ (equal to $\log N$ under ${}^4\pi = N$), $z$ is transcendental, and the identical GCF for $e^z$ converges to the integer $N$ at every negative control $b = 2, 3, t_N$.
   - Attempting to couple Lambert's GCF for $\tan(z/4)$ with a formal C-fraction or J-fraction (Padé approximants) of ${}^4(e^s)$ or $T_4(s)$ around $s = 0$ reproduces stop-list items 7 and 12 and hits the infinite growth order wall (test A3, `towerU_growth_wall`).

### 2.4 Base-$\pi$ ($\beta$-)Expansions

For a real base $\beta > 1$, the Rényi map $T_\beta(y) = \{\beta y\}$ defines the greedy $\beta$-expansion $y = \sum_{k \ge 1} d_k \beta^{-k}$ ($d_k \in \{0, \dots, \lfloor\beta\rfloor\}$) and the expansion $d_\beta(1)$ of $1$.

- **Parry (1960)** characterized admissible sequences $d_\beta(1)$ lexicographically and showed that if $d_\beta(1)$ is finite or eventually periodic, then $\beta$ is an algebraic Perron number (a Parry number). By Lindemann's theorem, $d_\pi(1)$ is infinite and non-periodic; nothing further is proved about $d_\pi(1)$.
- **Schmidt (1980)** showed that for Pisot bases $\beta$, every $y \in \mathbb{Q}(\beta) \cap [0, 1)$ has an eventually periodic $\beta$-expansion.
- **Adamczewski–Bugeaud (2007, *ETDS* 27, Theorem 1)** proved that for an *algebraic* base $\beta$ ($|\beta| > 1$) with Mahler measure $\mathcal{M}(\beta)$, a bounded integer digit sequence $a$ with Diophantine exponent $\operatorname{Dio}(a) > \log \mathcal{M}(\beta) / \log |\beta|$ gives a sum $\sum a_k \beta^{-k}$ that lies in $\mathbb{Q}(\beta)$ or is transcendental. Because $\pi$ is transcendental, $\mathcal{M}(\pi)$ does not exist and this theorem does not apply.
- **No integrality characterization in base $\pi$.** Write ${}^3\pi = M + \theta$ with $M = \lfloor {}^3\pi \rfloor = 1{,}340{,}164{,}183{,}006{,}357{,}435$ and $\theta = \{{}^3\pi\} = 0.29744912964013141509\ldots$. Then ${}^4\pi = \pi^M \cdot \pi^\theta$ with $\pi^\theta = 1.40564870534514210711\ldots \in (1, \pi)$, whose base-$\pi$ expansion begins `1.10220202010122010210220021101103001130011222220111...`. However, because $\pi$ is transcendental, an integer $N$ does *not* have a terminating or periodic base-$\pi$ expansion: writing $N = P(\pi) + R$ with $P(X) \in \{0,1,2,3\}[X]$ of degree $M$, the tail $R = \sum_{j \ge 1} b_j \pi^{-j} = \{-P(\pi)\}$ is always infinite and non-periodic. Thus base-$\pi$ representation turns integrality from a termination condition into an equality between two uncomputed infinite transcendental tails.

### 2.5 Engel, Sylvester, Pierce, Cantor, Lüroth, Minkowski $?$, and $p$-Adic Expansions

- **Reciprocal series (Engel, Sylvester, Pierce, Oppenheim, Lüroth, Cantor).** A real number is rational if and only if its Engel, Sylvester, Pierce, or factorial Cantor ($q_k = k$) expansion terminates (or is finite/eventually periodic for Lüroth). Irrationality criteria (**Oppenheim 1972**, **Badea 1987**, Erdős–Straus) require integer denominators satisfying explicit growth recurrences (such as $a_{k+1} \ge a_k^2 - a_k + 1$ with strict inequality infinitely often for Sylvester-type series).
- **Empty forward theory for $\pi$ and towers.** While $e = 2 + \sum_{k \ge 2} 1/k!$ has the explicit Engel sequence $a_k = k+1$ and constant factorial digits $c_k = 1$, no closed form or structural theorem is known for the Engel, Sylvester, Pierce, factorial, or Lüroth expansions of $\pi$, $\log\pi$, $\pi^\pi$, ${}^3\pi$, $2^{f(\pi)}$, $e^e$, or ${}^4 e$. The Rabinowitz–Wagon mixed-radix representation $\pi = 2 \sum_{k \ge 0} k! / (2k+1)!!$ has only geometric ratio decay $\approx 2^{-k}$, so multiplying by $(2K+1)!!$ leaves a diverging tail $\gg K!$ and does not even prove $\pi \notin \mathbb{Q}$. Similarly, the tree series ${}^4\pi = \sum_{m \ge 0} \frac{t_{4,m+1}}{(m+1)!} (\log\pi)^m$ (form F7) has non-integer powers $(\log\pi)^m$ rather than integer Cantor digits, and evaluates to integers at $x = 2, 3, t_N$.
- **Minkowski's question-mark function $?(x)$.** Maps $\mathbb{Q}$ to $\mathbb{Z}[1/2]$ and encodes the RCF of $x$ in run-length binary. It is a strictly increasing homeomorphism that preserves the finite-prefix indistinguishability of the RCF and adds no new analytic input.
- **$p$-adic / Hensel expansions.** Because $\pi$ is transcendental over $\mathbb{Q}$, there is no archimedean-compatible embedding $\mathbb{Q}(\pi) \hookrightarrow \mathbb{Q}_p$ or $\mathbb{C}_p$, and $\mathbb{Z}[\pi] \cong \mathbb{Z}[X]$ admits no archimedean-compatible modular reduction (stop-list items 6, 13, 14).
- **Dynamical and ergodic theorems on digit shifts.** Writing $y = 2^f - 1 \in [0, 1)$, form F5 asks whether $T_2^n(y) = 0$ under $T_2(u) = \{2u\}$. Metric normality (**Borel 1909**) cannot rule out a single point $\pi$ or the countable set $\{t_N\}$. Simultaneous $\times 2, \times 3$ rigidity (**Furstenberg 1967**, **Rudolph 1990**, **Lindenstrauss 2006**, **Hochman–Shmerkin 2015**) permits zero-entropy atomic measures supported on periodic/dyadic orbits, so every rational $N/2^n$ (including all negative controls $b = 2, 3, t_N$) is consistent with these theorems. Fractional-part bounds for powers (**Flatto–Lagarias–Pollington 1995**) constrain the entire infinite orbit $\{\xi \beta^k\}_{k \ge 0}$, whereas ${}^4\pi = \pi^M \cdot \pi^\theta$ evaluates at a single exponent $M$, where $\xi = N \pi^{-M}$ achieves $\{\xi \pi^M\} = 0$ identically.

---

## 3. Proof of the Three Structural Obstructions Closing Lens L6

### 3.1 Obstruction 1: Logical Direction and Rational Exemption

Every known theorem connecting combinatorial or Diophantine structure of expansions to arithmetic nature (Section 2) has the form:
$$\text{(expansion of } \alpha \text{ satisfies structural property } S\text{)} \implies \alpha \in \mathbb{Q} \text{ (or } \mathbb{Q}(\beta)\text{) or } \alpha \text{ is transcendental.}$$
Equivalently, these theorems forbid *irrational algebraic* numbers from possessing sparse, automatic, Sturmian, or repetitive expansions. Under the hypothesis ${}^4\pi = N$:

- $2^f = N \cdot 2^{-n}$ is **rational**, which is explicitly allowed by Ridout, Schmidt's Subspace Theorem, Mahler's method, Ferenczi–Mauduit, and Adamczewski–Bugeaud;
- $f = \log_2(N/2^n)$ is **transcendental**, which is also allowed;
- By Lock 1 (`ExponentialFieldBarrier.lean`, stop-list item 1), the hypothesis ${}^4\pi = N$ is consistent with $\operatorname{trdeg}_{\mathbb{Q}}\mathbb{Q}(\pi, \log\pi, \pi^\pi, {}^3\pi) = 4$ and produces no new irrational algebraic number to which Roth/Ridout/Subspace Theorem could apply.

Thus no expansion-complexity theorem can refute ${}^4\pi = N$ by contradiction. Any expansion proof must instead run in the *forward* direction: proving directly from the analytic definition of $\pi$ and ${}^4\pi$ that the infinite tail of $2^{f(\pi)}$ is nonzero. As Section 2 establishes, no forward theorem of this kind exists in 2026 even for height-2 towers such as $e^e$ or $\pi^\pi$.

### 3.2 Obstruction 2: Exact Finite-Prefix Indistinguishability at $t_{N_0}$

Assume ${}^4\pi \notin \mathbb{Z}$ (otherwise $\pi = t_{N_0}$ and every expansion agrees identically), and let $N_0 = \lfloor {}^4\pi \rfloor$. Since $f_{\mathrm{tet}}(t) = {}^4 t$ is strictly increasing and smooth on $(1, \infty)$ with $f_{\mathrm{tet}}(3) < N_0 < {}^4\pi < f_{\mathrm{tet}}(4)$, there is a unique real fourth super-root $t_{N_0} \in (3, \pi)$ with ${}^4 t_{N_0} = N_0$.

**Proposition 1 (Exact $n_b$-digit prefix identity in every integer base).**
*For every integer base $b \ge 2$, set $n_b = \lfloor {}^3\pi \log_b \pi \rfloor$ and $f_b(t) = {}^3 t \log_b t - \lfloor {}^3 t \log_b t \rfloor$. Then $n_b(t_{N_0}) = n_b$, and the first $n_b$ fractional base-$b$ digits of $b^{f_b(\pi)}$ are identically equal to the first $n_b$ fractional base-$b$ digits of $b^{f_b(t_{N_0})} = N_0 \cdot b^{-n_b}$, with no carry-boundary exception.*

*Proof.* By definition of $n_b$ and $N_0$, $b^{n_b} \le {}^4\pi < b^{n_b + 1}$. Since $b^{n_b}$ is an integer and $N_0 = \lfloor {}^4\pi \rfloor$, it follows that $b^{n_b} \le N_0 \le {}^4\pi < b^{n_b + 1}$, so $\lfloor \log_b N_0 \rfloor = n_b$. Hence
$$b^{f_b(t_{N_0})} = \frac{N_0}{b^{n_b}} = \frac{\lfloor b^{n_b} \cdot b^{f_b(\pi)} \rfloor}{b^{n_b}}.$$
For any real $u \ge 0$, the first $n_b$ fractional base-$b$ digits of $u$ are uniquely determined by the integer $\lfloor b^{n_b} u \rfloor$, and coincide with the exact terminating expansion of $\lfloor b^{n_b} u \rfloor / b^{n_b}$. $\square$

In base $2$, Proposition 1 guarantees that $2^{f(\pi)}$ and the terminating dyadic rational $2^{f(t_{N_0})} = N_0 \cdot 2^{-n}$ share all $n = 2{,}213{,}275{,}961{,}092{,}431{,}622$ fractional bits verbatim; their expansions diverge only in the tail at bit positions $\ge n + 1$.

**Proposition 2 (Prefix indistinguishability across continued fractions, $\beta$-expansions, and reciprocal series).**
*Let $g(t) = {}^3 t \log t$ and $f_{\mathrm{tet}}(t) = {}^4 t = e^{g(t)}$. At $t = \pi$, $\log_2 g'(\pi) \approx 67.0761$, $\log_2 f_{\mathrm{tet}}'(\pi) \approx 2{,}213{,}275{,}961{,}092{,}431{,}689.96$, and $\log_{10} f_{\mathrm{tet}}'(\pi) \approx 666{,}262{,}452{,}970{,}848{,}524.15$. Because $f_{\mathrm{tet}}$ is convex on $[3, 4]$ and $f_{\mathrm{tet}}(\pi) - f_{\mathrm{tet}}(t_{N_0}) = \{{}^4\pi\} < 1$, the mean value theorem gives $0 < \pi - t_{N_0} < 1 / f_{\mathrm{tet}}'(t_{N_0}) \approx 10^{-666{,}262{,}452{,}970{,}848{,}524}$, and similarly $|2^{f(\pi)} - N_0 \cdot 2^{-n}| < 2^{-n}$. Consequently:*

1. **Base-$b$ digits of $\pi$.** If $\pi$ and $t_{N_0}$ differ at base-$b$ position $k$, then some $m/b^k \in (t_{N_0}, \pi]$, giving $0 < \pi - m/b^k < \pi - t_{N_0}$. Any irrationality measure bound $|\pi - p/q| > c q^{-\mu}$ ($q \ge q_0$) forces $b^{\mu k} \gg 10^{6.6626 \times 10^{17}}$, i.e., $k \gtrsim 6.6626 \times 10^{17} / (\mu \log_{10} b)$. With Mahler's $\mu = 42$ this guarantees $> 1.58 \times 10^{16}$ shared decimal digits; with Zeilberger–Zudilin's $\mu = 7.103205334137$, $> 9.37 \times 10^{16}$ shared decimal digits (and $\approx 6.6626 \times 10^{17}$ generically, absent a zero-run of length $10^{17}$). Note that even $\mu(\pi) = 2$ leaves $> 3.33 \times 10^{17}$ guaranteed shared decimal digits.
2. **RCF of $\pi$.** For any irrational $x = [a_0; a_1, \dots, a_k, \alpha_{k+1}]$, the cylinder $I(a_0, \dots, a_k)$ of reals beginning with partial quotients $a_0, \dots, a_k$ has endpoints $p_k / q_k$ and $(p_k + p_{k-1})/(q_k + q_{k-1})$, both rationals with denominator at most $2 q_k$. Hence any bound $|\pi - p/q| > c q^{-\mu}$ guarantees that $\pi$ and $t_{N_0}$ share all partial quotients $a_0, \dots, a_k$ for every convergent with $2 q_k \lesssim 10^{6.6626 \times 10^{17}/\mu}$ (with $\mu \le 7.1032$, $q_k \lesssim 10^{9.37 \times 10^{16}}$; under Lévy growth $\log q_k \sim \frac{\pi^2}{12\ln 2} k \approx 1.18657 k$ up to $q_k \sim 10^{3.33 \times 10^{17}}$, approximately $6.46 \times 10^{17}$ shared partial quotients).
3. **RCF of $2^f$.** For any irrational $x = [a_0; a_1, \dots, a_k, \alpha_{k+1}]$, we have $|x - p_k/q_k| = \frac{1}{q_k(\alpha_{k+1} q_k + q_{k-1})} > \frac{1}{q_k(q_{k+1} + q_k)}$, and $|x - \frac{p_k+p_{k-1}}{q_k+q_{k-1}}| = \frac{\alpha_{k+1} - 1}{(q_k+q_{k-1})(\alpha_{k+1} q_k + q_{k-1})}$. If $a_{k+1} \ge 2$ this exceeds $\frac{1}{2 q_k (q_{k+1}+q_k)} > \frac{1}{4 q_{k+1}^2}$; if $a_{k+1} = 1$, substituting $\alpha_{k+1} - 1 = 1/\alpha_{k+2}$ gives $\frac{1}{(q_k+q_{k-1})(\alpha_{k+2} q_{k+1} + q_k)} > \frac{1}{(q_k+q_{k-1})(q_{k+2}+q_{k+1})} > \frac{1}{4 q_{k+2}^2}$. Therefore, for every $k$ with $q_{k+2} \le 2^{n/2 - 1} \approx 2^{1.1066 \times 10^{18}} \approx 10^{3.331 \times 10^{17}}$, $N_0 \cdot 2^{-n}$ lies strictly inside $I(a_0, \dots, a_k)$ and shares $a_0, \dots, a_k$ with $2^{f(\pi)}$ (under Lévy growth, $\approx 6.46 \times 10^{17}$ partial quotients).
4. **Base-$\pi$ ($\beta$-)expansion.** The expansions $d_\pi(1)$ and $d_{t_{N_0}}(1)$ can diverge at position $k$ only if a Parry polynomial $P(X) = X^k - \sum_{j=1}^k c_j X^{k-j}$ ($c_j \in \{0,1,2,3\}$) has a root $\alpha \in [t_{N_0}, \pi]$, giving $|P(\pi)| \le k \cdot 4^k |\pi - t_{N_0}|$; transcendence measures for $\pi$ (Fel'dman 1951, Mahler 1953, Waldschmidt 1978: $\log|P(\pi)| \ge -C k^2 \log k$ at fixed height $H \le 3$) rule out small $k$, and generically $d_\pi(1)$ and $d_{t_{N_0}}(1)$ agree for $\approx \log_\pi(f_{\mathrm{tet}}'(\pi)) \approx 1.340 \times 10^{18}$ digits. Likewise, the base-$\pi$ expansion of $\pi^\theta$ agrees with the base-$t_{N_0}$ expansion of $t_{N_0}^{\theta(t_{N_0})}$ up to position $M \approx 1.340 \times 10^{18}$.
5. **Engel, Sylvester, Pierce, factorial Cantor, and Lüroth expansions of $2^f$.** Each greedy expansion of $2^{f(\pi)}$ agrees identically with that of $N_0 \cdot 2^{-n}$ until the cumulative denominator product reaches $2^n$: generically $k \approx \sqrt{2 n \ln 2} \approx 1.75 \times 10^9$ terms for Engel/Pierce, $k \approx \log_2 n \approx 61$ terms for Sylvester (with the 61st denominator itself carrying $\approx 2.2 \times 10^{18}$ bits), and $k \approx 4.12 \times 10^{16}$ terms for factorial Cantor ($k! \approx 2^n$).

Any argument depending only on a finite expansion prefix below these scales holds identically at $t_{N_0}$, failing admissibility tests A2 and A5 and collapsing into stop-list item 14.

### 3.3 Obstruction 3: Controls ($b = 2, 3$, Super-Roots $t_N$, ${}^3\pi$, ${}^4 e$) and Stop-List 13

All numerical controls below were computed directly in `mpmath` (120 to 200 decimal digits of working precision):

| Control | Role | Exact F5 and Expansion Behaviour | What It Refutes |
|---|---|---|---|
| $b = 2$ | A5 (negative) | ${}^4 2 = 65536$, $n = 16$, $f = 0$, $2^f = 1.0_2$ (terminates at bit $0$). | Any claim that ${}^4 b$ never terminates in F5. |
| $b = 3$ | A5 (negative) | ${}^3 3 = 7{,}625{,}597{,}484{,}987$, $n = 12{,}086{,}286{,}059{,}297$, $f(3) = 0.954751076460\ldots$ (transcendental by Gelfond–Schneider), $2^{f(3)} = (1.11110000001100001101\ldots)_2$; terminates cleanly with final bit `1` at position $n$. | Any claim that transcendence of $f$ or generic-looking leading bits of $2^f$ prevent termination at bit $n$. |
| $t_2, t_3, t_{10}$ | A5 (negative) | $t_3 \approx 1.5636279033$: $\theta(t_3) = \{{}^3 t_3\} \approx 0.457698 \ne 0$, $f(t_3) = \log_2(3/2)$ transcendental, $2^{f(t_3)} = (1.1)_2$; $t_{10} \approx 1.7343124870$: $f(t_{10}) = \log_2(5/4)$ transcendental, $2^{f(t_{10})} = (1.01)_2$. | Any claim that $\theta \ne 0$ or transcendental $f$ obstructs integrality. |
| Height-3 decoy $s_{M_0}$ vs ${}^3\pi$ | A5/A6 testbed | $M_0 = \lfloor {}^3\pi \rfloor = 1{,}340{,}164{,}183{,}006{,}357{,}435$, $\pi - s_{M_0} \approx 2.1948 \times 10^{-21}$, $n_3 = 60$. $2^{f_3(\pi)}$ and $M_0 \cdot 2^{-60}$ match bit-for-bit on fractional bits $1\text{--}60$ (first divergence at bit $62$). $\operatorname{RCF}(\pi)$ and $\operatorname{RCF}(s_{M_0})$ share 19 leading terms; $\operatorname{RCF}(2^{f_3})$ shares 17 terms (matching Proposition 2(3): $q_{k+2} \le 2^{29}$ holds through $k=13$); Engel shares 9 terms; Sylvester shares 5 terms; $d_\beta(1)$ shares 40 digits (vs predicted $20.66/\log_{10}\pi \approx 41.6$). | Directly confirms Propositions 1 and 2 across all five expansion families on a computable height-3 pair. |
| ${}^4 e$ | A6 (positive) | $e$ has Hurwitz RCF $[2; 1, 2, 1, 1, 4, \dots]$, Engel $[2; 2, 3, 4, 5, \dots]$, factorial $c_k = 1$, $\mu(e) = 2$, $\log e = 1$. Yet $\operatorname{RCF}(e^e) = [15; 6, 2, 13, 1, 3, \dots]$ and $\operatorname{Engel}(e^e) = [15; 7, 13, 27, 45, \dots]$ lose all visible structure at height 2. Only brute-force evaluation past $n = 5{,}502{,}841$ (first nonzero fractional bit at $n + 3 = 5{,}502{,}844$, from $\{{}^4 e\} = 0.22120299\ldots$) proves ${}^4 e \notin \mathbb{Z}$. | Any expansion property of the base that cannot even settle $e^e \notin \mathbb{Q}$ or ${}^4 e \notin \mathbb{Z}$ fails on a constant with explicit continued-fraction and Engel structure. |

Finally, attempting to use RCF convergents $a_k/b_k$ of ${}^3\pi$ inside ${}^3\pi \log\pi = \log N$ to turn a lower bound on $|a_k \log\pi - b_k \log N|$ into a contradiction reproduces stop-list item 13 verbatim: first, $\log\pi$ lies outside Baker's theory of linear forms in logarithms of algebraic numbers; second, even for rational bases where Baker's theorem applies (`RationalTowerDiophantineGap.lean`), any valid lower bound on the linear form translates into an upper cap on $b_{k+1}$ that cannot be broken using convergents of ${}^3\pi$ below brute-force precision, because the exact decoy $\theta_0 = \log N_0 / \log \pi$ shares every convergent with ${}^3\pi$ up to denominator $\sim 2^{n/2}$.

---

## 4. Re-Entry Triggers

Lens L6 should remain closed unless one of the following currently non-existent tools is established:

1. **Forward analytic-to-expansion theorem for exponentials:** an unconditional theorem deducing an infinite-tail expansion property (such as non-termination, irrationality, or unbounded RCF/Engel length) of $\exp(y)$ from an exact expansion or analytic characterization of $y$, tested first on the positive controls $e^e \notin \mathbb{Q}$ and ${}^4 e \notin \mathbb{Z}$ without computing $5.5 \times 10^6$ bits.
2. **Sub-linear remote bit extraction for towers:** a mechanism to evaluate a bit of $2^{f(\pi)}$ strictly past position $n$ without carrying $n$ bits of $\pi$ (which is the computational question of Lens L1 / form F8 rather than a structural expansion property).

---

## 5. Primary References Checked (2026-11-30)

1. B. Adamczewski and Y. Bugeaud (2005), "On the complexity of algebraic numbers, II. Continued fractions", *Acta Math.* 195, 1–20.
2. B. Adamczewski, Y. Bugeaud, and J. L. Davison (2006), "Continued fractions and transcendental numbers", *Ann. Inst. Fourier* 56, 2093–2113.
3. B. Adamczewski and Y. Bugeaud (2007), "On the complexity of algebraic numbers, I. Expansions in integer bases", *Ann. of Math.* (2) 165(2), 547–565.
4. B. Adamczewski and Y. Bugeaud (2007), "Dynamics for $\beta$-shifts and Diophantine approximation", *Ergodic Theory Dynam. Systems* 27, 1695–1711.
5. B. Adamczewski and C. Faverjon (2017), "Méthode de Mahler: relations linéaires, transcendance et applications aux nombres automatiques", *Proc. London Math. Soc.* (3) 115(1), 55–90.
6. C. Badea (1987), "The irrationality of certain infinite series", *Glasgow Math. J.* 29(2), 221–228.
7. D. H. Bailey and R. E. Crandall (2001), "On the random character of fundamental constant expansions", *Experiment. Math.* 10(2), 175–190.
8. D. H. Bailey, J. M. Borwein, R. E. Crandall, and C. Pomerance (2004), "On the binary expansions of algebraic numbers", *J. Théor. Nombres Bordeaux* 16(3), 487–518.
9. Y. Bugeaud (2007), "On the $b$-ary expansion of an algebraic number", *Rend. Sem. Mat. Univ. Padova* 118, 217–233; and Y. Bugeaud (2012), *Distribution Modulo One and Diophantine Approximation*, Cambridge Tracts in Math. 193, Cambridge Univ. Press.
10. C. S. Davis (1978), "Rational approximations to $e$", *J. Austral. Math. Soc. Ser. A* 25(4), 497–502.
11. S. Ferenczi and C. Mauduit (1997), "Transcendence of numbers with a low complexity expansion", *J. Number Theory* 67(2), 146–161.
12. M. Hata (1993), "Rational approximations to $\pi$ and some other numbers", *Acta Arith.* 63(4), 335–349.
13. K. Mahler (1953), "On the approximation of $\pi$", *Nederl. Akad. Wetensch. Proc. Ser. A* 56 = *Indag. Math.* 15, 30–42.
14. A. Oppenheim (1972), "The representation of real numbers by infinite series of rationals", *Acta Arith.* 21, 391–398.
15. W. Parry (1960), "On the $\beta$-expansions of real numbers", *Acta Math. Acad. Sci. Hungar.* 11, 401–416.
16. D. Ridout (1957), "Rational approximations to algebraic numbers", *Mathematika* 4(2), 125–131.
17. M. Waldschmidt (1978), "Transcendence measures for exponentials and logarithms", *J. Austral. Math. Soc. Ser. A* 25(4), 445–465.
18. D. Zeilberger and W. Zudilin (2020), "The irrationality measure of $\pi$ is at most $7.103205334137\dots$", *Moscow J. Combin. Number Theory* 9(4), 407–419.
