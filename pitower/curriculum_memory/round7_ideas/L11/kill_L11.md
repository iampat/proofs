# Kill of Lens L11: Inside the Transcendence Toolbox

Fallback model: Gemini 4 Neon (xhigh), replacing Claude Fable 5.2 after provider quota error.

- **Round / Phase:** Round 7, Phase A (Generation A), Lens L11 (`Inside the toolbox, with a named new ingredient`).
- **Outcome:** `KILL`.
- **Target:** ${}^4\pi \notin \mathbb{Z}$ (crux: exclude ${}^3\pi \cdot \log\pi = \log N$ in $\mathbb{C}$, passing tests A1 to A6 of `ROUND7_CRUX_BRIEF.md`).
- **Files in this directory:** `kill_L11.md` (this analysis), `l11_checks.py` (standalone reproducible symbolic and numerical verification script, runtime under 1 s).
- **Evidence class:** `certified computation` (exact integer / SymPy / high-precision `mpmath` arithmetic) for all finite tables, Smith Normal Form invariant factors, LLL vectors, denominator checks, and control evaluations; `LLM-audited (unrefereed)` for asymptotic arguments and literature comparisons.

---

## 1. Verdict and summary

Lens L11 is closed. The unaudited architecture left open in `WAVE3_HANKEL_AND_ITERATED_EXP_AUDIT.md` Section 4.7 — constructing an auxiliary polynomial in the tower functions vanishing to high order at their arithmetic point $s = 0$ ($x = 1$) and evaluating at $s = \log\pi$, by analogy with Nesterenko's 1996 proof at $q = 0 \to e^{-2\pi}$ — is blocked by independent arithmetic, growth, non-vanishing, and conformal-invariance obstructions. Every other tested modification inside the classical and modern transcendence toolbox (Borel and inverse-Borel Laplace transforms, weighted norms and holonomy / $E$-function / $G$-function criteria, multi-point interpolation at $2\pi i\mathbb{Z}$, mixed two-variable charts decoupling $e^{ix}$ from the towers, differential Galois / Ax–Schanuel-coupled interpolation, non-commutative linear algebraic groups and semi-abelian varieties, and Hermite–Laurent interpolation determinants with derivatives) fails by explicit parameter counts or fails admissibility tests A1 to A6.

Every quantitative model in this note is calibrated against positive benchmarks (Nesterenko's theorem for $(q, P, Q, R)$ and Hermite–Lindemann for $(s, e^s)$) and tested on all Phase 0 negative controls (base $2$, base $3$, super-roots $t_N$) and positive controls (${}^3\pi$ and ${}^4 e$).

---

## 2. Audit of the open item: auxiliary polynomials from $s = 0$ to $s = \log\pi$

### 2.1 Setup and notation

In the logarithmic chart $s = \log x$ ($x = e^s$), define the entire tower functions
$$y_0(s) = s,\qquad y_1(s) = e^s,\qquad y_k(s) = {}^k(e^s) = \exp\big(s\, y_{k-1}(s)\big) \quad (k \ge 2),$$
and $T_k(s) = s\, y_k(s) = \sum_{m \ge 1} t_{k,m} \frac{s^m}{m!}$, where $t_{k,m}$ counts labelled rooted trees on $m$ nodes of height at most $k$. Then $y_k(s) = \sum_{m \ge 0} f_{k,m} \frac{s^m}{m!}$ with integer forest numbers $f_{k,m} = t_{k,m+1}/(m+1) = F_{k-1}(m) \in \mathbb{Z}_{>0}$ (`phase0_controls_benchmark.md` §5). All derivatives of $y_0, y_1, y_2, y_3, y_4$ at $s = 0$ are integers. Under the negation ${}^4\pi = N \in \mathbb{Z}$ (form F6), the values at $s_0 = \log\pi$ of $(y_0, y_1, y_2, y_3, y_4, e^{i e^s})$ are $(\log\pi, \pi, \pi^\pi, {}^3\pi, N, -1)$, which lie in $\mathbb{Q}(i, \pi, \log\pi, \pi^\pi, {}^3\pi)$ of transcendence degree $d \le 4$.

To mimic Nesterenko (1996), one seeks a nonzero polynomial $P \in \mathbb{Z}[Y_0, \dots, Y_{n-1}]$ of degree $D$ (or multidegree $(D_0, \dots, D_{n-1})$) such that $F(s) = P(y_0(s), \dots, y_{n-1}(s))$ vanishes to order at least $M$ at $s = 0$, and then applies Philippon's criterion (1986) at $s_0 = \log\pi$. Four independent walls block this architecture.

---

### 2.2 Wall A: Arithmetic-point mismatch and decoy collapse (tests A2 and A5)

**Proposition A.1 (No shared analytic arithmetic point).** *There is no $x_0 \in \mathbb{C}$ at which $e^{i x}$ and the tower functions $x, \log x, x^x, {}^3 x, {}^4 x$ are all analytic and take algebraic values.*

*Proof.* Analyticity of $\log x$ requires $x_0 \ne 0$. If $x_0 \in \overline{\mathbb{Q}} \setminus \{0\}$, then $e^{i x_0}$ is transcendental by Lindemann–Weierstrass. If $x_0 \notin \overline{\mathbb{Q}}$, then $x$ itself is already transcendental at $x_0$. $\square$

**Proposition A.2 (Complete decoupling of $e^{i e^s}$ at $s = 0$).** *Write $P(Y_0, \dots, Y_4, Y_5) = \sum_{j=0}^{D_5} P_j(Y_0, \dots, Y_4) Y_5^j \in \mathbb{Z}[Y_0, \dots, Y_5]$ and $F(s) = P(y_0(s), \dots, y_4(s), e^{i e^s})$. For every $m \ge 0$,*
$$\left.\frac{d^m}{ds^m}\right|_{s=0}\big(e^{i j e^s}\big) = e^{i j}\, B_m(i j), \qquad B_m(X) = \sum_{r=0}^m S(m, r) X^r \in \mathbb{Z}[X].$$
*Because $e^i$ is transcendental (Lindemann–Weierstrass), the numbers $1, e^i, \dots, e^{D_5 i}$ are $\mathbb{Q}(i)$-linearly independent. Consequently, $F^{(m)}(0) = 0$ holds if and only if for every $j \in \{0, \dots, D_5\}$ separately,*
$$\left.\frac{d^m}{ds^m}\right|_{s=0}\Big(P_j(y_0, \dots, y_4)\, e^{i j (e^s - 1)}\Big) = 0.$$
*Thus vanishing at $s = 0$ imposes $(D_5 + 1) M$ independent linear constraints instead of $M$ and decouples the coefficients of distinct powers of $e^{i e^s}$ completely.*

Verified symbolically for $m \le 6$ in `l11_checks.py` (§2): $B_m(i) = 1, i, -1+i, -3, -6-5i, -5-23i, 33-74i$. Replacing $e^{i e^s}$ by the normalized function $g(s) = e^{i(e^s - 1)}$ makes all $s = 0$ derivatives Gaussian integers ($g^{(m)}(0) = B_m(i) \in \mathbb{Z}[i]$), but shifts the evaluation value to $g(\log\pi) = -e^{-i}$, which is transcendental (and for every $\alpha \in \mathbb{Q} \setminus \{0\}$, $e^{i\alpha(\pi - 1)} = e^{i\alpha\pi} e^{-i\alpha}$ is transcendental by Lindemann–Weierstrass), raising the transcendence degree of the evaluation field by $1$ unless an unrelated relation holds.

**Consequence without $e^{i e^s}$.** Any construction built solely from $(y_0, y_1, y_2, y_3, y_4)$ at $s = 0$ is blind to $e^{i\pi} = -1$. At the A5 negative controls $s_0 = \log 2 \approx 0.6931 < \log\pi$ and $s_0 = \log 3 \approx 1.0986 < \log\pi$, the evaluation tuple $(s_0, e^{s_0}, y_2(s_0), y_3(s_0), y_4(s_0))$ equals $(\log 2, 2, 4, 16, 65536)$ and $(\log 3, 3, 27, 3^{27}, {}^4 3)$, each of transcendence degree $1$ at a radius strictly closer to $s = 0$ than $\log\pi \approx 1.1447$. At every real fourth super-root $t_N$ (including $t_2, t_3, t_{10}$ with $\log t_N < \log\pi$, and the super-root nearest $\pi$), $y_4(\log t_N) = N \in \mathbb{Z}$ gives transcendence degree at most $4$. Therefore no uniform transcendence-degree lower bound above $1$ can hold on $(y_0, \dots, y_4)$ from $s = 0$, and no non-integrality conclusion on $y_4$ can pass A2 or A5.

---

### 2.3 Wall B: Factorial denominators, Siegel height, and the Philippon Master Inequality

Even if a hypothetical sixth function $Y_5$ with integer derivatives at $s = 0$ and $Y_5(\log\pi) = -1$ existed, and even if non-vanishing $F(\log\pi) \ne 0$ were granted for free, the quantitative count fails by a power of $D$.

#### Step 1: Coefficient growth and exact Hermite–Padé / Bombieri–Vaaler heights

For $T_k(s) = \sum_{m \ge 1} t_{k,m} s^m / m!$ ($k \ge 2$), all coefficients are positive, so Cauchy's saddle-point bound gives $t_{k,m}/m! \approx \inf_{r>0} T_k(r)/r^m$. Solving $r T_{k-1}'(r) \approx m$ yields $r \approx \log^{(k-1)} m$ (iterated natural logarithm: $\log m$ for $k=2$, $\log\log m$ for $k=3$, $\log\log\log m$ for $k=4$), hence
$$\log\left(\frac{t_{k,m}}{m!}\right) = -m \log^{(k)} m + o\big(m \log^{(k)} m\big), \qquad \log f_{k,m} = m \log m - m \log^{(k)} m - m + o(m).$$
Clearing the $1/m!$ denominator in the $m$-th vanishing equation $F^{(m)}(0) = 0$ produces an $M \times U$ integer matrix $A$ whose row norms satisfy $\log B_m = m \log m - m \log^{(k)}(m/D) + O(m + D) \sim m \log m$.

To test whether arithmetic cancellation in maximal minors (Bombieri–Vaaler's Smith Normal Form gcd $g$) could lower the height below the row-norm bound $\frac{1}{U-M}\sum_{m<M}\log B_m \sim \frac{M^2 \log M}{2(U-M)}$ — as happens for $(s, e^s)$ via confluent Vandermonde structure — `l11_checks.py` (§3–§4) computes exact primitive Hermite–Padé polynomials ($M = U - 1$) and exact SNF decompositions.

| System ($M = U - 1$) | $D$ | $U$ | $M$ | $\log H(P)$ | $\sum_{m<M}\log(m!)$ | $\frac{\log H}{M\log M}$ | $\frac{\log H}{\sum\log(m!)}$ | $\log\lvert F^{(M)}(0)/M!\rvert$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $(s, e^s)$ (O4 benchmark) | 2 | 9 | 8 | 3.871 | 25.555 | 0.2327 | 0.1515 | $-7.832$ |
| $(s, e^s)$ | 3 | 16 | 15 | 10.735 | 149.299 | 0.2643 | 0.0719 | $-16.743$ |
| $(s, e^s)$ | 4 | 25 | 24 | 20.612 | 504.904 | 0.2702 | 0.0408 | $-30.341$ |
| $(s, e^s)$ | 5 | 36 | 35 | 35.076 | 1290.602 | 0.2819 | 0.0272 | $-46.523$ |
| $(s, y_2)$ | 2 | 9 | 8 | 15.051 | 25.555 | 0.9048 | 0.5890 | $+10.673$ |
| $(s, y_2)$ | 3 | 16 | 15 | 79.332 | 149.299 | 1.9530 | 0.5314 | $+69.043$ |
| $(s, y_2)$ | 4 | 25 | 24 | 280.088 | 504.904 | 3.6722 | 0.5547 | $+261.599$ |
| $(s, y_2)$ | 5 | 36 | 35 | 717.578 | 1290.602 | 5.7666 | 0.5560 | $+685.823$ |
| $(s, y_3)$ | 3 | 16 | 15 | 102.358 | 149.299 | 2.5198 | 0.6856 | $+95.727$ |
| $(s, y_3)$ | 4 | 25 | 24 | 347.416 | 504.904 | 4.5549 | 0.6881 | $+333.191$ |
| $(s, y_4)$ | 3 | 16 | 15 | 110.741 | 149.299 | 2.7262 | 0.7417 | $+107.454$ |
| $(s, y_4)$ | 4 | 25 | 24 | 370.325 | 504.904 | 4.8552 | 0.7335 | $+361.120$ |

The contrast is exact: for $(s, e^s)$, confluent Vandermonde cancellation forces $\log H / \sum \log(m!) \to 0$ and produces exponential smallness $\log |a_M| < 0$. For $(s, y_2)$, $(s, y_3)$, and $(s, y_4)$, there is no confluent Vandermonde cancellation: $\log H / \sum \log(m!)$ remains bounded away from $0$ (rising with tower height toward $1$ as $m \log^{(k)} m / (m \log m)$ shrinks) and the leading Taylor coefficient $|a_M| = |F^{(M)}(0)/M!|$ explodes exponentially.

In the divided-power Hurwitz ring $\mathbb{Z}_{\text{Hur}}[[s]]$, shifting to the unimodular basis $(s, e^s-1, y_2-1, y_3-1, y_4-1)$ makes column $\mathbf{j}$ divisible by $\prod j_i!$, yielding an SNF gcd $g$ of size $\log g = O(M^{1 + 1/n} \log M) = o(M^2 \log M)$. On the 5-tower system at $D = 1, U = 32, M = 16$ (`l11_checks.py` §4), the exact SNF invariant factors are `[1, 1, 1, 1, 2, 2, 2, 4, 24, 24, 24, 24, 24, 48, 720, 5040]`, giving $\sum_{m<16}\log(m!) = 177.198$, $\frac{1}{2}\log\det(AA^T) = 166.130$, $\log g = 38.332$, Bombieri–Vaaler bound $(166.130 - 38.332)/16 = 7.987$, and true LLL shortest vector $\log H = 7.454$ ($H = 1726$). Thus Bombieri–Vaaler confirms the asymptotic scaling
$$h = \log H(P) \asymp \frac{M^2 \log M}{2(U - M)} \ge \frac{M^2 \log M}{2 U}.$$

#### Step 2: Why Nesterenko works and why $1/m!$ breaks the exponent

In Nesterenko (1996) for $(q, P(q), Q(q), R(q))$ ($n = 4, d = 2$), Taylor coefficients are integers without $1/m!$ denominators and $|P|, |Q|, |R| \ll (1 - |q|)^{-6}$, so $\log B_m = O(D \log M)$ (independent of $m$ up to $\log m$). Summing over $m < M$ yields $\sum \log B_m = O(M D \log M)$, so taking $M = \frac{1}{2}U \asymp D^n$ keeps $h = O(D \log D)$ independent of $M$, while Schwarz smallness is $S = M \log(1/|q_0|) \asymp D^n$. Comparing $S$ against Philippon's threshold $D^d(h + D) \asymp D^{d+1}\log D$ yields the winning condition $n \ge d + 2$ ($n = 4, d = 2$ wins by $D/\log D$, whereas $d = 3$ loses by $1/\log D$; `l11_checks.py` §8).

For the tower functions with $1/m!$ denominators and height $k \in \{2, 3, 4\}$, Schwarz's lemma on $|s| \le R$ gives
$$\log |F(s_0)| \le \log(U H) + D \log M_k(R) - M \log\left(\frac{R}{|s_0|}\right).$$
Keeping $D \log M_k(R) = D\, T_{k-1}(R) \le \frac{1}{4} M \log(R/|s_0|)$ caps the radius at $R \le \log^{(k-1)}(M/D) + O(1)$, so the maximum achievable smallness is
$$S = -\log |F(s_0)| \le M \cdot \omega\left(\frac{M}{D}\right) - h, \qquad \omega(x) = \log\left(\frac{\log^{(k-1)} x}{|s_0|}\right) \sim \log^{(k)} x.$$
To beat Philippon's degree-height threshold $D^d(h + D)$ for ruling out $\operatorname{trdeg} \le d$ with equal degrees $D$ ($U \asymp D^n$), one must satisfy both
$$M \omega \gg D^{d+1} \qquad\text{and}\qquad M \omega \gg D^d \cdot \frac{M^2 \log M}{2 D^n}.$$
Optimizing $M$ by balancing $h \asymp D$ chooses $M \asymp D^{(n+1)/2}/\sqrt{\log D}$, yielding the **Master Inequality**
$$D^{2d + 1} \log M \;\ll\; D^n \cdot \omega^2, \qquad\text{i.e.,}\qquad \max_{D \le M \le U/2} \frac{S}{D^d(h + D)} \;\asymp\; D^{-\frac{2d + 1 - n}{2}}\, \frac{\log^{(k)} D}{\sqrt{\log D}}.$$
Winning requires $n \ge 2 d + 2$ (for $d = 4$, at least $10$ algebraically independent functions).

#### Step 3: Quantitative optimization table across target, hypothetical, and control regimes (`l11_checks.py` §5, §8)

| Regime | $(n, d, k)$ | $s_0$ | Asymp. exp. | $D = 10^8$: $\log_{10}(S/\text{Phil})$ | $D = 10^{16}$: $\log_{10}(S/\text{Phil})$ | $D = 10^{100}$: $\log_{10}(S/\text{Phil})$ | $D = 10^{1000}$: $R,\; \log_{10}(S/\text{Phil})$ |
|---|---|---|---:|---:|---:|---:|---|
| **5 towers at $\log\pi$ (target)** | $(5, 4, 4)$ | $1.1447$ | $-2.0$ | $-22.68$ | $-34.19$ | $-202.07$ | $R=1.603,\; -2003.86$ |
| **6 funcs (hyp. arith. $Y_5$) at $\log\pi$** | $(6, 4, 4)$ | $1.1447$ | $-1.5$ | $-14.94$ | $-26.05$ | $-152.05$ | $R=1.619,\; -1503.91$ |
| **Height-2 ($\pi^\pi$) with hyp. $Y_5$** | $(4, 2, 2)$ | $1.1447$ | $-0.5$ | $-4.21$ | $-8.29$ | $-50.80$ | $R=3445,\; -502.40$ |
| **4 towers at $\log\pi$ (${}^3\pi$, A6)** | $(4, 3, 3)$ | $1.1447$ | $-1.5$ | $-12.82$ | $-24.90$ | $-151.43$ | $R=6.305,\; -1503.08$ |
| **5 towers at $s_0 = 1$ (${}^4 e$, A6)** | $(5, 3, 4)$ | $1.0000$ | $-1.0$ | $-9.66$ | $-17.66$ | $-101.85$ | $R=1.603,\; -1003.71$ |
| **O4: Nesterenko $(q, P, Q, R)$ (no $1/m!$)** | $(4, 2, -)$ | $e^{-2\pi}$ | $+1.0$ | $+4.77$ | $+12.47$ | — | wins for $d=2$; loses for $d=3$ ($-3.53$ at $10^{16}$) |
| **O4: Hermite–Lindemann $(s, e^s)$** | $(2, 0, 1)$ | $1.0000$ | $+0.5$ | $+4.33$ | $+8.50$ | $+50.90$ | wins ($+50.90$ at $D = 10^{100}$) |
| **A5 control: $(s, e^s, y_2, y_3)$ at $\log 2$** | $(4, 1, 3)$ | $0.6931$ | $+0.5$ | $+3.41$ | $+7.29$ | $+48.71$ | $R=6.305,\; +497.04$ (killed by Wall C) |

For the 5-tower target at $D \le 10^4$, $R \le \log\pi$ for every $M < U/2$ because $T_3(\log\pi) = {}^3\pi \log\pi \approx 1.534 \times 10^{18}$ requires $M/D > 1.534 \times 10^{18}$ merely to reach $R > \log\pi$; there is zero Schwarz smallness below $D \approx 10^5$.

#### Step 4: Arbitrary anisotropic multidegrees

Suppose $n$ functions split into $d$ transcendental coordinates at $s_0$ with degrees $D_1, \dots, D_d$ (product $\Pi_{\text{tr}} = \prod D_i$, maximum $D_{\max}$) and $a = n - d$ algebraic coordinates with degrees $E_1, \dots, E_a$ (product $\Pi_{\text{alg}} = \prod E_j$, maximum $E_{\max}$). Substituting the $a$ algebraic values produces a $d$-variable polynomial $Q$ of height $h_Q \le h + c E_{\max}$. Multiprojective Philippon's criterion on $(\mathbb{P}^1)^d$ has threshold $\Pi_{\text{tr}}(h + E_{\max} + D_{\max})$, while $U = \Pi_{\text{tr}}\Pi_{\text{alg}}$ gives $h \ge \frac{M^2 \log M}{2 \Pi_{\text{tr}}\Pi_{\text{alg}}}$, so $\Pi_{\text{tr}} h \ge \frac{M^2 \log M}{2 \Pi_{\text{alg}}}$. Requiring $M \omega$ to exceed both $\Pi_{\text{tr}}(E_{\max} + D_{\max})$ and $\Pi_{\text{tr}} h$ gives
$$\Pi_{\text{tr}}(E_{\max} + D_{\max})\log M \;\ll\; \Pi_{\text{alg}}\, \omega^2.$$
For the 5 tower functions under ${}^4\pi = N$, only $Y_4 = N$ is algebraic ($a = 1$), so $\Pi_{\text{alg}} = E_1 = E_{\max}$ cancels identically, leaving $\Pi_{\text{tr}}\log M \ll (\log^{(4)} M)^2$, which fails for every choice of multidegrees. Anisotropic degrees can only make $\Pi_{\text{alg}} / E_{\max}$ grow when $a \ge 2$ — which for $\log\pi$ requires including $Y_5 = e^{i e^s}$ (blocked by Wall A) and is independently blocked by Wall C.

---

### 2.4 Wall C: Forced vanishing at $s_0$ and the differentiation / Jensen wall

The last row of the table above — $(s, e^s, y_2, y_3)$ at the negative control $s_0 = \log 2$ ($a = 3$, $d = 1$) — satisfies $S / \text{Phil} \to \infty$ at $k = 0$, as does the finite-order calibration $(s, e^s, e^{s^2}, e^{s^3})$ at $s_0 = 1$ with $M = D^{2.5}$ (`l11_checks.py` §6: $-\log|F(1)| / (3 D h + 9 D^2) = 3.01$ at $D = 1000$ and $10.93$ at $D = 10000$). Neither contradicts $\operatorname{trdeg}(\log 2, 2, 4, 16) = 1$ or $\operatorname{trdeg}(1, e, e, e) = 1$: by Mahler's transcendence measure for $e$ and Gel'fond's criterion for $\log 2$, every short Siegel vector in $\Lambda_D$ is **forced to vanish identically at $s_0$** ($F(s_0) = 0$). Geometrically, Taylor's remainder theorem forces any integer-valued functional within $e^{-S}$ of the Siegel rows to kill every lattice vector of height below $e^S$, while Minkowski's second theorem easily accommodates $O(D)$ large successive minima outside $\{F(s_0) = 0\}$ inside $\log\det(\Lambda_D) \sim \frac{1}{2}M^2\log M$.

To escape $F(s_0) = 0$, one must differentiate $k = \operatorname{ord}_{s=s_0} F(s)$ times to reach $F^{(k)}(s_0) \ne 0$ (as Nesterenko does via $\theta = q\frac{d}{dq}$). Two bounds collide:

1. **Cauchy differentiation cost (upper cap on $k$ to keep smallness).** Writing $F(s) = s^{M_0} G(s)$ ($M_0 = \operatorname{ord}_{s=0} F \ge M$) and applying Cauchy's formula on $|s - s_0| = \delta < R - |s_0|$, the factor $k! \delta^{-k}(|s_0| + \delta)^{M_0}$ is minimized at $\delta = \frac{k|s_0|}{M_0 - k}$, yielding
   $$\log\left(\frac{k!}{\delta^k}\left(\frac{|s_0|+\delta}{R}\right)^{M_0}\right) = \log\left(\frac{k!}{k^k}\frac{M_0^{M_0}}{(M_0-k)^{M_0-k}}\right) + (M_0 - k)\log|s_0| - M_0\log R \;\ge\; k\log M_0 - M_0\log R + (M_0 - k)\log|s_0| - k.$$
   Thus $+k \log M_0$ erases the entire Schwarz gain $M_0 \log(R/|s_0|)$ once
   $$k \;\ge\; k_{\max} := M_0\,\frac{\log(R/|s_0|)}{\log M_0} \sim M_0\,\frac{\log^{(4)}(M_0/D)}{\log M_0} = o(M_0).$$

2. **Jensen non-vanishing bound (destroyed by $1/M_0!$).** In Nesterenko (1996), $|F_{M_0}| \ge 1$ and polynomial boundary growth allow Jensen's formula for $F(q)/q^{M_0}$ on $|q| = 1 - D/M_0$ to force $k = O(D \log D) \ll M_0$. With $1/M_0!$ denominators, the first nonzero Taylor coefficient $a_{M_0} = F^{(M_0)}(0)/M_0!$ has only the lower bound $\log|a_{M_0}| \ge -\log(M_0!) \sim -M_0 \log M_0$. Applying Jensen's formula to $F(s)/s^{M_0}$ on $|s| \le R$ yields
   $$k \log\left(\frac{R}{|s_0|}\right) \;\le\; \log M_F(R) - M_0 \log R - \log|a_{M_0}| \;\sim\; M_0 \log M_0,$$
   hence only
   $$k \;\le\; k_J := M_0\,\frac{\log M_0}{\log(R/|s_0|)} \gg M_0.$$
   The gap between what Jensen proves and what Cauchy allows is $k_J / k_{\max} = \big(\log M_0 / \log(R/|s_0|)\big)^2$: numerically (`l11_checks.py` §8) $4.18 \times 10^8$ at $D = 10^8$, $3.51 \times 10^6$ at $D = 10^{16}$, $1.08 \times 10^7$ at $D = 10^{100}$, and $4.20 \times 10^8$ at $D = 10^{1000}$ (and $9.73 \times 10^4$ on the $\log 2$ control at $D = 10^{100}$). Gabrielov–Vorobjov's Pfaffian multiplicity bound gives only $k \le C D^n \gg M_0$, also far above $k_{\max}$.

---

### 2.5 Wall D: Conformal-chart invariance (Koebe 1/4 and Schwarz–Pick)

Could a holomorphic reparametrization $s = \varphi(t)$ (Abel, Schröder, Kneser, Lambert-$W$, or a domain extending into the left half-plane where $y_k(\sigma)$ stays bounded on $(-\infty, 0]$) enlarge the effective disk radius?

**Proposition D.1 (Conformal-radius cap).** *For $k \in \{2, 3, 4\}$ and $M_{\mathrm{val}} > y_k(s_0)$, let $\Omega_M^{(k)} = \{s \in \mathbb{C} : |y_k(s)| \le M_{\mathrm{val}}\}$ and let $s_*^{(k)} > 0$ be the unique positive root of $T_{k-1}(s_*^{(k)}) = \log M_{\mathrm{val}}$. Then $\Omega_M^{(k)} \subseteq \mathbb{C} \setminus [s_*^{(k)}, +\infty)$. Consequently:*
1. *(Single-point Stop-list #7 invariance.)* *Every holomorphic map $\varphi : \mathbb{D} \to \Omega_M^{(k)}$ with $\varphi(0) = s_0$ satisfies $|\varphi'(0)| \le r_{\mathrm{conf}}(\mathbb{C} \setminus [s_*^{(k)}, +\infty), s_0) = 4(s_*^{(k)} - s_0) \le 4\log^{(k-1)}(\log M_{\mathrm{val}}) + O(1)$.*
2. *(Two-point $0 \to s_0$ invariance.)* *Under the conformal equivalence $w = \sqrt{s_*^{(k)} - s}$ to the right half-plane, the pseudo-hyperbolic distance between $0$ and $s_0$ in $\mathbb{C} \setminus [s_*^{(k)}, +\infty)$ is*
   $$\rho\big(0, s_0\big) = \frac{\sqrt{s_*^{(k)}} - \sqrt{s_*^{(k)} - s_0}}{\sqrt{s_*^{(k)}} + \sqrt{s_*^{(k)} - s_0}} = \frac{s_0}{\big(\sqrt{s_*^{(k)}} + \sqrt{s_*^{(k)} - s_0}\big)^2} \;\ge\; \frac{s_0}{4 s_*^{(k)}}.$$
   *Hence any holomorphic chart improves the Schwarz gain by at most an additive constant $M \log 4$, leaving the leading term $M \log^{(k)}(M/D)$ invariant.*

*Proof.* On $[s_*^{(k)}, +\infty)$, $y_k$ is real, positive, and strictly increasing, so $|y_k(s)| \ge M_{\mathrm{val}}$ on the entire ray $[s_*^{(k)}, +\infty)$. Both bounds follow immediately from Schwarz–Pick monotonicity of hyperbolic metric and conformal radius on $\Omega_M^{(k)} \subseteq \mathbb{C} \setminus [s_*^{(k)}, +\infty)$. $\square$

Numerically (`l11_checks.py` §7): even for $\log M_{\mathrm{val}} = 10^{1000}$, $s_*^{(4)} = 1.550$ and the slit-plane conformal radius cap is $4 s_*^{(4)} = 6.200$ ($s_*^{(3)} = 5.957$, $4 s_*^{(3)} = 23.826$; $s_*^{(2)} = 2294.8$, $4 s_*^{(2)} = 9179.4$).

---

## 3. Audit of other named ingredients inside the transcendence toolbox

### 3.1 Borel and inverse-Borel Laplace transforms

1. **Ordinary Borel transform $\mathcal{B}(T_k)(w) = \sum_{m \ge 1} t_{k,m} w^m$.** Stripping $1/m!$ produces integer coefficients without factorial denominators, but since $t_{k,m} \sim m! / (\log^{(k-1)} m)^m$, the archimedean convergence radius is $0$. The formal Laplace transform $\int_0^\infty T_k(s) e^{-zs}\, ds$ diverges everywhere in $\mathbb{C}$. A one-sided Laplace transform $\int_{-\infty}^0 T_k(s) e^{zs}\, ds$ converges for $\operatorname{Re}(z) > 0$, but its series at $z = \infty$ is Gevrey-1 divergent and recovers $T_k(s)$ only for $s < 0$, disconnected from $s_0 = \log\pi > 0$. Over $\mathbb{C}_p$, $\mathcal{B}(T_k)$ converges on $|w|_p < 1$ and $T_k$ converges on $|s|_p < p^{-1/(p-1)}$, but there is no archimedean-compatible embedding of $\pi$ into $\mathbb{C}_p$ and $\exp_p(i\pi) = -1$ has no counterpart in $D(0, p^{-1/(p-1)})$ (fails A1 and A2).
2. **Order-reducing inverse-Borel transform $\Phi_k(u) = \sum_{m \ge 1} \frac{t_{k,m}}{(m!)^2} u^m$.** Dividing by $m!$ a second time produces an entire function of finite order $1$ and exponential type $0$ ($\log \Phi_k(u) \sim u / \log^{(k-1)} u = o(u)$), so the Laplace integral $T_k(s) = \int_0^\infty e^{-t} \Phi_k(st)\, dt$ converges absolutely for all $s \in \mathbb{C}$ (verified by quadrature for $T_2$ at $s = 0.25, 0.5, \log 2$ in `l11_checks.py` §7, relative errors $7.9 \times 10^{-10}$ to $3.9 \times 10^{-6}$). However:
   - Pointwise products of $\Phi_k$ map under Laplace to convolutions, not to products of $T_k$, so no polynomial ring identity transfers values at $\log\pi$ to pointwise values of $\Phi_k$.
   - Applying the transform to $F(s) = P(y_0, \dots, y_4)$ yields $\widetilde{F}(u) = \sum_{m \ge M} \frac{F^{(m)}(0)}{(m!)^2} u^m$, whose $u = 0$ vanishing system is identical to $F^{(m)}(0) = 0$.
   - Bounding $|F(s_0)| = |\int_0^\infty e^{-t}\widetilde{F}(s_0 t)\, dt|$ via Schwarz on $|u| \le R$ introduces $\int_0^\infty e^{-t} t^M\, dt = M!$, while $\log M_{\widetilde{F}}(R) \le \inf_{r>0}(\log M_F(r) + R/r) \approx R / \log^{(3)}(R/D)$. Minimizing $M \log M - M \log R + R/\log^{(3)}(R/D)$ sets $R \approx M \log^{(3)}(M/D)$ and yields
     $$M \log M - M \log\big(M \log^{(3)}(M/D)\big) + M = -M \log^{(4)}(M/D) + M,$$
     reproducing the exact same smallness bound as direct Schwarz on $F(s)$.

### 3.2 $E$-functions, $G$-functions, weighted norms, and holonomy bounds (CDT25 / Bost–Charles)

- **Not $E$-functions:** $E$-functions require linear ODEs over $\overline{\mathbb{Q}}(s)$ (violated by Stop-list #6) and sub-factorial coefficient growth $O(m^{\varepsilon m})$; here $f_{k,m} \sim m!/(\log^{(k-1)} m)^m$ grows factorially.
- **Not $G$-functions / CDT25 holonomy series:** Calegari–Dimitrov–Tang (2025) and Bost–Charles (2022) require geometric denominator growth $d_m \le C^m$ so that the sum of local $p$-adic log-radii is finite and beaten by archimedean conformal radius. Exact computation (`l11_checks.py` §1) shows that the reduced denominators of $f_{k,m}/m!$ satisfy $\log(\operatorname{den})/\log(m!) = 1.0000$ at $m = 30$ and $m = 60$ for all $k \in \{2, 3, 4\}$ (and for $t_{k,m}/m!$, ratios are $0.9619, 0.9405, 0.9250$ at $m = 60$). Thus the local $p$-adic convergence radii are $p^{-1/(p-1)}$ for every prime $p$, giving adelic $p$-adic log-capacity $-\sum_p \frac{\log p}{p-1} = -\infty$ alongside infinite archimedean growth order.
- **Weighted norms and divided-power bases:** Rescaling $s \mapsto cs$ changes $M \log R$ by $O(M)$; normalizing columns by $\prod j_i!$ removes at most the $O(M^{1+1/n}\log M)$ SNF gcd already accounted for in Bombieri–Vaaler (§2.3).

### 3.3 Multi-point interpolation at $u_k = 2\pi i k$ and the Form F2 exponential $\exp(2\pi i y_4(s))$

- **Nodes $u_k = 2\pi i k$ ($|k| \le K$):** Enclosing the nodes forces $R > 2\pi K$, so $D T_3(R) \lesssim (2K+1)M\log R$ caps $2\pi K \le \log^{(3)}(M/D)$ (even $K = 1$ requires $M/D > T_3(2\pi) > 10^{10^{10^{200}}}$). Moreover, solving over $\mathbb{Z}[2\pi i]$ multiplies the $\mathbb{Z}$-constraints, and $e^{i e^{2\pi i k}} = e^i$ still fails to couple at $u_k$, failing A2 and A5.
- **Form F2 function $g(s) = \exp(2\pi i y_4(s))$:** Satisfies $g(0) = 1$ and $g(\log\pi) = 1$ under ${}^4\pi = N$, but $g'(0) = 2\pi i$ is transcendental, $g$ has height-5 growth, and $g(\log 2) = g(\log 3) = g(\log t_N) = 1$ at every super-root $t_N$ (fails A2 and A5).

### 3.4 Two-variable mixed chart $(x, s)$ from $(0, 0)$ to $(\pi, \log\pi)$

To bypass Wall A, one may decouple $x$ and $s$ in a two-variable polynomial $F(x, s) = P(x, e^{ix}, s, e^s, y_2(s), y_3(s), y_4(s))$ ($n = 7$ variables, $U \asymp D^7$). Now $(x, s) = (0, 0)$ is a joint arithmetic point of all seven functions (not on the curve $x = e^s$), and at $(\pi, \log\pi)$ the relation $x = e^s$ holds while at $(\pi, \log t_N)$ it fails (passing A2 in principle). However, vanishing to total order $T$ at $(0, 0) \in \mathbb{C}^2$ imposes $M_{\mathrm{eq}} = \binom{T+2}{2} \asymp \frac{1}{2}T^2$ linear equations, forcing $T \le \sqrt{2 U} \asymp D^{3.5}$. Restricting to the complex line $t \mapsto (t\pi, t\log\pi)$ gives Schwarz smallness at most $S \le T \log^{(4)}(T/D) \lesssim D^{3.5} \log^{(4)} D$, which falls short of even the height-free term $D^5$ of Philippon's $d = 4$ threshold by $D^{1.5}/\log^{(4)} D$ (and similarly for anisotropic orders $(T_x, T_s)$, since $\min(T_x, T_s) \le \sqrt{T_x T_s}$).

### 3.5 Differential Galois theory and Ax–Schanuel-coupled interpolation

Functional algebraic independence of $(s, e^s, y_2, y_3, y_4, e^{i e^s})$ and Pfaffian multiplicity bounds ($2^{10} D(D+7)^5$, `WAVE3` §4.2) are already proved; multiplicity is not the obstacle. Differential Galois theory and functional Ax–Schanuel are purely algebraic-differential statements valid in abstract exponential-differential fields (including Lock-1 countermodels via Kirby's closure) and do not alter the archimedean growth order of $y_4(s)$.

### 3.6 Non-commutative linear algebraic groups and semi-abelian varieties

Stop-list #4 rules out commutative $\mathbb{G}_a^{d_0} \times \mathbb{G}_m^{d_1}$ with algebraic tangent data. Moving to a non-commutative linear algebraic group $G \subset \mathrm{GL}_n$ does not escape this obstruction: by Ado's theorem every finite-dimensional Lie algebra embeds in $\mathfrak{gl}_n(\mathbb{C})$, so $\exp_G(X)$ satisfies $\|\exp_G(X)\| \le e^{\|X\|}$ and its coordinate entries are order-$1$ exponential polynomials (single-level exponentials only, never iterated exponentials). Non-commuting Lie elements violate $\exp_G(X)\exp_G(Y) = \exp_G(X+Y)$, preventing a multi-parameter analytic homomorphism unless they commute (collapsing back to Stop-list #4). Semi-abelian exponential maps have finite order at most $2$ and decouple from $\log\pi$ and iterated exponentials, reducing any tower relation to their $\mathbb{G}_m^r$ subquotient (Stop-list #4).

### 3.7 Hermite–Laurent interpolation determinants with derivatives on $\Sigma$

For an $L \times L$ Hermite–Laurent determinant $\Delta = \det\big((\frac{d}{dz})^{t_j}(z^{k_i} e^{l_i z})\big|_{\zeta_j}\big)$ with $L = K_0 L_0 = T S^r$ on the coupled tower lattice $\Sigma = \mathbb{Z}(i\pi) + \sum_{j=0}^3 \mathbb{Z}({}^j\pi \log\pi)$ (rank $r = 5$ under ${}^4\pi = N$ and linear independence), optimizing $K_0 = T = S^{r+1}$, $L_0 = S^r$, $R \approx K_0$ yields smallness $L^2 \log S \asymp S^{4r+2}\log S$ against determinant size $t(\Delta) \asymp L K_0 \log S \asymp S^{3r+2}\log S$, giving exponent $(4r+2)/(3r+2) < 4/3$ for every $r$. The corresponding single auxiliary polynomial $P(z, e^z)$ reaches exponent $(2r+1)/(r+1) = 11/6 < 2$ at $r = 5$. Both match Stop-list #10 and fall short of the exponent $5$ required by Philippon's criterion for $d = 4$.

---

## 4. Control checks summary (tests A5, A6, and O4)

All concrete controls were checked explicitly in `l11_checks.py` (§4–§8):

| Control | Test | Outcome in this audit |
|---|---|---|
| Base $2$ ($s_0 = \log 2$, ${}^4 2 = 65536$) | A5 (negative) | On 5 towers at $D=1, M=16$: $\log|F(\log 2)| = +18.49$. On $(s, e^s, y_2, y_3)$, $k=0$ beats Gel'fond ($S/\text{Phil} \to \infty$), demonstrating Wall C (forced vanishing $F(\log 2) = 0$ and Jensen gap $k_J/k_{\max} = 9.73 \times 10^4$ at $D = 10^{100}$). |
| Base $3$ ($s_0 = \log 3$, ${}^4 3 \in \mathbb{Z}$) | A5 (negative) | On 5 towers at $D=1, M=16$: $\log|F(\log 3)| = +8.38 \times 10^{12}$. Same $\operatorname{trdeg} = 1$ collapse at $|s_0| < \log\pi$ kills any construction without $e^{i e^s}$. |
| Super-roots $t_2, t_3, t_{10}$ and nearest $t_N$ | A5 (negative) | On 5 towers at $D=1, M=16$: $\log|F(\log t_N)| = -8.11, -3.30, +3.28$ at $t_2, t_3, t_{10}$. Every $s = 0$ construction without $e^{i e^s}$ treats $t_N$ identically to $\pi$ (fails A2 and A5). |
| Odd multiples $(2k+1)\pi$ | A2 scope | Wall A (no shared arithmetic point) holds identically at every $(2k+1)\pi$. |
| ${}^3\pi$ ($s_0 = \log\pi$, 4 towers, $d = 3$) | A6 (positive) | Master ratio exponent $-1.5$ ($\log_{10}(S/\text{Phil}) = -1503.08$ at $D = 10^{1000}$); consistent with ${}^3\pi$ being settled by digits, not by this method. |
| ${}^4 e$ ($s_0 = 1$, 5 towers, $d = 3$) | A6 (positive) | At $D = 1, M = 16$: $\log|F(1)| = +3.814 \times 10^6$. Master ratio exponent $-1.0$ ($\log_{10}(S/\text{Phil}) = -1003.71$ at $D = 10^{1000}$); consistent with ${}^4 e$ being settled by digits. |
| Nesterenko $(q, P, Q, R)$ and $(s, e^s)$ | O4 calibration | Model reproduces Nesterenko's win at $d = 2$ ($+12.47$ at $D = 10^{16}$) and sharp loss at $d = 3$ ($-3.53$), and reproduces Hermite–Lindemann's win for $(s, e^s)$ ($+50.90$ at $D = 10^{100}$). |
| $(s, e^s, e^{s^2}, e^{s^3})$ at $s_0 = 1$ | Wall C calibration | $M = D^{2.5}$ beats Mahler/Gel'fond ($-\log|F(1)|/(3Dh + 9D^2) = 10.93$ at $D = 10^4$), directly illustrating forced vanishing $P(1, X, X, X) \equiv 0$. |

---

## 5. Re-entry trigger for Lens L11

Re-opening an auxiliary-function or interpolation construction on ${}^4\pi$ would require a genuinely new analytic-arithmetic mechanism that simultaneously overcomes all three structural barriers identified here:
1. A differential or functional ring containing **both** a tower coordinate reaching ${}^4\pi$ and an exact $\pi$-characterizing coordinate ($e^{ix} = -1$) that share an arithmetic expansion point without decoupling;
2. An expansion or integral representation whose denominator clearing avoids the $m!$ penalty ($\log B_m = o(m\log m)$) while preserving a convergent archimedean continuation to $\log\pi$;
3. Either a growth-order reduction (escaping the Koebe conformal-radius cap $4\log^{(3)}(\log M_{\mathrm{val}})$) or a non-vanishing theorem proving $\operatorname{ord}_{s=\log\pi} F \ll M_0 \log^{(4)}(M_0/D) / \log M_0$ despite factorial Taylor denominators.

No known construction inside the transcendence toolbox satisfies even one of these three conditions.

---

## 6. Checks run

- Executed `/Users/ali/workspace/iampat/proofs/pitower/.venv/bin/python pitower/curriculum_memory/round7_ideas/L11/l11_checks.py` (exit status `0`, runtime `0.7 s`), verifying all exact numbers, SymPy derivatives, Smith Normal Form invariant factors, LLL vectors, control evaluations, Master Wall scans, forced-vanishing calibration, inverse-Borel quadrature, and conformal radii reported above.
- Not run: Lean build or CI gates 1 to 6 (no Lean files, contracts, or existing repository files were touched, and nothing was pushed).
