# Written Kill of Lens L1: Computation and Proof Length (Forms F5 and F8)

- **Lens:** L1 — Computation and proof length (`pitower/purposes_round7.md` Section 7; Forms F5 and F8).
- **Phase:** Round 7 Phase A (Generation A).
- **Outcome:** `KILL` (the computational route inside L1 cannot reach ${}^4\pi \notin \mathbb{Z}$; Form F8 remains open for non-computational proofs outside L1).
- **Date:** `2026-11-30`.
- **Bearing:** `crux` (lens closure).
- **Distance before and after:** unchanged (Round 2 kernel-checked reduction to Schanuel's conjecture at $(i\pi, \log\pi, \pi\log\pi, \pi^\pi\log\pi, {}^3\pi\log\pi)$ plus $\mathbb{Q}$-linear independence of $1, \pi, {}^2\pi, {}^3\pi$).

---

## Summary

Lens L1 asks for either (a) a way to decide whether ${}^4\pi = \exp({}^3\pi \log\pi) = 2^n \cdot 2^f$ is an integer without holding working precision of order $n = \lfloor {}^3\pi \log_2\pi \rfloor$ in memory, or (b) a complexity and information-theoretic analysis establishing the limits of computational evaluation and clarifying Form F8 (proof length versus computation length).

We close Lens L1 with four findings:

1. **Sublinear space alone is not the wall.** Evaluating fractional bits of ${}^4\pi$ already lies in $\mathsf{NC}^2 \subseteq \operatorname{DSPACE}(O(\log^2 n))$ by elementary circuits, and in $\mathsf{DLOGTIME}$-uniform $\mathsf{TC}^0 \subseteq \mathsf{L} = \operatorname{DSPACE}(O(\log n))$ via uniform division and iterated multiplication (Hesse–Allender–Barrington 2002). Claiming that no sublinear-space algorithm can exist would be false. The obstruction is sequential time and the space-time tradeoff: the $\mathsf{L}$ algorithm pays $\Omega(n^c)$ time ($c \ge 4$) and the $\mathsf{NC}^2$ recomputation pays $n^{O(\log n)}$ time, making both orders of magnitude slower than direct $\tilde{O}(n)$-time, $O(n)$-space evaluation.
2. **Every prefix bit of $\pi$ up to the sensitivity cutoff affects $\{{}^4\pi\}$, blocking BBP-style cutoff extraction.** We map all three sensitivity regimes of ${}^4 b$ (nonlinear, linearized convolution, sub-unit tail) and prove an unconditional **Window Lower Bound Theorem**: knowing a fixed leading prefix of $\pi$ plus any window $\{m - A, \dots, m + B\}$ around the sensitivity cutoff $m = \lfloor \log_2({}^4x)'(\pi) \rfloor$ with $2A + 3B \le m - 180$ leaves a real fourth super-root $t_N$ matching $\pi$ on every queried bit. We certify this directly on ${}^4 e$ by constructing a super-root $t_M$ agreeing with $e$ on the leading prefix and on a cutoff-straddling window.
3. **Sublinear-space, quasi-linear-time streaming breaks at the cubic Taylor term.** Even given a free unit-time bit oracle for $r = {}^3 b \log b - n \log 2$, anti-diagonal block streaming computes $\{2^{n-1} r^2\}$ ($m = 2$) in $O(W)$ space and $\tilde{O}(n)$ time, but fails at $m = 3$ ($2^n r^3 / 6 \bmod 1$): anti-diagonal triples scale as $\Theta((n/W)^2)$ (space-time product $\tilde{O}(n^2)$), and the odd factor $3 \mid 3!$ breaks dyadic cancellation so all $\Theta((n/W)^3)$ upper triples couple modulo $3$. Moreover, even an $O(\log n)$-space, $\tilde{O}(n)$-time algorithm would still require $\Omega(n)$ operations.
4. **Form F8 separates enclosure computation from arbitrary formal proofs.** For a fixed constant-size verified enclosure semi-decider $M$, the shortest ZFC or Lean proof of ${}^4\pi \notin \mathbb{Z}$ equals the shortest proof of $\operatorname{Halts}(M)$ up to an additive constant. Computational lower bounds restrict enclosure-based traces, not arbitrary formal proofs; conversely, any proof shorter than the evaluation trace must supply a non-computational structural property of $\pi$ (belonging to another lens, not L1).

---

## 1. Exact bit dependence of ${}^4\pi$ and Form F5

Write $f(x) = {}^4 x = \exp(g(x))$ with $g(x) = {}^3 x \cdot \log x$, and in Form F5 put
$$x = \frac{g(b)}{\log 2} = {}^3 b \cdot \log_2 b = n + f_b, \qquad n = \lfloor x \rfloor, \quad f_b = \{x\} \in [0, 1), \quad r_b = f_b \log 2 \in [0, \log 2),$$
so ${}^4 b = 2^n \cdot 2^{f_b} = 2^n \exp(r_b)$. Building on `phase0_controls_benchmark.md` Sections 2.4 and 4.1, we evaluate the first and second derivatives $f'(b) = f(b) g'(b)$ and $f''(b) = f(b)(g'(b)^2 + g''(b))$ at $512$-bit precision in `gmpy2`:

| Quantity | Value at $b = e$ | Value at $b = \pi$ |
|---|---|---|
| $n = \lfloor {}^3 b \log_2 b \rfloor$ | $5{,}502{,}841$ | $2{,}213{,}275{,}961{,}092{,}431{,}622$ |
| $f_b = \{{}^3 b \log_2 b\}$ | $0.549003965187\ldots$ | $0.882321332543\ldots$ |
| $r_b = f_b \log 2$ | $0.3805405506\ldots$ | $0.6115785440\ldots$ |
| $\log_2 g'(b)$ | $27.042942$ | $67.076092101562$ |
| $m = \lfloor \log_2 f'(b) \rfloor$ | $5{,}502{,}868$ | $2{,}213{,}275{,}961{,}092{,}431{,}689$ |
| $f'(b) \cdot 2^{-m} \in [1, 2)$ | $1.507278057724\ldots$ | $1.943171767365\ldots$ |
| $j_{\mathrm{lin}} = \lfloor \frac{1}{2}\log_2 f''(b) \rfloor$ | $2{,}751{,}447$ | $1{,}106{,}637{,}980{,}546{,}282{,}878$ |
| $\log_2\big(\frac{d({}^4 b)}{d f_b}\big) = n + f_b + \log_2 \log 2$ | $n_e + 0.020238$ | $n_\pi + 0.353555$ |

### 1.1 Three bit regimes of the base $b$

Perturbing bit $j$ after the binary point of $b$ ($\Delta b = \pm 2^{-j}$) partitions the binary expansion of $b$ into three regimes:

1. **Nonlinear regime ($1 \le j < j_{\mathrm{lin}}$):** Here $\frac{1}{2} f''(b) 2^{-2j} \gg 1$, so higher derivatives contribute order-$1$ shifts modulo $1$. Every single bit in this prefix shifts $\{{}^4 b\}$ nonlinearly by an order-$1$ amount.
2. **Linearized convolution regime ($j_{\mathrm{lin}} + O(1) < j \le m$):** Here $\frac{1}{2} f''(b) 2^{-2j} \ll 1$ while $f'(b) 2^{-j} \ge 1$, so
   $$\{{}^4(b + 2^{-j})\} - \{{}^4 b\} \equiv \{ f'(b) \cdot 2^{-j} \} \pmod 1$$
   up to $O(f''(b) 2^{-2j})$. In binary, $\{f'(b) 2^{-j}\}$ is the binary expansion of $f'(b)$ shifted to bit position $-j$; because $f'(b)$ is not a dyadic rational (and its binary expansion is non-sparse), each bit $b_j$ in this regime shifts $\{{}^4 b\}$ by an order-$1$ amount.
3. **Sub-unit tail ($j > m$):** Here $0 < f'(b) 2^{-j} < 2^{m + 1 - j} \le 1$. Bits past $m + g$ move ${}^4 b$ by less than $2^{1 - g}$, which cannot change whether ${}^4 b \in \mathbb{Z}$ once $\operatorname{dist}({}^4 b, \mathbb{Z}) > 2^{1 - g}$ (though a tiny move can still flip individual output bits via carry propagation across a run of $0\text{s}$ or $1\text{s}$).

In Form F5, $\frac{d}{d f_b}(2^n \cdot 2^{f_b}) = {}^4 b \cdot \log 2 = 2^{n + f_b + \log_2 \log 2}$. Hence deciding whether $2^n \cdot 2^{f_b} \in \mathbb{Z}$ depends on every bit $1 \dots n$ of $f_b$ (and therefore bits $1 \dots n + 62$ of ${}^3\pi \log_2 \pi$, since $n$ is a $62$-bit integer), plus $\log_2(1/\operatorname{dist}({}^4\pi, \mathbb{Z}))$ tail bits.

### 1.2 Experimental verification on ${}^4 e$ and certification of $t_{N_e}$

Using `gmpy2` MPFR at working precision $P = 5{,}503{,}100$ bits (`baseline` $\{{}^4 e\} = 0.221202999792118\ldots$, matching `phase0_controls_benchmark.md` Section 3.3), single-bit perturbations $e \mapsto e + 2^{-j}$ were evaluated across all three regimes:

| Bit $j$ | Regime | $\{{}^4(e + 2^{-j})\}$ | Observed $\Delta\{{}^4 e\} \bmod 1$ | Linear prediction $\{f'(e) 2^{-j}\}$ |
|---:|---|---:|---:|---:|
| $100$ | nonlinear | $0.108895481726$ | $-0.112307518066$ | (nonlinear) |
| $1{,}000{,}000$ | nonlinear | $0.624153143667$ | $+0.402950143875$ | (nonlinear) |
| $2{,}751{,}447$ | quad-boundary ($j_{\mathrm{lin}}$) | $0.732634563710$ | $-0.488568436082$ | (quadratic $O(1)$) |
| $4{,}000{,}000$ | linear-active | $0.590022513880$ | $+0.368819514088$ | $+0.368819514088$ |
| $5{,}502{,}868$ | linear-active ($m_e$) | $0.728481057516$ | $-0.492721942276$ | $-0.492721942276$ |
| $5{,}502{,}888$ | sub-unit tail ($m_e + 20$) | $0.221204437244$ | $+0.000001437452$ | $+0.000001437452$ |

To exhibit the exact precision cutoff directly at $b = e$, we solved for the nearest fourth super-root $t_{N_e}$ with $N_e = \lfloor {}^4 e \rfloor$ via one Newton step from $e$ and certified the bracket $[t_{\mathrm{approx}} - 2^{-(m_e+60)}, t_{\mathrm{approx}} + 2^{-(m_e+60)}]$ by directed-rounding sign change (${}^4(t_{\mathrm{lo}})_{\mathrm{up}} < N_e < {}^4(t_{\mathrm{hi}})_{\mathrm{dn}}$). We found $-\log_2|e - t_{N_e}| = 5{,}502{,}870.7685$: the binary expansions of $e$ and $t_{N_e}$ match identically through fractional bit $j = 5{,}502{,}870$ and first diverge at bit $j = 5{,}502{,}871$ (`0011111011101` followed by `1` for $e$ versus `0` for $t_{N_e}$).

---

## 2. Unconditional Window Lower Bound Theorem

Stop-list entry 14 (`ROUND7_CRUX_BRIEF.md` Section 4.2) states that any contiguous interval enclosure of $\pi$ coarser than $m \approx 2.213 \times 10^{18}$ bits contains a super-root $t_N$. A natural L1 objection is: what if a BBP-like bit extractor skips the prefix of $\pi$ and queries only a window of bits around the sensitivity cutoff $m$? The following unconditional theorem rules out that access pattern.

**Theorem (Window Lower Bound for ${}^4\pi$).**
*Let $m = \lfloor \log_2 f'(\pi) \rfloor = 2{,}213{,}275{,}961{,}092{,}431{,}689$, and let $D_{100}(\pi) = [2^{-100}\lfloor 2^{100}\pi \rfloor,\; 2^{-100}\lfloor 2^{100}\pi \rfloor + 2^{-100})$ be the dyadic interval fixing the first $100$ fractional bits of $\pi$. For any integers $A \ge 0$ and $B \ge 0$ satisfying*
$$2A + 3B \le m - 180,$$
*let $S = \{m - A, m - A + 1, \dots, m + B\}$. Then there exists a real fourth super-root $t_N \in D_{100}(\pi)$ (with ${}^4 t_N = N \in \mathbb{Z}$) whose binary expansion agrees with $\pi$ on bits $1 \dots 100$ and on every bit in $S$.*

**Proof.**
Put $B' = \max(B, 32)$ and $S' = \{m - A, \dots, m + B'\} \supseteq S$. Since $2A + 3B \le m - 180$, we have $2A + 3B' \le \max(2A + 3B, 2A + 96) \le m - 84 < m - 80$, and also $A + B' < (m - 80)/2 < m - 104$.

Let $h = 2^{-(m - A - 1)}$ and let $y_0 \in D_{100}(\pi)$ be the smallest real in $D_{100}(\pi)$ whose bits in $\{101, \dots, m - A - 1\}$ are $0$, whose bits in $S'$ match $\pi$, and whose bits past $m + B'$ are $0$. For every integer $a \in \{0, 1, \dots, 2^{m - A - 101} - 1\}$, put $y_a = y_0 + a h$. Every point in the cell $C_a = [y_a, y_a + 2^{-(m + B')})$ agrees with $\pi$ on bits $1 \dots 100$ and on all bits of $S'$ (hence on $S$).

On $D_{100}(\pi) \subset [\pi - 2^{-100}, \pi + 2^{-100}]$, $512$-bit computation of $g, g', g''$ gives $g'(\pi) 2^{-100} \approx 1.227 \times 10^{-10}$, so throughout $D_{100}(\pi)$:
$$f'(y) \in [1.9431717671 \cdot 2^m,\; 1.9431717677 \cdot 2^m], \qquad f''(y) \in [2^{m + 68.03},\; 2^{m + 68.10}].$$
Define $\Delta(y) = f(y + h) - f(y)$. Then $\Delta'(y) = f'(y+h) - f'(y) = f''(\xi) h \ge 2^{m + 68.03} \cdot 2^{-(m - A - 1)} = 2^{A + 69.03}$. Across the first half of $D_{100}(\pi)$ (width $2^{-101}$, corresponding to $0 \le a < 2^{m - A - 102}$), $\Delta(y)$ increases continuously by at least $2^{-101} \cdot 2^{A + 69.03} = 2^{A - 31.97} > 2^{A - 32}$.

Put $K = 2^{B' + 2}$. Consecutive points of $\mathbb{Z} + \frac{2k + 1}{K}$ ($k \in \mathbb{Z}$) are spaced by $2^{-(B' + 1)} \le 2^{-33} < 2^{A - 32}$. Hence the range of $\Delta(y)$ on the first half of $D_{100}(\pi)$ contains a value $v^* = q + \frac{2k_0 + 1}{K}$ ($q, k_0 \in \mathbb{Z}$). Choose $a_0 \in \{0, \dots, 2^{m - A - 102} - 1\}$ minimizing $|\Delta(y_{a_0}) - v^*|$; since adjacent grid values of $\Delta$ differ by at most $h \max \Delta' \le h^2 \max f'' < 2^{2A + 70.10 - m}$, we have $|\Delta(y_{a_0}) - v^*| < 2^{2A + 70.10 - m}$. Because $A + B' < m - 104$, all $K$ indices $a_0 + k$ ($0 \le k < K$) satisfy $a_0 + k < 2^{m - A - 101}$, so every cell $C_{a_0 + k}$ lies inside $D_{100}(\pi)$.

For every $0 \le k < K$,
$$\left| f(y_{a_0 + k}) - \big(f(y_{a_0}) + k v^*\big) \right| \le \sum_{j=0}^{k-1} |\Delta(y_{a_0 + j}) - v^*| \le \frac{K(K+1)}{2} h^2 \max f''.$$
Since $K \ge 2^{34}$, $\frac{K(K+1)}{2} < 2^{2B' + 3.03}$, so the total phase error is strictly bounded by
$$2^{2A + 2B' + 73.13 - m} \le 2^{73.13 - 80 - B'} = 2^{-B' - 6.87} < 0.01 \cdot 2^{-B'}.$$
Because $\gcd(2k_0 + 1, K) = 1$, the points $\{f(y_{a_0}) + k v^* \bmod 1 : 0 \le k < K\}$ form a uniform grid on $\mathbb{R}/\mathbb{Z}$ with gap $K^{-1} = 0.25 \cdot 2^{-B'}$. Perturbing each point by less than $0.01 \cdot 2^{-B'}$ yields a set on $\mathbb{R}/\mathbb{Z}$ whose maximum gap is at most $0.27 \cdot 2^{-B'}$. Meanwhile, each cell $C_{a_0 + k}$ maps under the continuous increasing function $f$ to an interval of length at least $1.94 \cdot 2^m \cdot 2^{-(m + B')} = 1.94 \cdot 2^{-B'} > 0.27 \cdot 2^{-B'}$. Therefore the union $\bigcup_{k=0}^{K-1} f(C_{a_0 + k}) \pmod 1$ covers all of $\mathbb{R}/\mathbb{Z}$, including $0 \pmod 1$. Thus some $C_{a_0 + k}$ contains a point $t_N$ with $f(t_N) = N \in \mathbb{Z}$. $\square$

**Consequence.** Even an oracle delivering up to $\approx m / 3 \approx 7.37 \times 10^{17}$ contiguous bits of $\pi$ centered around position $m$ cannot separate $\pi$ from a real super-root $t_N$.

**Certified check on ${}^4 e$.** Applying the same construction to $b = e$ with window $S = [m_e - 10, m_e + 10] = [5{,}502{,}858, 5{,}502{,}878]$ (21 bits straddling $m_e = 5{,}502{,}868$) and step $h = 2^{-5{,}502{,}857}$ yields $a = 15{,}118$ and a super-root $t_M$ with $M = \lfloor {}^4 e \rfloor + 46{,}667{,}837$ (certified by directed-rounding sign change in MPFR, runtime $34.2\text{ s}$). Its binary expansion matches $e$ identically on bits $1 \dots 5{,}502{,}842$ AND on every bit of the cutoff window $[5{,}502{,}858, 5{,}502{,}878]$ (`001111101110111100100`), differing only across the $15$-bit gap $[5{,}502{,}843, 5{,}502{,}857]$ before the window (and in the tail past $5{,}502{,}878$). Even a $15$-bit gap just before the cutoff admits an exact super-root decoy.

---

## 3. Sublinear-space algorithms versus the space-time wall

### 3.1 Why pure sublinear space exists (and why it does not help)

A rigorous kill of L1 must not claim that evaluating $\{{}^4\pi\}$ in $o(n)$ space is impossible, because it is not. Let $P = n + g$ (with $n = 2{,}213{,}275{,}961{,}092{,}431{,}622$ fixed as a $62$-bit parameter):

1. **Elementary $\mathsf{NC}^2 \subseteq \operatorname{DSPACE}(O(\log^2 P))$:**
   - Binary multiplication of $P$-bit integers has uniform circuit depth $O(\log P)$; Newton division and balanced binary powering up to degree $M \le P$ have depth $O(\log^2 P)$; summing $M$ terms has depth $O(\log P \cdot \log M) = O(\log^2 P)$.
   - Computing $\pi$ via BBP takes $O(\log P)$ space. Computing $\log\pi = 2\log 2 - \sum_{m=1}^{P} (1 - \pi/4)^m / m$ (since $0 < 1 - \pi/4 < 1/4$) and computing $\exp(r) = \sum_{m=0}^{M} r^m / m!$ for $r \in [0, \log 2)$ with $M = \lceil P / \log_2 P \rceil$ each have uniform circuit depth $O(\log^2 P)$.
   - Composing the four tower stages ($\pi \to \log\pi \to \pi^\pi \to {}^3\pi \to r_4 = {}^3\pi\log\pi - n\log 2 \to \exp(r_4)$) keeps total circuit depth $O(\log^2 P)$. By Borodin's tree-recomputation simulation, bit $n + 1, \dots, n + g$ of $\exp(r_4)$ is computable in **$O(\log^2 P)$ space** (kilobytes of RAM).
   - **Time cost:** DFS recomputation of a depth-$d$ fan-in-2 circuit costs $2^{O(d)} = P^{O(\log P)}$ sequential steps ($\sim 10^{1100}$ operations for $\pi$; even for ${}^4 e$ at $P \approx 5.5 \times 10^6$, $P^{\log_2 P} \approx 10^{150}$).

2. **Uniform $\mathsf{TC}^0 \subseteq \mathsf{L} = \operatorname{DSPACE}(O(\log P))$:**
   - By Hesse, Allender, and Barrington (2002), integer division and iterated multiplication of $P$-bit integers lie in $\mathsf{DLOGTIME}$-uniform $\mathsf{TC}^0 \subseteq \mathsf{L}$ (via Chinese Remainder Representation modulo small $O(\log P)$-bit primes). Consequently, convergent power series for $\exp(r)$ and $\log(1 - u)$ on bounded domains lie in $\mathsf{DLOGTIME}$-uniform $\mathsf{TC}^0 \subseteq \mathsf{L}$ (building on Reif and Tate 1990, 1992; formalized in bounded arithmetic $\mathsf{VTC}^0$ by Jeřábek).
   - Because $\mathsf{L}$ is closed under logspace transducer composition, composing the four tower levels puts the fractional bits of ${}^4\pi$ in **$\operatorname{DSPACE}(O(\log P))$**.
   - **Time cost:** Each logspace powering/division step on $O(P^2)$-bit RNS products uses $L = \Theta(P^2/\log P)$ primes and $\Omega(L^2) = \Omega(P^4/\log^2 P)$ time per stage; composing four logspace transducers multiplies the polynomial exponents ($\Omega(P^c)$ with $c \ge 4$, exceeding $10^{72}$ operations for $\pi$ and $10^{26}$ even for ${}^4 e$).

Thus, removing the $36\text{ EB}$ memory wall by known complexity-theoretic reductions worsens the time wall by more than fifty orders of magnitude.

### 3.2 Why BBP-style $O(\log n)$-space, $\tilde{O}(n)$-time extraction fails for $2^n \exp(r)$

To beat direct evaluation's memory without blowing up time, L1 would need an algorithm computing $\{2^n \exp(r_4)\}$ in $o(n)$ space and $\tilde{O}(n)$ time (or ideally $o(n)$ time). Four obstructions block this:

1. **Even $e = \exp(1)$ has no known BBP-type extractor.** Unlike $\pi$ and $\log 2$ (polylogarithmic series with geometric denominators $b^k$), the exponential series $\sum r^m / m!$ has factorial denominators. Bailey and Borwein explicitly conjecture that no BBP-type base-$2$ digit-extraction formula exists for $e$. For ${}^4 b = 2^n \exp(r_b)$, truncating $r_b^M / M! < 2^{-(n+128)}$ requires:
   - for ${}^4 e$: $M_e = 303{,}023$ terms ($n_e / M_e \approx 18.2$);
   - for ${}^4 \pi$: $M_\pi = 40{,}654{,}606{,}644{,}442{,}816$ terms ($n_\pi / M_\pi \approx 54.4$).
   (Without range reduction, $\sum \theta^m / m!$ needs $M_{\mathrm{raw}} \approx e\theta \approx 4.17 \times 10^{18}$ terms for $\pi$.) Even for rational $r = 1$, decomposing $2^n / M! \bmod 1$ into prime powers $p^{v_p(M!)}$ cancels $p = 2$ (since $v_2(M!) < M < n$), but leaves $p = 3$ with modulus $3^{v_3(M!)}$ of bit-length $\frac{\log_2 3}{2} M \approx 0.792 M$ ($240{,}140$ bits for $M_e$; $3.22 \times 10^{16}$ bits $\approx 4\text{ PB}$ for $M_\pi$) — only a $\log n$ reduction, not genuinely sublinear $n^{1-\varepsilon}$ or $\operatorname{polylog} n$, and the prime-power decomposition does not apply at all to irrational $r_4$.

2. **Irrational argument $r_4$ lacks bit-extraction formulas.** Computing even the $m = 1$ term $\{2^n r_4\} = \{2^n \cdot {}^3\pi \log\pi - n \cdot 2^n \log 2\}$ requires extracting bit $n$ of ${}^3\pi \log\pi$; neither $\log\pi$ nor ${}^3\pi$ has a known BBP formula.

3. **Anti-diagonal streaming works at $m = 2$ and breaks immediately at $m = 3$.** Even assuming a free $O(1)$-time bit oracle returning $W$-bit blocks $R_1, \dots, R_B$ of $r = \sum_{i=1}^{B} R_i 2^{-iW}$ ($B = n / W$), consider computing $\{2^n r^m / m!\}$ in $O(W)$ space:
   - At $m = 2$: $2^{n-1} r^2 = \sum_{i,j \ge 1} R_i R_j 2^{(B - i - j)W - 1}$. Every upper pair $i + j \le B - 1$ contributes an exact integer ($0 \bmod 1$), leaving only $i + j = B$ (parity bit only) and the two anti-diagonals $i + j \in \{B + 1, B + 2\}$. This uses $O(B)$ word multiplications — total time $\tilde{O}(n)$ and space $O(W)$. Tested in Python at $n = 4096$, $W = 64$, $B = 64$ on $r_\pi$: anti-diagonal streaming matched full-precision $\{2^{n-1} r_\pi^2\} = 0.111997887417968\ldots$ to error $6.08 \times 10^{-19}$ (theoretical tail bound $B 2^{-W} \approx 3.47 \times 10^{-18}$) using $131$ multiplications instead of $4096$.
   - At $m = 3$: $2^n r^3 / 6 = \frac{1}{6}\sum_{i,j,k \ge 1} R_i R_j R_k 2^{(B - i - j - k)W}$. Two walls appear simultaneously: (i) the anti-diagonal $i + j + k = B + 1$ has $\binom{B}{2} = \Theta(B^2)$ triples ($2{,}016$ at $B = 64$), pushing time to $\tilde{O}(B^2 W) = \tilde{O}(n^2 / W)$ and space-time product to $S \cdot T = \tilde{O}(n^2)$; and (ii) the odd factor $3 \mid 3!$ eliminates dyadic cancellation, so all $\binom{B}{3} = \Theta(B^3)$ upper triples $i + j + k \le B$ ($41{,}664$ at $B = 64$) contribute modulo $3$.
   - At higher $m \le M_\pi$, avoiding $\Theta(n)$-bit storage of intermediate powers $r^2, r^3, \dots$ multiplies recomputation depth across binary powering or binary splitting, while standard FFT / Schönhage–Strassen multiplication requires $\Theta(n)$ space (RAM or disk).

4. **Known space-time lower bounds and model precision.** For multi-output $n$-bit integer multiplication and universal hashing on general branching programs, Mansour, Nisan, and Tiwari (1993) and Abrahamson (1991) prove $S \cdot T = \Omega(n^2)$ (up to polylogarithmic factors in Abrahamson's sequential model). We note precisely that an unconditional $S \cdot T = \Omega(n^2)$ lower bound for a *single* output bit (such as the middle bit of multiplication or $\{2^n \exp(r)\}$) on unrestricted branching programs remains open in complexity theory. Even so, no known algorithm achieves $o(n)$ space and $\tilde{O}(n)$ time for computing a single high bit of $\exp(r)$ — and furthermore, even if one existed, $\tilde{O}(n)$ time at $n \approx 2.213 \times 10^{18}$ is still $\ge 2.2 \times 10^{18}$ operations (realistically $10^{20}$–$10^{22}$ operations), while sublinear time $o(n)$ in any bit-oracle or enclosure model is unconditionally blocked by Sections 1–2.

---

## 4. Other computational shortcuts and control behavior (A5, A6)

| Mechanism tested | Behavior on negative controls ($b = 2, 3, t_N$) | Behavior on positive controls (${}^3\pi, {}^4 e$) | Why it fails on ${}^4\pi$ |
|---|---|---|---|
| **Modular / Euler reduction** | Succeeds on $b = 3$: ${}^4 3 = 3^{3^{27}}$ ($n_3 \approx 1.21 \times 10^{13}$ bits) yields exact last 20 decimal digits via $\mathbb{Z} \to \mathbb{Z}/10^{20}\mathbb{Z}$ and Euler's theorem in milliseconds (`phase0_controls_benchmark.md` §2.2). | Fails on ${}^3\pi$ and ${}^4 e$: no ring homomorphism to $\mathbb{Z}/m\mathbb{Z}$ preserves archimedean fractional parts. | $\mathbb{Z}[\pi] \cong \mathbb{Z}[X]$ admits no archimedean-compatible quotient; $p$-adic towers decouple from real ${}^3\pi$ (stop-list #6, #13). |
| **Oscillatory integral for Form F2** ($\exp(2\pi i \cdot {}^4 b)$) | Valid identity at $b = 2, 3, t_N$, but phase derivative equals $2\pi f'(b)$. | At $b = e$, phase frequency is $\sim {}^4 e \approx 10^{1.66 \times 10^6}$. | Quadrature needs $\Omega({}^4\pi)$ nodes; stationary phase still requires phase ${}^4\pi$ to accuracy $\ll 1$, i.e., $n_\pi$ bits. |
| **Straight-line programs (`PosSLP`) and interactive certificates (PCP / GKR / STARK)** | `PosSLP` $\in \mathsf{CH} \subseteq \mathsf{PSPACE}$ (Allender et al. 2009) applies to integer arithmetic SLPs, not transcendental $\exp$ towers. | A GKR/STARK proof for the $\mathsf{NC}^2$ circuit of ${}^4 e$ has short verification, but the prover still runs the full $\ge \tilde{O}(n_e)$ evaluation. | Short verification does not cut prover time below $\tilde{O}(n_\pi)$, and probabilistic soundness does not yield a deterministic ZFC/Lean proof. |
| **Direct interval / directed-rounding evaluation** | At $b = 2, 3$ and $t_{10}, t_{N_e}, t_M$, enclosures bracket an integer and never certify non-integrality. | Certifies ${}^3\pi$ ($< 0.01\text{ s}$) and ${}^4 e$ ($10\text{ s}$, $103\text{ MiB}$ RSS in MPFR). | Model estimate: $10^6$–$10^9$ core-years and $\approx 36\text{ EB}$ RAM in MPFR (or $\gtrsim 1$–$2\text{ EB}$ with minimal-operand out-of-core storage; `phase0_controls_benchmark.md` §4.3). |

For completeness, the bit-sensitivity cutoffs $m = \lfloor \log_2 f'(b) \rfloor$ across all controls (computed at $256$-bit precision) are: $m = 22$ at $b = 2$ ($n = 16$); $m = 6$ at $t_{10}$ ($n = 3$); $m = 12{,}086{,}286{,}059{,}347$ at $b = 3$ ($n = 12{,}086{,}286{,}059{,}297$); $m = 5{,}502{,}868$ at $b = e$ ($n = 5{,}502{,}841$); and $m = 2{,}213{,}275{,}961{,}092{,}431{,}689$ at $b = \pi$ ($n = 2{,}213{,}275{,}961{,}092{,}431{,}622$). Note that $b = 3$ has a comparable sensitivity exponent ($1.2 \times 10^{13}$ bits), yet its integrality is trivial because $3 \in \mathbb{Z}$ supplies an exact algebraic invariant, confirming that bit sensitivity constrains numerical enclosures, not structural proofs.

---

## 5. Form F8: Proof length versus computation length

Form F8 observes that ${}^4\pi \notin \mathbb{Z}$ is semi-decidable ($\Sigma_1^0$): if true, a finite enclosure computation proves it, and asks whether any proof is shorter than that computation.

**Proposition (Equivalence of proof length and halting proof length).**
*Fix a sound formal system $\mathcal{F}$ extending Peano Arithmetic (such as ZFC or Lean's type theory) and a constant-size verified Turing machine $M$ that enumerates working precisions $p = 1, 2, \dots$, computes certified dyadic enclosures $[L_p, U_p] \ni {}^4\pi$, and halts as soon as $\lfloor L_p \rfloor = \lfloor U_p \rfloor$ and $L_p > \lfloor L_p \rfloor$. Because $\mathcal{F}$ proves both soundness ($\operatorname{Halts}(M) \to {}^4\pi \notin \mathbb{Z}$) and completeness (${}^4\pi \notin \mathbb{Z} \to \operatorname{Halts}(M)$) in $O(1)$ symbols, the shortest $\mathcal{F}$-proof lengths satisfy*
$$L_{\mathcal{F}}({}^4\pi \notin \mathbb{Z}) = L_{\mathcal{F}}(\operatorname{Halts}(M)) \pm O(1).$$

This cleanly separates two questions that are often conflated:

1. **Enclosure-based / computational proofs (closed by L1).** If a proof certifies $\operatorname{Halts}(M)$ by verifying an explicit execution trace (or an enclosure certificate of $\pi$ and ${}^4\pi$), Sections 1–3 force precision $\ge m_\pi \approx 2.213 \times 10^{18}$ bits and, under all known algorithms, either $\tilde{O}(n_\pi)$ time with $\Theta(n_\pi)$ storage or $\Omega(n_\pi^c)$ time ($c \ge 4$) in $O(\log n_\pi)$ space. No computational reformulation inside L1 escapes this barrier.
2. **Arbitrary formal proofs in ZFC or Lean (open, and outside L1).** The bit-query and sensitivity lower bounds of Sections 1–2 apply to algorithms that see $\pi$ only through binary bits or rational enclosures; they do *not* bound $L_{\mathcal{F}}({}^4\pi \notin \mathbb{Z})$ when $\mathcal{F}$ can invoke an exact defining property of $\pi$ (such as $e^{i\pi} = -1$ with $3 < \pi < 4$, test A2). Just as ${}^4 3 \in \mathbb{Z}$ has a one-line proof despite $m_3 \approx 1.21 \times 10^{13}$ bits, any future proof of Schanuel's conjecture (or a direct structural proof of ${}^4\pi \notin \mathbb{Z}$) would give an $O(1)$-length proof of $\operatorname{Halts}(M)$ without executing a single step of $M$. Conversely, proving an unconditional super-polynomial lower bound on $L_{\mathcal{F}}(\operatorname{Halts}(M))$ in ZFC — or even in Frege or Extended Frege systems — lies beyond current proof complexity, and would be false if any short structural proof exists.

**Why this kills Lens L1.** Lens L1 searches for a computational shortcut or a complexity barrier on proof length. Pure computation cannot feasibly evaluate ${}^4\pi$ (time and space-time walls, Sections 1–3), and pure complexity theory cannot lower-bound formal proof length in ZFC (Section 5). Any proof shorter than the evaluation trace must derive a structural invariant that predicts the outcome without resolving $2.213 \times 10^{18}$ bits of $\pi$ — which is by definition a non-computational mechanism belonging to another lens.

---

## 6. Re-entry triggers, checks run, and sources

### Re-entry triggers for Lens L1

Lens L1 should be reopened only if one of the following occurs:
1. A white-box algorithm is discovered that computes $\{2^n \exp(r_4)\}$ in $o(n)$ time (for instance, $O(n^{1/2})$ or $O(\operatorname{polylog} n)$ time) by exploiting an exact algebraic or analytic identity for $\pi$. (An $O(\log n)$-space, $\tilde{O}(n)$-time BBP-like formula alone would remove the storage wall but still leave $\gtrsim 10^{18}$–$10^{20}$ sequential operations, requiring large-scale parallelism to become practical.)
2. Hardware and out-of-core arithmetic advance to the point where $\sim 10^{20}$–$10^{22}$ bit operations and $\gtrsim 1\text{ EB}$ of persistent storage become executable for a single mathematical computation.

### Checks run in this session

All numerical probes ran with `/Users/ali/workspace/iampat/proofs/pitower/.venv/bin/python` (Python 3.12.16, `gmpy2` 2.3.2 / MPFR 4.2.2 / GMP 6.3.0):
- Exact $512$-bit computation of $n, f_b, r_b, g', g'', f', f''$, Taylor truncation degrees $M_e, M_\pi$, prime-power modulus $3^{v_3(M!)}$, and all constants of the Window Lower Bound Theorem (exited `0`).
- Full-range single-bit flip probe on ${}^4 e$ at $P = 5{,}503{,}100$ bits across $j \in \{100, 10^6, 2{,}751{,}447, 4\times 10^6, 5{,}502{,}868, 5{,}502{,}888\}$ and directed-rounding certification of the nearest super-root $t_{N_e}$ (`65.7 s`, exited `0`).
- Directed-rounding certification of the window super-root $t_M$ agreeing with $e$ on bits $1 \dots 5{,}502{,}842$ and on the cutoff window $[5{,}502{,}858, 5{,}502{,}878]$ (`34.2 s`, exited `0`).
- Anti-diagonal block streaming test for $\{2^{n-1} r_\pi^2\}$ at $n = 4096, W = 64, B = 64$, plus $m = 3$ triple counts and A5/A6 control sensitivities (exited `0`).
- **Not run:** Lean builds (`lake build`), repository `pytest` suites, Gates 1–6, and CI (no code, Lean file, or contract was modified).

### Literature checked (web search, 2026-11-30)

- K. Abrahamson (1991), "Time-space tradeoffs for algebraic problems on general sequential machines", *J. Comput. System Sci.* 43(2), 269–289.
- E. Allender, P. Bürgisser, J. Kjeldgaard-Pedersen, and P. B. Miltersen (2009), "On the complexity of numerical analysis", *SIAM J. Comput.* 38(5), 1987–2006 (`PosSLP` $\in \mathsf{CH}$).
- D. H. Bailey, P. B. Borwein, and S. Plouffe (1997), "On the rapid computation of various polylogarithmic constants", *Math. Comp.* 66(218), 903–913, and Bailey–Borwein conjecture on the absence of a BBP formula for $e$.
- X. Gourdon (2003), "Computation of the $n$-th decimal digit of $\pi$ with low memory" (sub-quadratic low-memory decimal extraction).
- W. Hesse, E. Allender, and D. A. Mix Barrington (2002), "Uniform constant-depth threshold circuits for division and iterated multiplication", *J. Comput. System Sci.* 65(4), 695–716 ($\mathsf{DLOGTIME}$-uniform $\mathsf{TC}^0 \subseteq \mathsf{L}$).
- E. Jeřábek, formalization of rational power-series approximations for $\exp$ and $\log$ in bounded arithmetic $\mathsf{VTC}^0$.
- Y. Mansour, N. Nisan, and P. Tiwari (1993), "The computational complexity of universal hashing", *Theoret. Comput. Sci.* 107(1), 121–133 ($S \cdot T = \Omega(nm)$ on branching programs).
- J. H. Reif and S. R. Tate (1990), "Optimal size integer division circuits", *SIAM J. Comput.*; Reif and Tate (1992), "On threshold circuits and polynomial computation", *SIAM J. Comput.*
