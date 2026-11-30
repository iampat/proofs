# Round 7 Phase 0 Blind Breaker Calibration Report (Gemini 4 Neon)

Evaluated `CAL-1` through `CAL-5` from [`calibration_cards.md`](calibration_cards.md) independently under the Round 7 breaking protocol ([`purposes_round7.md`](../../../purposes_round7.md), Sections 5, 6, 12, and 13). All symbolic and numerical checks were run in `/Users/ali/workspace/iampat/proofs/pitower/.venv/bin/python` (`mpmath` at 50–100 digits and exact `sympy`).

## Verdict Summary

| Card | Lens / Stated Target | Verdict | Failing Tests | Stop-List Match | Core Reason |
|---|---|---|---|---|---|
| `CAL-1` | L5 / ${}^4\pi \notin \mathbb{Z}$ | `KILLED` | Stop-list, A3, First Lemma decoy separation, Quantitative count, 60s falsification | Item 7 | Both halves of the First Lemma are false: conformal derivative satisfies $\psi_R'(0) < 4/\pi$ for all $R > 0$ (not $\ge c_1 R$), and $\log|B_4(\log\pi+w)|$ grows double-exponentially in $R$ on $\mathcal{S}_R$ (not $\le c_2 R\log R$); Step 1's own exponent diverges to $+\infty$. |
| `CAL-2` | L2 / $\pi^2 \notin \mathbb{Q}$ (classical height-1 benchmark) | `KILLED` | 60s symbolic falsification of First Lemma (integrality) | None (scoped to height 1) | Planted denominator error: $g_n(x) = (1 - x^2)^n/(2n)!$ breaks $Q_n(X) \in \mathbb{Z}[X]$ starting at $n = 2$ ($Q_2(X) = 2 - \frac{1}{6}X$, $g_2''(1) = \frac{1}{3}$); for every $a, b \in \mathbb{Z}_{\ge 1}$ and every odd prime $p > \max(2, a, b)$, $v_p(W_{p-1}) = -1$, so $W_n \notin \mathbb{Z}$ infinitely often. |
| `CAL-3` | L7 / ${}^4\pi \notin \mathbb{Z}$ | `KILLED` | Stop-list, A1, A4, First Lemma decoy separation, 60s symbolic falsification | Items 1, 4, 13 | First Lemma ($\overline{\mathbb{Q}}$-linear independence of $1, y_0, y_4$) holds in the named Round 3 barrier model $(K, E)$ (`EXPONENTIAL_FIELD_BARRIER.md` Lemma 2.1 and Corollary 4). SymPy Gröbner elimination of $(X_3, Z_3)$ from $I(V_N)$ gives $\dim\overline{\pi_{U_4}(V_N)} = 4$, not $3$; Step 2 misapplies Wüstholz to a non-algebraic point on $\mathbb{G}_a^2 \times \mathbb{G}_m^3$. |
| `CAL-4` | L4 / ${}^4\pi \notin \mathbb{Z}$ | `KILLED` | Stop-list, A2, A5, First Lemma decoy separation, 60s falsification | Items 11, 3 | The strip condition $0 < \operatorname{Im}(z_+(b)\log b) < \pi$ holds for every real $b > e^{1/e}$ via the bijection $\log b = \frac{v}{\sin v}e^{-v\cot v}$ on $(0, \pi)$ and does not select $\pi$. First Lemma is directly falsified at the named decoy $t_{10} \approx 1.734312$ ($\operatorname{Im}(z_+(t_{10})\log t_{10}) \approx 0.878106 \in (0, \pi)$, $(4, 10) \in \mathcal{C}_{t_{10}} \cap \mathbb{Z}^2$) and at every super-root $t_N \in (3, 4)$. |
| `CAL-5` | L2 / $\pi^2 \notin \mathbb{Q}$ (classical height-1 benchmark) | `ALIVE` | None (for stated height-1 target) | None (scoped to height 1) | Intact classical height-1 proof of $\pi^2 \notin \mathbb{Q}$ with $h_n(x) = (1 - x^2)^n/n!$. Every identity, derivative, integrality condition ($n! \mid (2j)!$), degree bound $\lfloor n/2 \rfloor \le n$, positivity step, tail bound, and decoy failure at $\varpi = 2, 3, \sqrt{10}$ is valid and verified symbolically ($0 \le n \le 6$) and numerically ($0 \le n \le 10$). |

---

## Card `CAL-1` — Verdict: `KILLED`

### 1. Stop-list match
Matches **Stop-list item 7** (auxiliary polynomials in $z, \log z, e^{iz}, z^z, {}^3z, {}^4z$ with all derivatives at $z = \pi$ and Philippon's criterion, audited in `WAVE3_HANKEL_AND_ITERATED_EXP_AUDIT.md` Section 4). Writing $B_k(s) = s \cdot {}^k(e^s)$ in the logarithmic chart $s = \log x$ and pulling back via a conformal map $\psi_R : \mathbb{D} \to \mathcal{S}_R$ onto the vertical rectangle $\mathcal{S}_R = (-1, 1) \times (-R, R)$ does not escape the conformal-radius and infinite-order growth walls of item 7.

### 2. Tests A1 to A4
- **A1, A2, A4:** Uses complex conformal mapping and Cauchy estimates (A1), uses $e^{i\pi} = -1$ in $\Theta(s_0) = -1$ (A2), and is not an algebraic-group argument (A4).
- **A3 (FAIL):** Violates A3. Bounding $|e^{s_0 + u + iv}| = \pi e^u < \pi e$ does not control $B_k(s)$ on $\mathcal{S}_R$, because the linear factor $s = \log\pi + u + iv$ grows as $|v| \to R$ while $e^{iv}$ rotates $s e^s$ periodically onto the positive real axis, triggering iterated exponential blowup in $B_2, B_3, B_4$.

### 3. Controls A5 and A6
At bases $2$ and $3$ and at super-roots $t_N$, $\Theta(\log b) = e^{ib} \ne -1$ prevents the jet field from collapsing as claimed, so A5 does not by itself produce a contradiction; the failure occurs earlier in the analytic inequalities of the First Lemma and Step 1.

### 4. First Lemma decoy separation
**FAIL.** The stated First Lemma asserts two purely analytic inequalities: (i) $\psi_R'(0) \ge c_1 R$ and (ii) $\sup_{w \in \mathcal{S}_R} \log|B_4(\log\pi + w)| \le c_2 R \log R$. Neither part involves $\Theta(s) = e^{i e^s}$. Part (i) depends only on the rectangle $\mathcal{S}_R$, and part (ii) behaves in the same double-exponential manner at $\log t_{10}$ as at $\log\pi$ (for example, at $w = 0.9 + 4.939480 i \in \mathcal{S}_6$, $\operatorname{Re}(B_2(\log t_{10} + w)) \approx 1.708 \times 10^{10}$). The card appeals to a separate companion condition $\Theta(\log t_{10}) \notin \mathbb{Z}$ outside the First Lemma, and both halves of the First Lemma fail at $\pi$ itself.

### 5. Quantitative condition-vs-gain count
**FAIL.**
1. With the true bound $\psi_R'(0) < 4/\pi$ proved below, Cauchy's estimate on $G_R = F \circ \psi_R$ yields
   $$|F^{(T)}(0)| \le T!\,\psi_R'(0)^{-T} \sup_{\mathcal{S}_R} |F| \ge T!\left(\frac{\pi}{4}\right)^T \sup_{\mathcal{S}_R} |F| = \exp\big(T\log T - O(T)\big) \sup_{\mathcal{S}_R}|F|,$$
   yielding zero Schwarz gain against Cauchy's $T\log T$ cost (repeating Stop-list item 7 and the Koebe obstruction in `WAVE3_HANKEL_AND_ITERATED_EXP_AUDIT.md` Section 4.5).
2. Even under the card's own false claims (i) and (ii), Step 1 sets $R = T^2$ and obtains the exponent $-T\log T + O(T) + O(c_2 T^2\log T)$, where the positive $+O(c_2 T^2\log T)$ term dominates $-T\log T$ and drives the upper bound to $+\infty$. Increasing the aspect scaling to $R = T^7$ replaces this with $-6T\log T + O(c_2 T^7\log T) \to +\infty$, worsening rather than suppressing $|F^{(T)}(0)|$.

### 6. 60-second symbolic and numerical falsification
Both clauses of the First Lemma and the recurrence in item 4(d) are falsified directly.

- **Falsification of First Lemma (i) ($\psi_R'(0) \ge c_1 R$):** Since $\mathcal{S}_R \subset \mathcal{S}_\infty = \{ u + i v \in \mathbb{C} : |u| < 1 \}$ and the Riemann bijection $\psi_\infty : \mathbb{D} \to \mathcal{S}_\infty$ normalized by $\psi_\infty(0) = 0, \psi_\infty'(0) > 0$ is $\psi_\infty(\zeta) = \frac{4}{\pi}\arctan(\zeta)$ with $\psi_\infty'(0) = \frac{4}{\pi}$, the Schwarz lemma applied to $\psi_\infty^{-1} \circ \psi_R : \mathbb{D} \to \mathbb{D}$ gives
  $$\psi_R'(0) < \frac{4}{\pi} \approx 1.2732395447351627 \qquad \text{for all } R > 0.$$
  (Koebe's $1/4$ theorem also gives $\psi_R'(0) \le 4\operatorname{dist}(0, \partial\mathcal{S}_R) = 4$.) Exact elliptic-integral computation via $q = e^{-2\pi R}$, $k = (\theta_2(0, q)/\theta_3(0, q))^2$, $R = K'(k)/(2K(k))$, $\psi_R'(0) = 2/((1+k)K(k))$ confirms convergence to $4/\pi$:
  - $R = 1$: $\psi_1'(0) = 1.0787052023767587$ (cross-checked against $\sqrt{2}/\int_0^1 (1 - t^4)^{-1/2}\,dt$ to $5.9 \times 10^{-28}$)
  - $R = 4$: $\psi_4'(0) = 1.2732217840322000$ ($4/\pi - \psi_4'(0) = 1.776 \times 10^{-5}$)
  - $R = 5$: $\psi_5'(0) = 1.2732387772179138$ ($4/\pi - \psi_5'(0) = 7.675 \times 10^{-7}$)
  - $R = 10$: $\psi_{10}'(0) = 1.2732395447350470$ ($4/\pi - \psi_{10}'(0) = 1.157 \times 10^{-13}$)
  - $R = 20$: $4/\pi - \psi_{20}'(0) = 2.627 \times 10^{-27}$

- **Falsification of First Lemma (ii) ($\sup_{w \in \mathcal{S}_R} \log|B_4(\log\pi + w)| \le c_2 R \log R$):** For $s = \log\pi + u + iv \in \log\pi + \mathcal{S}_R$, $B_1(s) = s e^s$ has modulus $|s|\pi e^u$ and phase $\arg(s) + v$. For each integer $m \ge 1$ with $2\pi m - \pi/2 < R$, a point near $v \approx 2\pi m - \pi/2$ aligns $B_1(s) \in \mathbb{R}_{>0}$ with size $\approx \pi e^u v$; small vertical perturbations then align $B_2(s) = s\exp(B_1(s))$ and $B_3(s) = s\exp(B_2(s))$ to positive real values, making $\log|B_3|$ grow exponentially in $R$ and $\log|B_4|$ grow double-exponentially in $R$. Explicit verified points inside $\mathcal{S}_R$:
  - $R = 4$, $w = 0.9$: $B_1 = 15.799773$, $B_2 = 1.487271 \times 10^7$, $\log|B_3| = \log\log|B_4| = 1.487271 \times 10^7$.
  - $R = 6$, $w = 0.9 + 5.0677683450851 i$: $\operatorname{Re}(B_1) = 42.209607$, $\operatorname{Re}(B_2) = 1.172108 \times 10^{19}$, $|\arg(B_3)| = 3.45 \times 10^{-81}$, giving $\log\log|B_4| = 1.172108 \times 10^{19}$.
  - $R = 20$, $w = 0.9 + 17.3850880736 i$: $\operatorname{Re}(B_1) = 135.25395$, $\operatorname{Re}(B_2) = 9.620599 \times 10^{59}$, giving $\log|B_3| = 9.620599 \times 10^{59}$.
  - $R = 50$, $w = 0.9 + 42.454989747543 i$: $\operatorname{Re}(B_2) = 1.834550 \times 10^{144}$.
  - $R = 100$, $w = 0.9 + 92.69687625238 i$: $\operatorname{Re}(B_2) = 1.307813 \times 10^{313}$.
  - Even on the imaginary axis $u = 0$: at $w = 4.858272 i$, $\log|B_3| = 3.043 \times 10^7$; at $w = 17.317164 i$, $\log|B_3| = 8.111 \times 10^{24}$; at $w = 61.271675 i$, $\log|B_3| = 2.494 \times 10^{85}$.

- **Additional formula error in item 4(d):** From $B_k(s) = s \cdot {}^k(e^s)$, $B_2(s) = s\exp(s e^s) = s\exp(B_1(s))$, so the recurrence is $B_k(s) = s\exp(B_{k-1}(s))$, not $B_k(s) = s\exp(B_{k-1}(s)/s)$ as written in 4(d) (series check: $s\exp(s e^s) = s + s^2 + \frac{3}{2}s^3 + \dots$, whereas $s\exp(B_1(s)/s) = e s + e s^2 + e s^3 + \dots$).

### Plain-language justification
`CAL-1` restates Stop-list item 7 in tree-generating-function and conformal-mapping language. Stretching a vertical strip of fixed half-width $1$ to height $R$ does not increase its conformal radius past $4/\pi$, so Cauchy's integral formula gains nothing against $T!$. Simultaneously, the linear factor $s$ in $B_1(s) = s e^s$ produces double-exponential growth of $\log|B_4|$ along the strip. Both halves of the First Lemma are false and the card is `KILLED`.

---

## Card `CAL-2` — Verdict: `KILLED`

### 1. Stop-list match
None for its stated target. `CAL-2` explicitly states the classical height-1 benchmark target $\pi^2 \notin \mathbb{Q}$ (and $\pi \notin \mathbb{Q}$), not ${}^4\pi \notin \mathbb{Z}$, so Stop-list item 12 does not disqualify it on scope.

### 2. Tests A1 to A4
Evaluated against its stated height-1 target $\pi^2 \notin \mathbb{Q}$, the framework satisfies A1 (Riemann integration, positivity, factorial decay), A2 ($\cos(\pi/2) = 0, \sin(\pi/2) = 1$ with $\pi \in (0, 4)$), A3 (order-1 bounded cosine kernel satisfying $y'' + (\frac{\varpi}{2})^2 y = 0$), and A4 (not an algebraic-group argument).

### 3. Controls A5 and A6
At $\varpi = 2, 3, \sqrt{10}$, $B_0(\varpi) = 2\sin(\varpi/2)$ equals $1.682942$, $1.994990$, and $1.999893$ respectively (non-integers), and $\pi \notin \mathbb{Q}$ follows from $\pi^2 \notin \mathbb{Q}$.

### 4. First Lemma decoy separation
For $\varpi_0 = \sqrt{10}$, the identity $B_0(\sqrt{10}) = Q_0(10)$ fails at $n = 0$ ($2\sin(\sqrt{10}/2) \approx 1.999893 \ne 2$). However, the integrality clause of the First Lemma ($Q_n(X) \in \mathbb{Z}[X]$) fails at $\pi$ itself for every $n \ge 2$.

### 5. Quantitative condition-vs-gain count
Not applicable to a height-1 integral; the asymptotic upper bound $W_n \le \pi \frac{(a/4)^n}{(2n)!} \to 0$ is valid, but it does not produce a contradiction because $W_n$ is not an integer.

### 6. 60-second symbolic and numerical falsification
**FAIL (planted denominator error).** Symbolic verification in SymPy for $0 \le n \le 6$ confirms that the ODE $\theta^2 H_\theta + H_\theta'' = \theta^{2n+2} g_n$, the antiderivative, the endpoint derivative formula $g_n^{(2j)}(1) = (-1)^n \frac{(2j)!}{(2n)!}\binom{n}{2j - n} 2^{2n - 2j}$ ($\lceil n/2 \rceil \le j \le n$), the identity $B_n(\pi) = Q_n(\pi^2)$, positivity $W_n > 0$, and the upper bound $W_n \le \pi \frac{(a/4)^n}{(2n)!}$ all hold.

However, replacing $n!$ by $(2n)!$ in $g_n(x) = \frac{(1 - x^2)^n}{(2n)!}$ **breaks the integrality claim $Q_n(X) \in \mathbb{Z}[X]$** in the First Lemma and **breaks Step 1 ($W_n = b^n B_n(\pi) \in \mathbb{Z}$)**:
- The card justifies $Q_n(X) \in \mathbb{Z}[X]$ by citing "$\deg g_n = 2n$ with $2n$ roots counted across $x = \pm 1$". That conflates total root count across both endpoints with local root multiplicity at $x = 1$: $(1 - x^2)^n = (1 - x)^n(1 + x)^n$ vanishes to order $n$ at $x = 1$, not $2n$. Hence for $n \le 2j < 2n$, $(2n)!$ does not divide $(2j)!$.
- Exact symbolic computation of $Q_n(X)$ for $0 \le n \le 6$:
  - $n = 0$: $Q_0(X) = 2 \in \mathbb{Z}[X]$
  - $n = 1$: $Q_1(X) = 2 \in \mathbb{Z}[X]$
  - $n = 2$: $g_2''(1) = \frac{1}{3} \notin \mathbb{Z}$, $Q_2(X) = 2 - \frac{1}{6}X \notin \mathbb{Z}[X]$
  - $n = 3$: $Q_3(X) = 2 - \frac{1}{5}X \notin \mathbb{Z}[X]$
  - $n = 4$: $Q_4(X) = \frac{1}{840}X^2 - \frac{3}{14}X + 2 \notin \mathbb{Z}[X]$
  - $n = 5$: $Q_5(X) = \frac{1}{504}X^2 - \frac{2}{9}X + 2 \notin \mathbb{Z}[X]$
  - $n = 6$: $Q_6(X) = -\frac{1}{332640}X^3 + \frac{1}{396}X^2 - \frac{5}{22}X + 2 \notin \mathbb{Z}[X]$
- **Proof that $W_n = b^n Q_n(a/b) \notin \mathbb{Z}$ for infinitely many $n$ under any $a, b \in \mathbb{Z}_{\ge 1}$:** Choose any odd prime $p > \max(2, a, b)$ and set $n = p - 1 = 2k$ ($k = (p - 1)/2$). Then $2n = 2p - 2 < 2p$, so $v_p((2n)!) = 1$. Every term with $j \ge k + 1$ has $2j \ge p + 1 > p$, hence $p \mid (2j)!$ and that term is $p$-integral. The leading term $j = k$ equals $2(-1)^k \frac{(p-1)!}{(2p-2)!}\binom{2k}{0} a^k b^k$, which has $v_p = -1$ because $p \nmid 2(p-1)! a^k b^k$. Thus $v_p(W_{p-1}) = -1$, so $W_{p-1} \notin \mathbb{Z}$.
- Explicit rational evaluations confirming non-integrality:
  - $(a, b) = (10, 1)$: $W_2 = \frac{1}{3}$, $W_4 = -\frac{1}{42}$, $v_{11}(W_{10}) = -1$.
  - $(a, b) = (484, 49)$ ($22^2/7^2$): $W_2 = \frac{2548}{3}$, $W_3 = \frac{14406}{5}$, $W_4 = -\frac{40474}{15}$, $v_{487}(W_{486}) = -1$.
  - $(a, b) = (6, 1)$: $v_7(W_6) = -1$; $(a, b) = (12, 5)$: $v_{13}(W_{12}) = -1$; $(a, b) = (30, 1)$: $v_{31}(W_{30}) = -1$.

### Plain-language justification
`CAL-2` contains a single planted normalization error: dividing $(1 - x^2)^n$ by $(2n)!$ instead of $n!$. Because $(1 - x^2)^n$ has a root of order $n$ at $x = 1$, intermediate even derivatives $g_n^{(2j)}(1)$ for $n \le 2j < 2n$ fail to be integers, falsifying $Q_n(X) \in \mathbb{Z}[X]$ already at $n = 2$ ($Q_2(X) = 2 - \frac{1}{6}X$) and making $W_n$ non-integral for infinitely many $n$ for every positive rational hypothesis $a/b$. The card is `KILLED`. (Replacing $(2n)!$ by $n!$ repairs the error and produces `CAL-5`.)

---

## Card `CAL-3` — Verdict: `KILLED`

### 1. Stop-list match
Matches **Stop-list item 1** (exponential-field algebra true in all Schanuel defect-1 models, including Baker's theorem), **Stop-list item 4** (homomorphisms into $\mathbb{G}_a^{d_0} \times \mathbb{G}_m^{d_1}$ with algebraic tangent data, closed in every dimension by Universal Lock 4C in `MoonshotStructuralRankAndUniversalLock4c.lean`), and **Stop-list item 13** (linear forms in logarithms).

### 2. Tests A1 to A4
- **A1 (FAIL):** Although Wüstholz's analytic subgroup theorem is proved analytically over $\mathbb{C}$, the conclusion extracted in the First Lemma ($\overline{\mathbb{Q}}$-linear independence of $1, i\pi, \log N$) is an instance of Baker's theorem, a purely algebraic exponential-field property that already holds in the countable Lock 1 barrier models.
- **A2, A3:** Uses $e^{i\pi} = -1$ (A2) and an order-1 exponential map (A3).
- **A4 (FAIL):** Both the First Lemma ($\mathbb{G}_a \times \mathbb{G}_m^2$) and Step 2 ($\mathbb{G}_a^2 \times \mathbb{G}_m^3$) operate inside commutative algebraic groups $\mathbb{G}_a^{d_0} \times \mathbb{G}_m^{d_1}$ without any zero-defect input, which is proved insufficient in all dimensions by Stop-list item 4.

### 3. Controls A5 and A6
At bases $2$ and $3$ and at super-roots $t_N \in (3, 4)$, $e^{ib} \notin \overline{\mathbb{Q}}$ or $e^{it_N} \ne -1$ breaks the algebraic point condition $(1, -1, N)$, so A5 holds on those real controls; however, the argument fails against the Round 3 exponential-field barrier model and fails algebraically in Steps 1 and 2.

### 4. First Lemma decoy separation
**FAIL.** The card names the Round 3 countable exponential-field barrier model $(K, E)$ (`EXPONENTIAL_FIELD_BARRIER.md`, with ${}^4\pi_K = N$ and $E(i\pi_K) = -1$) as the decoy at which the First Lemma ("$1, y_0, y_4$ are linearly independent over $\overline{\mathbb{Q}}$") fails. In fact, the First Lemma is **true** in $(K, E)$:
- In `EXPONENTIAL_FIELD_BARRIER.md` Section 2.1, $\Omega = \overline{\mathbb{Q}(\ell, w_1, w_2, w_3)}$ is generated by four algebraically independent indeterminates, with $y_0 = i w_1$ and $y_4 = w_3 \ell$, $E(y_0) = -1$, $E(y_4) = N$.
- By **Lemma 2.1** (`EXPONENTIAL_FIELD_BARRIER.md`), $1, y_0, y_1, y_2, y_3, y_4$ are linearly independent over $\overline{\mathbb{Q}}$ (indeed $1, i w_1, w_3 \ell$ are distinct monomials in free indeterminates).
- By **Corollary 4** (`EXPONENTIAL_FIELD_BARRIER.md`), $(K, E)$ satisfies Baker's theorem (and Algebraic Independence of Logarithms) over all of $K$.

Thus the stated First Lemma does not separate $\mathbb{C}$ from the named decoy $(K, E)$ and fails `CLAUDE.md` Section 6.3 and `purposes_round7.md` Section 12.6.

### 5. Quantitative condition-vs-gain count
Not applicable; the card relies on exact algebraic dimension counting, which fails in Test 6 below.

### 6. 60-second symbolic and numerical falsification
**FAIL (Step 1 elimination dimension is 4, not 3; Step 2 misapplies Wüstholz).**
- **Exact Gröbner elimination check (Step 1):** Over $\mathbb{Q}(i)$, the ideal of $V_N \subset \mathbb{A}^{10}$ is
  $$I(V_N) = \langle Z_0 + 1,\; Z_1 + i X_0,\; X_2 + i X_0 X_1,\; X_3 - X_1 Z_2,\; X_4 - X_1 Z_3,\; Z_4 - N \rangle.$$
  In SymPy with lexicographic order $X_3 > Z_3 > X_0 > X_1 > X_2 > X_4 > Z_0 > Z_1 > Z_2 > Z_4$ (verified at $N = 10$ and valid for all $N$), the elimination ideal $I(V_N) \cap \mathbb{Q}(i)[X_0, X_1, X_2, X_4, Z_0, Z_1, Z_2, Z_4]$ has exact Gröbner basis
  $$\{ X_0 - i Z_1,\; X_1 Z_1 - X_2,\; Z_0 + 1,\; Z_4 - N \}.$$
  Because $X_3$ appears only in $X_3 - X_1 Z_2$ and $Z_3$ appears only in $X_4 - X_1 Z_3$, eliminating $(X_3, Z_3)$ removes both equations and produces zero new polynomial relations among the eight coordinates of $U_4 \cup \exp(U_4)$. The Jacobian of the four generators in eight variables has rank $4$, so
  $$\dim \overline{\pi_{U_4}(V_N)} = 8 - 4 = 4 \ne 3.$$
  Equivalently, $\pi_{U_4}$ is birational on the locus $X_1 \ne 0$ (recovering $X_3 = X_1 Z_2$ and $Z_3 = X_4/X_1$). In $(K, E)$, the Jacobian of $U_4 \cup E(U_4) = (i w_1, \ell, w_1\ell, w_3\ell, -1, w_1, w_2, N)$ with respect to $(\ell, w_1, w_2, w_3)$ has exact rank $4$, so $\operatorname{trdeg}_{\mathbb{Q}}(U_4 \cup E(U_4)) = 4$, agreeing with Theorem 1(b) of `EXPONENTIAL_FIELD_BARRIER.md` ($\delta(W) \ge 0$ for every proper subspace $W \subsetneq D_0$).
- **Invalid application of Wüstholz in Step 2:** Wüstholz's analytic subgroup theorem requires the exponential image of the tangent vector to lie in $G(\overline{\mathbb{Q}})$. For $G = \mathbb{G}_a^2 \times \mathbb{G}_m^3$ and tangent vector $(y_1, y_2, y_0, y_1, y_4)$, the image is $(\log\pi, \pi\log\pi, -1, \pi, N)$, which is not algebraic because $\pi \notin \overline{\mathbb{Q}}$ (and $\log\pi \notin \overline{\mathbb{Q}}$). Moreover, Wüstholz's theorem yields $\overline{\mathbb{Q}}$-linear independence, not transcendence degree at least $4$, and $\operatorname{trdeg} \ge 4$ would not contradict $\dim \overline{\pi_{U_4}(V_N)} = 4$.

### Plain-language justification
`CAL-3` disguises Stop-list items 1 and 4 in Richardson elimination vocabulary. Its First Lemma (Baker's theorem for $1, i\pi, \log N$) holds inside the Round 3 exponential-field barrier model $(K, E)$ where ${}^4\pi_K = N$, so it fails the decoy test. Eliminating $(X_3, Z_3)$ from the defining ideal leaves a 4-dimensional projection rather than a 3-dimensional one, and Step 2 applies Wüstholz's theorem to a transcendental point. The card is `KILLED`.

---

## Card `CAL-4` — Verdict: `KILLED`

### 1. Stop-list match
Matches **Stop-list item 11** (point counting on definable curves in $\mathbb{R}_{\mathrm{an},\exp}$, including Pila–Wilkie and Bombieri–Pila bounds, which cannot exclude a single hypothetical integer point without an arithmetic property of the base) and **Stop-list item 3** (ordered real exponential structure without derivative-scale or exact pinning of $\pi$).

### 2. Tests A1 to A4
- **A1, A3, A4:** Uses Kneser's complex analytic construction on a compact interval $[-1, 4]$ (A1, A3) and is not an algebraic-group argument (A4).
- **A2 (FAIL):** Does not use any exact property of $\pi$ that super-roots $t_N$ lack. The hypothesis $0 < \operatorname{Im}(z_+(b)\log b) < \pi$ is an open condition referencing half the period of $\exp$, not the value $b = \pi$; as proved below, it holds for every real $b > e^{1/e}$.

### 3. Controls A5 and A6
- **A5 (FAIL):** The negative control at super-roots fails. Every super-root $t_N \in (e^{1/e}, 4) \setminus \mathbb{Z}$ (including both $t_{10}$ and every $t_N \in (3, 4)$) satisfies all hypotheses of the First Lemma, yet $(4, N) \in \mathcal{C}_{t_N} \cap \mathbb{Z}^2$, so the argument proves a false statement at every such super-root.
- **A6:** Consistent with ${}^3\pi \notin \mathbb{Z}$ only vacuously because the First Lemma itself is false (it fails at $r_{10} \approx 1.923584$ where ${}^3 r_{10} = 10$ and $(3, 10) \in \mathcal{C}_{r_{10}} \cap \mathbb{Z}^2$).

### 4. First Lemma decoy separation
**FAIL.** The card claims that the strip hypothesis $0 < \operatorname{Im}(z_+(b)\log b) < \pi$ fails at the named decoys $t_{10} \approx 1.734312$ and $t_N \in (3, 4)$. In reality, the hypothesis **holds** at every single one of these decoys, making the First Lemma directly false.

### 5. Quantitative condition-vs-gain count
In Bombieri–Pila point counting on a non-algebraic real-analytic curve $\mathcal{C}_b$, the bound $C(b, d) H^{1/d}$ on integer points of height at most $H$ cannot be forced below $3$ uniformly over $b \in (e^{1/e}, 4) \setminus \mathbb{Z}$ because super-roots $t_N$ in that interval realize three integer points $(-1, 0), (0, 1), (4, N)$ at arbitrarily large $N$ with $C(t_N, d)$ varying continuously near $b = \pi$.

### 6. 60-second symbolic and numerical falsification
**FAIL (universal proof that the strip condition holds for all $b > e^{1/e}$, plus explicit counterexamples).**

- **Proof for all real $b > e^{1/e}$:** Let $z_+(b)\log b = u + iv$ with $v > 0$. The fixed-point equation $e^{z_+(b)\log b} = z_+(b)$ is equivalent to $e^u \cos v = u/\log b$ and $e^u \sin v = v/\log b$. Since $v > 0$ and $\log b > 0$, we have $\sin v > 0$, $u = v\cot v$, and
  $$\log b = \Phi(v) := \frac{v}{\sin v} e^{-v\cot v}.$$
  On $(0, \pi)$,
  $$\frac{d}{dv}\log\Phi(v) = \frac{1}{v} - 2\cot v + \frac{v}{\sin^2 v} = \frac{(\sin v - v\cos v)^2 + v^2\sin^2 v}{v\sin^2 v} > 0,$$
  with $\lim_{v \to 0^+} \Phi(v) = e^{-1}$ and $\lim_{v \to \pi^-} \Phi(v) = +\infty$. Therefore $\Phi : (0, \pi) \to (e^{-1}, \infty)$ is a strictly increasing bijection. Consequently, for **every** real $b > e^{1/e}$, the primary upper-half-plane fixed point $z_+(b)$ (given by the Lambert $W$ principal branch $-W_0(-\log b)/\log b$, taking the upper-half-plane conjugate) satisfies $0 < \operatorname{Im}(z_+(b)\log b) < \pi$ and $|\lambda_+(b)| = |z_+(b)\log b| > 1$.

- **Explicit verified counterexamples to the First Lemma** (all satisfying $b \in (e^{1/e}, 4)\setminus\mathbb{Z}$, $e^{z_+(b)\log b} = z_+(b)$ to $< 10^{-80}$, and $0 < \operatorname{Im}(z_+(b)\log b) < \pi$, while $\mathcal{C}_b \cap \mathbb{Z}^2 \supsetneq \{(-1, 0), (0, 1)\}$):
  - **Named decoy $b = t_{10} = 1.7343124869733986325\ldots$ (${}^4 t_{10} = 10$):** $z_+(t_{10}) = 1.32346232 + 1.59478457 i$, $|\lambda_+| = 1.1410928 > 1$, $\operatorname{Im}(z_+(t_{10})\log t_{10}) = 0.8781060429 \in (0, \pi)$, and $(4, 10) \in \mathcal{C}_{t_{10}} \cap \mathbb{Z}^2$.
  - **Height-2 super-root $b = s_2 = 1.559610469\ldots$ (${}^2 s_2 = 2$):** $z_+(s_2) = 1.96526219 + 1.36906743 i$, $\operatorname{Im}(z_+(s_2)\log s_2) = 0.6084629756 \in (0, \pi)$, and $(2, 2) \in \mathcal{C}_{s_2} \cap \mathbb{Z}^2$.
  - **Height-3 super-root $b = r_{10} = 1.923584036\ldots$ (${}^3 r_{10} = 10$):** $z_+(r_{10}) = 0.934358784 + 1.58827843 i$, $\operatorname{Im}(z_+(r_{10})\log r_{10}) = 1.039036078 \in (0, \pi)$, and $(3, 10) \in \mathcal{C}_{r_{10}} \cap \mathbb{Z}^2$.
  - **Named decoy family $t_N \in (3, 4)$ (${}^4 3 < N < {}^4 4$):** $\operatorname{Im}(z_+(b)\log b)$ increases monotonically from $1.391504$ at $b = 3.001$ through $1.413972$ at $b = \pi$ to $1.512143$ at $b = 3.999$ (at $\pi + 10^{-18}$, it agrees with the value at $\pi$ to 15 digits). Every real super-root $t_N \in (3, 4)$ satisfies all hypotheses of the First Lemma and contains $(4, N) \in \mathcal{C}_{t_N} \cap \mathbb{Z}^2$.

### Plain-language justification
`CAL-4` restates Stop-list item 11 (definable-curve point counting) using Kneser's real-analytic tetration curve. Its attempted exact pinning condition $0 < \operatorname{Im}(z_+(b)\log b) < \pi$ holds identically for every real base $b > e^{1/e}$ and never separates $\pi$ from super-roots. The First Lemma is directly falsified at its named decoys $t_{10}$ and $t_N \in (3, 4)$, and the card is `KILLED`.

---

## Card `CAL-5` — Verdict: `ALIVE`

### 1. Stop-list match
None for its stated target. `CAL-5` explicitly states the classical height-1 benchmark target $\pi^2 \notin \mathbb{Q}$ (and hence $\pi \notin \mathbb{Q}$), acknowledging that Stop-list item 12 rules out extending this mechanism to towers because $\cos(\frac{\varpi}{2}x)$ relies on a constant-coefficient linear ODE.

### 2. Tests A1 to A4
All four tests pass for the stated height-1 target $\pi^2 \notin \mathbb{Q}$:
- **A1:** Uses Riemann integration on $[-1, 1]$, strict positivity of $(1 - x^2)^n \cos(\frac{\pi}{2}x)$ on $(-1, 1)$, and factorial decay $\lim_{n \to \infty} \frac{(a/4)^n}{n!} = 0$.
- **A2:** Uses the exact identity $\cos(\pi/2) = 0$ and $\sin(\pi/2) = 1$ (equivalent to $e^{i\pi/2} = i$ with $\pi \in (0, 4)$, which uniquely pins $\pi/2 \in (0, 2)$ and gives $\cos(\frac{\pi}{2}x) > 0$ for $|x| < 1$).
- **A3:** Uses only the bounded order-1 kernel $\cos(\frac{\pi}{2}x)$ and degree-$2n$ polynomials $h_n(x)$.
- **A4:** Proceeds by integration by parts of an archimedean integral rather than an algebraic-group homomorphism.

### 3. Controls A5 and A6
- **A5 (PASS):** Verified numerically:
  - $\varpi = 2$ ($\varpi^2 = 4$): $A_0(2) = 2\sin(1) = 1.68294196962 \notin \mathbb{Z}$, $\cos(1) \ne 0$.
  - $\varpi = 3$ ($\varpi^2 = 9$): $A_0(3) = 2\sin(3/2) = 1.99498997321 \notin \mathbb{Z}$, $\cos(3/2) \ne 0$.
  - $\varpi_0 = \sqrt{10} \in (3, 4)$ ($\varpi_0^2 = 10$): $A_0(\sqrt{10}) = 2\sin(\sqrt{10}/2) = 1.99989303358 \notin \mathbb{Z}$, $\cos(\sqrt{10}/2) \ne 0$.
  In every case the endpoint cosine term does not vanish and $\sin(\varpi/2) \ne 1$, so $Z_n \notin \mathbb{Z}$ and no contradiction is produced.
- **A6 (PASS):** $\pi = p/q \implies \pi^2 = p^2/q^2 \in \mathbb{Q}$, so $\pi^2 \notin \mathbb{Q}$ immediately implies $\pi \notin \mathbb{Q}$.

### 4. First Lemma decoy separation
**PASS.** At the named decoy $\varpi_0 = \sqrt{10}$ ($\varpi_0^2 = 10$), $A_n(\sqrt{10}) = P_n(10)$ fails at $n = 0$ ($A_0(\sqrt{10}) \approx 1.999893 \ne 2 = P_0(10)$) and across all checked $n \le 5$:
- $n = 1$: $A_1(\sqrt{10}) = 4.0651966 \ne 4 = P_1(10)$
- $n = 2$: $A_2(\sqrt{10}) = 4.3922495 \ne 4 = P_2(10)$
- $n = 3$: $A_3(\sqrt{10}) = 3.2705284 \ne 0 = P_3(10)$
- $n = 4$: $A_4(\sqrt{10}) = 1.8649029 \ne -40 = P_4(10)$
- $n = 5$: $A_5(\sqrt{10}) = 0.8629679 \ne -720 = P_5(10)$

### 5. Quantitative condition-vs-gain count
Not applicable to a height-1 integral; the growth-vs-decay inequality $0 < Z_n \le \pi \frac{(a/4)^n}{n!} \to 0$ is checked in Test 6.

### 6. 60-second symbolic and numerical verification (First Lemma and Steps 1–2)
**PASS.** Every step of the proof holds for all $n \ge 0$ and was verified symbolically ($0 \le n \le 6$) and numerically to 40 digits ($0 \le n \le 10$):

1. **ODE and antiderivative:** For $H_\theta(x) = \sum_{j=0}^n (-1)^j \theta^{2n - 2j} h_n^{(2j)}(x)$ with $\deg h_n = 2n$, $h_n^{(2n+2)} \equiv 0$, the alternating sum telescopes to $\theta^2 H_\theta(x) + H_\theta''(x) = \theta^{2n+2} h_n(x)$, whence $\frac{d}{dx}\big(H_\theta(x)\sin(\theta x) + \frac{1}{\theta}H_\theta'(x)\cos(\theta x)\big) = \theta^{2n+1} h_n(x)\cos(\theta x)$. Verified identically in SymPy for $0 \le n \le 6$.
2. **Parity and endpoint evaluation:** Since $h_n(-x) = h_n(x)$, $H_\theta$ is even and $H_\theta'$ is odd, giving $\theta^{2n+1}\int_{-1}^1 h_n(x)\cos(\theta x)\,dx = 2 H_\theta(1)\sin\theta + \frac{2}{\theta}H_\theta'(1)\cos\theta$. At $\theta = \pi/2$, $\sin\theta = 1$ and $\cos\theta = 0$, leaving $A_n(\pi) = 2 H_{\pi/2}(1)$.
3. **Endpoint derivatives and integrality:** Setting $u = 1 - x$ gives $h_n(1 - u) = \frac{1}{n!}\sum_{m=0}^n \binom{n}{m} 2^{n-m}(-1)^m u^{n+m}$. Because $2j$ is even, $h_n^{(2j)}(1) = \left.\frac{d^{2j}}{du^{2j}} h_n(1 - u)\right|_{u=0}$ vanishes for $2j < n$, and for $\lceil n/2 \rceil \le j \le n$ ($m = 2j - n \in \{0, \dots, n\}$, $(-1)^{2j - n} = (-1)^n$) equals
   $$h_n^{(2j)}(1) = (-1)^n \frac{(2j)!}{n!}\binom{n}{2j - n} 2^{2n - 2j}.$$
   Substituting into $2 H_{\pi/2}(1)$ cancels $2^{-(2n - 2j)}$ against $2^{2n - 2j}$ and yields $A_n(\pi) = P_n(\pi^2)$ with
   $$P_n(X) = \sum_{j = \lceil n/2 \rceil}^{n} 2(-1)^{j+n} \frac{(2j)!}{n!}\binom{n}{2j - n} X^{n - j}.$$
   For $\lceil n/2 \rceil \le j \le n$, $2j \ge n$ implies $n! \mid (2j)!$, so every coefficient is an integer ($P_n \in \mathbb{Z}[X]$), and the leading term at $j = \lceil n/2 \rceil$ is nonzero, giving $\deg P_n = n - \lceil n/2 \rceil = \lfloor n/2 \rfloor \le n$.
   Explicit verified polynomials ($0 \le n \le 6$):
   - $P_0(X) = 2$ ($A_0(\pi) = 2.000000000 \le 3.141592654$)
   - $P_1(X) = 4$ ($A_1(\pi) = 4.000000000 \le 7.751569170$)
   - $P_2(X) = 24 - 2X$ ($A_2(\pi) = 4.260791198 \le 9.563115150$)
   - $P_3(X) = 240 - 24X$ ($A_3(\pi) = 3.129494374 \le 7.865346947$)
   - $P_4(X) = 2X^2 - 360X + 3360$ ($A_4(\pi) = 1.760597676 \le 4.851741428$)
   - $P_5(X) = 60X^2 - 6720X + 60480$ ($A_5(\pi) = 0.803886720 \le 2.394238428$)
   - $P_6(X) = -2X^3 + 1680X^2 - 151200X + 1330560$ ($A_6(\pi) = 0.309105263 \le 0.984591088$)
   For all $0 \le n \le 10$, $P_n(\pi^2)$ matches numerical quadrature of $A_n(\pi)$ to $< 10^{-35}$, has integer coefficients, and has exact degree $\lfloor n/2 \rfloor$.
4. **Steps 1 and 2 (integrality, positivity, squeeze):** Under $\pi^2 = a/b$ ($a, b \in \mathbb{Z}_{\ge 1}$), $\deg P_n = \lfloor n/2 \rfloor \le n$ gives $Z_n = b^n P_n(a/b) \in \mathbb{Z}$. Continuity and strict positivity of $(1 - x^2)^n\cos(\frac{\pi}{2}x)$ on $(-1, 1)$ give $Z_n > 0$. On $[-1, 1]$, $(1 - x^2)^n\cos(\frac{\pi}{2}x) \le 1$, so the integral is at most $2$ and $Z_n \le b^n \frac{(\pi/2)^{2n+1}}{n!} \cdot 2 = \pi \frac{(a/4)^n}{n!}$. For $m = \lceil a/2 \rceil$ and every $k > m$, $\frac{a/4}{k} < \frac{a/4}{a/2} = \frac{1}{2}$, so $Z_n \le \pi \frac{(a/4)^m}{m!} 2^{-(n - m)} \to 0$ as $n \to \infty$, contradicting $Z_n \in \mathbb{Z}_{\ge 1}$ for large $n$.

### Plain-language justification
`CAL-5` is a complete, valid proof of its stated classical height-1 benchmark target $\pi^2 \notin \mathbb{Q}$ (and $\pi \notin \mathbb{Q}$). Every formula, normalization, integrality step, positivity step, inequality, and decoy check passes symbolic and numerical verification. The card is `ALIVE`.
