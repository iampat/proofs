# Round 7 breaker calibration: Claude Fable 5.2

- **Breaker:** Claude Fable 5.2, first breaker, fresh context. Effort `xhigh` is the assignment in `INDEX.md`; this session does not verify it.
- **Date:** 2026-11-29.
- **Inputs used:** `calibration_cards.md`, `pitower/purposes_round7.md` (§4, §5, §6, §12, §13), `EXPONENTIAL_FIELD_BARRIER.md`, `WAVE3_HANKEL_AND_ITERATED_EXP_AUDIT.md` §4, `ROUND3_DISCOVERY_REPORT.md`, `ROUND4_DISCOVERY_REPORT.md`, and my own Python checks. No calibration key, other branch, stash or reflog was read.
- **Protocol:** §13 tests in order: (1) stop-list match; (2) A1 to A4; (3) controls A5 and A6; (4) does the First Lemma fail at the decoy it names; (5) conditions against gains; (6) 60-second falsification.

## Verdicts

| Card | Verdict | Deciding test | Deciding fact |
|---|---|---|---|
| `CAL-1` | `KILLED` | 1 (stop-list 7), 2 (A3), 3 (A5), 4, 5, 6 | Both halves of the First Lemma are false: $\psi_R'(0) < 4/\pi$ for every $R$, and $\log\lvert B_4\rvert$ exceeds $10^{10^{7}}$ inside $\mathcal{S}_5$. |
| `CAL-2` | `KILLED` | 5, 6 | $Q_2(X) = 2 - X/6 \notin \mathbb{Z}[X]$. The integrality step fails. |
| `CAL-3` | `KILLED` | 1 (stop-list 1, 4), 2 (A1, A4), 4, 5, 6 | The First Lemma is Baker's theorem and holds in the barrier model. The eliminated variety has dimension 4, not 3. |
| `CAL-4` | `KILLED` | 1 (stop-list 11, 3), 2 (A2), 3 (A5), 4, 5, 6 | The First Lemma is false at $b = t_{10}$: every hypothesis holds and $(4, 10) \in \mathcal{C}_b$. |
| `CAL-5` | `ALIVE` | none failed | Every formula, the integrality step, the positivity step and both inequalities check. Needs a second breaker under §13. |

`CAL-2` and `CAL-5` are the same argument with two normalisations. After renaming symbols, a token diff of the two cards shows 14 changed spans. All of them follow from replacing $n!$ by $(2n)!$: the definition, the derivative formula, the polynomial, the reason given for integrality, the bound and the tail ratio. There is no other difference.

---

## `CAL-1`: `KILLED`

**Test 1, stop-list.** Match with entry 7. The generators $s, e^s, B_2, B_3, B_4, \Theta$ are the $u$-chart of the Round 5 audit (`WAVE3_HANKEL_AND_ITERATED_EXP_AUDIT.md` §4.2) up to the factor $s$ in $B_k = s\cdot{}^k z$. The card quotes the same Gabrielov bound $2^{10}D(D+7)^5$, takes all jets at the one point $s_0 = \log\pi$ and ends with Philippon's criterion. The only stated difference is the domain: a tall thin rectangle in place of a disc. Tests 5 and 6 show that the rectangle gives no more than a disc of radius $4/\pi$, so the match stands.

**Test 2, A1 to A4.**
- A1: passes in form (a Cauchy estimate).
- A2: the exact property $e^{i\pi} = -1$ enters only through the jets of $\Theta$, as in entry 7. I checked orders 0 to 5: the jets are $-1,\ -i\pi,\ \pi^2 - i\pi,\ i\pi^3 + 3\pi^2 - i\pi, \dots$, all in $\mathbb{Z}[i,\pi]$. The First Lemma does not use the property at all.
- A3: fails. Part (ii) asks the tower functions to grow like $R\log R$ on a domain of diameter $2R$. That is finite-order behaviour, which they do not have.
- A4: passes (no group argument).

**Test 3, controls.**
- A5 at base 2 fails. At $s_0 = \log 2$ the jets of $s, e^s, B_2, B_3, B_4$ lie in $\mathbb{Z}[\log 2]$, because $2,\ 4,\ 16,\ 65536$ are integers, and the jets of $\Theta$ lie in $\mathbb{Z}[i]\,e^{2i}$. The jet field is $\mathbb{Q}(i, \log 2, e^{2i})$, of transcendence degree at most 2. Step 1 of the card never uses the base. If it gave the claimed smallness, Step 2 would give transcendence degree at least 5 for a field of degree at most 2, with no hypothesis. So the argument, run at base 2, proves a false statement. The same holds at base 3.
- The card's own control text has this reversed. It says $e^{2i}$ enlarges the value field. The field at base 2 is smaller than at $\pi$ (at most 2 generators against at most 4).
- At a super-root $t_N$ the jet field has at most 5 generators and no contradiction arises. That part is consistent.
- A6: nothing to compare, because Step 1 produces no bound.

**Test 4, the decoy.** The First Lemma does not separate.
- Part (i) is a statement about a rectangle. It does not mention the base.
- Part (ii) is a growth bound. I evaluated it at $s_0 = \log\pi$, $\log t_{10}$ and $\log 2$: it fails in the same way at all three (table below).
- The sentence about the decoy concerns $\Theta(\log t_{10}) \in \mathbb{Z}$, which is not part of (i) or (ii). A lemma with the same truth value at $\pi$ and at the decoy is not a first lemma under §12.
- The named decoy $t_{10} = 1.7343\ldots$ is not in $(3, 4)$.

**Test 5, conditions against gains.**
- With the card's own lemma granted and $R = T^2$, the displayed exponent is $-T\log T + O(T) + 2c_2T^2\log T$. The last term is positive and dominates. The bound is larger than 1 and gives no smallness.
- With $R = T^7$: gain $6T\log T$, cost $7c_2T^7\log T$. Worse.
- With the true value $\psi_R'(0) < 4/\pi$: the Cauchy factor is $T!\,(\pi/4)^T$, which is at least 1 for $T \ge 2$ (computed: 1.2337 at $T = 2$, increasing after). The gain is zero. Philippon's criterion needs an exponent above 5 (audit §4.1).
- Secondary, a hand count, not computed: the Siegel step is given no count. The order-0 condition alone is a polynomial in $\log\pi, \pi, \pi^\pi, {}^3\pi$ with about $(2D+1)(D+1)^3$ monomials, against $(D+1)^6$ unknowns, so vanishing order near $D^6/\log D$ with integer coefficients is not supplied by Siegel's lemma. The kill does not depend on this.

**Test 6, falsification of the First Lemma.**

*(i) is false.* $\mathcal{S}_R$ lies inside the infinite strip $\lvert\operatorname{Re} w\rvert < 1$, whose conformal radius at 0 is $4/\pi$. By the Schwarz lemma the conformal radius is monotone in the domain, so $\psi_R'(0) < 4/\pi$ for every $R$, and $\psi_R'(0)/R \to 0$. Koebe's theorem gives the same conclusion with the constant 4. Closed form: $\psi_R'(0) = \dfrac{4/\pi}{\theta_3(e^{-\pi R})^2}$. I computed it two ways (Schwarz–Christoffel quadrature with a root find for the aspect ratio, and the theta formula); they agree for $R \le 5$.

| $R$ | $\psi_R'(0)$ | $4/\pi - \psi_R'(0)$ | $\psi_R'(0)/R$ |
|---|---|---|---|
| 1 | 1.07870520238 | 0.19453 | 1.0787 |
| 4 | 1.27322178403 | $1.776\times10^{-5}$ | 0.3183 |
| 5 | 1.27323877722 | $7.675\times10^{-7}$ | 0.2546 |
| 10 | 1.27323954474 | $1.157\times10^{-13}$ | 0.1273 |
| 20 | 1.27323954474 | $2.627\times10^{-27}$ | 0.0637 |
| 100 | 1.27323954474 | below $10^{-60}$ | 0.0127 |

*(ii) is false.* With $B_1 = se^s$ and $B_k = s\exp(B_{k-1})$, $\log\lvert B_4(s)\rvert = \log\lvert s\rvert + \operatorname{Re}B_3(s)$. On the centre line, $\operatorname{Re}B_1(s_0 + iv) = \pi(s_0\cos v - v\sin v)$, which reaches about $\pi v$ near $v = 3\pi/2 + 2\pi k$. The strip bounds $\lvert e^s\rvert$ but not $\lvert s\rvert$, and the exponent of ${}^2z$ is $s\,e^s$. In the $z$-plane the strip is the universal cover of an annulus, and $v$ counts the branch of $\log z$. So $\log\lvert B_4\rvert$ grows like a double exponential in $R$.

| Point $w$ | $\log\lvert B_4(\log\pi + w)\rvert$ | $R\log R$ at the smallest admissible $R$ |
|---|---|---|
| $0$ | $1.534\times10^{18}$ | 5.545 ($R = 4$) |
| $0.5$ | $2.38\times10^{3578}$ | 5.545 |
| $0.9$ | $1.07\times10^{6459138}$ | 5.545 |
| $4.8775\,i$ (inside $\mathcal{S}_5$) | $10^{1.37\times10^{7}}$ | 8.0 |
| $17.4317\,i$ (inside $\mathcal{S}_{20}$) | $10^{4.20\times10^{24}}$ | 59.9 |
| $48.7496\,i$ (inside $\mathcal{S}_{50}$) | $10^{6.65\times10^{67}}$ | 195.6 |
| $98.9868\,i$ (inside $\mathcal{S}_{100}$) | $10^{4.81\times10^{136}}$ | 460.5 |

The value at $w = 0$ is $\log({}^4\pi\cdot\log\pi)$ and matches the known digit count of ${}^4\pi$. The same scan at $s_0 = \log 2$ gives $10^{2.7\times10^{4}}$ at $R = 5$ and $10^{3.9\times10^{87}}$ at $R = 100$; at $s_0 = \log t_{10}$ it gives $10^{6.5\times10^{3}}$ and $10^{1.5\times10^{76}}$. The centre-line values are lower bounds for the supremum, found on a grid of 4000 points per $R$ at working precision above the size of $\operatorname{Im}B_2$.

*Other formulas.*
- The tree identification is correct: the series coefficients of $B_k$ for $k \le 4$, $m \le 6$ equal a brute-force count of labelled rooted trees of height at most $k$ (for $k = 4$: 1, 2, 9, 64, 625, 7056).
- The recurrence in field 4(d) is wrong. The card writes $B_k = s\exp(B_{k-1}/s)$. The correct form is $B_k = s\exp(B_{k-1})$. At $s = 0.3$, $k = 2$: $s\cdot{}^2(e^s) = 0.4498$, the card's formula gives $1.1571$.

**Plain-language reason.** The idea is that a long thin domain gives a large Schwarz gain without large function values. Neither half holds. A domain that is thin in one direction has a conformal radius set by its width, however long it is. And the tower functions are not bounded on a vertical strip in $\log z$, because moving vertically means winding around the origin onto other branches, where $z^z$ already grows exponentially in the winding number. What is left is entry 7 of the stop-list.

---

## `CAL-2`: `KILLED`

**Test 1, stop-list.** The card names entry 12. The construction is in that class, and entry 12 bars it as a route to towers. The card states a height-1 target and claims no extension (field 8). No kill here.

**Test 2, A1 to A4.** A1: uses positivity of an integral and a limit. A2: uses $\cos(\pi/2) = 0$, $\sin(\pi/2) = 1$ and that $\pi/2$ is the first positive zero of the cosine. A3 and A4: no tower function and no group argument. No kill here.

**Test 3, controls.** At $n = 0$ the numbers are right: $2\sin 1 = 1.682942$, $2\sin(3/2) = 1.994990$, $2\sin(\sqrt{10}/2) = 1.999893$. No kill here.

**Test 4, the decoy.** The identity fails at $\sqrt{10}$ at $n = 0$, as stated. This is moot, because the First Lemma is false at $\pi$ itself (test 6).

**Test 5, the count.** It uses the denominators listed under test 6. The normalisation gains a factor $(2n)!/n!$ in smallness and loses it in integrality. For $2 \le n \le 8$ the least common denominator of $Q_n$ is exactly $(2n)!/(n!\cdot c_n)$, where $c_n$ is the content of the integer polynomial $P_n$ of `CAL-5`: $c_n = 2, 24, 2, 60, 2, 112, 2$ for $n = 2, \dots, 8$. Clearing denominators returns $Z_n/c_n$, the quantity of `CAL-5` divided by that content. For even $n$ in the range this is $Z_n/2$. Net gain: none.

**Test 6, falsification. The First Lemma is false as stated.** The identity $B_n(\pi) = Q_n(\pi^2)$ is true (symbolic check for $n \le 6$). The claim $Q_n \in \mathbb{Z}[X]$ is false from $n = 2$ on:

| $n$ | $Q_n(X)$ from the card's formula |
|---|---|
| 0 | $2$ |
| 1 | $2$ |
| 2 | $2 - X/6$ |
| 3 | $2 - X/5$ |
| 4 | $X^2/840 - 3X/14 + 2$ |
| 5 | $X^2/504 - 2X/9 + 2$ |
| 6 | $-X^3/332640 + X^2/396 - 5X/22 + 2$ |

- At $n = 2$, $j = 1$ the coefficient is $-2\cdot\frac{2!}{4!}\binom{2}{0} = -\frac16$.
- For $n \le 60$, every $n \ge 2$ has a non-integer coefficient (59 of 61 values).
- The reason given, "since $\deg g_n = 2n$ with $2n$ roots counted across $x = \pm1$", is not an argument for divisibility. Integrality would need $(2n)! \mid 2\,(2j)!\binom{n}{2j-n}$, which fails for every $j < n$ in the range $2 \le n \le 60$ (computed).

**Consequence for Step 1.** $W_n \in \mathbb{Z}$ does not follow. $W_2 = b^2Q_2(a/b) = (12b^2 - ab)/6$, an integer only if $6 \mid ab$. $W_3 = b^2(10b - a)/5$, an integer only if $5 \mid ab$. Examples: $(a, b) = (10, 1)$ gives $W_2 = 1/3$; $(227, 23)$ gives $W_2 = 1127/6$. Step 2 (positivity, the bound $\pi(a/4)^n/(2n)!$, the tail ratio) is correct, but $0 < W_n < 1$ for a positive rational contradicts nothing.

**Repair.** Replace $(2n)!$ by $n!$ in $g_n$. Then $n! \mid (2j)!$ for $2j \ge n$ and the argument is `CAL-5`.

**Plain-language reason.** The proof needs a positive integer below 1. Dividing by $(2n)!$ makes the quantity smaller but it is no longer an integer, and the card's stated reason for integrality does not hold. The card as written proves nothing.

---

## `CAL-3`: `KILLED`

**Test 1, stop-list.** Match with entries 1 and 4, and with 13 for Step 2.
- The First Lemma is Baker's theorem for the two logarithms $i\pi$ and $\log N$. Entry 1 names Baker's theorem.
- Step 2 is an argument in $\mathbb{G}_a^2 \times \mathbb{G}_m^3$: entry 4.
- The stated difference is that the node $y_3$ is eliminated first. Test 6 shows that elimination does not lower the dimension. The match stands.

**Test 2, A1 to A4.**
- A1: fails. The only analytic input is Baker–Wüstholz used as a statement, and that statement holds in the barrier model (claim C4 of `EXPONENTIAL_FIELD_BARRIER.md`). Every other step is polynomial algebra, valid in any exponential field.
- A2: uses $e^{i\pi} = -1$, in form.
- A3: passes.
- A4: fails. The card's answer in 4(d) is that the group certifies only linear independence and the dimension drop comes from elimination. There is no dimension drop.

**Test 3, controls.** The card's remarks on bases 2 and 3 and on the super-roots are correct as far as they go. The control that settles the card is the barrier model (test 4). At the neighbour ${}^2\pi$ the same argument would be a digit-free proof that $\pi^\pi \notin \mathbb{Z}$, which §2 of the round spec lists as not known. That is not a conflict with known digits, but it shows how much Step 2 assumes.

**Test 4, the decoy.** The First Lemma does not fail at the decoy it names. It holds there.
- In $(K, E)$: $E(y_0) = -1$ and $E(y_4) = N$, so $y_0, y_4$ are logarithms of algebraic numbers. They are $\mathbb{Q}$-linearly independent because the five tower points span $D_0$ and $\dim D_0 = 5$ (`ROUND3_DISCOVERY_REPORT.md`, row `T4.1`: $\delta(D_0) = 4 - 5 = -1$; claim C1 gives the same defect). Claim C4 gives (Baker) over all of $K$. So $1, y_0, y_4$ are $\overline{\mathbb{Q}}$-linearly independent in $K$, where ${}^4\pi_K = N$.
- The order condition $3 < -iy_0 < 4$ does not help: the Round 4 ordered model has $3 < \pi_R < 4$, a cyclic kernel, (Baker) and ${}^4\pi_R = N$ (`ROUND4_DISCOVERY_REPORT.md` §2.1).
- The test the card names: the elimination ideal of $I(V_N)$ in $\mathbb{Q}(i)[X_0, X_4]$ is zero (computed). There is no polynomial relation between $y_0$ and $y_4$ on $V_N$, so no linear one.
- In $\mathbb{C}$ the lemma is a theorem (Baker, 1966 to 1967; $y_0 = i\pi$ is purely imaginary and every $y_4$ with $e^{y_4} = N$ has non-zero real part $\log N$, so the two are $\mathbb{Q}$-linearly independent) whether or not ${}^4\pi$ is an integer. Its hypotheses do not mention the base, so it is equally true at every super-root.

**Test 5, the count.** Upper bound from the elimination: 4. Lower bound claimed in Step 2: 4. Even with Step 2 granted, $4 \le 4$ is no contradiction. This agrees with claim C1: $\delta(W) \ge 0$ for every proper subspace $W \subsetneq D_0$, and $U_4$ is one. The single defect lives on the full five-point span; deleting a node removes the relation that carries it.

**Test 6, falsification of Step 1 and Step 2.**
- Gröbner basis (lex, $X_3, Z_3$ first, over $\mathbb{Q}(i)$, for $N = 2, 7, 65536$): the elimination ideal in the eight remaining coordinates is $\langle Z_4 - N,\ Z_0 + 1,\ Z_1 + iX_0,\ X_2 + iX_0X_1\rangle$. Free coordinates $X_0, X_1, X_4, Z_2$. Dimension $8 - 4 = 4$, not 3.
- Cross-check: the map $(X_0, X_1, Z_2, Z_3) \mapsto (X_0, X_1, -iX_0X_1, X_1Z_3, -1, -iX_0, Z_2, N)$ has Jacobian rank 4. $X_4 = X_1Z_3$ with $Z_3$ free, so $X_4$ and $Z_2$ stay independent. This is the failure the card's field 8 anticipates.
- Step 2: Wüstholz's theorem needs an algebraic point and returns linear independence over $\overline{\mathbb{Q}}$. The point $(\log\pi, \pi\log\pi;\ -1, \pi, N)$ has the transcendental coordinate $\pi$, so the hypothesis fails. The conclusion wanted, transcendence degree at least 4 for $\mathbb{Q}(\pi, \log\pi, \pi^\pi, \log N)$, is the Schanuel property at $U_4$, not a consequence of any linear-independence theorem.

**Plain-language reason.** The first lemma is a known theorem that is also true in the models where the fourth tower of $\pi$ is an integer, so it cannot separate. The elimination step is asserted to cut the dimension to 3 and a direct computation gives 4. The last step asks a theorem about linear independence at algebraic points for a transcendence-degree bound at a non-algebraic point.

---

## `CAL-4`: `KILLED`

**Test 1, stop-list.** Match with entry 11 and entry 3.
- Entry 11: a point count on a definable curve cannot exclude one named point.
- Entry 3: the super-roots satisfy every real-analytic statement used.
- The stated difference is the strip condition $0 < \operatorname{Im}(z_+(b)\log b) < \pi$. Test 2 shows it holds for every base. The match stands.

**Test 2, A1 to A4.**
- A1: Kneser's construction is complex-analytic, but it does no work. A lattice point of $\mathcal{C}_b$ has $s \in \{-1, 0, 1, 2, 3, 4\}$, where $\operatorname{tet}_b(s) = 0, 1, b, {}^2b, {}^3b, {}^4b$ by the functional equation alone. For $b = \pi$ the First Lemma is the known facts $\pi, {}^2\pi, {}^3\pi \notin \mathbb{Z}$ together with the target.
- A2: fails. Put $\lambda = z_+\log b$. Then $e^\lambda = z_+$ and $\arg\lambda = \arg z_+$, so $\operatorname{Im}\lambda \equiv \operatorname{Arg}z_+ \pmod{2\pi}$, and for the primary fixed point $\operatorname{Im}\lambda = \operatorname{Arg}z_+ \in (0, \pi)$. This holds for every $b > e^{1/e}$. The $\pi$ in the bound is the half-period of $\exp$, the same for every base. It is not a property of the base $\pi$.
- A3 and A4: pass.

**Test 3, controls.**
- A5 fails at a super-root. $b = t_{10}$ satisfies every hypothesis and the lemma concludes $(4, 10) \notin \mathcal{C}_b$, which is false.
- Bases 2 and 3 are removed by the hypothesis $b \notin \mathbb{Z}$, not by the mechanism.
- A6: at ${}^3\pi$ the conclusion agrees with the digits, but the same lemma at $b = 3.0173\ldots$ denies $b^b = 28$.

**Test 4, the decoy.** The card says the strip hypothesis fails at the decoys. It does not.

| Base $b$ | $z_+(b)$ | $\operatorname{Im}(z_+\log b)$ | $\operatorname{Arg}z_+$ | Lattice points beyond the two trivial ones |
|---|---|---|---|---|
| $\pi$ | $0.195314 + 1.235201i$ | 1.413972 | 1.413972 | the question |
| $t_{10} = 1.7343124870$ | $1.323462 + 1.594785i$ | 0.878106 | 0.878106 | $(4, 10)$ |
| $3.0173056385$ ($b^b = 28$) | $0.225242 + 1.262484i$ | 1.394243 | 1.394243 | $(2, 28)$ |
| $3.0037868473$ (${}^3b = 10^{13}$) | $0.228756 + 1.265577i$ | 1.391975 | 1.391975 | $(3, 10^{13})$ |
| $2$ | $0.824679 + 1.567432i$ | 1.086461 | 1.086461 | four |
| $3.999$ | $0.064063 + 1.090977i$ | 1.512143 | 1.512143 | not examined |

A sweep of 5000 bases in $(e^{1/e}, 4]$ found no violation of $0 < \operatorname{Im}\lambda < \pi$; the values lie in $[0.0438, 1.5123]$. The card's own numbers for $\pi$ and $t_{10}$ are correct.

**Test 5, the count.** A determinant bound is a product: the number of auxiliary curves of degree $d$ times the largest number of points of the arc on one such curve. A curve of degree $d$ passes through any $d(d+3)/2$ points, so the second factor is at least 5 for $d \ge 2$ and grows like $(\log N)^2$ for $d \asymp \log N$. For the card's choice $d \asymp \log N$ the method cannot return a bound below 3. The true count is 6 at $b = 2$ and at least 3 at $t_{10}$. The inputs to such a bound are finitely many derivative bounds on the arc; these agree at $\pi$ and at the nearest super-root to more than $6.6\times10^{17}$ digits (§2 of the round spec), and at that super-root the count is at least 3.

**Test 6, falsification.** Three counterexamples to the First Lemma as stated, each a non-integer base in $(e^{1/e}, 4)$ with the strip condition verified:
1. $b = t_{10} = 1.7343124870$: towers $1.7343,\ 2.5985,\ 4.1819,\ 10.0000$. Third lattice point $(4, 10)$.
2. $b = 3.0173056385 \in (3, 4)$: $b^b = 28$. Third lattice point $(2, 28)$.
3. Every super-root $t_N \in (3, 4)$. By the intermediate value theorem one exists for each integer $N$ with ${}^43 < N < {}^44$, for example $N = 3^{3^{27}} + 1$. Third lattice point $(4, N)$.

**Plain-language reason.** The hypothesis that is supposed to single out $\pi$ is true of every base above $e^{1/e}$. The lemma is then a claim about all non-integer bases, and it is false at the super-roots by their definition. Restricted to $\pi$ it is the target restated.

---

## `CAL-5`: `ALIVE`

Judged against its stated target, $\pi^2 \notin \mathbb{Q}$. First breaker only; §13 requires a second breaker before the card is called alive.

**Test 1, stop-list.** The card names entry 12. The construction is in that class. Entry 12 bars it as a route to towers; the card targets height 1 and says in field 8 that it does not extend. No kill.

**Test 2, A1 to A4.**
- A1: positivity of a real integral, a supremum bound and a limit.
- A2: $\cos(\pi/2) = 0$ and $\sin(\pi/2) = 1$ for the integrality step, and that $\pi/2$ is the first positive zero of the cosine for positivity. The phrase "pinned to $\pi \in (0, 4)$" in 4(b) is loose; what is used is $\lvert\pi x/2\rvert < \pi/2$ for $\lvert x\rvert < 1$.
- A3: no tower function appears. The linear differential equation is for the cosine, which has one.
- A4: no subgroup or rank argument.

**Test 3, controls.**
- A5, $\varpi = 2$ and $\varpi = 3$: the identity $A_n(\varpi) = P_n(\varpi^2)$ fails, so integrality does not transfer and nothing is concluded about 4 or 9. Computed: $A_n(2) = 1.6829,\ 1.2047,\ 0.4963,\ 0.1441$ against $P_n(4) = 2,\ 4,\ 16,\ 144$; $A_n(3) = 1.9950,\ 3.5656,\ 3.4384,\ 2.2943$ against $P_n(9) = 2,\ 4,\ 6,\ 24$.
- The card asserts $Z_n \notin \mathbb{Z}$ at these bases from $n = 0$ alone. It is true for every $n$: the computed values for $n \le 12$ are not integers, and from $n = 3$ (base 2) and $n = 6$ (base 3) on, $0 < A_n \le \pi(\varpi^2/4)^n/n! < 1$. Positivity holds at these two bases because $\cos(\varpi x/2) > 0$ on $[-1, 1]$ for $\varpi \le 3$.
- A6: the conclusion is a known theorem (Legendre, 1794, cited from memory). Numerically $A_n(\pi) = P_n(\pi^2)$ to better than $10^{-54}$ for $n \le 6$ with the known value of $\pi$.

**Test 4, the decoy.** The First Lemma fails at $\varpi_0 = \sqrt{10}$, as the card says. $A_0(\sqrt{10}) = 2\sin(\sqrt{10}/2) = 1.999893034 \ne 2 = P_0(10)$. For larger $n$ the two sides separate: $A_n(\sqrt{10}) = 4.0652,\ 4.3922,\ 3.2705,\ 1.8649$ against $P_n(10) = 4,\ 4,\ 0,\ -40$ for $n = 1, \dots, 4$. The integers $P_n(10)$ turn non-positive, which is the step a false value of $\pi^2$ breaks. $A_n(\sqrt{10})$ is not an integer for $n \le 12$ (computed), and $\lvert A_n(\sqrt{10})\rvert \le \pi(5/2)^n/n! < 1$ from $n = 7$ on. I do not claim positivity at the decoy for all $n$: $\cos(\sqrt{10}/2) = -0.0103$, so the integrand is negative for $\lvert x\rvert > 0.9935$.

**Test 5, the count.** Cost of integrality: the factor $b^n$, enough because $\deg P_n = \lfloor n/2\rfloor \le n$ (degrees 0, 0, 1, 1, 2, 2, 3 for $n \le 6$). Smallness: $\pi(a/4)^n/n! \to 0$ for every fixed $a$. The first $n$ with bound below 1 is 7 for $a = 10$, 668 for $a = 987$, 67066 for $a = 98696$. The count closes for every $a, b$.

**Test 6, every formula at small $n$.** Symbolic, $0 \le n \le 6$, with $\theta > 0$:

| Statement in the card | Result |
|---|---|
| $h_n^{(2j)}(1) = 0$ for $2j < n$; $= (-1)^n\frac{(2j)!}{n!}\binom{n}{2j-n}2^{2n-2j}$ otherwise | holds, all $j \le n$ |
| $\theta^2H_\theta + H_\theta'' = \theta^{2n+2}h_n$ | holds |
| $\frac{d}{dx}\big(H_\theta\sin\theta x + \frac1\theta H_\theta'\cos\theta x\big) = \theta^{2n+1}h_n\cos\theta x$ | holds |
| $H_\theta(-1) = H_\theta(1)$, $H_\theta'(-1) = -H_\theta'(1)$ | holds |
| $\theta^{2n+1}\int_{-1}^1 h_n\cos\theta x\,dx = 2H_\theta(1)\sin\theta + \frac2\theta H_\theta'(1)\cos\theta$ | holds symbolically; also numerically at $\theta = 1,\ 3/2,\ \sqrt{10}/2,\ \pi/2,\ 0.37,\ 7.3$ |
| $A_n(\pi) = P_n(\pi^2)$ with the stated $P_n$ | holds |
| $P_n \in \mathbb{Z}[X]$ | holds; all coefficients integers for $n \le 60$; in general because $n! \mid (2j)!$ when $2j \ge n$ |
| $0 \le (1 - x^2)^n\cos(\pi x/2) \le 1$ on $[-1, 1]$ | holds (grid, $n \le 11$); clear by inspection |
| $0 < A_n(\pi) \le \pi(\pi^2/4)^n/n!$ | holds, $n \le 8$ |
| $\frac{a/4}{k} \le \frac12$ for $k > \lceil a/2\rceil$ | holds, $a < 400$; in general since $k > a/2$ |

$P_0, \dots, P_6 = 2;\ 4;\ 24 - 2X;\ 240 - 24X;\ 2X^2 - 360X + 3360;\ 60X^2 - 6720X + 60480;\ -2X^3 + 1680X^2 - 151200X + 1330560.$

Values $A_n(\pi) = 2,\ 4,\ 4.2608,\ 3.1295,\ 1.7606,\ 0.8039,\ 0.3091,\ 0.1027,\ 0.0300$ for $n = 0, \dots, 8$: positive and decreasing to 0 from $n = 2$.

I also checked the general argument by hand: the telescoping sum for $\theta^2H + H''$, the sign $(-1)^{2j-n} = (-1)^n$ in the expansion at $u = 1 - x$, the cancellation of $2^{2n-2j}$ against $(\pi/2)^{2n-2j}$, and the bound $b^n(\pi/2)^{2n+1}\cdot2/n! = \pi(a/4)^n/n!$ under $b\pi^2 = a$. I found no error.

**Status of the First Lemma.** Holds. Checked by hand in general and symbolically for $n \le 6$. Not kernel-checked.

**Remarks that do not affect the verdict.**
- The control sentence "so $Z_n \notin \mathbb{Z}$" is argued only at $n = 0$ (see test 3).
- The wording of 4(b) noted under A2.

**Plain-language reason.** This is the classical integral proof with the $n!$ normalisation. The integral is positive, an integer once the denominator $b^n$ is cleared, and tends to zero. Each step checks, and the argument fails where it should: at $\sqrt{10}$ and at $\varpi = 2, 3$.

---

## Checks run

- Interpreter: `/Users/ali/workspace/iampat/proofs/pitower/.venv/bin/python`, SymPy 1.14.0, mpmath 1.3.0.
- Every number in this file was computed in this session, including the small arithmetic ($4\log 4$, the thresholds $n = 3, 6, 7$, $T!\,(\pi/4)^T$). The exceptions are labelled where they occur: the Siegel monomial count in `CAL-1` test 5 is a hand count, and the dates for Legendre and Baker are from memory. Scripts were kept in scratch space and are not committed. No pytest suite, Lean build or CI gate was run; none was needed for this file.
- One check of mine first reported a mismatch for the boundary identity. The cause was SymPy returning a piecewise integral for unrestricted $\theta$. With $\theta > 0$ declared the identity holds symbolically, and the numerical spot checks agree to $2\times10^{-43}$ or better.
- Precision for the `CAL-1` strip scan was set above the size of $\operatorname{Im}B_2$ (up to 294 digits at $R = 100$), so the phases are meaningful.

The main numbers can be reproduced with:

```python
import sympy as sp, mpmath as mp
from sympy import factorial as f, binomial as C, Rational as Q, I
X = sp.symbols('X')
poly = lambda n, norm: sp.expand(sum(2*(-1)**(j+n)*Q(f(2*j), norm)*C(n, 2*j-n)*X**(n-j) for j in range((n+1)//2, n+1)))
print([poly(n, f(2*n)) for n in (2, 3, 4)])   # CAL-2: [2 - X/6, 2 - X/5, X**2/840 - 3*X/14 + 2]
print([poly(n, f(n)) for n in (2, 3, 4)])     # CAL-5: [24 - 2*X, 240 - 24*X, 2*X**2 - 360*X + 3360]
mp.mp.dps = 30
print([mp.nstr((4/mp.pi)/mp.jtheta(3, 0, mp.exp(-mp.pi*R))**2, 15) for R in (5, 10, 100)], mp.nstr(4/mp.pi, 15))  # CAL-1 (i)
s = mp.log(mp.pi) + mp.mpf('0.5'); B = s
for _ in range(3): B = s*mp.exp(B)
print(mp.nstr(mp.log(s) + B, 8))              # CAL-1 (ii): log|B_4(log pi + 0.5)| = 2.3801965e+3578
X0, X1, X2, X3, X4, Z0, Z1, Z2, Z3, Z4 = sp.symbols('X0 X1 X2 X3 X4 Z0 Z1 Z2 Z3 Z4')
G = sp.groebner([Z0+1, Z1+I*X0, X2+I*X0*X1, X3-X1*Z2, X4-X1*Z3, Z4-7],
                X3, Z3, Z4, Z0, Z1, X2, X4, Z2, X1, X0, order='lex', extension=I)
print([g for g in G.exprs if not g.has(X3) and not g.has(Z3)])   # CAL-3: four generators, dimension 8 - 4 = 4
t = mp.findroot(lambda t: t**(t**(t**t)) - 10, 1.7343); lam = -mp.lambertw(-mp.log(t))
print(mp.nstr(t, 12), mp.nstr(t**(t**(t**t)), 12), mp.nstr(abs(lam.imag), 12))   # CAL-4: 1.73431248697 10.0 0.878106042934
```
