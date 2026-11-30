# Round 7, Lens L11: written kill

- **Lens:** L11, inside the transcendence toolbox with a named new ingredient (`purposes_round7.md` Section 7; `ROUND7_CRUX_BRIEF.md` Section 5).
- **Session:** Generation A, Claude Fable 5.2 (`xhigh`), blind to every other lens file and to the other-family L11 run.
- **Date:** 2026-11-30.
- **Outcome:** `KILL`. No idea card is offered.
- **Bearing:** `crux` (a direct attempt that died). It does not move the distance.
- **Evidence class:** `LLM-audited (unrefereed)` for every argument below. The numbers come from one script, [`fable_L11_counts.py`](fable_L11_counts.py), exact unless stated, with one implementation and no second method; they are not `certified computation` in the sense of oracle O4.
- **Sources read:** `CLAUDE.md` Sections 0 and 6.10; `purposes_round7.md` Part I and Section 12; `ROUND7_CRUX_BRIEF.md`; `WAVE3_HANKEL_AND_ITERATED_EXP_AUDIT.md` Section 4; `phase0_controls_benchmark.md` Section 5. No published statement is relied on beyond what the brief quotes. Facts used from memory are marked "(standard, not opened)" where they carry an argument. The descriptions of Nesterenko's proof (Sections 2, 3.2, 3.5), of Philippon's criterion (Sections 1, 3.2), of the method of Siegel and Shidlovskii and of Fel'dman's polynomials (6.2), and of arithmetic Gevrey series (6.3) are also from memory and were not opened.

---

## 0. Verdict

The open item of the Round 5 audit was: build an auxiliary polynomial that vanishes to high order at the arithmetic point $s = 0$ of the towers, evaluate it at $s = \log\pi$, and conclude through a criterion for algebraic independence, as Nesterenko does at the cusp. This construction cannot reach the crux. Reasons 1 and 2 carry the kill. Reasons 3 and 4 are counts of what the method delivers: they point the same way, but no lower bound is proved in them, and reason 4 concerns the five-function version.

1. **It does not see $\pi$.** The construction at $s = 0$ is the same for every base. Everything it uses at base $\pi$ is also available at base $2$ and base $3$, where the fourth tower is an integer. So it can prove nothing at $\log\pi$ that is false at $\log 2$, and at $\log 2$ the values generate a field of transcendence degree $1$ (Section 5).
2. **The sixth function cannot be added.** The function that carries $e^{i\pi} = -1$ is not arithmetic at $s = 0$. Normalising it there moves the transcendental $e^{i}$ to the evaluation point and removes the separation from super-roots. Replacing it by a function that is arithmetic at both points needs a constant from the value field, and such a function adds nothing to the vanishing order (Section 4, with a proof and exact ranks).
3. **The factorial denominators are paid in full.** The integers $n!\,[s^n]\,{}^k(e^s)$ are of size $n!$ up to a geometric factor. They enter the height of the auxiliary polynomial and the lower bound for its first coefficient. An order of vanishing $M$ costs about $M\log M$ and buys $M\log(R/\log\pi)$, and the growth of ${}^4(e^s)$ keeps $R$ within $10\%$ of $\log\pi$ until $M$ exceeds $10^{44}$. The gain is never more than $0.09\%$ of the cost (Section 3).
4. **Even the ideal count is short.** With five tower functions a Nesterenko-type count, granted every estimate, gives transcendence degree at least $4$. Under the hypothesis ${}^4\pi = N$ the field has transcendence degree at most $4$, so nothing is contradicted (Section 2).

Seven further ingredients from the toolbox were tested (Section 6). None changes the count. One of them gives a small lemma that may be reused: no change of chart makes $e^s$ and $e^{s e^s}$ both free of prime denominators.

The kill covers constructions whose interpolation data do not depend on the base. A construction whose data live at $\pi$ itself is stop-list entry 7. Section 8 says what is left outside both.

---

## 1. What was audited

Notation of form F7: $f_0 = 1$, $f_k(s) = \exp(s f_{k-1}(s)) = {}^k(e^s)$, $T_k = s f_k$. The five functions $s, f_1, f_2, f_3, f_4$ are entire and algebraically independent, and the ring $\mathbb{Z}[s, f_1, \dots, f_4]$ is closed under $d/ds$. At $s = 0$ every derivative of every $f_k$ is an integer, and $f_k(s) = \sum_n a_{k,n} s^n/n!$ with $a_{k,n} = t_{k,n+1}/(n+1)$.

The architecture. Choose $P \in \mathbb{Z}[X_0, \dots, X_4]$ (and a sixth variable when a sixth function is used) of degree at most $D$ in each variable, with $L$ coefficients, such that $F(s) = P(s, f_1(s), \dots)$ vanishes to order $M$ at $s = 0$. Bound $|F(s_1)|$ at $s_1 = \log\pi$ by the Schwarz lemma. The number $F(s_1) = P(\log\pi, \pi, \pi^\pi, {}^3\pi, {}^4\pi, \dots)$ is then a small value of an integer polynomial at the tower point, and Philippon's criterion turns a sequence of such values into a lower bound for a transcendence degree. Under the hypothesis $\mathrm{H}: {}^4\pi = N$ the target field is $K_\pi = \mathbb{Q}(i, \pi, \log\pi, \pi^\pi, {}^3\pi)$, of transcendence degree at most $4$, so a contradiction needs the bound $5$. In the criterion that is smallness $\exp(-S)$ with $S$ larger than the fifth power of the size of $P$ (the exponent $a > 5$ of the Round 5 audit, Section 4.1).

---

## 2. Bookkeeping, before any estimate

Grant the construction everything Nesterenko's has: coefficients of $P$ of logarithmic size about $D\log D$, order of vanishing $M$ comparable to $L = D^n$ for $n$ functions, smallness $S$ comparable to $M$, and a non-zero value. The criterion then gives transcendence degree at least $n - 1$ for the field generated by the values and by the constants the construction used. This is the count behind Nesterenko's theorem ($n = 4$, degree at least $3$), and it is a ceiling for the method: the order of vanishing is bounded by the multiplicity estimate, so the Schwarz lemma delivers $S$ of order at most $D^n$, against a size of at least $D$.

| Functions | Constants used at $s = 0$ | Field at base $\pi$ under H, and its bound | Ceiling $n - 1$ | Contradiction | Same field at a super-root $t$ |
|---|---|---|---|---|---|
| $s, f_1, \dots, f_4$ | none | $\mathbb{Q}(\log\pi, \pi, \pi^\pi, {}^3\pi)$, at most $4$ | $4$ | no | at most $4$, no separation |
| the five and $e^{ie^s}$ | $e^{i}$ | the above with $i$ and $e^{i}$, at most $5$ | $5$ | no | at most $6$ as written, at most $5$ once normalised (next row) |
| the five and $e^{i(e^s - 1)}$ | $i$ | the same: the value at $s_1$ is $-e^{-i}$ | $5$ | no | at most $5$, no separation |
| the five and a function that is arithmetic at both points (Section 4.2) | one formal constant from $K_\pi$ | $K_\pi$, at most $4$ | $5$ on paper, $4$ in fact | no | at most $5$ |

The first row is the decoy invariance of the Round 5 audit (its Section 4.4): the five tower functions are the same at $\log\pi$ and at $\log t_N$, and the ceiling $4$ is consistent with H. It is also a statement of Schanuel defect $1$: in the Lock-1 model with ${}^4\pi_K = N$ the four numbers $\log\pi, \pi, \pi^\pi, {}^3\pi$ are algebraically independent, so the conclusion holds there. Test A2 fails.

The second and third rows are the arithmetic-point mismatch, stated exactly: it costs one transcendence degree. The needed bound rises to $6$ and the ceiling is $5$. In the normalised form the property $e^{i\pi} = -1$ is no longer visible, because $e^{i(x - 1)}$ is algebraic only at $x = 1$.

The fourth row is the only one where the ceiling exceeds the bound. Section 4.2 shows that the ceiling is not reached: the extra function contributes nothing.

---

## 3. The count with factorial denominators

### 3.1 The integers in Siegel's system

The conditions are $F^{(n)}(0) = 0$ for $n < M$. Their coefficients are the integers $n!\,[s^n]$ of the monomials. For a single tower function these are the $a_{k,n}$. Exact values (`entries`), with $r_n = (n!/a_{k,n})^{1/n}$:

| $n$ | $\log a_{2,n}/\log n!$ | $\log a_{3,n}/\log n!$ | $\log a_{4,n}/\log n!$ | $r_n$ for $k = 2, 3, 4$ |
|---|---|---|---|---|
| 20 | 0.894 | 1.139 | 1.242 | 1.25, 0.75, 0.60 |
| 40 | 0.851 | 1.079 | 1.176 | 1.51, 0.80, 0.62 |
| 80 | 0.826 | 1.039 | 1.130 | 1.81, 0.87, 0.64 |
| 160 | 0.812 | 1.013 | 1.098 | 2.16, 0.95, 0.67 |

For $k = 3$ and $k = 4$ the integer $a_{k,n}$ is larger than $n!$ for every $n$ from $2$ to $160$ (checked at each $n$; for $k = 2$ this holds only for $2 \le n \le 8$). The reason is the infinite order: $a_{k,n}/n! \approx r^{-n}$ where $r$ is the radius at which $f_k$ reaches size $e^n$, and that radius grows like an iterated logarithm of $n$. So the entries of Siegel's system have logarithmic size $b(M) = M\log M\,(1 + o(1))$.

For comparison: the coefficients of Nesterenko's $P, Q, R$ grow polynomially, so a monomial of degree $D$ has $b(M) = O(D\log M)$, and Siegel's E-functions have $b(M) = O(M)$ after his normalisation (both standard, not opened). The towers are worse than both, and for a structural reason: they are exponential generating functions whose integer numerators are themselves of factorial size.

### 3.2 The parameter count

Take $n$ functions, $L = (D+1)^n$ unknowns and $M = D^\mu$.

| Step | Nesterenko's setting | Towers at $s = 0$ |
|---|---|---|
| Entry size $b$ | $O(D\log M)$ | $M\log M$ |
| Siegel height $\log H \le M(b + \log L)/(L - M)$ | $O(D\log D)$ for every $M \le L/2$ | $D^{2\mu - n}\log D$ |
| First non-zero coefficient $c_{M'}$ of $F$ | an integer, $\lvert c_{M'}\rvert \ge 1$ | an integer over $M'!$, $\lvert c_{M'}\rvert \ge 1/M'!$ |
| Radius for the Schwarz lemma | fixed, $\lvert q\rvert < R < 1$ | fixed, see 3.3 |
| Smallness $S$ | $cM$ | $\gamma M - \log H$, $\gamma = \log(R/s_1)$ |
| Criterion: degree at least $k + 1$ needs $S \gg D^k(D + \log H)$ | $k + 1 \le n - 1$ | $k < \mu - 1$ and $k < n - \mu$, so $k + 1 < (n+1)/2$ |

The factorial entries halve the exponent. Five functions give degree at least $2$ at most, six give $3$, and the bound $5$ would need ten algebraically independent functions that share the arithmetic point and take values in a field of transcendence degree $4$. This row of the table still assumes that $F(s_1) \ne 0$ comes free. It does not (3.5), and the base-$2$ control shows the assumption is false: with five functions the count would give transcendence degree at least $2$ for $\mathbb{Q}(\log 2, 2, 4, 16, 65536) = \mathbb{Q}(\log 2)$.

Siegel's bound is an upper bound for the least height. The heights found by lattice reduction (3.4), themselves upper bounds for the least height, are below it by a factor between $5$ and $13$ in the logarithm at these sizes, and they rise steeply with $M$. No lower bound for the height is claimed, and the kill does not rest on one: Sections 2, 4 and 5 do not use it.

### 3.3 Smallness at $\log\pi$ and the growth of the towers

The Taylor series of $f_4$ at radius $s_1$ has its largest term at the index $\nu_4(s_1) = s_1\,\tfrac{d}{ds}\log f_4$ (`gain`):

| Base | $s_1$ | $\nu_2$ | $\nu_3$ | $\nu_4$ | $\log_{10} f_4(s_1)$ |
|---|---|---|---|---|---|
| $2$ | $\log 2$ | 2.35 | 9.28 | 114 | 4.82 |
| $e$ | $1$ | 5.44 | 97.5 | $3.76 \times 10^{8}$ | $1.66 \times 10^{6}$ |
| $3$ | $\log 3$ | 6.92 | 235 | $1.98 \times 10^{15}$ | $3.64 \times 10^{12}$ |
| $\pi$ | $\log\pi$ | 7.71 | 364 | $5.59 \times 10^{20}$ | $6.66 \times 10^{17}$ |

For a polynomial of degree $d$ in $f_4$ the Schwarz bound $\lvert F\rvert_R\,(s_1/R)^M$ is smallest at the radius where $d\,\nu_4(R) = M$. So vanishing to order $M$ at $0$ gives no smallness at $\log\pi$ until $M$ passes $5.6 \times 10^{20}$ times the degree in $f_4$. Beyond that, a radius $R$ with $s_1 < R \le e\,s_1$ can be used only when $M \ge M_{\min}(R) = \log f_4(R) = R\cdot{}^3(e^R)$, and the gain per order is $\log(R/s_1)$ against a cost per order of $\log M$ (the entry size of 3.1 and the factorial in 3.5):

| $R/s_1$ | gain per order | $\log_{10} M_{\min}$ | gain $/ \log M_{\min}$ |
|---|---|---|---|
| 1.05 | 0.049 | 28.5 | $7.4 \times 10^{-4}$ |
| 1.096 | 0.092 | 44.5 | $9.0 \times 10^{-4}$ (the maximum) |
| 1.2 | 0.182 | 136 | $5.8 \times 10^{-4}$ |
| 1.5 | 0.405 | $1.06 \times 10^{4}$ | $1.7 \times 10^{-5}$ |
| 2 | 0.693 | $6.5 \times 10^{9}$ | $4.7 \times 10^{-11}$ |
| $e$ | 1 | $3.0 \times 10^{30}$ | $1.4 \times 10^{-31}$ |

The supremum over all radii of gain over cost is $0.0896\%$ at base $\pi$ ($0.14\%$ at base $3$, $0.33\%$ at base $e$, $3.4\%$ at base $2$). This is the growth wall of stop-list entry 7 seen from the other end. At $\pi$ the factorial is Cauchy's $T!$ for a derivative of order $T$. At $0$ it is the size of the integers $a_{k,n}$. Moving the construction point changes where the factorial is paid, not whether.

### 3.4 Measured

Short non-zero integer solutions: the smallest vector of an LLL-reduced basis of the exact kernel lattice (`lll`). LLL does not guarantee the shortest vector, so $\log H$ is an upper bound for the least height. $S = -\log\lvert F(s_1)\rvert$.

| Functions (degrees) | $L$ | $M$ | $\log H$ | Siegel bound | $S/\log H$ at base $2$, $3$, $\pi$, $e$ | at $t_{10}$ | at $s_1 = 0.1$ |
|---|---|---|---|---|---|---|---|
| $s, e^s$ (5, 5): control | 36 | 18 | 5.1 | 32.8 | 4.30, 2.46, 2.29, 2.85 | 5.19 | 11.5 |
| $s, e^s$ (5, 5): control | 36 | 30 | 21.2 | 275.5 | 2.24, 1.54, 1.48, 1.69 | 2.59 | 5.06 |
| $s, e^s$ (7, 7): control | 64 | 32 | 11.6 | 70.0 | 3.88, 2.48, 2.35, 2.77 | 4.55 | 9.39 |
| $s, e^s, f_2$ (2, 2, 2) | 27 | 13 | 3.4 | 23.1 | 1.55, $-1.45$, $-1.78$, $-0.74$ | 2.76 | 10.1 |
| $s, e^s, f_2$ (2, 2, 2) | 27 | 22 | 34.9 | 217.4 | $-0.29$, $-0.71$, $-0.76$, $-0.62$ | $-0.10$ | 1.07 |
| $s, f_1, \dots, f_4$ (1 each) | 32 | 16 | 6.8 | 38.9 | $-2.70$, $-1.2 \times 10^{12}$, $-2.3 \times 10^{17}$, $-5.6 \times 10^{5}$ | $-0.45$ | 4.93 |

With the order-one functions $s, e^s$ the method works as it should: the value is small at every base. As soon as a tower function enters, the value at bases $3$, $\pi$ and $e$ is not small ($S < 0$); only the two smallest evaluation points, $\log t_{10} = 0.55$ and $\log 2 = 0.69$, show any smallness, and only at the lower order. At base $\pi$ the five-function polynomial has $\log\lvert F\rvert = 1.53 \times 10^{18}$, the size of ${}^4\pi$ itself. Near the origin ($s_1 = 0.1$) the same polynomials are small. The mechanism is intact; the evaluation point is outside its reach. Larger runs (64 unknowns with tower functions) were stopped unfinished and are not cited.

### 3.5 Non-vanishing

Nesterenko obtains a non-zero value from the first Taylor coefficient: it is a non-zero integer, so $F$ is not small on a small circle, and Jensen's formula then bounds the zeros of $F$ near the evaluation point. Here the first coefficient is an integer divided by $M'!$. Jensen's formula on a disc of radius $R$ then allows up to about $(\log M'! + \log H)/\log(R/\rho)$ zeros in $\lvert s\rvert \le \rho$ beyond the $M'$ at the origin, that is, of the order of $M\log M$ zeros. So $F$ may vanish at $s_1$ to an order far above $M$, the first non-zero derivative there costs its own factorial, and the smallness is lost again. The multiplicity estimate does not help: it bounds the order at $s_1$ by a multiple of $L$, which is larger than $M$. Its exact value at the origin is as small as it can be, the largest order of a non-zero $F$ being $L - 1$ in every case computed (`rank`: $31$ for $D = 1$ and $242$ for $D = 2$ with five functions; $63$ for $D = 1$ with the sixth function $e^{i(e^s-1)}$). Multiplicity is not the wall, as in the Round 5 audit.

---

## 4. The sixth function

### 4.1 The mismatch

$e^{ie^s}$ has value $e^{i}$ at $s = 0$, and its jets there lie in $e^{i}\,\mathbb{Z}[i]$. Dividing by $e^{i}$ gives $G(s) = e^{i(e^s - 1)}$, whose jets at $0$ lie in $\mathbb{Z}[i]$. So a common arithmetic point exists for the normalised function, and the count of Section 3 applies with six functions (exact largest order $63 = L - 1$ at $D = 1$). The price appears at the other end: $G(\log x) = e^{i(x-1)}$, which is $-e^{-i}$ at $x = \pi$ and is algebraic for no $x \ne 1$. The value field gains $e^{i}$, the exact property of $\pi$ disappears from the bookkeeping, and rows two and three of Section 2 apply.

In the chart $z = e^s$ this is the statement that the towers have integer jets at $z = 1$, while $e^{iz}$ has algebraic jets only where $e^{iz}$ is algebraic, which excludes every non-zero algebraic $z$ and in particular $z = 1$. Under H, the only point found where all six functions have jets in $K_\pi$ is $z = \pi$ itself (Section 8, item 3). That is stop-list entry 7.

### 4.2 Repairs with a constant from the value field, and why they are invisible

Three functions are arithmetic at $s = 0$ and, at base $\pi$, take values in $K_\pi$ at $s_1 = \log\pi$:

- the kernel function $h(s) = \exp(2\pi i\,(f_4(s) - 1))$, with $h(0) = 1$ and, under H, $h(s_1) = 1$ (form F2);
- the twisted exponential $e^{cs}$ with $c = i\pi/\log\pi$, with value $-1$ at $s_1$;
- $\exp(\lambda(e^s - 1))$ with $\lambda = i\pi/(\pi - 1)$, with value $-1$ at $s_1$.

Each has the form $\exp(X\varphi(s))$ with $\varphi$ in the five-function ring, $\varphi(0) = 0$, $\varphi'(0) \ne 0$, and a constant $X \in K_\pi$. At a super-root $t$ the same constant adjoins $\pi$ to the field, so on paper these functions separate $\pi$ from $t$ and pass A2: row four of Section 2. But no algebraic relation is available for $X$: $2\pi i$ and $i\pi/(\pi - 1)$ are transcendental, and for $i\pi/\log\pi$ nothing is known to the author either way. So the vanishing conditions at $s = 0$ can only be imposed identically in $X$.

**Proposition 4.1 (the sixth function is invisible).** Let $R_D$ be the polynomials of degree at most $D$ in each of $s, f_1, \dots, f_4$, and let $\mu_5(D)$ be the largest order of vanishing at $0$ of a non-zero element of $R_D$. Let $P = \sum_{d \le D}\sum_{e \le D_X} p_{d,e}\,X^e h^d$ with $p_{d,e} \in R_D$, $h = \exp(X\varphi)$, not all $p_{d,e}$ zero. If $P = O(s^M)$ identically in $X$, then
$$M \le \mu_5(D) + (D+1)(D_X+1) - 1 .$$

*Proof.* Write $P = \sum_m X^m\Phi_m$. Then $\Phi_m = \sum_{e \le \min(m, D_X)}\sum_d p_{d,e}\,d^{\,m-e}\varphi^{m-e}/(m-e)!$, and the hypothesis is $\Phi_m = O(s^M)$ for every $m$. For $m > D_X$ only $d \ge 1$ occurs, and $\Phi_m = \varphi^{m - D_X}V_m$ with $V_m = \sum_{d \ge 1}\sum_e \frac{d^{\,m-e}}{(m-e)!}U_{d,e}$ and $U_{d,e} = \varphi^{D_X - e}p_{d,e}$. The coefficient $d^{\,m-e}/(m-e)!$ is the coefficient of $X^m$ in $X^e e^{dX}$. The $r = D(D_X+1)$ functions $X^e e^{dX}$ with $1 \le d \le D$ span the solutions of $\prod_{d=1}^{D}(\partial - d)^{D_X+1}y = 0$, whose constant term is not zero; so the numbers $m!\,[X^m]y$ satisfy a linear recurrence of order $r$ that can be run in both directions, and a solution with $r$ consecutive vanishing coefficients is zero. Hence the $r \times r$ matrix of these coefficients for $m = D_X + 1, \dots, D_X + r$ is invertible, and every $U_{d,e}$ is a rational combination of $V_{D_X+1}, \dots, V_{D_X+r}$. Since $\varphi$ has order exactly $1$, $V_m = O(s^{M - (m - D_X)})$, so $U_{d,e} = O(s^{M - r})$ and $p_{d,e} = O(s^{M - r - D_X})$ for all $d \ge 1$. If one of these is non-zero, $M \le \mu_5(D) + r + D_X$. If all are zero, $P = \sum_e p_{0,e}X^e$ and $M \le \mu_5(D)$. $\square$

Exact ranks at $D = 1$, where $\mu_5 = 31$ (`rank`):

| Sixth function | $D_X$ | Unknowns | Largest order $M$ | Bound of 4.1 |
|---|---|---|---|---|
| none | | 32 | 31 | |
| $e^{i(e^s - 1)}$, no formal constant | | 64 | 63 | |
| kernel or twist | 0 | 64 | 32 | 32 |
| kernel or twist | 1 | 128 | 33 | 34 |
| kernel | 2 | 192 | 33 | 36 |
| twist | 3 | 256 | 34 | 38 |

Doubling the unknowns with $e^{i(e^s-1)}$ doubles the order. Doubling, quadrupling or multiplying them by eight with a function that carries a formal constant raises it by one, two or three. The reason is in the proof: as a power series in $X$, $\exp(X\varphi)$ has coefficients in the five-function ring, so every condition is a five-function condition. The effective number of functions stays $5$, the ceiling of Section 2 stays $4$, and H is not contradicted. Taking $D_X$ of the order of $D^4$ or more, so that the second term of the bound matters, puts the same power of $D$ into the degree of the final polynomial in $\pi$ and loses more than it gains.

So the dilemma is exact. A sixth function with number-field jets at $s = 0$ is base-free and cannot know $\pi$ (4.1). A sixth function that knows $\pi$ needs a transcendental constant at $s = 0$ and is invisible to the construction (4.2).

---

## 5. The construction is base-blind

This is the argument that does not depend on any estimate.

**Proposition 5.1.** Consider a scheme made of these parts:

- (a) auxiliary polynomials $P_M$ with coefficients in $\mathbb{Z}[i]$, or in $\mathbb{Z}[i][X]$ for a formal constant $X$, fixed by vanishing conditions at points that do not depend on the base: $s = 0$, points of $2\pi i\mathbb{Z}$, or the origin of the mixed chart of Section 6.5;
- (b) upper bounds for the functions $F_M$ and their derivatives on discs;
- (c) multiplicity estimates, valid at every point;
- (d) a criterion that turns sizes, smallness and a non-vanishing family into a lower bound $\kappa$ for the transcendence degree of the field generated by the values.

Then every input the scheme uses at base $\pi$ is available at base $2$ and base $3$ with constants at least as good, and $\kappa$ cannot exceed the transcendence degree of the corresponding field at base $2$.

*Proof.* The $P_M$ are the same polynomials for every base. The bounds in (b) increase with $s_1$, and $\log 2 < \log 3 < \log\pi$. Parts (c) and (d) do not mention the base. The base enters only as the point at which $P_M$ is evaluated. $\square$

The fields at base $2$, where the tower values are $2, 4, 16, 65536$:

| Functions | Field at base $2$ | Transcendence degree |
|---|---|---|
| $s, f_1, \dots, f_4$ | $\mathbb{Q}(\log 2)$ | $1$ |
| with $e^{ie^s}$ or $e^{i(e^s-1)}$ | $\mathbb{Q}(i, e^{i}, \log 2)$ | at most $2$ |
| with the kernel function ($h(\log 2) = e^{2\pi i\cdot 65535} = 1$) | $\mathbb{Q}(i, \pi, \log 2)$ | at most $2$ |
| with the twist $e^{cs}$, $c = i\pi/\log 2$ | $\mathbb{Q}(i, \pi, \log 2)$ | at most $2$ |

So $\kappa \le 2$ in every variant, and $\kappa = 5$ is needed. Base $3$ gives the same with $\log 3$. The hypothesis H is true at base $2$ and base $3$, so H cannot be the input that separates. The only base-dependent fact left is the set of algebraic relations among $\log\pi, \pi, \pi^\pi, {}^3\pi$, which is the unknown. With five functions the scheme proves nothing beyond Hermite and Lindemann, since the uniform statement "transcendence degree at least $2$ at every $s_1 \ne 0$" is false at $\log 2$.

**The control as a true negative.** At base $2$ the six functions $s, f_1, \dots, f_4$ and the kernel function $\exp(2\pi i f_4)$ are entire, closed under $d/ds$ over $\mathbb{Z}[2\pi i]$, and algebraically independent (the exponents $s, sf_1, sf_2, sf_3, 2\pi i f_4$ are linearly independent over $\mathbb{Q}$ modulo constants, so Ax's theorem applies; standard, not opened). At every point of the semilattice $\{\,j\log 2 + 2\pi i k : j \ge 0,\ k \in \mathbb{Z}\,\}$ the functions $f_1, \dots, f_4$ take integer values and the kernel function is $1$, so all jets lie in $\mathbb{Z}[i, \pi, \log 2]$. A spot check at three such points agrees to more than $250$ digits for $f_1, f_2, f_3$ (`lattice`). This sharpens the true negative of the Round 5 audit (its Section 4.3: five functions, the points $2\pi i\mathbb{Z}$, no function carrying $\pi$): six algebraically independent functions, among them one that encodes the target, with all jets in a field of transcendence degree at most $2$ on a set of rank two. Any count that would refute H from "six functions, jets in a field of transcendence degree at most $4$" is refuted by this configuration, where there are more points and a smaller field. Infinite order is what makes it possible.

**Calibration.** A scheme of this architecture that reached the needed sharpness uniformly would prove, at base $2$ with the kernel function, that $\pi$ and $\log 2$ are algebraically independent. That is the first open case of the algebraic independence of logarithms (standard, not opened). At height two with $s_1 = 1$ it would prove that $e$ and $e^e$ are algebraically independent; the transcendence of $e^e$ is open (standard, not opened). The target asks for more than either, at a transcendental evaluation point.

---

## 6. Other named ingredients

### 6.1 A chart without factorial denominators

The integers $a_{k,n}$ suggest looking for a parameter $q$ in which the towers have integer coefficients with no factorials, as $P, Q, R$ have in $q = e^{2\pi i\tau}$. There is none, already for the first two levels.

**Lemma 6.1.** Let $s(q) = s_m q^m + \dots \in q\mathbb{Q}[[q]]$ with $s_m \ne 0$, and let $p$ be an odd prime with $v_p(s_m) = 0$. Then $u = e^{s(q)}$ and $v = \exp(s(q)\,e^{s(q)})$ do not both lie in $\mathbb{Z}_p[[q]]$.

*Proof.* Use the Dieudonné–Dwork lemma (standard, not opened): a series $F \in 1 + q\mathbb{Q}_p[[q]]$ lies in $1 + q\mathbb{Z}_p[[q]]$ exactly when $F(q^p)/F(q)^p \in 1 + pq\mathbb{Z}_p[[q]]$. Suppose both $u$ and $v$ are $p$-integral. From $u$: $s(q^p) - p\,s(q) = p\,a(q)$ with $a \in q\mathbb{Z}_p[[q]]$. From $v$: $s(q^p)u(q^p) - p\,s(q)u(q) \in p\mathbb{Z}_p[[q]]$. Substituting the first into the second gives $s(q)\,(u(q^p) - u(q)) + a(q)u(q^p) \in \mathbb{Z}_p[[q]]$, hence $s(q)\,(u(q^p) - u(q)) \in \mathbb{Z}_p[[q]]$. Now $u - 1 = s_m q^m + \dots$ with $s_m$ a unit, so $u(q^p) - u(q) = -s_m q^m w(q)$ with $w$ a unit of $\mathbb{Z}_p[[q]]$, and therefore $s \in \mathbb{Z}_p[[q]]$. But $s = \log u = \sum_j (-1)^{j+1}(u-1)^j/j$, and the coefficient of $q^{mp}$ is $s_m^p/p$ plus a $p$-integral number. Contradiction. $\square$

So for every chart, all but finitely many primes occur in the denominators of $e^s$ or of $e^{se^s}$. Exact check (`charts`): in the three charts $e^s = 1 + q$, $1/(1-q)$, $1 + q + q^2$, the first coefficient of $\exp(se^s)$ with $p$ in its denominator is at index $p + 1$ for $p = 3, 5, 7, 11, 13$.

The chart $e^s = 1 + q$ is the $z$-chart at $z = 1$. There the denominators are lighter than $n!$ but still of factorial type: $\log\operatorname{lcm}$ of the denominators up to index $n$, divided by $n\log n$, is $0.56$, $0.61$, $0.67$ at $n = 20, 40, 60$ for $z^z$, and the same within $0.04$ for ${}^3z$ and ${}^4z$. The count of 3.2 keeps its exponents. In that chart the series at $z = 1$ has radius of convergence $1$ (the branch point at $0$), the evaluation point is at distance $\pi - 1 > 1$, and on the slit plane the gain per order is at most $\log\frac{\sqrt\pi + 1}{\sqrt\pi - 1} = 1.28$, a constant, against a cost per order that is again a multiple of $\log M$.

### 6.2 Norms and normalisations from the theory of E- and G-functions

Siegel's and Shidlovskii's method needs (i) a linear differential system over $\mathbb{Q}(s)$, used for the non-vanishing step, and (ii) numerators of geometric growth. The towers satisfy $f_2' = (1+s)e^s f_2$, linear over $\mathbb{Q}(s, e^s)$ and not over $\mathbb{Q}(s)$; they satisfy no linear equation over $\mathbb{Q}(s)$ (stop-list entry 6). Their numerators are of factorial size (3.1), so the size in the sense of these theories is infinite in the $s$-chart, and by 6.1 in the $z$-chart as well. Fel'dman's binomial polynomials remove the factorials that come from powers of the variable at integer points; here the factorials come from the jets of the functions. A change of basis for the polynomials does not change the lattice of solutions or its shortest vectors.

### 6.3 Borel and Laplace transforms

The ordinary series $\sum_m t_{k,m}x^m$ has radius of convergence zero, and $T_k$ is its Borel transform. The Laplace integral that would sum it converges on rays in the open left half-plane, where $T_k(s) = O(\lvert s\rvert)$: the supremum of $\log(\lvert T_4(s)\rvert/\lvert s\rvert)$ over $\lvert s\rvert \le 200$ is $0.0$, $0.06$, $4.1$ and $2627$ on the rays at $0°$, $30°$, $60°$ and $75°$ from the negative axis, and overflows at $85°$ (`halfplane`). It diverges on every ray where the towers grow, in particular on the positive axis. So the Borel sum exists in a sector around the negative real axis and its values are integrals of $T_k$ over the left half-plane. The number $T_4(\log\pi) = {}^4\pi\log\pi$ is a value of the Borel transform on the side where no Laplace integral converges. The transform changes the object and does not reach the evaluation point. The summed function is not holonomic either (entry 6), so the theory of arithmetic Gevrey series is not available.

### 6.4 Ax–Schanuel and differential Galois theory

These supply algebraic independence of the functions and zero estimates. Both are already in hand: the six functions are independent, and the exact multiplicity at the origin is $L - 1$ in every case computed (3.5). They do not touch the height, the first coefficient, or the radius. The Galois group of the tower extension is a torus and gives nothing further.

### 6.5 The mixed chart: $\log z$ as an independent variable

Put $\ell$ for an independent variable in place of $\log z$. The six functions $z,\ \ell,\ e^{iz},\ g_2 = e^{z\ell},\ g_3 = e^{\ell g_2},\ g_4 = e^{\ell g_3}$ are entire on $\mathbb{C}^2$, closed under both partial derivatives, and restrict to $z, \log z, e^{iz}, z^z, {}^3z, {}^4z$ on the curve $\ell = \log z$. At the origin all their jets lie in $\mathbb{Z}[i]$. This is the one place where the mismatch of 4.1 disappears with no normalisation: in two variables a common arithmetic point exists.

It does not help. Vanishing to order $M$ at a point of $\mathbb{C}^2$ is $M(M+1)/2$ conditions, and along the line to $(\pi, \log\pi)$ it buys $\gamma M$. With $L = D^6$ this gives $M$ of the order of $D^3$, and the ideal ceiling, before any factorial, is transcendence degree at least $2$. This is the shape of stop-list entry 8 with a different point. The further arithmetic points $(m\pi, 0)$ and $(0, 2\pi i k)$ (jets in $\mathbb{Z}[i, \pi]$) are not a product grid, and three of the functions are constant on the first family. Proposition 5.1 applies as well: the construction at the origin is base-free, and at base $2$ it is evaluated at $(2, \log 2)$.

### 6.6 Non-commutative algebraic groups

A one-parameter analytic subgroup of an algebraic group has order at most $2$ (exponential polynomials for linear groups, theta quotients for abelian varieties; standard, not opened). For $k \ge 2$, $\log\log f_k(r) \ge r$. So no tower function is a coordinate of a one-parameter subgroup of any algebraic group, commutative or not: the towers are compositions of the exponential map, not homomorphisms. Test A4 is passed only because the group disappears, and with it the zero estimates on group varieties that the method would have used.

### 6.7 Interpolation determinants and several arithmetic points

A determinant with rows from the jets at $0$ and from the jets at $s_1$ has a Schwarz gain of $\tfrac12 L^2\log R$ against $\sum_{n<L}\log n! \approx \tfrac12 L^2\log L$ for the normalisation of the derivatives. The ratio is the one in 3.3. The arithmetic points $2\pi i k$ have jets in $\mathbb{Z}[2\pi i k]$, so they bring $\pi$ in as a formal constant and are base-free (Section 5); a disc that reaches the nearest of them can be used only for $M \ge M_{\min}(2\pi)$, with $\log_{10}\log_{10} M_{\min}(2\pi) = 1461.7$ (`lattice`).

---

## 7. Controls

| Control | What the architecture says |
|---|---|
| Base $2$ (A5) | The same polynomials are evaluated at $(\log 2, 2, 4, 16, 65536)$. Measured: no smallness ($\log\lvert F\rvert = +18.3$ at $L = 32$, $M = 16$). By Section 5 a version that concluded anything at $\pi$ would conclude it here, where it is false. The architecture passes A5 only by concluding nothing. |
| Base $3$ (A5) | The same, with $\log\lvert F\rvert = 8.4 \times 10^{12}$ at $L = 32$, $M = 16$. |
| Super-root $t_N$ (A5, A2) | Five functions: identical at $\log t_N$ and $\log\pi$. Normalised $e^{i(e^s - 1)}$: the same bound $5$ on the field at $\pi$ and at $t_N$, no separation. Functions with a constant from the value field: they separate on paper and are invisible (4.2). Measured at $t_{10}$: $\log\lvert F\rvert = +3.1$ at $L = 32$, $M = 16$. |
| ${}^3\pi$ (A6) | Transplanted one level down, the scheme would need transcendence degree $4$ for $\mathbb{Q}(i, \pi, \log\pi, \pi^\pi)$ and delivers nothing. Measured with $s, f_1, f_2, f_3$ ($L = 16$, $M = 8$): $\log\lvert F\rvert = +44.5$ at base $\pi$, the size of ${}^3\pi$, so no smallness. It makes no statement about the fractional part $0.2974\ldots$, so there is no conflict and no information. |
| ${}^4e$ (A6) | Evaluation at $s_1 = 1$: $\log\lvert F\rvert = 3.8 \times 10^{6}$, the size of ${}^4e$. No statement about the fractional part $0.2212\ldots$. One level down the scheme would settle the algebraic independence of $e$ and $e^e$, which is open. |
| Order-one control | With $s, e^s$ only, the same code gives small values at every base ($S/\log H$ between $1.5$ and $4.3$). The pipeline is not at fault. |

---

## 8. Scope and limits

**Covered.** Constructions whose interpolation data do not depend on the base (Proposition 5.1): at $s = 0$, at $2\pi i\mathbb{Z}$, at the origin of the mixed chart; with five functions, with a sixth function of either kind of Section 4, in any chart (6.1), with the weights and transforms of 6.2 and 6.3, as auxiliary polynomials or as interpolation determinants.

**Not covered, and not claimed.**

1. No lower bound for the height of the auxiliary polynomials is proved. Section 3.2 is the count the method delivers, and 3.4 measures small cases.
2. Proposition 5.1 is an argument about parts (a) to (d). A scheme with a base-dependent ingredient other than the list of values is outside it. One shape would reopen the lens: a sixth entire function, algebraically independent of the five, with number-field jets at $s = 0$, with jets in $K_\pi$ at $\log\pi$ under H, and whose jets at $\log 2$ and $\log 3$ generate fields of transcendence degree at least $4$. Sections 4.1 and 4.2 are the two ways the natural candidates fail. No candidate of this shape was found, and no proof is offered that none exists.
3. Under H, the only point found where all six functions have jets in $K_\pi$ is $\log\pi$ itself. The translates $\log\pi + 2\pi i k$ bring in $e^{2\pi^2 i k}$. No proof that there are no others.
4. Constructions at $\pi$ itself are stop-list entry 7 and were not re-examined. Product grids and tower lattices are entries 9 and 10.
5. Proposition 4.1 and Lemma 6.1 are short proofs written in this session and read by nobody else. The facts marked "standard, not opened" were not checked against a source.

**Weakest point.** Section 5 is a statement about an architecture, and an architecture is defined by a list. The list was written by the author of the kill. A reader who finds an input at base $\pi$ that is absent at bases $2$ and $3$, and is not the value field, has found the gap.

---

## 9. The required checks, and where each is answered

| Check required by the lens | Answer | Section |
|---|---|---|
| Siegel coefficient size with $1/m!$ | Entries of logarithmic size $M\log M$; the integers $a_{3,n}$ and $a_{4,n}$ exceed $n!$ for $2 \le n \le 160$ | 3.1, 3.2 |
| Multiplicity bound $M$ | Exact largest order at the origin is $L - 1$ ($31$, $242$, $63$); not the wall | 3.5 |
| Smallness at $\log\pi$ under infinite order | None before $M \approx 5.6 \times 10^{20}$ per degree in $f_4$; afterwards the gain is at most $0.09\%$ of the cost | 3.3 |
| The $e^{ie^s}$ mismatch | Costs exactly one transcendence degree and removes the separation from super-roots; the repairs are invisible | 2, 4 |
| Philippon's threshold | Needs $S$ above the fifth power of the size; the ideal ceiling is $4$ with five functions; with factorials $k + 1 < (n+1)/2$ | 2, 3.2 |
| Controls | Base $2$, base $3$, $t_{10}$, ${}^3\pi$, ${}^4e$, and an order-one control | 5, 7 |

**Reproduce** (from this directory, with the project's Python environment):

```
python fable_L11_counts.py entries
python fable_L11_counts.py gain
python fable_L11_counts.py rank none 1 0 40      # also: G 1 0 70; kernel 1 0 42; kernel 1 1 42; kernel 1 2 42; twist 1 0 42; twist 1 1 42; twist 1 3 42; none 2 0 246
python fable_L11_counts.py lll 1,1,1,1,1 16      # also: 5,5 18; 5,5 30; 7,7 32; 2,2,2 13; 2,2,2 22; 1,1,1,1 8
python fable_L11_counts.py charts
python fable_L11_counts.py halfplane
python fable_L11_counts.py lattice
```

`entries`, `rank` and `charts` are exact (integers, a prime field, rationals). `rank` works modulo one prime, so a reported rank is a lower bound for the true rank and a reported "largest order" is an upper bound for the true one; no second prime was run. `lll` is exact up to the evaluation, done at 400 digits. `gain`, `halfplane` and `lattice` are floating-point at 40, 30 and 260 digits, without interval arithmetic. The tree numbers are checked against three entries of the Phase 0 table. Each command above was run in this session from this file and finished; the longest (`lll 7,7 32`) took about three minutes.

---

## 10. Proposed obstruction-log entry

Not written to `obstruction_log.jsonl` by this session (outside its assigned paths). Proposed text:

> **Base-free auxiliary constructions at the arithmetic point of the towers (Round 7, L11).** Construct at $s = 0$ (or at $2\pi i\mathbb{Z}$, or at the origin of the chart $(z, \ell)$), evaluate at $\log\pi$, conclude by a criterion for algebraic independence. *Kill reason:* the construction is the same for every base and its inputs hold at bases $2$ and $3$, where the fourth tower is an integer and the value field has transcendence degree at most $2$; a sixth function carrying $e^{i\pi} = -1$ either has a transcendental value at one of the two points or needs a formal constant and adds at most $(D+1)(D_X+1) - 1$ to the vanishing order; the integers $n!\,[s^n]\,{}^k(e^s)$ are of size $n!$, so each order of vanishing costs $\log M$ and gains at most $0.09\%$ of that at $\log\pi$. *Scope:* this closes the item left open by the Round 5 audit, Section 4.7, and the scope note of stop-list entry 12. *Evidence:* `fable_kill_L11.md`, `fable_L11_counts.py`; `LLM-audited (unrefereed)`.
