# Laurent determinants and transcendence degree on the mixed tower lattice: what they give for ${}^4\pi$ and where they stop

| Field | Value |
|---|---|
| Scope | Exploration branch `fable52-r4-double-lock-laurent-004` for `R4.4c`–`R4.4d`, `pitower` Round 4. No tier credit is claimed. |
| Verdict | **Obstruction, not reduction.** The five tower logarithms have $\mathbb{Q}$-rank at least 4, but they lie on one line and contain no $2 \times 2$ product grid. Every one-variable theorem audited in Section 4 that gives transcendence degree 2 needs such a grid or algebraic points; statements in several variables were not audited. The exponent count of the method stays below 2 for every rank, so the method proves transcendence degree 1, which Lindemann's theorem gives already. A transcendence-degree bound refutes ${}^4\pi \in \mathbb{Z}$ only if it reaches 5 on five points. |
| Evidence class | `LLM-audited (unrefereed)` for the proofs in Sections 1–7. `certified computation` for Section 8. |
| Novelty tag | `routine` for the proofs, `numerical` for Section 8 (O5 rows and dated check in Section 10). |
| External / human gate | `no` |
| Author | Claude Fable 5.2, 2026-11-28 |
| Code | `prm_search/double_lock_laurent_probe.py`, `prm_search/test_double_lock_laurent.py` (41 tests, about 4 s), snapshot `prm_search/snapshots/fable_double_lock_laurent_snapshot.json` |

Sections 1 to 8 contain definitions, statements, proofs and certified numbers. Remarks about the
task brief are confined to Appendix A.

---

## 0. Statements

Throughout, $L = \ln\pi$, $w_1 = \pi$, $w_2 = \pi^\pi$, $w_3 = \pi^{w_2} = {}^3\pi$, $w_4 = \pi^{w_3} = {}^4\pi$,

$$u_0 = i\pi,\quad u_1 = L,\quad u_2 = \pi L,\quad u_3 = w_2 L,\quad u_4 = w_3 L, \qquad e^{u_0} = -1,\quad e^{u_j} = w_j \ (1 \le j \le 4),$$

$\Sigma = \mathbb{Z}u_0 + \dots + \mathbb{Z}u_4$ is the *mixed tower lattice* and $\Sigma_\mathbb{Q}$ its $\mathbb{Q}$-span. The hypothesis to
refute is

$$\mathrm{H}:\qquad w_4 = N \ \text{ for an integer } N .$$

$K = \mathbb{Q}(\pi, L, w_2, w_3)$ is the *tower field* and $t = \operatorname{trdeg}_\mathbb{Q} K$. Under $\mathrm{H}$ the field $K(i)$ contains $\Sigma$
and $\exp(\Sigma)$.

| # | Claim | Status |
|---|---|---|
| C1 | $\operatorname{rank}_\mathbb{Q}\Sigma \ge 4$. Whether it is $5$ is open. | Lemma 1.1. Proved; the key step is the Lean theorem `dim_span_superroot_ge_three`. |
| C2 | $\mathrm{H}$ gives $t \le 4$ and nothing more: it removes one of five generators. It does not give $t \le 3$. The proved lower bound is $t \ge 1$. A lower bound for the transcendence degree refutes $\mathrm{H}$ only if it is the full Schanuel inequality on $\Sigma$: degree $5$ on five points. | Proposition 2.1. Proved. |
| C3 | **No product grid.** In the free tower ring, a $2 \times 2$ matrix with entries in the lattice, $\mathbb{Q}$-independent rows and $\mathbb{Q}$-independent columns has nonzero determinant. So $\Sigma_\mathbb{Q}$ contains no grid $\{x_i y_j\}$ with two rows and two columns, unless $\pi, L, w_2, w_3$ are algebraically dependent. | Theorem 3.1, Corollary 3.2. Proved. |
| C4 | Each theorem audited in Section 4 (values of $\exp$ in one variable) that gives transcendence degree $\ge 2$ needs a $d \times \ell$ grid with $d, \ell \ge 2$, or algebraic points, or a technical hypothesis that is not available. None applies to $\Sigma$. Statements in several variables were not audited; C9 covers them as far as refuting $\mathrm{H}$ goes. | Section 4. Hypotheses checked against the sources of Section 10. |
| C5 | **Ceiling.** For one exponential function and a point group of rank $r$, the exponent of the method is $\frac{2r}{r+1}$ (Schneider) or $\frac{2r+1}{r+1}$ (Gel'fond). Both are below $2$ for every $r$, so the output is $t \ge 1$. These exponents are the ones in Waldschmidt's conjectures on one-parameter subgroups, so the ceiling holds for the conjectural optimum of the method too. For a single Laurent determinant the exponent is at most $\frac43$. | Propositions 5.1, 5.3, Corollary 5.2. The count is a model; it passes 14 benchmark checks against published statements. |
| C6 | **Critical degree.** A nonvanishing interpolation determinant on $\Sigma$ contradicts transcendence degree $0$ and no larger value. | Corollary 5.5. |
| C7 | **Where holomorphy enters.** Laurent's dilated determinant vanishes at $0$ to order $\frac{L(L-1)}{2}$ for $\exp$ and to order $\frac{AK(A+K-2)}{2}$ for the anisotropic model $E_b$ on a mixed grid. On real points alone, and on imaginary points alone, the two orders agree. On the unit cell $\{0, \lambda, i\tau, \lambda + i\tau\}$ the determinant is $\lambda^2\tau^2(1-b^2)s^4 + O(s^5)$. | Proposition 6.2. Proved; exact computation. |
| C8 | The anisotropic model never produces smallness beyond Liouville's threshold. The excess of $\exp$ over that threshold is $\frac{r-1}{3r+1}$ in the exponent. | Proposition 6.3. |
| C9 | Every lower bound of the form $\operatorname{trdeg} \ge \dim - 1$ holds in the ordered barrier model of `ORDERED_EXP_BARRIER_STUDY.md`, where ${}^4\pi_R = N$. No such bound refutes $\mathrm{H}$. | Proposition 7.1. |
| C10 | $t \ge 2$ is **not** obtained, with or without $\mathrm{H}$. It would follow from Schanuel's conjecture for the two points $i\pi, \ln\pi$, and under $\mathrm{H}$ from the algebraic independence of $\pi$ and $\ln N$. Both are open. | Section 7. |

**Certified numbers** (Section 8).

| # | Result |
|---|---|
| N1 | Two independent enclosures (interval arithmetic, MPFR directed rounding) of $\pi, L, w_2, w_3, w_3 L$ agree to more than $700$ bits. $w_3 L = 1534125992232322191.6033\ldots$ |
| N2 | There is no relation $m_0 + m_1\pi + m_2\pi^\pi + m_3\,{}^3\pi = 0$ with $0 < \max\lvert m_i\rvert \le 6.8 \times 10^{33}$. This is a bounded statement and does not certify a rank. |
| N3 | Of $132\,496$ grids $X \times Y$ with $2 \le \lvert X\rvert, \lvert Y\rvert \le 3$ built from $13$ tower monomials, none uses the five tower values only. Each needs at least one exponential whose exponent leaves the lattice. |
| N4 | Exact orders of vanishing: $6$ against $4$ on the $2 \times 2$ cell, $15$ against $9$ on the $3 \times 2$ cell; $6$ against $6$ on four real points and on four imaginary points. |
| N5 | O3: the anisotropic model violates the order-$6$ Schwarz inequality at $23$ of $23$ red-team decoys, including the two within $10^{-156}$ of $\pi$. On four real points it violates it at $0$ of $23$. The same test does not fire at $\pi$. |
| N6 | The true exponential at a decoy $t$ loses $e^{it} = -1$ at $20$ of $23$ decoys; the other three are odd multiples of $\pi$, outside $(3,4)$. |
| N7 | The formal unit-cell determinant is $\pi\,(4\ln^2\pi - \pi(\pi-1)^2) = -28.79908819480011187920\ldots$, evaluated by two methods. |

---

## 1. The lattice and its rank

**Lemma 1.1.**

1. $u_0$ and $u_1$ are $\mathbb{Q}$-linearly independent, and so are $1, i, \pi$.
2. $\operatorname{rank}_\mathbb{Q}\{u_1, u_2, u_3, u_4\} = \dim_\mathbb{Q}\operatorname{span}(1, \pi, w_2, w_3) \ge 3$.
3. $\operatorname{rank}_\mathbb{Q}\Sigma \ge 4$, and $\operatorname{rank}_\mathbb{Q}\Sigma = 5$ if and only if $1, \pi, w_2, w_3$ are $\mathbb{Q}$-linearly independent.

*Proof.* (1) $u_0$ is purely imaginary and nonzero, $u_1$ is real and nonzero; $\pi$ is irrational and $i$ is not
real. (2) Multiplication by $L \ne 0$ is a $\mathbb{Q}$-linear injection of $\mathbb{R}$, which gives the equality. The
inequality is `PiTower.CauchyRiemannAndDim3.dim_span_superroot_ge_three` at $t = \pi$; its hypotheses
are $1 < \pi$ and $\pi \notin \mathbb{Z}$. (3) $u_0 \notin \mathbb{R}$ and $u_1, \dots, u_4 \in \mathbb{R}$. $\square$

Whether the rank is $5$ is open: rank $5$ implies that $\pi^\pi$ is irrational, which is not known
([W14], Section 10). Schanuel's conjecture implies rank $5$. Indeed, if $w_2 = a + b\pi$ with $a, b$ rational,
then $\operatorname{trdeg}\mathbb{Q}(\pi, L, w_2) \le 2$, against the three independent points $u_0, u_1, u_2$. If then
$w_3 \in \operatorname{span}(1, \pi, w_2)$, then $\operatorname{trdeg}\mathbb{Q}(\pi, L, w_2, w_3) \le 3$, against the four independent points
$u_0, \dots, u_3$.

A computation cannot certify a $\mathbb{Q}$-rank. What can be certified is a bounded statement (N2, Section 8.2).

---

## 2. What the hypothesis says about transcendence degree

**Proposition 2.1.**

1. $\mathbb{Q}(\Sigma \cup \exp\Sigma) = \mathbb{Q}(i, \pi, L, w_2, w_3, w_4)$ has transcendence degree at most $5$. Under $\mathrm{H}$ it
   equals $K(i)$ and has transcendence degree at most $4$.
2. $t \le 4$ holds with or without $\mathrm{H}$. $\mathrm{H}$ does not imply $t \le 3$.
3. $t \ge 1$. No larger lower bound is obtained in this note.
4. If $\operatorname{rank}\Sigma = 5$, Schanuel's conjecture gives transcendence degree $5$ in (1), so it refutes $\mathrm{H}$.
   The predimension of the five points under $\mathrm{H}$ is $4 - 5 = -1$.

*Proof.* (1) and (2): count generators. (3) is Lindemann's theorem. (4) is Schanuel's statement for
$u_0, \dots, u_4$. $\square$

So $\mathrm{H}$ is a deficit of exactly one, in a configuration where Schanuel predicts $5$ and the theorems
give $1$. A lower bound $t \ge 2$ would be a new result about $\pi$, $\ln\pi$, $\pi^\pi$ and ${}^3\pi$, and it would
still not contradict $\mathrm{H}$: for that one needs $5$. (If the rank is $4$, the count is $4$ against $3$, since a
linear relation among $1, \pi, w_2, w_3$ gives $t \le 3$.)

Under $\mathrm{H}$ the field $K$ contains $\ln N = w_3 L$. This is the only new logarithm of an algebraic number
that $\mathrm{H}$ supplies, next to $i\pi$.

---

## 3. The lattice contains no product grid

Let $p, l, w_2, w_3$ be algebraically independent over $\mathbb{Q}(i)$ (the *free tower ring*), put
$W = \mathbb{Q} + \mathbb{Q}p + \mathbb{Q}w_2 + \mathbb{Q}w_3$ and

$$V = \mathbb{Q}\cdot ip \;\oplus\; l\cdot W ,$$

the formal counterpart of $\Sigma_\mathbb{Q}$ ($ip \leftrightarrow u_0$, $l \leftrightarrow u_1$, $lp \leftrightarrow u_2$, $lw_2 \leftrightarrow u_3$, $lw_3 \leftrightarrow u_4$).

**Theorem 3.1.** Let $M$ be a $2 \times 2$ matrix with entries in $V$. If the rows of $M$ are $\mathbb{Q}$-linearly
independent and the columns of $M$ are $\mathbb{Q}$-linearly independent, then $\det M \ne 0$.

*Proof.* Write $M = ip\,Q + l\,\mathbb{A}$ with $Q \in M_2(\mathbb{Q})$ and $\mathbb{A} \in M_2(W)$, and suppose $\det M = 0$. The entries of
$\mathbb{A}$ are polynomials of degree $\le 1$ in $p, w_2, w_3$ and do not involve $l$, so the coefficients of
$l^0, l^1, l^2$ in $\det M$ vanish separately. The coefficient of $l^0$ is $-p^2\det Q$, so $\det Q = 0$.

*Case $Q \ne 0$.* $Q$ has rank $1$ over $\mathbb{Q}$. Take rational vectors $r, c \ne 0$ with $r^{\mathsf T}Q = 0$ and $Qc = 0$,
and $G, H \in GL_2(\mathbb{Q})$ with first row $r^{\mathsf T}$ and first column $c$. Then

$$GMH = \begin{pmatrix} l\,a_{11} & l\,a_{12} \\ l\,a_{21} & ip\,q + l\,a_{22}\end{pmatrix}, \qquad q \in \mathbb{Q}^\times,\ a_{jk} \in W,$$

and $\det(GMH) = ip\,q\,l\,a_{11} + l^2(a_{11}a_{22} - a_{12}a_{21}) = 0$. Hence $a_{11} = 0$, and then $a_{12}a_{21} = 0$.
If $a_{12} = 0$ the first row of $GMH$ is zero, so $r^{\mathsf T}M = 0$ and the rows of $M$ are dependent. If
$a_{21} = 0$ the first column is zero, so $Mc = 0$ and the columns are dependent.

*Case $Q = 0$.* Then $M = l\,\mathbb{A}$ and $A_{11}A_{22} = A_{12}A_{21}$ in $\mathbb{Q}[p, w_2, w_3]$. If an entry is $0$, say
$A_{11}$, then $A_{12}A_{21} = 0$, and a row or a column of $M$ is zero. Otherwise every $A_{jk}$ is a nonzero
constant or an irreducible polynomial of degree $1$. If all four are constants, $\mathbb{A}$ is a singular rational
matrix and its rows are dependent. If not, permuting rows and columns and transposing, $A_{11}$ is
irreducible, so it divides $A_{12}$ or $A_{21}$, and the quotient is a rational constant $c$ by degrees.
$A_{12} = cA_{11}$ gives $A_{22} = cA_{21}$: the columns are dependent. $A_{21} = cA_{11}$ gives $A_{22} = cA_{12}$: the rows
are dependent. $\square$

**Corollary 3.2.** Let $x_1, x_2$ be $\mathbb{Q}$-linearly independent complex numbers and $y_1, y_2$ also. If the four
products $x_i y_j$ lie in $\Sigma_\mathbb{Q}$, then $\pi, L, w_2, w_3$ are algebraically dependent, that is $t \le 3$.

*Proof.* Choose $v_{jk} \in V$ whose values at $(\pi, L, w_2, w_3)$ are $x_j y_k$. A rational relation between the
rows of $(v_{jk})$ would specialise to one between the rows of $(x_j y_k)$, which gives
$(\alpha x_1 + \beta x_2)y_k = 0$, impossible. The same holds for columns. By Theorem 3.1 the polynomial
$F = v_{11}v_{22} - v_{12}v_{21}$ is nonzero, and $F(\pi, L, w_2, w_3) = x_1y_1x_2y_2 - x_1y_2x_2y_1 = 0$. $\square$

**Corollary 3.3** (shapes). In the free ring the grids $\{x_i y_j\} \subseteq V$ are of shape $1 \times r$ or $m \times 1$,
with $r, m \le 5$. The first is one exponential function $e^z$ and $r$ points of $\Sigma$. The second is its
transpose: the functions $e^{xz}$, $x \in \{1, \pi, w_2, w_3, i\pi/L\}$, and the single point $L$.

A hidden grid among the actual numbers is not excluded unconditionally, but by Corollary 3.2 it
would itself be an algebraic relation that Schanuel's conjecture forbids.

**Remark 3.4.** The five generators are not algebraically independent: $u_0u_1 = i\,u_2$, and in the free
ring every relation over $\mathbb{Q}(i)$ is a multiple of this one (five elements, transcendence degree $4$).
The factor $i$ is what keeps it from being a rational grid: $\begin{pmatrix} u_0 & i\,u_2 \\ 1 & u_1\end{pmatrix}$ has determinant $0$, but
$i\,u_2$ and $1$ are not in $\Sigma_\mathbb{Q}$. This relation is the algebraic trace of the coupling between the period
$i\pi$ and the base $\pi$.

The probe checks Theorem 3.1 by exact linear algebra: for $2\,400$ pairs $(v_{11}, v_{12})$ with at most two
coefficients $\pm 1$, and $300$ random pairs with coefficients in $[-9, 9]$, the space of second rows with
$v_{11}v_{22} = v_{12}v_{21}$ has dimension $1$ (the multiples of the first row). The control $v_{12} = 2v_{11}$ gives
dimension $5$, as it must.

---

## 4. The published theorems and their hypotheses

Let $x_1, \dots, x_d$ and $y_1, \dots, y_\ell$ be two families of complex numbers, each $\mathbb{Q}$-linearly independent,
and

$$K_0 = \mathbb{Q}\big(e^{x_iy_j}\big), \qquad K_1 = K_0(x_1, \dots, x_d), \qquad K_2 = K_1(y_1, \dots, y_\ell).$$

| Statement | Hypothesis | Conclusion | On the tower |
|---|---|---|---|
| Six exponentials | $d\ell > d + \ell$ | $K_0 \not\subseteq \overline{\mathbb{Q}}$ | The tower is $1 \times 5$. The conclusion is empty anyway, since $\pi$ is transcendental. |
| Small degree, line 1 [W01, Thm 2.9] | $d\ell \ge 2(d + \ell)$ | $\operatorname{trdeg}K_0 \ge 2$ | No $2 \times 2$ grid (Section 3). |
| Small degree, line 2 (Tijdeman 1971) | $d\ell \ge d + 2\ell$ | $\operatorname{trdeg}K_1 \ge 2$ | No grid. |
| Small degree, line 3 (Tijdeman 1971) | $d\ell > d + \ell$ | $\operatorname{trdeg}K_2 \ge 2$ | No grid. |
| Brownawell–Waldschmidt [W73] | $d = \ell = 2$ and $e^{x_1y_2}$, $e^{x_2y_2}$ algebraic | $\operatorname{trdeg}K_2 \ge 2$ | No grid. The algebraic values under $\mathrm{H}$ are $-1$ and $N$; see below. |
| Diaz 1989 [W01, Thm 2.7] | $d\ell > d + \ell$ and the technical hypothesis for the $x_i$ and for the $y_j$ | $\operatorname{trdeg}K_0 \ge \big[\frac{d\ell}{d+\ell}\big]$, $\operatorname{trdeg}K_1 \ge \big[\frac{d\ell+d}{d+\ell}\big]$ | No grid. The technical hypothesis is a measure of linear independence; for $1, \pi, \pi^\pi$ even linear independence is open. |
| Linear subgroup theorem (Waldschmidt) | points whose additive coordinates are algebraic and whose multiplicative coordinates are logarithms of algebraic numbers | a rank inequality (statement not re-read) | The points $(u_j, e^{u_j})$, $1 \le j \le 3$, have neither property. Only $i\pi$, and $\ln N$ under $\mathrm{H}$, qualify. |
| Nesterenko 1996 | — | $\pi, e^\pi, \Gamma(\tfrac14)$ algebraically independent | $e^\pi \notin K$ as far as is known. A grid that brings in $e^\pi$ is settled by this theorem and says nothing about the tower. |

The number of $\mathbb{Q}$-independent logarithms on one line is not a hypothesis of any row. With one
exponential function ($d = 1$) no row applies, whatever $\ell$ is. For two points this is visible in the
literature: Schanuel's conjecture for $n = 2$ is open, and it contains "$e$ and $\pi$ are algebraically
independent" as the case $(1, i\pi)$ [W14].

**Nearest proved statements.** They use the exponents $\pi^k$ where the tower has ${}^k\pi$.

**Proposition 4.1.**

1. $\operatorname{trdeg}\mathbb{Q}\big(\pi, \ln\pi, \pi^\pi, \pi^{\pi^2}, \pi^{\pi^3}\big) \ge 2$.
2. $\operatorname{trdeg}\mathbb{Q}\big(\pi, \pi^\pi, \pi^{\pi^2}, \pi^{\pi^3}, \pi^{\pi^4}\big) \ge 2$.
3. If $\pi^\pi$ and $\pi^{\pi^2}$ are both algebraic, then $\pi$ and $\ln\pi$ are algebraically independent.

*Proof.* Tijdeman's theorem as stated in [W03]: for $\alpha = (1, \pi, \pi^2)$ and $\eta = (L, \pi L)$ the field generated
by $\alpha_k, \eta_j, e^{\alpha_k\eta_j}$ has transcendence degree $\ge 2$, which is (1); for $\alpha = (1, \pi, \pi^2)$ and
$\eta = (L, \pi L, \pi^2L)$ the field generated by $\alpha_k, e^{\alpha_k\eta_j}$ has transcendence degree $\ge 2$, which is (2).
The families are $\mathbb{Q}$-independent because $\pi$ is transcendental. (3) is the theorem of [W73] with
$x = (1, \pi)$, $y = (L, \pi L)$: $e^{x_1y_2} = \pi^\pi$ and $e^{x_2y_2} = \pi^{\pi^2}$. $\square$

Call $e^{xy}$ a *tower value* if $\pm xy$ is one of $u_0, \dots, u_4$, so that $e^{xy}$ is one of $-1, \pi, w_2, w_3, w_4$ or
an inverse. Each of the three statements involves an exponential that is not a tower value: its
exponent is outside $\Sigma_\mathbb{Q}$ unless $t \le 3$. Whether such a number is algebraic over $K$ is not known, and
nothing here claims it is not. The probe lists, for six grids, the exponentials that are not tower
values:

| $x$ | $y$ | Shape | Exponentials that are not tower values |
|---|---|---|---|
| $1, \pi$ | $L, \pi L, \pi^2 L$ | $2 \times 3$ | $\pi^{\pi^2}$, $\pi^{\pi^3}$ |
| $1, \pi, \pi^2$ | $L, \pi L, \pi^2 L$ | $3 \times 3$ | $\pi^{\pi^2}$, $\pi^{\pi^3}$, $\pi^{\pi^4}$ |
| $1, \pi$ | $L, \pi L$ | $2 \times 2$ | $\pi^{\pi^2}$ |
| $1, \pi$ | $L, \pi L, w_2 L$ | $2 \times 3$ | $\pi^{\pi^2}$, $w_2^{\,w_2}$ (needs $1, \pi, \pi^\pi$ independent, which is open) |
| $i\pi, L, \pi L$ | $1, \pi, i\pi/L$ | $3 \times 3$ | $e^{i\pi^2}$, $\pi^{\pi^2}$, $e^{\pi^2/L}$ |
| $1, i$ | $i\pi, L, \pi L$ | $2 \times 3$ | $e^\pi$, $\pi^i$, $\pi^{i\pi}$ |

The fifth row is a true unconditional statement of transcendence degree $\ge 2$ for a field with seven
generators. It does not bound $t$. The sixth is implied by Nesterenko's theorem.

**Not audited.** Algebraic independence statements in several variables, the setting of Conjectures
2.4 and 2.5 of [W01]; [W04] calls the results available there "not yet satisfactory". Their hypothesis
is a matrix $(\langle x_i, y_j\rangle)$ of rank $n \ge 2$, and Theorem 3.1 says nothing about matrices of rank $2$ with
entries in $\Sigma_\mathbb{Q}$. Proposition 7.1 applies to them as far as refuting $\mathrm{H}$ is concerned.

**The algebraic values under $\mathrm{H}$.** Under $\mathrm{H}$ the logarithms of algebraic numbers in $K(i)$ that we know are
$i\pi$ and $\ln N$. The theorem of [W73] with $x = (1, \ln N/(i\pi))$ and $y_2 = i\pi$ has $e^{x_1y_2} = -1$ and
$e^{x_2y_2} = N$. For every $y_1 \notin \mathbb{Q}i\pi$ it gives two algebraically independent numbers among

$$\ln N/(i\pi),\quad y_1,\quad \pi,\quad e^{y_1},\quad e^{y_1\ln N/(i\pi)} .$$

This is true for every integer $N \ge 2$ and uses nothing about the tower. For $y_1 \in \Sigma_\mathbb{Q}$ the exponent
$y_1\ln N/(i\pi)$ of the last number is not in $\Sigma_\mathbb{Q}$ unless $t \le 3$ (Corollary 3.2), so that number is not one
of the tower values.

---

## 5. The exponent count of the method

### 5.1 The count

Let $G = \mathbb{G}_a^{d_0} \times \mathbb{G}_m^{d_1}$ with $d_0 \in \{0, 1\}$, $d = d_0 + d_1$, a one-parameter subgroup
$z \mapsto (z, e^{x_1z}, \dots, e^{x_{d_1}z})$, and a point group $Y$ of rank $\ell$ whose image lies in $G(K')$ for a field
$K'$ of transcendence degree $t$. The method takes a polynomial $P$ of degree $N^{\lambda_0}$ in $z$ and $N^{\lambda}$
in each exponential, with integer coefficients, and the values of $F(z) = P(z, e^{x_1z}, \dots)$ and of its
derivatives of order $< N^{\theta}$ at the points $\sum s_j y_j$, $0 \le s_j < N^{\rho}$. Schneider's method has $\theta = 0$.
Gel'fond's method needs the $x_i$ in $K'$. The values are to be at most $\exp(-N^{\eta})$. Up to constants
and logarithms the constraints are:

| | Constraint | Reason |
|---|---|---|
| (i) | $\lambda + \rho \le 1$, $\lambda_0 \le 1$, $\theta \le 1$ | the values are polynomials in the generators of degree and logarithmic height at most $N$ |
| (ii) | $(k+1)\,\eta \le k(d_0\lambda_0 + d_1\lambda) + 1$ | Dirichlet's box principle, with Philippon's $k$ redundant variables |
| (iii) | $\lambda + \rho \le \eta$, $\lambda_0 \le \eta$ | the growth of $F$ must not exceed its smallness (Schwarz lemma) |
| (iv) | $d_0\lambda_0 + d_1\lambda \le \ell\rho + \theta$ | the zero estimate, which is granted |

Philippon's criterion in the form of [W01, Prop. 3.2] then gives $t > \eta - 1$. Constraints (i)–(iii) and the
criterion are Steps 1–4 of [W01, §3.3] for $\mathbb{G}_m^d$. The variable $\lambda_0$ and the derivatives are added here.

**Proposition 5.1.** For $k \to \infty$ the largest $\eta$ is

$$x_S = \frac{d\,\ell}{\ell + d_1}\ \ (\text{Schneider}), \qquad x_G = \frac{d\,\ell + d_1}{\ell + d_1}\ \ (\text{Gel'fond}),$$

whenever these are $\ge 1$. For $k = 1$ and $d_0 = 0$ it is $\frac{d\ell + \ell + d}{2(\ell + d)}$.

*Proof.* A linear programme in at most five unknowns. For Schneider's method take $\lambda_0 = d_0$,
$\rho = \eta/\ell$, $\lambda = 1 - \rho$ and $\eta = d_0 + d_1\lambda$. For Gel'fond's take $\theta = 1$ and $\rho = (\eta - 1)/\ell$. The probe
solves the programme by exact vertex enumeration and compares it with the closed forms. $\square$

$x_S - 1$ and $x_G - 1$ are the bounds of Conjectures 2.1 and 2.2 of [W01] for $d_2 = 0$, and $x_S$, $x_G$ are the
quantities in Theorems 2.7 and 2.9 there. The value for $k = 1$ is the exponent written in [W01, §3.3].
The published statements read $t > x - 1$, that is $t \ge [x]$, under the hypothesis $x > 1$.

### 5.2 Benchmarks

The count is used only after it reproduces the following from $(d_0, d_1, \ell)$ alone (O4). All $14$ checks
pass. The six exponentials theorem and lines 1 to 3 are checked for all $1 \le d, \ell \le 8$.

| Published statement | Shape $(d_0, d_1, \ell)$, method | In terms of the count |
|---|---|---|
| Six exponentials: $d\ell > d + \ell$ | $(0, d, \ell)$, Schneider | $x_S > 1$ |
| Four exponentials is open | $(0, 2, 2)$, Schneider | $x_S = 1$ exactly: no conclusion |
| Line 1: $d\ell \ge 2(d + \ell)$ | $(0, d, \ell)$, Schneider | $x_S \ge 2$ |
| Line 2: $d\ell \ge d + 2\ell$ | $(0, d, \ell)$, Gel'fond | $x_G \ge 2$ |
| Line 3: $d\ell > d + \ell$ | $(1, d, \ell)$, Gel'fond | $x_G > 2$ |
| Brownawell–Waldschmidt needs two algebraic values | $(1, 2, 2)$, Gel'fond | $x_G = 2$ exactly: the boundary of line 3 |
| Hermite–Lindemann | $(1, 1, 1)$, Gel'fond | $x_G = \frac32$, $t \ge 1$ |
| Gel'fond–Schneider | $(1, 1, 2)$ Schneider; $(0, 2, 1)$ Gel'fond | $x = \frac43$, $t \ge 1$ |
| Tijdeman 1971, three cases [W03] | $(0, 3, 3)$, $(0, 4, 2)$, $(1, 3, 2)$, Gel'fond | $t \ge 2$ in each |
| Gel'fond 1949, $\beta$ cubic | $(0, 3, 3)$, Gel'fond | $[x_G] = 2$ |
| Diaz, [W01, Cor. 2.8]: $\big[\frac{d+1}{2}\big]$ | $(0, d, d)$, Gel'fond, $2 \le d \le 12$ | $[x_G] = \big[\frac{d+1}{2}\big]$ |
| Direct count of [W01, §3.3] | $(0, d, \ell)$, $k = 1$ | $\frac{d\ell + \ell + d}{2(\ell + d)}$ |
| Linear programme against closed forms | ten shapes | equal |

True negative for the count: one exponential on $\mathbb{G}_m$ with any number of points gives $x_S \le 1$ and no
conclusion.

The count does not predict what happens when $x$ is exactly an integer. Whether the published
statement includes the boundary ("$\ge$" in lines 1 and 2, "$>$" in line 3, an extra hypothesis for
Brownawell–Waldschmidt) is taken from the sources. This does not matter for the tower, where every
exponent is strictly between $1$ and $2$ or equal to $1$.

### 5.3 The tower

**Corollary 5.2.** By Corollary 3.3 the shapes that the tower offers are $(1, 1, r)$ and $(1, m, 1)$ with
$r, m \le 5$. Their exponents are

| Shape | $x_S$ | $x_G$ | Output |
|---|---|---|---|
| $(1, 1, r)$: $e^z$ at $r$ independent points of $\Sigma$ | $\frac{2r}{r+1}$ | $\frac{2r+1}{r+1}$ | $t \ge 1$ |
| $r = 5$ | $\frac53$ | $\frac{11}{6}$ | $t \ge 1$ |
| $(1, m, 1)$: $e^{xz}$, $x \in \{1, \pi, w_2, w_3, i\pi/L\}$, at the point $L$ | $1$ | $\frac{2m+1}{m+1}$ | $t \ge 1$ |

All are below $2$, for every $r$ and every $m$. The supremum over $r$ is $2$ and is not attained. So no
number of independent logarithms on one line gives transcendence degree $2$ by this method, and
adjoining $i\pi$ raises $r$ by one and nothing else.

To refute $\mathrm{H}$ the exponent would have to reach $5$. In the count, with both families adjoined, a
square grid reaches $x_G = \frac d2 + 1 = 5$ at $8 \times 8$. (The published bound for $K_2$ under the technical
hypothesis was not legible in the scan of [W01].) The tower supplies $1 \times 5$.

**Remark** (O3 for these statements). Nothing in Sections 3 to 5 uses $\pi$ beyond its type.
Theorem 3.1 is a statement about the free ring. The count depends on the shape $(d_0, d_1, \ell)$ only.
Proposition 4.1 holds with any transcendental base $c > 1$ in place of $\pi$, and Lemma 1.1(2) with any
non-integer real base $> 1$. So these statements are the same at $\pi$ and at a base $c$ with ${}^4c \in \mathbb{Z}$,
and they carry no information about $\mathrm{H}$. (A super-root $t_N$ is transcendental under Schanuel's
conjecture, `superroot_real_schanuel_transcendental`; unconditionally that is open, and its rational
case is `R4.4a`.)

### 5.4 A single Laurent determinant

Take the $L = AK$ functions $z^a e^{kz}$ ($a < A$, $k < K$), points $\sum m_j u_j$ with $\lvert m_j\rvert \le S$ out of a group of rank
$r$, and derivatives of order $< T$. Put $A = L^{\alpha}$, $S = L^{\sigma}$, $T = L^{\theta}$.

**Proposition 5.3.** The determinant $\Delta$ is a polynomial in the generators of degree and logarithmic
height about $L^{\nu}$ with $\nu = 1 + \max(\alpha,\ 1 - \alpha + \sigma,\ \theta)$, and $\theta + r\sigma \ge 1$ rows are needed. Laurent's lemma
(Section 6) gives $\lvert\Delta\rvert \le \exp(-cL^2)$ at best. The exponent $a = 2/\nu$ of $\Delta$ in Philippon's criterion is at
most

$$\frac{4r}{3r+1} \ \ (T = 1), \qquad \frac{4r+2}{3r+2} \ \ (\text{with derivatives}), \qquad \text{both} < \frac43 .$$

*Proof.* Each row has degree about $\max(A, KS)$ and height about $\max(A, T)$, up to logarithms, and
there are $L$ rows. Minimise $\max(\alpha, 1 - \alpha + \sigma, \theta)$ subject to $\theta + r\sigma \ge 1$: for $\theta = 0$ take $\sigma = \frac1r$,
$\alpha = \frac{r+1}{2r}$; otherwise $\sigma = \frac{1}{2r+1}$, $\alpha = \theta = \frac{r+1}{2r+1}$. The bound $\frac43$ holds for any choice, because one
of $A, K$ is at least $\sqrt L$. $\square$

**Remark 5.4** (what a contradiction needs). In a field of transcendence degree $t$, Dirichlet's box
principle gives for every $N$ a nonzero polynomial of degree $\le N$ and height $\le e^N$ whose value at the
generators is at most $\exp(-cN^{t+1})$. So a nonzero value of size $\exp(-N^a)$ is no contradiction unless
$a \ge t + 1$.

**Corollary 5.5** (critical degree). A nonvanishing Laurent determinant on $\Sigma$ has $a < \frac43$. It contradicts
$t = 0$ and no larger value. $t = 0$ is excluded by Lindemann's theorem, and $\mathrm{H}$ allows $t$ up to $4$.

---

## 6. Where holomorphy enters

### 6.1 Laurent's lemma

**Lemma 6.1** (Laurent). Let $f_1, \dots, f_L$ be entire, $\lvert\zeta_\mu\rvert \le r$ for $\mu = 1, \dots, L$, and $R > r$. Then

$$\big\lvert\det\big(f_\lambda(\zeta_\mu)\big)\big\rvert \;\le\; \Big(\frac{r}{R}\Big)^{L(L-1)/2} L!\ \prod_{\lambda}\,\max_{\lvert z\rvert = R}\lvert f_\lambda(z)\rvert .$$

*Proof.* $\Psi(s) = \det(f_\lambda(s\zeta_\mu))$ is entire. Expanding each $f_\lambda$ in its Taylor series,
$\Psi(s) = \sum \prod_\lambda a_{\lambda, n_\lambda}\, s^{\sum n_\lambda}\det(\zeta_\mu^{n_\lambda})$, and $\det(\zeta_\mu^{n_\lambda}) = 0$ unless the $n_\lambda$ are distinct. So
$\Psi$ vanishes at $0$ to order $\ge 0 + 1 + \dots + (L-1)$. Apply the maximum principle to
$\Psi(s)/s^{L(L-1)/2}$ on $\lvert s\rvert \le R/r$. $\square$

The only analytic input is the order of vanishing of $\Psi$ at $0$. For $f = z^a e^{kz}$ the product on the
right is $R^{\sum a}e^{R\sum k}$ and the best radius is $R = A$.

### 6.2 The anisotropic model

For real $b$ let $E_b(x + iy) = \exp(x + iby)$, the model of `CauchyRiemannAndDim3.lean`. At a base $t$
with $b = \pi/t$ it satisfies $E_b(it) = -1$ and $E_b = \exp$ on $\mathbb{R}$. Write $\ell_b(\zeta) = \operatorname{Re}\zeta + ib\operatorname{Im}\zeta$ and

$$\Psi_b(s) = \det\Big((s\zeta_\mu)^a\,E_b(s\zeta_\mu)^k\Big)_{\mu;\ (a,k)} = \det\Big((s\zeta_\mu)^a\,e^{ks\,\ell_b(\zeta_\mu)}\Big), \qquad 0 \le a < A,\ 0 \le k < K,$$

an entire function of $s$. On the lattice of the base $t$, $\zeta = m_1\ln t + im_0t$ and $\ell_b(\zeta) = m_1\ln t + im_0\pi$.

**Proposition 6.2.**

1. $\operatorname{ord}_0\Psi_1 = \frac{L(L-1)}{2}$ for distinct points, $L = AK$.
2. $\operatorname{ord}_0\Psi_b \ge \frac{AK(A+K-2)}{2}$, and the coefficient of that order is the bivariate determinant
   $D_2(b) = \det\big(\zeta_\mu^a\,\ell_b(\zeta_\mu)^n\big)_{a < A,\ n < K}$.
3. If all $\zeta_\mu$ are real, or all are purely imaginary, then $\operatorname{ord}_0\Psi_b = \frac{L(L-1)}{2}$ for every $b \ne 0$.
4. On the cell $\{0, \lambda, i\tau, \lambda + i\tau\}$ with the functions $1, z, E_b, zE_b$:
   $$\Psi_b(s) = \lambda^2\tau^2(1 - b^2)\,s^4 + O(s^5), \qquad \Psi_1(s) = \tfrac{1}{12}\lambda^2\tau^2(\lambda^2 + \tau^2)\,s^6 + O(s^7).$$
   On the triangle $\{0, \lambda, i\tau\}$ with $1, z, E_b$: $\ \Psi_b(s) = i\lambda\tau(b - 1)\,s^2 + O(s^3)$.

*Proof.* (1) The coefficient of $s^{L(L-1)/2}$ is the Vandermonde determinant of the $\zeta_\mu$ times the
determinant of the first $L$ Taylor coefficients of the $f_\lambda$. The latter is a Wronskian at $0$ of $L$
independent solutions of a linear differential equation of order $L$ with constant coefficients, so it
is not zero. (2) Expand $e^{ks\ell} = \sum_n k^n s^n\ell^n/n!$. The term with exponents $n_{a,k}$ carries
$\det(\zeta_\mu^a\ell_\mu^{n_{a,k}})$, which vanishes unless the pairs $(a, n_{a,k})$ are distinct. For fixed $a$ the $K$ numbers
$n_{a,k}$ are then distinct, so the total degree is at least $K\frac{A(A-1)}{2} + A\frac{K(K-1)}{2}$. At that degree the
coefficient is $D_2(b)\cdot\det(k^n/n!)_{k,n<K}^{\,A}$, and $\det(k^n/n!) = 1$. (3) On real points $\ell_b(\zeta) = \zeta$. On
imaginary points $\ell_b(\zeta) = b\zeta$, so the functions are the holomorphic $z^a e^{kbz}$. (4) Direct expansion,
done exactly in the probe. $\square$

For $b = 1$ the determinant $D_2$ has equal columns and vanishes. The triangle formula is the
determinant form of `hasDerivAt_anisoExp_iff`: with $\partial_x E_b(0) = 1$ and $\partial_y E_b(0) = ib$,
$i\lambda\tau(b - 1) = \lambda\tau\,(\partial_y E_b - i\,\partial_x E_b)(0)$, the Cauchy–Riemann defect at $0$.

**Proposition 6.3** (the model is a true negative for the method). For $E_b$ with $b \ne 1$ on a mixed
grid the Schwarz gain of $\Delta = \Psi_b(1)$ is governed by $\frac{L(A+K-2)}{2} \le L\max(A, K)$, while the degree of $\Delta$
is at least about $L\max(A, K)$. Its exponent in Philippon's criterion is at most $1$. For $\exp$ it reaches
$\frac{4r}{3r+1}$. The difference $\frac{r-1}{3r+1}$ is what holomorphy contributes.

So in the world of the model at a super-root $t_N$, where the arithmetic data are those of the
method and ${}^4t_N = N$ is true, the method produces no abnormal smallness and no contradiction.
That is the required behaviour on a true negative.

### 6.3 The two decoys of a base $t \ne \pi$

| Decoy | Holomorphic | Values at $i t\,\mathbb{Z}$ | ${}^4t = N$ | Step that fails |
|---|---|---|---|---|
| Anisotropic $E_b$, $b = \pi/t$ | no | $\pm 1$ | yes for super-roots | Schwarz lemma: order $\frac{AK(A+K-2)}{2}$ |
| True $\exp$ at $t$ | yes | $e^{imt} \ne \pm 1$ | yes for super-roots | arithmetic: the values at the imaginary points leave the field |

A mechanism that uses only real points is satisfied by the first decoy in every step. A mechanism
that does not use the algebraic value at the imaginary point is satisfied by the second. Section 8.5
certifies both rows on the $23$ red-team bases.

**Remark 6.4** (scale; an estimate, not a theorem). To first order in $b - 1$, replacing one column
$z^a e^{kz}$ by its anisotropic perturbation lowers the order of vanishing by $L - 2$. At dilation $1$, with
ratio $E = R/r$, the Schwarz inequality can see the anisotropy only if $(L - 2)\ln E$ is about
$\ln(1/\lvert b - 1\rvert)$. For the super-roots nearest to $\pi$ this is $\ln N + \ln\Omega_4 = 1.534 \times 10^{18}$, the scale of the
Round 3 brute-force budget, where $\Omega_4 = 1.5557 \times 10^{20}$ is the logarithmic derivative of ${}^4x$ at $\pi$.

---

## 7. The barrier filter, and what would suffice

**Proposition 7.1.** In the model $(R, E)$ of `ORDERED_EXP_BARRIER_STUDY.md`, Theorem 6.1, every finite
dimensional $\mathbb{Q}$-space $U$ satisfies $\operatorname{trdeg}(U \cup E(U)) \ge \dim U - 1$, with $\ge \dim U$ unless $U$ contains the
five-point span $D_0$. In particular:

1. Schanuel's inequality holds there for every space of dimension $\le 4$, hence for the products of
   every $2 \times 2$ grid.
2. For a $d \times \ell$ grid, $\operatorname{trdeg}\mathbb{Q}(x_i, y_j, E(x_iy_j)) \ge \max(d, \ell) - 1 \ge \big[\frac{d\ell}{d+\ell}\big]$.

Yet ${}^4\pi_R = N$ in that model. So no statement whose conclusion is at most $\dim - 1$ refutes $\mathrm{H}$.

*Proof.* Loc. cit.: $\delta(U) \ge \delta(U \cap D_0)$, $\delta(D_0) = -1$ and $\delta \ge 0$ on proper subspaces of $D_0$. The products
of a $d \times \ell$ grid span a space of dimension $\ge \max(d, \ell)$, and $\frac{d\ell}{d+\ell} < \min(d, \ell)$. $\square$

In that model the tower field has transcendence degree $4$. The model does not decide whether
$t \ge 2$ for the real numbers; it shows that $t \ge 2$ is not the missing step.

**What would suffice.** Each item enters the ledger as `restatement (conditional)` with no
unconditional credit.

| Goal | Sufficient statement | Status |
|---|---|---|
| $\neg\mathrm{H}$ | Schanuel's inequality on $\Sigma_\mathbb{Q}$, that is $\delta(D_0) \ge 0$ | open; this is the Round 2 reduction |
| $t \ge 2$ | Schanuel's conjecture for the two points $i\pi, \ln\pi$ ($\pi$ and $\ln\pi$ algebraically independent) | open; even the irrationality of $\ln\pi$ is open [W14] |
| $t \ge 2$ under $\mathrm{H}$ | $\pi$ and $\ln N$ algebraically independent | open; even $\operatorname{trdeg}\mathbb{Q}(\mathcal{L}) \ge 2$ is open [W14] |
| $\pi, \ln\pi$ independent | $\pi^\pi$ and $\pi^{\pi^2}$ both algebraic (Proposition 4.1) | a theorem with a hypothesis that is expected to be false |

---

## 8. Certified numbers

All numbers are produced by `python -m prm_search.double_lock_laurent_probe --write-snapshot`
(about 3 s) and stored in the snapshot file.

### 8.1 Constants

$\pi$, $L$, $w_2$, $w_3$ and $w_3L$ are enclosed by `mpmath` interval arithmetic and by MPFR with directed
rounding, at $800$ bits. The enclosures overlap and are narrower than $2^{-729}$.

| Constant | Value |
|---|---|
| $L = \ln\pi$ | $1.14472988584940017414342735135\ldots$ |
| $w_2 = \pi^\pi$ | $36.4621596072079117709908260226\ldots$ |
| $w_3 = {}^3\pi$ | $1340164183006357435.29744912964\ldots$ |
| $w_3L$ ($= \ln N$ under $\mathrm{H}$) | $1534125992232322191.60332793076\ldots$ |
| $\log_{10}{}^4\pi$ | $666262452970848503.9581$ |

$N$ and $\exp(w_3L)$ cannot be evaluated. Every numeric determinant below uses the points
$i\pi, L, \pi L, w_2L$ with small coefficients; $N$ enters only as a symbol.

### 8.2 Bounded exclusion of relations

Let $x = (1, \pi, w_2, w_3)$, $C = 10^{120}$ and $X_i$ integers with $\lvert X_i - Cx_i\rvert \le 1$. A relation $m$ with
$\max\lvert m_i\rvert \le M$ gives the nonzero lattice vector $(m, \sum m_iX_i)$ of length at most $\sqrt{20}\,M$ in the lattice
spanned by the rows $(e_i, X_i)$. Exact LLL reduction gives a basis whose shortest Gram–Schmidt vector
has length $10^{34.485}$. Hence no relation exists with

$$0 < \max\lvert m_i\rvert \le 6\,825\,029\,851\,305\,265\,945\,070\,076\,610\,994\,778 \approx 10^{33.83}.$$

The reduced basis is checked to span the same lattice. Control: for $y = 3 + 2\pi - 5\pi^\pi$ in place of
$w_3$ the certified bound drops to $1$, below the planted coefficient $5$. PSLQ at $150$ digits finds no
relation up to $10^{18}$; that is evidence only.

### 8.3 Grids

Thirteen tower monomials ($1, i, \pi, \pi^2, w_2, w_3, i\pi, L, \pi L, \pi^2L, w_2L, w_3L, i\pi/L$) give $132\,496$
pairs $(X, Y)$ with $2 \le \lvert X\rvert, \lvert Y\rvert \le 3$. For each, the products $x_iy_j$ that are not $\pm$ a generator of $\Sigma$ are
counted.

| Exponentials that are not tower values | $0$ | $1$ | $2$ | $3$ | $\ge 4$ |
|---|---|---|---|---|---|
| Grids | $0$ | $42$ | $672$ | $3\,452$ | $128\,330$ |

Controls: the $1 \times 5$ configuration and the $4 \times 1$ configuration need $0$.

### 8.4 Orders of vanishing (exact Gaussian-integer arithmetic)

| Functions | Points | $b = 1$ | $b = \frac57$ | $b = \frac98$ | $\frac{L(L-1)}{2}$ | $\frac{AK(A+K-2)}{2}$ |
|---|---|---|---|---|---|---|
| $A = K = 2$ | mixed $2 \times 2$ cell | $6$ | $4$ | $4$ | $6$ | $4$ |
| $A = 3$, $K = 2$ | mixed $3 \times 2$ cell | $15$ | $9$ | $9$ | $15$ | $9$ |
| $A = 2$, $K = 3$ | mixed $3 \times 2$ cell | $15$ | $9$ | $9$ | $15$ | $9$ |
| $A = K = 2$ | four real points | $6$ | $6$ | $6$ | $6$ | — |
| $A = K = 2$ | four imaginary points | $6$ | $6$ | $6$ | $6$ | — |

### 8.5 The decoys (interval arithmetic at $700$ digits)

Two-radius form of the Schwarz inequality on the unit cell, with the holomorphic order $6$:

$$\lvert\Psi(s_1)\rvert \;\le\; \Big(\frac{s_1}{s_2}\Big)^6 \max_{\lvert s\rvert = s_2}\lvert\Psi(s)\rvert, \qquad s_2 = \tfrac14 .$$

The right side is bounded above by Hadamard's inequality. A *violation* is a certified lower bound of
the left side above a certified upper bound of the right side. Each decoy value is taken as an
interval of half-width $10^{-510}$ around its stored $520$ digits.

| Base $t$ | $\log_{10}\lvert\pi/t - 1\rvert$ | $s_1$ | $\log_{10}\lvert\Psi_b(s_1)\rvert \ge$ | $\log_{10}$ allowed | $\log_{10}\lvert e^{it} + 1\rvert \ge$ |
|---|---|---|---|---|---|
| ${}^4t = 10$, $t = 1.7343\ldots$ | $-0.09$ | $2^{-13}$ | $-15.34$ | $-18.68$ | $0.11$ |
| ${}^4t = 10^{10^{13}}$, $t = 3.0138\ldots$ | $-1.37$ | $2^{-15}$ | $-18.08$ | $-22.11$ | $-0.89$ |
| ${}^4t = 2^{2213275961092431622}$ | $-20.90$ | $2^{-47}$ | $-76.08$ | $-79.89$ | $-20.41$ |
| ultra-near, below $\pi$ | $-157.19$ | $2^{-274}$ | $-485.71$ | $-489.89$ | $-156.70$ |
| ultra-near, above $\pi$ | $-156.50$ | $2^{-272}$ | $-482.61$ | $-486.28$ | $-156.00$ |
| $3\pi$ | $-0.18$ | $2^{-13}$ | $-13.05$ | $-17.70$ | $e^{it} = -1$ |
| $3.110001\ldots$ (Liouville type) | $-1.99$ | $2^{-16}$ | $-19.86$ | $-23.90$ | $-1.50$ |

Totals over the $23$ bases of `redteam_filter`:

| Test | Count |
|---|---|
| anisotropic model violates the inequality on the mixed cell | $23$ of $23$ |
| coefficient $\lambda^2(t^2 - \pi^2)$ certified nonzero | $23$ of $23$ |
| same test on four real points: violations | $0$ of $23$ (the inequality is certified to hold at $23$) |
| true exponential: $e^{it} + 1 \ne 0$ certified | $20$ of $23$ (the other three are $3\pi, 5\pi, 7\pi$, outside $(3,4)$) |
| fourth super-roots broken by both tests | $12$ of $12$ |

The coefficient is $\lambda^2(t^2 - \pi^2)$, so "violated at every decoy" is equivalent to $t \ne \pi$. The count $23$ of
$23$ certifies that the Schwarz step detects the anisotropy at every scale down to $10^{-157}$. It is
not an independent way to pin $\pi$, and it gives the mechanism no power on $\mathrm{H}$ (Section 8.8).

At $\pi$ the inequality holds at $s_1 = 2^{-8}, 2^{-64}, 2^{-280}$, and $\Psi_1(s_1)/(c_6s_1^6) \to 1$ with
$c_6 = \frac{1}{12}L^2\pi^2(L^2 + \pi^2) = 12.0494373869\ldots$ Negative control: on an interval of half-width $10^{-600}$
around $\pi$ the test reports neither a nonzero coefficient nor a violation.

### 8.6 Laurent's bound at dilation $1$ on $\mathbb{Z}L + \mathbb{Z}i\pi$

The $L$ lattice points nearest to $0$, functions $z^ae^{kz}$, determinant by interval Gaussian elimination.

| $A, K$ | $L$ | $r$ | $\log_{10}\lvert\Delta\rvert$ | $\log_{10}$ bound, $R = r$ | $\log_{10}$ bound, $R = A$ | Gain |
|---|---|---|---|---|---|---|
| $2, 2$ | $4$ | $2.29$ | $0.94$ | $4.09$ | — | $0$ |
| $3, 2$ | $6$ | $3.14$ | $1.88$ | $9.93$ | — | $0$ |
| $6, 2$ | $12$ | $3.43$ | $8.57$ | $33.70$ | $31.67$ | $2.04$ |
| $10, 2$ | $20$ | $4.65$ | $19.83$ | $98.71$ | $88.71$ | $10.00$ |
| $14, 2$ | $28$ | $5.72$ | $38.51$ | $202.18$ | $176.37$ | $25.82$ |

The bound holds in every row and the Schwarz gain grows with $L$. At these sizes the bound is far
above the determinant; it is an inequality, not a smallness statement.

### 8.7 Formal determinants

The determinant $\det(\zeta^a(e^\zeta)^k)$ on a set of lattice points is one polynomial in the generators for
every base. At a base $c$ it is the determinant of $\exp$ if $e^{ic} = -1$, and of the anisotropic model
otherwise.

| Points | Polynomial | Value at $\pi$ |
|---|---|---|
| $0, L, i\pi, L + i\pi$ | $p\,(4l^2 - p(p-1)^2)$ | $-28.79908819480011187920\ldots$ |
| $m_1L + m_0i\pi$, $m_1 \le 2$, $m_0 \le 1$ | $2l^2p^3\,(p(p-1)^2 - 4l^2 - l(p^2-1))\,(p(p-1)^2 - 4l^2 + l(p^2-1))$ | $-1548.44119213459563707\ldots$ |
| $0, L, \pi L, w_2L$ | $l^2(w_2 - 1)\,(p^2w_2 - p^2w_3 + p^2 - 2pw_2 + w_2w_3)$ | $1.656110455488275 \times 10^{21}$ |
| $0, i\pi, w_2L, w_3L$ | degree $5$ in $p, l, w_2, w_3, w_4$ | not computable: contains $w_4$ |

Each computable value is obtained twice, by substituting interval values into the exact polynomial
and by a direct interval determinant with $\exp$; the two enclosures overlap. The last row shows what
$\mathrm{H}$ changes: five generators become four.

### 8.8 The Stage B gate

| Mechanism | Sound | Reward | Reason |
|---|---|---|---|
| Five independent logarithms, hence a subgroup or large-degree theorem, hence $t \ge 2$ | no | $-\infty$ | independence on one line is not a hypothesis of these theorems |
| Laurent determinant on real tower points only | yes | $-\infty$ | satisfied step by step by the anisotropic model at every super-root |
| Laurent determinant on the mixed lattice, Schwarz lemma, Liouville inequality | yes | $0$ | both decoys fail a step; the contradiction needs $t = 0$ |
| Auxiliary function on the mixed lattice, Philippon's criterion | yes | $0$ | exponent below $2$ for every rank; a degree bound refutes $\mathrm{H}$ only at $5$ |
| Brownawell–Waldschmidt with the values $-1$ and $N$ | yes | $0$ | true for every integer $N$; holds in the barrier model |

The route is sound where it is stated correctly and has no power on the target: reward $0$.

---

## 9. Three ways we might fool ourselves

1. *"Four independent logarithms are enough for a large-degree theorem."* The rank of $\Sigma$ is at
   least $4$, and that is a theorem. But the hypothesis of the theorems is a rectangle $\{x_iy_j\}$ with
   two independent $x$ and two independent $y$. A rank on one line is the shape of Schanuel's
   conjecture, where already two points are out of reach.
2. *"$\mathrm{H}$ makes the transcendence degree small."* It lowers the upper bound from $5$ to $4$. The
   contradiction has to come from a lower bound of $5$, and $t \ge 2$ would not be a step towards it:
   the barrier model has $t = 4$ and ${}^4\pi_R = N$.
3. *"The numerics show the rank is $5$."* They exclude relations with coefficients up to $10^{33.8}$. A
   relation with larger coefficients is not excluded by any computation.

---

## 10. Sources, O5 rows and dated check (2026-11-28)

"Read" means the statement was read in the cited file on 2026-11-28. Two of the files are scans
whose text layer does not show the difference between $\ge$ and $>$; where that matters it is said.

* **[W73]** M. Waldschmidt, *Solution du huitième problème de Schneider*, J. Number Theory 5 (1973),
  191–202. Read (scan on the author's page): the Théorème, "si les deux nombres $e^{x_1y_2}$ et $e^{x_2y_2}$
  sont algébriques, alors deux au moins des nombres $x_i, y_j, e^{x_iy_j}$ sont algébriquement
  indépendants", and Corollaire 1. The paper ends with the conjecture that one algebraic value
  suffices.
* **[W01]** M. Waldschmidt, *Algebraic independence in algebraic groups. Part II: large transcendence
  degrees*, Chapter 14 of Nesterenko–Philippon (eds.), LNM 1752 (2001), 213–226. Read (scan):
  Conjectures 2.1–2.5, Definition 2.6 (technical hypothesis), Theorem 2.7 (Diaz), the Remark
  "$t > x - 1$ if and only if $t \ge [x]$", Corollary 2.8, Theorem 2.9, Propositions 3.2 and 3.3, §3.3. The
  inequality signs in Theorem 2.9 were fixed with [W04] (line 1), [W03] (lines 2 and 3) and the
  Brownawell–Waldschmidt clause of Theorem 2.9 itself (line 3 is strict). The formulas of
  Conjectures 2.1 and 2.2 were reconstructed from a damaged text layer as
  $t > \frac{d\ell}{\ell + d_1 + 2d_2} - 1$ and $t > \frac{(d-1)\ell}{\ell + d_1 + 2d_2}$; this agrees with the two Examples that follow
  them in the chapter and with Theorems 2.7 and 2.9. The sentence "these are the only known results
  which do not require a Technical Hypothesis" is from this chapter.
* **[W03]** M. Waldschmidt, slides *Tijdeman's mathematical contributions related to transcendental
  numbers*, Leiden, 30 July 2003. Read: Tijdeman's theorem (Indag. Math. 33 (1971), 146–162) in the
  three cases $m = \ell = 2$; $m = 2, \ell = 1$; $m = 3, \ell = 1$. Tijdeman's paper itself was not read.
* **[W04]** M. Waldschmidt, *Open Diophantine Problems*, Moscow Math. J. 4 (2004),
  arXiv:math/0312440. Read (TeX source): Schanuel's conjecture; algebraic independence of
  logarithms; four exponentials; "the $d\ell$ numbers cannot all be algebraic, provided that
  $d\ell > d + \ell$"; "$d\ell \ge 2(d + \ell)$ … two at least … are algebraically independent"; the paragraph on
  the technical hypothesis. It cites item 11.17 of Waldschmidt's 2000 book as a *conjecture*.
* **[W14]** M. Waldschmidt, *Schanuel's Conjecture: algebraic independence of transcendental numbers*,
  Colloquium De Giorgi, 2014. Read: Schanuel for $n = 2$ "is not yet known", with the case $(1, i\pi)$;
  the list of numbers "none of them is known to be irrational", which contains $\pi^\pi$, $\pi^{\pi^\pi}$ and
  $\log\pi$; "an open problem is to prove that the transcendence degree … of $\mathbb{Q}(\mathcal{L})$ … is at least 2";
  Nesterenko's theorem.
* **[Mas25]** H. Massold, *Transcendence degrees of fields generated by exponentials of products*,
  arXiv:2506.01123 (1 June 2025, unrefereed). Read: abstract only. It states that $T \ge \frac{mn}{m+n} - 1$
  "could only be proved under additional hypotheses". Round 3 recorded a flaw in this preprint;
  nothing here depends on it.
* **Not read.** M. Laurent, *Linear forms in two logarithms and interpolation determinants*, Acta
  Arith. 66 (1994): Lemma 6.1 is proved above. Waldschmidt's 2000 book: the linear subgroup theorem
  is used only through the shape of its hypothesis, quoted from memory. The papers of Diaz,
  Philippon, Brownawell, Chudnovsky and Nesterenko are quoted through [W01] and [W14].
* **Search.** Two web searches on 2026-11-28 for results of 2024–2026 on the technical hypothesis and
  on $\pi^\pi$, $\ln\pi$ found no unconditional result. This is not a full literature sweep.
* **Lean.** `PiTower.CauchyRiemannAndDim3.dim_span_superroot_ge_three` and `hasDerivAt_anisoExp_iff`.
  No Lean was written for this note.

| ID | Novelty tag | Evidence class | External / human gate | Dated check |
|---|---|---|---|---|
| `fable52-r4-double-lock-laurent-004`, Sections 1–7 (Lemma 1.1, Theorem 3.1, Propositions 4.1, 5.1, 5.3, 6.2, 6.3, 7.1) | `routine` | `LLM-audited (unrefereed)` | `no` | 2026-11-28 |
| `fable52-r4-double-lock-laurent-004`, Section 8 (N1–N7) | `numerical` | `certified computation` | `no` | 2026-11-28 |

*Why `routine`.* Theorem 3.1 is unique factorisation. Proposition 4.1 instantiates published theorems.
Section 5 is the standard parameter count. Proposition 6.2 is the proof of Laurent's lemma, read for a
non-holomorphic function. The count of Section 5 and Proposition 5.3 are a model of a method, not a
theorem about all methods.

---

## Appendix A. Notes on the brief

| Point in the brief | Finding |
|---|---|
| "$\{i\pi, \log\pi\}$ and $\{1, i, \pi\}$ are $\mathbb{Q}$-linearly independent" | Correct. Lemma 1.1. |
| "$\{i\pi, \log\pi, \pi\log\pi, \pi^\pi\log\pi, {}^3\pi\log\pi\}$ has unconditional $\mathbb{Q}$-rank $\ge 4$" | Correct. Lemma 1.1. |
| "Apply Waldschmidt's subgroup or large transcendence degree theorem to $d \ge 4$ independent logarithms" | Not applicable. Those theorems need a grid $\{x_iy_j\}$ with $d, \ell \ge 2$ or algebraic points (Section 4). The tower is $1 \times 5$ (Section 3). |
| "Does the trdeg $\ge 2$ theorem at $(i\pi, \log\pi, \pi\log\pi)$ and $(1, \pi, i\pi/\log\pi)$ prove $\operatorname{trdeg}\mathbb{Q}(\pi, \log\pi, \pi^\pi) \ge 2$?" | No. It proves transcendence degree $\ge 2$ for a field with the three further numbers $e^{i\pi^2}$, $\pi^{\pi^2}$, $e^{\pi^2/\ln\pi}$ (Section 4). |
| "Can we prove $\operatorname{trdeg}\mathbb{Q}(\pi, \log\pi, \pi^\pi, {}^3\pi) \ge 2$ unconditionally right now?" | Not by any statement checked here. The proved bound is $1$. Section 7 lists what would give $2$. |
| "${}^4\pi = N$ gives trdeg $\le 3$, or $\le 2$" | No. It gives $\le 4$ for $\mathbb{Q}(\pi, \log\pi, \pi^\pi, {}^3\pi)$, which holds without it too. The field $\mathbb{Q}(\pi, \pi^\pi, {}^3\pi)$ of the exponentials has $\le 3$ with or without it. |
| "The critical transcendence degree $t^*$ below which a zero-free Laurent determinant gives a contradiction" | $t^* = 1$: the contradiction needs $t = 0$ (Corollary 5.5). |
| "Holomorphy enters exclusively through Schwarz–Jensen on a disc with real and imaginary grid points, which fails for the anisotropic decoy" | Confirmed and made exact: Proposition 6.2, certified in Section 8.5. On real points alone and on imaginary points alone it does not fail. |
| "Brownawell–Masser" and "Waldschmidt 2000, Cor. 11.17" | The degree-$2$ theorems are those of Tijdeman, Brownawell and Waldschmidt. [W04] cites item 11.17 of the 2000 book as a conjecture. The book was not opened. |
| `.venv/bin/pytest pitower/prm_search/test_double_lock_laurent.py -q` | This worktree has no `.venv`. The tests were run from the repository root with the interpreter of the main checkout, `pitower/.venv/bin/pytest`; imports resolve to this worktree. |
