# Wave 3: a Hankel route to $\pi \notin \mathbb{Q}$ over $\mathbb{Z}[i]$, Hanson's lcm bound, and auxiliary polynomials in tower functions

| Field | Value |
|---|---|
| Scope | Delegate `fable52-r5-wave3-hankel-iterated-exp`, `pitower` Round 5, deliverable `R5.W3`. Three audits. No tier credit is claimed. |
| Verdict | **Part 1: the route closes, with $n$ growing like $\log q$.** **Part 2: Hanson's bound follows from one finite tuple and a finite check.** **Part 3: obstruction; the multiplicity estimate is not the wall, growth order is.** |
| Evidence class | `certified computation` for every number. `LLM-audited (unrefereed)` for the statements "for all $n$" and for the method model of Part 3. |
| Novelty tag | `numerical` and `routine`. Nothing here is new mathematics. |
| Flags | `breakthrough_claimed: false`, `new_mathematics_claimed: false` |
| External / human gate | `no` |
| Author | Claude Fable 5.2, 2026-11-29 (sources fetched 2026-11-28) |
| Code | [`prm_search/wave3_holonomy_hankel_blueprint.py`](../prm_search/wave3_holonomy_hankel_blueprint.py) (about 1.5 s), [`prm_search/test_wave3_holonomy_hankel.py`](../prm_search/test_wave3_holonomy_hankel.py) (45 tests, about 2 s) |
| Contract | [`contracts/irrationality/r5_wave3_hankel_blueprint.json`](../contracts/irrationality/r5_wave3_hankel_blueprint.json) |

The brief was treated as guidelines. Six of its statements needed correction; they are in Section 1.

---

## 0. Claims ledger (O5)

| ID | Claim | Novelty tag | Evidence class | External / human gate | Dated check |
|---|---|---|---|---|---|
| W3.H1 | $c_kJ_k = b_k - \tfrac{i\pi}{2}a_k$ for $k \le 60$: exact in $\mathbb{Q}(\zeta_8)$; three interval enclosures of $J_k$ agree to more than 200 digits | `numerical` | `certified computation` | no | 2026-11-28 |
| W3.H2 | $a_k \in \mathbb{Z}[i]$ and $\operatorname{lcm}(1..k)\,b_k \in \mathbb{Z}[i]$ for every $k$; the identity of W3.H1 for every $k$ | `routine` | `LLM-audited (unrefereed)` | no | 2026-11-28 |
| W3.H3 | $\det(J_{i+j})_{0\le i,j\le n} > 0$ for $n \le 30$, by two algorithms on independently computed moments; observed rates | `numerical` | `certified computation` | no | 2026-11-28 |
| W3.H4 | For every $n$: $0 < \det(J_{i+j}) \le J_0^{\,n+1}4^n\,(4(2+\sqrt2))^{-n(n+1)}$; hence $\pi = p/q$ is impossible once $n \ge \log(4\pi qC)/\kappa$ | `routine` | `LLM-audited (unrefereed)` | no | 2026-11-28 |
| W3.H5 | Threshold tables $n_0(q)$ per route and per lcm bound; a single $n$ excludes only $q \le q_{\max}(n)$; three bounds that never close; rational decoys rejected by exact determinants | `numerical` | `certified computation` | no | 2026-11-28 |
| W3.L1 | Hanson's lemmas for $n \le 5000$ in exact arithmetic; $\operatorname{lcm}(1..n) < 3^n$ for $n \le 20000$ | `numerical` | `certified computation` | no | 2026-11-28 |
| W3.L2 | Closed tuples $(2,2)$, $(2,3,6)$, $(2,3,7,42)$, $(2,3,7,43,1806)$: periodicity, divisibility, multinomial bound, exact rates, absorption thresholds | `numerical` | `certified computation` | no | 2026-11-28 |
| W3.L3 | $\operatorname{lcm}(1..n) \le \rho^n$ for all $n$ from one closed tuple, two lemmas and base cases $n < n^*$ (a paper argument after Hanson 1972; nothing is formalised) | `routine` | `LLM-audited (unrefereed)` | no | 2026-11-28 |
| W3.T1 | Exact Pfaffian chain data of the tower functions; Gabrielov's bound against the parameter count; exact multiplicity at degree 1; jets at $2\pi i\mathbb{Z}$. Algebraic independence of the functions is assumed, not certified | `numerical` | `certified computation` | no | 2026-11-28 |
| W3.T2 | In the finite-point count the Schwarz gain of any auxiliary polynomial in the tower functions is $o(T\log T)$ against a cost $T\log T$: no smallness | `routine` | `LLM-audited (unrefereed)` | no | 2026-11-28 |

"Certified" means exact `gmpy2` arithmetic, or `mpmath.iv` interval arithmetic with outward rounding. Enclosures are reported at 110 digits. The working precision is 260 digits, because $J_k$ is a difference of two numbers about $5.83^k$ times larger and the Hankel pivots lose about 100 digits by $n = 30$.

---

## 1. Corrections to the brief

| Brief | Finding |
|---|---|
| "$-\log(4(2+\sqrt2)) = -1.92181205567\ldots$" | Two different rates. $\log(4(2+\sqrt2)) = 2.6142415384\ldots$ is the rate of $\det(J_{i+j})$. $\log(4+2\sqrt2) = 1.9210943578\ldots$ is the rate of the $\mathbb{Z}[i]$-normalised determinant that enters the closure. The printed digits match neither; they differ from the second by $7.2\cdot10^{-4}$. |
| "$0 < \lvert d_n^{\,n+1}\det\rvert < 1$ at a single finite $n_0$ (12 or 15)" | The clearing factor is $\prod_{i=0}^{n} d_{n+i}$, exponent $\tfrac32 n(n+1)$. The factor $(2q)^{n+1}$ makes $n$ grow like $\log q$. With the exact lcm, $n = 12$ excludes only $q \le 126$ and $n = 15$ only $q \le 523$; with $d_k \le 3^k$, only $q \le 5$ and $q \le 12$. |
| "$2^{n/2}3^{n/3}7^{n/7}42^{n/42} = (2.90585\ldots)^n$" | The base is $2.9439640350\ldots$ The $(2,3,7,42)$ recursion has rate $2.94396^{42/41} = 3.02252$, above 3. Below 3 needs $(2,3,7,43,1806)$ (rate $2.95349$) or the full Sylvester product ($2.95172$). |
| Hadamard through monic polynomials (`hankel_det_le_hadamard_monic`, landed on the round-5 branch) | The row-norm form $\prod_i\sum_j (J_0S_iS_j)^2$ keeps half of the exponent: rate $\tfrac12\log(4/\ell) - \log 2 = 0.61397$ per $n(n+1)$, below $\tfrac32$. It never closes. The Gram-diagonal bound, or scaling rows and columns by $S_i$ first, keeps $1.92109$. |
| `hankel_det_pos_of_continuous_pos_weight` (landed) applied to $J_k$ | In the variable $s$ the density of the moment measure is unbounded at the endpoint, so the hypothesis "continuous on $[a,b]$" fails. The same matrix is the Gram matrix of $\varphi^i$ against a continuous weight on $[0,1]$ (Section 2.4, item 3). |
| "Gabrielov–Khovanskii multiplicity wall" for the tower functions | In the logarithmic chart the bound is $2^{10}D(D+7)^5$: exponent 6, the number of functions. The multiplicity estimate is available. The obstruction is growth order (Section 4). |

---

## 2. Part 1: the rank-2 Hankel route

### 2.1 Statements

Notation: $Q(t) = t^2 + \sqrt2\,t + 1$, $\ell = 1 - \tfrac{1}{\sqrt2} = \tfrac{1}{2+\sqrt2}$, $d_k = \operatorname{lcm}(1..k)$,

$$J_k = 2\int_0^1 \frac{t^k}{Q(t)^{k+1}}\,dt, \qquad c_k = -i\sqrt2\,\lambda^k,\quad \lambda = -\sqrt2\,(1+i),\quad \lvert c_k\rvert = \sqrt2\cdot 2^k, \qquad H_k = c_kJ_k .$$

The $a = i$ system of [CDT25, Lemma 3.2] is $A = \Delta^{-1/2} = \sum a_ky^k$, $B = -2xA\int_0^yA = \sum b_ky^k$, with $x = 1-i$ and $\Delta = 1 - 4y + 2xy + x^2y^2 = 1 - 2(1+i)y - 2iy^2$.

**Theorem 2.1** (linear forms). For every $k \ge 0$,

$$H_k = b_k - \frac{i\pi}{2}\,a_k, \qquad a_k = \sum_{j=0}^{k}\binom kj^2 i^j \in \mathbb{Z}[i], \qquad d_k\,b_k \in \mathbb{Z}[i].$$

**Proposition 2.2** (moments). $J_k = \int_0^\ell s^k\,d\mu(s)$ with the positive measure $d\mu = 2\,ds/\sqrt{1 - 2\sqrt2\,s - 2s^2}$ on $[0,\ell]$, of mass $J_0 = \pi\sqrt2/4$. Equivalently $J_k = \int_0^1\varphi(t)^k\omega(t)\,dt$ with $\varphi = t/Q$ strictly increasing and $\omega = 2/Q$ continuous and positive.

**Proposition 2.3** (sign and size). For every $n \ge 0$,

$$0 < \det(J_{i+j})_{0\le i,j\le n} \le J_0^{\,n+1}\,4^n\,\big(4(2+\sqrt2)\big)^{-n(n+1)}, \qquad \big\lvert\det(H_{i+j})\big\rvert \le \Big(\frac\pi2\Big)^{n+1} 4^n\,(4+2\sqrt2)^{-n(n+1)} .$$

**Theorem 2.4** (closure). Let $d_k \le C\,B^k$ for all $k$, with $B < (4+2\sqrt2)^{2/3} = 3.5992\ldots$, and $\kappa = \log(4+2\sqrt2) - \tfrac32\log B > 0$. If $\pi = p/q$, then for every $n$

$$1 \;\le\; (2q)^{n+1}\prod_{i=0}^{n}d_{n+i}\,\big\lvert\det(H_{i+j})\big\rvert \;\le\; (\pi qC)^{n+1}\,4^n\,e^{-\kappa n(n+1)} ,$$

and the right side is below 1 for $n \ge \log(4\pi qC)/\kappa$. Hence $\pi$ is irrational. The same holds with the extra Hadamard factor $(n+1)^{(n+1)/2}$.

No single $n$ works for all $q$: for fixed $n$ the left inequality is compatible with the right one as soon as $q > q_{\max}(n)$ (Section 2.3, Table D).

### 2.2 Proofs (`LLM-audited (unrefereed)`)

*Proposition 2.2.* Put $s = t/Q(t)$. Then $ds/dt = (1-t^2)/Q^2 \ge 0$ on $[0,1]$, and $Q^2 - 2\sqrt2\,tQ - 2t^2 = (Q - \sqrt2 t)^2 - 4t^2 = (t^2-1)^2$, so $\sqrt{1 - 2\sqrt2 s - 2s^2} = (1-t^2)/Q$ and $2\,dt/Q = d\mu(s)$. $\square$

*Theorem 2.1.*
1. **Integrality.** $\sum_k y^k\sum_j\binom kj^2 a^j = (1 - 2(1+a)y + (1-a)^2y^2)^{-1/2}$, and at $a = i$ the right side is $\Delta^{-1/2}$. By definition $b_k = -2x\sum_{j<k}a_{k-1-j}a_j/(j+1)$, whose denominators divide $d_k$.
2. **Recurrence on the arithmetic side.** $\Delta A' = -\tfrac12\Delta'A$ and $\Delta B' + \tfrac12\Delta'B = -2x$ give, for $k \ge 1$, $(k+1)h_{k+1} = (1+i)(2k+1)h_k + 2ik\,h_{k-1}$ for $h = a$ and $h = b$, hence for $h_k = b_k - \tfrac{i\pi}2a_k$.
3. **Recurrence on the integral side.** Integrating $\tfrac{d}{ds}\big[s^k\sqrt{1 - 2\sqrt2s - 2s^2}\big]$ over $[0,\ell]$ gives $2(k+1)J_{k+1} + \sqrt2(2k+1)J_k - kJ_{k-1} = 0$ for $k \ge 1$. With $\lambda^2 = 4i$ and $(1+i)\lambda = -2\sqrt2\,i$ this is the recurrence of step 2 for $c_kJ_k$.
4. **Initial values.** $J_0 = \pi\sqrt2/4$ and $J_1 = 1 - \pi/4$ give $c_0J_0 = -\tfrac{i\pi}2$ and $c_1J_1 = -2(1-i) - \tfrac{i\pi}2(1+i)$, which are $b_0 - \tfrac{i\pi}2a_0$ and $b_1 - \tfrac{i\pi}2a_1$. $\square$

*Proposition 2.3.* $(J_{i+j})$ is the Gram matrix of $1, s, \dots, s^n$ in $L^2(\mu)$, and $\mu$ has infinite support, so it is positive definite. For monic $p_i$ of degree $i$ the Gram matrix $G = (\int p_ip_j\,d\mu)$ has the same determinant (unitriangular change of basis). $G$ is positive semidefinite, so $\det G \le \prod_iG_{ii}$. Take $p_0 = 1$ and $p_i(s) = 2(\ell/4)^iT_i(2s/\ell - 1)$, the monic Chebyshev polynomial of $[0,\ell]$: $\lvert p_i\rvert \le S_i = 2(\ell/4)^i$, so $G_{ii} \le 4(\ell/4)^{2i}J_0$. The second inequality is $\det(H_{i+j}) = c_0^{\,n+1}\lambda^{n(n+1)}\det(J_{i+j})$ with $\sqrt2J_0 = \pi/2$. $\square$

*Theorem 2.4.* If $\pi = p/q$ then $2q\,d_kH_k = 2q\,d_kb_k - ip\,d_ka_k \in \mathbb{Z}[i]$. Multiplying row $i$ of $(H_{i+j})$ by $2q\,d_{n+i}$ clears it, because $d_{i+j}$ divides $d_{n+i}$. So $Z_n = (2q)^{n+1}\prod_id_{n+i}\det(H_{i+j})$ is a Gaussian integer, nonzero by Proposition 2.3, and $\lvert Z_n\rvert \ge 1$. The upper bound is Proposition 2.3 with $\sum_{i=0}^n(n+i) = \tfrac32n(n+1)$. Finally $(n+1)\log(\pi qC) + n\log4 < (n+1)\log(4\pi qC) \le \kappa n(n+1)$ for $n \ge \log(4\pi qC)/\kappa$. $\square$

The value of $\pi$ is not used: $J_0 \le 2$ suffices in place of $\sqrt2J_0 = \pi/2$.

### 2.3 Certified numbers

**A. Linear forms** (exact; $k \le 60$ in the module).

| $k$ | $J_k$ | $a_k$ | $b_k$ |
|---|---|---|---|
| 0 | $\tfrac{\sqrt2}{4}\pi$ | $1$ | $0$ |
| 1 | $1 - \tfrac\pi4$ | $1+i$ | $-2+2i$ |
| 2 | $\tfrac{\sqrt2}{4}(\pi - 3)$ | $4i$ | $-6$ |
| 3 | $\tfrac{19}{12} - \tfrac\pi2$ | $-8+8i$ | $-\tfrac{38}{3}(1+i)$ |
| 4 | $\sqrt2\,\big(\tfrac{17}{32}\pi - \tfrac53\big)$ | $-34$ | $-\tfrac{160}{3}i$ |
| 5 | $\tfrac{109}{30} - \tfrac{37}{32}\pi$ | $-74-74i$ | $\tfrac{1744}{15}(1-i)$ |

Checks for all $k \le 60$:

| Check | Method | Result |
|---|---|---|
| $a_k$ by three constructions (closed form, recurrence, $\Delta^{-1/2}$ from the definition) | exact $\mathbb{Q}(i)$ | equal |
| $J_k = r_k + s_k\pi + l_k\log(2+\sqrt2)$ by partial fractions at $e^{\pm3\pi i/4}$, $r_k, s_k, l_k \in \mathbb{Q}(\sqrt2)$ | exact $\mathbb{Q}(\zeta_8)$ | $l_k = 0$ for all $k$ |
| $c_kr_k = b_k$ and $c_ks_k = -\tfrac i2a_k$ | exact $\mathbb{Q}(\zeta_8)$ | equal |
| Enclosure P: $r_k + s_k\pi$. Enclosure S: positive series with a geometric tail. Enclosure G: $(b_k - \tfrac{i\pi}2a_k)/c_k$ in complex intervals | `mpmath.iv` | pairwise overlap; relative width below $10^{-214}$; imaginary part of G contains 0 |
| Denominator of $b_k$ | exact | divides $d_k$; it is odd for every $k \le 60$ (an observation) |

Enclosure S uses $J_k = 2\ell^{k+1/2}\sum_{m\ge0}T_m$, $T_0 = 4^kk!^2/(2k+1)!$, $T_m/T_{m-1} = \tfrac\ell4(2m-1)^2/(m(2m+2k+1)) < \tfrac\ell2$. A floating-point quadrature of the original $t$-integral agrees to 28 digits; it is a sanity check, not a certificate.

**B. Hankel determinants** ($h_n$ is the $n$-th pivot, $\det = h_0\cdots h_n$).

| $n$ | $h_n$ | $-\log\det(J)/(n(n+1))$ | $-\log\lvert\det(H)\rvert/(n(n+1))$ | $h_n/(\ell/4)^{2n}$ |
|---|---|---|---|---|
| 1 | $8.5974\cdot10^{-3}$ | 2.32564 | 1.28592 | 1.60351 |
| 2 | $4.8096\cdot10^{-5}$ | 2.43227 | 1.56583 | 1.67305 |
| 5 | $7.6481\cdot10^{-12}$ | 2.52393 | 1.76147 | 1.72608 |
| 12 | $9.8745\cdot10^{-28}$ | 2.57195 | 1.84992 | 1.74958 |
| 20 | $6.7710\cdot10^{-46}$ | 2.58783 | 1.87735 | 1.75662 |
| 30 | $1.3321\cdot10^{-68}$ | 2.59624 | 1.89154 | 1.76021 |
| limit | | $\log(4(2+\sqrt2)) = 2.61424$ | $\log(4+2\sqrt2) = 1.92109$ | $1.76749$ (Szegő) |

- All 31 pivots are positive. Gaussian elimination on enclosure P and the Chebyshev moment algorithm on enclosure S overlap, with relative width below $10^{-161}$.
- $\det(J_{i+j})_{i,j\le1} = (\pi^2 + 2\pi - 16)/16$ exactly; its positivity is $\pi > \sqrt{17} - 1$.
- The pivot bound $h_n \le 4J_0(\ell/4)^{2n}$ holds for every $n \le 30$.
- The Jacobi coefficients tend to $\ell/2$ and $(\ell/4)^2$: the capacity of $[0,\ell]$ is $\ell/4$.
- The limits are Szegő's asymptotics, quoted and not certified. The last column extrapolates to $1.76741$ against the predicted $2\pi\sqrt\ell/\sqrt{\tfrac32 + \tfrac1{2\sqrt2} + \sqrt{2+\sqrt2}} = 1.76749$.

**C. Least $n$ with a certified $(2q)^{n+1}\,\mathrm{Den}_n\,\mathrm{Bound}_n < 1$.** "none" means it never happens in the range examined ($n \le 30$ for the determinant route, $n \le 400$ otherwise).

| Bound on $\lvert\det H\rvert$ | Bound on $d_k$ | $q=1$ | $7$ | $113$ | $33102$ | $10^6$ | $10^{12}$ | $10^{24}$ |
|---|---|---|---|---|---|---|---|---|
| certified determinant | exact lcm | 1 | 5 | 12 | 26 | >30 | >30 | >30 |
| certified determinant | $3^k$ | 6 | 13 | 24 | >30 | >30 | >30 | >30 |
| Gram diagonal (Prop. 2.3) | exact lcm | 2 | 8 | 14 | 28 | 35 | 69 | 134 |
| Gram diagonal | $3^k$ | 9 | 17 | 27 | 48 | 60 | 111 | 212 |
| Gram diagonal | $(303/100)^k$ | 10 | 18 | 28 | 50 | 64 | 117 | 224 |
| Gram diagonal | $2^{12}3^7(149/50)^k$ (Lean kernel) | 66 | 73 | 83 | 103 | 115 | 163 | 261 |
| scaled entry bound + Hadamard | $3^k$ | 14 | 22 | 33 | 55 | 68 | 120 | 222 |
| scaled entry bound + Hadamard | $2^{12}3^7(149/50)^k$ | 73 | 81 | 91 | 111 | 123 | 173 | 271 |
| row-norm Hadamard, unscaled | any | none | none | none | none | none | none | none |
| Hadamard without change of basis | any | none | none | none | none | none | none | none |
| any | $4^k$ | none | none | none | none | none | none | none |

- The closed form $\lceil\log(4\pi qC)/\kappa\rceil$ equals the Gram row or exceeds it by 1.
- $\kappa = 0.27318$ for $B = 3$, $0.25825$ for $303/100$, $0.28321$ for $149/50$, and $-0.15835$ for $B = 4$.
- The constant $C = 2^{12}3^7$ of the landed Lean bound costs as much as multiplying $q$ by $9\cdot10^6$. At $n = 200$, $q = 1$ the Gram route with that bound gives $\log$ value $-7660.05$. The advisory note quoted $-589.3$ at $n = 200$; that figure was not reproduced and probably uses a different normalisation.

**D. Largest $q$ excluded by one fixed $n$.**

| $n$ | determinant, exact lcm | determinant, $3^k$ | Gram diagonal, $3^k$ |
|---|---|---|---|
| 5 | 7 | none | none |
| 12 | 126 | 5 | 2 |
| 15 | 523 | 12 | 5 |
| 30 | 255244 | 746 | 301 |

At $n = 12$ the value for $q = 127$ is certified above 1.

**E. O3: rational decoys.** A candidate constant is accepted only by an $n$ with $0 < \lvert Z_n\rvert < 1$. The rate margin $\kappa$ does not depend on the constant and is never used to accept or reject. For a rational candidate, $Z_n$ is computed exactly by fraction-free elimination over $\mathbb{Z}[i]$.

| Decoy | $n$ at which the true $\pi$ closes for this $q$ | $\log_{10}\lvert Z_n\rvert$ of the decoy there | True $\pi$ at the same $n$ |
|---|---|---|---|
| $\pi = 3$ | 1 | 0.60 | certified below 1 |
| $\pi = 22/7$, the same decoy as $\eta = 11i/7$ | 5 | 15.11 | certified below 1 |
| $\pi = 355/113$ | 12 | 78.73 | certified below 1 |
| $\eta = \tfrac{11i}{7} + \tfrac15$ (off the imaginary axis) | n/a | 55.23 at $n = 8$ | n/a |

Every $Z_n$ is a nonzero Gaussian integer. The linear-form identity fails at each decoy already at $k = 0$, by $\lvert\pi - c\rvert/2$.

### 2.4 What a Lean proof needs

| # | Step | Available | Missing or to watch |
|---|---|---|---|
| 1 | $a_k \in \mathbb{Z}[i]$, $d_kb_k \in \mathbb{Z}[i]$ | pattern of `coeff_Aser_int`, `coeff_Bser_denom` (the $a = -1$ system) | the $a = i$ system over `GaussianInt` |
| 2 | $H_k = b_k - \tfrac{i\pi}2a_k$ | pattern of `cdtComplexH_taylor` (ODE uniqueness); or the two recurrences of Section 2.2 | integration by parts for $J_k$, two initial values |
| 3 | $\det(J_{i+j}) > 0$ | `hankel_det_pos_of_continuous_pos_weight` | **its hypothesis fails in the variable $s$**: the density $2/\sqrt{2(\ell-s)(\ell'+s)}$ exceeds $10^j$ at $s = \ell - 10^{-2j}$. State the lemma for $G_{ij} = \int_a^b\omega\,\varphi^{i+j}$ with $\omega$ continuous positive and $\varphi$ continuous injective |
| 4 | upper bound | `hankel_det_eq_monic_poly_gram`; Mathlib `Polynomial.Chebyshev.T_real_cos`, `leadingCoeff_T`, `natDegree_T` | **`hankel_det_le_hadamard_monic` keeps half the exponent.** Use $\det G \le \prod G_{ii}$ for the positive semidefinite $G$, or `hadamard_det_abs_le_entry_bound_real` on $D^{-1}GD^{-1}$, $D = \operatorname{diag}(S_i)$ |
| 5 | clearing factor | `hankel_det_row_denom_int` (rational sequences) | a $\mathbb{Z}[i]$ version, or the norm $\lvert Z_n\rvert^2 \in \mathbb{Z}$ |
| 6 | $d_k \le CB^k$, $B^3 < (4+2\sqrt2)^2$ | `lcmUpto_mul_50_pow_le`, `pi_rank2_margin_pos_149_div_50` | nothing |
| 7 | choose $n \ge \log(4\pi qC)/\kappa$ | elementary | the statement must quantify over $q$ before $n$ |

The transitive closure must not contain `irrational_pi` or `transcendental_pi`.

---

## 3. Part 2: Hanson's bound and the closed tuples

### 3.1 Hanson's lemmas, exact for $n \le 5000$

$a_1 = 2$, $a_{k+1} = 1 + a_1\cdots a_k$ (Sylvester: $2, 3, 7, 43, 1807, 3263443$), $\sum_{i\le k}1/a_i = 1 - 1/(a_{k+1}-1)$, and $C(n) = n!/\prod_i\lfloor n/a_i\rfloor!$.

| Statement [Han72] | Checked |
|---|---|
| Lemma 1: $\sum_i\lfloor m/a_i\rfloor \le m - 1$ for $m \ge 1$ | every $m \le 5000$ |
| $C(n)$ is an integer; Lemma 2: $\operatorname{lcm}(1..n)$ divides $C(n)$ | every $n \le 5000$ |
| $C(n) < 3^n$ | every $n \le 5000$ |
| tightest case | $C(125)^{1/125} \in [2.98677, 2.98678)$, and $C(n)^{1/n} < 2.98678$ for every $n \le 5000$ |
| $\operatorname{lcm}(1..n) < 3^n$ | every $n \le 20000$; the largest $\operatorname{lcm}^{1/n}$ is $2.82588$ at $n = 113$ |

Hanson proves $C(n) < 3^n$ for large $n$ from his inequality (2.6) and uses tables of $\psi$ below 1300. The exact check above replaces the tables. Our reading of his Lemmas 3 and 4 as one formula, $C(n) < n^{n/(a_{k+1}-1)}\prod_{i\le k}a_i^{n/a_i}(en/a_i)^{(a_i-1)/a_i}$ for $a_k \le n < a_{k+1}$, holds for $2 \le n \le 5000$ and is below $3^n$ for every $n > 1057$ in that range.

### 3.2 Closed tuples

$T_k = (a_1, \dots, a_k, P)$ with $P = a_1\cdots a_k$ has reciprocals summing to exactly 1. Put $\chi(m) = m - \sum_{a\in T_k}\lfloor m/a\rfloor$ and $M_k(n) = n!/\prod_{a\in T_k}\lfloor n/a\rfloor!$.

**Lemma 3.1** (periodic $\chi$). $\chi(m+P) = \chi(m)$, $\chi(0) = 0$ and $\chi(m) \ge 1$ for $1 \le m < P$. A finite check over one period.

**Lemma 3.2** (divisibility). $\operatorname{lcm}(1..n)$ divides $\operatorname{lcm}(1..\lfloor n/P\rfloor)\cdot M_k(n)$.
*Proof.* By Legendre, $v_p(M_k(n)) = \sum_{j\ge1}\chi(\lfloor n/p^j\rfloor)$. Each $j$ with $p^j \le n$ contributes at least 1 unless $P$ divides $\lfloor n/p^j\rfloor$, and then $p^j \le n/P$. $\square$

**Lemma 3.3** (multinomial). $M_k(n) \le n^{\chi(n)}\prod_{a\in T_k}a^{\lfloor n/a\rfloor} \le n^{\chi_{\max}}c_k^{\,n}$, $c_k = \prod_aa^{1/a}$.
*Proof.* $M_k(n) = \tfrac{n!}{(n-r)!}\cdot\tfrac{(n-r)!}{\prod n_a!}$ with $r = \chi(n)$, and the second factor times $\prod a^{-n_a}$ is one term of $(\sum1/a)^{n-r} = 1$. $\square$

| Tuple | $P$ | $\chi_{\max}$ | $c_k$ | rate $c_k^{P/(P-1)}$ | Lemmas 3.2, 3.3 for $n \le 5000$ | first $n$ with $\operatorname{lcm} \nmid M_k(n)$ |
|---|---|---|---|---|---|---|
| $(2,2)$ | 2 | 1 | 2 | 4 | hold | 4 |
| $(2,3,6)$ | 6 | 2 | 2.74946 | 3.36587 | hold | 12 |
| $(2,3,7,42)$ | 42 | 3 | 2.94396 | 3.02252 | hold | 126 |
| $(2,3,7,43,1806)$ | 1806 | 4 | 2.95172 | 2.95349 | hold | none up to 5000 |

Exact integer comparisons behind the rates: $2^{21}3^{14}7^6\cdot42\cdot100^{41} < 303^{41}$ and $2^{21}3^{14}7^6\cdot42 > 3^{41}$; $2^{903}3^{602}7^{258}43^{42}\cdot1806 < 3^{1805}$; and Chebyshev's $(2^{14}3^95^5)^6 < (303/100)^{150}$ (rate $3.02089$).

### 3.3 A finite route to $\operatorname{lcm}(1..n) \le \rho^n$

**Proposition 3.4.** Let $\theta = \rho^{(P-1)/P}/c_k > 1$ and let $n^*$ be the least integer with $\chi_{\max}\log n \le n\log\theta$ for all $n \ge n^*$. If $\operatorname{lcm}(1..m) \le \rho^m$ for $m < n^*$, then for all $n$.
*Proof.* For $n \ge n^*$: $\operatorname{lcm}(1..n) \le \operatorname{lcm}(1..\lfloor n/P\rfloor)M_k(n) \le \rho^{n/P}n^{\chi_{\max}}c_k^{\,n} \le \rho^n$. $\square$

Certified $n^*$ (a dash means the rate is not below the target):

| Tuple | $\rho = 3$ | $303/100$ | $16/5$ | $33/10$ | $7/2$ |
|---|---|---|---|---|---|
| $(2,3,6)$ | – | – | – | – | 362 |
| $(2,3,7,42)$ | – | 11649 | 309 | 183 | 96 |
| $(2,3,7,43,1806)$ | 1939 | 1096 | 282 | 190 | 112 |

- The base cases are covered by the exact check to $n = 20000$.
- $(2,3,7,43,1806)$ with $n^* = 1939$ gives $\operatorname{lcm}(1..n) \le 3^n$ for all $n$ from a finite tuple, a period check of length 1806 and base cases below 1939. Hanson's own proof uses the infinite sequence.
- $(2,3,7,42)$ with $\rho = 16/5$ and $n^* = 309$ is the smallest package that is below the thresholds for $\pi$ ($3.5992$), $\zeta(2)$ ($3.3302$) and $\zeta(3)$ ($3.2387$); the last two thresholds are quoted from the Top-10 note. The thresholds at $n^*$ and $n^* - 1$ were also checked in exact integers for three table entries.
- The landed `ChebyshevSubThreeLcm.lean` uses the same five numbers with one recursion step and $4^n$, and gets $2^{12}3^7(149/50)^n$. Proposition 3.4 removes the constant at the price of base cases.

---

## 4. Part 3: auxiliary polynomials in the tower functions

### 4.1 Setting

The functions are $z$, $e^{iz}$, $\log z$, $z^z$, ${}^3z$, ${}^4z$. Under $\mathrm{H}: {}^4\pi \in \mathbb{Z}$ all their values and derivatives at $z = \pi$ lie in $\mathbb{Q}(i, \pi, \log\pi, \pi^\pi, {}^3\pi)$, of transcendence degree at most 4. A refutation through Philippon's criterion needs integer polynomials of size $N$ with nonzero value below $\exp(-N^a)$, $a > 5$ (`DOUBLE_LOCK_LAURENT_TRANSCENDENCE.md`, Remark 5.4). The linear shapes reach $5/3$ and $11/6$.

### 4.2 Exact chain data and multiplicity (`certified computation`, with one assumption)

**Assumption.** The six functions are algebraically independent over $\mathbb{C}$. This is the standard growth argument (each iterated exponential outgrows every polynomial in the previous ones) and a sibling Lean target; here it is `LLM-audited (unrefereed)`, not certified. What is certified is weaker: linear independence of the jets at degree 1 (last bullet). The chain data, the bound and the true negative's jets do not depend on the assumption; the phrases "number of independent functions" and "parameter count" do.

| Chart | Generators | Chain order $r$ | Degrees of the derivatives | $\alpha$ | Gabrielov bound for degree $D$ |
|---|---|---|---|---|---|
| $u = \log z$ | $u$, $e^u$, $e^{ue^u}$, ${}^3z$, ${}^4z$, $e^{ie^u}$ (all entire) | 5 | 1, 3, 5, 7, 2 | 7 | $2^{10}D(D+7)^5$ |
| $z$ | $z$, $1/z$, $\log z$, $z^z$, ${}^3z$, ${}^4z$, $e^{iz}$ | 6 | 2, 1, 2, 4, 6, 1 | 6 | $2^{15}D(D+6)^6$ |

- The bound is [GV04, Theorem 4.3, formula (3.1)], valid over $\mathbb{R}$ or $\mathbb{C}$: $2^{r(r-1)/2}\beta(\alpha+\beta)^r$ in one variable.
- Benchmarks of the formula: order 0 gives Bézout. For $P(x, e^x)$ of degree $\beta$ it gives $\beta(\beta+1)$ against the exact maximum $\beta(\beta+3)/2$ (exact rank computation for $\beta \le 4$), with equality at $\beta = 1$.
- In the $u$-chart the exponent in $D$ is 6, the number of functions and (under the assumption) the exponent of the parameter count $\binom{D+6}{6}$. The ratio of bound to parameters tends to $2^{10}\cdot720 = 737280$.
- At degree 1 the jets of order 0 to 6 of the seven functions $1, u, z, z^z, {}^3z, {}^4z, e^{iz}$ at $u = \log\pi$ are linearly independent (certified; ${}^4\pi$ is a common factor of one column and is divided out). The exact maximal multiplicity is 6, against the bound $2^{25}$.

So the zero estimate that the classical count "grants" is a theorem here, up to a constant. **Multiplicity is not the wall.**

### 4.3 A true negative (`certified computation` for the jets; independence assumed)

At $u_k = 2\pi ik$, $k \in \mathbb{Z}$: $z = z^z = {}^3z = {}^4z = 1$ and $\log z = u_k$. Every $u$-derivative of $u, z, z^z, {}^3z, {}^4z$ at $u_k$ is a polynomial in $u_k$ with integer coefficients, for example

$$\tfrac{d}{du}z^z = 1 + u_k,\qquad \tfrac{d^2}{du^2}z^z = 3 + 3u_k + u_k^2,\qquad \tfrac{d^3}{du^3}z^z = 10 + 13u_k + 6u_k^2 + u_k^3 .$$

Five entire functions, algebraically independent under the assumption of Section 4.2 and closed under $d/du$, take all their jets in $\mathbb{Z}[2\pi ik] \subset \mathbb{Q}(\pi i)$, a field of transcendence degree 1, at infinitely many points that form a group. A count that looks only at the number of functions, the number of points and the size of the value field would call this impossible. It exists. **Growth order is a necessary hypothesis.**

### 4.4 Decoy invariance (`certified computation`)

The jets of $u, z, z^z, {}^3z, {}^4z$ do not involve $e^{iz}$. At the real super-root $t$ with ${}^4t = 10$ (enclosure certified) they are the same integer polynomials, the value field has the same four generators $t, \log t, t^t, {}^3t$, and the exact multiplicity at degree 1 is 5, as at $\pi$. At $t$ the statement "${}^4t \in \mathbb{Z}$" is true, so no argument built from these jets alone refutes it at $\pi$. $\cos t + 1 > 0$ is certified: only $e^{iz}$ separates $\pi$ from $t$.

### 4.5 The finite-point count (a model, `LLM-audited (unrefereed)`)

Take a polynomial of degree $D_i = s^{\delta_i}$ in the $i$-th function, vanishing to order $s$ at $m$ points, on a disc of radius $R = s^{\varrho}$.

| Constraint | Reason |
|---|---|
| $\sum_i\delta_i \ge 1$ | more coefficients than conditions |
| $\delta_i + \varrho\rho_i \le 1$ | growth $D_iR^{\rho_i}$ does not exceed $s$ ($\rho_i$ the order of the function) |
| $\varrho \le 0$ if some $\rho_i = \infty$ | an infinite-order function allows only $R = (\log s)^{O(1)}$ |

The Schwarz lemma gains $m\varrho^*\,s\log s$. Cauchy's formula for the $s$-th derivative costs $s\log s$, and a value in a number field of degree $\delta$ costs $\delta\,s\log s$ in total.

**Benchmarks (O4), all 7 pass.** The linear programme, solved by exact vertex enumeration with the solver of `double_lock_laurent_probe.py`, gives $\varrho^* = 1/(\rho_1+\rho_2)$ for two functions. So a contradiction needs $m > (\rho_1+\rho_2)[K:\mathbb{Q}]$, which is the Schneider–Lang bound [SL]. It reproduces Hermite–Lindemann, Gel'fond–Schneider, and the sharpness example $(z, e^{f(z)})$ at the $\rho$ roots of $f$. Only the two-function case is benchmarked.

**Tower.** $\varrho^* = 0$ in the $u$-chart: the gain is $o(s\log s)$ for any number of points, consistent with Section 4.3. In the $z$-chart the functions have a branch point at $0$, at distance $\pi$ from the only arithmetic point; a simply connected domain in $\mathbb{C}\setminus\{0\}$ has conformal radius at most $4\pi$ at $\pi$ (Koebe), and $T! > (4\pi)^T$ from $T = 32$ on.

**Lemma 4.1** (no smallness for $z^z$). For every $T \ge 1$ and $R > 0$, $T!\cdot\max_{\lvert u-\log\pi\rvert\le R}\lvert z^z\rvert\,/R^T \ge 1$.
*Proof.* The maximum is $\exp((L+R)\pi e^R)$, $L = \log\pi$. If $R \le T/e$ then $T!/R^T \ge 1$. If $R > T/e$ then $T\log R < eR\log R < \pi(L+R)e^R$. $\square$

At the best radius the gain is $0.9\%$, $14.6\%$, $13.1\%$, $9.0\%$ of $T\log T$ for $T = 10^2, 10^4, 10^8, 10^{16}$.

Several variables $z_1, \dots, z_m$ do not help: the only arithmetic point is $(\pi, \dots, \pi)$, and about $T^m$ conditions buy the same gain $T\log R$.

### 4.6 Stage B gate

| Mechanism | Sound | Reward | Reason |
|---|---|---|---|
| "The Pfaffian multiplicity estimate is the missing step" | no | 0 | the bound has exponent 6, the number of functions |
| A count that ignores growth order | no | $-\infty$ | it calls the true negative of Section 4.3 impossible |
| Jets of $z, \log z, z^z, {}^3z, {}^4z$ at one point, without $e^{iz}$ | yes | $-\infty$ if it claims a contradiction | every step holds at a super-root, where the conclusion is false |
| Jets of all six functions at $\pi$, growth honoured | yes | 0 | gain $o(T\log T)$ against Cauchy's $T\log T$ |
| Several variables at $(\pi, \dots, \pi)$ | yes | 0 | one point; more conditions for the same gain |

### 4.7 What is not claimed

"No auxiliary construction can reach exponent 5" is not a theorem. Section 4.5 is a model of the Schneider–Lang count; it says that this method produces no smallness, hence no lower bound for the transcendence degree at all. Methods with a different architecture (for example Padé approximation at a rational point followed by evaluation at $\pi$) are not covered; that one fails earlier, because $\pi$ is not algebraic.

---

## 5. Three ways we could be fooling ourselves

1. **"For all $k$" and "for all $n$" are not machine-checked.** Theorem 2.1 is exact for $k \le 60$ and Proposition 2.3 is certified for $n \le 30$; beyond that they rest on the hand proofs of Section 2.2 (one substitution, one integration by parts, one Gram inequality). The closure is only as good as those.
2. **Two findings concern Lean code that landed after this branch was cut.** Items 3 and 4 of Section 2.4 were read in the Coordinator checkout at `f4e15a9` and derived on paper; no Lean was compiled here. If the lemmas are instantiated differently from what their statements suggest, the flags may not bite.
3. **Part 3 is a model.** Its benchmark is the two-function Schneider–Lang threshold, read in a secondary source. The reading of Hanson's Lemmas 3 and 4 comes from an OCR layer whose inequality signs are unreliable; only its numerical consequences were checked.

---

## 6. Sources and read status

| Key | Source | Read status |
|---|---|---|
| CDT25 | F. Calegari, V. Dimitrov, Y. Tang, *Arithmetic holonomy bounds and effective Diophantine approximation*, arXiv:2510.04156 | not re-read today; the $a = i$ system is taken from `CONFORMAL_HOLONOMY_FABLE.md` §2.1 and rebuilt from its definition |
| Han72 | D. Hanson, *On the product of the primes*, Canad. Math. Bull. 15 (1972), 33–37 | read 2026-11-28 (publisher PDF, OCR layer): Theorem 1, Lemmas 1–5, "$C(n) < 3^n$ for $n > 1300$" from (2.6), tables below 1300 |
| GV04 | A. Gabrielov, N. Vorobjov, *Complexity of computations with Pfaffian and Noetherian functions*, Kluwer 2004, 211–250 | read 2026-11-28 (author's PDF): Definition 2.1, Examples 2.3, Theorem 3.1 with formula (3.1), Theorem 4.3 |
| SL | Schneider–Lang theorem, at most $(\rho_1+\rho_2)[K:\mathbb{Q}]$ points | read 2026-11-28 in the Wikipedia article of that name; Lang's book was not opened |
| Sze | G. Szegő, *Orthogonal Polynomials* | quoted from memory; used only for the consistency check of Table B |
| Lean | `ChebyshevSubThreeLcm.lean`, `HolonomyTaylorAndHankelBridge.lean`, `HadamardDeterminantBound.lean`, `HolonomyPullbackEngine.lean` | statements read 2026-11-29 in the Coordinator checkout (`f4e15a9`, round-5 branch); nothing compiled here |
| Mathlib | `Polynomial.Chebyshev.T_real_cos`, `leadingCoeff_T`, `natDegree_T`, `Matrix.PosDef.det_pos` | names checked in the pinned Mathlib `v4.36.0` sources |

No literature sweep was made. The irrationality of $\pi$ is Lambert's theorem (1761); Part 1 is a route to it, not a result.

---

## 7. Reproduce

```bash
cd pitower
.venv/bin/python -m prm_search.wave3_holonomy_hankel_blueprint --write-contract
.venv/bin/pytest prm_search/test_wave3_holonomy_hankel.py contracts/ -q
```

A T3 worktree has no `.venv`; use the interpreter of the main checkout (`<main>/pitower/.venv/bin/...`) from the worktree. The test file never writes outside `tmp_path`.
