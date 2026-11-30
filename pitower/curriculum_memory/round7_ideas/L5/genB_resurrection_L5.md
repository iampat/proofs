# Round 7 Generation B — Lens L5 (Trees and the Arithmetic Point): Audit of the Kill and Resurrection Attempts

- **Lens:** L5 — Trees and the arithmetic point (Form F7).
- **Outcome:** `CONFIRMED_KILL`. No idea card is issued.
- **Author:** Claude Fable 5.2 (`xhigh`), Generation B rotation. Input audited: `L5/kill_L5.md` (Gemini 4 Neon, Generation A).
- **Date:** `2026-11-30`.
- **Bearing:** `crux` (written kill of a Round 7 lens, deliverable `R7.2`).
- **Distance before and after:** unchanged. The weakest kernel-checked hypothesis implying ${}^4\pi \notin \mathbb{Z}$ is still Schanuel's conjecture at $(i\pi, \log\pi, \pi\log\pi, \pi^\pi\log\pi, {}^3\pi\log\pi)$ together with $\mathbb{Q}$-linear independence of $1, \pi, {}^2\pi, {}^3\pi$ (Round 2).
- **Evidence class:** `LLM-audited (unrefereed)` for every proof and proof check in this note; `numerical` for the finite-range checks in `L5/genB_checks_L5.py` (exact rational arithmetic and `mpmath`, no repository imports).
- **Not run:** no Lean was written, no gate was run, nothing was pushed. Nothing here is verified in the sense of `CLAUDE.md` §6.8.

---

## 0. Verdict in brief

1. **Audit.** The three main claims of `kill_L5.md` hold. Every proof step of Theorems 2.1, 2.2, 3.1, 3.2 and 4.2 was re-derived by hand and the finite ranges were recomputed with independent code. No error was found that changes the outcome. Some statements are overstated, one rests on a hypothesis the text does not name (that every super-root is transcendental), and two stated hypotheses limit the scope more than the summary suggests; all are listed in Section 2 with the correction for each.
2. **Two corrections strengthen the kill.** Theorem 4.2 (no chart removes the denominators) does not need $\psi'(0) \ne 0$ and does not need unramified primes: Section 3 proves the singular-chart version and the purely local version. The decoupling theorem 3.2 is unconditional only for coefficients in $\overline{\mathbb{Q}}$; for coefficients in $\overline{\mathbb{Q}}[\pi]$, which the value field permits, it is equivalent to an open statement (Section 2, item S1).
3. **Resurrection.** Every loophole named in the Generation B brief was tested, with some others (Section 4). None gives a first lemma that is false at a named decoy. Each fails at a stated test, most of them at A5 through one fact: everything built at $s = 0$ is the same for every base.
4. **Smallest change that would make the lens live.** A method that is not base-blind and reaches height 4: it must use a statement about the single evaluation point $\log\pi$ that is true there and false at $\log 2$, $\log 3$ and the super-roots, other than the target itself. The first open rung of such statements is at height 2, and it is not a trigger for re-entry on its own: for $s_1 \ne 0$, the numbers $e^{i e^{s_1}}$ and $\exp(s_1 e^{s_1})$ are not both algebraic. At $s_1 = \log\pi$ this says $\pi^\pi \notin \overline{\mathbb{Q}}$, which is open, and by the decoy test of `CLAUDE.md` §6.3 it does not bear on the target unless its method reaches height 4 (Section 5).

---

## 1. Audit of the three main claims

Notation as in `kill_L5.md`: $T_0 = s$, $T_k = s\exp(T_{k-1}) = \sum_m t_{k,m} s^m/m!$, $e_{h,m} = t_{h,m} - t_{h-1,m}$.

### 1.1 Claim 1 (arithmetic of $t_{k,m}$): correct

| Statement | Proof check | Recomputed range (`genB_checks_L5.py`, own recurrence) |
|---|---|---|
| $h! \mid e_{h,m}$ | Level-profile formula checked: with level sizes $n_0 = 1, n_1, \dots, n_h \ge 1$ the summand is $h!\binom{m}{h,\,n_1-1,\dots,n_{h-1}-1,\,n_h}\prod_{d<h} n_d^{\,n_{d+1}-1}$; the index sum is $m$. Correct. | $1 \le h \le 14$, $m \le 140$: no failure |
| $\gcd_m e_{h,m} = h!$ | At $m = h + p^R$, $p^R > h$: the multinomial of $p^R$ is divisible by $p$ unless one part is $p^R$; the surviving term is $\binom{h+p^R}{h} \equiv 1 \pmod p$ (Lucas). Correct. | $h \le 10$, $m \le 140$: gcd equals $h!$ |
| $(k+1)! \mid m^{m-1} - t_{k,m}$ | Sum of $e_{h,m}$ over $h \ge k+1$. Correct. | $0 \le k \le 14$, $m \le 140$: no failure; the gcd over $m$ is exactly $(k+1)!$ for $k \le 8$ |
| $t_{p-2,\,pN+p-1} \equiv -(-2)^N \pmod p$, and $t_{p-2,m} \equiv m^{m-1}$ otherwise | Filtration $I_r, J_r$ checked (Kummer: a nonzero $\binom{a+b}{a}$ mod $p$ has no carry, so the last digits add). Divided powers: $v_p\big((ja)!/((a!)^j j!)\big) \ge v_p(j!)(s_p(a)-1)$ checked from Legendre. Induction $D_k \in J_k$, the congruence $D_{k+1} \equiv T_1^{(1)} D_k \pmod{J_{k+2}}$, the exact formula for $D_{p-1}$, the Lucas and Wilson step and the sign $(-1)^{pN+p-2} = (-1)^{N+1}$ all check. Correct. | $p \in \{3,5,7,11,13\}$, $m \le 140$: no failure |
| $p \mid t_{k,m} \iff p \mid m$ for $p = 2, k \ge 1$ and odd $p$, $k \ge p-2$; failure at $k = p-3$, $m = p-1$ ($p \ge 5$) | Follows from the rows above and $t_{k,k+2} = (k+2)^{k+1} - (k+2)!$. Correct. | $p \le 13$, $k \le 14$, $m \le 140$: no exception at $k \ge p-2$; exceptions exist at every $2 \le k \le p-3$ for $p = 7, 11, 13$ |

The conclusion drawn from Claim 1 is also correct: these are properties of the formal series and hold identically at every base.

### 1.2 Claim 2 (no shared arithmetic point; decoupling at $s = 0$): correct as stated

- **Theorem 3.1.** Parts 1 and 2 are Hermite–Lindemann and are correct. Part 2 is true because the coordinate function $s$ is in the list; without it the tower values are algebraic at more points (item G2 below). Part 3 is correctly labelled conditional on Schanuel's conjecture, and its proof checks.
- **Theorem 3.2.** Correct. The proof writes $F = \sum_j e^{ij} G_j$ with $G_j = P_j(\text{towers}) E_0^j$, notes that every jet of $G_j$ at $0$ is algebraic, and uses that $1, e^i, \dots, e^{iD_6}$ are linearly independent over $\overline{\mathbb{Q}}$. Each step checks. The hypothesis that matters, and that the kill states, is $P \in \overline{\mathbb{Q}}[X_1,\dots,X_6]$ (item S1).
- **An if-and-only-if form, proved the same way.** An element of $\overline{\mathbb{Q}}[s, e^s, {}^2(e^s), {}^3(e^s), {}^4(e^s), e^{ie^s}]$ has all its jets at $s = 0$ algebraic if and only if it does not involve $e^{ie^s}$. (If all jets of $F$ are algebraic then $\sum_{j \ge 1} e^{ij} G_j^{(m)}(0) \in \overline{\mathbb{Q}}$ for every $m$, so $G_j^{(m)}(0) = 0$ for all $m$ and $j \ge 1$, so $G_j \equiv 0$, so $P_j = 0$ by algebraic independence of the functions.) Inside this ring the object "a function that is arithmetic at $s = 0$ and carries $e^{ix}$" does not exist.
- **The second horn** ($E_0 = e^{i(e^s-1)}$) is a value-field count, not a theorem that no method exists. The count is right: at $\log\pi$ under ${}^4\pi = N$ the six values generate $\mathbb{Q}(i, \log\pi, \pi, \pi^\pi, {}^3\pi, e^{i})$, five generators, the same number as at a super-root.

### 1.3 Claim 3 (no chart removes the factorial denominators): correct, and true more generally

- **Finite-degree lemma.** Checked at degrees $m \le p-1$, $m = p$, $m = p+1$: the term $c_1^p/p$ in $c_p$ has valuation $-1$; in $[u^{p+1}]\frac1p(F-1)^p = a_1^{p-1}a_2$ the $p$ cancels; hence $v(h_{p+1}) = -1$ from $h = \psi F_2$ and $v(h_{p+1}) > -1$ from $h = \log F_3$. Correct, including $p = 2$.
- **Radius bound.** The residue argument ($L' = F_2'/F_2$ with $L$ meromorphic, so $F_2$ has no zero on the closed disc), the Newton-polygon step and the convergence of $\log F_2$ in the Gauss norm all check. Correct.
- **Divergence of the global sum.** $\sum_p \log p/(p+1) = \infty$. Correct. The sum in the text has no local-degree weights; with the usual weights the primes above $p$ have total weight $1$, so the conclusion is unchanged.
- **Recomputed.** In nine charts (three regular, six singular) some coefficient of $F_2$ or $F_3$ has $p$-adic valuation at most $-1$ by degree $k(p+1)$ for $p \in \{2,3,5,7\}$, where $k = \operatorname{ord}\psi$.

---

## 2. Gaps, scope limits and overstated claims in `kill_L5.md`

None of these changes the outcome, and no error was found. S = a hypothesis that the kill states and whose scope matters, G = gap, O = overstated.

| # | Where | Finding | Correction |
|---|---|---|---|
| **S1** | Thm 3.2, summary bullet 2 | The theorem is stated, correctly, for coefficients in $\overline{\mathbb{Q}}$. The case it leaves out is not treated: under ${}^4\pi = N$ the number $\pi$ lies in the value field, so coefficients in $\overline{\mathbb{Q}}[\pi]$ cost nothing there. For such coefficients the proof needs $e^i$ transcendental over $\mathbb{Q}(\pi)$, that is, algebraic independence of $\pi$ and $e^i$. This is open; it is the Schanuel instance at $(i, i\pi)$. | Scope gap, closed by attempt R5: a failure of decoupling would be a relation $R(\pi, e^i) = 0$, which is the same at every base and cannot separate. |
| **S2** | Thm 4.2 | The stated hypotheses $\psi'(0) \ne 0$, a number field, and unramified primes leave singular charts and ramified primes open. None of the three is needed for the radius bound. | Section 3, Propositions B1 and B2. |
| **G1** | §2.4 item 3 | "$\mathbb{Q}(\pi) \cong \mathbb{Q}(t_N)$ as abstract fields" needs $t_N$ transcendental. This is not known for a general super-root: an algebraic non-integer $t$ with ${}^4t \in \mathbb{Z}$ is not excluded by Gelfond–Schneider (it forces only that ${}^2t$ or ${}^3t$ is transcendental). | Replace by attempt R10: in $\mathbb{C}_p$ the exponential is injective on its disc of convergence and the Iwasawa logarithm of $-1$ is $0$, so no $p$-adic number satisfies the exact property that defines $\pi$. |
| **G2** | §3.1 title, Thm 3.1 | The classification of base points is complete only for value fields of transcendence degree $0$ (unconditional) or at most $1$ (under Schanuel). Points with two transcendental generators are not classified. The positive integers $x = n \ge 2$ are such points: the tower values are integers, $e^{in} = (e^i)^n$, and all jets lie in $\mathbb{Q}(i, \log n, e^i)$. The text does not treat them. | Attempt R4. |
| **G3** | §3.3, first bullet | The treatment of $x = 0$ is a sketch. $x = 0$ is the one place where the towers and $e^{ix}$ both have expansions with rational coefficients (in $x$ and $\log x$), so it deserves a count. | Attempt R3. |
| **G4** | §4.3, Lambert row | "Caps the convergence radius at $\lvert y_c\rvert \le 0.55953$": the critical point is complex, $s_c \approx -0.6082 + 0.9795i$ ($T_4$ has no real critical point on $(-15, 0)$). A complex critical value bounds the radius only if the principal inverse branch reaches it, which is not shown. A second critical value has modulus $0.5717$. | Root test on exact coefficients gives $0.652$ at degree 60, still falling. The radius is finite because $T_4$ is not injective; the numerical value is an estimate. The super-root row is sound: $T_3' > 0$ on $(s_c, 0)$ for the real $s_c \approx -1.29211$, so the real branch does reach $v_c \approx -0.40676$. |
| **O1** | Summary, "All three objects are obstructed unconditionally" | Thm 3.1(3) is conditional; §4.3 is a list of seven transforms, not a proof about all transforms; §4.4 is a count for one architecture (its author says so in the text). | Unconditional: Thms 2.1, 2.2, 3.1(1–2), 3.2 over $\overline{\mathbb{Q}}$, Prop 4.1, Thm 4.2. |
| **O2** | §2.2, "All of these are governed by one sharp theorem" | $7 \mid t_{2,6}$ and $7 \mid t_{3,6}$ are not consequences of Thm 2.2, which covers $p = 7$ only at $k = 4 = p-3$ and $k \ge 5$. They are isolated facts ($11 \nmid t_{2,10}$). | Drop "all". |
| **O3** | §2.3 | Period $p(p-1)$ of the forest numbers is proved for $F_1$ and only observed for $k = 2, 3, 4$. | Already worded as numerical in the body; the section title suggests more. |
| **O4** | §4.1, §4.3 | $\log t_{k,m} = m\log m - m\log^{(k)} m + O(m)$ and "$\lim (t_{k,m})^{1/m} = \infty$" are asserted. Prop 4.1 gives a $\limsup$. | The limit is true because $t_{k,m} \ge t_{2,m}$; the asymptotic is not needed anywhere. |
| **O5** | §4.2, last paragraph | "Exact" radius $p^{-p/(p^2-1)}$ of $(1+u)^{1+u}$ is supported by a degree-44 computation only. The name "Dieudonné–Dwork" suggests a published theorem; the argument is the author's own valuation argument and does not use that lemma. | The lower bound $r \ge p^{-p/(p^2-1)}$ follows from the binomial series $\sum_n \binom{u}{n}u^n$; the upper bound is numerical. |

Two further remarks, not errors. §3.3 last bullet ("must encode $e^{ie^s} = -1$") is test A2 restated, not an argument. Several headings use words that `CLAUDE.md` §6.10 excludes ("Complete Resolution", "Exhaustive", "Universal", "fatal").

---

## 3. Theorem 4.2 without its three extra hypotheses

Both statements below are `LLM-audited (unrefereed)` hand proofs, with the finite-degree step recomputed in exact arithmetic. They close the two loopholes named in the Generation B brief (singular charts, ramified primes). No search of the literature was run for either; no novelty is claimed.

Throughout, $v$ is the valuation on $\mathbb{C}_p$ with $v(p) = 1$, $F_2 = \exp\psi$ and $F_3 = \exp(\psi F_2)$.

**Proposition B1 (local form).** Let $p$ be any prime and $\psi = \sum_{m \ge 1} c_m u^m \in u\,\mathbb{C}_p[[u]]$ with $c_1 \ne 0$. Then
$$\min\big(r_p(F_2),\, r_p(F_3)\big) \;\le\; p^{-1/(p+1)} \,/\, \lvert c_1\rvert_p .$$

*Proof.* Replace $u$ by $u/c_1$; this multiplies both radii by $\lvert c_1\rvert_p$ and makes $c_1 = 1$. The finite-degree lemma of `kill_L5.md` uses three facts only: $v(k) = 0$ for $k < p$ and for $k = p+1$, $v(1/p) = -1$, and $v(c_1) = 0$. None of them depends on the field of coefficients or on ramification. The analytic step (no zero of $F_2$, then of $F_3$, on a closed disc of radius above $p^{-1/(p+1)}$) is already carried out in $\mathbb{C}_p$. $\square$

*Consequence.* For $\psi$ over a number field $K$, every finite place contributes, ramified or not. By the product formula $\sum_v \tfrac{d_v}{d}\log\lvert c_1\rvert_v$ over the finite places is finite, and $\sum_p \log p/(p+1)$ diverges, so the global sum of $\log^+(1/r_v)$ diverges for at least one of $F_2, F_3$. A field ramified at many primes does not help. Coefficients that generate an infinite extension do not help either: the bound is place by place.

*Check.* $\psi = u + \sqrt d\,u^2$ and $\psi = (\text{unit})\,u + \sqrt d\,u^3$ over $\mathbb{Q}(\sqrt d)$ at the ramified prime, $(d, p) \in \{(2,2), (3,3), (5,5), (6,3)\}$: a coefficient of valuation $-1$ appears by degree $p+1$ in every case, and the observed slopes $0.94, 0.44, 0.20, 0.44$ exceed $1/(p+1)$.

**Proposition B2 (singular charts).** Let $\psi = \sum_{m \ge k} c_m u^m \in u^k\,\mathbb{C}_p[[u]]$ with $k \ge 1$, $c_k \ne 0$, and let $p \nmid k$. Then
$$\min\big(r_p(F_2),\, r_p(F_3)\big) \;\le\; \big(p^{-1/(p+1)} / \lvert c_k\rvert_p\big)^{1/k}.$$

*Proof.* Scale to $c_k = 1$. Then $F_2 - 1 = u^k + \dots$ and $F_3 - 1 = u^k + \dots$, with coefficients $a_m$, $d_m$. Suppose $v(a_m) \ge -mw$ and $v(d_m) \ge -mw$ for $k \le m \le k(p+1)$, with $0 \le w < 1/(k(p+1))$.

1. In $\psi = \log F_2 = \sum_j \tfrac{(-1)^{j-1}}{j}(F_2-1)^j$ the term $(F_2-1)^j$ has order $jk$, so at degree $m \le k(p+1)$ only $j \le p+1$ occur. For $j \ne p$ the factor $1/j$ is a unit.
2. For $j = p$: $[u^m](F_2-1)^p$ is a sum over ordered $p$-tuples $(m_1, \dots, m_p)$, $m_i \ge k$, $\sum m_i = m$. The cyclic group of order $p$ acts on the tuples with orbits of size $p$, except the constant tuple, which exists only when $p \mid m$. So $\tfrac1p[u^m](F_2-1)^p$ is a sum of products of the $a$'s of valuation at least $-mw$, plus $\tfrac1p a_{m/p}^{\,p}$ when $p \mid m$.
3. At $m = kp$ the extra term is $a_k^p/p = 1/p$, of valuation exactly $-1$. Hence $c_{kp} = \pm 1/p + \beta$, $v(\beta) \ge -kpw > -1$. At $m = k(p+1)$ there is no extra term, because $p \nmid k(p+1)$. Hence $v(c_{k(p+1)}) \ge -k(p+1)w > -1$. For $m < kp$, $v(c_m) \ge -mw$.
4. $h := \psi F_2$ has $h_{k(p+1)} = c_{k(p+1)} + c_{kp}a_k + \sum_{k \le m < kp} c_m a_{k(p+1)-m}$; the indices $kp < m < k(p+1)$ drop out because $a_j = 0$ for $0 < j < k$. Every term has valuation above $-1$ except $\pm a_k/p$. So $v(h_{k(p+1)}) = -1$.
5. $h = \log F_3$, and step 2 applied to $F_3$ at degree $k(p+1)$ gives $v(h_{k(p+1)}) \ge -k(p+1)w > -1$. Contradiction.

So for every $w < 1/(k(p+1))$ some $a_m$ or $d_m$ with $m \le k(p+1)$ has valuation below $-mw$. The analytic step is unchanged: $L := F_3'/(F_3F_2') - 1$ is meromorphic and equals $\psi$ as a Laurent series (the identity $(\psi F_2)'/(\psi'F_2) = 1 + \psi$ does not need $\psi'(0) \ne 0$), so $L' = F_2'/F_2$ has no residue and $F_2$, then $F_3$, has no zero on the disc. $\square$

*Consequence.* A chart with $\psi'(0) = 0$ changes the exponent from $1/(p+1)$ to $1/(k(p+1))$ at all primes not dividing $k$. The sum $\sum_p \log p/(k(p+1))$ still diverges.

*Check.* $\psi \in \{u^2,\ u^2/(1-u),\ u^2+u^3,\ u^3/(1-u),\ \log(1+u^2),\ (\log(1+u))^2\}$, $p \in \{2,3,5,7\}$: a coefficient of valuation at most $-1$ by degree $k(p+1)$ in every case (also at $p \mid k$, which the proposition does not cover). Common denominators through degree 40 grow like $\exp(c\,n\log n)$ with $c$ between $0.15$ and $0.67$, against $0.75$ for $n!$ at that degree: smaller constants, the same shape.

**What the two propositions do not cover.** Expansions that are not power series in one variable: the expansion in $x$ and $\log x$ at $x = 0$ (attempt R3), and points where the chart is not centred at $s = 0$ (then $F_2(0) = e^{s_0}$ is transcendental or $s_0$ is, by Hermite–Lindemann).

---

## 4. Resurrection attempts

**One fact used repeatedly (base-blindness).** `L11/fable_kill_L11.md` Section 5 proves it for the construction at $s = 0$: the auxiliary polynomials are the same for every base, so whatever is concluded at $\log\pi$ without a base-dependent input is concluded at $\log 2$, where the five tower values generate $\mathbb{Q}(\log 2)$ and any sixth function of the kinds tried adds at most one generator. A lower bound for the transcendence degree that is uniform in the evaluation point is therefore at most $2$; the target needs $5$. `kill_L5.md` was written blind and does not have this argument; its §4.4 count plays that role and is weaker. Below, "base-blind" refers to this fact. It is an argument about a class of methods, not a theorem about all proofs.

| # | Attempt | Test | Result |
|---|---|---|---|
| **R1** | Singular chart, $\psi'(0) = 0$ | Prop B2 | Dead: exponent $1/(k(p+1))$, sum still diverges. |
| **R2** | Ramified primes; coefficients outside a number field | Prop B1 | Dead: the bound is local at every prime. |
| **R3** | Base point $x = 0$ with expansions in $x$ and $\log x$, where the towers and $e^{ix}$ both have coefficients in $\mathbb{Q}(i)$ | count; A5 | Dead (model count): gain at most a constant times $T$, about $T^2$ conditions, factorials remain; base-blind. |
| **R4** | Base points at the positive integers $x = 1, \dots, K$ (tower values integers, $e^{in} = (e^i)^n$) | A3; A5 | Dead: growth ${}^4K$; each point adds $\log n$; uniform bounds capped at $2$ by rational evaluation points. |
| **R5** | Coefficients in $\overline{\mathbb{Q}}[\pi]$ to avoid the decoupling | S1 | Dead: coupling would need $R(\pi, e^i) = 0$, a base-free relation that contradicts Schanuel at $(i, i\pi)$. |
| **R6** | Transforms that are not local: Mellin and Laplace over $0 < x < 1$, integrals over $[0, \pi]$ against $e^{ix}$ | A2; what is evaluated | Dead: factorial-free only for functionals that do not localise at $x = \pi$; the endpoint identity is the fundamental theorem of calculus. |
| **R7** | Global tree identities: $\sum_h e_{h,m} = m^{m-1}$, $T_k \to T$ (Cayley), height law of random trees, Stirling | A2; stop-list 14 | Dead: $\pi$ enters only through limits, hence to finite precision; $T$ diverges at $\log\pi > 1/e$. |
| **R8** | Identity linking $T_4$ to $\pi$: $\log\pi = \log(-i\log(-1))$, so H says $T_4(s) - Ns$ vanishes at an iterated logarithm of $-1$ | decoy test (§6.3) | A reformulation, not a mechanism. Its height-2 and height-3 cases hold in the barrier model. |
| **R9** | Cross-lens: L5×L2 ($T_4 \equiv T \bmod 120$ as integer companion), L5×L3 (integer points), L5×L4 (Cayley limit and fixed point), L5×L11 (kernel function $\exp(2\pi i\,{}^4(e^s))$, jets at $0$ in $\mathbb{Z}[2\pi i]$) | A2; A5 | Dead: see R4, R7; the kernel function equals $1$ at every super-root and base $2$ is a true negative. |
| **R10** | Congruences with a $p$-adic stand-in for $\pi$ | structure of $\mathbb{C}_p$ | Dead: $\exp$ is injective on its $p$-adic disc and the Iwasawa logarithm of $-1$ is $0$. |

### 4.1 Details for the attempts that needed an argument

**R3. The point $x = 0$.** With $L = \log x$: $x^x = \sum_n (xL)^n/n!$, ${}^3x = x\exp\big(\sum_{n \ge 1} x^nL^{n+1}/n!\big)$, ${}^4x = \exp(L\cdot{}^3x)$, $e^{ix} = \sum_n (ix)^n/n!$. All six functions expand in monomials $x^aL^b$ with coefficients in $\mathbb{Q}(i)$, and no transcendental constant such as $e^i$ appears. This is the only place found where the towers and $e^{ix}$ are arithmetic together, and under H the value field at $\pi$ has $4$ generators against $5$ at a super-root. It still fails, for three reasons.
- *Denominators.* The coefficient of $(xL)^n$ in $x^x$ is $1/n!$. The factorials are the same as at $x = 1$.
- *Conditions and gain (a model, not a theorem).* Vanishing to order $x^T$ means killing every monomial $x^aL^b$ with $a < T$; since $b$ runs up to about $2a$, that is of the order of $T^2$ conditions, so $T \lesssim D^3$ for $D^6$ unknowns. The point $0$ is on the boundary of the domain (the slit plane), so there is no disc around it and no Schwarz factor $(\lvert x_1\rvert/R)^T$. The substitute is harmonic measure: $\log\lvert F(\pi)\rvert \le -cT + \log(\text{sup})$ with $c = \int \log(1/\lvert x\rvert)\,d\omega_\pi$ over the part of the slit with $\lvert x\rvert < 1$. In the half-plane model $w = \sqrt x$ this is $c \approx 0.7$. A gain of order $T \lesssim D^3$ reaches transcendence degree $2$ at most in Philippon's count, before the factorials are paid for.
- *A5.* The construction at $x = 0$ does not depend on the base. Evaluated at $x = 2$ the value field is $\mathbb{Q}(i, \log 2, e^{2i})$.

**R4. Integer base points.** At $x = n \in \mathbb{Z}_{\ge 1}$ the four tower values are integers and all jets of the six functions lie in $\mathbb{Q}(i, \log n, e^i)$; the single constant $e^i$ serves every $n$. Three obstacles. (a) A disc that contains the points $1, \dots, K$ and avoids the branch point has radius of order $K$, and the towers have size ${}^4K$ on it; this is the growth wall of stop-list entry 7. (b) Each new prime $p \le K$ adds the generator $\log p$ to the field of the conditions. (c) Uniform bounds are capped. Put $B_K = \mathbb{Q}(i, e^i, \log p : p \le K)$. For $K \ge 3$ the numbers $x_1 = 2^a3^b$ ($a, b \in \mathbb{Z}$) are dense in $(3,4)$, and at each of them $\log x_1 \in B_K$, $e^{ix_1}$ is algebraic over $B_K$ and $x_1^{x_1}$ is algebraic, so the value field has transcendence degree at most $2$ over $B_K$. At $\pi$ under H it has at most $4$, and a contradiction needs $5$.

**R6. Transforms that are not local.** For integers $a, b \ge 0$, $\int_0^1 x^a(\log x)^b\,dx = (-1)^b\,b!/(a+1)^{b+1}$, so $\int_0^1 (x\log x)^n/n!\,dx = (-1)^n/(n+1)^{n+1}$: integration over $(0,1)$ cancels the factorial. This is the mechanism behind the negative-axis Laplace row of `kill_L5.md` §4.3, and it is real. It does not reach the target, for two reasons. First, the functional sees the towers on $0 < x < 1$. Moving the endpoint to $\pi$ gives $\int_0^\pi x^aL^b\,dx = \pi^{a+1}\sum_{j \le b} (-1)^j \tfrac{b!}{(b-j)!}\,\tfrac{(\log\pi)^{b-j}}{(a+1)^{j+1}}$, and after division by $n!$ the factors $1/(n-j)!$ are back, attached to powers of $\log\pi$. Recovering a point value by inversion gives the same: a pole of order $j+2$ met by the kernel $\pi^z$ yields $(\log\pi)^{j+1}/(j+1)!$. The factorial is the price of evaluating at a point. Second, the one integral over $[0,\pi]$ that uses the exact property is $\int_0^\pi \tfrac{d}{dx}\big(e^{ix}\,{}^4x\big)dx = -{}^4\pi - 1$ (using $e^{i\pi} = -1$ and ${}^4x \to 1$ as $x \to 0^+$). It is the fundamental theorem of calculus, with nothing on the left that can be computed without ${}^4\pi$.

**R8. The iterated-logarithm form.** $\pi = -i\log(-1)$, so $\log\pi = \log(-i\log(-1))$, and H says that the entire function $T_4(s) - Ns$ with integer Hurwitz coefficients vanishes at this point. Let $X = \{s \ne 0 : e^{ie^s} \in \overline{\mathbb{Q}}\}$; then $\log\pi \in X$, while $\log 2, \log 3 \notin X$ (Hermite–Lindemann) and a super-root lies in $X$ only by coincidence. The family statement is
$$(\star_k)\qquad s \in X \implies T_k(s)/s = {}^k(e^s) \notin \overline{\mathbb{Q}}.$$
$(\star_1)$ is Hermite–Lindemann. $(\star_4)$ contains the target. $(\star_2)$ and $(\star_3)$ follow from Schanuel's conjecture for tuples of length at most $3$ and $4$ (the tuples $(s, se^s, ie^s)$ and $(s, se^s, s\,{}^2(e^s), ie^s)$, with the linearly dependent cases handled by shorter tuples), and the Lock-1 barrier model with ${}^4\pi_K = N$ satisfies Schanuel's conjecture for all tuples of length at most $4$ (crux brief §4.1). So $(\star_2)$ and $(\star_3)$ are true in the countermodel: they are decoys in the sense of `CLAUDE.md` §6.3 and cannot serve as first lemmas. $(\star_4)$ is the target itself. Nothing in between was found.

**R10. Congruences.** A congruence about $t_{4,m}$ constrains ${}^4\pi$ only through an evaluation map that is compatible with reduction mod $p$, that is, through a $p$-adic point playing $\log\pi$. The defining property of $\pi$ would have to hold there. In $\mathbb{C}_p$ the exponential is injective on its disc of convergence, so $e^{i\varpi} = -1$ has no solution in that disc, and the Iwasawa logarithm gives $\log_p(-1) = 0$, that is, $\varpi = 0$. There is no $p$-adic stand-in for $\pi$ carrying its exact property. This replaces the argument of `kill_L5.md` §2.4 item 3 (finding G1).

---

## 5. The smallest change that would make the lens live

Lens L5 asked for one of three objects. For each, the smallest change, and its status:

| Object | Smallest change | Status |
|---|---|---|
| Congruences | A $p$-adic point with the exact property of $\pi$. | Does not exist (R10). |
| A second arithmetic point shared with $e^{ix}$ | An element of the ring generated by the six functions over $\overline{\mathbb{Q}}$ that involves $e^{ie^s}$ and has algebraic jets at a point. | Does not exist at $s = 0$ (Section 1.2, if-and-only-if form). At every other point Thm 3.1(1–2) shows that the six values are never all algebraic; the ring statement itself was proved only at $s = 0$. The point $x = 0$ is shared in the weaker sense of R3 and fails on count and on A5. |
| A normalisation without factorial denominators | A chart, regular or singular, over any field, with finite global radius for $x$ and $x^x$. | Does not exist (Thm 4.2 with Props B1, B2). |

So no small change inside the lens exists. Granting any of the three objects would still leave the construction base-blind. The lens can live only with an input from outside it:

> **A statement about the one point $\log\pi$ that is true there, false at $\log 2$, $\log 3$ and at the super-roots, and is not the target.**

The only exact property of that kind is $e^{ie^{s}} = -1$, and the statements that combine it with a tower are the $(\star_k)$ of R8. The smallest open one is $(\star_2)$: for $s \ne 0$, $e^{ie^s}$ and $\exp(se^s)$ are not both algebraic. At $\log\pi$ it reads $\pi^\pi \notin \overline{\mathbb{Q}}$. This is the height-2 frontier named in `purposes_round7.md` §2, fact 3.

Two cautions. $(\star_2)$ is a decoy for the target (R8): a proof of it moves nothing unless its method extends to $(\star_4)$, where the barrier models stop agreeing. And no method is known for $(\star_2)$: the L5 architecture reproduces only $(\star_1)$, in the shifted form "$x$ and $e^{i(x-1)}$ are not both algebraic for $x \ne 1$", which is empty at $x = \pi$, because $\pi$ is already known to be transcendental (at an algebraic point such as $x = 2$ it says that $e^i$ is transcendental).

One shape left open by both L5 and L11 (`fable_kill_L11.md` §8, item 2): a further entire function, outside the ring of the six, with number-field jets at $s = 0$, jets in $\mathbb{Q}(i, \log\pi, \pi, \pi^\pi, {}^3\pi)$ at $\log\pi$ under H, and large value fields at $\log 2$ and $\log 3$. No candidate was found here either, and no proof is offered that none exists.

---

## 6. Why no card is issued

The card needs a first lemma that is false at a named decoy (crux brief §7, field 6). Every candidate met in this lens falls in one of three classes.

| Class | Examples | Why it is not a first lemma |
|---|---|---|
| Base-free | Thms 2.1, 2.2; Props B1, B2; any identity of the series at $s = 0$ or $x = 0$ | True identically at bases $2$, $3$ and at every super-root. |
| Consequence of Schanuel's conjecture on at most $4$ points | $(\star_2)$, $(\star_3)$; independence of $\pi$ and $e^i$ | True in the Lock-1 barrier model. |
| The target | $(\star_4)$ at $s = \log\pi$ | Not a lemma. |

**Controls.** The statements of this note, like those of `kill_L5.md`, say the same thing at every base and draw no conclusion about integrality.

| Control | What the L5 objects give |
|---|---|
| Base $2$ (${}^42 = 65536$) | Same series, same congruences, same charts. Value field $\mathbb{Q}(\log 2)$, with $e^{2i}$ if the sixth function is used. No conclusion. |
| Base $3$ | As base $2$, with $\log 3$. No conclusion. |
| Super-root $t_N$ | Same series. $e^{it_N} \ne -1$, so one more generator than at $\pi$ under H; nothing built at $s = 0$ or $x = 0$ sees the difference. No conclusion. |
| ${}^3\pi$ and ${}^4e$ (A6) | No statement about fractional parts is made, so there is nothing to compare with the certified digits. |

A5 and A6 are passed only in the sense that nothing is concluded. That is the mark of a lens without a mechanism.

---

## 7. Checks run, and limits

**Run** (`L5/genB_checks_L5.py`, own recurrence for $t_{k,m}$, exact `fractions.Fraction`, `mpmath` at 40 digits; all sections completed):

1. Claim 1: the ranges in the table of Section 1.1.
2. Claim 3 and Prop B2: nine charts, $p \in \{2,3,5,7\}$, degree 40.
3. `kill_L5.md` §4.3: $s_c = -1.292114\ldots$, $v_c = -0.406763\ldots$, $T_3' > 0$ on $(s_c, 0)$; denominators of the inverse series of $T_4$ equal $(m-1)!$ for $m \le 13$; congruence to $ye^{-y}$ mod $120$ for $m \le 13$.
4. Finding G4: critical points of $T_4$ in $\lvert s\rvert < 5$, $\operatorname{Re} s < 1$ by Newton iteration in double precision (two smallest critical values $0.559531$ and $0.571705$); root test for the inverse series to degree 60.
5. Prop B1: four ramified cases over $\mathbb{Q}(\sqrt d)$, degree 24.

**Not run.** Lean; Gates 1 to 6; CI; any literature search. The proofs of Theorem 3.2 and of the analytic step of Theorem 4.2 were checked by reading, not by computation.

**Limits and weakest points.**
1. Base-blindness is an argument about constructions whose only base-dependent input is the list of values. It is not a theorem about all proofs.
2. The count in R3 is a model. The constant $c \approx 0.7$ is an estimate from the Poisson kernel of the half-plane, not a certified number.
3. Props B1 and B2 are hand proofs. The finite-degree step was recomputed in exact arithmetic; the analytic step was not.
4. Section 5 states what would be needed. It does not show that the needed statement is out of reach by other lenses.
5. The audit did not re-derive the unproved asymptotics of `kill_L5.md` (finding O4) or the exact radius of $(1+u)^{1+u}$ (finding O5); neither is used.

---

## 8. Proposed obstruction-log entry (text only; the coordinator owns the log)

> **L5, Generation B (2026-11-30).** Kill of Lens L5 confirmed by a second model family. Theorems 2.1, 2.2, 3.1, 3.2 and 4.2 of `L5/kill_L5.md` re-derived; overstatements and unnamed hypotheses recorded, none affecting the outcome. Theorem 4.2 holds for singular charts and at every prime (`L5/genB_resurrection_L5.md` Props B1, B2). Theorem 3.2 is unconditional over $\overline{\mathbb{Q}}$ only. Resurrection attempts dead: singular and ramified charts, the point $x = 0$, integer base points, coefficients in $\overline{\mathbb{Q}}[\pi]$, non-local transforms, global tree identities, the iterated-logarithm form, cross-lens crossings with L2, L3, L4 and L11, $p$-adic stand-ins for $\pi$. Reason common to most: everything built at an arithmetic point is the same for every base. Re-entry: a method that is not base-blind and reaches height 4, that is, one that uses a statement about the single point $\log\pi$ that is false at $\log 2$, $\log 3$ and the super-roots and is not the target. A proof of $\pi^\pi \notin \overline{\mathbb{Q}}$ (the first open rung) is not a trigger by itself: it holds in the barrier model.
