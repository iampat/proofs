# Lens L10 (hypothesis mining), Generation B: audit of the Generation A kill and resurrection attempts

- **Deliverable:** `R7.2`, lens L10, Generation B (rotation, inversion, resurrection; `pitower/purposes_round7.md` Section 14, items 1, 2 and 6). Bearing `crux`. Evidence class `LLM-audited (unrefereed)`.
- **Outcome:** `CONFIRMED_KILL`. No card is filed.
- **Author:** Claude Fable 5.2 (`xhigh`), one session on commit `777120d`. **Date:** 2026-11-30.
- **Audited:** `kill_L10.md` (Gemini 4 Neon, Generation A).
- **Read:** `CLAUDE.md` Sections 0 and 6.10; `pitower/purposes_round7.md`; `ROUND7_CRUX_BRIEF.md`; `kill_L10.md`; `INDEX.md`; the Fable kills of L7 and L8 in full; the parts of the Fable kill of L2 and of both L11 kills that are cited below.
- **Checks:** `genB_checks_L10.py` in this directory (Section 6).

**Notation.** $X = {}^4\pi$, $\sigma = {}^3\pi$, $v = \sigma\log\pi = \log X$. H is the hypothesis $X = N \in \mathbb{Z}$. $N_0$ is the integer nearest $X$; under H, $N = N_0$. $t_N$ is the real super-root, ${}^4 t_N = N$. $(K, E)$ is the Lock 1 model of the brief with ${}^4\pi_K = N$, and $D_0$ is the span of the tuple $(i\pi, \log\pi, \pi\log\pi, \pi^\pi\log\pi, \sigma\log\pi)$.

## 0. Verdict

**On `kill_L10.md`.** The kill stands. Its conclusion, that no known theorem contradicts a consequence of H, survives this audit. Several of its statements are wider than what it shows, one feature it attributes to the holomorphic deformation comes from the way the deformation was chosen, and some catalog rows contain slips. None of this opens a card. The corrections are in Sections 1 and 2 so that the round report does not repeat the wider statements.

**On resurrection.** The angles that Generation A left open were tried (Section 3):

- the contrapositive use of a separation bound, handed over by L7;
- the exact case $b = 1$ of the holomorphic deformation;
- ${}^5\pi$ as a period, handed over by L2;
- a description of the integer $N$ under H.

Each ends at a named obstruction. The first is closed by a short reduction (Proposition 3.1): the estimate such an argument needs is, by itself and without H, a proof that $X \ne N_0$ in another coordinate. It is therefore either the computation of stop-list entry 14 or the companion object of lens L2.

**New relative to Generation A.**

1. The translated leaf (Section 1.4): a second decoy for the holomorphic system, with the same coefficient ring $\mathbb{Z}[i]$ and the same bound on the transcendence degree of the jets as under H. It removes "the arithmetic of $b$" as a place to look. Parts of it are already in the Fable kills of L7 and L11; Section 1.4 says which.
2. Proposition 3.1, which closes the slot that L7 handed over.
3. A by-product with bearing `none` (Section 3.4): what the top digits do say about $N$.

**Not claimed.** Not that the target is unprovable. Not that the list of consequences of H is complete: it is a list. Nothing here moves the distance.

## 1. Audit of the three obstructions

### 1.1 Obstruction I (saturation): correct

Proposition 1 is a tautology and it is used correctly. Two remarks for readers of the catalog.

- A row closed by Obstruction I is not a consequence of H. It is a fact about every integer.
- The rows that do use H use it in one way: an integer is substituted for $\pi^{\sigma}$. Section 3.1 starts from this.

### 1.2 Obstruction II.a (Lock 1): correct

It agrees with the brief. One claim is not in the brief: that $e^{\pi_K}$ is algebraically independent of $\pi_K, \log\pi_K, {}^2\pi_K, {}^3\pi_K$. It follows from what the brief records (my derivation, not checked in Lean):

- $\delta(W) \ge 0$ on the span of the first four entries of the tuple, so $\pi_K, \log\pi_K, {}^2\pi_K, {}^3\pi_K$ have transcendence degree 4.
- $\pi_K \notin D_0$: a relation $\pi_K(1 - iq_0) = \log\pi_K\,(q_1 + q_2\pi_K + q_3\,{}^2\pi_K + q_4\,{}^3\pi_K)$ with rational $q_j$ would be a non-trivial polynomial relation among those four.
- So $V = D_0 + \mathbb{Q}\pi_K$ has dimension 6, defect at most 1 gives transcendence degree at least 5 for $V \cup E(V)$, and that set is algebraic over $\mathbb{Q}(\pi_K, \log\pi_K, {}^2\pi_K, {}^3\pi_K, e^{\pi_K})$.

### 1.3 Obstruction II.b (the anisotropic exponential $E_{b_0}$): scope too wide

- **The claim.** "Every theorem of real analysis about $e^x$, $\log x$, [...] real integrals, [...] real Gamma values [...] holds identically in $(\mathbb{C}, E_{b_0})$ with $\pi$ replaced by $t_{N_0}$", and the summary: it "kills all purely real-analytic consequences".
- **What is wrong.** $\Gamma(1/2)^2 = \pi$, the Gaussian integral, Wallis's product and $\zeta(2) = \pi^2/6$ are theorems of real analysis. $E_{b_0}$ agrees with $\exp$ on $\mathbb{R}$, so in $(\mathbb{C}, E_{b_0})$ they hold for the number $\pi$, and they hold for the kernel constant $t_{N_0}$ only if $t_{N_0} = \pi$. Check B4 shows this on the height-3 scale model: $\Gamma(1/2)^2 - s = 2.19 \times 10^{-21}$ for the super-root $s$ just below $\pi$. The same point is in the Fable kill of L8, row 31.
- **What $E_b$ does show.** An argument that uses real analysis, and uses the complex exponential only as a continuous homomorphism with conjugation and a cyclic kernel, cannot tell $\pi$ from $t_N$. An argument that uses an exact real characterisation of $\pi$ is outside its reach. `kill_L10.md` closes those in rows 3.3 and 4.1 to 4.4 for a different reason (no link to the tower), and that reason is an enumeration, not a countermodel.
- **Label.** The brief (Section 4.1, item 3) records $E_b$ as an illustration and says it is not offered as a barrier model, because Lindemann–Weierstrass and Baker are not known for it. "Countermodel" and "Lock 2 refinement" should read "illustration".

### 1.4 Obstruction II.c (the holomorphic deformation $\mathcal{F}_b$): correct as a decoy, with three corrections

**(a) Assertions that are not proved.**

| Assertion in `kill_L10.md` | Status |
|---|---|
| $b_0 = \pi/t_{N_0}$ is "an external transcendental parameter" | Not known. Nothing is proved about $t_{N_0}$. |
| The deformation raises "the jet transcendence degree to 5" | Not known. Only the bound given by counting generators rises from 4 to 5. |
| $E_6(e^{-2t_{N_0}}) \ne 0$, $E_2(e^{-2t_{N_0}}) \ne 3/t_{N_0}$, and in II.b $\bar\partial E_{b_0} \ne 0$ | Each is equivalent to $t_{N_0} \ne \pi$, that is, to the target for $N_0$. |

The decoy argument needs none of them. If $t_{N_0} = \pi$ the decoy is the true structure and H holds; otherwise it is a different structure in which the analogue of H holds. Either way an argument that uses only shared properties cannot refute H.

**(b) The translated leaf.** `kill_L10.md` says the exact distinction between $b = 1$ and $b = b_0$ is arithmetic: the coefficient $i$ of the differential system against $ib_0$. That describes the dilation, not the problem. Put $c = t - \pi$ for a super-root $t = t_N$ and
$$w_c(u) = \exp\big(i(e^u - c)\big).$$
Then $w_c$ is entire, $w_c(\log t) = -1$, and $D w_c = i\,e^u\,w_c$: the equation of the case $b = 1$. So:

- $(u, e^u, w_c, {}^2(e^u), {}^3(e^u), {}^4(e^u))$ is an integral curve of the same polynomial vector field, with coefficients in $\mathbb{Z}[i]$;
- it passes through the point $(\log t, t, -1, t^t, {}^3t, N)$;
- the six functions are algebraically independent ($w_c$ is a constant multiple of $e^{ie^u}$);
- every jet at that point lies in $\mathbb{Z}[i][\log t, t, t^t, {}^3t]$, of transcendence degree at most 4 (check B3).

This is form F6 with nothing changed except the initial condition, and it is true at every super-root. For Pfaffian formats the remark is in the Fable kill of L7 (Section 3, the row on Khovanskii: $\sin(x - c)$ has the same chain). The addition here is that the coefficient ring and the bound on the jet field are also the same.

**(c) What $b = 1$ is.** The leaves of the system are $w = C\exp(ie^u)$, $C \ne 0$. The true leaf is $C = 1$; the translated one has $C = -e^{-it}$. $C = 1$ says that $w$ is the exponential of $i$ times the first tower level, with no constant: an identity of exponential terms. Count generators at the decoy: the exponents $i\pi, \log t, t\log t, t^t\log t, {}^3t\log t$ have exponentials $-1, t, t^t, {}^3t, N$, and the field has up to five free generators $\pi, \log t, t, t^t, {}^3t$. No deficit. At $t = \pi$ two generators coincide and the count gives a deficit of one. So "using $b = 1$ exactly" means using that the kernel constant and the base of the tower are the same number. That is the defect on $D_0$, the crux, and Lock 1 already covers every statement of that kind short of the crux.

**Consequence for the re-entry trigger of `kill_L10.md`.** Condition (ii), "fails for $\mathcal{F}_{b_0}$", should read "fails on both leaves, the dilated and the translated". With that reading (ii) is no longer a condition about arithmetic coefficients, and it merges with (i).

### 1.5 Obstruction III (Proposition 2 and the exhaustion claim)

**Proposition 2 is correct.** Its numbers were replayed (check B1): $u_* = -1.292114$, $v_* = -0.5221608$, $w_* = 0.5932373$, $h'(\log\pi)/(v_0 - v_*) = 318.57$, and $h' > 0$ on a grid of $(u_*, \log\pi]$. The proof treats discs centred at the image point in two charts and ends with one sentence on Koebe's theorem. The general statement, which that sentence stands for:

- Let $\Omega \ni u_0$ be simply connected with conformal radius $\rho$ at $u_0$, and let $F$ be holomorphic on $\Omega$, bounded by $M$, vanishing to order $T$ at $u_0$. The Riemann map and the Schwarz lemma give $\lvert F^{(T)}(u_0)\rvert \le T!\,M/\rho^T$.
- Under a change of chart the left side is multiplied by the $T$-th power of the derivative, and so is $\rho^T$. The bound does not depend on the chart.
- By Koebe, $\Omega$ contains the disc of radius $\rho/4$, so $M$ is at least the maximum over that disc, and the wall recorded in the brief (`towerU_growth_wall`) applies with a loss of $4^{-T}$: $T!\,M(\rho/4)/\rho^T \ge (T/(4e\log T))^T$.

So no chart and no shape of domain helps. This agrees with `kill_L10.md`.

**The exhaustion claim is a list.** Section 4 says every unconditional theorem about $\pi$ in the literature falls into four classes, and Section 6 says the obstructions "partition the entire space of derived consequences". Neither is shown. The catalog is the set of consequences that were examined. `kill_L10.md` has no source table and no check script: the numbers it marks as verified could be replayed here, the survey claim could not be audited. For the survey of theorems the round report should cite the inventory in the Fable kill of L8, which carries source tags, and should describe L10 as closed relative to the theorems listed there.

## 2. Catalog: slips and gaps

**Slips.** None affects the verdict.

| Row | As written | Correction | Check |
|---|---|---|---|
| 2.1 | $\lvert\pi - \alpha_k\rvert \asymp \pi\log\pi/(p_k q_{k+1}) \ll D^{-3}$ | The first relation is right, the second is not. With $D = p_k$: at $k = 0$, $\log\lvert\pi - \alpha_0\rvert = -41.67$ against $-3\log D = -125.2$. The comparison that matters, with $-D(\log D)^2 \approx -2.3 \times 10^{21}$, is stated correctly in the row. | B2 |
| 4.1 | $\prod_{k=1}^{N-1}\Gamma(k/N) = 2^{(N-1)/2}(2\pi N)^{-1/2}\sqrt{{}^5\pi}$ | The factor is $(\pi N)^{-1/2}$; the row is off by $\sqrt2$. | B2 |
| 5.1 | transcendence degree 2 at $u = \log 2, \log 3$ | "At most 2". The independence of $\log 2$ and $e^{2i}$ is not known to me (from recall). The control needs only the upper bound. | none |
| 8.1 | $W_1(\pi) \approx 1 + 7.07 \times 10^{-66}i$ | $W_1(\pi) - 1 = -4.58 \times 10^{-66} + 7.07 \times 10^{-66}i$. | B2 |
| II.b, II.c, Section 5 | statements equivalent to the target, given as facts | Section 1.4 (a). | none |

**Gaps.**

- **The contrapositive slot.** The Fable kill of L7 (Section 8) handed it to L2 and L10 and said it was neither found nor ruled out. Rows 2.1 to 2.4 treat one family (binomials) in one class ($\mathbb{Z}[\pi]$). Section 3.1 closes the slot for every class with a proved bound.
- **What analysis says about $N$.** Row 1.7 says Lock 1 has a model for every $N$. That is right, and it shows the algebra constrains nothing. In $\mathbb{C}$ the top digits of $N$ are fixed, and they exclude sparse families. No row records this (Section 3.4).
- **${}^5\pi$ as a period.** Handed over by the Fable kill of L2 (Section 6, item 4). Row 1.3 notes ${}^5\pi \in \mathbb{Q}[\pi]$ but not the question (Section 3.3).

## 3. Generation B attempts

### 3.1 Contrapositive separation (the slot handed over by L7)

**Question.** Could H force a constant other than $X - N$ to be so small that a proved separation bound is violated?

**Shape of such an argument.** A separation theorem (Sep) for a class $\mathcal{C}$ says: every non-zero $\beta \in \mathcal{C}$ has $\lvert\beta\rvert \ge \delta$, with $\delta$ depending on the degree and height of $\beta$. The classes with a proved bound named by L7 are: algebraic numbers; Baker's linear forms; $\mathbb{Z}[\pi]$; polynomials in $\pi, e^\pi, \Gamma(1/4)$. Let $E$ be the expression that the argument estimates. The argument needs:

- **(M)** H implies $E \in \mathcal{C}$;
- **(S)** $\lvert E\rvert < \delta$, proved by analysis;
- **(NZ)** $E \ne 0$.

This is the pattern of the classical proofs: in the proof that $e$ is irrational the hypothesis buys membership in $\mathbb{Z}$, and the size estimate uses no hypothesis.

**Where H can enter.** H is one relation, $\pi^{\sigma} = N$. In $(K, E)$ the polynomial relations among $\pi, \log\pi, \pi^\pi, \sigma, X$ are the multiples of $X_5 - N$ (Fable kill of L8, Section 2.1, an inference). So a derivation of (M) uses H only by putting an integer in place of $X$, and
$$E = \Psi(X), \qquad \Psi(n) \in \mathcal{C} \text{ for every integer } n,$$
where $\Psi$ may involve $\pi$ and other constants. Every case found has this form:

| $\Psi(y)$ | $E$ | Class |
|---|---|---|
| $y - A$ | $X - A$ | $\mathbb{Z}$ (lens L2) |
| $\sum c_{ab}\,\pi^a y^b$ | $\sum c_{ab}\,\pi^{a + b\sigma}$ | $\mathbb{Z}[\pi]$ (the values of lens L3) |
| $\pi^p - y^q$ | $\pi^p - \pi^{q\sigma}$ | $\mathbb{Z}[\pi]$ (rows 2.1 and 2.2 of `kill_L10.md`) |
| $\log y - \sum b_i\log\alpha_i$ | $v - \sum b_i\log\alpha_i$ | Baker's forms (forms F4 and F5) |
| $y^{1/k} - \alpha$ | $\pi^{\sigma/k} - \alpha$ | algebraic numbers |
| $\pi^y$ | ${}^5\pi$ | $\mathbb{Z}[\pi]$; periods (Section 3.3) |
| $e^{2\pi i y} - 1$ | form F2 | $\{0\}$ |
| a polynomial in $y$ over $\mathbb{Z}[i][\pi, \log\pi, \pi^\pi, \sigma]$ | jets at $\pi$ (form F6) | that ring; no bound is proved for it |

**Proposition 3.1.** Let $\mathcal{C}$ have a separation bound, let $\Psi$ map integers into $\mathcal{C}$, and let $E = \Psi(X)$. Suppose (S) is proved with the bound $\delta$ that (Sep) gives for $\Psi(N_0)$.

1. If $\Psi(N_0) \ne 0$, then $X \ne N_0$ follows from (S) and (Sep) alone. H is not used and neither is (NZ).
2. If $\Psi(N_0) = 0$, the argument needs $\Psi(X) \ne 0 = \Psi(N_0)$, which is $X \ne N_0$ stated in the coordinate $\Psi$.
3. If $\Psi$ is Lipschitz with constant $\Lambda$ between $X$ and $N_0$, the two values the proof separates differ by at most $\Lambda\lvert X - N_0\rvert \le \Lambda/2$.

*Proof.* $\Psi(N_0) \in \mathcal{C}$ because $N_0$ is an integer. In case 1, (Sep) gives $\lvert\Psi(N_0)\rvert \ge \delta > \lvert E\rvert$, so $\Psi(X) \ne \Psi(N_0)$ and $X \ne N_0$. Case 2 is immediate, and 3 is the mean value inequality. $\square$

**Reading.**

- **The detour through H does nothing.** (S) is already a direct proof that $X$ is not the integer $N_0$, seen through $\Psi$. So H cannot force "another constant" to be small: the other constant is $\Psi(X)$, and the estimate of it is the whole proof.
- **By evaluation.** A proof of (S) that evaluates $E$ must resolve $X$ to within $\lvert X - N_0\rvert$, at most half a unit. That is stop-list entry 14. This is Lemma 1 of the Fable kill of L7 in contrapositive form, and item 1 of Section 6 of the Fable kill of L2 extended from $\mathbb{Z}$ to every class with a bound.
- **Without evaluation.** A proof of (S) that does not evaluate is a structural reason why $\Psi(X)$ is close to a member of $\mathcal{C}$ and different from it. For $\Psi(y) = y - A$ this is the integer companion of L2. For any other $\Psi$ it is the same object in another coordinate, and the L2 catalogue applies: each mechanism there needs a second exact description of $X$, and composing with $\Psi$ does not supply one. I found no $\Psi$ for which one exists.
- **Other classes ask for more, not less.** For $\mathcal{C} = \mathbb{Z}$ the bound is $\delta = 1$. For $\mathbb{Z}[\pi]$ and $\Psi$ of positive degree in $y$, the polynomial $\Psi(N)$ has height at least $N$; no bound valid for all polynomials of degree $D \ge 1$ and height $H$ can exceed the pigeonhole value, of order $H^{-D}$; so $\delta$ is below about $1/N$, and (S) is finer than the units digit of $X$.

**Test case: the binomial family (check B5).** $\Psi(y) = \pi^p - y^q$ with $p/q$ a convergent of $\sigma$. Then $\lvert E\rvert = \pi^{q\sigma}\,\lvert\pi^{p - q\sigma} - 1\rvert$, which is computable without H.

- Over the first 2000 convergents the smallest value of $\log\lvert E\rvert$ is $1.53 \times 10^{18}$, at $k = 0$. (S) is false for every member, and $\lvert E\rvert < 1$ would need $q_{k+1}$ above about $N^{q_k}$. The largest partial quotient of $\sigma$ in that range is 12716.
- Read the other way, this family gives the one consequence found that combines H with a theorem of analysis and can be checked: H and a transcendence measure for $\pi$ bound the partial quotients of $\sigma$ from above, at a level near $\log a_{k+1} \lesssim q_k\log N$ plus the exponent of the measure (row 2.2 of `kill_L10.md`). The computed partial quotients satisfy it with room to spare. It is consistent, and nothing known bounds the partial quotients of $\sigma$ from below.

**Other measures.** Measures for $e^\beta$, $\log\alpha$ and $\alpha^\beta$, and the simultaneous form that bounds $\lvert\zeta - \beta\rvert + \lvert e^{\zeta} - \alpha\rvert$ from below for algebraic $\alpha, \beta$ (Nesterenko and Waldschmidt; form from recall), are the cases $\Psi(y) = \log y - \beta$ and $\Psi(y) = y^{\beta} - \gamma$ of the proposition. Under H they become transcendence measures for $\log N$ and $N^\beta$, which hold for every integer (Obstruction I). A contradiction would need $v$ to lie closer to an algebraic number, or to a form in logarithms of small primes, than its digits show; PSLQ finds no relation between $v$ and the logarithms of the primes up to 29 with coefficients up to $10^{20}$ (check B6, evidence only), and nothing forces one.

**Verdict.** Dead. The slot is not a new mechanism: it is the direct proof in the coordinate $\Psi$, and it reduces to stop-list entry 14 or to L2.

### 3.2 The exact case $b = 1$

Four ways to use $b = 1$ exactly were tried.

| Use of $b = 1$ | Result |
|---|---|
| The coefficient $i \in \mathbb{Z}[i]$ of the differential system | Shared by the translated leaf (Section 1.4 (b)). Dead at every super-root. |
| The identity $w = \exp(i\,y_1)$ with no constant | This is the defect on $D_0$ (Section 1.4 (c)): the crux. Every weaker statement in the language of exponential fields holds in Lock 1. |
| The Taylor coefficients of $e^{ix}$ at $x = 0$ lie in $\mathbb{Q}(i)$ | Holds on the true leaf; on the translated leaf through a super-root it would need $e^{it}$ algebraic. It leads to a construction at an arithmetic point shared with the towers, which exists only after $\log x$ is made an independent variable. That is Section 6.5 of the Fable kill of L11 and Section 3.4 of the Neon kill of L11, dead in both: the number of conditions grows like the square of the order while the gain grows like the order. The leaf $C = e^{-i}$, arithmetic at $s = 0$, is the normalised sixth function of the Fable kill of L11, Section 4.1: it is base-free and does not see $\pi$. No leaf is arithmetic at both $s = 0$ and $s = \log\pi$, since that needs $e^{i}$ algebraic. |
| Exact identities for $\pi$: modular, $\zeta$, $\Gamma$ | They pin $\pi$ and do not deform. None carries a statement about $\log\pi$ or about $\pi^s$ at a non-rational $s$ (Fable kill of L8, row 31 and Section 4.2; rows 3.3 and 4.1 to 4.4 of `kill_L10.md`). One more was tried: the functional equation of $\zeta$ at $s = 2\sigma$ under H reads $\zeta(1 - 2\sigma) = 2^{1 - 2\sigma}N^{-2}\cos(\pi\sigma)\,\Gamma(2\sigma)\,\zeta(2\sigma)$. No term has a known arithmetic description. |

**Verdict.** Dead. Nothing found breaks the deformation at $b = 1$ short of the crux.

### 3.3 ${}^5\pi$ as a period (handed over by L2)

Under H, ${}^5\pi = \pi^N$: a period, an element of $\mathbb{Z}[\pi]$, and for even $N$ a rational multiple of $\zeta(N)$. This is the case $\Psi(y) = \pi^y$ of Proposition 3.1.

- A contradiction needs an unconditional proof that ${}^5\pi \notin \{\pi^n : n \in \mathbb{Z}\}$. Since $\lvert{}^5\pi - \pi^{N_0}\rvert = \pi^{N_0}\lvert\pi^{X - N_0} - 1\rvert$, that is the target.
- A route through the class would need a criterion showing that a given number is not a period. I know of none that applies to a constant given by a formula (from recall; row 9.1 of `kill_L10.md` says the same).

**Verdict.** Dead. No card.

### 3.4 Describing $N$ (inversion)

Under H:

- $N = e^{v}$, and $v$ can be computed to any number of digits $P$ within reach. So $N$ is known to relative precision about $10^{18 - P}$: its leading digits are known, and the integers compatible with the computation fill an interval of length about $N \cdot 10^{18 - P}$.
- The algebra adds nothing: Lock 1 has a model for every $N \ge 2$.
- So analysis excludes exactly the families of integers with no member in that interval. Those are sparse families.

Examples (check B6):

| Statement | How | Control |
|---|---|---|
| $X \ne m^k$ for every integer $2 \le m \le 1000$ and every $k$ | $k = v/\log m$ would be an integer; an interval enclosure of $v/\log m$ contains none (closest call $m = 789$, distance at least $2.5 \times 10^{-4}$). One method only, so not a certified computation in the sense of O4. | At base 2 the same test leaves exactly $m = 2, 4, 16, 256$; at base 3 exactly $m = 3, 27$. |
| $X$ is not a product of powers of the primes up to 29 | PSLQ, coefficients up to $10^{20}$: no relation. Evidence only. | A planted relation with coefficients near $10^{18}$ is recovered. |

These are by-products with bearing `none`. They hold in some Lock 1 models and fail in others, and they do not bear on the target: at the scale that matters the integers have spacing 1 against an interval of length $N \cdot 10^{18 - P}$.

One consequence worth stating: under H the integer $N$ would be known to as many leading digits as anyone computes, and its residue modulo every $m > 1$ would stay unknown. A property of $N$ that depends on its low digits cannot be reached from the top, and a property that depends only on its top digits cannot tell $N$ from $N \pm 1$.

**Verdict.** No mechanism.

### 3.5 A restatement of the object of the lens

Put $\Theta = \{\log n/\log\pi : n \ge 2\}$. H says $\sigma \in \Theta$. The lens asks for a property $\mathcal{P}$ of real numbers such that $\mathcal{P}(\sigma)$ can be proved without digits and $\mathcal{P}$ fails on $\Theta$.

- The properties known for $\Theta$ go the wrong way: every element of $\Theta$ is irrational (Lindemann), so H gives $\sigma \notin \mathbb{Q}$ (row 1.1), which contradicts nothing.
- Nothing digit-free is known about $\sigma$ (framing fact 3 of the round spec), and $\Theta$ has spacing $1/(n\log\pi)$ near $\sigma$.

This is the target in the coordinate $\sigma$. It is recorded because it names what is missing: one arithmetic property of ${}^3\pi$.

## 4. Controls

| Attempt | Base 2 and base 3 | Super-root $t_N$ | ${}^3\pi$ and ${}^4e$ | Lock 1 |
|---|---|---|---|---|
| 3.1, general $\Psi$ | $\Psi({}^4 2)$ and $\Psi({}^4 3)$ are in the class, so (S) is false there. No conclusion. | $\Psi({}^4 t_N) = \Psi(N)$ is in the class. (S) is false. No conclusion. | The proposition says any such proof contains a direct separation of the value from the nearest integer. The known proofs are evaluations (72 bits; about $5.5 \times 10^6$ bits). Agrees. | (M) holds formally; (S) and (Sep) are not expressible. |
| 3.1, binomials | $\sigma = 16$ and $\sigma = 3^{27}$ are integers; $P = X^{16} - 65536$ vanishes at 2. No conclusion. | At $t_{10}$ the values grow ($-0.95$, $5.1 \times 10^3$, $-3.3 \times 10^7$, then beyond $10^{1673}$). No measure is known for $t_N$. | One height down: $\log_{10}\lvert\pi^p - M^q\rvert = 17.7, 35.2, 233.6, \dots$ The family does not detect that ${}^3\pi$ is not an integer. For ${}^4e$ the partial quotients of ${}^3e$ are ordinary (largest of 300: 8899). | The binomial identity holds formally. |
| 1.4 (b), translated leaf | Through $(\log 2, 2, -1, 4, 16, 65536)$: six independent functions, jets in $\mathbb{Q}(i, \log 2)$. A true configuration. | Exists at every $t_N$ with jets of transcendence degree at most 4. | Not applicable: it is a decoy, not an argument. | Formal identity; holds. |
| 3.4, sparse families | The test keeps the true representations. | At $t_{10}$ the input is $\log 10$ and the test keeps $m = 10$ only. | ${}^4e$: no $m \le 1000$ survives, in agreement with ${}^4e \notin \mathbb{Z}$. | Fails in the models whose $N$ is a perfect power; this is a fact of $\mathbb{C}$ obtained from digits. |

## 5. What would have to change

There are three routes from H to a contradiction, and each has a smallest missing object.

1. **A theorem in the language of exponential fields.** It must fail in Lock 1. Among polynomial relations between the tower values and Schanuel-type inequalities on a span (the two kinds of statement examined in Section 2.1 of the Fable kill of L8, using the brief's $\delta \ge 0$ on every proper subspace of $D_0$ and defect at most 1), the only ones that fail there are the target itself and inequalities on a span that contains $D_0$. That contains the crux. Nothing smaller was found on this route.
2. **A theorem outside that language** (a measure, or a theorem about $\Gamma$, $\zeta$, modular functions or periods). By Proposition 3.1 the argument then contains a direct estimate. The missing object is: **one function $\Psi$ that takes values in a class with a proved separation bound at every integer, together with a proof, not by evaluation, that $0 < \lvert\Psi({}^4\pi)\rvert < \delta$.** The case that asks for least is $\mathcal{C} = \mathbb{Z}$, the integer companion of L2. In the words of that kill: an arithmetic meaning for $\pi^s$ at a real non-integer $s$.
3. **Jets at one point (form F6).** Two things are missing: a separation statement on the ring $\mathbb{Z}[i][\pi, \log\pi, \pi^\pi, \sigma]$, in which no arithmetic theorem is proved (even $\log\pi \notin \mathbb{Q}$ is open, and as a sub-target it is a decoy under `CLAUDE.md` Section 6.3), and a construction that passes the growth wall. That is lens L11.

**The minimal change that would reopen L10 is the object of route 2.** A future card would state it as its first lemma: the estimate (S) for a named $\Psi$. By the argument of Proposition 3.1 that lemma is false at every super-root and at bases 2 and 3, where $\Psi({}^4x)$ lies in the class. So it would pass test A5 by construction, and all the difficulty would sit in proving it at $\pi$, where it has to use an exact property of $\pi$ (test A2).

**Corrected re-entry trigger for `kill_L10.md`.** A theorem that (i) fails in Lock 1, (ii) fails on both decoy leaves of Section 1.4, (iii) involves an intermediate tower value, and (iv) does not need finite order; or the object of route 2.

## 6. Checks run

Command: `pitower/.venv/bin/python pitower/curriculum_memory/round7_ideas/L10/genB_checks_L10.py` (interpreter of the main checkout; mpmath 1.3.0, sympy 1.14.0; about two seconds; all assertions passed). No Lean was written. No gate, test suite or build was run.

| Check | Result |
|---|---|
| B1 | Baseline of `kill_L10.md` replayed: $\sigma$, $\log N$, $Q(\log\pi) = 364.6763$, $h'(\log\pi) = 4.88726 \times 10^{20}$, $\log_2 g'(\pi) = 67.0761$, $u_*, v_*, w_*$, the ratio $318.57$, the continued fraction of $\sigma$, and the chain rule for $h'$ (symbolic). All agree. |
| B2 | Rows 2.1, 4.1 and 8.1: the slips of Section 2. |
| B3 | Both leaves satisfy their differential equations (symbolic). Jets of $w$ at a point with $w = -1$: polynomials in $y_1$ over $\mathbb{Z}[i]$ on the translated leaf, over $\mathbb{Z}[i][b]$ on the dilated one. At $t_{10}$ both leaves give $w = -1$ to working precision while $\lvert e^{it} + 1\rvert = 1.294$. Height-3 scale model: $s - \pi = -2.19 \times 10^{-21}$ and $5.18 \times 10^{-21}$. |
| B4 | $\Gamma(1/2)^2 - s = 2.19 \times 10^{-21}$: a real characterisation of $\pi$ separates $\pi$ from the kernel constant of $E_b$. |
| B5 | Binomial family: the numbers of Sections 3.1 and 4. |
| B6 | Sparse families: the numbers of Section 3.4, with the controls at bases 2, 3 and $e$ and the planted relation. |

## 7. Sources and verification status

No web source was opened in this session.

| Statement used | Status |
|---|---|
| Facts about $(K, E)$, $E_b$, the growth wall, stop-list entries | `ROUND7_CRUX_BRIEF.md`, read. The Lean files and reports behind it were not opened. |
| Relations among the tower values in $(K, E)$ are the multiples of $X_5 - N$ | Fable kill of L8, Section 2.1; marked there as an inference, not checked in Lean. |
| Shape of transcendence measures for $\pi$ (Feldman, Cijsouw, Waldschmidt); the simultaneous measure of Nesterenko and Waldschmidt | From recall. Proposition 3.1 uses only that $\delta$ is a valid lower bound; no step depends on the exact form. |
| Pigeonhole bound of order $H^{-D}$ for the smallest value of an integer polynomial at a real point | Standard; from recall. Used only in the remark that other classes ask for more. |
| No criterion for non-membership in the ring of periods applies to a constant given by a formula | From recall. |
| Independence of $\log 2$ and $e^{2i}$ is not known | From recall. |
| Riemann map, Schwarz lemma, Koebe's quarter theorem | Standard. |

## 8. Disclosure

- This is a rotation session, not a blind one. I read the Generation A kills named in the header, and `INDEX.md`.
- I started no subagent. An advisory review tool offered to this session was unavailable, so no second reading of this memo took place before it was committed.
- I wrote two files, both in this directory: this memo and `genB_checks_L10.py`. I edited no existing file.
