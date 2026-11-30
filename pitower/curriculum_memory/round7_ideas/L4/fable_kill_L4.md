# Round 7, Lens L4 (Iteration theory): written kill

- **Deliverable:** `R7.2` (bearing `crux`), Phase A, Generation A. **Author:** Claude Fable 5.2 (`xhigh`), blind session.
- **Read before writing:** `CLAUDE.md` §0 and §6.10; `pitower/purposes_round7.md` Part I and §12; `pitower/curriculum_memory/ROUND7_CRUX_BRIEF.md`. No other lens file and no other branch was opened.
- **Date:** 2026-11-29 (session clock).
- **Outcome:** `KILL`, with the scope of §0 and the limits of §7. No idea card is offered.
- **Checks:** `fable_checks_L4.py` in this folder (mpmath floating point, not interval-certified; no proof below depends on it).

## 0. Verdict and scope

**The object of the lens** (`purposes_round7.md` §7): an invariant of the map $y \mapsto \pi^y$ (Schröder, Abel, Kneser) that constrains which orbit points can be integers.

**Verdict.** The lens does not produce that object. Every theorem of the lens that is proved or examined here is about the family $E_b(z) = b^z$ and holds at every base $b > e^{1/e}$. It therefore holds at base $2$, at base $3$ and at every real super-root $t_N$, where the fourth tower is an integer. By Proposition A, a proof through this lens needs one more step: an exact property of $\pi$ in the sense of A2, such as $e^{i\pi} = -1$. None of the tools examined in §5 supplies that step (a census, not a theorem). In the one case worked out, the multiplier of a fixed point, the step would be a transcendence statement with more exponentials than the crux.

**What is proved and what is not.**
- Proved here: Propositions A to D and Facts 1 to 6 (§§1 to 4).
- Argued tool by tool, not a theorem: the census of §5, that every tool named in the assignment gives only statements that hold at every base of the ray.
- Not claimed: that no future theorem can couple the period of $E_b$ to the orbit of $1$. §7 names what would reopen the lens.

**Why no card.** Field 6 of the card needs a first lemma that is false at a named decoy. Every statement this lens proves about $E_\pi$ is also true for the genuine holomorphic map $E_{t_N}$. I found no L4 statement that is false at a super-root other than a restatement of the target.

**Tests.** The lens passes A1 (it uses complex analysis), A3 (no finite-order assumption) and A4 (no algebraic group). It fails A2. An argument built on conjugacy invariants also fails A5. On A6 it is silent (§6).

## 1. Setup

Throughout, $R = (e^{1/e}, \infty)$, $b \in R$, $\lambda = \log b > 1/e$, $E_b(z) = e^{\lambda z}$, and $p_n = p_n(b) = {}^n b$ with $p_{-1} = 0$, $p_0 = 1$.

**Fact 1 (the tower is the singular orbit).** $E_b$ has no critical point ($E_b' = \lambda E_b \ne 0$) and omits only the value $0$, its one asymptotic value. Since $E_b(0) = 1$, the tower is the forward orbit of the only singular value: $p_n = E_b^{\circ(n+1)}(0)$.

**Fact 2 (over $\mathbb{C}$ the word "invariant" has no content by itself).** The change $w = \lambda z$ conjugates $E_b$ to $f_\lambda(w) = \lambda e^w$. Conformal automorphisms of $\mathbb{C}$ are the affine maps $A(w) = \alpha w + \beta$, and $A^{-1} \circ f_\lambda \circ A(w) = (\lambda e^{\beta} e^{\alpha w} - \beta)/\alpha$ equals $f_{\lambda'}(w)$ for all $w$ only if $\alpha = 1$, $\beta = 0$, $\lambda' = \lambda$. So the conformal conjugacy class of $E_b$ determines $b$, and every predicate of $b$, the target included, is formally "an invariant of the map". The lens has content only through the theorems that iteration theory proves about its objects. The kill is about those theorems.

In the normal form the tower is $w_n = \lambda p_n = f_\lambda^{\circ(n+1)}(0)$, and "${}^4 b \in \mathbb{Z}$" reads "$w_3 \in \log\mathbb{N}$", which is form F4.

**Fact 3 (no real fixed point; every fixed point repels).** *Proof.* On $\mathbb{R}$ the minimum of $e^{\lambda x} - x$ is $(1 + \log\lambda)/\lambda > 0$, so $E_b(x) > x$. A fixed point of $f_\lambda$ is a $w \ne 0$ with $\lambda = w e^{-w}$, and its multiplier is $f_\lambda'(w) = w$. Suppose $|w| \le 1$ and write $w = r e^{i\theta}$, $0 < r \le 1$, $\theta \in (-\pi, \pi]$. Then $\arg(w e^{-w}) \equiv \theta - r\sin\theta \pmod{2\pi}$, with $|\theta - r\sin\theta| \le \pi + 1 < 2\pi$, and $\theta - r\sin\theta = 0$ only for $\theta = 0$ because $|r\sin\theta| < |\theta|$ otherwise. So $w e^{-w} > 0$ forces $w \in (0, 1]$ and $\lambda = w e^{-w} \le 1/e$, a contradiction. $\blacksquare$

The fixed points are $z_k = -W_k(-\lambda)/\lambda$, in conjugate pairs. Write $z_+$ for the member of the pair $k \in \{0, -1\}$ that lies in the upper half-plane and $\mu = \lambda z_+$ for its multiplier, so $|\mu| > 1$ and $\lambda = \mu e^{-\mu}$.

## 2. The separation requirement

**Proposition A (statements that hold along the ray cannot separate).** Let $N^*$ be an integer nearest to ${}^4\pi$ and $t^* = t_{N^*}$, so that $|t^* - \pi| < 10^{-666{,}262{,}452{,}970{,}848{,}524}$ (brief §3.2). Suppose an argument for ${}^4\pi \notin \mathbb{Z}$ uses, about its base, only statements that are true for every $b$ in a set $S$. Then $t^* \notin S$. In particular:
1. $S$ is not $R$ and is not $(3, 4)$.
2. If $S$ is an interval (the argument works from an enclosure of $\pi$), the enclosure excludes $t^*$. That is stop-list entry 14.
3. Otherwise some step is true at $\pi$, false at $t^*$, and not obtained from an enclosure. That step is an exact property of $\pi$ in the sense of A2.

*Proof.* Run with $b = t^*$, the argument would prove ${}^4 t^* \notin \mathbb{Z}$, which is false. So one of its steps fails at $t^*$. (If ${}^4\pi$ were an integer, then $t^* = \pi$, the target would be false and no valid argument would exist.) $\blacksquare$

This is framing fact 1 of the brief, applied to the base. It is used as follows: every proposition and fact in §§1 to 4 is true for all $b \in R$, so none of them can be the step in item 3.

A quantitative form of item 2 for a numerical invariant: if $I(b)$ is Lipschitz near $\pi$ with constant $L$, then $|I(\pi) - I(t^*)| \le L\,|\pi - t^*|$. For the multiplier, $d\mu/db = e^{\mu}/(b(1 - \mu))$ and $|d\mu/db| \approx 0.247$ at $\pi$. Telling $\mu(\pi)$ from $\mu(t^*)$ needs as many bits of $\mu$ as entry 14 needs of $\pi$.

## 3. Three statements about the lens's own objects

**Proposition B (real conjugacy).** For $b, b' \in R$ there is an increasing homeomorphism $h : \mathbb{R} \to \mathbb{R}$ with $h \circ E_b = E_{b'} \circ h$ and $h(p_n(b)) = p_n(b')$ for all $n \ge -1$.

*Proof.* By Fact 3 the increasing sequence $p_n(b)$ has no finite limit (a limit would be a real fixed point), so $\mathbb{R} = (-\infty, 0) \cup \bigcup_{n \ge 0} [p_{n-1}, p_n)$. Put $h(x) = (\lambda/\lambda')\,x$ for $x < 0$, and $h = E_{b'}^{\circ n} \circ (E_b|_{\mathbb{R}})^{-n}$ on $[p_{n-1}(b), p_n(b))$; the inverse branch carries that interval onto $[0, 1)$ and $E_{b'}^{\circ n}$ carries $[0, 1)$ onto $[p_{n-1}(b'), p_n(b'))$. Each piece is an increasing bijection and the pieces meet at their endpoints, so $h$ is an increasing homeomorphism. On $[p_{n-1}, p_n)$, $h \circ E_b = E_{b'}^{\circ(n+1)} \circ E_b^{-(n+1)} \circ E_b = E_{b'} \circ h$. For $x < 0$, $E_b(x) \in (0, 1)$ where $h$ is the identity, and $E_{b'}(h(x)) = e^{\lambda' (\lambda/\lambda') x} = E_b(x)$. $\blacksquare$

**Corollary.** Any quantity or statement attached to the real system $(\mathbb{R}, E_b)$ with its marked singular orbit that is unchanged by increasing conjugacy takes the same value at $\pi$, $2$, $3$ and every $t_N$. Since $h_{\pi \to 2}({}^4\pi) = 65536$, an argument that derives "$p_4 \notin \mathbb{Z}$" from such data derives it at base $2$, where it is false (A5). This covers the Abel and Schröder equations on the real line, real fractional iterates, real itineraries and any rate defined up to conjugacy.

*Remark.* Where real-analytic Abel functions $\psi_b, \psi_{b'}$ are available, $h = \psi_{b'}^{-1} \circ \psi_b$ is a real-analytic conjugacy. Kneser's theorem gives this for base $e$. I did not verify a published statement for every base, and the corollary does not need it.

**Proposition C (the tower as a function of the height: the lens's first test).**
1. If $F(s + 1) = b^{F(s)}$ and $F(0) = 1$, then $F(n) = {}^n b$ for every integer $n \ge 0$. For every interpolation, Kneser's included, "$F(4) \notin \mathbb{Z}$" is form F1 word for word.
2. If $F$ is a real-analytic increasing solution on $(-2, \infty)$, so is $F \circ \phi_c$ with $\phi_c(s) = s + c\,(1 - \cos 2\pi s)$ and $|c| < 1/(2\pi)$. All of them agree at the integers, and $F \circ \phi_c(1/2) = F(1/2 + 2c)$ fills an open interval. A value at a non-integer height is a property of a normalisation, not of the orbit.
3. Let $P_b$ be the Poincaré function at $z_+$: entire, $P_b(0) = z_+$, $P_b'(0) = 1$, $P_b(\mu w) = b^{P_b(w)}$. Its Taylor coefficients lie in $\mathbb{Q}(\lambda, \mu)$ (for example $a_2 = \lambda/(2(\mu - 1))$). There is $w_0$ with $P_b(w_0) = 1$, and then ${}^n b = P_b(w_0 \mu^n)$ for all $n \ge 0$, while $P_b(w_0/\mu)$ is a non-zero multiple of the period $2\pi i/\lambda$. So $F_b(s) = P_b(w_0 \mu^s)$ is an entire function of the height with $F_b(n) = {}^n b$, at every base of the ray.

*Proof.* (1) Induction. (2) $\phi_c(s + 1) = \phi_c(s) + 1$, $\phi_c(n) = n$, $\phi_c' = 1 + 2\pi c \sin 2\pi s > 0$, and $\phi_c$ maps $(-2, \infty)$ onto itself. (3) Koenigs' theorem at a repelling fixed point gives $P_b$ near $0$, and the functional equation extends it to $\mathbb{C}$. Comparing coefficients of $w^n$ in $P_b(\mu w) = z_+ \exp(\lambda(P_b(w) - z_+))$ gives $a_n(\mu^n - \mu) = (\mu/\lambda)\,Q_n(\lambda, a_1, \dots, a_{n-1})$ with $Q_n$ a rational polynomial. $P_b$ omits $0$ because $P_b(w) = b^{P_b(w/\mu)}$; being entire and non-constant it omits no other value (Picard), so $w_0$ exists. Then $b^{P_b(w_0/\mu)} = 1$ and $P_b(w_0/\mu) \ne 0$. $\blacksquare$

*Consequence.* At base $2$ the same function returns $1, 2, 4, 16, 65536$ at $n = 0, \dots, 4$. A growth or interpolation theorem whose hypotheses hold at every base of the ray therefore cannot forbid an integer value at one index (A5). A theorem whose hypotheses depend on the base, holding at $\pi$ and failing at $2$, is not refuted by base $2$. Its decoy is $t^*$: by Proposition A its hypotheses hold at $t^*$ as well, unless one of them is exact.

**Proposition D (integer-hitting bases are dense).** The set $D = \{b \in R : {}^n b \in \mathbb{Z} \text{ for some } n \ge 1\}$ is countable and dense in $R$.

*Proof.* For each $n$, $b \mapsto {}^n b$ is continuous and strictly increasing on $R$, so each integer has at most one preimage: $D$ is countable. For $c < d$ in $R$, with $u_n = {}^n c \le v_n = {}^n d$: $v_{n+1} - u_{n+1} \ge d^{u_n} - c^{u_n} = c^{u_n}((d/c)^{u_n} - 1) \to \infty$, since $u_n \to \infty$. For large $n$ the image of $[c, d]$ under $b \mapsto {}^n b$ is an interval of length above $1$ and contains an integer. $\blacksquare$

*Consequence.* No condition that holds on an open set of bases implies that the orbit of $1$ misses the integers at all heights. A constraint that covers all heights therefore has to be an exact condition on the base, at every base and not only at $\pi$. At a fixed height the integer-hitting bases are discrete, and a condition on an open set can avoid them. Near $\pi$ their spacing is about $0.0128$ at height 2, $7.4 \times 10^{-21}$ at height 3 and $10^{-666262452970848524.15}$ at height 4; the last is Proposition A item 2.

## 4. Where the constant $\pi$ sits in the family

**Fact 4 (the constant belongs to the family, not to the member).** For every $b > 1$ the periods of $E_b$ are $\tau_b\mathbb{Z}$ with $\tau_b = 2\pi i/\lambda$, so
$$\frac{\tau_b\,E_b'(0)}{2i} = \pi \quad \text{for every } b.$$
The maps $E_2$, $E_3$ and $E_{t_N}$ carry the number $\pi$ exactly as $E_\pi$ does. The base $\pi$ is singled out by a coincidence between this family constant and the first orbit point, $p_1(b) = \tau_b E_b'(0)/(2i)$. Equivalently $E_b(c_b) = -1$ with $c_b = ib/\lambda$, because $E_b(c_b) = e^{ib}$. Pinned to $3 < b < 4$, this is A2.

**Fact 5 (the point where the coincidence lives).**
1. $c_b \notin \mathbb{R}$. The coincidence is not a statement about the real system of Proposition B.
2. For every $b > 1$ and $m \ge 1$: $p_{m-2} < E_b^{\circ m}(-1) < p_{m-1}$. The forward orbit of $-1$, which the orbit of $c_\pi$ joins after one step, never meets the tower. *Proof.* $p_{-1} = 0 < 1/b = E_b(-1) < 1 = p_0$, and $E_b$ is increasing on $\mathbb{R}$. $\blacksquare$
3. Caveat. This does not show that the two orbits are unrelated. They are related by $E_b(-1) = 1/E_b(1)$. That is the homomorphism law, and an argument that uses it is exponential-field algebra (stop-list entry 1), not iteration. Fact 5 locates the gap. It does not prove that the gap cannot be bridged.

**Fact 6 (the exact identities of the lens are identities in the base).** Three examples of exact statements that iteration theory does prove:
1. $\sum_k z_k^{-2} = 1 - 2\log b$, the sum over all fixed points of $E_b$.
2. The Koenigs coefficients lie in $\mathbb{Q}(\lambda, \mu)$ with $\lambda = \mu e^{-\mu}$ (Proposition C).
3. $(E_b^{\circ n})'(1) = \lambda^n\,p_1 p_2 \cdots p_n$.

Each holds at every base and contains $b$ only through $\lambda$, fixed points and tower values. None contains $e^{ib}$. Moving A2 into an invariant makes it longer, not shorter: in the multiplier coordinate "$b = \pi$" reads $\exp(i \exp(\mu e^{-\mu})) = -1$ with $3 < \exp(\mu e^{-\mu}) < 4$.

*Proof.* (1) $g(w) = w e^{-w} - \lambda$ is entire of order $1$, its zeros are the fixed points $w_k = \lambda z_k$ of $f_\lambda$, and $g(0) = -\lambda \ne 0$. Hadamard's factorisation with $\sum |w_k|^{-2} < \infty$ gives $(g'/g)'(0) = -\sum_k w_k^{-2}$. With $g'(0) = 1$ and $g''(0) = -2$, $(g'/g)'(0) = 2/\lambda - 1/\lambda^2$, so $\sum_k w_k^{-2} = (1 - 2\lambda)/\lambda^2$. (I did not search for a reference.) (3) Chain rule with $E_b' = \lambda E_b$. $\blacksquare$

## 5. Census of the tools named in the assignment

"Along the ray" means: the statement holds for every $b \in R$, so Proposition A applies.

| Tool | What it gives for $E_b$ | Along the ray | Closed by |
|---|---|---|---|
| Schröder / Koenigs linearizer, Poincaré function | Exists at each fixed point for every $b \in R$ (Fact 3). The tower is $P_b(w_0\mu^n)$ (Proposition C). | Yes. The values $\mu$, $w_0$ vary smoothly with $b$. | A5: the same formula returns $65536$ at base $2$. Numerical values: Proposition A item 2, entry 14. An exact property of $\mu(\pi) = -W(-\log\pi)$ would be a new transcendence statement with more exponentials than the crux; none is known to me. |
| Abel function, real fractional iteration | Conjugates $(\mathbb{R}, E_b)$ to a translation. The conjugacy class does not depend on $b$. | Yes | Proposition B (A5) |
| Kneser's real-analytic tetration | An analytic function of the height. At integer heights it is the tower; elsewhere it depends on the normalisation. | Yes, as far as it is established (Kneser: base $e$) | Proposition C; A2 |
| Écalle invariants, horn maps, Lavaurs maps | Attached to a parabolic fixed point. In this family that is the base $e^{1/e}$ (fixed point $e$, multiplier $1$), and Lavaurs maps describe the limit $b \downarrow e^{1/e}$; $t_2$ sits near that regime ($\lvert\mu\rvert = 1.0012$). At $\pi$ the fixed points are far from parabolic ($\lvert\mu\rvert = 1.4315$). | They are data of another parameter, or functions of $b$. | A2. Not examined beyond this placement (§7). |
| Baker–Rippon–Devaney–Misiurewicz dynamics | $J(E_b) = \mathbb{C}$ whenever the singular orbit escapes, so for every $b \in R$; no real fixed point and all fixed points repel (Fact 3). | Yes: qualitative, and the same at $2$, $3$, $t_N$ | A5 |
| Itineraries, external addresses | The orbit of $1$ stays on the positive real axis, inside the period strip $\lvert\operatorname{Im} z\rvert < \pi/\lambda$, for every $b$. | Yes | Proposition B (A5) |
| Lyapunov exponent, escape rate | $(E_b^{\circ n})'(1) = \lambda^n p_1 \cdots p_n$ (Fact 6): an expression in the tower. | Yes | Restates the field of form F6 (entries 1 and 7) |
| Multiplier spectrum, trace identities | Fact 6 | Yes | A2 |
| Parameter space of the exponential family | $\log\pi$ lies on the real ray $\lambda > 1/e$ of escaping parameters. On the ray the singular orbit is strictly increasing, so no singular-orbit relation holds at any of its parameters. The parameters $\lambda \in 2\pi i\mathbb{Z} \setminus \{0\}$ do have one ($0 \mapsto \lambda \mapsto \lambda$) and are given exactly in terms of $\pi$; none is on the ray. | No dynamical characterisation of $\log\pi$ is known to me. | A2 |
| Arithmetic dynamics | Integer points in orbits are controlled for rational maps over number fields (Silverman 1993, through Roth's theorem). $E_\pi$ is transcendental with a transcendental parameter, and no height theory applies. In this family the orbit of $1$ is entirely integral at $b = 2, 3$ and integer-hitting bases are dense (Proposition D). | No object | A5. For algebraic bases the questions are of Gelfond–Schneider type (entries 1 and 13). A finiteness theorem cannot exclude one hypothetical point (as in entry 11). |

**The first test, answered.** As a function of the height the tower has two interpolations: a real-analytic one of Kneser type and the entire one $F_b(s) = P_b(w_0\mu^s)$. Both restate the target at $s = 4$. What is known about integer values of $E_\pi^{\circ n}(1)$ is what §2 of `purposes_round7.md` lists: Lindemann at $n = 1$, the algebraic fact that two consecutive heights are not both integers, and digits at $n = 2, 3$. I know of no arithmetic statement about $\operatorname{tet}_b(s)$ at a non-integer height for any base. What this lens can prove holds along the ray and so says nothing about integrality.

## 6. Controls and checks run

| Control | What the lens's objects say |
|---|---|
| Base $2$ | Every object exists. $h_{\pi \to 2}$ carries $1, \pi, {}^2\pi, {}^3\pi, {}^4\pi$ to $1, 2, 4, 16, 65536$, and the Koenigs interpolation gives $F_2(4) = 65536$. The lens does not conclude non-integrality, because it concludes nothing about integrality. |
| Base $3$ | Same; $\lvert\mu\rvert = 1.4140$. |
| $t_2 = 1.44660143243$, $t_3 = 1.56362790328$, $t_{10} = 1.73431248697$ | On the ray ($e^{1/e} = 1.44466786101$). All facts hold; ${}^4 t = 2, 3, 10$; $\lvert e^{it} + 1\rvert > 1$. $F_{t_{10}}(4) = 10$. |
| $t_N \in (3, 4)$ with $N = 10^{10^{15}}$: $t_N = 3.0717833475418215487\ldots$ | All facts hold. The data differ smoothly from those at $\pi$ ($\lvert\mu\rvert = 1.4231$ against $1.4315$); $\lvert e^{it_N} + 1\rvert = 0.0698$. |
| ${}^3\pi$ (A6) | Fractional part $0.29744912964\ldots$ (recomputed, agrees with brief §3.2). The lens makes no prediction: $h_{\pi \to 2}({}^3\pi) = 16$, so conjugacy data do not see a fractional part. No disagreement and no information. |
| ${}^4 e$ (A6) | Same: $h_{e \to 2}({}^3 e) = 16$, so ${}^4 e \mapsto 65536$, while the certified fractional part is $0.2212\ldots$ (brief §3.2, not recomputed here). |

Checks in `fable_checks_L4.py`, all passing, run time under one second:
1. Super-roots $t_2, t_3, t_{10}$ and the decoy $t_N \in (3, 4)$ by bisection on a sign change; agreement with brief §3.2 for the first three.
2. At $b \in \{2, 3, e, \pi, t_2, t_3, t_{10}, t_N\}$: $|\mu| > 1$; $\tau_b \lambda/(2i) = \pi$; $e^{ib} = -1$ only at $\pi$.
3. Proposition B: $h_{b \to 2}$ maps the orbit to $1, 2, 4, 16$ for $b \in \{\pi, e, t_{10}, t_N\}$; the relation $h(\pi^x) = 2^{h(x)}$ at random real $x$.
4. ${}^3\pi$: integer part and fractional part.
5. Fact 5 item 2 at all eight bases for $m \le 3$.
6. Fact 6 item 1 at $b \in \{2, \pi, t_N\}$ to within $10^{-6}$ (partial sums with one extrapolation step).
7. Proposition C item 3: $F_b(n) = {}^n b$ for $n \le 3$ and $F_b(-1) = 2\pi i/\lambda$ at six bases; $F_2(4) = 65536$, $F_{t_{10}}(4) = 10$.
8. $|d\mu/db|$ at $\pi$; $\log_2 g'(\pi) = 67.0761$ and $\log_{10} ({}^4 x)'(\pi) = 666262452970848524.15$, in agreement with brief §3.2.
9. An integer-relation search on $1, \pi, \log\pi, \pi\log\pi, \operatorname{Re}\mu, \operatorname{Im}\mu, |\mu|^2, \operatorname{Re} w_0, \operatorname{Im} w_0$ at base $\pi$ (60 digits, coefficients up to $10^4$) found nothing. A null result of this size is not evidence and is not used in the argument.

## 7. What this does not prove, and what would reopen the lens

1. **The exact branch is not closed by a theorem.** Showing that each ingredient fails alone does not exclude a combination: Lindemann's proof is analysis of $\exp$ that holds uniformly, plus one exact property. What is shown is that this lens supplies the uniform analysis and none of the exact input.
2. **Fact 5 locates a gap and no more.** See its caveat.
3. **Not examined in depth:** Écalle's resurgence, thermodynamic formalism for the exponential family, and the tetration literature beyond the sources below. No rigidity or non-conjugacy result over $\mathbb{C}$ is used; Fact 2 is the two-line affine computation.
4. **Kneser's theorem** enters only in remarks and only for base $e$.
5. **The numerical checks** are floating point and illustrate; they certify nothing.

**Re-entry trigger.** An iteration-theoretic object on which $b \mapsto e^{ib}$ acts naturally. One concrete form: the integers are the full preimage of the first post-singular point under another member of the same complex family, $\mathbb{Z} = \{z : e^{2\pi i z} = 1\}$, the member $\lambda_2 = 2\pi i$ whose singular orbit is $0 \mapsto 1 \mapsto 1$; and $\pi = \lambda_2/(2i)$. The target says that the singular orbit of the member $\lambda_1 = \log\pi$ avoids that preimage at step 4, where $e^{\lambda_1} = \lambda_2/(2i)$. A theorem relating orbits of two members of $\{z \mapsto e^{\lambda z}\}$ tied in this way would reopen the lens. I know of none, and every theorem named in the assignment treats one member at a time.

## 8. Sources

Web searches on 2026-11-29 (session clock). Statements were confirmed from abstracts and secondary citations; no full text was opened.

- H. Kneser (1950), brief §6 source 6: real-analytic Abel function for $e^x$. Used in remarks only, base $e$ only.
- M. Misiurewicz and R. Devaney: $J(\lambda e^z) = \mathbb{C}$ for $\lambda > 1/e$, and more generally when the orbit of $0$ escapes. The statement and both attributions were confirmed through secondary statements in arXiv:1006.0222, arXiv:1405.7784, arXiv:1502.01961 and arXiv:math/9205209. The titles and years of the two original papers were not returned by the search and are not cited here. Used in one census row.
- W. Paulsen and S. Cowgill (2017), "Solving $F(z+1) = b^{F(z)}$ in the complex plane", *Adv. Comput. Math.* 43, 1261–1282: tetration for $b > e^{1/e}$ and a uniqueness statement. Abstract and secondary summaries only. Not used in any proof.
- J. Silverman (1993), "Integer points, Diophantine approximation, and iteration of rational maps", *Duke Math. J.* (volume not returned by the search): finitely many integer points in an orbit of a rational map unless the second iterate is a polynomial. Secondary summaries only. Used in one census row.
- I. N. Baker and P. J. Rippon (1983, 1984): named in the assignment. A search did not confirm the statement I had in mind, so nothing here relies on them; Fact 3 is proved directly.

Everything else in this file is proved in the file.
