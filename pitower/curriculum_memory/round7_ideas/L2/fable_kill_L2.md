# Round 7, Lens L2 (integer companion): written kill

- **Lens:** L2, integer companion (`pitower/purposes_round7.md` Section 7).
- **Author:** Claude Fable 5.2 (`xhigh`), primary model for this lens, one fresh-context session.
- **Date:** 2026-11-29.
- **Outcome:** `KILL`. No card is submitted.
- **Blindness:** I read `CLAUDE.md` (Sections 0 and 6.10), `pitower/purposes_round7.md` (Part I and Section 12) and `pitower/curriculum_memory/ROUND7_CRUX_BRIEF.md`. I opened no file under `round7_ideas/` and no other branch.
- **Evidence class:** `LLM-audited (unrefereed)` prose. The numerical checks are in `fable_L2_notes.md`. Nothing here is kernel-checked, and nothing here moves the distance.

**Notation.** $X = {}^4\pi$, $\sigma = {}^3\pi$, $\theta = \sigma\log\pi = \log X$, $\beta = \theta/\pi$. $H$ is the hypothesis $X = N \in \mathbb{Z}$. "SC" is Schanuel's conjecture. Stop-list numbers refer to Section 4 of the crux brief.

---

## 1. Result in plain words

A companion proof shows that $X$ is not an integer by proving an exact equation: $X$ plus an explicit non-zero remainder equals an integer. It therefore contains a second exact description of the number $X$, beyond its definition. The target itself is only an inequation.

For each mechanism in the catalogue (Section 4) the second description is a precise statement about $X$, which I call the demand. Each demand falls into one of four groups.

1. **False outright.** The bare form of D4 (the exponent $\sigma$ is an integer or a half-integer) is false by the certified digits of ${}^3\pi$. D8 (an integer base) is false for $\pi$. D5 in the form the classical proofs use (a ring finite over $\mathbb{Z}$) is false because the ring contains $\pi$.
2. **An exact algebraic relation.** D1, D2, D3 in its elementary case, and the general form of D4 each need an algebraic relation among $\pi$, $\log\pi$, $\pi^\pi$, $\sigma$, $X$ and numbers $e^{\pi\beta'}$ with $\beta'$ algebraic. Under SC no such relation exists (Proposition 2). Each such relation would already give the target by a classical theorem, with no companion needed, so it is a harder statement than the target, and no method is known that proves one.
3. **A restatement.** D7 (counting and topological integers) restates the kernel form F2. D9 has no starting point (stop-list 13 and 14). The integers that the hypothesis $H$ forces lie in a ring with no size inequality; a single non-constant integer in that ring is excluded only under the conclusion of Lemma S4, and the known substitutes for the inequality are stop-list entries 7 to 10 (Section 6).
4. **Not excluded.** Three demands are not excluded by any theorem or named conjecture I can cite: D2′ (an integral value of $j$, or of another modular function with integer $q$-expansion, away from the CM points); the Bessel case of D3 (coefficients of weight-zero forms); and D6 (a representation of $X$, $\theta$ or $\sigma$ as a period or as a value of a $G$- or $E$-function). Each is an exact identity for $X$ that no finite computation can confirm and for which no proof route is known. D2′ fails at every computable neighbour.

No candidate gives a first lemma that is false at a named super-root and can be tested within an hour, so I close the lens instead of submitting a card that fails my own controls.

---

## 2. The object, stated so that it is not vacuous

If the target is true, the integer $A = \lceil X \rceil$ satisfies $0 < A - X < 1$. So "an integer $A$ with $A - X$ small and non-zero" exists whenever the target holds, and asking for it is asking for the target. The object of the lens is the proof data:

- **(E)** an exact identity $X = A - R$, in which $A$ and $R$ are defined without the digits of $X$;
- **(I)** a proof that $A \in \mathbb{Z}$;
- **(II)** a proof that $0 < |R| < 1$.

There is also a hypothesis-driven form (Niven, Hermite): a quantity $Q$ with $H \Rightarrow Q \in \mathbb{Z}$ and, by analysis, $0 < |Q| < 1$.

The two model cases:

- **Pisot.** $\alpha^n = \operatorname{Tr}(\alpha^n) - \sum_{j \ge 2}\alpha_j^n$. (I) is the integrality of symmetric functions of algebraic integers; (II) is $|\alpha_j| < 1$.
- **CM.** With $\tau = (1 + \sqrt{-163})/2$ and $q = -e^{-\pi\sqrt{163}}$: $e^{\pi\sqrt{163}} = 640320^3 + 744 - 196884\,e^{-\pi\sqrt{163}} + \dots$. (I) is $j(\tau) = -640320^3$, from CM theory; (II) is the size of $q$.

In both cases the number is given by an arithmetic description ($\alpha^n$; $e^{\pi\sqrt{d}}$), and non-integrality already follows from that description (irreducibility; Gelfond–Schneider). The companion explains nearness to an integer. It is never the source of the arithmetic description.

---

## 3. General facts about any companion proof

**Fact 1 (a companion is an equation).** (E) and (I) say $X = A - R$ exactly. In the CM case $R = \rho(X)$ for an explicit function $\rho$, so $X$ is pinned to one point of the discrete set $\{x : x + \rho(x) \in \mathbb{Z}\}$. An equation between a number defined by analysis and an integer cannot be established by finite-precision computation. The target, an inequation, can. So (I) has to come from structure.

**Fact 2 (super-roots).** Suppose the construction makes sense for bases $x$ in an interval $U \ni \pi$, with ${}^4x = A(x) - R(x)$. No super-root $t_N \in U$ satisfies both (I) and (II): otherwise $A(t_N) - N$ is a non-zero integer of absolute value below 1. Near $\pi$ the super-roots are less than $10^{-6.6\times10^{17}}$ apart. An estimate such as (II) holds on an open set. Hence (I) fails at every super-root in $U$, and the proof of integrality must use an exact property of $\pi$ at full precision (test A2). If the construction exists only at $x = \pi$, the exact property was used in forming it.

**Fact 3 (ordered models).** Let $R$ be an ordered real-closed exponential field with integer part $Z_R$ and ${}^4\pi_R = N \in \mathbb{Z}$ (stop-list 3). If $A \in Z_R$ and $0 < |A - N| < 1$, then $Z_R$ has an element strictly between 0 and 1, which an integer part does not. So (I) and (II) cannot both be derived from order, convexity of $\exp$, integer parts, conjugation and a cyclic kernel.

**Fact 4 (size inequality).** A discrete subring of $\mathbb{C}$ containing 1 is $\mathbb{Z}$ or an order in an imaginary quadratic field (a discrete subgroup of $\mathbb{C}$ has rank at most 2). The step "a non-zero integer has absolute value at least 1" is therefore available only after a norm to $\mathbb{Z}$, and a norm exists only on rings that are finite over $\mathbb{Z}$.

**Fact 5 (where exact $\pi$ enters).** Wherever the exact value of $\pi$ enters an integrality proof in the catalogue, it does so in one of three ways:

- **(K) as a period:** algebraic multiples $c\,\pi^k$ of powers with $k \in \tfrac12\mathbb{Z}$;
- **(Q) as a nome:** $e^{\pi\beta'}$ with $\beta'$ algebraic, at special points of modular functions;
- **(A) under a hypothesis** that places $\pi$, or the evaluation points, in a number field.

For $X = \pi^\sigma = e^{\pi\beta}$: (K) needs $X = c\,\pi^k$ with $c$ algebraic, (Q) needs $\beta$ algebraic, and (A) needs a number field. Sections 5 and 6 show that the first is false by digits when $c = 1$ and otherwise contradicts SC and implies the target by itself; that the second contradicts SC and implies the target by itself; and that the third is false.

---

## 4. Catalogue of mechanisms

| # | Mechanism | Identity "integer = number + remainder" | What proves integrality | Demand on $X = {}^4\pi$ | The demand alone gives the target by | Status of the demand |
|---|---|---|---|---|---|---|
| M1 | Conjugates: Pisot and Salem numbers, Lucas sequences, Weil numbers, hyperbolic terms of trace formulas | $\operatorname{Tr}(\alpha^n) = \alpha^n + \sum_{j\ge2}\alpha_j^n$ | Symmetric functions of algebraic integers | **D1:** $X$ algebraic and irrational, with known conjugates | Irrational numbers are not integers | Contradicts SC |
| M2 | CM values: $j$, Weber functions, Ramanujan class invariants, eta quotients | $j(\tau) = q^{-1} + 744 + \sum_{n\ge1} c_n q^n$ | CM theory: $\tau$ is fixed by an isogeny, so $j(\tau)$ is an algebraic integer | **D2:** $\beta = \theta/\pi$ is a real algebraic number | Gelfond–Schneider | Contradicts SC on tuples of length at most 4 |
| M2′ | Integral value of $j$, of another Hauptmodul, or of a mirror map, away from CM points | Same | Nothing known | **D2′:** $j$ at nome $1/X$ is an integer | The $q$-expansion (elementary); also Barré-Sirieix–Diaz–Gramain–Philibert | Not excluded; no route to a proof; false at ${}^3\pi$, $\pi^\pi$, ${}^4e$ |
| M3 | Fourier coefficients with exact formulas (Rademacher for $p(n)$), circle method | $p(n) = \sum_{k\le K} T_k(n) + \text{tail}$ | Counting | **D3:** $X \in \overline{\mathbb{Q}}(\pi)[e^{\pm\pi\sqrt{D}/m}]$, not constant in the exponential | Nesterenko: $\pi$ and $e^{\pi\sqrt{D}}$ are algebraically independent | Contradicts SC |
| M4 | Period powers: $\zeta(2m)$ and Bernoulli numbers, critical $L$-values, volumes of balls, Stirling, Wallis, index theorems; $\pi$ as a zero of $\sin$ | $\pi^{2m}\,\dfrac{2^{2m-1}\lvert B_{2m}\rvert}{\Gamma(2m+1)} = 1 + \sum_{k\ge2}k^{-2m}$ | Rational Taylor coefficients of $z\cot z$ | **D4:** $X = c\,\pi^k$ with $c$ algebraic, $k \in \tfrac12\mathbb{Z}$, $k \ne 0$. Bare form ($c = 1$): $\sigma \in \tfrac12\mathbb{Z}$ | Lindemann ($X = N$ makes $\pi^k$ algebraic) | Bare form false, by certified digits of ${}^3\pi$. General form contradicts SC |
| M5 | Hermite, Lindemann, Niven, Cartwright, Siegel–Shidlovskii | $\int_0^t f(u)e^{c(t-u)}\,du = e^{ct}F(0) - F(t)$ | The hypothesis puts points and derivatives in a number field; a norm maps to $\mathbb{Z}$ | **D5:** under $H$, the ring of points and derivatives is finite over $\mathbb{Z}$ | Not applicable | False: the ring contains $\pi$ |
| M6 | Padé and Hermite–Padé approximants, Beukers integrals, Apéry recurrences, matrix fields | $a_nX - b_n = \int\cdots$ | Denominator bounds for $G$-functions | **D6:** $X$, $\theta$ or $\sigma$ is a period or a value of a $G$- or $E$-function at an algebraic point, with a family of integrals | It would prove irrationality | No such representation is known; stop-list 12 |
| M7 | Counting and topology: lattice points, Gauss–Bonnet, index, dimension formulas, Weyl law, winding numbers, floor, sawtooth, Poisson and Euler–Maclaurin | integer $= (2\pi i)^{-k}\int\cdots$ | Counting, cohomology | **D7:** $X$ is a count, or the integral is evaluated to error below 1 | Not applicable | Restates F2; stop-list 14 |
| M8 | Integer orbits: Mills and Sylvester sequences, towers of an integer base | $a_{n+1} = F(a_n)$ | Induction | **D8:** the base is an integer | Not applicable | False for $\pi$; true at bases 2 and 3 |
| M9 | $p$-adic and adelic integrality, product formula | $\prod_v \lvert x\rvert_v = 1$ | Local integrality at every prime | **D9:** the tower has an image in $\mathbb{C}_p$ compatible with $\exp$ | Not applicable | Stop-list 13 and 14 |

Left to other lenses: the linearisation of $y \mapsto \pi^y$ at a fixed point writes ${}^n\pi$ as $\Sigma^{-1}(\lambda^n\Sigma(1))$, which resembles a Pisot power, but neither $\lambda$ nor $\Sigma$ carries an integrality statement (L4). The integer-valued function $z \mapsto \pi^z$ on $\mathbb{N} + \sigma\mathbb{N}$ belongs to L3.

---

## 5. The demands, one by one

**Lemma S4.** SC on tuples of length at most 4 implies that $\pi$, $\log\pi$, $\pi^\pi$, $\sigma$ are algebraically independent.
*Proof.* Apply SC to $(i\pi, \log\pi)$, then $(i\pi, \log\pi, \pi\log\pi)$, then $(i\pi, \log\pi, \pi\log\pi, \pi^\pi\log\pi)$. A relation $a\,i\pi + b\log\pi = 0$ with integers $a, b$ gives $\pi^{2b} = 1$, so $b = 0$ and then $a = 0$; SC gives $\pi, \log\pi$ algebraically independent. At each later step a $\mathbb{Q}$-linear relation among the entries, such as $a\,i\pi + \log\pi\,(b + c\pi + d\pi^\pi) = 0$, is a non-trivial polynomial relation among the numbers shown independent at the step before, so the entries are linearly independent and SC adds one to the transcendence degree. The last step gives transcendence degree 4 for $\mathbb{Q}(\pi, \log\pi, \pi^\pi, \sigma)$. $\square$

The proof uses only that $\pi$ is not a root of unity, so it runs in any exponential field where these instances of SC hold. The brief records that SC on tuples of length at most 4 holds in the Lock-1 barrier model, so the conclusion of Lemma S4 holds there too.

**Proposition 2 (conditional).** Assume SC. Then $X$ is transcendental over the field generated over $\overline{\mathbb{Q}}$ by $\pi$, $\log\pi$, $\pi^\pi$, $\sigma$ and any finite set of numbers $e^{\pi\beta'}$ with $\beta'$ real algebraic. In particular D1, D2 and D3 are false.
*Proof.* Choose $\beta'_1, \dots, \beta'_k$ so that $i, \beta'_1, \dots, \beta'_k$ are $\mathbb{Q}$-linearly independent. A rational relation among $i\pi$, $\pi\beta'_j$ and $\log\pi\cdot\{1, \pi, \pi^\pi, \sigma\}$ has the form $\gamma\pi + \log\pi\,(c_0 + c_1\pi + c_2\pi^\pi + c_3\sigma) = 0$ with $\gamma$ algebraic. By Lemma S4 this forces $\gamma = 0$ and $c_0 = \dots = c_3 = 0$, hence all coefficients vanish. SC on this tuple of length $5 + k$ gives transcendence degree $5 + k$ for $\mathbb{Q}(\pi, \log\pi, \pi^\pi, \sigma, X, e^{\pi\beta'_1}, \dots, e^{\pi\beta'_k})$. $\square$

SC is the reason the target is believed. Proposition 2 says that the same conjecture rules out the equations that M1, M2 and M3 need.

**D1 (conjugates).** The demand is that $X$ is an irrational algebraic number with known conjugates. A proof would need the minimal polynomial of $X$. Pisot's theorem closes any extension of the mechanism to other bases: if $\alpha > 1$ is real, $\lambda \ne 0$ and $\lVert\lambda\alpha^n\rVert$ is square-summable, then $\alpha$ is a Pisot number. Under $H$ the only integer sequence obtained is $N^k = \pi^{k\sigma}$.

**D2 (CM).** The nome is $q = 1/X = e^{2\pi i\tau}$ with $\tau = i\beta/2$. CM theory applies when $\tau$ is imaginary quadratic; variants with roots of the nome need $\beta$ real algebraic. If $\beta$ is algebraic, then $X = e^{\pi\beta} = (-1)^{-i\beta}$ with $-i\beta$ algebraic and not real, hence irrational, so $X$ is transcendental by Gelfond–Schneider. The demand therefore gives the target at once, and the companion adds nothing. It is false at every super-root for the same reason: $\log N/\pi$ is transcendental. By Lemma S4 it contradicts SC, and it fails in the Lock-1 model. Check C3: no integer polynomial of degree at most 4 with coefficients up to $10^{12}$ vanishes at $\beta$, and the continued fraction of $\beta^2$ shows no large partial quotient.

**D2′ (integral $j$ away from CM).** Write $j^*(x)$ for $j$ at nome $1/x$. Its expansion is $x + 744 + \sum_{n\ge1} c_n x^{-n}$ with positive integers $c_n$, so the sum decreases in $x$; it equals $0.98496$ at $x = 2\times10^5$ (check C2). Hence $0 < j^*(x) - x - 744 < 1$ for all real $x \ge 2\times10^5$, and $j^*(N) \notin \mathbb{Z}$ for every integer $N$ in that range. So "$j^*(X) \in \mathbb{Z}$" is false at every super-root, as Fact 2 requires, and it implies the target in one line. The theorem of Barré-Sirieix, Diaz, Gramain and Philibert (for $0 < |q| < 1$, $q$ and $J(q)$ are not both algebraic) gives more: the demand makes $X$ transcendental.
Proving the demand means proving that $i\theta/2\pi$ is the period ratio of an elliptic curve with integral $j$-invariant. By Schneider's theorem such a ratio is imaginary quadratic (this is D2) or transcendental. For a point $\tau$ that is given analytically and is fixed by no isogeny, no method is known that proves $j(\tau)$ is an integer. SC does not speak about $j$, so Proposition 2 does not cover this case. Check C2: $j^*$ is not an integer at $\pi^\pi$ or at ${}^3\pi$; at ${}^4e$ it equals ${}^4e + 744$ plus a positive term below $10^{-10^6}$, and the brief certifies the fractional part of ${}^4e$ as $0.2212\ldots$, so it is not an integer there either.

**D3 (exact formulas for Fourier coefficients).** A truncation of Rademacher's series for $p(n)$ lies in $\overline{\mathbb{Q}}[\pi^{-1}][Y, Y^{-1}]$ with $Y = e^{\pi\sqrt{24n-1}/m}$. If $X$ equals such an expression and $X = N$, there is a non-trivial polynomial relation between $\pi$ and $Y$, which contradicts Nesterenko's theorem that $\pi$ and $e^{\pi\sqrt{D}}$ are algebraically independent for every positive integer $D$. The demand again gives the target with no companion. For coefficients of weight-zero forms the terms are Bessel values at the same arguments; I know no theorem for that case, and it stays with D2′ as an exact identity with no route to a proof.

**D4 (period powers).** In $\zeta(2m)$, critical $L$-values, volumes, Stirling's and Wallis's formulas and index theorems, $\pi$ occurs as $c\,\pi^k$ with $c$ algebraic and $k \in \tfrac12\mathbb{Z}$. The same family arises from viewing $\pi$ as a zero of $\sin$ with "conjugates" $k\pi$: the sums $\sum_{k\ne0}G(k\pi)$ are rational for $G \in z^{-2}\mathbb{Q}[z^{-1}]$, from the residue of $G(z)\cot z$ at 0. To reach $X = \pi^\sigma$ this way one needs $X = c\,\pi^k$ with $c$ algebraic and $k \in \tfrac12\mathbb{Z}$, $k \ne 0$; that is, $\pi^{\sigma-k}$ algebraic. (The case $k = 0$ is D1.)
*Bare form, $c = 1$.* Then $\sigma = k \in \tfrac12\mathbb{Z}$. Check C1 (in agreement with the brief): the fractional part of $\sigma$ is $0.29744912964\ldots$, at distance $0.2025$ from $\tfrac12\mathbb{Z}$. This form is false, with no condition. Under $H$, moreover, $\sigma \notin \mathbb{Q}$.
*General form.* No digits decide whether $\pi^{\sigma-k}$ is algebraic. The demand is of the second group: if $X = c\,\pi^k$ and $X = N$, then $\pi^{2k} = (N/c)^2$ is algebraic, against Lindemann, so the demand gives the target with no companion; and by Proposition 2 it contradicts SC, since $X$ would be algebraic over $\mathbb{Q}(\pi)$.
The functional equation $(2\pi)^s\zeta(1-s) = 2\cos(\pi s/2)\Gamma(s)\zeta(s)$ is the one arithmetic identity I know in which $\pi^s$ occurs for every $s$. It does single out $\pi$ at full precision (check C5: a relative change of $10^{-30}$ in the base is detected). But its two sides are arithmetic only at integers $s$. At $s = \sigma$ it reads $2^{\sigma}X\,\zeta(1-\sigma) = 2\cos(\pi\sigma/2)\Gamma(\sigma)\zeta(\sigma)$, in which no factor is known to be rational.

**D5, D6, D7, D8, D9.** D5 is treated in Section 6. D6: no representation of $X$, $\theta$ or $\sigma$ as a period or as a value of a $G$- or $E$-function at an algebraic point is known, and stop-list 12 records that the known constructions do not reach towers. I do not claim that none exists. D7: a counting integer is locally constant in its parameters, so as a function of the base it is $\lfloor{}^4x\rfloor$ in another form and jumps exactly at the super-roots; evaluating it is stop-list 14, and its vanishing statements are F2. D8 holds at bases 2 and 3 and gives ${}^4 2, {}^4 3 \in \mathbb{Z}$, in agreement with A5; for $\pi$ the orbit $1 \mapsto \pi$ leaves $\mathbb{Z}$ at the first step. D9 has no starting point, since $\mathbb{Z}[\pi]$ is a polynomial ring (stop-list 14).

---

## 6. Inversion: assume ${}^4\pi = N$

What the hypothesis forces, and why none of it is a companion.

1. **Integers.** $g(N) \in \mathbb{Z}$ for every $g$ that is integer-valued on $\mathbb{Z}$: $N^k = \pi^{k\sigma}$, binomial coefficients in $N$, $2^N$, $\Gamma(N)$. To use one of them, $g(X)$ must be evaluated independently to within 1. If $g$ is a polynomial this is the hypothesis again. If $g$ is entire and not a polynomial, Pólya's theorem makes it grow at least like $2^r$, and the evaluation needs $X$ to its units digit (stop-list 14). The function-theoretic use of these values is L3.
2. **Vanishing.** $\sin(\pi X) = 0$, $e^{2\pi iX} = 1$, one factor of the sine product vanishes, $\pi\cot(\pi z)$ has a pole at $X$. Each is F2. The integer attached to it is the index of the vanishing factor, a floor function (D7).
3. **A field of transcendence degree at most 4.** All values and derivatives of the tower functions and of $e^{ix}$ at $x = \pi$ lie in $\mathbb{F} = \mathbb{Q}(i, \pi, \log\pi, \pi^\pi, \sigma)$ (form F6). Hermite's identity stays inside it: for $f \in \mathbb{Z}[x]$,
   $$\int_0^{\sigma} f(x)\,\pi^x\,dx = N\,F(\sigma) - F(0), \qquad F(x) = \sum_{j\ge0}(-1)^j\frac{f^{(j)}(x)}{(\log\pi)^{j+1}},$$
   which lies in $\mathbb{Z}[\sigma, 1/\log\pi]$, and the same identity for $e^{ix}$ on $[0, \pi]$ lies in $\mathbb{Z}[i, \pi]$. Let $R_H = \mathbb{Z}[i, \pi, \pi^\pi, \sigma, \log\pi, 1/\log\pi]$, the ring of the evaluation points, values and derivatives; every such integral lies in it. It contains $\pi$, which is transcendental, so it is not finite over $\mathbb{Z}$. By Fact 4 it is not discrete and has no norm to $\mathbb{Z}$, so demand D5 is false with no condition. If the conclusion of Lemma S4 holds, $R_H$ is a localised polynomial ring in four variables over $\mathbb{Z}[i]$ and no non-constant element of it is a rational number: no polynomial identity yields a non-trivial integer.
   The comparison with the classical proofs is exact. Niven's hypothesis $\pi = a/b$ collapses $\mathbb{Z}[\pi]$ to $\mathbb{Z}[1/b]$. Lindemann's hypothesis collapses it to an order in a number field. $H$ removes one unknown out of five, the top value $X$, and $X$ does not occur in any derivative below the top.
   What replaces the norm on a ring of positive transcendence degree is a criterion for algebraic independence fed by auxiliary polynomials. That is stop-list 7 to 10.
   Control at base 2 (check C6): the same identity gives $\int_0^{16}x^2(16-x)^2\,2^x\,dx = 65536\,F(16) - F(0) \in \mathbb{Z}[1/\log 2]$. The method produces small values of integer polynomials at $1/\log 2$, the classical route to the transcendence of $\log 2$, and says nothing against $65536$. This agrees with A5.
4. **The next tower.** ${}^5\pi = \pi^N$ would be a positive integer power of $\pi$, hence a period, and for even $N$ it would satisfy ${}^5\pi\cdot2^{N-1}\lvert B_N\rvert/\Gamma(N+1) = \zeta(N)$. This is a true consequence of $H$. It contradicts nothing, because nothing independent is known about ${}^5\pi$. I pass it to L10.

---

## 7. Search for a mechanism outside the catalogue

Each attempt was tested against Facts 1 to 5 and the controls before any further work.

| Attempt | What it gives | Why it stops |
|---|---|---|
| Functional equation of $\zeta$ at $s = \sigma$ | An identity for $\pi^\sigma$ that uses exact $\pi$ and fails for any other base (A1 and A2 hold) | No integrality away from integer $s$; the first lemma would be the target restated (D4) |
| $\pi$ as a zero of $\sin$, with the other zeros $k\pi$ as conjugates | Rational traces $\sum G(k\pi)$; recovers the $\zeta(2m)$ companion, with $1/\pi$ in the role of the Pisot number | For the tower the order is reversed: $\pi$ is the first positive zero, and ${}^4(2\pi) > 10^{10^{82643}}$ while $X < 10^{10^{18}}$ (check C8). A decreasing $G$ gives companions for numbers $F(1/\pi)$, not for $X$. Also ${}^4z\cot z$ has a branch point at 0, with no rational residue |
| Other branches of the tower as conjugates | The values $X e^{2\pi ik\sigma}$ | They have the modulus of $X$; no trace converges; stop-list 5 is the rational-base case |
| Modular functions at nome $1/X$ | $j^*(X) = X + 744 + {}$ a positive term below 1 | D2 or D2′ |
| Theta inversion at nome $1/X$ | $\sum_n X^{-n^2} = \sqrt{\pi/\theta}\,\sum_n e^{-\pi^2n^2/\theta}$ | Holds for every real $X > 1$; no integer on either side |
| Hermite and Niven integrals under $H$ | Elements of $R_H$ | Section 6, item 3 |
| Pisot's converse theorem | Would force algebraicity from a near-integer sequence | $H$ supplies only $N^k$ |
| A mechanism uniform in the height | Would apply to $\pi^\pi$, ${}^3\pi$ and ${}^4e$ | Their distances to $\mathbb{Z}$ are $0.4622$, $0.2974$, $0.2212$ (C1 and the brief). No height-uniform mechanism has a remainder below $0.22$, so a near-integer statement would have to be special to height 4 and base $\pi$ |

---

## 8. Controls

Full output is in `fable_L2_notes.md`.

| Control | Result |
|---|---|
| Base 2 and base 3 (A5) | D8 holds and gives integers. $j^*(65536) = 66283.0092\ldots \notin \mathbb{Z}$; $j^*({}^4 3) \notin \mathbb{Z}$ by the bound in D2′. No demand is satisfied in a way that would "prove" non-integrality of ${}^4 2$ or ${}^4 3$ |
| Super-roots $t_2$, $t_3$, $t_{10}$ (A5) | ${}^4t_N = N$ recomputed. $j^*(N) \notin \mathbb{Z}$ for $N = 2, 3, 10$. ${}^3t_N = 1.877, 2.458, 4.182$: the exponent is not in $\tfrac12\mathbb{Z}$ although the tower is an integer, so the failure of the bare form of D4 at $\pi$ removes a mechanism and says nothing about the target |
| Every super-root | D1, D2, D2′, D3 and the general form of D4 are false at every $t_N$ (each implies non-integrality) |
| ${}^3\pi$ and $\pi^\pi$ (A6) | No tested companion: $j^*$ is not an integer there, and the exponents $\pi^\pi$ and $\pi$ are not in $\tfrac12\mathbb{Z}$ |
| The argument does not prove too much | For $e^{\pi\sqrt{163}}$, D2 holds ($\beta = \sqrt{163}$) and the script recovers $j = -640320^3$ and the remainder $-7.5\times10^{-13}$. For Pisot powers D1 holds by definition. The kill removes neither |
| Low-height falsification | No integer relation found for D2 (degree at most 4, coefficients to $10^{12}$) or among monomials of degree at most 2 in $\pi, \log\pi, \pi^\pi, \sigma$ (coefficients to $10^6$). This only excludes small relations |

---

## 9. Why no card, and what is not excluded

A card needs a first lemma that is false at a named decoy and testable within an hour. For a companion the separating step is always (I), that is, the demand.

- The bare form of D4 and D8 are false at $\pi$.
- D5: the ring $R_H$ is not finite over $\mathbb{Z}$, so the norm step of the classical proofs is not available; this needs no condition. A Hermite-type argument could also work with one non-constant integer element of $R_H$. That is excluded only if the conclusion of Lemma S4 holds, and finding such an element would be an algebraic relation among $\pi$, $\log\pi$, $\pi^\pi$, $\sigma$.
- D1, D2, D3 (elementary case) and the general form of D4 are false at every super-root, which is what a first lemma should be. But each contradicts SC, each implies the target by itself, and a test at $\pi$ needs more than $2.2\times10^{18}$ bits. A card built on one of them would ask for a statement that is harder than the target and that is expected to be false.
- D2′, the Bessel case of D3, and D6 are not excluded. Each is an exact identity: no computation can confirm it and no method is known to prove it. D2′ fails at ${}^3\pi$, $\pi^\pi$ and ${}^4e$. For D6 the only evidence is that no representation is known (stop-list 12).
- D7 and D9 are restatements or stop-list entries.

**Not excluded by this document.** (a) D2′ and its analogues for other modular functions and mirror maps: countably many exact equalities, each of which would give the target. (b) The Bessel case of D3. (c) D6. (d) A mechanism outside the catalogue. Facts 1 to 3 say what it must contain: an exact second description of $\exp(\sigma\log\pi)$, with integrality proved from an exact property of $\pi$ and from analysis. That is the crux in other words; the companion format does not reduce it.

**Weak points of this kill.** The catalogue is a list, and I cannot prove it complete. Proposition 2 depends on SC, and so does every "contradicts SC" in the catalogue. The parts that need no condition are: the bare form of D4, D8, the statement that $R_H$ is not finite over $\mathbb{Z}$, the forks (each demand implies the target by the named theorem), and Facts 1 to 4. The numerical checks exclude only relations of small height. The theorem statements in Section 11 were checked against secondary sources.

---

## 10. What would have to change

For generation B, the changes that would reopen the lens:

1. An arithmetic meaning for $\pi^s$ at a real non-integer $s$. The only known occurrence is the factor $\pi^{-s/2}\Gamma(s/2)$ of functional equations, which is arithmetic only at integers.
2. A theory of special points for $\exp$ at $\theta = \sigma\log\pi$. The known one needs $\theta/\pi$ algebraic.
3. A size inequality on a ring of transcendence degree 4. This is the route through criteria for algebraic independence (stop-list 7 to 10, lens L11), not a companion.
4. Pointers to other lenses: the values $\pi^{a+b\sigma} = \pi^aN^b \in \mathbb{Z}[\pi]$ (L3); ${}^5\pi = \pi^N$ as a period under $H$ (L10); the contrast between an equation and an inequation in Fact 1 (L1, L7).

---

## 11. Sources

Statements checked by web search on 2026-11-29; I did not open the original papers.

- K. Barré-Sirieix, G. Diaz, F. Gramain, G. Philibert, "Une preuve de la conjecture de Mahler-Manin", *Invent. Math.* 124 (1996): for $0 < |q| < 1$, $q$ and $J(q)$ are not both algebraic. Statement as given in [arXiv:1005.1216](https://arxiv.org/pdf/1005.1216) and in [Waldschmidt's notes](https://www.imj-prg.fr/~michel.waldschmidt/articles/pdf/CNTA5.pdf).
- Yu. V. Nesterenko, "Modular functions and transcendence questions", *Sb. Math.* 187 (1996) ([abstract](https://m.mathnet.ru/eng/sm158)): $\pi$ and $e^{\pi\sqrt{D}}$ are algebraically independent for every positive integer $D$, as stated in [arXiv:1310.7289](https://arxiv.org/pdf/1310.7289).
- Pisot's theorem and its square-summable form, as stated in [arXiv:1401.7588](https://arxiv.org/pdf/1401.7588) and the [Encyclopedia of Mathematics](https://encyclopediaofmath.org/wiki/Pisot_number).
- The irrationality of $\log\pi$ is open ([ProofWiki](https://www.proofwiki.org/wiki/Is_Log_of_Pi_Rational%3F)); this document does not assume it.
- Gelfond–Schneider, Lindemann, Schneider's theorem on $j$ at algebraic arguments, Pólya's theorem and the functional equation of $\zeta$ are quoted from memory in their standard forms.
