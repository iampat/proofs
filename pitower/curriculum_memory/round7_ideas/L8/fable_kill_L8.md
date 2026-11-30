# Lens L8, written kill: what the complex field has and the models lack

- **Round 7, Phase A, generation A.** Deliverable `R7.2`, bearing `crux`. Evidence class: `LLM-audited (unrefereed)`.
- **Author:** Claude Fable 5.2 (`xhigh`), one fresh session, session date 2026-11-29.
- **Outcome:** `KILL`, scoped as in §0.
- **Read:** `CLAUDE.md`, `pitower/purposes_round7.md`, `pitower/curriculum_memory/ROUND7_CRUX_BRIEF.md`. See §8 for what else was seen.

## 0. Verdict

Apart from certified evaluation to the units digit (stop-list 14), I find no unconditional theorem about $(\mathbb{C}, +, \cdot, \exp)$ that fails in the barrier models, fails at the super-roots, and reaches the crux ${}^3\pi\log\pi = \log N$.

This is a statement about known theorems, as far as I could check them on the session date. It is not a proof that no such theorem can exist.

Every row of the inventory (§3), except the last (evaluation), ends in one of three dispositions:

| Code | Meaning |
|---|---|
| **T** | The statement stays true at a super-root $t_N$: it does not see the difference between $\pi$ and $t_N$. |
| **G** | It needs finite order, a linear differential equation or a Mahler equation. The tower functions have infinite order (test A3). |
| **S** | It stops short of zero defect on the 5-tuple $(i\pi, \log\pi, \pi\log\pi, \pi^\pi\log\pi, {}^3\pi\log\pi)$. |

## 1. What the lens asks for

A theorem $\Theta$ that is (i) proved for the complex exponential field, (ii) false in the Lock 1 model with ${}^4\pi_K = N$ and in the Lock 2 model, (iii) false when $t_N$ takes the role of $\pi$, and (iv) a real step toward excluding ${}^3\pi\log\pi = \log N$.

Two remarks fix the shape of $\Theta$.

- **Super-roots are points of the true complex field.** Condition (iii) is not about another structure. $\Theta$ must use the kernel, $e^{i\pi} = -1$, at full precision.
- **$\Theta$ must forbid something.** The target says that one point is not in a countable set. A statement that asserts that solutions exist, or that bounds how many there are, is consistent with ${}^4\pi = N$.

## 2. Why the inventory comes out empty

### 2.1 Pointwise algebraic statements: only the target itself fails in Lock 1

**From the brief (kernel-checked there).** With $D_0$ the span of the 5-tuple: $\delta(D_0) = -1$, $\delta(W) \ge 0$ on every proper subspace $W \subsetneq D_0$, the model is the free closure of this configuration, it has defect at most 1, and Schanuel's statement holds on every tuple of length at most 4.

**My inference (not checked in Lean).**

1. $\delta(W) \ge 0$ on the span of the first four entries gives transcendence degree 4 for $(\pi_K, \log\pi_K, {}^2\pi_K, {}^3\pi_K)$. So the polynomials over $\mathbb{Q}$ that vanish at $(\pi_K, \log\pi_K, {}^2\pi_K, {}^3\pi_K, {}^4\pi_K)$ are exactly the multiples of $X_5 - N$.
2. For a finite-dimensional $V$, submodularity gives $\delta(V) \ge \delta(V / D_0) + \delta(V \cap D_0)$. The base is strong in its free closure, so $\delta(V / D_0) \ge 0$. Hence $\delta(V) < 0$ only when $V \supseteq D_0$.

**Consequence (my inference, for two classes of statements only).** Among polynomial relations between the five tower values, and among Schanuel-type inequalities on a span, a statement that is true in $\mathbb{C}$ and false in the Lock 1 model is either a restatement of ${}^4\pi \ne N$ or a Schanuel instance on a span containing the whole 5-tuple. I have not shown this for every quantifier-free statement about arbitrary named terms. The proved Schanuel-type theorems I know concern spans that cannot contain it: spans of algebraic numbers (Lindemann–Weierstrass), which do not contain $i\pi$; algebraic multiples of one logarithm of an algebraic number (row 20); and tuples of length at most three (rows 19 and 21), while the model satisfies Schanuel's statement on every tuple of length at most 4. No proved transcendence theorem has $\log\pi$ in its statement.

### 2.2 Existence and counting statements: an upgraded barrier (proposed)

**Checked today in the source.** Bays and Kirby (2018, §9.2, arXiv:1512.04262v3) state that one may take any finitely generated partial exponential field with standard kernel as base and build a quasiminimal exponential field $\mathbb{M}(F_{\mathrm{base}})$ of size continuum, in which failures of the Schanuel property lie inside a finite-dimensional $\mathbb{Q}$-space and the Schanuel property holds over that space. Their Theorem 8.2 lists the axioms of such a model: algebraically closed with surjective exponential; kernel equal to the kernel of the base; the predimension inequality relative to the base; strong closedness (the relative form of strong exponential-algebraic closedness); the countable closure property. Their Theorem 1.7 gives uniqueness in each uncountable cardinality and quasiminimality, for any base that is finitely generated or finitely generated over a countable full field.

**My application (`LLM-audited (unrefereed)`).** Take as base the partial exponential field generated by the tower configuration of the brief with ${}^4\pi = N$. The resulting model has:

- algebraically closed field, surjective exponential, cyclic kernel generated by $2i\pi_K$;
- strong exponential-algebraic closedness and the countable closure property;
- quasiminimality, and cardinality continuum;
- $\delta(V) \ge 0$ for every $V \not\supseteq D_0$, by item 2 of §2.1 with the base strong in the model;
- ${}^4\pi_K = N$.

As a field it is isomorphic to $\mathbb{C}$, and the isomorphism can send $\pi_K$ to $\pi$. So there is a surjective homomorphism $E : (\mathbb{C}, +) \to (\mathbb{C}^\times, \cdot)$ with kernel $2\pi i\mathbb{Z}$, satisfying every axiom above, whose fourth tower of $\pi$ is $N$.

**Not checked:** that the tower base, with chosen division sequences for $\pi_K$, ${}^2\pi_K$, ${}^3\pi_K$ and $N$, meets the paper's definition of a base of type (EXP) in every detail.

**Consequences.**

- Every axiom on Zilber's list other than the Schanuel property is consistent with ${}^4\pi = N$.
- The known results on solvability of exponential equations in $\mathbb{C}$ (rows 4 to 6), and any future proof of exponential-algebraic closedness or quasiminimality of the complex exponential field, hold in a barrier model. Under `CLAUDE.md` §6.3 they are decoys for this target.
- Bays and Kirby draw the general conclusion themselves: "soft methods which ignore transcendental number theory and analytic considerations cannot hope to work" (§9.2).

**Proposal to the coordinator.** Record this as a candidate `barrier` row (Lock 1 in quasiminimal form), evidence class `LLM-audited (unrefereed)`. I do not call it a barrier here. If the upgrade fails on inspection, rows 4 to 6 still end in **S**, because an existence or counting statement cannot exclude a relation.

### 2.3 Analytic statements: Lock 2 and the super-roots

**From the brief.** The ordered models satisfy the algebra, the order, convexity, conjugation and the cyclic kernel, and lack control at the scale of the derivative. Adding that control forces the standard part of $\pi_R$ to be $\pi$, and the question returns to $\mathbb{R}$, where the decoys are the super-roots.

**Illustration (not a barrier model; the brief says so).** The continuous homomorphisms $\mathbb{C} \to \mathbb{C}^\times$ that agree with $e^x$ on $\mathbb{R}$ and have a cyclic kernel on the imaginary axis are exactly $E_b(x + iy) = e^{x + iby}$ with $b$ real and non-zero. $E_b$ has kernel $2i(\pi/b)\mathbb{Z}$. With $b = \pi/t_N$ its fourth tower of the kernel constant is $N$: this is the super-root seen as a structure.

- Its real part is the real exponential field itself.
- For every exponent $g$, $|E_b(g)| = |e^{g}|$, and the phases differ by $(b-1)\operatorname{Im} g$. For the super-root nearest $\pi$, $|b - 1| < 10^{-6.66 \times 10^{17}}$ (check C3).
- It is not holomorphic: $\oint_{|z|=1} E_b\,dz = -i\pi(b-1) + O((b-1)^2)$ (check C2).

**Consequences.**

- A theorem whose conclusion is stable under a small change of $b$ holds at the super-roots. This covers inequalities, finiteness bounds that depend only on the format of the equations, point counts and measure statements. Disposition **T**.
- A theorem that is sensitive to $b$ at relative scale $10^{-6.66 \times 10^{17}}$ must use an identity that holds only at $b = 1$: holomorphy used exactly, or an exact formula for $\pi$. Row 31 lists those. They pass conditions (ii) and (iii). None carries an arithmetic statement about $\log\pi$. Disposition **S**.

### 2.4 Functional theorems: silent on the numbers that matter

Ax's theorem works through derivations compatible with $\exp$. Kirby (2010, Theorem 1.1, checked today) shows that exponential-algebraic closure equals the closure defined by such derivations, in any exponential field. $\pi$ (a non-singular zero of $e^{ix} + 1$), $\log\pi$, every tower of $\pi$ and every $t_N$ lie in the closure of the empty set. Kirby's Theorem 1.2 gives the Schanuel inequality over that closure and nothing inside it. His Theorem 1.4 says there are at most countably many essential counterexamples to Schanuel's conjecture; a tower with ${}^4\pi = N$ would be one of them.

## 3. Inventory

**Columns.** *Lock 1*: the countable model of the brief with ${}^4\pi_K = N$. *Lock 2*: the ordered model of the brief (its end-to-end construction is `LLM-audited` there). *At $t_N$*: the same statement with $t_N$ in the role of $\pi$, in the true complex field.

**Values.** `true`, `false`, `unknown`, `n.e.` (not expressible in that structure), `same` (the statement does not mention the base point, so it cannot tell $\pi$ from $t_N$). A dagger marks my inference; no dagger means the brief states it.

**Source tags.** [V] statement checked today against the source text or abstract. [V*] topic and attribution confirmed today from search summaries; exact statement not read. [B] taken from the brief. [M] from memory, not checked today.

| # | Theorem or family | Lock 1 | Lock 2 | At $t_N$ | Disp. | Reason |
|---|---|---|---|---|---|---|
| | **Functional transcendence** | | | | | |
| 1 | Ax–Schanuel (Ax 1971) [M]; Schanuel inequality over the exponential-algebraic closure (Kirby 2010, Thm 1.2) [V] | true† | true† | same | T | Holds in every exponential field. Silent inside the closure of $\emptyset$, where $\pi$ and $t_N$ both lie (§2.4). |
| 2 | At most countably many essential counterexamples (Kirby 2010, Thm 1.4) [V] | true† | true† | same | S | Bounds the number of counterexamples; excludes none by name. |
| 3 | Schanuel property for exponentially transcendental powers (Bays–Kirby–Wilkie 2010) [V*] | true† | true† | same | S | Needs an exponentially transcendental exponent. $\pi$ is exponentially algebraic. |
| | **Complex topology and value distribution** | | | | | |
| 4 | Solvability of exponential equations: Picard and Hadamard arguments (Marker 2006 [M], Mantova 2016 [M]); Brownawell–Masser 2017, Aslanyan–Kirby–Mantova 2023, Gallinaro 2023, Mantova–Masser 2024 [V*] | unknown; true in the upgraded model† | unknown | same | S | Existence statements. They cannot exclude a relation (§2.2). |
| 5 | Nevanlinna's second main theorem and defect relation [M] | n.e. | n.e. | same | T | Describes how often ${}^4 z = N$ is solved, not whether a named point solves it. |
| 6 | Countable closure property (Zilber 2005) [V, via Bays–Kirby §1.1] | true (countable model) | unknown | same | S | Bounds cardinality. Holds in the upgraded model by construction†. |
| 7 | Covering map $\exp : \mathbb{C} \to \mathbb{C}^\times$; argument principle with the constant $2\pi i$ [M] | n.e. | n.e. | false for every base other than $\pi$ | S | Exact in $\pi$. The integers it produces are zero counts of functions, not values of towers. |
| | **Cauchy-type estimates** | | | | | |
| 8 | Cauchy's formula, Schwarz lemma, Jensen's formula as used with auxiliary functions [B] | n.e. | n.e. | same | G | Stop-list 7 to 10: the Schwarz gain is $o(T\log T)$ against a cost of $T\log T$. |
| 9 | Phragmén–Lindelöf, Carlson's theorem, Pólya's theorem [B for Pólya; M] | n.e. | n.e. | same | G | Finite exponential type is a hypothesis. Carlson's constant is $\pi$ exactly, and the theorem is still about finite type. |
| 10 | Exponential polynomials: Ritt's quotient theorem, zero counts (Pólya, Tijdeman), Skolem–Mahler–Lech, proved cases of Shapiro's conjecture [M] | unknown | unknown | same | G | Order one. The tower functions are not exponential polynomials. These results concern infinitely many common zeros, not one. |
| | **Monodromy and Riemann surfaces** | | | | | |
| 11 | Monodromy of $\log$ and of the branches of ${}^k z$ [M] | true† | true† | true | T | Each identity is an identity of exponential terms with another choice of logarithm. It holds in every field with surjective exponential and cyclic kernel, and at every point. |
| 12 | Riemann surface and uniformization of the tower functions [M] | n.e. | n.e. | same | T | Global statements about functions. No statement about one value. |
| | **o-minimality** | | | | | |
| 13 | Model completeness [M] and o-minimality [V, via Bays–Kirby §1.1] of the real exponential field (Wilkie 1996); restricted analytic functions with $\exp$ (van den Dries–Macintyre–Marker) [M]; Khovanskii's bounds [M] | n.e. | unknown | true | T | Bounds depend on the format only. $t_N$ is definable in the real exponential field. |
| 14 | No restriction of sine is definable in the real exponential field (Bianconi 1997) [V] | n.e. | unknown | same | T | A theorem about functions. The statement for the constant $\pi$ is open (§4.1). |
| 15 | Point counting (Pila–Wilkie 2006 [B]; Binyamini–Novikov 2017 [M]) | n.e. | unknown | true | T | Stop-list 11: a count cannot exclude one point. |
| 16 | Definable Chow theorem (Peterzil–Starchenko) [M] | n.e. | n.e. | same | T | Global: a definable closed analytic set is algebraic. |
| | **Transcendence theorems** | | | | | |
| 17 | Hermite–Lindemann, Lindemann–Weierstrass [B] | true | true | same; transcendence of $t_N$ unknown | S | Zero defect on tuples of algebraic numbers only. |
| 18 | Gelfond–Schneider, Baker [B] | true | true | same | S | Logarithms of algebraic numbers. $\log\pi$ is not one (stop-list 13). |
| 19 | One of $e^e$, $e^{e^2}$ is transcendental; $e^{\pi^2}$ is transcendental or $e$, $\pi$ are algebraically independent (Brownawell; Waldschmidt) [V*] | true† | true† | same | S | Both are defect-at-most-1 statements on a 3-tuple†, at height two. The barrier models have defect at most 1 everywhere, and Schanuel's statement on tuples of length at most 4. |
| 20 | Large transcendence degree for $\alpha^{\beta}, \alpha^{\beta^2}, \dots$ with $\alpha$, $\beta$ algebraic (Gelfond, Philippon, Diaz) [M] | true† | unknown | same | S | They prove about half of what Schanuel predicts, on algebraic multiples of one logarithm of an algebraic number. Such a span does not contain the 5-tuple (§2.1)†. |
| 21 | $\pi$, $e^\pi$, $\Gamma(1/4)$ algebraically independent (Nesterenko 1996) [B, V*] | true† for $(\pi, e^\pi)$; $\Gamma$ n.e. | true† for $(\pi, e^\pi)$ | unknown | S | Zero defect on the 2-tuple $(i\pi, \pi)$. No $\log\pi$ (stop-list 12). |
| 22 | Periods: analytic subgroup theorem (Wüstholz) [M]; linear relations of 1-periods (Huber–Wüstholz) [V*] | n.e. beyond Baker | n.e. beyond Baker | same | S | Linear relations among integrals on curves with algebraic data. $\log\pi$ is not known to be such a period. Commutative algebraic groups: stop-list 4. |
| 23 | Roy's criterion (2001) [B] | n.e. | n.e. | same | S | Equivalent to Schanuel's conjecture (obstruction log entry 15, per the brief). |
| | **E-functions, G-functions, Mahler functions** | | | | | |
| 24 | Siegel–Shidlovskii, André, Beukers [M] | true for $\exp$ (it is row 17); otherwise n.e. | same as Lock 1 | same | G | Needs a linear differential equation and an algebraic point (stop-list 6). |
| 25 | G-function theorems (Chudnovsky, André) [M] | n.e. | n.e. | same | G | Linear differential equation, finite radius, algebraic point. |
| 26 | Mahler's method [M] | n.e. | n.e. | same | G | Needs a functional equation in $z \mapsto z^d$ (stop-list 6). |
| | **Diophantine properties of $\pi$** | | | | | |
| 27 | Irrationality measure of $\pi$ at most $7.1032\ldots$ (Zeilberger–Zudilin 2020) [V]; transcendence measures (Mahler, Feldman, Waldschmidt) [M] | n.e. | unknown | unknown | S | A contradiction would need $t_N$ to be approximated better than the bound allows. Nothing is proved about approximations to $t_N$. |
| | **Structure theory** | | | | | |
| 28 | $\mathbb{Z}$ is definable [V, via Bays–Kirby §1.1]; the theory is undecidable [M] | true† | true† | same | T | The defining formula works for any cyclic kernel. |
| | **Measure and dimension** | | | | | |
| 29 | The set of real $x$ with ${}^4 x \in \mathbb{Z}$ is countable; the set of $n$-tuples that are counterexamples to Schanuel has measure zero (from row 2†) | n.e. | n.e. | true | T | A null or countable exceptional set may contain any named point. Every $t_N$ is in the first set by definition. |
| 30 | Hausdorff dimension and Baire category versions of row 29 | n.e. | n.e. | true | T | Same reason. No genericity property of $\pi$ (normality, behaviour of its continued fraction) is proved. |
| | **Exact identities for $\pi$** | | | | | |
| 31 | Leibniz and Wallis formulas; product for sine; $\zeta(2k) \in \pi^{2k}\mathbb{Q}$; Poisson summation and the theta transformation; functional equation of $\zeta$ with the factor $\pi^{-s/2}$; Stirling's constant; $\zeta'(0) = -\tfrac12\log 2\pi$ [M] | n.e. | series formulas: false when $t_N \ne \pi$† (the standard part of $\pi_R$ is $t_N$); Poisson summation and the functional equation: n.e. | false for every base other than $\pi$ (check C1) | S | Exact, and outside both locks. None gives an arithmetic statement about $\log\pi$ or about $\pi^s$ at a non-rational $s$ (§4.2). |
| | **Evaluation** | | | | | |
| 32 | Certified evaluation of ${}^4\pi$ to the units digit [B] | n.e. | false | false | none | The one row that passes all three tests and reaches the crux. Stop-list 14: about $2.2 \times 10^{18}$ bits. |

**Reading the table.** A first lemma for this lens would be a row with `false` or `n.e.` in the first two test columns, `false` at $t_N$, and a route to the tower. Rows 7 and 31 have the pattern and no route. Row 32 has both and is on the stop-list.

**Not theorems, so not rows.** Quasiminimality of the complex exponential field, its isomorphism with Zilber's field, and exponential-algebraic closedness are open; if proved, they hold in the upgraded model (§2.2)†. The decidability results of Macintyre–Wilkie and Richardson are conditional on Schanuel's conjecture [B] and belong to lens L7.

**Calibration of the classification.** It places the known digit-free result on $\pi$ (Lindemann) in row 17, true in both locks, as the stop-list says. It places the known non-integrality of ${}^3\pi$ (by digits) in row 32. For bases 2 and 3 no row concludes anything: no row uses a property of those bases.

## 4. Near-cards, recorded as dead

### 4.1 Real definability of $\pi$

- **Claim.** Each $t_N$ is definable without parameters in the real exponential field. So the target follows from: $\pi$ is not definable there.
- **Why it looked alive.** The analogue for functions is a theorem (row 14), proved from Ax's theorem and Wilkie's model completeness.
- **Why it is dead.** If $P(\pi, e) = 0$ for a non-zero polynomial $P$, then $\pi$ is definable. So non-definability of $\pi$ implies that $\pi$ and $e$ are algebraically independent, which is open (Bays–Kirby §1.1 [V]). The first lemma would be that open problem or something harder. The one-point version, $\pi \ne t_N$, is the target. Disposition **S**.

### 4.2 The factor $\pi^{-s/2}$ in the functional equation of $\zeta$

- **Claim.** For every complex $s$ away from poles, $\pi^{s - 1/2} = \dfrac{\Gamma(s/2)\,\zeta(s)}{\Gamma((1-s)/2)\,\zeta(1-s)}$. This is an exact property of the function $s \mapsto \pi^s$ that no other base has (check C1). At $s = {}^3\pi$ it expresses ${}^4\pi$.
- **Why it is dead.** The right side has an arithmetic description only at integers, where it gives Euler's values of $\zeta(2k)$ and leads back to Lindemann. At $s = \pi$ or $s = {}^3\pi$ it trades $\pi^s$ for $\zeta(1-s)$, about which nothing arithmetic is known. The identity is the reflection formula and Poisson summation in another form. Disposition **S**.

### 4.3 The upgraded barrier

§2.2 is a barrier statement, not a mechanism. It is offered to the coordinator as a candidate row.

## 5. What would have to change

1. **In the language of exponential fields,** a separating theorem must be false in the model of §2.2. By §2.1 that leaves only zero-defect statements on spans containing the whole 5-tuple. This is the crux, with no new handle.
2. **Sub-targets on fewer points are decoys.** Irrationality of $\log\pi$ is open and looks like a natural first step. It follows from the Schanuel instance on the two points $(1, i\pi)$, which holds in the Lock 1 model. Under `CLAUDE.md` §6.3 it cannot be funded as a step.
3. **On the analytic side,** a separating theorem must combine an identity that is exact in $\pi$ (row 7 or 31) with an integrality statement about a quantity containing $\log\pi$. I know of no identity in which $\log\pi$ or a tower of $\pi$ appears next to an integer-valued quantity.
4. **For generation B.** The only resurrection I can name is item 3: look for an integer-valued analytic quantity (a zero count, an index, a dimension) whose formula contains $\pi^s$ at a non-rational $s$. I found none.

## 6. Checks run

All checks ran in one script outside the repository, with the project's Python and `mpmath`, in under one second.

| Check | What was computed | Result |
|---|---|---|
| C1 | Both sides of the identity of §4.2 at $s = \pi$, 60 digits; then the left side with base $\pi(1 + 10^{-k})$, $k = 10, 20, 40$ | Equal at base $\pi$ (relative defect 0 at working precision). Defect $2.6416 \times 10^{-k}$, equal to $(s - \tfrac12)\,10^{-k}$: the identity fails for another base in proportion to the distance. |
| C2 | $\oint_{\lvert z\rvert=1} E_b\,dz$ for $b - 1 = 0,\ 10^{-3},\ 10^{-6},\ 10^{-12}$ | $9 \times 10^{-31}$ at $b = 1$; then $3.14081 \times 10^{-3}$, $3.14159 \times 10^{-6}$, $3.14159 \times 10^{-12}$, that is $\pi\lvert b-1\rvert$. |
| C3 | Size of $\lvert b - 1\rvert$ for the super-root nearest $\pi$, from the brief's bound on $\lvert t_N - \pi\rvert$ | $\log_{10}\lvert b-1\rvert < -6.66 \times 10^{17}$. A phase difference of order 1 needs an exponent with imaginary part above $10^{6.66 \times 10^{17}}$, which is the size of $2\pi \cdot {}^4\pi$ in form F2. |
| C4 | $t_2$, $t_3$, $t_{10}$ by root finding, and $\lvert e^{it} + 1\rvert$ | $1.44660143\ldots$, $1.56362790\ldots$, $1.73431248\ldots$, matching the brief; $\lvert e^{it}+1\rvert = 1.499,\ 1.419,\ 1.294$. |

Not run: any Lean check; any test of the Lock 1 or Lock 2 models beyond what the brief states; any check of the construction of §2.2 beyond reading the cited statements.

## 7. Sources

Checked today in the text (arXiv HTML):

- M. Bays and J. Kirby, "Pseudo-exponential maps, variants, and quasiminimality", *Algebra & Number Theory* 12 (2018), 493–549, arXiv:1512.04262v3. Read: §1.1, Theorems 1.2, 1.4, 1.5, 1.7, Definition of essentially finitary (§3), Theorem 8.2, Theorem 9.1, §9.2.
- J. Kirby, "Exponential algebraicity in exponential fields", *Bull. London Math. Soc.* 42 (2010), 879–890, arXiv:0810.4285. Read: Theorems 1.1 to 1.4 and the definition of essential counterexample.

Checked today from abstracts or search summaries only:

- R. Bianconi, *J. Symbolic Logic* 62 (1997), 1173–1178 (abstract).
- D. Zeilberger and W. Zudilin, *Moscow J. Comb. Number Theory* 9 (2020), 407–419. A 2026 preprint (arXiv:2609.11276) claims $7.1018\ldots$; I did not check it.
- J. Kirby, "Finitely presented exponential fields", *Algebra & Number Theory* 7 (2013), 943–980.
- M. Bays, J. Kirby and A. Wilkie, *Bull. London Math. Soc.* 42 (2010), 917–922.
- M. Waldschmidt, "On the numbers $e^e$, $e^{e^2}$ and $e^{\pi^2}$" (abstract; attribution of the two results to Brownawell and Waldschmidt).
- A. Huber and G. Wüstholz, *Transcendence and Linear Relations of 1-Periods*, Cambridge Tracts 227.
- The papers on solvability of exponential equations named in row 4.

From memory, not checked today: every item tagged [M] in §3, and the statement that irrationality of $\log\pi$ is open.

## 8. Disclosure

- I read all of `pitower/purposes_round7.md`, Parts I and II, not only Part I and Section 12.
- The session's start-up context listed recent commit subjects on this branch. One of them says that a kill of Lens L8 has been recorded, and others name kills of L2, L3, L4 and L7. I opened none of those commits or files, and did not list any lens directory. The outcome of the other L8 run was therefore known to me as a single word before I began.
- I did not open any file cited by the brief (the Phase 0 notes, the decoy list, the Round 5 audit, the Lean modules).
- I started no subagent. Web access was limited to searches and to downloading three arXiv papers with `curl`: 1512.04262 and 0810.4285, which I read in the parts listed in §7, and 0912.4019, which I downloaded and did not read.
- No gate, test suite or Lean build was run for this memo.
