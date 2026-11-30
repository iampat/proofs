# Lens L7 (zero recognition): written kill

- **Deliverable:** `R7.2`, lens L7, bearing `crux`. **Outcome:** `KILL`.
- **Author:** Claude Fable 5.2 (`xhigh`), blind Phase A session. **Date:** 2026-11-30.
- **Read:** `CLAUDE.md` §0 and §6.10, `pitower/purposes_round7.md` Part I and §12, `ROUND7_CRUX_BRIEF.md`, and the web sources in §10. Nothing else in the repository, and no other lens directory.
- **Checks:** `fable_checks_L7.py` in this directory (mpmath only; output in §9).

## 0. Verdict and scope

**What is claimed.**

1. In the literature surveyed here (§10), a zero test says "not zero" in only two ways: by digits, or by a structure theorem. For ${}^4\pi - N$ the first needs the precision of stop-list entry 14, and the second needs Schanuel's statement on the whole five-point tower space, which is the crux.
2. Every mechanism named in the lens fails for a stated reason: at a named decoy or barrier model, or because its class does not contain the constant or has no test at all (§3).
3. The classes of constants that have an unconditional zero test end before the first step of the tower: $\log\pi$ is already outside all of them (§4).
4. The same classification, run on solved neighbours, finds the certificate that actually exists for each of them (§5). It does not kill what is known.

**What is not claimed.**

- Not that the target is unprovable, and not that no future theorem can supply a zero test. The kill is relative: no existing zero-recognition theory supplies a test for this constant, and a new class-level theorem that did so would have to contain the crux.
- No bound on memory or on proof length. Entry 14 bounds the precision of $\pi$ for methods that work from an enclosure of $\pi$, and this kill uses it only in that sense. Proof length belongs to L1.
- One slot is handed off, not closed (§8): a separation bound used on a *different* constant that the hypothesis ${}^4\pi = N$ would force to be small.

## 1. The object

The lens asks for an unconditional zero test for a class $\mathcal{C}$ of exponential-logarithmic constants with ${}^4\pi - N \in \mathcal{C}$, or equivalently $\exp(2\pi i\,{}^4\pi) - 1 \in \mathcal{C}$ (form F2, which avoids naming $N$).

A proved test on this one input is a proof of the target; that is true of every lens and kills nothing. The question with content is whether a class-level theorem exists that is easier to prove than the single instance. The rest of this note shows that every known class-level theorem either does not contain the instance, or says nothing at it, or holds unchanged at a decoy.

Notation: $D_0 = \operatorname{span}_{\mathbb{Q}}(i\pi, \log\pi, \pi\log\pi, \pi^\pi\log\pi, {}^3\pi\log\pi)$; $(K, E)$ is the Lock-1 barrier model of entry 1 with ${}^4\pi_K = N$; $t_N$ is the real super-root, ${}^4 t_N = N$.

## 2. How a zero test says "not zero"

In the published tests for elementary constants the verdict "not zero" is justified in one of two ways.

- **Certificate N (numeric).** An enclosure of the value that excludes $0$.
- **Certificate S (structural).** A theorem that the generators of a tower of extensions are algebraically independent once the exponents are $\mathbb{Q}$-linearly independent, so that a non-zero polynomial in them is non-zero. This is an instance of Schanuel's statement.

Richardson's procedure (1997), and the Richardson–Fitch semi-algorithm before it, run both: they "iteratively attempt to either prove inequality or find an algebraic relation that implies equality" (Johansson's description). The procedure is correct whenever it stops; Schanuel's conjecture is used to show that it always stops, and it can fail to stop only on an input that contains a counterexample. The conditional part therefore concerns inputs that *are* zero. On an input that is not zero, and whose sub-expressions are well defined, the inequality branch succeeds once the precision is high enough: certificate N. (This last sentence is an inference from the two descriptions cited in §10; the 1997 paper itself was not opened.)

**Lemma 1 (a separation bound never shortens a "not zero" verdict).** Suppose a theorem gives, for an expression $E$, a number $\eta(E)$ with $V(E) \ne 0 \Rightarrow |V(E)| > 1/\eta$. The test built on it computes an enclosure $I$ of $V(E)$ of radius below $1/(2\eta)$ and answers "zero" if $0 \in I$, "not zero" otherwise. A "not zero" answer is issued only together with an enclosure that excludes $0$, and that enclosure is already a complete proof without the theorem. So the theorem contributes only to "zero" answers and to an upper bound on running time. $\square$

This covers the weak Schanuel conjecture of Macintyre–Wilkie (which is exactly such a statement, for non-singular zeros of integer exponential systems), the witness conjectures of van der Hoeven, Richardson's uniformity conjecture, and every proved measure (Baker-type bounds, transcendence measures for $\pi$). None can lower the precision at which ${}^4\pi - N$ is first seen to be non-zero. Two side remarks, on which nothing depends: the expression ${}^4\pi - N$ has to name $N$, whose binary length is $p^* = 2{,}213{,}275{,}961{,}092{,}431{,}623$ (check C1; how the witness papers count an integer leaf was not verified); and the short form F2 violates the bounded-argument condition under which the witness conjectures are stated.

**Lemma 2 (certificate N).** An evaluation that works from an enclosure $J \ni \pi$ and is inclusion-monotone cannot exclude the integer $N$ from its enclosure of ${}^4\pi$ while $t_N \in J$. By entry 14, an enclosure of $\pi$ coarser than $p^* + 67.08$ bits contains such a super-root. Scaled check at height 3 (C2): the two neighbouring height-3 super-roots lie at $2^{-68.6}$ and $2^{-67.4}$ from $\pi$; the enclosure of $\pi$ first excludes both at 70 bits; interval evaluation first certifies ${}^3\pi \notin \mathbb{Z}$ at 72 bits; at every precision where a super-root was still inside the enclosure, no certificate was produced. $\square$

**Lemma 3 (certificate S).** A structural certificate is a derivation of $V(E) \ne 0$ from a set $\Theta$ of theorems about $(\mathbb{C}, \exp)$, each expressible in the language of exponential fields, by field and exponential algebra. If every member of $\Theta$ holds in $(K, E)$, the derivation is sound in $K$, where ${}^4\pi_K = N$; so it does not exist. The brief records that $K$ has Schanuel defect at most 1, satisfies Schanuel's statement for every tuple of length at most 4, and satisfies Lindemann–Weierstrass, Baker, algebraic independence of logarithms, the strong four, five and six exponentials statements and structural rank; its one recorded failure is $\delta(D_0) = -1$, with $\delta(W) \ge 0$ on every proper subspace of $D_0$. So $\Theta$ must contain a statement that fails in $K$. The only failure the brief records is on $D_0$, so the natural such statement is the rank-5 instance, which is the crux. $\square$

Placement of each theorem a zero test could draw on, using only what the brief records about $(K, E)$:

| Theorem | Schanuel form | In $(K, E)$ |
|---|---|---|
| Lindemann; Lindemann–Weierstrass | full rank on algebraic exponents | holds (named in entry 1) |
| Gelfond–Schneider; Baker | linear forms in logarithms of algebraic numbers | holds (Baker named in entry 1) |
| Six exponentials | rank count on a $2 \times 3$ product grid | holds (named in entry 1) |
| Nesterenko, $\pi$ and $e^\pi$ | rank 2 at $(i\pi, \pi)$ | holds: a tuple of length at most 4 |
| Kirby, Theorem 1.2; Bays–Kirby–Wilkie, Theorem 1.2 | Schanuel over $\operatorname{ecl}$; generic powers | hold: stated for every exponential field |
| Nesterenko with $\Gamma(1/4)$; Siegel–Shidlovskii and Beukers beyond $\exp$; modular and Mahler values | not expressible in the language of exponential fields | **not placed.** $K$ gives no verdict. None has a hypothesis the tower meets: each needs an algebraic evaluation point, a linear differential equation, or a modular or Mahler functional equation (A3, entry 6). |
| Results of small transcendence degree (Brownawell, Waldschmidt and others) | consequences of Schanuel on product tuples $x_i y_j$ | **not placed**, and exact statements are from recall. Their conclusions have the form "at least one of these numbers is transcendental" and do not single out one tower constant. |

**Consequence.** For ${}^4\pi - N$: N costs the precision of entry 14; S is the crux, as far as the theorems placed above go; a separation theorem, proved or conjectural, changes neither.

## 3. Mechanism table

One row per name in the lens assignment. "Fails at" names the decoy or model.

| Mechanism | What is unconditional | What it certifies | Why it does not reach ${}^4\pi - N$; fails at |
|---|---|---|---|
| Richardson 1968; Caviness 1970 | Undecidability of zero-equivalence for a class of real functions with $\sin$ and absolute value. Canonical forms for a subclass of exponential expressions only "with the aid of a number-theoretic conjecture". | Identities of functions; constants only conditionally. | Certificate S, conditional. Lemma 3: fails in $(K, E)$. |
| Richardson–Fitch 1994; Richardson 1997 | Correctness whenever the procedure stops. On a non-zero input with well-defined sub-expressions the inequality branch succeeds at high enough precision (inference, see §2). | "Not zero" by N; "zero" by an algebraic relation found among the exponents. | Lemma 2 for N. Schanuel is used only for termination on inputs that are zero. If ${}^4\pi = N$ held, the input would contain a counterexample to Schanuel and the procedure would not stop. Fails at $t_N$ below the precision of entry 14. |
| Macintyre–Wilkie 1996 | Equivalence of decidability of $\operatorname{Th}(\mathbb{R}_{\exp})$ with the weak Schanuel conjecture; decidability from real Schanuel. | A separation bound $1/\eta$ for $g(\alpha)$ at non-singular zeros $\alpha$ of integer exponential systems, if the conjecture holds. | With $\pi$ supplied, the target has this shape ($\alpha$ the tower point, $g = e^{x_5} - N$). But $\pi$ enters only through $e^{i\pi} = -1$, which is outside the real exponential language, so the target is an instance of the complex analogue, not of the Macintyre–Wilkie statement itself. Either way the bound is conjectural, and by Lemma 1 it would not shorten a "not zero" verdict. |
| Shackell; van der Hoeven (functions, series) | Zero-equivalence of exp-log functions and of differentially algebraic series, relative to an oracle for constants. | Identities of functions. | These reduce the function problem *to* the constant problem. ${}^4x - N$ is not the zero function; at the point $x = t_N$ it vanishes. A test of the function cannot tell $\pi$ from $t_N$. |
| van der Hoeven witness conjectures; Richardson uniformity conjecture | Nothing. The linear form of the witness conjecture and the uniformity conjecture have published counterexamples. | Lower bounds $\lvert V(E) \rvert \ge e^{-\varpi(\text{size})}$ for non-zero constants with bounded arguments of $\exp$. | Lemma 1. Also the size is at least the length of $N$. |
| Khovanskii; Gabrielov–Vorobjov | Upper bounds on the number of non-degenerate real zeros and on multiplicities, in terms of the format of a Pfaffian or Noetherian system. | Finiteness, counts, simplicity of zeros. | A bound that depends only on format is unchanged when $\sin x$ is replaced by $\sin(x - c)$, $c = t_N - \pi$, which has the same chain and the same format. The translated system $\{\sin(x - c) = 0,\ {}^4x = N\}$ has the common zero $t_N$. So no format-only theorem excludes a common zero of $\{\sin x = 0,\ {}^4x = N\}$. A Łojasiewicz inequality for ${}^4x - N$ bounds $\lvert {}^4\pi - N \rvert$ below by a power of $\lvert \pi - t_N \rvert$, the unknown itself. Fails at $t_N$. |
| Kontsevich–Zagier periods | Nothing for equality in general: an equality algorithm is their Problem 1, and it follows only from their conjecture. Linear relations among 1-periods are understood (Baker for $\mathbb{G}_m$; Huber–Wüstholz in general). | Linear relations among logarithms of algebraic numbers and abelian periods. | ${}^4\pi$ is not known to be a period, and periods are not closed under $\exp$. $\log\pi$ is already outside Baker's space. The $\mathbb{G}_m$ case is stop-list entries 4 and 13. |
| Chow's EL numbers | The definition. Chow's own results on which numbers are EL are conditional on Schanuel. | Nothing about zeros; Chow refers the zero problem to Richardson. | ${}^4\pi \in \mathbb{EL}$ ($\pi = -i\log(-1)$), so the class contains the constant and has no test. |
| Schanuel-free uniform theorems: Ax 1971, Kirby 2010, Bays–Kirby–Wilkie 2010, Jones–Servi 2011, Kirby–Zilber 2006 | Kirby, Theorem 1.2: in **any** exponential field $F$ and for $C$ closed under exponential algebraic closure, $\delta(\bar x / C) \ge \dim^F(\bar x / C)$. Bays–Kirby–Wilkie, Theorem 1.2: in **any** exponential field, a Schanuel property for powers $\lambda$ that are exponentially transcendental. Jones–Servi: decidability for a generic power, relative to an oracle. Kirby–Zilber: real Schanuel is equivalent to its uniform version, so uniformity adds nothing unconditional. | Schanuel's inequality over the base $\operatorname{ecl}(\emptyset)$; statements about generic numbers. | Both theorems hold in every exponential field, hence in $(K, E)$: they cannot exclude ${}^4\pi_K = N$. In $\mathbb{C}$ they are empty on $\operatorname{ecl}(\emptyset)$, which contains $i\pi$ (non-singular zero of $e^X + 1$) and every $t_N$ (check C5). Kirby's proof of his Theorem 1.4 shows that every essential counterexample to Schanuel lies inside $\operatorname{ecl}(\emptyset)$: the unconditional theory confines the difficulty to the countable field where the tower lives. Bays–Kirby–Wilkie: "one does not know any explicit $\lambda$ for which this is true." Fails in $(K, E)$ and says nothing at $\pi$ or $t_N$. |

## 4. The classes that have an unconditional test, and where the tower leaves them

| Class | Theorem behind the test | Kind |
|---|---|---|
| $\overline{\mathbb{Q}}$ | minimal polynomials, root separation | ring; N and S both available |
| $\overline{\mathbb{Q}}[e^{\alpha} : \alpha \in \overline{\mathbb{Q}}]$; more generally values of E-functions at algebraic points | Lindemann–Weierstrass (S by bookkeeping of exponents); Siegel–Shidlovskii, Beukers, and the Adamczewski–Rivoal algorithm, which decides whether such a value is algebraic | ring |
| $\overline{\mathbb{Q}}$-linear forms in $1$ and logarithms of algebraic numbers; products $\alpha_1^{\beta_1}\cdots\alpha_n^{\beta_n}$ | Gelfond–Schneider, Baker | vector space, not a ring |
| $\overline{\mathbb{Q}}[\pi]$; $\overline{\mathbb{Q}}[\pi, e^{\pi}, \Gamma(1/4)]$ | Lindemann; Nesterenko (brief, source 3) | isolated rings of known transcendence degree |

Shape of the boundary: a test exists where $\exp$ is applied once to an algebraic number or to an element of Baker's space, or $\log$ once to an algebraic number, and the result is then used linearly (or inside one of the isolated rings). One step further the questions are open: irrationality of $\pi + e$, of $e^e$ and of $\log\pi$ (§10). The table is not exhaustive: values of Mahler functions and elliptic periods also have unconditional results; they appear in the placement table of §2 and do not contain the tower either.

Where the tower sits:

| Constant | Natural Schanuel instance | Status |
|---|---|---|
| $\pi \notin \overline{\mathbb{Q}}$ | rank 1: $(i\pi)$ | proved (Lindemann) |
| $\log\pi \notin \mathbb{Q}$ | rank 2: $(i\pi, \log\pi)$ | open (it is $\pi^b \ne e^a$) |
| $\pi^\pi \notin \mathbb{Q}$ | rank 3 | open |
| ${}^3\pi \notin \mathbb{Z}$ | none needed | proved by certificate N (C3) |
| ${}^3\pi \notin \mathbb{Q}$ | rank 4 | open |
| ${}^4\pi \notin \mathbb{Z}$ | rank 5, on $D_0$ | the target |

Two consequences for a class-level theorem.

- Any class that contains ${}^4\pi - N$ and is closed under sub-expressions and rational affine combinations also contains $\log\pi - a/b$ and $\pi^\pi - a/b$. Its zero test would settle those open problems first. The class version is harder than the instance, not easier.
- A test built by induction on height has its base case at rank 2, which is open. And by Lemma 3 the induction would still stop one step short even if ranks 2 to 4 were granted, because all of them hold in $(K, E)$.

## 5. The same classification on solved neighbours

A kill that also killed these would be wrong. Precisions are from check C3.

| Neighbour | Truth | Certificate N | Certificate S |
|---|---|---|---|
| ${}^3 2$, ${}^4 2$, ${}^3 3$ | integers | none, at any precision tried (as it must be) | exponents are $\mathbb{Q}$-dependent (C4), the tower collapses to integer arithmetic: "zero" |
| $e^\pi$ | not an integer | 9 bits | Gelfond–Schneider, $e^\pi = (-1)^{-i}$ |
| $2^{\sqrt 2}$ | not an integer | 8 bits | Gelfond–Schneider |
| $e^{\pi\sqrt{163}}$ | not an integer | 105 bits | Gelfond–Schneider, $(-1)^{-i\sqrt{163}}$: no digits needed |
| ${}^3(22/7)$ | not an integer | 72 bits | Gelfond–Schneider: the exponent $(22/7)^{22/7}$ is algebraic of degree 7 |
| ${}^3\pi$ | not an integer | 72 bits | none (rank 4 open) |
| ${}^3 e$, ${}^4 e$ | not integers | 33 bits; ${}^4 e$ at about $5.5 \times 10^6$ bits (brief §3.2, not rerun here) | none ($e^e \notin \mathbb{Q}$ is open) |
| ${}^4(22/7)$ | open | about $2.52 \times 10^{18}$ bits (brief, entry 13) | none (rank 3, brief entry 4) |
| ${}^4\pi$ | open | more than $2.2 \times 10^{18}$ bits of $\pi$ (entry 14) | the crux |

Reading: wherever a tower over a transcendental base is known not to be an integer, the certificate is N. Certificate S exists only inside the classes of §4. The classification reproduces every known status and marks the two unsolved rows as unsolved for the same reason.

## 6. Controls

- **Base 2 and base 3 (A5).** The bookkeeping finds the relations $16\log 2 = 4\cdot 4\log 2$ and $27 \log 3 = 9 \cdot 3\log 3$ and returns "zero". No certificate N appears at any precision up to 300 bits.
- **Super-root (A5).** $t_N$ is a non-singular zero of the integer exponential system $x = e^{l},\ a = e^{xl},\ b = e^{al},\ e^{bl} = N$, with Jacobian determinant $x \cdot \frac{d}{dx}{}^4x \ne 0$ (C5). So $t_N$ and $\pi$ are objects of the same kind: each is defined by one non-singular system, and the target says the two systems have no common solution. At the decoy the mirrored instance is $e^{i t_N} + 1$, and the same two certificates apply to it with the roles exchanged. Measured at height 3: $|e^{is} + 1| = |s - \pi| = 2.19 \times 10^{-21}$ for the lower neighbour (C2).
- **${}^3\pi$ (A6).** The classification predicts N at about 70 bits and no S. Found: 72 bits, fractional part $0.29744912964013141\ldots$, matching the brief.
- **${}^4 e$ (A6).** Predicted N only. The brief records the N certificate; no S exists.

## 7. Ideas tried inside the lens before the kill

1. **A uniform two-function theorem.** "For real $x \in (3,4)$, $e^{ix}$ and ${}^4x$ are not both algebraic." This is the class-level statement a zero test for the family would need. It follows from Schanuel (if $1, x, x^x, {}^3x$ are $\mathbb{Q}$-independent the five exponents have dimension 5 against transcendence degree 4; if they are dependent the count fails one rank lower). It is false in $(K, E)$. It is stronger than the target and has no test that runs in an hour, so it is not a first lemma.
2. **A homomorphism certificate.** Map the exponential ring generated by the tower to a ring where the image of ${}^4\pi - N$ is visibly non-zero. Defining the map requires the relations among the generators, which is the zero problem. $(K, E)$ is a target where the image is zero.
3. **Evaluation of a function identity.** Dead by the Shackell row of §3.
4. **Induction on height.** Dead by §4.
5. **Format-only geometry.** Dead by the translation argument in §3.
6. **A separation bound on another constant.** Not dead; handed off in §8.

None of these gives a statement that is false at a named decoy and testable in an hour, so no card is filed.

## 8. Residual slot and re-entry triggers

- **Handed to L2 and L10.** A separation bound can matter only contrapositively: find a constant $\beta$ in a class with a *proved* bound (algebraic numbers; Baker linear forms; polynomials in $\pi$; polynomials in $\pi, e^\pi, \Gamma(1/4)$) such that ${}^4\pi = N$ forces $0 < |\beta| <$ bound. Test for any such proposal: in $(K, E)$ the hypothesis forces no exact relation inside those classes, so the forcing step must be an estimate in $\mathbb{C}$ (A1) that uses $e^{i\pi} = -1$ (A2). This session did not find one and did not rule one out.
- **Re-entry triggers for L7.** (i) A proof of any Schanuel instance of rank at least 2 at an exponentially algebraic tuple outside the complex-multiplication cases, by a method that is not sound in defect-1 exponential fields: for example $\log\pi \notin \mathbb{Q}$, $e^e \notin \mathbb{Q}$ or $\pi^\pi \notin \mathbb{Q}$. (ii) A certificate for "not zero" that is neither N nor S.
- **Not a trigger.** A first explicit number proved exponentially transcendental would not help, since $\pi$ is exponentially algebraic.

## 9. Checks run

Command: `pitower/.venv/bin/python pitower/curriculum_memory/round7_ideas/L7/fable_checks_L7.py` (main checkout interpreter, mpmath 1.3.0; wall time under one second; all assertions passed). No other check was run. No Lean was written.

| Check | Result |
|---|---|
| C1 | $\lceil {}^3\pi \log_2 \pi \rceil$ and the digit count of ${}^4\pi$ recomputed at 80 digits; both equal the values in the round spec and brief. |
| C2 | ${}^3\pi$: integer part $1340164183006357435$, fractional part $0.2974491296401314151$. $\log_2 \frac{d}{dx}{}^3x$ at $\pi$ is $66.877$. Height-3 super-roots at $2.19479 \times 10^{-21}$ and $5.18391 \times 10^{-21}$ from $\pi$; $\lvert e^{is}+1 \rvert$ equals the gap to six digits. Enclosure of $\pi$ excludes both from 70 bits; ${}^3\pi \notin \mathbb{Z}$ certified from 72 bits; no certificate at any precision with a super-root inside the enclosure. |
| C3 | First precision with a numeric certificate: $e^\pi$ 9, $2^{\sqrt2}$ 8, $e^{\pi\sqrt{163}}$ 105, ${}^3(22/7)$ 72, ${}^3\pi$ 72, ${}^3e$ 33 bits. For ${}^3 2$, ${}^4 2$, ${}^3 3$: none up to 300 bits. |
| C4 | PSLQ at 200 digits. Base 2 exponents: relation $[0,0,-4,1]$. Base 3: $[0,-9,1]$. $\{1, \pi, \pi^\pi, {}^3\pi\}$ and $\{1, e, e^e, {}^3e\}$ and their initial segments: no relation with coefficients up to $10^{12}$. $\{1, \log\pi\}$: none up to $10^{40}$. These last three are evidence, not proofs. |
| C5 | Jacobian determinant of the super-root system equals $x \cdot \frac{d}{dx}{}^4x$ at $x = 1.2$, $1.5$, $1.7343124870$ (ratio $1.0$ to 20 digits), and is non-zero. |

A first version of C2 asserted that the enclosure of $\pi$ contains a super-root at every precision below the certifying one. That assertion failed at 70 and 71 bits and was wrong as stated: the necessary condition is that the enclosure of $\pi$ excludes the super-roots (70 bits); the two further bits are interval overestimation. Lemma 2 is stated in the corrected form.

## 10. Sources and verification status

Checked on 2026-11-30. "Opened" means the text was read; "secondary" means the statement was read in a source that quotes or describes the paper.

| Statement used | Source | Status |
|---|---|---|
| Richardson's procedure is correct when it stops and always stops under Schanuel | T. Chow, "What is a closed-form number?", arXiv:math/9805045, §4 | opened (secondary for Richardson 1997; the 1997 paper itself was not opened) |
| It loops forever on a counterexample; it alternates between proving inequality and finding a relation; high precision may be needed for nested exponentials | F. Johansson, "Calcium", arXiv:2011.01728, §4.4 | opened (secondary) |
| Richardson–Fitch 1994: semi-algorithm, correct when it terminates, terminates unless the input contains a counterexample to Schanuel | search snippet for doi:10.1145/190347.190429 | secondary, snippet only |
| Weak Schanuel conjecture and its equivalence with decidability of $\operatorname{Th}(\mathbb{R}_{\exp})$ | Wikipedia, "Tarski's exponential function problem" (raw text) | secondary; Macintyre–Wilkie 1996 not opened |
| Kirby: Theorems 1.1, 1.2, 1.4; definition of $\operatorname{ecl}$ by Khovanskii systems; essential counterexamples lie in $\operatorname{ecl}(\emptyset)$; no number is known to be exponentially transcendental | J. Kirby, arXiv:0810.4285 | opened |
| Bays–Kirby–Wilkie: Theorems 1.1, 1.2 and the quoted sentence | arXiv:0810.4457 | opened |
| Witness conjectures: statement shape, bounded arguments, size as tree nodes, counterexample to the linear form | J. van der Hoeven, "Zero-testing, witness conjectures and differential diophantine approximation" (2001) and "Counterexamples to witness conjectures" (2006), author's pages | opened (formulas did not render; prose read) |
| Uniformity conjecture and its counterexamples | Richardson 2001; Richardson–Elsonbaty 2006 | bibliographic only |
| Caviness 1970: canonical form "with the aid of a number-theoretic conjecture"; Richardson 1968 undecidability | search results (JACM abstract; Wikipedia, "Richardson's theorem") | secondary |
| Shackell 1993: zero-equivalence of functions assuming an oracle for constants | AMS abstract via search | secondary |
| Adamczewski–Rivoal: algorithm for exceptional algebraic values of E-functions | arXiv:1708.00217, abstract via search | secondary |
| Gabrielov–Vorobjov survey; Gabrielov on multiplicities and the Łojasiewicz inequality | abstracts via search | secondary; the translation argument in §3 is self-contained and does not depend on them |
| Kontsevich–Zagier Problem 1 (equality algorithm) is open; Huber–Wüstholz on 1-periods | arXiv:1509.01097, arXiv:1912.01751 via search | secondary |
| Jones–Servi 2011; Kirby–Zilber 2006 | journal abstracts via search | secondary |
| $\log\pi$, $\pi^\pi$, $e^e$, $\pi + e$ not known to be irrational | ProofWiki "Is Log of Pi Rational?"; OEIS wiki; Waldschmidt, "Open Diophantine Problems", arXiv:math/0312440 | secondary |
| Lindemann, Lindemann–Weierstrass, Gelfond–Schneider, Baker, Nesterenko | standard; named in the brief | not re-opened |
| Facts about the barrier model $(K, E)$ and entry 14 | `ROUND7_CRUX_BRIEF.md` §3 and §4 | read; the underlying Lean files and reports were not opened |

From recall and not relied on: explicit forms of Baker-type measures; the status of $e$ and $1/\pi$ as non-periods; the content of the uniformity-conjecture counterexamples. No step of §2 to §5 depends on them.
