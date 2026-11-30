# Lens L12 (wild card), Generation B: audit of the kill and resurrection attempt

- **Round 7, Phase C, Generation B** (`pitower/purposes_round7.md` Section 14: rotation, transfer, recombination, resurrection). Deliverable `R7.2`, bearing `crux`. Evidence class: `LLM-audited (unrefereed)`.
- **Author:** Claude Fable 5.2 (`xhigh`), one session, 2026-11-30.
- **Input audited:** `L12/kill_L12.md` (Gemini 4 Neon, Generation A).
- **Outcome:** `CONFIRMED_KILL`, scoped as in Section 0. No card is filed.
- **Checks:** `L12/genB_checks_L12.py` (floating point and exact rational arithmetic; it illustrates and falsifies, it certifies nothing).

## 0. Outcome and scope

1. **Audit.** The kill in `kill_L12.md` stands. Its numerical table reproduces in full. Its four walls are sound as sufficient reasons for a transfer to fail. Some statements in it are wrong or mislabelled as written, and one sentence overclaims; none of them changes a verdict (Section 1).
2. **Hunt.** I re-examined the open slots that the Generation A kills of L2, L3, L4, L7, L8 and L11 name for themselves, and then fields that neither `kill_L12.md` nor lenses L1 to L11 touched. Some rows have a run check and some are arguments on paper; the column "Basis" in Section 3 says which. No candidate gives a first lemma that is false at a named decoy, testable in an hour, and on a path to the target.
3. **Scope.** "Confirmed" means: no card was found in this session. It is not a proof that no wild card exists. Section 4 lists what is not excluded.

## 1. Audit of `kill_L12.md`

### 1.1 Names

The task brief names four obstructions. They map to the file as follows.

| Name in the brief | Where it is in `kill_L12.md` |
|---|---|
| Value-Only Collapse | Section 2, wall 1 |
| Anisotropic Analytic Wall against Lock 1 | Section 2, walls 2 and 3 |
| Infinite-Order / Depth-1 Wall | Section 2, wall 4 |
| Computability / Parameter-Space Blindness | Not a wall of Section 2. It is item W4 and the first bullet of item W7 |

### 1.2 Verdict on each wall

| Wall | Verdict | Remark |
|---|---|---|
| 1. Value-only | Sound | It is the same principle as Proposition 1 of `L10/kill_L10.md`: a statement about $(\pi, N)$ that holds for every integer $N$ holds at $N_0 = \lfloor {}^4\pi \rfloor$ and cannot contradict anything. It covers only transfers that receive the tower through $N$ or through $\theta_N = \log N/\log\pi$. |
| 2. "Anisotropic" | Sound, with a narrower meaning than its wording, and mislabelled | See 1.4, item E1. The family $F_\alpha$ is a translate of $F_1$. The wall is the super-root control A5 written in the chart $s = \log x$. It is not a second, independent test. |
| 3. Lock 1 | Sound for statements that can be written in the language of exponential fields | The wording also lists "motivic-formal, Tannakian, geometric-invariant" statements. Statements about integrals and periods cannot be written in that language, so Lock 1 neither passes nor kills them. Item W5 kills them for other reasons, which hold. |
| 4. Finite order / depth 1 | Sound as a census | "Every known bridge" is a list of methods, not an argument. The list agrees with the inventory of `L8/fable_kill_L8.md` Section 3, and I found nothing to add to it. |

### 1.3 Is the pincer exhaustive?

No, and it does not need to be. The four walls are four sufficient reasons for failure. They are not a partition of all possible transfers. The sentence "Every wild-card transfer from an outside branch of mathematics is caught in a four-wall pincer" is true for the transfers tested and is an overclaim as a general statement. The case the walls do not cover is the one listed in Section 5 of `kill_L12.md` itself: an argument that uses complex analysis, uses the exact position of $\pi$, receives the tower through more than its value, and does not need finite order. That case is the crux.

### 1.4 Errors and corrections

| # | Where | What is wrong | Correction | Effect on the kill |
|---|---|---|---|---|
| E1 | Section 2, definition of $F_\alpha$ and wall 2 | $F_\alpha$ is called an "anisotropic" deformation, and exactness at $\alpha = 1$ is described as the Cauchy–Riemann coupling of $\exp$. But $F_\alpha(s) = e^{i\alpha e^s} + 1 = F_1(s + \log\alpha)$ (check A2′). Every $F_\alpha$ is entire and satisfies the Cauchy–Riemann equations. The non-holomorphic map $E_b(x + iy) = e^{x + iby}$ of the brief (stop-list 3) is a different object; item W7, third bullet, uses it under the same symbol $\alpha_N$. | Wall 2 should read: a theorem about the pair $(F_1, G_N)$ whose hypotheses and conclusion do not change when one of the two functions is translated by the real number $\log(\pi/t_N)$ cannot exclude a common zero. For the nearest super-root this shift is below $10^{-6.66 \times 10^{17}}$; at height 3 it is $6.99 \times 10^{-22}$. | None. Each of the two objects is a valid decoy for its own class: the translate for complex analysis that is stable under a small shift, $E_b$ for arguments that use only the real exponential. |
| E2 | W7, first bullet | "No topological, combinatorial, or ergodic invariant of $E_\kappa$ distinguishes $\log\pi$ from $\log t_N$." This is contradicted by a result attributed to Douady and Goldberg. Rempe's paper on escaping sets (Section 7) says they showed that the maps $\exp(z) + \kappa_1$ and $\exp(z) + \kappa_2$ with $\kappa_1, \kappa_2 \in (-1, \infty)$ are not conjugate on their Julia sets, and proves a generalisation with the conclusion "not conjugate on $\mathbb{C}$" [V for Rempe's text; the original paper not opened]. In the normalisation $\lambda e^z$ the interval is $\lambda > 1/e$, where the Julia set is the plane. So the topological conjugacy class does distinguish two parameters on the ray. | Replace by Proposition A of `L4/fable_kill_L4.md`: an invariant that separates $\pi$ from the nearest super-root must be exact or be evaluated to the precision of stop-list 14, and no known invariant of the class expresses that an orbit point is an integer. "Same ray" is not the reason. | None. The item stays dead for the corrected reason. The second half of the sentence (no invariant detects $e^{w_4} \in \mathbb{Z}$) is not affected. |
| E3 | W8, first bullet | "No $p$-adic $\pi_p$ exists in $\mathbb{C}_p$." True for the kernel of $\exp_p$. There are $p$-adic analogues of $2\pi i$ (Dwork's constant with $\varpi^{p-1} = -p$; Fontaine's $t$) [M]. | Say: the analogues exist, they are algebraic over $\mathbb{Q}_p$ or formal, and no identity links them to the archimedean $\log\pi$ or to a tower. | None. |
| E4 | Section 4, first line | "All quantitative checks were executed": no script was committed, so the table could not be checked from the repository. | Part A of `genB_checks_L12.py` reruns it (1.5). | None. |
| E5 | W6, third bullet | "$t(y)$ is a convergent iterated-logarithmic expansion": stated without proof or source. | Not needed by the argument. I did not check it. | None. |

Statements I checked and found correct as written: the determinant and revival identities of W1; the theta identity and its modular dual in W2; the Carlson controls; the logic of W4 (a true $\Sigma^0_1$ statement is provable, so independence would imply the negation of the target); the residue computation in W7; the zeta identities in W8.

### 1.5 Rerun of the numerical table

All six rows of `kill_L12.md` Section 4 reproduce (Part A of the script, 120 digits).

| Row | Recomputed | Agrees |
|---|---|---|
| Threshold against $t_N$ | $e^{1/e} = 1.44466786$, $t_2 = 1.44660143$, difference $1.9336 \times 10^{-3}$; $t_3 = 1.56362790$, $t_{10} = 1.73431249$, $t_{65536} = 2$ | yes |
| Pair $(F_{\alpha_N}, G_N)$ | Both vanish to working precision at $\log t_N$ for $N = 2, 3, 10, 65536$; $\lvert F_1\rvert = 1.4993, 1.4193, 1.2940, 1.0806$. Height 3: $N_3 = 1{,}340{,}164{,}183{,}006{,}357{,}435$, $\pi - t_{N_3} = 2.1948 \times 10^{-21}$, $\alpha_{N_3} - 1 = 6.9862 \times 10^{-22}$ | yes |
| Theta cancellation | Height 3: $0$ at $\pi$, $-4.35 \times 10^{-38}$ at $t_{N_3}$. Height 4 at base 2: $-3.05 \times 10^{-5}$. Modular dual: $0$ | yes |
| Root spacing $2\pi/g'$ | $3.820 \times 10^{-2}$, $1.672 \times 10^{-8}$, $3.494 \times 10^{-15}$, $1.286 \times 10^{-20}$ at $x = 2, e, 3, \pi$ | yes |
| Carlson controls | $\sinh\pi = 11.5487$; $\lvert f_b(k)\rvert$ zero to working precision for $k \le 5$, $b = 2, 3$; $\log\lvert f_2(5 + 0.5i)\rvert = 33.455$ | yes |
| Tree coefficients | $t_{4,1..6} = 1, 2, 9, 64, 625, 7056$; $t_{2,10}/10! = 0.809$, $t_{2,25}/25! = 0.00142$; $t_{4,25}/25! = 190{,}640.09$ | yes |

### 1.6 Source status of the claims that carry weight

`kill_L12.md` gives no sources. Tags: [V] statement read today in the text named; [V*] confirmed today from a search summary, the source itself not opened; [M] from memory, not checked today.

| Claim | Used in | Tag |
|---|---|---|
| A composition operator on the Fock space is bounded only for an affine symbol $az + b$ with $\lvert a\rvert \le 1$ (Carswell, MacCluer and Schuster, 2003) | W1 | [V*] |
| For real $\lambda > 1/e$ the Julia set of $\lambda e^z$ is the whole plane | W7 | [V*] |
| Non-conjugacy for real parameters above the threshold (Douady and Goldberg, 1988) | E2 above | [V] as reported and generalised in Rempe's paper; the original not opened |
| $\log\pi$, $\pi^\pi$, $e^e$ have no known representation as exponential periods | W5 | [M] |
| Furstenberg's theorem; Carlson's theorem with constant $\pi$; exponential periods are o-minimal volumes (Commelin, Habegger and Huber); Fourier interpolation at $\sqrt{n}$ (Radchenko and Viazovska); the sine-kernel determinant and Painlevé V | W1 to W5 | [M] |

### 1.7 Audit verdict

`kill_L12.md` is sound as a census of the transfers it tests. The corrections E1 to E5 change wording and reasons, and no verdict. The memo does not prove, and should not be read as proving, that no transfer exists.

## 2. Resurrection: the smallest change that would make each dead item live

One line per item of `kill_L12.md` Section 3. "None" means the item fails for a logical reason and no change of ingredients helps.

| Item | Smallest change | Status of that change |
|---|---|---|
| W1. Spectral | An operator whose eigenvalue equation contains the base $x$ and ${}^4x$ jointly, not through $\sin(\pi \cdot \text{value})$, with a theorem that forbids an eigenvalue. | No such operator is known. Every tested encoding is value-only. |
| W2. Poisson, theta, Carlson | A uniqueness theorem of Carlson type for functions of infinite order on a point set as thin as the tower lattice. | This is Case C of `L3/fable_kill_L3.md`: exponent $1.25$ available, above $5$ needed. |
| W3. Homogeneous dynamics | An effective rigidity theorem whose hypothesis is a Diophantine condition that can be verified for a point built from the $\pi$ tower. | It would need Diophantine information about tower values. None is proved. |
| W4. Computability | None. Separating the digit-extraction cost of $\pi$ from that of $t_N$ assumes $\pi \ne t_N$. | Circular. |
| W5. Periods | A representation of $\log\pi$, then of $\pi\log\pi$, as a period of some kind, together with a proved transcendence theorem for that kind. | Two open problems, each at least as hard as the height-2 statement. |
| W6. Resurgence, transseries | A divergent expansion attached to the tower whose data depend on the base. | The expansions at $s = 0$ are entire and the same for every base (`L11/fable_kill_L11.md` Section 5). |
| W7. Parameter space | A theorem that ties orbits of two members of the family $e^{\lambda z}$. | Examined in 3.2, door D1. Dead. |
| W8. Adelic, zeta values, Niven | A second place where $\pi$ and a tower both make sense, or an integral whose integration by parts stays in a ring that is finite over $\mathbb{Z}$. | No such place. The ring contains $\pi$ and is not finite over $\mathbb{Z}$ (`L2/fable_kill_L2.md` Fact 4). |

## 3. The hunt

### 3.1 Screens, and how they map to tests A1 to A6

Each candidate was screened in this order, which is the order of increasing cost.

| Screen | Question | Test it decides |
|---|---|---|
| **S1. Value-only** | Does the hypothesis ${}^4\pi = N$ enter only through $N$ or through $\theta_N = \log N/\log\pi$? Then substitute $N_0 = \lfloor {}^4\pi\rfloor$: the statement is already true. | Fails A2 (the tower of $\pi$ is not used) and A5 (the same statement holds at $t_N$ with its integer $N$). |
| **S2. Base 2** | Is the conclusion "not an integer" drawn equally at base 2, where ${}^4 2 = 65536$? | Fails A5. |
| **S3. Translate** | Does the argument survive moving one of the two functions by $\log(\pi/t_N)$ (wall 2 as corrected in E1)? | Fails A2 and A5 at $t_N$. |
| **S4. Lock 1** | Can the statement be written in the language of exponential fields, and does it then hold in the barrier model? | Fails A1. |
| **S5. Height-3 transplant** | Run the argument at height 3 at $\pi$ and at $t_{N_3}$, which lies within $2.2 \times 10^{-21}$ of $\pi$ and has ${}^3 t_{N_3} = N_3$. | Fails A5 if it concludes that ${}^3 t_{N_3}$ is not an integer; fails A6 if it contradicts the digits of ${}^3\pi$. |

Some candidates pass A1 to A6 in form and fail the card itself. For those the column "Fails" names the card field of the brief, Section 7: field 6 (no first lemma that is false at a decoy and testable in an hour) or field 7 (no route from the statement to the target).

Two traps were applied to every proposed first lemma: a statement that is true at $\pi$, false at $t_N$, and true whether or not ${}^4\pi$ is an integer (the theta identity of W2 is the model); and a statement that implies the target and is harder than the target.

"Basis" in the tables: *run* means a check in the script; *paper* means an argument written here and not run; *cited* means the reason is taken from the named memo or from the brief and was not re-derived.

### 3.2 The open slots named by the Generation A kills

| Door | Source | What was examined | Basis | Fails | Reason |
|---|---|---|---|---|---|
| **D1. Two members of $e^{\lambda z}$** | `L4/fable_kill_L4.md` Section 7 | Members $\lambda_1 = \log\pi$ and $\lambda_2 = 2\pi i$. The second has singular orbit $0 \mapsto 1 \mapsto 1$ and is an isolated solution of $e^\lambda = 1$, so it carries A2 exactly. Conditions: (a) $e^{\lambda_2} = 1$; (b) the tie $e^{\lambda_1} = \lambda_2/(2i)$; (c) $e^{\lambda_2 \cdot {}^4(e^{\lambda_1})} = 1$. The target says the three have no common solution. | run (B1) and paper | A1 (S4) for the algebraic reading; A5 (S5) for any analytic reading that does not use the tie exactly; otherwise field 6 | The three conditions are equations of exponential fields, and the Lock 1 model satisfies all three. On the analytic side they are three analytic conditions on two parameters. Theorems on transversality give smoothness of each locus and say nothing about an empty intersection. Theorems on unlikely intersections of marked points (see F1) need parameters in a number field. Check B1: at base 2 and at every $t_N$, (a) and (c) hold and only (b) fails; at $t_{N_3}$ it fails by $2.19 \times 10^{-21}$. A theorem that tolerates that error proves a false statement at height 3. No sub-statement short of "the three loci do not meet" was found, and that statement is the target. |
| **D2. An integer-valued analytic quantity that contains $\pi^s$ at a non-rational $s$** | `L8/fable_kill_L8.md` Section 5, items 3 and 4 | Volume of the unit ball in real dimension $2s$, $\pi^s/\Gamma(s+1)$; lattice-point counts $r_d(n)$ continued in the dimension $d$; Weyl's law; Gaussian moments. | run (B2) and paper | A2 and A5 (S1) | The integer-valued quantities (counts, numbers of representations) are polynomials in the dimension $d$ that take integer values at integer $d$ and not at $d = 2\,{}^3\pi$: for example $r_d(1) = 2d$, and $4 \cdot {}^3\pi$ has fractional part $0.1898$. The formulas that do contain $\pi^s$ at real $s$ are value-only: for every integer $N$, the exponent $\theta_N$ gives $\pi^{\theta_N} = N$ with the true $\pi$ (check B2: at height 3, $\pi^\pi - \theta_{N_3} = 1.94 \times 10^{-19}$, and both sides exist). No integrality appears at a non-integer $s$. |
| **D3. A proved separation bound on a constant that the hypothesis forces to be small** | `L7/fable_kill_L7.md` Section 8; `L3/fable_kill_L3.md` Section 9, weakest point 3 | Under the hypothesis, $\pi = N^{1/\sigma}$ with $\sigma = {}^3\pi$. For integers $a, b \ge 1$ the algebraic number $N^{b/a}$ has degree at most $a$ and logarithmic height at most $b\log N$, and $\lvert\pi - N^{b/a}\rvert \approx \pi\log\pi\,\lvert a - b\sigma\rvert/a$. A transcendence measure for $\pi$ bounds this from below. | run (B3) and paper | Passes A1 to A4 in form. Field 6: not testable, and more costly than stop-list 14 | See 3.4. The bound is violated only if ${}^3\pi$ has a rational approximation of a quality that needs more than $10^{36}$ nats of ${}^3\pi$ to test, against $1.5 \times 10^{18}$ nats for direct evaluation. For every integer $N$ the number $\theta_N$ satisfies the bound, so the hypothesis forces nothing small by itself. The same holds for the linear-forms class: the form that appears is the same inequality, with constants that grow with the degree $a$. |
| **D4. A second frequency** | `L3/fable_kill_L3.md` Section 9, item 3 | A number $x$, not a rational multiple of $\log\pi$, with $e^{xy}$ in the tower field at two independent tower points $y$. | cited, and paper | Passes A1 and A2 in form. Fails the count (stop-list 10) | The hypothesis changes values, not exponents, so the lattice of exponents is the one already examined: the brief reports a kernel-checked search with no $2 \times 2$ product grid. A new product relation would need a rational linear relation among $1, \pi, \pi^\pi, {}^3\pi$ and their products, and none is known. I did not rerun the grid search. |
| **D5. The sixth function** | `L11/fable_kill_L11.md` Section 8, item 2 | An entire function, independent of the five, with number-field jets at $s = 0$ and jets in the tower field at $\log\pi$. Candidates: exponential polynomials in $x = e^s$. | paper, and cited | A2, or field 6 | With algebraic frequencies, the jets at $x = 1$ contain $e^{i\omega}$, transcendental by Lindemann–Weierstrass; after normalising, the separation from super-roots is lost (that memo, Section 4.1). With frequencies in $\pi\mathbb{Q}$, the constant comes from the value field, and Proposition 4.1 of that memo applies: the function adds nothing to the order of vanishing. I found no candidate outside these two cases. |
| **D6. Exact companions** | `L2/fable_kill_L2.md` Section 9: D2′, Bessel case of D3, D6 | Integrality of a modular function at nome $1/X$; a period representation of $X$. | cited | Field 6: not testable | Each is an exact identity for $X = {}^4\pi$ that no finite computation can confirm. D2′ is false at every computable neighbour (that memo, Section 8). Nothing new was found. |

### 3.3 Fields not touched in Generation A

| # | Field and transfer | What it would give | Basis | Fails | Reason |
|---|---|---|---|---|---|
| **F1** | Unlikely intersections in parameter spaces (dynamical André–Oort, Zilber–Pink) | "A curve of parameters carries few special parameters." The tie (b) of D1 is a curve; (a) and (c) mark special points. | paper [M] | No theorem applies (field 6). The heuristic count fails A5 | The proved theorems concern algebraic families over number fields and use heights, Galois orbits and equidistribution of points of small height. The exponential family is not algebraic, and the parameters at issue are transcendental. This is the reason of stop-list 11 (no Galois orbit) in another setting. The count of dimensions (three conditions, two parameters) is a heuristic: with the tie replaced by $e^{\lambda_1} = 2$ it predicts no solution, and base 2 is one. |
| **F2** | Dynamical Mordell–Lang | The return set $\{n : {}^n b \in \mathbb{Z}\}$ is a finite union of arithmetic progressions. | run (B6) and paper [M] | Field 7; A5 for any attempt to exclude a return | Finite sets are allowed by the conclusion, so even a full analogue for entire maps and the analytic set $\mathbb{Z}$ could not exclude the single index $4$. Check B6: the return set is every height at base 2, $\{0, 4\}$ at $t_2$ and $t_{10}$, $\{0, 3\}$ at $t_{N_3}$. All are consistent with the conclusion. |
| **F3** | Function fields: the Carlitz module, the criterion of Anderson, Brownawell and Papanikolas, Papanikolas's theorem (Section 14, item 4: where is the missing ingredient a theorem?) | Algebraic independence of logarithms is a theorem there. | paper [M] | A3 (stop-list 6); A1 | Two reasons. First, the proofs rest on Frobenius difference equations, which are functional equations of Mahler type; the towers have none. Second, what is proved there is the analogue of algebraic independence of logarithms of algebraic points. In our setting that statement holds in the Lock 1 models and is on the stop-list as insufficient. The analogue of the target (a tower of the Carlitz period) is not covered there either. |
| **F4** | Arithmetic rigidity from potential theory: Pólya–Carlson, Borel–Dwork, Bertrandias, Fekete–Szegő, applied to the integer sequences $t_{k,m}$ of form F7 | "Integer coefficients and a large domain force a rational function." | run (B5), paper [M], and cited | A2 and A5 | The series at $s = 0$ is the same for every base, so no statement about it separates $\pi$ from 2 (Proposition 5.1 of `L11/fable_kill_L11.md`). The exponential generating function has each prime tested in its denominators (check B5: the 2-adic valuation of $t_{4,m}/m!$ is $-50$ at $m = 60$, and it falls with $m$ for $p = 3, 5, 7$ as well), so it is not integral outside a finite set of primes, as these criteria require. The ordinary generating function is integral and has radius zero at the real place. The conclusion would in any case concern a function, not its value at $\log\pi$. |
| **F5** | Identities in which $\log\pi$ itself appears: $\zeta'(0) = -\tfrac12\log 2\pi$, Stirling's constant, Raabe's integral, the archimedean term of the explicit formula (where $\log\pi$ stands beside the $\log p$), normalisation terms in heights | An exact property that contains $\log\pi$, which the identities of `L8` row 31 mostly lack. | paper [M] | Passes A1 and A2. Field 7: no route to the tower | All are exact in $\pi$ and false for any other number. They contain $\log\pi$ linearly and never inside a further exponential, so they do not reach $\pi\log\pi$. None carries an integrality statement or a size gap. As rational approximation schemes they are slow: the Wallis product has error about $\pi/(4n)$ at height about $16^n$. |
| **F6** | Nesterenko's theorem at a nome that is a tower value | The theorem holds for every nome $q$ with $0 < \lvert q\rvert < 1$, algebraic or not. With $\tau = i\log\pi/2$ the nome is exactly $\pi^{-\pi}$. | run (B4) and paper [M] | A2 and A5 (S1); stop-list 12 | For a transcendental nome the theorem leaves room for one relation, and for an integer value $1/q = M$ it holds for every $M$ (check B4: the values at $q = 1/36$ and $1/37$ are as unremarkable as at $q = \pi^{-\pi}$). No identity leads from the modular values at that nome back to a tower value. |
| **F7** | Fields whose theorems are inequalities: convexity, entropy, optimal transport, estimates for differential equations, probability bounds | A strict inequality that the hypothesis would violate. | paper | A2 and A5 (S3), or stop-list 14 | An argument made only of inequalities proves an open condition on the base. By Proposition A of `L4/fable_kill_L4.md` it either holds at the nearest super-root or is a computation to the precision of stop-list 14. This is a statement about a class of arguments; I examined no individual theorem of these fields. |

### 3.4 A near-card, recorded as dead

- **Chain.** (i) Under ${}^4\pi = N$, $\pi = N^{1/\sigma}$ with $\sigma = {}^3\pi$. (ii) For integers $a, b \ge 1$, $N^{b/a}$ is algebraic of degree at most $a$ and logarithmic height at most $b\log N$. (iii) A transcendence measure for $\pi$ of the form $\lvert\pi - \xi\rvert > \exp(-C\,d\,(\log H + d\log d)(1 + \log d))$ [M; the form is Waldschmidt's, the constant not checked] gives $\lvert a - b\sigma\rvert > \exp(-E)$ with $E \approx C\,a\,(b\log N + a\log a)(1 + \log a)$. (iv) So: if ${}^3\pi$ has one rational approximation $a/b$ with $\lvert a - b\,{}^3\pi\rvert < \exp(-E)$, the target follows.
- **Why it looked alive.** It passes A1 (the measure is proved by analysis), A2 (the measure is a theorem about $\pi$; nothing of the kind is proved for $t_N$), A3 and A4. The lemma in (iv) is false at a decoy: for every integer $N$ the number $\theta_N = \log N/\log\pi$ violates it, by (iii).
- **Why it is dead.** Check B3: with $C = 1$ the exponent is $E \ge 3.29 \times 10^{39}$ nats at $b = 1$ and grows like $b^2$; with the constant $2^{40}$ it is $3.6 \times 10^{51}$. Testing the lemma needs ${}^3\pi$ to that precision. Direct evaluation of ${}^4\pi$ needs $1.53 \times 10^{18}$ nats. So the lemma costs more than stop-list 14 by a factor above $10^{21}$. It is also not expected to hold: the first 999 partial quotients of ${}^3\pi$ are ordinary (largest $12{,}716$; the same list at 1300 and at 1700 digits), and in a neighbourhood of ${}^3\pi$, where $a \ge 10^{18}$, the real numbers that satisfy it form a set of measure below $\exp(-10^{39})$ per unit length. It is the second trap of 3.1: harder than the target.
- **The conclusion does not depend on the recalled form of the measure.** Every real number has algebraic approximations of degree at most $d$ and height at most $H$ of quality about $H^{-d/2}$ (box principle [M]). So a lower bound stated for all algebraic numbers of given degree and height cannot have an exponent below about $(d/2)\log H$, which here is $1.03 \times 10^{36}$ nats at $b = 1$. A bound special to the numbers $N^{b/a}$ would be an irrationality measure for $\log N/\log\pi$; I know of none.
- **What it settles.** It answers the hand-off of `L7/fable_kill_L7.md` Section 8 for the classes with a proved bound in which the hypothesis produces elements (polynomials in $\pi$, and linear forms in $\log(-1)$ with one algebraic coefficient): the forced quantity is small only if ${}^3\pi$ is approximable beyond anything that can be checked. It also names the "exact Diophantine property of ${}^3\pi$" left open in `L3/fable_kill_L3.md` Section 9: the only proved property I found that all $\theta_N$ share is this lower bound, so ${}^3\pi$ would have to violate it.

### 3.5 Where exactness can come from

A sorting of everything examined in L12, Generation A and B. It is a census, not a theorem.

| Source of an exact statement | What it gives here | Why it stops |
|---|---|---|
| A count or an index is an integer | Zero counts, degrees, Chern numbers, tree counts | The integer is either a function of the value $N$ alone (wall 1) or attached to the arithmetic point $s = 0$, which is the same for every base. |
| An algebraic identity | Relations of exponential fields | Lock 1. |
| Arithmetic of algebraic numbers | Heights, Galois orbits, norms | $\pi$ is transcendental; the ring of values is not finite over $\mathbb{Z}$. |
| An exact analytic identity for $\pi$ | `L8` row 31 and F5 above | No route to $\pi\log\pi$ or beyond. |
| Evaluation | The units digit | Stop-list 14. |

A wild card would have to add a row to this table, or connect the fourth row to a tower value.

## 4. What is not excluded, and re-entry

Not excluded by this memo:

1. A theorem on common zeros of two entire functions that is sensitive to a real translation of one of them and valid at infinite order. No known theorem has this shape.
2. An unlikely-intersection theorem for marked points in a transcendental family at transcendental parameters (D1, F1).
3. An exact identity that contains $\pi\log\pi$ or $\pi^\pi$ beside a quantity with arithmetic meaning (F5, D2). I know of none; this is `L2` Section 10, item 1, and `L8` Section 5, item 3, unchanged.
4. The exact companions of D6.
5. Any field I did not think of. The search in 3.3 is a list.

Re-entry conditions: those of `kill_L12.md` Section 5, with condition 2 restated as in E1 (the argument must change when one of the two functions is translated by $\log(\pi/t_N)$), and one addition: the first lemma must pass screen S5 at $t_{N_3}$, which can be run in seconds.

## 5. Note for the coordinator, outside the lens

This is bookkeeping about how the Round 2 reduction is stated. It is prose, not kernel-checked, and it does not touch the crux. I make no claim about distance.

- The Round 2 theorem assumes linear independence of $1, \pi, {}^2\pi, {}^3\pi$ because `SchanuelAt` is stated with a linear-independence premise (`MinimalHypotheses.lean`).
- In subspace form the side hypothesis is not needed. Let $V$ be the $\mathbb{Q}$-span of $(i\pi, \log\pi, \pi\log\pi, \pi^\pi\log\pi, {}^3\pi\log\pi)$ and $r = \dim_{\mathbb{Q}}\operatorname{span}(1, \pi, \pi^\pi, {}^3\pi)$. Then $\dim V = r + 1$, since $i\pi$ is imaginary and the other four are real. If ${}^4\pi = N$, the field generated by $V$ and $\exp(V)$ is algebraic over $\mathbb{Q}(i, \pi, \log\pi, \pi^\pi, {}^3\pi)$ (it also contains roots such as $\sqrt\pi$). A basis of the span can be chosen to contain $1$, so $\mathbb{Q}(\pi, \pi^\pi, {}^3\pi)$ has transcendence degree at most $r - 1$ and the whole field at most $r$. So the single inequality $\dim V \le \operatorname{trdeg}$ for this one $V$ implies the target for every value of $r$.
- The repository has the subspace form for abstract fields (`SatisfiesSchanuelDefectSubspace`). I did not find it applied to this one subspace of $\mathbb{C}$; my search was by name and not exhaustive.
- The inequality is the crux in its predimension form. In the Lock 1 model it fails by exactly one, as the brief states.

## 6. Checks run and not run

Run (`genB_checks_L12.py`, project Python, under one second):

| Check | Content | Result |
|---|---|---|
| A1 to A6 | The six rows of `kill_L12.md` Section 4 | All reproduce (1.5) |
| A2′ | $F_\alpha(s) = F_1(s + \log\alpha)$ at four sample points | Difference below $10^{-118}$ |
| B1 | Conditions (a), (b), (c) of D1 at bases $2$, $3$, $t_2$, $t_{10}$, $t_{N_3}$, $\pi$ | (a) and (c) hold at every decoy; (b) fails by $1.14$, $0.14$, $1.70$, $1.41$, $2.19 \times 10^{-21}$ |
| B2 | $\pi^\pi$ against $\theta_{N_3}$; ball volume; $r_d(1)$ | Difference $1.94 \times 10^{-19}$; no integer at non-integer dimension |
| B3 | Exponent $E$ of 3.4; the floor $(d/2)\log H$; partial quotients of ${}^3\pi$ at two precisions | $E \ge 3.29 \times 10^{39}$; floor $1.03 \times 10^{36}$; the two lists agree; largest of the first 999 quotients is $12{,}716$ |
| B4 | Nome at $\tau = i\log\pi/2$; Eisenstein values at three nomes | Nome equals $\pi^{-\pi}$ to 20 digits; values unremarkable |
| B5 | $p$-adic valuations of $t_{4,m}/m!$, $p = 2, 3, 5, 7$, $m \le 60$ | Negative and decreasing in $m$ |
| B6 | Return sets at heights 0 to 4 | As in F2 |

Not run:

- Any Lean check, gate, test suite or build.
- Any test inside the Lock 1 or Lock 2 models beyond what the brief states.
- The grid search behind D4, and the propositions of the L11 memo behind D5 and F4.
- Any check for rows whose basis is "paper" or "cited": D4, D5, D6, F1, F3, F5, F7.
- Any verification of the literature statements tagged [M].
- The original paper of Douady and Goldberg. E2 rests on Rempe's account of it and on his own theorem.
- The constant in the transcendence measure of 3.4. The conclusion there is stated for $C = 1$ and for the general floor, and does not depend on it.

## 7. Sources

Read today in the text:

- L. Rempe, "Topological dynamics of exponential maps on their escaping sets", arXiv:math/0309107 (TeX source). Read: the paragraph before the theorem on self-conjugacies ("Douady and Goldberg [...] showing that for $\kappa_1, \kappa_2 \in (-1, \infty)$, the maps $E_{\kappa_1}$ and $E_{\kappa_2}$ are not conjugate on their Julia sets"), and the statement of the theorem "No Conjugacy for Escaping Parameters" (conclusion: not conjugate on $\mathbb{C}$). There $E_\kappa(z) = \exp(z) + \kappa$.

Confirmed today from search summaries only:

- B. Carswell, B. MacCluer and A. Schuster, "Composition operators on the Fock space", *Acta Sci. Math. (Szeged)* 69 (2003): boundedness only for affine symbols.
- A. Douady and L. Goldberg, "The nonconjugacy of certain exponential functions", in *Holomorphic Functions and Moduli I*, MSRI Publ. 10, Springer, 1988 (bibliographic record only).
- A survey statement that the Julia set of $\lambda e^z$ is the whole plane for real $\lambda > 1/e$.

From memory, not checked today: every item tagged [M], including the statements about dynamical Mordell–Lang, unlikely intersections, the Carlitz module and Papanikolas's theorem, Pólya–Carlson, the explicit formula, Nesterenko's theorem for arbitrary nomes, the box principle, and the form of the transcendence measure for $\pi$.

Repository files read: `CLAUDE.md`; `pitower/purposes_round7.md`; `ROUND7_CRUX_BRIEF.md`; `round7_ideas/INDEX.md`; `L12/kill_L12.md` and `L8/fable_kill_L8.md` in full; the verdict, inversion and re-entry sections of the L2, L3, L4, L7, L10 and L11 kills; `MinimalHypotheses.lean` and the definitions around `SatisfiesSchanuelDefectSubspace` for Section 5.

## 8. Disclosure

- I did not read the L1, L5, L6 and L9 kills beyond their headings, and did not open the neighbour table.
- I started no subagent. I consulted the session's reviewer tool twice, before writing and before finishing. The first reply suggested the order of work and the check behind E2; the second asked for the mapping to A1 to A6, the "Basis" column and three corrections of wording.
- Web access: three searches, and the TeX source of one arXiv paper (Section 7). A download of a dissertation from a university server was stopped by an automated-access check and was not retried.
- Files written: `L12/genB_resurrection_L12.md` and `L12/genB_checks_L12.py`. No existing file was edited.
