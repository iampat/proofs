# Round 9, Move 1, order `literature`: report

- **Worker.** Claude Opus 5.5, fresh context.
- **Work order.** `pitower/curriculum_memory/round9/fable/move1_decision.md` §3: the common block and "Order `literature`". Nothing else in that file was read.
- **Definitions.** `pitower/curriculum_memory/round9/fable/scratch/move1_definitions.md`.
- **Do-not-repeat lists read.** `pitower/purposes_round9.md` §8; `round7_ideas/L8/fable_kill_L8.md` §3; `ROUND8_DISCOVERY_REPORT.md`, "24-Month Literature and Lean Prior-Art Sweep"; `round8_swarm/track1c_2a_prior_art_report_2026-12-02.md` §2 and §3b. For `round7_ideas/phase0_sources_and_log.md`, only the headings of Part A were read.
- **Timing.** Started 2026-12-07T02:24Z (system clock); this version was written at 2026-12-07T02:42Z.
- **Evidence.** Every mathematical judgement below is `LLM-audited (unrefereed)`. No Lean was run, and no certified computation.

## Top: result

- **No find.** No row is of type F1, F2 or F3.
- **Frontier unchanged as of 2026-12-07.** None of the searches below found a result, published from 2024-01 to 2026-12, that H can feed and that concludes (SR), (SR+) or (SN). None found a proved statement about the tower configuration that is false in M1($N$).
- **No failed control.** No candidate reached the transplant test, so no control was run.
- **Could not be reached (tried):**
  - Zenodo records 18371701 and 18520773 (HTTP 403 on the record page; the API returned non-JSON);
  - the ProofWiki page "Is Log of Pi Rational?" (the fetch failed).
- **Not tried:**
  - journal-only full texts behind paywalls;
  - MathSciNet;
  - Lean Zulip and GitHub code search.
  zbMATH Open was tried once (Z1 below) and answered.
- **Two items worth the decider's attention. Neither is a find.**
  1. **Massold (arXiv:2506.01123, 2025).** It gives an unconditional lower bound for the transcendence degree of $\{\exp(\theta_i\kappa_j)\}$ with no algebraicity hypothesis on $\theta$ and $\kappa$ (Q6 row 6a). It also reduces the conjectured bound $mn/(m+n)-1$ to a Zilber–Pink-type statement for split tori.
     - Under H the tower supplies only a $1\times 4$ grid ($\theta = \ell$, $\kappa = (1,\pi,v,u)$), where the bound gives $T \ge 1$.
     - Its corollary for $\exp(\zeta^k)$, $\zeta$ transcendental, also covers $e^{\pi^k}$. Two things dispose of it: it is a theorem of $\mathbb{C}$, true whether or not H holds, and it does not mention the tower.
     - Its index range looks mis-printed (row 2a). For the range starting at $\zeta^0$, the bound also follows from defect at most 1.
  2. **The September 2026 $\mu(\pi)=2$ method and its follow-ups (Q7).** They all work with logarithms of algebraic numbers and use exact periods ($e^{2\pi i j}=1$). None treats $\log\pi$ or $\pi^s$ with $s$ irrational.

## Table

Abbreviations:
- **Read.** FT = full text read (TeX source); FT-partial = statements and the named sections read, proofs not checked; ABS = abstract only; SUM = search summary only; UNR = unreachable.
- **M1.** Truth value in M1($N$).
- **$t_N$ / $E_{(\alpha)}$.** Truth value at the super-root and under the rescaled exponential. "n.s." means the statement cannot be stated there.
- **Class.** "L8 row k" means the row falls in the class already classified in `fable_kill_L8.md` §3, row k, so it is not re-argued here.
- **Dates.** "v1" is the arXiv submission date. Every arXiv item is unrefereed unless a journal is named.

| Q | Source | Statement, quoted, with location | Read | M1 | $t_N$ / $E_{(\alpha)}$ | Shape | Bearing |
|---|---|---|---|---|---|---|---|
| 1a | C. Bertolin, "A conjecture in Schanuel style for 1-motives", arXiv:2509.08700, v1 2025-09-10 | Abstract: "We prove the Grothendieck-André periods Conjecture for 1-motives defined by an elliptic curve with algebraic invariants and complex multiplication and by torsion points." Main theorems in the source: Thm "GA<=>Schanuel" (an equivalence) and Thm "Teo:dimGal(M)" (a dimension formula) | FT-partial | n.s. ($\wp$, $\zeta$ are not in M1); the tower is not involved | n.s. | none | none. CM periods at torsion points: the Chudnovsky–Nesterenko class, L8 rows 21 and 22. No transcendental exponent other than periods, and no $\log\pi$ |
| 1b | C. Bertolin, "Algebraic independence of the exponential and Weierstrass ℘-functions", arXiv:2609.15294, v1 2026-09-14 | Abstract: "if $t_1,\dots,t_s$ are $\mathbb{Q}$-linearly independent algebraic numbers and $p_1,\dots,p_n$ are $k$-linearly independent algebraic numbers, then the $s+n$ numbers $e^{t_1},\dots,\wp(p_n)$ are algebraically independent" | ABS | true for the exp part (Lindemann–Weierstrass) | same | none | none. Algebraic arguments only (L8 rows 17 and 24) |
| 1c | M. Waldschmidt, "Schanuel Property for Elliptic and Quasi-Elliptic Functions", arXiv:2504.14041, v1 2025-04-18 | Abstract: "For almost all tuples $(x_1,\dots,x_n)$ of complex numbers, a strong version of Schanuel's Conjecture is true" | ABS; grep of the source for $\log\pi$: none | n.s. (measure) | true for almost all tuples; silent on a named point | none | none (L8 row 29) |
| 1d | Searches S1, S4, S12, A1, A2, Z1 below | Nothing found: no unconditional defect-0 instance with a transcendental exponent other than Nesterenko 1996, and nothing on a tuple holding a transcendental number and its logarithm, such as $(i\pi,\log\pi)$ | n/a | n/a | n/a | none | none |
| 2a | H. Massold, "Transcendence degrees of fields generated by exponentials of products", arXiv:2506.01123, v1 2025-06-01 | Corollary, part 2 (source, after Thm II): "If $\zeta\in\mathbb{R}$ is a transcendental number ... $T(\{\exp(\zeta^m),\dots,\exp(\zeta^{n-m})\}) \ge [\sqrt{n/4+1/2}]$" | FT-partial (introduction and statements; proof not checked) | n.s. as stated (it needs real numbers). For the range starting at $\zeta^0$ ($n+1$ powers, $m=0$), the bound follows from defect at most 1: the powers $\pi_K^k$ are $\mathbb{Q}$-independent, so the exponentials have transcendence degree at least $n-1$; that case is true in M1 (derived). The printed range looks mis-indexed: at $m=6$, $n=14$ it gives 3 exponentials with bound 2, and the proof's choice of $\theta,\kappa$ does not match that range. So no M1 value is claimed for $m>0$ | true at $\pi$ whether or not H holds; at $\zeta=t_N$ it needs $t_N$ transcendental, which is unknown; it does not mention the tower | none | none. A theorem of $\mathbb{C}$ that never uses H and does not mention the tower. It covers $e^{\pi^2}$ only inside long runs of powers, and gives nothing on $e^{\pi^2}$ alone |
| 2b | S. A. Morris, M. O. Ribeiro, D. Marques, "Perfect Sets of Liouville Numbers with Controlled Self-Powers", arXiv:2511.17414, v1 2025-11-21 | Abstract: "we build a perfect set of Liouville numbers of continuum cardinality whose finite sums, finite products, and self-powers all remain Liouville" | ABS | n.s. | $\pi$ and $t_N$ are not shown to be Liouville; $\mu(\pi)<7.11$ is proved | none | none. A height-2 tower with transcendental exponent, but only at Liouville bases |
| 2c | Searches S1, S2, S3, S6, S7, S13, S17, A6, A13 below | Nothing found from 2024-01 to 2026-12 on $\log\pi$, $\pi^\pi$, $\pi^e$, $e^e$, $e^{\pi^2}$ alone, the joint independence of $e$ and $\pi$, or Gelfond's power tower conjecture. arXiv:2606.17303 (R. Yu, 2026-06-15) states in its abstract: "The irrationality of e+pi remains open" | SUM / ABS | n/a | n/a | none | none |
| 3a | P. D'Aquino, S. Eterović, "Revisiting the conjectures of Shapiro and Schanuel", arXiv:2611.11404, v1 2026-11-08 | Appendix "Unconditional Results", Prop. `prop:simplecaseunconditional`: the Shapiro-type conclusion holds unconditionally when $P$ "is generic over $C_0$", with $C_0=\mathrm{ecl}_\mathbb{C}(\emptyset)$. §5, Prop. `prop:algexps` (unconditional, after Mantova–Zannier): if $S$ lies in a finitely generated subgroup and "for all $s\in S$, $\exp(b_1s),\dots,\exp(b_ds)\in\overline{\mathbb{Q}}$", then $\{s\in S: Q(s,\exp(b s))=0\}$ "is finite" | FT-partial (appendix and §5 read) | n.s. as stated. Every tower number lies in $C_0$, and $\pi, v, u$ are not known to be algebraic | same | none | none. Silent inside $\mathrm{ecl}(\emptyset)$ (L8 row 1); a finiteness statement excludes no named point (L8 row 2) |
| 3b | F. Calegari, V. Dimitrov, Y. Tang, "Arithmetic holonomy bounds and effective Diophantine approximation", arXiv:2510.04156, v1 2025-10-05 | §"A new proof of the transcendence of $\pi$ and other logarithms": "a new proof of the transcendence of the complex and $p$-adic logarithms $\log a$ at all algebraic arguments $a$" | FT-partial (that section and the abstract) | true (logarithms of algebraic numbers; Lindemann class) | same | none | none (L8 rows 18 and 25). Every evaluation point is algebraic |
| 3c | B. Klingler, S. Tayou, "The Zilber-Pink conjecture for varieties not defined over $\overline{\mathbb{Q}}$", arXiv:2504.00865, v1 2025-04-01 | Thm `main-shimura`: "If no non-trivial image $X'$ of $X$ in a quotient Shimura variety ... is defined over $\overline{\mathbb{Q}}$ ..., then [Zilber–Pink] holds true for $X$" | FT-partial (theorem statements) | true (algebraic geometry; no exp) | same | none | none. Under H the point $(-1,\pi,v,u,N)$ satisfies no known multiplicative relation apart from $-1$ being torsion, so it lies in no special subvariety. The theorem is a finiteness statement on atypical subvarieties |
| 3d | OpenAI, "The abelian Zilber–Pink conjecture", OpenAI Math Release preprint, 2026-09-24, unrefereed | Abstract: "We prove the abelian Zilber--Pink conjecture over $\overline{\mathbb Q}$" | ABS (the TeX header) | n/a: an unrefereed claim; no exp | n/a | none | none. Abelian varieties over $\overline{\mathbb{Q}}$ |
| 3e | M. Bays, "SEAC from EAC modulo Schanuel: reduction to algebraic exponentials", arXiv:2610.27963, v1 2026-10-20 | Abstract: "assuming Schanuel's conjecture but not Zilber-Pink ... it would suffice to show that perfectly rotund varieties have non-dense intersection with finitely generated subgroups of the graph of exponentiation" | ABS | n/a (conditional) | n/a | none | none |
| 3f | Searches A5, A6, Z1 below; also integer-tetration papers arXiv:2611.10018 and 2602.00252 (titles only) | Nothing found on integer values of iterated exponentials at a transcendental base, or on a specialisation of functional Ax–Schanuel to numbers that H could feed. The tetration papers concern integer bases | SUM | n/a | n/a | none | none |
| 4a | V. Aslanyan, F. Gallinaro, "Exponential sums equations and the Exponential Closedness conjecture", arXiv:2409.12860, v1 2024-09-19 | Abstract: "exponential sums in a single complex variable ... always have infinitely many zeroes"; Gallinaro's "raising to powers" case of Exponential Closedness | ABS | unknown (M1 is not known to be exponentially-algebraically closed); unknown is not false | same | none | none. A solvability statement that names no point (L8 row 4) |
| 4b | A. Fornasiero, G. Terzo, "Exponential Fields: Lack of Generic Derivations", arXiv:2407.14840, v1 2024-07-20 | Abstract: "exponential fields without additional compatibility conditions between derivation and exponentiation cannot support a generic derivation" | ABS | a statement about classes of fields, not a property of $\mathbb{C}$ alone | n/a | none | none |
| 4c | V. Aslanyan, J. Kirby, "Algebraic types in Zilber's exponential field", arXiv:2405.01399, *Model Theory* 4 (2025) 37–54 | Abstract: "We characterise the model-theoretic algebraic closure in Zilber's exponential field" | ABS | about the defect-0 field $\mathbb{B}$, not $\mathbb{C}$ | n/a | none | none |
| 4d | S. Dembner, "An entire function that violates quasiminimality", arXiv:2610.08071, v1 2026-10-06 | Abstract: "We give a negative answer to Koiran's question" (quasiminimality fails for some unary entire function) | ABS | n/a (another function, not exp) | n/a | none | none |
| 4e | V. Aslanyan, "Modular Existential Closedness", arXiv:2610.35409, v1 2026-10-26 | Abstract: "We prove the Modular Existential Closedness conjecture for the modular $j$-function extended ... by Schwarz reflection" | ABS | n/a ($j$, not exp) | n/a | none | none |
| 4f | A. Berarducci, F. Gallinaro, arXiv:2603.08365, v1 2026-03-09; K. Kovalyov, arXiv:2612.01938, v1 2026-12-01 | Berarducci–Gallinaro: the theory of $\mathbb{R}_{\exp}$ is axiomatized "assuming Schanuel's conjecture"; model completeness for $\exp$ restricted to $(-1,1)$ is proved unconditionally. Kovalyov: $\mathsf{T_2}$ proves a fragment of the universal theory of $(\mathbb{R},e^x)$ | ABS | order and topology (excluded by Q4), or conditional | n/a | none | none |
| 4g | Searches A3, A4, A5, A16 below (A16: ten named authors, 2024 onward) | Nothing found: no property of $(\mathbb{C},\exp)$, proved and beyond cardinality and topology, that is known to fail in some exponential field of defect at most 1 | n/a | n/a | n/a | none | none |
| 5a | R. Jaoui, J. Kirby, "Integration in finite terms and exponentially algebraic functions", arXiv:2510.26248, v1 2025-10-30 | Abstract: "exponential transcendence and independence statements for several classical functions: the error function, the Bessel functions, ..." | ABS; source grep for exponentially transcendental numbers or constants: none | n.s. (statements about functions over $\mathbb{C}(z)$) | n.s. | none | none. Functions, not named constants |
| 5b | J. Gallego-Hernández, A. Mansutti, arXiv:2502.02220, v1 2025-02-04 | Abstract: decidability of $\exists\mathbb{R}(r^{\mathbb{Z}})$ "when: 1. $r$ is known to be transcendental", which covers $\pi$ and $e$ | ABS | n/a | n/a | none | none. Uses the transcendence of $\pi$; nothing on definability |
| 5c | Searches S8, S9, S14, A11, A17 below | Nothing found from 2024-01 to 2026-12: no explicit real number proved not definable in $\mathbb{R}_{\exp}$ or another o-minimal structure, and no named constant proved exponentially transcendental | n/a | n/a | n/a | none | none |
| 6a | Massold, arXiv:2506.01123 (as in 2a) | Corollary, part 1: for real $\mathbb{Q}$-independent $\theta,\kappa$, "$T(\{\exp(\theta_i\kappa_j)\}) \ge [\sqrt{(\min(m,n)+1)/2}]$". Thm I: Conjecture 1 (special subvarieties of split tori lie in a proper closed subset; "proved for $t=1$" by Maurin) implies $T \ge mn/(m+n)-1$ | FT-partial | n.s. as stated (it needs real numbers, and M1 has no order); the tower instance, $T\ge 1$, holds in M1 | same | none | none. Under H the grid is $1\times 4$. It does not give more than half of Schanuel's bound, and it does not improve $2r/(r+1)$ |
| 6b | V. Kumar, R. Tosi, "A simultaneous approximation problem for exponentials and logarithms", arXiv:2505.20957, v1 2025-05-27 | Abstract: a measure of algebraic independence at $(\log\alpha_2/\log\alpha_1, \alpha_1^\beta, \alpha_2^\beta)$, $\alpha_i$ algebraic, $\beta$ quadratic | ABS | n.s. (an analytic measure) | n.s. | none | none (L8 row 20) |
| 6c | B. Adamczewski, C. Faverjon, "The Siegel-Shidlovskii Method Revisited", arXiv:2611.02907, v1 2026-11-02 | Abstract: "a general algebraic independence measure extending the classical Siegel-Lang measure to an arbitrary algebraically independent family of E-values" | ABS | n.s. (an analytic measure) | n.s. | none | none (L8 row 24) |
| 6d | S. Fischler, T. Rivoal, arXiv:2502.17992 (2025-02-25), 2609.17641 (2026-09-15), 2604.20332 (2026-04-22), 2610.16603 (2026-10-12) | New transcendence measures for $e^\alpha$ and $J_0'/J_0(\alpha)$, $\alpha$ algebraic; singularities of E-function equations; "$\mathbf{E}$ is not a field" | ABS | n.s. (analytic measures; values of E-functions) | n.s. | none | none. Algebraic points only |
| 6e | Searches S5, S10, S11, A8, A9, A10, A18 below | Nothing found: no progress from 2024 to 2026 on Roy's criterion (2001) or its refinements, and no improvement of $2r/(r+1)$ for $1\times r$ point sets | n/a | n/a | n/a | none | none |
| 7a | OpenAI, "The irrationality exponent of π is 2", OpenAI Math Release preprint, 2026-09-24 | Thm 1.1 (`main.tex`): "for every real $\nu>2$, there is an integer $Q(\nu)$ such that $|\pi-p/q|\ge q^{-\nu}$". `determinant.tex`, proof of the translation lemma: "Since $e^{j\omega}=1$", with $\omega=2\pi i$. Status on T. Tao's constants page 7a (fetched 2026-12-07): "OpenAI Math Release preprint, not refereed ... has not been replayed here. Asterisk pending a second party" | FT-partial (`main.tex`, `determinant.tex`, `conclusion.tex`; `interpolation.tex` not read) | n.s. (analytic) | True at $\pi$ whether or not H holds, so it never uses H; that disposes of the row. Under $E_{(\alpha)}$ the kernel is $2it_N\mathbb{Z}$, so exact periods exist there, but the matrix entries are Taylor coefficients along $Y=1+t$, $X_i=c_{ji}+u_i+\log(1+t)$, with test functions $P(e^z, z+u)$ (`main.tex` outline; `determinant.tex`, "Translation to entire functions"). These coefficients are rational. Under $E_{(\alpha)}$ the curve becomes $X_i=c+u+\log(1+t)/\alpha$, whose coefficients lie in $\mathbb{Q}(\alpha)$, so the arithmetic lower bound over $\mathbb{Q}(i)$ does not transfer as written (checked against those two passages; `LLM-audited`). $\mu(t_N)=2$ is not known (unknown, not false) | none | none |
| 7b | Follow-ups using the same method: J. Liu, K. Jiang, P. Zhang, arXiv:2610.10192 (2026-10-07); G. V. Chudnovsky, arXiv:2610.28079 (2026-10-20), 2611.30820 (2026-11-23), 2611.35134 (2026-11-25); G. V. and D. V. Chudnovsky, arXiv:2611.39117 (2026-11-28); Y.-K. Yu, arXiv:2612.06532 (2026-12-03) | Abstracts: $\mu(\log r)=2$ for rational $r>0$, also "logarithms of positive numbers with a rational positive integer power"; $\mu(\log a)\le r(a)+2$ for real algebraic $a$; linear forms in logarithms of rational or algebraic numbers with ineffective exponent $n$, or $n-1+\rho(a)$; "the base-$b$ irrationality exponent of $\pi$ equals 1" | ABS; source grep of 2610.28079 and 2610.10192 | n.s. (analytic measures) | n.s. | none | none. Every result is about logarithms of algebraic numbers or about $\pi$ itself. 2610.10192, Cor. `cor:rational-powers`: "If $\alpha>0$, $\alpha\ne1$, and $\alpha^D\in\mathbb Q$ for some positive integer $D$, then $\mu(\log\alpha)=2$", so "rational powers" means bases with a rational power, not $\pi^s$. A grep of both sources for $\pi^{\cdot}$, $\log\pi$ and transcendental exponents found nothing beyond $2\pi i$. Yu's base-$b$ result concerns $\pi$ alone |
| 8a | Zenodo record 18371701, "The UFT-F Spectral Resolution of Schanuel's Conjecture" | Claims an "unconditional" resolution (search summary) | UNR (API failed); SUM only | n/a | n/a | n/a | none. Not refereed; relied on nowhere |
| 8b | Zenodo record 18520773 (title not obtained) | Described in one search summary as of doubtful rigour, about the transcendence of $\pi$ | UNR | n/a | n/a | n/a | none. Relied on nowhere |
| 8c | Searches S4, S7, S12, S15, Z1 below. zbMATH (Z1) lists L. Laczkovich, "Schanuel's conjecture and the roots of elementary functions", *Elem. Math.* (2025), and J. Pila, "Combining the conjectures of Schanuel and Zilber-Pink", *Rend. Lincei* (2025); judging from the titles, these are conditional or conjectural, and they were not opened. | No arXiv preprint dated 2024-01 to 2026-12 claiming Schanuel's conjecture or the algebraic independence of $e$ and $\pi$ was found. An older claim, J. Foukzon, arXiv:0907.0467 (2009, transcendence of $e^e$), lies outside the window and is not relied on | SUM | n/a | n/a | n/a | none |
| 9 | Confirmation check | Irrationality of $\log\pi$: no proof found from 2024 to 2026. No in-window source was found that states this explicitly; out-of-window statements are F. M. S. Lima, arXiv:1310.7289 (2013), and ProofWiki (undated, fetch failed). The integrality of ${}^4\pi$ is stated open in *Scientific American* (published 2024-01-24) and *Spektrum.de* (published 2024-01-12). (SR$_2$): no result found | ABS / FT (magazines) | n/a | n/a | n/a | none. Status confirmed as far as these searches reach |

### Leads from the other seat (existence check, 2026-12-07)

All nine leads exist. The titles and dates below were read from their arXiv abstract pages.

| arXiv | Authors, title, v1 date | Used in row |
|---|---|---|
| 2611.11404 | D'Aquino, Eterović, "Revisiting the conjectures of Shapiro and Schanuel", 2026-11-08 | 3a |
| 2603.08365 | Berarducci, Gallinaro, "On the elementary theory of the real exponential field", 2026-03-09 | 4f |
| 2510.04156 | Calegari, Dimitrov, Tang, "Arithmetic holonomy bounds and effective Diophantine approximation", 2025-10-05 | 3b |
| 2504.14048 | Bertolin, Waldschmidt, "Variations on Schanuel's Conjecture for elliptic and quasi-elliptic functions I: the split case", 2025-04-18 | conjectures only (abstract); no row needed |
| 2509.08700 | Bertolin, "A conjecture in Schanuel style for 1-motives", 2025-09-10 | 1a |
| 2502.17992 | Fischler, Rivoal, "A new transcendence measure for the values of the exponential function at algebraic arguments", 2025-02-25 | 6d |
| 2604.20332 | Fischler, Rivoal, "On the singularities of differential equations satisfied by E-functions", 2026-04-22 | 6d |
| 2609.17641 | Fischler, Rivoal, "Transcendence measure for the values of the logarithmic derivative of the Bessel function $J_0$ at algebraic arguments", 2026-09-15 | 6d |
| 2610.16603 | Fischler, Rivoal, "The ring of values of E-functions is not a field", 2026-10-12 | 6d |

## Transplant test

Not run, because no candidate reached the find stage. The two items flagged at the top were tested against M1 only. The Massold corollary is a theorem of $\mathbb{C}$ that never uses H and does not mention the tower; for the range starting at $\zeta^0$ it also holds in M1. The $\mu(\pi)=2$ family is true at $\pi$ whether or not H holds.

## Searches

All searches were run on 2026-12-07 (UTC), in two kinds:
- **S.** Web search, standard mode.
- **A.** arXiv API (`export.arxiv.org/api/query`), sorted by submission date, descending, keeping only entries published on or after 2024-01-01. The cap was 30 to 100 results per query.

Queries marked "empty" returned nothing after the date filter. Some of those empty results may be artefacts of compound phrase queries: simpler rewordings of the same terms later returned hits.

| ID | Query | Result |
|---|---|---|
| S1 | `algebraic independence log pi transcendence 2025 arXiv` | nothing on $\log\pi$; old items: Lima 1310.7289, 0804.3550 (conditional) |
| S2 | `"pi^pi" OR "π^π" transcendence result 2025 2026` | nothing new |
| S3 | `Gelfond power tower conjecture new result 2024 2025` | nothing new; 2310.06780 (2023) |
| S4 | `Schanuel's conjecture new unconditional case 2025 arXiv algebraic independence exponential` | 2611.11404, 2603.08365, 2504.14041, Zenodo 18371701 |
| S5 | `Roy criterion algebraic independence small transcendence degree 2025 Nguyen Ngoc Ai Van` | nothing after 2014 |
| S6 | `"e^e" OR "e^{e}" OR "e^π" OR "π^e" transcendence irrationality new result 2025 2026 arXiv` | nothing new; 2601.01019 (transcendence of $e$ only) |
| S7 | `proof algebraic independence of e and pi preprint 2025 2026` | 2606.17303; no claim |
| S8 | `"exponentially transcendental" OR "exponential transcendence" constant pi proof 2025` | nothing |
| S9 | `number not definable in real exponential field explicit constant o-minimal 2025 arXiv` | 2603.08365, 2302.01609; nothing on constants |
| S10 | `Damien Roy small value estimate Schanuel conjecture 2024 OR 2025 OR 2026 arXiv` | nothing after 2013 |
| S11 | `Ghidelli Roy criterion Schanuel conjecture equivalent small value estimates follow-up` | nothing new |
| S12 | `"Schanuel's conjecture" proof claimed preprint 2026` | Zenodo 18371701 only |
| S13 | `"x^x" algebraic transcendental x self-exponential numbers 2024 2025 arXiv Marques` | 2511.17414 |
| S14 | `exponential transcendence of a constant "not exponentially algebraic" number result` | nothing new |
| S15 | `"e and π are algebraically independent" proof preprint zenodo OR vixra OR researchgate` | no claim found |
| S16 | `irrationality of log π open problem` | ProofWiki, Lima, Waldschmidt notes; nothing new |
| S17 | `"pi^pi^pi^pi" integer open problem 2025 OR 2026` | *Scientific American* 2024-01-24; *Spektrum* 2024-01-12; OEIS A202955 |
| A1 | `abs:Schanuel` (100) | 40 hits from 2024 on; read: 2611.11404, 2610.27963, 2610.35409, 2611.41051 (conditional), 2603.03110 (conditional), 2502.02220, 2504.14041/14048, 2509.08700 |
| A2 | `abs:"algebraically independent" AND cat:math.NT` (100) | read: 2609.15294, 2611.02907, 2505.20957, 2512.14077 (Mahler method, not relevant), 2511.01849 and 2508.12123 (Shidlovskii, Gumbel constants, not relevant) |
| A3 | `abs:"exponential field"` (80) | 2612.01938, 2407.14840, 2405.01399, 2412.17557 |
| A4 | `abs:"exponentially algebraically closed" OR abs:"exponential-algebraic closedness" OR abs:"existential closedness"` | 2610.35409, 2610.27963, 2403.09304 |
| A5 | `abs:"pseudo-exponential" OR abs:"pseudoexponential" OR abs:Zilber` (80) | 2610.08071, 2504.00865, 2610.06518, 2409.12860, 2501.01176, 2608.08655; the rest are Zilber–Pink for Shimura or abelian varieties (no exp) |
| A6 | `abs:"power tower" OR abs:tetration OR abs:"iterated exponential"` (80) | only integer-base tetration and unrelated hits |
| A7 | `abs:"transcendence degree" AND cat:math.NT` (80) | 2506.01123 |
| A8 | `abs:"Gelfond" AND abs:criterion` | empty |
| A9 | `abs:"small value estimate" OR abs:"algebraic independence measure" OR abs:"criterion for algebraic independence"` | 2611.02907 only |
| A10 | `abs:"six exponentials" OR ...`; `abs:"six exponentials"` | no relevant hit |
| A11 | `abs:"exponentially transcendental"` | empty (possibly a query artefact) |
| A12 | `abs:"irrationality exponent"` (60) | 2612.06532, 2610.28079, 2611.30820, 2611.35134, 2611.39117, 2610.10192 (through a search), 2611.01711, others on $\zeta$ values |
| A13 | `abs:"log pi" OR abs:"logarithm of pi" OR ti:"log pi"` | no relevant hit |
| A14 | `abs:"transcendence measure"` | 2609.17641, 2605.30606, 2502.17992 |
| A15 | `abs:"Liouville numbers" AND abs:tower`; `abs:"linear forms in logarithms" AND abs:ineffective`; `ti:"Zilber-Pink" AND abs:transcendental`; `abs:"algebraic independence" AND abs:criterion` | empty, or no relevant hit |
| A16 | Author queries from 2024 on: `au:Kirby AND cat:math.LO`, `au:Zilber`, `au:Bays AND cat:math.LO`, `au:Aslanyan`, `au:Mantova`, `au:Gallinaro`, `au:Aquino`, `au:Fornasiero`, `au:Terzo`, `au:Eterovic` | adds 2510.26248, 2506.07550 (likely intersections in tori), 2605.22725, 2509.03160, 2509.24982; none bears |
| A17 | `abs:"exponentially algebraic"`; `abs:"exponential algebraicity"` | 2610.27963, 2510.26248 only |
| A18 | `au:Roy AND cat:math.NT`; `au:Ghidelli`; `au:Waldschmidt` (2024 on) | nothing on Roy's criterion. Waldschmidt 2610.39810 (survey of transcendence proofs, 2026-10-29): source grep for $\log\pi$ found nothing |
| A19 | `abs:"irrationality exponent" AND abs:pi`; `abs:"Liouville numbers" AND abs:transcendental AND abs:power` | empty (likely query artefacts; A12 covers the first) |
| A20 | first author batch with `au:Surname_Initial` (for example `au:Kirby_J`) | wrong format, unrelated hits; rerun as A16 |
| Z1 | zbMATH Open API: `ti:Schanuel py:2024-2026` (50) | 18 records: the arXiv items above, plus Ax–Schanuel functional results (Gao–Klingler 2024, Chiu 2025 and 2026, Papas 2026, Pila–Tsimerman 2026, Blázquez-Sanz–Casale–Freitag 2026, Kowalski 2024, Noguchi 2024), Laczkovich 2025, Pila 2025. All are functional or conditional, judging from their titles; none was opened |
| W1 | GitHub `openai/math`: the preprint list and the TeX of the $\mu(\pi)=2$ and abelian Zilber–Pink preprints | grep of 768 titles for transcendence, Schanuel, exponential and similar terms: only the two preprints above bear on this order |
| W2 | T. Tao, optimization constants page 7a | status quoted in row 7a |

## Draft line for `obstruction_log.jsonl` (the coordinator edits the log)

```json
{"date":"2026-12-07","round":9,"move":1,"order":"literature","kind":"kill","item":"2024-2026 literature sweep for a theorem H can feed with conclusion (SR), (SR+) or (SN), or a proved statement false in M1(N)","reason":"No F1/F2/F3 row. Every recent result found is about algebraic points or logarithms of algebraic numbers (Lindemann-Baker-Siegel class), about functions rather than values, conditional on Schanuel, a finiteness or measure statement, or true at pi whether or not H holds (mu(pi)=2 family). Massold 2506.01123 has no algebraicity hypothesis, but it never uses H, and on the 1x4 tower grid it gives only T>=1.","evidence":"LLM-audited (unrefereed)","report":"pitower/curriculum_memory/round9/move1/literature/report.md"}
```

## Checks run

- arXiv abstract pages fetched and read for every arXiv number in the table, including all nine leads. All nine exist.
- Full-text TeX sources fetched (each into its own scratch directory) and the named parts read for:
  - 2506.01123 (introduction and theorem statements);
  - 2611.11404 (§5 and the appendix);
  - 2510.04156 (the section on transcendence of logarithms);
  - 2504.00865 (theorem statements);
  - 2509.08700 (theorem statements);
  - the OpenAI $\mu(\pi)=2$ TeX (`main.tex`, `determinant.tex`, `conclusion.tex`);
  - the header of the OpenAI abelian Zilber–Pink TeX.
- Grep of the sources of 2504.14041, 2504.14048, 2509.08700, 2603.08365 and 2510.26248 for $\log\pi$, $\pi^\pi$, $e^{\pi^2}$, $e^e$ and exponentially transcendental numbers. Result: no relevant match. The only "$\log\pi$" strings in 2509.08700 are a logarithm of a projection map, not of the number $\pi$.
- Tao's page 7a fetched; status quoted.
- Publication dates of the *Scientific American* and *Spektrum.de* articles read from their page metadata.
- M1 truth values for rows 2a and 6a derived by hand from defect at most 1 (`LLM-audited (unrefereed)`).
- Tools: the scratchpad scripts `absget.sh` (abstract fetcher) and `axq.py` (arXiv API query) in the session scratchpad. They are not in the repository.

## Checks not run

- The proofs in Massold 2506.01123, D'Aquino–Eterović 2611.11404 and Klingler–Tayou 2504.00865 were not checked.
- `interpolation.tex` of the OpenAI preprint was not read.
- Full texts of the abstract-only rows were not read.
- Zenodo records 18371701 and 18520773 were unreachable (403); the ProofWiki page was unreachable.
- zbMATH Open was searched only by title for "Schanuel" (Z1). MathSciNet and journal tables of contents were not searched.
- Lean Zulip and GitHub code search were not searched.
- No transplant test was run (no candidate). No numerical check was run, and no Lean.
- Whether Massold 2506.01123 has appeared in a journal was not checked.
