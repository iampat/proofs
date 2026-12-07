# Referee report on the outside statement (Round 9, Move 2)

*Worker: Claude Opus 5.5, fresh context. Only repository input: `pitower/curriculum_memory/round9/move2/outside-statement/statement.md` (58 lines), read 2026-12-06 21:18 MST. No other repository file opened. First draft written about 21:28; this version 21:42. All mathematics in this report is `LLM-audited (unrefereed)`.*

## Verdict: REVISE

**Wrong claim (top, per the order's kill rule).** §1 says $\mathbb Q(V_4\cup e^{V_4})\subseteq\mathbb Q(i,\pi,\ell,v,u)$, in a paragraph marked "Checked by the Lean kernel". As written it is not proved, and it implies (B): $e^{V_4}$ contains $e^{\ell/2}=\sqrt\pi$, and if ${}^4\pi=N$ while $\pi,\ell,v,u$ were algebraically independent, then $\mathbb Q(i,\pi,\ell,v,u)$ would be a rational function field over $\mathbb Q(i)$ in which $\pi$ is not a square, so $\sqrt\pi\notin\mathbb Q(i,\pi,\ell,v,u)$. Hence the sentence, as written, gives (B), which §2 says has no known proof. So the prose cannot be what the kernel checked. The correct statement is "$\mathbb Q(V_4\cup e^{V_4})$ is algebraic over $\mathbb Q(\pi,\ell,v,u)$". It gives the same bound $\delta(V_4)\le4-\dim V_4$, so the conclusion of §1 stands and the fix (edit E1) does not change the mathematics.

**Theorem that bears on a question (top, per the kill rule).** Question 2 asks whether Proposition Q is known. [BK, §9.2, last paragraph] (opened, arXiv v3 source) says that any finitely generated partial exponential field with standard kernel can serve as the base, that the result $\mathbb M(F_{\mathrm{base}})$ is unique of size continuum, has counterexamples to the Schanuel property inside a finite-dimensional space and the Schanuel property over it, and that "one could conjecture that $\mathbb C_{\exp}$ is isomorphic to one of these". Together with [BK, Thm 8.2] (the axioms over a base) and [BK, §10] (countable closure property for $\mathbb C_{\exp}$), Proposition Q is that remark written out at the base $F_N$. Tested as a find: it is not one. It supports the correctness of Proposition Q and removes any appearance of novelty; it gives no information about ${}^4\pi$.

**Questions 1 and 3.** No known theorem answers either one that I could find (Task 3). The known conditional results of related shape go the other way (they conclude independence, not a relation).

**Question 2, second sentence.** As worded the answer is a trivial yes (Task 3), which is a wording defect, not a find.

**Pass condition.** The required edits below are rewordings, citations or deletions; none changes the mathematics. Three optional edits (E5, E11, the second wording of E10) add remarks of mine and are marked as such.

## Task 1. Restatement (ten lines)

1. Put $\ell=\log\pi$, $v=\pi^\pi$, $u=\pi^v$; then ${}^4\pi=e^{u\ell}$, and $i\pi,\ell,\pi\ell,v\ell,u\ell$ have exponentials $-1,\pi,v,u,{}^4\pi$.
2. If ${}^4\pi=N\in\mathbb Z$, the span $V_4$ of those five numbers has $\delta(V_4)\le4-\dim V_4$; Schanuel's conjecture (with $\dim V_4=5$) forbids this. Nothing unconditional is known.
3. (B): ${}^4\pi=N$ forces an algebraic relation among $\pi,\ell,v,u$; equivalently, their independence implies ${}^4\pi\notin\mathbb Z$.
4. A countable exponential field $K$ realises the tower with value $N$ and keeps $\pi_K,\ell_K,v_K,u_K$ independent, so a polynomial fact separating $\mathbb C$ from $K$ already proves (B).
5. Proposition Q: if ${}^4\pi=N$ then (a) the relation of (B) exists, or (b) a larger span has smaller predimension than $V_4$, or (c) $\mathbb C_{\exp}$ fails strong exponential-algebraic closedness, or (d) $\mathbb C_{\exp}$ with constants $i,\pi,\ell$ is isomorphic to the Bays–Kirby model $\mathbb M(F_N)$ over the partial exponential field the tower would generate.
6. Two analytic countermodels (the real super-root $t_N$; the map $e^{\alpha z}$) show that a proof must use $e^{i\pi}=-1$ and $\exp'(0)=1$.
7. Q1: is any theorem known that turns one algebraic value of $\exp$ at a point with transcendental coordinates into a further algebraic relation, the exponents being $\mathbb Q$-linearly independent?
8. Q2: is Proposition Q right and known; is any proved property of $\mathbb C_{\exp}$ false in a Bays–Kirby model over a base where Schanuel fails?
9. Q3: outside Nesterenko's modular family, is $\operatorname{trdeg}\mathbb Q(\pi,z,e^z)=2$ proved for any $z$ for which this degree is visibly at most 2?
10. No sentence stopped me. The one I could not read as written is the last clause of §4 (row 2.17).

## Task 2. Claims

Marks: correct, wrong, unclear.

| # | Place | Claim | Mark | Reason |
|---|---|---|---|---|
| 2.1 | Notation | Exponential field = ACF$_0$ with surjective $E$ | correct as a definition, non-standard | The usual definition is any field with a homomorphism $(K,+)\to(K^\times,\cdot)$; ACF$_0$ with surjective $E$ is Zilber's "ELA-field" ([BK, §9.1, axiom 1]) or BK's "full". Edit E2. |
| 2.2 | Notation | Schanuel's conjecture is $\delta\ge0$ for all finite-dimensional $V\subseteq\mathbb C$ | correct | Standard reformulation. |
| 2.3 | §1 | If ${}^4\pi=N$ then $\mathbb Q(V_4\cup e^{V_4})\subseteq\mathbb Q(i,\pi,\ell,v,u)$ | **wrong as written** (unproved; implies (B)) | $\sqrt\pi=e^{\ell/2}$; see the verdict. Edit E1. |
| 2.4 | §1 | $\dim V_4=5$ iff $1,\pi,v,u$ are $\mathbb Q$-linearly independent; with Schanuel on $V_4$ this gives ${}^4\pi\notin\mathbb Z$ | correct | $i\pi$ is imaginary, the rest real, $\ell\ne0$. The linear independence is itself open ($\pi^\pi$ is not known to be irrational) but follows from Schanuel on $\mathrm{span}(i\pi,\ell,\pi\ell)$ and $\mathrm{span}(i\pi,\ell,\pi\ell,v\ell)$. |
| 2.5 | §2 | (B) is equivalent to its contrapositive; independence of $\pi,\ell,v,u$ follows from Schanuel | correct | Two applications of Schanuel as in 2.4. Folklore; no citation given (Task 4). |
| 2.6 | §2 | Existence of $K$ with the listed properties | not rechecked | Marked Lean-checked; I could not see the Lean. The step "Schanuel for dimension at most 4, $\delta\ge-1$ everywhere" follows by submodularity from $\delta(D)=-1$, $D$ strong, and $\delta(W)\ge0$ for every proper $W\subsetneq D$. I only sketched the last (case split on the rank of the exponent map $W\to\mathbb Q^3$); it is not a full check. |
| 2.7 | §2 | Ideal of $(\pi_K,\ell_K,v_K,u_K,N)$ is $(X_5-N)$; a Boolean combination of polynomial equations true in $\mathbb C$ and false in $K$ proves (B) for that $N$ | correct | Truth of a polynomial equation at a point depends only on the point's ideal over $\mathbb Q$. |
| 2.8 | §2 | Height-2 form of (B) | correct | $\mathrm{span}(i\pi,\ell,\pi\ell)$ with exponentials $-1,\pi,\pi^\pi$. |
| 2.9 | §2 | A theorem excluding $\delta(V)=-1$ under the basis hypothesis gives both forms, independence of $e,\pi$ and transcendence of $\log\pi$; both open | correct, one remark | At $\mathbb Q+\mathbb Qi\pi$: $\operatorname{trdeg}(\pi,e)\ne1$ forces 2. At $\mathbb Qi\pi+\mathbb Q\ell$ the hypothesis needs $\ell/\pi\notin\overline{\mathbb Q}$, which is not known; but if $\ell/\pi\in\overline{\mathbb Q}$ then $\ell$ is transcendental anyway, so the conclusion holds by cases. The hypothesis is weaker than it reads: for $\dim V\ge2$ such a basis exists iff $\dim\overline{\mathbb Q}V\ge2$ (a $\mathbb Q$-space is not a finite union of proper subspaces). Openness: $e,\pi$ standard; $\log\pi$: even its irrationality is stated open in Waldschmidt, *Open Diophantine Problems* (arXiv math/0312440, source opened). Edit E5. |
| 2.10 | §3 | $\exists z\,E(z)=z$ holds in $\mathbb C$, fails in $K$ | correct; second part plausible | $e^z-z$ is entire of order 1 and not of the form $e^{az+b}P(z)$, so it has infinitely many zeros. In a free completion a fixed point would have to lie in $D$, excluded by independence. Not checked against the construction of $K$. |
| 2.11 | §3 | $F_N$ is a partial exponential field with standard kernel, $\delta(D)=-1$; [BK] build $\mathbb M(F_N)$, unique of size continuum, axioms [BK, Thm 8.2] include SEAC and CCP | correct | Kernel: $E(ai\pi_0+\ell_0(b+c\pi_0+dv_0+eu_0))=1$ forces $b=c=d=0$, then $e=0$ (as $N\ge2$, $N^e>0$), then $a\in2\mathbb Z$. $\Gamma(F_N)$ has rank 5 and contains all roots of unity, so $F_N$ is a finitely generated $\Gamma$-field, hence essentially finitary ([BK, Def. 3.21] by my count of the v3 source), which is the hypothesis of [BK, Thm 1.7]. Coherent root systems of $\pi_0,v_0,u_0$ are conjugate over $\overline{\mathbb Q}(\pi_0,\ell_0,v_0,u_0)$ by Kummer theory, so "any" is harmless. |
| 2.12 | §3 | Proposition Q and its sketch | correct as far as I can check | Not (a) and not (b) together are exactly "$F_N$ is a strong $\Gamma$-subfield of $\mathbb C$" in the sense of [BK, Def. in §4.2]; [BK, §8, remark after Thm 8.2] says axioms 2 and 3 hold iff the base is strong. Strongness also gives the full atomic diagram: an $x$ in the field of $F_N$, outside $V_4$, with $e^x$ in that field, would give $\delta=-2$. Not (c) is [BK, Thm 8.2, axiom 4] with $a$ enlarged by a basis of $V_4$ (axiom 4 asks independence over $\Gamma(F_{\mathrm{base}})\cup a$). CCP over $F_N$: [BK, §10] shows $\Gamma\mathrm{cl}=\Gamma\mathrm{cl}'$ in $\mathbb C$ and that $\Gamma\mathrm{cl}'$ of a countable set is countable; $\Gamma\mathrm{cl}$ relative to $F_N$ of a finite $X$ lies inside $\Gamma\mathrm{cl}'(F_N\cup X)$. Then [BK, Thm 1.7] gives (d). |
| 2.13 | §3 | Proved closedness results, and classical transcendence theorems that are Schanuel instances on spans not containing $D$, hold in $\mathbb M(F_N)$ | correct | For $V\not\supseteq D$: $\delta(V)\ge\delta(V\cap D)\ge0$ by submodularity and strongness of $D$; this uses $\delta(W)\ge0$ for proper $W\subsetneq D$, which I only sketched (row 2.6). Closedness results quoted in [BK, §10] (Marker, Mantova, Brownawell–Masser) follow from SEAC. |
| 2.14 | §4 | $t_N>1$ exists; agrees with $\pi$ to about $6.7\times10^{17}$ digits when $\lvert N-{}^4\pi\rvert<1$ | correct | ${}^4t$ is continuous and increasing on $[1,\infty)$ from 1. Float check: $\log_{10}{}^4\pi\approx6.6626\times10^{17}$ and $d\log({}^4t)/dt$ at $\pi\approx1.56\times10^{20}$, so $\lvert t_N-\pi\rvert<10^{-6.66\times10^{17}-20}$. |
| 2.15 | §4 | "so a proof must use $e^{i\pi}=-1$" | correct within $L$ | Strictly: a proof must use some property of $\pi$ that $t_N$ lacks; within $L$ that is (E1). Edit E7. |
| 2.16 | §4 | $e^{\alpha z}$ satisfies (E1)–(E3) with $p=t_N$, $\lambda=\log t_N/\alpha$; differs from $\exp$ only in $E'(0)$ | correct | Checked by substitution; holomorphic homomorphisms $\mathbb C\to\mathbb C^\times$ are exactly $e^{\alpha z}$. |
| 2.17 | §4 | "a change of rate on the real axis is absorbed into $\lambda$, so it must use the rate on the imaginary axis" | unclear | A holomorphic homomorphism has a single rate. My reading, which makes the clause true: for continuous homomorphisms $x+iy\mapsto e^{\beta x+i\gamma y}$, (E1)–(E3) hold with $p=t_N$ for every $\beta$ once $\gamma=\pi/t_N$. That is my interpretation only. Edit E8 deletes or rewords the clause. |
| 2.18 | Q1 parenthesis | Known analogues need an algebraic point with a differential or Mahler system, or modular structure | correct in substance | Schneider: algebraic $\tau$ with algebraic $j(\tau)$ is imaginary quadratic; Beukers: relations among E-function values at algebraic points lift to functional relations; Philippon and Adamczewski–Faverjon: the same for Mahler functions. Content from memory; papers not opened. |
| 2.19 | Q3 | Open for $z=1$ and $z=\log\pi$ | correct | $z=1$: $e,\pi$. $z=\log\pi$: independence of $\pi,\log\pi$; even irrationality of $\log\pi$ is open (2.9). |

**References.** Bibliographic data of all seven checked against Crossref, all exact: [AF] PLMS 115(1) 55–90 (2017); [BK] ANT 12(3) 493–549 (2018); [Beu] Ann. Math. 163(1) 369–379 (2006); [Nes] Sb. Math. 187(9) 1319–1348 (1996); [Phi] JLMS 92(3) 596–614 (2015); [Sch] Math. Ann. 113(1) 1–13 (1937); [Zil] APAL 132(1) 67–95 (2005). Only [BK] was opened. [BK] claims checked in the v3 source: Thm 1.4 ($\mathbb C_{\exp}\cong\mathbb B$ iff SC and SEAC), Thm 1.7 (uncountable categoricity over an essentially finitary base), Thm 8.2 (axioms 1–5 over a base), §9 and §9.2 ("Incorporating a counterexample to Schanuel's conjecture", closing paragraph on soft methods), §10 (the other axioms, CCP). Each says what the statement says. Theorem numbers were obtained by counting environments in the source, not from a compiled PDF.

## Task 3. Known theorems against the questions

**Q1. None found.** Candidates and why each fails:

- Brownawell (J. Number Theory 6 (1974) 22–31) and Waldschmidt (J. Number Theory 5 (1973) 191–202): one of $e^e,e^{e^2}$ is transcendental, and either $e,\pi$ are algebraically independent or $e^{\pi^2}$ is transcendental. Read in Waldschmidt, Hardy-Ramanujan J. 21 (1998) 27–34, html version (opened; formulas are images, the numbers $\pi,e,e^{\pi^2}$ read from the abstract). The originals were not opened. This is a related shape: an algebraic value of $\exp$ at a transcendental point ($\pi^2$) combined with small transcendence degree gives a contradiction. Its conclusion is independence, the opposite of a relation.
- Six exponentials theorem, and Roy's strong form. They turn algebraic values at arbitrary points into a linear dependence among the $x_i$ or $y_j$. Q1 assumes independent exponents, and $V_4$ carries only two algebraic values ($-1$ and $N$), so they do not apply.
- Gelfond (1949): algebraic independence of $\alpha^\beta,\alpha^{\beta^2}$ for cubic $\beta$ (credited to Gelfond in the Waldschmidt 1998 page). These need algebraic $\alpha,\beta$. From memory; not opened.
- Ax's theorem (function fields), and the Carlitz/Drinfeld results of Papanikolas and Chang–Yu. Ax's theorem is functional only. The Drinfeld results are at algebraic points. Neither applies. From memory; not opened.
- Bays–Kirby–Wilkie, *A Schanuel property for exponentially transcendental powers* (BLMS 2010). It is unconditional, but only for an exponentially transcendental exponent, while every number in the tower lies in $\mathrm{ecl}(\emptyset)$. Search hit only; not opened.

My observation (LLM-audited): the hypothesis-and-conclusion shape of (B) is the reverse of every conditional result above. Those assume algebraic values and small transcendence degree and reach a contradiction. (B) assumes an algebraic value and full transcendence degree and asks for a contradiction. Under ${}^4\pi=N$, any theorem of the known shape yields a lower bound $\operatorname{trdeg}\mathbb Q(\pi,\ell,v,u)\ge k$, and none with $k\le4$ implies (B). The question could say this; it would help a reader see what is being asked (edit E11).

**Q2.**
- *Correctness:* as far as I can check, Proposition Q is correct (rows 2.11–2.12).
- *Is it known:* in substance yes. See the verdict: [BK, §9.2, closing paragraph], plus [BK, Thm 8.2] and the CCP in [BK, §10]. It is not stated there as a proposition, so the honest wording is "an instance of [BK, §9.2] written out".
- *Second sentence:* as worded, the answer is a trivial yes. Take the base $\mathrm{span}_\mathbb Q(\tau,1)$ with $\tau/m\mapsto\omega_m$ and $E(1/m)=2^{1/m}$. It is finitely generated with standard kernel, so allowed by [BK, §9.2], and $\delta(\mathbb Q\cdot1)=-1$. Its model satisfies "$E(1)$ is algebraic", which Hermite's theorem refutes in $\mathbb C_{\exp}$. The question must restrict the base (edit E10). I found no proved property of $\mathbb C_{\exp}$ that fails in $\mathbb M(F_N)$ itself; searches turned up nothing on this.

**Q3. None found.**
- Nesterenko (1996) gives $\pi$ and $e^{\pi\sqrt n}$ independent: the modular (CM) family, which the question excludes.
- Chudnovsky's $\pi,\Gamma(1/4)$ involves no exponential value of the required form.
- Brownawell–Waldschmidt gives the case $z=1$ only under the hypothesis that $e^{\pi^2}$ is algebraic.
- Gelfond's cubic result with $\alpha=-1$ gives rank 3, not rank 2 with defect 0.
- Searches for other proved pairs $(\pi,e^z)$ found none. This is limited to web searches, without MathSciNet or zbMATH.

## Task 4. What a specialist would object to

1. **Reads as new.** Proposition Q is presented as a proposition with a sketch. It is [BK, §9.2]'s closing remark made explicit. Say so before stating it, not only in Q2.
2. **Non-standard terms.**
   - "exponential field" (2.1);
   - "free model": the standard term is Kirby's free completion, see J. Kirby, *Finitely presented exponential fields*, Algebra Number Theory 7 (2013); search hit, not opened;
   - "the bridge";
   - "defect-0 statement at rank 2": say "a case of Schanuel's conjecture with $n=2$ and equality";
   - "principal values on the algebraic part": define the algebraic part as $\mathrm{span}(i\pi_0,u_0\ell_0)$;
   - "tuples of length at most 4" against a $\delta$ defined on subspaces.
3. **Wrong containment** in §1 under a kernel mark (2.3).
4. **Folklore to cite.**
   - That Schanuel's conjecture implies the independence of $\pi,\log\pi,\pi^\pi,{}^3\pi$, and hence ${}^4\pi\notin\mathbb Z$.
   - That ${}^4\pi\in\mathbb Z$ is open.
   - That $\pi^\pi$ is not known to be irrational, and $\log\pi$ not known to be irrational (for the latter, Waldschmidt, *Open Diophantine Problems*, Moscow Math. J. 4 (2004)).
   - Lang, *Introduction to Transcendental Numbers* (1966), for the conjecture.
5. **(c) introduced by a colon** after "not strongly exponentially-algebraically closed", which reads as a definition. It is [BK, Thm 8.2, axiom 4] for the trivial base (equivalently [BK, §9.1, axiom 4]). Cite it as such, and say $W$ is defined over $\mathbb C$ and $a$ is from $\mathbb C$.
6. **The "Checked by the Lean kernel" marks.** On statements about exponential fields, a referee will ask what was formalised: which definitions, and which Mathlib objects stand for "exponential field", "$\delta$", "countable". In a text for outside readers, either name the declarations or replace the mark by "formally verified (details on request)".
7. **The two analytic constraints** are standard heuristics. Present them as remarks, not claims.

## Numbered edits

None of these changes the mathematics. E1–E4, E6–E9 and E12 are required. E5, E11 and the second wording in E10 are optional: each adds a remark of mine to the statement, so the authors should adopt them only if they check them.

1. **E1 (§1).** Replace "$\mathbb Q(V_4\cup e^{V_4})\subseteq\mathbb Q(i,\pi,\ell,v,u)$" by "$\mathbb Q(V_4\cup e^{V_4})$ is algebraic over $\mathbb Q(\pi,\ell,v,u)$". Recheck that the Lean statement is this one.
2. **E2 (Notation).** "We use exponential field to mean a full one (an ELA-field in Zilber's terms): an algebraically closed field of characteristic 0 with a surjective homomorphism ..."
3. **E3 (§3, before Proposition Q).** Add: "The following is the instance at $F_N$ of the closing remark of [BK, §9.2], using [BK, Theorems 1.7 and 8.2] and [BK, §10]."
4. **E4 (§3, item (c)).** Replace the colon by "in the form of [BK, Thm 8.2, axiom 4]:" and add "defined over $\mathbb C$" after "$W$", and "from $\mathbb C$" after "$a$".
5. **E5 (§2).** After the basis hypothesis add: "(for $\dim V\ge2$ this says only that $\overline{\mathbb Q}V$ has dimension at least 2)".
6. **E6 (§2, "A free model").** Say "the free completion of $F_N$ in the sense of Kirby" if that is the construction used, and cite Kirby (2013). Replace "tuples of length at most 4" by "subspaces of dimension at most 4".
7. **E7 (§4).** "so a proof must use a property of $\pi$ that $t_N$ lacks; in $L$, that is (E1)."
8. **E8 (§4).** Delete the clause "as a change of rate on the real axis is absorbed into $\lambda$, it must use the rate on the imaginary axis", or replace it by "(the normalisation of the period against the derivative)". Add no new countermodel.
9. **E9 (§1–§2).** Cite the folklore of Task 4, item 4. Sources located: Lang (1966) for the conjecture, Waldschmidt (2004) for $\log\pi$. No source located for "${}^4\pi\in\mathbb Z$ is open" or for "$\pi^\pi$ is not known to be irrational"; the authors should supply one or state these as their own remarks.
10. **E10 (Q2).** Replace "over a base with a failure of Schanuel's inequality" by "$\mathbb M(F_N)$ for some $N\ge2$". Alternatively: "over a base whose atomic diagram is consistent with every proved transcendence result; note that over a base with $E(1)$ algebraic, Hermite's theorem already separates".
11. **E11 (Q1).** Add one sentence: "Known conditional results (Gelfond, Brownawell, Waldschmidt) conclude independence from algebraic values and small transcendence degree; we ask for the reverse shape."
12. **E12 (§3, definition of $F_N$).** Define "the algebraic part" as $\mathrm{span}_\mathbb Q(i\pi_0,u_0\ell_0)$.

## Checks run and checks not run

**Run**
- Read `statement.md` in full. No other repository file opened.
- [BK] arXiv v3 LaTeX source downloaded to a scratch directory and read:
  - §1 (theorem list);
  - §3 (definitions of $\Gamma$-field, finitely generated, essentially finitary);
  - §4.1–4.2 (predimension, strong extensions);
  - §4.3 (pregeometry, $\Gamma\mathrm{cl}$ relative to the base);
  - §8 in full (Thm 8.2, Lemma 8.3, proofs);
  - §9.1–9.2 in full;
  - §10 in full (predimension, closedness results, CCP proof).
- Crossref metadata for the seven references, and for Brownawell 1974 and Waldschmidt 1973: all match.
- Waldschmidt, Hardy-Ramanujan J. 21 (1998), html: text read; formulas are images.
- Waldschmidt, *Open Diophantine Problems*, arXiv source: grepped for $\log\pi$ and $e^{\pi^2}$.
- Float numerics for the digit count and for $d\log({}^4t)/dt$ at $\pi$.
- Hand checks:
  - $\dim V_4$ criterion;
  - kernel and $\delta(D)$ of $F_N$;
  - (E1)–(E3) for $e^{\alpha z}$;
  - not (a) plus not (b) equals strongness;
  - the Hermite counterexample to Q2 as worded;
  - the basis-hypothesis equivalence in 2.9.
- Web searches, mathematical terms only, on:
  - Brownawell–Waldschmidt;
  - independence with $\pi$ beyond Nesterenko;
  - Schanuel and the $\pi$ tower;
  - status of $\log\pi$ and $\pi^\pi$;
  - Bays–Kirby models over non-Schanuel bases;
  - conditional results producing relations.

**Not run**
- None of the three "Checked by the Lean kernel" marks verified: no Lean, by instruction.
- Existence and properties of $K$ not rechecked. $\delta(W)\ge0$ for proper $W\subsetneq D$ only sketched.
- [AF], [Beu], [Nes], [Phi], [Sch], [Zil] not opened (metadata only). Row 2.18 and Q1's parenthetical rest on memory, as does row 2.4's remark that $\pi^\pi$ is not known to be irrational.
- Brownawell 1974 and Waldschmidt 1973 not opened; the exact hypotheses of their main theorem not checked.
- Gelfond 1949, Ax, Papanikolas, Chang–Yu, Bays–Kirby–Wilkie and Kirby 2013 not opened.
- [BK] §5–7 (amalgamation, categoricity proofs) not read; I relied on the statement of Thm 1.7. Did not check that the published ANT version keeps the v3 numbering.
- No MathSciNet or zbMATH search. Every "none found" above is limited to web searches.
