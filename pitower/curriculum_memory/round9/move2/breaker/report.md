# Round 9, Move 2, order `breaker`: report

Worker: Claude Opus 5.5. Started 2026-12-07T03:21Z (UTC, `date -u`). Skeleton at 03:31Z; full text from 03:46Z; §5.3 computation added at 03:51Z; review fixes (Lean root data read, digit step by two methods, Niven decoy at height 1, definable completeness) at 03:57Z. Status: all five tasks done. Time box ends 05:51Z.

Every mathematical claim below is `LLM-audited (unrefereed)` unless a line names a Lean declaration or a certified computation. "BK" is M. Bays and J. Kirby, "Pseudo-exponential maps, variants, and quasiminimality", arXiv:1512.04262v3, read in its TeX source today (files and theorem labels are cited; theorem numbers follow the source's counter, which numbers theorems, conjectures and definitions together within a section).

## Top of report (breaks, corrections, surprises)

No claim is `KILLED`. Three wounds and two literal triggers:

1. **Branch (c) is not "no solution". (Wound to the stated reason; the claim survives with a stronger one.)** Axiom 4 of BK Theorem 8.2 (`GCFaxiomatization.tex`, label `main theorem`) asks for a solution that is $\mathbb{Q}$-linearly independent over $\Gamma(F_{\mathrm{base}})$ and a finite tuple. Its failure, branch (c), splits into (c1) "some free rotund system has no solution" and (c2) "every solution of some free rotund system satisfies a $\mathbb{Q}$-linear relation over a finite-dimensional space". The reason given in decision §2.3 ("I know no method that proves a rotund system has no solution") covers only (c1). The upgrade from plain to strong closedness in BK holds only over a $\Gamma$-closed base (BK §10, Definition `GSGC defn` and the corollaries after it), and the tower base is not $\Gamma$-closed in $\mathbb{C}$. **The stronger reason:** in $\mathbb{C}$, branch (c) is equivalent to "$\mathbb{C}_{\exp}$ is not strongly exponentially-algebraically closed" (axiom 4 of BK's Theorem in §9.1, `examples.tex`). That statement mentions neither H nor the tower. So H can feed (c) only through a refutation of Zilber's strong closedness for $\mathbb{C}$ itself. For one variable, (c2) is excluded unconditionally by Mantova 2016, Theorem 1.2 with the Zannier appendix (statement read in the TeX source). Details §1.3.
2. **"Once normalisation and holomorphy are stated, the structure is $(\mathbb{C}, \exp, \mathbb{R})$ itself" (decision §2.4) is false for the local first-order form without definable completeness.** A structure built on an ultrapower satisfies $\tau_N$, the $\varepsilon$–$\delta$ form of $E'(0) = 1$, complex differentiability with $E' = E$ in $\varepsilon$–$\delta$ form, conjugation, and "$E$ maps the reals increasingly onto the positive reals"; at standard scale it is $E_{(\alpha)}$. What it lacks is definable completeness (the mean value theorem fails for the definable $E(x) - 1 - x$), and with it every uniform form of the normalisation. With definable completeness, or with the uniform first-order form $|E(z) - 1 - z| \le |z|^2$ for $|z| \le 1$, the sentence is right up to standard part. Details §3.1. The conclusion of §2.4 (on the analytic side, decoys test proofs, not sentences) survives.
3. **Proposition N's clause "it must use the kernel point, the normalisation and integrality exactly as a proof of the target must" is too strong.** A certified evaluation of ${}^4\pi$ proves "H implies $N \in S$" with $S$ the set of integers in a computed interval, a proper set of integers. That proof uses the exact point and the normalisation but not integrality: it runs at $y = {}^4\pi$. The clause holds only for sets $S$ that exclude the integers adjacent to ${}^4\pi$. Proposition N's main claim (no proved theorem gives a set $S$ that a computation can exclude) stands. Details §5.2.
4. **Literal trigger "a known proof that passes a test without the ingredient": fires, resolved.** Niven's proof that $\pi$ is irrational does not run under $E_b$, yet uses no complex differentiability. For a continuous homomorphism that agrees with $\exp$ on $\mathbb{R}$, holomorphy is equivalent to speed 1 on the imaginary axis, which Niven does use ($\sin'' = -\sin$). So the $E_b$ test is a test of holomorphy in that equivalent form; the label needs that gloss, not a change (§3.3, §4).
5. **Literal trigger "a property of $N$ derived from H": fires trivially, does not bear.** Under H, $N$ lies in the interval fixed by computed digits of ${}^4\pi$, and $N$ is not $m^k$ for any $2 \le m \le 1000$ (L10 Generation B §3.4, one method; re-checked here by two methods, §5.3). Both are top-digit properties; at the scale of $N$ they cannot tell $N$ from $N \pm 1$, and the sets they exclude contain no integer near ${}^4\pi$. At bases 2 and 3 they conclude nothing false.

Corrections without a wound:

- **Root data (Proposition Q step 1).** $\sqrt N \in \mathbb{Q}^{\mathrm{ab}}$ for every integer $N$ (Kronecker–Weber), so the sign of the chosen square root of $N$, relative to the chosen roots of unity, is an isomorphism invariant of the base; so is the choice $\omega_4 = \pm i$ relative to the named $i$. L8 Generation B §1.1 lets these be chosen freely. With a non-principal choice, the existential sentence $\exists z\,(z + z = ip \wedge E(z) = i)$ is true in $\mathbb{C}$ and false in the model, and (d) fails for a trivial reason. The addendum's "root data of M1" (principal values) is required, and any written statement of $\mathbb{M}_N$ must say so.
- **The complement of axiom 2 needs (b) to fail.** Axiom 2 of BK Theorem 8.2 asks for the full atomic diagram of the base, including negated atoms: no point of the graph of $\exp$ inside the base field other than those of $\Gamma(F_{\mathrm{base}})$. That follows from "not (b)", not from "not (a)". Step 1 of the proof sketch should cite both.
- **Open points of the addendum, settled from the source.** (i) The uniqueness theorem needs the strong (linear-independence) form of closedness, and plain closedness does not substitute over the tower base. (ii) Axiom 5 holds in $\mathbb{C}$ in the relative form, given that (b) fails (BK Lemma `CCP for Gcl'` and Proposition `Gcl=Gcl'`, whose proofs do not use the base). (iii) The positive control passes: with the standard base the argument returns BK Theorem 1.4 (`SC + SEAC` in `intro.tex`).

## Verdicts

| Claim | Verdict | Basis |
|---|---|---|
| Proposition Q (derivation) | `ALIVE` (one breaker) | No step fails (§1.1 to §1.4). Corrected statement in §1.5: (c) becomes "$\mathbb{C}_{\exp}$ is not strongly exponentially-algebraically closed", and $\mathbb{M}_N$ must carry principal root data |
| Branch (c) is no route | `WOUNDED` (reason), conclusion stands | The stated reason addresses only "no solution". The claim holds because (c) is equivalent to a failure of Zilber's strong closedness for $\mathbb{C}$, which does not mention H (§1.3) |
| The four tests of §2.4 | `WOUNDED` (one sentence), tests stand | The tests are valid and independent (§3.2). The sentence "once normalisation and holomorphy are stated, the structure is $(\mathbb{C}, \exp, \mathbb{R})$ itself" fails for the local form without definable completeness; it holds with definable completeness or the uniform form (§3.1). Two label precisions (§3.3) |
| Proposition N | `WOUNDED` (one clause of the addendum's wording), main claim stands | §5.2. The Move 1 definition of (SN) is not affected |
| Ruling "no partial hit" | `ALIVE` (one breaker) | Gelfond's criterion and Roy 2013 cannot be fed with H plus the kernel point (§5.1) |

Pass condition of the order ("no claim is `KILLED`"): met.

## 1. Task 1: Proposition Q on paper

### 1.1 What BK's uniqueness theorem asks (source read today)

BK Theorem 8.2 (`GCFaxiomatization.tex`, label `main theorem`): an $L_{F_{\mathrm{base}}}$-structure $F$ is in the quasiminimal class of $M(F_{\mathrm{base}})$ if and only if

1. $F$ is algebraically closed and $\Gamma(F)$ has surjective projections (for EXP: $E$ is a surjective homomorphism);
2. $F$ satisfies the full atomic diagram of $F_{\mathrm{base}}$, and $\ker_i(F) = \ker_i(F_{\mathrm{base}})$;
3. $\delta(x/F_{\mathrm{base}}) := \mathrm{td}(x/F_{\mathrm{base}}) - \mathrm{ldim}_\mathbb{Q}(x/\Gamma(F_{\mathrm{base}})) \ge 0$ for all tuples $x$ from $\Gamma(F)$;
4. strong $\Gamma$-closedness: for every free rotund irreducible $V \subseteq G^n$ of dimension $n$ defined over $F$ and every finite tuple $a$ from $\Gamma(F)$, some $b \in V(F) \cap \Gamma(F)^n$ is $\mathbb{Q}$-linearly independent over $\Gamma(F_{\mathrm{base}}) \cup a$;
5. for each finite $X$, $\Gamma\mathrm{cl}^F(X)$ is countable.

BK Theorem 1.7 (`intro.tex`, label `main Gamma theorem`): for an essentially finitary base of type EXP, these axioms are uncountably categorical. So the model of cardinality continuum, $\mathbb{M}(F_{\mathrm{base}})$, is unique up to isomorphism over $F_{\mathrm{base}}$ (the language names every element of the base, so the isomorphism fixes $i$, $p$, $\lambda$).

BK also state the use Proposition Q makes of it. `examples.tex` §9.2 ("Incorporating a counterexample to Schanuel's conjecture"), last paragraph: any finitely generated partial exponential field with standard kernel can serve as base, giving "counterexamples to the Schanuel property within a finite-dimensional $\mathbb{Q}$-vector space, but with the Schanuel property holding over that vector space. … One could conjecture that $\mathbb{C}_{\exp}$ is isomorphic to one of these. … soft methods which ignore transcendental number theory and analytic considerations cannot hope to work."

Not re-checked: that the tower base meets BK's standing hypotheses (essentially finitary, type EXP, good bases). That rests on L8 Generation B §1.2.

### 1.2 Step 1: does "not (a)" give the base, with $i$ and the root data?

- **Dimension.** If $\pi, \ell, v, u$ are algebraically independent, then $i\pi, \ell, \pi\ell, v\ell, u\ell$ are $\mathbb{Q}$-linearly independent: a relation $c_0 i\pi + \ell(c_1 + c_2\pi + c_3 v + c_4 u) = 0$ is a non-zero polynomial relation over $\mathbb{Q}(i)$ unless all $c_j = 0$, and independence over $\mathbb{Q}$ is independence over $\overline{\mathbb{Q}}$. So $\dim_\mathbb{Q} D_0^\mathbb{C} = 5$ and $V_4 = D_0$.
- **Values.** Under H, $u\ell$ is real with $e^{u\ell} = N$, so $u\ell = \log N$ and $e^{q u\ell} = N^q$ (positive real root). Also $e^{q i\pi} = e^{q\pi i}$. The graph of $\exp$ on $D_0^\mathbb{C}$ is $c_0 i\pi + \ldots \mapsto e^{c_0\pi i}\pi^{c_1}v^{c_2}u^{c_3}N^{c_4}$ with positive real roots of $\pi, v, u, N$.
- **Isomorphism of fields.** The base field is $L_0(\ell, \pi^{1/\infty}, v^{1/\infty}, u^{1/\infty})$ with $L_0 = \mathbb{Q}^{\mathrm{ab}}(N^{1/\infty})$. M1 is a subfield of $\mathbb{C}$ whose algebraic data are the same complex numbers, so the identity on $L_0$ is forced and correct. Lean lines read today (reading only, no Lean run): `qRoot q = Complex.exp (q * Real.pi * Complex.I)` (`ExponentialFieldBarrier.lean:620`, with the real $\pi$, not $\pi_K$); `qPow w q = Complex.exp (q * Complex.log w)` (line 565, principal logarithm, so $N^q$ is the positive real root for $N \ge 2$); `towerY` (`HeightUniformBarrierAndNivenExp.lean:704`: $y_0 = $ `Complex.I` $\cdot\,\pi_K$, last point $w_3\ell$); `towerEv` (line 711: values $-1$ at $y_0$ and $N$ at the last point); `exists_tower_seed` (line 1487; factors `U` at lines 1527 to 1531: `qRootUnit` on the $y_0$ coordinate, `qPowUnit (towerEv N gen j)` on the others). So in M1, $E(y_0/2) = e^{\pi i/2} = $ `Complex.I` $= i_K$ (that is, $\omega_4 = i$) and $E(q\,w_3\ell) = N^q > 0$: principal data, as the Move 1 breaker reported. Over $L_0(\ell, \pi, v, u)$ (purely transcendental, with $L_0$ containing all roots of unity) the Galois group of the extension by all roots of $\pi, v, u$ is $\hat{\mathbb{Z}}^3$, acting simply transitively on triples of coherent root systems. So any two choices for the transcendental generators give isomorphic fields. Step 1 holds.
- **Where it can fail.** Only in the algebraic data. For every integer $N$, $\sqrt N \in \mathbb{Q}(\zeta_{4N}) \subseteq \mathbb{Q}^{\mathrm{ab}}$. Its sign relative to the roots of unity, and $\omega_4 = \pm i$ relative to the named $i$, are invariants. L8 Generation B §1.1 ("choose coherent division sequences") does not fix them. With $\omega_4 = -i$, the sentence $\exists z\,(z + z = ip \wedge E(z) = i)$ separates. With $N_2 = -\sqrt N$ and principal roots of unity, an existential sentence stating $E(z)$ for $2z = \lambda E(E(p\lambda)\lambda)$ equal to the explicit cyclotomic expression for $\sqrt N$ separates. So $\mathbb{M}_N$ must be built over the principal root data; the addendum's table already says "the root data of M1".
- **Could the complex base differ in a way H does not exclude?** Not as a field with its graph on $D_0$. It can differ in its *negative* diagram: a point $(x, e^x)$ with $x$ in the base field but outside $D_0$ and $e^x$ in the base field. Then $\delta((x, e^x)/F_{\mathrm{base}}) = 0 - 1 < 0$, which is (b). So axiom 2 needs "not (a)" and "not (b)" together. No new case.

### 1.3 Steps 2 and 3, and branch (c)

- **Axiom 1.** $\mathbb{C}$ is algebraically closed and $\exp$ is surjective. **Kernels.** $\ker_1 = 2\pi i\mathbb{Z}$, which lies in $D_0$ and equals the kernel of the base given "not (a)"; $\ker_2 = \{1\}$. Holds.
- **Form of (b).** For $V \supseteq D_0$ finite-dimensional: the base field is algebraic over $\mathbb{Q}(D_0 \cup \exp D_0)$ (division points are roots), so $\mathrm{td}(V \cup e^V) = 4 + \mathrm{td}(V \cup e^V / F_{\mathrm{base}})$ and $\delta(V) = \delta(D_0) + \delta(V/F_{\mathrm{base}})$. For a tuple not containing $D_0$, $\delta(x/F_{\mathrm{base}}) = \delta((\mathrm{span}\,x + D_0)/F_{\mathrm{base}})$. So "the base is not strong" is exactly "some finite-dimensional $V \supseteq V_4$ has $\delta(V) < \delta(V_4)$". The form in the addendum is right; under H and "not (a)", $\delta(V_4) = -1$ and (b) says defect at least 2.
- **Axiom 5, relative form.** BK define $\Gamma\mathrm{cl}^F$ only when $F$ strongly extends the base (`pregeometry.tex`, first line of the subsection), so this step is conditional on "not (b)", which the sketch assumes. Given that: a $\Gamma$-subfield $A$ of $\mathbb{C}$ is closed in BK's predimension sense if and only if it is closed under isolated points of $V \cap \Gamma^n$ (Proposition `Gcl=Gcl'`; its proof uses only $\delta(\cdot/A)$ and never the base). The tower values are isolated points of a system over $\mathbb{Q}$ (for instance $y_1 = -1$, $x_1^2 + y_2^2 = 0$, $x_3 = x_2y_2$, $x_4 = x_2y_3$, $x_5 = x_2y_4$, whose solution set in $\Gamma^5$ is discrete), so $F_{\mathrm{base}} \subseteq \Gamma\mathrm{cl}'(\emptyset)$. Hence $\Gamma\mathrm{cl}^\mathbb{C}(X) = \Gamma\mathrm{cl}'(X)$, countable for finite $X$ (Lemma `CCP for Gcl'`). Holds.
- **Axiom 3** is "not (b)". Holds by assumption.
- **Axiom 4 and branch (c).**
  - *Translation.* In $\mathbb{C}$, $\Gamma$ is the graph of $\exp$, a $\mathbb{Q}$-vector space isomorphic to $(\mathbb{C}, +)$ by the first projection, and $\Gamma(F_{\mathrm{base}})$ is the $\mathbb{Q}$-span of the five graph points of the tower. So axiom 4 over the tower base says: for every free rotund $V$ of dimension $n$ and every finite set $A \subseteq \mathbb{C}$, some solution $x$ of $(x, e^x) \in V$ has no non-zero $\mathbb{Q}$-combination in $D_0 + \mathrm{span}_\mathbb{Q} A$. Absorbing the five generators of $D_0$ into $A$, this is exactly axiom 4 of BK's Theorem in §9.1 (`examples.tex`, "Strong exponential-algebraic closedness", with $\mathbb{Q}$-linear independence over a finite tuple).
  - *Consequence.* **(c) holds if and only if $\mathbb{C}_{\exp}$ is not strongly exponentially-algebraically closed in BK's sense.** The tower and H do not enter. In particular Proposition Q can be stated with (c) replaced by that sentence (§1.5).
  - *(c) is not "no solution at all".* It is (c1) or (c2) of the top section. Neither is excluded by existence theorems: existence (BK's "$\Gamma$-closedness", Definition `G-closed defn`) is weaker than axiom 4, and BK prove the two agree only over a $\Gamma$-closed base ("generic" closedness, §10, Definition `GSGC defn` and Proposition `GSGC implies GGC`; the intro, `intro.tex` before Theorem 1.9, says the difference "disappears if we consider the generic version, meaning relative to a closed base"). The tower base is not $\Gamma$-closed in $\mathbb{C}$: a fixed point $z$ of $\exp$ outside $D_0$ (every fixed point, given "not (a)", by the seed argument of the Move 1 breaker §1.3 with the $N$ coefficient included) has $\delta((z, e^z)/F_{\mathrm{base}}) \le 0$.
  - *Answer to the order's question* ("if (b) fails, is (c) no solution at all?"): no. If (b) fails, a solution that *is* linearly independent over the base and $a$ is generic (BK Lemma `SGClosed lemma`, first half). Solutions that are linearly dependent do not count, so (c) can hold while solutions exist.
  - *One variable is closed.* Mantova, "Polynomial exponential equations and Zilber's conjecture", Bull. LMS 48 (2016), arXiv:1402.0685, Theorem 1.2 (label `thm:finite`, read in the TeX source today): for irreducible $p \in \mathbb{C}[x, y]$ depending on both variables and $\mathbb{Q}$-linearly independent $b \in \mathbb{C}^l$, $p(x \cdot b, \exp(x \cdot b)) = 0$ has finitely many solutions $x \in \mathbb{Q}^l$; the appendix with Zannier proves it unconditionally from Baker's theorem (I read the statement and the sentence saying so, not the appendix proof). With Marker's infinitely many solutions, axiom 4 holds in $\mathbb{C}$ for $n = 1$. So (c) needs $n \ge 2$.

### 1.4 Step 4 and the positive control

- **Step 4.** If axioms 1 to 5 hold, $\mathbb{C}$ (cardinality continuum) is in the class, which is uncountably categorical (BK Theorem 1.7), so it is isomorphic over the base to $\mathbb{M}(F_N)$. Every sentence of $L$, and of $L_{\omega_1,\omega}(Q)$, then has the same truth value in both. Holds.
- **Positive control.** Standard base $\mathbb{Q}^{\mathrm{ab}}(\tau)$, kernel $\tau\mathbb{Z}$ (`examples.tex` §9.1), no H. (a) is empty (the standard base embeds with $\tau = 2\pi i$, uniquely once $i$ is named). (b) becomes "some $V$ has $\delta(V + \mathbb{Q}i\pi) < 0$", which is the failure of Schanuel's conjecture (adding $i\pi$ raises $\dim$ by one and $\mathrm{td}$ by at most one, so $\delta(V + \mathbb{Q}i\pi) \le \delta(V)$). (c) is the failure of strong closedness. CCP holds (BK Theorem 1.8). So the argument returns "Schanuel and strong closedness imply $\mathbb{C}_{\exp} \cong \mathbb{B}$", one direction of BK Theorem 1.4 (`intro.tex`, label `SC + SEAC`). The control passes.

### 1.5 Corrected statement

Fix $N \ge 2$ and suppose H. Then at least one of:

- **(a)** $\pi, \log\pi, \pi^\pi, {}^3\pi$ are algebraically dependent;
- **(b)** some finite-dimensional $V \supseteq V_4$ has $\delta(V) < \delta(V_4)$;
- **(c$'$)** $\mathbb{C}_{\exp}$ is not strongly exponentially-algebraically closed (axiom 4 of BK's Theorem in §9.1; by Mantova 2016 the failure needs $n \ge 2$);
- **(d)** $(\mathbb{C}, \exp; i, \pi, \log\pi) \cong \mathbb{M}(F_N)$, where $F_N$ is built with the principal root data ($\omega_m = e^{2\pi i/m}$ relative to the named $i$, $N_m$ the positive real root).

(a) and (c$'$) do not mention $N$. So a proved sentence of $L$ that is true in $\mathbb{C}$ and false in $\mathbb{M}(F_N)$ for every $N \ge 2$ gives: the target, or $\neg\mathrm{AI}_4$, or (b) for some $N$, or a failure of Zilber's strong closedness. A remark for the coordinator, not a break: such a find gives the target conditionally on $\mathrm{AI}_4$, "not (b)" and strong closedness. R does not imply "not (b)" or "not (c$'$)", so that conditional statement would not move the distance as `CLAUDE.md` §6 defines it; it would be a new reduction beside R, not under it.

### 1.6 The candidate system the order asks for

- **For (c1), existence.** Proved classes, as far as I know: $n = 1$ (Marker; Mantova 2016); additive projection dominant (Brownawell–Masser, cited in BK `analyticcomparison.tex`; Aslanyan–Kirby–Mantova, from memory); two complex variables (Mantova–Masser, arXiv:2303.05592, abstract read today: "settle completely the problem of solving polynomial-exponential equations in two complex variables"); raising to powers, $L \times W$ (Gallinaro, as described in the abstract of arXiv:2409.12860). A system outside all of these, over the tower field: $n = 3$, $V = S \times W$ with $S = \{x_3 = x_1x_2\} \subseteq \mathbb{G}_a^3$ (the shape of $\pi\ell$ in the tower) and $W = \{y_1 + y_2 = 1,\ y_3 = \pi + y_1\} \subseteq \mathbb{G}_m^3$; that is, $e^{z_1} + e^{z_2} = 1$ and $e^{z_1z_2} = \pi + e^{z_1}$. Dimension 3, additive projection a surface (not dominant), not of the form $L \times W$. Rotundity is plausible (a rational linear image of $S$ of rank $k$ has dimension at least $k$, and $W$ is free) but I did not check every $k$.
- **For (c2), independence.** Already $n = 2$: Mantova–Masser give existence; I know no theorem that a solution is linearly independent over a given finite set.
- **Is it in doubt?** As a theorem, yes: no proved result covers it. As to truth, no more than strong closedness in general. And H changes nothing: by §1.3, (c) is the same statement whether or not H holds. So "solvability under H" is solvability.

## 2. Task 2: the truth table

Columns: $\mathbb{C}$, M1($N$), $\mathbb{M}_N$, $E_{(\alpha)}$, $E_b$. "n/s" = cannot be stated there. Last columns: does the proof in $\mathbb{C}$ use $e^{i\pi} = -1$ (would it run at $t_N$?), does it use $N \in \mathbb{Z}$, does the sentence bear, and the first decoy (in the order M1, $\mathbb{M}_N$, $E_{(\alpha)}$, $E_b$) where it is true.

| # | Sentence | $\mathbb{C}$ | M1 | $\mathbb{M}_N$ | $E_{(\alpha)}$ | $E_b$ | $e^{i\pi}=-1$? | $N \in \mathbb{Z}$? | Bears | Dies at |
|---|---|---|---|---|---|---|---|---|---|---|
| 1 | $\exists z\; E(z) = z$ | true | false | true | true | true | no | no | no | $\mathbb{M}_N$ |
| 2 | some fixed point of $E$ is algebraic over $\mathbb{Q}(p, \lambda, E(p\lambda), E(E(p\lambda)\lambda))$ ($L_{\omega_1,\omega}$) | open (false under Schanuel) | false | false | open | open | — | — | no: open in $\mathbb{C}$ | not a theorem |
| 3 | every $z$ with $E(z) = 1$ lies in $2ip\mathbb{Z}$ ($L_{\omega_1,\omega}$) | true | true | true | true | true | yes (false at $t_N$) | no | no | M1 |
| 4 | $E(x) \ge 1 + x$ for every real $x$ ($L^+$) | true | n/s | n/s | false | true | no | no | no | $E_b$ |
| 5 | $E$ maps $\mathbb{R}$ increasingly onto $\mathbb{R}_{>0}$ ($L^+$) | true | n/s | n/s | true | true | no | no | no | $E_{(\alpha)}$ |
| 6 | the fixed-point set of $E$ is infinite ($L_{\omega_1,\omega}$) | true | false | true | true | true | no | no | no | $\mathbb{M}_N$ |

Reasons.

1. $\mathbb{C}$ and $E_{(\alpha)}$: $e^{cz} - z$ ($c \in \{1, \alpha\}$) is entire of order 1 and not $P(z)e^{bz}$, so Hadamard gives infinitely many zeros. M1: no fixed point (Move 1 breaker §1.3, from the Lean construction). $\mathbb{M}_N$: the curve $y = x$ in $\mathbb{G}_a \times \mathbb{G}_m$ is free and rotund of dimension 1, so axiom 4 gives solutions, generic over any finite set. $E_b$ (no Hadamard; a real-variable argument): write $z = x + iy$, $t = by$. Then $E_b(z) = z$ is $e^x\cos t = x$, $e^x\sin t = t/b$. On $t \in (2\pi k, 2\pi k + \pi)$, $k \ge 1$, the second equation gives $x = \log(t/(b\sin t))$; put $g(t) = (t/b)\cot t - \log(t/(b\sin t))$. As $t \to 2\pi k^+$, $(t/b)\cot t \to +\infty$ like $1/(t - 2\pi k)$ while the logarithm grows like $\log(1/(t - 2\pi k))$, so $g \to +\infty$; as $t \to (2\pi k + \pi)^-$, $(t/b)\cot t \to -\infty$ and the logarithm $\to +\infty$, so $g \to -\infty$. By the intermediate value theorem $g$ has a zero $t_k$, and $z_k = \log(t_k/(b\sin t_k)) + it_k/b$ is a fixed point. One for each $k \ge 1$, for every $b > 0$. No H used.
2. $\mathbb{C}$: if $z = e^z$ and $z$ is algebraic over the tower field, Schanuel at $(i\pi, \ell, \pi\ell, v\ell, u\ell, z)$ fails (transcendence degree at most 5 against dimension 6, or $z \in D_0$, which the seed argument excludes). Unconditionally unknown. M1: no fixed points at all. $\mathbb{M}_N$: no fixed point lies in $D_0$ (seed argument: $c_0 i\pi_K + \ell(c_1 + c_2\pi_K + c_3w_2 + c_4w_3)$ is linear in $\ell$ and its image is free of $\ell$, so all $c_j = 0$, and $0 \ne 1$); a fixed point outside $D_0$ algebraic over the base has $\delta((z, z)/F_{\mathrm{base}}) = 0 - 1 < 0$, against axiom 3. $E_{(\alpha)}$, $E_b$: unknown (they concern $t_N$, $\log t_N$, ${}^2t_N$, ${}^3t_N$). Under H and "not (a)", a proof of this sentence in $\mathbb{C}$ would be (b). It is open, so it is excluded by the anti-restatement clause.
3. $\mathbb{C}$: definition of $\pi$. M1: kernel exactly $2i\pi_K\mathbb{Z}$ (`elaExp_ker`, `ExponentialFieldBarrier.lean:3870`, via the Move 1 breaker §1.2). $\mathbb{M}_N$: axiom 2. $E_{(\alpha)}$: kernel $2\pi i\mathbb{Z}/\alpha = 2it_N\mathbb{Z}$ and $p = t_N$. $E_b$: $e^{x + iby} = 1$ iff $x = 0$ and $by \in 2\pi\mathbb{Z}$, so $z \in 2it_N\mathbb{Z}$. At $t_N$ under $\exp$ it is false: it is the exact point in another form.
4. $E_{(\alpha)}$: $e^{\alpha x} - 1 - x \approx (\alpha - 1)x$ near 0 changes sign, and $\alpha \ne 1$. $E_b$ is $\exp$ on $\mathbb{R}$. It fails at $E_{(\alpha)}$ only by stating the normalisation (addendum §5, "not a find").
5. $\alpha > 0$; $E_b$ is $\exp$ on $\mathbb{R}$.
6. As 1: Hadamard gives infinitely many; $\mathbb{M}_N$ gives a solution generic over every finite set, hence infinitely many; $E_b$ gives one per $k$.

None bears. Each is true at a decoy where $\tau_N$ holds, or is open in $\mathbb{C}$.

## 3. Task 3: the analytic side

### 3.1 A structure with $\tau_N$, normalisation and holomorphy in first-order form

**Construction (`LLM-audited`).** Let $\mathbb{R}^*$ be an ultrapower of $\mathbb{R}$ by a non-principal ultrafilter on $\mathbb{N}$, $K = \mathbb{R}^*(i)$, $\exp^*$ the transferred exponential. Let $I$ be the infinitesimals of $\mathbb{R}^*$ and choose a $\mathbb{Q}$-linear complement $C \supseteq \mathbb{R}$ of $I$ in $\mathbb{R}^*$. Fix $\alpha = \pi/t_N$ and define the $\mathbb{Q}$-linear bijection $\varphi$ of $\mathbb{R}^*$ by $\varphi = \mathrm{id}$ on $I$ and $\varphi = \alpha\cdot$ on $C$; extend to $K$ by $\varphi(x + iy) = \varphi(x) + i\varphi(y)$. Put $E = \exp^* \circ \varphi$, with reals $\mathbb{R}^*$ and constants $i$, $p = t_N$, $\lambda = \log(t_N)/\alpha$.

**What it satisfies.**

- $E$ is a surjective homomorphism $(K, +) \to (K^\times, \cdot)$; $E(\bar z) = \overline{E(z)}$; $E$ maps $\mathbb{R}^*$ increasingly onto $\mathbb{R}^*_{>0}$ (if $x = c + h$ with $c \in C$, $h \in I$, $x > 0$, then $c > 0$ or $c = 0$, so $\varphi(x) > 0$).
- $\tau_N$: on standard complex numbers $E(z) = e^{\alpha z}$, so $E(it_N) = -1$, $E(\lambda) = t_N$, and the tower is $N$.
- **$E'(0) = 1$ in $\varepsilon$–$\delta$ form over $\mathbb{R}^*$**: given any $\varepsilon > 0$ in $\mathbb{R}^*$, take $\delta$ infinitesimal with $\delta \le \varepsilon$; for $|h| < \delta$, $E(h) = \exp^*(h)$ and $|E(h) - 1 - h| \le |h|^2 \le \varepsilon|h|$ (the inequality $|e^h - 1 - h| \le |h|^2$ for $|h| \le 1$ transfers).
- **Holomorphy in $\varepsilon$–$\delta$ form**: $E(z + h) - E(z) - E(z)h = E(z)(E(h) - 1 - h)$, so $E$ is complex differentiable at every point with $E' = E$.

**What it lacks.** The tightest answer is **definable completeness** (the first-order scheme "every non-empty definable subset of the reals that is bounded above has a supremum", which gives the mean value theorem for definable functions). Witness: $g(x) = E(x) - 1 - x$ is definable, $g(0) = 0$, and $g'(x) = E(x) - 1$ has the sign of $x$; with the mean value theorem $g \ge 0$ everywhere. But at standard $x$, $g(x) = e^{\alpha x} - 1 - x$, which is negative for small $x$ of one sign since $\alpha \ne 1$. So the mean value theorem fails for a definable function. It also lacks the Archimedean property and every *uniform* form of the normalisation ($|E(z) - 1 - z| \le |z|^2$ for $|z| \le 1$, or $E(x) \ge 1 + x$ for all real $x$). With definable completeness, the local $E'(0) = 1$ and $E' = E$ give the uniform bounds (convexity of $g$; $E(x) \le 1/(1 - x)$ for $x < 1$, so $E$ is bounded on the unit disc; a second-order Taylor bound along segments), and the standard-part argument below applies. It is $E_{(\alpha)}$ seen through a non-Archimedean field, so it adds no decoy beyond $E_{(\alpha)}$, but it shows that the local first-order forms do not pin the structure without definable completeness.

**With the uniform form.** Suppose the first-order axioms include $|E(z) - 1 - z| \le |z|^2$ for $|z| \le 1$, "$\lambda$ is real" and "$p$ is the least positive real with $E(ip) = -1$". Then on finite elements the standard part satisfies $\mathrm{st}\,E(x) = \exp(\mathrm{st}\,x)$ ($E(1) = E(1/n)^n$ with $|E(1/n) - 1 - 1/n| \le 1/n^2$ for each standard $n$), the trigonometric collapse of Lock 2 gives $\mathrm{st}\,p = \pi$ (kernel-checked per `ROUND7_CRUX_BRIEF.md` §4.1 item 3: `OrderedTrigCollapse.lean`; not re-read today), $\lambda$ is finite with $\mathrm{st}\,\lambda = \log\pi$, and $\tau_N$ gives ${}^4\pi = N$ in $\mathbb{R}$. So with the uniform form, a structure exists only if the target fails. **Verdict on the sentence of §2.4:** it holds for the uniform first-order form of the normalisation, or for the local form together with definable completeness (or with the Archimedean property); it fails for the local $\varepsilon$–$\delta$ form without definable completeness.

**Lock 2 first.** The Lock 2 ordered models have the uniform *real* normalisation ($E(x) > 1 + x$) and lack the uniform imaginary one; they force $\mathrm{st}\,\pi_R = t_N$. They are the ordered version of $E_b$. The structure above is the ordered version of $E_{(\alpha)}$. Together: a proof that uses only first-order real axioms must use the uniform normalisation on the imaginary axis, which is what §2.4 says.

### 3.2 Are the four tests independent?

A proof *passes* a test if it does not run at that test's structure. For each test, an argument that passes the other three and fails it:

| Fails only | Argument | Why |
|---|---|---|
| $E_{(\alpha)}$ (normalisation) | Pólya-type scheme on $f(z) = E(\lambda u z)\,E(ipz)$, which under $\tau_N$ is $N^z e^{i\pi z}$, integer-valued on $\mathbb{N}$ | Uses holomorphy (entire function), the exact point ($E(ipk) = (-1)^k$) and integrality ($N^k \in \mathbb{Z}$). Invariant under $z \mapsto \alpha z$: under $E_{(\alpha)}$, $E(\lambda_\alpha u z) = N^z$ and $E(it_Nz) = e^{i\pi z}$, so it runs. Not at $E_b$ (not entire), not at $t_N$ ($e^{it_Nk} \notin \mathbb{Z}$), not at $y$ ($y^k \notin \mathbb{Z}$). (Its conclusion is empty: the growth exceeds Pólya's bound.) Gelfond–Schneider via the group law at $(ip, \lambda u)$ is a second example, with algebraicity in place of integrality |
| $E_b$ (holomorphy) | Taylor truncation of $N = e^{u\ell}$ on the real axis (second-fact row 9 (b)) with the exact point used only algebraically (second-fact Fact A: values $\zeta N^r$ on $\mathbb{Q}\log N + \mathbb{Q}i\pi$) | Uses the real series of $\exp$ (rate 1 on $\mathbb{R}$), $N \in \mathbb{Z}$, and $E(ipq)$ a root of unity. $E_b$ keeps the real exponential and the exact point, so it runs there. Not at $E_{(\alpha)}$ (real rate $\alpha$), $t_N$, $y$ |
| $t_N$ (exact point) | Hermite–Lindemann at $(u\ell, N)$ plus the Taylor truncation | Uses the normalisation and holomorphy (Hermite's identities along complex paths) and $N$ algebraic or integral; never uses $e^{i\pi} = -1$ |
| $y$ (integrality) | Lindemann's proof that $\pi$ is transcendental | Uses the normalisation, holomorphy and the exact point; never uses $N$ |

So the four tests are independent. One overlap, already in §2.4: a proof that uses the rate on the imaginary axis (Niven, §4) fails at both $E_{(\alpha)}$ and $E_b$.

### 3.3 Two label precisions

- **$E_b$ tests holomorphy, or equivalently the rate on the imaginary axis.** For a continuous homomorphism that agrees with $\exp$ on $\mathbb{R}$, $E(x + iy) = e^x e^{icy}$, and holomorphy is $c = 1$. Niven's proof (§4) uses no complex differentiability, only $\sin'' = -\sin$, and still fails at $E_b$. Also, the real rate is absorbed by $\lambda$: for $E_c(x + iy) = e^{cx + iy}$, $\lambda = \log\pi/c$ and the tower is ${}^4\pi$, so $\tau_N$ holds there exactly when H does. What both analytic tests detect, as far as $\tau_N$ goes, is the relation between $p$ and the rate on the imaginary axis.
- **The $y$ test tests "a property of $N$ that ${}^4\pi$ lacks".** Integrality is the only such property known (and only if the target holds). A proof that uses only "$N$ algebraic" or "$N$ rational" cannot be run at $y$ mechanically, since the arithmetic nature of ${}^4\pi$ is unknown; such a proof would prove more than the target.

## 4. Task 4: positive control at height 1

Height-1 statement: $\pi$ is not an integer (or not rational). Niven's proof. Suppose $\pi = a/b$ with $a, b$ positive integers. Put $f(x) = x^n(a - bx)^n/(n\text{ factorial})$ and $F = f - f'' + f^{(4)} - \cdots$. Then $\frac{d}{dx}[F'(x)\sin x - F(x)\cos x] = f(x)\sin x$, so $\int_0^\pi f(x)\sin x\,dx = F(\pi) + F(0)$, an integer; but $0 < f(x)\sin x < \pi^na^n/(n\text{ factorial})$ on $(0, \pi)$, which tends to 0.

Where it uses each ingredient:

- **Rate on the imaginary axis:** $\sin'' = -\sin$ and $\cos' = -\sin$, that is, $t \mapsto e^{it}$ has speed 1. Used in the derivative identity.
- **Exact point:** $\sin\pi = 0$, $\cos\pi = -1$ (with $\sin 0 = 0$, $\cos 0 = 1$), in the boundary terms; and $\sin > 0$ on $(0, \pi)$ (first zero), in the bound.
- **Arithmetic of the value:** $\pi = a/b$ with $a, b$ integers makes every $f^{(j)}(0)$ and $f^{(j)}(a/b)$ an integer.
- **Never used:** the real exponential and complex differentiability.

Runs?

- **Under $E_{(\alpha)}$ and under $E_b$, at height 1.** At height 1 the "super-root" of a value $r$ is $r$ itself, so the decoy for the hypothesis "$\pi = r$" with $r = a/b$ rational is $\alpha = \pi/r$ (and $b = \pi/r$ for $E_b$), with $E(ir) = -1$; there the hypothesis "$p = a/b$" is true, so a sound proof must break. The imaginary-axis function is $s(x) = \sin(\alpha x)$, with $s'' = -\alpha^2 s$ and first positive zero $r$. The identity needs $F_\alpha = f - f''/\alpha^2 + f^{(4)}/\alpha^4 - \cdots$, and the boundary terms carry the powers $\alpha^{-2j} = (r/\pi)^{2j}$, which are not rational since $\pi$ is transcendental. Integrality of $F_\alpha(0) + F_\alpha(r)$ fails, so the proof does not run. General fact: the argument runs for $\sin(\alpha x)$ exactly when $\alpha^2$ is rational (clear the denominators of the powers of $\alpha^2$ into $f$), and then it proves the true statement that $\pi/\alpha$ is irrational. That is the same logic as the $22/7$ case below.
- **At a non-zero real $t$ not a multiple of $\pi$** (with $\exp$): $\sin t \ne 0$, $\cos t \ne -1$; the boundary terms $F'(t)\sin t - F(t)\cos t$ are not integers. Does not run.
- **With the true value in place of the integer** ($\pi$ itself, irrational): no $a, b$; does not run.
- **With a rational non-integer** (for example $22/7$): it runs, and correctly proves $\pi \ne 22/7$. This is not a failure of §2.4: the integrality test is defined at the true value $y$, and Niven's ingredient is rationality, a property the true value lacks (§3.3). Lindemann's proof behaves the same way with "algebraic" in place of "rational".

So the known proof uses the three height-1 ingredients and does not run at any decoy. §2.4 is not contradicted.

## 5. Task 5: the rulings

### 5.1 Feeding Gelfond's criterion or Roy 2013 with H plus the kernel point

- **What the two facts give.** Two graph points with algebraic exponential: $(i\pi, -1)$ and $(u\ell, N)$. Together they are a pair of logarithms of algebraic numbers, $\log(-1)$ and $\log N$, which is the setting of Gelfond–Schneider and Baker. Conclusions there: $\log N/(i\pi) \notin \overline{\mathbb{Q}}$, and lower bounds for linear forms. These are lower bounds; M1 meets them ($u\ell/(i\pi_K)$ is transcendental there).
- **Roy 2013 (one point).** At $(\xi, \eta) = (u\ell, N)$ or $(i\pi, -1)$ its conclusion ($\xi, \eta$ algebraic) is false by Hermite–Lindemann, so no admissible sequence exists (second-fact row 9 (e)). A polynomial with an exact zero from H, such as $X_2 - N$, has $\mathcal{D}_1^j(X_2 - N) = X_2$ for $j \ge 1$, which is $N$ at the point, not small.
- **Gelfond's criterion at $\pi$, $\ell$ or $u$.** The only exact data are $e^{i\pi} = -1$ and $e^{u\ell} = N$. Truncating the series and clearing denominators multiplies the tail by $K$ factorial: $\lvert K\text{ factorial} \cdot (T_K(i\pi) + 1)\rvert \approx \pi^K$, which is not small; the same at $u\ell$. In terms of $\pi$ alone, $u = \log N/\log(\log(-1)/i)$, a nested logarithm with no known small integer polynomial. Nothing beyond the box principle.
- **Rank 2.** Roy's own remark (second-fact row 9) puts the rank-$s$ case beyond even the conjectural range.
- **Controls.** At bases 2 and 3 the tower values are algebraic, and any algebraicity conclusion is true there. Nothing false follows.
- Ruling stands.

### 5.2 Properties of $N$ derived from H

- **Derived.** Under H, (i) $N$ lies in the interval of integers compatible with computed digits of ${}^4\pi$; (ii) $N \ne m^k$ for $2 \le m \le 1000$ (an integer $k = u\ell/\log m$ would be required; the enclosures contain none). Both are properties that some integers lack. L10 Generation B §3.4 recorded both (one method). Two-method re-check: §5.3.
- **Why they do not bear.** Each excluded set contains no integer near ${}^4\pi$: at the scale of $N$, the computed interval has length about $N \cdot 10^{18 - P}$ for $P$ digits, and the perfect powers of small bases are sparse. A property read from the top digits cannot tell $N$ from $N \pm 1$, and every residue of $N$ stays out of reach (L10 Generation B §3.4).
- **Wound to Proposition N's wording.** Take $S$ = the integers in the computed interval. "H implies $N \in S$" is proved by a certified evaluation of ${}^4\pi$, which uses the exact point (a formula for $\pi$) and the normalisation (the exponential series) but not integrality: it runs at $y = {}^4\pi$, which lies in the real interval. $S$ is a proper set of integers. So "a proof of (SN) … must use … integrality exactly as a proof of the target must" is false as written. Corrected: a proof of (SN) whose set $S$ excludes $\lfloor{}^4\pi\rfloor$ and $\lceil{}^4\pi\rceil$ must use all four ingredients; computations reach only sets that exclude integers far from ${}^4\pi$, and for those the target is already settled by the same computation. The wound is to the wording of addendum §4 (and decision §2.5) only. Under the Move 1 definition, (SN) requires a set $\mathcal{S}$ that a computation of feasible size can exclude, so $\mathcal{S}$ already omits the integers adjacent to ${}^4\pi$, which is exactly the corrected condition.
- **No property from the low digits.** I found no route from H to a residue of $N$, to "$N$ is a perfect power", or to any set $S$ sparse enough that the computed interval misses it. The main claim of Proposition N stands.
- **Controls.** Base 2: ${}^42 = 65536 = 2^{16} = 4^8 = 16^4 = 256^2$; the perfect-power test must leave exactly $m \in \{2, 4, 16, 256\}$ among $m \le 1000$, and the interval test must contain 65536. Base 3: ${}^43 = 3^{3^{27}}$; the test must leave exactly $m \in \{3, 27\}$ ($27^k$ with $k = 3^{26}$). See §5.3.

### 5.3 Certified re-check (two methods)

Script `n_properties.py` in this folder, output `n_properties.txt`; run with `pitower/.venv/bin/python -I` (mpmath 1.3.0, gmpy2 2.3.2, MPFR 4.2.2), 600 bits. Method A: `mpmath.iv`. Method B: MPFR with directed rounding along the increasing chain $b \mapsto \log b \mapsto b^b \mapsto {}^3b \mapsto \theta_b = {}^3b\,\log b$, from $\pi$ rounded down and up. The two enclosures of $\theta$ overlap; each has width about $4 \times 10^{-160}$.

- $\theta = {}^3\pi\,\log\pi = 1534125992232322191.60332793076098246161601197033\ldots$ (both methods, 50 digits).
- **Under H,** $N = e^\theta$ would have exactly 666262452970848504 decimal digits and would begin `9080222455390617769723931` (enclosure of the first 25 digits has width zero at that length). The digit step was run by both methods separately (method A from the `iv` enclosure of $\theta$ with `iv` division by $\log 10$ and an `iv` power of 10; method B by MPFR directed rounding), and they agree.
- **Under H,** $N \ne m^k$ for every $2 \le m \le 1000$: for no such $m$ does the enclosure of $\theta/\log m$ contain an integer (both methods). The closest case is $m = 789$, at distance about $2.57 \times 10^{-4}$ from an integer (rounded value). This reproduces L10 Generation B §3.4 ("closest call $m = 789$, distance at least $2.5 \times 10^{-4}$"), now by two methods.
- **Controls.** Base 2: the same pipeline finds an integer exactly for $m \in \{2, 4, 16, 256\}$ (quotients 16, 8, 4, 2) and for no other $m \le 1000$ (least distance about $1.4 \times 10^{-3}$, at $m = 257$); the digit test gives 5 digits beginning `65536`. Base 3: exactly $m \in \{3, 27\}$ (quotients $3^{27}$ and $3^{26}$); least distance otherwise about $3.8 \times 10^{-4}$, at $m = 264$. Nothing false follows at either base. Exact check of the control sets: for $m = b^j$ the quotient is ${}^3b/j$, an integer iff $j \mid {}^3b$; for $m$ not a power of $b$, $\log m/\log b$ is irrational (unique factorisation), so the quotient is not an integer.

These are certified computations in the sense of the definitions file (intervals, two methods). They bear on nothing: both properties come from the top digits.

## 6. Draft lines for `obstruction_log.jsonl`

No kill, so no obstruction line. Draft notes for the coordinator (not log lines):

- `{"round": 9, "move": 2, "order": "breaker", "date": "2026-12-07", "item": "Proposition Q, branch (c)", "note": "In C, failure of axiom 4 of Bays-Kirby Thm 8.2 over the tower base is equivalent to C_exp not being strongly exponentially-algebraically closed (axiom 4 of their Thm in section 9.1); H and the tower do not enter. n = 1 is excluded by Mantova 2016 Thm 1.2 (with Zannier appendix). Evidence: LLM-audited (unrefereed), sources opened."}`
- `{"round": 9, "move": 2, "order": "breaker", "date": "2026-12-07", "item": "decision 2.4, local normalisation", "note": "tau_N, E'(0) = 1 and E' = E in epsilon-delta form over an ultrapower hold for E = exp* o phi (phi = identity on infinitesimals, alpha on a complement); it is E_(alpha) at standard scale. Definable completeness (or the uniform first-order normalisation, or the Archimedean property) is needed. Evidence: LLM-audited (unrefereed)."}`

## Checks run

- Read: the order, both definitions files, §1 and §2 of the decision file, the Move 1 breaker report (all), L8 Generation B §1 and §3 to §4, L10 Generation B §3.4, second-fact §0, §1, row 9 and §4, `ROUND7_CRUX_BRIEF.md` §4.1 items 1 to 6.
- Primary sources opened today (TeX source, downloaded to the session scratchpad, not to the repository): BK arXiv:1512.04262v3, `intro.tex` (Theorems 1.2 to 1.9), `GCFaxiomatization.tex` (Theorem 8.2, Lemma 8.3 `SGClosed lemma`, proofs), `examples.tex` §9.1 and §9.2, `pregeometry.tex` (definitions of $\Gamma$-closed and $\Gamma\mathrm{cl}$), `analyticcomparison.tex` (Lemma `CCP for Gcl'`, Proposition `Gcl=Gcl'`, the facts of Mantova and Brownawell–Masser), `genericGclosed.tex` (§10 definitions and corollaries). Mantova arXiv:1402.0685 (TeX source): abstract, §1, Theorems 1.1 and 1.2 and the sentence on the appendix. Abstracts (arXiv API) of arXiv:2303.05592 (Mantova–Masser) and arXiv:2409.12860 (Aslanyan–Gallinaro).
- Lean source read (reading only, no Lean run): `qPow`, `qRoot` (`ExponentialFieldBarrier.lean:565, 620`), `towerY`, `towerEv`, `exists_tower_seed` (`HeightUniformBarrierAndNivenExp.lean:704, 711, 1487` to 1560). Result: the root data of M1 are principal ($\omega_4 = i$, $N^q > 0$), as §1.2 needs.
- Paper checks (`LLM-audited`): §1.2 to §1.5, §2 (all six rows, including the intermediate-value argument for $E_b$), §3.1 (construction and standard-part argument), §3.2, §4, §5.1, §5.2.
- Certified computation (§5.3): enclosure of $\theta$ by two methods, agreeing; digit count and leading digits of $N$ under H; no perfect power $m^k$ with $m \le 1000$; controls at bases 2 and 3 return exactly $\{2, 4, 16, 256\}$ and $\{3, 27\}$. Passed. (A first run computed integer parts in the default 53-bit context and printed wrong digits; fixed by widening the ambient precision; the output file is from the corrected run.)

## Checks not run

- No Lean was run (by order). Lean citations other than those read today (`elaExp_ker`, `OrderedTrigCollapse.lean`) are taken from the Move 1 breaker report and `ROUND7_CRUX_BRIEF.md`, not re-read.
- Not checked: BK's standing hypotheses on the tower base (essentially finitary, good bases), which rest on L8 Generation B §1.2; Zilber 2005; the Mantova–Zannier appendix proof; Aslanyan–Kirby–Mantova and Gallinaro (from memory or abstracts only); rotundity of the $n = 3$ candidate for every rank.
- The distances printed in §5.3 are rounded values, not certified lower bounds; only "no integer in the enclosure" is certified.
- No breaker of another model family has attacked this report.
