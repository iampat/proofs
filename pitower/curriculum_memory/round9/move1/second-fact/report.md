# Round 9, Move 1, order `second-fact`: report

- **Worker:** Claude Opus 5.5. Started 2026-12-07 02:24 UTC; time box 2.5 h.
- **Order:** `pitower/curriculum_memory/round9/fable/move1_decision.md` §3, the block "Common to all four orders" and "Order `second-fact`" (nothing else in that file was read). Definitions: `pitower/curriculum_memory/round9/fable/scratch/move1_definitions.md`.
- **Evidence class of everything below:** `LLM-audited (unrefereed)`. No Lean, no certified computation.
- **Source tags.**
  - [V] statement read today in the source text (journal PDF or arXiv TeX source, fetched with curl).
  - [V*] attribution and content from a search summary only; the exact statement was not read.
  - [M] from memory, not checked today.
  - [P] taken from a prior repository file, cited.

## 0. Top line

**Outcome: kill. No find (F1, F2 or F3).** No row has a hypothesis that H supplies in full together with a conclusion of shape (SR), (SR+) or (SN) with a set $\mathcal{S}$ that a computation could use.

**The common reason.** H is a single exact equation. The group law spreads it only along $\mathbb{Q}\log N + \mathbb{Q}\,i\pi$, where the exponential takes the values $\zeta N^r$ ($\zeta$ a root of unity), and these data are those of the integer $N$ and of $-1$: they exist for every $N$ without the tower. Every theorem in the list falls into one of three cases:
- It needs algebraic, integer or small values on a larger configuration. H then supplies only the data of $N$ and $-1$, and the conclusion is a property of $N$ that every integer has.
- It runs on the transcendental tower values. Its conclusion is then a lower bound (transcendence, transcendence degree at least $k$, finiteness, or a linear dependence that is empty at one point), which the free model M1($N$) meets.
- H does supply its hypothesis, but only as one atypical point, and the conclusion is empty at a point (row 8, Ax–Schanuel).
- Its hypothesis holds at every graph point whatever H says, and the conclusion is Schanuel's inequality itself (row 12, Roy 2001).

**Exception, named.** Row 9 holds the only proved theorems in the list whose conclusion is an exact algebraic relation and not a linear dependence of exponents: Gelfond's one-variable criterion and Roy's small value estimate for $\mathbb{G}_a \times \mathbb{G}_m$ (Roy 2013, Theorem 1.1, [V]). Their hypothesis is a sequence of integer polynomials whose values at a fixed point are smaller than the box principle gives at every point. H gives one exact zero. Sequences in Roy's conjectural range exist at every graph point (Waldschmidt's construction, Roy 2001 §5 [V]), so they carry no information. A proved estimate in that range at rank 5 would be Schanuel's inequality at the tuple. The proved one-point estimate (Roy 2013) needs a smaller range, which Hermite–Lindemann shows is never reached at a graph point (row 9).

**Surprises and corrections (no failed control).**

1. **`ROY_2001_EVALUATION.md` and obstruction log entry 15 misstate Roy's criterion (row 12; primary source read today).**
   - Roy's polynomials are in two variables, with one invariant derivation, evaluated at the points $(\sum m_jy_j, \prod\alpha_j^{m_j})$ of a finitely generated subgroup, with arbitrary non-zero $\alpha_j$.
   - Roy's §5 shows that the hypothesis holds at $(y, e^y)$ for every $\mathbb{Q}$-linearly independent $y$, by Waldschmidt's construction, with no transcendence-degree deficit used. The evaluation says the construction uses the deficit.
   - The direction "Schanuel implies the criterion" rests on Roy's new interpolation theorem. The evaluation calls it trivial.
   - The verdict does not change. At a graph point the criterion is exactly Schanuel's inequality, an open statement.
2. **Roy's Theorem 1 restates H analytically.** At $(y, \alpha) = (u\ell, N)$ it gives: small values at the points $(mu\ell, N^m)$ exist exactly when $N^d = e^{du\ell}$ for some $d \ge 1$, that is, exactly when H holds. This is H in another form, not a second fact.
3. **Under H, Gelfond–Schneider gives transcendence, not a relation.**
   - Through the group law it gives $u\ell/\pi = \log N/\pi \notin \overline{\mathbb{Q}}$.
   - The height-2 transplant gives "if $\pi^\pi \in \overline{\mathbb{Q}}$ then $\log\pi$ is transcendental" (row 1).
   - In both cases the coincidence pushes toward more transcendence, the opposite of (SR) and (SR$_2$).
4. **The six, five and four exponentials theorems see only the entries $x_iy_j$.** Those entries must be logarithms of algebraic numbers, and the set of such matrices does not depend on H. H changes only how an entry factors ($\log N = u \cdot \ell$), and the theorems do not see factorizations (row 2). This sharpens the Round 3 "Lemma G" (log entry 15).
5. **Pisot's theorem has the (SN) shape, with an empty exclusion.** On the one near-integer sequence H supplies, $N^n$, it says "$N$ is a Pisot number", which every integer $N \ge 2$ is (row 5; the same row is in the L2 Fable kill).

## 1. What H supplies, and two facts used in every row

- **H** (from the order). $z \mapsto \pi^z$ is $N$ at $u$, $N^m$ at $mu$ and $N^r$ at $ru$, and it lies in $\langle \pi, v, u, N\rangle$ at the points of $\Gamma = \mathbb{Z} + \mathbb{Z}\pi + \mathbb{Z}v + \mathbb{Z}u$. Also $e^{i\pi} = -1$.
- **Fact A (where the values are algebraic).**
  - In the variable $w = \ell z$, the exponential is algebraic at $w \in \mathbb{Q}\log N + \mathbb{Q}\,i\pi$, with values $\zeta N^r$.
  - Under H these are the points $\mathbb{Q}u + \mathbb{Q}\,i\pi/\ell$ for $\pi^z$.
  - At the other points of $\Gamma$ the values $\pi^av^bu^c$ with $(a, b, c) \ne 0$ are transcendental in M1($N$), where $\pi_K, \ell, w_2, w_3$ are algebraically independent (definitions §3).
  - The algebraic data are those of the pair $(N, -1)$. They exist for every integer $N$, with no tower.
  - This is the twin of `round7_ideas/L3/fable_kill_L3.md`, Theorem 1 [P]: with $\theta_N = \log N/\ell$, H holds exactly when $u = \theta_N$, and every configuration of values of $\pi^z$ under H equals one that exists unconditionally.
- **Fact B (lower bounds pass M1).** M1($N$) is generic apart from $w = N$ (definitions §3). A conclusion that asserts only transcendence, transcendence degree at least $k$, non-vanishing, or membership in a finite set it does not name, holds in M1($N$) whenever it can be stated there. Such a conclusion cannot have shape (SR) or (SR+): those shapes need a relation that is false in M1($N$).

So a find needs two things at once: (i) a theorem whose conclusion asserts a relation, and (ii) a hypothesis that H feeds with data of the tower, not only with data of $N$ and $-1$, and not with data that every graph point supplies. In the rows below, (i) and (ii) never hold together.

## 2. Table

**Columns.**
- **Supplies?** Does H supply the whole hypothesis?
- **Concl.** The shape of the conclusion: `LB` lower bound (transcendence or transcendence degree); `LD` linear or multiplicative dependence of exponents; `REL` algebraic relation among $\pi, \ell, v, u$; `N` a property of $N$; `FN` a property of a function (rational, algebraic, exponential polynomial).
- **Controls.** What the theorem, fed as H feeds it, concludes in each setting. "Nothing false" means it concludes nothing false at bases 2 and 3.

| # | Family | Supplies? | Concl. | M1($N$) | $t_{10}$ | Bases 2 and 3 | Height 2 | Prior kill |
|---|---|---|---|---|---|---|---|---|
| 1 | Gelfond–Schneider, Schneider–Lang | only for $(N, -1)$ | LB | true | true (same for $\log 10$) | nothing false | "$\pi^\pi \in \overline{\mathbb{Q}} \Rightarrow \log\pi \notin \overline{\mathbb{Q}}$": LB | W5-A5 row 2; L8 row 18 |
| 2 | Six, five, four exponentials | no: needs a grid in $L$ with tower content | LD or LB | true (Lock 1 audits) | same entries | nothing false | same | W5-A5 rows 4, 5; W12 §2 item 1 |
| 3 | Integer-valued entire functions | no | FN, then N | n.e.; the N part is true | same data ($10^w$) | nothing false | same | L3 kills (both) |
| 4 | Fatou, Pólya–Carlson, Borel–Dwork | no | FN | n.e.; data already rational | same | nothing false | same | `kill_L10.md` row 6.5; L3 Fable §3; L12 |
| 5 | Pisot type | only $N^n$ | N (Pisot) | true | true | true | same | L2 Fable kill §7 table |
| 6 | Skolem–Mahler–Lech, Hadamard quotient | only $N^n$ | LD, which returns H | true | same | nothing false | same | L8 row 10 |
| 7 | Unlikely intersections in $\mathbb{G}_m^n$ | no: one point, no variety over $\overline{\mathbb{Q}}$ | LD or finiteness | true | same | nothing false | same | L8 rows 10, 15; L12; Galois-orbit notes |
| 8 | Ax–Schanuel and uniform corollaries | yes, at a point | LD, empty at a point | true | not supplied in $(\mathbb{C}, \exp)$; empty under $E_{(\alpha)}$ | tuple dependent | empty | W5-A5 Ax row; L8 row 1 |
| 9 | Gelfond, Philippon, Roy 2013 | no: needs values beyond the box principle | REL (Gelfond, Roy 2013) or LB (Philippon) | n.e. | the same constructions run | would give $2, 3 \in \overline{\mathbb{Q}}$: true | same | W12 audit `w12_b3`; stop-list 7 to 10 |
| 10 | Calegari–Dimitrov–Tang arithmetic holonomy | no: needs integer-coefficient series with tower content | FN | n.e. | same | nothing false | same | W5-A5 Test 2; Round 4 holonomy files |
| 11 | Bays–Kirby–Wilkie | no: every tower number is exponentially algebraic | LB | true (stated for every exponential field) | same | nothing false | same | L8 row 3 |
| 12 | Roy's criterion (2001) | yes, at every graph point, whatever H says | LB = Schanuel at the tuple (open) | n.e. | hypothesis holds; conclusion consistent | nothing false | same | L8 row 23; log entry 15 |
| 13 | L10 route 2: a function $\Psi$ | no candidate | — | — | — | — | — | L10 §3.1, §5 |

The rows in detail follow. For a family killed in Round 7 or Round 8, the row cites the kill and adds only what the order asks for: what H supplies of the hypothesis, and the shape of the conclusion.

### Row 1. Gelfond–Schneider and Schneider–Lang, through the group law

- **Hypothesis.**
  - Gelfond–Schneider [M]: $\alpha, \beta \in \overline{\mathbb{Q}}$, $\alpha \ne 0, 1$, $\beta \notin \mathbb{Q}$ imply $\alpha^\beta \notin \overline{\mathbb{Q}}$.
  - Schneider–Lang [M]: $K$ a number field; $f_1, \dots, f_d$ meromorphic of finite order, at least two of them algebraically independent; $K[f_1, \dots, f_d]$ closed under $d/dz$. Then only finitely many points give all $f_i$ values in $K$.
- **H supplies, and what is missing.**
  - By Fact A, the algebraic values of $e^w$ sit on $\mathbb{Q}\log N + \mathbb{Q}\,i\pi$.
  - The usable instance is $f = (e^w, e^{\beta w})$ with $\beta = \log N/(i\pi)$ at $w \in \mathbb{Z}\,i\pi$. But closure under $d/dz$ needs $\beta \in K$, and Gelfond–Schneider says $\beta$ is transcendental.
  - With $f = (z, \pi^z)$, closure needs $\ell \in K$. H does not give that, $\ell$ is transcendental in M1, and whether $\log\pi$ is even irrational is open.
  - Missing: a second function with algebraic data at points that carry tower content.
- **Conclusion shape.** LB: $\log N/(i\pi)$ is transcendental. Through H this reads $u\ell/\pi \notin \overline{\mathbb{Q}}$.
- **Controls.**
  - M1: $w_3\ell/\pi_K$ is transcendental, so the statement holds.
  - $t_{10}$: $\log 10/(i\pi)$ is transcendental, true with no tower.
  - Base 2: $\log 65536/(i\pi)$ is transcendental. Base 3: the same.
  - Nothing false anywhere.
- **Height 2.** Suppose $\pi^\pi = \alpha \in \overline{\mathbb{Q}}$. Then $(-1)^{\beta} = \alpha$ with $\beta = -i\ell$. This $\beta$ is imaginary and non-zero, hence not rational, so Gelfond–Schneider makes it transcendental, and $\log\pi \notin \overline{\mathbb{Q}}$ follows. This is a conditional lower bound, the opposite direction from (SR$_2$). It is an immediate corollary of Gelfond–Schneider; I did not look for it in the literature.
- **Prior kill.** W5-A5 row 2 ("fails because base $\pi$ is transcendental"); L8 row 18; L3 Fable §6 (Schneider's method). New here: the set of algebraic values that H creates is the logarithm group of $\langle N, -1\rangle$, and it carries no tower content.

### Row 2. Six exponentials, five exponentials, proved cases of four

- **Hypothesis.**
  - Six exponentials (Lang, Ramachandra) [M]: if $x_1, x_2$ are linearly independent over $\mathbb{Q}$ and $y_1, y_2, y_3$ are linearly independent over $\mathbb{Q}$, then some $e^{x_iy_j}$ is transcendental.
  - Five exponentials (Waldschmidt 1988) [M]: with $x_1, x_2$ and $y_1, y_2$ independent and $\gamma \in \overline{\mathbb{Q}}^\times$, one of the four $e^{x_iy_j}$ and $e^{\gamma x_2/x_1}$ is transcendental.
  - Strong forms with entries in $\widetilde{L} = \overline{\mathbb{Q}} + \overline{\mathbb{Q}}L$ [M].
  - Four exponentials is open. Proved cases [V*, from search summaries of the Wikipedia and MathWorld entries and of a Waldschmidt survey]: Waldschmidt (1973) and Brownawell (1974) settle the case where the four products $x_iy_j$ generate a field of transcendence degree at most 1. Complex conjugation (Diaz; Waldschmidt) reduces some cases to six exponentials.
- **What the theorems use.** Only the matrix $M = (x_iy_j)$:
  - Independence of $x_1, x_2$ is independence of the column $(M_{11}, M_{21})$.
  - Independence of the $y_j$ is independence of the row $(M_{1j})$.
  - The ratio $x_2/x_1$ is $M_{21}/M_{11}$.
  - "All entries algebraic after $\exp$" means every entry lies in $L$, the set of logarithms of algebraic numbers, a set that does not depend on H.
  - Normalizing $x_1 = 1$ (divide $x$ by $x_1$, multiply $y$ by $x_1$) leaves every product unchanged and makes $\mathbb{Q}(x, y)$ the field generated by the entries. So the proved four-exponential cases also depend on the entries alone, however a source phrases the condition.
- **H supplies, and what is missing.**
  - H puts no new number into $L$, since $\log N \in L$ anyway. It only gives the factorization $\log N = u \cdot \ell$ of an existing entry.
  - Every matrix H can feed is a rank-one matrix of logarithms of algebraic numbers. It exists, or fails to exist, independently of the tower.
  - This sharpens Round 3's "Lemma G" (log entry 15: one relation gives only a $1 \times 2$ grid).
  - Missing: a grid with tower content, which by this remark cannot exist.
- **Conclusion shape.** Either LD of the row or column entries, which are logarithms of algebraic numbers, so the conclusion is a property of $N$ and other algebraic numbers, true or false independently of H. Or LB in disjunctive form: W5-A5 gets "one of $N^\pi, N^{\pi^2}, N^{\pi^3}$ is transcendental" [P].
- **Controls.**
  - M1: the Lock 1 audits show that six, five and strong four exponentials hold there [P: W3-A1, `t4_2_barrier_full_transcendence_suite`].
  - $t_{10}$, base 2, base 3: the same entries and the same conclusions; nothing false.
- **Height 2.** The same: $\pi\ell = \log\alpha$ is an entry, and the factorization $\pi \cdot \ell$ is invisible to the theorems.
- **Prior kill.** W5-A5 rows 4 and 5; Wave 12 memo §2 item 1 ("stops at: at most two of … are algebraic").

### Row 3. Integer-valued entire functions (Pólya, Gelfond, Buck)

- **Hypothesis** [P: L3 Fable §6 table, checked there against Waldschmidt's survey arXiv:2002.01223].
  - Pólya: $f$ entire, $f(\mathbb{N}) \subset \mathbb{Z}$, type below $\log 2$ implies $f$ is a polynomial.
  - Gelfond and Gramain: lattice versions with $\log M(r) \le \gamma r^2$.
  - Buck and Pólya–Carlson: exponential polynomials with algebraic-integer bases under the capacity condition.
- **H supplies.**
  - $\pi^z$ is integer-valued only on $u\mathbb{N}$, with values $N^m$. After rescaling this is $N^w$ on $\mathbb{N}$, of type $\log N \ge \log 2$.
  - Pólya's growth hypothesis fails; Buck's conclusion holds trivially.
  - Missing: integer values at infinitely many independent points (L3: "one coincidence, not many").
- **Conclusion shape.** FN, then N ("$N$ is an algebraic integer").
- **Controls.** The same data appear for $10^w$, $65536^w$ and $3^{3^{27}w}$. Nothing false.
- **Height 2.** $\alpha^w$: the same.
- **Prior kill.** `fable_kill_L3.md` Theorems 1 and 2; `kill_L3.md` §3 and §4 (Pólya, Carlson, Pisot and Buck thresholds; divided differences on $\mathbb{Z}[\pi]$). Nothing to add.

### Row 4. Rationality criteria (Fatou, Pólya–Carlson, Borel–Dwork)

- **Hypothesis** [M].
  - Fatou: a rational $f \in \mathbb{Z}[[x]]$ is $P/Q$ with $P, Q \in \mathbb{Z}[x]$ and $Q(0) = 1$.
  - Pólya–Carlson: $f \in \mathbb{Z}[[x]]$ with radius of convergence 1 is rational or has the unit circle as natural boundary.
  - Borel–Dwork: $f \in \mathbb{Z}[[x]]$ meromorphic on $|x| < R$ and on $|x|_p < R_p$, with $RR_p > 1$, is rational (Borel: $R > 1$ alone).
- **H supplies.**
  - A series whose integrality needs H must have coefficients that are integers only under H. In the value set of H these are $\pi^{um} = N^m$ and polynomials in them.
  - Their generating functions, such as $\sum N^mx^m = 1/(1 - Nx)$, are already rational.
  - Series with coefficients in $\mathbb{Z}[\pi^{\pm1}, v, u]$ (the values on $\Gamma$) are not in $\mathbb{Z}[[x]]$.
  - Missing: an integer-coefficient series that uses H and has an analytic continuation known independently.
- **Conclusion shape.** FN (rationality, a linear recurrence), already true of the supplied series.
- **Controls.** Trivial in all four settings. **Height 2:** the same with $\alpha^m$.
- **Prior kill.**
  - `kill_L10.md` row 6.5 ("Carlson–Pólya natural boundary / Kronecker Hankel …: sequences built from $N$ … have rational generating functions").
  - `fable_kill_L3.md` §3, invariants table (generating functions rational on both sides of H).
  - L12 (obstruction log line 43: Pólya–Carlson in the wild-card survey).
  - The Round 4 library files `BorelDworkRationality.lean` and `HolonomyDimensionBound.lean` (ROUND4 report rows R4.3b and S1).
  - Nothing to add except the shape column.

### Row 5. Pisot type ($\lVert\lambda\alpha^n\rVert$)

- **Hypothesis** [M; the L2 Fable kill checked it against arXiv:1401.7588]. Pisot (1938): $\alpha > 1$ and $\lambda \ne 0$ real with $\sum_n \lVert\lambda\alpha^n\rVert^2 < \infty$ imply that $\alpha$ is a Pisot number and $\lambda \in \mathbb{Q}(\alpha)$. Hardy: for algebraic $\alpha$, $\lVert\lambda\alpha^n\rVert \to 0$ suffices.
- **H supplies.**
  - The only integers H supplies in $\langle \pi, v, u, N\rangle$ are the powers of $N$. Whether other elements are integers is open in $\mathbb{C}$. In M1 the group is free on $\pi_K, w_2, w_3, N$, and the powers of $N$ are its only rational elements.
  - So the only near-integer geometric sequence H supplies is $\lambda\alpha^n = N^n$, with $\lambda = 1$ and $\alpha = N$.
  - Missing: a near-integer sequence whose ratio involves $\pi$, $v$ or $u$.
- **Conclusion shape.** N: "$N$ is a Pisot number". This is the (SN) shape with $\mathcal{S}$ the set of Pisot numbers, which contains every integer $\ge 2$, so no computation can use it.
- **Controls.** True in M1 ($N$ is an integer), at $t_{10}$, and at bases 2 and 3. **Height 2:** the same for $\alpha = \pi^\pi$, were it an integer.
- **Prior kill.** `fable_kill_L2.md` §7 table: "Pisot's converse theorem | would force algebraicity from a near-integer sequence | $H$ supplies only $N^k$". This row adds only the (SN) reading.

### Row 6. Skolem–Mahler–Lech and the Hadamard quotient theorem

- **Hypothesis** [M].
  - SML: the zero set of a linear recurrence over a field of characteristic 0 is a finite set plus finitely many arithmetic progressions. A non-degenerate recurrence has finitely many zeros.
  - Hadamard quotient (van der Poorten; Rumely): if $\sum a_nx^n$ and $\sum b_nx^n$ are rational, $b_n \ne 0$, and the $a_n/b_n$ lie in a finitely generated ring, then $\sum (a_n/b_n)x^n$ is rational.
- **H supplies.**
  - Recurrences with roots in $\langle \pi, v, u, N\rangle$. The one that uses H is $c_n = (\pi^u)^n - N^n$, which vanishes for all $n$.
  - SML on $c_n$ says that the ratio $\pi^u/N$ of its roots is a root of unity. That is H again.
  - The Hadamard quotient theorem takes rational series in and gives a rational series out, and H's series are rational already.
- **Conclusion shape.** LD (multiplicative dependence of roots), which on H's data returns H. A restatement.
- **Controls.** Consistent everywhere. **Height 2:** $(\pi^\pi)^n = \alpha^n$, the same.
- **Prior kill.** L8 row 10 ("these results concern infinitely many common zeros, not one"). For the Hadamard quotient theorem, a grep found no prior row.

### Row 7. Unlikely intersections in $\mathbb{G}_m^n$ (Bombieri–Masser–Zannier, Maurin, Habegger, Pila–Zannier; also Laurent)

- **Hypothesis** [M].
  - BMZ (1999) and Maurin (2008): a curve over $\overline{\mathbb{Q}}$ that is not in a translate of a proper subtorus meets the union of algebraic subgroups of codimension at least 2 in a finite set.
  - Habegger: bounded height on the corresponding anomalous-free open set.
  - Pila–Zannier: counting proofs of Manin–Mumford type statements.
  - Laurent (1984, Mordell–Lang for tori): for $V$ over $\mathbb{C}$ and a finitely generated $\Gamma \subset (\mathbb{C}^\times)^n$, $V \cap \Gamma$ is a finite union of cosets.
- **H supplies.**
  - One point $(-1, \pi, v, u, N)$ in $\mathbb{G}_m^5$, and the group it generates.
  - The relation $N = \pi^u$ is not an algebraic-subgroup condition. $u$ is not an integer (by digits), and under H it is not even rational, since $\pi^p = N^q$ would make $\pi$ algebraic.
  - H supplies no variety over $\overline{\mathbb{Q}}$ through the point other than the hyperplanes $y_1 = -1$ and $y_5 = N$, on which the intersections with subgroups are typical. Whether another one exists is open in $\mathbb{C}$; in M1 none does, since $\pi_K, w_2, w_3$ are algebraically independent.
  - Missing: a variety over $\overline{\mathbb{Q}}$ and an infinite family of intersection points.
- **Conclusion shape.** Finiteness, or containment in torsion cosets: LD. One point always lies in its own coset.
- **Controls.** Laurent's theorem is algebraic and holds in M1 [M]. At $t_{10}$, base 2 and base 3 the same; nothing concluded. **Height 2:** the same.
- **Prior kill.**
  - L8 rows 10 and 15 ("a count cannot exclude one point").
  - L12 (obstruction log line 43: unlikely intersections in the wild-card survey).
  - `DOUBLE_LOCK_COUPLING_FRONTIER.md` line 54 and `round7_ideas/phase0_sources_and_log.md` line 324: Masser–Zannier and André–Oort proofs need a large Galois orbit, and a single hypothetical point with $N \in \mathbb{Z}$ has a trivial one.

### Row 8. Ax–Schanuel and its uniform corollaries

- **Hypothesis** [M].
  - Ax (1971), analytic form: let $V \subset \mathbb{C}^n \times (\mathbb{C}^\times)^n$ be algebraic and $U$ an analytic component of $V \cap \mathrm{graph}(\exp)$ with $\dim U > \dim V - n$. Then the projection of $U$ to $\mathbb{C}^n$ lies in a translate of a proper $\mathbb{Q}$-rational subspace.
  - Uniform corollaries (Zilber's weak CIT; Kirby's uniform Schanuel) [M]: for a family $V_c$, the subspaces come from a finite list.
- **H supplies.**
  - The point $(x, e^x)$ lies on $W_N = \{Y_1 = -1,\ X_1 = iY_2,\ X_3 = Y_2X_2,\ X_4 = Y_3X_2,\ X_5 = Y_4X_2,\ Y_5 = N\}$, of dimension 4, with $n = 5$.
  - As a component of dimension 0 it is atypical ($0 > 4 - 5$). So H supplies the hypothesis.
- **Conclusion shape.** LD up to a translate, and for a component of dimension 0 this is empty: a point $x$ lies in $x + L$ for every $L$. The uniform version fixes $L$ from a finite list but leaves the translate free. A relation through the origin, that is, a genuine linear relation among the $x_i$, is the content of Schanuel's conjecture or of the Zilber–Pink type conjecture for $\exp$. Both are open.
- **Controls.**
  - M1: holds (L8 row 1 [P]).
  - $t_{10}$: in $(\mathbb{C}, \exp)$ the point is typical, because no equation $X_1 = iY_2$ ties the kernel to the base, so the hypothesis is not supplied. Under $E_{(\alpha)}$ it is supplied, and the conclusion is empty.
  - Bases 2 and 3: the tuple is linearly dependent; nothing is concluded.
- **Height 2.** Empty.
- **Prior kill.** W5-A5 Ax row ("zero point-pinning"); L8 row 1. New here: H does supply the hypothesis, as an atypical point of $W_N$, and the theorem returns only a translate.

### Row 9. Gelfond's criterion (one variable), Philippon's criterion (several), Roy's 2013 small value estimate

- **Hypothesis.**
  - **Gelfond's criterion** [M; exact constant not checked and not used]. Let $\theta \in \mathbb{C}$. Suppose that for each large $T$ there is a non-zero $P_T \in \mathbb{Z}[X]$ with $\deg + \log H \le T$ and $\lvert P_T(\theta)\rvert \le e^{-cT^2}$, for an absolute constant $c$. Then $\theta \in \overline{\mathbb{Q}}$.
  - **Philippon (1986)** [M]. Families of polynomials in $n$ variables with small values at $\theta$ and no common zero near $\theta$ give $\mathrm{trdeg}\,\mathbb{Q}(\theta) \ge k$.
  - **Roy 2013, Theorem 1.1** [V: arXiv:1301.0663, TeX source, introduction]. Let $(\xi, \eta) \in \mathbb{C} \times \mathbb{C}^\times$ and $\mathcal{D}_1 = \partial_{X_1} + X_2\partial_{X_2}$. Let $1 \le \tau < 2$, $\beta > \tau$ and $\nu > 2 + \beta - \tau + (\tau - 1)(2 - \tau)/(\beta + 1 - \tau)$. Suppose that for each large $D$ there is a non-zero $P_D \in \mathbb{Z}[X_1, X_2]$ of degree $\le D$ and norm $\le e^{D^\beta}$ with $\max_{0 \le i < 3\lfloor D^\tau\rfloor} \lvert\mathcal{D}_1^iP_D(\xi, \eta)\rvert \le e^{-D^\nu}$. Then $\xi, \eta \in \overline{\mathbb{Q}}$.
  - **Same source [V], on the limits.** The box principle gives such sequences at every point when $\nu < 2 + \beta - \tau$. For $\tau < 1$ no conclusion is possible: a construction of Khintchine and Philippon gives algebraically independent points with linear forms as small as wanted. For points of a rank-$s$ subgroup, the method needs $\tau + s\sigma < 2$, "which requires a value of $\nu$ that is larger than the one available from the conjectural small value estimates of [R2001]" (Roy's words).
- **Why this row matters.** Gelfond's criterion and Roy 2013 are the only proved theorems in the list whose conclusion is an algebraic relation (algebraicity) rather than a linear dependence of exponents. They are the exception named in §0.
- **H supplies, and what is missing.**
  - **(a) The only exact consequence.** H gives an exact zero of one polynomial, $X_5 - N$. A polynomial that is small at $(\pi, \ell, v, u)$ and does not involve $w$ can come only from analysis.
  - **(b) Taylor truncation of $N = e^{u\ell}$.**
    - $\lvert T_K(u\ell) - N\rvert$ is about $\theta^K$ divided by $K$ factorial. It drops below 1 only for $K > e\theta \approx 4.2 \times 10^{18}$.
    - The polynomial has size $T \ge \log N \approx 1.53 \times 10^{18}$, and its smallness is about $\exp(-K\log(K/e\theta))$: of order $T\log T$, against the $T^2$ that Gelfond needs in one variable.
    - LLM-audited, order of magnitude only; see §5.
  - **(c) Small values on the graph of $\exp$ carry no information.** Roy 2001 §5 [V] builds, at every $(y, e^y)$ and for every $\mathbb{Q}$-linearly independent $y$, polynomials with values below $e^{-N^u}$ on a box of the subgroup, using Waldschmidt's construction. It uses no deficit, so these sequences exist with or without H, and at the decoys. A proved estimate for rank-5 subgroups in that range would be Schanuel's inequality at the tuple, by Roy's equivalence (row 12). The proved estimate (Roy 2013) is at one point and needs values smaller than the box principle gives; by (e), Hermite–Lindemann shows such values never occur at a graph point. Roy's own remark places the rank-$s$ case of his method beyond even the conjectural range.
  - **(d) The transcendence method on $\Gamma$.** It gives gains of exponent below $4/3$, where a point of transcendence degree 4 needs more than 5 (L3 Fable §5, quoted there; not re-derived here).
  - **(e) Hermite–Lindemann blocks Roy 2013 at every graph point.** At each of the four graph points $(\ell, \pi)$, $(\pi\ell, v)$, $(v\ell, u)$, $(u\ell, N)$ we have $\xi \ne 0$ and $\eta = e^\xi$. Hermite–Lindemann forbids $\xi$ and $\eta$ to be both algebraic, so Roy 2013 says no such sequence exists at any of them, with or without H. At graph points the theorem acts as a non-existence statement, a lower bound.
  - **Missing:** a sequence of small values, beyond the range available at every point, at a point built from the tower.
- **Conclusion shape.** REL for Gelfond and Roy 2013 (the right shape); LB for Philippon.
- **Controls.**
  - M1: n.e. (analytic estimates).
  - $t_{10}$: constructions (b) to (d) use only "${}^4x = N$", the group law and Waldschmidt's construction. They run identically at the decoys: the kernel point $e^{i\pi} = -1$ is available at every base, and under $E_{(\alpha)}$ the kernel coincidence holds as well. So any smallness they produce at $\pi$ they also produce where (SR) fails under Schanuel's conjecture.
  - Bases 2 and 3: a criterion that fired would say $2, 3 \in \overline{\mathbb{Q}}$, which is true. Nothing false.
- **Height 2.** The same: "$\pi^\pi \in \overline{\mathbb{Q}}$" gives no smallness at $(\pi, \ell)$ beyond the range available at every point.
- **Prior kill.** Wave 12 audit row `w12_b3`: the one-polynomial form of Gelfond's criterion fails in two variables (Cassels's counterexample to a conjecture of Lang, as cited there). Stop-list 7 to 10. New here: Roy 2013 Theorem 1.1 (read today) is the proved "small values imply algebraic" statement at one point, and Roy 2001 §5 shows that the subgroup sequences exist at every graph point.

### Row 10. Arithmetic holonomy bounds (Calegari–Dimitrov–Tang)

- **Hypothesis** [V: arXiv:2109.09040v3, TeX source, §2, Theorem `abstract form` and Corollary `holonomy`].
  - $p \in \mathbb{Q}(x) \setminus \mathbb{Q}$ with no pole at 0; $x(t) \in t + t^2\mathbb{Q}[[t]]$ with $p(x(t)) \in \mathbb{Z}[[t]]$; $\varphi$ holomorphic on the closed unit disc, with $\varphi(0) = 0$ and $\lvert\varphi'(0)\rvert > 1$.
  - Suppose $f_1, \dots, f_m \in \mathbb{Q}[[x]]$ are $\mathbb{Q}(p)$-linearly independent, with $x^*f_i \in \mathbb{Z}[[t]]$ and $\varphi^*f_i$ holomorphic near the closed disc. Then the $f_i$ are algebraic and $m \le e \int_{\mathbb{T}}\log^+\lvert p\circ\varphi\rvert\,d\mu / \log\lvert\varphi'(0)\rvert$.
  - The holonomic corollary bounds $\dim \mathcal{V}(U, x(t), \mathbb{Z})$.
- **H supplies.** As in row 4, the only integer-coefficient series from H are rational in $N$. The tower functions are not holonomic (Round 8, W5-A3, W6-A3 and W7-A1 [P]). Missing: integer coefficients on any series that carries tower content.
- **Conclusion shape.** FN (algebraicity of series, a dimension bound).
- **Controls.** Trivial. **Height 2:** the same.
- **Prior kill.**
  - W5-A5 Test 2 (code read, output not run): exact Taylor coefficients of $(1+u)^{1+u}$, their $p$-adic valuations, and the partial sum $-\sum_{p \le 97}\log p/(p-1)$, offered as a $p$-adic radius obstruction.
  - The Round 4 holonomy library (`HolonomyDimensionBound.lean`, `BorelDworkRationality.lean`).
  - The Round 5 report, line 50.

### Row 11. Bays–Kirby–Wilkie (exponentially transcendental powers)

- **Hypothesis** [V: arXiv:0810.4457, TeX source, Theorems 1.1 to 1.3]. Theorem 1.2: let $F$ be any exponential field, $\lambda \in F$ exponentially transcendental, and $\exp(\bar x)$ multiplicatively independent. Then $\mathrm{td}(\exp(\bar x), \exp(\lambda\bar x)/\lambda) \ge n$. Theorem 1.3 is the version with several powers over an ecl-closed $C$.
- **H supplies.** Nothing. The exponent must be exponentially transcendental, and every tower number is exponentially algebraic, with or without H:
  - $i\pi$ is an isolated zero of $e^X + 1$;
  - then $\ell$, $\pi\ell$, $v\ell$ and $u\ell$ follow, each by $e^X$ = the previous value.
  - So $\pi, \ell, v, u \in \mathrm{ecl}(\emptyset)$. H adds $N$, which is rational.
- **Conclusion shape.** LB.
- **Controls.** M1: Theorem 1.2 is stated for every exponential field, so it holds there. $t_{10}$ is an isolated real solution of ${}^4x = 10$, hence exponentially algebraic. Bases 2 and 3 are algebraic. Nothing concluded. **Height 2:** the same.
- **Prior kill.** L8 row 3 [P]. New here: the statement was read today.

### Row 12. Roy's criterion (2001)

- **Source.** [V] D. Roy, *An arithmetic criterion for the values of the exponential function*, Acta Arith. 97 (2001) 183–194, read today from the IMPAN download. The author's page returns 404. Text extracted with a stream decoder, with symbols garbled; formulas checked against Waldschmidt, *Open Diophantine Problems*, Conjecture 3.2 (arXiv:math/0312440 [V]).
- **Statement (Roy's Conjecture 2).**
  > Let $\mathcal{D} = \partial/\partial X_0 + X_1\,\partial/\partial X_1$. Let $l \ge 1$, let $y_1, \dots, y_l \in \mathbb{C}$ be linearly independent over $\mathbb{Q}$, let $\alpha_1, \dots, \alpha_l \in \mathbb{C}^\times$, and let $s_0, s_1, t_0, t_1, u > 0$ satisfy (1): $\max\{1, t_0, 2t_1\} < \min\{s_0, 2s_1\}$ and $\max\{s_0, s_1 + t_1\} < u < \tfrac12(1 + t_0 + t_1)$. Assume that for every large $N$ there is a non-zero $P_N \in \mathbb{Z}[X_0, X_1]$ of partial degrees $\le N^{t_0}$ in $X_0$ and $\le N^{t_1}$ in $X_1$ and height $\le e^N$ with $\lvert(\mathcal{D}^kP_N)(\sum_j m_jy_j, \prod_j\alpha_j^{m_j})\rvert \le \exp(-N^u)$ for all $k, m_j \in \mathbb{N}$ with $k \le N^{s_0}$ and $\max m_j \le N^{s_1}$. Then $\mathrm{trdeg}\,\mathbb{Q}(y_1, \dots, y_l, \alpha_1, \dots, \alpha_l) \ge l$.
- **What Roy proves.**
  - (i) If Conjecture 2 holds for some $l$ and some parameters, then Schanuel's conjecture holds for that $l$.
  - (ii) Conversely, Schanuel for $l$ implies Conjecture 2 for $l$ and all parameters. In particular Conjecture 2 is true for $l = 1$.
  - (iii) Theorem 1: for $(y, \alpha) \in \mathbb{C} \times \mathbb{C}^\times$ and parameters satisfying (1), the small-value condition (b) on the points $(my, \alpha^m)$ holds if and only if $\alpha^d = e^{dy}$ for some integer $d \ge 1$. The extractor dropped the symbol $\alpha$. This reading is corroborated by Proposition 2, whose hypothesis is that $\alpha e^{-y}$ is a root of unity.
  - (iv) Section 5, part 2: for every linearly independent $y$, Waldschmidt's construction (Roy's Theorem 3, from Waldschmidt, Invent. Math., Theorem 3.1) gives the hypothesis of Conjecture 2 at $(y, e^y)$. No assumption on the transcendence degree is used.
  - (v) The direction (b) implies (a) in Theorem 1 rests on Roy's new interpolation lemma for holomorphic functions of two variables (his Theorem 2).
- **What H supplies.**
  - By (iv), the hypothesis holds at the tower tuple, $l = 5$, $y = x$, $\alpha = e^x = (-1, \pi, v, u, N)$, *whatever H says*, provided $x$ is linearly independent (proved in M1, open in $\mathbb{C}$). So H supplies it, but so does every tuple, and the hypothesis carries no information.
  - The conclusion at that tuple is $\mathrm{trdeg}\,\mathbb{Q}(x, e^x) \ge 5$: Schanuel's inequality at the tuple, which together with H is the Round 2 reduction R. An open statement, excluded by the anti-restatement clause.
  - By (iii) at $(y, \alpha) = (u\ell, N)$, condition (b) holds exactly when $N^d = e^{du\ell}$ for some $d$. For positive reals that means $N = e^{u\ell}$, which is H. The proved part of Roy's paper restates H analytically and does not add a second fact.
- **What `ROY_2001_EVALUATION.md` and log entry 15 got wrong.**
  1. *The objects.*
     - Roy uses polynomials in two variables with one $\mathbb{G}_a \times \mathbb{G}_m$-invariant derivation; the evaluation uses $2\ell$ variables with $\ell$ derivations.
     - Roy evaluates at the points $(\sum m_jy_j, \prod\alpha_j^{m_j})$ of the subgroup, for all $m$ in a growing box; the evaluation uses one point.
     - Roy's $\alpha_j$ are arbitrary non-zero numbers; the evaluation does not have them.
     - Roy has no "subvariety of dimension $< \ell$" clause; the evaluation does.
     - The numbering "Theorem 1.1 & Corollary 1.2" does not exist. The paper has Conjectures 1 and 2, Theorems 1 to 3, and Propositions.
  2. *The construction.* The evaluation's "reverse direction" says Roy builds the small polynomials from the transcendence-degree deficit, by Siegel's lemma on the coordinate ring of the Zariski closure. Roy's §5 builds them at every $(y, e^y)$ by Waldschmidt's Theorem 3.1 and uses no deficit.
  3. *The "trivial" direction.* The evaluation calls "Schanuel implies the criterion" trivial. In Roy it rests on Theorem 1, whose hard half is the new interpolation lemma (Theorem 2).
  4. *Obstruction 1 and log entry 15.* They analyze a six-variable polynomial along the ray $z \mapsto (z\mathbf{x}, e^{z\mathbf{x}})$ and find that $X_3 = Y_2X_1$ fails for $z \ge 2$. That ray is not Roy's object: the criterion never evaluates on a subvariety, and its points carry the group law. The remark behind it is right in spirit: H's relation is not a group relation (Fact A). The counts "Zariski closure dimension 4" and "$T^3$ constraint growth" concern the wrong object and should not be cited as properties of Roy's criterion. Exponent regions were not computed, per the order.
- **Does the corrected statement change the verdict?** No, and it sharpens it. The evaluation concluded "exact restatement of the Schanuel instance, zero unconditional leverage". The primary source shows why: the hypothesis holds at every graph point, so the criterion at the tower tuple *is* Schanuel's inequality there.
- **Controls.**
  - M1: n.e. as an analytic statement. Its conclusion is false there, as is Schanuel's inequality at $V_4$.
  - $t_{10}$: the hypothesis also holds at the $t_{10}$ tuple $(i\pi, \log t, t\log t, {}^2t\log t, {}^3t\log t)$, since every graph point has it. The conjectural conclusion, transcendence degree at least 5, is consistent there, because $\pi$ enters as a separate generator.
  - Bases 2 and 3: the tuple is linearly dependent (for example, ${}^3 2\log 2 = 16\log 2$), so the criterion does not apply. Nothing false.
- **Height 2.** The same: Schanuel at the height-2 tuple.
- **Prior kill.** L8 row 23; obstruction log entry 15; `ROY_2001_EVALUATION.md`.

### Row 13. L10 §5, route 2: a function $\Psi$ with a separation bound on its integer values

- **Search.** I grepped `pitower/curriculum_memory` (outside `round7_ideas/`) and the `pitower/*.md` files for "route 2", "\Psi(", "separation bound", "separation theorem", "integer companion" and "companion object". No candidate $\Psi$ appears after Round 7.
  - The two hits in Round 8 Lean files (`round8_swarm/wave1/w1_a2_non_schanuel_reduction.lean` line 21; `round8_swarm/wave5/w5_b1_t2_general_and_lock3.lean` line 1461) are decoy-separation theorems, not separation bounds on a class.
  - The $\Psi$ in `DOUBLE_LOCK_LAURENT_TRANSCENDENCE.md` line 366 is an interpolation determinant. The file is dated 2026-11-29, before Round 7.
- **What the literature read today adds.** Roy 2013 is a proved small value estimate at a point of $\mathbb{G}_a \times \mathbb{G}_m$. It rules out a whole sequence, not one small value, so it is not a per-polynomial separation bound. Roy 2001 Theorem 1 characterizes $\alpha^d = e^{dy}$; at $(u\ell, N)$ that is H itself (row 12). Neither supplies the class route 2 needs. L10 Proposition 3.1 [P] applies to any candidate: an estimate of $\Psi({}^4\pi)$ is a direct proof that ${}^4\pi \ne N_0$, in another coordinate.
- **Verdict.** No candidate is known.

## 3. Candidate or kill

**Kill.**

- **The F1 test, row by row.**
  - Row 8: H supplies the whole hypothesis, as one atypical point of $W_N$, and the conclusion is empty at a point.
  - Row 12: the hypothesis holds at every graph point whatever H says, and the conclusion is Schanuel's inequality at the tuple, which is open and excluded by the anti-restatement clause.
  - Rows 1, 5 and 6: H supplies the hypothesis only through the integer $N$ and $-1$ (Fact A). The conclusion is a property that every integer has, or H itself.
  - All other rows: the hypothesis is not supplied.
- **The shape test.** LB in rows 1, 11 and 12; LD in rows 2, 6, 7 and 8; FN or N in rows 3, 4, 5 and 10. REL appears only in row 9, whose hypothesis H does not supply.
- **The common reason** is in §0. In one line: *H is one coincidence on a rank-one set (plus the kernel), and its data are those of the integer $N$. The theorems need more than that to fire. Run on the transcendental tower data, they conclude lower bounds, which M1 satisfies. Where H does feed a hypothesis in full, the conclusion is empty at a point (Ax–Schanuel), and where every graph point feeds it, the conclusion is Schanuel's inequality itself (Roy 2001).*
- **Exceptions.**
  - Row 9 (Gelfond's criterion, Roy 2013): the right conclusion type, with a hypothesis H does not supply.
  - Row 8: a hypothesis H supplies, with a conclusion that is empty at a point.
  - Row 12: a hypothesis every graph point supplies, with an open conclusion (Schanuel).
  - Row 13 is not a theorem family.

The anti-restatement clause and the transplant test apply only to a find. The transplant columns are filled for every row anyway:
- No row concludes anything false at base 2 or base 3.
- No height-2 transplant gives (SR$_2$). The only non-trivial height-2 output is the lower bound of row 1.

## 4. The one-paragraph question

*Is there any proved theorem, in any setting, that turns one coincidence into a further algebraic relation with linearly independent exponents?*

In the exponential setting, none was found. Outside it, yes, but none transfers.

- **Lifting theorems for $E$-functions and Mahler functions.** Beukers 2006 [M; the repository proved it over a number field in Strike 8, `ROUND8_DISCOVERY_REPORT.md` row R8.13, bearing none]:
  - One homogeneous algebraic relation among the values of $E$-functions at a regular non-zero algebraic point lifts to a relation between the functions.
  - That relation then specializes to relations at every other regular algebraic point.
  - The lifted relation is a relation between the functions, not a dependence of exponents.
  - Philippon and Adamczewski–Faverjon prove the analogue for Mahler functions [M].
- **Schneider's theorem on $j$** [M]. If $\tau$ and $j(\tau)$ are both algebraic, then $\tau$ is imaginary quadratic: one coincidence forces a quadratic relation.
- **Why they do not transfer.**
  - Each needs a linear differential system (or a Mahler system) over $\overline{\mathbb{Q}}(z)$, or the modular structure, together with an algebraic evaluation point.
  - The tower functions satisfy no linear differential equation with algebraic coefficients (Round 8 non-holonomy), and the points involved ($\pi$, $\ell$) are not algebraic.
  - Applied to $\exp$ itself, Beukers's lifting returns Lindemann–Weierstrass, a linear dependence.
  - Schneider's special points are the modular counterpart of a linear dependence: fixed points of $\mathrm{GL}_2^+(\mathbb{Q})$.

Where else I looked:

- **Linear-dependence theorems.** Lindemann–Weierstrass, Gelfond–Schneider, Baker, the six and five exponentials theorems; Ax–Schanuel and weak CIT; Laurent's Mordell–Lang for tori; Bombieri–Masser–Zannier, Maurin, Habegger, Pila–Zannier; Skolem–Mahler–Lech. All turn a deficit into a linear relation.
- **André–Oort and Ax–Schanuel for $j$** (Pila–Tsimerman). The modular relations $\Phi_M(j_1, j_2) = 0$ come from $\mathrm{GL}_2^+(\mathbb{Q})$ relations among the $\tau$'s.
- **Algebraicity theorems.** Gelfond's criterion and Roy 2013; Pólya, Pisot and Buck; Borel–Dwork, Pólya–Carlson, Calegari–Dimitrov–Tang. These do produce algebraic relations, but from infinitely many approximate or integral coincidences.
- **Existence theorems of exponential-algebraic closedness.** Brownawell–Masser, Mantova–Masser, Aslanyan–Kirby–Mantova, Gallinaro (L8 row 4). They create points with relations; they do not force relations at a given point.
- **Kirby's structure results.** Countably many essential counterexamples; Schanuel's inequality over $\mathrm{ecl}(\emptyset)$ (L8 rows 1 and 2). Both are silent inside $\mathrm{ecl}(\emptyset)$, where all the tower numbers lie.

Everything above is from memory except where §2 cites a source.

The pattern in the exponential setting is that of Schanuel's conjecture itself: every proved theorem traces a deficit to a linear or group structure. The free model M1($N$) shows that the algebra of exponential fields alone does not force a second relation from one coincidence.

## 5. Draft lines for `obstruction_log.jsonl`

These are for the coordinator. The log itself was not edited.

```json
{"candidate_id": "r9_move1_second_fact_classical_families", "entry_id": "obs_r9_move1_second_fact_kill", "failure_category": "DECOY_SURVIVAL", "track": "B_algebraic_independence", "rung": 9, "schema_version": "1.1", "margin": 0.0, "asymptotic_detail": "target=tet4_pi | 13 families (GS/Schneider-Lang, 6E/5E/4E, integer-valued entire, Fatou/Polya-Carlson/Borel-Dwork, Pisot, SML/Hadamard quotient, BMZ/Maurin/Habegger/Pila-Zannier/Laurent, Ax-Schanuel uniform, Gelfond/Philippon/Roy2013 criteria, Calegari-Dimitrov-Tang holonomy, Bays-Kirby-Wilkie, Roy 2001, L10 route-2 Psi) | no row with H supplying the whole hypothesis and a conclusion of shape SR/SR+/SN", "negative_constraint": "For a second fact from H (^4 pi = N), retire classical theorems fed by H: H puts algebraic values of exp only on Q log N + Q i pi (data of N and -1, present for every N without the tower); conclusions on the transcendental tower data are lower bounds that M1(N) satisfies; Ax-Schanuel is fed by H at an atypical point but its conclusion is empty at a point, and Roy 2001's hypothesis holds at every graph point (Waldschmidt's construction), so it returns Schanuel's inequality itself; the only proved relation-producing theorems (Gelfond criterion, Roy 2013 small value estimate) need values below the box-principle range at a fixed point, which one exact coincidence does not give.", "recorded_at": "coordinator to set"}
{"candidate_id": "r9_move1_second_fact_roy2001_restatement", "entry_id": "obs_r9_move1_roy2001_statement_correction", "failure_category": "ZERO_ESTIMATE_FAILURE", "track": "B_algebraic_independence", "rung": 9, "schema_version": "1.1", "margin": 0.0, "asymptotic_detail": "Roy 2001 (Acta Arith. 97, read from IMPAN): Conjecture 2 uses P in Z[X0,X1], D = d/dX0 + X1 d/dX1, small values at (sum m_j y_j, prod alpha_j^m_j) over a box, alpha_j arbitrary, conclusion trdeg >= l; equivalent to Schanuel for each l; Section 5 builds the small polynomials at every (y, e^y) by Waldschmidt's construction with no deficit; Theorem 1 at (u log pi, N) is equivalent to H. ROY_2001_EVALUATION.md and entry 15 analyze a different object (2l-variable polynomial on the ray z*x) and misplace the construction", "negative_constraint": "Cite Roy 2001 only in its two-variable subgroup form; at a graph point its hypothesis always holds, so the criterion at the tower tuple is Schanuel's inequality there (open); do not cite the 'Zariski closure dim 4' or 'T^3 constraint growth' counts of entry 15 as properties of Roy's criterion.", "recorded_at": "coordinator to set"}
```

## 6. Sources consulted today

- D. Roy, *An arithmetic criterion for the values of the exponential function*, Acta Arith. 97 (2001) 183–194, DOI 10.4064/aa97-2-6. IMPAN download; the author's page returns 404.
- D. Roy, *A small value estimate for $\mathbb{G}_a \times \mathbb{G}_m$*, Mathematika 59 (2013) 333–363; arXiv:1301.0663 (TeX source).
- M. Waldschmidt, *Open Diophantine Problems*, Moscow Math. J. 4 (2004); arXiv:math/0312440 (TeX source), Conjecture 3.2.
- M. Bays, J. Kirby, A. J. Wilkie, *A Schanuel property for exponentially transcendental powers*, Bull. LMS 42 (2010); arXiv:0810.4457 (TeX source).
- F. Calegari, V. Dimitrov, Y. Tang, *The unbounded denominators conjecture*, arXiv:2109.09040v3 (TeX source), §2.
- Search summaries only [V*]: the Wikipedia and MathWorld entries on the four exponentials conjecture, and Waldschmidt's survey on complex conjugation (for the proved cases of four exponentials).

## 7. Checks run and not run

**Run.**

1. Read the order's blocks and the definitions file.
2. Read the inputs the order names:
   - the W5-A5 table rows (`w5_a5_classical_theorem_audit.py` lines 72 to 245: name, status, tet4_pi and verdict fields) and the first part of the code of Test 2 (lines 454 to 520; read, not executed, so its output was not seen);
   - the Round 8 report, "Ideas Tried";
   - L10 Generation B §0, §3.1, §3.4, §3.5, §4 and §5;
   - L8 Fable kill §3 and §5;
   - L3 Fable kill §1 to §6, and `kill_L3.md` §4 (skimmed);
   - L2 Fable kill §1, §6 and §10, its lines on Pisot (grep), and `kill_L2.md` §2.7;
   - Wave 12 Fable memo §1 row `w12_b3` and §2;
   - `ROY_2001_EVALUATION.md`; obstruction log lines 13 to 17 and line 43.
3. Grepped `pitower/curriculum_memory` for prior treatments of rows 4 to 7 (Carlson, Dwork, Fatou, Pisot, Skolem, Hadamard quotient, Zannier, Habegger). The hits are cited in the rows.
4. Read the primary source of Roy 2001 (IMPAN PDF, text extracted with a zlib stream decoder written for this purpose; the decoder drops some symbols): Conjectures 1 and 2, Theorem 1, Theorem 3 (Waldschmidt), Proposition 2, and §5.
5. Read Waldschmidt's *Open Diophantine Problems* (arXiv:math/0312440), Conjecture 3.2.
6. Read Roy 2013 (arXiv:1301.0663): abstract, introduction, Theorem 1.1.
7. Read Bays–Kirby–Wilkie (arXiv:0810.4457), Theorems 1.1 to 1.3.
8. Read Calegari–Dimitrov–Tang (arXiv:2109.09040v3), §2, Theorem `abstract form`, Definition `holonomy ring`, Corollary `holonomy`.
9. Grepped the repository for a route-2 $\Psi$ after Round 7 (row 13): no candidate.
10. Did order-of-magnitude arithmetic for row 9(b): $\theta = u\ell \approx 1.534 \times 10^{18}$, so $e\theta \approx 4.17 \times 10^{18}$, using values from the definitions file. Mental arithmetic, not a script and not a certified computation.

**Not run.**

- No Lean (forbidden by the order). No Python computation on the mathematics: the only script was the PDF text extractor.
- No certified computation: none of the conclusions depends on digits.
- Stated from memory [M], with no step of the kill using a constant from them: Gelfond's criterion, Philippon's criterion, Schneider–Lang, six and five exponentials, Pólya–Carlson, Borel–Dwork, Pisot, Skolem–Mahler–Lech, the Hadamard quotient theorem, BMZ, Maurin, Habegger, Pila–Zannier, Laurent, Ax, Beukers 2006, the Mahler lifting theorems and Schneider's theorem on $j$.
- The proved four-exponential cases are from search summaries only [V*].
- The L3 §5 exponent count ($\kappa(r) < 4/3$) is quoted and not re-derived.
- The height-3 scale model was not used; it is required only for a candidate.
- No breaker from another model family has attacked this report.
- Downloads and the extractor script are in the session scratchpad. Nothing in the repository outside this output folder was written.
