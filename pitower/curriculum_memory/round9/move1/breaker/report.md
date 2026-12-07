# Round 9, Move 1, order `breaker`: report

Worker: Claude Opus 5.5. Started 2026-12-07T02:24Z (UTC). Status: all three tasks done. Tasks 1 and 2 are paper work; Task 3 is certified enclosures plus a PSLQ search.

Every mathematical claim below is `LLM-audited (unrefereed)` unless a line names a Lean declaration that states it, or a certified computation (two methods, intervals or exact arithmetic) backs it. "From the Lean statement" means a paper derivation from the exported statement of a kernel-checked theorem; the derivation itself is `LLM-audited`.

## Top of report (finds, failed controls, surprises)

- **Pass / kill.** No kill-or-change trigger fires: no F3, no failed control, no relation at a far super-root, and Proposition W holds in its scope. On the fourth pass condition ("Task 1 finds no statement of another shape"): Task 1 found statements of another shape that are false in M1, namely existence statements (next bullet). None bears on ${}^4\pi$: each is true at $t_N$ and under $E_{(\alpha)}$, where H holds. So the condition holds for statements that bear, and fails in its literal reading. The move stands, with one correction: M1 as built is not a decoy for quantified statements.
- **No find.** Task 1 found no statement of type F3.
- **Surprise (not a find).** M1 as built in Lean has **no fixed point of $E$**: "there is $z$ with $E(z) = z$" is false in M1($N$) for every $N$, and true in $\mathbb{C}$. The same holds for "there is $z$ with $E(z) = \pi z$" and similar equations. These statements have a shape other than (SR), (SR+) and (SN), and are false at the decoy. "There is $z$ with $E(z) = \pi z$" even meets the literal wording of F2 (proved in $\mathbb{C}$ by Hadamard's factorisation, about the tower configuration, false in M1($N$) for every $N$). It is not a find. The anti-restatement clause excludes it (true at $\pi$ whether or not H holds). It also fails the bearing test of F3: it is true at $t_N$ (with $t_N$ in place of $\pi$) and under $E_{(\alpha)}$, both configurations with fourth tower equal to $N$, by the same Hadamard argument. It is also true in the Bays–Kirby model over the tower base (L8 §2.2, `LLM-audited`). Truth values: M1 false (paper derivation from the Lean construction, lines in §1.3), M2 false (same construction, paper), $t_N$ true, $E_{(\alpha)}$ true, $\mathbb{C}$ true. Details in §1.3.
- **Controls behave.** Bases 2 and 3: H holds and the four values are dependent, with explicit relations (exact integers). No integer relation of degree at most 3 with coefficients up to $10^{10}$ at $t_2$, $t_3$, $t_{10}$ (600 digits; a planted relation of the same size was found by the same search). Height-3 scale model reproduced by two methods. No 1200-digit run was needed, since no relation appeared.

## Verdicts

| Item | Verdict | Basis |
|---|---|---|
| Proposition W within its stated scope | `ALIVE` (one breaker) | Proof checked (§1.1); it also holds with coefficients in $\mathbb{Q}(i)$ and in $\overline{\mathbb{Q}}$, and extends to exponential terms as W+ (§1.2) |
| (SR) and its truth values at M1, M2, bases 2 and 3 | `ALIVE` (one breaker) | False in M1 (§2.1), true in M2 (§2.2), true at bases 2 and 3 (§3.1, exact). The decoy values are paper derivations from the Lean statements; base values are exact |
| Claim that no statement of another shape exists | `ALIVE` (one breaker), within the classes tested in §1.4 | No F3 found. The only statements of another shape that are false in M1 for every $N$ are existence, counting and cardinality statements (§1.3). They are true at $t_N$ and under $E_{(\alpha)}$, where H holds, so they do not bear. Correction to the supporting argument: M1 as built does not cover quantified statements; $t_N$, $E_{(\alpha)}$ and the Bays–Kirby model do, for the ones found |

## 1. Task 1: Proposition W and other shapes

### 1.1 The proof of Proposition W

**Statement checked.** Fix $N \ge 2$. $S$ is a Boolean combination of equations $P(\pi, \ell, v, u, w) = 0$ with $P \in \mathbb{Q}[X_1, \dots, X_5]$. If $S$ is false in M1($N$), then in $(\mathbb{C}, \exp)$: $S \Rightarrow \neg(w = N \wedge \mathrm{AI}_4)$, which is (SR) for that $N$. (The hypothesis "$S$ true in $\mathbb{C}$" is not used by the implication.)

**Steps, each checked.**

1. An atom $P = 0$ holds at a point $p$ iff $P \in I(p) := \{Q : Q(p) = 0\}$. So the truth value of $S$ at $p$ is a function of $I(p)$ alone. Correct.
2. In M1($N$) the tuple is $p_K = (\pi_K, \ell, w_2, w_3, N)$, and $\pi_K, \ell, w_2, w_3$ are algebraically independent over $\mathbb{Q}$ (§2.1, two derivations). For $Q \in \mathbb{Q}[X]$, write $Q = (X_5 - N)A + B(X_1, \dots, X_4)$ (division by a monic polynomial in $X_5$). Then $Q(p_K) = B(\pi_K, \ell, w_2, w_3)$, which is $0$ iff $B = 0$. So $I(p_K) = (X_5 - N)$. Correct.
3. If in $\mathbb{C}$ we have $w = N$ and $\mathrm{AI}_4$, the same computation gives $I(p_\mathbb{C}) = (X_5 - N)$, so $S$ has the same truth value at $p_\mathbb{C}$ as at $p_K$, namely false. Correct.
4. Hence $S$ true in $\mathbb{C}$ forces $\neg(w = N \wedge \mathrm{AI}_4)$. Correct.

**Coefficients in $\mathbb{Q}(i)$.** It still holds, and so does the version with coefficients in $\overline{\mathbb{Q}}$ (any embedding). Reason: elements algebraically independent over $\mathbb{Q}$ stay algebraically independent over any algebraic extension of $\mathbb{Q}$ (transcendence degree does not change under algebraic base change). So steps 2 and 3 hold with $\mathbb{Q}(i)[X]$ or $\overline{\mathbb{Q}}[X]$ in place of $\mathbb{Q}[X]$. The identification of $i$ with $i_K$ or with $-i_K$ does not matter: the ideal is $(X_5 - N)$ either way. In M1 as built, $i_K$ is `Complex.I` and $E(q\,i_K\pi_K) = e^{q\pi i}$ (`qRoot`, `ExponentialFieldBarrier.lean:620`; seed, `HeightUniformBarrierAndNivenExp.lean:1527`), so roots of unity named by $E$ also match $\mathbb{C}$.

**Scope note.** The consequence "every such $S$ false in M1($N$) for every $N$ implies (SR)" is correct but weak in one direction: (SR) is stated for a fixed $N$, and $S$ is false in every M1($N$), so $S$ implies (SR) for every $N$ at once. Nothing more is claimed.

Verdict: `ALIVE` within its stated scope (one breaker; a second breaker of another family is needed for `ALIVE` under Round 7 §13).

### 1.2 Further named terms

**Answer.** Yes for exponential terms, with one proviso on branches of logarithms; "cannot be stated" for constants that are not exponential terms. All `LLM-audited (unrefereed)`.

**Terms covered.** An *exponential term* $t_j = E(a_j)$, $j = 1, \dots, k$, where $a_j$ is a polynomial over $\overline{\mathbb{Q}}$ in the five tower values and $t_1, \dots, t_{j-1}$. Examples: $e = E(1)$, $e^\pi = E(\pi)$, $\pi^e = E(\ell\,E(1))$, $e^{\pi\sqrt{163}}$, $2^{\pi} $ once $\log 2$ is named. A *logarithm term* is a new point $a_j$ with $E(a_j) = b_j$ named ($\log 2$, $\log 3$, $\log(e^\pi + 1)$).

**Extended Proposition W (W+).** Let $S$ be a Boolean combination of polynomial equations over $\overline{\mathbb{Q}}$ in the tower values and $t_1, \dots, t_k$. If $S$ is false in M1($N$), then in $\mathbb{C}$: $S \Rightarrow \big({}^4\pi = N \Rightarrow I_\mathbb{C} \supsetneq I_{M1}\big)$, where $I$ is the ideal over $\overline{\mathbb{Q}}$ of the point $(\pi, \ell, v, u, w, t_1, \dots, t_k)$. A polynomial in $I_\mathbb{C} \setminus I_{M1}$ is a relation, between the entries $(x, a_1, \dots, a_k)$ and their exponentials, that M1($N$) does not satisfy: that is (SR+).

**Proof.**

1. *M1 is free over $D_0$.* Exported: defect at most 1 (`SatisfiesSchanuelDefectSubspace K E 1`, line 1843), so $\delta(V') \ge -1$ for every finite-dimensional $V'$. And $\delta(D_0) = 4 - 5 = -1$ (§2.1). So for $V' \supseteq D_0$: $\mathrm{trdeg}(F(V')/F(D_0)) \ge \dim(V'/D_0)$.
2. *Ideal in M1.* Go through $j = 1, \dots, k$. If $a_j \notin D_0 + \mathrm{span}_\mathbb{Q}(a_i : i < j)$, call $j$ free. Put $V' = D_0 + \mathrm{span}(a_1, \dots, a_k)$, of dimension $5 + \#\{\text{free } j\}$. $F(V')$ is algebraic over $F(D_0)(t_j : j \text{ free})$, because each $a_j$ is a polynomial in earlier generators, each non-free $t_j$ has a power equal to a monomial in earlier values, and $E(q a)$ is a root of a power of $E(a)$. By step 1 the free $t_j$ are algebraically independent over $F(D_0)$. So $I_{M1}$ is generated by $X_5 - N$, the linear relations $P_j$ that make $j$ non-free, and the binomial relations $t_j^M = (\text{monomial})$ they imply.
3. *Inclusion $I_{M1} \subseteq I_\mathbb{C}$ under H, by induction on $j$.* $X_5 - N \in I_\mathbb{C}$ by H. If $j$ is non-free, $P_j$ involves only earlier coordinates, so $P_j \in I_\mathbb{C}$ by induction: the same linear relation holds in $\mathbb{C}$, and since $\exp$ is a homomorphism the same binomial relation holds. The irreducible factor of the binomial that $t_j$ satisfies is the same in both when its roots are conjugate over the earlier field; they can fail to be conjugate only through algebraic constants (roots of unity, roots of $N$). M1 as built takes them as $\mathbb{C}$ does under H: $E(q\,i_K\pi_K) = e^{q\pi i}$ (`qRoot`, `ExponentialFieldBarrier.lean:620`) and $E(q\,w_3\ell) = N^q$ with the principal branch, a positive real (`qPow`, line 565), which is $e^{q u\ell}$ when $u\ell = \log N$.
4. *Conclusion.* $S$ has different truth values at the two points, so $I_\mathbb{C} \ne I_{M1}$; with step 3, $I_\mathbb{C} \supsetneq I_{M1}$.

**Logarithm terms.** A logarithm is defined in M1 only up to the kernel. M1 has kernel exactly $2i\pi_K\mathbb{Z}$: on $D_0$ the seed gives $E(c_0 y_0 + \dots + c_4 y_4) = e^{c_0\pi i}\,\pi_K^{c_1} w_2^{c_2} w_3^{c_3} N^{c_4}$ (principal branches), which is 1 only when $c_1 = c_2 = c_3 = c_4 = 0$ and $c_0 \in 2\mathbb{Z}$ (paper); and the kernel of the limit map is the kernel of the seed map by the kernel-checked theorem `elaExp_ker` (`ExponentialFieldBarrier.lean:3870`). Choose the logarithms of a multiplicative basis of the named arguments freely, and define the others by the integer relations that the principal logarithms satisfy in $\mathbb{C}$. Then the $\mathbb{Q}$-linear relations among the named logarithms, $i\pi$ and $u\ell$ are the same in both, and steps 1 to 4 apply (a new logarithm point adds one new generator, the logarithm itself, so step 1 makes it transcendental over everything before). Without this choice of branches a statement such as "$\log 4 = 2\log 2$" can be false in M1 and true in $\mathbb{C}$ for a reason that has nothing to do with H.

**Not covered.**

- Constants that are not exponential terms ($\Gamma(1/4)$, $\zeta(3)$, Catalan's constant): cannot be stated in M1 as built. One can interpret them by elements of $K$ chosen generic over the finitely generated field in play, with any proved algebraic relations to $\pi$ imposed. Every proved theorem about them I know (Chudnovsky, Nesterenko: $\pi$, $e^\pi$, $\Gamma(1/4)$ algebraically independent) mentions only $\pi$ and $e^\pi$, never $\ell, v, u$; it then holds in that interpretation, since $E(\pi_K)$ is generic over $F(D_0)$ by step 1. This agrees with L8 §2.1.
- Analytic statements (series, integrals, sizes): cannot be stated in M1. They must be tested at $t_N$ and under $E_{(\alpha)}$ (L8 §2.3); not done here beyond Task 3.

### 1.3 Quantifiers

**Question.** Is "there is $z$ with $E(z) = z$" false in M1 as built? Answer: **false in M1($N$) for every $N \ge 2$** (paper derivation from the Lean definitions, `LLM-audited`). In $\mathbb{C}$ it is true: $e^z - z$ is entire of order 1 and not of the form $P(z)e^{az}$, so by Hadamard's factorisation it has infinitely many zeros.

**The lines that decide it.** In `tower_barrier_core` the witness is $K$ = `elaField P₀` with $E$ = `elaExp P₀` (`HeightUniformBarrierAndNivenExp.lean:1884, 1905, 1906`), for the seed of `exists_tower_seed` (line 1487). `elaField` is the union of the stage fields of `elaChain` (`ExponentialFieldBarrier.lean:3716, 3562`). `elaExp` (line 3832) is built from `elaExpC` (line 3807), which agrees with the stage map at any stage whose domain contains the point (`elaExpC_eq_stage`, line 3812), and every element of $K$ lies in the domain of some stage (`elaChain_mem_D_eventually`, line 3623). The stages are made by `elaStepAt` (line 3531): either `stepE` (extend the domain to one new $a \in F$) or `stepL` (add one new logarithm $s$). M2 uses the same construction (`Round8Tet4WeakeningChain.lean:1788, 1790`). The facts used:

- `PartialExpSubfield` (line 2794): each stage field $F_n$ is relatively algebraically closed in $\mathbb{C}$ (`hF_algCl`), $D_n \subseteq F_n$, and $E_n$ takes values in $F_n$ (`hE_mem`).
- `stepE_spec` (line 2995): $D_{n+1} = D_n + \mathbb{Q}a$ with $a \in F_n$, and $E(a)$ not algebraic over $F_n$.
- `stepL_spec` (line 3138): $D_{n+1} = D_n + \mathbb{Q}s$ with $s$ not algebraic over $F_n$ and $E(s) = b \in F_n$.
- Seed: $D_0 = \mathrm{span}_\mathbb{Q}(i\pi_K, \ell, \pi_K\ell, w_2\ell, w_3\ell)$ with $E$ as in §1.2 (factors `U` at lines 1527 to 1531, product `E₀` at line 1552).

**Argument.** Every element of the domain enters at the seed or at one step, as $d + qz_0$ with $d$ in the old domain, $z_0$ the new point and $q \ne 0$.

- `stepE`: $E(d + qa) = E(d)E(qa)$; $E(qa)$ is transcendental over $F_n$ (a power of it is a non-zero power of $E(a)$), $E(d) \in F_n$, while $d + qa \in F_n$. So $E(d + qa) \ne d + qa$.
- `stepL`: $E(qs)$ is algebraic over $F_n$, hence in $F_n$ (relatively algebraically closed), so $E(d + qs) \in F_n$, while $d + qs \notin F_n$. So they differ.
- Seed: $d = c_0 i\pi_K + \ell(c_1 + c_2\pi_K + c_3 w_2 + c_4 w_3)$ and $E(d)$ is algebraic over $\mathbb{Q}(\pi_K, w_2, w_3)$. If some $c_1, \dots, c_4 \ne 0$, then $d$ is transcendental over $\overline{\mathbb{Q}(\pi_K, w_2, w_3)}$ (the four generators are independent), so $d \ne E(d)$. Otherwise $d = c_0 i\pi_K$ and $E(d)$ is a root of unity; equality would need $d$ algebraic, so $c_0 = 0$ and $E(0) = 1 \ne 0$.

The same argument shows that M1 has no solution of $E(z) = f(z)$ outside $D_0$ for any non-constant rational function $f$ over the seed field, and none at all for $f(z) = z$ or $f(z) = \pi_K z$. So M1 as built fails the existence of zeros of exponential polynomials that Hadamard's theorem gives in $\mathbb{C}$.

**Truth values at each decoy.**

| Statement | $\mathbb{C}$ | M1($N$) | M2($N$) | $t_N$ | $E_{(\alpha)}$ |
|---|---|---|---|---|---|
| $\exists z\; E(z) = z$ | true | false | false | true | true |
| $\exists z\; E(z) = \pi z$ ($\pi$ read as the base: $\pi_K$, $t_N$) | true | false | false | true | true |

- $\mathbb{C}$ and $t_N$: $e^z - cz$ ($c \in \{1, \pi, t_N\}$) is entire of order 1. If it had finitely many zeros it would equal $P(z)e^{bz}$ with $P$ a polynomial; then $e^z - P(z)e^{bz} - cz = 0$, and exponentials with distinct exponents are linearly independent over polynomials, which is impossible whether $b = 1$, $b = 0$ or neither. So infinitely many zeros. At $t_N$ the exponential is $\exp$ itself, and the base $t_N$ has fourth tower $N$, so H holds there.
- $E_{(\alpha)}(z) = e^{\alpha z}$ with $\alpha = \pi/t_N$: the same argument for $e^{\alpha z} - cz$ with $c \in \{1, t_N\}$. Its "$\pi$" is $t_N$ and its fourth tower is $N$, so H holds there.
- M2: same construction and same argument; at the seed, $d = c_0 i\pi_K + \ell(c_1 + c_2\pi_K + c_3 w_2)$ with $\pi_K = N/w_2 - w_2$, and $c_1 + c_2\pi_K + c_3 w_2 = 0$ forces $c_2 N = 0$, so all $c_j = 0$. Paper derivation.

**Does it bear on ${}^4\pi$? No.**

- The statement never uses H: it is true in $\mathbb{C}$ whatever ${}^4\pi$ is, so it is excluded by the anti-restatement clause.
- It is true at $t_N$ and under $E_{(\alpha)}$, both with fourth tower $N$ (table above; Hadamard's factorisation theorem, with the short derivation above `LLM-audited`). So it is a decoy under §6.3 by the decoys the definitions file already supplies.
- It also holds in the Bays–Kirby model $\mathbb{M}(F_\mathrm{base})$ over the tower base with ${}^4\pi_K = N$ (L8 §2.2). There strong exponential-algebraic closedness applies to the curve $\{w = f(z)\}$, which is rotund and free for non-constant $f$, so solutions exist (infinitely many, generic over any finite set). The base is the same seed, so $\pi_K, \ell, w_2, w_3$ stay independent, and H holds. M1's base has standard kernel and principal division data, which is what that construction asks for; L8's unchecked item (that the tower base with chosen division sequences meets the paper's definition of a base in every detail) remains unchecked here.
- Compared with L8 §2.2: L8 proposed the upgraded barrier but did not observe that M1 as built fails these statements. M1 is therefore *not* a decoy for quantified statements. For the statements found here, $t_N$ and $E_{(\alpha)}$ are decoys at the level of a classical theorem, and the Bays–Kirby model is one at `LLM-audited` level that also keeps $\pi_K, \ell, w_2, w_3$ independent.

**Other existence statements.** "$E(z) = \pi z$ has a solution", "$E(z) = f(z)$ has a solution for every non-constant polynomial $f$ over $\mathbb{Q}(\pi, \ell, v, u)$" (from Hadamard, as above), and counting forms ("infinitely many"): all false in M1 as built, all true at $t_N$, under $E_{(\alpha)}$ (Hadamard, as above; the coefficients are read in the decoy's own tower) and in $\mathbb{M}(F_\mathrm{base})$; none uses H. Statements about the kernel ("every logarithm of $\pi$ lies in $\ell + 2i\pi\mathbb{Z}$", "the kernel is cyclic"): true in both $\mathbb{C}$ and M1 (standard kernel, §1.2).

### 1.4 Hunt for F3

**Result: no F3 found.** Classes examined, each against the decoys (all `LLM-audited`):

| Class | Example | Truth in M1($N$) | Bears on ${}^4\pi$? |
|---|---|---|---|
| Quantifier-free, tower values only | any Boolean combination | covered by W: false in M1 implies (SR) | shape (SR) |
| Quantifier-free with exponential and logarithm terms | $e^\pi$, $\pi^e$, $\log 2$ | covered by W+ (§1.2): false in M1 implies (SR+) | shape (SR+) |
| Universal transcendence theorems | Lindemann–Weierstrass, Gelfond–Schneider, Baker, six exponentials, Nesterenko | true: an instance whose hypotheses make all exponentials algebraic cannot span a space containing $\ell$ (as $E(\ell) = \pi_K$ is transcendental), and an instance of dimension at most 4 cannot contain $D_0$; off $D_0$, $\delta \ge 0$ holds (`tower_barrier_core`, last conjunct). Proved lower bounds of the form $\mathrm{trdeg} \ge c$ for fixed small $c$ are weaker than defect 1 when the span does contain $D_0$ | no (L8 §2.1) |
| Existence and counting | $\exists z\,E(z) = z$; $\exists z\,E(z) = f(z)$ for non-constant polynomial $f$ | **false in M1 as built** (§1.3) | no: true at $t_N$ and under $E_{(\alpha)}$, where H holds (Hadamard), and in $\mathbb{M}(F_\mathrm{base})$; never uses H |
| Exponential-algebraic closure | Kirby's relative Schanuel property over ecl-closed sets | true in every exponential field; the whole tower lies in $\mathrm{ecl}(\emptyset)$ in both $\mathbb{C}$ and M1 | no |
| Cardinality, topology, order | $K$ uncountable; $E$ continuous for a complete absolute value; a real closed $R$ with $E(R) = R_{>0}$ containing the tower | false or cannot be stated in M1 | no: $\mathbb{M}(F_\mathrm{base})$ has size continuum; the analytic and order structure is present at $t_N$ (real, ${}^4t_N = N$) and under $E_{(\alpha)}$, so these are Lock 2 questions (L8 §2.3), and "cannot be stated" is not "false" |
| Automorphisms | an involution of $(K, E)$ fixing the tower and moving $i$ (complex conjugation) | not decided here (would follow from uniqueness of the free closure over the seed, not checked) | no: true at $t_N$ whatever H says; never uses H |
| Integrality of $N$ | (SN) | excluded by the order | shape (SN) |

The only statements of another shape that are false in M1($N$) for every $N$ are the existence and counting statements (and cardinality), and they do not bear, because they are true at $t_N$ and under $E_{(\alpha)}$. So the third verdict is `ALIVE` within the classes of this table, with a correction to the supporting argument: M1 as built does not cover quantified statements. Statements outside these classes were not tested.

**Transplant test.** Not applicable: no candidate find.

## 2. Task 2: the models (on paper, from the Lean statements)

### 2.1 M1: $\pi_K, \ell, w_2, w_3$ are algebraically independent, so (SR) is false there

**Derivation A, from the exported statement of `lock1_t42_kills_lattice_without_pureRelativeStep` (`Round8Tet4WeakeningChain.lean:1826`).**

- Exported: `Module.finrank ℚ V₃ = 4` with $V_3$ the $\mathbb{Q}$-span of the vector $(i_K\pi_K, \ell, \pi_K\ell, w_2\ell)$ (lines 1834 and 1836). Four vectors spanning a space of dimension 4 are $\mathbb{Q}$-linearly independent.
- Exported: `ExpFieldSchanuelLe K E 4` (line 1841). Applied with $n = 4$ to $\lambda = (i_K\pi_K, \ell, \pi_K\ell, w_2\ell)$: $4 \le \mathrm{trdeg}_\mathbb{Q}\,\mathbb{Q}(\lambda, E(\lambda))$.
- $E(\lambda) = (-1, \pi_K, w_2, w_3)$ (lines 1831 to 1833). So the field is $\mathbb{Q}(i_K\pi_K, \ell, \pi_K\ell, w_2\ell, \pi_K, w_2, w_3)$, which lies inside $\mathbb{Q}(i_K, \pi_K, \ell, w_2, w_3)$; since $i_K^2 = -1$ (line 1830), that field is algebraic over $\mathbb{Q}(\pi_K, \ell, w_2, w_3)$.
- So $4 \le \mathrm{trdeg}\,\mathbb{Q}(\pi_K, \ell, w_2, w_3) \le 4$, and the four are algebraically independent.

**Derivation B, from the construction.** Lines 1845 to 1850: `tower_barrier_core 2 N` supplies `hg_ind : AlgebraicIndependent ℚ g` with `g : Fin 4 → K` (`HeightUniformBarrierAndNivenExp.lean:1872`, conjunct `AlgebraicIndependent ℚ g`), and the proof sets `ℓ := g 0`, `π_K := g 1`, `w₂ := g 2`, `w₃ := g 3`. So the independence is a hypothesis in hand inside the Lean proof; it is not exported by the theorem statement (only the pairs $(\pi_K, w_2)$ and $(\pi_K, w_3)$ are).

**(SR) in M1.** Hypothesis: $E(w_3\ell) = N$ (line 1833). Conclusion "the four values are dependent": false by the above. So (SR) is false in M1($N$) for every $N \ge 2$. Confirmed.

### 2.2 M2: the conclusion of (SR) holds

- **From the exported statement of `lock1_degenerate_kills_pureRelativeStep_alone` (line 1991).** It exports `ExpFieldPureRelativePredimStep` (line 2002), $w_3$ not rational (line 2003), and `¬ ExpFieldPureStepAndConditionalTowerTrdeg2 K E V₃ V₄ π_K w₂ w₃ N` (line 2004). Unfolding the definition (lines 144 to 151): the first conjunct holds and the antecedent "$w_3$ not rational" holds, so the consequent fails: $\mathrm{trdeg}\,\mathbb{Q}(\pi_K, w_2, w_3, N) < 2$. Hence $\pi_K, w_2, w_3$ are algebraically dependent, and so are $\pi_K, \ell, w_2, w_3$. The conclusion of (SR) holds; its hypothesis holds (line 1998). So (SR) is true in M2($N$).
- **From the construction.** Line 2162 (`hw₂_alg_pi`): $w_2^2 + \pi_K w_2 - N = 0$, an explicit relation; it follows from `hw₃_sum` (line 2141, $w_3 = \pi_K + w_2$) and `hw₂_mul_w₃` (line 2144, $w_2 w_3 = N$).

Confirmed.

### 2.3 M2: $\delta(V_3) = -2$

- Lines 2006, 2010, 2011: `gen : Fin 2 → ℂ` algebraically independent over the algebraic closure of $\mathbb{Q}$ in $\mathbb{C}$; $\ell_\mathbb{C} = $ `gen 0`, $w_{2,\mathbb{C}} = $ `gen 1`.
- Lines 2017 and 2018: $\pi_\mathbb{C} = N/w_{2,\mathbb{C}} - w_{2,\mathbb{C}}$ and $w_{3,\mathbb{C}} = N/w_{2,\mathbb{C}}$. Both lie in $\mathbb{Q}(w_{2,\mathbb{C}})$.
- Line 2129: the model is `exists_ela_model_from_seed` with an injective field map $\iota$ from the seed field into $K$ carrying $(\ell_\mathbb{C}, \pi_\mathbb{C}, w_{2,\mathbb{C}}, w_{3,\mathbb{C}})$ to $(\ell, \pi_K, w_2, w_3)$ (lines 2134 to 2146). An injective field map preserves transcendence degree.
- $F_3 = \mathbb{Q}(V_3 \cup E(V_3))$. Each element of $E(V_3)$ is a product of rational powers of $-1, \pi_K, w_2, w_3$, hence algebraic over $\mathbb{Q}(\pi_K, w_2, w_3)$ (if $q = a/b$ then $E(q\lambda)^b = E(\lambda)^a$). Each element of $V_3$ lies in $\mathbb{Q}(i_K, \pi_K, \ell, w_2)$. So $F_3$ is algebraic over $\mathbb{Q}(\ell, w_2)$ and contains $\ell, w_2$: $\mathrm{trdeg}\,F_3 = 2$.
- $\dim V_3 = 4$ (line 2001). So $\delta(V_3) = 2 - 4 = -2$.

Confirmed: $\delta(V_3) = -2$ in M2 as built. From the exported statement alone one gets only $\delta(V_3) \le -2$ (trdeg of $\mathbb{Q}(\pi_K, w_2, w_3) = 1$ from §2.2, plus at most 1 for $\ell$); the value $-2$ needs the construction. M2 has defect at least 2, as the definitions file says.

### 2.4 Defect at most 1 forces (P) to fail

**Claim.** Let $(K, E)$ be an exponential field of characteristic 0 with $\pi_K$ transcendental, $E(i\pi_K) = -1$, $E(\ell) = \pi_K$, $E(\pi_K\ell) = w_2$, $E(w_2\ell) = w_3$, $E(w_3\ell) = N$ with $N \ge 2$ an integer, $\dim V_3 = 4$, and $\delta(V_3) \ge -1$. Then (P) fails.

**Proof (`LLM-audited`).** Put $x_4 = w_3\ell$ and $F_j = \mathbb{Q}(V_j \cup E(V_j))$.

1. *If $x_4 \notin V_3$*, then $\dim V_4 = 5$. $x_4 = w_3 \ell \in F_3$ (as $w_3 = E(w_2\ell) \in E(V_3)$ and $\ell \in V_3$). Every element of $E(V_4)$ is $E(y)\,E(qx_4)$ with $y \in V_3$, and $E(qx_4)$ is a root of a power of $N$, so algebraic. Hence $F_4$ is algebraic over $F_3$, $\mathrm{trdeg}\,F_4 = \mathrm{trdeg}\,F_3$, and $\delta(V_4) = \delta(V_3) - 1 < \delta(V_3)$: (P) fails. (This case uses no defect bound.)
2. *If $x_4 \in V_3$*, write $x_4 = a\,i\pi_K + b\ell + c\pi_K\ell + d w_2\ell$ with $a, b, c, d \in \mathbb{Q}$ and let $M \ge 1$ clear denominators. Applying $E$ to $Mx_4$:
   $$N^M = (-1)^{Ma}\,\pi_K^{Mb}\,w_2^{Mc}\,w_3^{Md}. \tag{R1}$$
   $(b, c, d) = 0$ would give $N^M = \pm 1$, impossible; so (R1) is a non-trivial relation among $\pi_K, w_2, w_3$. Also
   $$\ell\,(w_3 - b - c\pi_K - d w_2) = a\,i\pi_K. \tag{R2}$$
   - If $a \ne 0$: the bracket is non-zero (else $\pi_K = 0$), so $\ell \in \mathbb{Q}(i, \pi_K, w_2, w_3)$, and (R1) gives $\mathrm{trdeg}\,\mathbb{Q}(\pi_K, w_2, w_3) \le 2$. So $\mathrm{trdeg}\,F_3 \le 2$.
   - If $a = 0$: $\ell \ne 0$ (else $\pi_K = E(0) = 1$), so $w_3 = b + c\pi_K + d w_2$. Substituting in (R1): $\pi_K^{Mb} w_2^{Mc} (b + c\pi_K + d w_2)^{Md} = \pm N^M$. As a Laurent polynomial identity in two free variables this is impossible: if two of $b, c, d$ are non-zero the linear factor is not a monomial, so $d = 0$, then $b = c = 0$, a contradiction; if only $b \ne 0$ then $\pi_K^{Mb} = \pm N^M$ contradicts $\pi_K$ transcendental; if only $c \ne 0$ the left side is $w_2^{Mc}$, not constant; if only $d \ne 0$ it is $(d w_2)^{Md}$, not constant. So $\pi_K, w_2$ are dependent, $w_3 \in \mathbb{Q}(\pi_K, w_2)$, $\mathrm{trdeg}\,\mathbb{Q}(\pi_K, w_2, w_3) \le 1$, and $\mathrm{trdeg}\,F_3 \le 2$.
   - Either way $\delta(V_3) \le 2 - 4 = -2$, against $\delta(V_3) \ge -1$.

So under the hypotheses only case 1 occurs, and (P) fails. Confirmed. Remark: the defect bound is used only at $V_3$; the case $x_4 \in V_3$ is exactly the M2 shape, which needs defect at least 2.

## 3. Task 3: controls and far decoys

Scripts and outputs in this folder: `height3_and_bases.py` → `height3_and_bases.txt`; `superroots_pslq.py` → `superroots_pslq_600.txt` (log `run_600.log`); `pslq_positive_control.py` → `pslq_positive_control.txt`. Run with `pitower/.venv/bin/python -I` (mpmath 1.3.0, gmpy2 2.3.2, MPFR 4.2.2).

### 3.1 Bases 2 and 3 (exact integer arithmetic)

Write $(X_1, X_2, X_3, X_4) = (b, \log b, b^b, {}^3b)$.

- **Base 2.** $2^2 = 4$, $2^4 = 16$, $2^{16} = 65536$: H holds with $N = 65536$. Relations (each checked to be $0$): $X_1 - 2$, $X_3 - 4$, $X_4 - 16$, $X_3 - X_1^2$, $X_4 - X_3^2$.
- **Base 3.** $3^3 = 27$, $3^{27} = 7625597484987$; ${}^43 = 3^{7625597484987}$ is an integer because the exponent is a positive integer (not expanded). Relations: $X_1 - 3$, $X_3 - 27$, $X_3 - X_1^3$, $X_4 - 7625597484987$, $X_4 - X_3^9$.
- So the conclusion of (SR) holds at both bases, as it must. Proposition W, W+ and §2.4 conclude nothing about integrality at these bases: W and W+ are reductions to (SR) and (SR+), and §2.4 assumes $\pi_K$ transcendental, which fails at $b = 2, 3$.

### 3.2 Far super-roots $t_2$, $t_3$, $t_{10}$

**Enclosures (certified, two methods).** For each $N$ the root of $F(t) = {}^3t\,\log t - \log N$ was located by Newton's method, then bracketed by dyadic endpoints $lo < hi$ with $hi - lo = 2^{-2080}$, at working precision 2121 bits (600 digits plus 128 guard bits).

- Method A, `mpmath.iv`: $F(lo) < 0 < F(hi)$ certified; the tuple enclosed by evaluating on $[lo, hi]$.
- Method B, MPFR with directed rounding: every map in the chain is increasing in $t$ on $t > 1$ with positive operands, so a RoundUp chain at $lo$ bounds $F(lo)$ above and a RoundDown chain at $hi$ bounds $F(hi)$ below; $F(lo) < 0 < F(hi)$ certified; lower bounds of the tuple from a RoundDown chain at $lo$, upper bounds from a RoundUp chain at $hi$.
- Both methods agree: for every component the two enclosures overlap, and the iv enclosure contains the MPFR one. Relative width of the intersection is below $10^{-625}$ for every component.

| $N$ | $t$ | $\log t$ | $t^t$ | ${}^3t$ |
|---|---|---|---|---|
| 2 | 1.4466014324298641746 | 0.36921696563707689375 | 1.7059289334415133087 | 1.8773437980130001721 |
| 3 | 1.5636279032848405488 | 0.44700870031647142270 | 2.0116499919192101261 | 2.4576977761066363577 |
| 10 | 1.7343124869733986325 | 0.55061107375620877795 | 2.5984929976102600500 | 4.1818721103556108213 |

(Values truncated to 20 digits for display; the definitions file's $t_2, t_3, t_{10}$ agree.)

**Relation search (numerical evidence, not certified).** `mpmath.pslq` at 600 digits on the 35 monomials of total degree at most 3 in $(t, \log t, t^t, {}^3t)$, tolerance $10^{-560}$, `maxcoeff` $= 6 \times 10^{10}$ (at least $\sqrt{35} \times 10^{10}$, so it covers every integer vector with all entries at most $10^{10}$).

| $N$ | Result | Steps | Norm bound printed by mpmath at stop |
|---|---|---|---|
| 2 | no relation | 31932 | $6.59 \times 10^{10}$ |
| 3 | no relation | 31610 | $6.25 \times 10^{10}$ |
| 10 | no relation | 31719 | $6.18 \times 10^{10}$ |

Each run stopped because the norm bound passed `maxcoeff`, not because it ran out of steps (limit $10^6$). mpmath prints $1/\max_{j,k}|h_{jk}|$ (maximum over all entries of $H$, not only the diagonal) divided by 100. That is at most one hundredth of the standard PSLQ lower bound $1/\max_j|h_{jj}|$ on the norm of any relation, so the printed value is conservative. No relation with coefficients up to $10^{10}$ exists at these three super-roots, to the extent that floating-point PSLQ at 600 digits is reliable. The 1200-digit re-check was not run, since there was nothing to re-check.

**Positive control.** Same setting at $t_{10}$, with ${}^3t$ replaced by $X_4' = (c_1 t + c_2\,t^t\log t + c_3\,t\log^2 t + c_5)/c_4$ for random $c_i$ between $10^8$ and $10^9$. PSLQ returned exactly the planted vector $(c_5, -c_4, c_2, c_1, c_3)$ on the five monomials at step 21931, residual $5 \times 10^{-592}$. The search does detect relations of this size.

### 3.3 Height-3 scale model

Two methods at 400 bits (`mpmath.iv`; MPFR RoundDown and RoundUp chains from the two roundings of $\pi$):

- ${}^3\pi \in [1340164183006357435.297449129640131415099\ldots]$ by both; integer part $1340164183006357435$ (both endpoints, both methods), fractional part $0.297449129640131\ldots$ (both).
- $s$: the root of ${}^3x = 1340164183006357435$ below $\pi$, bracketed with certified signs by both methods.
- $\pi - s = 2.19478785828 \times 10^{-21}$ (both methods agree to the 12 digits shown). This confirms the value $2.19 \times 10^{-21}$ in the definitions file.

## 4. Obstruction log

No kill, so no line is drafted. Note for the coordinator (not a log line): M1 as built is not a decoy for quantified statements (§1.3); the decoy for them is the Bays–Kirby model of L8 §2.2, still `LLM-audited`. If the coordinator wants this recorded, a `barrier`-row note naming both models would fit better than an obstruction entry.

## Checks run

- Read the Lean statements and proofs of M1 (lines 1826 to 1990) and M2 (lines 1991 to 2255), the predicate definitions (lines 57 to 151), `tower_barrier_core` (line 1872), the seed `exists_tower_seed` (line 1487), `qRoot` and `qPow` (`ExponentialFieldBarrier.lean:565, 620`), `SatisfiesSchanuelDefectSubspace` (`BarrierSchanuelDefectAndEulerGs.lean:111`), the ELA chain definitions and step specifications (`ExponentialFieldBarrier.lean:2794, 2835, 2995, 3138, 3255, 3531, 3562`), the limit field and map (`ExponentialFieldBarrier.lean:3623, 3716, 3807, 3812, 3832, 3870`), and the witnesses that use them (`HeightUniformBarrierAndNivenExp.lean:1884, 1905`; `Round8Tet4WeakeningChain.lean:1788, 1790`). Reading only; no Lean was run. Read L8 §2.1–2.2, L10 §3.1 and §5, Line 2 §3, Round 7 spec §13.
- Paper checks (`LLM-audited`): §1.1 (W), §1.2 (W+), §1.3 (no fixed point in M1 and M2; existence statements true at $t_N$ and under $E_{(\alpha)}$ by Hadamard), §1.4 (classes), §2.1 to §2.4.
- Exact integer checks at bases 2 and 3: passed (§3.1).
- Certified enclosures of $(t, \log t, t^t, {}^3t)$ at $t_2, t_3, t_{10}$ by `mpmath.iv` and MPFR directed rounding, 600 digits: passed, methods agree (§3.2).
- PSLQ, 35 monomials, coefficients up to $10^{10}$, 600 digits: no relation at any of the three (§3.2). Positive control with a planted relation: found.
- Height-3 scale model by two methods: integer part, fractional part and $\pi - s$ reproduced (§3.3).

## Checks not run

- No Lean (by order). The paper derivations of §1 and §2 are not kernel-checked.
- No 1200-digit PSLQ run (only required if a relation appeared).
- No lattice-reduction run in `sympy` as a second relation search; PSLQ only.
- Not checked: that the tower base meets the Bays–Kirby definition of a base in every detail (L8 §2.2's open item); uniqueness of the free closure (the automorphism row of §1.4).
- No sources were opened for Hadamard's factorisation or Bays–Kirby; Bays–Kirby is used only as L8 §2.2 reports it.
- No second breaker of another family has attacked this report.
