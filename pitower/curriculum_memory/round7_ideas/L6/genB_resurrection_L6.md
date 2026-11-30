# Lens L6 (expansions), Generation B: audit of the kill and resurrection attempts

- **Round 7, Phase C, Generation B** (`pitower/purposes_round7.md` Section 14: rotation and resurrection). Deliverable `R7.2`, bearing `crux`. Evidence class: `LLM-audited (unrefereed)`.
- **Author:** Claude Fable 5.2 (`xhigh`), one session, 2026-11-30. Not produced under fallback.
- **Input audited:** `L6/kill_L6.md` (Gemini 4 Neon, Generation A).
- **Outcome:** `CONFIRMED_KILL`, scoped as in Section 0. No card is filed.
- **Checks:** `L6/genB_checks_L6.py` (mpmath at 150 digits and exact rational arithmetic; it illustrates and falsifies, it certifies nothing).

## 0. Outcome and scope

1. **Audit.** The kill stands. Every number in it reproduces. Its exact claim, the prefix identity in integer bases, is a floor identity with no carry case. Outside integer bases its prefix claims are of mixed quality: some are proved, some are true only after a correction, one is not an identity, and one rests on a misquoted bound. In Obstruction 1 I found no error of logic; I record wording notes and say what its census rests on. None of this changes a verdict (Section 1).
2. **Hunt.** I tested each family named in the task (Ostrowski numeration, multidimensional continued fractions, symbolic dynamics, automatic sequences, expansions in base $\pi$ or $e$, simultaneous expansion with $e^{i\pi} = -1$) and several others. Each attempt fails one of the screens of Section 2.1. None gives a first lemma that is false at the super-roots near $\pi$ and is more than a statement about a finite prefix (Section 2).
3. **Scope.** "Confirmed" means: no card was found in this session. It is not a proof that no expansion argument exists. Obstruction 2 excludes arguments that use a finite prefix. Arguments about the tail of an expansion are excluded only by a list of known theorems (Section 1.3). Section 3 states what would reopen the lens.

Notation: $H$ is the hypothesis ${}^4\pi = N$ with $N$ an integer; $N_0 = \lfloor {}^4\pi \rfloor$; $t_{N_0}$ is the super-root with ${}^4 t_{N_0} = N_0$; $n$, $f$, $M$, $\theta$ are as in `kill_L6.md` Sections 1 and 2.4. Tags: [V] means opened or confirmed in this session (Section 5 says how), [M] means from memory.

## 1. Audit of `kill_L6.md`

### 1.1 Verdict on each obstruction

| Obstruction | Verdict | Remark |
|---|---|---|
| 1. Direction and rational exemption | Sound. Its last step is a census. | The logical point holds: theorems of the Ridout, Subspace, Mahler and Sturmian families conclude "rational or transcendental" (for continued fractions, "quadratic or transcendental"), and under $H$ the number $2^f$ is rational. The step that no forward theorem reaches the tail of a tower value is a list of known theorems, scoped to towers. I have wording notes on three sentences and one addition (1.4). |
| 2. Prefix agreement with $t_{N_0}$ | Sound for its purpose. Exact in integer bases. Elsewhere the statements range from proved to unproved (1.2). | It excludes arguments that read a finite prefix. It is silent on tail properties (1.3). |
| 3. Controls | Numbers correct. Not every row is a test in the sense of A5 and A6. | The rows for bases $2$, $3$ and small super-roots refute naive claims (transcendence of $f$, generic-looking leading bits). The ${}^4 e$ row records that no theorem exists; no argument is run on it. The height-3 row confirms the prefix statements on one pair. |

### 1.2 Obstruction 2, claim by claim

Grades: **exact** (an identity with a proof), **proved** (a theorem up to stated constants), **generic** (what one expects for a typical pair, not a theorem).

| Claim in `kill_L6.md` Section 3.2 | Grade | Finding |
|---|---|---|
| Proposition 1: integer base $b$, first $n_b$ digits | Exact | It is the identity $\lfloor b^k \lfloor b^n u \rfloor / b^n \rfloor = \lfloor b^k u \rfloor$ for $k \le n$. There is no carry case, because the decoy is defined by the floor. It covers the lower neighbour $N_0$ only. For the upper neighbour $N_0 + 1$, whose super-root is as close to $\pi$, the last $1 + v$ bits differ, where $v$ is the number of trailing ones of $N_0$. Those bits sit at positions at most $n$, so this helps no argument. Check B1. |
| Proposition 2, preamble: $0 < \pi - t_{N_0} < 1/f_{\mathrm{tet}}'(t_{N_0})$ | Exact, given convexity | Agrees with the certified statement in `phase0_controls_benchmark.md` Section 2.4. |
| Item 1: base-$b$ digits of $\pi$ and of $t_{N_0}$ | Proved, with a caveat on one constant | The argument is correct. The figure $1.58 \times 10^{16}$ uses Mahler's bound, which holds for all $q \ge 2$ [M]. The figure $9.37 \times 10^{16}$ uses the exponent $7.1032$, which holds for $q \ge q_0$; the kill does not give $q_0$ and I did not look for it. "Guarantees" is safe for the first figure. |
| Item 2: continued fraction of $\pi$ and of $t_{N_0}$ | Proved, same caveat | Correct: the endpoints of a cylinder have denominators at most $2 q_k$. |
| Item 3: continued fraction of $2^{f(\pi)}$ and of $N_0 \cdot 2^{-n}$ | Proved, with a hidden hypothesis | The inequalities are correct (I rederived them). They are stated "for any irrational $x$". Irrationality of $2^{f(\pi)}$ is the irrationality of ${}^4\pi$; it is open and does not follow from the standing assumption ${}^4\pi \notin \mathbb{Z}$. The inequalities hold for rational $x$ as long as $q_{k+2}$ exists, so the conclusion stands with "for every $k$ such that $q_{k+2}$ exists and $q_{k+2} \le 2^{n/2-1}$". Check B2 (rational inputs, no failure). |
| Item 4, first sentence: $d_\pi(1)$ and $d_{t_{N_0}}(1)$ | Proved for a short prefix only. The stated scale is generic. | The reduction is correct: a difference at position $k$ gives a monic integer polynomial of height at most $3$ and degree at most $k$ (not exactly $k$) with a root in $[t_{N_0}, \pi]$, hence $\lvert P(\pi) \rvert \le k \cdot 4^k \lvert \pi - t_{N_0} \rvert$. The transcendence measure is misquoted (E5). With the bound of the kill's own reference 17 the guaranteed range is: positions below $204$ (check B4). The figure $1.34 \times 10^{18}$ is the generic scale. |
| Item 4, second sentence: base-$\pi$ digits of $\pi^\theta$ against base-$t_{N_0}$ digits of $t_{N_0}^{\theta(t_{N_0})}$, "up to position $M$" | Not proved, and not an identity | See E4 below. |
| Item 5: Engel, Sylvester, Lüroth | Exact, in a corrected form. The kill gives no proof. | Lemma A below. The first $k$ digits agree for every $k$ such that term $k+1$ of the expansion of $2^{f(\pi)}$ is at least $2^{-n}$. For Engel this is the kill's rule with the product taken through $a_{k+1}$. Check B3 (no failure). |
| Item 5: Pierce | Proved, with a factor $2$ and a shift of two | Lemma A′ below. Check B3. |
| Item 5: factorial series | Generic only | False as an identity: check B3′ gives a pair that differs at $k = 3$. Agreement up to level $K$ holds exactly when the expansion of $2^{f(\pi)}$ has a nonzero digit between level $K$ and the level where $k!$ reaches $2^n$. That cannot be confirmed without the digits. |
| Summary sentence: "Analogous prefix identities hold in every integer base and across regular continued fractions, $\beta$-expansions, and Engel, Sylvester, Pierce, Cantor, and Lüroth series up to the same precision scale" | Overstated | An identity only in integer bases. The grades above replace it. |

**Lemma A (series with positive terms).** Let $x = \sum_{j \ge 1} \tau_j$ be the Engel, Sylvester or Lüroth expansion of $x$, with partial sums $S_k$. The set of reals with the same first $k$ digits as $x$ is an interval whose lower endpoint is $S_k$, and $x - S_k \ge \tau_{k+1}$. Let $y \le x$ with $x - y < 2^{-n}$. If $\tau_{k+1} \ge 2^{-n}$, then $y > x - \tau_{k+1} \ge S_k$, so $y$ has the same first $k$ digits. The proof uses that the decoy lies below $x$; that is the case here because $N_0$ is a floor.

**Lemma A′ (Pierce).** Write $P_j = a_1 \cdots a_j$ and $x = S_k + (-1)^k x_k / P_k$ with $x_k \in [0, 1/(a_k + 1))$. For even $k$ the lower endpoint of the cylinder is $S_k$ and $x - S_k > 1/(P_k (a_{k+1} + 1)) \ge 1/(2 P_{k+1})$. For odd $k$ the lower endpoint is $S_k - 1/(P_k(a_k+1))$, and from $x_k = (1 - x_{k+1})/a_{k+1}$ and $a_{k+1} \ge a_k + 1$ the distance is at least $x_{k+1}/P_{k+1} > 1/(2 P_{k+2})$. So the first $k$ digits of $y$ and $x$ agree whenever $2 P_{k+2} \le 2^n$. The regular continued fraction behaves the same way for the same reason (alternating signs), which is why item 3 of the kill needs $q_{k+2}$.

**Lemma B (the form the kill needs).** Take any of these expansions and any digit of it, as a function of the base point $x$ near $\pi$: the digit of $x$ itself, of ${}^4 x \cdot 2^{-n}$, of $d_x(1)$, or of ${}^4 x / x^M$ in base $x$. Each such function is locally constant off a discrete set of jump points. A proof that fixes the digit at $\pi$ from an enclosure $J \ni \pi$, by showing that $J$ contains no jump point, fixes the same digit at every point of $J$. An enclosure that excludes $t_{N_0}$ has width below $10^{-666{,}262{,}452{,}970{,}848{,}524}$. So a prefix digit obtained by computation is either shared with the decoy or costs the precision of stop-list item 14. This needs no irrationality measure and covers the two-base comparisons of item 4. Items 1, 2 and 4 of Proposition 2 say more than this (even an oracle for the true digits would not separate $\pi$ from $t_{N_0}$ below their scales), and the gaps found above are all in that surplus.

### 1.3 What Obstruction 2 does not cover

A property of an expansion is a tail property if changing finitely many digits does not change it: termination, eventual periodicity, bounded partial quotients, the irrationality exponent, the growth of subword complexity, normality. Two numbers that share a prefix of any finite length can differ in every tail property. So Obstruction 2 says nothing about an argument of this shape:

- the tail of the binary expansion of $2^{f(\pi)}$ is not zero (this is F5 itself); or
- some tail invariant $I$ satisfies $I({}^3\pi) \ne I(\log N / \log\pi)$ for every integer $N$, or $I(\pi) \ne I(t_N)$ for every $N$.

The kill closes this shape by Obstruction 1 alone, that is, by the statement that no known theorem gives a tail property of the expansion of a tower value. That is a census, not a proof. I looked for a counter-entry (Section 2.2, row R11) and found none.

### 1.4 Obstruction 1

1. **The logic is sound.** A theorem that concludes "rational or transcendental" cannot refute a hypothesis that makes the number rational. The sentence "Every known theorem connecting combinatorial or Diophantine structure of expansions to arithmetic nature has the form ..." is scoped to theorems that start from the structure of an expansion, and within that scope I found no counterexample. One wording note: for continued fractions the conclusion is "quadratic irrational or transcendental", as the kill's own Section 2.3 says, so the displayed form omits a case. Under $H$ the number $2^f$ is rational and its continued fraction is finite, so nothing depends on this.
2. **The forward direction is closed by a census.** The kill then says that a proof must go from the analytic definition to the tail of $2^{f(\pi)}$, and that no theorem of this kind exists, even at height 2. That claim is scoped to towers, and I found nothing against it (Section 2). An addition, not a correction: forward theorems do exist for other numbers, for example Hurwitz's continued fractions for $e^{2/k}$ and $\tan(1/k)$ (kill, Section 2.3) and the normality in base $2$ of the Stoneham constant $\sum_{k \ge 1} 3^{-k} 2^{-3^k}$ (Stoneham 1973; Bailey and Crandall 2002) [V]. Each uses a structure of the defining function: a Riccati or hypergeometric equation, a Mahler equation, or a lacunary series built for the purpose. The tower functions have infinite order (kernel-checked, brief Section 4.1 item 6), which rules out the first two by the standard finite-order argument recorded there as prose. So the census has a reason behind it, and the reason is test A3. A second wording note: the sentence in Section 2.2 item 4, "The only unconditional base-$b$ digit statements proved for explicit analytic transcendental constants beyond non-periodicity are quantitative consequences of an already-proved finite irrationality measure", is too broad unless numbers such as the Stoneham constant are counted as constructed; the kill's item 3 lists constructed numbers only for the direction from expansion to transcendence. For the classical constants that the kill names ($\pi$, $e$, $\log 2$, $\zeta(3)$) I know of no exception [M].
3. **The Lock 1 sentence (my reading).** The kill writes that by Lock 1 the hypothesis "is consistent with $\operatorname{trdeg}_{\mathbb{Q}}\mathbb{Q}(\pi, \log\pi, \pi^\pi, {}^3\pi) = 4$ and produces no new irrational algebraic number to which Roth/Ridout/Subspace Theorem could apply". The first half is a statement about algebraic relations, which is what Lock 1 is about, and it is a correct use. The second half can be read two ways. Read as "no number whose expansion has a structure these theorems can use", it is the census of item 2, and I agree with it; Lock 1 cannot be its source, because expansions need the order and the floor function, which the language of exponential fields does not have. Read as "no irrational algebraic number at all", it needs a qualification: under $H$ a tower expression such as $\pi^{{}^3\pi/2} = \sqrt{N}$ is algebraic and, for a non-square $N$, irrational, but nothing is known about its expansion beyond what holds for $\sqrt{N}$. Either way the conclusion stands. For expansion arguments the control that applies is A5 at the super-roots, with the ordered models of stop-list item 3 (there the standard part of $\pi_R$ is a super-root). That is Obstruction 2 again.
4. **A sharper way to say it.** Under $H$ the statements one can derive about expansions say that a number is not too well approximable. Example: by the transcendence measure of E5, $H$ gives $\lvert \pi^\theta - a/b \rvert > c \cdot b^{-\kappa}$ with $\kappa \approx 6.3 \times 10^{31}$ (check B4′). Such statements hold for $N \pi^{-M}$ with every integer $N$, so they hold at $N_0$ (`L10/kill_L10.md` Proposition 1). They also say what one expects of a typical real number. A contradiction would need a proof that a tower value has an untypical expansion, and nothing suggests that this is true.

### 1.5 Errors, gaps and wording notes

| # | Where | What is wrong | Correction | Effect on the kill |
|---|---|---|---|---|
| E1 | 3.1, the Lock 1 sentence | Not an error. The sentence has two readings (1.4 item 3, my reading). | Say which reading is meant, and cite A5 and stop-list item 3 for statements about expansions | None |
| E2 | 3.1, the displayed form; 2.2 item 4, "The only unconditional base-$b$ digit statements" | Wording. The displayed form omits the quadratic case for continued fractions. The "only" sentence is too broad unless constructed normal numbers are set aside (1.4 items 1 and 2). | Add the quadratic case; restrict the "only" sentence to the classical constants | None |
| E3 | 3.2, Proposition 2 item 3 | "For any irrational $x$" is applied to $2^{f(\pi)}$, whose irrationality is open | The inequalities hold while $q_{k+2}$ exists (1.2) | None |
| E4 | 3.2, Proposition 2 item 4, second sentence | The base-$\pi$ expansion of $\pi^\theta$ is said to agree with the base-$t_{N_0}$ expansion of $t_{N_0}^{\theta(t_{N_0})}$ up to position $M$. No proof is given, and it is not provable as an identity. The cause is the non-integer base, not the change of base. Already for $X$ and $\lfloor X \rfloor$ in one base $\beta$, the digit at position $M - j$ differs when the fractional part of the remainder of $X$ is below $\beta^{-j}\{X\}$. In an integer base that never happens, because the remainder contains $\{X\}$. In base $\pi$ nothing prevents it. The change of base adds a smaller shift of the same kind. | At height 3 the two expansions for $\pi$ agree through the units place (remainders $2.334$ and $2.070$ before the units digit; check A7). For sixty nearby bases $x = 3 + j/200$ at height 3, the first difference is at or before the units place in 27 cases; its offset from the units place is $-3, -2, -1, 0$ in $2, 3, 4, 18$ cases. With one base for both numbers the count is 30 (check A8). The remainder estimate predicts a frequency of order $\pi^{-j}$ at position $M - j$; the sample is too small to confirm the rate. Whether the two expansions agree at the units place for $\pi$ at height 4 is not known. | None. Lemma B covers the use made of it. |
| E5 | 3.2, Proposition 2 item 4: "$\log\lvert P(\pi)\rvert \ge -C k^2 \log k$ at fixed height" | The kill's reference 17, Corollary 3.2, gives the transcendence measure $2^{40} N (\log H + N \log N)(1 + \log N)$ for $\pi$ [V]. At fixed height that is $N^2 \log^2 N$, one logarithm more. "Rule out small $k$" is left without a number. | With that corollary, a difference at a position below $204$ is excluded (check B4). Nothing is proved beyond that. | None |
| E6 | 3.2, Proposition 2 item 5 | Stated without proof, as one rule for five families | Lemma A, Lemma A′, and the counterexample for the factorial series (1.2) | None |
| E7 | Summary item 2, "Analogous prefix identities" | Overstated (1.2) | Use the grades of 1.2, or Lemma B | None |
| E8 | 2.2 item 2: Adamczewski and Bugeaud 2007 are said to rule out "all non-periodic automatic and morphic" expansions | The abstract says: irrational morphic numbers are transcendental "for a wide class of morphisms"; all irrational automatic numbers are transcendental [V] | "all automatic, and a wide class of morphic" | None |
| E9 | 2.2 item 4: "Bai (2026) $\mu(\pi) \le 7.101862832357$" and "an unrefereed September 2026 preprint claims $\mu(\pi) = 2$" | Neither is in the kill's reference list. A search finds an arXiv preprint with the first title (`arXiv:2609.11276`) and a mention of an unverified 2026 claim of $\mu(\pi) = 2$ [V, search summaries only; neither opened]. | Mark both as unrefereed and unverified. The kill does not depend on them: it shows that $\mu(\pi) = 2$ would leave the obstruction in place. | None |
| E10 | 2.5: Flatto, Lagarias and Pollington 1995 cited for orbits $\{\xi \beta^k\}$ next to $\beta = \pi$ | The paper is on $\{\xi (p/q)^n\}$ with $p/q$ rational [V, title] | The point made (a whole orbit against one exponent) does not need the citation | None |
| E11 | 2.3: transducers of Gosper and Raney "act only by $\mathrm{PGL}_2(\mathbb{Z})$" | They handle integer Möbius maps of any nonzero determinant; Gosper's method also adds and multiplies two continued fractions [M] | Wording | None |
| E12 | 2.2 item 4: "Davis (1978) proved $\mu(e) = 2$" | $\mu(e) = 2$ follows from Euler's continued fraction; Davis found the sharp constant [M] | Wording | None |
| E13 | 2.2 item 4, last bullet: an irrationality measure for $2^f$ is "strictly stronger" than the target | It implies the target. "Strictly" is not shown. | Wording | None |
| E14 | 2.3: "At $z = {}^3\pi \log\pi$ ... $z$ is transcendental" | True under $H$. Without $H$ it is open. | Wording | None |
| E15 | 3.3: "All numerical controls below were computed directly in `mpmath`" | No script was committed | Part A of `genB_checks_L6.py` reruns them (1.6) | None |
| E16 | 3.3: the ${}^4 e$ row is labelled A6 | A6 tests an argument. No argument is transplanted there. | Label it as an observation | None |

Statements I checked and found correct as written: the table of Section 2.1 (including the argument that $f$ is transcendental under $H$); Ridout's statement and the run-length consequence; the zero-run bound from an irrationality measure; Theorem 1 of Adamczewski and Bugeaud on $\beta$-shifts, including its number and the threshold $\log \mathcal{M}(\beta)/\log\lvert\beta\rvert$ [V]; the remark that an integer has no finite or periodic base-$\pi$ expansion; the characterisation of rationals by Sylvester-type series; the Rabinowitz–Wagon tail estimate; the proof of Proposition 1; the algebra of Proposition 2 item 3; the last paragraph of 3.3 on stop-list item 13.

### 1.6 Rerun of the numbers

Part A of the script, 150 digits. The kill's values are compared with the script and, where it has them, with `phase0_controls_benchmark.md`.

| Quantity | Recomputed | Agrees |
|---|---|---|
| $n$; $f$; $2^f$ | $2{,}213{,}275{,}961{,}092{,}431{,}622$; $0.882321332542\ldots$; $1.84333889\ldots$ | yes (benchmark: $\log_2 {}^4\pi = \ldots 622.88232133254$) |
| $M$; $\theta$; $\pi^\theta$ | $1{,}340{,}164{,}183{,}006{,}357{,}435$; $0.297449129640131415099$; $1.40564870534514210712$ | yes (the kill truncates the last digit) |
| Base-$\pi$ digits of $\pi^\theta$ | the 50 digits after the point equal the kill's string | yes |
| $\log_2 g'(\pi)$; $\log_2 f'(\pi)$; $\log_{10} f'(\pi)$ | $67.0760921015624$; $\ldots 689.95841$; $\ldots 524.150012$ | yes |
| Shared-digit scales | $1.586 \times 10^{16}$; $9.380 \times 10^{16}$; $3.331 \times 10^{17}$; Lévy constant $1.1865691$; $6.465 \times 10^{17}$; $1.340 \times 10^{18}$; $1.752 \times 10^{9}$; $60.94$; $4.118 \times 10^{16}$ | yes |
| Base $3$ | $n = 12{,}086{,}286{,}059{,}297$; $f = 0.954751076460$; bits `1.11110000001100001101` | yes |
| $t_3$, $t_{10}$ | $1.5636279033$ with $\{{}^3 t_3\} = 0.457698$; $1.7343124870$ | yes |
| Height-3 pair | $\pi - s_{M_0} = 2.19479 \times 10^{-21}$; $n_3 = 60$; first differing bit $62$; continued fractions share $19$ and $17$ terms counting $a_0$; last $k$ with $q_{k+2} \le 2^{29}$ is $13$; $d_\beta(1)$ shares $40$ digits | yes |
| Height-3 pair, Engel and Sylvester | $8$ and $4$ shared digits after the integer part | yes if the integer part is counted as a term, as in the kill's notation `[15; 7, 13, ...]`; both equal the number guaranteed by Lemma A |
| ${}^4 e$ row | $\mathrm{RCF}(e^e) = [15; 6, 2, 13, 1, 3]$; Engel digits $7, 13, 27, 45$; $\lfloor {}^3 e / \log 2 \rfloor = 5{,}502{,}841$; first nonzero fractional bit of ${}^4 e$ at position $3$ (from the certified digits of the benchmark; ${}^4 e$ was not recomputed here) | yes |

### 1.7 Audit verdict

The three obstructions are sufficient reasons for the lens to yield no card today. They are not a proof that its object cannot exist: Obstruction 2 is a theorem about prefixes, Obstruction 1 ends in a census about tails, Obstruction 3 is a set of examples. The summary sentence "No such expansion mechanism exists in current mathematics" should be read as that census. In Obstruction 1 I found no error, only wording (E1, E2). The defects are in Obstruction 2 outside integer bases: one misquoted bound (E5), one sentence that is not an identity (E4), and missing hypotheses or proofs (E3, E6). The remaining rows are wording or sourcing. The verdict `KILL` is not affected.

## 2. Resurrection hunt

### 2.1 Screens

Each attempt was put through four screens, in this order.

| Screen | Question | If yes | Test of Part I it stands for |
|---|---|---|---|
| S-a | Does the statement hold for every integer $N$ (it uses the tower only through $N$ or through $\log N/\log\pi$)? | It holds at $N_0$ and cannot contradict anything (`L10/kill_L10.md` Proposition 1). | A5 at the super-roots |
| S-b | Does the representation turn $H$ into "the expansion stops"? | The expansion of the true value agrees with the stopped one up to the scale of the direct computation (1.2), and the question is F5 again. | A5 at $t_{N_0}$, stop-list item 14 |
| S-c | Does $H$ enter at one index of an orbit, while the theorem needs all or infinitely many indices? | No contradiction can be reached. | A5 at bases $2$ and $3$ |
| S-d | Does the argument need a property of the expansion of $\exp(y)$ from data on $y$, with $y$ not a combination of logarithms of algebraic numbers? | It must first say something at $e^e$. Nothing known does. | A6, A3 |

A card needs a first lemma that passes all four: false at the super-roots near $\pi$, and not a statement about a finite prefix.

### 2.2 Attempts

"Run" means a check in `genB_checks_L6.py`; "paper" means an argument written here and not run; "cited" means closed in another lens file and not redone.

| # | Mechanism | First lemma it would need | What stops it | Basis |
|---|---|---|---|---|
| R1 | Ostrowski numeration with $\alpha = \{\log_2\pi\}$. $H$ says $\log_2 N - \theta\log_2\pi \equiv M\alpha \pmod 1$, and a real number is congruent modulo $1$ to $m\alpha$ with an integer $m \ge 0$ exactly when its Ostrowski expansion is finite [M]. | The Ostrowski expansion of $\log_2 N - \theta \log_2 \pi$ is not the finite expansion that belongs to the integer $M$. | S-b. At height 3 the expansion of the true value equals that of $36\alpha$ on levels $0$ to $44$ and departs where $q_k \approx 8.7 \times 10^{17}$; the two numbers differ by $3.2 \times 10^{-19}$. The head is short, the zero tail is the whole question. | Run C1 |
| R2 | Jacobi–Perron and other multidimensional continued fractions, PSLQ, lattice reduction on $(\log\pi, \log N)$ or on the Schanuel tuple | An integer relation, or a proof that there is none | These algorithms find additive relations with integer coefficients. $H$ is one multiplicative relation $\pi^u = N$ with $u = {}^3\pi$ irrational under $H$ (else $\pi$ is algebraic), so $H$ supplies no integer relation between $\log\pi$ and $\log N$. At base $2$ the relation $16 \log 2 = \log 65536$ is found; at $\pi$ and at the height-3 decoy none is found with coefficients below $10^6$. "No relation" is what $H$ and its negation both predict. Periodicity theorems for these algorithms concern algebraic numbers [M]. | Run C2, paper |
| R3 | Lambert's continued fraction for $\tan$ (exact at $\pi/4$) joined to a continued fraction or a Hermite–Padé table for the tower: a simultaneous expansion of $e^{iz} + 1$ and ${}^4 z - N$ at their common zero | A lower bound for a remainder of the joint table at $z = \pi$ | It is an auxiliary-function construction at $z = \pi$: stop-list items 7, 8 and 12. The tower has no recurrence of finite length (A3). A statement about the pair that survives a real translation of one function holds at $t_N$ (`L12/genB_resurrection_L12.md`, item E1). | Paper, cited |
| R4 | A digit-extraction formula for $\pi$ (Bailey, Borwein and Plouffe) as the exact property, in base 16 | A remote digit of the tower | Remote bits of $\pi$ are cheap; a bit of the tower depends on all bits of $\pi$ up to the cutoff. Closed in `L1/kill_L1.md` Section 3.2. | Cited |
| R5 | Parry analogy. $\beta$ is a simple Parry number when the orbit of $1$ under $T_\beta$ reaches $0$; then $\beta$ is algebraic, so $d_\pi(1)$ is infinite by Lindemann. Analogue: $x$ is a super-root when the orbit $1 \to x \to x^x \to \cdots$ reaches an integer at step 4. | $\pi$ is not a "tower-Parry number" | S-b: this is F3. In the $\beta$ case a finite expansion gives a polynomial equation for the base. Here it gives the equation ${}^4 x = N$, and no theorem excludes $\pi$ from its solutions. That is the crux. | Paper |
| R6 | Shift structure in base $\pi$: ${}^4\pi = \pi^M \cdot \pi^\theta$, so the base-$\pi$ expansion of ${}^4\pi$ is that of $\pi^\theta$ moved $M$ places | The part after position $M$ does not equal $\{-P(\pi)\}$ | Not a termination condition (as the kill says). It needs $\pi^\theta$ to $M$ places: stop-list item 14. Near the units place the comparison with the decoy is not even an identity (E4). Base $e$ is the same: ${}^4\pi = e^K \cdot e^\kappa$ with $K + \kappa = {}^3\pi\log\pi$. | Run A7, A8 |
| R7 | Sturmian words. Under $H$ the word $\lfloor (b+1)u \rfloor - \lfloor bu \rfloor$, $u = {}^3\pi$, records how the powers of $\pi$ interleave with the powers of $N$. Numbers with Sturmian digits are transcendental (Ferenczi and Mauduit), and so are Hecke–Mahler series at algebraic points [M]. | Some number built from this word is algebraic under $H$ | S-a: the word exists for every $N$, with slope $\log N/\log\pi$. The theorems make more numbers transcendental. $H$ makes no number with such an expansion algebraic. | Paper |
| R8 | Automatic sequences and Mahler's method | A Mahler equation for a tower function | Stop-list item 6 | Cited |
| R9 | Pisot-type theorems on $\lVert \xi \pi^k \rVert$: if $\sum_k \lVert \xi\alpha^k \rVert^2 < \infty$ then $\alpha$ is algebraic [M] | Smallness of $\lVert \xi\pi^k \rVert$ along a sequence | S-c: $H$ gives $\lVert \pi^\theta \pi^k \rVert = 0$ at $k = M$ only. In the family $\pi^{\lfloor bu \rfloor} = N^b \pi^{-\{bu\}}$ the multiplier changes with $b$. | Paper |
| R10 | Equidistribution, normality, unique ergodicity, rigidity of $\times 2, \times 3$ | A statement about one orbit point | S-c. Rational points are allowed by every rigidity theorem (kill, 2.5). Weyl's criterion for $\{k \cdot {}^4\pi\}$ is irrationality (`L10/kill_L10.md` item 10.1). | Paper, cited |
| R11 | Type separation by a tail invariant (1.3): the irrationality exponent, or for Liouville-type numbers Sondow's irrationality base [M], the growth of partial quotients, subword complexity | $I({}^3\pi) \ne I(\log N/\log\pi)$ for all $N$, or $I(\pi) \ne I(t_N)$ for all $N$ | S-d. No tail invariant is known for ${}^3\pi$, for $2^f$, or for any super-root. About $\log N/\log\pi$ only irrationality is known. The known tail fact about $\pi$, a finite irrationality exponent, has nothing to be compared with at $t_N$. Under $H$ one gets a finite irrationality exponent for $\pi^\theta$ (about $6.3 \times 10^{31}$), which holds for every $N$ (S-a). | Paper, run B4′ |
| R12 | A Fourier-type argument on the factorial series of F7, or on a Cantor or Engel series of ${}^4 e$ | Integer numerators with small tails | Closed in `L5/kill_L5.md` (the coefficients grow at factorial scale). S-d: it gives nothing at $e^e$. | Cited |
| R13 | An $f$-expansion generated by the tower map; hereditary base-$\pi$ notation | The orbit of $N$ under $\log_\pi$ does not reach $1$ in four steps | S-b: without digits it is F1. Once integer digits are inserted the orbit is no longer the tower. | Paper |
| R14 | A rational companion: $\lvert {}^4\pi - A/b \rvert < 1/b$ with $b \nmid A$ | One very good rational approximation whose denominator is not a power of $2$ | It needs ${}^4\pi$ modulo $1/b$ to absolute precision. This is the integer companion of L2 with $b$ in place of $1$; L2 is closed in both families. | Paper, cited |
| R15 | Digits of $N$ in an integer base, or $p$-adic digits | A constraint on $N$ | S-a: every integer $N$ occurs at $t_N$. | Paper |
| R16 | Simultaneous approximation of $y$ and $e^y$ by algebraic numbers, with $e^y = N$ | ${}^3\pi\log\pi$ is closer to an algebraic number of small height than the measure allows | With $e^y = N$ it is a transcendence measure for $\log N$: S-a. The needed closeness is not expected and no method gives it. | Paper |
| R17 | Exact real arithmetic on continued fractions, to decide the equality | A zero test | This is zero recognition: L7, closed in both families. | Cited |

### 2.3 Where exactness can enter an expansion

The exact properties of $\pi$ that exist in expansion form are Lambert's continued fraction, the Leibniz, Wallis and Brouncker formulas, the digit-extraction formulas and the spigot representation. Each comes from the arctangent or the logarithm, that is, from a function with a linear differential equation of low order. That is why these expansions exist. The tower leaves this class at the first exponentiation with an exponent that is not rational: no such expansion is known for $\pi^\pi$, and none for $e^e$, where the base has closed-form continued fraction, Engel and factorial expansions. Rows R3, R4 and R12 are three ways of meeting this one fact.

### 2.4 The smallest change that would make each obstruction give way

| Obstruction | Smallest change | Comment |
|---|---|---|
| 1 | One forward theorem of the kind in Section 3 | Then the direction argument no longer covers everything |
| 2 | None | Lemma B is a theorem. Prefix arguments stay closed. Only tail or exact arguments remain. |
| 3 | A tail statement at $e^e$ | The ${}^4 e$ row would then test a real argument |

## 3. The minimal breakthrough, and re-entry

**Statement B.** An unconditional theorem that derives a tail property of an expansion of $\exp(y)$ from exact data on $y$, for one real $y$ that is not covered by Hermite–Lindemann, Gelfond–Schneider or Baker.

**Test instance.** *The binary expansion of $e^e$ does not terminate.* Equivalently, $e \ne \log(p/2^k)$ for all integers $p, k$.

- It is a special case of the irrationality of $e^e$, which is open [V, secondary sources]. I know of no result that excludes even one family of denominators for $e^e$ [M].
- It cannot be settled by computation, because $k$ is unbounded.
- Its decoys are dense: for every $k$ there is a base $s$ with $s^s$ a dyadic rational of denominator $2^k$ and $\lvert e - s \rvert$ of order $2^{-k}$ (check C3: $6.3 \times 10^{-5}$ at $k = 8$, $3.8 \times 10^{-41}$ at $k = 128$). So a proof must use an exact property of $e$. That is the role of A2 for $\pi$.
- It asks for one exponential, one prime in the denominator, and a base whose continued fraction, Engel and factorial expansions are known in closed form.

A method that proves it would give this lens a first lemma of the right shape: the same statement for $\pi^\pi$, which is false at the height-2 super-roots with dyadic value. Heights 3 and 4 would still have to follow. Statement B does not imply the target; it is the smallest statement of the required kind that I can name.

**Re-entry conditions.** They replace Section 4 of the kill.

1. Statement B, or any theorem of that shape.
2. A proved tail invariant of ${}^3\pi$, of $2^{f(\pi)}$, or of the super-roots $t_N$ as a family (row R11).
3. The kill's second trigger (remote bits of a tower) belongs to L1 and is tracked there.

Not excluded by this memo: an expansion I did not think of in which $H$ becomes a tail statement with a known theory. The hunt of Section 2 is a list.

## 4. Checks run and not run

Run (`genB_checks_L6.py`, project Python, about four seconds, rerun after the last edit of the script):

| Check | Content | Result |
|---|---|---|
| A1 to A5 | Numbers of `kill_L6.md` Sections 1, 2.4, 3.2 and 3.3 | All reproduce (1.6) |
| A6 | The height-3 pair $\pi$, $s_{M_0}$ | Reproduces; Engel and Sylvester counts agree once the integer part is counted |
| A7 | Base-$\pi$ digits of ${}^3\pi/\pi^{36}$ against base-$s$ digits of $M_0/s^{36}$ | Agree through the units place; remainders $2.334$ and $2.070$ |
| A8 | The same comparison at sixty bases $3 + j/200$ | First difference at or before the units place in 27 of 60; with one base for both numbers, 30 of 60 |
| B1 | Proposition 1 on random rationals; upper neighbour at height 3 | No failure in 2000; $M_0$ and $M_0 + 1$ differ in 3 low bits |
| B2 | Proposition 2 item 3 on rational inputs | No failure in 3000 |
| B3 | Lemma A (Engel, Sylvester, Lüroth) and Lemma A′ (Pierce) on random rationals | No failure in 3000 each |
| B3′ | Factorial series, $x = 1/3 + 2^{-130}$ truncated to 100 bits | Digits differ at $k = 3$ |
| B4, B4′ | Range guaranteed by Waldschmidt's Corollary 3.2; exponent $\kappa$ | Positions below $204$; $\kappa \approx 6.3 \times 10^{31}$ |
| C1 | Ostrowski digits at height 3 | Agreement on levels $0$ to $44$ |
| C2 | Integer relations at base $2$, at $\pi$, at the decoy | Found, none, none |
| C3 | Decoys for the test instance of Section 3 | Distances from $6.3 \times 10^{-5}$ to $3.8 \times 10^{-41}$ |

Not run:

- Any Lean check, gate, test suite or build. Nothing here is verified in the sense of `CLAUDE.md` Section 6.8.
- Any interval or directed-rounding certificate. All numbers are floating point at 150 digits or exact rationals; the random tests are tests, not proofs. Lemmas A, A′ and B are proved on paper in 1.2.
- The value of ${}^4 e$ (taken from the Phase 0 benchmark).
- The threshold $q_0$ behind the exponent $7.1032$ (1.2, item 1).
- Any check of the rows of 2.2 whose basis is "paper" or "cited".
- Any verification of statements tagged [M].

## 5. Sources

Opened today in the text (author-hosted PDF files, read through a text extraction):

- M. Waldschmidt, "Transcendence measures for exponentials and logarithms", *J. Austral. Math. Soc. Ser. A* 25 (1978), 445–465. Read: Theorem 3.1 (an approximation measure for $\pi$ is $3 \cdot 2^{38} N(\log M + N \log N)(1 + \log N)$) and Corollary 3.2 (a transcendence measure for $\pi$ is $2^{40} N(\log H + N \log N)(1 + \log N)$, stated with $H \ge 16$ and $N \ge 2$), and the remark that the form of the estimate is due to Fel'dman and Cijsouw. The file is a scan; exponents appear as "3.238" and "240" in the text layer and were read as $3 \cdot 2^{38}$ and $2^{40}$ from the derivation around them.
- B. Adamczewski and Y. Bugeaud, "Dynamics for $\beta$-shifts and Diophantine approximation", *Ergodic Theory Dynam. Systems* 27 (2007), 1695–1711. Read: Theorems 1 and 2.

Confirmed today from search summaries only:

- B. Adamczewski and Y. Bugeaud, "On the complexity of algebraic numbers I", *Ann. of Math.* 165 (2007): abstract.
- D. H. Bailey and R. E. Crandall, "Random generators and normal numbers", *Experiment. Math.* 11 (2002): normality of $\sum_{n = c^k} 1/(n b^n)$ in base $b$; the case $(b, c) = (2, 3)$ is due to Stoneham (1973).
- L. Flatto, J. C. Lagarias and A. D. Pollington, "On the range of fractional parts $\{\xi(p/q)^n\}$", *Acta Arith.* 70 (1995), 125–147: title and record.
- An arXiv listing `2609.11276` with the title "The irrationality measure of $\pi$ is at most 7.101862832357", and an encyclopedia note of an unverified 2026 claim that $\mu(\pi) = 2$. Neither was opened.
- Two secondary pages that list the irrationality of $e^e$ as open.

From memory, not checked today: every item tagged [M], including Mahler's exponent $42$ for all $q \ge 2$, Ostrowski's criterion, Pisot's theorem, the theorems on Sturmian and Hecke–Mahler numbers, and the remarks on Gosper, Raney and Davis.

Repository files read: `CLAUDE.md`; `pitower/purposes_round7.md`; `ROUND7_CRUX_BRIEF.md`; `L6/kill_L6.md`; `phase0_controls_benchmark.md`; the top of `round7_ideas/INDEX.md`; the head, the checks section and the closing sections of `L12/genB_resurrection_L12.md` (for format and for its item E1).

## 6. Disclosure

- Of `L1/kill_L1.md`, `L5/kill_L5.md`, `L10/kill_L10.md` and `L2/fable_kill_L2.md` I read only the lines returned by a keyword search (digit extraction, factorial series, Proposition 1 and item 10.1, companions). Rows marked "cited" rest on those lines and on the index, not on a full reading.
- I started no subagent. I consulted the session's reviewer tool before writing and before finishing. The first reply set the order of work: grade each prefix claim separately, check my own corrections against sources, and use the screens of 2.1. The second reply found that two of my corrections to Obstruction 1 misread the scope of the sentences they quoted; I reduced them to wording notes (E1, E2, 1.4). It also asked for the same-base comparison in A8, the restriction to $m \ge 0$ in row R1 and the wording of E4.
- Web access: seven searches and two PDF downloads (Section 5). No project or personal identifiers were sent.
- Files written: `L6/genB_resurrection_L6.md` and `L6/genB_checks_L6.py`. No existing file was edited.
