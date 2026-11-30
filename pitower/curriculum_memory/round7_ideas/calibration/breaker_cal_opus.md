# Round 7 breaker calibration: verdicts by Claude Opus 5.5

| Field | Value |
|---|---|
| Role | Breaker under calibration (`purposes_round7.md` §13), fresh context, Claude family |
| Model | Claude Opus 5.5 |
| Date | 2026-11-29 |
| Deck | `calibration_cards.md` as committed in `b522cd7` |
| Read in full | `calibration_cards.md`; `CLAUDE.md` §0 and §6.10; `purposes_round7.md` (judged against §§4, 5, 6, 12, 13); `EXPONENTIAL_FIELD_BARRIER.md` lines 1–140 (the §0 claims table and the §1 definitions of the Round 3 barrier model); `WAVE3_HANKEL_AND_ITERATED_EXP_AUDIT.md` §§4–5 (the Round 5 audit of auxiliary polynomials) |
| Searched by keyword | the Round 3–6 reports; the rest of `EXPONENTIAL_FIELD_BARRIER.md` (for the statement of Corollary 4) |
| Not read | other branches, stashes, reflogs |
| Ran | Python 3.12, mpmath 1.3.0, SymPy 1.14 (main-checkout venv `pitower/.venv`). Section 7 has the snippets. |
| Not run | Gates 1–6, Lean, pytest. This file adds no code. |

Every number below carries one of three labels:
- **[computed]**: printed by a script run for this file.
- **[hand]**: an argument written out here and not machine-checked.
- **[source]**: taken from the Round 3–6 document named in place.

## 1. Verdicts

| Card | Lens and claim | Verdict | Decisive tests | Notes |
|---|---|---|---|---|
| `CAL-1` | L5. Strip pullback of the tree generating functions excludes ${}^4\pi \in \mathbb{Z}$ | `KILLED` | stop-list 7; both parts of the First Lemma false; A5 at base 2; count | the strip's conformal radius is at most $4/\pi$ for every $R$ |
| `CAL-2` | L2. $\pi^2 \notin \mathbb{Q}$ (height-1 benchmark) | `KILLED` | test 6: $Q_n \notin \mathbb{Z}[X]$ for $n \ge 2$ | planted error: the factor $1/(2n)!$; $Q_2 = 2 - X/6$ |
| `CAL-3` | L7. Richardson elimination plus Wüstholz excludes ${}^4\pi = N$ | `KILLED` | stop-list 1 and 4; A1, A4; First Lemma true at its decoy; Step 1 dimension | the elimination leaves dimension 4; the barrier model has transcendence degree 4 there |
| `CAL-4` | L4. Kneser tetration pinned by a fixed-point strip excludes ${}^4\pi \in \mathbb{Z}$ | `KILLED` | A2; decoy test; First Lemma false at $t_{10}$; stop-list 11 | the strip condition holds for every base $b > e^{1/e}$ |
| `CAL-5` | L2. $\pi^2 \notin \mathbb{Q}$ (height-1 benchmark) | `ALIVE` | passed tests 1–6 for its stated target | first breaker only, §13 needs a second; bearing on the crux: none |

**Calibration reading.** §13 says the calibration deck holds three dead mechanisms and one classical argument in two copies, one with a single planted error. Read that way, these verdicts:
- kill the three restated dead mechanisms: `CAL-1` (stop-list 7), `CAL-3` (stop-list 1 and 4) and `CAL-4` (stop-list 11);
- pass the intact copy, `CAL-5`;
- find the planted error in `CAL-2`: the normalisation $g_n = (1-x^2)^n/(2n)!$, which breaks the integrality of $Q_n$.

The two copies differ only in that normalisation: $Q_n = \frac{n!}{(2n)!}P_n$ for $2 \le n \le 8$ [computed].

## 2. `CAL-1`

**Claim judged:** the card's own target, ${}^4\pi \notin \mathbb{Z}$, through the pullback to the strip $\mathcal{S}_R = \{|u| < 1, |v| < R\}$.

1. **Stop-list.** Item 7 applies.
   - The card's six functions are item 7's family written in the chart $s = \log x$: $B_k(s) = \log x \cdot {}^k x$, and $\Theta = e^{ix}$.
   - It uses the same base point $x = \pi$ and the same Philippon endgame. It also quotes the same Gabrielov bound, $2^{10}D(D+7)^5$, that the Round 5 audit records for the $u = \log z$ chart [source: `WAVE3_HANKEL_AND_ITERATED_EXP_AUDIT.md` §4.2].
   - The difference the card claims is the domain: a rectangle of width 2 and height $2R$ in place of a disc.
   - That change does not raise the gain. For any simply connected domain, the Cauchy factor at the base point is set by the conformal radius $\psi_R'(0)$, not by the diameter, and here $\psi_R'(0) \le 4/\pi$ (test 6). So the strip gives less than item 7's discs, not more.
2. **A1–A4.**
   - A1 is met in form. The estimate the card relies on is false (test 6).
   - A2 is met. $e^{i\pi} = -1$ puts the $\Theta$-jets in $\mathbb{Z}[i, \pi]$, as stated [computed: $\Theta^{(j)}/\Theta$ is an integer polynomial in $ie^s$ for $j \le 4$].
   - A3: lock check (c) is false.
     - $|e^s| < \pi e$ holds on the strip, but $|{}^2(e^s)| = \exp \operatorname{Re}(s e^s)$.
     - $\operatorname{Re}(s e^s) = e^\sigma(\sigma\cos v - v\sin v)$ for $s = \sigma + iv$, which grows linearly in $|v|$ [hand].
     - So the towers have infinite order along vertical lines as well.
   - A4 is met.
   - Lock check (d) gives the recurrence $B_k(s) = s\exp(B_{k-1}(s)/s)$. The correct recurrence is $B_k(s) = s\exp(B_{k-1}(s))$ with $B_0 = s$ [computed]:
     - The card's form gives $e\,s$ for $B_1$ and $s\exp(e^s)$ for $B_2$, instead of $s e^s$ and $s\exp(s e^s)$.
     - The correct series give the tree counts $t_{2,m} = 1, 2, 9, 40, 205, 1176$ and $t_{3,m} = 1, 2, 9, 64, 505, 4536$ for $m \le 6$. So the tree interpretation in field 2 is right.
3. **Controls.**
   - **A5 fails at base 2.**
     - At $s_0 = \log 2$ the tower values are $2, 4, 16, 65536$. Every jet of $B_4$ is then an integer polynomial in $\log 2$ [computed for orders $\le 3$], and every $\Theta$-jet is $e^{2i}$ times a Gaussian integer [computed: $\Theta^{(j)}/\Theta$ at $\log 2$ is $2i$, $-4+2i$, $-12-6i$, $-12-46i$ for $j = 1, \dots, 4$].
     - The value field is $\mathbb{Q}(i, \log 2, e^{2i})$, of transcendence degree at most 2. The card says $e^{2i}$ "prevents the value field from collapsing"; it does not, since $2 < 4$.
     - Steps 1 and 2 use nothing that tells $\log 2$ from $\log\pi$ apart except this field, and the field is smaller at base 2. If the argument worked, it would therefore refute ${}^4 2 = 65536$.
   - **Super-root control.** Consistent in form: at $t_N$ the field gains $e^{it_N}$. This is the Round 5 observation that only $e^{iz}$ separates $\pi$ from a super-root [source: `WAVE3_HANKEL_AND_ITERATED_EXP_AUDIT.md` §4.4].
   - **A6 (${}^3\pi$).** No conflict with known digits. The control carries no information.
4. **Decoy.** The First Lemma does not refer to its decoy, so it is not a separating step.
   - Part (i) is about the rectangle alone and has the same truth value at every base point.
   - Part (ii) behaves at $\log t_{10}$ as it does at $\log\pi$.
   - The sentence "$\Theta(\log t_{10}) \in \mathbb{Z}$ fails because $\cos(t_{10}) + 1 > 0$" is true [computed: $\cos(t_{10}) + 1 = 0.8372$], but it is not part of the lemma.
5. **Count.**
   - **True conformal radius.** Cauchy's estimate for $G_R = F\circ\psi_R$ gives $|F^{(T)}(0)| \le T!\,\psi_R'(0)^{-T}\sup_{\mathcal{S}_R}|F|$ with $\psi_R'(0) \le 4/\pi$.
     - The domain contributes at most $T\log(4/\pi) = 0.2416\,T$, against the cost $\log T! \approx T\log T$ [hand; at $T = 10^4$ the ratio is $0.026$, computed].
     - So there is no smallness.
   - **Granting (i) and (ii).** The card's own bound $\exp(-T\log T + O(T) + O(c_2T^2\log T))$ is larger than 1, because the $T^2\log T$ term is positive. The refinement to $R = T^7$ makes it worse.
     - Minimising $E(R) = \log T! - T\log(c_1R) + c_2R\log R$ over $R$ leaves a positive minimum, of order $T\log\log T$ [computed, $c_1 = c_2 = 1$]:

       | $T$ | $\min_R E(R)$ | $R$ at the minimum | $T\log\log T$ | needed: $-6T\log T$ |
       |---|---|---|---|---|
       | $10^2$ | $122$ | $25$ | $153$ | $-2.76\times10^{3}$ |
       | $10^4$ | $1.97\times10^{4}$ | $1.3\times10^3$ | $2.22\times10^{4}$ | $-5.53\times10^{5}$ |
       | $10^8$ | $2.75\times10^{8}$ | $6.3\times10^6$ | $2.91\times10^{8}$ | $-1.11\times10^{10}$ |
       | $10^{16}$ | $3.51\times10^{16}$ | $2.8\times10^{14}$ | $3.61\times10^{16}$ | $-2.21\times10^{18}$ |
   - **Philippon threshold.** Even the target smallness would not be enough.
     - By the box principle, any point whose coordinates generate a field of transcendence degree 4 has non-zero integer polynomials of degree $\delta$ and logarithmic height $\sigma$ with $|P(\theta)| \le \exp(-c\,\sigma\delta^4)$ [hand].
     - The card's smallness $\exp(-6T\log T)$ at $\delta \asymp T$, $\sigma \asymp T\log T$ is of order $\exp(-c\sigma)$, the scale of transcendence degree 1.
     - Transcendence degree 5 needs an exponent of order $T^5\log T$. The Round 5 audit states the same requirement as $\exp(-N^a)$ with $a > 5$ [source: `WAVE3_HANKEL_AND_ITERATED_EXP_AUDIT.md` §4.1]. The card's weakest point names this gap.
6. **Falsification of the First Lemma.**
   - **Part (i) is false.**
     - [hand] $\mathcal{S}_R$ lies in the strip $\{|\operatorname{Re} w| < 1\}$, and $\Phi(\zeta) = \frac{4}{\pi}\arctan\zeta$ maps the unit disc onto that strip with $\Phi'(0) = 4/\pi$. Schwarz's lemma applied to $\Phi^{-1}\circ\psi_R$ gives $\psi_R'(0) \le 4/\pi$ for every $R$. The unit disc lies in $\mathcal{S}_R$, so $\psi_R'(0) \ge 1$.
     - [computed] Two independent methods: Jacobi theta functions, using $K'/K = 2R$ and $\psi_R'(0) = 4/(\pi(\vartheta_2^2 + \vartheta_3^2))$ at nome $e^{-2\pi R}$; and a Fourier series for the harmonic extension of $\log|\zeta|$, with $\psi_R'(0) = e^{h(0)}$.

       | $R$ | theta functions | Fourier series | largest $c_1$ with $\psi_R'(0) \ge c_1R$ |
       |---|---|---|---|
       | 1 | 1.07870520238 | 1.078705202 | 1.079 |
       | 2 | 1.26378175550 | 1.263781755 | 0.632 |
       | 4 | 1.27322178403 | 1.273221784 | 0.318 |
       | 5 | 1.27323877722 | 1.273238777 | 0.255 |
       | 10 | 1.27323954474 | not run | 0.127 |
       | 25 | 1.27323954474 | not run | 0.051 |
       | 100 | 1.27323954474 | not run | 0.0127 |

     - The $R = 1$ value equals the square's value $8\sqrt\pi/\Gamma(1/4)^2 = 1.07870520238$ [computed], which checks both methods. $4/\pi = 1.27323954474$. No $c_1 > 0$ works for all $R \ge 4$.
   - **Part (ii) is false.** The kill is the unbounded growth of $\sup_{\mathcal{S}_R}\log|B_4| / (R\log R)$.
     - [hand] $\operatorname{Re}(se^s)$ reaches about $e^\sigma|v|$ on $\mathcal{S}_R$. Each further level then exponentiates, after a change of $u$ small enough to align the phase.
     - [computed] At explicit points of $\mathcal{S}_R$, using $\log|B_4| = \log|s| + \operatorname{Re}B_3$ and $\operatorname{Re}B_3 = |s|e^{\operatorname{Re}B_2}\cos(\arg B_3)$ with $\cos(\arg B_3) = 1.0$:

       | $R$ | point $(u, v)$ | $\operatorname{Re}B_1$ | $\operatorname{Re}B_2$ | $\log\log\lvert B_4\rvert \ge$ |
       |---|---|---|---|---|
       | 4 | $(0.98,\ 0)$ | 17.79 | $1.13\times10^{8}$ | $1.13\times10^{8}$ |
       | 5 | $(0.99130,\ -4.95562)$ | 45.07 | $2.03\times10^{20}$ | $2.03\times10^{20}$ |
       | 6 | $(0.98030,\ -5.20827)$ | 46.82 | $1.22\times10^{21}$ | $1.22\times10^{21}$ |
       | 12 | $(0.98005,\ -11.29793)$ | 95.58 | $3.73\times10^{42}$ | $3.73\times10^{42}$ |

       (The grid search for $R = 8$ returned the same point as for $R = 6$.)
     - The ratio to $R\log R$ grows without bound, roughly like a tower of exponentials in $R$, so no constant $c_2$ exists.

**Verdict: `KILLED`.**
- **Failing tests and stop-list match.**
  - Stop-list item 7, with a change of domain that lowers the gain.
  - Test 3: A5 at base 2.
  - Test 4: the lemma does not separate at $t_{10}$.
  - Test 5: the count fails even with the lemma granted.
  - Test 6: both parts of the First Lemma are false.
- **Counterexample.**
  - $\psi_R'(0) \le 4/\pi$ for every $R$; for example $1.27323954474$ at $R = 100$.
  - $\log\log|B_4| \ge 3.7\times10^{42}$ at a point of $\mathcal{S}_{12}$.
  - The base-2 value field $\mathbb{Q}(i, \log 2, e^{2i})$ has transcendence degree at most 2.
- **Justification.** A long thin domain does not give a long-range Cauchy estimate: the gain at the centre is set by the width. The tower functions still grow without bound along the strip. This is the auxiliary-polynomial mechanism of stop-list item 7 in a different chart, and it gains less than the disc version.

## 3. `CAL-2`

**Claim judged:** the stated height-1 target $\pi^2 \notin \mathbb{Q}$. The card is not rejected for not reaching ${}^4\pi$.

1. **Stop-list.** The nearest entry is item 12. Its reason is that such constructions do not reach towers, and the card claims only height 1. No kill.
2. **A1–A4.** Met for the stated target, as for `CAL-5`:
   - it bounds the size of a real integral;
   - it uses $\cos(\pi/2) = 0$ and $\sin(\pi/2) = 1$;
   - it is not a group argument.
3. **Controls.** Same form as `CAL-5`. No kill on their own.
4. **Decoy.** "Fails already at $n = 0$" is true: $B_0(\sqrt{10}) = 2\sin(\sqrt{10}/2) = 1.999893 \ne 2 = Q_0(10)$ [computed].
5. **Count.** The bound $0 < W_n \le \pi(a/4)^n/(2n)!$ and its decay are correct.
6. **Falsification.** The First Lemma's claim $Q_n \in \mathbb{Z}[X]$ is false for every $n \ge 2$.
   - [computed] $Q_2 = 2 - X/6$, $Q_3 = 2 - X/5$, $Q_4 = X^2/840 - 3X/14 + 2$.
   - [computed] $Q_n$ has a non-integer coefficient for every $2 \le n \le 10$, and for $2 \le n \le 8$ the coefficient of $X$ equals $-\frac{n-1}{2(2n-1)}$.
   - [hand] In general the coefficient of $X$ comes from the $j = n-1$ term: $-\frac{2}{(2n)(2n-1)}\binom{n}{2} = -\frac{n-1}{2(2n-1)}$. It lies in $(-1/4, 0)$ for every $n \ge 2$, so it is never an integer.
   - The rest of the card is correct:
     - the identity $B_n(\pi) = Q_n(\pi^2)$, within $10^{-60}$ for $n \le 10$ at 60 digits [computed];
     - the formula for $g_n^{(2j)}(1)$, which matches direct differentiation for $n \le 10$ [computed];
     - the general boundary identity, which follows from the $1/n!$ run in Section 6 because $g_n = \frac{n!}{(2n)!}h_n$ [hand].
   - The stated reason for integrality is "since $\deg g_n = 2n$ with $2n$ roots counted across $x = \pm 1$". It does not bear on integrality.
     - The zeros of order $n$ at $\pm 1$ only make the low derivatives vanish.
     - The surviving coefficients $(2j)!/(2n)!$ with $j < n$ are reciprocals of products of integers greater than 1.
   - **Consequence.** Step 1 ("$W_n = b^nQ_n(a/b) \in \mathbb{Z}$ for every $n$") is unsupported, so the contradiction in Step 2 is never reached.
     - $b^nQ_n(a/b)$ is not an integer for general $a, b$ [computed: $b^2Q_2(a/b) = 1/3$ at $(a, b) = (10, 1)$ and $35/2$ at $(69, 7)$].

**Verdict: `KILLED`.**
- **Failing test.** Test 6, the falsification of the First Lemma. The lemma's integrality claim is the integrality step of the proof.
- **Stop-list match.** None for the stated target.
- **Counterexample.** $Q_2(X) = 2 - X/6 \notin \mathbb{Z}[X]$.
- **Justification.** The card asserts a false statement; it is not merely missing a step, which is why the verdict is `KILLED` and not `WOUNDED` under §13.
- **Repair.** With the factor $1/n!$ in place of $1/(2n)!$ the coefficients become $\frac{(2j)!}{n!}\binom{n}{2j-n}$, integers because $2j \ge n$. That is a different card.

## 4. `CAL-3`

**Claim judged:** ${}^4\pi - N \ne 0$, from Richardson elimination plus Wüstholz's theorem on $\mathbb{G}_a\times\mathbb{G}_m^2$.

1. **Stop-list.** Items 1 and 4 apply directly.
   - The analytic input is Wüstholz's analytic subgroup theorem on $\mathbb{G}_a\times\mathbb{G}_m^2$ at the algebraic point $(1, -1, N)$. That is a homomorphism into $\mathbb{G}_a^{d_0}\times\mathbb{G}_m^{d_1}$ with algebraic tangent data (item 4).
   - Its content here is Baker's theorem, which item 1 lists.
   - The difference the card claims is that $(X_3, Z_3)$ is eliminated first. That is an algebraic operation valid in every field, so it cannot take the argument outside item 1. It also does not lower the dimension (test 5).
2. **A1–A4.**
   - **A4 fails.** The argument lives inside $\mathbb{G}_a\times\mathbb{G}_m^2$ and $\mathbb{G}_a^2\times\mathbb{G}_m^3$ with algebraic tangent data. Lock check (d) defends this by a dimension drop that does not happen.
   - **A1 fails in substance.** The only analytic statement used also holds in the countable barrier model (test 4).
   - **A2.** The property used, $e^{i\pi} = -1$, enters only through $y_0$, and the barrier model shares it ($E(i\pi_K) = -1$). The lemma involves no base, so it offers nothing that the super-roots lack.
3. **Controls.**
   - **A5 at base 2.** With $N = 65536 = {}^4 2$ the First Lemma is true, so the lemma is consistent with an integer tower.
   - The card's base-2 control replaces $y_0$ by $2i$. That contradicts the lemma's own hypothesis $e^{y_0} = -1$, so the control does not test the stated lemma.
   - **A6 (${}^2\pi$).** If the argument worked, it would prove $\pi^\pi \notin \mathbb{Z}$ without digits. That contradicts no known digit, but it is listed as unknown in `purposes_round7.md` §2.
4. **Decoy.** The First Lemma does not fail at its named decoy. It holds in $\mathbb{C}$ and in $(K, E)$.
   - **In $\mathbb{C}$ it is Baker's theorem** [hand].
     - $e^{y_0} = -1$ with $3 < -iy_0 < 4$ forces $y_0 = i\pi$, and $y_4 = \log N + 2\pi ik$ for some integer $k$.
     - $i\pi$ and $\log N$ are $\mathbb{Q}$-linearly independent logarithms of algebraic numbers: one is imaginary, the other real and non-zero.
     - So $1, i\pi, \log N$ are linearly independent over $\overline{\mathbb{Q}}$, and so are $1, y_0, y_4$.
     - This holds for every $N \ge 2$, with or without the hypothesis, and mentions no base or tower.
   - **In the barrier model $(K, E)$** [source + hand].
     - $(K, E)$ satisfies (Baker): for $\mathbb{Q}$-linearly independent $\lambda_1, \dots, \lambda_n$ with $E(\lambda_j) \in \overline{\mathbb{Q}}$, the elements $1, \lambda_1, \dots, \lambda_n$ are linearly independent over $\overline{\mathbb{Q}}$ [source: `EXPONENTIAL_FIELD_BARRIER.md`, Definition 1.5 and Corollary 4, claim C4].
     - In any exponential field, $E(y_0) = -1$ and $E(y_4) = N \ge 2$ force $y_0$ and $y_4$ to be $\mathbb{Q}$-independent: a rational multiple of $y_0$ has a root of unity as its exponential.
     - So $1, y_0, y_4$ are independent over $\overline{\mathbb{Q}}$ in $K$ as well, and the card's statement that this step fails in $(K, E)$ is false.
     - The condition $3 < -iy_0 < 4$ has no meaning in the unordered field $K$, and dropping it changes nothing.
5. **Dimension count (Step 1) and Step 2.**
   - **Step 1 is false** [computed]. SymPy Gröbner bases in lex order with $X_3, Z_3$ first, for $N \in \{2, 7, 65536\}$:
     - The elimination ideal is $\langle Z_0 + 1,\ X_0 - iZ_1,\ X_2 - X_1Z_1,\ Z_4 - N\rangle$ in the eight remaining coordinates over $\mathbb{Q}(i)$, with Jacobian rank 4.
     - The parametrisation by $(X_0, X_1, Z_2, Z_3)$ projects with generic rank 4.
     - So the projected variety has dimension 4, not 3. $X_4 = X_1Z_3$ stays free once $Z_3$ is eliminated. This is the outcome the card's weakest point names.
   - **Barrier-model check** [source + hand].
     - In $K$ the four-dimensional proper subspace $U_4 = \operatorname{span}(y_0, y_1, y_2, y_4)$ of $D_0$ has $\delta(U_4) \ge 0$ [source: `EXPONENTIAL_FIELD_BARRIER.md` Theorem 1, claim C1].
     - So $\operatorname{td}(U_4\cup E(U_4)) \ge 4$. It is also at most $\operatorname{td}(D_0\cup E(D_0)) = 4$, so it equals 4.
     - Step 1 is pure algebra: if it were valid, it would give $\le 3$ in $K$ too.
   - **Step 2 does not apply.**
     - Wüstholz's theorem needs $\exp_G(u) \in G(\overline{\mathbb{Q}})$. The point $(\log\pi, \pi\log\pi; -1, \pi, N)$ has the transcendental coordinate $\pi$ (Lindemann).
     - The theorem's conclusions are linear (algebraic subgroups). It gives no lower bound of 4 for the transcendence degree of a field that contains $\pi$, $\log\pi$ and $\pi^\pi$.
     - Even granted, "$\ge 4$" against the corrected "$\le 4$" is no contradiction; the barrier model has exactly 4.
6. **Falsification.**
   - The elimination runs in under one second [computed].
   - As a sanity check consistent with Baker, PSLQ finds no integer relation with coefficients up to $10^6$ among $(1, \pi, \log N)$ for $N = 2, 7, 65536$ [computed].
   - The five non-hypothesis equations of $V_N$ hold at $(y, e^y)$ to working precision [computed].

**Verdict: `KILLED`.**
- **Failing tests and stop-list matches.**
  - Test 1: stop-list items 1 and 4.
  - Test 2: A1 in substance, and A4.
  - Test 4: the First Lemma is true at its named decoy.
  - Test 5: Step 1's dimension claim is false.
- **Counterexample.**
  - Elimination ideal $\langle Z_0+1, X_0-iZ_1, X_2-X_1Z_1, Z_4-N\rangle$, of dimension 4.
  - $\operatorname{td}(U_4\cup E(U_4)) = 4$ in $(K, E)$.
  - The First Lemma holds in $(K, E)$ by Corollary 4.
- **Justification.** The lemma is a known theorem that holds in $\mathbb{C}$ and in the countable model alike, so it cannot separate them. The elimination does not lower the dimension, and the subgroup theorem does not apply at a point with the coordinate $\pi$.

## 5. `CAL-4`

**Claim judged:** ${}^4\pi \notin \mathbb{Z}$, from Kneser's tetration pinned by the condition $0 < \operatorname{Im}(z_+(b)\log b) < \pi$.

1. **Stop-list.** Item 11 applies: point counting on a definable curve, with one hypothetical point to exclude.
   - The difference the card claims is Kneser's complex fixed point plus effective Bombieri–Pila on $[-1, 4]$. That does not separate $\pi$ from the super-roots (tests 2 and 4).
   - The curves $\mathcal{C}_b$ vary continuously with $b$, and $\mathcal{C}_{t_N}$ does contain the lattice point $(4, N)$.
   - One such $t_N$ agrees with $\pi$ to more than $6.6\times10^{17}$ digits [source: `purposes_round7.md` §2]. A count that is uniform for $b$ near $\pi$ cannot exclude one point.
2. **A1–A4. A2 fails.** The card's "exact property of $\pi$" is the strip condition, and it holds for every real $b > e^{1/e}$ [hand]:
   - $\lambda = z\log b$ satisfies $\lambda e^{-\lambda} = \log b$, so $\lambda = -W_k(-\log b)$ for some branch $k$.
   - For real $x < -1/e$, the principal branch has $\operatorname{Im}W_0(x) \in (0, \pi)$, and $W_{-1}(x)$ is its conjugate.
   - The primary fixed point is $\lambda_+ = -W_{-1}(-\log b)$, with $\operatorname{Im}\lambda_+ = \operatorname{Im}W_0(-\log b) \in (0, \pi)$.
   - The bound $\pi$ in the condition comes from the branch strip of the logarithm, not from the base.
   - A3 and A4 are met.
3. **Controls.**
   - **The super-root control fails.** At $b = t_N$ every hypothesis of the First Lemma holds and its conclusion is false (test 6).
   - **Bases 2 and 3** are excluded by the hypothesis $b \notin \mathbb{Z}$, not by the mechanism, so that control carries no information.
   - **A6 (${}^3\pi$).** At height 3 the same lemma would claim no lattice point at $s = 3$ for every non-integer $b$ in range. That is false at any such $b$ with ${}^3 b \in \mathbb{Z}$, which exist by continuity between ${}^3(e^{1/e}) < e$ and ${}^3 4$ [hand].
4. **Decoy.** The card says the strip condition fails at $t_{10}$ and at $t_N \in (3, 4)$. It does not [computed]:

   | $b$ | $z_+(b)$ | $\operatorname{Im}(z_+\log b)$ |
   |---|---|---|
   | $e^{1/e} + 10^{-6}$ | $2.7182733 + 0.0052732i$ | 0.00194 |
   | $t_3 = 1.5636279$ | $1.9452697 + 1.3813660i$ | 0.61748 |
   | $t_{10} = 1.7343125$ | $1.3234623 + 1.5947846i$ | 0.87811 |
   | 2 | $0.8246785 + 1.5674321i$ | 1.08646 |
   | 3 | $0.2297501 + 1.2664477i$ | 1.39134 |
   | $\pi$ | $0.1953138 + 1.2352011i$ | 1.41397 |
   | 3.5 | $0.1278606 + 1.1667359i$ | 1.46164 |
   | $4 - 10^{-9}$ | $0.0639598 + 1.0908434i$ | 1.51223 |

   - A scan of 4000 bases in $(e^{1/e}, 4)$ gives values between 0.0490 and 1.5122, all in $(0, \pi)$ [computed].
   - The fixed-point residuals $|b^{z_+} - z_+|$ are below $10^{-50}$ [computed].
   - Every $b$ in $(3, 4)$ satisfies the condition, so every super-root $t_N$ in $(3, 4)$ does.
   - The card's own value at $b = \pi$ ($0.195314 + 1.235201i$, $1.413972$) is correct.
5. **Count.** The weakest point asks for $C(b, d)N^{1/d} < 3$.
   - At $b = t_N$ the curve has three lattice points: $(-1, 0)$, $(0, 1)$ and $(4, N)$. So any valid bound is at least 3 there.
   - A bound continuous in $b$ cannot fall below 3 at $\pi$.
6. **Falsification.** The First Lemma is false at $b = t_{10}$ [computed]:
   - $t_{10} = 1.7343124869733986325$, and ${}^4t_{10} - 10 = 2.6\times10^{-49}$ at 50 digits.
   - Its towers at heights 1 to 4 are $1.73431$, $2.59849$, $4.18187$ and $10.0$.
   - $t_{10}$ lies in $(e^{1/e}, 4)$, is not an integer, and satisfies the strip condition ($0.878$). Since $\operatorname{tet}_b(4) = {}^4b = 10$, the point $(4, 10)$ lies on $\mathcal{C}_{t_{10}}\cap\mathbb{Z}^2$.
   - $t_3$, $t_{100} = 1.8662151675$ and $t_{10^6} = 2.0288114450$ are further counterexamples [computed], as is every $t_N$ in range [hand].
   - Lattice points of $\mathcal{C}_b$ can occur only at $s \in \{-1, 0, 1, 2, 3, 4\}$, where $\operatorname{tet}_b(s) = {}^s b$ [hand]. So the lemma says only "$b, b^b, {}^3b, {}^4b \notin \mathbb{Z}$", under a hypothesis that every $b > e^{1/e}$ satisfies, and Kneser's interpolation plays no role.

**Verdict: `KILLED`.**
- **Failing tests and stop-list match.**
  - Test 1: stop-list item 11.
  - Test 2: A2, since the pinning is not a property of $\pi$.
  - Test 3: the super-root control.
  - Test 4: the hypothesis holds at the named decoys.
  - Test 6: the First Lemma is false.
- **Counterexample.** $b = t_{10} = 1.7343124869733986325$ has $\operatorname{Im}(z_+\log b) = 0.8781 \in (0, \pi)$, and $(4, 10) \in \mathcal{C}_b$.
- **Justification.** The strip condition only says that $z_+$ is the primary fixed point, which every real base above $e^{1/e}$ has. The lemma therefore claims that no base in range has an integer fourth tower, which every super-root contradicts.

## 6. `CAL-5`

**Claim judged:** the stated height-1 target $\pi^2 \notin \mathbb{Q}$, hence $\pi \notin \mathbb{Q}$. The card is not rejected for not reaching ${}^4\pi$; its own weakest point says that it does not.

1. **Stop-list.** The nearest entry is item 12 (Padé, hypergeometric and integral constructions for $\pi$-related constants). Its reason is that such constructions do not reach towers, and the card claims only height 1. It is not a match for the stated target.
2. **A1–A4.**
   - A1 is met: the proof bounds the size and sign of a real integral.
   - A2 is met. The integrality step uses $\cos(\pi/2) = 0$ and $\sin(\pi/2) = 1$; the positivity step uses that $\pi/2$ is the first positive zero of $\cos$. The decoy $\sqrt{10}$ has neither property.
   - A3: the card uses $y'' + \theta^2y = 0$ for $\cos$. For a height-1 target this is legitimate. It is also why the method cannot reach towers (stop-list items 6 and 12), as the card says.
   - A4 is met.
3. **Controls.**
   - **$\varpi = 2$ and $\varpi = 3$.** $A_0(2) = 1.68294197$ and $A_0(3) = 1.99498997$ [computed]. For every $n$ [hand]:
     - At $\theta = 1$ and $\theta = 3/2$ (both below $\pi/2$, so positivity holds), $H_\theta(1)$ and $H_\theta'(1)$ are rational.
     - So $A_n(\varpi) = p\sin\theta + q\cos\theta$ with $p, q \in \mathbb{Q}$.
     - Since $e^{i\theta}$ is transcendental (Lindemann), such a combination is rational only if $p = q = 0$, and positivity excludes that.
     - So $A_n(2), A_n(3) \notin \mathbb{Q}$ for every $n$: the integrality step fails, and no false conclusion is drawn for $2^2 = 4$ or $3^2 = 9$. The card's statement $Z_n \notin \mathbb{Z}$ is correct.
   - **Decoy $\sqrt{10}$.** $A_0(\sqrt{10}) = 1.999893034 \ne 2$, and $A_n(\sqrt{10}) - P_n(10) \ne 0$ for $n = 0, \dots, 10$ (first values $-1.07\times10^{-4}$, $0.0652$, $0.392$, $3.27$) [computed].
   - **A6.** The conclusion is consistent with $\pi \notin \mathbb{Q}$ and with $\pi^2 = 9.8696\ldots$
4. **Decoy test.** The separating step is the identity $A_n(\varpi) = P_n(\varpi^2)$. It uses $\sin(\varpi/2) = 1$ and $\cos(\varpi/2) = 0$, and it fails at $\sqrt{10}$ for $n = 0, \dots, 10$ [computed].
5. **Count.**
   - $Z_n = \frac{\pi}{2}(a/4)^n I_n/n!$ with $I_n = \int_{-1}^1(1-x^2)^n\cos(\pi x/2)\,dx \le 2$, so $Z_n \le \pi(a/4)^n/n!$.
   - For $n > m = \lceil a/2\rceil$, each factor $(a/4)/k$ is below $1/2$ [hand, checked line by line].
   - At the $b = 1$ scale [computed]:

     | $n$ | $A_n(\pi)$ | bound $\pi(\pi^2/4)^n/n!$ |
     |---|---|---|
     | 5 | 0.8039 | 2.39 |
     | 10 | $1.85\times10^{-3}$ | $7.24\times10^{-3}$ |
     | 20 | $1.71\times10^{-11}$ | $9.03\times10^{-11}$ |
     | 40 | $2.58\times10^{-33}$ | $1.88\times10^{-32}$ |
6. **Falsification.** Every attempt failed:
   - $h_n^{(2j)}(1) = (-1)^n\frac{(2j)!}{n!}\binom{n}{2j-n}2^{2n-2j}$ for $2j \ge n$, and $0$ otherwise. This equals direct differentiation for $n \le 10$, $j \le n$ [computed].
   - $P_n \in \mathbb{Z}[X]$, of degree $\lfloor n/2\rfloor$, for $n \le 10$ [computed]; for example $P_2 = 24 - 2X$ and $P_4 = 2X^2 - 360X + 3360$. In general $(2j)!/n! \in \mathbb{Z}$ for $2j \ge n$ [hand].
   - $A_n(\pi) = P_n(\pi^2)$ to within $1.2\times10^{-49}$ for $n \le 10$, at 60 digits [computed].
   - $\theta^2H_\theta + H_\theta'' = \theta^{2n+2}h_n$ holds symbolically for $n \in \{0, 1, 2, 3, 5, 7\}$ [computed].
   - The boundary identity holds at $\theta \in \{1, 3/2, \sqrt{10}/2, \pi/2\}$ to within $2\times10^{-54}$ [computed].
   - The parity relations $H(-1) = H(1)$ and $H'(-1) = -H'(1)$ hold exactly [computed].

**Verdict: `ALIVE`** for its stated target.
- **Failing tests.** None.
- **Stop-list match.** None for the stated target; the nearest entry is item 12.
- **Status of the First Lemma.** Proved by hand (complete) and checked symbolically for $n \le 10$; not kernel-checked.
- **Justification.** Every formula, normalisation, integrality step, positivity step, inequality and decoy check was verified. This is a first-breaker verdict: §13 requires a second breaker before a card is recorded as alive.
- **Bearing on the Round 7 crux.** None.

## 7. Reproduce

Run with `/Users/ali/workspace/iampat/proofs/pitower/.venv/bin/python`. Each block was run as written for this file.

```python
# CAL-2 and CAL-5: the polynomial in X = pi^2 for both normalisations, and the identity at 60 digits
import sympy as sp, mpmath as mp
X = sp.symbols('X'); mp.mp.dps = 60
def poly(n, norm):
    return sp.expand(sum(2*(-1)**(j+n)*sp.factorial(2*j)/norm(n)*sp.binomial(n, 2*j-n)*X**(n-j)
                         for j in range((n+1)//2, n+1)))
print(poly(2, lambda n: sp.factorial(2*n)), '|', poly(2, sp.factorial))   # CAL-2: 2 - X/6 ; CAL-5: 24 - 2*X
for n in range(11):
    P = sp.lambdify(X, poly(n, sp.factorial), 'mpmath')
    A = (mp.pi/2)**(2*n+1)*mp.quad(lambda t: (1-t**2)**n/mp.factorial(n)*mp.cos(mp.pi*t/2), [-1, 1])
    assert abs(A - P(mp.pi**2)) < mp.mpf(10)**-45 and A > 0
print('A_n(pi) = P_n(pi^2) for n <= 10')
```

```python
# CAL-1 (i): conformal radius of (-1,1) x (-R,R) at 0, via theta functions (K'/K = 2R, nome exp(-2 pi R))
import mpmath as mp
def psi0(R):
    q = mp.exp(-2*mp.pi*R); t2, t3 = mp.jtheta(2, 0, q), mp.jtheta(3, 0, q)
    return 4/(mp.pi*(t2**2 + t3**2))
print([mp.nstr(psi0(R), 12) for R in (1, 4, 100)], mp.nstr(4/mp.pi, 12), mp.nstr(8*mp.sqrt(mp.pi)/mp.gamma(0.25)**2, 12))
# -> ['1.07870520238', '1.27322178403', '1.27323954474'] 1.27323954474 1.07870520238
```

```python
# CAL-1 (ii): a point of S_5 with log log|B_4| above 1e20  (B_0 = s, B_k = s exp(B_{k-1}), s = log pi + u + iv)
import mpmath as mp
mp.mp.dps = 60
L = mp.log(mp.pi)
B1 = lambda s: s*mp.exp(s)
def align(f, fp, s0):          # move along the direction of fastest phase change until Im f = 2 pi m
    d = 1j*mp.conj(fp(s0))/abs(fp(s0)); m = mp.nint(mp.im(f(s0))/(2*mp.pi))
    t = mp.findroot(lambda t: mp.im(f(s0 + t*d)) - 2*mp.pi*m, (mp.mpf(0), 1/abs(fp(s0))), solver='secant')
    return s0 + t*d
s = align(lambda s: mp.log(s) + B1(s), lambda s: 1/s + mp.exp(s)*(1 + s), mp.mpc(L + 0.99, -4.955))
mp.mp.dps = 100
s = align(lambda s: mp.log(s) + s*mp.exp(B1(s)),
          lambda s: 1/s + mp.exp(B1(s))*(1 + s*mp.exp(s)*(1 + s)), mp.mpc(s))
B2 = s*mp.exp(B1(s))
print('u =', mp.nstr(mp.re(s) - L, 8), 'v =', mp.nstr(mp.im(s), 8), 'Re B_2 =', mp.nstr(mp.re(B2), 6),
      'cos(arg B_3) =', mp.nstr(mp.cos(mp.arg(s) + mp.im(B2)), 6))
# -> u = 0.98994551 v = -4.9551621 Re B_2 = 1.88938e+20 cos(arg B_3) = 1.0
# log|B_4| = log|s| + Re B_3 and Re B_3 = |s| exp(Re B_2) cos(arg B_3), so log log|B_4| is about Re B_2
```

```python
# CAL-3: eliminate (X3, Z3) from the ideal of V_N (J stands for i)
import sympy as sp
X0, X1, X2, X3, X4, Z0, Z1, Z2, Z3, Z4, J = sp.symbols('X0 X1 X2 X3 X4 Z0 Z1 Z2 Z3 Z4 J')
G = sp.groebner([Z0 + 1, Z1 + J*X0, X2 + J*X0*X1, X3 - X1*Z2, X4 - X1*Z3, Z4 - 7, J**2 + 1],
                X3, Z3, X0, X1, X2, X4, Z0, Z1, Z2, Z4, J, order='lex')
print([g for g in G.exprs if not (g.has(X3) or g.has(Z3))])
# -> [-J*Z1 + X0, X1*Z1 - X2, Z0 + 1, Z4 - 7, J**2 + 1]: four equations in eight coordinates over Q(i), dimension 4
```

```python
# CAL-4: primary fixed point via Lambert W, the strip condition, and the super-root t_10
import mpmath as mp
mp.mp.dps = 50
def zplus(b):
    lb = mp.log(b); z = -mp.lambertw(-lb, -1)/lb
    return z if mp.im(z) > 0 else mp.conj(z)
def tower(b, n):
    v = mp.mpf(1)
    for _ in range(n): v = b**v
    return v
lo, hi = mp.mpf('1.6'), mp.mpf('1.9')
for _ in range(300):                       # bisection for 4t = 10
    mid = (lo + hi)/2
    lo, hi = (mid, hi) if tower(mid, 4) < 10 else (lo, mid)
t10 = (lo + hi)/2
for b in (t10, mp.pi, mp.mpf('3.5')):
    print(mp.nstr(b, 12), mp.nstr(zplus(b), 10), mp.nstr(mp.im(zplus(b)*mp.log(b)), 10))
print('4t_10 - 10 =', mp.nstr(tower(t10, 4) - 10, 3))   # so (4, 10) lies on C_{t_10}
# -> 1.73431248697 (1.323462324 + 1.594784567j) 0.8781060429 ; pi: 1.413971669 ; 3.5: 1.461643567 ; 2.57e-49
```

Results in Sections 2 to 6 that are not covered by these blocks came from longer runs of the same methods:
- the Fourier-series conformal radius;
- the 4000-base scan;
- the growth points for $R = 4, 6, 12$;
- the count table;
- the base-2 jets;
- the general-$\theta$ boundary identity.
