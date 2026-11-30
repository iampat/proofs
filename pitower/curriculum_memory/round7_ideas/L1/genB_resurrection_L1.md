# Lens L1 (computation and proof length), Generation B: audit of the kill and resurrection attempt

- **Round 7, Phase C, Generation B** (`pitower/purposes_round7.md` Section 14: rotation and resurrection). Deliverable `R7.2`, bearing `crux`. Evidence class: `LLM-audited (unrefereed)`; the super-roots of Section 1.3 are certified computations in one library.
- **Author:** Claude Fable 5.2 (`xhigh`), one session, 2026-11-30.
- **Input audited:** `L1/kill_L1.md` (Gemini 4 Neon, Generation A).
- **Outcome:** `CONFIRMED_KILL`, scoped as in Section 0. No card is filed.
- **Checks:** `L1/genB_checks_L1.py`.
- **Distance:** unchanged.

## 0. Outcome and scope

1. **Audit.** The kill stands, as a kill of feasibility. Its four claims hold in substance. Several statements in it are wrong or stronger than what is shown (Section 1.6). None changes the verdict.
   - The header says the computational route "cannot reach" the target. What is shown is that it cannot reach it at a feasible cost with known algorithms. The first object of the lens (a way to decide without holding the bits) exists, by the kill's own Section 3.1. It is useless because of time.
   - The window theorem is correct. I checked the proof line by line and ran its construction. Its hypothesis is not sharp, and the witness on ${}^4e$ given in the kill is an instance of a different and weaker statement.
   - One of the two obstructions claimed at the cubic Taylor term is not an obstruction. The other holds.
2. **Hunt.** I tested the mechanisms named in the brief and some others (Section 3). None gives a first lemma that is false at a named decoy and testable in an hour.
3. **Scope.** "Confirmed" means that no card was found in this session. It is not a proof that no fast algorithm exists. No such proof is known, and none is likely with current methods (Section 1.4).

## 1. Audit of `kill_L1.md`

### 1.1 Verdict on each claim

| Claim | Verdict | Remark |
|---|---|---|
| 1. Membership in $\mathsf{NC}^2$ and in uniform $\mathsf{TC}^0 \subseteq \mathsf{L}$, and the time penalty | Membership: sound, once it is stated for a family. Penalty: an estimate for two known simulations, written as a lower bound | Section 1.2 |
| 2. Window Lower Bound Theorem and its witness | Theorem: correct. Witness on ${}^4e$: real, reproduced, and not an instance of the theorem | Section 1.3 |
| 3. Streaming fails at the cubic term | Conclusion stands. Of the two reasons given, the count of anti-diagonal triples holds; the residues modulo 3 are not an obstruction | Section 1.4 |
| 4. Proof length equals the proof length of $\operatorname{Halts}(M)$ up to a constant | Correct, and without content: both directions are fixed proofs | Section 1.5 |

### 1.2 Claim 1

- **A family is needed.** For one fixed constant every question has constant complexity: the program that prints the answer. The class statements make sense for the map $1^P \mapsto$ the first $P$ bits of ${}^4\pi$. The kill fixes $n$ and lets $P = n + g$ vary, which is this reading.
- **Membership.** Under that reading the argument is the standard one: division and iterated multiplication in $\mathsf{DLOGTIME}$-uniform $\mathsf{TC}^0$, then sums of polynomially many terms of a power series, then a constant number of compositions. One step is skipped: the outer exponential has an argument of size about $n$, not a bounded one. The reduction $r = \theta - n\log 2$ repairs this and needs $\log 2$ to $n + 61$ bits, which is in the class. I did not open the papers; see Section 1.8 for what was confirmed.
- **The penalty is not a bound.** "$\Omega(n^c)$, $c \ge 4$" and "$n^{O(\log n)}$" are costs of two particular simulations. No lower bound on the time of a small-space algorithm is proved for this function, and Section 3.2 item 4 of the kill says so itself. The summary and Section 5 use the symbol $\Omega$ for what is an estimate of one algorithm.
- **The estimate is not derived, and one step in it is wrong.** "Composing four logspace transducers multiplies the polynomial exponents": running times multiply, so exponents add. With the kill's own figure per stage the composed cost would exceed the $n^4$ it then quotes; $10^{72}$ and $10^{26}$ are $n^4$ for $\pi$ and for $e$. The quoted figures therefore understate that algorithm. The direction of the conclusion does not change.
- **The middle of the range is left out.** Section 5 item 1 of the kill offers two cases: quasi-linear time with linear storage, or logarithmic space with time $n^c$. For one multiplication, blocked products give time times space about $n^2$ up to logarithms [M]. For the whole chain I know of no written algorithm with such a trade-off: each level that cannot be stored must be recomputed. The middle does not help in any case: with 1 PB of working storage, one product at time times space $n^2$ already costs about $280\,n$ bit operations (check E).
- **What the claim gets right.** "Sublinear space alone is not the wall" is correct, and it decides how the lens can be closed: not by an impossibility statement about memory.

### 1.3 Claim 2

**Proof check.** I verified each step of the proof in Section 2 of the kill:

| Step | Check |
|---|---|
| $B' = \max(B, 32)$, $2A + 3B' \le m - 84$, $A + B' \le m - 104$ | Arithmetic correct |
| Cells $C_a$ agree with $\pi$ on bits $1..100$ and on $S'$ | Correct: $a < 2^{m-A-101}$ fills exactly bits $101..m-A-1$, no carry |
| $f'$ and $f''$ on $D_{100}(\pi)$ | Recomputed: $f' 2^{-m} \in [1.943171767126,\ 1.943171767603]$, $\log_2 f'' - m = 68.03451$ at $\pi$. The stated ranges contain these |
| $\Delta' \ge 2^{A+69.03}$; $\Delta$ rises by more than $2^{A-32}$ on the first half | Correct |
| A value $v^* \equiv$ odd$/K$ is attained; a grid point $a_0$ within $h^2 \max f''$ of it | Correct. Two details are glossed and harmless: $y_0$ lies within $h$ of the left end of $D_{100}(\pi)$, not at it; the grid misses the last partial step of the half-interval |
| Accumulated phase error below $0.01 \cdot 2^{-B'}$ | Correct |
| The $K$ points form a grid of gap $0.25 \cdot 2^{-B'}$; cells map to arcs of length at least $1.94 \cdot 2^{-B'}$; the arcs cover the circle | Correct |

The constants come from round-to-nearest arithmetic at 512 bits, not from interval arithmetic. The margins are wide, and $\log_2 g'(\pi)$ and $\log_2 {}^4\pi$ are interval-certified in `phase0_controls_benchmark.md` Section 2.4. I count the theorem as proved in prose, not as a certified computation.

**The construction, run.** `genB_checks_L1.py` implements the construction of the proof for any base (variant `odd-step`) and certifies the resulting super-root by a sign change with directed rounding.

| Base | Prefix | Window | Result |
|---|---|---|---|
| $13/5$ ($m = 130{,}704$) | 100 bits | several, up to $[m - 60000,\ m + 3000]$ and $[m,\ m + 43000]$, and random ones | certified in every run inside the hypothesis (check C) |
| $53/20$ ($m = 559{,}863$) | 100 bits | $[m - 110000,\ m + 110000]$ | certified |
| $e$ ($m = 5{,}502{,}868$) | 100 bits | $[m - 1{,}100{,}000,\ m + 1{,}100{,}000]$ | certified (check D2, 122 s): a real $t$ with ${}^4t \in \mathbb{Z}$ that agrees with $e$ on bits $1..100$ and on all $2{,}200{,}001$ bits of the window, and first differs from $e$ at bit 101 |

**The witness in the kill is a different statement.** The kill's check on ${}^4e$ keeps all bits $1..5{,}502{,}842$, frees 15 bits, and fixes a window of 21 bits. I reproduced it (check D1), with one clarification: the reported $a = 15{,}118$ is counted from the value $6690$ that the 15 free bits have in $e$ itself; the cell is number $21{,}808$, and it holds the super-root with integer $\lfloor {}^4e \rfloor + 46{,}667{,}837$. This is in the regime where ${}^4x$ is linear in the free bits. A scan of the $2^{15}$ cells predicts 40 that hold a root (about 48 by a count of lengths; the scan keeps a safety margin), and the kill's cell is one of them. So it shows that a short gap just before the cutoff admits a decoy. It does not exercise the theorem, whose prefix is 100 bits and whose mechanism is the second derivative. The summary sentence "we certify this directly on ${}^4e$" overstates. The row above supplies the missing instance.

**The hypothesis is not sharp.** A variant of the same proof gives more.

> **Proposition G1 (integer step).** With $m$ and $D_{100}(\pi)$ as in the theorem, let $A \ge 32$ and $B \ge 0$ be integers with $A + B \le m/2 - 37$. Then some real $t \in D_{100}(\pi)$ with ${}^4t \in \mathbb{Z}$ agrees with $\pi$ on bits $1..100$ and on every bit of $\{m - A, \dots, m + B\}$. For $A < 32$ apply it with $A = 32$.

*Proof.* Keep the kill's notation with $B' = B$: $h = 2^{-(m-A-1)}$, $y_a = y_0 + ah$, cells $C_a = [y_a, y_a + 2^{-(m+B)})$, $\Delta(y) = f(y+h) - f(y)$. Put $\kappa^- = h^2 \min f'' \ge 2^{2A + 70.03 - m}$ and $\kappa^+ = h^2 \max f'' \le 2^{2A + 70.10 - m}$. Second differences of $a \mapsto f(y_a)$ lie in $[\kappa^-, \kappa^+]$.
1. On the first half of $D_{100}(\pi)$, $\Delta(y_a)$ rises by more than $2^{A - 32} \ge 1$, so it passes an integer $j$. Let $a_1$ be the least $a$ with $\Delta(y_a) \ge j$. Then $\varepsilon_0 := \Delta(y_{a_1}) - j \in [0, \kappa^+)$.
2. Put $\varepsilon_i = \Delta(y_{a_1+i}) - j$ and $S_k = \sum_{i<k} \varepsilon_i = f(y_{a_1+k}) - f(y_{a_1}) - kj$. Then $i\kappa^- \le \varepsilon_i < (i+1)\kappa^+$, and $S_K \ge 1$ for $K = \lceil \sqrt{2/\kappa^-}\, \rceil + 1$. For $i < K$, $\varepsilon_i < G := (\sqrt{2/\kappa^-} + 2)\kappa^+$.
3. Let $z = \lceil f(y_{a_1}) \rceil - f(y_{a_1}) \in [0, 1)$ and let $k$ be the largest index with $S_k \le z$. Then $k < K$ and $0 \le z - S_k < G$. With $N = \lceil f(y_{a_1}) \rceil + kj$ this reads $0 \le N - f(y_{a_1+k}) < G$.
4. $G \le u + u^2$ with $u = \sqrt{2}\,\kappa^+/\sqrt{\kappa^-} < 2^{A + 35.59 - m/2} \le 2^{-1.41 - B}$. So $G < 0.52 \cdot 2^{-B} < 1.94 \cdot 2^{-B}$, which is below the length of the image of a cell. So $f(y_{a_1+k}) \le N < f(y_{a_1+k} + 2^{-(m+B)})$, and $C_{a_1+k}$ contains $t$ with $f(t) = N$.
5. $a_1 + K < 2^{m-A-102} + 2^{m/2 - A - 34} < 2^{m-A-101}$, so the cell lies in $D_{100}(\pi)$ and carries the prescribed bits. $\square$

- **Comparison.** The kill's region $2A + 3B \le m - 180$ lies inside this one. A window that starts at the cutoff may have $m/2 - 69$ bits instead of $m/3 - 60$.
- **Runs.** Variant `integer-step` in the script. Base $13/5$: certified for windows up to $[m - 81,\ m + 65200]$, where $m/2 = 65{,}352$, and in every random run inside the hypothesis (check C). The kill's construction fails on the same inputs once $2A + 3B > m$, as expected. Base $e$ (check D3): prefix 100 bits, window $[m - 75,\ m + 2{,}740{,}000]$, certified; the root first differs from $e$ at bit 101. For $e$ the condition reads $A \ge 75$ and $A + B \le m/2 - 17$, and the kill's theorem transplanted to $e$ stops near $B = m/3 \approx 1.83 \times 10^6$ for such a window.
- **Where the truth probably is.** A count suggests that a decoy exists whenever the free gap has a few more bits than $B$, that is $A + B \le m - 100 - O(1)$: there are $2^{m - A - 101}$ cells, and each holds a root with frequency about $2^{-B}$. Both proofs stop near $m/2$ because both rely on the second difference alone. I have no proof beyond $m/2$.
- **Status.** G1 is a prose proof with certified instances. It is a statement of the same kind as stop-list 14, and it has no bearing on the target.

**What the theorem does and does not show.**

- It concerns one access pattern (a prefix and one window), and procedures that are sound for every real number consistent with the bits read.
- It does not show that an arbitrary set of $o(m)$ positions is insufficient. Section 3.2 item 4 of the kill says that sublinear time "in any bit-oracle or enclosure model is unconditionally blocked by Sections 1–2". That is proved for a contiguous prefix (stop-list 14) and for a prefix with a window. For general sets it is the count above, not a theorem.
- It is not what blocks an extraction of BBP type. Every bit of $\pi$ is cheap to obtain. What is missing is a formula for the middle digits of the exponential of an irrational argument. The heading of finding 2 ("blocking BBP-style cutoff extraction") names the wrong obstacle.

**Two unproved phrases in Section 1.1.** "Each bit in this regime shifts $\{{}^4b\}$ by an order-1 amount" was measured on six bits of $e$ and is not a theorem: in the linear regime the shift for bit $j$ is the fractional part of $f'(b)2^{-j}$, which is small wherever $f'(b)$ has a long run of equal digits. "Because $f'(b)$ is not a dyadic rational" is not known for $b = e$ or $b = \pi$: $f'(e) = {}^4e \cdot {}^3e \cdot (2e^e + e^{e-1} + e^{-1})$, and not even $e^e$ is known to be irrational. Neither phrase is used later.

### 1.4 Claim 3

- **The quadratic term.** Reproduced: with $n = 4096$, $W = 64$, the three anti-diagonals give $\{2^{n-1} r_\pi^2\} = 0.111997887417968$ with error $6.08 \times 10^{-19}$, as stated. My count is 129 word products; the kill says 131. No script was committed, so the convention cannot be compared.
- **The cubic term, first reason: holds.** $\{2^{n-1} r^3\}$ needs the anti-diagonals $i + j + k = B, \dots, B + 3$, each with about $B^2/2$ triples. This is one coefficient of the cube of a polynomial. Known methods need $B^2$ word products in $O(W)$ space, or time times space about $n^2$ with blocked transforms. No lower bound is known.
- **The cubic term, second reason: not an obstruction.** The kill says that the factor 3 in $3!$ makes all $\binom{B}{3}$ upper triples contribute modulo 3, and counts this as a second wall. Each upper triple does contribute a residue. Their total costs about $B/3$ terms, so it is not an obstruction. Write $Y = 2^{n-1} r^3$, so that $\{2^n r^3/6\} = ((\lfloor Y \rfloor \bmod 3) + \{Y\})/3$. The upper triples contribute to $\lfloor Y \rfloor$ the integer $\sum_{s \le B-1} c_s\, 2^{(B-s)W-1}$, where $c_s$ is the coefficient of $x^s$ in $(\sum_i R_i x^i)^3$. Over $\mathbb{F}_3$ cubing is additive: $(\sum_i R_i x^i)^3 = \sum_i R_i x^{3i}$. So $c_s \equiv R_{s/3}$ if $3 \mid s$ and $c_s \equiv 0$ otherwise, and the residue is a sum of about $B/3$ terms. Check B: at $B = 64$ the residue from all $39{,}711$ upper triples equals the 21-term sum; the stream built this way equals the exact value to $3.9 \times 10^{-18}$; and the two residues agree on 200 random block vectors, for odd and even $W$.
- **Why this opens nothing.** The first reason remains. The collapse is special to the exponent $p$ modulo $p$. For the term $r^m/m!$ with large $m$, the odd part of $m!$ has about $m\log_2 m$ bits, and one needs $\lfloor 2^{n-v} r^m \rfloor$ modulo it. Near the truncation degree that is all $n$ bits. The kill makes this point in Section 3.2 item 1, for $r = 1$. It is the real obstruction, and it applies from moderate $m$ on, not at $m = 3$.
- **The oracle is not free.** A block of $r$ at depth $j$ is a block of ${}^3\pi\log\pi$ at depth $j$, which is an exponential to $j$ bits. The inner exponentials must deliver all $n$ bits, not one. Only the outermost level would be served by an extraction of middle digits.
- **Lower bounds from the literature.** The bounds cited (time times space at least $n^2$ for multiplication and hashing on branching programs) concern functions with many output bits and all inputs. Here there is one output bit and no input. The kill says correctly that the single-bit case is open. For a fixed instance the question is not posed until a family is named.

### 1.5 Claim 4

- The proposition is true. The constant is the length of the correctness proof of $M$, which is large and fixed.
- It bounds nothing. It restates the target.
- "A super-polynomial lower bound on $L_{\mathcal{F}}(\operatorname{Halts}(M))$" has no meaning for a single sentence. Frege and Extended Frege are propositional systems and are not systems in which this sentence is stated.
- Proof length and checking cost differ. In Lean a proof by kernel evaluation is a short term whose check is the computation. Form F8 is about the cost of the check.
- Read this way, F8 has two parts. A proof that writes out a rational enclosure of $\pi$ has at least $m$ bits, by stop-list 14. For any other proof nothing is known, in either direction. A short proof from a named open hypothesis already exists: the Round 2 reduction. Whether the hypothesis can be removed is the crux, not a question of L1. The kill reaches the same conclusion.

### 1.6 Errors and corrections

| # | Where | What is wrong | Correction | Effect on the kill |
|---|---|---|---|---|
| E1 | Header, outcome line | "The computational route inside L1 cannot reach" the target | It cannot reach it at feasible cost with known algorithms. If the target is true the computation proves it (form F8). No impossibility is shown | The kill is one of feasibility. The verdict stands |
| E2 | Summary 1; Sections 3.1, 5 | $\Omega(n^c)$, $c \ge 4$, as a lower bound; "multiplies the polynomial exponents" | Cost estimate of one known algorithm, not derived. Exponents add under composition | None |
| E3 | Summary 3; Section 3.2 item 3 | The residues modulo 3 of all upper triples, presented as a second wall of cost $B^3$ | Not a wall: the total residue is a sum of about $B/3$ terms (Section 1.4) | None. The triple count on the anti-diagonals remains |
| E4 | Summary 2; Section 2, "Certified check on ${}^4e$" | Presented as the theorem's construction on ${}^4e$ | It is a search in the linear regime with a prefix of $m - 26$ bits. "$a = 15{,}118$" is an offset from $e$'s own free bits | None. A faithful instance is in Section 1.3 |
| E5 | Section 3.2 item 4 | "Unconditionally blocked" in any bit-oracle model | Proved for two access patterns. A count, not a theorem, in general | None on the verdict; the sentence should be weakened |
| E6 | Section 2, "Consequence" | "Up to about $m/3$ contiguous bits centered around position $m$" | The theorem gives $2m/5$ for a centred window; $m/3$ is for a window starting at $m$. Proposition G1 gives $m/2$ | None |
| E7 | Section 1 table | $j_{\mathrm{lin}}(\pi) = 1{,}106{,}637{,}980{,}546{,}282{,}878$ | $1{,}106{,}637{,}980{,}546{,}215{,}878$ (check A). The value is not used | None |
| E8 | Sections 1.1, 3.1 | $n$ is "a 62-bit integer" | 61 bits | None |
| E9 | Section 1.1 | "Each bit shifts by an order-1 amount"; "$f'(b)$ is not a dyadic rational" | Measured on six bits; unproved (Section 1.3) | None |
| E10 | Section 3.2 item 1 | "Bailey and Borwein explicitly conjecture" that $e$ has no formula of BBP type | One search did not find such a conjecture. I know of no such formula. One search summary quoted a reference page as saying that a digit-extraction algorithm for $e$ exists; a second search did not find that sentence, and I did not open the page | None |
| E11 | Section 4 table | "At least 1–2 EB" of out-of-core storage, citing `phase0_controls_benchmark.md` Section 4.3 | That section gives 2.2 to 3.3 EB for 8 to 12 operands | None |
| E12 | Section 6 | Checks listed without a script | `genB_checks_L1.py` reruns them (Section 1.7) | None |

### 1.7 Rerun of the kill's numbers

| Quantity | In the kill | Recomputed | Agrees |
|---|---|---|---|
| $n$, $f_b$, $r_b$, $\log_2 g'$, $m$, $f' 2^{-m}$ for $e$ and $\pi$ | Section 1 table | same digits | yes |
| $j_{\mathrm{lin}}$ | $2{,}751{,}447$; $\ldots 282{,}878$ | $2{,}751{,}447$; $\ldots 215{,}878$ | $e$ yes, $\pi$ no (E7) |
| $m$ at $b = 2$, $3$ | 22; $12{,}086{,}286{,}059{,}347$ | same | yes |
| Taylor degrees $M_e$, $M_\pi$ | $303{,}023$; $\ldots 442{,}816$ | $303{,}023$; $\ldots 442{,}818$ | yes; the last digits of the kill's $M_\pi$ are rounding |
| Bits of $3^{v_3(M!)}$ | $240{,}140$; $3.22 \times 10^{16}$ | $240{,}133$; $3.22 \times 10^{16}$ | yes, to the precision claimed |
| Six single-bit flips of $e$ | Section 1.2 table | all twelve digits of every row | yes |
| Nearest super-root of ${}^4e$ | $-\log_2 \lvert e - t\rvert = 5{,}502{,}870.7685$; first difference at bit $5{,}502{,}871$ | same; bracket certified | yes |
| Window witness on ${}^4e$ | $a = 15{,}118$, offset $46{,}667{,}837$ | certified, with $a$ read as in E4 | yes |
| Quadratic stream, $n = 4096$ | $0.111997887417968$, error $6.08 \times 10^{-19}$, 131 products | same value and error, 129 products | yes |
| Triple counts at $B = 64$ | $2{,}016$; $41{,}664$ | same | yes |

### 1.8 Source status

Tags: [V*] confirmed today from a search summary, the source itself not opened; [M] from memory, not checked today.

| Claim | Used in | Tag |
|---|---|---|
| Division is in $\mathsf{DLOGTIME}$-uniform $\mathsf{TC}^0$ (Hesse, Allender and Barrington 2002). A corrigendum appeared in 2014; the kill does not cite it | Claim 1 | [V*] |
| $\exp$ and $\log$ are constructed in the theory $\mathsf{VTC}^0$ (Jeřábek, arXiv:2206.12164) | Claim 1 | [V*] |
| Power series with polynomially many terms are in $\mathsf{TC}^0$ given division and iterated multiplication (Reif and Tate; Maciel and Thérien) | Claim 1 | [M] |
| Depth $d$ circuits are simulated in space $O(d)$ (Borodin) | Claim 1 | [M] |
| Time times space at least $nm$ for universal hashing, and a quadratic trade-off for $a + bc$ over a field, on branching programs (Mansour, Nisan and Tiwari 1993) | Claim 3 | [V*] |
| Abrahamson 1991 treats integer multiplication among its trade-offs | Claim 3 | [V*] for the topic; the bound was not read |
| Sauerhoff and Woelfel 2003 treat the middle bit of multiplication on restricted branching programs | Claim 3 | [V*] for the record only |
| A conjecture of Bailey and Borwein that $e$ has no formula of BBP type | Claim 3 | not found (E10) |
| Blocked multiplication with time times space about $n^2$ | Sections 1.2, 3 | [M] |
| The $n$-th binary digit of $e$ in space about $n/\log n$ through the prime powers of $M!$ | Section 3 | My own derivation, not checked against the literature, and not a statement about what is published |
| A digit-extraction algorithm for $e$ | Sections 2, 4 | Unread pointer: one search summary attributed such a statement to the MathWorld entry "Digit-Extraction Algorithm"; a second search did not reproduce it. Its time and space are unknown to me |

### 1.9 Audit verdict

`kill_L1.md` is sound as a kill of feasibility. E1 to E12 change wording, one reason and a few numbers. The memo does not prove, and should not be read as proving, that no fast small-space algorithm exists.

## 2. Resurrection: the smallest change that would make each dead item live

| Dead item of the kill | Smallest change | Status of that change |
|---|---|---|
| Small space (Section 3.1) | A small-space algorithm whose time is quasi-linear, not a large power | Unknown. Not excluded by any theorem |
| Window access to $\pi$ (Section 2) | None. A decoy exists for every window covered by the theorem or by G1 | Closed for those patterns |
| Middle digits of $\exp(r)$ (Section 3.2) | An algorithm for the first few bits of $\{2^n e^r\}$ from block access to $r$, in time $n \cdot \operatorname{polylog}$ and space $n^{1-\varepsilon}$ | I know of none within these bounds, even for $r = 1$ (see the pointer in Section 1.8). The cubic term is cheaper than the kill says and still costs $B^2$ |
| Modular reduction (Section 4) | A ring map from a ring containing $\pi$ to a finite ring that respects the real fractional part | None exists (stop-list 14) |
| Oscillatory integral (Section 4) | None: the phase is the quantity sought | Circular |
| Succinct arguments (Section 4) | A prover that does less work than the evaluation | No such construction: the prover evaluates the circuit |
| Direct evaluation (Section 4) | Hardware and storage at the scale of `phase0_controls_benchmark.md` Section 4.3 | Outside the project |
| Form F8 (Section 5) | A proof that is not an evaluation | Another lens |

## 3. The hunt

### 3.1 Screens

| Screen | Question | Decides |
|---|---|---|
| **S1. Precision** | Does the method work from finitely many bits of $\pi$, or of $\theta = {}^3\pi\log\pi$? Then it needs about $m$ bits (stop-list 14), and at least that many bit operations | Floor on cost |
| **S2. Cost** | Is the total work, with known algorithms, below direct evaluation? | Whether anything is gained |
| **S3. Controls** | Base 2, base 3, a super-root; ${}^4e$ | A5, A6 |
| **S4. Proof status** | Is the output a deterministic, checkable proof, or an argument with probabilistic or cryptographic soundness? | Whether it could be a proof at all |
| **S5. First lemma** | Is there a statement false at a named decoy and testable in an hour? | Card field 6 |

A computation at full precision is the first of the two kinds of proof named in the round spec (Section 2, fact 1): it separates $\pi$ from the super-roots by reaching the precision at which they differ, and it agrees with the controls A5 and A6. So a card in this lens could only be an algorithm, and its first lemma would be a run on ${}^4e$ within stated resources, with base 2 as the decoy (the run must return an enclosure that contains an integer).

"Basis": *run* means a check in the script; *paper* means an argument written here and not run; *cited* means taken from the named memo.

### 3.2 Candidates

| # | Mechanism | What it would give | Basis | Fails | Reason |
|---|---|---|---|---|---|
| **H1** | Time and space trade-off by blocked products | The evaluation in storage $S \ll n$ | paper; run (E) | S2 | For one product, time is about $n^2/S$: $6 \times 10^{20}$ bit operations at 1 PB. For the chain, levels that cannot be stored are recomputed. Direct evaluation is cheaper at every $S$ |
| **H2** | Logarithmic space, or constant-depth parallel circuits | No memory wall; no depth wall | cited (kill Section 3.1) | S2 | Total work is at least that of direct evaluation. Parallel depth is not the constraint; work and storage are |
| **H3** | Middle-digit extraction for $\exp(r)$ | The outer level without $n$-bit operands | run (B) and paper | S5: no algorithm | Square: linear. Cube: $B^2$, after the correction of E3. General $m$: the odd part of $m!$ needs all $n$ bits (Section 1.4). Nothing to test |
| **H4** | A special series for the tower of $e$: form F7 at $s = 1$, ${}^4e = \sum_m t_{4,m}/m!$ with integer $t_{4,m}$ | Exact rational arithmetic, as for $e = \sum 1/m!$ | run (E) | S2 | The terms grow until $m \approx 3.76 \times 10^8$, where $m!$ has about $10^{10}$ bits, against $n_e = 5.5 \times 10^6$. At height 3 the series is still 11.9 short of ${}^3e$ after 260 terms. For base $\pi$ the point $s = \log\pi$ is irrational and the approach does not start |
| **H4b** | The mixed-radix spigot for $e$ (digits of $e$ from the expansion in bases $1/2, 1/3, \dots$), and its analogue for $\exp$ of a rational | Digits produced one after another with small integers only | paper [M] | S2; not applicable at $\pi$ | The state is an array of about $n/\log n$ small integers, so the memory is linear in $n$ up to a logarithm, and the time is about $n^2/\log n$: worse than direct evaluation on both counts. It needs a rational argument with small numerator and denominator; $r$ here is irrational |
| **H5** | Split ${}^4\pi = \pi^K \cdot \pi^\varphi$ with $K = \lfloor {}^3\pi \rfloor$, $\varphi = \{{}^3\pi\}$ | An integer power of $\pi$ times a number of size 1 | paper | S2 | $\varphi$ is needed to $n$ bits, so ${}^3\pi$ is needed to $n + 61$ bits, as before. Each level of the tower expands errors by its derivative, so every level must be held to about $n$ bits in any enclosure method |
| **H6** | Decide without evaluating: exhibit one non-zero fractional bit | A proof from a single bit | paper | S5 | A certified bit at depth $n + 1$ of $2^f$ is middle-digit extraction (H3) |
| **H7** | Interactive proofs, probabilistically checkable proofs, succinct arguments, incrementally verifiable computation | A short check | cited (kill Section 4) and paper | S2, S4 | The prover performs the evaluation. Soundness is probabilistic or rests on assumptions; the output is not a proof in ZFC or Lean |
| **H8** | A deterministic certificate shorter than the trace | A short proof of form F8 | paper | S2 | A certificate with an enclosure contains $\lfloor {}^4\pi \rfloor$, which has $n$ bits. One that states only the fractional part needs H3 to be checked. Checking $\exp$ costs as much as computing it |
| **H9** | Reduction modulo an integer, Euler's theorem, $p$-adic towers | The units digit without the leading digits | cited (stop-list 6, 14; `phase0_controls_benchmark.md` Section 2.2) | Not applicable at $\pi$ | Works at base 3 because the base is an integer. No ring map exists for $\pi$ |
| **H10** | Straight-line programs over the integers | A sign or integrality test in the counting hierarchy | cited (kill Section 4) | Not applicable | The tower is not an integer program. For rational bases the cost is the same order ($2.52 \times 10^{18}$ bits for $22/7$, crux brief item 13) |
| **H11** | Incompressibility: an integer ${}^4\pi$ would be a string of $n$ bits with a description of constant length | "Such strings are rare" | paper | S3 (A5), S4 | Not a proof. At base 3 the same remark holds and ${}^4 3$ is an integer |
| **H12** | A lower bound on proof length | "Brute force is necessary" | paper | Card field 7 | No method bounds from below the length of proofs of one true sentence in ZFC. Such a bound would not lead to the target; it would say the target is out of reach |
| **H13** | A shorter proof from stronger axioms | A short proof | cited (Round 2) | Restatement | It exists from Schanuel's conjecture at one tuple. That is the distance statement |
| **H14** | BBP access to the bits of $\pi$ feeding a streaming chain | Bits of $\pi$ on demand in logarithmic space | paper | S2 | The first transcendental step, $\log\pi$, already needs all bits of $\pi$ and returns all $n$ bits. From there it is H1 or H3 |
| **H15** | Quantum or analogue evaluation | Speed-up | paper [M] | S2 | I know of no quantum speed-up for evaluating an elementary function to $n$ bits. Not available in any case |
| **H16** | Fewer bits of $\pi$ by a cleverer access pattern | A cost below $m$ bit reads | run (C, D2, D3) | S1 | Prefix and window: decoys exist up to $m/2$ bits of window (G1). General patterns: the count of Section 1.3 predicts a decoy whenever fewer than about $m - 100$ positions are read |

### 3.3 Result

No candidate reaches card field 6. H3 is the only one with a new fact (the cubic term), and that fact does not extend. The lens ends where the kill ended it.

## 4. The minimal breakthrough that would resurrect L1

Stated as exactly as I can.

1. **The floor.** A procedure that is sound for every real consistent with what it reads must fix $\pi$ to $m \approx 2.213 \times 10^{18}$ bits when it reads a prefix. Reading that many bits once, 64 at a time at $10^9$ steps per second, is about one core-year (check E).
2. **The model estimate for known algorithms** is $10^6$ to $10^9$ core-years and exabytes of storage (`phase0_controls_benchmark.md` Section 4.3).
3. **The breakthrough is an algorithm in the gap between 1 and 2.** It would need all of:
   - **(a) Outer level.** Given block access to a real $r \in [0, \log 2)$, a certified enclosure of $\{2^n e^r\}$ of width $1/8$ in time $n \cdot \operatorname{polylog}(n)$ and space $n^{1-\varepsilon}$. I know of no algorithm within these bounds even for $r = 1$, that is, for the digits of $e$; I did not establish that none is published (Section 1.8).
   - **(b) Inner levels.** The same resources for streaming all $n$ bits of ${}^3\pi$ and of $\pi^\pi$.
   - **(c) Constants** small enough that the total falls by at least three orders of magnitude below the low end of the model.
4. **Its first lemma** would be: a certified enclosure of $\{{}^4e\}$ of width $1/8$ (the value is $0.2212\ldots$, so the enclosure excludes 0) with memory $o(n_e)$ and time quasi-linear in $n_e$; decoy: base 2, where the same run must return an enclosure containing 0. This is testable in an hour once an algorithm exists. I know of none.
5. **Even then** the outcome would be a plan for a computation of at least $10^{18}$ to $10^{20}$ operations, not a proof within a round.
6. **Otherwise** L1 is revived only by hardware (re-entry trigger 2 of the kill), or the problem is solved by a proof that is not an evaluation, which belongs to another lens.

## 5. What is not excluded

1. An algorithm as in Section 4, item 3. No theorem excludes it, and none is likely to: lower bounds of this kind are not known for any explicit function.
2. A decoy theorem for arbitrary sets of positions, and for windows beyond $m/2$. This matters only for the lower-bound side of the lens.
3. A proof of the target that is shorter than the evaluation. This is the crux and not a matter for L1.
4. Any mechanism I did not think of. Section 3.2 is a list.

Re-entry conditions: those of `kill_L1.md` Section 6, with trigger 1 restated as Section 4, item 3 above.

## 5a. Note for the coordinator

- The index row for L1 reads `KILL`. It is a kill of feasibility, not a statement that the object of the lens cannot exist (E1).
- If `kill_L1.md` is revised by its author, the corrections that change content are E3, E5 and E7. The others are wording.
- Proposition G1 and the certified instances are by-products. If the obstruction log wants them, the entry is a scope note on stop-list 14: a prefix together with a window of up to half the bits is not enough either. I make no claim about distance.

## 6. Checks run and not run

Run with the project Python (`gmpy2` 2.3.2, MPFR 4.2.2). Parts A, B, E: round-to-nearest or exact rationals. Parts C, D: each super-root certified by a sign change with MPFR directed rounding, one library.

| Check | Content | Result |
|---|---|---|
| A | Constants of the kill at 700 bits; theorem constants | As in Section 1.7; two discrepancies (E7, E8) |
| B | Quadratic and cubic block streams against exact rationals; residue modulo 3 by brute force and by the Frobenius sum; 200 random vectors | All agree |
| C | Both window constructions on $13/5$ and $53/20$; the same outside their hypotheses | Inside: certified in every run (14 odd-step, 15 integer-step). Outside: the constructions fail, as expected |
| D1 | Six bit flips of $e$; nearest super-root; the kill's window witness | Reproduced (Section 1.7); the kill's cell is in the predicted list and is certified; 93 s |
| D2 | Odd-step construction on ${}^4e$: prefix 100, $A = B = 1{,}100{,}000$ | Certified, 122 s |
| D3 | Integer-step construction on ${}^4e$: prefix 100, $A = 0$ (raised to 75), $B = 2{,}740{,}000$ | Certified, 646 s |
| E | Tree series at $s = 1$; cost figures | As in H1, H4 and Section 4 |

Parts A, B, C, E together take under a minute. D1 to D3 are behind flags and took 14 minutes together. Every row above reports what this script printed. One qualification: the run of D1 to D3 started before the last edit of the script, which changed only the inequality behind the printed `hypothesis` flag of the integer-step variant (the constant of Proposition G1). The flag is true for D3 under both versions, and parts A, B, C, E were rerun after that edit.

Not run:

- Any Lean check, gate, test suite or build. No code outside this directory, no Lean file and no contract was touched.
- A second library for the certified super-roots (`mpmath.iv` was not used).
- Any test of the membership statements of Claim 1; they rest on the literature as tagged.
- Any check of rows whose basis is "paper" or "cited": H2, H4b, H5 to H15.
- The statements tagged [M], and the full texts behind those tagged [V*].
- Proposition G1 has no formal check. Its proof is prose; the runs certify instances at two bases and at $e$, not the statement at $\pi$.

## 7. Sources

Confirmed today from search summaries only (no full text opened):

- W. Hesse, E. Allender and D. A. Mix Barrington, "Uniform constant-depth threshold circuits for division and iterated multiplication", *J. Comput. System Sci.* 65(4) (2002), 695–716; corrigendum *J. Comput. System Sci.* 80(2) (2014).
- E. Jeřábek, "Elementary analytic functions in $\mathsf{VTC}^0$", arXiv:2206.12164.
- Y. Mansour, N. Nisan and P. Tiwari, "The computational complexity of universal hashing", *Theoret. Comput. Sci.* 107(1) (1993), 121–133.
- K. Abrahamson, "Time-space tradeoffs for algebraic problems on general sequential machines", *J. Comput. System Sci.* 43(2) (1991), 269–289.
- M. Sauerhoff and P. Woelfel, "Time-space tradeoff lower bounds for integer multiplication and graphs of arithmetic functions", STOC 2003, 186–195.

Searched and not found: a conjecture of Bailey and Borwein that $e$ has no formula of BBP type.

From memory, not checked today: every item tagged [M]; Borodin's simulation; Reif and Tate; Maciel and Thérien; the cost of blocked multiplication.

Repository files read: `CLAUDE.md`; `pitower/purposes_round7.md`; `ROUND7_CRUX_BRIEF.md`; `round7_ideas/INDEX.md` (first part); `round7_ideas/phase0_controls_benchmark.md` Sections 2 to 4; `L1/kill_L1.md` in full; `L12/genB_resurrection_L12.md` for the format.

## 8. Disclosure

- I did not read the kills of the other lenses, apart from the L12 Generation B memo, which I used as a model for the layout.
- I started no subagent. I called the session's reviewer tool twice. The first call, before writing, timed out and returned nothing. The second, after the first commit, asked for: the rows of Section 6 to report only what the committed script printed; the wording of the correction about residues modulo 3 (E3); a row for the classical spigot (H4b); weaker wording about digit extraction for $e$, because one of my own search summaries pointed the other way; and the removal of one superlative. All were applied.
- Web access: nine searches, no page opened.
- Files written: `L1/genB_resurrection_L1.md` and `L1/genB_checks_L1.py`. No existing file was edited.
