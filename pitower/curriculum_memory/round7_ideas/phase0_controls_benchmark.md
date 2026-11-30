# Round 7 Phase 0: numerical controls and the tower-of-e benchmark

- **Step:** the numerics row of `purposes_round7.md` §10 (controls at bases 2 and 3, the ${}^4 e$ benchmark). Model: Claude Opus 5.5 (`max`), the first choice for this step; not produced under fallback.
- **Files:** `pitower/prm_search/round7_controls.py`, `pitower/prm_search/test_round7_controls.py`, this note.
- **Bearing:** `tool`. Consumers: the controls A5 and A6 used by every breaker (§5, §13); lens L1 (computation and proof length); lenses L5 and L11 (form F7).
- **Distance before and after:** unchanged. It is still the Round 2 reduction: Schanuel's conjecture at the tuple $(i\pi, \log\pi, \pi\log\pi, \pi^\pi\log\pi, {}^3\pi\log\pi)$ plus linear independence of $1, \pi, {}^2\pi, {}^3\pi$ implies the target (kernel-checked). Nothing in this note bears on the target.

## Summary

1. **Negative controls.** The crux relation ${}^3x \cdot \log x = \log N$ holds exactly at $x = 2$, at $x = 3$ and at every real super-root $t_N$. The super-root nearest to $\pi$ agrees with $\pi$ far beyond the precision of any computation done so far (§2.4), and $|e^{ix} + 1|$ is equally small there. A first lemma that holds at any of these points is a decoy.
2. **The exact property of $\pi$.** $e^{ix} = -1$ holds at $3\pi$, $5\pi$ and $-\pi$ as well. Together with $3 < x < 4$ it singles out $\pi$.
3. **Positive controls.** ${}^3\pi$ and ${}^4 e$ are certified non-integers by two independent libraries, MPFR with directed rounding and mpmath interval arithmetic, which return bit-identical enclosures. The results agree with the Round 2 and Round 3 records.
4. **Lens L1.** Changing bit $j$ of the base $b$ moves ${}^4 b$ by about $2^{\log_2 ({}^4x)'(b) - j}$; this was measured at $b = e$. So bits past position $\log_2 ({}^4x)'(b) + g$ move ${}^4 b$ by less than $2^{-g}$; for $\pi$ that position lies just past the bit budget of the brute-force computation (§2.4, §4.1). A ladder of bases puts the cost of the same computation for $\pi$ between about $10^6$ and $10^9$ core-years, depending on the cost model, with about 36 exabytes of memory for these libraries. These are model estimates, not certificates.
5. **Form F7.** The tree coefficients $t_{k,m}$ are computed exactly by two methods, checked by brute force on small trees and checked numerically against the tower function itself. Divisibility and growth data are recorded for L5 and L11.

## Reproduce

From `pitower/` in the worktree. T3 worktrees have no `.venv`, so the main checkout's interpreter was used; pytest takes `pitower/pyproject.toml` as rootdir, so imports resolve to the worktree.

```bash
PY=/Users/ali/workspace/iampat/proofs/pitower/.venv/bin
$PY/pytest prm_search/test_round7_controls.py -v
$PY/python -m prm_search.round7_controls controls          # all fast controls, JSON
$PY/python -m prm_search.round7_controls trees             # tree counts and diagnostics, JSON
$PY/python -m prm_search.round7_controls bench --include-long --out bench.json
$PY/python -m prm_search.round7_controls rung --base e --guard 128 --method mpfr   # one run
```

Environment of the recorded runs: Apple M5 Pro, 18 cores, macOS 27.2.1 (arm64), Python 3.12.16, gmpy2 2.3.2, MPFR 4.2.2, GMP 6.3.0, mpmath 1.3.0 with the gmpy backend. The benchmark ran from `round7_controls.py` with SHA-256 `178d6963845a506828189a67e6b7ee58033383ada79e1228d648e9a3404a5c93` (the run records it), started 2026-11-30T04:22:36Z and finished 2026-11-30T04:44:54Z. The committed file differs from that one in two places, and no measurement depends on either: `extrapolate_cost` now reports the working precision for $\pi$ as an exact integer (it had passed through a float and printed 2,213,275,961,092,431,872 instead of 2,213,275,961,092,431,884), and the docstring of `bit_dependence_experiment` now states the carry caveat of §4.1. Reverting both edits reproduces the recorded SHA-256. The cost figures in §4.3 were recomputed from the recorded ladder rows with the committed file.

## 1. How the enclosures are certified

- **Method MPFR.** The tower is evaluated twice with gmpy2: every operation rounded down, then every operation rounded up. MPFR returns the correctly rounded result in the requested direction. Every map in the chain ($\log$, a product of positive numbers, $\exp$) is increasing on the arguments used, since all bases exceed 1. So the two results bracket the exact value.
- **Method mpmath.iv.** The same chain in mpmath interval arithmetic: an independent implementation of $\exp$ and $\log$.
- **Reading.** Integer parts, fractional digits and distances to $\mathbb{Z}$ are read from the exact dyadic endpoints $m \cdot 2^e$ with Python integers. A number is certified non-integral when both endpoints have the same floor $F$ and the lower endpoint exceeds $F$. The certified fractional digits are the common prefix of the truncated digits of both endpoints. The decimal digit count $D$ of an integer part $F$ is also checked exactly: $10^{D-1} \le F < 10^D$.
- **Working precision.** $p = K + 1 + g + 64 + a$ bits, where $K = \lfloor \log_2 {}^h b \rfloor$, $g$ is the guard and $a = \lceil \sum_k \log_2(1 + y_k) \rceil$ with $y_k = {}^{k-1}b \cdot \log b$ bounds the bits lost along the chain. A precision that is too low can only fail to certify. It cannot certify a wrong value.
- **Decimal display.** Bounds stated in the text with $\le$, $\ge$, $<$ or $>$, and the bound columns of the tables in §2, are rounded outward from the certified endpoints. Enclosures written as decimal intervals elsewhere are rounded to the digits shown.
- **Cross-library check.** At each step MPFR returns the closest representable bound for its inputs. A valid mpmath.iv chain at the same precision can therefore only be equal or wider. The comparison function checks this exactly, and the tests assert it. With mpmath 1.3.0 the endpoints were also bit-identical on every rung where both libraries ran (§3.1, §3.3, and the bases 3/2 to 13/5 in the tests). mpmath does not promise that, so it is recorded as an observation and not asserted.

## 2. Negative controls (test A5)

### 2.1 Base 2

| Quantity | Value | How |
|---|---|---|
| ${}^2 2,\ {}^3 2,\ {}^4 2$ | $4,\ 16,\ 65536$ | integer arithmetic |
| ${}^3 2 \cdot \log 2 - \log 65536$ | $0$ exactly, since $2^{16} = 65536$ | integer identity |
| interval value of the same | contains 0; width $2^{-123}$ at 128 bits, $2^{-251}$ at 256 bits | mpmath.iv |

The crux relation holds at $x = 2$ with $N = 65536$.

### 2.2 Base 3

| Quantity | Value | How |
|---|---|---|
| ${}^2 3,\ {}^3 3$ | $27,\ 3^{27} = 7\,625\,597\,484\,987$ | integer arithmetic |
| ${}^4 3 = 3^{7\,625\,597\,484\,987}$ | an integer, since the exponent is a positive integer | |
| $\log_{10} {}^4 3 = 3^{27}\log_{10} 3$ | $3\,638\,334\,640\,024.09968557457937038\ldots$ | mpmath.iv at 128 and 256 bits |
| decimal digits of ${}^4 3$ | $3\,638\,334\,640\,025$ | floor certified at both precisions |
| leading digits | $1.2580142906274913178 \times 10^{3\,638\,334\,640\,024}$ | $10^{\{3^{27}\log_{10}3\}}$, certified at both precisions |
| last 20 digits | $\ldots 06738945776100739387$ | $3^{3^{27}} \bmod 10^{20}$, computed directly and again through Euler's theorem modulo $2^{20}$ and $5^{20}$ with the CRT; the two agree |

The crux relation holds at $x = 3$ with $N = {}^4 3$. The last line uses reduction modulo $m$, which exists because the base is an integer. For base $\pi$ there is no such reduction (`compute_frontier/BRUTE_FORCE_COST_MODEL.md` §4.1).

### 2.3 Real fourth super-roots $t_N$ (${}^4 t_N = N$)

The approximate root comes from the red-team solver (`redteam_filter/decoy_bases.py`, `_solve_fourth_super_root_from_log_target`). Only the interval check certifies. With $G(x) = {}^3x \log x - \log N$, strictly increasing on $(1, \infty)$, the enclosure $[\ell, u]$ (width $3 \cdot 2^{-160}$, endpoints exact dyadics) satisfies $G(\ell) < 0 < G(u)$ in interval arithmetic at 320 bits. So $(\ell, u)$ holds exactly one root. On $[\ell, u]$, $|e^{ix} + 1| = 2|\cos(x/2)|$ is bounded below.

| $N$ | $t_N$ (40 digits) | upper bound of $G(\ell)$ | lower bound of $G(u)$ | upper bound of $\max \lvert{}^4x - N\rvert$ on $[\ell, u]$ | lower bound of $\lvert e^{ix}+1\rvert$ on $[\ell, u]$ |
|---|---|---|---|---|---|
| 2 | 1.446601432429864174597333987597661480687 | $-2.63 \times 10^{-48}$ | $2.93 \times 10^{-48}$ | $5.9 \times 10^{-48}$ | 1.499250392 |
| 3 | 1.563627903284840548836495504884291915576 | $-4.23 \times 10^{-48}$ | $4.82 \times 10^{-48}$ | $1.5 \times 10^{-47}$ | 1.419273308 |
| 10 | 1.734312486973398632520284299232107273517 | $-1.48 \times 10^{-47}$ | $7.70 \times 10^{-48}$ | $1.5 \times 10^{-46}$ | 1.293995004 |
| 65536 | 2 | $-5.62 \times 10^{-47}$ | $1.12 \times 10^{-46}$ | $7.4 \times 10^{-42}$ | 1.080604611 |

For $N = 65536$ the enclosure contains 2, and $t_{65536} = 2$ exactly by uniqueness. The values for $N = 2, 3, 10$ agree with an independent bisection in the tests. These roots lie in $(1, 3)$. The red-team suite also supplies super-roots in $(3, 4)$, including two within $10^{-100}$ of $\pi$.

### 2.4 Sensitivity of ${}^4x$ at $x = \pi$ and the nearest super-root

Write $f(x) = {}^4x$ and $g = \log f = {}^3x \log x$, so $f' = f\,g'$ with
$$g'(x) = {}^3x \left( {}^2x \log x \left( (1 + \log x)\log x + \tfrac1x \right) + \tfrac1x \right).$$
Certified in mpmath.iv at 256 and 512 bits (both give the same digits):

| Quantity | Value |
|---|---|
| $\log_{10} {}^4\pi$ | $666\,262\,452\,970\,848\,503.958096488385\ldots$ |
| decimal digits of ${}^4\pi$ | $666\,262\,452\,970\,848\,504$ (as in Round 2) |
| $\log_2 {}^4\pi$ | $2\,213\,275\,961\,092\,431\,622.88232133254\ldots$, so $p^* = 2\,213\,275\,961\,092\,431\,623$ bits |
| $\log_2 g'(\pi)$ (extra base bits) | $67.0760921015624$ (Round 3 cost model: 67.076092) |
| $\log_{10} f'(\pi)$ | $666\,262\,452\,970\,848\,524.150012202875\ldots$ |
| $g'$ on $J = [\pi - 2^{-40}, \pi + 2^{-40}]$ | within $[1.5556636874 \times 10^{20},\ 1.5556636878 \times 10^{20}]$ |

**Statement.** Let $N$ be an integer nearest to ${}^4\pi$ (it is ${}^4\pi$ itself if the target is false). Then
- $|t_N - \pi| \le 10^{-666\,262\,452\,970\,848\,524.15}$, so $|t_N - \pi| < 10^{-666\,262\,452\,970\,848\,524}$;
- every other super-root $t_M$ satisfies $|t_M - \pi| \ge 10^{-666\,262\,452\,970\,848\,524.63}$;
- consecutive super-roots near $\pi$ are spaced between $10^{-666\,262\,452\,970\,848\,524.63}$ and $10^{-666\,262\,452\,970\,848\,523.84}$, around $1/f'(\pi) \approx 10^{-666\,262\,452\,970\,848\,524.15}$;
- $|e^{i t_N} + 1| = 2|\sin((t_N - \pi)/2)| \le |t_N - \pi| < 10^{-666\,262\,452\,970\,848\,524}$.

**Proof.** $|N - f(\pi)| \le \tfrac12$ gives $|\log N - g(\pi)| \le 1/f(\pi)$. Interval arithmetic gives $m_J \le g' \le M_J$ on $J$ and $2^{-40} m_J > 10^{8}$, far above $1/f(\pi)$. So $\log N \in g(J)$, $t_N \in J$, and the mean value theorem gives $|t_N - \pi| \le 1/(f(\pi)\, m_J)$. For $M \ne N$, $|\log M - g(\pi)| \ge 1/(2f(\pi) + 1)$, and $t_M$ is either outside $J$ or at distance at least $1/((2f(\pi)+1) M_J)$. Consecutive roots: $\log(1 + 1/M)/g'(\xi)$ with $M$ between $f(\pi)/2$ and $2f(\pi)$.

Whether $|e^{i t_N} + 1| > 0$ for this nearest root is the target itself (form F3). Only the upper bound is certified. Any argument that tests $e^{ix} = -1$ to a finite precision coarser than about $10^{-6.66 \times 10^{17}}$ cannot tell $\pi$ from $t_N$.

### 2.5 Odd multiples of $\pi$

$e^{ik\pi} = (e^{i\pi})^k = -1$ exactly for odd $k$. The interval value of $|e^{ix} + 1| = 2|\cos(x/2)|$ only confirms this: its enclosure contains 0.

| $x$ | enclosure of $x$ (25 digits) | $\lvert e^{ix}+1\rvert$ enclosure | certified $3 < x < 4$ | certified outside $(3, 4)$ |
|---|---|---|---|---|
| $\pi$ | 3.141592653589793238462643 | $[0,\ 2.4 \times 10^{-77}]$ | yes | no |
| $3\pi$ | 9.424777960769379715387930 | $[0,\ 1.8 \times 10^{-76}]$ | no | yes |
| $5\pi$ | 15.70796326794896619231322 | $[0,\ 1.6 \times 10^{-76}]$ | no | yes |
| $-\pi$ | $-3.141592653589793238462643$ | $[0,\ 2.4 \times 10^{-77}]$ | no | yes |

**What a breaker does with §2.** A first lemma that holds at $x = 2$, at $x = 3$ or at a super-root is a decoy (§5 test A5, §12 field 6). A lemma that uses $e^{ix} = -1$ but not $3 < x < 4$ also holds at $3\pi$ and $5\pi$. Whether ${}^4(3\pi)$ is an integer is not known either, so that is a check of scope, not a refutation.

## 3. Positive controls (test A6)

### 3.1 ${}^3\pi = \pi^{\pi^\pi}$

| Method | Guard bits | Working precision (bits) | Integer part | Fractional part (40 certified digits) | $\log_2$ width | Distance to $\mathbb{Z}$ |
|---|---|---|---|---|---|---|
| mpmath.iv | 128 | 261 | 1340164183006357435 | 0.2974491296401314150993749745734992377879 | $-190.6$ | $\ge 2^{-1.7493}$ |
| mpmath.iv | 512 | 645 | 1340164183006357435 | 0.2974491296401314150993749745734992377879 | $-575.3$ | $\ge 2^{-1.7493}$ |
| MPFR | 128 | 261 | 1340164183006357435 | 0.2974491296401314150993749745734992377879 | $-190.6$ | $\ge 2^{-1.7493}$ |

So ${}^3\pi \notin \mathbb{Z}$, with distance to the nearest integer above 0.2974. At 261 bits the two libraries return bit-identical endpoints (equal SHA-256 of the exact endpoints). The integer part equals `EXPECTED_TET3_FLOOR` in `redteam_filter/prove_tet3_nonint.py`.

### 3.2 ${}^4 e = e^{e^{e^e}}$: size and bit budget

Certified in mpmath.iv at 128 and 256 bits (same results):

| Quantity | Value |
|---|---|
| $\log_2 {}^4 e = {}^3e / \log 2$ | $5\,502\,841.54900396518727551255643\ldots$ |
| $K = \lfloor \log_2 {}^4 e \rfloor$ | $5\,502\,841$ |
| $p^* = \lceil \log_2 {}^4 e \rceil$ | $5\,502\,842$ bits |
| $\log_{10} {}^4 e$ | $1\,656\,520.3676362392040851967438\ldots$ |
| decimal digits of the integer part | $1\,656\,521$ |
| $\log_2 g'(e)$ (extra base bits) | $27.04294162$ |
| $\log_2 ({}^4x)'(e)$ | $5\,502\,868.59194558514752117130706\ldots$ |

$K$ and the digit count equal the values in `compute_frontier/ladder_check.py` (`RungSpec` for `e`).

### 3.3 ${}^4 e$: certified fractional part, two libraries and two precisions

Each run in a fresh interpreter (`rung` command). Times are wall-clock on one core per chain; memory is the peak resident set, with the resident set after imports in brackets.

| Method | Guard bits | Working precision (bits) | Time (s) | Peak memory (MiB) | $\log_2$ width of the enclosure | Certified non-integer |
|---|---|---|---|---|---|---|
| MPFR | 128 | 5,503,062 | 10.03 (chains 5.03 and 4.99) | 103.2 (31.9) | $-192.2$ | yes |
| MPFR | 256 | 5,503,190 | 10.79 (chains 5.22 and 5.57) | 108.8 (31.9) | $-320.2$ | yes |
| mpmath.iv | 128 | 5,503,062 | 55.77 (one interval chain) | 173.1 (31.9) | $-192.2$ | yes |
| mpmath.iv | 256 | 5,503,190 | 55.90 (one interval chain) | 203.7 (31.9) | $-320.2$ | yes |

All four runs certify the same values:

- **Integer part:** $1\,656\,521$ decimal digits, checked exactly ($10^{D-1} \le F < 10^D$). It begins `23315043990071954622` and ends `84667434294745087021`.
- **Fractional part:** $\{{}^4 e\} = 0.2212029997921176538924919342159917956853\ldots$ (40 digits shown; the enclosure widths certify about 57 and 96 digits).
- **Distance to the nearest integer:** at least $2^{-2.1766} \approx 0.2212$. So ${}^4 e \notin \mathbb{Z}$.
- **Two libraries:** at each guard the MPFR and mpmath.iv endpoints are bit-identical. The SHA-256 values of the exact endpoints are equal: guard 128, lower `d4db2f254267...`, upper `b7ecbc9368e3...`; guard 256, lower `d1d53a59bd00...`, upper `11db7becef91...`.
- **Round 3 record:** the 32-digit prefix in `compute_frontier/t5_1_ladder_report.json`, `0.22120299979211765389249193421599`, equals the first 32 certified digits.

The exact in-process comparison (`compare_methods("e", 4, 128)`, both chains in one interpreter: MPFR 10.30 s, mpmath.iv 58.43 s) confirms it directly: `iv_contains_mpfr = True` and both pairs of endpoints are identical, with enclosure width $2^{-192.24}$ for each library.

**Answer to the brief's question.** Yes: the `.venv` libraries compute the fractional part of ${}^4 e$ directly and certify it. One MPFR directed chain at about 5.5 million bits takes 5.0 to 5.6 s, so a certified enclosure costs 10.0 to 10.8 core-seconds. The test suite runs the two chains in two processes. mpmath.iv needs about 56 s for one interval chain, so it runs only in the benchmark. The Round 3 ladder (T5.1) checked agreement between two round-to-nearest runs. This note adds an enclosure with a proof of correctness (directed rounding), a second library, and an exact comparison of the two.

## 4. Lens L1: which bits matter, scaling, and the cost for $\pi$

### 4.1 Which bits of the base the answer depends on (measured at $b = e$)

To first order, ${}^4(b + 2^{-j}) - {}^4 b \approx 2^{\log_2 f'(b) - j}$. With $j_0 = \operatorname{round}(\log_2 f'(e)) = 5\,502\,869$, the base was perturbed at bits $j_0 - 16$, $j_0$ and $j_0 + 16$, and the change of ${}^4 b$ was enclosed with directed rounding (5,503,062 working bits):

| Bit $j$ of the base changed | $j - \log_2 f'(e)$ | Predicted $\log_2$ of the change | Certified $\log_2$ of the change, lower; upper (rounded to 10 decimals) | Change of ${}^4 b$ (approximate) | Core-seconds |
|---|---|---|---|---|---|
| 5,502,853 | -15.59 | 15.5919455849 | 15.5919455851; 15.5919455851 | 49,390 | 14.6 |
| 5,502,869 | +0.41 | -0.4080544151 | -0.4080544149; -0.4080544149 | 0.7536 | 13.0 |
| 5,502,885 | +16.41 | -16.4080544151 | -16.4080544149; -16.4080544149 | $1.1500 \times 10^{-5}$ | 13.0 |

The prediction uses $\log_2 f'(e)$ rounded to a double; the certified values differ from it by about $3 \times 10^{-10}$, the size of that rounding. The two endpoints of each certified change agree to the digits shown.

So bits of $e$ past position $\log_2 f'(e) + g = 5\,502\,868.6 + g$ move ${}^4 e$ by less than about $2^{-g}$. Such a move can still flip the $g$-th fractional bit through a carry, so the precise statement is about the size of the change, not about individual output bits. To decide non-integrality one needs the base to about $\log_2 f'(b) + \log_2(1/\operatorname{dist}({}^4 b, \mathbb{Z}))$ bits. For $e$ the distance is known ($\ge 0.22$, §3.3); for $\pi$ it is not, and the bound reads $p^* + 67.08 + \log_2(1/\operatorname{dist}({}^4\pi, \mathbb{Z}))$ bits of $\pi$ with $p^* + 67.08 \approx 2.213 \times 10^{18}$ (§2.4). Changing bit $j$ of $\pi$ moves ${}^4\pi$ by about $2^{2\,213\,275\,961\,092\,431\,690 - j}$. This answers the first test of lens L1 for the brute-force method. It says nothing about shorter proofs (form F8).

### 4.2 Scaling ladder

Each rung ran in a fresh interpreter with method MPFR at guard 128. Time is the sum of the two single-threaded chains (core-seconds). Memory is the peak resident set minus the resident set after imports (about 32 MiB), also given as a multiple of one operand ($p/8$ bytes). The column $t/(M(p)\log_2 p)$ is the constant of the cost model of §4.3 at each rung.

| Base $b$ | $K = \lfloor \log_2 {}^4 b \rfloor$ | Decimal digits | Working precision $p$ (bits) | Core-seconds (two chains) | Memory above baseline (MiB) | In operands of $p/8$ bytes | $t / (M(p)\log_2 p)$, units of $10^{-10}$ s | Certified fraction, first 20 digits |
|---|---|---|---|---|---|---|---|---|
| 3/2 | 1 | 1 | 197 | 6.48e-05 | — | — | — | 0.34900531861193397043 |
| 21/10 | 36 | 11 | 238 | 6.45e-05 | — | — | — | 0.81574377140029236108 |
| 23/10 | 343 | 104 | 549 | 8.7e-05 | — | — | — | 0.85171959872416620601 |
| 5/2 | 11,316 | 3,407 | 11,527 | 0.00335 | — | — | — | 0.26501519114847444270 |
| 13/5 | 130,682 | 39,340 | 130,897 | 0.106 | 2.7 | 173 | 6.84 | 0.00352574061550256432 |
| 53/20 | 559,839 | 168,529 | 560,057 | 0.844 | 7.1 | 106 | 9.71 | 0.95968057054826019944 |
| 27/10 | 2,876,882 | 866,028 | 2,877,102 | 6.0 | 51.9 | 151 | 10.27 | 0.57142477869249616205 |
| e | 5,502,841 | 1,656,521 | 5,503,062 | 10.6 | 66.7 | 102 | 8.54 | 0.22120299979211765389 |
| 11/4 | 18,166,961 | 5,468,801 | 18,167,184 | 72.8 | 352.8 | 163 | 15.00 | 0.81534111687142491533 |
| 14/5 | 144,895,698 | 43,617,952 | 144,895,924 | 994.3 | 2,272.0 | 132 | 19.61 | 0.50574803526093107419 |

Every rung certifies ${}^4 b \notin \mathbb{Z}$, and every decimal digit count was checked exactly. The fractions for 5/2, 27/10, $e$ and 14/5 agree with all 32 digits recorded by T5.1. The two chains of 14/5 took 555.7 s and 438.6 s; this run gives no reason for the difference. The rung 13/5 lies close to an integer (fraction $0.0035\ldots$) and is still certified with a wide margin. Memory and model columns are left blank below $10^5$ bits, where fixed overhead dominates. The $e$ rung needs no logarithm ($\log e = 1$), which is why its model constant is lower than its neighbours'.

### 4.3 Cost model and extrapolation to ${}^4\pi$

- **Working precision for $\pi$** (same chain, guard 128): $p_\pi = K_\pi + 1 + 128 + 64 + 69 = 2\,213\,275\,961\,092\,431\,884$ bits. One operand is $p_\pi/8 \approx 2.767 \times 10^{17}$ bytes (277 PB). The ratio $p_\pi / p_e$ is $4.022 \times 10^{11}$.
- **Multiplication.** $M(p) = c_M\, p \log_2 p \log_2\log_2 p$: Schönhage–Strassen, the regime GMP uses for operands of this size. The bound $O(p \log p)$ of Harvey and van der Hoeven (*Annals of Mathematics* 2021; cited from memory, not fetched in this session) changes the estimate by less than the factor $\log_2\log_2 p \approx 6$.
- **exp and log.** $E(p) = M(p) \log_2 p$ for AGM and Newton methods (R. P. Brent, *J. ACM* 1976; cited from memory), or $M(p) \log_2^2 p$ for binary splitting. The chain needs three full-precision exponentials, plus one logarithm for a rational or transcendental base other than $e$; every step runs at about $p$ bits (§1).
- **Fits** over the rungs with $p \ge 10^5$ (rational bases, and all rungs):

| Fit | Rungs used ($p \ge 10^5$) | Power-law exponent $\alpha$ | Power law: core-years | $c\,M(p)\log_2 p$: core-years (low estimate) | $c\,M(p)\log_2^2 p$: core-years |
|---|---|---|---|---|---|
| Rational bases (primary: the chain for $\pi$ also needs a logarithm) | 13/5, 53/20, 27/10, 11/4, 14/5 | 1.299 | $5.59 \times 10^{8}$ | $1.78 \times 10^{6}$ | $5.04 \times 10^{6}$ |
| All rungs | 13/5, 53/20, 27/10, e, 11/4, 14/5 | 1.296 | $4.76 \times 10^{8}$ | $1.69 \times 10^{6}$ | $4.76 \times 10^{6}$ |

  The constant of the $M(p)\log_2 p$ model rises with $p$ on the rational rungs (6.8, 9.7, 10.3, 15.0, 19.6 in units of $10^{-10}$ s), so that model with a fitted constant is a low estimate. The power law fits the measured range, but its exponent includes the move from cache to main memory, and carrying it across eleven orders of magnitude is not reliable either. Read together: between about $10^6$ and $10^9$ core-years for this method on this hardware, before any cost of storage and I/O.

- **Memory.** At rung 14/5, the last of the ladder, the peak resident set was 132 operands above the baseline. With the same libraries in RAM that would mean about $36$ EB for $\pi$. The Round 3 cost model assumed 8 to 12 live operands (2.2 to 3.3 EB). The measured figure is far above that. The extra memory is consistent with the partial products that a binary-splitting exponential keeps alive; it was not profiled here.
- **What the estimate leaves out.** Storage and I/O (the 314-trillion-digit computation of $\pi$ cited in the Round 3 cost model ran out of core, on about 2.4 PB of storage), parallel speed-up, and the 64-bit limits on transform lengths noted in that model (§2.2). The estimate is for this method. It is not a lower bound for every method; form F8 asks exactly whether a shorter proof exists.
- **For comparison.** ${}^4\pi$ has $6.66 \times 10^{17}$ digits before the point, about 2122 times the 314-trillion-digit record for $\pi$.

## 5. Form F7: labelled rooted trees of bounded height (lenses L5, L11)

### 5.1 The identity

$T_0(s) = s$ and $T_k(s) = s \exp(T_{k-1}(s))$. With $x = e^s$ and $\log x = s$, ${}^k x = x^{{}^{k-1}x} = \exp(s \cdot {}^{k-1}x)$, so $T_k(s) = s \cdot {}^k(e^s)$ for all $k$ and ${}^4 x = T_4(s)/s$. Writing $T_k(s) = \sum_{m \ge 1} t_{k,m} s^m/m!$, the integer $t_{k,m}$ counts labelled rooted trees on $m$ nodes of height at most $k$. Checks, all for $k = 1, \ldots, 4$:

1. **Integer recurrence over forests** (no generating function): $t_{k+1,m} = m\,F_k(m-1)$ (choose the root) with $F_k(n) = \sum_j \binom{n-1}{j-1} t_{k,j} F_k(n-j)$ (the tree that holds the smallest label has $j$ nodes).
2. **Exact rational series** of $s \cdot {}^k(e^s)$ from the tower definition, $X_0 = 1$, $X_k = \exp(s X_{k-1})$. Every $m!\,[s^m]$ is an integer and equals method 1 for $m \le 30$.
3. **Brute force** for $m \le 7$: all $m^{m-2}$ labelled trees (Prüfer sequences) with every choice of root, sorted by exact height. The cumulative counts equal method 1, and the totals equal Cayley's $m^{m-1}$. Exact-height census:

| $m$ | height 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|---|
| 1 | 1 | | | | | | |
| 2 | | 2 | | | | | |
| 3 | | 3 | 6 | | | | |
| 4 | | 4 | 36 | 24 | | | |
| 5 | | 5 | 200 | 300 | 120 | | |
| 6 | | 6 | 1170 | 3360 | 2520 | 720 | |
| 7 | | 7 | 7392 | 38850 | 43680 | 22680 | 5040 |

4. **Numerical check against the tower function.** The Cauchy integral on $|s| = 1/4$ (128-point trapezoidal rule, 80 digits), with ${}^k x$ evaluated as nested complex powers at $x = e^s$, reproduces $t_{k,m}$ for $m \le 30$. The relative error is at most $3.9 \times 10^{-35}$ for $k = 1$ and below $10^{-40}$ for $k = 2, 3, 4$.

Anchors that the tests check: $t_{1,m} = m$ (a root and $m - 1$ leaves); $t_{k,m} = m^{m-1}$ for $m \le k + 1$; $t_{k,k+2} = (k+2)^{k+1} - (k+2)!$ (only the $(k+2)!$ rooted paths are too high); $t_{k,m}$ is increasing in $k$.

### 5.2 Coefficients

| $m$ | $t_{1,m}$ | $t_{2,m}$ | $t_{3,m}$ | $t_{4,m}$ | $m^{m-1}$ |
|---|---|---|---|---|---|
| 1 | 1 | 1 | 1 | 1 | 1 |
| 2 | 2 | 2 | 2 | 2 | 2 |
| 3 | 3 | 9 | 9 | 9 | 9 |
| 4 | 4 | 40 | 64 | 64 | 64 |
| 5 | 5 | 205 | 505 | 625 | 625 |
| 6 | 6 | 1,176 | 4,536 | 7,056 | 7,776 |
| 7 | 7 | 7,399 | 46,249 | 89,929 | 117,649 |
| 8 | 8 | 50,576 | 526,352 | 1,284,032 | 2,097,152 |
| 9 | 9 | 372,537 | 6,604,497 | 20,351,601 | 43,046,721 |
| 10 | 10 | 2,936,080 | 90,466,480 | 354,648,160 | 1,000,000,000 |
| 11 | 11 | 24,617,131 | 1,341,571,561 | 6,736,612,201 | 25,937,424,601 |
| 12 | 12 | 218,521,128 | 21,392,282,088 | 138,472,331,328 | 743,008,370,688 |
| 20 | 20 | 44,176,839,081,266,360 | 711,157,579,030,313,374,520 | 41,820,796,906,597,753,742,720 | $5.24 \times 10^{24}$ |
| 30 | 30 | 22,063,579,332,332,937,096,118,234,440 | 418,454,922,869,312,526,530,258,240,916,266,040 | 516,389,430,782,337,300,074,126,871,855,253,403,280 | $6.86 \times 10^{42}$ |

The columns for $k = 2, 3, 4$ are OEIS A052512, A052513 and A052514 ("number of rooted labeled trees of height at most 2", and the same for 3 and 4). Checked online on 2026-11-30: all listed terms match, 24, 22 and 19 terms respectively. The forest numbers $t_{2,m}/m$ are A000248, the coefficients of $\exp(x e^x)$. `tree_counts(k, m_max)` returns the full sequences.

### 5.3 Divisibility (data for L5, not claims)

- $t_{k,m} \equiv 0 \pmod m$ for every $k$ and $m$: this is the root choice, $t_{k,m} = m\,F_{k-1}(m-1)$, so the residue mod $m$ carries no information. The forest numbers $F = t/m$ carry the arithmetic; `tree_count_diagnostics` lists $F \bmod p$ and $v_p(t_{k,m})$ for $p \in \{2, 3, 5, 7\}$.
- Observed for $k = 2, 3, 4$ and $m \le 30$: $t_{k,m}$ is even exactly when $m$ is even, and $3 \mid t_{k,m}$ exactly when $3 \mid m$.
- The same fails for 5 and 7. $5 \mid t_{2,m}$ also at $m = 4, 19, 24$. $7 \mid t_{k,m}$ also at $m = 6, 10, 11, 12, 20$ ($k = 2$), at $m = 6$ ($k = 3$), and at $m = 6, 26$ ($k = 4$). For $k = 3, 4$, $5 \mid t_{k,m}$ exactly when $5 \mid m$ in this range.
- Maxima of the valuations over $m \le 30$ and $k \le 4$: $v_2 = 7$ at $t_{4,16}$ and $t_{4,20}$; $v_3 = 5$ at $t_{3,m}$ for $m = 9, 21, 27, 30$; $v_5 = 4$ at $t_{4,5} = 5^4$.

### 5.4 Growth

Coefficient growth, $\log(t_{k,m}/m!)$ (natural log):

| $k$ | $m = 10$ | $m = 20$ | $m = 30$ | divided by $m \log m$ at $m = 30$ | share of all rooted trees at $m = 30$ |
|---|---|---|---|---|---|
| 1 | $-12.8018$ | $-39.3399$ | $-71.2570$ | $-0.6984$ | $4.4 \times 10^{-42}$ |
| 2 | $-0.2118$ | $-4.0086$ | $-9.3945$ | $-0.0921$ | $3.2 \times 10^{-15}$ |
| 3 | $3.2161$ | $5.6778$ | $7.3636$ | $0.0722$ | $6.1 \times 10^{-8}$ |
| 4 | $4.5822$ | $9.7521$ | $14.4817$ | $0.1419$ | $7.5 \times 10^{-5}$ |

For an entire function of finite order $\rho$, $\log|a_m| \le -(1/\rho - \varepsilon)\, m \log m$ for large $m$. For $k = 1$ the ratio moves toward $-1$ (order 1). For $k = 3, 4$ the coefficients $t_{k,m}/m!$ are still increasing at $m = 30$. Coefficients up to $m = 30$ cannot settle an asymptotic statement, so the growth was also measured directly. The coefficients are nonnegative, so $M(r) = \max_{|s|=r}|T_k(s)| = T_k(r)$, and the order is $\limsup_r \log\log M(r)/\log r$:

| $k$ | $\log\log M(r)/\log r$ at $r = 2$ | $r = 4$ | $r = 8$ | $r = 16$ |
|---|---|---|---|---|
| 1 | 1.4292931 | 1.2146465 | 1.1111146 | 1.0576389 |
| 2 | 3.9515187 | 3.8899545 | 4.8472287 | 6.7707802 |
| 3 | 22.320309 | 158.53696 | 11469.302 | 51279791 |
| 4 | 7555395 | $2.03 \times 10^{95}$ | $3.12 \times 10^{10357}$ | $9.90 \times 10^{61747020}$ |

For $k \ge 2$, $\log\log T_k(r) \ge r$, so the order is infinite. That is the growth fact behind test A3. The table shows it at small radii. The values at $r = 2$ were checked against direct evaluation of the tower for $k = 2, 3$.

## 6. Checks run, and their results

- `pytest prm_search/test_round7_controls.py -v`, run from `pitower/` with the main checkout's interpreter after the last edit of both code files: 38 passed in 6.62 s. The direct ${}^4 e$ test takes about 5.4 s of that.
- The full Gate 1 line of `pitower/Makefile` (`pytest witness_search/ redteam_filter/ curriculum_memory/ contracts/ diophantine_lab/ irrationality_lab/ compute_frontier/ prm_search/ scripts/ -v`), run once locally after the last edit of both code files: 557 passed in 121.98 s, exit status 0. This includes the new tests in the same session as all other suites.
- Benchmark: `python -m prm_search.round7_controls bench --include-long`, recorded above.
- Not run: Gates 2 to 6 (this work touches no Lean file, contract or freeze), and CI (nothing was pushed). No commit here is called verified in the sense of `CLAUDE.md` §6.8.

## 7. Limits

- The certificates rest on MPFR's documented correct rounding and on mpmath's interval arithmetic. They are certified computations, not kernel-checked proofs. The two libraries agree bit for bit wherever both ran.
- The cost extrapolation in §4.3 is a fitted model with stated assumptions, tagged `numerical`. It is not evidence about any method other than this one.
- At the super-root nearest to $\pi$ only an upper bound for $|e^{it_N}+1|$ is certified. A positive lower bound would be the target.
- The tree data stop at $m = 30$. The divisibility patterns in §5.3 are observations, not theorems.

## 8. Ledger rows (O5)

| Row | Novelty | Evidence | External / human gate | Literature check | Bearing |
|---|---|---|---|---|---|
| A5 controls: bases 2 and 3, super-roots $t_N$, odd multiples of $\pi$ | `routine` | certified computation | no | in-repo prior-art check only, 2026-11-30 | `tool` (A5 in every breaking pass, §13) |
| Sensitivity of ${}^4x$ at $\pi$; nearest super-root bound | `routine` | certified computation | no | in-repo prior-art check only, 2026-11-30 (prior: `compute_frontier/BRUTE_FORCE_COST_MODEL.md`, Round 3) | `tool` (A2, A5; lens L1) |
| ${}^3\pi$ and ${}^4 e$ certified enclosures, two libraries | `numerical` | certified computation | no | in-repo prior-art check only, 2026-11-30 (prior: T5.1 ladder, round-to-nearest agreement; `redteam_filter/prove_tet3_nonint.py`) | `tool` (A6; lens L1 benchmark) |
| Bit dependence and scaling ladder (measured) | `numerical` | certified computation | no | in-repo prior-art check only, 2026-11-30 | `tool` (lens L1) |
| Cost extrapolation to ${}^4\pi$ (model fit) | `numerical` | LLM-audited (unrefereed) | no | in-repo prior-art check only, 2026-11-30; the two cited bounds from memory | `tool` (lens L1) |
| Tree coefficients $t_{k,m}$ (exact integers, with a numerical cross-check), divisibility and growth data | `routine` | certified computation | no | OEIS A052512 to A052514 and A000248, checked 2026-11-30 | `tool` (lenses L5, L11) |
