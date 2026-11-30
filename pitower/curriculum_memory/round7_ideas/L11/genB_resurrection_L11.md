# Round 7, Phase C (Generation B), Lens L11: audit of Generation A kill and resurrection hunt

- **Lens:** L11, inside the transcendence toolbox with a named new ingredient (`pitower/purposes_round7.md` Section 7; `ROUND7_CRUX_BRIEF.md` Section 5).
- **Session:** Generation B (family rotation and resurrection), Gemini 4 Neon (`xhigh`), auditing Claude Fable 5.2's Generation A kill [`fable_kill_L11.md`](fable_kill_L11.md) and [`fable_L11_counts.py`](fable_L11_counts.py).
- **Date:** `2026-11-30`.
- **Outcome:** `CONFIRMED_KILL`. No idea card survives admissibility tests A1 to A6.
- **Audit verdict on `fable_kill_L11.md`:** Kill conclusion confirmed, with Reason 2 (Section 0 item 2 and Section 4 "exact dilemma") refuted by an explicit entire function family, and specific technical gaps or sharpenings recorded for Proposition 4.1, Lemma 6.1, Section 3.3, and Proposition 5.1.
- **Bearing:** `crux` (audit of a dead attempt and resurrection search). Distance is unchanged.
- **Evidence class:** `certified computation` (exact integer, rational, two-prime modular linear algebra, and `mpmath.iv` outward-rounded interval arithmetic) for all checks in [`genB_L11_audit.py`](genB_L11_audit.py); `LLM-audited (unrefereed)` for asymptotic counts and hand proofs.
- **Files created in this directory:** `genB_resurrection_L11.md` (this report), [`genB_L11_audit.py`](genB_L11_audit.py) (reproducible verification script, runtime about 5.7 s).

---

## 0. Executive summary

1. **Reproduction of `fable_L11_counts.py`.** All fast subcommands (`entries`, `gain`, `charts`, `halfplane`, `lattice`, eight `rank` calls, and six `lll` calls) were executed directly and match every printed figure in `fable_kill_L11.md`. Two slow commands (`lll 7,7 32` and the full loop `rank none 2 0 246`) were not run verbatim; instead, `none D=2` was checked directly at $M = 242, 243$ modulo two distinct primes (`p1` and `p2`), confirming $\mu_5(2) = 242$. All `D = 1` rank claims were independently verified modulo the second prime `p2`, and `gain` values were checked in `mpmath.iv` interval arithmetic.
2. **Audit of the two unread proofs.**
   - **Proposition 4.1 (invisible sixth function):** The proof is valid once the hypothesis $\operatorname{ord}_0(\varphi) = 1$ (stated in Fable's preceding paragraph but omitted from the statement of Proposition 4.1) is restored. Without $\operatorname{ord}_0(\varphi) = 1$, the bound fails literally: for $\varphi(s) = f_4(s) - 1 - s$ ($\operatorname{ord}_0(\varphi) = 2$) at $D = 1, D_X = 0$, exact two-prime rank gives maximal vanishing order $M = 33$, exceeding Fable's stated bound $32$ and matching the corrected general bound $\mu_5(D) + v((D+1)(D_X+1) - 1)$. By induction, the same proof extends to $k$ functions with independent formal constants.
   - **Refutation of Section 0 Reason 2 and Section 4 "exact dilemma":** Although Proposition 4.1 is valid, the wider claim that no sixth entire function can carry $e^{i\pi} = -1$ with number-field jets at $s = 0$, $K_\pi$-jets at $s = \log\pi$, no formal transcendental constant, and a genuine gain in vanishing order is **false**. Under $\mathrm{H} : {}^4\pi = N \in \mathbb{Z}$, the explicit family
     $$h_r(s) := \exp\Big(i\, e^s \big(f_4(s) - 1\big)^r\Big) \qquad (r = 1, 2, \dots, k)$$
     consists of algebraically independent entire functions with exact $\mathbb{Z}[i]$-jets at $s = 0$ (no $e^i$ and no formal constant $X$), values $(-1)^{(N-1)^r} \in \{-1, +1\}$ and $K_\pi$-jets at $s = \log\pi$ under $\mathrm{H}$, strict separation from generic super-roots (certified via `mpmath.iv` at $t_2, t_3, t_{10}$), and full vanishing order $M = 63 = L - 1$ at $D = 1$ for $h_1$ (doubling $\mu_5(1) = 31$, verified modulo two primes). Taking $k \ge 5$ also bypasses Fable's Section 2 ceiling ($4$) and Section 3.2 function-count threshold ($n \ge 10$).
   - **Why the kill survives despite the refutation of Reason 2:** The family $h_r$ remains base-blind (at base $2$, $h_r(\log 2) = (e^i)^{2 \cdot 65535^r} \in \mathbb{Q}(i, \log 2, e^i)$ has transcendence degree at most $2$ for every $k$), and its analytic obstruction is enforced by the **Jensen non-vanishing factorial wall** (Section 3.5) coupled to the **parameter-slack versus Siegel-height pincer**: keeping $\log H$ small requires slack $L - M \gg M \log M$, which leaves more than $M$ zero-order slack at $s_1$, while $|c_{M'}| \ge 1/M'!$ allows up to $M'\log M' / \log(R/s_1)$ zeros at $s_1$ and ruins any two-sided Philippon lower bound.
   - **Lemma 6.1 (Dieudonné–Dwork no-integral-chart proof):** Every line of Fable's proof is valid. In addition, restricting to an odd prime $p$ is unnecessary: $\log(1 + 2g(q)) \in 2q\mathbb{Z}_2[[q]]$ holds formally because $v_2(2^j / j) = j - v_2(j) \ge 1$ for all $j \ge 1$, and $[q^{2m}]\log u \equiv -s_m^2/2 \pmod{\mathbb{Z}_2}$ gives the same contradiction at $p = 2$. Thus Lemma 6.1 holds for every prime $p \ge 2$ with $v_p(s_m) \le 0$ (and for unramified primes of any number field). A scope distinction is noted: Lemma 6.1 rules out $\mathbb{Z}[[q]]$ integrality rather than $G$-function denominators by itself, but whenever $u \in 1 + q\mathbb{Z}_p[[q]]$ with $v_p(s_m) = 0$, writing $v = (1+w)^{1+w}$ ($w = u - 1$) gives exact $p$-adic convergence radius $p^{-p/(m(p^2 - 1))}$, explaining both the observed first bad index $p + 1$ and factorial denominator growth $\log\operatorname{lcm} \sim \frac{1}{m} n \log n$.
3. **Audit of Section 3.3 and Proposition 5.1.** The central index $\nu_4(\log\pi) \approx 5.595 \times 10^{20}$ and the ratio $0.0896\%$ at $R/\log\pi = 1.096$ are numerically verified (`0.0875%` with $M \ge \log f_4(R)/\log(R/s_1)$ and `0.0838%` at exact stationarity $M = \nu_4(R)$). However, Section 0 item 3 overstates the role of $0.09\%$ by conflating Siegel entry size $b \sim M\log M$ with total height $\log H \sim M^2 \log M / (L - M)$: with free margin $L \gg M \log M$, positive Schwarz smallness $S > 0$ does occur at large $D$ (explicitly witnessed at $D = 10^{16}, M = 10^{62}, L = 10^{80}$). The $0.09\%$ ratio instead governs Jensen non-vanishing and zero-margin ($L = M + 1$) constructions. Proposition 5.1 is valid once non-vanishing in part (d) is explicitly required to follow from parts (a) to (c) without base-specific input.
4. **Resurrection hunt (base-dependent constructions).** Six base-dependent mechanisms outside Proposition 5.1 were tested: (R1) two-point simultaneous vanishing at $s = 0$ and $s = \log\pi$ plus the symmetric reflection ring $f_k(\log\pi - s)$; (R2) the logarithmic transseries at $z = 0^+$ where all six functions simultaneously have exact $\mathbb{Q}(i)[L][[z]]$ expansions with no $e^i$; (R3) $\pi$-dependent Hermite–Niven integral kernels and Cauchy residue bridges between $z = 1$ and $z = \pi$; (R4) $\pi$-dependent shift/differential operators ($\Delta_\pi$, $\partial_z^2 + 1$) and modular coupling ($q = e^{-2 e^s}$); (R5) the $\pi$-dependent line $\ell = (\log\pi/\pi)z$ in the mixed chart $(z, \ell)$; and (R6) the meromorphic pole-cancellation quotient $(f_4(s) - N)/(e^{i e^s} + 1)$. None survives A1 to A6 and quantitative counts. Section 6 states the exact minimal missing ingredient that would reopen L11.

---

## 1. Execution audit of `fable_L11_counts.py`

All commands were executed with `/Users/ali/workspace/iampat/proofs/pitower/.venv/bin/python` on the unmodified [`fable_L11_counts.py`](fable_L11_counts.py).

| Command | Executed | Wall time | Result vs `fable_kill_L11.md` |
|---|---|---:|---|
| `entries` | yes | 0.07 s | Exact match: `log a / log n!` and `r_n` at $n = 20, 40, 80, 160$; $a_{3,n}, a_{4,n} > n!$ for all $2 \le n \le 160$. |
| `gain` | yes | 0.15 s | Exact match: $\nu_4(\log\pi) = 5.59459 \times 10^{20}$; max `gain / log M_min` $= 0.0008956$ at $R/s_1 = 1.096$ (`0.001377`, `0.003263`, `0.03373` for bases $3, e, 2$). |
| `charts` | yes | 0.08 s | Exact match: `log lcm / (n log n)` $= 0.562, 0.608, 0.665$ for $z^z$; first bad indices `[4, 6, 8, 12, 14]` for $p = 3, 5, 7, 11, 13$ in all three charts. |
| `halfplane` | yes | 0.14 s | Exact match: `0.0, 0.055368, 4.12017, 2627.28, +inf` at $0^\circ, 30^\circ, 60^\circ, 75^\circ, 85^\circ$. |
| `lattice` | yes | 0.04 s | Exact match for `f_1, f_2, f_3` relative errors ($< 10^{-254}$) and `log10 log10 M_min(2 pi) = 1461.66`. Note: at $(j, k) = (2, -3)$, $f_3 = 2^{512} \approx 1.34 \times 10^{154}$, so `|exp(2 pi i f_3) - 1| = 5.6e-100` at `dps = 260` (consistent with Fable's phrasing "more than 250 digits for $f_1, f_2, f_3$"). |
| `rank none 1 0 40`, `G 1 0 70`, `kernel 1 {0,1,2} 42`, `twist 1 {0,1,3} 42` | yes (all 8) | 0.08 s to 12.84 s | Exact match on every row of Section 4.2 table: max $M = 31, 63, 32, 33, 33, 32, 33, 34$. |
| `lll 5,5 18`, `5,5 30`, `2,2,2 13`, `2,2,2 22`, `1,1,1,1 8`, `1,1,1,1,1 16` | yes (all 6) | 0.17 s to 15.23 s | Exact match on every row of Section 3.4 table and Section 7 (`1,1,1,1 8` gives $\log|F(\log\pi)| = 44.54$). |
| `rank none 2 0 246` | skipped full loop; checked directly at $M = 242, 243$ in `genB_L11_audit.py` | < 1 s | Confirmed $\operatorname{rank}(242) = 242$, $\operatorname{rank}(243) = 243$ modulo both `p1` and `p2`, so $\mu_5(2) = 242$. |
| `lll 7,7 32` | not run (Fable reported ~3 min) | — | Not re-run; smaller order-one controls (`5,5 18` and `5,5 30`) already confirm the LLL control pipeline. |

**Second-prime verification (`genB_L11_audit.py` Section 1).** Fable noted that `rank` used a single prime $p_1 = 2305843009213693973 \equiv 1 \pmod 4$. We confirmed that $p_1$ is prime and re-verified `none` ($D = 1, 2$), `G` ($D = 1$), `kernel` ($D = 1, D_X \in \{0, 1\}$), and `twist` ($D = 1, D_X \in \{0, 1\}$) modulo a second prime $p_2 = 2305843009214693989 \equiv 1 \pmod 4$. Every rank matches identically.

---

## 2. Line-by-line audit of Fable's two unread proofs and Section 4

### 2.1 Audit of Proposition 4.1 (the invisible sixth function)

Fable's statement (`fable_kill_L11.md`, lines 152–156):

> Let $R_D$ be the polynomials of degree at most $D$ in each of $s, f_1, \dots, f_4$, and let $\mu_5(D)$ be the largest order of vanishing at $0$ of a non-zero element of $R_D$. Let $P = \sum_{d \le D}\sum_{e \le D_X} p_{d,e}\,X^e h^d$ with $p_{d,e} \in R_D$, $h = \exp(X\varphi)$, not all $p_{d,e}$ zero. If $P = O(s^M)$ identically in $X$, then $M \le \mu_5(D) + (D+1)(D_X+1) - 1$.

**Line-by-line verification:**

1. **Expansion in powers of $X$:** Writing $h^d = \sum_{k \ge 0} \frac{d^k \varphi^k}{k!} X^k$ (with $0^0 = 1$ and $0^k = 0$ for $k \ge 1$), the coefficient of $X^m$ in $P$ is
   $$\Phi_m = \sum_{e = 0}^{\min(m, D_X)} \sum_{d = 0}^D p_{d,e}\, \frac{d^{m-e} \varphi^{m-e}}{(m-e)!}.$$
   The hypothesis $P = O(s^M)$ identically in $X$ means $\Phi_m = O(s^M)$ for every $m \ge 0$. **Valid.**
2. **Factoring for $m > D_X$:** When $m > D_X$, we have $m - e \ge m - D_X \ge 1$, so $d = 0$ drops out and
   $$\Phi_m = \varphi^{m - D_X} V_m, \qquad V_m := \sum_{d=1}^D \sum_{e=0}^{D_X} \frac{d^{m-e}}{(m-e)!}\, U_{d,e}, \qquad U_{d,e} := \varphi^{D_X - e} p_{d,e}.$$
   Since $m > D_X \ge e$, $[X^m](X^e e^{dX}) = \frac{d^{m-e}}{(m-e)!}$ holds without edge-case exceptions. **Valid.**
3. **Invertibility of the $r \times r$ matrix:** Set $r = D(D_X + 1)$. The $r$ functions $X^e e^{dX}$ ($1 \le d \le D$, $0 \le e \le D_X$) are linearly independent over $\mathbb{Q}$ and span the solution space of $L(\partial) y = 0$, where $L(T) = \prod_{d=1}^D (T - d)^{D_X + 1} = \sum_{j=0}^r c_j T^j$. Its leading coefficient is $c_r = 1 \ne 0$ and its constant term is $c_0 = L(0) = (-1)^r (D!)^{D_X + 1} \ne 0$. Hence the numbers $a_m = m!\,[X^m]y$ satisfy $\sum_{j=0}^r c_j a_{m+j} = 0$ for all $m \ge 0$, which runs uniquely both forward and backward. Any solution vanishing at the $r$ consecutive indices $m = D_X + 1, \dots, D_X + r$ therefore has $a_m = 0$ for all $m \ge 0$, so $y \equiv 0$. Dividing row $m$ by $m!$ preserves invertibility over $\mathbb{Q}$. Thus every $U_{d,e}$ is a $\mathbb{Q}$-linear combination of $V_{D_X+1}, \dots, V_{D_X+r}$. **Valid** (including $D = 0$, where $r = 0$ and the bound $M \le \mu_5(0) + D_X$ holds trivially).
4. **Order deduction and missing hypothesis in the statement:** Fable's proof writes *"Since $\varphi$ has order exactly $1$, $V_m = O(s^{M - (m - D_X)})$, so $U_{d,e} = O(s^{M - r})$ and $p_{d,e} = O(s^{M - r - D_X})$ for all $d \ge 1$."*
   - **Check of $M \le r + D_X$:** If $M \le r + D_X$, the conclusion $M \le \mu_5(D) + r + D_X$ holds trivially because $\mu_5(D) \ge 0$. If $M > r + D_X$, all exponents $M - (m - D_X) \ge M - r > D_X \ge 0$ are positive, so every $V_m$ and $U_{d,e}$ is holomorphic at $0$ and $\operatorname{ord}_0(p_{d,e}) = \operatorname{ord}_0(U_{d,e}) - (D_X - e) \ge M - r - D_X$. Since $r + D_X = (D+1)(D_X+1) - 1$, if any $p_{d,e} \ne 0$ ($d \ge 1$), then $M \le \mu_5(D) + (D+1)(D_X+1) - 1$; otherwise $P = \sum_e p_{0,e} X^e$ and $M \le \mu_5(D)$. **Valid under $\operatorname{ord}_0(\varphi) = 1$.**
   - **Defect in the statement:** The hypothesis $\varphi(0) = 0, \varphi'(0) \ne 0$ appears only in the paragraph before Proposition 4.1 (line 150), not in the statement itself. For a general nonzero $\varphi$ with $v := \operatorname{ord}_0(\varphi) \ge 1$, the proof gives the corrected bound
     $$M \le \mu_5(D) + v\big((D+1)(D_X+1) - 1\big).$$
     Without $v = 1$, Fable's stated bound is **literally violated**: take $\varphi(s) = f_4(s) - 1 - s \in R_1$, which has $v = 2$, and $P(s) = p(s)(h(s) - 1)^D$ with $p \in R_D$ of order $\mu_5(D)$; then $D_X = 0$ and $\operatorname{ord}_0(P) = \mu_5(D) + 2D > \mu_5(D) + D$. In `genB_L11_audit.py` Section 1, exact rank computation at $D = 1, D_X = 0$ confirms $M_{\max} = 33 > 32$ modulo both `p1` and `p2`, matching the corrected $v = 2$ bound $31 + 2(1) = 33$.
   - **Why higher $v$ does not rescue the method:** Even if one picks $\varphi \in R_D$ with $v = \mu_5(D)$ and $X = i\pi/\varphi(s_1)$ (making $h(0) = 1, h(s_1) = -1$ and raising the vanishing order to $(D+1)\mu_5(D)$), Borel–Carathéodory and Schwarz's lemma applied to $\varphi$ force $\max_{|s|=2R}\operatorname{Re}(X\varphi(s)) \ge \frac{1}{2}|X|\max_{|s|=R}|\varphi(s)| \ge \frac{\pi}{2}(R/s_1)^v$. Setting $u = v\log(R/s_1) > 0$, the extra Schwarz gain $D u$ is dominated by the growth cost $\gtrsim D e^u$, yielding no net gain in smallness.
5. **Inductive extension to $k$ formal-constant functions:** Applying the same $r \times r$ rational matrix one variable $X_j$ at a time (treating the remaining formal variables as constants in the base ring) extends Proposition 4.1 by induction to any $k$ functions $h_j = \exp(X_j \varphi_j)$ ($j = 1, \dots, k$) with algebraically independent formal constants $X_1, \dots, X_k$:
   $$M \le \mu_5(D) + \sum_{j=1}^k v_j\big((D+1)(D_{X_j}+1) - 1\big).$$
6. **Note on $i\pi/\log\pi$ (line 150):** Fable writes *"for $i\pi/\log\pi$ nothing is known to the author either way."* In fact $i\pi/\log\pi \notin \mathbb{Q}(i)$ is proved by Nesterenko (1996): since $\pi/\log\pi \in \mathbb{R}$, $i\pi/\log\pi \in \mathbb{Q}(i)$ would imply $\pi/\log\pi = p/q \in \mathbb{Q}$, hence $e^{q\pi} = \pi^p$, contradicting the algebraic independence of $\pi$ and $e^\pi$. Whether $i\pi/\log\pi \notin \overline{\mathbb{Q}}$ remains open, so treating $X = i\pi/\log\pi$ as formal in the construction is still forced.

**Verdict on Proposition 4.1:** Proof is **sound** once $\operatorname{ord}_0(\varphi) = 1$ is added to the statement.

---

### 2.2 Refutation of Fable's Section 0 Reason 2 and Section 4 "exact dilemma"

Fable's Section 0 item 2 (line 18) and Section 4.2 summary (line 170) state:

> *"The sixth function cannot be added. The function that carries $e^{i\pi} = -1$ is not arithmetic at $s = 0$. Normalising it there moves the transcendental $e^i$ to the evaluation point and removes the separation from super-roots. Replacing it by a function that is arithmetic at both points needs a constant from the value field, and such a function adds nothing to the vanishing order."*
> *"So the dilemma is exact. A sixth function with number-field jets at $s = 0$ is base-free and cannot know $\pi$ (4.1). A sixth function that knows $\pi$ needs a transcendental constant at $s = 0$ and is invisible to the construction (4.2)."*

**This dilemma is false.** Under the hypothesis $\mathrm{H} : {}^4\pi = N \in \mathbb{Z}$, the function $f_4(s) - 1$ vanishes at $s = 0$ and takes the integer value $N - 1$ at $s = \log\pi$. Multiplying $i e^s$ by $(f_4(s) - 1)^r$ yields, for every integer $r \ge 1$, the explicit entire function
$$h_r(s) := \exp\Big(i\, e^s \big(f_4(s) - 1\big)^r\Big).$$
For any $k \ge 1$, the $5 + k$ functions $s, f_1, f_2, f_3, f_4, h_1, \dots, h_k$ satisfy all five properties claimed impossible in Section 4:

1. **Algebraic independence:** The exponents $s, s f_1, s f_2, s f_3, i e^s(f_4 - 1), \dots, i e^s(f_4 - 1)^k$ have strictly separated asymptotic growth orders as $s \to +\infty$ on $\mathbb{R}$, hence are $\mathbb{Q}$-linearly independent modulo $\mathbb{C}$. By Ax's theorem, $s, f_1, \dots, f_4, h_1, \dots, h_k$ are algebraically independent over $\mathbb{C}$.
2. **Arithmetic at $s = 0$ with no formal constant and no $e^i$:** Because $e^0(f_4(0) - 1)^r = 0$, $h_r(0) = 1$, and $h_r' = i(e^s(f_4 - 1)^r)' h_r$, every derivative $h_r^{(n)}(0)$ lies in $\mathbb{Z}[i]$. Exact values for $h_1$ (`genB_L11_audit.py` Section 4): $h_1^{(n)}(0) = 1,\ i,\ -1 + 5i,\ -15 + 27i,\ -186 + 181i,\ -2405 + 1342i,\ -33957 + 8784i$ for $n = 0, \dots, 6$.
3. **Arithmetic at $s = \log\pi$ under $\mathrm{H}$, carrying $e^{i\pi} = -1$ with no $e^i$:** Under $\mathrm{H} : {}^4\pi = N \in \mathbb{Z}$,
   $$h_r(\log\pi) = \exp\Big(i\pi (N - 1)^r\Big) = (-1)^{(N - 1)^r} \in \{-1, +1\},$$
   and every derivative $h_r^{(n)}(\log\pi)$ lies in $\mathbb{Z}[i, \pi, \log\pi, \pi^\pi, {}^3\pi] \subset K_\pi$ (transcendence degree at most $4$).
4. **Separation from super-roots $t_N$ (A2):** At a super-root $t_N$ (${}^4 t_N = N$), $h_1(\log t_N) = \exp(i t_N (N - 1))$. Certified by `mpmath.iv` in `genB_L11_audit.py` Section 4:
   - $t_2$: $|h_1(\log t_2) - 1| \in [1.32372, 1.32373]$, $|h_1(\log t_2) + 1| \in [1.49925, 1.49926]$;
   - $t_3$: $|h_1(\log t_3) - 1| \in [1.99994, 1.99995]$, $|h_1(\log t_3) + 1| \in [0.01433, 0.01434]$;
   - $t_{10}$: $|h_1(\log t_{10}) - 1| \in [1.99754, 1.99755]$, $|h_1(\log t_{10}) + 1| \in [0.09911, 0.09912]$.
   (At the super-root $t_N$ nearest $\pi$, $(N-1)|t_N - \pi| \approx \{{}^4\pi\} \pi / \nu_4(\log\pi) \approx 5.6 \times 10^{-21} \{{}^4\pi\} \ne 0$ whenever ${}^4\pi \notin \mathbb{Z}$, and generic $t_N$ gives $e^{i(N-1)t_N} \notin \{\pm 1\}$.)
5. **Full contribution to vanishing order (Proposition 4.1 bypassed):** Because no formal constant $X$ appears, Proposition 4.1 does not apply. At $D = 1$ ($L = 64$ unknowns for $(s, f_1, f_2, f_3, f_4, h_1)$), `genB_L11_audit.py` Section 4 verifies modulo both `p1` and `p2` that $\operatorname{rank}(63) = 63$ and $\operatorname{rank}(64) = 64$, so the maximal vanishing order doubles from $\mu_5(1) = 31$ to $M_{\max} = 63 = L - 1$. Furthermore, taking $k = 5$ (or $k = 10$) gives $n = 10$ (or $n = 15$) algebraically independent entire functions, bypassing both the Section 2 ceiling ($n - 1 = 4$) and the Section 3.2 function-count requirement ($n \ge 10$).

**Why this does not resurrect L11 (and identifies the true analytic wall):**
1. **Base-blindness (Proposition 5.1) still applies unchanged:** Neither $\pi$ nor $N$ appears in the definition of $h_r$. At base $2$ ($f_4(\log 2) = 65536$) and base $3$ ($f_4(\log 3) = {}^4 3$),
   $$h_r(\log 2) = (e^i)^{2 \cdot 65535^r} \in \mathbb{Q}(i, \log 2, e^i), \qquad h_r(\log 3) = (e^i)^{3({}^4 3 - 1)^r} \in \mathbb{Q}(i, \log 3, e^i)$$
   for every $r \ge 1$. Thus for every $k \ge 1$, all $5 + k$ functions evaluate at base $2$ in a field of transcendence degree at most $2$.
2. **The non-vanishing / Jensen factorial wall and the slack-height pincer:** Take $k = 10$ ($n = 15$ functions) and $M = D^8 / \sqrt{\log D} \ll L = D^{15}$. Then Siegel height is $\log H \lesssim M^2 \log M / D^{15} \sim D$, and for sufficiently large $D$ with $R = \log^{(4)}(M/D)$, Schwarz's lemma gives $|F(\log 2)| \le \exp(-D^8 \log^{(5)} D / \sqrt{\log D}) \ll \exp(-C D^3)$ (beating Philippon's upper-bound threshold for $d = 2$ at base $2$, and similarly $D^5$ for $d = 4$ at base $\pi$). This does not produce a false contradiction at base $2$ because Philippon's criterion for $\operatorname{trdeg} \ge d + 1$ requires either a **matching two-sided lower bound** $\exp(-C_2 S_D) \le |F(s_1)| \le \exp(-C_1 S_D)$ or a **zero-free ball** (non-vanishing after at most $T$ derivatives with $T \log T \ll S_D$). Here:
   - $F(s)$ can vanish identically at $s_1$ (via $f_4 - 65536$ at base $2$, or $f_4 - N$ and $h_r - (-1)^{(N-1)^r}$ at $\log\pi$ under $\mathrm{H}$);
   - Because the first nonzero Taylor coefficient at $s = 0$ is $c_{M'} = (\text{Gaussian integer})/M'!$, Jensen's formula bounds the vanishing order $T = \operatorname{ord}_{s_1}(F)$ only by $T \le M' \log M' / \log(R/s_1)$, while differentiating $T$ times destroys smallness once $T \gtrsim M' \log(R/s_1) / \log M'$ — a gap factor of $(\log M' / \log(R/s_1))^2 \to \infty$ (for $h_1$ at base $\pi$, $\log|h_1|_R \sim e^R f_4(R)$ gives $\max_R \log(R/s_1)/\log M_{\min}(R) \approx 6.48 \times 10^{-22}$);
   - Even an ideal zero-slack multiplicity estimate $\operatorname{ord}_0(F) + \operatorname{ord}_{s_1}(F) \le L - 1$ cannot close this gap: keeping $\log H \ll M \log(R/s_1)$ requires parameter slack $L - M \gg M \log M / \log(R/s_1)$, which leaves $L - M \gg M$ available zero order at $s_1$, whereas reducing slack to $L - M \ll M \log(R/s_1) / \log M$ drives $\log H \asymp M^2 \log M / (L - M) \gg M (\log M)^2 / \log(R/s_1)$, wiping out Schwarz smallness directly.

Thus Fable's Reason 2 falls, while Fable's kill is confirmed on two independent pillars: **base-blindness (Proposition 5.1)** and the **Jensen / slack-height pincer (Section 3.5)**.

---

### 2.3 Audit of Lemma 6.1 (Dieudonné–Dwork no-integral-chart proof)

Fable's statement (`fable_kill_L11.md`, lines 212–215):

> Let $s(q) = s_m q^m + \dots \in q\mathbb{Q}[[q]]$ with $s_m \ne 0$, and let $p$ be an odd prime with $v_p(s_m) = 0$. Then $u = e^{s(q)}$ and $v = \exp(s(q)\,e^{s(q)})$ do not both lie in $\mathbb{Z}_p[[q]]$.

**Line-by-line verification:**

1. **Dieudonné–Dwork lemma:** For any prime $p$ (including $p = 2$) and $F \in 1 + q\mathbb{Q}_p[[q]]$, $F \in 1 + q\mathbb{Z}_p[[q]]$ holds if and only if $F(q^p)/F(q)^p \in 1 + p q \mathbb{Z}_p[[q]]$. (Forward direction: Frobenius on $\mathbb{F}_p[[q]]$ gives $F(q)^p \equiv F(q^p) \pmod{p\mathbb{Z}_p[[q]]}$ and $F(q)^p$ is a unit. Reverse direction: induction on degree $n$ since $np \ge n + 1$ for $n \ge 1, p \ge 2$.) **Valid.**
2. **Logarithm step ($u$ and $v$):** Suppose $u, v \in 1 + q\mathbb{Z}_p[[q]]$. Then $u(q^p)/u(q)^p = 1 + p g(q)$ with $g \in q\mathbb{Z}_p[[q]]$, so
   $$s(q^p) - p s(q) = \log(1 + p g(q)) = \sum_{j=1}^\infty (-1)^{j-1} \frac{p^j}{j} g(q)^j.$$
   For every prime $p \ge 2$ and every $j \ge 1$, $p^{v_p(j)} \le j$ implies $j - v_p(j) \ge 1$ (since $p^k \ge k + 1$ for all $k \ge 0, p \ge 2$). Hence $p^j/j \in p\mathbb{Z}_p$ for every $j \ge 1$, so $s(q^p) - p s(q) = p a(q)$ with $a \in q\mathbb{Z}_p[[q]]$. The identical step for $v = \exp(s u)$ gives $s(q^p)u(q^p) - p s(q)u(q) \in p q \mathbb{Z}_p[[q]]$. **Valid** (and does not require $p$ odd).
3. **Elimination of $s(q^p)$:** Substituting $s(q^p) = p s(q) + p a(q)$ into $s(q^p)u(q^p) - p s(q)u(q) \in p q \mathbb{Z}_p[[q]]$ and dividing by $p$ gives $s(q)(u(q^p) - u(q)) + a(q)u(q^p) \in q\mathbb{Z}_p[[q]]$. Since $a, u \in \mathbb{Z}_p[[q]]$, we obtain $s(q)(u(q^p) - u(q)) \in \mathbb{Z}_p[[q]]$. **Valid.**
4. **Unit factorization:** Since $s(q) = s_m q^m + O(q^{m+1})$ and $u = e^s \in \mathbb{Z}_p[[q]]$, we have $u - 1 = q^m \tilde{u}(q)$ with $\tilde{u} \in \mathbb{Z}_p[[q]]$ and $\tilde{u}(0) = s_m \in \mathbb{Z}_p^\times$. Because $m \ge 1$ and $p \ge 2$, $mp > m$, so
   $$u(q^p) - u(q) = q^m \big(q^{m(p-1)}\tilde{u}(q^p) - \tilde{u}(q)\big) = -s_m q^m w(q)$$
   with $w \in 1 + q\mathbb{Z}_p[[q]] \subset \mathbb{Z}_p[[q]]^\times$. Multiplying by $(-s_m w)^{-1} \in \mathbb{Z}_p[[q]]$ gives $q^m s(q) \in \mathbb{Z}_p[[q]]$, hence $s(q) \in \mathbb{Z}_p[[q]]$ because $s \in q\mathbb{Q}[[q]]$ has no negative powers of $q$. **Valid.**
5. **Final contradiction:** Write $s = \log(1 + (u - 1)) = \sum_{j=1}^\infty (-1)^{j+1} (u - 1)^j / j$. Since $u - 1 \in q^m \mathbb{Z}_p[[q]]$, only $1 \le j \le p$ contributes to $[q^{mp}]s$: terms with $1 \le j \le p - 1$ lie in $\mathbb{Z}_p$ because $p \nmid j$, and $j = p$ contributes $(-1)^{p+1} s_m^p / p$. Since $v_p(s_m) = 0$, $v_p((-1)^{p+1} s_m^p / p) = -1$, contradicting $s \in \mathbb{Z}_p[[q]]$. **Valid.**

**Three sharpenings:**
- **Holds for $p = 2$ as well:** Fable wrote $s_m^p/p$ (true for odd $p$ since $(-1)^{p+1} = 1$) and restricted to odd primes. With the sign $(-1)^{p+1}$, every step holds verbatim for $p = 2$ (formal $q$-adic convergence only needs $v_2(2^j/j) \ge 1$, not $v_2 \to \infty$). If $v_p(s_m) < 0$, $u \notin \mathbb{Z}_p[[q]]$ already at degree $m$. Thus Lemma 6.1 holds for **all primes $p \ge 2$ with $v_p(s_m) \le 0$**, and extends to unramified primes of any number field $K$ (replacing $u(q^p)$ by $u^\sigma(q^p)$). Verified in `genB_L11_audit.py` Section 2: for $p = 2$, all three test charts $u = 1+q$, $1/(1-q)$, $1+q+q^2$ first exhibit $2$ in a denominator of $v$ at index $p + 1 = 3$.
- **Necessity of $v_p(s_m) \le 0$:** The hypothesis cannot be dropped: if $s(q) = p q$ ($v_p(s_1) = 1$), then $v_p(p^j/j!) \ge 1$ for all $j \ge 1$ (for every prime $p \ge 2$), so both $u = e^{pq}$ and $v = \exp(p q e^{pq})$ lie in $1 + pq\mathbb{Z}_p[[q]]$.
- **Strict integrality versus factorial denominators:** Lemma 6.1 alone proves that infinitely many primes divide denominators of $u$ or $v$, ruling out $\mathbb{Z}[[q]]$ integrality (like Nesterenko's $P, Q, R$) rather than $G$-function denominators ($\log\operatorname{lcm} = O(n)$, as in $\log(1+q)$). However, whenever $u \in 1 + q\mathbb{Z}_p[[q]]$ with $v_p(s_m) = 0$, writing $w = u - 1$ gives $v = u^u = (1 + w)^{1 + w} = (1 + w)\exp(w\log(1 + w))$. The dominant $p$-adic singularity of $\exp(w\log(1 + w))$ comes from $\exp((-1)^{p+1} w^{p+1} / p)$, whose $p$-adic convergence radius is $R_p = p^{-p/(p^2 - 1)}$. Because $w = s_m q^m + \dots \in q^m \mathbb{Z}_p[[q]]$ satisfies $|w(q)|_p = |q|_p^m$ on $|q|_p < 1$, $v(q)$ has $p$-adic valuation slope $\frac{p}{m(p^2 - 1)}$ at every prime $p$, explaining both the first bad index $m(p + 1)$ and Mertens factorial growth $\log\operatorname{lcm}(\text{denoms} \le n) \sim \frac{1}{m} n \sum_{p \le n} \frac{p\log p}{p^2 - 1} \sim \frac{1}{m} n\log n$. Verified in `genB_L11_audit.py` Section 2 up to $n = 150$: observed $\max_{k \le 150}(-v_p([w^k](1+w)^{1+w}))/150$ is `0.6467, 0.3600, 0.2067, 0.1333, 0.0867` against predicted $p/(p^2 - 1) = 0.6667, 0.3750, 0.2083, 0.1458, 0.0917$ for $p = 2, 3, 5, 7, 11$.

**Verdict on Lemma 6.1:** Proof is **sound** and strengthens to all primes $p \ge 2$.

---

## 3. Audit of Section 3.3 (`0.09%` and $M \approx 5.6 \times 10^{20}$) and Proposition 5.1

### 3.1 Verification and precision critique of Section 3.3

1. **The $5.6 \times 10^{20}$ threshold is verified and exact.** From $\nu_k(s) = s \frac{d}{ds}\log f_k(s) = s f_{k-1}(s)(1 + \nu_{k-1}(s))$, `genB_L11_audit.py` Section 3 certifies in `mpmath.iv` that
   $$\nu_4(\log\pi) \in [5.5945944275685 \times 10^{20},\ 5.5945944275686 \times 10^{20}].$$
   Since $R \frac{d}{dR}\big(d\log f_4(R) - M\log(R/s_1)\big) = d\,\nu_4(R) - M$ and $\nu_4$ is strictly increasing on $(0, \infty)$, the Schwarz upper bound $(s_1/R)^M f_4(R)^d$ never drops below $f_4(s_1)^d$ for any $R > s_1$ unless $M > d\,\nu_4(s_1) \approx 5.595 \times 10^{20} d$.
2. **The `0.09%` ratio is numerically verified, with two refined variants.** In `mpmath.iv` at $R/s_1 = 1.096$:
   - Fable's $\log(R/s_1) / \log(\log f_4(R)) = 0.000895607\ldots$ ($0.0896\%$), which is the global maximum over $R > s_1$.
   - Requiring actual smallness $M \log(R/s_1) \ge \log f_4(R)$ replaces $M_{\min}(R)$ by $\log f_4(R)/\log(R/s_1)$, giving $0.000875175\ldots$ ($0.0875\%$).
   - Requiring exact stationarity $M = \nu_4(R)$ gives $\log(R/s_1)/\log\nu_4(R) = 0.000838141\ldots$ ($0.0838\%$).
3. **Important conceptual correction on what `0.09%` actually blocks:** Fable's Section 0 item 3 states: *"An order of vanishing $M$ costs about $M\log M$ and buys $M\log(R/\log\pi)$... The gain is never more than $0.09\%$ of the cost."* That phrasing conflates Siegel's **entry size** $b \sim M\log M$ with the **total height cost** $\log H \sim M^2\log M / (L - M)$. When parameter slack $L \gg M\log M$ is available, $\log H$ is divided by $L - M$ and net Schwarz smallness $S = M\log(R/s_1) - D\log f_4(R) - \log H$ **is strictly positive** for large $D$ (even in Fable's own Section 3.2 formula $S = \gamma M - \log H$). Explicitly (`genB_L11_audit.py` Section 3): at $n = 5, D = 10^{16}, M = 10^{62}, L = 10^{80}, R = 1.096\log\pi$, we have $\gamma M = 9.167 \times 10^{60}$, $D\log f_4(R) = 2.824 \times 10^{60}$, and $\log H \le 1.428 \times 10^{46}$, leaving positive net smallness $S \approx 6.342 \times 10^{60} \gg \log H$ (still short of Philippon's $D^5 = 10^{80}$). The $0.09\%$ bound genuinely blocks winning without dividing by $L - M$ in two places: (a) **Jensen non-vanishing** (Section 3.5), where $|c_{M'}| \ge 1/M'!$ directly yields $\log(1/|c_{M'}|) \sim M'\log M'$ and allows at least $1116\, M'$ zeros in $|s| \le \log\pi$; and (b) **zero-margin ($L = M + 1$) Hermite–Padé / interpolation determinants** (Section 6.7).

### 3.2 Audit of Proposition 5.1 (base-blindness)

Proposition 5.1's proof is short and valid under one implicit assumption that should be made explicit. Part (d) assumes *"a criterion that turns sizes, smallness and a non-vanishing family into a lower bound $\kappa$."* Strictly speaking, a base-free polynomial $P_M$ constructed at $s = 0$ can vanish at $s_1 = \log 2$ (for example via factors $f_1 - 2$ or $f_4 - 65536$) while remaining nonzero at $s_1 = \log\pi$ (because $\pi$ is transcendental). Therefore Proposition 5.1 requires the explicit clause: **non-vanishing (and any required lower bound for the criterion in (d)) is derived solely from parts (a) to (c) without base-specific input.** With that clause, Proposition 5.1 is airtight and kills even the extended family $h_1, \dots, h_k$ of Section 2.2. Without that clause, a base-specific proof of $P_M(\log\pi) \ne 0$ alone still does not suffice for Philippon's criterion for $\operatorname{trdeg} \ge 5$, which requires a matching lower bound $\exp(-C_2 S_n)$ (or a zero-free ball) to rule out Liouville behavior — blocked independently by the Jensen $1/M'!$ wall.

---

## 4. Resurrection hunt: testing base-dependent constructions outside Proposition 5.1

Fable flagged Section 5 as the weakest point: *"A reader who finds an input at base $\pi$ that is absent at bases $2$ and $3$, and is not the value field, has found the gap."* Below we test six explicit base-dependent architectures designed to inject $e^{i\pi} = -1$ or $\pi$-specific two-point/operator data directly into the construction.

### R1. Simultaneous two-point vanishing at $s = 0$ and $s = \log\pi$, and the reflection ring $f_k(\log\pi - s)$

**Mechanism tested.** Instead of vanishing at $s = 0$ alone (Proposition 5.1) or at $s = \log\pi$ alone (stop-list entry 7), construct $F(s) = \sum_{j=0}^{D_5} P_j(s, f_1, \dots, f_4) e^{ij e^s}$ ($P_j \in R_D$) vanishing to order $M_0$ at $s = 0$ and order $M_1$ at $s_1 = \log\pi$; or adjoin the $\pi$-reflected functions $g_k(s) = f_k(\log\pi - s)$ ($k = 2, 3, 4$) together with $e^{Xs}$ ($X = i\pi/\log\pi$), giving $9$ algebraically independent entire functions whose jets at both $s = 0$ and $s = \log\pi$ lie in $K_\pi$ under $\mathrm{H}$.

**Why it escapes Proposition 5.1.** The $s_1 = \log\pi$ conditions use $e^{i\pi} = -1$, which fails at bases $2$ and $3$ ($e^{2i}, e^{3i}$ are transcendental) and at super-roots $t_N$.

**Why it dies (quantitative walls + A5):**
1. **Lindemann–Weierstrass decoupling at $s = 0$:** For $F(s) = \sum_j P_j(s) e^{ij e^s}$ with coefficients in $\mathbb{Z}[i]$, $F^{(m)}(0) = \sum_j e^{ij} \frac{d^m}{ds^m}|_{s=0}(P_j(s) e^{ij(e^s - 1)}) = 0$ splits by Lindemann–Weierstrass on $1, e^i, \dots, e^{D_5 i}$ into $P_j(s) e^{ij(e^s - 1)} = O(s^{M_0})$ for every $j$. Because $e^{ij(e^s - 1)}$ equals $1 \ne 0$ at $s = 0$, this forces **$P_j(s) = O(s^{M_0})$ individually for every $j$**. When $M_1 = 0$, $F(\log\pi) = \sum_j (-1)^j P_j(\log\pi)$ is simply a five-function polynomial already vanishing to order $M_0$ at $s = 0$. When $M_1 \ge 1$, every $P_j$ already belongs to the five-function kernel of height $\log H \gtrsim M_0^2 \log M_0 / D^5$, and each condition $F^{(k)}(\log\pi) = 0$ over $K_\pi$ (transcendence degree $4$) expands into $\Omega((D + D_5 + k)^4)$ scalar $\mathbb{Z}$-equations (capping $M_1 \lesssim D^{6/5}$) while adding Cauchy's $+M_1 \log M_1$ derivative cost at $s_1$. Requiring $M_0 \omega \gg D^4(D + \log H) \ge D^4 (M_0^2 \log M_0 / D^5)$ forces $M_0 \ll D \omega / \log M_0$, giving $M_0 \omega \ll D \omega^2 / \log M_0 \ll D^5$ (short by $D^4 \log D$).
2. **Transcendental-ring blow-up for the reflection ring $g_k(s) = f_k(\log\pi - s)$:** At $s = 0$, $g_4^{(m)}(0) = (-1)^m f_4^{(m)}(\log\pi)$ is a polynomial of degree $O(m)$ in the four transcendental generators of $K_\pi$. With coefficients in $\mathbb{Z}[i, t_1, \dots, t_4]$ of degree $D_t$ and degree $D$ in the $9$ functions ($L = D_t^4 D^9$ unknowns), vanishing to order $M$ at $s = 0$ imposes $\Omega(M(D_t + D + M)^4)$ scalar equations:
   - If $M \le D_t$, then $S \lesssim M \omega \le D_t \omega \ll D_t^5$ (failing Philippon's threshold $(D_t + D)^5$ by $D_t^4$).
   - If $M > D_t$, then $M^5 \lesssim D_t^4 D^9 \implies M \lesssim D_t^{4/5} D^{9/5} \le (D_t + D)^{13/5} \ll (D_t + D)^5$ (short by $(D_t + D)^{12/5}$ even before factorials).
   - Adjoining further functions $h_r(s) = \exp(i\pi (s/\log\pi)^r)$ ($r \ge 1$) fails Proposition 4.1 (and at $u = s/\log\pi = 1$, $P(1, Y) = \sum_{s=0}^{kD} C_s e^{s Y}$ collapses identically to $0$ once $M > k^2 D$), and fails the base-2 control where $h_r(s) = \exp(i\pi (s/\log 2)^r)$ lies in $\mathbb{Q}(i, \pi, \log 2)$ of transcendence degree at most $2$.

### R2. Two-point / logarithmic transseries bridge at $z = 0^+$ (where $e^{iz} = 1$) and $z = 1$ (where ${}^4 z = 1$)

**Finding.** Both `fable_kill_L11.md` (Section 4.1) and `kill_L11.md` (Proposition A.1) noted that no point $z_0 \in \mathbb{C}$ makes all six functions $z, \log z, e^{iz}, z^z, {}^3 z, {}^4 z$ *analytic* with algebraic values. Relaxing analyticity to logarithmic transseries at the branch point $z = 0^+$ (writing $L = \log z$ formally) removes the $e^i$ mismatch completely:
- $e^{iz} = \sum_{n \ge 0} \frac{i^n}{n!} z^n$, $z^z = \sum_{n \ge 0} \frac{L^n}{n!} z^n$,
- ${}^3 z = z \exp\big(L(z^z - 1)\big) = z + L^2 z^2 + \frac{1}{2}(L^3 + L^4) z^3 + \dots$,
- ${}^4 z = \exp(L \cdot {}^3 z) = 1 + L z + \left(\frac{1}{2} L^2 + L^3\right) z^2 + \left(\frac{1}{6} L^3 + \frac{3}{2} L^4 + \frac{1}{2} L^5\right) z^3 + \dots$.

All six functions have exact $\mathbb{Q}(i)[L][[z]]$ expansions at $z = 0^+$ with zero transcendental constants and no $e^i$ (`genB_L11_audit.py` Section 5).

**Why it dies (three independent walls):**
1. **Quadratic scalar equation count:** Verified symbolically in `genB_L11_audit.py` Section 5 up to $n = 7$, $[z^n]\, {}^3 z$ has exact $L$-degree $2n - 2$ ($n \ge 2$) and $[z^n]\, {}^4 z$ has exact $L$-degree $2n - 1$ ($n \ge 1$). Thus $F(z) = P(z, L, e^{iz}, z^z, {}^3 z, {}^4 z) = \sum_{n \ge 0} Q_n(L) z^n$ has $\deg_L Q_n = D + 2n - 1$. Vanishing to order $M$ at $z = 0^+$ forces $Q_n(L) \equiv 0$ for all $n < M$, which imposes $\sum_{n < M}(D + 2n) \asymp M D + M^2$ scalar equations over $\mathbb{Q}(i)$. With $L_{\text{unk}} = (D+1)^6$ unknowns, $M$ is capped at $O(D^3)$, giving an ideal transcendence-degree ceiling of at most $2$ (short of $5$ by $D^2$ even without factorials).
2. **Base-blindness returns (A5 fail at base $2$):** The construction at $z = 0^+$ does not depend on $\pi$. At $z = 2 < \pi$, the six values $(2, \log 2, e^{2i}, 4, 16, 65536)$ generate $\mathbb{Q}(\log 2, e^{2i})$ of transcendence degree at most $2$, at a radius strictly closer to $0$ than $\pi$. Proposition 5.1 caps any uniform conclusion at $\kappa \le 2$.
3. **Factorial denominators and right-half-plane growth:** The coefficients of $Q_n(L)$ still carry $1/n!$ denominators, and passing to $s = \log z$ maps $z = 0^+$ to $s \to -\infty$, where Phragmén–Lindelöf / Schwarz toward $s_1 = \log\pi$ still meets iterated-exponential growth of $f_4$ on $\operatorname{Re}(s) > \log\pi$ and $e^{i e^s}$ on $\operatorname{Im}(s) < 0$.

### R3. Explicit $\pi$-dependent integral and contour-bridge operators

**R3a. Hermite–Niven integral kernels on $[0, \pi]$ or $[1, \pi]$.** Consider $I = \int_a^\pi K(z) F^{(n+1)}(z)\,dz$ with a $\pi$-dependent kernel $K(z) = (z - a)^p (\pi - z)^q / n!$ ($a \in \{0, 1\}$), or $\int_a^\pi K(z)\, {}^4 z\,dz$.
- Because ${}^4 z$ satisfies no linear ODE over $\mathbb{C}(z)$ (stop-list entry 6), $\int_a^\pi K(z)\, {}^4 z\,dz$ admits no integration-by-parts or Picard–Fuchs reduction to a polynomial in $K_\pi$ (stop-list entry 12).
- Integrating $\int_a^\pi K(z) F^{(n+1)}(z)\,dz$ by parts $n + 1$ times yields
  $$\int_a^\pi K(z)\, F^{(n+1)}(z)\,dz = \sum_{k=0}^n (-1)^k \Big[K^{(k)}(\pi) F^{(n-k)}(\pi) - K^{(k)}(a) F^{(n-k)}(a)\Big].$$
  At $a = 0$, $F^{(m)}(0)$ diverges due to the logarithmic branch point of $\log z$ and ${}^k z$. At $a = 1$ (equivalently $[0, \log\pi]$ in the $s$-chart), the identity is algebraically equivalent to two-point Hermite–Birkhoff interpolation between $s = 0$ and $s = \log\pi$: clearing the boundary denominator $(p + q)!/q!$ multiplies the remainder integral by $(p+q)!/q!$, causing it to grow like $p! / (\log^{(3)}(p+q))^p \to \infty$ whenever $p \ge 1$; for $p = 0$, the identity reduces verbatim to the $s = 0$ Taylor remainder (Fable's audited architecture). Moreover, if $F$ omits $e^{iz}$ the entire identity holds unchanged at every super-root $t_N$ (failing A2 and A5), while including $e^{iz}$ reintroduces $e^i$ at $z = 1$.

**R3b. Cauchy residue bridge between $z = 1$ ($s = 0$) and $z = \pi$ ($s = \log\pi$).** Consider
$$I_z = \frac{1}{2\pi i}\oint_\Gamma \frac{F(z)}{(z - 1)^M (e^{iz} + 1)^K}\,dz \qquad \text{or} \qquad I_s = \frac{1}{2\pi i}\oint_{|s| = R} \frac{F(s)}{s^M (e^{i e^s} + 1)^K}\,ds.$$
The pole at $z = \pi$ ($s = \log\pi$) explicitly encodes $e^{i\pi} = -1$ and is absent at $2, 3, t_N$. However:
- If $\operatorname{ord}_0(F) < M$, the residue at $s = 0$ contains $(e^i + 1)^{-(K + M - 1)}$, bringing $e^i$ into the arithmetic side.
- If $\operatorname{ord}_0(F) \ge M$ and $K = 1$, the residue at $s = 0$ vanishes identically, and on $|s| = R$ with $\log\pi < R < \log(3\pi) \approx 2.2433$ (the next zero of $e^{i e^s} + 1$ closest to $0$ is $s = \log(3\pi)$, while $e^s = -\pi$ lies at $|\log\pi \pm i\pi| \approx 3.344$), the residue theorem reads $I_s = F(\log\pi) / (-i\pi (\log\pi)^M)$. This is literally the Schwarz lemma bound for $F(\log\pi)$ on $|s| = R$, capped at $R < \log(3\pi)$ (gain per order $< \log(2.2433/1.1447) = 0.673$ against $M_{\min}(R) \gg 10^{10^9}$ near $R = 2.24$). In the slit $z$-plane, any contour enclosing $1$ and $\pi$ avoids $(-\infty, 0]$, forcing $|z - 1| < 1 < \pi - 1$ near $0$ (blowing up exponentially, or reducing after conformal mapping to the Koebe ceiling $\log\frac{\sqrt\pi+1}{\sqrt\pi-1} = 1.28$ noted in Fable Section 6.1).
- If $R > \log(3\pi)$, the residue at $s = \log(3\pi)$ enters, bringing in ${}^4(3\pi) \notin K_\pi$.

### R4. $\pi$-dependent shift/differential operators and modular coupling

1. **Differential operator $\partial_z^2 + 1$:** Annihilates $e^{\pm iz}$ uniformly for all $z$ without seeing $\pi$; boundary evaluation on $[0, \pi]$ requires a linear ODE for ${}^4 z$, blocked by stop-list entry 6.
2. **Shift operator $\Delta_\pi f(z) := f(z + \pi) + f(z)$:** Explicitly depends on $\pi$ and annihilates $e^{iz}$ identically (failing at $2, 3, t_N$). Evaluating $\Delta_\pi F(z)$ at $z = 0^+$ combines the analytic series $F(z + \pi)$ (with jets in $K_\pi$) with the logarithmic transseries $F(z) \in \mathbb{Q}(i)[L][[z]]$. Because $1, L, L^2, \dots$ are linearly independent over $\mathbb{C}[[z]]$, forcing $\Delta_\pi F(z) = O(z^M)$ decouples every positive power of $L$: $[L^k] F(z) = O(z^M)$ for all $k \ge 1$ imposes the same $\sim M^2$ base-blind constraints as R2. Meanwhile, `genB_L11_audit.py` Section 5 verifies that $[L^0]$ of $z^z, {}^3 z, {}^4 z$ equals $1, z, 1$ identically (zero higher $z$-terms free of $L$), so the $L^0$ coupling sees only $P(z, 0, e^{iz}, 1, z, 1) + F(z + \pi) = O(z^M)$, collapsing back to stop-list entry 7 at $z = \pi$.
3. **Modular coupling $q = e^{-2 e^s}$:** Nesterenko's $(q, P, Q, R)$ ring has cusp $q = 0$ at $s \to +\infty$ (essential singularity of $f_k$), $q = e^{-2}$ at $s = 0$ (transcendental), and $q = 1$ at $z = 0$ (natural boundary of $P, Q, R$). At $s = \log\pi$, $P(e^{-2\pi}) = 3/\pi \in K_\pi$ and $R(e^{-2\pi}) = 0$, but the first derivative $\theta P = (P^2 - Q)/12$ introduces $Q(e^{-2\pi}) \propto \Gamma(1/4)^8 / \pi^6$ alongside $q = e^{-2\pi}$, raising $\operatorname{trdeg}$ by $+2$ (Nesterenko 1996) and falling inside stop-list entry 12.

### R5. $\pi$-dependent line $\ell = \frac{\log\pi}{\pi} z$ in the mixed two-variable chart $(z, \ell)$

In Fable's Section 6.5 mixed chart $(z, \ell)$, all six functions $z, \ell, e^{iz}, e^{z\ell}, e^{\ell e^{z\ell}}, e^{\ell g_3}$ have $\mathbb{Z}[i]$-jets at $(0, 0)$. Restricting to the base-dependent line $\ell = c z$ connecting $(0, 0)$ to $(\pi, \log\pi)$ with $c = \frac{\log\pi}{\pi} \in K_\pi$ introduces $c$ as a formal constant $X$ at $z = 0$ (since $c \notin \overline{\mathbb{Q}}$ is open, and $c \notin \mathbb{Q}$ by Nesterenko). Because $g_k(z, X z)$ is homogeneous of $\deg_X \le n$ at $[z^n]$, requiring $P(z, e^{iz}, g_2, g_3, g_4) = O(z^M)$ identically in $X$ imposes $\sum_{n < M}(n + 1) = M(M + 1)/2$ scalar equations — algebraically identical to vanishing to total order $M$ at $(0, 0)$ in $\mathbb{C}^2$. With five independent functions on the line ($L = D^5$), $M \lesssim \sqrt{2} D^{5/2} \ll D^5$, and replacing $c$ by $c_2 = \frac{\log 2}{2}$ makes the construction base-blind again (A5).

### R6. Meromorphic pole-cancellation quotient $Q_N(s) = \frac{f_4(s) - N}{e^{i e^s} + 1}$

**Mechanism tested.** Under $\mathrm{H} : {}^4\pi = N$, the zero of $f_4(s) - N$ at $s = \log\pi$ cancels the simple pole of $(e^{i e^s} + 1)^{-1}$ at $s = \log\pi$, increasing the convergence radius of the Taylor series $Q_N(s) = \sum_{n \ge 0} q_n s^n$ at $s = 0$ from $r_1 = \log\pi \approx 1.1447$ to $r_2 = \log(3\pi) \approx 2.2433$ (changing $\limsup |q_n|^{1/n}$ from $0.8736$ to $0.4458$). This uses complex analysis (A1), uses $e^{i\pi} = -1$ explicitly (A2), and avoids base-2 collapse directly (A5).

**Why it dies:**
1. **No arithmetic integrality or Pólya–Carlson leverage:** The coefficients $q_n$ carry both $1/n!$ denominators and $(e^i + 1)^{-(n+1)}$ transcendental denominators, and $Q_N$ is meromorphic on $\mathbb{C}$ (no natural boundary), so no integrality or Pólya–Carlson dichotomy applies.
2. **Drowning of the pole by the holomorphic background (A2 / decoy equivalence):** Writing $Q_N(s) = \frac{{}^4\pi - N}{-i\pi(s - \log\pi)} + H(s)$ with $H$ holomorphic on $|s| < \log(3\pi)$, the pole term contributes $|({}^4\pi - N)/(\log\pi)^{n+1}| = O(0.8736^n)$, while the background $H(s)$ satisfies $|H|_R \approx f_4(R)$ on $|s| = R \in (\log\pi, \log(3\pi))$. Consequently $|h_n|$ exceeds the pole contribution for every index $n$ up to $\nu_4(\log\pi) \approx 5.6 \times 10^{20}$, making $Q_N$ indistinguishable from the pole-free function $Q_{\text{true}}(s) = (f_4(s) - {}^4\pi)/(e^{i e^s} + 1)$ below brute-force precision (stop-list entry 14).
3. **Replacing $e^{i e^s} + 1$ by $h_1(s) \mp 1$:** Attempting to remove $(e^i + 1)^{-1}$ by forming $(f_4(s) - N)/(h_1(s) - (-1)^{N-1})$ introduces $N - 1 \approx 10^{6.66 \times 10^{17}}$ zeros of the denominator along $(0, \log\pi)$ (beginning near $s \approx 0.61$), shrinking the convergence radius inside $(0, \log 2)$ independent of $\mathrm{H}$.

---

## 5. Summary of controls (A5 and A6)

| Control | Role | Behavior across audited and resurrection architectures |
|---|---|---|
| Base $2$ (${}^4 2 = 65536$) | A5 (negative) | For $h_r(s) = \exp(i e^s (f_4(s) - 1)^r)$, $h_r(\log 2) = (e^i)^{2 \cdot 65535^r} \in \mathbb{Q}(i, \log 2, e^i)$ ($\operatorname{trdeg} \le 2$ for every $r$; verified to $10^{-46}$ for $h_1$). For R2 ($z = 0^+$), evaluation at $z = 2 < \pi$ lands in $\mathbb{Q}(\log 2, e^{2i})$ ($\operatorname{trdeg} \le 2$). Base-dependent R1, R3b, R6 distinguish base $2$ qualitatively but die quantitatively. |
| Base $3$ (${}^4 3 = 3^{3^{27}}$) | A5 (negative) | Identical to base $2$ with $\log 3 < \log\pi$ and $h_r(\log 3) = (e^i)^{3({}^4 3 - 1)^r} \in \mathbb{Q}(i, \log 3, e^i)$ ($\operatorname{trdeg} \le 2$). |
| Super-roots $t_2, t_3, t_{10}$ and nearest $t_N$ | A5, A2 (negative) | $h_1(\log t_N)$ is certified strictly away from $\pm 1$ at $t_2, t_3, t_{10}$ (`genB_L11_audit.py` Section 4). R1, R3b, R6 separate $\pi$ from $t_N$ qualitatively; R6 is indistinguishable from $Q_{\text{true}}$ below $n \approx 5.6 \times 10^{20}$. |
| ${}^3\pi \approx 1.340 \times 10^{18} + 0.297449\ldots$ | A6 (positive) | One level down, $h_1^{(3)}(s) = \exp(i e^s(f_3(s) - 1))$ has $|h_1^{(3)}(\log\pi) \pm 1| \ge 0.9008$ (certified via `mpmath.iv`), agreeing with ${}^3\pi \notin \mathbb{Z}$; none of R1 to R6 produces a contradiction or conflicts with the certified fractional part. |
| ${}^4 e$ (fractional part $0.221202\ldots$) | A6 (positive) | No $e^{i\pi} = -1$ relation exists at $s_1 = 1$; none of R1 to R6 produces a contradiction or conflicts with the certified fractional part. |

---

## 6. Exact minimal missing ingredient to resurrect L11

Because the family $h_r(s) = \exp(i e^s(f_4(s) - 1)^r)$ already eliminates both the $e^{i e^s}$ arithmetic-point mismatch (Fable Section 4) and the function-count shortfall ($n = 5 + k \ge 10$, Fable Sections 2 and 3.2), the remaining obstruction to Lens L11 reduces cleanly to **two simultaneous missing ingredients**:

1. **A genuine base-separating lower-bound or non-vanishing mechanism (escaping Proposition 5.1 at base $2$):** A criterion or construction whose hypotheses hold at $s_1 = \log\pi$ under ${}^4\pi = N$ (using $e^{i\pi} = -1$) and **fail** at $s_1 = \log 2$ (where all $5 + k$ functions $s, f_1, \dots, f_4, h_1, \dots, h_k$ evaluate inside $\mathbb{Q}(i, \log 2, e^i)$ of transcendence degree at most $2$) and at every real super-root $t_N$.
2. **Breaking the factorial-versus-infinite-order pincer (escaping Jensen's $1/M'!$ wall):** A proof of a two-sided Philippon lower bound $\exp(-C_2 S_D) \le |F_D(\log\pi)| \le \exp(-C_1 S_D)$ — or a multiplicity bound $\operatorname{ord}_{\log\pi}(F_D) \ll M \log(R/\log\pi) / \log M$ — for an infinite-order auxiliary family $F_D$ that neither loses a factor of $\log M / \log^{(k)} M$ from $|c_{M'}| \ge 1/M'!$ in Jensen's formula nor closes parameter slack $L - M$ to $O(1)$ (which explodes $\log H \asymp M^2 \log M$ unless an algebraic cancellation reduces the Siegel height of tower Hurwitz matrices from $M^2 \log M$ to $O(M)$).

Any candidate that supplies only one of (1) or (2) fails: (1) alone dies to the factorial/Cauchy growth wall (as in R1, R3, R6 and stop-list entry 7), and (2) alone would prove the false statement $\operatorname{trdeg}_{\mathbb{Q}}\mathbb{Q}(i, \log 2, e^i) \ge 5$ on $h_1, \dots, h_{10}$. Both ingredients lie beyond every tool currently in the transcendence toolbox, confirming the kill of Lens L11.

---

## 7. Reproduce

From the repository root, using the main checkout Python environment:

```bash
/Users/ali/workspace/iampat/proofs/pitower/.venv/bin/python pitower/curriculum_memory/round7_ideas/L11/genB_L11_audit.py
```

The script exits `0` in under 6 seconds and verifies every new computation reported in Sections 1 to 5.
