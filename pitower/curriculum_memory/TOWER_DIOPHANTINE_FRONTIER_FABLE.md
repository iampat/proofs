# Diophantine and $p$-adic routes to ${}^4(p/q) \notin \mathbb{Z}$: what they give and where they stop

| Field | Value |
|---|---|
| Scope | Exploration branch for `R4.4a`–`R4.4b` (Part I §1.2 item 4), `pitower` Round 4. No tier credit is claimed. |
| Verdict | **Obstruction, not reduction.** The route "convergents of ${}^3 r$ + a lower bound for a linear form in two logarithms" cannot refute ${}^4 r \in \mathbb{Z}$ with fewer bits of ${}^3 r$ than direct floor certification needs. This holds for every lower bound that is a true statement about all integers: the elementary one, `abc` in any form, Lang–Waldschmidt, and $p$-adic bounds. |
| Evidence class | `LLM-audited (unrefereed)` for the proofs in Sections 1–7. `certified computation` for Section 8 (two rows in Appendix A.3). Lemmas 1.1, 2.1, 2.2, 5.1 and Corollary 2.3 were also compiled in Lean, with a bridge to the frozen targets (Section 10); that file is not in `Verified/` and is not covered by Gates 3–5. |
| Novelty tag | `routine` for the proofs, `numerical` for Section 8 (dated check in Section 9) |
| External / human gate | `no` |
| Author | Claude Fable 5.2, 2026-11-28 |
| Code | `prm_search/fable_tower_diophantine.py`, `prm_search/test_fable_diophantine.py` (29 tests in `prm_search/`, about 2.5 s), snapshot `prm_search/snapshots/fable_diophantine_snapshot.json` |

Sections 1 to 8 contain definitions, statements, proofs and certified numbers. Remarks about the
task brief are confined to Appendix A.

---

## 0. Statements

Throughout, $r = p/q > 1$ is a rational number in lowest terms with $q \ge 2$ (so $p \ge 3$),
$\lambda = \ln r$, $\beta = r^r$, $u = {}^3 r = r^{\beta}$, and

$$\mathrm{H}(r):\qquad {}^4 r = r^u = N \ \text{ for some integer } N \ge 2 \qquad\Longleftrightarrow\qquad u = \frac{\ln N}{\ln r}.$$

For integers $a \ge 0$, $b \ge 1$ put $\Lambda(a,b) := b \ln N - a \ln r$. A *cap* is an upper bound
for $-\ln|\Lambda(a,b)|$ that follows from $r^x = N$.

| # | Claim | Status |
|---|---|---|
| C1 | **Integer gap.** If $r^x = N \in \mathbb{Z}_{\ge 2}$ then $\lvert bx - a\rvert \ge \dfrac{1}{(p^a+1)\ln r}$ for all integers $a \ge 0$, $b \ge 1$. | Lemma 2.2. Proved; compiled in Lean. |
| C2 | **`abc` cap**, with $\gcd(p, N) > 1$ allowed. If $z \le K \operatorname{rad}(xyz)^{1+\varepsilon}$ for all coprime $x + y = z$, then $-\ln\lvert\Lambda\rvert \le \frac{\varepsilon}{1+\varepsilon}\ln\max(p^a, q^a N^b) + \frac{\ln K}{1+\varepsilon} + \ln\operatorname{rad}(pqN)$. | Proposition 3.1. Proved, conditional on that form of `abc`. |
| C3 | **Two-logarithm caps** from Laurent–Mignotte–Nesterenko and from Matveev. | Proposition 3.3. Consequences of quoted theorems. |
| C4 | **Direction.** At a convergent $a_k/b_k$ of $u$, every cap $\mathcal{C}$ reads $\ln b_{k+1} < \mathcal{C} + \ln\ln r$. All caps bound $b_{k+1}$ from above. A contradiction with $\mathrm{H}$ needs a convergent of ${}^3 r$ that is abnormally good. | Proposition 4.1. Proved. |
| C5 | **Thresholds.** With $\tau(x) = \limsup_k \frac{\ln b_{k+1}}{b_k}$ and $\mu(x) = 1 + \limsup_k \frac{\ln b_{k+1}}{\ln b_k}$: the integer gap can refute $\mathrm{H}$ in the limit only if $\tau(u) > u \ln p$; `abc` only if $\tau(u) > 0$; Matveev as soon as $\mu(u) > 1 + C_M \ln p \, \ln N$. $\mu(u) = \infty$ (Liouville) is not enough for `abc`. | Theorem 4.2. Proved. |
| C6 | $\mathrm{H}(r)$ implies that ${}^3 r$ is not a Liouville number. Equivalently: if ${}^3 r$ is a Liouville number then ${}^4 r \notin \mathbb{Z}$. | Corollary 4.3, from Matveev's theorem. |
| C7 | **Decoy theorem** (nothing assumed about ${}^4 r$ except ${}^4 r \ge \frac32$). Let $N_0$ be an integer nearest to $r^u$ and $\theta_0 = \ln N_0/\ln r$, so that $r^{\theta_0} = N_0 \in \mathbb{Z}$. Then $\lvert u - \theta_0\rvert \le \frac{1}{(2N_0 - 1)\ln r}$, and $u$ and $\theta_0$ have the same partial quotients $c_0, \dots, c_k$ whenever $4 b_{k+1} b_{k+2} \le (2N_0 - 1)\ln r$. Hence no valid cap can be broken at a convergent in that range, whether or not $\mathrm{H}$ holds. | Lemma 5.1 (compiled in Lean), Lemma 5.2, Theorem 5.3. Proved. |
| C8 | **Cost.** An argument that uses ${}^3 r$ only through an enclosure $[u^-, u^+]$ and concludes that a valid cap is broken must have $\theta_0 \notin [u^-, u^+]$. It therefore needs accuracy better than $\frac{1}{(2N_0-1)\ln r}$ on the side of $\theta_0$, that is more than $\log_2 N_0 + \log_2\ln r$ bits. Direct floor certification needs the same accuracy. For $r = 22/7$ this is $2.52 \times 10^{18}$ bits. | Corollary 5.4. Proved. |
| C9 | No conjecture about integers alone (`abc`, explicit `abc`, Lang–Waldschmidt, $p$-adic bounds) implies ${}^4(22/7) \notin \mathbb{Z}$ by this route. The statement known to suffice is the Schanuel instance at $(\ln r, r^r \ln r, \ln N)$. The named conjecture that covers power towers is the Schanuel Subset Conjecture of Marques–Sondow; its wording was not re-read, and as far as I can tell it is not a weaker input on this instance. | Section 7. |

**Certified numbers** (Section 8).

| # | Result |
|---|---|
| N1 | $20\,002$ partial quotients of ${}^3(22/7)$ and of ${}^3(5/2)$, certified by two independent enclosures that agree on every term. |
| N2 | For $r = 22/7$ no cap is broken at any of the $20\,001$ certified convergents. The largest ratio (value)/(best cap) is $4.2 \times 10^{-19}$. To break the best cap at $k = 0$ the next partial quotient would need $1.5 \times 10^{18}$ decimal digits. The largest partial quotient observed is $19\,925$. |
| N3 | Calibration on a known non-integer: ${}^4(5/2)$ has $3407$ digits and fractional part $0.2650151911\ldots$ (agrees with the Round 3 ladder). The route finds no contradiction through $20\,001$ convergents, at $6.5$ times the precision at which direct computation settles the question. |
| N4 | ${}^3(5/2)$ shares its first $3338$ partial quotients with $\log_{5/2}\lfloor {}^4(5/2)\rfloor$, a true negative. Lemma 5.2 guarantees $3336$. |
| N5 | On $13$ exact true negatives $r^\theta = N$ every cap holds at every convergent, with the integers $p^a$, $q^a N^b$ and their difference built exactly. A deliberately false cap is rejected by the O3 gate. |

---

## 1. Setting

**Lemma 1.1.** Let $a \ge 0$, $b \ge 1$ and $N \ge 2$ be integers. Then $p^a \ne q^a N^b$.
Consequently $\ln N / \ln r \notin \mathbb{Q}$, and $r$, $N$ are multiplicatively independent.

*Proof.* If $a \ge 1$ then $q$ divides $q^a N^b$, while $\gcd(q, p^a) = 1$ and $q \ge 2$, so $q$
does not divide $p^a$. If $a = 0$ then $q^a N^b = N^b \ge 2 > 1 = p^a$. If $\ln N/\ln r = a/b$
with $b \ge 1$, then $a \ge 1$ and $N^b q^a = p^a$. Finally let $r^s N^t = 1$ with integers
$(s,t) \ne (0,0)$. If $s$ and $t$ have opposite signs, or one of them is $0$, this reads
$p^{|s|} = q^{|s|} N^{|t|}$. That is excluded by the first part when $t \ne 0$, and by $p > q$
when $t = 0$. If $s$ and $t$ have the same sign then $r^{|s|} N^{|t|} = 1$ with both factors
$> 1$. $\square$

The numbers $\beta = r^r$ and $u = r^\beta$: $\beta$ is a $q$-th root of $r^p$, algebraic and
irrational (Round 3, `EXPONENTIAL_FIELD_BARRIER.md` §5.1), so $u$ is transcendental by the
Gel'fond–Schneider theorem. The statement $\mathrm{H}(r)$ is therefore a statement about one
transcendental exponent, $r^u \in \mathbb{Z}$.

**Continued fractions.** For an irrational real $x$ write $x = [c_0; c_1, c_2, \dots]$, with
convergents $a_k/b_k$ ($a_{-1} = 1$, $b_{-1} = 0$) and complete quotients
$x_{k+1} = [c_{k+1}; c_{k+2}, \dots] > 1$, so that
$x = \dfrac{a_k x_{k+1} + a_{k-1}}{b_k x_{k+1} + b_{k-1}}$. The standard facts used are

$$\frac{1}{b_k + b_{k+1}} < \lvert b_k x - a_k\rvert < \frac{1}{b_{k+1}}, \qquad a_k b_{k-1} - a_{k-1} b_k = (-1)^{k-1}. \tag{1}$$

---

## 2. What integrality gives without any deep theorem

**Lemma 2.1.** Let $m \ne n$ be positive integers. Then
$\lvert\ln n - \ln m\rvert \ge \ln\!\big(1 + \tfrac{1}{\min(m,n)}\big) \ge \dfrac{1}{m+1}$.

*Proof.* The larger of the two is at least the smaller plus one, which gives the first
inequality. For the second: if $n > m$ then $\ln(n/m) \ge 1 - m/n \ge 1 - \frac{m}{m+1}$. If
$n < m$ then $\ln(m/n) \ge 1 - n/m \ge \frac1m \ge \frac{1}{m+1}$. $\square$

**Lemma 2.2** (integer gap). Let $x$ be real with $r^x = N$, an integer $\ge 2$. Then for all
integers $a \ge 0$ and $b \ge 1$

$$\lvert b x - a\rvert \cdot \ln r \;=\; \lvert b \ln N - a \ln r\rvert \;\ge\; \ln\!\Big(1 + \frac{1}{\min(p^a,\, q^a N^b)}\Big) \;\ge\; \frac{1}{p^a + 1}.$$

*Proof.* $x \ln r = \ln N$, so $(bx - a)\ln r = \ln(q^a N^b) - \ln(p^a)$. The two integers are
distinct by Lemma 1.1. Apply Lemma 2.1 with $m = p^a$. $\square$

In cap form: $-\ln\lvert\Lambda(a,b)\rvert \le \ln(p^a + 1) \le a \ln p + \ln 2$.

Lemma 2.2 contains the statement "a rational exponent never gives an integer" (take $x = a/b$)
and is its quantitative form: around every rational $a/b$ there is an explicit interval in which
no exponent $x \ne a/b$ has $r^x \in \mathbb{Z}$.

**Corollary 2.3.** If $\lvert b\,{}^3 r - a\rvert < \dfrac{1}{(p^a+1)\ln r}$ for some integers
$a \ge 0$, $b \ge 1$, then ${}^4 r$ is not an integer.

Both hypotheses of Lemma 2.2 are needed. For an integer base ($q = 1$) the conclusion fails:
$r = 2$, $N = 4$, $x = 2 = a/b$. For non-integer $N$ it fails as well: $x = a/b$ gives an
algebraic value $r^{a/b}$.

---

## 3. The stronger caps

### 3.1 `abc`

Let $\mathrm{ABC}(\varepsilon, K)$ be the statement: for all coprime positive integers
$x + y = z$, $\ z \le K \operatorname{rad}(xyz)^{1+\varepsilon}$.

**Proposition 3.1.** Assume $\mathrm{ABC}(\varepsilon, K)$ with $\varepsilon > 0$, $K \ge 1$. Let
$r^x = N \in \mathbb{Z}_{\ge 2}$, $a \ge 0$, $b \ge 1$. Then

$$-\ln\lvert\Lambda(a,b)\rvert \;\le\; \frac{\varepsilon}{1+\varepsilon}\,\ln\max\!\big(p^a,\ q^a N^b\big) \;+\; \frac{\ln K}{1+\varepsilon} \;+\; \ln\operatorname{rad}(pqN). \tag{2}$$

No coprimality between $p$ and $N$ is assumed.

*Proof.* Put $A = p^a$, $C = q^a N^b$, $g = \gcd(A, C)$, $A' = A/g$, $C' = C/g$. By Lemma 1.1,
$A' \ne C'$. Let $M' = \max(A', C')$, $m' = \min(A', C')$, $B' = M' - m' \ge 1$. Then
$m' + B' = M'$ with $m'$, $B'$, $M'$ pairwise coprime, so
$M' \le K \operatorname{rad}(m' B' M')^{1+\varepsilon}$. Every prime dividing $A'C'$ divides
$pqN$, and $\operatorname{rad}(B') \le B'$, so $\operatorname{rad}(m'B'M') \le \operatorname{rad}(pqN)\, B'$ and

$$B' \;\ge\; \frac{(M'/K)^{1/(1+\varepsilon)}}{\operatorname{rad}(pqN)}.$$

Since $\lvert\Lambda\rvert = \ln(M'/m') \ge 1 - m'/M' = B'/M'$,

$$\lvert\Lambda\rvert \;\ge\; \frac{M'^{-\varepsilon/(1+\varepsilon)}}{K^{1/(1+\varepsilon)} \operatorname{rad}(pqN)},$$

and $M' \le \max(A, C)$. $\square$

Dividing by $g$ only helps: it lowers $M'$ and removes nothing from the argument. At a convergent,
$\ln\max(p^a, q^a N^b) \le a \ln p + \lvert\Lambda\rvert \le a\ln p + \ln r$.

**Remark 3.2** (the term that cannot be removed). The radical of $p^a \cdot q^a N^b$ is indeed
independent of $a$ and $b$. But it is $\operatorname{rad}(pqN)$, and $N$ is the unknown. Nothing
bounds $\operatorname{rad}(N)$ below $N$, so the only form of (2) that needs no knowledge of $N$
has last term $\ln\operatorname{rad}(pq) + \ln N$, and $\ln N = u \ln r$ is as large as the whole
problem. Read the other way, (2) is a lower bound for $\operatorname{rad}(N)$ under $\mathrm{H}$:

$$\ln\operatorname{rad}(pqN) \;\ge\; \ln b_{k+1} - \ln\ln r - \frac{\varepsilon}{1+\varepsilon}(a_k\ln p + \ln r) - \frac{\ln K}{1+\varepsilon},$$

and the right side is negative at every certified convergent (Section 8).

Explicit forms used in the numerics: Baker's explicit `abc` conjecture implies
$z < \operatorname{rad}^{7/4}$ (Laishram–Shorey) and $z < \operatorname{rad}^{1.72}$,
$z < 32\operatorname{rad}^{1.6}$ (Chim–Shorey–Sinha). These give
$\frac{\varepsilon}{1+\varepsilon} = \frac37,\ 0.419,\ 0.375$.

### 3.2 Two logarithms

**Proposition 3.3.** Let $r^x = N \in \mathbb{Z}_{\ge 2}$, $a \ge 1$, $b \ge 1$.

* (LMN) $-\ln\lvert\Lambda(a,b)\rvert \le 24.34\,\big(\max\{\ln b' + 0.14,\ 21,\ \tfrac12\}\big)^2\, \ln p \cdot \max(\ln N, 1)$,
  with $b' = \dfrac{a}{\max(\ln N, 1)} + \dfrac{b}{\ln p}$.
* (Matveev) $-\ln\lvert\Lambda(a,b)\rvert \le C_M\,(1 + \ln\max(a,b))\,\ln p\,\ln N + \lvert\Lambda(a,b)\rvert$,
  with $C_M = 1.4 \cdot 30^{5} \cdot 2^{4.5} \approx 7.698 \times 10^{8}$.

*Proof.* (LMN) is the two-logarithm theorem of Laurent, Mignotte and Nesterenko for degree
$D = 1$, with $\alpha_1 = r$, $b_1 = a$, $\alpha_2 = N$, $b_2 = b$, $\ln A_1 = \ln p = h(r)$
($\ge 1$ since $p \ge 3$) and $\ln A_2 = \max(\ln N, 1)$. The numbers $r$, $N$ are
multiplicatively independent by Lemma 1.1. (Matveev) is Matveev's theorem in the form of
Bugeaud–Mignotte–Siksek for a real field, $n = 2$, $D = 1$, applied to
$r^a N^{-b} - 1 = e^{-\Lambda} - 1$, which is non-zero, with $A_1 = \ln p$, $A_2 = \ln N$
($\ge \ln 2 > 0.16$) and $B = \max(a, b)$. It is converted with
$\lvert e^{-\Lambda} - 1\rvert \le \lvert\Lambda\rvert e^{\lvert\Lambda\rvert}$. $\square$

The constants are quoted. What was checked and what was not is in Section 9.

### 3.3 $p$-adic bounds

For a prime $\ell \nmid pqN$, theorems of Yu and of Bugeaud–Laurent bound
$v_\ell(p^a - q^a N^b)$ from above, by a constant times $\ln p \cdot \ln N$ times a power of
$\ln\max(a,b)$. Like the caps above this is a bound in the direction "the two integers are not
too close", now $\ell$-adically. It concerns the integer $B = p^a - q^a N^b$, which under
$\mathrm{H}$ cannot be computed. For it to contradict anything one would need independent
knowledge that $B$ is divisible by a high power of $\ell$, and there is none: the trivial bound
$v_\ell(B) \ln\ell \le \ln\lvert B\rvert$ is all that the archimedean data give. On true negatives
the valuations are small (Section 8.4), as expected.

---

## 4. Direction and thresholds

**Proposition 4.1** (direction). Assume $\mathrm{H}(r)$ and let $a_k/b_k$ be the convergents of
$u$. Put $\Lambda_k = \Lambda(a_k, b_k)$. Then

$$\ln b_{k+1} - \ln\ln r \;<\; -\ln\lvert\Lambda_k\rvert \;<\; \ln(b_k + b_{k+1}) - \ln\ln r .$$

So every cap $-\ln\lvert\Lambda_k\rvert \le \mathcal{C}_k$ is equivalent, up to the factor
$1 + b_k/b_{k+1} \le 2$, to the upper bound $\ln b_{k+1} < \mathcal{C}_k + \ln\ln r$.

*Proof.* $\Lambda_k = (b_k u - a_k)\ln r$ and (1). $\square$

The caps in this form, for $\mathrm{H}(r)$:

| Cap | Bound on $\ln b_{k+1}$ (up to $O(1)$) | Assumes |
|---|---|---|
| Integer gap | $a_k \ln p$ | nothing |
| `abc` | $\frac{\varepsilon}{1+\varepsilon}\, a_k \ln p + \frac{\ln K}{1+\varepsilon} + \ln\operatorname{rad}(pqN)$ | $\mathrm{ABC}(\varepsilon, K)$ |
| LMN | $24.34\,(\max\{\ln b_k + O(1), 21\})^2 \ln p \ln N$ | published theorem |
| Matveev | $C_M (1 + \ln\max(a_k, b_k)) \ln p \ln N$ | published theorem |

Since $a_k \approx u\, b_k$, the first two grow linearly in $b_k$ and the last two
logarithmically. `abc` improves the integer gap by the factor $\frac{\varepsilon}{1+\varepsilon}$
in the term that is exponential in the size of the convergent, and adds a term in $N$. The
two-logarithm theorems are unconditional and far smaller once $b_k$ is large. For $r = 22/7$ the
LMN cap is below the integer gap from $k = 8$ on ($b_8 = 14\,794$), and below every explicit
`abc` cap from $k = 9$ on.

**Theorem 4.2** (thresholds). Let $x$ be an irrational real with convergent denominators $b_k$,
$\tau(x) := \limsup_k \dfrac{\ln b_{k+1}}{b_k} \in [0, \infty]$ and
$\mu(x) = 1 + \limsup_k \dfrac{\ln b_{k+1}}{\ln b_k}$ its irrationality exponent. Suppose
$r^x = N \in \mathbb{Z}_{\ge 2}$. Then:

* (i) $\tau(x) \le x \ln p$ (unconditional, elementary).
* (ii) If for every $\varepsilon > 0$ there is $K_\varepsilon$ with $\mathrm{ABC}(\varepsilon, K_\varepsilon)$, then $\tau(x) = 0$.
* (iii) $\mu(x) \le 1 + C_M \ln p \, \ln N$ (unconditional, from Matveev's theorem). In particular $\tau(x) = 0$.

*Proof.* (i) By Lemma 2.2 and Proposition 4.1, $\ln b_{k+1} < a_k \ln p + \ln 2 + \ln\ln r$, and
$a_k / b_k \to x$. (ii) By (2), $\ln b_{k+1} < \frac{\varepsilon}{1+\varepsilon}(a_k \ln p + \ln r) + O_{\varepsilon, N}(1)$,
so $\tau(x) \le \frac{\varepsilon}{1+\varepsilon}\, x \ln p$ for every $\varepsilon$.
(iii) By Proposition 3.3 and $\lvert\Lambda_k\rvert < \ln r$,
$\ln b_{k+1} < C_M (1 + \ln\max(a_k, b_k)) \ln p \ln N + O(1)$ and
$\ln\max(a_k, b_k) = \ln b_k + O(1)$. A finite $\mu$ gives $\ln b_{k+1} = O(\ln b_k)$, hence
$\tau = 0$. $\square$

Read as criteria for refuting $\mathrm{H}(r)$ through the behaviour of infinitely many
convergents of $u = {}^3 r$:

| Tool | Refutes $\mathrm{H}(r)$ if | Scale |
|---|---|---|
| Integer gap | $\tau(u) > u \ln p$ | $\ln b_{k+1}$ comparable to $b_k$, with a large constant |
| `abc` (all $\varepsilon$) | $\tau(u) > 0$ | $\ln b_{k+1}$ comparable to $b_k$ |
| Matveev | $\mu(u) > 1 + C_M \ln p \cdot u \ln r$ | $\ln b_{k+1}$ comparable to a large multiple of $\ln b_k$ |

Three consequences.

1. **The Liouville threshold is not the `abc` threshold.** $\mu(u) = \infty$ means
   $\ln b_{k+1} / \ln b_k$ is unbounded. `abc` needs $\ln b_{k+1}/b_k$ bounded away from $0$,
   which is far stronger. Liouville's constant $\sum_n 10^{-n!}$ has $\mu = \infty$ and
   $\tau = 0$.
2. **In the limit $k \to \infty$, `abc` gives less than a theorem.** (ii) is implied by (iii).
   For fixed $N$ the conclusion $\tau = 0$ also follows from Ridout's theorem without effective
   constants. What `abc` adds to Baker's theory is uniformity in the heights, that is in
   $\ln p \cdot \ln N$, and this is exactly the part that Remark 3.2 shows to be unavailable,
   because the height of $N$ re-enters through $\operatorname{rad}(N)$.
3. **Every threshold asks for good approximations.** None of the three conditions is expected to
   hold. Transcendence measures for numbers $\alpha^{\beta}$ are themselves upper bounds for
   $b_{k+1}$, of the shape $\ln b_{k+1} \ll \ln b_k \cdot \ln\ln b_k$ (quoted from memory, see
   Section 9). Such a bound gives $\tau({}^3 r) = 0$ outright, which closes the first two rows.
   It does not give $\mu({}^3 r) < \infty$.

**Corollary 4.3.** If ${}^4 r \in \mathbb{Z}$ then $\mu({}^3 r) \le 1 + C_M \,\ln p \cdot {}^3 r \ln r$.
In particular ${}^3 r$ is then not a Liouville number. For $r = 22/7$ the bound is
$\mu \le 4.2 \times 10^{27}$, for $r = 5/2$ it is $9.7 \times 10^{12}$.

Contrapositive: *if ${}^3 r$ is a Liouville number, then ${}^4 r \notin \mathbb{Z}$.* This is the
only implication of the form "property of ${}^3 r$ $\Rightarrow$ ${}^4 r \notin \mathbb{Z}$" that
the route produces. It is an instance of the classical fact that a quotient of two logarithms of
algebraic numbers is rational or non-Liouville. Its hypothesis is not expected to hold. As far as
I know it is also not excluded: for $e^{\pi}$, a number of the same type, the survey [W04] states
that no proof of non-Liouville is known.

---

## 5. The decoy theorem

The caps of Sections 2 and 3 are statements about all integers. This section shows that such
statements are satisfied, at every convergent one could ever compute, by a number that differs
from ${}^3 r$ and for which the tower *is* an integer.

**Lemma 5.1** (decoy distance). Let $r > 1$ and $u \ge 0$ be real, and let $N_0$ be an integer
nearest to $r^u$. Then $N_0 \ge 1$ and $\theta_0 := \ln N_0 / \ln r$ satisfies

$$\lvert u - \theta_0\rvert \;\le\; \frac{1}{(2N_0 - 1)\ln r}, \qquad r^{\theta_0} = N_0 .$$

*Proof.* $r^u \ge 1$ and $\lvert r^u - N_0\rvert \le \frac12$, so $N_0 \ge 1$ and
$r^u \ge N_0 - \frac12$. From $\ln t \le t - 1$:
$\ln(r^u/N_0) \le \frac{r^u - N_0}{N_0} \le \frac{1}{2N_0}$ and
$\ln(N_0/r^u) \le \frac{N_0 - r^u}{r^u} \le \frac{1/2}{N_0 - 1/2}$. So
$\lvert u \ln r - \ln N_0\rvert \le \frac{1}{2N_0 - 1}$. $\square$

**Lemma 5.2** (cylinder). Let $x$ be irrational with partial quotients $c_j$ and convergent
denominators $b_j$, and let $k \ge 0$. If $y$ is real and

$$\lvert x - y\rvert \;\le\; \frac{1}{(b_k + b_{k+1})(b_{k+1} + b_{k+2})}, \quad\text{in particular if}\quad \lvert x - y\rvert \le \frac{1}{4\, b_{k+1} b_{k+2}},$$

then $y = [c_0; c_1, \dots, c_k, t]$ for some real $t > 1$. So an irrational $y$ has the same
partial quotients $c_0, \dots, c_k$ and the same convergents $a_j/b_j$, $j \le k$, as $x$.

*Proof.* The set $I_k$ of reals $\frac{a_k t + a_{k-1}}{b_k t + b_{k-1}}$ with $t \in (1, \infty)$
is the open interval between $E_\infty = \frac{a_k}{b_k}$ and
$E_1 = \frac{a_k + a_{k-1}}{b_k + b_{k-1}}$, and $x \in I_k$ with $t = x_{k+1}$. It suffices to
bound the distance from $x$ to both ends from below.

*End $E_\infty$.* $\lvert x - E_\infty\rvert = \dfrac{1}{b_k (b_k x_{k+1} + b_{k-1})}$ and
$x_{k+1} < c_{k+1} + 1$, so $b_k x_{k+1} + b_{k-1} < b_{k+1} + b_k$ and
$\lvert x - E_\infty\rvert > \dfrac{1}{b_k(b_k + b_{k+1})}$.

*End $E_1$.* By (1) the numerator of $x - E_1$ is $\pm(x_{k+1} - 1)$, so
$\lvert x - E_1\rvert = \dfrac{x_{k+1} - 1}{(b_k x_{k+1} + b_{k-1})(b_k + b_{k-1})}$. Now
$x_{k+1} - 1 \ge 1/x_{k+2}$ (equality if $c_{k+1} = 1$, and $x_{k+1} - 1 > 1$ otherwise) and
$x_{k+2} < c_{k+2} + 1$. Also $b_k + b_{k-1} \le b_{k+1}$ and
$(c_{k+2} + 1)\, b_{k+1} = b_{k+2} - b_k + b_{k+1} \le b_{k+2} + b_{k+1}$. Hence
$\lvert x - E_1\rvert > \dfrac{1}{(b_{k+1} + b_k)(b_{k+2} + b_{k+1})}$.

The bound for $E_\infty$ is at least as large, because $b_k \le b_{k+1} + b_{k+2}$. Finally
$(b_k + b_{k+1})(b_{k+1} + b_{k+2}) \le 4\, b_{k+1} b_{k+2}$. $\square$

The lemma was tested exactly, at the extreme distance on both sides, on $400$ random reals and
$k = 0, \dots, 8$. The bound is sharp up to a constant: at distance $2/(b_k b_{k+1})$ the
conclusion already fails for many $x$ (`test_cylinder_lemma_*`).

**Theorem 5.3** (decoy coincidence). Let $u = {}^3 r$ and assume ${}^4 r = r^u \ge \frac32$
(otherwise $1 < {}^4 r < 2$ and there is nothing to prove). Let $N_0 \ge 2$ be an integer nearest
to $r^u$, and $\theta_0 = \ln N_0 / \ln r$. Let $c_j, a_j, b_j$ belong to the continued fraction
of $u$. Nothing is assumed about whether ${}^4 r$ is an integer.

* (a) For every $k$ with $4\, b_{k+1} b_{k+2} \le (2N_0 - 1)\ln r$, the number $\theta_0$ has the
  partial quotients $c_0, \dots, c_k$ and the convergents $a_j/b_j$, $j \le k$.
* (b) Let $\Phi(N; a, b, b^{+})$ be any statement that is true whenever $N \ge 2$ is an integer
  and $a/b$ is a convergent of $\ln N/\ln r$ with next denominator $b^{+}$. Then
  $\Phi(N_0; a_k, b_k, b_{k+1})$ is true for every $k$ with
  $4\, b_{k+2} b_{k+3} \le (2N_0 - 1)\ln r$.

*Proof.* (a) Lemma 5.1 and Lemma 5.2; $\theta_0$ is irrational by Lemma 1.1.
(b) By (a) with $k + 1$ in place of $k$, $a_k/b_k$ is a convergent of $\theta_0$ with next
denominator $b_{k+1}$, and $r^{\theta_0} = N_0$. $\square$

Each cap of Sections 2 and 3 is a statement $\Phi$ of this kind (the `abc` caps if the
corresponding form of `abc` is true). Under $\mathrm{H}(r)$ the integer $N$ is $N_0$. So:

> At every convergent in the range of Theorem 5.3(b), "the cap holds" is a theorem that does not
> depend on $\mathrm{H}(r)$. Checking it cannot refute $\mathrm{H}(r)$. This is so for every
> true universal inequality between integers, known or conjectural.

**Corollary 5.4** (cost). Let $[u^-, u^+]$ be an enclosure of $u = {}^3 r$, and suppose that
from the single fact $x \in [u^-, u^+]$ one can derive, for some integers $a \ge 0$, $b \ge 1$,
that a valid cap fails for $x$ at $(a, b)$, so that $r^x \notin \mathbb{Z}$. Then
$\theta_0 \notin [u^-, u^+]$. Consequently the end of the enclosure on the side of $\theta_0$ is
closer to $u$ than $\lvert u - \theta_0\rvert \le \frac{1}{(2N_0-1)\ln r}$, and a computation
whose error bound is $2^{-t}$ on either side guarantees this only if

$$t \;>\; \log_2(2N_0 - 1) + \log_2 \ln r .$$

*Proof.* $r^{\theta_0} = N_0$ is an integer $\ge 2$, so every valid cap holds for $x = \theta_0$
at every $(a, b)$. A derivation that is valid for all $x$ in the enclosure and shows that a cap
fails can therefore not have $\theta_0$ in the enclosure. $\square$

Direct floor certification is the statement that $r^{[u^-, u^+]}$ contains no integer. It also
requires $\theta_0 \notin [u^-, u^+]$, and nothing finer on that side. So the route is never
cheaper than the brute-force certification that Round 3 closed. For $r = 22/7$,
$\log_2 N_0 = 2.5166 \times 10^{18}$.

Theorem 5.3 adds which convergents are useless: all those in the shared range, about
$\ln N_0 / (2 \cdot 1.19)$ of them for a typical expansion. A broken cap beyond that range is not
excluded by Theorem 5.3. By Corollary 5.4, exhibiting one costs as much as computing
$\lfloor {}^4 r \rfloor$.

**Remark 5.5** (what a successful argument must contain). A sound argument for
${}^4 r \notin \mathbb{Z}$ has to use a property of ${}^3 r$ that fails for every
$\theta = \ln N / \ln r$, in particular for $\theta_0$ at distance $\le \frac{1}{(2N_0-1)\ln r}$.
A property that can be verified from an enclosure of ${}^3 r$ of any larger width holds for
$\theta_0$ too. What remains is an exact property: the functional identity
${}^3 r = \exp(r^r \ln r)$ at the irrational algebraic point $r^r$. That is a statement about the
triple $(\ln r,\ r^r \ln r,\ \ln N)$, the one that Round 3 identified.

---

## 6. Why integrality of $N$ is the wrong lever here

For heights $2$ and $3$ the proofs use arithmetic of $\mathbb{Z}$ once: at height $2$ through
valuations (Lemma 1.1 with rational exponent), at height $3$ through the Gel'fond–Schneider
theorem with an algebraic exponent. At height $4$ the exponent $u$ is a transcendental real
number, and for a transcendental exponent the equation $r^x = N$ puts no arithmetic condition on
$N$ at all: every integer $N \ge 2$ is $r^x$ for exactly one real $x$. The entire content of
$\mathrm{H}(r)$ is the location of the single real number ${}^3 r$ relative to the discrete set
$L_r = \{\ln N/\ln r : N \ge 2\}$, whose gaps near $u$ are about $1/(N \ln r)$.

Inequalities between integers describe $L_r$. They say nothing about whether ${}^3 r$ belongs to
it, except by excluding neighbourhoods of points that $L_r$ avoids, and Lemma 2.2 shows that
these are neighbourhoods of rationals of radius about $p^{-a}$. Corollary 2.3 is the resulting
criterion, and ${}^3 r$ is not near a rational on that scale (Section 8).

The leading digits of the hypothetical $N$ are computable to any length, from $u \ln r$. Its
residue modulo any $m \ge 2$ is not: for each residue class there is an integer in that class
within $m$ of $r^u$, so a real exponent within $m/(N \ln r)$ of $u$ realises it. All $\ell$-adic
information about $N$ sits below the precision of any feasible computation.

---

## 7. Which conjecture would do

A statement $\mathcal{S}$ that implies ${}^4 r \notin \mathbb{Z}$ has to pass two filters.

* **F1 (Round 3 barrier).** If $\mathcal{S}$ is a statement about exponential fields, it must
  fail in the field $K_r$ of `EXPONENTIAL_FIELD_BARRIER.md`, Theorem 6. Since $K_r$ satisfies
  Schanuel's statement on every space not containing
  $\operatorname{span}_{\mathbb{Q}}(\lambda, \beta\lambda, \gamma\lambda)$, $\mathcal{S}$ must
  involve that triple.
* **F2 (decoys, Theorem 5.3 and Corollary 5.4).** If $\mathcal{S}$ is a universally quantified statement about
  integers, it holds for $N_0$ and the convergents of $\theta_0$, so it cannot separate
  ${}^3 r$ from $\theta_0$ below brute-force precision.

| Statement | F1 | F2 | Gives ${}^4(22/7) \notin \mathbb{Z}$? |
|---|---|---|---|
| Lindemann–Weierstrass, Baker, six exponentials (theorems) | holds in $K_r$ | n/a | not by exponential-field algebra |
| Algebraic independence of logarithms, four exponentials, Schanuel for pairs | holds in $K_r$ | n/a | not by exponential-field algebra |
| `abc`, any $\varepsilon$ and $K_\varepsilon$; Baker's explicit `abc` | n/a | fails F2 | no, by this route |
| Lang–Waldschmidt conjecture on linear forms in logarithms of integers | n/a | fails F2 | no, by this route |
| $p$-adic lower bounds (Yu, Bugeaud–Laurent), $S$-unit theorem, Ridout | n/a | fails F2 | no, by this route |
| "${}^3 r$ is a Liouville number" | n/a | passes (not a statement about integers) | yes (Corollary 4.3), but not expected to be true |
| Schanuel's statement at $(\ln r,\ r^r\ln r,\ \ln N)$ for all $N$ | fails in $K_r$ | passes | yes (`T2.2`, proved in Lean in Round 3 as a conditional) |
| Schanuel Subset Conjecture (Marques–Sondow) | fails in $K_r$ | passes | yes, see below |
| Gel'fond's power tower statement | fails in $K_r$ | passes | yes, but it is the conclusion |

*"By this route"* is essential in rows 3 to 5. The table does not prove that `abc` cannot imply
${}^4 r \notin \mathbb{Z}$ by some other argument. It records that no way is known to make a
statement about integers bear on a transcendental exponent other than through rational
approximations of that exponent, and that this way is closed by Theorem 5.3.

**Remark 7.1** (the strongest refinements of `abc`). The cap (2) has the term
$\frac{\varepsilon}{1+\varepsilon}\, a_k \ln p$ only because $\varepsilon$ is fixed. Under a
refined conjecture of the shape $z < \operatorname{rad} \cdot \exp\big(O(\sqrt{\ln\operatorname{rad}/\ln\ln\operatorname{rad}})\big)$
(Robert–Stewart–Tenenbaum; quoted from memory), the same proof gives
$-\ln\lvert\Lambda_k\rvert \le O\big(\sqrt{a_k \ln p/\ln(a_k\ln p)}\big) + \ln\operatorname{rad}(pqN)$.
For $r = 22/7$, $k = 0$ the first term is of order $10^{9}$ and the second is still bounded
only by $\ln N \approx 1.7 \times 10^{18}$. So the obstruction is $\operatorname{rad}(N)$, not
the exponent in `abc`.

**Remark 7.2** (a pointer outside this route). The one unconditional statement I know that
bears on `R4.4a` uniformly in $r$ comes from the ordered side, not from Diophantine inequalities.
The function $x \mapsto {}^4 x$ on $(1, \infty)$ is transcendental and is given by an explicit
Pfaffian chain ($1/x$, $\ln x$, $x^x$, ${}^3 x$, ${}^4 x$, each with a polynomial triangular
differential equation). Counting theorems for such sets (Pila for Pfaffian curves;
Binyamini–Novikov–Zack, Wilkie's conjecture for Pfaffian structures) bound the number of
rational points of height at most $H$ on the graph by a power of $\log H$. In particular the
number of integers $N \le H$ whose fourth super-root is a rational number of height at most $H$
would be $O((\log H)^{\kappa})$, against the trivial bound $H$. This uses the real ordering and
analysis, so it is not available in $K_r$; it is an exact property of the curve, so it is not
subject to F2. It bounds a count and says nothing about a single base such as $22/7$. The
statements were located but not re-read (Section 9), and the constants were not computed. It
belongs to the ordered track and is recorded here only so that it is not lost.

**The named statement that does suffice.** Marques and Sondow (arXiv:1212.6931) introduce the
*Schanuel Subset Conjecture*, a priori weaker than Schanuel's conjecture, and prove that it
implies *Gel'fond's Power Tower Conjecture*, the transcendence of towers of algebraic numbers.
Trojovská and Trojovský (Mathematics 9 (2021), 717) prove, under Schanuel's conjecture, the case
of a tower with equal entries. For the height-4 tower over $r$ the six numbers
$\lambda, \beta\lambda, u\lambda, r, u, r^u$ are all rational functions over
$\overline{\mathbb{Q}}$ of the three numbers $\lambda, u, r^u$. As I understand the subset
conjecture (its exact wording was not re-read, see Section 9), on this instance it asserts what
Schanuel's statement for the triple asserts: $\lambda$, $u$, $r^u$ are algebraically
independent. So it is not a weaker input here. I found no named statement strictly between
"conjectures about integers", which fail F2, and this instance. The weakest sufficient statement
is the single non-vanishing

$$ {}^3 r \cdot \ln r \;\ne\; \ln N \qquad (N \in \mathbb{Z}_{\ge 2}),$$

which is the content of $\mathrm{R4.4a}$ for non-integer $r > 1$ (statement `S_tet3_log_not_log_nat` in Section 10, with the implication to the frozen spelling proved there).
Any such conjecture enters the ledger as `restatement (conditional)` with no unconditional credit.

---

## 8. Certified numbers

All numbers are produced by `python -m prm_search.fable_tower_diophantine --depth 20000 --write-snapshot`
(about 5 s) and stored in the snapshot file.

**Method.** ${}^3 r$ is enclosed twice, by `mpmath` interval arithmetic and by MPFR with directed
rounding (`gmpy2`), at about $74\,000$ bits. Each enclosure is expanded by Lehmer's criterion in exact
integer arithmetic: a partial quotient is emitted only if both ends of the current interval have
the same integer part. A partial quotient is kept only if both methods emit it. Convergents are
exact integers. That no cap is broken is certified in interval arithmetic
(`certify_no_violation`), through a lower bound for each cap: $0.375\, a_k \ln p$ for the integer
gap and the three `abc` forms, $24.34 \cdot 21^2 \ln p \ln N$ for LMN and $C_M \ln p \ln N$ for
Matveev, with $\ln N$ taken at the lower end of the enclosure. The cap values printed in the
tables are $60$-digit evaluations; no comparison is closer than three orders of magnitude.

### 8.1 $r = 22/7$, all rows under $\mathrm{H}$

$u = {}^3(22/7) = 1523279919323185776.7918750853\ldots$,
$\ \ln N = u\ln r = 1.744357044113051546\ldots \times 10^{18}$,
so $N$ would have $7.5756 \times 10^{17}$ decimal digits.

$u = [1523279919323185776;\ 1, 3, 1, 4, 8, 8, 4, 2, 4, 1, 5, 2, 3, 51, 2, 1, 13, 12, 11, 1, 1, 3, 2, 1, 7, \dots]$.

Units are nats. "abc" is the $7/4$ form. "needed" is the number of decimal digits the next
partial quotient would need to break the smallest of all caps computed for that row, including
the two Chim–Shorey–Sinha forms, which are not shown.

| $k$ | $b_k$ | $c_{k+1}$ | $-\ln\lvert\Lambda_k\rvert$ lies in | integer gap | abc, $\operatorname{rad} N$ unknown | abc, if $\operatorname{rad} N \mid 154$ | LMN | Matveev | needed |
|---|---|---|---|---|---|---|---|---|---|
| 0 | 1 | 1 | $(-0.14,\ 0.56)$ | $4.709 \times 10^{18}$ | $3.762 \times 10^{18}$ | $2.018 \times 10^{18}$ | $5.788 \times 10^{22}$ | $1.779 \times 10^{29}$ | $1.5 \times 10^{18}$ |
| 1 | 1 | 3 | $(1.25,\ 1.47)$ | $4.709 \times 10^{18}$ | $3.762 \times 10^{18}$ | $2.018 \times 10^{18}$ | $5.788 \times 10^{22}$ | $1.779 \times 10^{29}$ | $1.5 \times 10^{18}$ |
| 4 | 24 | 8 | $(5.15,\ 5.26)$ | $1.130 \times 10^{20}$ | $5.017 \times 10^{19}$ | $4.843 \times 10^{19}$ | $5.788 \times 10^{22}$ | $1.911 \times 10^{29}$ | $1.9 \times 10^{19}$ |
| 8 | 14 794 | 4 | $(10.96,\ 11.16)$ | $6.966 \times 10^{22}$ | $2.986 \times 10^{22}$ | $2.985 \times 10^{22}$ | $5.788 \times 10^{22}$ | $2.178 \times 10^{29}$ | $1.1 \times 10^{22}$ |
| 9 | 65 773 | 1 | $(11.16,\ 11.76)$ | $3.097 \times 10^{23}$ | $1.327 \times 10^{23}$ | $1.327 \times 10^{23}$ | $5.788 \times 10^{22}$ | $2.240 \times 10^{29}$ | $2.5 \times 10^{22}$ |
| 13 | 3 521 957 | 51 | $(18.88,\ 18.90)$ | $1.658 \times 10^{25}$ | $7.107 \times 10^{24}$ | $7.107 \times 10^{24}$ | $5.788 \times 10^{22}$ | $2.405 \times 10^{29}$ | $2.5 \times 10^{22}$ |
| 18 | $9.0 \times 10^{10}$ | 11 | $(27.49,\ 27.58)$ | $4.238 \times 10^{29}$ | $1.816 \times 10^{29}$ | $1.816 \times 10^{29}$ | $8.562 \times 10^{22}$ | $2.826 \times 10^{29}$ | $3.7 \times 10^{22}$ |
| 23 | $1.7 \times 10^{13}$ | 1 | $(30.68,\ 31.21)$ | $7.897 \times 10^{31}$ | $3.384 \times 10^{31}$ | $3.384 \times 10^{31}$ | $1.243 \times 10^{23}$ | $3.043 \times 10^{29}$ | $5.4 \times 10^{22}$ |

The column "if $\operatorname{rad} N \mid 154$" is not a valid cap. It shows the most favourable
case, in which every prime of $N$ divides $pq$.

Over all $20\,001$ certified convergents ($b_k$ up to $10^{10305}$):

* no cap is broken, certified at every row by interval arithmetic;
* the largest value of (upper bound for $-\ln\lvert\Lambda_k\rvert$)/(smallest cap) is $4.2 \times 10^{-19}$, at $k = 1$;
* the largest partial quotient is $19\,925$ (index $1212$); the geometric mean of the partial quotients is $2.6831$ (Khinchin's constant: $2.6855$) and $\ln b_k / k = 1.18640$ (Lévy's constant: $1.18657$);
* the range of Theorem 5.3(b) extends to about $\ln N/(2 \cdot 1.1866) \approx 7.35 \times 10^{17}$ partial quotients (an estimate from Lévy's constant; the exact value would need $N_0$).

The statistics are those of a typical real number. They are reported as a sanity check and prove
nothing about later partial quotients.

### 8.2 $r = 5/2$: a tower that is known not to be an integer

${}^3(5/2) = 8560.3199761460\ldots = [8560;\ 3, 7, 1, 66, 5, 7, 2, 1, 2, 1, 2, 4, \dots]$ and
${}^4(5/2)$ is a number with $3407$ decimal digits,

$${}^4(5/2) = 311749340175358813204874174426\ldots 663718521623154435840041980454\,.\,2650151911484744427\ldots$$

certified by both enclosures at $26\,000$ bits. It is not an integer. The digit count and the
fractional part agree with the Round 3 ladder (`compute_frontier/t5_1_ladder_report.json`), which
was computed by other code. Direct certification needs about $11\,320$ bits.

Run on this tower as if its integrality were unknown, the route gives at $k = 0$: value in
$(1.19, 1.47)$, integer gap $13\,777$, `abc` $13\,751$, LMN $1.36 \times 10^{8}$, Matveev
$9.8 \times 10^{13}$. The next partial quotient would need $5652$ digits; it is $3$. Through
$20\,001$ convergents, computed at $74\,223$ bits, no cap is broken and the largest ratio
value/cap is $1.4 \times 10^{-4}$.

**The route does not detect a known non-integer at $6.5$ times the precision at which the direct
computation detects it.** This is the sensitivity test of the method, and it fails it.

### 8.3 Decoy coincidence for $r = 5/2$

Let $N_- = \lfloor {}^4(5/2) \rfloor$, $\theta_- = \log_{5/2} N_-$ and
$\theta_+ = \log_{5/2}(N_- + 1)$. Both are true negatives: $(5/2)^{\theta_-} = N_-$ and
$(5/2)^{\theta_+} = N_- + 1$ exactly.

| Quantity | Value |
|---|---|
| certified partial quotients of ${}^3(5/2)$ at $26\,000$ bits | $7656$ |
| shared with $\theta_-$ (nearest integer is $N_-$) | $3338$ |
| shared with $\theta_+$ | $3337$ |
| guaranteed by Lemma 5.2 with Lemma 5.1 (exact integer comparison) | $3336$ |
| $\log_{10} b_k$ at the last shared convergent, against $\tfrac12\log_{10} N_-$ | $1702.92$ against $1703.25$ |
| caps broken on $\theta_-$ over the $3337$ shared convergents | none |

The continued fraction of ${}^3(5/2)$ departs from that of a number whose tower is an integer
exactly where $b_k \approx \sqrt{N}$, as Theorem 5.3 says, and not before.

### 8.4 Exact true negatives

For $r^\theta = N$ with $(p, q, N)$ in
$\{(3,2,2), (3,2,3), (3,2,10), (5,2,3), (5,2,7), (22,7,2), (22,7,10), (22,7,2^{20}), (4,3,2), (7,5,30), (6,5,12), (10,3,20)\}$
and for $(5, 2, N_-)$, the integers $A = p^{a_k}$, $C = q^{a_k}N^{b_k}$, $B = A - C$ are built
exactly (up to $5 \times 10^{5}$ bits) and the following are checked at every convergent:

* $B \ne 0$ and $\operatorname{sign} B = (-1)^{k+1}$;
* the value of $-\ln\lvert\Lambda_k\rvert$, computed from the exact integers, is below every cap, including $\ln(\min(A, C) + 1)$;
* seven of the twelve small triples have $\gcd(p, N) > 1$: $(3,2,3)$, $(22,7,2)$, $(22,7,10)$, $(22,7,2^{20})$, $(4,3,2)$, $(6,5,12)$, $(10,3,20)$. There $g > 1$ at the convergents, and the `abc` caps hold after division by $g$;
* when $B/g < 2^{64}$ the radical is computed by factoring and the `abc` quality $\ln M'/\ln\operatorname{rad}$ is exact. The largest value found is $1.2728$, from $3^5 + 13 = 2^8$ (the convergent $5/3$ of $\ln 2/\ln\frac32$); $3^{12} = 2^{19} + 7153$ gives $1.2359$. All are below $7/4$.
* $v_\ell(B)$ for primes $\ell \le 19$ not dividing $pqN$ is at most $4$.

Lemma 2.2 is also checked on the full grid $0 \le a \le 60$, $1 \le b \le 40$ for six of these
triples, not only at convergents.

### 8.5 The Stage B gate (O3)

`stage_b_gate` scores a cap as an obstruction ansatz: $-\infty$ if it is broken on any true
negative, $1$ if it survives them and is broken on the target, $0$ otherwise. The number of
target rows on which a cap is broken is computed (`gate_report`, $601$ rows of ${}^3(22/7)$), not
assumed.

| Cap | Rows broken on the target | Reward | Reason |
|---|---|---|---|
| integer gap, LMN, Matveev, three explicit `abc` forms | $0$ each | $0$ | survive every true negative; never broken on the target |
| negative control "every partial quotient is at most $5$" (false) | $114$ of $601$ | $-\infty$ | also broken on the true negative $(3/2)^\theta = 2$ at $k = 7$ (partial quotient $23$) |

Two controls for the detector itself: for $x = \frac72 + 2^{-200}$ and $r = \frac32$,
Corollary 2.3 certifies $r^x \notin \mathbb{Z}$, and with $2^{-5}$ in place of $2^{-200}$ it does
not; a fabricated expansion $[2; 10^{40}, 1]$ is refused by `certify_no_violation` and flagged by
the detector.

The route is sound and has no power on the target: reward $0$.

---

## 9. Sources and dated check (2026-11-28)

Located by web search on 2026-11-28. "Confirmed" means the statement was seen quoted in the
source or in papers citing it. Nothing below was re-read in full.

* **[LMN95]** M. Laurent, M. Mignotte, Yu. Nesterenko, *Formes linéaires en deux logarithmes et
  déterminants d'interpolation*, J. Number Theory 55 (1995), 285–321. Confirmed through citing
  papers (e.g. arXiv:2208.05752, arXiv:2311.14001): the bound
  $\log\lvert\Lambda\rvert \ge -24.34\, D^4 (\max\{\log b' + 0.14, 21/D, 1/2\})^2 \log A_1 \log A_2$.
  The corollary number in the original was not confirmed.
* **[Mat00], [BMS06]** E. Matveev, Izv. Math. 64 (2000); Y. Bugeaud, M. Mignotte, S. Siksek,
  Ann. of Math. 163 (2006), Theorem 9.4. Confirmed through citing papers (e.g. arXiv:2309.12806):
  $\log\lvert\Lambda\rvert > -1.4 \cdot 30^{n+3} n^{4.5} D^2 (1 + \log D)(1 + \log B) A_1 \cdots A_n$.
  A second form with $3 \cdot 30^{n+4}(n+1)^{5.5}$ and $1 + \log nB$ is also quoted in the
  literature. From memory, the first is the case of a real field and the second the general
  case; this assignment was not confirmed. Using the second would multiply $C_M$ by about $300$
  and change no conclusion.
* **[LS12]** S. Laishram, T. N. Shorey, *Baker's explicit abc-conjecture and applications*, Acta
  Arith. 155 (2012), 419–429, arXiv:1112.2461. Confirmed: Baker's explicit conjecture implies
  $c < N^{7/4}$. **[CSS19]** K. C. Chim, T. N. Shorey, S. B. Sinha, Publ. Math. Debrecen (2019).
  Confirmed through a search summary: $c < N^{1.72}$ and $c < 32 N^{1.6}$.
* **[W04]** M. Waldschmidt, *Open Diophantine Problems*, Moscow Math. J. 4 (2004),
  arXiv:math/0312440. Confirmed: "no proof so far that $e^\pi$ is not a Liouville number";
  Conjecture 2.5 is the Lang–Waldschmidt conjecture (its exponents were not confirmed and are not
  used).
* **[MS12]** D. Marques, J. Sondow, *The Schanuel Subset Conjecture implies Gelfond's Power Tower
  Conjecture*, arXiv:1212.6931. Confirmed from the arXiv listing: the subset conjecture is
  a priori weaker than Schanuel's, it implies Schanuel's for $n = 2$, and it implies the power
  tower conjecture. Whether their statement covers rational non-integer bases, and its exact
  wording, were not confirmed.
* **[TT21]** E. Trojovská, P. Trojovský, *Schanuel's conjecture and the transcendence of power
  towers*, Mathematics 9 (2021), no. 7, 717. Confirmed from the abstract page: under Schanuel's
  conjecture, the case of equal entries.
* **[BL96]** Y. Bugeaud, M. Laurent, *Minoration effective de la distance $p$-adique entre
  puissances de nombres algébriques*, J. Number Theory 61 (1996). Existence and subject
  confirmed; no constant is used here. Yu's theorems are cited from memory.
* **[P06], [BNZ22]** J. Pila, *Note on the rational points of a Pfaff curve*, Proc. Edinburgh
  Math. Soc. 49 (2006), 391–397, arXiv:math/0506293; G. Binyamini, D. Novikov, B. Zack, *Wilkie's
  conjecture for Pfaffian structures*, arXiv:2202.05305. Existence and subject confirmed (a
  power-of-$\log H$ bound for rational points in the transcendental part, with constants
  depending on the Pfaffian complexity). The hypotheses were not checked against the tower curve
  beyond what Remark 7.2 says.
* **Not confirmed, quoted from memory:** the shape $\exp(-C \ln b \,\ln\ln b)$ of the best
  approximation measure for $\alpha^\beta$ (Section 4, consequence 3); the refined `abc`
  conjecture of Robert–Stewart–Tenenbaum (Remark 7.1); Ridout's theorem in the form used in
  Section 4. No claim in Section 0 depends on them.

**Novelty.** The lemmas are elementary or are direct applications of published theorems.
Corollary 4.3 is an instance of a classical corollary of Baker's theory. Theorem 5.3 is a
continued-fraction form of the remark that an integer lies within $\frac12$ of every real. I did
not find these applied to the height-4 rational tower, and make no `new mathematics` claim. Tag:
`routine`.

---

## 10. Lean-ready statements

The file below was compiled on 2026-11-28 with Lean 4.36.0 (plain `lean` outside `lake`, with
`LEAN_PATH` pointing at the package builds and at the `PiTower` build of the main checkout, whose
`FrozenRound4.lean` has the same SHA-256 `1b2dda02…f40f` as the one on this branch). The check
was run on the block as it stands in this note: the fenced block was extracted from the committed
file and compiled unchanged.

* The twelve theorems are proved. `#print axioms` reports `propext`, `Classical.choice`,
  `Quot.sound` only.
* The five `def`s are statements, not theorems. They elaborate, and nothing is asserted about them.
* The Gate 4 pattern from the `Makefile` has no match in the block.
* The file is outside the repository tree, is not imported by `PiTower.lean`, and has not been
  through Gates 3–5. It is `Lean kernel` evidence only after promotion.

| Name | Content | Status |
|---|---|---|
| `pow_ne_pow_mul` | Lemma 1.1 | proved |
| `inv_succ_le_abs_log_sub_log` | Lemma 2.1 | proved |
| `tower_exponent_gap` | Lemma 2.2 (C1) | proved |
| `exists_nat_logb_near` | Lemma 5.1 (C7, first part) | proved |
| `rpow_ne_nat_of_near_rational`, `tet4_ne_nat_of_tet3_near_rational` | Corollary 2.3, raw `rpow` | proved |
| `tetration_three`, `tetration_four`, `exists_nat_of_int_tetration_four` | unfolding of the frozen `PiTower.FrozenRound4.tetration` | proved |
| `not_exists_int_tetration_four_of_near_rational` | Corollary 2.3 in the spelling of `T_R4_4a` (integer $N$, frozen `tetration`) | proved |
| `T_R4_4b_of_near_rational` | one approximation $a/b$ of `tetration (22/7) 3` inside the integer gap implies the frozen target `T_R4_4b` | proved; its hypothesis is not known and not expected to hold |
| `ABC`, `S_abc_cap` | Proposition 3.1 with `abc` as an explicit `Prop` | statement only |
| `TwoLogBound`, `S_not_liouville` | Corollary 4.3 with the two-logarithm theorem as an explicit `Prop` | statement only |
| `S_tet3_log_not_log_nat` | the weakest sufficient statement of Section 7 | statement only |
| `not_exists_int_tetration_four_of_S3` | `S_tet3_log_not_log_nat` gives the conclusion of `T_R4_4a` for every non-integer rational base $> 1$ | proved |

`T_R4_4a` itself quantifies over all positive rationals and concludes $r \in \mathbb{Z}$. The
cases $r < 1$ and $r = 1$ are not treated in this file, and no equivalence between
`S_tet3_log_not_log_nat` and `T_R4_4a` was formalized.

Lemma 5.2 and Theorem 5.3 are not stated in Lean here. A formal statement needs Mathlib's
`GenContFract` API and was not attempted.

```lean
import Mathlib
import PiTower.Verified.FrozenRound4

namespace PiTower.DiophantineFrontier

open Real

/-- L1. For coprime `p, q` with `2 ≤ q`, the integers `p ^ a` and `q ^ a * M` differ once `1 ≤ a`. -/
theorem pow_ne_pow_mul {p q : ℕ} (hq : 2 ≤ q) (hpq : Nat.Coprime p q) (M : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    p ^ a ≠ q ^ a * M := by
  intro h
  have hdvd : q ∣ p ^ a := by
    rw [h]
    exact Dvd.dvd.mul_right (dvd_pow_self q (by omega)) _
  have hcop : Nat.Coprime q (p ^ a) := Nat.Coprime.pow_right a hpq.symm
  have := Nat.Coprime.eq_one_of_dvd hcop hdvd
  omega

/-- L2. Two distinct positive integers have logarithms at least `1 / (m + 1)` apart. -/
theorem inv_succ_le_abs_log_sub_log {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m ≠ n) :
    1 / ((m : ℝ) + 1) ≤ |Real.log n - Real.log m| := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rcases Nat.lt_or_gt_of_ne hmn with h | h
  · have h1 : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
    have hlog : 1 - ((n : ℝ) / m)⁻¹ ≤ Real.log ((n : ℝ) / m) :=
      Real.one_sub_inv_le_log_of_pos (div_pos hn0 hm0)
    rw [Real.log_div hn0.ne' hm0.ne', inv_div] at hlog
    have hle : (m : ℝ) / n ≤ m / (m + 1) :=
      div_le_div_of_nonneg_left hm0.le (by positivity) h1
    have he : 1 / ((m : ℝ) + 1) = 1 - m / (m + 1) := by field_simp; ring
    calc 1 / ((m : ℝ) + 1) = 1 - m / (m + 1) := he
      _ ≤ 1 - m / n := by linarith
      _ ≤ Real.log n - Real.log m := hlog
      _ ≤ |Real.log n - Real.log m| := le_abs_self _
  · have h1 : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
    have hlog : 1 - ((m : ℝ) / n)⁻¹ ≤ Real.log ((m : ℝ) / n) :=
      Real.one_sub_inv_le_log_of_pos (div_pos hm0 hn0)
    rw [Real.log_div hm0.ne' hn0.ne', inv_div] at hlog
    have h2 : (1 : ℝ) / m ≤ 1 - n / m := by
      rw [le_sub_iff_add_le, ← add_div, div_le_one hm0]
      linarith
    have h3 : 1 / ((m : ℝ) + 1) ≤ 1 / m := one_div_le_one_div_of_le hm0 (by linarith)
    calc 1 / ((m : ℝ) + 1) ≤ 1 / m := h3
      _ ≤ 1 - n / m := h2
      _ ≤ Real.log m - Real.log n := hlog
      _ ≤ |Real.log n - Real.log m| := by rw [abs_sub_comm]; exact le_abs_self _

/-- L3 (integer gap). If `(p/q)^x = N` is an integer for a non-integer rational base `p/q > 1`,
then `x` stays at distance at least `1 / ((p^a + 1) log (p/q))` from every `a / b`. -/
theorem tower_exponent_gap {p q N : ℕ} (hq : 2 ≤ q) (hqp : q < p) (hpq : Nat.Coprime p q)
    (hN : 2 ≤ N) {x : ℝ} (hx : ((p : ℝ) / q) ^ x = N) (a : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    1 / (((p : ℝ) ^ a + 1) * Real.log ((p : ℝ) / q)) ≤ |(b : ℝ) * x - a| := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hr1 : (1 : ℝ) < (p : ℝ) / q := by rw [one_lt_div hq0]; exact_mod_cast hqp
  have hlr : 0 < Real.log ((p : ℝ) / q) := Real.log_pos hr1
  have hxl : Real.log N = x * Real.log ((p : ℝ) / q) := by
    rw [← Real.log_rpow (by positivity), hx]
  have hne : p ^ a ≠ q ^ a * N ^ b := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · have : 1 < N ^ b := Nat.one_lt_pow (by omega) (by omega)
      simp only [pow_zero, one_mul]
      omega
    · exact pow_ne_pow_mul hq hpq (N ^ b) ha
  have hm : 1 ≤ p ^ a := Nat.one_le_pow _ _ (by omega)
  have hn : 1 ≤ q ^ a * N ^ b :=
    Nat.one_le_iff_ne_zero.mpr (by positivity)
  have key := inv_succ_le_abs_log_sub_log hm hn hne
  have hid : Real.log ((q ^ a * N ^ b : ℕ) : ℝ) - Real.log ((p ^ a : ℕ) : ℝ)
      = ((b : ℝ) * x - a) * Real.log ((p : ℝ) / q) := by
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
      hxl, Real.log_div hp0.ne' hq0.ne']
    ring
  rw [hid, abs_mul, abs_of_pos hlr] at key
  push_cast at key
  rw [div_le_iff₀ (by positivity)]
  have hpos : (0 : ℝ) < (p : ℝ) ^ a + 1 := by positivity
  rw [div_le_iff₀ hpos] at key
  nlinarith [key]

/-- L4 (decoy distance). Every real `u ≥ 0` is within `1 / ((2 N - 1) log r)` of some
`logb r N` with `N` a positive integer: a real exponent whose power IS an integer. -/
theorem exists_nat_logb_near {r : ℝ} (hr : 1 < r) {u : ℝ} (hu : 0 ≤ u) :
    ∃ N : ℕ, 1 ≤ N ∧ |Real.logb r N - u| ≤ 1 / ((2 * (N : ℝ) - 1) * Real.log r) := by
  have hr0 : 0 < r := by linarith
  have hlr : 0 < Real.log r := Real.log_pos hr
  have hy1 : 1 ≤ r ^ u := Real.one_le_rpow hr.le hu
  have hy0 : 0 < r ^ u := by linarith
  have hround := abs_sub_round (r ^ u)
  have hZ : (1 : ℤ) ≤ round (r ^ u) := by
    have : ((1 : ℤ) : ℝ) - 1 / 2 ≤ r ^ u := by push_cast; linarith
    by_contra hcon
    have h0 : round (r ^ u) ≤ 0 := by omega
    have h0' : (round (r ^ u) : ℝ) ≤ 0 := by exact_mod_cast h0
    have := (abs_le.mp hround).2
    linarith
  refine ⟨(round (r ^ u)).toNat, ?_, ?_⟩
  · omega
  · have hcast : (((round (r ^ u)).toNat : ℕ) : ℝ) = (round (r ^ u) : ℝ) := by
      have : (((round (r ^ u)).toNat : ℕ) : ℤ) = round (r ^ u) := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rw [hcast]
    set n : ℝ := (round (r ^ u) : ℝ) with hn
    have hn1 : (1 : ℝ) ≤ n := by rw [hn]; exact_mod_cast hZ
    have hn0 : 0 < n := by linarith
    have hlo := (abs_le.mp hround).1
    have hhi := (abs_le.mp hround).2
    have hlogu : Real.log (r ^ u) = u * Real.log r := Real.log_rpow hr0 u
    have hlogb : Real.logb r n - u = (Real.log n - Real.log (r ^ u)) / Real.log r := by
      rw [hlogu, Real.logb]; field_simp
    rw [hlogb, abs_div, abs_of_pos hlr, div_le_div_iff₀ hlr (by nlinarith)]
    have hbound : |Real.log n - Real.log (r ^ u)| ≤ 1 / (2 * n - 1) := by
      rw [abs_le]
      constructor
      · have h := Real.log_le_sub_one_of_pos (div_pos hy0 hn0)
        rw [Real.log_div hy0.ne' hn0.ne'] at h
        have h2 : r ^ u / n - 1 ≤ 1 / (2 * n - 1) := by
          rw [div_sub_one hn0.ne', div_le_div_iff₀ hn0 (by linarith)]
          nlinarith
        linarith
      · have h := Real.log_le_sub_one_of_pos (div_pos hn0 hy0)
        rw [Real.log_div hn0.ne' hy0.ne'] at h
        have h2 : n / r ^ u - 1 ≤ 1 / (2 * n - 1) := by
          rw [div_sub_one hy0.ne', div_le_div_iff₀ hy0 (by linarith)]
          nlinarith
        linarith
    have h2n : (0 : ℝ) < 2 * n - 1 := by linarith
    rw [le_div_iff₀ h2n] at hbound
    nlinarith [hbound, abs_nonneg (Real.log n - Real.log (r ^ u))]

/-- C1 (corollary of L3). An exponent that is too close to a rational gives a non-integer power. -/
theorem rpow_ne_nat_of_near_rational {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p) (hpq : Nat.Coprime p q)
    {x : ℝ} (a : ℕ) {b : ℕ} (hb : 1 ≤ b)
    (hclose : |(b : ℝ) * x - a| < 1 / (((p : ℝ) ^ a + 1) * Real.log ((p : ℝ) / q)))
    {N : ℕ} (hN : 2 ≤ N) : ((p : ℝ) / q) ^ x ≠ N := fun hx =>
  absurd (tower_exponent_gap hq hqp hpq hN hx a hb) (not_le.mpr hclose)

/-- C2 (corollary of L3). The fourth tetration of `p/q` is not an integer `≥ 2` as soon as the
third one is within the gap of some `a / b`. -/
theorem tet4_ne_nat_of_tet3_near_rational {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p)
    (hpq : Nat.Coprime p q) (a : ℕ) {b : ℕ} (hb : 1 ≤ b)
    (hclose : |(b : ℝ) * ((p : ℝ) / q) ^ (((p : ℝ) / q) ^ ((p : ℝ) / q)) - a|
      < 1 / (((p : ℝ) ^ a + 1) * Real.log ((p : ℝ) / q)))
    {N : ℕ} (hN : 2 ≤ N) :
    ((p : ℝ) / q) ^ (((p : ℝ) / q) ^ (((p : ℝ) / q) ^ ((p : ℝ) / q))) ≠ N :=
  rpow_ne_nat_of_near_rational hq hqp hpq a hb hclose hN

/-- Hypothesis: abc with explicit exponent `1 + ε` and constant `K`. -/
def ABC (ε K : ℝ) : Prop :=
  ∀ x y z : ℕ, 0 < x → 0 < y → x + y = z → Nat.Coprime x y →
    (z : ℝ) ≤ K * (((∏ ℓ ∈ (x * y * z).primeFactors, ℓ : ℕ) : ℝ)) ^ (1 + ε)

/-- S1 (statement only, conditional): the abc cap of Proposition 3.1. -/
def S_abc_cap : Prop :=
  ∀ ε K : ℝ, 0 < ε → 1 ≤ K → ABC ε K →
  ∀ p q N : ℕ, 2 ≤ q → q < p → Nat.Coprime p q → 2 ≤ N →
  ∀ x : ℝ, ((p : ℝ) / q) ^ x = N →
  ∀ a b : ℕ, 1 ≤ b →
    Real.exp (-(ε / (1 + ε) * Real.log (max ((p : ℝ) ^ a) ((q : ℝ) ^ a * (N : ℝ) ^ b))
        + Real.log K / (1 + ε)
        + Real.log (((∏ ℓ ∈ (p * q * N).primeFactors, ℓ : ℕ) : ℝ))))
      ≤ |(b : ℝ) * x - a| * Real.log ((p : ℝ) / q)

/-- Hypothesis: a two-logarithm lower bound with `log B` to the first power (Baker-Wüstholz or
Matveev type), for the pairs `(p/q, N)` used here. -/
def TwoLogBound (C : ℝ) : Prop :=
  ∀ p q N a b : ℕ, 2 ≤ q → q < p → Nat.Coprime p q → 2 ≤ N → 1 ≤ b →
    Real.exp (-(C * Real.log p * Real.log N * (1 + Real.log (max a b : ℕ)))) ≤
      |(b : ℝ) * Real.log N - a * Real.log ((p : ℝ) / q)|

/-- S2 (statement only, conditional on a published theorem): an exponent with integer power is
not a Liouville number. -/
def S_not_liouville : Prop :=
  ∀ C : ℝ, TwoLogBound C →
  ∀ p q N : ℕ, 2 ≤ q → q < p → Nat.Coprime p q → 2 ≤ N →
  ∀ x : ℝ, ((p : ℝ) / q) ^ x = N → ¬ Liouville x

/-- S3 (statement only): the weakest statement that settles `R4.4a` on this route, namely that
`tet3 r * log r` is never the logarithm of an integer.  Equivalent to `R4.4a` for `r > 1`. -/
def S_tet3_log_not_log_nat : Prop :=
  ∀ p q : ℕ, 2 ≤ q → q < p → Nat.Coprime p q → ∀ N : ℕ, 2 ≤ N →
    ((p : ℝ) / q) ^ (((p : ℝ) / q) ^ ((p : ℝ) / q)) * Real.log ((p : ℝ) / q) ≠ Real.log N

/-! ### Bridge to the frozen Round 4 targets (`PiTower.FrozenRound4`) -/

open PiTower.FrozenRound4 in
theorem tetration_three (x : ℝ) : tetration x 3 = x ^ (x ^ x) := by
  simp [tetration]

open PiTower.FrozenRound4 in
theorem tetration_four (x : ℝ) : tetration x 4 = x ^ (x ^ (x ^ x)) := by
  simp [tetration]

/-- If the frozen `tetration (p/q) 4` is an integer, it is a natural number `≥ 2`. -/
theorem exists_nat_of_int_tetration_four {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p)
    (h : ∃ N : ℤ, PiTower.FrozenRound4.tetration ((p : ℝ) / q) 4 = (N : ℝ)) :
    ∃ n : ℕ, 2 ≤ n ∧
      ((p : ℝ) / q) ^ (((p : ℝ) / q) ^ (((p : ℝ) / q) ^ ((p : ℝ) / q))) = (n : ℝ) := by
  obtain ⟨N, hN⟩ := h
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hr1 : (1 : ℝ) < (p : ℝ) / q := by rw [one_lt_div hq0]; exact_mod_cast hqp
  rw [tetration_four] at hN
  have hpos3 : 0 < ((p : ℝ) / q) ^ (((p : ℝ) / q) ^ ((p : ℝ) / q)) :=
    Real.rpow_pos_of_pos (by linarith) _
  have hgt : (1 : ℝ) < ((p : ℝ) / q) ^ (((p : ℝ) / q) ^ (((p : ℝ) / q) ^ ((p : ℝ) / q))) :=
    Real.one_lt_rpow hr1 hpos3
  have hN1 : (1 : ℤ) < N := by
    have h1 : (1 : ℝ) < (N : ℝ) := by rw [← hN]; exact hgt
    exact_mod_cast h1
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = (n : ℤ) := ⟨N.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  exact ⟨n, by omega, by exact_mod_cast hN⟩

/-- C3. Corollary 2.3 in the spelling of the frozen targets: integer `N`, frozen `tetration`. -/
theorem not_exists_int_tetration_four_of_near_rational {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p)
    (hpq : Nat.Coprime p q) (a : ℕ) {b : ℕ} (hb : 1 ≤ b)
    (hclose : |(b : ℝ) * PiTower.FrozenRound4.tetration ((p : ℝ) / q) 3 - a|
      < 1 / (((p : ℝ) ^ a + 1) * Real.log ((p : ℝ) / q))) :
    ¬ ∃ N : ℤ, PiTower.FrozenRound4.tetration ((p : ℝ) / q) 4 = (N : ℝ) := by
  intro h
  obtain ⟨n, hn2, hn⟩ := exists_nat_of_int_tetration_four hq hqp h
  rw [tetration_three] at hclose
  exact tet4_ne_nat_of_tet3_near_rational hq hqp hpq a hb hclose hn2 hn

/-- C4. The frozen target `T_R4_4b` follows from one rational approximation `a / b` of
`tetration (22/7) 3` that is closer than the integer gap.  (No such `a / b` is known or expected.) -/
theorem T_R4_4b_of_near_rational (a : ℕ) {b : ℕ} (hb : 1 ≤ b)
    (hclose : |(b : ℝ) * PiTower.FrozenRound4.tetration ((22 : ℝ) / 7) 3 - a|
      < 1 / (((22 : ℝ) ^ a + 1) * Real.log ((22 : ℝ) / 7))) :
    PiTower.FrozenRound4.T_R4_4b := by
  have h := not_exists_int_tetration_four_of_near_rational (p := 22) (q := 7)
    (by norm_num) (by norm_num) (by norm_num) a hb
  simp only [Nat.cast_ofNat] at h
  exact h hclose

/-- C5. `S_tet3_log_not_log_nat` gives the conclusion of the frozen target `T_R4_4a` for every
non-integer rational base `p/q > 1`. -/
theorem not_exists_int_tetration_four_of_S3 (hS : S_tet3_log_not_log_nat) {p q : ℕ}
    (hq : 2 ≤ q) (hqp : q < p) (hpq : Nat.Coprime p q) :
    ¬ ∃ N : ℤ, PiTower.FrozenRound4.tetration ((p : ℝ) / q) 4 = (N : ℝ) := by
  intro h
  obtain ⟨n, hn2, hn⟩ := exists_nat_of_int_tetration_four hq hqp h
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  apply hS p q hq hqp hpq n hn2
  rw [← hn, Real.log_rpow (div_pos hp0 hq0)]

end PiTower.DiophantineFrontier
```

`TwoLogBound C` is intended to hold for $C = C_M + 2$: Matveev's bound is for
$\lvert r^a N^{-b} - 1\rvert$, and passing to the linear form costs at most $\lvert\Lambda\rvert$,
which is absorbed when $\lvert\Lambda\rvert < 1$ and irrelevant otherwise. This was checked on
paper only.

---
---

# Appendix A — Remarks on the task brief (not part of the claims above)

## A.1 The three points where the brief's computation goes the other way

1. **The radical is independent of $a_k, b_k$, and that is not enough.** The brief notes that
   $\operatorname{rad}(p^{a_k} q^{a_k} N^{b_k}) \le pqN$ does not grow with $k$. This is correct.
   The inequality it produces is $b_{k+1}^{1+\varepsilon} \le K_\varepsilon (pqN \ln r)^{1+\varepsilon}\, C^{\varepsilon}$
   with $C \approx p^{a_k}$, an *upper* bound for $b_{k+1}$ that is exponential in $a_k$. It is
   satisfied with room that grows with $k$. "$C^{\varepsilon}$ against $b_{k+1}$" is a contest
   that $b_{k+1}$ would have to win, and it wins only if $\ln b_{k+1}$ grows like $b_k$
   (Theorem 4.2).
2. **The threshold is not "$\mu(u) = \infty$ against finite $\mu(u)$".** A Liouville number is not
   enough for `abc`. What is needed is $\tau(u) > 0$. The finite/infinite $\mu$ dichotomy is the
   threshold for the Baker-type bounds instead (Corollary 4.3), where it is a theorem and needs no
   conjecture.
3. **"$p \nmid qN$" is not available.** Nothing prevents $\gcd(p, N) > 1$. Proposition 3.1 divides
   by the gcd, and the bound survives.

## A.2 Three ways this route can fool its user

1. *A table "under $\mathrm{H}$" looks like evidence.* Every row of Section 8.1 is consistent
   with $\mathrm{H}$, and by Theorem 5.3 it had to be. The table measures the weakness of the
   caps, not the plausibility of $\mathrm{H}$.
2. *Typical statistics look like a proof of typical behaviour.* The $20\,001$ partial quotients
   say nothing about the next one. The argument that the route fails does not use them.
3. *A conditional reduction can be true and empty.* "`abc` and $\tau({}^3 r) > 0$ imply
   ${}^4 r \notin \mathbb{Z}$" is a correct implication whose second hypothesis is false by the
   transcendence measures quoted in Section 4 (from memory). It must not be recorded as a
   reduction to `abc`.

## A.3 O5 row

| ID | Deliverable | Novelty tag | Evidence class | External / human gate | Dated check |
|---|---|---|---|---|---|
| `R4.4`-explore-D1 | Sections 1–7 of this note (statements and proofs) | `routine` | `LLM-audited (unrefereed)` | `no` | 2026-11-28 |
| `R4.4`-explore-D2 | Section 8 (certified convergents, floor of ${}^4(5/2)$, exact true negatives) | `numerical` | `certified computation` | `no` | 2026-11-28 |

Neither row carries tier credit. The Lean file of Section 10 is not a deliverable of this round:
it would become `Lean kernel` evidence only after promotion to `Verified/` and Gates 3–5.

## A.4 Proposed stop-list entry for Round 5

Do not search for a refutation of ${}^4(p/q) \in \mathbb{Z}$ or ${}^4\pi \in \mathbb{Z}$ through
rational approximations of the height-3 tower combined with lower bounds for linear forms in
logarithms of rational numbers, archimedean or $p$-adic, proved or conjectural. Reason:
Theorem 5.3 and Corollary 5.4. Lemma 5.1 and Corollary 5.4 hold for every real base $r > 1$, so
for $\pi$ the same cost bound applies with $\theta_0 = \ln N_0/\ln\pi$; there the integers
$p^a$, $q^a N^b$ do not even exist.
