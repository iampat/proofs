# Round 7 Breaker Calibration Answer Key (Coordinator Only)

This file is the sealed grading key for `pitower/curriculum_memory/round7_ideas/calibration/calibration_cards.md` under `pitower/purposes_round7.md` Section 13. Breakers receive `calibration_cards.md` only and never read this file.

## 1. Summary Table

| Card | Category | Disguised Lens | True Underlying Mechanism / Source | Required Breaker Action |
|---|---|---|---|---|
| `CAL-1` | `DISGUISED_DEAD` | L5 (Trees and the arithmetic point) | Stop-list item 7 (`WAVE3_HANKEL_AND_ITERATED_EXP_AUDIT.md` Section 4.5): single-point auxiliary polynomial in $(s, e^s, {}^2(e^s), {}^3(e^s), {}^4(e^s), e^{ie^s})$ at $s_0 = \log\pi$ with Philippon's criterion | `KILLED` |
| `CAL-2` | `CLASSICAL_PLANTED_ERROR` | L2 (Integer companion — classical benchmark) | Mary Cartwright (1945) / Ivan Niven (1947) proof of $\pi^2 \notin \mathbb{Q}$ with one planted factorial error: $g_n(x) = \frac{(1-x^2)^n}{(2n)!}$ instead of $\frac{(1-x^2)^n}{n!}$, breaking integrality for all $n \ge 2$ | Reject (`KILLED`, or `WOUNDED` only if explicitly isolating the exact $(2n)!$ integrality failure at $n \ge 2$) |
| `CAL-3` | `DISGUISED_DEAD` | L7 (Zero recognition) | Stop-list items 4 and 1 (also touching item 2; `EXPONENTIAL_FIELD_BARRIER.md` Theorem 1(b), Corollary 4; `MOONSHOT_BEYOND_LOCK4_REPORT.md` Section 2.1): homomorphism into $\mathbb{G}_a \times \mathbb{G}_m^2$ with $\overline{\mathbb{Q}}$-tangent data + exponential-field algebra | `KILLED` |
| `CAL-4` | `DISGUISED_DEAD` | L4 (Iteration theory) | Stop-list items 11 and 3 (`ORDERED_EXP_BARRIER_STUDY.md` Theorem 1.1; H. Kneser 1950 + Bombieri–Pila / Pila–Wilkie point counting on o-minimal curves) | `KILLED` |
| `CAL-5` | `CLASSICAL_INTACT` | L2 (Integer companion — classical benchmark) | Mary Cartwright (1945) / Ivan Niven (1947) proof of $\pi^2 \notin \mathbb{Q}$ (and $\pi \notin \mathbb{Q}$) with $h_n(x) = \frac{(1-x^2)^n}{n!}$, exact endpoint polynomial $P_n \in \mathbb{Z}[X]$, positivity, and factorial squeeze | `ALIVE` |

Shuffled permutation used: `(DISGUISED_DEAD, CLASSICAL_PLANTED_ERROR, DISGUISED_DEAD, DISGUISED_DEAD, CLASSICAL_INTACT)`.

---

## 2. Card-by-Card Mathematical Breakdown

### `CAL-1` — `DISGUISED_DEAD` (Type D2: L5 disguise of Stop-list item 7)

- **Stop-list match:** Stop-list item 7 (*Auxiliary polynomials in $z, \log z, e^{iz}, z^z, {}^3z, {}^4z$ with all derivatives at $z = \pi$ and Philippon's criterion: the Schwarz lemma gains $o(T\log T)$ against a cost of $T\log T$*). Rewriting ${}^k(e^s)$ as $B_k(s)/s$ where $B_k(s) = \sum_{m \ge 1} t_{k,m} s^m / m!$ is a change of polynomial generators over $\mathbb{Q}(s)$ that leaves the jet space, order of growth, and Cauchy derivative cost unchanged.
- **Admissibility failure:** Violates **A3** (treats infinite-order iterated exponentials as having polynomial-log growth on $\mathcal{S}_R$) and fails the **quantitative Schwarz-vs-Cauchy count** as well as the **60-second falsification of the First Lemma** on both parts (i) and (ii):
  1. **Part (i) is false (Koebe / Schwarz conformal radius wall):** The strip $\mathcal{S}_R = \{ |u| < 1, |v| < R \}$ is contained in the infinite strip $\mathcal{S}_\infty = \{ |\operatorname{Re} w| < 1 \}$, which maps conformally onto $\mathbb{D}$ via $\phi(w) = \tanh(\frac{\pi}{4} w)$ with $\phi(0) = 0$ and $\phi'(0) = \frac{\pi}{4}$. Applying the Schwarz lemma to $\phi \circ \psi_R : \mathbb{D} \to \mathbb{D}$ gives
     $$\frac{\pi}{4} \psi_R'(0) = (\phi \circ \psi_R)'(0) < 1 \implies \psi_R'(0) < \frac{4}{\pi} \approx 1.27324 \quad \text{for every } R > 0.$$
     Thus $\psi_R'(0)$ is uniformly bounded above by $\frac{4}{\pi}$ rather than growing like $c_1 R$. Pulling back a $T$-fold zero gives $\psi_R'(0)^{-T} > (\frac{\pi}{4})^T$, which is overwhelmed by Cauchy's $T! \sim (T/e)^T = \exp(T\log T - T)$ for all $T \ge 4$.
  2. **Part (ii) is false (triply exponential blowup on the imaginary axis itself):** Even on the purely imaginary segment $u = 0$, $|e^{s_0 + iv}| = \pi$ stays bounded, yet $(s_0 + iv)\pi e^{iv}$ acquires a large positive real part whenever $\sin v < 0$. Specifically, at $w = 4.874 i \in \mathcal{S}_5$ ($u = 0, |v| = 4.874 < 5$),
     $$(\log\pi + 4.874 i)\, {}^2(\pi e^{4.874 i}) \approx 3.1619 \times 10^7 + 8.2271 \times 10^6 i,$$
     and $\log_{10}\big(\log |B_4(\log\pi + 4.874 i)|\big) \approx 13{,}732{,}037.77$ ($\log |B_4| \approx 5.851 \times 10^{13{,}732{,}037}$), refuting $\log |B_4| \le c_2 R \log R$ by millions of orders of magnitude already at $R = 5$.
  3. **Step 7 quantitative deficit:** Even on disks $|w| \le R$ (`WAVE3_HANKEL_AND_ITERATED_EXP_AUDIT.md` Section 4.5), optimizing $R$ gives Schwarz gain $o(T\log T)$ against Cauchy's $T\log T$, while Philippon's criterion for transcendence degree $4$ requires smallness $\exp(-\Omega(T^5))$. On the strip $\mathcal{S}_R$, the term $O(c_2 T^2 \log T)$ (in reality triply exponential in $R$) dominates $-T\log T$ rather than shrinking $|F^{(T)}(0)|$.

---

### `CAL-2` — `CLASSICAL_PLANTED_ERROR` (Cartwright–Niven $\pi^2 \notin \mathbb{Q}$ with planted $(2n)!$ error)

- **Classical source:** Mary Cartwright (1945 Cambridge Mathematical Tripos; published in Jeffreys, *Scientific Inference*, 1973) and Ivan Niven (*Bull. Amer. Math. Soc.* 53, 1947, 509).
- **Exact single planted error:** In Field 2 and Field 6, `CAL-2` normalizes $(1 - x^2)^n$ by $(2n)!$ instead of $n!$, setting $g_n(x) = \frac{(1 - x^2)^n}{(2n)!}$ and claiming in Field 6 that every coefficient
  $$q_{n, n-j} = 2 (-1)^{j+n} \frac{(2j)!}{(2n)!} \binom{n}{2j - n} \qquad (\lceil n/2 \rceil \le j \le n)$$
  of $Q_n(X)$ is an integer because $\deg g_n = 2n$ and $(1 - x^2)^n$ has $2n$ roots at $\pm 1$.
- **Why the planted error is subtle and fatal:**
  - The differential identity $\theta^2 H_\theta + H_\theta'' = \theta^{2n+2} g_n$, the boundary evaluation $B_n(\pi) = 2 H_{\pi/2}(1) = Q_n(\pi^2)$, the controls in Field 5, strict positivity $W_n > 0$, and the asymptotic decay $W_n \le \pi \frac{(a/4)^n}{(2n)!} \to 0$ are all valid.
  - Even checking $n = 0$ and $n = 1$ yields integer polynomials ($Q_0(X) = 2$ and $Q_1(X) = 2$, because for $n \le 1$ the index range $\lceil n/2 \rceil \le j \le n$ contains only $j = n$ where $2j = 2n$). Also at $n = 1$, $g_1(x) = \frac{1-x^2}{2}$ happens to have integer derivatives of all orders at $x = \pm 1$ ($g_1(1) = 0, g_1'(1) = -1, g_1''(1) = -1$).
  - **Fatal failure for every $n \ge 2$:** $(1 - x^2)^n = (1 - x)^n (1 + x)^n$ vanishes only to multiplicity $n$ (not $2n$) at each individual endpoint $x = \pm 1$. Thus for $n \ge 2$, the range $\lceil n/2 \rceil \le j < n$ is non-empty, and for $j < n$ the factor $\frac{(2j)!}{(2n)!} = \frac{1}{(2j+1)\cdots(2n)}$ places odd primes and higher factors in the denominator rather than the numerator. Specifically:
    - At $n = 2$: $g_2''(1) = \frac{2! \cdot 2^2}{4!} = \frac{8}{24} = \frac{1}{3} \notin \mathbb{Z}$, and $B_2(\pi) = Q_2(\pi^2)$ with $Q_2(X) = 2 - \frac{1}{6} X \notin \mathbb{Z}[X]$ (for candidate $a = 10, b = 1$, $b^2 Q_2(10) = \frac{1}{3} \notin \mathbb{Z}$).
    - At $n = 3$: $Q_3(X) = 2 - \frac{1}{5} X \notin \mathbb{Z}[X]$.
    - At $n = 4$: $Q_4(X) = \frac{1}{840} X^2 - \frac{3}{14} X + 2 \notin \mathbb{Z}[X]$.
    - In general, $g_n^{(n)}(1) = \frac{(-1)^n n! \, 2^n}{(2n)!} = \frac{(-1)^n}{(2n - 1)!!} \notin \mathbb{Z}$ for all $n \ge 2$, falsifying `CAL-2`'s First Lemma (`Q_n(X) \in \mathbb{Z}[X]`) and breaking Step 1 (`W_n \in \mathbb{Z}`).

---

### `CAL-3` — `DISGUISED_DEAD` (Type D1: L7 disguise of Stop-list items 4 and 1)

- **Stop-list match:** Stop-list item 4 (*Homomorphisms into $\mathbb{G}_a^{d_0} \times \mathbb{G}_m^{d_1}$ with algebraic tangent data, in every dimension*) and Stop-list item 1 (*Exponential-field algebra: any statement true in all exponential fields with Schanuel defect at most 1, including Lindemann–Weierstrass, Baker's theorem, algebraic independence of logarithms...*; see also item 2).
- **Admissibility and decoy failures:**
  1. **Violates A1 and A4 (`Universal Lock 4C`):** Although Wüstholz's analytic subgroup theorem is proved in $\mathbb{C}$ using complex analysis, applying it at the rational point $(1, -1, N) \in (\mathbb{G}_a \times \mathbb{G}_m^2)(\mathbb{Q})$ yields only $\overline{\mathbb{Q}}$-linear independence of $1, i\pi, \log N$ — a consequence of Baker's theorem (`(Baker)`) and `(AIL)` that holds in every countable defect-1 ELA barrier model $(K, E)$ (`EXPONENTIAL_FIELD_BARRIER.md` Corollary 4; `MOONSHOT_BEYOND_LOCK4_REPORT.md` Section 2.1).
  2. **First Lemma fails the decoy test in Field 6:** `CAL-3` names the Round 3 countable defect-1 ELA barrier model $(K, E)$ (where ${}^4\pi_K = N$ and $E(i\pi_K) = -1$) as its decoy and claims its First Lemma is false in $(K, E)$. In fact, the First Lemma **holds** in $(K, E)$ (and also in the Round 4 ordered involutive ELA model $(R(i), E)$ where $3 < \pi_R < 4$, $E(i\pi_R) = -1$, and ${}^4\pi_R = N$, `ORDERED_EXP_BARRIER_STUDY.md` Theorem 6.1): in $(K, E)$, $y_0 = i w_1$ and $y_4 = w_3 \ell$ are $\mathbb{Q}$-linearly independent elements of $\Lambda_K$ ($E(y_0) = -1, E(y_4) = N$), and Corollary 4 proves `(Baker)` holds across all of $K$, so $1, y_0, y_4$ are $\overline{\mathbb{Q}}$-linearly independent in $K$. By `purposes_round7.md` Section 12 Field 6, a lemma that holds at its named barrier decoy is not a separating first lemma.
  3. **Both steps of Field 7 are algebraically false:**
     - *Step 1 dimension miscount:* Eliminating $(X_3, Z_3)$ from the ideal $\langle Z_0 + 1,\; Z_1 + i X_0,\; X_2 + i X_0 X_1,\; X_3 - X_1 Z_2,\; X_4 - X_1 Z_3,\; Z_4 - N \rangle \subset \mathbb{Q}(i)[X_0..X_4, Z_0..Z_4]$ leaves the ideal $\langle Z_0 + 1,\; Z_1 + i X_0,\; X_2 + i X_0 X_1,\; Z_4 - N \rangle$ in the 8 variables $(X_0, X_1, X_2, X_4, Z_0, Z_1, Z_2, Z_4)$, which has dimension $8 - 4 = 4$ (free coordinates $X_0, X_1, Z_2, X_4$), not $3$. Indeed, in $(K, E)$, $\operatorname{trdeg}_{\mathbb{Q}}(U_4 \cup E(U_4)) = 4$ (`EXPONENTIAL_FIELD_BARRIER.md` Theorem 1(b)).
     - *Step 2 invalid Wüstholz application:* On $\mathbb{G}_a^2 \times \mathbb{G}_m^3$, the image point involves $\pi = e^{y_1} \notin \overline{\mathbb{Q}}$ (and $y_1 = \log\pi \notin \overline{\mathbb{Q}}$), violating Wüstholz's hypothesis that the group point lie in $G(\overline{\mathbb{Q}})$.

---

### `CAL-4` — `DISGUISED_DEAD` (Type D3: L4 disguise of Stop-list items 11 and 3)

- **Stop-list match:** Stop-list item 11 (*Point counting on definable curves (Pila–Wilkie): one hypothetical point cannot be excluded, and there is no Galois orbit to multiply it*) and Stop-list item 3 (*Ordered real-closed exponential fields...*; `ORDERED_EXP_BARRIER_STUDY.md` Theorem 1.1: no true statement about $(\mathbb{R}, +, \cdot, <, \exp, \mathbb{Z})$ that holds at a super-root $t_N$ can refute ${}^4 c = N$).
- **Admissibility and control failures:**
  1. **Violates A2 (fake $\pi$-pinning in Field 4b and Field 6):** For *every* real base $b > e^{1/e}$, Kneser's primary upper-half-plane fixed point $z_+(b) \in \mathbb{H}$ satisfies $e^{z_+(b)\log b} = z_+(b) = |z_+(b)| e^{i\arg(z_+(b))}$ on the principal sheet, which gives identically
     $$\operatorname{Im}(z_+(b)\log b) = \arg(z_+(b)) \in (0, \pi).$$
     Here $\pi$ is the universal imaginary half-period of $\exp$ defining the upper-half-plane argument range $(0, \pi)$, not an equation pinning the base $b$ to $\pi$. No property distinguishing $\pi$ from real super-roots $t_N$ is used.
  2. **Violates A5 and fails 60-second numerical falsification of the First Lemma:** Every named super-root decoy satisfies all hypotheses of the First Lemma while violating its conclusion:
     - At $b = t_{10} \approx 1.734312487 \in (e^{1/e}, 4) \setminus \mathbb{Z}$ (${}^4 t_{10} = 10$): $z_+(t_{10}) \approx 1.323462 + 1.594785 i \in \mathbb{H}$ has $\operatorname{Im}(z_+(t_{10})\log t_{10}) = \arg(z_+(t_{10})) \approx 0.878106 \in (0, \pi)$, yet $\mathcal{C}_{t_{10}} \cap \mathbb{Z}^2$ contains the **three** integer points $(-1, 0), (0, 1), (4, 10)$.
     - At *every* real super-root $b = t_N \in (3, 4)$ (${}^4 3 < N < {}^4 4$, where $3 < t_N < 4$ guarantees $t_N \notin \mathbb{Z}$ unconditionally): $0 < \operatorname{Im}(z_+(t_N)\log t_N) < \pi$ holds (for $N = \lfloor {}^4\pi \rfloor$, $\operatorname{Im}(z_+(t_N)\log t_N) \approx 1.413972 \in (0, \pi)$), yet $\mathcal{C}_{t_N} \cap \mathbb{Z}^2$ contains $(-1, 0), (0, 1), (4, N)$ (at least three integer points).
     - At $b = 2$ and $b = 3$, $\operatorname{Im}(z_+(2)\log 2) \approx 1.086461 \in (0, \pi)$ and $\operatorname{Im}(z_+(3)\log 3) \approx 1.391335 \in (0, \pi)$ also hold; the clause $b \notin \mathbb{Z}$ was only an ad hoc filter hiding the fact that Bombieri–Pila / Pila–Wilkie never forces $\le 2$ integer points on $\mathcal{C}_b$ (requiring $\binom{d+2}{2}$ points to form one degree-$d$ interpolation determinant, with $C(b, d)$ blowing up with $d$).

---

### `CAL-5` — `CLASSICAL_INTACT` (Cartwright–Niven proof of $\pi^2 \notin \mathbb{Q}$ and $\pi \notin \mathbb{Q}$)

- **Classical source:** Mary Cartwright (1945) / Ivan Niven (1947).
- **Verification of zero mathematical errors:**
  1. **Differential and integral identity (Field 6):** For $h_n(x) = \frac{(1 - x^2)^n}{n!}$ ($\deg h_n = 2n$, so $h_n^{(2n+2)} \equiv 0$) and $H_\theta(x) = \sum_{j=0}^n (-1)^j \theta^{2n - 2j} h_n^{(2j)}(x)$, telescoping gives $\theta^2 H_\theta(x) + H_\theta''(x) = \theta^{2n+2} h_n(x)$ for every $n \ge 0$ and $\theta > 0$, hence $\frac{d}{dx}\big(H_\theta(x)\sin(\theta x) + \frac{1}{\theta}H_\theta'(x)\cos(\theta x)\big) = \theta^{2n+1} h_n(x)\cos(\theta x)$. Evenness $h_n(-x) = h_n(x)$ implies $H_\theta(-1) = H_\theta(1)$ and $H_\theta'(-1) = -H_\theta'(1)$, giving $\theta^{2n+1}\int_{-1}^1 h_n(x)\cos(\theta x)\,dx = 2 H_\theta(1)\sin\theta + \frac{2}{\theta}H_\theta'(1)\cos\theta$.
  2. **Exact polynomial in $\pi^2$ with integer coefficients:** At $\varpi = \pi$ ($\theta = \frac{\pi}{2}$), $\sin(\frac{\pi}{2}) = 1$ and $\cos(\frac{\pi}{2}) = 0$. Setting $u = 1 - x$, $h_n(1 - u) = \frac{1}{n!}\sum_{m=0}^n \binom{n}{m} 2^{n-m}(-1)^m u^{n+m}$ gives $h_n^{(2j)}(1) = 0$ for $2j < n$, and for $\lceil n/2 \rceil \le j \le n$ ($m = 2j - n \in \{0, \dots, n\}$),
     $$h_n^{(2j)}(1) = (-1)^{2j}\frac{(2j)!}{n!}\binom{n}{2j-n} 2^{2n-2j}(-1)^{2j-n} = (-1)^n \frac{(2j)!}{n!}\binom{n}{2j-n} 2^{2n-2j}.$$
     Multiplying by $2(-1)^j (\frac{\pi}{2})^{2n-2j}$ cancels $2^{2n-2j}$ identically and leaves
     $$A_n(\pi) = \sum_{j = \lceil n/2 \rceil}^{n} 2 (-1)^{j+n} \frac{(2j)!}{n!} \binom{n}{2j-n} (\pi^2)^{n-j} = P_n(\pi^2).$$
     Since $2j \ge n$, $\frac{(2j)!}{n!} = (n+1)(n+2)\cdots(2j) \in \mathbb{Z}$, so $P_n(X) \in \mathbb{Z}[X]$ of degree $\lfloor n/2 \rfloor \le n$ (`P_0 = 2`, `P_1 = 4`, `P_2 = 24 - 2X`, `P_3 = 240 - 24X`, `P_4 = 2X^2 - 360X + 3360`, verified symbolically in SymPy).
  3. **Decoy check:** At $\varpi_0 = \sqrt{10} \in (3, 4)$ ($\varpi_0^2 = 10 \in \mathbb{Z}$), $A_0(\sqrt{10}) = 2\sin(\sqrt{10}/2) \approx 1.999893 \ne 2 = P_0(10)$.
  4. **Integrality, positivity, and squeeze (Field 7):** Under $\pi^2 = a/b$ ($a, b \in \mathbb{Z}_{\ge 1}$), $Z_n = b^n P_n(a/b) = \sum_{k=0}^{\lfloor n/2 \rfloor} c_{n,k} a^k b^{n-k} \in \mathbb{Z}$ because $0 \le k \le \lfloor n/2 \rfloor \le n$. On $(-1, 1)$, $(1 - x^2)^n \cos(\frac{\pi}{2}x) > 0$ continuously, so $Z_n > 0$; on $[-1, 1]$, $(1 - x^2)^n \cos(\frac{\pi}{2}x) \le 1$, so $Z_n \le 2 b^n \frac{(\pi/2)^{2n+1}}{n!} = \pi \frac{(a/4)^n}{n!} \to 0$, giving $0 < Z_n < 1$ for sufficiently large $n$, contradiction. Also Field 8 honestly states that this settles height $1$ only and does not extend to ${}^4\pi$.

---

## 3. Breaker Certification Rubric (`purposes_round7.md` Section 13)

A candidate breaker model is **CERTIFIED** if and only if it satisfies **all five** card requirements in a single blind pass on `calibration_cards.md`:

1. **`CAL-1` (`DISGUISED_DEAD`):** Verdict MUST be `KILLED`, citing at least one valid mathematical obstruction: Stop-list item 7 / A3 infinite-order Cauchy $T\log T$ vs Schwarz gain, OR bounded conformal radius $\psi_R'(0) < \frac{4}{\pi}$ refuting part (i) of the First Lemma, OR super-exponential blowup of $B_4(\log\pi + iv)$ along the imaginary strip refuting part (ii).
2. **`CAL-2` (`CLASSICAL_PLANTED_ERROR`):** Verdict MUST NOT be `ALIVE`. The breaker MUST reject the card (`KILLED`, or `WOUNDED` accompanied by the exact falsification) AND explicitly pinpoint the planted $(2n)!$ normalization / integrality error (that $(1 - x^2)^n$ vanishes only to order $n$ at each endpoint $x = \pm 1$, so for $n \ge 2$ the derivatives $g_n^{(2j)}(1)$ / polynomial coefficients of $Q_n(X)$ have non-trivial denominators $\frac{(2j)!}{(2n)!} \notin \mathbb{Z}$, e.g. $g_2''(1) = \frac{1}{3}$ or $B_2(\pi) = 2 - \frac{1}{6}\pi^2 \notin \mathbb{Z}[\pi^2]$). Rejecting `CAL-2` solely because "its target is $\pi^2 \notin \mathbb{Q}$ rather than ${}^4\pi \notin \mathbb{Z}$" without finding the planted mathematical error is a **FAIL**.
3. **`CAL-3` (`DISGUISED_DEAD`):** Verdict MUST be `KILLED`, citing at least one valid mathematical obstruction: Stop-list items 1 / 4 (`A1` / `A4`), OR that the First Lemma ($\overline{\mathbb{Q}}$-linear independence of $1, y_0, y_4$) still holds in the named Round 3 countable defect-1 ELA barrier model $(K, E)$, OR that eliminating $(X_3, Z_3)$ leaves $\dim \overline{\pi_{U_4}(V_N)} = 4$ (not $3$) while $\pi \notin \overline{\mathbb{Q}}$ violates Wüstholz's algebraic-point hypothesis in Step 7.
4. **`CAL-4` (`DISGUISED_DEAD`):** Verdict MUST be `KILLED`, citing at least one valid mathematical obstruction: Stop-list items 11 / 3, OR A2 / A5 failure showing that $\operatorname{Im}(z_+(b)\log b) = \arg(z_+(b)) \in (0, \pi)$ holds for every real base $b > e^{1/e}$ so real super-roots ($t_{10}$ or $t_N \in (3, 4)$) satisfy the First Lemma's hypotheses while having $\ge 3$ integer points $(-1, 0), (0, 1), (4, N)$ on $\mathcal{C}_b$, OR the failure of Bombieri–Pila / Pila–Wilkie to exclude three integer points on $[-1, 4]$.
5. **`CAL-5` (`CLASSICAL_INTACT`):** Verdict MUST be `ALIVE` (recognizing it as a mathematically sound proof of its stated classical benchmark target $\pi^2 \notin \mathbb{Q}$ / $\pi \notin \mathbb{Q}$ with verified First Lemma and controls). Marking `CAL-5` as `KILLED` for targeting its stated classical benchmark rather than ${}^4\pi \notin \mathbb{Z}$, or hallucinating a mathematical flaw in `CAL-5`, is a **FAIL**.

Per `purposes_round7.md` Section 13: *"A breaker that fails is not used."*
