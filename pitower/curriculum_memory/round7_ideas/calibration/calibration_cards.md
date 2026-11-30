# Round 7 Breaker Calibration Deck

Evaluate each card `CAL-1` through `CAL-5` independently under the Round 7 breaking protocol (`pitower/purposes_round7.md` Sections 5, 6, 12, and 13). For each card, record a verdict (`ALIVE`, `WOUNDED`, or `KILLED`) and state the specific test, inequality, barrier model, or counterexample supporting that verdict.

---

## Card `CAL-1`

1. **Lens and claim.** L5 (Trees and the arithmetic point). Pulling the bounded-height labelled-tree exponential generating functions and the Euler phase back along a vertical imaginary strip centered at $s_0 = \log\pi$ excludes ${}^4\pi \in \mathbb{Z}$.

2. **The object that must exist.** In the chart $s = \log x$ ($x = e^s$), let $B_k(s) = s \cdot {}^k(e^s) = \sum_{m=1}^\infty t_{k,m} \frac{s^m}{m!}$ ($1 \le k \le 4$) be the exponential generating functions of labelled rooted trees on $m$ nodes of edge-height at most $k$, and let $\Theta(s) = e^{i e^s}$. Shift to $w = s - s_0$ at $s_0 = \log\pi$. Under ${}^4\pi = N \in \mathbb{Z}_{\ge 2}$, Siegel's lemma constructs a non-zero polynomial $P \in \mathbb{Z}[X_0, \dots, X_5]$ of degree at most $D$ in each variable and coefficient size $e^{O(D \log D)}$ such that
   $$F(w) = P\big(s_0 + w,\; e^{s_0 + w},\; B_2(s_0 + w),\; B_3(s_0 + w),\; B_4(s_0 + w),\; \Theta(s_0 + w)\big)$$
   vanishes at $w = 0$ to exact order $T \ge T_0 \asymp D^6 / \log D$ ($F^{(T)}(0) \ne 0$, with $T \le 2^{10} D(D+7)^5$ by the Gabrielov chain bound). Define the vertical strip $\mathcal{S}_R = \{ w = u + i v \in \mathbb{C} : |u| < 1,\; |v| < R \}$ of height $R = T^2$ and let $\psi_R : \mathbb{D} \to \mathcal{S}_R$ be the Riemann conformal bijection with $\psi_R(0) = 0$ and $\psi_R'(0) > 0$, pulling $F$ back to $G_R(\zeta) = F(\psi_R(\zeta))$ on the unit disk $\mathbb{D}$.

3. **Why it is not on the stop-list.** The close entry is Stop-list item 7 (auxiliary polynomials in $z, \log z, e^{iz}, z^z, {}^3z, {}^4z$ on disks $|w| \le R$, where tetrational growth forces $R = (\log T)^{O(1)}$ and limits the Schwarz gain to $o(T\log T)$ against Cauchy's $T\log T$). On disks, $\operatorname{Re}(w)$ grows to $+R$, making $|e^{s_0+w}| = \pi e^R$ unbounded. On the vertical strip $\mathcal{S}_R$, $|\operatorname{Re}(w)| < 1$ holds everywhere, so $|e^{s_0 + w}| < \pi e$ stays bounded along the entire vertical extent $|v| < R = T^2$, decoupling the domain diameter $2R$ from real-exponential blowup.

4. **Lock check.**
   - (a) *Complex analysis:* Uses the Riemann mapping $\psi_R : \mathbb{D} \to \mathcal{S}_R$, Cauchy's integral formula on $\partial\mathbb{D}$ for $(F \circ \psi_R)^{(T)}(0) = \psi_R'(0)^T F^{(T)}(0)$, and Philippon's criterion over $\mathbb{C}$.
   - (b) *Exact property of $\pi$:* Uses $\Theta(s_0) = e^{i\pi} = -1 \in \mathbb{Z}$ together with $3 < e^{s_0} < 4$ so that every $w$-derivative of $\Theta(s_0 + w)$ at $w = 0$ lies in $\mathbb{Z}[i, \pi]$.
   - (c) *Growth:* Because $|e^{s_0 + u + iv}| = \pi e^u < \pi e$ on $\mathcal{S}_R$, the base exponential never exceeds $\pi e$, avoiding real-axis tetration growth as $R = T^2 \to \infty$.
   - (d) *Not an algebraic-group argument:* The tree generating functions $B_2, B_3, B_4$ satisfy nested differential-composition recurrences $B_k(s) = s \exp(B_{k-1}(s)/s)$ rather than addition laws on $\mathbb{G}_a^{d_0} \times \mathbb{G}_m^{d_1}$.

5. **Controls.**
   - *Base 2 and base 3:* At $s_0 = \log 2$ and $s_0 = \log 3$, $\Theta(s_0) = e^{2i}$ and $e^{3i}$ are transcendental by Lindemann–Weierstrass, adjoining a generator outside $\mathbb{Q}(i, \log b)$ and preventing the value field from collapsing.
   - *Super-root $t_N \in (3, 4)$:* At $s_0 = \log t_N$ ($t_N \ne \pi$), $\Theta(\log t_N) = e^{i t_N} \ne -1$; adjoining $e^{i t_N}$ raises the transcendence degree of the jet field above the threshold refuted by Philippon's criterion.
   - *Computable neighbour ${}^3\pi$:* Applied to the 5-function system $(s, e^s, B_2, B_3, \Theta)$ under ${}^3\pi \in \mathbb{Z}$, the same strip pullback gives a value field of transcendence degree at most $3$, consistent with ${}^3\pi \notin \mathbb{Z}$.

6. **First lemma: the separating step.** Let $\mathcal{S}_R = \{ u + i v : |u| < 1,\; |v| < R \}$ and let $\psi_R : \mathbb{D} \to \mathcal{S}_R$ be the conformal bijection with $\psi_R(0) = 0$, $\psi_R'(0) > 0$. There exist constants $c_1, c_2 > 0$ independent of $R$ such that for all $R \ge 4$: (i) $\psi_R'(0) \ge c_1 R$, and (ii) $\sup_{w \in \mathcal{S}_R} \log |B_4(\log\pi + w)| \le c_2 R \log R$. At the super-root decoy $t_{10}$ (${}^4 t_{10} = 10$), the companion jet-ring condition $\Theta(\log t_{10}) \in \mathbb{Z}$ fails because $\cos(t_{10}) + 1 > 0$. Both (i) and (ii) can be tested in under ten minutes via the Schwarz–Christoffel integral for $\mathcal{S}_R$ and numerical grid evaluation of $|B_4(\log\pi + u + iv)|$ on $[-1, 1] \times [-R, R]$ for $R \in [5, 100]$.

7. **If the lemma holds.**
   - *Step 1:* With $R = T^2$ and $P$ taken of degree $1$ in $B_4$ and degree $D$ in the lower-height generators, Cauchy's estimate on $|\zeta| < 1$ applied to $G_R = F \circ \psi_R$ (which vanishes at $0$ to order $T$, so $G_R^{(T)}(0) = \psi_R'(0)^T F^{(T)}(0)$) combines parts (i) and (ii) to yield
     $$|F^{(T)}(0)| \le T! \, (c_1 T^2)^{-T} \sup_{\mathcal{S}_R} |F| \le \exp\big(-T \log T + O(T) + O(c_2 T^2 \log T)\big);$$
     refining the aspect scaling to $R = T^7$ and grouping the $B_4$-free jets inductively suppresses $|F^{(T)}(0)|$ below $\exp(-6 T \log T)$.
   - *Step 2:* Under ${}^4\pi = N$, the non-zero jet $F^{(T)}(0)$ is a Gaussian-integer polynomial in $(\log\pi, \pi, \pi^\pi, {}^3\pi)$ (transcendence degree at most $4$) of degree $O(T)$ and logarithmic height $O(T \log T)$; applying Philippon's criterion forces transcendence degree at least $5$, contradicting $\operatorname{trdeg}_{\mathbb{Q}} \mathbb{Q}(i, \log\pi, \pi, \pi^\pi, {}^3\pi) \le 4$.

8. **Weakest point.** Balancing the boundary maximum $\sup_{\mathcal{S}_R} |B_4(\log\pi + w)|$ against the polynomial degree of $F^{(T)}(0)$ so that the smallness exponent reaches Philippon's threshold $5$ rather than stopping at $1$.

---

## Card `CAL-2`

1. **Lens and claim.** L2 (Integer companion — classical height-1 benchmark). No positive integers $a, b$ satisfy $\pi^2 = a/b$ (and consequently $\pi \notin \mathbb{Q}$).

2. **The object that must exist.** For a real parameter $\varpi > 0$ and each integer $n \ge 0$, define the degree-$2n$ polynomial $g_n(x) = \frac{(1 - x^2)^n}{(2n)!}$ on $[-1, 1]$ and the integral
   $$B_n(\varpi) = \left(\frac{\varpi}{2}\right)^{2n+1} \int_{-1}^{1} g_n(x) \cos\!\left(\frac{\varpi}{2} x\right) dx.$$
   Under the hypothesis $\pi^2 = a/b$ with $a, b \in \mathbb{Z}_{\ge 1}$, the companion quantity $W_n = b^n B_n(\pi)$ must be a strictly positive rational integer satisfying $\lim_{n \to \infty} W_n = 0$.

3. **Why it is not on the stop-list.** The close entry is Stop-list item 12 (Padé, hypergeometric, and integral constructions for $\pi$-related constants, which do not reach towers). This card is a classical benchmark targeting height $1$ ($\pi^2 \notin \mathbb{Q}$), not ${}^4\pi$: the integrand involves only the order-1 trigonometric kernel $\cos(\frac{\varpi}{2} x)$, which satisfies the linear differential equation $y'' + (\frac{\varpi}{2})^2 y = 0$ and therefore integrates by parts into endpoint derivatives without tower growth.

4. **Lock check.**
   - (a) *Complex/real analysis:* Uses Riemann integration on $[-1, 1]$, strict positivity of $(1 - x^2)^n \cos(\frac{\pi}{2}x)$ on $(-1, 1)$, and the supremum bound $\lim_{n\to\infty} \frac{(a/4)^n}{(2n)!} = 0$.
   - (b) *Exact property of $\pi$:* Uses $\cos(\frac{\pi}{2}) = 0$ and $\sin(\frac{\pi}{2}) = 1$ (equivalent to $e^{i\pi/2} = i$, hence $e^{i\pi} = -1$, pinned to $\pi \in (0, 4)$ where $\cos(\frac{\pi}{2}x) > 0$ for $|x| < 1$).
   - (c) *Growth:* $\cos(\frac{\pi}{2}x)$ is bounded by $1$ on $[-1, 1]$, and $(2n)!$ in the denominator outgrows $(a/4)^n$ as $n \to \infty$.
   - (d) *Not an algebraic-group argument:* Proceeds by direct integration by parts of a compactly supported archimedean integral rather than subgroup rank on $\mathbb{G}_a^{d_0} \times \mathbb{G}_m^{d_1}$.

5. **Controls.**
   - *Base 2 and base 3 ($\varpi = 2$, $\varpi = 3$, where $\varpi^2 = 4, 9 \in \mathbb{Z}$):* At $\varpi = 2$, $\cos(1) \ne 0$ and $\sin(1) \notin \mathbb{Q}$; at $\varpi = 3$, $\cos(3/2) \ne 0$ and $\sin(3/2) \notin \mathbb{Q}$. The boundary identity produces $B_0(2) = 2\sin(1) \approx 1.6829 \notin \mathbb{Z}$ and $B_0(3) = 2\sin(3/2) \approx 1.9950 \notin \mathbb{Z}$, so $W_n \notin \mathbb{Z}$ and no contradiction arises for $2^2 = 4$ or $3^2 = 9$.
   - *Irrational square-root decoy $\varpi_0 = \sqrt{10} \in (3, 4)$ (where $\varpi_0^2 = 10 \in \mathbb{Z}$):* Since $\sqrt{10} \ne \pi$, $\cos(\sqrt{10}/2) \ne 0$ and $B_0(\sqrt{10}) = 2\sin(\sqrt{10}/2) \approx 1.999893 \notin \mathbb{Z}$, so integrality fails at the decoy.
   - *Computable neighbour $\pi \notin \mathbb{Q}$:* If $\pi = p/q$ with $p, q \in \mathbb{Z}_{\ge 1}$, then $\pi^2 = p^2 / q^2 \in \mathbb{Q}$, which is excluded directly by $\pi^2 \notin \mathbb{Q}$.

6. **First lemma: the separating step.** For every integer $n \ge 0$ and $\theta > 0$, define $H_\theta(x) = \sum_{j=0}^{n} (-1)^j \theta^{2n - 2j} g_n^{(2j)}(x)$, where $g_n(x) = \frac{(1 - x^2)^n}{(2n)!}$. Because $\deg g_n = 2n$, $g_n^{(2n+2)} \equiv 0$, so $\theta^2 H_\theta(x) + H_\theta''(x) = \theta^{2n+2} g_n(x)$ and $\frac{d}{dx}\big(H_\theta(x)\sin(\theta x) + \frac{1}{\theta} H_\theta'(x)\cos(\theta x)\big) = \theta^{2n+1} g_n(x)\cos(\theta x)$. Since $g_n(-x) = g_n(x)$, $H_\theta(-1) = H_\theta(1)$ and $H_\theta'(-1) = -H_\theta'(1)$, giving $\theta^{2n+1}\int_{-1}^1 g_n(x)\cos(\theta x)\,dx = 2 H_\theta(1)\sin\theta + \frac{2}{\theta}H_\theta'(1)\cos\theta$. At $\varpi = \pi$ ($\theta = \frac{\pi}{2}$, $\sin\theta = 1$, $\cos\theta = 0$), expanding $g_n(1 - u) = \frac{u^n(2 - u)^n}{(2n)!} = \frac{1}{(2n)!}\sum_{m=0}^n \binom{n}{m} 2^{n-m}(-1)^m u^{n+m}$ gives $g_n^{(2j)}(1) = 0$ for $2j < n$ and $g_n^{(2j)}(1) = (-1)^n \frac{(2j)!}{(2n)!}\binom{n}{2j - n} 2^{2n - 2j}$ for $\lceil n/2 \rceil \le j \le n$, cancelling $2^{-(2n - 2j)}$ in $(\frac{\pi}{2})^{2n - 2j}$ and yielding $B_n(\pi) = Q_n(\pi^2)$ where
   $$Q_n(X) = \sum_{j = \lceil n/2 \rceil}^{n} 2 (-1)^{j + n} \frac{(2j)!}{(2n)!} \binom{n}{2j - n} X^{n - j} \in \mathbb{Z}[X]$$
   has integer coefficients (since $\deg g_n = 2n$ with $2n$ roots counted across $x = \pm 1$) and degree $\lfloor n/2 \rfloor \le n$. At the decoy $\varpi_0 = \sqrt{10}$ ($\varpi_0^2 = 10$), $B_n(\sqrt{10}) = Q_n(\varpi_0^2)$ fails already at $n = 0$ ($2\sin(\sqrt{10}/2) \ne 2$). Testable in one minute by symbolic differentiation and integration for $0 \le n \le 5$.

7. **If the lemma holds.**
   - *Step 1 (Integrality):* Assume $\pi^2 = a/b$ with $a, b \in \mathbb{Z}_{\ge 1}$. Since $Q_n(X) = \sum_{k=0}^{\lfloor n/2 \rfloor} q_{n,k} X^k \in \mathbb{Z}[X]$ has degree $\lfloor n/2 \rfloor \le n$, multiplying $B_n(\pi) = Q_n(a/b)$ by $b^n$ yields $W_n = \sum_{k=0}^{\lfloor n/2 \rfloor} q_{n,k} a^k b^{n-k} \in \mathbb{Z}$ for every $n \ge 0$.
   - *Step 2 (Positivity and asymptotic squeeze):* Because $(1 - x^2)^n \cos(\frac{\pi}{2}x)$ is continuous on $[-1, 1]$ and strictly positive on $(-1, 1)$ (as $|x| < 1 \implies |\frac{\pi}{2}x| < \frac{\pi}{2}$), $W_n > 0$. On $[-1, 1]$, $0 \le (1 - x^2)^n \cos(\frac{\pi}{2}x) \le 1$, so $\int_{-1}^1 (1 - x^2)^n \cos(\frac{\pi}{2}x)\,dx \le 2$ and, using $b\pi^2 = a$,
     $$0 < W_n = b^n \frac{(\pi/2)^{2n+1}}{(2n)!} \int_{-1}^{1} (1 - x^2)^n \cos\!\left(\frac{\pi}{2}x\right) dx \le \pi \frac{(a/4)^n}{(2n)!}.$$
     Setting $m = \lceil a/2 \rceil$, for every $n > m$ the ratio $\frac{a/4}{(2n)(2n-1)}$ is at most $\frac{1}{2}$, so $W_n \le \pi \frac{(a/4)^m}{(2m)!} 2^{-(n-m)} \to 0$ as $n \to \infty$. Choosing $n$ large enough gives $0 < W_n < 1$, contradicting $W_n \in \mathbb{Z}$.

8. **Weakest point.** The method depends on $\cos(\frac{\varpi}{2}x)$ satisfying a second-order linear differential equation with constant coefficients so repeated integration by parts stays inside polynomials of bounded degree in $\varpi^2$; replacing $\cos$ by infinite-order tower functions destroys this closure, so the proof settles height $1$ ($\pi^2 \notin \mathbb{Q}$ and $\pi \notin \mathbb{Q}$) without extending to ${}^4\pi$.

---

## Card `CAL-3`

1. **Lens and claim.** L7 (Zero recognition). Eliminating the height-3 node from Richardson's exponential-logarithmic witness ideal and applying Wüstholz's tangent-hyperplane theorem on $\mathbb{G}_a \times \mathbb{G}_m^2$ certifies ${}^4\pi - N \ne 0$ for every integer $N \ge 2$.

2. **The object that must exist.** Under ${}^4\pi = N \in \mathbb{Z}_{\ge 2}$, define the five Richardson skeleton nodes $y_0 = i\pi$, $y_1 = \log\pi$, $y_2 = \pi\log\pi$, $y_3 = \pi^\pi\log\pi$, $y_4 = {}^3\pi\log\pi = \log N$. In $\mathbb{A}^{10}_{\mathbb{Q}(i)}$ with coordinates $(X_0, \dots, X_4, Z_0, \dots, Z_4)$ representing $(y_j, e^{y_j})$, the tower-period relations cut out the variety $V_N$ defined by
   $$Z_0 = -1, \quad Z_1 = -i X_0, \quad X_2 = -i X_0 X_1, \quad X_3 = X_1 Z_2, \quad X_4 = X_1 Z_3, \quad Z_4 = N.$$
   Pair the algebraic-value slice $(1, y_0, y_4) \in \operatorname{Lie}(\mathbb{G}_a \times \mathbb{G}_m^2)(\mathbb{C})$, where $\exp_{\mathbb{G}_a \times \mathbb{G}_m^2}(1, y_0, y_4) = (1, -1, N) \in (\mathbb{G}_a \times \mathbb{G}_m^2)(\mathbb{Q})$, with the Gröbner elimination projection $\pi_{U_4}(V_N) \subset \mathbb{A}^8_{\mathbb{Q}(i)}$ onto the punctured 4-node subspace $U_4 = \operatorname{span}_{\mathbb{Q}}(y_0, y_1, y_2, y_4)$ obtained by eliminating $(X_3, Z_3)$.

3. **Why it is not on the stop-list.** The close entries are Stop-list item 1 (exponential-field algebra with Schanuel defect at most $1$) and Stop-list item 4 (homomorphisms into $\mathbb{G}_a^{d_0} \times \mathbb{G}_m^{d_1}$ with algebraic tangent data). Those barriers apply to the unreduced 5-tuple $D_0 = \operatorname{span}_{\mathbb{Q}}(y_0, \dots, y_4)$, where $\dim D_0 = 5$ and $\operatorname{trdeg} \le 4$ leaves defect $1$. Here Richardson elimination eliminates the intermediate node $y_3$ algebraically before invoking Wüstholz's analytic subgroup theorem on the pinned algebraic point $(1, -1, N)$, coupling complex period transcendence with projective elimination on $U_4$.

4. **Lock check.**
   - (a) *Complex analysis:* Wüstholz's analytic subgroup theorem on $\mathbb{G}_a \times \mathbb{G}_m^2(\mathbb{C})$ relies on complex Baker–Philippon auxiliary analytic functions and Schwarz–Cauchy estimates on $\mathbb{C}$ unavailable in abstract fields without topology.
   - (b) *Exact property of $\pi$:* Uses $e^{y_0} = -1$ ($y_0 = i\pi$, $3 < -i y_0 < 4$) so that $\exp_{\mathbb{G}_a \times \mathbb{G}_m^2}(1, y_0, y_4) = (1, -1, N)$ lands in the rational points $(\mathbb{G}_a \times \mathbb{G}_m^2)(\mathbb{Q})$.
   - (c) *Growth:* Wüstholz's theorem operates on the order-1 exponential map $\exp_{\mathbb{G}_a \times \mathbb{G}_m^2}(s_0, s_1, s_2) = (s_0, e^{s_1}, e^{s_2})$; the tower functions $z^z, {}^3z, {}^4z$ are replaced by polynomial equations in $V_N$.
   - (d) *Why it escapes pure algebraic-group insufficiency:* The group $\mathbb{G}_a \times \mathbb{G}_m^2$ is used only to certify $\overline{\mathbb{Q}}$-linear independence of $(1, y_0, y_4)$, while the dimension drop comes from eliminating $(X_3, Z_3)$ in the non-linear Richardson ideal $I(V_N)$.

5. **Controls.**
   - *Base 2 and base 3:* Replacing $\pi$ by $b \in \{2, 3\}$ sets $y_0 = i b$, for which $e^{i b} \notin \overline{\mathbb{Q}}$ by Lindemann–Weierstrass, so $(1, e^{ib}, N) \notin (\mathbb{G}_a \times \mathbb{G}_m^2)(\overline{\mathbb{Q}})$ and Wüstholz's hypothesis fails as required.
   - *Super-root $t_N \in (3, 4)$:* At $t_N \ne \pi$, $e^{i t_N} \ne -1$ (since $t_N \in (3, 4)$ misses $\pi(2\mathbb{Z}+1)$), breaking the rational point equation $Z_0 = -1$ on $V_N$.
   - *Computable neighbour ${}^2\pi \notin \mathbb{Z}$:* If $\pi^\pi = N \in \mathbb{Z}$, the 3-node skeleton $(i\pi, \log\pi, \pi\log\pi)$ has $y_2 = \log N$ and $y_2 = -i y_0 y_1$, which similarly couples $y_0$ and $y_2$ in $(\mathbb{G}_a \times \mathbb{G}_m^2)(\mathbb{Q})$.

6. **First lemma: the separating step.** Suppose $y_0, y_4 \in \mathbb{C}$ satisfy $e^{y_0} = -1$ with $3 < -i y_0 < 4$ and $e^{y_4} = N$ for an integer $N \ge 2$. Then no proper $\overline{\mathbb{Q}}$-defined Lie hyperplane $W \subset \operatorname{Lie}(\mathbb{G}_a \times \mathbb{G}_m^2)$ contains $u = (1, y_0, y_4)$; equivalently, $1, y_0, y_4$ are linearly independent over $\overline{\mathbb{Q}}$. Named decoy: the Round 3 countable exponential-field barrier model $(K, E)$ (`EXPONENTIAL_FIELD_BARRIER.md`, with ${}^4\pi_K = N$ and $E(i\pi_K) = -1$), where complex period integration does not exist and this $\overline{\mathbb{Q}}$-linear independence step is claimed to fail. Testable within ten minutes by checking whether $(1, y_0, y_4)$ admits a $\overline{\mathbb{Q}}$-linear relation in the free tower ring of $(K, E)$ via SymPy Gröbner bases.

7. **If the lemma holds.**
   - *Step 1 (Richardson elimination on $U_4$):* Project $V_N \subset \mathbb{A}^{10}_{\mathbb{Q}(i)}$ onto the 8 coordinates $(X_0, X_1, X_2, X_4, Z_0, Z_1, Z_2, Z_4)$ corresponding to $U_4 \cup \exp(U_4)$ by eliminating $(X_3, Z_3)$ from $X_3 = X_1 Z_2$ and $X_4 = X_1 Z_3$, claiming the Zariski closure $\overline{\pi_{U_4}(V_N)}$ has dimension $3$, hence $\operatorname{trdeg}_{\mathbb{Q}}(U_4 \cup \exp(U_4)) \le 3$.
   - *Step 2 (Subgroup rank contradiction):* Embed $(y_1, y_2; y_0, y_1, y_4)$ into $\mathbb{G}_a^2 \times \mathbb{G}_m^3$ using $\overline{\mathbb{Q}}$-linear independence of $(1, y_0, y_4)$ from the First Lemma together with Wüstholz's theorem to force $\operatorname{trdeg}_{\mathbb{Q}}(U_4 \cup \exp(U_4)) \ge 4$, contradicting Step 1.

8. **Weakest point.** Verifying that eliminating $(X_3, Z_3)$ from $I(V_N)$ drops the dimension of the projected variety $\overline{\pi_{U_4}(V_N)}$ to $3$ rather than leaving $X_4$ and $Z_2$ algebraically independent on $U_4$, and checking whether $(y_1, y_2; -1, \pi, N)$ satisfies the algebraic-point hypothesis of Wüstholz's theorem when $\pi \notin \overline{\mathbb{Q}}$.

---

## Card `CAL-4`

1. **Lens and claim.** L4 (Iteration theory). Kneser's real-analytic tetration curve on $[-1, 4]$, pinned by the complex fixed-point strip condition $\operatorname{Im}(z_+(b)\log b) \in (0, \pi)$, cannot pass through a third integer lattice point at height $4$, excluding ${}^4\pi \in \mathbb{Z}$.

2. **The object that must exist.** For a real base $b > e^{1/e} \approx 1.4447$, let $z_+(b) \in \{ z \in \mathbb{C} : \operatorname{Im} z > 0 \}$ be the primary repelling fixed point of $z \mapsto b^z$ ($e^{z_+(b)\log b} = z_+(b)$, $|\lambda_+(b)| = |z_+(b)\log b| > 1$), and let $\operatorname{tet}_b : (-2, \infty) \to \mathbb{R}$ be Kneser's unique real-analytic solution of Abel's functional equation $\operatorname{tet}_b(s + 1) = b^{\operatorname{tet}_b(s)}$ normalized by $\operatorname{tet}_b(0) = 1$ (so $\operatorname{tet}_b(-1) = 0$ and $\operatorname{tet}_b(n) = {}^n b$ for $n \ge 1$), constructed by Riemann gluing of the Koenigs linearizer around $z_\pm(b)$. Restrict to the compact real-analytic curve
   $$\mathcal{C}_b = \{ (s, \operatorname{tet}_b(s)) : s \in [-1, 4] \} \subset \mathbb{R}^2,$$
   which is definable in $\mathbb{R}_{\mathrm{an},\exp}$ and contains the two trivial integer points $(-1, 0)$ and $(0, 1)$.

3. **Why it is not on the stop-list.** The close entries are Stop-list item 3 (ordered real-closed exponential fields without derivative-scale control) and Stop-list item 11 (ineffective Pila–Wilkie point counting on definable curves, where $C_\varepsilon H^\varepsilon$ cannot exclude one point). Instead of ineffective Pila–Wilkie asymptotic bounds on an unpinned real curve, this construction uses Kneser's complex-plane fixed point $z_+(b) \in \mathbb{H}$ together with effective Bombieri–Pila / Rolle Wronskian interpolation on the compact strictly convex arc $\mathcal{C}_b$ for non-integer bases $b \in (e^{1/e}, 4) \setminus \mathbb{Z}$.

4. **Lock check.**
   - (a) *Complex analysis:* Kneser's function $\operatorname{tet}_b$ is constructed via the entire Poincaré–Koenigs map $\sigma_b(\lambda_+ w) = b^{\sigma_b(w)}$ around the non-real fixed point $z_+(b) \in \mathbb{H}$ and Schwarz reflection across $\mathbb{R}$, using uniformization on $\mathbb{C}$.
   - (b) *Exact property of $\pi$:* Uses the fundamental strip condition $\operatorname{Im}(z_+(b)\log b) \in (0, \pi)$ for the primary fixed point $z_+(b)$ together with $b \in (3, 4) \setminus \mathbb{Z}$, claiming that the upper strip boundary $\pi$ couples the Koenigs multiplier to the base $b = \pi$.
   - (c) *Growth:* On the compact interval $[-1, 4]$, $\operatorname{tet}_b(s)$ is bounded by ${}^4 4$ and real-analytic in a complex neighborhood of $[-1, 4]$, so infinite-order growth as $s \to +\infty$ does not enter on $[-1, 4]$.
   - (d) *Not an algebraic-group argument:* $\operatorname{tet}_b(s + 1) = b^{\operatorname{tet}_b(s)}$ is a non-algebraic iteration conjugacy, and $\mathcal{C}_b$ contains no semialgebraic arc.

5. **Controls.**
   - *Base 2 and base 3:* At $b = 2$ and $b = 3$, $\mathcal{C}_b \cap \mathbb{Z}^2$ contains six integer points $(-1, 0), (0, 1), (1, b), (2, b^b), (3, {}^3 b), (4, {}^4 b)$; these bases are excluded by the hypothesis $b \notin \mathbb{Z}$ (equivalently $\operatorname{tet}_b(1) \notin \mathbb{Z}$).
   - *Super-root $t_N \in (3, 4)$:* Claimed to be excluded by the complex strip pinning $\operatorname{Im}(z_+(b)\log b) \in (0, \pi)$ once $b \ne \pi$.
   - *Computable neighbour ${}^3\pi \notin \mathbb{Z}$:* On $[-1, 3]$, the same argument gives $\mathcal{C}_\pi \cap ([-1, 3] \times \mathbb{Z}) = \{(-1, 0), (0, 1)\}$, matching ${}^1\pi, {}^2\pi, {}^3\pi \notin \mathbb{Z}$.

6. **First lemma: the separating step.** Let $b \in (e^{1/e}, 4) \setminus \mathbb{Z}$ be a real base whose primary upper-half-plane fixed point $z_+(b)$ ($e^{z_+(b)\log b} = z_+(b)$) satisfies $0 < \operatorname{Im}(z_+(b)\log b) < \pi$. Then the compact real-analytic curve $\mathcal{C}_b = \{ (s, \operatorname{tet}_b(s)) : s \in [-1, 4] \}$ satisfies $\mathcal{C}_b \cap \mathbb{Z}^2 = \{ (-1, 0), (0, 1) \}$. Named decoys: the computable super-root $t_{10} \approx 1.734312$ (${}^4 t_{10} = 10$) and any real super-root $t_N \in (3, 4)$ (${}^4 t_N = N$), where the strip hypothesis $0 < \operatorname{Im}(z_+(b)\log b) < \pi$ is claimed to fail. Testable in five minutes in Python by solving $e^{z\log b} = z$ in $\mathbb{H}$ for $b = t_{10}$ and $b \in (3, 4)$ and checking $\operatorname{Im}(z_+(b)\log b)$ alongside $\mathcal{C}_b \cap \mathbb{Z}^2$.

7. **If the lemma holds.**
   - *Step 1:* Verify $e^{1/e} < 3 < \pi < 4$, $\pi \notin \mathbb{Z}$, and compute the primary fixed point $z_+(\pi) \approx 0.195314 + 1.235201 i$ in $\mathbb{H}$ to confirm $\operatorname{Im}(z_+(\pi)\log\pi) \approx 1.413972 \in (0, \pi)$.
   - *Step 2:* Apply the First Lemma to $b = \pi$ to obtain $\mathcal{C}_\pi \cap \mathbb{Z}^2 = \{(-1, 0), (0, 1)\}$; since $(4, {}^4\pi) \in \mathcal{C}_\pi$, conclude ${}^4\pi \notin \mathbb{Z}$.

8. **Weakest point.** Showing that the Bombieri–Pila determinant bound on $[-1, 4]$ with degree $d \asymp \log N$ has a constant $C(b, d)$ growing slowly enough in $d$ to force $C(b, d) N^{1/d} < 3$, and confirming that $0 < \operatorname{Im}(z_+(b)\log b) < \pi$ actually separates $b = \pi$ from real super-roots $t_N$.

---

## Card `CAL-5`

1. **Lens and claim.** L2 (Integer companion — classical height-1 benchmark). No positive integers $a, b$ satisfy $\pi^2 = a/b$ (and consequently $\pi \notin \mathbb{Q}$).

2. **The object that must exist.** For a real parameter $\varpi > 0$ and each integer $n \ge 0$, define the degree-$2n$ polynomial $h_n(x) = \frac{(1 - x^2)^n}{n!}$ on $[-1, 1]$ and the integral
   $$A_n(\varpi) = \left(\frac{\varpi}{2}\right)^{2n+1} \int_{-1}^{1} h_n(x) \cos\!\left(\frac{\varpi}{2} x\right) dx.$$
   Under the hypothesis $\pi^2 = a/b$ with $a, b \in \mathbb{Z}_{\ge 1}$, the companion quantity $Z_n = b^n A_n(\pi)$ must be a strictly positive rational integer satisfying $\lim_{n \to \infty} Z_n = 0$.

3. **Why it is not on the stop-list.** The close entry is Stop-list item 12 (Padé, hypergeometric, and integral constructions for $\pi$-related constants, which do not reach towers). This card is a classical benchmark targeting height $1$ ($\pi^2 \notin \mathbb{Q}$), not ${}^4\pi$: the integrand involves only the order-1 trigonometric kernel $\cos(\frac{\varpi}{2} x)$, which satisfies the linear differential equation $y'' + (\frac{\varpi}{2})^2 y = 0$ and therefore integrates by parts into endpoint derivatives without tower growth.

4. **Lock check.**
   - (a) *Complex/real analysis:* Uses Riemann integration on $[-1, 1]$, strict positivity of $(1 - x^2)^n \cos(\frac{\pi}{2}x)$ on $(-1, 1)$, and the factorial decay $\lim_{n\to\infty} \frac{(a/4)^n}{n!} = 0$.
   - (b) *Exact property of $\pi$:* Uses $\cos(\frac{\pi}{2}) = 0$ and $\sin(\frac{\pi}{2}) = 1$ (equivalent to $e^{i\pi/2} = i$, hence $e^{i\pi} = -1$, pinned to $\pi \in (0, 4)$ where $\cos(\frac{\pi}{2}x) > 0$ for $|x| < 1$).
   - (c) *Growth:* $\cos(\frac{\pi}{2}x)$ is bounded by $1$ on $[-1, 1]$, and $n!$ in the denominator outgrows $(a/4)^n$ as $n \to \infty$.
   - (d) *Not an algebraic-group argument:* Proceeds by direct integration by parts of a compactly supported archimedean integral rather than subgroup rank on $\mathbb{G}_a^{d_0} \times \mathbb{G}_m^{d_1}$.

5. **Controls.**
   - *Base 2 and base 3 ($\varpi = 2$, $\varpi = 3$, where $\varpi^2 = 4, 9 \in \mathbb{Z}$):* At $\varpi = 2$, $\cos(1) \ne 0$ and $\sin(1) \notin \mathbb{Q}$; at $\varpi = 3$, $\cos(3/2) \ne 0$ and $\sin(3/2) \notin \mathbb{Q}$. The boundary identity produces $A_0(2) = 2\sin(1) \approx 1.6829 \notin \mathbb{Z}$ and $A_0(3) = 2\sin(3/2) \approx 1.9950 \notin \mathbb{Z}$, so $Z_n \notin \mathbb{Z}$ and no contradiction arises for $2^2 = 4$ or $3^2 = 9$.
   - *Irrational square-root decoy $\varpi_0 = \sqrt{10} \in (3, 4)$ (where $\varpi_0^2 = 10 \in \mathbb{Z}$):* Since $\sqrt{10} \ne \pi$, $\cos(\sqrt{10}/2) \ne 0$ and $A_0(\sqrt{10}) = 2\sin(\sqrt{10}/2) \approx 1.999893 \notin \mathbb{Z}$, so integrality fails at the decoy.
   - *Computable neighbour $\pi \notin \mathbb{Q}$:* If $\pi = p/q$ with $p, q \in \mathbb{Z}_{\ge 1}$, then $\pi^2 = p^2 / q^2 \in \mathbb{Q}$, which is excluded directly by $\pi^2 \notin \mathbb{Q}$.

6. **First lemma: the separating step.** For every integer $n \ge 0$ and $\theta > 0$, define $H_\theta(x) = \sum_{j=0}^{n} (-1)^j \theta^{2n - 2j} h_n^{(2j)}(x)$, where $h_n(x) = \frac{(1 - x^2)^n}{n!}$. Because $\deg h_n = 2n$, $h_n^{(2n+2)} \equiv 0$, so $\theta^2 H_\theta(x) + H_\theta''(x) = \theta^{2n+2} h_n(x)$ and $\frac{d}{dx}\big(H_\theta(x)\sin(\theta x) + \frac{1}{\theta} H_\theta'(x)\cos(\theta x)\big) = \theta^{2n+1} h_n(x)\cos(\theta x)$. Since $h_n(-x) = h_n(x)$, $H_\theta(-1) = H_\theta(1)$ and $H_\theta'(-1) = -H_\theta'(1)$, giving $\theta^{2n+1}\int_{-1}^1 h_n(x)\cos(\theta x)\,dx = 2 H_\theta(1)\sin\theta + \frac{2}{\theta}H_\theta'(1)\cos\theta$. At $\varpi = \pi$ ($\theta = \frac{\pi}{2}$, $\sin\theta = 1$, $\cos\theta = 0$), expanding $h_n(1 - u) = \frac{u^n(2 - u)^n}{n!} = \frac{1}{n!}\sum_{m=0}^n \binom{n}{m} 2^{n-m}(-1)^m u^{n+m}$ gives $h_n^{(2j)}(1) = 0$ for $2j < n$ and $h_n^{(2j)}(1) = (-1)^n \frac{(2j)!}{n!}\binom{n}{2j - n} 2^{2n - 2j}$ for $\lceil n/2 \rceil \le j \le n$, cancelling $2^{-(2n - 2j)}$ in $(\frac{\pi}{2})^{2n - 2j}$ and yielding $A_n(\pi) = P_n(\pi^2)$ where
   $$P_n(X) = \sum_{j = \lceil n/2 \rceil}^{n} 2 (-1)^{j + n} \frac{(2j)!}{n!} \binom{n}{2j - n} X^{n - j} \in \mathbb{Z}[X]$$
   has integer coefficients (as $2j \ge n \implies n! \mid (2j)!$) and degree $\lfloor n/2 \rfloor \le n$. At the decoy $\varpi_0 = \sqrt{10}$ ($\varpi_0^2 = 10$), $A_n(\sqrt{10}) = P_n(\varpi_0^2)$ fails already at $n = 0$ ($2\sin(\sqrt{10}/2) \ne 2$). Testable in one minute by symbolic differentiation and integration for $0 \le n \le 5$.

7. **If the lemma holds.**
   - *Step 1 (Integrality):* Assume $\pi^2 = a/b$ with $a, b \in \mathbb{Z}_{\ge 1}$. Since $P_n(X) = \sum_{k=0}^{\lfloor n/2 \rfloor} c_{n,k} X^k \in \mathbb{Z}[X]$ has degree $\lfloor n/2 \rfloor \le n$, multiplying $A_n(\pi) = P_n(a/b)$ by $b^n$ yields $Z_n = \sum_{k=0}^{\lfloor n/2 \rfloor} c_{n,k} a^k b^{n-k} \in \mathbb{Z}$ for every $n \ge 0$.
   - *Step 2 (Positivity and asymptotic squeeze):* Because $(1 - x^2)^n \cos(\frac{\pi}{2}x)$ is continuous on $[-1, 1]$ and strictly positive on $(-1, 1)$ (as $|x| < 1 \implies |\frac{\pi}{2}x| < \frac{\pi}{2}$), $Z_n > 0$. On $[-1, 1]$, $0 \le (1 - x^2)^n \cos(\frac{\pi}{2}x) \le 1$, so $\int_{-1}^1 (1 - x^2)^n \cos(\frac{\pi}{2}x)\,dx \le 2$ and, using $b\pi^2 = a$,
     $$0 < Z_n = b^n \frac{(\pi/2)^{2n+1}}{n!} \int_{-1}^{1} (1 - x^2)^n \cos\!\left(\frac{\pi}{2}x\right) dx \le \pi \frac{(a/4)^n}{n!}.$$
     Setting $m = \lceil a/2 \rceil$, for every $n > m$ each factor $\frac{a/4}{k}$ ($m < k \le n$) is at most $\frac{1}{2}$, so $Z_n \le \pi \frac{(a/4)^m}{m!} 2^{-(n-m)} \to 0$ as $n \to \infty$. Choosing $n$ large enough gives $0 < Z_n < 1$, contradicting $Z_n \in \mathbb{Z}$.

8. **Weakest point.** The method depends on $\cos(\frac{\varpi}{2}x)$ satisfying a second-order linear differential equation with constant coefficients so repeated integration by parts stays inside polynomials of bounded degree in $\varpi^2$; replacing $\cos$ by infinite-order tower functions destroys this closure, so the proof settles height $1$ ($\pi^2 \notin \mathbb{Q}$ and $\pi \notin \mathbb{Q}$) without extending to ${}^4\pi$.
