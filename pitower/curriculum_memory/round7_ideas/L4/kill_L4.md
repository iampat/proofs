# Kill of Lens L4: Iteration Theory

Fallback model: Gemini 4 Neon (xhigh), replacing Claude Fable 5.2 after provider quota error.

- **Lens:** L4 (Iteration theory, `pitower/purposes_round7.md` Section 7)
- **Outcome:** `KILL`
- **Date:** `2026-11-30`
- **Target:** There is no integer $N$ with ${}^4\pi = \pi^{\pi^{\pi^\pi}} = N$.
- **Crux:** Exclude ${}^3\pi \log\pi = \log N$ ($N \in \mathbb{Z}$) by a complex-analytic argument that fails in every barrier model and at every real fourth super-root $t_N$.

---

## 1. Summary of the kill

Invariants of the exponential iteration $E_\pi(z) = \pi^z = e^{z\log\pi}$ cannot exclude ${}^4\pi \in \mathbb{Z}$ without re-importing an exact arithmetic coupling of $\pi$ from outside iteration theory.

A technical correction to the informal lens prompt is required first: for distinct real bases $b_1 \neq b_2 > e^{1/e}$, the complex maps $E_{b_1}$ and $E_{b_2}$ are **not** quasiconformally or topologically conjugate on all of $\mathbb{C}$ (Proposition 4.1; Douady–Goldberg 1988). They are, however, real-analytically conjugate on $\mathbb{R}$ (via Kneser 1950) and quasiconformally conjugate on a neighborhood of $\infty$ (Rempe 2009). The kill therefore divides all iteration-theoretic objects into four classes:

1. **Kneser, Abel, Schröder, and Poincaré analytic invariants** depend smoothly (for fixed-point and linearizer data, holomorphically) on $b \in (e^{1/e}, \infty)$, contain no coupling to $e^{ib} = -1$, and hold with identical structure at $b = 2, 3$ and every fourth super-root $t_N$ ($N \ge 2$).
2. **Qualitative, ergodic, periodic-spectrum, parabolic/resurgent, and near-$\infty$ invariants of $E_b$ on $\mathbb{C}$** are identical across the entire real ray $b \in (e^{1/e}, \infty)$, with zero bifurcations and zero parabolic cycles (Proposition 4.2).
3. **Parameter-separating global topological invariants (Douady–Goldberg)** separate $E_\pi$ from $E_{t_{N_*}}$ if and only if $\pi \neq t_{N_*}$; their discrete strip-crossing data coincide through iterate $4$, differ by at most $1$ at iterate $5$, and diverge at iterate $6$, making them circular with direct evaluation (Stop-list entry 14).
4. **Arithmetic-dynamics invariants and coupled dynamical systems** either do not apply to an infinite-order transcendental map over a transcendental base (Stop-list entries 6 and 14) or collapse via an explicit true-negative deformation $(t_{N_*}, \pi/t_{N_*})$ back to Lock 2 and Form F2 (Proposition 6.1).

---

## 2. Dynamical normalization and verified controls

For any real base $b > 1$, the linear rescaling $w = (\log b)\, z$ conjugates $E_b(z) = b^z$ to the standard exponential map $F_\lambda(w) = \lambda e^w$ with $\lambda = \log b > 0$:
$$(\log b)\, E_b(z) = F_{\log b}((\log b)\, z).$$
Under this conjugacy, $0$ is the unique finite singular (omitted asymptotic) value, and the postsingular orbit $x_n(\lambda) := F_\lambda^{\circ n}(0)$ satisfies
$$x_0(\lambda) = 0, \qquad x_1(\lambda) = \log b, \qquad x_n(\lambda) = {}^{n-1} b \cdot \log b \quad (n \ge 1).$$
The target hypothesis ${}^4 b = N$ is equivalent to $x_4(\log b) = \log N$ (equivalently $x_5(\log b) = N \log b$).

**Threshold check.** The unique real saddle-node bifurcation of $E_b$ occurs at $b = \eta := e^{1/e} \approx 1.4446678610$ ($\lambda = 1/e$), where $E_\eta$ has the real parabolic fixed point $z = e$ with multiplier $1$. Direct evaluation gives ${}^4 \eta \approx 1.9895734918 < 2$. Because $b \mapsto {}^4 b$ is strictly increasing on $(1, \infty)$, **every** real fourth super-root $t_N$ with $N \ge 2$ satisfies
$$t_N \ge t_2 \approx 1.4466014324 > e^{1/e}.$$
Hence $b = 2, 3, e, \pi$ and every super-root $t_N$ ($N \ge 2$) lie strictly inside the single open real parameter ray $(e^{1/e}, \infty)$.

To test local analytic invariants directly at a super-root inside $(3, 4)$ close to $\pi$, we construct an explicit positive integer $N_{\mathrm{near}} = a \cdot 10^{M - 60}$ where $M = \lfloor \log_{10}({}^4\pi) \rfloor = 666{,}262{,}452{,}970{,}848{,}503$ and
$$a = 9080222455390617769723931713284287746516046358131897359946935.$$
Its fourth super-root $t_{\mathrm{near}} \in (3, \pi)$ is certified by sign change of $g(x) = {}^3 x \log x - \log N_{\mathrm{near}}$ at $120$-digit working precision (`mpmath`), with $|\pi - t_{\mathrm{near}}| \approx 6.5578 \times 10^{-82}$.

For each $b > e^{1/e}$, let $z_+(b) = -\overline{W_0(-\log b)} / \log b$ be the primary upper-half-plane fixed point ($E_b(z_+) = z_+$, $\operatorname{Im} z_+ > 0$), $\mu_+(b) = E_b'(z_+) = z_+ \log b$ its multiplier, $P_b = 2\pi i / \log b$ the fundamental period of $E_b$, and $\Psi_b(w) = z_+(b) + w + \sum_{k \ge 2} c_k(b) w^k$ the normalized entire Koenigs–Poincaré linearizer solving $\Psi_b(\mu_+ w) = b^{\Psi_b(w)}$.

| Base $b$ | Role | $z_+(b)$ | $|\mu_+(b)|$ | $\arg \mu_+(b)$ | $|P_b|$ | $|c_2(b)|$ | $|c_5(b)|$ |
|---|---|---|---|---|---|---|---|
| $t_2$ | A5 negative | $2.7018811 + 0.2307011i$ | $1.0012103$ | $0.085179$ | $17.017596$ | $2.166432$ | $22.02089$ |
| $t_3$ | A5 negative | $1.9452697 + 1.3813660i$ | $1.0664925$ | $0.617483$ | $14.056069$ | $0.354144$ | $0.015345$ |
| $t_{10}$ | A5 negative | $1.3234623 + 1.5947846i$ | $1.1410928$ | $0.878106$ | $11.411295$ | $0.299552$ | $0.007485$ |
| $2$ | A5 negative | $0.8246786 + 1.5674321i$ | $1.2276609$ | $1.086461$ | $9.064720$ | $0.296759$ | $0.006539$ |
| $e$ | A6 positive (${}^4 e$) | $0.3181315 + 1.3372357i$ | $1.3745570$ | $1.337236$ | $6.283185$ | $0.333101$ | $0.007966$ |
| $3$ | A5 negative | $0.2297501 + 1.2664477i$ | $1.4140446$ | $1.391335$ | $5.719202$ | $0.347780$ | $0.008910$ |
| $t_{\mathrm{near}}$ | A5 negative in $(3,4)$ | $0.1953138 + 1.2352011i$ | $1.4315392$ | $1.413972$ | $5.488793$ | $0.354820$ | $0.009447$ |
| $\pi$ | Target / A6 (${}^3\pi$) | $0.1953138 + 1.2352011i$ | $1.4315392$ | $1.413972$ | $5.488793$ | $0.354820$ | $0.009447$ |

Between $b = \pi$ and $b = t_{\mathrm{near}}$, all computed linearizer invariants match to order $|\pi - t_{\mathrm{near}}|$:
$$|z_+(\pi) - z_+(t_{\mathrm{near}})| \approx 2.02 \times 10^{-82}, \qquad |\mu_+(\pi) - \mu_+(t_{\mathrm{near}})| \approx 1.62 \times 10^{-82}, \qquad |c_k(\pi) - c_k(t_{\mathrm{near}})| \le 3.51 \times 10^{-83} \quad (2 \le k \le 5).$$
For the positive controls, ${}^3\pi$ has fractional part $0.2974491296\ldots$ and ${}^4 e$ has $\log_{10}({}^4 e) \approx 1{,}656{,}520.3676$ (certified fractional part $0.2212029998\ldots$ in the Phase 0 benchmark); neither fractional part is constrained by the smooth fixed-point or linearizer data above.

---

## 3. Why Kneser tetration, Abel functions, and Schröder/Poincaré linearizers fail

1. **Real-analytic conjugacy on $\mathbb{R}$.** For every $b > e^{1/e}$, Kneser (1950) constructs a real-analytic Abel function $\operatorname{slog}_b : \mathbb{R} \to (-2, \infty)$ satisfying $\operatorname{slog}_b(b^y) = \operatorname{slog}_b(y) + 1$ and $\operatorname{slog}_b(1) = 0$; its inverse $\operatorname{tet}_b : \mathbb{C} \setminus (-\infty, -2] \to \mathbb{C}$ is holomorphic, real on $(-2, \infty)$, satisfies $\operatorname{tet}_b(s+1) = b^{\operatorname{tet}_b(s)}$, $\operatorname{tet}_b(n) = {}^n b$ ($n \ge 0$), and converges uniformly on vertical strips to $z_\pm(b)$ as $\operatorname{Im} s \to \pm\infty$ (unique under these boundary conditions by Trappmann–Kouznetsov 2011). For any two bases $b_1, b_2 > e^{1/e}$, the map $\phi_{b_1, b_2} := \operatorname{tet}_{b_2} \circ \operatorname{slog}_{b_1} : \mathbb{R} \to \mathbb{R}$ is a real-analytic conjugacy between $E_{b_1}|_{\mathbb{R}}$ and $E_{b_2}|_{\mathbb{R}}$ mapping ${}^n b_1 \mapsto {}^n b_2$ for all $n \ge 0$. Hence no invariant of real-analytic iteration on $\mathbb{R}$ distinguishes $b = \pi$ from $b = 2, 3$, or $t_N$.
2. **Holomorphic parameter dependence and blindness to $e^{i\pi} = -1$.** On a complex neighborhood of $(e^{1/e}, \infty)$, $z_+(b)$ and $\mu_+(b)$ are holomorphic with $|\mu_+(b)| > 1$, so $\mu_+(b)^k - \mu_+(b) \neq 0$ for all $k \ge 2$. The Taylor coefficients $c_k(b)$ of the entire Poincaré linearizer $\Psi_b$ are determined recursively from $(\mu_+^k - \mu_+) c_k = z_+ s_k$, hence depend holomorphically on $b$ across $(e^{1/e}, \infty)$. Likewise, Kneser's defining equation $\operatorname{tet}_b(s+1) = \exp((\log b)\operatorname{tet}_b(s))$ with $\operatorname{tet}_b(0) = 1$ depends only on the single real parameter $\lambda = \log b$ and never invokes $e^{ib} = -1$. At the nearest super-root $t_{N_*}$ ($|\pi - t_{N_*}| < 10^{-6.66 \times 10^{17}}$), every continuous or locally holomorphic functional of $(z_\pm(b), \mu_\pm(b), \Psi_b, \operatorname{tet}_b)$ differs from its value at $\pi$ by $O(|\pi - t_{N_*}|)$.
3. **Analytic properties in the complex height variable $s$.** As a function of $s \in \mathbb{C} \setminus (-\infty, -2]$, $\operatorname{tet}_b(s)$ decays exponentially to $z_\pm(b)$ as $\operatorname{Im} s \to \pm\infty$ (rate $e^{-|y|\arg\mu_+(b)}$) and grows faster than every finite exponential tower as $\operatorname{Re} s \to +\infty$ (infinite order, Test A3; hypertranscendental over $\mathbb{C}(s)$). Any complex-analytic argument in $s$ (contour integrals, interpolation, shift equations) that uses only the analyticity, asymptotic limits, and functional equation of $\operatorname{tet}_b(s)$ fails Test A5 at $b = 2, 3$ (where $\operatorname{tet}_b(n) \in \mathbb{Z}$ for all $n \ge 0$) and at every $t_N$ (where $\operatorname{tet}_{t_N}(4) = N \in \mathbb{Z}$ while $\operatorname{tet}_{t_N}(k) \notin \mathbb{Z}$ for $k = 1, 2, 3$). Unconditionally, nothing is known even about the irrationality of $\operatorname{tet}_e(1/2)$ or $\operatorname{tet}_e'(0)$.

---

## 4. Complex holomorphic dynamics on $\mathbb{C}$: non-conjugacy and trichotomy of invariants

First we record two exact propositions about $F_\lambda(w) = \lambda e^w$ ($\lambda = \log b > 1/e$).

**Proposition 4.1 (Quasiconformal non-conjugacy on $\mathbb{C}$).** *For real parameters $\lambda_2 > \lambda_1 > 1/e$, there is no quasiconformal homeomorphism $\phi : \mathbb{C} \to \mathbb{C}$ satisfying $\phi \circ F_{\lambda_1} = F_{\lambda_2} \circ \phi$.*

*Proof.* Suppose $\phi$ is a $K$-quasiconformal conjugacy on $\mathbb{C}$. Since $0$ is the unique finite omitted value of $F_\lambda$, $\phi(0) = 0$, and therefore $\phi(x_n(\lambda_1)) = x_n(\lambda_2)$ for all $n \ge 0$. Extending $\phi$ to a $K$-quasiconformal self-map of $\widehat{\mathbb{C}}$ fixing $0$ and $\infty$, Mori's distortion theorem applied to $1/\phi(1/\zeta)$ near $\zeta = 0$ yields a constant $C > 0$ such that $|\phi(w)| \le C |w|^K$ for all $|w| \ge 1$, hence $\log |\phi(w)| \le K \log |w| + O(1)$ as $|w| \to \infty$.

On the other hand, for any $\lambda > 1/e$, the minimum of $\lambda e^x - x$ on $\mathbb{R}$ is $1 + \log\lambda = \log(e\lambda) > 0$, so $x_{n+1}(\lambda) - x_n(\lambda) \ge \log(e\lambda)$ and $x_n(\lambda) \to +\infty$. Put $d_n := x_n(\lambda_2) - x_n(\lambda_1)$. Then $d_1 = \lambda_2 - \lambda_1 > 0$, and for $n \ge 1$, using $e^{d_n} - 1 \ge d_n$,
$$d_{n+1} = \lambda_2 e^{x_n(\lambda_2)} - \lambda_1 e^{x_n(\lambda_1)} > \lambda_1 e^{x_n(\lambda_1)}(e^{d_n} - 1) \ge x_{n+1}(\lambda_1)\, d_n.$$
Since $x_{n+1}(\lambda_1) \to +\infty$, we obtain $d_n \to +\infty$, hence $x_{n+1}(\lambda_2)/x_{n+1}(\lambda_1) = (\lambda_2/\lambda_1) e^{d_n} \to +\infty$. Consequently
$$\frac{\log x_{n+2}(\lambda_2)}{\log x_{n+2}(\lambda_1)} = \frac{\log\lambda_2 + x_{n+1}(\lambda_2)}{\log\lambda_1 + x_{n+1}(\lambda_1)} = \frac{x_{n+1}(\lambda_2)}{x_{n+1}(\lambda_1)} \cdot \frac{1 + (\log\lambda_2)/x_{n+1}(\lambda_2)}{1 + (\log\lambda_1)/x_{n+1}(\lambda_1)} \to +\infty,$$
contradicting $\log |\phi(x_{n+2}(\lambda_1))| \le K \log x_{n+2}(\lambda_1) + O(1)$. (For example, at $b_1 = e$, $b_2 = \pi$, the ratio $\log x_{n+1}(\log\pi)/\log x_{n+1}(1)$ jumps from $1.373$ at $n=2$ to $2.763$ at $n=3$ and $4.022 \times 10^{11}$ at $n=4$.) $\square$

In addition, **Douady–Goldberg (1988)** proved that no two distinct real maps $F_{\lambda_1}, F_{\lambda_2}$ ($\lambda_1 \neq \lambda_2 > 1/e$) are topologically conjugate on $\mathbb{C}$.

**Proposition 4.2 (All periodic cycles are repelling on $(e^{1/e}, \infty)$).** *For every real $b > e^{1/e}$, every periodic cycle of $E_b$ in $\mathbb{C}$ is strictly repelling ($|\mu| > 1$). Consequently, every periodic point and its multiplier extend holomorphically to a complex neighborhood of $(e^{1/e}, \infty)$ with no bifurcations.*

*Proof.* The conjugate map $F_\lambda(w) = \lambda e^w$ belongs to the Speiser class $\mathcal{S}$ with unique finite singular value $0$. By Fatou's classification for class $\mathcal{S}$ (Baker–Rippon 1984; Eremenko–Lyubich 1992; Bergweiler 1993), every attracting or parabolic immediate basin contains a finite singular value, while every Cremer point and every Siegel-disk boundary point lies in the derived set of the postsingular set $P(F_\lambda) = \{x_n(\lambda) : n \ge 0\}$. Because $x_n(\lambda) \to +\infty$ strictly monotonically along $[0, \infty)$, $0$ cannot lie in any attracting or parabolic basin, and $P(F_\lambda)$ is discrete in $\mathbb{C}$ with empty derived set. Thus $|\mu| > 1$ for every periodic cycle. Since $\partial_z(E_b^{\circ p}(z) - z) = \mu - 1 \neq 0$, the holomorphic implicit function theorem continues every period-$p$ point and its multiplier holomorphically across $(e^{1/e}, \infty)$. $\square$

With Propositions 4.1 and 4.2 established, all invariants of the complex dynamics of $E_b$ fall into two classes, neither of which can exclude ${}^4\pi \in \mathbb{Z}$:

- **Class 4A — Qualitative, ergodic, and near-$\infty$ invariants (identical across $(e^{1/e}, \infty)$):**
  1. $J(E_b) = \mathbb{C}$ and $F(E_b) = \emptyset$ (Misiurewicz 1981 for $e^z$; Baker–Rippon 1984 and Devaney 1984 for all $\lambda > 1/e$).
  2. The singular value $0$ escapes along $\mathbb{R}_+$ with external address $\underline{0} = 0000\ldots$, placing the entire real interval $(e^{1/e}, \infty)$ on a single smooth parameter ray $R_{\underline{0}}$ (Förster–Rempe–Schleicher 2008).
  3. $E_b$ is non-recurrent and non-ergodic with respect to Lebesgue measure, the escaping set $I(E_b)$ has Lebesgue measure $0$, and $\omega(z) = \overline{P(E_b)}$ for almost every $z \in \mathbb{C}$ (Rees 1986; Lyubich 1987).
  4. Since $F_{\lambda_2} = (\lambda_2/\lambda_1) \cdot F_{\lambda_1}$ places all $F_\lambda$ in the same quasiconformal parameter space, **Rempe (2009, Theorem 1.1)** proves that any two $E_{b_1}, E_{b_2}$ are quasiconformally conjugate on the subset of points whose entire forward orbit stays in $\{|z| > R\}$ for sufficiently large $R$.
  5. The Lyapunov exponent along the postsingular orbit is $+\infty$ for all $b > e^{1/e}$. The asymptotic escape-speed shift relative to base $e$,
     $$\tau(b) := \lim_{n \to \infty} \big(\operatorname{slog}_e({}^n b) - n\big),$$
     exists and is real-analytic on $(e^{1/e}, \infty)$: the step increment $\operatorname{slog}_e({}^{n+1} b) - \operatorname{slog}_e({}^n b) - 1 = \operatorname{slog}_e(\log({}^n b) + \log\log b) - \operatorname{slog}_e(\log({}^n b))$ is $O(1/{}^{n-1} b)$ because $\operatorname{slog}_e'(u) = O(1/u)$ as $u \to +\infty$, giving uniform super-exponential convergence on compact subsets of $(e^{1/e}, \infty)$.

  Every invariant in Class 4A holds identically (or varies smoothly) across $b = 2, 3, e, t_2, t_{10}, t_{\mathrm{near}}, t_{N_*}$, and $\pi$, failing Test A5.

- **Class 4B — Douady–Goldberg global topological invariants (circular with brute-force precision):**
  Although $b \mapsto [\text{topological conjugacy class of } E_b]$ is injective on $(e^{1/e}, \infty)$, the combinatorial data distinguishing $F_{\lambda_1}$ from $F_{\lambda_2}$ are the strip-crossing counts of preimages of horizontal lines $\mathbb{R} + 2\pi i k$ relative to the postsingular points $x_n(\lambda)$, governed by $\lfloor x_{n+1}(\lambda)/(2\pi) \rfloor = \lfloor ({}^n b \log b)/(2\pi) \rfloor$.
  - Numerically, at $b = \pi$ and $b = t_{\mathrm{near}}$ ($|\pi - t_{\mathrm{near}}| \approx 6.56 \times 10^{-82}$), the strip counts for $k = 0, 1, 2, 3$ are identically $[0, 0, 6, 244163734989532704]$.
  - At the nearest super-root $t_{N_*}$ ($|\pi - t_{N_*}| < 10^{-6.66 \times 10^{17}}$), writing $x_5(\log\pi) - x_5(\log t_{N_*}) = ({}^4\pi - N_*)\log\pi + N_*(\log\pi - \log t_{N_*})$, the second term has magnitude $\approx |{}^4\pi - N_*| / (\pi\, g'(\pi)) \le 1/(2\pi \cdot 1.5556 \times 10^{20}) \approx 1.02 \times 10^{-21}$, so $|x_5(\log\pi) - x_5(\log t_{N_*})| \le \frac{1}{2}\log\pi + 2 \times 10^{-21} < 0.58 < 2\pi$. Thus the strip counts of $E_\pi$ and $E_{t_{N_*}}$ agree identically through $k = 3$ (iterate $4$), differ by at most $1$ at iterate $5$, and diverge macroscopically only at iterate $n \ge 6$ (height ${}^5\pi$), precisely if and only if ${}^4\pi \neq N_*$.
  - Furthermore, the condition ${}^4 b = N \in \mathbb{Z}$ creates no dynamical resonance in $E_b$: the periods $P_b \mathbb{Z} = \frac{2\pi i}{\log b}\mathbb{Z}$ lie on $i\mathbb{R}$, orthogonal to $N \in \mathbb{R}_+$, and $N$ escapes monotonically to $+\infty$. Knowing the Douady–Goldberg invariant of $E_\pi$ to separate it from $E_{t_{N_*}}$ requires knowing ${}^4\pi$ to accuracy $< 1$, which is Stop-list entry 14.

---

## 5. Écalle resurgence, horn maps, Lavaurs maps, and arithmetic dynamics

1. **Écalle–Voronin invariants, horn maps, and Lavaurs maps.** Parabolic fixed points (multiplier a root of unity) and parabolic implosion occur on $b \in (0, \infty)$ only at the saddle-node parameter $b = e^{1/e}$ ($z = e$, $\mu = 1$). By Proposition 4.2, $E_b$ has no parabolic periodic orbits anywhere on $b > e^{1/e}$. The analytic continuation of the upper/lower transition to $b > e^{1/e}$ is Kneser's $1$-periodic gluing function $\theta_b(s)$ relating the upper regular iteration $\Psi_b(e^{s\log\mu_+})$ to $\operatorname{tet}_b(s)$, which varies smoothly with $b \in (e^{1/e}, \infty)$ and is subject to the obstruction of Section 3.
2. **Arithmetic dynamics.** Canonical heights (Call–Silverman), finiteness of $S$-integral orbit points (Silverman), Dynamical Mordell–Lang, Dynamical André–Oort, and Mahler-method transcendence for local conjugacies (Becker–Bergweiler 1993) all require algebraic rational/polynomial maps of finite degree over $\overline{\mathbb{Q}}$ (or a function field) with finite-order linearizers and non-archimedean height decompositions. Here $E_\pi$ is transcendental of infinite growth order (Stop-list entry 6), has transcendental base $\pi$, and $\mathbb{Z}[\pi] \cong \mathbb{Z}[X]$ admits no archimedean-compatible modular reduction (Stop-list entry 14). Even for algebraic maps, finiteness theorems permit finitely many integer orbit points (compare $n \in \{0, 4\}$ at every $t_N$, and all $n \ge 0$ at $b = 2, 3$).
3. **Brjuno / Siegel small-divisor reversal.** Encoding ${}^4\pi$ as the rotation angle of $f(z) = e^{2\pi i \cdot {}^4\pi} z + z^2$ distinguishes ${}^4\pi \in \mathbb{Z}$ (parabolic, non-linearizable) from Brjuno irrationals (linearizable with a Siegel disk). However, the logical direction is reversed: proving linearizability of $f$ requires first proving the Brjuno Diophantine condition on ${}^4\pi$, which presupposes irrationality and thus implies ${}^4\pi \notin \mathbb{Z}$ directly.

---

## 6. Why coupling $e^{i\pi} = -1$ into iteration theory collapses to Lock 2 and Form F2

The only exact relation distinguishing $b = \pi$ from $b = t_N$ inside the vocabulary of $E_b(z) = b^z$ is the period-orbit identity
$$P_b \cdot E_b'(0) = 2\pi i = 2 i E_b(1) \iff E_b\!\left(\frac{i\, E_b(1)}{E_b'(0)}\right) = -1 \quad \text{(pinned by } 3 < E_b(1) < 4\text{)}.$$
Equivalently, one may pair $E_b(z) = b^z$ with $S_b(z) = e^{i b z}$ and study the $2$-generator transcendental semigroup $\langle E_b, S_b \rangle$. At $b = \pi$, $z = -1$ is a repelling fixed point of $S_\pi$ (multiplier $-i\pi$), $S_\pi(1) = -1$, and every integer is pre-fixed to $-1$ in at most $2$ steps. Thus the joint hypothesis $b = \pi \wedge {}^4\pi = N \in \mathbb{Z}$ translates into the dynamical coincidence
$$S_\pi(1) = -1 \qquad \text{and} \qquad S_\pi^{\circ 2}\big(E_\pi^{\circ 4}(1)\big) = -1.$$

**Proposition 6.1 (Deformation true-negative for coupled semigroups).** *Consider the $1$-parameter deformation $\langle E_b, S_{\alpha, b} \rangle$ with $S_{\alpha, b}(z) := e^{i \alpha b z}$. For every real fourth super-root $t_N$ ($N \ge 2$), setting $(b, \alpha) = (t_N, \pi/t_N)$ produces a semigroup satisfying $S_{\alpha, t_N}(z) = e^{i\pi z} = S_\pi(z)$ identically, $S_{\alpha, t_N}(1) = -1$, and $S_{\alpha, t_N}^{\circ 2}(E_{t_N}^{\circ 4}(1)) = -1$.*

*Proof.* At $\alpha = \pi/t_N$, we have $\alpha t_N = \pi$, so $S_{\alpha, t_N}(z) = e^{i\pi z}$ has $-1$ as a fixed point with multiplier $-i\pi$, satisfies $S_{\alpha, t_N}(1) = -1$, and maps $E_{t_N}^{\circ 4}(1) = N \in \mathbb{Z}$ to $(-1)^N \in \{\pm 1\}$ and hence in at most two steps to $-1$. $\square$

At $(t_{\mathrm{near}}, \pi/t_{\mathrm{near}})$, the deformation parameter satisfies $|\alpha - 1| \approx 2.087 \times 10^{-82}$ (and at the nearest super-root $t_{N_*}$, $|\alpha - 1| < 10^{-6.66 \times 10^{17}}$); at the integer controls $(2, \pi/2)$ and $(3, \pi/3)$, every iterate $E_b^{\circ n}(1)$ ($n \ge 0$) is pre-fixed to $-1$. Because the semigroup dynamics of $\langle E_b, S_{\alpha, b} \rangle$ admits no qualitative or analytic obstruction to the coincidence $S_{\alpha, b}^{\circ 2}(E_b^{\circ 4}(1)) = -1$ along the curve $\alpha b = \pi$, ruling it out at $\alpha = 1$ requires an exact arithmetic coupling enforcing $\alpha = 1$ simultaneously with ${}^4 b = N$. That coupling is precisely Lock 2's anisotropic-exponential obstruction $E_\beta(x + iy) = e^{x + i\beta y}$ at $\beta = \pi/t_{N_*}$ (Stop-list entry 3) and Form F2 ($\exp(2\pi i \cdot {}^4\pi) \neq 1$). Iteration theory adds no independent mechanism beyond restating Form F2.

---

## 7. Re-entry trigger

Lens L4 remains closed unless a new theorem in transcendental number theory establishes an unconditional arithmetic restriction on special values of an infinite-order Abel, Kneser, or Poincaré function coupled simultaneously to $\exp(i\,\cdot)$ at a transcendental base $\pi$, yielding a statement that is provably false at $(t_{N_*}, \pi/t_{N_*})$ without requiring working precision at the brute-force scale $p^*$.

---

## 8. Primary references checked (`2026-11-30`)

- I. N. Baker and P. J. Rippon, "Iteration of exponential functions", *Ann. Acad. Sci. Fenn. Ser. A I Math.* 9 (1984), 49–77.
- P.-G. Becker and W. Bergweiler, "Transcendency of local conjugacies in complex dynamics and transcendency of their values", *Manuscripta Math.* 81 (1993), 329–338.
- W. Bergweiler, "Iteration of meromorphic functions", *Bull. Amer. Math. Soc.* (N.S.) 29(2) (1993), 151–188.
- R. L. Devaney, "Julia sets and bifurcation diagrams for exponential maps", *Bull. Amer. Math. Soc.* (N.S.) 11(1) (1984).
- A. Douady and L. R. Goldberg, "The nonconjugacy of certain exponential functions", in *Holomorphic Functions and Moduli I* (Berkeley, 1986), MSRI Publ. 10, Springer, 1988, pp. 1–7.
- A. E. Eremenko and M. Yu. Lyubich, "Dynamical properties of some classes of entire functions", *Ann. Inst. Fourier* 42 (1992), 989–1020.
- M. Förster, L. Rempe, and D. Schleicher, "Classification of escaping exponential maps", *Proc. Amer. Math. Soc.* 136 (2008), 651–663.
- H. Kneser, "Reelle analytische Lösungen der Gleichung $\varphi(\varphi(x)) = e^x$ und verwandter Funktionalgleichungen", *J. Reine Angew. Math.* 187 (1950), 56–67.
- M. Yu. Lyubich, "Measurable dynamics of the exponential", *Siberian Math. J.* 28(5) (1987), 111–127.
- M. Misiurewicz, "On iterates of $e^z$", *Ergodic Theory Dynam. Systems* 1 (1981), 103–106.
- M. Rees, "The exponential map is not recurrent", *Math. Z.* 191 (1986), 593–598.
- L. Rempe, "Rigidity of escaping dynamics for transcendental entire functions", *Acta Math.* 203 (2009), 235–267.
- H. Trappmann and D. Kouznetsov, "Uniqueness of holomorphic Abel functions at a complex fixed point pair", *Aequationes Math.* 81 (2011), 65–76.
