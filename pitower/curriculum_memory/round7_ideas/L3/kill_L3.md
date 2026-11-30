# Kill of Lens L3: Integer-Valued Entire Functions

- **Round / Phase:** Round 7, Phase A (Generation A), Lens L3 (`Integer-valued functions`).
- **Outcome:** `KILL`.
- Fallback model: Gemini 4 Neon (xhigh), replacing Claude Fable 5.2 after provider quota error.
- **Date:** `2026-11-30`.
- **Target:** Exclude ${}^4\pi = N$ ($N \in \mathbb{Z}_{>0}$), equivalently ${}^3\pi \log\pi = \log N$.

## Summary

No entire-function growth theorem of Pólya, Hardy, Carlson, Gel'fond, Selberg, Pisot, Buck, Gramain, Bézivin, Welter, Straus, Sato, Avanissian–Gay, or Waldschmidt type is violated by the hypothesis ${}^4\pi = N$. The obstruction is four-fold and holds across both real semigroups and complex mixed semigroups incorporating the half-period $i\pi / \log\pi$ coming from $e^{i\pi} = -1$:

1. **Super-root and transcendental-base invariance (including $i\pi / \log\pi$).** For every real base $b > 1$, the identity $e^{i\pi} = -1$ gives $b^{i\pi/\log b} = -1$ identically. Hence $f_b(z) = b^z$ maps $\Lambda_{\mathbb{Z}}^{\mathbb{C}}(b) = \mathbb{N}\cdot {}^3 b + \mathbb{Z}\frac{i\pi}{\log b}$ into $\mathbb{Z}$, maps $\Lambda_1^{\mathbb{C}}(b) = \mathbb{N} + \mathbb{N}\cdot {}^3 b + \mathbb{Z}\frac{i\pi}{\log b}$ into $\mathbb{Z}[b]$, and maps $\Lambda_{\text{mix}}(b) = \mathbb{N} + b\mathbb{N} + b^b\mathbb{N} + {}^3 b\mathbb{N} + \mathbb{Z}\frac{i\pi}{\log b}$ into $\mathbb{Z}[b, b^b, {}^3 b]$ at every real super-root $t_N$, at bases $2$ and $3$, and at the proved-transcendental family $b_\varepsilon = e^\varepsilon$ with $\alpha_\varepsilon = \varepsilon^{-1}\log 2$ (arbitrarily small exponential type $\varepsilon > 0$). No theorem depending only on the growth of $b^z$, the geometric density of $\Lambda$, and membership in $\mathbb{Z}$ or $\mathbb{Z}[b, b^b, {}^3 b]$ can separate $\pi$ from these true negatives.
2. **Pure $\mathbb{Z}$-valued and directional indicator-diagram thresholds.** On $\mathbb{N}\cdot {}^3\pi$, the rescaled function $h(u) = N^u$ has exponential type $\log N \approx 1.534 \times 10^{18} \approx 2.213 \times 10^{18}\log 2$. Its directional conjugate indicator diagram $K_h = \{\log N\}$ gives $e^{K_h} = \{N\}$ with transfinite diameter $0 < 1$, so the Pisot–Buck theorem applies and is satisfied identically because $N \in \mathbb{Z}$ is an algebraic integer. Adding $i\pi/\log\pi$ changes no threshold: vertical slices $v \mapsto N^n e^{i\pi v}$ universally have exponential type $\pi$ (independent of $b$ and $N$), right on the boundary of Carlson's strip $|\operatorname{Im} w| < \pi$; and Fukasawa–Gel'fond–Gramain ($\limsup R^{-2}\log M(R) \ge \pi/(2e\Delta)$) fails on $W_N = \mathbb{Z}\log N + i\pi\mathbb{Z}$ because the period ratio $i\pi/\log N$ is proved transcendental by Gel'fond–Schneider (unlike $e^\pi$, where $i\pi/\pi = i \in \mathbb{Q}(i)$).
3. **Ring-valued divided differences and transcendence measures on $\mathbb{Z}[\pi]$.** Replacing $|a| \ge 1$ by a transcendence measure on $\mathbb{Z}[\pi]$ fails at the proved control $b = e$, $\alpha = \log 2$ ($e^{\log 2} = 2 \in \mathbb{Z}$), where Mahler's (1932) sharp measure on $\mathbb{Z}[e]$ holds with smaller exponential type ($1 < \log\pi$) and higher point density. Quantitatively, on any rank-$r$ box grid of $L = \prod_{s=1}^r M_s$ nodes in $\Lambda_{\text{mix}}$, clearing denominators in the polynomial UFD $\mathbb{Z}[\omega_1, \dots, \omega_r]$ introduces exactly $\frac{1}{2}(\prod_{s=1}^r (2M_s - 1) - 1) = 2^{r-1}L + O(L^{1-1/r})$ linear factors (counted with multiplicity), giving a denominator growth of at least $\frac{2^{r-1}}{r} L\log L$ against Cauchy/Hermite–Genocchi decay $-L\log L$. For $r = 2$, the $L\log L$ terms cancel and the cleared divided difference still grows at rate at least $\exp((\log\log N - 1.754)L) \approx \exp(+40.12 L)$ for every aspect ratio $\rho = M/(\alpha K) > 0$. For $r \ge 3$ (including all complex mixed grids incorporating $i\pi/\log\pi$), the net exponent is $+\left(\frac{2^{r-1}}{r} - 1\right) L\log L \to +\infty$.
4. **Coupling $w_0 = i\pi = i\cdot e^{\log\pi}$ collapses into proved stop-list barriers.** The sole algebraic feature distinguishing $W(\pi)$ from $W(t_N)$ is the relation coupling the domain point $w_0 = i\pi$ with the value $\pi = e^{\log\pi}$, reducing $\operatorname{trdeg}_{\mathbb{Q}}\mathbb{Q}(W, e^W)$ from $5$ to at most $4$. Any entire-function method using $(w, e^w)$ simultaneously on $W(\pi)$ is an auxiliary or interpolation construction on a collinear $1 \times 5$ subgroup of $\mathbb{G}_a \times \mathbb{G}_m$ with no $2 \times 2$ product grid (`no_2x2_product_grid_in_free_tower_height`, stop-list items 1, 4, and 10), capped at transcendence-degree exponent $(2r+1)/(r+1) = 11/6 < 2 \ll 5$.

---

## 1. Exact inventory of entire functions and special sets under ${}^4\pi = N$

Under ${}^4\pi = N \in \mathbb{Z}_{>0}$, write $\alpha = {}^3\pi \approx 1.340164183 \times 10^{18}$ and $\log N = \alpha \log\pi \approx 1.534125992 \times 10^{18}$. In the unscaled variable $z$ we have $f(z) = \pi^z = e^{z\log\pi}$; in the canonical variable $w = z\log\pi$ we have $g(w) = e^w$, with five special exponents:

$$w_0 = i\pi \mapsto -1,\quad w_1 = \log\pi \mapsto \pi,\quad w_2 = \pi\log\pi \mapsto \pi^\pi,\quad w_3 = \pi^\pi\log\pi \mapsto {}^3\pi,\quad w_4 = {}^3\pi\log\pi = \log N \mapsto N.$$

These generate the nested real and complex semigroups for $f(z) = \pi^z$:

- $\Lambda_{\mathbb{Z}}^{\text{real}} = \mathbb{N}\cdot \alpha$ and $\Lambda_{\mathbb{Z}}^{\mathbb{C}} = \mathbb{N}\cdot \alpha + \mathbb{Z}\frac{i\pi}{\log\pi}$, mapped into $\mathbb{Z}$;
- $\Lambda_1^{\text{real}} = \mathbb{N} + \mathbb{N}\cdot \alpha$ and $\Lambda_1^{\mathbb{C}} = \mathbb{N} + \mathbb{N}\cdot \alpha + \mathbb{Z}\frac{i\pi}{\log\pi}$, mapped into $\mathbb{Z}[\pi]$;
- $\Lambda_{\text{real},4} = \mathbb{N} + \pi\mathbb{N} + \pi^\pi\mathbb{N} + \alpha\mathbb{N}$ and $\Lambda_{\text{mix}} = \Lambda_{\text{real},4} + \mathbb{Z}\frac{i\pi}{\log\pi}$, mapped into $\mathbb{Z}[\pi, \pi^\pi, {}^3\pi]$;
- Full groups $\Gamma_{\mathbb{Z}} = \mathbb{Z}\alpha + \mathbb{Z}\frac{i\pi}{\log\pi}$ (mapped into $\mathbb{Z}[N^{-1}]$) and $\Gamma_{\text{mix}} = \mathbb{Z} + \mathbb{Z}\pi + \mathbb{Z}\pi^\pi + \mathbb{Z}\alpha + \mathbb{Z}\frac{i\pi}{\log\pi}$ (mapped into $\mathbb{Z}[\pi^{\pm 1}, (\pi^\pi)^{\pm 1}, ({}^3\pi)^{\pm 1}, N^{-1}]$).

Notice that any composite function using $e^{i\pi} = -1$ directly on the tower — such as $e^{i\pi \cdot \pi^z}$, $\sin(\pi \cdot \pi^z)$, or $\pi^{\pi^z}$ — has $\log\log M(r) \sim r\log\pi$ (infinite order, violating admissibility test A3) and still takes identical integer or ring values at every real super-root $t_N$ (e.g., $e^{i\pi \cdot t_N^{n\cdot {}^3 t_N}} = (-1)^{N^n} \in \{\pm 1\}$).

---

## 2. Quantitative control table and Wall 1 (super-root and transcendental-base invariance)

All values below were verified in `mpmath` (`50` decimal digits) and `numpy` (Nyström boundary solver for logarithmic capacity of $E_\tau = \exp(\overline{D(0, \tau)})$).

**Reference growth thresholds (1 variable):**
- Pólya (1915) / Hardy (1916) on $\mathbb{N} \to \mathbb{Z}$: $\tau < \log 2 \approx 0.6931471806$.
- Pisot (1946) / Buck (1948) isotropic transfinite-diameter threshold $\operatorname{cap}(\exp(\overline{D(0, \tau^*)})) = 1$ on $\mathbb{N} \to \mathbb{Z}$: $\tau^* \approx 0.84335683$ (at $\tau = \log 2$, $\operatorname{cap} \approx 0.779167$; at $\tau = \log 3$, $\operatorname{cap} \approx 1.453683$; at $\tau = \log\pi$, $\operatorname{cap} \approx 1.548558$).
- Carlson (1921) / Pólya (1920) on $\mathbb{Z} \to \mathbb{Z}$: $\tau < \log\frac{3+\sqrt{5}}{2} = 2\log\phi \approx 0.9624236501$.
- Carlson uniqueness vertical strip half-width on $\mathbb{N}$: $h(\pm\pi/2) < \pi \approx 3.1415926536$.
- Fukasawa (1926, 1928) – Gel'fond (1929) – Gramain (1981) on $\mathbb{Z}[i] \to \mathbb{Z}[i]$: $\limsup_{R\to\infty} R^{-2}\log M(R) \ge \frac{\pi}{2e} \approx 0.5778636749$ (for a general imaginary-quadratic ring of covolume $\Delta$, $\frac{\pi}{2e\Delta}$).

| Case (control role) | $b$ | $\tau(b^z) = \log b$ | $\log b / \log 2$ | $\alpha = {}^3 b$ (or $\log N / \log b$) | $\log N = \alpha \log b$ | $\pi / \log b$ | Value ring of $b^z$ on $\Lambda_1^{\mathbb{C}}(b)$ |
|---|---|---|---|---|---|---|---|
| Base $2$ (A5 negative) | $2$ | $0.693147$ | $1.0000$ | $16$ | $11.090355$ | $4.532360$ | $\mathbb{Z}$ |
| Base $3$ (A5 negative) | $3$ | $1.098612$ | $1.5850$ | $7.6256 \times 10^{12}$ | $8.3776 \times 10^{12}$ | $2.859601$ | $\mathbb{Z}$ |
| Super-root $t_2$ (A5 negative) | $1.446601$ | $0.369217$ | $0.5327$ | $1.877344$ | $0.693147$ | $8.508798$ | $\mathbb{Z}[t_2]$ |
| Super-root $t_3$ (A5 negative) | $1.563628$ | $0.447009$ | $0.6449$ | $2.457698$ | $1.098612$ | $7.028035$ | $\mathbb{Z}[t_3]$ |
| Super-root $t_{10}$ (A5 negative) | $1.734312$ | $0.550611$ | $0.7944$ | $4.181872$ | $2.302585$ | $5.705647$ | $\mathbb{Z}[t_{10}]$ |
| $e^{\varepsilon}$, $\alpha = \varepsilon^{-1}\log 2$ ($\varepsilon = 0.1$) | $1.105171$ | $0.100000$ | $0.1443$ | $6.931472$ | $0.693147$ | $31.415927$ | $\mathbb{Z}[e^{1/10}]$ |
| $e$, $\alpha = \log 2$ (Mahler control) | $2.718282$ | $1.000000$ | $1.4427$ | $0.693147$ | $0.693147$ | $3.141593$ | $\mathbb{Z}[e]$ |
| Nearest super-root $t_N$ (A5 negative) | $\pi \pm 10^{-6.66\times 10^{17}}$ | $\log\pi \pm 10^{-6.66\times 10^{17}}$ | $1.6515$ | ${}^3\pi \pm 10^{-6.66\times 10^{17}}$ | $1.5341 \times 10^{18}$ | $2.744396$ | $\mathbb{Z}[t_N]$ |
| ${}^4 e$ (A6 positive, false hyp.) | $2.718282$ | $1.000000$ | $1.4427$ | $3.8143 \times 10^6$ | $3.8143 \times 10^6$ | $3.141593$ | $\mathbb{Z}[e]$ |
| ${}^3\pi$ (A6 positive, false hyp.) | $3.141593$ | $1.144730$ | $1.6515$ | $\pi^\pi \approx 36.4622$ | $41.739324$ | $2.744396$ | $\mathbb{Z}[\pi]$ |
| **Target ${}^4\pi = N$** | $3.141593$ | $1.144730$ | $1.6515$ | $1.3402 \times 10^{18}$ | $1.5341 \times 10^{18}$ | $2.744396$ | $\mathbb{Z}[\pi]$ |

**Theorem 1 (Super-root and transcendental-base obstruction).** *For every real $b > 1$, the function $f_b(z) = b^z = e^{z\log b}$ satisfies $f_b(i\pi/\log b) = e^{i\pi} = -1 \in \mathbb{Z}$. Consequently:*
1. *Every statement whose hypotheses concern only the exponential type or directional indicator diagram of $f_b$, the point distribution of $\Lambda_{\mathbb{Z}}^{\mathbb{C}}(b)$, $\Lambda_1^{\mathbb{C}}(b)$, or $\Lambda_{\text{mix}}(b)$ (or any index-defined subset thereof), and the value inclusions $f_b(\Lambda_{\mathbb{Z}}^{\mathbb{C}}(b)) \subset \mathbb{Z}$, $f_b(\Lambda_1^{\mathbb{C}}(b)) \subset \mathbb{Z}[b]$, $f_b(\Lambda_{\text{mix}}(b)) \subset \mathbb{Z}[b, b^b, {}^3 b]$ holds identically at the nearest super-root $t_N$ (matching every numerical invariant of $b = \pi$ to beyond $6.66 \times 10^{17}$ places).*
2. *At the certified super-root $t_2 \approx 1.446601$ (${}^4 t_2 = 2 \in \mathbb{Z}$) and at the proved-transcendental family $b_\varepsilon = e^\varepsilon$ with $\alpha_\varepsilon = \varepsilon^{-1}\log 2$ ($b_\varepsilon^{\alpha_\varepsilon} = 2$, $b_\varepsilon$ transcendental by Lindemann–Weierstrass), the same inclusions hold with exponential type strictly below $\log 2$ (arbitrarily close to $0$ as $\varepsilon \to 0^+$) and point density on $\Lambda_1$ greater than at $\pi$ by a factor exceeding $10^{17}$.*

Thus adding $i\pi/\log\pi$ to the domain of $z \mapsto \pi^z$ does not by itself separate $\pi$ from any super-root $t_N$.

---

## 3. Wall 2: Why pure $\mathbb{Z}$-valued, directional indicator-diagram, and complex-lattice theorems cannot trigger (and why $e^{i\pi} = -1$ does not shift any threshold)

### 3.1 Real $\mathbb{Z}$-valued restriction and Buck–Pisot indicator diagrams

On $\Lambda_{\mathbb{Z}}^{\text{real}} = \mathbb{N}\cdot {}^3\pi$, set $u = z/{}^3\pi$ so $h(u) = N^u$ maps $\mathbb{N} \to \mathbb{Z}$.
- **Isotropic type:** $\tau(h) = \log N \approx 1.534 \times 10^{18}$, exceeding Pólya's $\log 2$, Pisot's $\tau^* \approx 0.843357$, and Carlson's $2\log\phi \approx 0.962424$ by eighteen orders of magnitude. (The same function $h(u) = N^u$ maps $\mathbb{N} \to \mathbb{Z}$ for every integer $N \ge 2$ without invoking $\pi$.)
- **Directional Phragmén–Lindelöf indicator and transfinite diameter:** The indicator function is $h_h(\theta) = (\log N)\cos\theta$, and the conjugate indicator diagram is the singleton $K_h = \{\log N\} \subset \{|\operatorname{Im} w| < \pi\}$. Its exponential image $e^{K_h} = \{N\}$ has transfinite diameter $\operatorname{cap}(e^{K_h}) = 0 < 1$. The Pisot (1946) – Buck (1948) theorem therefore applies to $h$, and concludes that $h(u) = \sum P_j(u)\alpha_j^u$ where each $\alpha_j \in e^{K_h}$ is an algebraic integer. Because $N \in \mathbb{Z}$ is already an algebraic integer, the theorem is satisfied identically with zero contradiction.
- **Unscaled $f(z) = \pi^z$ on $\mathbb{N}$:** Isotropically, $\log\pi \approx 1.144730 > \log 3 > 2\log\phi > \tau^* > \log 2$, with $\operatorname{cap}(\exp(\overline{D(0, \log\pi)})) \approx 1.548558 > 1$. Directionally, $K_f = \{\log\pi\}$ has $\operatorname{cap}(e^{K_f}) = \operatorname{cap}(\{\pi\}) = 0 < 1$, but Pisot–Buck requires $f(\mathbb{N}) \subset \mathcal{O}_K$ so that Pólya–Carlson and Fekete's theorem restrict the poles of $\sum_{n \ge 0} f(n)\zeta^{-n-1}$ to algebraic integers. For $f(\mathbb{N}) \subset \mathbb{Z}[\pi]$, the generating series $\sum_{n \ge 0} \pi^n \zeta^{-n-1} = (\zeta - \pi)^{-1}$ is already rational with a simple pole at $\pi \in e^{K_f}$, consistent with any transcendental base.

### 3.2 Complex half-lattice and full lattice incorporating $i\pi/\log\pi$

Consider $g(w) = e^w$ on the half-lattice $W_{\mathbb{Z}}^+ = \mathbb{N}\log N + i\pi\mathbb{Z}$ and the full 2D lattice $W_N = \mathbb{Z}\log N + i\pi\mathbb{Z}$ of covolume $\Delta = \pi\log N \approx 4.820 \times 10^{18}$.

1. **Universal Carlson boundary on vertical slices:** Along each vertical line $u = n + v\frac{i\pi}{\log N}$, the slice $g_n(v) = N^n e^{i\pi v} = N^n (-1)^v$ has rotated indicator $h_{g_n}(\phi) = \frac{\pi}{\log N}(\log N)\cos(\phi + \pi/2) = -\pi\sin\phi$. The factor $\log N$ (and $\log\pi$) cancels identically. Its exponential type is $\pi \approx 3.14159$ for every base $b > 1$ and every $N \ge 2$, sitting on the exact boundary $|\operatorname{Im} w| = \pi$ of Carlson's uniqueness strip $|\operatorname{Im} w| < \pi$ and far above the $\mathbb{Z}$-integrality threshold $2\log\phi \approx 0.96242$. Thus the vertical half-period $i\pi/\log\pi$ produces no Carlson or Pólya contraction.
2. **Why order-1 growth does not violate Fukasawa–Gel'fond–Gramain:** Although $g(w) = e^w$ has order $1$ (so $\limsup_{R\to\infty} R^{-2}\log|g|_R = 0 < \frac{\pi}{2e\Delta}$), and although on the full lattice $W_N$ a single denominator $D(R) = N^{\lfloor R/\log N \rfloor} \le e^R$ of order $1$ ($\log D(R) = O(R) = o(R^2)$) clears all denominators on $W_N \cap B(0, R)$ so that $D(R)g(W_N \cap B(0, R)) \subset \mathbb{Z}$, Gramain's (1981) theorem does not apply for two distinct structural reasons:
   - *Half-lattice failure:* $g(w) = e^w$ itself is an explicit order-1 entire function mapping $\mathbb{N}\log N + i\pi\mathbb{Z} \to \mathbb{Z}$ for every integer $N \ge 2$, demonstrating that no order-2 Gramain bound holds on a half-lattice.
   - *Lattice-point algebraicity requirement (contrast with Gel'fond's 1929 proof for $e^\pi$):* Gramain (1981) and Gel'fond (1929) require the lattice $\Lambda$ itself to be homothetic to $\mathcal{O}_K$ for an imaginary quadratic field $K$ (period ratio $\tau = \omega_2/\omega_1 \in K \setminus \mathbb{R}$). In Gel'fond's 1929 proof of the transcendence of $e^\pi$, the two exponents $w_1 = \pi$ and $w_2 = i\pi$ have ratio $w_2/w_1 = i \in \mathbb{Q}(i)$, so $\mathbb{Z}\pi + \mathbb{Z}i\pi = \pi\mathbb{Z}[i]$ is homothetic to $\mathbb{Z}[i]$ and Newton divided-difference denominators $\prod_{l \ne j}(z_j - z_l)$ lie in $\mathbb{Z}[i]$. For ${}^4\pi = N$, the two $\mathbb{Z}$-valued exponents $w_4 = \log N$ and $w_0 = i\pi$ have period ratio $i\pi/\log N$, which is **proved transcendental** for every integer $N \ge 2$ by the Gel'fond–Schneider theorem (if $i\pi/\log N = \beta \in \overline{\mathbb{Q}}$, then $N^\beta = -1$ with $\beta \notin \mathbb{Q}$). Consequently $W_N$ is never homothetic to any imaginary quadratic lattice, and the same holds for every non-real pair $(w_j, w_0)$ ($j \in \{1, 2, 3\}$), whose values $e^{w_j} \in \{\pi, \pi^\pi, {}^3\pi\}$ also fail to lie in $\mathcal{O}_K$.
   - *Periodicity collapse in Schneider's method:* If one avoids the transcendental coordinates $w \in W_N$ by forming an auxiliary polynomial $P(g(w))$ without $w$ (Waldschmidt 1978), $2\pi i$-periodicity collapses the $\asymp R^2$ points of $W_N \cap B(0, R)$ onto only $O(R)$ distinct values $\pm N^n$, forcing $\deg P \asymp R$ and raising the growth of $P(g(w))$ from $O(R)$ to $O(R^2)$, exactly canceling the $O(R^2)$ Schwarz-lemma gain.

---

## 4. Wall 3: Ring-valued divided differences, auxiliary functions, and transcendence measures on $\mathbb{Z}[\pi]$

To escape Wall 1 while remaining with $f(z) = \pi^z$ on $\Lambda_1 = \mathbb{N} + \alpha\mathbb{N}$ or $\Lambda_{\text{mix}}$, one must invoke a transcendence measure on $\mathbb{Z}[\pi]$ (such as Mahler 1953 / Fel'dman / Waldschmidt: $\log|P(\pi)| \ge -c D(\log H + D\log D)$) in place of the Liouville lower bound $|a| \ge 1$ on $\mathbb{Z}$.

### 4.1 Immediate kill by proved Mahler control ($b = e$, $\alpha = \log 2$)

Set $b = e$, $N = 2$, and $\alpha = \log 2$. Then $e^\alpha = 2 \in \mathbb{Z}$ holds unconditionally, $f(z) = e^z$ maps $\mathbb{N} + (\log 2)\mathbb{N} + i\pi\mathbb{Z} \to \mathbb{Z}[e]$ with exponential type $1 < \log\pi$, point density on $\Lambda_1$ exceeding that of $\pi$ by $1.9 \times 10^{18}$, and $e$ obeys Mahler's (1932) sharp transcendence measure $\log|P(e)| \ge -D\log H - c D^2\log(D+1)$ (stronger than what is known for $\pi$). Therefore no argument combining $f(\Lambda_1^{\mathbb{C}}) \subset \mathbb{Z}[b]$ with any transcendence measure of $b$ can refute ${}^4\pi = N$.

### 4.2 Exact divided-difference LCM theorem across all ranks $r \ge 2$ and aspect ratios

Take a rank-$r$ box grid $S = \left\{\sum_{s=1}^r m_s \omega_s : 0 \le m_s < M_s\right\} \subset \Lambda_{\text{mix}}$ of $L = \prod_{s=1}^r M_s$ nodes with $\mathbb{Q}$-linearly independent generators $\omega_1, \dots, \omega_r$ (no algebraic factorization among distinct primitive linear forms $\sum u_s \omega_s$ in the polynomial UFD $\mathbb{Z}[\omega_1, \dots, \omega_r]$).

**Proposition 2 (Exact LCM factor count and $L\log L$ growth for $r \ge 3$).**
1. *In the UFD $\mathbb{Z}[\omega_1, \dots, \omega_r]$, the least common multiple $D_{\text{prim}} = \operatorname{lcm}_{1 \le i \le L} \prod_{j \ne i}(z_i - z_j)$ (up to rational integer factors) contains each primitive linear form $\mathbf{u}\cdot\boldsymbol{\omega}$ (up to sign) with multiplicity $e(\mathbf{u}) = \min_{s: u_s \ne 0} \lfloor (M_s - 1)/|u_s| \rfloor$. Writing every nonzero difference vector $\mathbf{v} \in \prod_{s=1}^r (-(M_s - 1), M_s - 1)$ uniquely as $t\mathbf{u}$ with $t = \gcd(|v_1|, \dots, |v_r|) \ge 1$ gives the exact identity:*
   $$\sum_{\mathbf{u}\text{ primitive}/\{\pm 1\}} e(\mathbf{u}) = \frac{\prod_{s=1}^r (2M_s - 1) - 1}{2} = 2^{r-1} L + O(L^{1 - 1/r}).$$
2. *By AM–GM, $\max_s (M_s |\omega_s|) \ge L^{1/r}\prod_{s=1}^r |\omega_s|^{1/r}$, so for every aspect ratio $(M_1, \dots, M_r)$,*
   $$\log|D_{\text{prim}}| \ge \frac{2^{r-1}}{r} L \log L + O(L),$$
   *whereas Cauchy's integral on $|z| = R + L/\log b$ bounds the $L$-th divided difference by*
   $$\log|[z_1, \dots, z_L](b^z)| \le -L\log L + (1 + \log\log b) L + R\log b + O(\log L).$$
   *Hence for every rank $r \ge 3$ — including the 3D complex grid $\mathbb{N} + {}^3\pi\mathbb{N} + \frac{i\pi}{\log\pi}\mathbb{Z}$ ($2^{r-1}/r = 4/3$), the 4D real tower grid ($2^{r-1}/r = 2$), and the 5D complex mixed grid $\Lambda_{\text{mix}}$ ($2^{r-1}/r = 16/5 = 3.2$) — the cleared divided difference grows at rate at least $\exp\left(+\left(\frac{2^{r-1}}{r} - 1\right) L\log L\right)$.* (Verified numerically in `mpmath` on the 3D complex grid $z_{m,n,k} = m + n\log 2 + k i\pi$ for $b = e$: already at $4 \times 4 \times 3$, $L = 48$, exact degree $= 122 = (7 \cdot 7 \cdot 5 - 1)/2$, $\log|[z_1,\dots,z_L]f| = -134.31$, $\log|D_{\text{prim}}| = +155.06$, net $\log|D_{\text{prim}}\cdot \text{dd}| = +20.75 > 0$.)

**Proposition 3 (Exact closed-form lower bound for rank $r = 2$ across all aspect ratios).** *For $r = 2$ on the real grid $z_{m,n} = m + n\alpha$ ($0 \le m < M$, $0 \le n < K$, $L = MK$, aspect ratio $\rho = M/(\alpha K) > 0$), Hermite–Genocchi gives the strict lower bound $[z_1, \dots, z_L](b^z) \ge (\log b)^{L-1}/\Gamma(L)$ (since $b^{\sum t_i z_i} \ge 1$). The $L\log L$ terms cancel identically, yielding:*
$$\liminf_{L \to \infty} \frac{1}{L}\log\left|D_{\text{full}}(\alpha)\cdot [z_1, \dots, z_L](b^z)\right| \ge \log(\log N) + g(\rho),$$
*where*
$$g(\rho) = 1 + \log\rho + \int_0^1 \int_{-1}^1 \log|x + y/\rho|\,dx\,dy = \frac{(\rho+1)^2\log(\rho+1) - (\rho-1)^2\log|\rho-1|}{2\rho} - \log\rho - 2.$$
*Because $g(1/\rho) = g(\rho)$ and $g'(\rho) = \frac{\rho^2 - 1}{2\rho^2}\log\left(\frac{\rho+1}{\rho-1}\right) > 0$ for all $\rho > 1$, the unique global minimum over all $\rho > 0$ is $g(1) = 2\log 2 - 2 = \log(4/e^2) \approx -0.613706$. Subtracting the rational gcd shift $-2\zeta'(2)/\zeta(2) \approx 1.139922$ for the primitive LCM $D_{\text{prim}}(\alpha)$ gives a uniform lower bound $\log(\log N) - 1.753628$:*
- *For ${}^4\pi = N$:* $\log(\log N) \approx 41.8745$, giving exponential growth at rate at least $\exp(+40.12 L) \to +\infty$ for every aspect ratio $\rho > 0$ (likewise $+0.65 L$ at $b = 2$, $N = 65536$; $+28.00 L$ at $b = 3$).
- *Even when $N = 2$* (where $\log(\log 2) - 1.7536 \approx -2.12 < 0$, e.g. $b = e$ or $b = t_2$), the cleared numerator $P(\alpha, b) \in \mathbb{Z}[\alpha, b]$ has $\asymp L^{3/2}$ monomials ($\deg_\alpha \sim L$, $\deg_b \sim \sqrt{L}$), so Dirichlet's box principle permits nonzero values as small as $\exp(-c L^{3/2}\log L) \ll \exp(-2.12 L)$.

Likewise, finite forward differences require no denominator clearing but yield $\Delta_1^{M-1}\Delta_\alpha^{K-1}(b^z)|_{z=0} = (b-1)^{M-1}(N-1)^{K-1} \to +\infty$ (since $\pi - 1 \approx 2.1416 > 1$); small-step differences $\delta = p - q\alpha$ using convergents to $\alpha$ yield $(\pi^p - N^q)^r \approx (N^q \delta \log\pi)^r$, which remains $\ge 1$ for all $q < N$ and reduces to stop-list items 13 and 14.

### 4.3 Auxiliary functions $F(z) = \sum_{d=0}^{D_1}\sum_{j=0}^{D_2} p_{d,j} z^d b^{jz}$

On the $M \times K$ grid ($L = MK$, $R = M + K\alpha$):
- Setting $D_1 = 0$ leaves a polynomial in $b^z$, so $L$ distinct values $b^m N^n$ force $D_2 \ge L$, multiplying the exponential type to at least $L\log b$ and making $\log|F|_{\lambda R} \ge L\lambda R\log b > L\log\lambda$ for all $\lambda > 1$.
- Setting $D_1 > 0$ with $D_1 D_2 > L$ introduces $\alpha$ into $F(m + n\alpha) \in \mathbb{Z}[\alpha, b]$; optimizing $\lambda > 1$ requires $D_2 R\log b < L - D_1$, forcing $D_1 > R\log b$ and giving $\gtrsim D_1 D_2 M > M^2 K$ monomials in $\mathbb{Z}[\alpha, b]$ with Dirichlet floor far below any Schwarz upper bound (verified numerically at $M = K = 100$: analytic bound $+1.53 \times 10^{20}$ vs 1-variable ideal Dirichlet floor $-1.53 \times 10^{22}$ for $\pi$; $-8.97 \times 10^2$ vs $-6.93 \times 10^5$ for $b = e, \alpha = \log 2$).

---

## 5. Wall 4: Coupling $w_0 = i\pi = i \cdot e^{\log\pi}$ and remaining L3 sub-families

### 5.1 Coupling $w$ and $e^w$ reduces to Stop-List Items 1, 4, and 10

The sole algebraic property present at $b = \pi$ (under ${}^4\pi = N$) and absent at a generic super-root $t_N$ is that the imaginary generator $w_0 = i\pi$ of $W(\pi)$ equals $i$ times the value $e^{w_1} = \pi$, dropping $\operatorname{trdeg}_{\mathbb{Q}}\mathbb{Q}(W, e^W)$ from $5$ to at most $4$. Exploiting this identity requires working simultaneously with the two entire functions $(w, e^w)$ on the rank-5 subgroup $W(\pi) = \mathbb{Z}(i\pi) + \sum_{j=0}^3 \mathbb{Z}({}^j\pi\log\pi) \subset \mathbb{C}$, i.e., a 1-parameter subgroup of $\mathbb{G}_a \times \mathbb{G}_m$. This falls directly inside three already-closed stop-list barriers:
- **Stop-list item 1 (`Lock 1`):** defect-1 countable ELA barrier models satisfy $\operatorname{trdeg}_{\mathbb{Q}}\mathbb{Q}(W(\pi), e^{W(\pi)}) = 4$ with ${}^4\pi_K = N$;
- **Stop-list item 4 (`Universal Lock 4C`):** homomorphisms into $\mathbb{G}_a^{d_0} \times \mathbb{G}_m^{d_1}$ with algebraic tangent data fail in every dimension;
- **Stop-list item 10 (Schneider–Gel'fond–Waldschmidt–Philippon–Laurent collinear ceiling):** $W(\pi)$ contains no $2 \times 2$ product grid (`no_2x2_product_grid_in_free_tower_height`), and on any collinear $1 \times r$ lattice the transcendence-degree exponent is capped by $(2r+1)/(r+1) = 11/6 < 2$ at $r = 5$, short of the required $> 4$.

### 5.2 Geometric progressions, Hurwitz functions, difference equations, and several variables

1. **Geometric progressions — Gel'fond (1933), Wallisser (1985), Gramain (1990), Bézivin (1990), Welter (2000):** These require zero-order growth $\log M(r) < \frac{(\log r)^2}{4\log q}$ for $f(q^n) \in \mathbb{Z}$. The function $\pi^z$ has order $1$; the power map $z \mapsto z^{{}^3\pi}$ (taking $\pi^n \mapsto N^n$) has a branch point at $z = 0$ because ${}^3\pi \notin \mathbb{Z}$; and the $q$-Newton entire interpolant $f_{q, N}(z) = \sum_{k \ge 0} \frac{\prod_{j=0}^{k-1}(N - q^j)}{\prod_{j=0}^{k-1}(q^k - q^j)} \prod_{j=0}^{k-1}(z - q^j)$ satisfying $f_{q, N}(q^n) = N^n$ has exact growth $\log M(r) \sim \frac{(\log r)^2}{2\log q}$ (verified numerically at $q = \pi, N = 5$ up to $r = \pi^{50}$, ratio $0.981 \to 1$), twice Gel'fond's threshold and valid for every pair $(q, N) \in (1, \infty) \times \mathbb{Z}_{\ge 2}$ independently of ${}^4\pi = N$.
2. **Hurwitz functions — Straus (1950), Sato (1964, 1971), Waldschmidt (2020):** For $g(w) = e^w$, all derivatives lie in $\mathbb{Z}$ at $\{\log m + i\pi k : m \ge 1, k \in \mathbb{Z}\}$ unconditionally for every $N$; Straus–Sato requires algebraic basepoints, whereas $\log N$ and $i\pi$ are transcendental. The tree tower functions $T_k(s) = s \cdot {}^k(e^s)$ are Hurwitz at $s = 0$ but have infinite order (test A3; stop-list item 7).
3. **Systems of difference equations — Bézivin–Gramain (1993):** The function $f(z) = \pi^z$ satisfies $f(z+1) - \pi f(z) = 0$, $f(z + {}^3\pi) - N f(z) = 0$, and $f(z + i\pi/\log\pi) + f(z) = 0$. Bézivin–Gramain concludes that any entire solution is a quotient of an exponential polynomial by a polynomial, which $f(z) = \pi^z$ already is (likewise for $t_N^z$, $2^z$, $3^z$).
4. **Several complex variables — Avanissian–Gay (1975), Moreau (1980), Waldschmidt (1980):** The lift $F(z_1, z_2) = N^{z_1}(-1)^{z_2}$ maps $\mathbb{N} \times \mathbb{Z} \to \mathbb{Z}$ with partial types $(\log N, \pi) \gg (\log 2, 2\log\phi)$ for every $N \ge 2$; the 5-variable lift $F(z_0, \dots, z_4) = (-1)^{z_0}\pi^{z_1}(\pi^\pi)^{z_2}({}^3\pi)^{z_3}N^{z_4}$ decouples completely and holds identically at every $t_N$; and the bilinear order-2 function $e^{z_1 z_2}$ admits no $2 \times 2$ product grid inside $W(\pi)$ (stop-list item 10).
5. **Positive controls (A6):** Transplanting every L3 mechanism to ${}^3\pi = M$ ($\log M \approx 41.74$), $\pi^\pi = M$ ($\log M \approx 3.60$, height-2 super-root $s_2 \approx 1.5596$ with $\log s_2 \approx 0.4444 < \log 2$), or ${}^4 e = M$ ($\log M \approx 3.814 \times 10^6$) produces no contradiction in any case, matching the fact that the structural frontier for base $\pi$ remains at height $1$.

---

## 6. Verdict and condition for re-entry

**Verdict: Lens L3 is closed (`KILL`).** No theorem in the Pólya–Hardy–Carlson–Gel'fond–Selberg–Pisot–Buck–Gramain–Bézivin–Welter–Waldschmidt family can exclude ${}^4\pi = N$. Any re-entry would require a genuinely new finite-order analytic obstruction that (a) fails at every super-root $t_N$ and at $b = e, \alpha = \log 2$, (b) uses the coupling $w_0 = i\pi = i\cdot e^{\log\pi}$ directly without reducing to a collinear $1 \times 5$ subgroup of $\mathbb{G}_a \times \mathbb{G}_m$, and (c) achieves an arithmetic-versus-analytic exponent exceeding $4$ rather than the $(2r+1)/(r+1) < 2$ ceiling.
