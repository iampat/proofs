# Round 7 Generation B, Lens L4 (Iteration Theory): Audit and Resurrection Analysis

- **Deliverable:** `R7.2` (bearing `crux`), Phase C, Generation B (family rotation and resurrection).
- **Author:** Gemini 4 Neon (`xhigh`).
- **Date:** `2026-11-30`.
- **Target:** There is no integer $N$ with ${}^4\pi = \pi^{\pi^{\pi^\pi}} = N$.
- **Crux:** Exclude ${}^3\pi \cdot \log\pi = \log N$ ($N \in \mathbb{Z}$) by an argument valid in $\mathbb{C}$ that fails in every barrier model and at every real fourth super-root $t_N$.
- **Outcome:** `CONFIRMED_KILL`. No idea card survives tests A1 to A6.
- **Audit verdict on `fable_kill_L4.md`:** `VERIFIED_WITH_MINOR_GAPS`. Every proved proposition and fact holds; five bounded gaps and editorial discrepancies are recorded and closed in Section 2 without reopening the lens.
- **Checks run:** `fable_checks_L4.py` (passed, `0.68 s`) and `genB_checks_L4.py` (passed, `0.41 s`; interval-certified via `mpmath.iv` where noted, high-precision `mpmath` floating point otherwise).

---

## 1. Plain-language summary

This Generation B review audited Claude Fable 5.2's Generation A kill of Lens L4 (`fable_kill_L4.md` and `fable_checks_L4.py`) and examined the three open doors it left for resurrection: Écalle's resurgence theory, thermodynamic formalism for exponential maps, and iteration-theoretic objects on which $b \mapsto e^{ib}$ acts naturally.

All mathematical proofs in `fable_kill_L4.md` hold as stated, and `fable_checks_L4.py` passes every assertion. Five bounded gaps were identified in Fable's analysis (the piecewise conjugacy in Proposition B is not $C^1$, higher-period parabolic cycles require class-$\mathcal{S}$ Fatou classification beyond Fact 3, global complex non-conjugacy over $\mathbb{C}$ via Douady–Goldberg is omitted, the ray placement of super-roots requires $N \ge 2$, and `fable_checks_L4.py` has section-numbering drift relative to `fable_kill_L4.md`). None of these gaps creates an escape route.

None of the three open doors yields a mechanism that passes tests A1 to A6. Parabolic Écalle–Voronin invariants do not occur on $b > e^{1/e}$, while unfolded horn maps and Écalle's canonical conjugacy at $+\infty$ vary analytically along the ray and ignore $e^{ib} = -1$. Thermodynamic formalism for $E_b(z) = b^z$ produces global asymptotic invariants parametrized smoothly by $\lambda = \log b$ with no bifurcation on $(1/e, \infty)$, and periodic arithmetic potentials are incompatible with the cylinder period and Koopman dynamics. Candidate objects coupling $E_b$ to $b \mapsto e^{ib}$ — including the single entire map $H_b(z) = e^{2i b^z}$ (for which the asymptotic value $1$ is a repelling fixed point only at $b \in \pi\mathbb{Z}$) and the intertwining semigroup $\langle E_b, S_b, M_1, T \rangle$ — all collapse under a $2$-parameter deformation along $\alpha b = \pi$ that preserves every dynamical coincidence at controls $(2, \pi/2)$, $(3, \pi/3)$, and $(t_N, \pi/t_N)$, while pinning $\alpha = 1$ algebraically holds in Lock-1 countermodels and pinning it analytically via $M_1'(0) = i$ reproduces Lock 2 and Form F2.

---

## 2. Adversarial audit of `fable_kill_L4.md` and `fable_checks_L4.py`

### 2.1 Execution of `fable_checks_L4.py`

Running `fable_checks_L4.py` using `/Users/ali/workspace/iampat/proofs/pitower/.venv/bin/python` exited with code `0` in `0.68 s`, passing all assertions across its nine blocks: super-roots ($t_2, t_3, t_{10}, t_N$ for $N = 10^{10^{15}}$), uniform ray data, conjugacy $h_{\pi \to 2}$ at 2000 random points (relative defect $1.95 \times 10^{-61}$), ${}^3\pi$ integer and fractional parts, interleaving of the orbit of $-1$, Richardson-extrapolated fixed-point sum $\sum z_k^{-2} = 1 - 2\log b$, Poincaré interpolation $F_b(s) = P_b(w_0 \mu^s)$ at six bases, derivative sensitivities at $\pi$, and a null PSLQ check.

### 2.2 Claim-by-claim verification

| Item in `fable_kill_L4.md` | Verification result | Technical notes |
|---|---|---|
| Setup and Fact 1 (singular orbit $p_n = E_b^{\circ(n+1)}(0)$) | Verified | $E_b'(z) = \lambda E_b(z) \ne 0$; $0$ is the unique finite omitted asymptotic value. |
| Fact 2 (conformal conjugacy over $\mathbb{C}$) | Verified | Affine conjugacy $A(w) = \alpha w + \beta$ preserves $\lambda e^w$ only for $\alpha = 1, \beta = 0, \lambda' = \lambda$; antiholomorphic maps $w \mapsto \alpha\bar{w}+\beta$ also force $\lambda' = \lambda$ for real $\lambda$. |
| Fact 3 (no real fixed point; every fixed point repels) | Verified | Elementary argument using $\arg(we^{-w}) \equiv \theta - r\sin\theta \pmod{2\pi}$ and $|\theta - r\sin\theta| \le \pi + 1 < 2\pi$ is airtight for period-$1$ fixed points. |
| Proposition A (ray separation and multiplier sensitivity) | Verified | Modus tollens against $t_{N_*}$; differentiating $\lambda = \mu e^{-\mu}$ yields $d\mu/db = e^\mu/(b(1-\mu))$ ($|d\mu/db| \approx 0.2468$ at $\pi$). |
| Proposition B (real conjugacy $h : \mathbb{R} \to \mathbb{R}$) | Verified with Gap 1 | Piecewise map $h$ is a strictly increasing homeomorphism conjugating $E_b$ to $E_{b'}$ on $\mathbb{R}$ and mapping $p_n(b) \mapsto p_n(b')$. Not $C^1$ at orbit points (Gap 1 below). |
| Proposition C (height interpolation, $\phi_c$, Poincaré $P_b$) | Verified with Gap 2 | All three items hold: $a_2 = \lambda/(2(\mu-1))$, $a_n \in \mathbb{Q}(\lambda, \mu)$, $P_b$ omits only $0$ (Little Picard), so $P_b(w_0) = 1$ exists and $P_b(w_0/\mu) \in (2\pi i/\lambda)(\mathbb{Z}\setminus\{0\})$. Script convergence check justified via Denjoy–Wolff (Gap 2). |
| Proposition D (countability and density of integer-hitting bases) | Verified | $v_{n+1} - u_{n+1} \ge c^{u_n}((d/c)^{u_n} - 1) \to \infty$ gives density of $\bigcup_{n \ge 1} \{b : {}^n b \in \mathbb{Z}\}$ in $R$, while fixed-height super-roots remain discrete. |
| Facts 4 and 5 (family constant $\pi$; orbit of $-1$) | Verified | $\tau_b E_b'(0)/(2i) = \pi$ identically for $b > 1$; $p_{m-2} < E_b^{\circ m}(-1) < p_{m-1}$ holds by monotonicity since $0 < 1/b < 1$. |
| Fact 6 (trace identity $\sum z_k^{-2} = 1 - 2\log b$ and derivative) | Verified | $g(w) = we^{-w} - \lambda$ is entire of order $1$ with simple zeros for $\lambda > 1/e$ (since $g'(w) = 0 \implies w = 1 \implies \lambda = 1/e$) and $|w_k| \sim 2\pi|k|$, so genus is $1$ and Hadamard's exponential factor has degree at most $1$, giving $(g'/g)'(0) = -\sum w_k^{-2} = (2\lambda - 1)/\lambda^2$. |

### 2.3 Five bounded gaps identified and resolved

1. **Non-smoothness of Proposition B's piecewise conjugacy.** At $x = 0$, $h_{\pi \to 2}$ has left derivative $h'(0^-) = \log\pi / \log 2 \approx 1.6514961$ and right derivative $h'(0^+) = 1$; at $x = 1$, $h'(1^-) = 1$ and $h'(1^+) = \log 2 / \log\pi \approx 0.60551156$ (checked in `genB_checks_L4.py`). Thus $h$ is a homeomorphism, not a $C^1$ or real-analytic conjugacy. The Corollary's statement covering real-analytic Abel solutions and real-analytic fractional iterates holds, but relies on Kneser's real-analytic Abel function extended to all $b > e^{1/e}$ (Trappmann–Kouznetsov 2011; Paulsen–Cowgill 2017), which Fable only remarked for base $e$.
2. **Unproved convergence of backwards principal logs in `fable_checks_L4.py` check 7.** The `koenigs(b)` routine constructs $w_0$ by iterating the principal inverse branch $L_b(z) = (\log z)/\lambda$ backwards from $2\pi i/\lambda$. This works provably for every $b > e^{1/e}$ because $L_b$ maps the open upper half-plane $\mathbb{H}$ into the strip $\{0 < \operatorname{Im} z < \pi/\lambda\} \subset \mathbb{H}$, and $z_+ = -W_{-1}(-\lambda)/\lambda$ is an interior attracting fixed point of $L_b$ in that strip with $|L_b'(z_+)| = 1/|\mu_+| < 1$ (verified across all eight bases in `genB_checks_L4.py`), so $L_b^{\circ k}(z) \to z_+$ locally uniformly on $\mathbb{H}$ by the Denjoy–Wolff theorem.
3. **Omission of higher-period repelling cycles and global complex non-conjugacy.** Fact 3 establishes $|\mu| > 1$ only for fixed points (period $1$); ruling out parabolic periodic cycles of period $p \ge 2$ (needed for the Écalle–Voronin census row) uses the Speiser class-$\mathcal{S}$ Fatou classification (Baker–Rippon 1984; Eremenko–Lyubich 1992). Also, `fable_kill_L4.md` treats real conjugacy (Proposition B) and conformal affine conjugacy (Fact 2) without addressing global topological or quasiconformal non-conjugacy on $\mathbb{C}$ (Douady–Goldberg 1988). As already established in `kill_L4.md` Section 4, Douady–Goldberg's global topological strip-crossing invariants do distinguish distinct real parameters $b_1 \ne b_2 > e^{1/e}$, but between $\pi$ and $t_{N_*}$ they coincide identically through iterate $4$, differ by at most $1$ at iterate $5$, and diverge macroscopically only at iterate $6$, making them circular with Stop-list entry 14.
4. **Implicit condition $N \ge 2$ for super-root placement in $R$.** `fable_kill_L4.md` places "every real super-root $t_N$" in $R = (e^{1/e}, \infty)$. Strictly, $t_1 = 1 \notin R$. Interval arithmetic (`mpmath.iv`, `genB_checks_L4.py`) certifies $e^{1/e} \in [1.44466786100976, 1.44466786100977]$ and ${}^4(e^{1/e}) \in [1.98957349177657, 1.98957349177659] < 2$, which certifies $t_N \in R$ for every integer $N \ge 2$.
5. **Editorial numbering drift and decoy proximity in `fable_checks_L4.py`.** Comments and print labels in `fable_checks_L4.py` refer to Proposition B as `Proposition A`, Fact 3 as `Fact 1.3`, and Facts 4 to 6 as `Facts 3.1` to `3.3`. Its $(3, 4)$ decoy $t_N$ ($N = 10^{10^{15}}$) lies at distance $\approx 0.0698$ from $\pi$; in `genB_checks_L4.py` we additionally certify the near-$\pi$ super-root $t_{\mathrm{near}}$ from `kill_L4.md` via `mpmath.iv` sign change of ${}^3 x \log x - \log N_{\mathrm{near}}$, confirming $|\pi - t_{\mathrm{near}}| \in [6.557778380 \times 10^{-82}, 6.557778382 \times 10^{-82}]$.

None of these five gaps alters Fable's conclusion.

---

## 3. Resurrection hunt — Open Door (i): Écalle resurgence, alien derivatives, and Stokes constants

Four distinct constructions connect Écalle's resurgence theory to $E_b(z) = b^z$ and Kneser's Abel function. Each is tested directly against A1 to A6 and the controls.

### 3.1 Parabolic Écalle–Voronin invariants and alien derivatives at periodic points

Classical Écalle–Voronin moduli, horn maps, and alien derivatives $\Delta_{\pm 2\pi i k}$ of formal Fatou coordinates apply to germs tangent to a root of unity at a parabolic periodic point (Écalle 1981; Voronin 1981). For $f_\lambda(w) = \lambda e^w$ ($\lambda = \log b > 1/e$), the map belongs to Speiser class $\mathcal{S}$ with unique finite singular value $0$. Because $f_\lambda^{\circ n}(0) \to +\infty$ strictly monotonically along $\mathbb{R}_+$ (Fact 3), $0$ cannot belong to any attracting or parabolic basin, and the postsingular set $P(f_\lambda)$ is discrete in $\mathbb{C}$. By Fatou's classification for class $\mathcal{S}$ (Baker–Rippon 1984; Eremenko–Lyubich 1992), every periodic orbit of every period $p \ge 1$ is strictly repelling ($|\mu| > 1$) across the entire ray $b \in (e^{1/e}, \infty)$. Parabolic fixed points exist on $(0, \infty)$ only at $b = e^{1/e}$ ($z = e$, $\mu = 1$). Hence parabolic Écalle–Voronin invariants and parabolic alien derivatives vanish from the dynamics of $E_b$ at $b = \pi$, $2$, $3$, $e$, and every $t_N$ ($N \ge 2$).

### 3.2 Unfolded Écalle–Voronin horn maps and Kneser gluing transitions

When $b$ increases past $e^{1/e}$, the parabolic fixed point $z = e$ splits into the conjugate repelling pair $z_\pm(b) = -W_{\mp 1}(-\lambda)/\lambda$, and the parabolic Écalle–Voronin horn map unfolds analytically into the transition map between the upper and lower Koenigs Abel coordinates (Mardešić–Roussarie–Rousseau 2004). Explicitly, let $\Psi_b^+(z) = \lim_{k \to \infty} \mu_+^k (L_b^{\circ k}(z) - z_+)$ be the univalent Schröder coordinate on $\mathbb{H}$ with upper Abel coordinate $\alpha_+(z) = (\log \Psi_b^+(z))/\log \mu_+$, and let $\alpha_-(z) = \overline{\alpha_+(\bar{z})}$ be its Schwarz reflection on $\mathbb{H}_-$. On the horizontal overlap strip
$$U_b := \left\{z \in \mathbb{C} : \frac{\pi}{\lambda} < \operatorname{Im} z < \frac{2\pi}{\lambda}\right\} \subset \mathbb{H},$$
every $z \in U_b$ maps under $E_b$ into $\mathbb{H}_-$, so both $\alpha_+(z)$ and $\alpha_-(E_b(z)) - 1$ are holomorphic on $U_b$. Their transition $H_b(\alpha_+(z)) := \alpha_-(E_b(z)) - 1 - \alpha_+(z)$ is the unfolded horn map (directly encoding Kneser's $1$-periodic gluing data).

To eliminate all normalization and logarithm-branch ambiguities, differentiate with respect to $z$:
$$1 + H_b'(\alpha_+(z)) = R_b(z) := \frac{\frac{d}{dz}\big(\alpha_-(E_b(z))\big)}{\frac{d}{dz}\alpha_+(z)} = \frac{\big((\Psi_b^-)'(E_b(z)) \cdot \lambda E_b(z)\big) / \big(\Psi_b^-(E_b(z)) \log \overline{\mu_+}\big)}{(\Psi_b^+)'(z) / \big(\Psi_b^+(z) \log \mu_+\big)}.$$
Rescaling $\Psi_b^\pm$ or shifting $\alpha_\pm$ cancels identically. Evaluating at the canonical overlap basepoint $z_*(b) = \frac{3\pi i}{2\lambda} \in U_b$ (where $E_b(z_*(b)) = -i \in \mathbb{H}_-$) produces a branch-free, normalization-independent holomorphic invariant $b \mapsto H_b'(s_*)$ on a complex neighborhood of $(e^{1/e}, \infty)$.

**Numerical verification (`genB_checks_L4.py`, 180-digit working precision inside `d_alpha_upper`):**

| Base $b$ | Control role | $H_b'(s_*)$ (real, imag) | $|H_b'(s_*)|$ |
|---|---|---|---|
| $t_3$ | A5 negative | $(3.504961785, 3.041315020)$ | $4.640512274$ |
| $t_{10}$ | A5 negative | $(4.420104716, 3.197088857)$ | $5.455153789$ |
| $2$ | A5 negative | $(5.922165390, 3.437698225)$ | $6.847613598$ |
| $e$ | A6 positive | $(11.44862098, 4.456231547)$ | $12.28531326$ |
| $3$ | A5 negative | $(14.71661974, 5.091591120)$ | $15.57251414$ |
| $t_{\mathrm{near}}$ | A5 negative | $(16.76392997, 5.466414605)$ | $17.63266959$ |
| $\pi$ | Target | $(16.76392997, 5.466414605)$ | $17.63266959$ |

The Stokes/horn transition is non-zero and smooth across the entire ray, with
$$|H_\pi'(s_*) - H_{t_{\mathrm{near}}}'(s_*)| \approx 1.0415 \times 10^{-80} \approx 15.8825 \, |\pi - t_{\mathrm{near}}|.$$
At $t_{N_*}$, $H_\pi'$ and $H_{t_{N_*}}'$ differ by $O(|\pi - t_{N_*}|) < 10^{-666262452970848522}$. The unfolded horn map depends solely on $\lambda = \log b$, never invokes $e^{ib} = -1$ (fails A2), and has identical analytic structure at $b = 2, 3$, and $t_N$ (fails A5).

### 3.3 Écalle's canonical transexponential conjugacy at $+\infty$

In Écalle's theory of analyzable functions and strong iteration at $+\infty$ (Écalle 1992), one seeks a canonical conjugacy $h_b(E_b(x)) = E_{\mathrm{ref}}(h_b(x))$ between fast exponential germs at $+\infty$ (taking $E_{\mathrm{ref}}(x) = e^x$, or base $2$ via $E_2(x) = 2^x$). Writing $h_b(x) = \lambda x + \delta_b(x)$ for $E_{\mathrm{ref}} = E_e$ transforms $h_b(e^{\lambda x}) = e^{h_b(x)}$ into
$$\delta_b(x) = \log\lambda + \log\!\left(1 + \frac{\delta_b(e^{\lambda x})}{\lambda e^{\lambda x}}\right).$$
**Proposition 3.1 (Super-exponential convergence and analyticity of Écalle's conjugacy).** *For every $b > e$ (so $\lambda = \log b > 1$), the operator $(\mathcal{T}_b \delta)(x) = \log\lambda + \log(1 + \delta(e^{\lambda x})/(\lambda e^{\lambda x}))$ is a uniform contraction on bounded functions on $[X_0, \infty)$ for sufficiently large $X_0$, converging super-exponentially to a unique real-analytic conjugacy $h_{\mathrm{Écalle}, b}(x) = \lambda x + \delta_b(x)$ satisfying $h_{\mathrm{Écalle}, b}(b^x) = e^{h_{\mathrm{Écalle}, b}(x)}$. Pulling back via $h(x) = \log h(b^x)$ extends $h_{\mathrm{Écalle}, b}$ real-analytically to all of $\mathbb{R}$ (with $h_{\mathrm{Écalle}, b}(0) > 0$), and $b \mapsto h_{\mathrm{Écalle}, b}(x)$ extends holomorphically to a complex neighborhood of $(e, \infty)$ for each fixed $x \in \mathbb{R}$.*

*Proof.* On $B = \{\delta \in C_b([X_0, \infty)) : \|\delta\|_\infty \le 2\log\lambda\}$ with $X_0$ chosen so $2\log\lambda / (\lambda e^{\lambda X_0}) \le 1/2$, the Lipschitz constant of $\mathcal{T}_b$ in $\|\cdot\|_\infty$ is at most $2/(\lambda e^{\lambda X_0}) < 1$, and $\mathcal{T}_b$ preserves real-analyticity and holomorphic dependence on $\lambda$ in a strip around $(1, \infty)$. For $b > e$, $b^x > e^x$ for all $x > 0$; induction from $h_b(x) \ge \lambda x > x$ on $[X_0, \infty)$ gives $h_b(x) > x$ on $[0, \infty)$ and $h_b(0) = \lim_{n \to \infty} \log^{\circ n}(h_b(E_b^{\circ n}(0))) > 0$ (since $E_b^{\circ n}(0) > E_e^{\circ n}(0)$ for $n \ge 2$). Hence $h_b(b^x) > h_b(0) > 0$ for all $x \in \mathbb{R}$, so $h_b(x) = \log h_b(b^x)$ stays real-analytic on all of $\mathbb{R}$. Replacing $E_e$ by $E_2$ yields the identical statement on $(2, \infty)$. $\square$

Notably, $h_{\mathrm{Écalle}, b}$ is convergent rather than Gevrey-divergent, and its value at $1$ determines the asymptotic escape-speed shift $\tau(b) = \lim_{n \to \infty}(\operatorname{slog}_e({}^n b) - n) = \operatorname{slog}_e(h_{\mathrm{Écalle}, b}(1)) - 1$. In `genB_checks_L4.py` (120-digit working precision):
- $h_{\mathrm{Écalle}, e \to e}(1) = 1$, $h_{\mathrm{Écalle}, 3 \to e}(1) \approx 1.221729301870$, $h_{\mathrm{Écalle}, \pi \to e}(1) \approx 1.317661301007$,
- $|h_{\mathrm{Écalle}, \pi \to e}(1) - h_{\mathrm{Écalle}, t_{\mathrm{near}} \to e}(1)| \approx 4.2522 \times 10^{-82} \approx 0.6484 \, |\pi - t_{\mathrm{near}}|$,
- $h_{\mathrm{Écalle}, b \to 2}(1)$ behaves identically across $b \in \{2, e, 3, t_{\mathrm{near}}, \pi\}$ with $|h_{\pi \to 2}(1) - h_{t_{\mathrm{near}} \to 2}(1)| \approx 5.526 \times 10^{-82}$.

Any potential $1$-periodic Stokes discrepancy $\omega_b(s) = \operatorname{slog}_e(h_{\mathrm{Écalle}, b}(\operatorname{tet}_b(s))) - s$ between Écalle's and Kneser's normalizations likewise depends solely on $\lambda = \log b$ along the ray and ignores $e^{ib} = -1$.

### 3.4 Local Borel transforms of $P_b$ and $\sqrt{b - e^{1/e}}$ unfoldings

The Poincaré function $P_b(w)$ is entire (its Taylor series at $w = 0$ is convergent, with coefficients in $\mathbb{Q}(\lambda, \mu)$), and $\mu(b) = -W_{-1}(-\lambda)$ is a convergent branch in $\sqrt{\lambda - 1/e}$ on $|\lambda - 1/e| < 1/e$. No divergent Gevrey series with arithmetic Stokes constants separating $\pi$ from $t_N$ arises.

**Verdict on Open Door (i):** Closed. Every resurgent, horn-map, and transseries invariant of $E_b$ or Kneser's Abel map fails A2 and A5 ($b = 2, 3, t_N$).

---

## 4. Resurrection hunt — Open Door (ii): Thermodynamic formalism for $E_b(z) = b^z$

### 4.1 Cylinder Ruelle–Perron–Frobenius transfer operator and topological pressure

Under $w = \lambda z$, $E_b$ is conjugate to $f_\lambda(w) = \lambda e^w$ ($\lambda = \log b > 1/e$). Because $f_\lambda(w + 2\pi i) = f_\lambda(w)$ and $|f_\lambda'(z)| = |w|$ is constant across all preimages $z \in f_\lambda^{-1}(w)$, Euclidean preimage sums diverge. The thermodynamic formalism of Urbański–Zdunik (2004, 2007) and Mayer–Urbański (2010) passes to the quotient cylinder $P = \mathbb{C}/2\pi i\mathbb{Z}$, on which the Ruelle transfer operator for geometric potential $-t \log|F_\lambda'|$ is
$$(\mathcal{L}_{t, \lambda}\phi)(w) = \sum_{k \in \mathbb{Z}} |w + 2\pi i k|^{-t} \, \phi\!\left(\log\frac{w + 2\pi i k}{\lambda}\right) \qquad (t > 1).$$
For every $\lambda \in (1/e, \infty)$ (the non-hyperbolic escaping regime studied in Urbański–Zdunik 2007):
1. $J(f_\lambda) = \mathbb{C}$ has Hausdorff dimension $2$; the escaping set $I(f_\lambda)$ has Hausdorff dimension $2$ and Lebesgue measure $0$.
2. Topological pressure $P_\lambda(t)$ exhibits a universal phase transition at $t = 1$ ($P_\lambda(t) = +\infty$ for $t \le 1$; finite, strictly decreasing, and convex for $t > 1$), and Bowen's formula gives $P_\lambda(\operatorname{HD}(J_r(f_\lambda))) = 0$ for the radial Julia set $J_r(f_\lambda)$.
3. Every base $b \in \{2, 3, e, \pi\} \cup \{t_N : N \ge 2\}$ lies in the single bifurcation-free ray $\lambda \in (1/e, \infty)$, and $b$ enters $\mathcal{L}_{t, \lambda}$ solely through $\lambda = \log b$.

### 4.2 Holomorphic and non-holomorphic Ruelle periodic-point traces

The Ruelle dynamical zeta function $\zeta_{t, \lambda}(s) = \exp\big(\sum_{n \ge 1} \frac{s^n}{n} \sum_{F_\lambda^n(w)=w} |(F_\lambda^n)'(w)|^{-t}\big)$ and its holomorphic counterpart built from fixed-point sums $\Sigma_m(\lambda) = \sum_k w_k^{-m}$ ($m \ge 2$) depend analytically on $\lambda \in (1/e, \infty)$.

**Proposition 4.1 (Rationality of holomorphic fixed-point traces).** *For every integer $m \ge 2$ and $\lambda > 1/e$, the fixed-point power sum $\Sigma_m(\lambda) = \sum_{k \in \mathbb{Z}} w_k^{-m}$ over all fixed points $w_k = -W_k(-\lambda)$ of $f_\lambda$ is a polynomial of degree $m - 1$ in $\lambda$ divided by $\lambda^m$, determined by the Taylor expansion $g'(w)/g(w) = A - \sum_{m \ge 2} \Sigma_m(\lambda) w^{m-1}$ of $g(w) = w e^{-w} - \lambda$.*

*Proof.* Since $g(w) = w e^{-w} - \lambda$ is entire of order $1$ with simple zeros $\{w_k\}$ and $\sum |w_k|^{-2} < \infty$, Hadamard's factorization gives $g'(w)/g(w) = A + \sum_k ((w - w_k)^{-1} + w_k^{-1}) = A - \sum_{m \ge 2} (\sum_k w_k^{-m}) w^{m-1}$ on $|w| < \min_k |w_k|$. Expanding $g'(w)/g(w) = -\lambda^{-1} (1-w)e^{-w} (1 - \lambda^{-1} w e^{-w})^{-1}$ in powers of $w$ yields explicit rational functions in $\mathbb{Q}(\lambda)$:
$$\Sigma_2(\lambda) = \frac{1 - 2\lambda}{\lambda^2}, \qquad \Sigma_3(\lambda) = \frac{1 - 3\lambda + \frac{3}{2}\lambda^2}{\lambda^3}, \qquad \Sigma_4(\lambda) = \frac{1 - 4\lambda + 4\lambda^2 - \frac{2}{3}\lambda^3}{\lambda^4}. \qquad \square$$
Both the exact holomorphic traces ($\Sigma_3, \Sigma_4$) and the non-holomorphic Dirichlet trace $Z_1(2, \lambda) = \sum_k |w_k|^{-2}$ were verified in `genB_checks_L4.py` across $b = 2, 3, t_{\mathrm{near}}, \pi$, showing smooth parameter variation with $|Z_1(2, \pi; K=50) - Z_1(2, t_{\mathrm{near}}; K=50)| \approx 1.0597 \times 10^{-82} \approx 0.1616 \, |\pi - t_{\mathrm{near}}|$. Because all periodic orbits of all periods are strictly repelling on $(1/e, \infty)$, every higher-period Ruelle trace likewise varies smoothly on $(1/e, \infty)$ without coupling to $e^{ib} = -1$.

### 4.3 Custom arithmetic potentials, Koopman non-invariance, and asymptotic insensitivity

Two structural obstructions block injecting the integrality predicate $e^{2\pi i z} = 1$ as a potential or observable in thermodynamic formalism:

1. **Koopman non-invariance and period mismatch.** The Koopman composition operator $(U_b f)(z) = f(b^z)$ does not preserve the space of $1$-periodic functions even at integer bases $b = 2, 3$: for $f(z) = e^{2\pi i z}$, $(U_b f)(z + 1) = e^{2\pi i b \cdot b^z} \ne e^{2\pi i b^z} = (U_b f)(z)$ (checked in `genB_checks_L4.py` at $z_0 = 0.23$ for $b = 2, 3, \pi$). Nor does $e^{2\pi i z}$ descend to the cylinder $\mathbb{C}/\tau_b \mathbb{Z}$ ($\tau_b = 2\pi i/\lambda$): shifting by $\tau_b$ multiplies $e^{2\pi i z}$ by $e^{-4\pi^2/\lambda} < 10^{-10}$ rather than $1$.
2. **Global and asymptotic insensitivity to a single finite-time hit.** Pressure, conformal measures, equilibrium states, and Birkhoff averages are asymptotic ($n \to \infty$) invariants of the global map. They cannot exclude a single integer hit ${}^4 b = N$ at finite iterate $n = 4$ (note that at $t_N$, ${}^n t_N$ for $n \ge 5$ need not be integral even though ${}^4 t_N = N$).

**Verdict on Open Door (ii):** Closed. Thermodynamic formalism fails A2 and A5 ($b = 2, 3, t_N$), and quantitative pressure or trace invariants separating $\pi$ from $t_{N_*}$ reduce to Stop-list entry 14.

---

## 5. Resurrection hunt — Open Door (iii): Objects on which $b \mapsto e^{ib}$ acts naturally

We actively constructed candidate iteration-theoretic objects coupling $E_b(z) = b^z$ with $b \mapsto e^{ib}$ and tested whether any survives A1 to A6.

### 5.1 Constructed candidates

1. **Single entire coupled map $H_b(z) = e^{2i b^z}$ (and $K_b(z) = e^{i b^z}$).** Using the identity $b \cdot {}^4 b = b^{1 + {}^3 b} = E_b(1 + E_b^{\circ 3}(1))$, the fixed, parameter-free map $M(w) = e^{2iw}$ (with $M_1(w) = e^{iw}$) composes with $E_b$ to give $H_b = M \circ E_b$. Its finite asymptotic values are $0$ and $1$, with no critical points. At $b = \pi$ (and at no other $b \in (3, 4)$), $K_b(1) = e^{ib} = -1$ and $H_b(1) = 1$, so the asymptotic value $1$ becomes a repelling fixed point of $H_\pi$ with multiplier $H_\pi'(1) = 2\pi i \log\pi$ ($|H_\pi'(1)| \approx 7.1925 > 1$). The target ${}^4\pi \in \mathbb{Z}$ becomes the preimage condition $H_\pi(1 + E_\pi^{\circ 3}(1)) = 1$, i.e. $1 + {}^3\pi \in H_\pi^{-1}(1) \cap \mathbb{R} = \{1 + \log_\pi(k) : k \in \mathbb{Z}_{\ge 1}\}$.
2. **Intertwining semigroup $\mathcal{G}_b = \langle E_b, S_b, M_1, T \rangle$ and Fable's two-member family.** Let $S_b(z) = e^{ibz}$, $Q_b(z) = e^{2ibz}$, $M_1(z) = e^{iz}$, and $T(z) = z + 1$. Then $E_b(z+1) = b E_b(z)$ yields the exact functional intertwining identity
   $$S_b \circ E_b = M_1 \circ E_b \circ T, \qquad H_b = Q_b \circ E_b \circ T^{-1}.$$
   In Fable's two-member exponential formulation ($f_\lambda(w) = \lambda e^w$ at $\lambda_1 = \log\pi$ on the escaping ray $R_{\underline{0}}$ and the pre-fixed Misiurewicz parameter $\lambda_2 = 2\pi i$ with $0 \mapsto 2\pi i \mapsto 2\pi i$), the coupling is $\lambda_2 = 2i e^{\lambda_1} = f_{2i}(\lambda_1)$ and the target is $f_{\lambda_2}(\exp(f_{\lambda_1}^{\circ 4}(0))) = \lambda_2$.
3. **Commuting maps, semigroup Julia sets, period torus, skew-products, and parameter-plane renormalization.**
   - *Commutation and semigroup Julia set:* $E_b$ and $S_b$ do not commute (two exponentials $e^{\lambda_1 z}, e^{\lambda_2 z}$ commute only when $\lambda_1 = \lambda_2$). Since $J(E_b) = \mathbb{C}$ for all $b > e^{1/e}$, every semigroup containing $E_b$ has $J(\mathcal{S}) = \mathbb{C}$ and empty Fatou set identically along the ray.
   - *Period-lattice torus:* The vertical period $\tau_b = 2\pi i/\log b$ of $E_b$ and horizontal period $\sigma_b = 2\pi/b$ of $S_b$ span a rectangular lattice with modular parameter $\omega(b) = \tau_b/\sigma_b = i b/\log b$. This varies smoothly in $b$, never uses $e^{ib} = -1$, and $E_b$ does not descend to $\mathbb{C}/(\mathbb{Z}\sigma_b + \mathbb{Z}\tau_b)$ because $E_b(z + \sigma_b) = b^{2\pi/b} E_b(z)$.
   - *Parameter-plane map $\lambda \mapsto 2i e^\lambda$:* This map is not a symmetry of the bifurcation locus of $f_\lambda(w) = \lambda e^w$ (for example, it maps the parabolic cusp $\lambda = 1/e$ to $2i e^{1/e}$, which is not a parabolic cusp).
   - *Near-parabolic renormalization and skew-product cocycles:* Both $E_\pi$ and $S_\pi$ have only repelling cycles (since $0 \mapsto 1 \mapsto -1 \mapsto -1$ is strictly preperiodic to the repelling fixed point $-1$ of multiplier $-i\pi$ for $S_\pi$), so near-parabolic renormalization does not apply. The skew-product $\Psi_b(z, \zeta) = (b^z, e^{2ibz})$ is non-periodic and escaping in its base, so periodic-orbit cocycle rigidity (Livšic type) does not apply.

### 5.2 Universal $\alpha b = \pi$ collapse of coupled exponential systems

Candidates 1, 2, and all skew-product and semigroup variants built from $E_b, S_b, Q_b, H_b$ fail due to a single structural obstruction extending Proposition 6.1 of `kill_L4.md`.

**Proposition 5.1 (Universal $\alpha b = \pi$ collapse).** *For $b > e^{1/e}$ and $\alpha > 0$, define the $2$-parameter family of entire maps*
$$E_b(z) = b^z, \qquad S_{\alpha, b}(z) = e^{i\alpha b z}, \qquad Q_{\alpha, b}(z) = e^{2i\alpha b z}, \qquad H_{\alpha, b}(z) = e^{2i\alpha b^z}, \qquad M_{1,\alpha}(z) = e^{i\alpha z}.$$
*Along the hyperbola $\mathcal{H} := \{(b, \alpha) : \alpha b = \pi,\; b > e^{1/e}\}$:*
1. *$S_{\alpha, b}(z) = e^{i\pi z}$ and $Q_{\alpha, b}(z) = e^{2\pi i z}$ are identically independent of $b$, with $S_{\alpha, b}(1) = -1$ and $Q_{\alpha, b}(\mathbb{Z}) = \{1\}$.*
2. *$H_{\alpha, b}(z) = e^{2\pi i b^{z-1}}$ has the finite asymptotic value $1$ as a repelling fixed point with multiplier $2\pi i \log b$. Under the affine coordinate change $w = (\log b)(z - 1)$, $H_{\alpha, b}$ is conformally conjugate to*
   $$\widetilde{H}_\lambda(w) = \lambda\big(e^{2\pi i e^w} - 1\big) \qquad (\lambda = \log b),$$
   *depending solely on the single smooth parameter $\lambda \in (1/e, \infty)$.*
3. *The intertwining identities $S_{\alpha, b} \circ E_b = M_{1,\alpha} \circ E_b \circ T$ and $H_{\alpha, b} = Q_{\alpha, b} \circ E_b \circ T^{-1}$ hold identically on $\mathbb{C}$.*
4. *The target coincidence $H_{\alpha, b}(1 + E_b^{\circ 3}(1)) = 1$ (equivalently $Q_{\alpha, b}(E_b^{\circ 4}(1)) = 1$, $S_{\alpha, b}^{\circ 2}(E_b^{\circ 4}(1)) = -1$, and $\widetilde{H}_\lambda(f_\lambda^{\circ 4}(0)) = 0$) holds identically at $(2, \pi/2)$, $(3, \pi/3)$, and $(t_N, \pi/t_N)$ for every integer $N \ge 2$.*

*Proof.* Substituting $\alpha b = \pi$ gives (1) immediately. For (2), $b^z = b e^{\lambda(z-1)} = b e^w$ gives $H_{\alpha, b}(1 + w/\lambda) = e^{2\pi i e^w}$, so $\lambda(H_{\alpha, b}(1 + w/\lambda) - 1) = \widetilde{H}_\lambda(w)$, with $H_{\alpha, b}(1) = e^{2\pi i} = 1$ and $H_{\alpha, b}'(1) = 2\pi i \lambda$. For (3), $S_{\alpha, b}(b^z) = e^{i\alpha b^{z+1}} = M_{1,\alpha}(E_b(z+1))$ and $Q_{\alpha, b}(E_b(z-1)) = e^{2i\alpha b \cdot b^{z-1}} = H_{\alpha, b}(z)$. For (4), $E_b(1 + E_b^{\circ 3}(1)) = b \cdot {}^4 b$, so $H_{\alpha, b}(1 + {}^3 b) = e^{2\pi i \cdot {}^4 b} = 1$ whenever ${}^4 b \in \mathbb{Z}$, and $f_\lambda^{\circ 4}(0) = {}^3 b \log b = \log({}^4 b)$ gives $\widetilde{H}_\lambda(f_\lambda^{\circ 4}(0)) = \lambda(e^{2\pi i \cdot {}^4 b} - 1) = 0$. $\square$

Verified in `genB_checks_L4.py` across $(2, \pi/2)$, $(3, \pi/3)$, $(t_{10}, \pi/t_{10})$, $(t_{\mathrm{near}}, \pi/t_{\mathrm{near}})$, and $(\pi, 1)$.

### 5.3 Why pinning $\alpha = 1$ returns to Locks 1 and 2

Proposition 5.1 leaves only one possible exit: rigidly forbidding the $\alpha$-deformation by enforcing $\alpha = 1$ (so $M_1(z) = e^{iz}$ is fixed). This runs immediately into the two barriers already proved in Rounds 4 to 6:

1. **Algebraic pinning fails A1 (Lock 1).** The intertwining law $S_b \circ E_b = M_1 \circ E_b \circ T$ at $\alpha = 1$ is equivalent to the homomorphism law $E_b(z+1) = b E_b(z)$ composed with $M_1$. Every functional identity in $\mathcal{G}_\pi = \langle E_\pi, S_\pi, M_1, T \rangle$, together with $M_1(E_\pi(1)) = -1$ and $H_\pi(1 + E_\pi^{\circ 3}(1)) = 1$, holds simultaneously inside the Lock-1 countable defect-$1$ exponential field $(K, E)$ where ${}^4\pi_K = N$ (Stop-list entry 1).
2. **Analytic pinning via $M_1'(0) = i$ fails A2 / Stop-list 14 or reproduces Lock 2.** Enforcing $\alpha = 1$ analytically distinguishes $M_1(z) = e^{iz}$ from $M_{1,\alpha}(z) = e^{i\alpha z}$ via the derivative normalization $M_1'(0) = i$ versus $M_{1,\alpha}'(0) = i\pi/t_{N_*}$, where $|\alpha - 1| = |\pi - t_{N_*}|/t_{N_*} < 10^{-666262452970848524}$. This is the exact derivative-scale trigonometric condition of Lock 2 (`ORDERED_EXP_BARRIER_STUDY.md`, Stop-list entry 3). On the un-deformed slice $\alpha = 1$, $H_{1, b}(z) = e^{2i b^z}$ retains a holomorphic repelling fixed point $z_*(b)$ near $1$ with
   $$|z_*(b) - 1| = \frac{2|\pi - b|}{|1 - 2\pi i \log\pi|} + O(|\pi - b|^2)$$
   (verified in `genB_checks_L4.py` at $b = t_{\mathrm{near}}$: $|z_*(t_{\mathrm{near}}) - 1| \approx 1.80612 \times 10^{-82}$, matching the linear prediction to over 75 significant figures). Meanwhile, the preimage set $H_{1,\pi}^{-1}(1) \cap \mathbb{R} = \{1 + \log_\pi(k) : k \ge 1\}$ imposes no dynamical constraint on $1 + E_\pi^{\circ 3}(1)$ beyond restating Form F2 ($\exp(2\pi i \cdot {}^4\pi) \ne 1$).

**Verdict on Open Door (iii):** Closed. Every coupled dynamical object either collapses along $\mathcal{H} = \{\alpha b = \pi\}$ (failing A5 at $2, 3, t_N$) or, when scale-pinned at $\alpha = 1$, reduces without new analytic leverage to Lock 1, Lock 2, and Form F2.

---

## 6. Consolidated check against A1 to A6 and controls

| Candidate mechanism | A1 ($\mathbb{C}$-analysis) | A2 ($e^{i\pi}=-1$) | A3 (infinite order) | A4 (non-group) | A5 ($b=2, 3, t_N$) | A6 (${}^3\pi, {}^4 e$) | Outcome |
|---|---|---|---|---|---|---|---|
| Parabolic Écalle–Voronin invariants | Pass | Fail | Pass | Pass | Absent for all $b > e^{1/e}$ | Silent | Killed |
| Unfolded horn derivative $H_b'(s_*)$ | Pass | Fail | Pass | Pass | Smooth across $2, 3, t_N, \pi$ | Silent | Killed |
| Écalle conjugacy $h_{\mathrm{Écalle}, b}$ at $+\infty$ | Pass | Fail | Pass | Pass | Real-analytic across $2, 3, t_N, \pi$ | Silent | Killed |
| Thermodynamic formalism ($\mathcal{L}_{t,\lambda}, P_\lambda, \Sigma_m, Z_1$) | Pass | Fail | Pass | Pass | No bifurcation across $2, 3, t_N, \pi$ | Silent | Killed |
| Custom periodic potential $e^{2\pi i z}$ in $U_b, \mathcal{L}_{t,\lambda}$ | Pass | Fail | Pass | Pass | Not invariant even at $b=2, 3$ | Silent | Killed |
| Coupled $H_{\alpha,b}, S_{\alpha,b}, \langle E_b, S_b \rangle$ along $\alpha b = \pi$ | Pass | Bypassed by $\alpha$ | Pass | Pass | Target hit at $(2,\pi/2), (3,\pi/3), (t_N,\pi/t_N)$ | Non-zero at ${}^3\pi, {}^4 e$ (no proof) | Killed |
| Scale-pinned $\alpha = 1$: $\mathcal{G}_\pi = \langle E_\pi, S_\pi, M_1, T \rangle$ | Fails without $M_1'(0)=i$ | Present | Pass | Pass | Holds in Lock-1 model; restates F2 | Non-zero at ${}^3\pi$ ($|H-1|\approx 1.609$), ${}^4 e$ ($\approx 1.281$); no proof | Killed |

---

## 7. Exact minimal theorem required to resurrect Lens L4

Lens L4 remains closed unless a new theorem establishes an unconditional complex-analytic restriction for the **scale-pinned coupled system** $(E_b, M_1)$ — equivalently the pair $(f_\lambda(u) = \lambda e^u,\; \widetilde{H}_\lambda(w) = \lambda(e^{2\pi i e^w} - 1))$ subject to the exact derivative-scale constraint $e^\lambda = \pi$ ($M_1'(0) = i$ and $M_1(E_b(1)) = -1$) — that simultaneously satisfies four requirements:

1. **Escapes Lock 1 and Proposition 5.1:** It uses complex analysis of $M_1(z) = e^{iz}$ at the exact derivative scale $M_1'(0) = i$ so that the statement is false both in the Lock-1 countable exponential field $(K, E)$ and at the $\alpha b = \pi$ holomorphic deformation $(t_{N_*}, \pi/t_{N_*})$.
2. **Escapes Stop-list entry 6 (A3):** It applies to infinite-order transcendental entire functions ($E_b$, $H_b$) without assuming finite order, linear differential equations, or Mahler-type functional equations.
3. **Escapes Stop-list entry 4 (A4):** It does not factor through homomorphisms into commutative algebraic groups $\mathbb{G}_a^{d_0} \times \mathbb{G}_m^{d_1}$ with algebraic tangent data.
4. **Escapes Stop-list entry 14:** It yields a separating property excluding the finite-time preimage hit $1 + E_\pi^{\circ 3}(1) \in H_\pi^{-1}(1)$ (or a weaker dynamical consequence that fails at $t_{N_*}$) without requiring an enclosure of $\pi$ or $z_*(\pi)$ narrower than the super-root spacing $\Delta t_N \approx 10^{-666262452970848524}$.

No known method in resurgence theory, thermodynamic formalism, or holomorphic semigroup dynamics bridges an exact derivative normalization $M_1'(0) = i$ to the exclusion of a finite-time iterate hit in an infinite-order exponential map.

---

## 8. Primary references checked (`2026-11-30`)

Bibliographic metadata verified by web search on `2026-11-30` (abstracts and catalog records; full texts not downloaded unless standard results were reproved directly above):

- I. N. Baker and P. J. Rippon, "Iteration of exponential functions", *Ann. Acad. Sci. Fenn. Ser. A I Math.* 9 (1984), 49–77.
- A. Douady and L. R. Goldberg, "The nonconjugacy of certain exponential functions", in *Holomorphic Functions and Moduli I*, MSRI Publ. 10, Springer, 1988, pp. 1–7.
- J. Écalle, *Les fonctions résurgentes*, Vols. I–III, Publ. Math. d'Orsay, 1981–1985; and *Introduction aux fonctions analysables et preuve constructive de la conjecture de Dulac*, Hermann, 1992.
- A. E. Eremenko and M. Yu. Lyubich, "Dynamical properties of some classes of entire functions", *Ann. Inst. Fourier* 42 (1992), 989–1020.
- H. Kneser, "Reelle analytische Lösungen der Gleichung $\varphi(\varphi(x)) = e^x$ und verwandter Funktionalgleichungen", *J. Reine Angew. Math.* 187 (1950), 56–67.
- P. Mardešić, R. Roussarie, and C. Rousseau, "Modulus of analytic classification for unfoldings of generic parabolic diffeomorphisms", *Mosc. Math. J.* 4 (2004), 455–502.
- V. Mayer and M. Urbański, "Thermodynamical formalism and multifractal analysis for meromorphic functions of finite order", *Mem. Amer. Math. Soc.* 203 (2010), no. 954 (arXiv:math/0701275).
- W. Paulsen and S. Cowgill, "Solving $F(z+1) = b^{F(z)}$ in the complex plane", *Adv. Comput. Math.* 43 (2017), 1261–1282.
- H. Trappmann and D. Kouznetsov, "Uniqueness of holomorphic Abel functions at a complex fixed point pair", *Aequationes Math.* 81 (2011), 65–76.
- M. Urbański and A. Zdunik, "Real analyticity of Hausdorff dimension of finer Julia sets of exponential family", *Ergodic Theory Dynam. Systems* 24(1) (2004), 279–315.
- M. Urbański and A. Zdunik, "Geometry and ergodic theory of non-hyperbolic exponential maps", *Trans. Amer. Math. Soc.* 359(8) (2007), 3973–3997.
- S. M. Voronin, "Analytic classification of germs of conformal mappings $(\mathbb{C}, 0) \to (\mathbb{C}, 0)$ with identity linear part", *Funct. Anal. Appl.* 15(1) (1981), 1–13.
