# CONFORMAL HOLONOMY OPTIMIZATION — slit maps, coverings and obstructions (Round 4, Pillar 3)

**Author:** `fable52-r4-big-conformal-holonomy-003` · **Date:** 2026-11-28
**Module:** [`prm_search/fable_conformal_holonomy.py`](../prm_search/fable_conformal_holonomy.py) (default run about 1 s)
**Tests:** [`prm_search/test_fable_conformal_holonomy.py`](../prm_search/test_fable_conformal_holonomy.py) (59 pass, about 2 s)
**Contract:** [`contracts/irrationality/r4_fable_conformal_holonomy.json`](../contracts/irrationality/r4_fable_conformal_holonomy.json) (96 certified intervals, widest $3.7\cdot10^{-12}$)
**Snapshot:** [`prm_search/snapshots/fable_conformal_holonomy_snapshot.json`](../prm_search/snapshots/fable_conformal_holonomy_snapshot.json)

**Primary source (read from the arXiv HTML, clean-room):** F. Calegari, V. Dimitrov, Y. Tang, *Arithmetic holonomy bounds and effective Diophantine approximation*, `arXiv:2510.04156` (5 Oct 2025): Thm 2.1, Prop 2.4, Thm 2.6, Lemma 3.2, §3.3, §5. Only this paper was consulted; `arXiv:2408.15403` (cited there as [34]) was not.

> [!IMPORTANT]
> Theorem 2.6 of the source is **imported**, not re-proved and not formalized. Every exponent below is conditional on it. Nothing here is new mathematics: all exponents are far above the literature record $\mu(\pi)\le 7.1032$ (Zeilberger–Zudilin 2020). `breakthrough_claimed: false`.

## 0. Claims ledger (O5)

| # | Claim | Novelty | Evidence | Human gate | Lit. check |
|---|---|---|---|---|---|
| CH1 | One-place functional $\mu_{\rm hol}=E/(1-\sqrt{1-S/\alpha})$ from Thm 2.6; reproduces the printed 24781, 22.0724, 19.7439 | `numerical` | `certified computation` | no | 2026-11-28 |
| CH2 | The printed $\mu(\pi)\le 15.086$ is matched to all printed digits by a closed form: system $\{1,H\}$, univalent Koebe slit map, $a=i$ (the closed form is certified; that it is the paper's route is an inference) | `numerical` | `certified computation` | no | 2026-11-28 |
| CH3 | Closed forms of the Lemma 3.2 pullbacks at $a=e^{i\theta}$; $x=2$ after one quadratic step is the $a=i$ system | `routine` | `certified computation` | no | 2026-11-28 |
| CH4 | Strip (parabola) family: exact $L$, $I$, $\alpha$; two closed forms of the energy agree | `numerical` | `certified computation` | no | 2026-11-28 |
| CH5 | Over four map families and all $k\le60$, the best holonomy exponent for $\pi$ is the Koebe value 15.0857 | `numerical` | `LLM-audited (unrefereed)` | no | 2026-11-28 |
| CH6 | ${}_3F_2$ packaging of Catalan's $G$ and of $f(-1/3)$: every admissible map has $\log\lvert\varphi'(0)\rvert\le 3.1286<4$ | `numerical` | `LLM-audited (unrefereed)` | no | 2026-11-28 |
| CH7 | Dual-${}_3F_2$ packaging of $L(2,\chi_{-3})$ at $3/4$: conformal bound 6.189 below the measured slope 6.7 | `numerical` | `LLM-audited (unrefereed)` | no | 2026-11-28 |
| CH8 | The paper's footnote ODE for Catalan: relation and $\theta_3^2$ identity verified | `routine` | `certified computation` | no | 2026-11-28 |

"Certified computation" means an `mpmath.iv` enclosure at 110 digits of a closed form, or of the functional at printed inputs. It never certifies the imported theorem.

## 1. The functional

Theorem 2.6 with a single place $S=\{v\}$ says that $\kappa$ is an admissible exponent as soon as

$$m>\frac{I}{L-\tau(\mathbf b)-\alpha+\dfrac{(\kappa-E)^2\,\alpha}{\kappa^2}},\qquad \alpha=\log\rho^{-1},\quad E=\sum_\nu \nu\, m_\nu/m .$$

Here $L=\sum_v\log\lvert\varphi_v'(0)\rvert_v$, $I$ is the Bost–Charles energy $\iint_{\mathbf T^2}\log\lvert\varphi(z)-\varphi(w)\rvert$, and $\rho$ is the radius on which every individual pulled-back coefficient function converges. Solving for $\kappa$:

$$\boxed{\ \mu_{\rm hol}=\frac{E}{1-\sqrt{1-S/\alpha}},\qquad S=L-\tau(\mathbf b)-\frac{I}{m}\ }$$

- $S>0$ is exactly the qualitative contradiction $m>I/(L-\tau)$.
- Prop 2.4 is the case $E=1-\gamma$. For the power system $\{1,H,\dots,H^k\}$, $E=k/2$ and $\tau_k=H_k-\frac{k}{2(k+1)}$.
- For small slack, $\mu_{\rm hol}\approx 2E\alpha/S$.

**O4 benchmarks (parameters only, two methods: closed form in intervals and bisection on the inequality).**

| Printed in the paper | Printed value | Functional (certified interval) |
|---|---|---|
| Thm 5.1, $L(2,\chi_{-3})$, eq. (5.1) | 24781 | $[24780.971578860288,\ 24780.971578860291]$ |
| $\zeta_2(5)$, circle, eq. (5.7) | 22.0724 | $[22.072362079646,\ 22.072362079649]$ |
| $\zeta_2(5)$, lune | 19.7439 | $[19.743897509210,\ 19.743897509213]$ |
| §3.3, $\pi$ | 15.086 | $[15.085730714259130,\ 15.085730714259133]$ |

The first three intervals certify the functional at the printed (rounded) inputs. The fourth is a closed form (§2.2).

## 2. $\pi$

### 2.1 The dihedral system in closed form

For $a=e^{i\theta}$, $x=1-a$: $\Delta(y)=1-4y+2xy+x^2y^2=x^2(y-\alpha)(y-\beta)$ with $\alpha=(1+\sqrt a)^{-2}$, $\beta=(1-\sqrt a)^{-2}$, and

$$A=\Delta^{-1/2}\in\mathbf Z[x][[y]],\qquad B=-2x\,A\int_0^yA\ \ (\text{type }[1..n]),\qquad H=B-\log(a)\,A .$$

The Lemma 3.2 map is $\varphi(z)=\alpha\big(1-\sin^2 v/\sin^2(\theta/4)\big)$ with $v^2=\theta^2/16-z\,(\theta/4)\tan(\theta/4)/\alpha$. Its pullbacks are

$$A(\varphi)=\frac{\sin(\theta/2)}{\sin 2v},\qquad H(\varphi)=-\frac{4i\,v\,\sin(\theta/2)}{\sin 2v}\quad(\text{even in }v).$$

- Checked against the Taylor series to $10^{-9}$ for $\theta=\pi,\ 2\pi/3,\ \pi/2,\ \pi/3$; denominator types checked exactly as polynomials in $x$ up to $n=18$.
- $a=e^{2\pi i/N}$ with $N\in\{2,3,4,6\}$ gives a field with one archimedean place. $N=2$ ($K=\mathbf Q$) and $N=4$ ($K=\mathbf Q(i)$) target $\pi$; $N=3,6$ target $\pi/\sqrt3$.
- **Quadratic step.** $H_{a=-1}\big(i(w-w^2/2)\big)=2\,H_{a=i}(\lambda w)/(1-w)$ with $\lambda=-(1-i)/2$ (series residual $10^{-55}$). So the $x=2$ system, after the quadratic map $h(w)=w-w^2/2$ from the proof sketch of Lemma 3.2, *is* the $a=i$ system. Over $\mathbf Q$ its coefficients carry 2-adic denominators at most $2^{n/2}$ (exact check to $n=400$; the rate is attained), which is the same total conformal size.

### 2.2 Where the printed 15.086 comes from

$$\mu=\frac{1/2}{1-\sqrt{1-S/\alpha}},\qquad S=\tfrac12\log(4+2\sqrt2)-\tfrac34,\qquad \alpha=-2\log\tan\frac{\pi}{16}\qquad\Longrightarrow\qquad \mu=15.0857307\ldots$$

| Ingredient | Value |
|---|---|
| System | $\{1,H\}$: $m=2$, one genuine function, $\gamma=\tfrac12$, $E=\tfrac12$, $\tau=\tfrac34$ |
| Normalisation | $a=i$ over $\mathbf Q(i)$; equivalently $x=2$ after one quadratic step |
| Map | **univalent** Koebe slit map onto $\mathbf C\setminus\beta[1,\infty)$, conformal radius $4\lvert\beta\rvert=4+2\sqrt2$, so $I=L$ |
| $\rho$ | Koebe preimage of $\alpha$: $\rho=\tan^2(\pi/16)$ |

The match to all printed digits is strong evidence, but the identification of the paper's own route is an **inference**: the ICM text gives no derivation.

Two falsification checks on the recipe:
- **Energy.** A brute-force double integral of the Koebe map at radius $r$ gives $L+\log r$ to $2\cdot10^{-4}$, as univalence predicts.
- **$\log 2$.** The source says Prop 2.4 does *not* recover the standard exponent when the usual Apéry limit works. The same recipe at $a=2$ gives 5.678, above the classical 4.622 (Alladi–Robinson) from the same approximants, as it should.

### 2.3 The map illustrated in §3.3 does not give 15.086

With $\varphi_{-1/2,1/2}(R^2z)$ and $\{1,H,\dots,H^k\}$ over $\mathbf Q$ ($E=k/2$, $\rho=\pi/(8R^2)$):

| $\tau$ | Best exponent | at |
|---|---|---|
| exact $\tau_k$ | 121.267 | $k=14$, $R\approx13.04$ |
| paper's $\tau=H_k$ | 246.560 | $k=25$, $R\approx23.01$ |

Those maps serve the transcendence proof (large $k$). The smallest $k$ with a contradiction is 6, and $S/\alpha$ is about 0.11 at the optimum; 15.086 at any $k\ge6$ would need $S/\alpha\ge0.36$.

### 2.4 Four families of admissible maps

Every map is a pre-composition $\varphi\circ g$ of the Lemma 3.2 map, so admissibility is structural; it is also checked numerically (§3).

| Family | Domain in the $v$-plane | $L,\ \alpha$ | $I$ |
|---|---|---|---|
| disc (the paper's) | image of a centred disc | closed form | Jensen, exact fibres, numerical |
| Möbius-shifted disc | image of an off-centre disc | closed form | Jensen, exact fibres, numerical |
| strip (parabola) | $\lvert\operatorname{Im}v\rvert<c$ | closed form | **closed form** |
| vertical strip | $\lvert\operatorname{Re}v\rvert<d$; $d=\pi/2$ is the Koebe map | closed form | $=L$ for $d\le\pi/2$, else numerical |

**Strip family, exact.** The strip is the inside of a parabola with focus at the branch point, and $\varphi$ maps its boundary onto an ellipse with foci $\alpha,\beta$:

$$L=\log\frac{4c}{\pi\sin(\theta/2)}+\log\coth\frac{\pi\theta}{8c},\qquad \alpha=2\log\coth\frac{\pi\theta}{16c},$$

$$I=2c-\log\!\big(4\sin^2\tfrac\theta2\big)-\sum_{n\ge1}\frac{\cos^2(n\theta/2)\,(1+e^{-4nc})}{n\cosh^2(2nc)}\;=\;L+\sum_{n\ne0}G\!\big(\tfrac\theta4+n\pi\big).$$

The two expressions for $I$ (Fourier on the ellipse; Jensen with the strip Green function $G$) are independent derivations. They agree to $10^{-9}$ in floats and overlap in intervals; a brute-force double integral on the explicit Riemann map agrees to $2\cdot10^{-3}$.

**Results** (best over $k$; all optima interior, all pass the gate):

| | disc | shifted disc | strip | vertical strip |
|---|---|---|---|---|
| $a=-1$, $K=\mathbf Q$ | 121.27 ($k=14$) | 112.88 ($k=13$) | **110.96** ($k=12$, certified) | 138.98 ($k=16$) |
| $a=i$, $K=\mathbf Q(i)$ | 26.87 ($k=2$) | 17.39 ($k=1$) | 25.11 ($k=2$, certified) | **15.0857** ($k=1$, Koebe, certified) |
| $a=\zeta_3$ (side: $\pi/\sqrt3$) | 57.84 | 53.69 | 52.66 | 66.87 |
| $a=\zeta_6$ (side: $\pi/\sqrt3$) | 8.46 | 6.66 | 9.03 | 6.4803 (Koebe) |

### 2.5 The Koebe map is a local optimum for $k=1$

- **Numerics.** Sweeping the vertical strip half-width through $\pi/2$ gives $\mu=30.3,\ 17.5,\ \mathbf{15.09},\ 18.0,\ 28.4$ at $d/\pi=0.45,\ 0.485,\ 0.5,\ 0.515,\ 0.55$. Tilting the slit by $\delta$ gives $15.13$ at $\delta=\pm0.1$ and $16.7$ at $\pm0.6$.
- **First variation (LLM-audited).** Pushing the boundary of the principal sheet outward by $\delta n$ raises $L$ by $\delta L$ and the energy by $3\,\delta L$: the fibre of a boundary point re-enters at distance $2\,\delta n$ from the opposite side. Hence $\delta S=\delta L\,(1-3/m)$: negative for $m=2$, zero for $m=3$, positive for $m\ge4$. Measured ratio $(I-L)/\Delta L=2.0$ near $d=\pi/2$. Pushing inward lowers $S$ by $\lvert\delta L\rvert/2$, while $\alpha$ falls by at most a Harnack factor $1.08$ times as much, far short of the needed $\alpha/(2S)=7.7$.

### 2.6 Answer for $\pi$

- **Best $\mu_{\rm hol}(\pi)$ found: 15.0857**, at $k=1$ with the univalent Koebe slit map at $a=i$. It is the paper's printed constant.
- No deformation in the four families improves it. To first order multivalent extensions only help for $m\ge4$, and there the cost $E=k/2$ dominates: the best multivalent values are 17.39 ($k=1$) and 25.11 ($k=2$) at $a=i$, and 110.96 at $a=-1$.
- $a=i$ is the right specialisation for $\pi$. Fields with one archimedean place contain only the roots of unity $\pm1,\pm i,\pm\zeta_3,\pm\zeta_6$; of these only $-1$ and $\pm i$ target $\pi$, and at $a=-1$ the principal sheet has $L=\log2<2\tau=\tfrac32$.

## 3. Admissibility gate and O3 decoys

The gate continues $H_\eta(\varphi(z))=(-2xJ-\eta)/\sqrt\Delta$ along paths, tracking $\sqrt\Delta$ by continuity and integrating $J=\int dy/\sqrt\Delta$ by Gauss–Legendre. A candidate passes only if the function returns to itself around **every** interior point where $\varphi$ hits $\alpha$ or $\beta$, and around test circles.

| Candidate | Defect | Reward |
|---|---|---|
| true constant, disc map | $3\cdot10^{-15}$ | finite |
| $\pi\to22/7$ | $1.3\cdot10^{-3}$ | $-\infty$ |
| naive disc crossing the cut at $\beta$ | $3.5$ | $-\infty$ |
| post-composition $\varphi+\varepsilon z^2$ | $2.1$ | $-\infty$ |

All four specialisations reject all three decoys. A first version that tested only centred circles let the third decoy through (two simple branch points cancel around a big circle); the per-point test fixed it. The scorer also rejects optima on a grid boundary and any exponent below the literature record.

## 4. Catalan's constant

### 4.1 Packaging and chart

- $f(x)={}_3F_2(\tfrac12,\tfrac12,1;\tfrac32,\tfrac32;x)=\sum x^n/(2n+1)^2$, $f(-1)=G$.
- Evaluation is not the paper's hypothesis; an Apéry limit is. Take $A=1/(1-x/x_0)\in\mathbf Z[[x]]$, $B=f/(1-x/x_0)$ (partial sums), and $H=B-f(x_0)A=(f(x)-f(x_0))/(1-x/x_0)$, which is regular at $x_0$.
- **Chart.** $x=\tanh^2\sqrt P$ gives $f=F(\sqrt P)/\tanh\sqrt P$ with $F(p)=\int_0^p 2s/\sinh(2s)\,ds$ (verified to more than 20 digits; $G$ sits at $P=-\pi^2/16$).
- The integrand has residue $(-1)^n i\pi n/2\ne0$ at $s=i\pi n/2$, so $F$ has **logarithmic** branch points at $P_n=-\pi^2n^2/4$, $n\ge1$, on every sheet.

Contrast with $\pi$: there $H(\varphi)=-4iv\sin(\theta/2)/\sin 2v$ has only poles, the uniformizer is entire and the conformal size is unbounded. For $G$ the function is the *integral* of such an expression, the poles become log punctures, and the surface is hyperbolic.

### 4.2 Obstruction

> **Statement.** Let $\varphi$ be holomorphic on the closed unit disc, $\varphi(0)=0$, with $\varphi^*H$ meromorphic. Then $\varphi$ lifts to a holomorphic $P(z)$ with $P(0)=0$, $P'(0)=\varphi'(0)$, omitting every $P_n$. By Schwarz–Pick for $\mathbf C\setminus\{-\pi^2/4,-\pi^2\}$,
> $$\lvert\varphi'(0)\rvert\ \le\ \tfrac{3\pi^2}{4}\,R_{0,1}(-\tfrac13)\ =\ 2\pi\,K(\tfrac12)\,K(\tfrac{\sqrt3}{2})\ =\ 22.8416\ldots,\qquad \log\lvert\varphi'(0)\rvert\le 3.12858\ldots$$

*Proof sketch (LLM-audited).* Meromorphy of $f\circ x$ forces $x(z)\ne1$, because $f$ has a $(1-t)\log(1-t)$ term at $x=t^2=1$ on every branch. Continue $P=(\operatorname{artanh}\sqrt x)^2$ along paths. The only obstructions are zeros of $x$ on a shifted branch $\operatorname{artanh}+i\pi n$, $n\ne0$; there $F$ has a log singularity over a simple zero of $\tanh$, which contradicts meromorphy. Values $P_n$ with $n$ odd are poles of $x$. The monodromy theorem gives a single-valued $P$.

| Quantity | Value | Status |
|---|---|---|
| Denominator slope of $B$ | exactly 4 | proved: $v_p(\operatorname{den})=2$ for primes in $((2N{+}1)/J,\,2N{+}1]$; exact arithmetic to $N=400$ |
| Needed for any contradiction | $L>4$ | lemma below; $\{1,H\}$ needs 6, $\{1,H,H'\}$ needs $16/3$ |
| Principal sheet $\mathbf C\setminus[1,\infty)$ | $L=\log4=1.3863$ | exact |
| Best explicit map ($P$-plane slit) | $L=\log\pi^2=2.2895$ | exact |
| **All admissible maps** | $L\le 3.128581638569060$ | certified constant, unrefereed lemma |
| **Deficit** | between $0.8714$ and $1.7105$ nats | |

*Lemma ($L>\sigma$ is necessary).* Let $H$ have exact denominator slope $\sigma$ and sit at position $u+1$ of a system whose earlier members exist unconditionally (prefix cap $\tau_<\le\sigma$) and whose later members have slope $\ge\sigma$. Then $\tau\ge[u^2\tau_<+\sigma(m^2-u^2)]/m^2$, and Thm 2.1 for the prefix gives $I\ge u(L-\tau_<)$ (for $u=0$ use $I\ge L$). So $m(L-\tau)>I$ forces $L>\sigma+u(\sigma-\tau_<)/m\ge\sigma$.

So for this packaging no map reaches a contradiction: the conformal size stays below the slope $4$, and no admissible quotient $Q<m$ exists. The same function and bound cover $x_0=-1/3$, where $f(-1/3)=\tfrac{15}{8}L(2,\chi_{-3})-\tfrac{\pi\sqrt3}{12}\log3$.

**Scope.** This is for Thm 2.1/2.6 as printed (lcm-type denominators) and this packaging. The refined $n^e$-type denominator theory of [34] and other Apéry-limit realisations are not covered. $G\notin\mathbf Q$ itself stays `external claim (unreplayed)`.

### 4.3 The paper's own ODE (footnote to §5.2)

- $A=\sqrt{1+16x}\,{}_2F_1(\tfrac12,\tfrac12;1;-16x)\in\mathbf Z[[x]]$ and $B$ of type $[1..n]^2$: verified exactly.
- Verified to 40 digits: $D=B+\tfrac G2A-\tfrac{\pi^2}{16}C$ with $\mathcal L$, $A$, $C$, $D$ and $B(0)=0$, $B'(0)=1$ exactly as printed. Eq. (5.10) prints $-\tfrac G2$ (checked in the raw arXiv HTML, LaTeX and MathML). The cause of the difference is undetermined: a misprint, or a convention not visible in the text. The role of $\pi^2C$, which is what the paper's remark uses, is unaffected.
- $H=B+\tfrac G2A=D+\tfrac{\pi^2}{16}C$ has a square-root singularity at $x=-\tfrac1{16}$ with coefficient $\pi^2/16$, not a regular point.
- **Modular diagnosis.** $x(Q)=-\lambda/16=Q+8Q^2+\dots$ and $A(x(Q))=\theta_3(Q)^2$ (verified). Both $A$ and $B$ are holomorphic on $\lvert Q\rvert<1$ with $x'(0)=1$, and the $s$-plane slit domain ($s^2=1+16x$) also has conformal radius 1. That is log-size $0$ against slope $2$.
- Over $\mathbf R$ the combination carries the extra period $\pi^2$; 2-adically $\pi^2=0$, which is the paper's own explanation. A bound over all multivalent maps is **not** proved here for this realisation.

## 5. $L(2,\chi_{-3})$

- **Why 24781.** $E=\tfrac12$ (7 genuine functions of 14), $\alpha=\log11614=9.360$, and slack $S=3.777\cdot10^{-4}$: the quotient is $13.9938$ against $m=14$. The energy margin is $0.045\%$.
- **Sensitivity.** A $0.1\%$ smaller energy at the same conformal size gives 7648; $1\%$ gives 1059; $5\%$ gives 219.
- **Does optimizing the map sharpen it?** Unknown. The table shows what a smaller energy would be worth, not that one is attainable: the source's own contour only just clears 14. Testing it needs the 14 functions and the contour of [34, Appendix A], which were not consulted. No sharpened exponent is claimed.
- **Hypergeometric packagings do not work.** At $-1/3$ it is the Catalan function (§4.2). At $3/4$, $L(2,\chi_{-3})=\tfrac13\big[{}_3F_2(1,1,\tfrac12;\tfrac32,\tfrac32;\tfrac34)+{}_3F_2(\tfrac12,\tfrac12,\tfrac12;\tfrac32,\tfrac32;\tfrac34)\big]$ has the chart $x=\sin^2u$, $F_1+F_2=\frac{1}{\sin u}\int_0^u w\cot\frac w2\,dw$. The odd poles cancel in the sum, leaving log punctures at $u^2=4\pi^2n^2$. The conformal bound is $\log\lvert\varphi'(0)\rvert\le6.1889$ against a measured slope $6.70$ (limit $4+4\log2=6.77$). Only slope $\ge5.44$ is proved, so this row is numerical.

## 6. Corrections to formulas in circulation

| Formula | Finding |
|---|---|
| $G=\tfrac12\int_0^1\arcsin(x)/x\,dx$ (task brief) | false: that integral is $\tfrac\pi4\log2=0.5444$. $G=\int_0^1\arctan(x)/x\,dx$. The ${}_3F_2$ form at $-1$ is correct. |
| $L(2,\chi_{-3})$ identity at $3/4$ | correct with lower parameters $(\tfrac32,\tfrac32)$ in both terms. The string with $(1,\tfrac32)$ in `r4_catalan_l2_frontier.json` has residual $1.2\cdot10^{-2}$. |
| eq. (5.10) of the source | with the printed definitions our numerics give $+\tfrac G2A$ where the source prints $-\tfrac G2A$; cause undetermined (§4.3) |

## 7. Three ways we could be fooling ourselves

1. **The 15.086 identification is a numerical match.** Five printed digits agree with a closed form that fits Prop 2.4 exactly, but the paper's derivation is not printed.
2. **Our reading of Thm 2.6.** $E=k/2$ for power systems, $\rho$ from the nearest singularity of the individual pullbacks, the use over $\mathbf Q(i)$, and maps that are holomorphic only on the open disc (handled by $r\to1$). None of this is refereed or formalized.
3. **The lifting lemmas of §4–§5.** Sheet bookkeeping done by hand, supported by residue and chart checks only. The dual-${}_3F_2$ row also rests on a measured, not proved, denominator slope.

## 8. Pruning and telemetry for the next round

| Space | Status |
|---|---|
| Deforming the map for $\pi$ at $k=1$ | closed: Koebe is a local optimum; 15.0857 stands |
| Multivalent maps for $\pi$ with power systems | low reward: $\ge25$ at $a=i$, $\ge110$ at $a=-1$ |
| ${}_3F_2$ evaluation packagings of $G$ and of $L(2,\chi_{-3})$ | closed for Thm 2.1/2.6 as printed |
| Template re-optimisation for $L(2,\chi_{-3})$ | **open, high leverage**: needs [34, App. A] |
| Rectangle (elliptic) domains, general slit shapes for $m=3$ | not explored; $m=3$ is first-order neutral |
| Exact sup of $L$ for the Catalan surface | open; bracket $[2.2895,\,3.1286]$ |

## 9. Reproduce

```bash
cd pitower
.venv/bin/python -m prm_search.fable_conformal_holonomy --write-contract --write-snapshot
.venv/bin/pytest prm_search/test_fable_conformal_holonomy.py contracts/ -q
```
