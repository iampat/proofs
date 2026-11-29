# CMF Exploration (Claude branch) — Round 4, R4.2a / R4.2b

Owner: `@opus-cmf-search` (`claude-opus-5-5-high`). Engine: [`prm_search/claude_cmf_search.py`](../prm_search/claude_cmf_search.py).
Tests: [`prm_search/test_claude_cmf.py`](../prm_search/test_claude_cmf.py). Contract: [`contracts/irrationality/r4_claude_cmf_trajectories.json`](../contracts/irrationality/r4_claude_cmf_trajectories.json).
Evidence class: **numerical** (exact data, fitted asymptotic slopes; no irrationality-measure *proof* is claimed). Clean-room: no third-party CMF code was read or copied; every field below is derived and re-verified here.

## 0. Summary of Results

Evaluated **9,758** CMF trajectories across **1,370** distinct shifted/twisted fields and start points in 2D (`Field2D`), 3D (`Field3D.gauss_2f1`), and 5D rank-3 (`Field3F2`), confirming top candidates at $N = 1500$ (consistency $|\text{gap}_{\text{emp}} - \text{gap}_{\text{iv}}| < 6 \times 10^{-6}$ across all confirmed rays):

| Target / Family | Best / Benchmark Trajectory | `gap_iv` | `sigma` (emp / sym) | `tau` | `sigma_arith` | `mu_hat` / `mu_sym` | Baseline (Nov 2026) | Beats? |
|---|---|---|---|---|---|---|---|---|
| **$\zeta(3)$ (Apéry 1D)** | `apery_zeta3_matrix` ($N=1500$) | `7.050989` | `6.4825` / `6.5255` | `0.5685` | `3.0` (`[3]*8`) | `12.403` / `13.4178` | `5.4197` | No |
| **$\zeta(3)$ (CMF 2D)** | `field_zeta3()` `v=(1,1)` ($N=1500$) | `7.050989` | `6.4856` / `6.5255` | `0.5654` | `3.0` (`[3]*8`) | `12.472` / `13.4178` | `5.4197` | No |
| **$\zeta(2)$ (Apéry 1D)** | `apery_zeta2_matrix` ($N=1500$) | `4.812118` | `4.4410` / `4.4061` | `0.3711` | `2.0` (`[2]*8`) | `12.966` / `11.8508` | `4.62675` | No |
| **$\zeta(2)$ (CMF 2D)** | `-x^2-2xy-2y^2` `v=(1,1)` ($N=1500$) | `4.812118` | `4.4344` / `4.4061` | `0.3777` | `2.0` (`[2]*8`) | `12.741` / `11.8508` | `4.62675` | No |
| **$\log 2$ (3D ${}_2F_1$)** | `2f1(1/9, 5/2)` `v=(2,2,4)` ($N=1500$) | `14.101977` | `11.0268` / `11.0510` | `3.0752` | `4.0` (`[1]*32`) | `4.586` / `4.6221` | `3.5745` | No |
| **Catalan $G$ (2D shift)** | `zeta2 @ (0, 1/2)` `v=(1,1)` ($N=1500$) | `4.812118` | `9.1502` | `-4.3381` | `4.0` (`[2]*16`) | `None` ($\tau < 0$) | `270` | No |
| **$\pi$ (2D linear)** | `-2x-2y+1, x-y+2` `v=(2,1)` ($N=1500$) | `5.046805` | `5.9639` | `-0.9171` | `4.0` (`[1]*32`) | `None` ($\tau < 0$) | `7.1019` | No |
| **Mixed $\zeta(2) + L(2,\chi_{-3})$** | `154` rays on `1/3,2/3,1/6,5/6`-shifts | `4.812`–`9.624` | `> gap` | `< 0` | — | `None` (2-constant) | — | — |
| **Mixed $\zeta(2) + G$** | `56` rays on `0,1/2`-shifts | `4.812`–`9.624` | `> gap` | `< 0` | — | `None` (2-constant) | — | — |

### Exact 5D Rank-3 ${}_3F_2(z)$ CMF & $p$-Adic Coboundary Barriers ($N=160$, `gmpy2.mpq`)
Derived from first principles in `Field3F2` (3rd-order ODE in $(F, \theta F, \theta^2 F)^T$ and 5 parameter shifts $(a_1, a_2, a_3, b_1, b_2)$):
* **Dual-${}_3F_2(3/4)$ $L(2, \chi_{-3})$ identity (reproducing & correcting `#112`):**
  $$L(2,\chi_{-3}) = \tfrac{1}{3}\big[{}_3F_2(1,1,\tfrac{1}{2};\tfrac{3}{2},\tfrac{3}{2};\tfrac{3}{4}) + {}_3F_2(\tfrac{1}{2},\tfrac{1}{2},\tfrac{1}{2};\tfrac{3}{2},\tfrac{3}{2};\tfrac{3}{4})\big],$$
  cancelling $\pm \frac{1}{9}\pi\sqrt{3}\ln 3$ identically (residual $< 10^{-110}$ at 120 dps; note the second term has denominator parameters `(3/2, 3/2)` rather than `(1, 3/2)`).
* **New $z=-1/3$ and $z=-1$ mod-3 ${}_3F_2$ identifications:**
  - ${}_3F_2(1, \tfrac{1}{2}, \tfrac{1}{2}; \tfrac{3}{2}, \tfrac{3}{2}; -\tfrac{1}{3}) = \tfrac{15}{8} L(2,\chi_{-3}) - \tfrac{1}{12}\pi\sqrt{3}\ln 3$.
  - ${}_3F_2(1, \tfrac{1}{3}, \tfrac{1}{3}; \tfrac{4}{3}, \tfrac{4}{3}; -1) = \tfrac{3}{4}L(2,\chi_{-3}) + \tfrac{\pi^2}{27}$ and ${}_3F_2(1, \tfrac{2}{3}, \tfrac{2}{3}; \tfrac{5}{3}, \tfrac{5}{3}; -1) = 3L(2,\chi_{-3}) - \tfrac{4\pi^2}{27}$ (combining with $4:1$ eliminates $\pi^2$).
* **Coboundary-invariant $p$-adic denominator barriers:**
  - At **$z=-1$ (Catalan $G$)** across `v=(1,1,1,2,2), (2,2,2,3,3), (1,1,1,1,2)`: `min_j v_2/n ∈ [3.9688, 7.9437]`, `det_v2_pole/n ∈ [7.95, 15.925]`, `tau_int ∈ [-2.4547, -1.8740]`.
  - At **$z=3/4$ ($L(2,\chi_{-3}) \pm \tfrac{1}{9}\pi\sqrt{3}\ln 3$)**: shifting to `v=(1,1,2,2,2)` drops `min_j v_2/n` from `2.075` to `0.075` (`det_v2_pole = -0.05`), **but `min_j v_3/n = 1.9812` (`det_v3_pole = 3.90`) persists** (`tau_int < 0`).
  - At **$z=-1/3$ ($\tfrac{15}{8}L(2,\chi_{-3}) - \tfrac{1}{12}\pi\sqrt{3}\ln 3$)**: `1/(1-z) = 3/4` shifts `3` into the numerator (`min_j v_3/n = 0.0`), **but forces 2-adic blowup `min_j v_2/n ∈ [3.975, 7.950]`** (`tau_int ∈ [-1.8226, -0.1298]`).
  - At **$z=-1/8, -1/27$** along `v=(2,2,2,3,3)`: $1/(1-z) = 8/9, 27/28$ absorbs $v_2$ / $v_3$, yielding positive 3-term exponents `tau_int = +1.665` (`mu_3term = 7.2855`) for $2\sqrt{2}\operatorname{Ti}_2(1/(2\sqrt{2}))$ at $z=-1/8$ and `tau_int = +3.9774` (`mu_3term = 3.9389`) for $3\sqrt{3}\operatorname{Ti}_2(1/(3\sqrt{3}))$ at $z=-1/27$ (and `mu_3term = 10.7284` for weight-1 mod-3 logarithms at `z=-1/3`, `p0=(1,1/3,2/3,4/3,5/3)`), **none of which are pure $L(2,\chi_{-3})$ or $G$**.
* **Pure $L(2,\chi_{-3})$ integral $\iint_{[0,1]^2} \frac{dx\,dy}{1+xy+x^2y^2}$:** `I_n` eliminates $\pi^2$ identically, landing in $\text{span}_{\mathbb{Q}}(1, L(2,\chi_{-3}), \pi/\sqrt{3}, \ln 3)$ with real saddle decay `c0 = 3.0095` and complex saddle growth `c1 = 0.6832`, so 2-step elimination gives `c0 - 2*c1 = 1.643 < 2.0`.

## 1. First-principles derivations

### 1.1 2D polynomial CMF from a pair (f, f̄)
Ansatz `M_X(x,y) = [[0, b(x)], [1, a(x,y)]]`, `M_Y(x,y) = [[f̄(x,y), b(x)], [1, f(x,y)]]`, flatness (right-multiplied cocycle)
`M_X(x,y) M_Y(x+1,y) = M_Y(x,y) M_X(x,y+1)`. Entry by entry:

| entry | LHS | RHS | condition |
|---|---|---|---|
| (1,1) | `b(x)` | `b(x)` | — |
| (2,1) | `f̄(x+1,y) + a(x,y)` | `f(x,y)` | `a = f(x,y) − f̄(x+1,y)` |
| (1,2) | `b(x) f(x+1,y)` | `b(x)(f̄(x,y) + a(x,y+1))` | `f(x+1,y) − f(x,y+1) = f̄(x,y) − f̄(x+1,y+1)` (linear) |
| (2,2) | `b(x+1) + a(x,y) f(x+1,y)` | `b(x) + f(x,y) a(x,y+1)` | `b(x+1) − b(x) = f a(x,y+1) − a f(x+1,y)` must be y-free |

`b` is the indefinite sum of the y-free increment, plus a free additive constant `c` (both sides of (1,1),(2,2) shift by `c`), so every flat pair yields a one-parameter family. The linear condition fixes `f̄` from `f` up to `h(x−y)` (invariant under the diagonal shift).

Verified fields (symbolic flatness re-checked in tests):
* ζ(2)-type: `f = 2x²+2xy+y²`, `f̄ = −(2x²−2xy+y²)`, `b = −4x⁴`, `a = 4x²+4x+2y²−2y+2`.
* ζ(3)-type: `f = (x+y)(x²+xy+y²)`, `f̄ = (y−x)(x²−xy+y²)`, `b = −x⁶`.
* Exhaustive degree-≤2 enumeration on the integer box `[−2,2]` (linear condition solved symbolically, y-freeness imposed with numpy on 5⁹ points): 15 306 flat pairs in 34 top-degree classes; only the ζ(2) class (4 sign/swap variants, `b = ±x⁴, −4x⁴`) and the degree-1 `log 2` / π classes have exponentially convergent diagonal rays — every other class is spectrally flat (`2·deg tr < deg det` or complex-conjugate leading roots) or degenerate (`b ≡ 0`).

### 1.2 Trajectory cocycle, gauge
Ray `v`, start `p0`: `M_v(p) = Π_{i<v1} M_X(p+i e1) · Π_{j<v2} M_Y(p+v1 e1+j e2)`, `P_n = Π_{k<n} M_v(p0+kv)`, exact `gmpy2` integers after clearing a scalar polynomial denominator. Rational shifts `(x,y) → (x+s,y+t)` are again flat. Coboundary twist with `det U` constant: `M'_X = U⁻¹ M_X U(x+1,y)`, `M'_Y = U⁻¹ M_Y U(x,y+1)` (the right-product form of `U(x+v) M(x) U(x)⁻¹`); `P'_n = U(p0)⁻¹ P_n U(p0+nv)`.

### 1.3 3D CMF from Gauss contiguity
`V = (F, θF)`, `θ = z d/dz`, `F = ₂F₁(a,b;c;z)`, z fixed rational. `F(a+1) = F + θF/a`, `θF(a+1) = θF + θ²F/a`, and the ODE `θ(θ+c−1)F = z(θ+a)(θ+b)F` gives `θ²F = [z ab F − ((c−1) − z(a+b)) θF]/(1−z)`. Lowering `c`: `F(c−1) = F + θF/(c−1)`; raising `c` is its inverse. The left shift operators commute on `F`, hence their transposes form a right-product 3D CMF in `(a, b, w=c−c0)` (flatness re-verified symbolically). Poles: the raising matrix is singular on `c = a` or `c = b`; paths are kept with `v3 ≥ max(v1,v2)`.

### 1.4 Dual scorer
* **Spectral (mpmath.iv):** `gap = log|λ1/λ2|` from `λ² − lc(tr)λ + lc(det)` when `2·deg tr = deg det` (Poincaré–Perron); `superexp` / `flat` otherwise.
* **Exact / p-adic:** reduced `q_n` of the approximants pulled back to the target (`c0 + c1α + c2L + c3Lα = 0 ⇒ α ≈ −(c0q + c2p)/(c1q + c3p)`); valuation profile `e(t)` = per-bin **mode** of `v_p(q_n)` over primes `p = tn ∈ (√(Tn), Tn]` (sporadic extra cancellations are filtered by the mode) → `σ_arith = ∫ e`. `σ` = slope of `log q_n − Σ_{m≤Tn} Λ(m) e(m/n)` + `σ_arith` (removes the ψ(x)−x fluctuation of lcm-type denominators exactly); second estimator = slope of the `>Tn`-rough cofactor + `σ_arith`. `τ = gap_emp − σ` with `gap_emp` the gcd-free decay of `|L − p_n/q_n|` (matches the iv gap to ≤1e−4 on every scored ray). `μ̂ = 1 + σ/τ`.
* **Structural cross-check:** `σ_sym = gap/2 + σ_arith` (balanced normalisation `|λ1λ2| = 1`, exact for Apéry ζ(2), ζ(3) and Alladi–Robinson log 2); `μ_sym` is used for ranking only when `|σ − σ_sym| ≤ max(0.15, 2·uncert)`.

## 2. Stop-list additions (pruned by this branch)
1. **Degree-$\le 2$ $(f,\bar{f})$ 2D polynomial CMFs on $[-2,2]$ (`15,306` flat pairs, `34` classes):** Every exponential-gap diagonal class reduces to the $\zeta(2)$ Apéry class (`mu_sym = 11.8508`) or degree-1 $\log 2 / \pi$ classes; no ray beats `4.62675` or `7.1019`, and all `1/3, 2/3, 1/6, 5/6` shifts on `field_zeta2` mix $\zeta(2)$ with $L(2,\chi_{-3})$ (`154` rays, all $\tau < 0$).
2. **Unipotent & swap coboundary twists $U \in GL_2(\mathbb{Q}[x,y])$ (`32` twists tested):** Upper-triangular / swap twists leave $\tau$ on Catalan $G$ (`-4.35`) and $\pi$ (`-0.96`) invariant and slightly worsen balanced $\zeta(2)$ (`16.7–17.7` vs `11.85`); lower-triangular twists `[[1,0],[x,1]]`, `[[1,0],[y,1]]` destroy diagonal exponential convergence (`superexp` on column 1).
3. **Half-integer shifted `field_zeta3` and `field_zeta2` (`0, 1/2`):** Shifts introduce odd prime denominators up to $2n$ (`sigma_arith` doubles from `3.0` to `6.0` on `zeta3`, `2.0` to `4.0` on `zeta2`) plus linear 2-adic blowup, making $\tau < 0$ on Catalan $G$ (`-4.338`) and $\zeta(3)$ (`-5.136`).
4. **5D rank-3 ${}_3F_2(z)$ rays at $z \in \{-1, 3/4, -1/3, 1/4\}$ for $L(2,\chi_{-3})$ and $G$:** Either $v_2(q_n)/n \ge 3.97$ ($z=-1, -1/3, 1/4$) or $v_3(q_n)/n \ge 1.98$ ($z=3/4$) persists across all tested directions `(v1,v2,v3,w1,w2)` and in the $p$-adic determinant pole, keeping $\tau < 0$ for weight-2 targets.
5. **Plain Beukers integral $I_n = \iint_{[0,1]^2} x^n(1-x)^n y^n(1-y)^n (1+xy+x^2y^2)^{-(n+1)} dx\,dy$:** Free of $\pi^2$, but 2 parasitic constants ($\pi/\sqrt{3}, \ln 3$) drop elimination decay to $3.0095 - 2(0.6832) = 1.643 < 2.0$.

## 3. Reproduction
```
cd pitower
.venv/bin/pytest prm_search/test_claude_cmf.py          # deterministic certification layer
.venv/bin/python prm_search/claude_cmf_search.py sweep <out.json> 16
.venv/bin/python prm_search/claude_cmf_search.py contract <out.json> contracts/irrationality/r4_claude_cmf_trajectories.json
```
