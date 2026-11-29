# Modular & Elliptic $q$-Uniformization Holonomy Explorer for $L(2, \chi_{-3})$ and Catalan's Constant $G$

- **Track:** Round 5 `R5.2b` (`gemini4-hydrogen-r5-modular-holonomy-004`)
- **Code & Tests:** [modular_holonomy_explorer.py](../prm_search/modular_holonomy_explorer.py), [test_modular_holonomy.py](../prm_search/test_modular_holonomy.py)
- **Certified Artifact:** [r5_modular_holonomy.json](../contracts/irrationality/r5_modular_holonomy.json)
- **Breakthrough Claimed:** `false` (`evidence_class = "certified computation"`, dual-method `mpmath.iv` at `110 dps`, exact `gmpy2.mpq` $q$-series up to `N = 80`)

---

## 0. O5 Claims & Novelty Ledger

| ID | Claim Summary | Novelty Tag | Evidence Class | Literature Check | External Gate |
|---|---|---|---|---|---|
| `M1` | Exact `gmpy2.mpq` $q$-series (`N <= 80`) & $\operatorname{lcm}[1..n]^2$ denominator preservation (`0` violations for $n \le 50$, powers $j \le 3$) across 10 integral Hauptmoduln on $X(2), X_0(2), X_0(3){\cong}X_1(3), X_0(4){\cong}X_1(4), X_0(6), X_0(8), X_0(9), X(4){\cong}X_0(16)$ | `routine` | `certified computation` | `2026-11-28` | `false` |
| `M2` | Dual-method `110 dps` `mpmath.iv` reproduction of CDT `arXiv:2510.04156` Thm 5.1 ($\mu(L(2,\chi_{-3})) \le 24,781$, $S \approx 0.0003777$, $Q_\infty \approx 13.9938$) & `arXiv:2408.15403` Def A.4.2 winding/$I_{\text{BC}}/\rho$ check | `re-formalization` (`arXiv:2510.04156`, `arXiv:2408.15403`) | `certified computation` | `2026-11-28` | `false` |
| `M3` | Exact closed-form Ford-circle Jensen formula $I_{\text{BC}}(u(r\cdot)) = \log|u'(0)r| + \mathcal{F}_N(r)$ on $\Gamma_0(N)$ verified against `110 dps` quadrature & 2D debiased Bost–Charles | `routine` | `certified computation` | `2026-11-28` | `false` |
| `M4` | Quantitative 2-adic cusp-width ladder ($256 \to 16 \to 4 \to 2$) and Schwarz obstruction ($S < 0$) across all genus-0 $\eta$-quotient uniformizers of level $N \in \{4, 8, 16\}$ for Catalan's constant $G = \operatorname{Im}\operatorname{Li}_2(i)$ | `numerical` | `certified computation` | `2026-11-28` | `false` |

---

## 1. Why Modular Pullbacks Break the Slit Wall for $L(2, \chi_{-3})$

On $\mathbb{P}^1 \setminus \{\text{slit cuts}\}$, Koebe's distortion theorem caps conformal radii near $4^{1/d}$, whereas the polylogarithm $\operatorname{Li}_2(z)$ carries a denominator slope $\tau_2 = 2 > \frac{\log 4}{d}$. Following Calegari–Dimitrov–Tang (`arXiv:2510.04156`, `arXiv:2408.15403`), pulling back along a genus-0 modular uniformizer $z(q) \in q\mathbb{Z}[[q]]$ of a congruence curve $X_\Gamma$:
1. **Preserves Taylor denominators strictly:** Every coefficient of $\operatorname{Li}_1(z(q))$, $\operatorname{Li}_2(z(q))$, $C_G(z(q))$, and products $\prod_{i=1}^j \operatorname{Li}_s(z(q))$ divides $\operatorname{lcm}[1..n]^s$ (or $\prod_{i=1}^j \operatorname{lcm}[1..\lfloor n/i\rfloor]^s$) with **zero** $p$-adic penalty.
2. **Generates analytic gain in $|z'(0)|$:** Since $z(q) = C q + O(q^2)$ has integer leading coefficient $|C| > 1$ (cusp width & 2-adic/3-adic normalization), analytic continuation over the universal cover $\mathbb{H}/\Gamma \to \mathbb{P}^1 \setminus \{\text{cusps}\}$ supplies $\log|\varphi'(0)| = \log|C| + \log|\psi'(0)|$ in exchange for boundary growth $I_{\text{BC}}(\varphi)$ across hyperbolic cusps.

### 1.1 Verified $q$-Series Denominator Preservation (`N = 80`, Checked `n <= 50`)

All 10 integral Hauptmoduln audited in `series_audits_N80_n50` achieve `all_zero_violations = true` across $\operatorname{Li}_1(z(q))$, $\operatorname{Li}_2(z(q))$, $C_G(z(q))$, and powers $j \in \{1, 2, 3\}$ up to $n = 50$:

| Uniformizer UID | Curve | Leading $z'(0)$ | Min $v_2([q^n]\operatorname{Li}_2(z))/n$ | $v_2([q^n]z)$ at Squares / Odd Squares |
|---|---|---|---|---|
| `X0_2_h_CDT` | $X_0(2)$ | `-256` | `0.1633` | $v_2(z_1)=8, z_9=8, z_{25}=8, z_{49}=8$ |
| `X2_lambda` | $X(2) \cong X_0(4)$ | `16` | `0.0816` | $v_2(z_1)=4, z_9=4, z_{25}=4, z_{49}=4$ |
| `X0_8_neg4_t8a_zagierE` | $X_0(8)$ | `-4` | `0.0400` | $v_2(z_1)=2, z_9=2, z_{25}=2, z_{49}=2$ |
| `X0_8_4_t8b_quad_lam` | $X_0(8)$ | `4` | `0.0400` | $v_2(z_1)=2, z_9=2, z_{25}=2, z_{49}=2$ |
| `X0_8_4_t8c` | $X_0(8)$ | `4` | `0.0400` | $v_2(z_1)=2, z_9=2, z_{25}=2, z_{49}=2$ |
| `X4_X0_16_w_theta` | $X(4) \cong X_0(16)$ | `2` | `0.0000` | $v_2(z_1)=1, z_9=1, z_{25}=1, z_{49}=1$ |
| `X0_3_u3` | $X_0(3) \cong X_1(3)$ | `1` | `-1.0000` | $v_2 = 0$ on odd squares |
| `X0_4_u4a_zudilin` | $X_0(4) \cong X_1(4)$ | `1` | `-1.0000` | $v_2 = 0$ on odd squares |
| `X0_6_xc_CDT` | $X_0(6)$ | `1` | `-1.0000` | $v_2 = 0$ on odd squares |
| `X0_9_u9` | $X_0(9)$ | `1` | `-1.0000` | $v_2 = 0$ at $1, 25, 49$ |

We also verified Zagier Sequence C (`zagier_seq_c_qseries`) to $n = 50$: $H_A(x) \in \mathbb{Z}[[q]]$, $[q^n] H_B(x), [q^n] H_C(x) \in \operatorname{lcm}[1..n]^{-2}\mathbb{Z}$, and the first 6 coefficients of $G_A(y)$ equal `[2, 33, 314, 3950, 54127, 777585]`.

---

## 2. CDT Theorem 5.1 Certification & Twists on $X_0(3), X_1(3), X_0(6), X_0(9)$

Using dual-method `mpmath.iv` at `110 dps` (`thm_2_6_mu_hol_iv`: analytic closed form vs monotonic bisection on Theorem 2.6):

- **Exact CDT §5 / Eq (5.1) Reproduction (`h \circ \psi` on $X_0(2)$):**
  - $|\varphi'(0)| = \frac{1394774900105110171648000000000}{8658833407565631122430056127}$, $\log|\varphi'(0)| = 5.08190831624609876894898$
  - $\tau = \frac{27}{80} + \frac{191}{49} = \frac{16603}{3920} = 4.2354591836734693877551$, $m = 14$, $E = 1/2$
  - With CDT's certified $I_{\text{BC}} = 11.845$ and $\alpha = \log 11614$:
    - $S \in [0.000377704001200809765306586, 0.000377704001200809765306586]$
    - $Q_\infty \in [13.9937528956988356138523, 13.9937528956988356138523]$
    - $\mu_{\text{hol}} \in [24780.9715788602895068833, 24780.9715788602895068833] < 24,781$ (`dual_method_agree = true`).
  - Independent high-precision check of `arXiv:2408.15403` Def A.4.2 (`4` slits + `1` lune):
    - $q_0 \approx 0.0000541829654287708125505176$ where $h(q_0) = -1/72$
    - Pullback root $\rho \approx 0.000049668075658459181134 - 0.00007034122978052301533 i$ (`|h(psi(rho)) + 1/72| = 1.87268e-139`), giving $|1/\rho| \approx 11613.1515485417828358382 < 11614$
    - Boundary winding number of $h(\psi(z)) + 1/72$ on $|z|=1$ equals `1.0` (single overconvergent root) and 1024-pt debiased Bost–Charles integral equals `11.842412862656223`.

- **Twists & Atkin–Lehner Involutions ($X_0(3)\cong X_1(3), X_0(6), X_0(9)$):**
  - Exact involutions verified at $\tau_0 = 0.13 + 0.42 i$ to `< 1e-34`: on $X_0(6)$, $W_2(x_c) = (x_c-1)/(9x_c-1)$, $W_3(x_c) = 1/(9x_c)$, $W_6(x_c) = (1-9x_c)/(9(1-x_c))$; on $X_0(3)$, $u_3(\tau) u_3(-1/3\tau) = 1/729$; on $X_0(9)$, $u_9(\tau) u_9(-1/9\tau) = 1/27$.
  - Evaluating Borwein's cubic $X_1(3) \cong X_0(3)$ ratio $(c/a)^3 = \frac{27 u_3}{1 + 27 u_3}$ (or `X0_3_j_twist_decoy`) beyond $|q_{\text{ell},3}| = e^{-\pi/\sqrt{3}} \approx 0.1630335$ injects interior poles (`pole_winding = 3.0` at $r = 0.5$); similarly moving the pole to the $\mathbb{Q}(\zeta_3)$ cusps on $X_0(9)$ (`X0_9_zeta3_twist_decoy`) creates an interior pole at $q \approx -0.546293$ (`pole_winding = 3.0` at $r = 0.7$). Both are rejected outright by O3.
  - Holomorphic Atkin–Lehner cusp-pole rearrangements on $X_0(6)$ (`X0_6_xc_CDT` vs `X0_6_xb_W2`, pole at $1/2$ vs $1/3$) leave $|z'(0)|=1$ and the disc Ford-circle energy invariant (`I = 0.946281646` at $r = 0.8$).

---

## 3. Modular Uniformizers of 4th Roots of Unity & Quantitative Obstruction for Catalan $G$

### 3.1 Explicit Genus-0 Enumeration & Cusp Geometry ($N \in \{4, 8, 16\}$ and $\Gamma_1(8)$)

Exhaustive search (`scan_genus0_eta_hauptmoduln`) finds all degree-1 ($\operatorname{ord}_\infty = 1$) $\eta$-quotient Hauptmoduln: 1 each for $N \in \{2, 3, 9\}$, 2 for $N=4$, and 3 each for $N \in \{6, 8, 16\}$. Furthermore:
- **`X(4) ~ X_0(16)` is the unique minimal-level modular curve whose cusps directly hit $\{\pm i\}$:** Its 6 cusps $\{\infty, 0, 1/2, 1/8, 1/4, 3/4\}$ map under $w_{X(4)}(q) = \frac{\theta_2(8\tau)}{\theta_3(8\tau)} = 2q \frac{\eta(4\tau)^2 \eta(16\tau)^4}{\eta(8\tau)^6} = 2q - 4q^5 + 10q^9 - 20q^{13} + 36q^{17} - \dots \in 2q\mathbb{Z}[[q^4]]$ to $\{0, 1, -1, \infty, +i, -i\}$ respectively. Exact identities verified to $N=55$:
  $$w_{X(4)}(q) = \frac{2 t_{16a}(q)}{1 + 2 t_{16a}(q)} = \frac{2 t_{16c}(q)}{1 - 2 t_{16c}(q)}, \qquad w_{X(4)}(q)^2 = 4 t_{8b}(q^2).$$
- **Quadratic pullback on $X_0(8)$:** The level-8 coordinate $4 t_{8b}(q) = \sqrt{\lambda(4\tau)} = 4q \frac{\eta(2\tau)^4\eta(8\tau)^8}{\eta(4\tau)^{12}} = 4q - 16q^3 + 56q^5 - \cdots$ maps its 4 cusps $\{\infty, 0, 1/2, 1/4\} \mapsto \{0, 1, -1, \infty\}$ and hits $+i$ in the **interior** at $\tau = (1+i)/4$ ($|q| = e^{-\pi/2} \approx 0.20788$, verified to `< 1e-35`). Note $\Gamma_1(8)$ also has 6 cusps (widths `[8, 8, 1, 4, 2, 1]`), with $\mathbb{Q}(\sqrt{2})$ conjugate cusps rather than $\mathbb{Q}(i)$.

### 3.2 Closed-Form Ford-Circle Sheet Growth & Sharpest Slack $S$

For any modular pullback $\varphi = u \circ \psi$ with $\psi(z) = r z$ ($0 < r < 1$) and $u = C \cdot t \in \mathbb{Z}[[q]]$ of level $N$ having its simple pole at cusp $a/b$ of denominator $b \mid N$:
- At $y = \frac{\log(1/r)}{2\pi}$, the exact Ford-circle Jensen formula gives
  $$I_{\text{BC}}(u(r\cdot)) = \log|C \cdot r| + \mathcal{F}_N(r),$$
  summing logarithmic contributions over all $\Gamma_0(N)$-equivalent pole preimages $b \tau + k \in \mathbb{H}$ as $\psi$ crosses into neighboring Ford circles for $r > e^{-2\pi / N}$.
- Across all $N \in \{4, 8, 16\}$ scans in `level_4_8_16_disc_and_lune_optima`, closed-form `ford_circle_energy_iv`, 140-dps split quadrature `ford_circle_energy_quad_iv`, and 2D debiased `bost_charles_debiased_2d_np` agree:

| Uniformizer UID | Curve | $|z'(0)|$ | $\log|z'(0)|$ | Univalence $e^{-2\pi/N}$ | Best Disc $r^*(m=14)$ | Sharpest Disc $S_{m=14}$ (`110 dps` `iv`) | Best Lune $S_{m=14}$ | Schwarz Cap $S_{\text{cap},\infty}$ |
|---|---|---|---|---|---|---|---|---|
| `X0_8_neg4_t8a_zagierE` | $X_0(8)$ | `4` | `1.386294` | `0.455938` | `0.9264` | **`-0.93052594`** | `-0.951764` | `-0.613706` |
| `X0_8_4_t8b_quad_lam` | $X_0(8)$ | `4` | `1.386294` | `0.455938` | `0.9264` | **`-0.93052594`** | `-0.952208` | `-0.613706` |
| `X4_X0_16_w_theta` | $X(4)\cong X_0(16)$ | `2` | `0.693147` | `0.675232` | `0.9622` | `-1.46526267` | `-1.502995` | `-1.306853` |
| `X0_4_u4a_zudilin` | $X_0(4)\cong X_1(4)$ | `1` | `0.000000` | `0.207880` | `0.8579` | `-2.43559716` | `-2.444410` | `-2.000000` |

(At $m = 100$, the disc optima approach $-0.678335$ on $X_0(8)$ and $-1.339167$ on $X_0(16)$, strictly bounded above by $S_{\text{cap},\infty}$.)

### 3.3 Why Genus-0 Modular Uniformizers Hitting $\pm i$ Face a Hard Wall for $G$

Three exact mechanisms interlock quantitatively:
1. **The 2-Adic Cusp-Width / Degree Ladder (`256 -> 16 -> 4 -> 2`):** Passing from $X_0(2)$ ($|h'(0)| = 256$) and $X(2)$ ($|\lambda'(0)| = 16$) to modular curves capable of separating or uniformizing 4th-root singularities forces higher index/cusp widths at $\infty$: $|z'(0)| = 4$ on $X_0(8)$ and $|z'(0)| = 2$ on $X(4) \cong X_0(16)$ (minimal level with $\mathbb{Q}(i)$-conjugate cusps $\mapsto \pm i$).
2. **Invariance Under $q \mapsto 2^{-c} q$ Scaling (`Z[1/2][[q]]` Penalty):** Attempting to boost the derivative of $w_{X(4)}(q)$ by rescaling $w_{X(4)}(q/2) = q - \frac{1}{8} q^5 + \frac{5}{256} q^9 - \cdots \in \mathbb{Z}[1/2][[q]]$ injects $v_2([q^n]) \sim -n$ (verified up to $n = 45$: $v_2 = -43$ at $n=45$, and $[q^{41}]\operatorname{Li}_2(w_{X(4)}(q/2))$ has $v_2 = -39$). Equivalently, Zudilin's ${}_2F_1(1/2, 1/2; 1; w)$ is integral at $w = -16 u_{4a}(q)$ but suffers $16^{-n}$ blowup ($v_2(16) = -62$) at $w = u_{4a}(q)$. This adds $+c\log 2$ back to $\tau$, leaving $S$ strictly invariant.
3. **Absolute Schwarz–CDT Obstruction ($S < 0$):** Since any conformal $\psi: \mathbf{D} \to \mathbf{D}$ obeys $|\psi'(0)| \le 1$, any composition $\varphi = z \circ \psi$ without interior poles satisfies $\log|\varphi'(0)| \le \log|z'(0)|$. Meanwhile the holonomy functional requires minimizing $I_{\text{BC}}(\varphi) \ge \log|\varphi'(0)|$, forcing
   $$S = \log|\varphi'(0)| - \tau_2 - \frac{I_{\text{BC}}(\varphi)}{m} \le \left(1 - \frac{1}{m}\right)\log|z'(0)| - 2 < 2\log 2 - 2 = -0.6137056 < 0$$
   for Catalan's $G$ across all holomorphic pullbacks on all genus-0 $\eta$-quotient uniformizers of levels $4, 8, 16$. Breaking past $\tau_2 = 2$ with a modular pullback for Catalan's $G$ requires either arithmetic cancellations shrinking $\tau_{\text{eff}} < 2\log 2 \approx 1.3863$ in $\mathbb{Q}(i)$-valued series or a genuine multi-variable / non-conformal elimination rather than single-variable integral Hauptmoduln on $X(4)$ or $X_0(8)$.

---

## 4. Hard O3 Decoy Audits

| Candidate | Verdict Status | Diagnostic / Rejection Mechanism |
|---|---|---|
| `CDT_Thm_5_1_L2_chi_minus3` | `O3_ADMISSIBLE_PASSED` | Holomorphic on $\mathbf{D}$, `wind = 1.0`, integral $q$-series, $S = +0.000378 > 0$ |
| `X0_3_j_twist_decoy_at_r0.5` | `REJECTED_INTERIOR_POLE` | Elliptic triple pole of $729 u_3/(1 + 27 u_3)$ at $|q| = e^{-\pi/\sqrt{3}} \approx 0.16303$, `pole_winding = 3.0` |
| `X0_9_zeta3_twist_decoy` | `REJECTED_INTERIOR_POLE` | Pole of $3 u_9/(1 + 3 u_9)$ at $q \approx -0.546293$ inside $r = 0.7$, `pole_winding = 3.0` |
| `X0_2_1lune_excess_sheets` | `REJECTED_EXCESS_OVERCONVERGENT_PREIMAGES` | Unshielded boundary encloses `3` preimages of overconvergent singularity (allowed $\le 1$) |
| `Zudilin_neg16_u4a_unaccounted_2adic` | `REJECTED_UNACCOUNTED_PADIC_DENOMINATORS` | Unaccounted $4\log 2 \approx 2.772589$ 2-adic denominator penalty drops effective slack to $S_{\text{eff}} = -2.652876$ |
| `X0_8_best_disc_m14_catalan` | `REJECTED_NONPOSITIVE_SLACK` | Holomorphic, `0` $p$-adic violations, yet sharpest $S = -0.930526 \le 0$ fails $S > 0$ |
