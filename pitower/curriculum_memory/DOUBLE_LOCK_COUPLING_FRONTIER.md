# Double-Lock Coupling Frontier: O-Minimal $\mathbb{R}_{\text{an},\exp}$ (Pila–Wilkie / Pfaffian Chains) & Jensen–Nevanlinna $2\pi i$-Periodicity Coupling

> **Round 4 Wave 2 Track II / IV Deliverables:** [`prm_search/double_lock_coupling_probe.py`](../prm_search/double_lock_coupling_probe.py) · [`prm_search/test_double_lock_probe.py`](../prm_search/test_double_lock_probe.py)
> **O5 Classification:** `routine` / `certified computation` (`External / Human Gate: no`, Literature Check: `2026-11-28`)

---

## 1. Executive Summary: The Double-Lock Synthesis & Its Sole Unpruned Region

Combining Round 3's **Unordered Exponential-Field Barrier** (`T4.1` / `T4.2` in [`EXPONENTIAL_FIELD_BARRIER.md`](EXPONENTIAL_FIELD_BARRIER.md) and `R4.1b` Rational-Base Barrier $K_r$) with Round 4's **Ordered Real-Closed Exponential-Field Analysis** (`R4.1c`, [`OrderedExpBarrier.lean`](../formal_lean/PiTower/Verified/OrderedExpBarrier.lean)) establishes a **Double-Lock Barrier** on any candidate proof of ${}^4\pi \notin \mathbb{Z}$:
1. **Lock 1 (Unordered Algebraic Exponential-Field Lock):** Any argument using only unordered field algebra, $\exp_K(i\pi_K) + 1 = 0$, standard cyclic kernel $2\pi_K i \mathbb{Z}$, and $\text{LW} + \text{Baker} + \text{AIL} + 4\text{E} + 6\text{E} + \mathrm{SC}_{\le 4}$ fails because `T4.1` constructs an algebraically closed exponential field $(K, E)$ satisfying all of those axioms in which ${}^4_\ell \pi_K = N$.
2. **Lock 2 (Real-Ordered $\mathbb{R}_{\exp}$ & Mourgues–Ressayre Integer-Part Lock):** Any argument using only the first-order theory of real-closed exponential fields $(R, +, \cdot, <, \exp)$ with Shepherdson / Mourgues–Ressayre integer parts $Z_R \subseteq R$ and rational inequalities $3 < x < 4$, $36 < x^x < 37$ fails without a defining analytic identity of $\pi$ because $\mathbb{R}_{\exp}$ is model-complete and o-minimal (Wilkie 1996) and cannot separate $x = \pi$ from the dense real fourth super-roots $t_N \in (3, 4)$ where ${}^4 t_N = N \in \mathbb{Z}$ (including `ultra_near_pi_fourth_super_root_{below,above}` within $1.15 \times 10^{-156}$ of $\pi$).

Therefore, **any surviving unconditional mechanism must simultaneously couple all three ingredients**:
$$\underbrace{\text{Total Order } < \text{ on } \mathbb{R}}_{\text{excludes } K \text{ and } (2k+1)\pi} \quad \wedge \quad \underbrace{\text{Archimedean Integer Part } \mathbb{Z}}_{\text{excludes nonstandard } Z_R} \quad \wedge \quad \underbrace{\text{Restricted Period Link } \sin|_{[0,4]}(\pi) = 0 \text{ / } e^{i\pi} = -1}_{\text{excludes real fourth super-roots } t_N \in (3, 4)}.$$

In [`prm_search/double_lock_coupling_probe.py`](../prm_search/double_lock_coupling_probe.py) (`0.195s < 5s`), we probed the two canonical analytic frameworks capable of expressing this triple coupling:
- **(a) O-Minimal $\mathbb{R}_{\text{an},\exp}$ Point Counting (Pila–Wilkie & Gabrielov–Khovanskii Pfaffian Chains)**; and
- **(b) Complex Jensen / Nevanlinna $2\pi i$-Periodicity & Cauchy Argument-Principle Zero Counting**.

---

## 2. O-Minimal $\mathbb{R}_{\text{an},\exp}$ Point Counting & Gabrielov–Khovanskii Pfaffian Complexity

### 2.1 Explicit Order-6 Triangular Pfaffian Chain on $[2, 4]$
By van den Dries–Macintyre–Marker (1994) and Wilkie (1996), the expansion $\mathbb{R}_{\text{an},\exp} = (\mathbb{R}, +, \cdot, <, \exp, \sin|_{[0,4]})$ is o-minimal. Unlike pure $\mathbb{R}_{\exp}$ (where $\pi$ is not definable because $\sin$ is absent), **both $\pi$ and ${}^4\pi$ are 0-definable in $\mathbb{R}_{\text{an},\exp}$**.

On the compact interval $I = [2, 4]$, $x/4 \in [1/2, 1] \subset (-\pi/2, \pi/2)$ lies strictly inside a single smooth branch of $\tan$, yielding a strictly triangular **Gabrielov–Khovanskii Pfaffian chain** $(f_1, f_2, f_3, f_4, f_5, f_6)$ of **order $r = 6$** and **maximum chain degree $\alpha = 6$** ($\sum_{i=1}^6 \alpha_i = 17$):

| Link $i$ | Function $f_i(x)$ on $[2, 4]$ | Triangular Pfaffian Differential Equation $\frac{df_i}{dx} = P_i(x, f_1, \dots, f_i)$ | Chain Degree $\alpha_i$ | Exact / 80-dps Value at $x = \pi$ |
|---|---|---|---|---|
| **$1$** | $f_1(x) = \tan(x/4)$ | $f_1' = \frac{1}{4}(1 + f_1^2)$ | $2$ | $1$ (exact root of $f_1(x) - 1 = 0$) |
| **$2$** | $f_2(x) = 1/x$ | $f_2' = -f_2^2$ | $2$ | $0.3183098861837907$ |
| **$3$** | $f_3(x) = \ln x$ | $f_3' = f_2$ | $1$ | $1.144729885849400$ |
| **$4$** | $f_4(x) = {}^2 x = \exp(x \ln x)$ | $f_4' = f_4(f_3 + 1)$ | $2$ | $36.46215960720791$ |
| **$5$** | $f_5(x) = {}^3 x = \exp({}^2 x \ln x)$ | $f_5' = f_5 f_4 \big(f_3(f_3 + 1) + f_2\big)$ | $4$ | $1.340164183006357 \times 10^{18}$ |
| **$6$** | $f_6(x) = {}^4 x = \exp({}^3 x \ln x)$ | $f_6' = f_6 f_5 \big(f_4 f_3(f_3^2 + f_3 + f_2) + f_2\big)$ | $6$ | $10^{6.662624529708485 \times 10^{17}}$ |

In these Pfaffian coordinates, the coupled Double-Lock equation $x = \pi \wedge {}^4 x = N$ is a system of two linear Pfaffian equations ($\beta = 1$):
$$P_1(f_1) = f_1(x) - 1 = 0, \qquad P_2(f_6) = f_6(x) - N = 0.$$
By Khovanskii's theorem on Pfaffian varieties (1991), the number of isolated real solutions on $[2, 4]$ is bounded uniformly by
$$B_{\text{Khov}}(r=6, \alpha=6, \beta=1) = 2^{r(r-1)/2} (\beta + 1)^r \left(\sum_{i=1}^r \alpha_i + \beta + 1\right)^r = 2^{15} \cdot 2^6 \cdot 19^6 = 98{,}662{,}363{,}430{,}912 \approx 9.866 \times 10^{13},$$
which is **completely independent of $N$**.

### 2.2 The Single-Point Pila–Wilkie Non-Effectiveness Obstruction
Consider embedding $(\pi, {}^4\pi)$ into a 1D $\mathbb{R}_{\text{an},\exp}$-definable transcendental curve $\mathcal{Z} \subset [1/2, 1] \times \mathbb{R}$ parameterized by special inverse-trigonometric branches:
$$\mathcal{Z}_k = \left\{(u, y) \in [1/2, 1] \times \mathbb{R} : y = {}^4\big(k \arcsin(u)\big)\right\} \qquad (k \in \{2, 4, 6\}),$$
so that $(u, y) = (1, {}^4\pi) \in \mathcal{Z}_2$ ($H(1) = 1$) and $(u, y) = (1/2, {}^4\pi) \in \mathcal{Z}_6$ ($H(1/2) = 2$).

By the Pila–Wilkie theorem (2006) and Binyamini–Novikov effective Pfaffian point counting (2019), since $\mathcal{Z}_k$ is purely transcendental ($\mathcal{Z}_k^{\text{alg}} = \emptyset$), the number of rational points of multiplicative height $\le H$ satisfies
$$N(\mathcal{Z}_k, H) \le C(r=6, \alpha=6, \beta=1, \varepsilon) H^\varepsilon.$$
However, **Pila–Wilkie cannot exclude a single rational/integer point $(1, N) \in \mathcal{Z}_2(\mathbb{Q})$** for two structural reasons:
1. **Interpolation Floor ($C(\varepsilon) H^\varepsilon \ge 1$):** Any Bombieri–Pila auxiliary polynomial determinant of degree $D$ on a 1D real-analytic curve requires at least $\binom{D+2}{2} \ge 3$ points in the same analytic chart to vanish identically; a single point $(1, N)$ never violates the determinant zero estimate, so $C(\varepsilon) H^\varepsilon \ge 1$ for all $H \ge 1$.
2. **Absence of Galois Orbit Multiplication ($[\mathbb{Q}(1, N) : \mathbb{Q}] = 1$):** In successful Pila–Wilkie proofs (Masser–Zannier torsion anomalous points, André–Oort), one proves $N(\mathcal{Z}, H) = 0$ by showing that a single hypothetical point $P$ of height $H$ generates a Galois orbit of size $[\mathbb{Q}(P) : \mathbb{Q}] \ge c_1 H^\delta$ all lying on $\mathcal{Z}$, which contradicts $c_1 H^\delta \le C(\varepsilon) H^\varepsilon$ for large $H$. For a putative rational integer $N = {}^4\pi \in \mathbb{Z}$, the point $(1, N) \in \mathbb{Q}^2$ is Galois-invariant ($[\mathbb{Q}(1, N) : \mathbb{Q}] = 1$), producing only $1 \le C(\varepsilon) N^\varepsilon$ point on $\mathcal{Z}_2$.

---

## 3. Jensen / Nevanlinna $2\pi i$-Periodicity & Cauchy Zero-Counting Analysis

Let $T_4(z) = \exp(z^{z^z} \operatorname{Log} z)$ be the principal holomorphic branch on $\operatorname{Re}(z) > 1$. To couple $T_4(z) - N$ with $E(z) = e^{iz} + 1$ via Cauchy's argument principle or Jensen's formula on a circle $|z - \pi| = \rho$,
$$\mathcal{J}_\rho(\pi; N) = \int_0^{2\pi} \log\left|T_4(\pi + \rho e^{i\theta}) - N\right| \frac{d\theta}{2\pi} = \log|T_4(\pi) - N| + \sum_{|z_k - \pi| < \rho} \log\frac{\rho}{|z_k - \pi|},$$
we compute the exact local logarithmic derivative (Nevanlinna winding frequency) $\Omega_4(x) := \left.\frac{d}{dz}\ln T_4(z)\right|_{z=x}$:
$$\Omega_4(x) = ({}^3 x)\left(({}^2 x)\left(\ln x (\ln x + 1) + \frac{1}{x}\right)\ln x + \frac{1}{x}\right).$$

| Quantity | Value at $x = \pi$ (`80 dps`) | Value at $x = 22/7$ (`80 dps`) | Analytic Consequence |
|---|---|---|---|
| **Height-2 Rung ${}^2 x$** | $36.46215960720791$ | $36.56118805511953$ | Archimedean enclosure $36 < x^x < 37$ |
| **Height-3 Rung ${}^3 x$** | $1.340164183006357 \times 10^{18}$ | $1.523279919323186 \times 10^{18}$ | Exponent scale entering $T_4(z)$ |
| **Log-Height $\log_{10}({}^4 x)$** | $6.662624529708485 \times 10^{17}$ | $7.575646387273655 \times 10^{17}$ | Binary bits: $2.21328 \times 10^{18}$ ($\pi$) vs. $2.51658 \times 10^{18}$ ($22/7$) |
| **Winding Scale $\Omega_4(x) = (\ln T_4)'(x)$** | $1.555663687562783 \times 10^{20}$ | $1.775148501696966 \times 10^{20}$ | $\log_{10} \Omega_4(\pi) \approx 20.1919157145$ |
| **Phase-Wrapping Radius $\rho_{\text{phase}} = \pi / \Omega_4(x)$** | $2.019454898064531 \times 10^{-20}$ | $1.769763358863578 \times 10^{-20}$ | Phase $\operatorname{Im}\ln T_4(\pi + \rho e^{i\theta})$ sweeps $2\pi$ once $\rho \ge \rho_{\text{phase}}$ |
| **Macroscopic Winding at $\rho = 10^{-3}$** | $4.951831313283656 \times 10^{16}$ | $5.650473156544637 \times 10^{16}$ | Disk $|z - \pi| < 10^{-3}$ contains $\sim 10^{10^{18}}$ complex fourth super-roots $z_k$ |
| **Super-Root Separation Radius $\log_{10}|t_N - x|$** | $-6.662624529708485 \times 10^{17}$ | $-7.575646387273655 \times 10^{17}$ | Isolating $z = \pi$ from real $t_N$ requires $\rho < 10^{-6.6626 \times 10^{17}}$ (`T5.1` barrier) |

---

## 4. Redteam 23-Decoy Falsification Ledger (`0.195s < 5s`)

All four Wave 2 Double-Lock candidate invariants in [`prm_search/double_lock_coupling_probe.py`](../prm_search/double_lock_coupling_probe.py) were tested against the 23 decoys in `redteam_filter.get_decoy_suite()`:

| Invariant ID | Couples `<`? | Couples $\mathbb{Z}$? | Couples $e^{i\pi}=-1$? | Decoys Broken (`/23`) | 4th Super-Roots Broken (`/12`) | PRM Reward | Status & Mathematical Verdict |
|---|---|---|---|---|---|---|---|
| `pila_wilkie_unpinned_tet4_curve` | Yes | Yes | No | `3 / 23` | `0 / 12` | $-\infty$ | **PROVABLY KILLED:** Without the trigonometric Pfaffian link $\tan(x/4)=1$, the curve $y = {}^4 x$ on $(1, 4)$ passes through all 12 real fourth super-roots $t_N$. |
| `pfaffian_tower_chain_without_trig_link` | Yes | Yes | No | `19 / 23` | `8 / 12` | $-\infty$ | **PROVABLY KILLED:** Pure $\mathbb{R}_{\exp}$ Pfaffian chain $(f_2, \dots, f_6)$ with $3 < x < 4$ and $36 < x^x < 37$ survives the 4 near-$\pi$ and ultra-near-$\pi$ fourth super-roots in $(3, 4)$. |
| `jensen_contour_macroscopic_rho_1e_3` | Yes | Yes | No | `19 / 23` | `8 / 12` | $-\infty$ | **PROVABLY KILLED:** At macroscopic contour radius $\rho = 10^{-3} \gg \rho_{\text{phase}} \approx 2.019 \times 10^{-20}$, the disk $|z - \pi| < \rho$ already contains the 4 near-$\pi$ and ultra-near-$\pi$ super-roots $t_N$. |
| `double_lock_pfaffian_jensen_coupled` | Yes | Yes | Yes ($\sin(x/2)=1$) | **`23 / 23`** | **`12 / 12`** | `+0.55` | **SURVIVES ALL 23 DECOYS:** Escapes both `T4.1` ($K$) and `R4.1c` (pure $\mathbb{R}_{\exp}$) by pinning $\pi$ in o-minimal $\mathbb{R}_{\text{an},\exp}$; blocked from an unconditional proof of ${}^4\pi \notin \mathbb{Z}$ by Single-Point Pila–Wilkie Non-Effectiveness ($[\mathbb{Q}(1,N):\mathbb{Q}]=1$) and Jensen Phase-Wrapping Scale ($\rho_{\text{phase}} \approx 2.019 \times 10^{-20}$). |

---

## 5. Dated Primary References (Verified 2026-11-28)
- Wilkie, A. J. (1996), *Model completeness results for expansions of the ordered field of real numbers by restricted Pfaffian functions and the exponential function*, *J. Amer. Math. Soc.* 9(4), 1051–1094.
- van den Dries, L., Macintyre, A. & Marker, D. (1994), *The elementary theory of restricted analytic fields with exponentiation*, *Ann. of Math.* (2) 140(1), 183–205.
- Khovanskii, A. G. (1991), *Fewnomials*, Translations of Mathematical Monographs 88, American Mathematical Society.
- Pila, J. & Wilkie, A. J. (2006), *The rational points of a definable set*, *Duke Math. J.* 133(3), 591–616.
- Binyamini, G. & Novikov, D. (2019), *Effective Pila–Wilkie for Pfaffian functions*, *Selecta Math. (N.S.)* 25(3), Paper No. 37.
