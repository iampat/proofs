# Mahler Functional Equations, $p$-adic Convergence Radii & Differential/Difference Transcendence on Power-Tower Generating Series

> **Round 4 Track II / PRM Search Deliverables:** [`prm_search/mahler_functional_probe.py`](../prm_search/mahler_functional_probe.py) · [`prm_search/test_mahler_probe.py`](../prm_search/test_mahler_probe.py)
> **O5 Classification:** `routine` / `certified computation` (`External / Human Gate: no`, Literature Check: `2026-11-28`)

---

## 1. Executive Summary & Round 4 Barrier Context

Following the Round 3 proof (`T4.1` / `T4.2` in [`EXPONENTIAL_FIELD_BARRIER.md`](EXPONENTIAL_FIELD_BARRIER.md) and `R4.1b` Rational-Base Barrier $K_r$) that **unordered exponential-field algebra** ($\text{LW} + \text{Baker} + \text{AIL} + 4\text{E} + 6\text{E} + \mathrm{SC}_{\le 4}$) cannot prove ${}^4\pi \notin \mathbb{Z}$ or ${}^4(22/7) \notin \mathbb{Z}$, Round 4 investigated whether **Mahler's functional-equation method ($f(z^d)$)**, **$p$-adic exponential/logarithm convergence radii ($|u|_p < p^{-1/(p-1)}$)**, or **differential/difference transcendence (Hölder–Ostrowski–Borel–Dwork holonomy)** applied to power-tower generating series
$$T_x(z) = \sum_{h=0}^\infty ({}^h x) z^h \qquad ({}^0 x = 1,\; {}^{h+1} x = x^{{}^h x})$$
and rational-base approximations ${}^4(22/7)$ yield a valid non-integrality invariant outside the unordered barrier.

Every candidate invariant was implemented in [`prm_search/mahler_functional_probe.py`](../prm_search/mahler_functional_probe.py) and tested deterministically (`0.21s < 5s`) against all **23 fake-$\pi$ and real super-root decoys** in [`redteam_filter`](../redteam_filter/decoy_bases.py) (including the 12 exact real fourth super-roots $t_N \in (1, 3) \cup (3, 4)$ where ${}^4 t_N = N \in \mathbb{Z}$).

### Core Findings
1. **Mahler $f(z^d)$ & D-Finite / Holonomic Growth Obstruction:** For every real base $x > e^{1/e} \approx 1.444667861$ (including $x = \pi \approx 3.14159265$ and $x = 22/7 \approx 3.14285714$), the tetration sequence ${}^h x$ grows as an iterated exponential tower ($\ln({}^{h+1} x) / {}^h x = \ln x > 0$), forcing the Cauchy–Hadamard archimedean radius of convergence to vanish identically:
   $$R_{\text{arch}}(T_x) = \left(\limsup_{h\to\infty} ({}^h x)^{1/h}\right)^{-1} = 0, \qquad R_{\text{arch}}\!\left(\sum_{h\ge 1} (\ln {}^h x) z^h\right) = 0.$$
   Moreover, ${}^h x$ violates both the coefficient growth bound of any linear Mahler functional equation $\sum_{j=0}^m P_j(z) f(z^{d^j}) = 0$ ($\log|a_h| \le C h$) and the Gevrey growth bound of any D-finite / holonomic differential equation ($\log|a_h| \le C h \log h$). Because this non-Mahler, non-holonomic divergence holds for **every** real fourth super-root $t_N \in (3, 4)$ with ${}^4 t_N = N \in \mathbb{Z}$, generating-series non-holonomicity does not obstruct integrality of the single coefficient $h = 4$.
2. **Exact $p$-adic Domain Obstructions for $r = 22/7$ ($p \in \{2, 3, 5, 7, 11\}$):**
   - At **$p \in \{2, 7, 11\}$**, $r = 22/7 = 2 \cdot 11 \cdot 7^{-1}$ is **not a $p$-adic unit** ($v_2(22/7) = +1$, $v_7(22/7) = -1$, $v_{11}(22/7) = +1$ with residue $2/7 \equiv 5 \pmod{11}$ of Teichmüller order $5$), so the direct $p$-adic logarithm series $\ln_p(1 + y)$ diverges or requires stripping uniformizers/poles via Iwasawa's extension $\ln_p(p) = 0$.
   - At **$p \in \{3, 5\}$**, because $22/7 - 1 = 15/7 = (3 \cdot 5)/7$, $r = 22/7$ is simultaneously a **3-adic and 5-adic principal unit** ($22/7 \in (1 + 3\mathbb{Z}_3) \cap (1 + 5\mathbb{Z}_5)$) with exact valuations:
     $$v_3(\ln_3(22/7)) = 1 > \frac{1}{3-1} = \frac{1}{2}, \qquad v_5(\ln_5(22/7)) = 1 > \frac{1}{5-1} = \frac{1}{4}.$$
     Consequently, the $p$-adic iteration $u_{h+1}^{(p)} = \exp_p(u_h^{(p)} \ln_p(22/7))$ converges on the **entire $p$-adic integer disk $\mathbb{Z}_p$** ($p \in \{3, 5\}$) as a strict contraction with Lipschitz constant $|\ln_p(22/7)|_p = p^{-1}$ and exact difference valuations $v_p(u_h^{(p)} - u_{h-1}^{(p)}) = h$ for $h = 1, 2, 3, 4$.
   - **The Archimedean–$p$-adic Branch Disconnection:** Despite $p$-adic convergence at $p \in \{3, 5\}$, the archimedean height-2 rung ${}^2_{\mathbb{R}}(22/7) = (22/7)^{22/7} \approx 36.56118806$ is irrational algebraic of degree $7$, and the height-3 rung ${}^3_{\mathbb{R}}(22/7) \approx 1.52327992 \times 10^{18}$ is **transcendental** by Gelfond–Schneider. Thus the archimedean exponential $\exp_{\mathbb{R}}({}^3_{\mathbb{R}}(22/7) \ln_{\mathbb{R}}(22/7))$ and the $p$-adic contraction $\exp_p({}^3_p(22/7) \ln_p(22/7))$ evaluate along incommensurable branches and cannot be equated to test ${}^4_{\mathbb{R}}(22/7) \in \mathbb{Z}$.

---

## 2. Exact $p$-adic Domain Obstruction Table for $r = 22/7$ vs. Archimedean Height

### 2.1 $p$-adic Valuation & Convergence Radius Table ($p \in \{2, 3, 5, 7, 11\}$)

Recall that in $\mathbb{C}_p$, the $p$-adic exponential series $\exp_p(u) = \sum_{n=0}^\infty u^n / n!$ converges if and only if
$$|u|_p < p^{-1/(p-1)} \iff v_p(u) > \frac{1}{p-1}.$$

| Prime $p$ | $v_p(22/7)$ | Unit Part $u_p$ | Teichmüller Order $d_p \mid (p-1)$ | $v_p(u_p - 1)$ | Iwasawa $v_p(\ln_p(22/7))$ | $\exp_p$ Disk Threshold $\frac{1}{p-1}$ | Direct $\ln_p$ & $\exp_p$ on $\mathbb{Z}_p$? | Truncated $\ln_p(u_p^{d_p}) \pmod{p^k}$ | Exact Local / Global Obstruction |
|---|---|---|---|---|---|---|---|---|---|
| **$p = 2$** | $+1$ | $11/7$ | $1$ ($11/7 \in 1+4\mathbb{Z}_2$) | $2$ | **$2$** | $1.0000$ | **No** ($v_2(r) = 1 \neq 0$) | $84 \pmod{2^8}$ | `NON_UNIT_UNIFORMIZER`: $2 \mid 22$ forces $22/7 \notin \mathbb{Z}_2^\times$; Iwasawa $\ln_2(2)=0$ discards uniformizer $2^1$ |
| **$p = 3$** | $0$ | $22/7$ | $1$ ($22/7 \in 1+3\mathbb{Z}_3$) | $1$ | **$1$** | $0.5000$ | **Yes** ($1 > 1/2$) | $519 \pmod{3^6}$ | `ARCHIMEDEAN_PADIC_BRANCH_DISCONNECTION`: $u \mapsto \exp_3(u\ln_3(22/7))$ is a contraction on $\mathbb{Z}_3$, disconnected from transcendental ${}^3_{\mathbb{R}}(22/7)$ |
| **$p = 5$** | $0$ | $22/7$ | $1$ ($22/7 \in 1+5\mathbb{Z}_5$) | $1$ | **$1$** | $0.2500$ | **Yes** ($1 > 1/4$) | $445 \pmod{5^6}$ | `ARCHIMEDEAN_PADIC_BRANCH_DISCONNECTION`: $u \mapsto \exp_5(u\ln_5(22/7))$ is a contraction on $\mathbb{Z}_5$, disconnected from transcendental ${}^3_{\mathbb{R}}(22/7)$ |
| **$p = 7$** | $-1$ | $22$ | $1$ ($22 \in 1+7\mathbb{Z}_7$) | $1$ | **$1$** | $0.1667$ | **No** ($v_7(r) = -1 < 0$) | $59311 \pmod{7^6}$ | `DENOMINATOR_POLE`: $|22/7|_7 = 7 > 1$ has a 7-adic pole; $\ln_7(1+y)$ diverges and $\ln_7(7)=0$ erases $7^{-1}$ |
| **$p = 11$** | $+1$ | $2/7$ | $5$ ($2/7 \equiv 5 \pmod{11}$) | $0$ | **$1$** | $0.1000$ | **No** ($v_{11}(r) = 1$, $d_{11}=5$) | $282491 \pmod{11^6}$ | `TEICHMULLER_AND_UNIFORMIZER`: $11 \mid 22$ ($22/7 \notin \mathbb{Z}_{11}^\times$) and unit part $2/7$ requires 5th-power Teichmüller twist $(2/7)^5 = 32/16807 \in 1+11\mathbb{Z}_{11}$ |

### 2.2 $p$-adic Contraction ($p \in \{3, 5\}$) vs. Archimedean Tower Explosion for ${}^h(22/7)$

Because $22/7 - 1 = 15/7 = (3 \cdot 5)/7$, the 3-adic and 5-adic tower sequences $u_h^{(p)} = {}^h_p(22/7)$ defined by $u_0^{(p)} = 1$ and $u_{h+1}^{(p)} = \exp_p(u_h^{(p)} \ln_p(22/7))$ converge monotonically in $\mathbb{Z}_p$ with $v_p(u_h^{(p)} - u_{h-1}^{(p)}) = h$, whereas the archimedean sequence ${}^h_{\mathbb{R}}(22/7)$ explodes past $10^{7.57564639 \times 10^{17}}$ digits at height $4$:

| Height $h$ | Archimedean Value ${}^h_{\mathbb{R}}(22/7)$ | $\log_{10}({}^h_{\mathbb{R}}(22/7))$ | Archimedean Binary Bits | Algebraic / Transcendence Status in $\mathbb{R}$ | 3-adic Rung $u_h^{(3)} \pmod{3^6=729}$ | $v_3(u_h^{(3)} - u_{h-1}^{(3)})$ | 5-adic Rung $u_h^{(5)} \pmod{5^6=15625}$ | $v_5(u_h^{(5)} - u_{h-1}^{(5)})$ |
|---|---|---|---|---|---|---|---|---|
| **$h = 0$** | $1$ | $0$ | $1$ | $1 \in \mathbb{Z}$ | $1$ | — | $1$ | — |
| **$h = 1$** | $22/7 \approx 3.142857142857143$ | $0.497324640808$ | $2$ | Rational $\in \mathbb{Q} \setminus \mathbb{Z}$ | $628$ | $1$ | $13396$ | $1$ |
| **$h = 2$** | $36.56118805511953$ | $1.56302029968$ | $6$ | Irrational algebraic of exact degree $7$ over $\mathbb{Q}$ | $70$ | $2$ | $10296$ | $2$ |
| **$h = 3$** | $1.523279919323186 \times 10^{18}$ | $18.182779717$ | $61$ | **Transcendental** (Gelfond–Schneider theorem) | $691$ | $3$ | $6421$ | $3$ |
| **$h = 4$** | $10^{7.575646387273655 \times 10^{17}}$ | $7.575646387273655 \times 10^{17}$ | $2{,}516{,}575{,}257{,}081{,}630{,}248$ | Open (`R4.4b`: ${}^4(22/7) \notin \mathbb{Z}$); blocked in unordered fields by $K_r$ (`R4.1b`) | $529$ | $4$ | $13296$ | $4$ |

---

## 3. Mahler Functional Equations & Differential/Difference Transcendence Analysis

### 3.1 Inapplicability of Mahler's Method ($f(z^d)$) to $T_x(z) = \sum_{h\ge 0} ({}^h x) z^h$
Mahler's transcendence method (Mahler 1929; Nishioka 1996; Adamczewski–Faverjon 2017) deduces transcendence and algebraic independence of values $f(\alpha)$ at algebraic points $\alpha \in \overline{\mathbb{Q}}$ ($0 < |\alpha| < R$) for analytic power series $f(z) = \sum_{h=0}^\infty a_h z^h \in K[[z]]$ satisfying a $d$-Mahler functional equation ($d \ge 2$):
$$\sum_{j=0}^m P_j(z) f(z^{d^j}) = 0, \qquad P_j(z) \in K[z], \; P_0 P_m \neq 0.$$
When applied to the power-tower generating series $T_x(z) = \sum_{h=0}^\infty ({}^h x) z^h$ (for $x = \pi$ or $x = 22/7$), Mahler's method is blocked by three independent structural obstructions:
1. **Zero Archimedean Convergence Radius ($R_{\text{arch}} = 0$):** Because $\frac{\ln({}^{h+1} x)}{{}^h x} = \ln x \approx 1.14472989$ (for $x = \pi$) and $\approx 1.14513230$ (for $x = 22/7$), $({}^h x)^{1/h} \to \infty$ super-exponentially, so $T_x(z)$ converges nowhere outside $z = 0$.
2. **Violation of $d$-Mahler Coefficient Growth:** Any formal series $f(z) = \sum a_h z^h$ satisfying a linear Mahler equation has coefficient bit-length growing at most polynomially in $h$ ($\log|a_h| = O(h)$), whereas $\log({}^h x) = {}^{h-1} x \ln x$ grows as an iterated exponential tower.
3. **Exponential-Composition vs. Monomial Endomorphism:** Tetration obeys the nonlinear value recursion ${}^{h+1} x = \exp(({}^h x) \ln x)$, which acts on the coefficient values rather than the indeterminate $z \mapsto z^d$. Passing to the entire reciprocal series $T_x^{(-1)}(z) = \sum_{h=0}^\infty ({}^h x)^{-1} z^h$ ($R_{\text{arch}} = \infty$) restores analyticity on $\mathbb{C}$ but still violates Mahler $d$-regularity and D-finiteness (with $2\times 2$ Hankel determinant $\det[[t_1, t_2],[t_2, t_3]] \approx 4.22923805 \times 10^{18} \neq 0$ for $\pi$ and $\approx 4.34783295 \times 10^{18} \neq 0$ for $22/7$).

---

## 4. Redteam 23-Decoy Falsification Ledger (`< 0.25s`)

All five candidate invariant classes in [`prm_search/mahler_functional_probe.py`](../prm_search/mahler_functional_probe.py) were scored against the 23 decoys in `redteam_filter.get_decoy_suite()` (including all 12 real fourth super-roots $t_N \in (1, 3) \cup (3, 4)$):

| Invariant ID | Category | Defining $\pi$-Identity? | Order Pin $3 < x < 4$? | Escapes Field $K$? | Decoys Broken (`/23`) | 4th Super-Roots Broken (`/12`) | PRM Reward | Status & Mathematical Verdict |
|---|---|---|---|---|---|---|---|---|
| `mahler_unpinned_trunc_degree_d2` | `mahler_functional` | No | No | No | `0 / 23` | `0 / 12` | $-\infty$ | **PROVABLY KILLED:** Any algebraic/Mahler relation on $(1, x, x^x, x^{x^x}, N)$ without a $\pi$-identity holds on all 12 real fourth super-roots $t_N$ and in `T4.1`'s field $K$. |
| `padic_rational_convergent_valuation_22_7` | `padic_valuation` | No | Yes | Yes | `21 / 23` | `10 / 12` | $-\infty$ | **PROVABLY KILLED:** Survives `ultra_near_pi_fourth_super_root_{below,above}` ($|t_N - \pi| \approx 1.15 \times 10^{-156} < 10^{-100}$), which share identical convergents ($22/7, 355/113, \dots$) and $p$-adic valuations with $\pi$ while ${}^4 t_N \in \mathbb{Z}$. |
| `ostrowski_holder_dfinite_wronskian_defect` | `differential_difference` | No | No | No | `0 / 23` | `0 / 12` | $-\infty$ | **PROVABLY KILLED:** Every real base $x > e^{1/e}$ (including all 12 real fourth super-roots $t_N$) has non-D-finite, zero-radius generating series $T_x(z)$. |
| `periodic_euler_mahler_unpinned` | `periodic_euler_mahler` | Yes ($\exp(ix)+1=0$) | No | No | `20 / 23` | `12 / 12` | $-\infty$ | **PROVABLY KILLED:** Vanishes on `odd_multiple_pi_{3pi,5pi,7pi}` and holds inside the unordered barrier field $K$ (`T4.1`) where $\exp_K(i\pi_K)+1=0$ and ${}^4\pi_K = N$. |
| `order_pinned_euler_holonomy_envelope` | `order_pinned_euler_holonomy` | Yes ($\exp(ix)+1=0$) | Yes ($3 < x < 4$) | Yes | **`23 / 23`** | **`12 / 12`** | `+0.45` | **SURVIVES ALL 23 DECOYS:** Breaks all 12 real fourth super-roots ($|\exp(it_N)+1| \ge 1.15 \times 10^{-156} > 0$), all 3 odd multiples ($3 < x < 4$), and excludes unordered field $K$ via `<`; blocked from a full proof of ${}^4\pi \notin \mathbb{Z}$ by $R_{\text{arch}}(T_\pi)=0$ and Mourgues–Ressayre integer-part freedom (`R4.1c`). |

---

## 5. Dated Primary References (Verified 2026-11-28)
- Mahler, K. (1929), *Arithmetische Eigenschaften der Lösungen einer Klasse von Funktionalgleichungen*, *Math. Ann.* 101, 342–366.
- Nishioka, K. (1996), *Mahler Functions and Transcendence*, Lecture Notes in Mathematics 1631, Springer.
- Adamczewski, B. & Faverjon, C. (2017), *Méthode de Mahler: relations linéaires, indépendance algébrique et applications*, *Proc. Lond. Math. Soc.* (3) 115, 55–90.
- Calegari, F., Dimitrov, V. & Tang, Y. (2025), *The Arithmetic Holonomy Bound and Applications* (`arXiv:2408.15403`, `arXiv:2510.04156` §3.3).
- Kirby, J. (2013), *Finitely presented exponential fields*, *Algebra & Number Theory* 7(4), 943–980 (`arXiv:0912.4019`).
- Mourgues, M.-H. & Ressayre, J.-P. (1993), *Every real closed exponential field has an integer part*, *J. Symbolic Logic* 58(2), 641–647.
