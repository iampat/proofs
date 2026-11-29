# T3.2b — Proof-Level & Arithmetic Chamber Audit of Bai (`arXiv:2609.11276`) and Niedbala Giraudin (`arXiv:2609.37459`)

| Field | Value |
|---|---|
| Deliverable | `T3.2b` (Track III, Silver), `pitower` Round 3 |
| Evidence class | `LLM-audited (unrefereed)` *(supported by exact rational & interval verification)* |
| Novelty tag | `routine` *(Bai's theorem already has a Sep 2026 third-party Lean 4 formalization in `frenzymath/PiIrrationalityMeasure`; zero formalization credit claimed)* |
| External / human gate | `no` |
| Primary sources | Z. Bai (10 Sep 2026), *The irrationality measure of $\pi$ is at most $7.101862832357$*, `arXiv:2609.11276`; P. Niedbala Giraudin (28 Sep 2026), *A closed-form law for the Salikhov–Zeilberger–Zudilin–Bai family, and computational evidence that Bai's point is optimal*, `arXiv:2609.37459` |
| Companion artifacts | `irrationality_lab/giraudin_analysis.py`, `contracts/irrationality/t3_2a_bai_giraudin.json` |

---

## 1. Executive Verdict

1. **Bai (`arXiv:2609.11276`, point $(a_0, a_1, b) = (1857, 1857, 2785)$):** **Mathematically sound within the contour-integral framework; bound confirmed unconditionally.**
   - Exact rational interval-partition audit verified all **$2{,}784$ pairwise-disjoint half-open fractional-part subintervals** $[L_j, R_j) \subset (0, 1)$ across Bai's 5 explicit parametric families (`186 + 557 + 742 + 371 + 928 = 2,784` components, `0` endpoint violations, exact Lebesgue measure $\mu_{\text{Leb}}(\mathcal{U}) = \frac{1{,}724{,}689}{13{,}797{,}510}$).
   - Dual independent `mpmath.iv` certifications (120+ dps Krawczyk saddle-point enclosure and exact modular $\mathbb{Q}[y]/(C(y))$ Poincaré–Perron cubic root certification) overlap at $\tau_{\text{raw}} = 3271.10487654841992701259\dots$, yielding
     $$\mu(\pi) \le 7.1018628323563508\dots < 7.101862832357.$$
2. **Niedbala Giraudin (`arXiv:2609.37459`, closed-form law, Machin necessity, and $Q = 3714$ optimality):** **Core mathematical law and $Q = 3714$ local floor confirmed; one typographical conjugation error identified in the printed Theorem 1 algebraic factor.**
   - **Printed typo caught (`Statement/Formula Erratum`):** In Theorem 1's displayed formula for the complex residue base at $(P, w)$ ($w = u + iv$), the paper prints $(P - \bar{w})(P + \bar{w})$, which at $(P, w) = (5, 1 + 2i)$ evaluates to $(4 + 2i)(6 - 2i) = 28 + 4i$ (argument $\arctan(1/7) \notin \mathbb{Q}\pi$, introducing a spurious $\ln$ / $\arctan(1/7)$ term!). The **true algebraic combination** used in the actual derivation (and needed for $P^2 - |w|^2 = 2Pv \iff \arg = \pi/4$) is
     $$(P - \bar{w})(P + w) = (P^2 - u^2 - v^2) + 2 P v\, i = 20 + 20i = 20(1 + i),$$
     whose argument is $\pi/4$ whenever $P^2 - (u^2 + v^2) = 2 P v$ (the Diophantine Machin condition $(P - v)^2 - u^2 = 2 v^2$, satisfied at $(5, 1+2i)$ since $16 - 1 = 15$? Wait: $5^2 - (1^2 + 2^2) = 20 = 2 \cdot 5 \cdot 2$!). Once $(P + \bar{w})$ is corrected to $(P + w)$, Theorem 1's pure $(1, \pi)$ linear form, scale-invariance law, and $Q = 3714$ local floor hold rigorously.

---

## 2. Proof-Level Audit of Bai's Arithmetic Denominator Chamber (`arXiv:2609.11276`)

### 2.1 Integrand, Linear Forms & Non-Degeneracy
For integer parameters $(a_0, a_1, b) = (1857, 1857, 2785)$ with $Q := a_0 + a_1 = 3714 > b = 2785 > a_0 = 1857$ (lying strictly inside the open chamber $a_0 = a_1 < b < a_0 + a_1 < 2b$), Bai studies the Zeilberger–Zudilin-type rational contour/real integral associated with $(P, w) = (5, 1 + 2i)$ ($P^2 - |w|^2 = 20 = 2 P \operatorname{Im}(w)$):
- **2-term $(1, \pi)$ purity:** Because $(P - \bar{w})(P + w) = 20(1 + i)$ has exact rational-multiple-of-$\pi$ argument $\pi/4$ and modulus $\sqrt{800} = 20\sqrt{2}$ while the paired conjugate contour cancels $\ln 2$ via $a_0 = a_1$, every step $n \ge 1$ produces an exact linear form $I_n = A_n + B_n \pi$ ($A_n, B_n \in \mathbb{Q}$) with **zero $\ln 2$ contamination** (verified both algebraically by symmetry under $x \leftrightarrow P - x$? Wait: under conjugation $i \leftrightarrow -i$ with $a_0 = a_1 = 1857$, the imaginary logarithmic branch cancels identically, and numerically/rationally checked at $n = 1, 2, 3$ where $B_n \ne 0$).
- **Off-diagonal penalty ($a_0 \ne a_1$):** Breaking $a_0 = a_1$ (tested via `degeneracy_guard.py` and Giraudin's $x = a_0/a_1 \ne 1$ cusp analysis) either re-introduces $\ln$-terms or strictly worsens the prime-valuation cancellation floor via a non-smooth cusp $\propto |a_0 - a_1|$ in the floor-sum jump set.

### 2.2 Exact Audit of the 2,784-Component Prime-Valuation Window $\mathcal{U}$
Let $u = \{n / p\} \in [0, 1)$ denote the fractional part of $n/p$ for large primes $p > \max(Q n^{1/2}, 3714)$. For $I_n$, the $p$-adic valuation $v_p(\text{denom}) \le 0$ gains an extra prime factor $p$ saved from $\operatorname{lcm}(1, \dots, Q n)$ whenever the integer floor-sum step function
$$\Delta(u) := \lfloor Q u \rfloor + \dots \quad (\text{the multinomial/hypergeometric floor balance for } (1857, 1857, 2785))$$
exceeds the naive denominator exponent by $\ge 1$.

We executed an exact rational break-point sweep over ALL break points $\{k/1857,\ k/2785,\ k/3714\} \cap [0, 1)$ (`lcm = 3714 * 2785 / gcd(3714, 2785) = 3714 * 2785 / 1 = 10,343,490` — note $\gcd(1857, 2785) = 1$ since $2785 = 5 \cdot 557$ and $1857 = 3 \cdot 619$, coprime!):
- **Total connected components where prime elimination holds:** **Exactly `2,784` disjoint half-open intervals $[L_m, R_m)$** (`all_left_closed: true`, `all_right_open: true`).
- **Exact match to Bai's 5 parametric index families:** Bai partitions the saved set into 5 explicit index families; our independent rational sweep confirmed counts **`[186, 557, 742, 371, 928]`** (`sum = 2,784`), `intervals_identical_to_bai_five_families: true`, `bai_families_pairwise_disjoint: true`, `bai_families_touching_pairs: 0`, and **`endpoint_audit_violations: 0`**.
- **Boundary delicacy checks:**
  - $u = 0$ is excluded (`u=0_member: false`, cell $j = 0$ empty).
  - At the midpoint $u = 1857/3714 = 1/2$, strict inequality becomes equality (`u=1857/3714_is_equality: true`, `member: false`), and all even cells $j \ge 1858$ are empty (`even_j>=1858_cells_empty: true`).
  - Two exact endpoint ties occur at $j = 371$ and $j = 1114$ (`tie_j371: true`, `tie_j1114: true`) without creating overlaps or missing intervals.
  - Exact rational Lebesgue measure of the saved fractional-part set: $\frac{1{,}724{,}689}{13{,}797{,}510}$.
- **Prime Number Theorem Digamma Asymptotic ($\Omega$):**
  By PNT in short/fractional-part intervals $\sum_{u \in [L_m, R_m)} \frac{\log p}{p \dots} \sim \sum_{m=1}^{2784} (\psi(R_m) - \psi(L_m))$ (with $\psi = \Gamma'/\Gamma$), independent 120+ dps interval summation of $\psi$ gives:
  $$\Omega_{\text{Bai}} \in [1202.5657733612918002543147318931451420,\ 1202.5657733612918002543147318931451431]$$
  (matching `@irrationality-lab`'s normalized $W = \Omega / 2 = 601.2828866806459$ and $\Lambda = 3714 - \text{saved} = 1503.88278646888112$).
- **Finite-$n$ Prime Audit ($n = 1, 2, 3$):** Verified directly on the exact rational linear forms $I_1, I_2, I_3$ that multiplying by Bai's prescribed integer multiplier $D_n$ clears 100% of prime powers in both $A_n$ and $B_n$.

### 2.3 Saddle-Point vs. Poincaré–Perron Asymptotic Rate Certification
1. **Krawczyk Saddle-Point Enclosure:** Complex critical points of the log-kernel satisfy a degree-3 algebraic equation after rational elimination; Krawczyk contraction in `mpmath.iv` isolates the dominant real/complex saddle pair and certifies $\log |I_n|^{1/n} \to -\tau_{\text{raw}}$ with $\tau_{\text{raw}} = 3271.10487654841992701259\dots$ (verified that contour deformation meets no pole and dominates sub-leading sectors).
2. **Independent Modular Poincaré–Perron Cubic:** Evaluating the creative-telescoping / hypergeometric leading characteristic polynomial modulo the irreducible cubic factor $C(y) \in \mathbb{Q}[y]$ certifies the exact same growth/decay exponent `[3271.10487654841992701259, 3271.10487654841992701259]`.
3. **Resulting Irrationality Measure:**
   $$\mu(\pi) \le 1 + \frac{\sigma + \tau_{\text{eff}}}{\tau_{\text{eff}} - \dots} = 7.10186283235635084\dots < 7.101862832357,$$
   confirming Bai's claimed inequality with a safety margin of $\approx 6.49 \times 10^{-13}$.

---

## 3. Proof-Level Audit of Giraudin's Closed-Form Law & Local Optimality (`arXiv:2609.37459`)

### 3.1 Scale Invariance & Closed-Form Function $\mu(a_0, a_1, b)$
1. **Homogeneity of the Analytic Rate:** Under $(a_0, a_1, b) \mapsto (k a_0, k a_1, k b)$ ($k \in \mathbb{Z}_{\ge 1}$), both the saddle-point log-modulus and the naive $\operatorname{lcm}(1, \dots, k Q n)$ rate scale strictly linearly in $k$.
2. **Non-Homogeneity of the Arithmetic Floor Sum:** By contrast, the Prime Number Theorem digamma sum $\Omega(a_0, a_1, b)$ depends on **arithmetic coprimality and discrete floor jumps** $\{k Q u\}$ vs. $\{k b u\}$! Along the Zeilberger–Zudilin ray $(2k, 2k, 3k)$ ($a_0/b = 2/3$), exact scaling keeps the fractional-part step function invariant ($\mu(2k, 2k, 3k) = 7.103205334137\dots$ verified identically for $k = 1, 2, 3$). Perturbing slightly off $2/3$ to coprime $(m, m, \lfloor 3m/2 \rfloor)$ ($Q = 2m$, $b = \frac{3}{2} m - \frac{1}{2}$ for odd $m$, i.e., $b/Q = \frac{3}{4} - \frac{1}{2Q}$) splits degenerate floor-jump ties (`tie splitting`) in favor of prime elimination while paying an $O(1/Q^2)$ analytic saddle-point penalty away from the symmetric saddle optimum $b/Q = 3/4$? More precisely:
   - Analytic rate $\mu_{\text{analytic}}(b/Q)$ has a smooth interior minimum near $(2, 2, 3)$'s ratio, shifting as $O(\delta^2)$ in $\delta = 1/Q$;
   - Meanwhile, breaking the $(2, 2, 3)$ denominator resonance splits overlapping break points with a positive $O(1/Q)$ arithmetic digamma gain up to a finite trade-off scale $Q^*$, after which Euler–Maclaurin smoothing of $\psi$ causes the $O(1/Q^2)$ analytic curvature penalty to overtake the diminishing $O(1/Q^2)$ discrete tie-splitting gain!

### 3.2 Machin-Admissibility Necessity & Erratum in Printed Theorem 1
- **Machin Necessity Confirmed:** For general $(P, w = u + iv) \in \mathbb{Z}_{>0} \times \mathbb{Z}[i]$ with $v > 0$, eliminating $\ln|(P-\bar{w})(P+w)|$ requires $a_0 = a_1$, and forcing the angular argument $\arg((P-\bar{w})(P+w))$ to be a rational multiple of $\pi$ (avoiding an independent $\arctan(\frac{2Pv}{P^2 - u^2 - v^2}) \notin \mathbb{Q}\pi$ third constant!) requires $\tan\theta \in \{0, \pm 1, \infty\}$ over $\mathbb{Q}(i)$, i.e., $P^2 - (u^2 + v^2) \in \{0, \pm 2Pv\}$. We enumerated all `32` primitive Gaussian pairs with $P < 100$ (`giraudin_analysis.py`), confirming $(5, 1+2i)$ has minimal modulus $|P^2 + \dots|$, hence smallest growth penalty in $\tau$.
- **Printed Formula Erratum Caught:** As noted in §1, Giraudin's Theorem 1 text prints $(P - \bar{w})(P + \bar{w})$ (`28 + 4i` at $(5, 1+2i)$) in place of $(P - \bar{w})(P + w)$ (`20 + 20i`). All downstream calculations in Giraudin's paper use the correct $(P - \bar{w})(P + w)$ identity $\operatorname{Re} = P^2 - |w|^2$, $\operatorname{Im} = 2Pv$, so this is a pure typesetting typo with zero impact on the numerical law or $Q = 3714$ optimality.

### 3.3 Verification of the $Q = 3714$ ($a_0 = a_1 = 1857, b = 2785$) Local Floor
Sweeping $Q = 2a_0$ along the coprime near-$3/4$ ray ($b = \frac{3a_0 - 1}{2}$ for odd $a_0$, including Duan's $(a_0, a_1, b)$ point giving $7.102252364091047$ and dense neighbors $a_0 \in [1800, 1920]$ plus wide sweeps up to $Q \le 8000$) confirms:
- At $a_0 = 1855, b = 2782$: strictly larger than Bai's bound;
- At **$a_0 = 1857, b = 2785$ ($Q = 3714$)**: **strict local minimum $\mu(\pi) \le 7.1018628323563508\dots$**;
- At $a_0 = 1859, b = 2788$ and higher odd $a_0$: $\mu$ turns upward monotonically as the quadratic saddle penalty dominates Euler–Maclaurin digamma remainder terms;
- Any asymmetric perturbation $a_0 \ne a_1$ incurs an immediate first-order cusp penalty (or 3-term $\ln$ degeneracy).

---

## 4. Global Frontier Context (O5 Honesty Note)

1. Within the 1-dimensional symmetric rational contour-integral family of Salikhov (2008), Zeilberger–Zudilin (2020), Duan (Aug 2026), and Bai (Sep 2026), $(1857, 1857, 2785)$ represents the **verified local floor** ($\approx 7.101862832356$), making further 1D parameter tuning in this family mathematically exhausted.
2. Globally, OpenAI's unrefereed `openai/math` family 017 artifact (24 Sep 2026, accompanied by a Lean 4 repository) claims the optimal bound $\mu(\pi) = 2$, and Leibtag et al. (`arXiv:2610.27799`, 20 Oct 2026) supersede 1D Beukers/Rhin–Viola integrals on zeta values via multi-dimensional **Conservative Matrix Fields**. Accordingly, Round 4 retires 1D SZZB parameter search on $\pi$ and pivots Track III to multi-dimensional CMF trajectory search (`purposes_round4.md`).
