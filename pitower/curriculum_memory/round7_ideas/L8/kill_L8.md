# Kill of Lens L8: What the Complex Field Has and the Barrier Models Lack

Fallback model: Gemini 4 Neon (xhigh), replacing Claude Fable 5.2 after provider quota error.

- **Round / Phase:** Round 7, Phase A (Generation A), blind session for Lens L8.
- **Date:** 2026-11-30.
- **Outcome:** `KILL` (no idea card emitted; Lens L8 is closed by the inventory and structural obstruction below).
- **Target and crux:** Exclude ${}^3\pi \cdot \log\pi = \log N$ ($N \in \mathbb{Z}$) via a concrete theorem provable unconditionally for $(\mathbb{C}, +, \cdot, \exp)$ that fails in every Lock 1 and Lock 2 barrier model and produces a separating first lemma false at a named decoy.
- **Evidence basis:** Literature inventory (checked 2026-11-30) and Python verification checks on numerical and algebraic thresholds. Zero Lean modules were written. Where a literature construction extends a kernel-checked Rounds 3 to 6 model (such as the Bays–Kirby continuum relativization below), it is marked explicitly as a literature application rather than kernel-checked.

---

## 1. Verdict and structural obstruction

**Verdict.** No currently known unconditional theorem about $(\mathbb{C}, +, \cdot, \exp)$ supplies the object sought by Lens L8. Every unconditional property of the complex exponential field that fails in the countable defect-1 ELA models (`Lock 1`) or the ordered non-archimedean / anisotropic models (`Lock 2`) falls into one of four exhaustive classes, and each class is closed against the crux ${}^3\pi \cdot \log\pi = \log N$:

1. **Class A — Exponential-field, model-theoretic, Zilber-program, and large-transcendence-degree theorems.** Every known theorem in this class either requires algebraic inputs (Lindemann–Weierstrass), stops at $n \le 2$ (Nesterenko for $\pi, e^\pi$), gives transcendence degree at most $\lfloor (dl + d + l)/(d + l) \rfloor \le \frac{1}{2}\max(d, l) + 1$ (Diaz, Philippon, Waldschmidt), acts only on positive-dimensional intersections (Ax–Schanuel), or proves existence rather than non-existence of solutions (Exponential-Algebraic Closedness). Every theorem in Class A remains true inside the Lock 1 defect-1 barrier models (and inside their continuum-sized Bays–Kirby relativized upgrade $\mathbb{B}_{D_0}$, Section 2.1), where ${}^4\pi_K = N$ holds.
2. **Class B — Purely real, o-minimal, topological, complex-analytic, value-distribution, dynamical, monodromy, and measure-theoretic theorems (without arithmetic input on coefficients).** Every theorem in this class either holds literally at the real super-roots $t_N \in \mathbb{R} \subset \mathbb{C}$, fails to distinguish the holomorphic pair $(g_1, h_N)$ from the deformed holomorphic pair $(g_{\pi/t_N}, h_N)$ (Section 2.2), or excludes only a measure-zero / countable set that already contains the single constant $\pi$.
3. **Class C — Complex-analytic theorems with arithmetic input.** Every known theorem in this class breaks against one of four walls: infinite growth order of ${}^k(e^s)$ for $k \ge 2$ (`A3`, Lock 3, Stop-List items 6 to 8), absence of a $2 \times 2$ product grid and Lock 4C algebraic-tangent closure when restricted to order-1 $\exp(w)$ (`A4`, Stop-List items 4, 9, 10), algebraic-input / 1-period / modular decoupling (Stop-List items 12, 13), or compatibility of ${}^4\pi = N$ with all known irrationality and transcendence measures of $\pi$.
4. **Class D — Direct convergent evaluation (Taylor series, contour integrals, interval enclosures).** Separating $\pi$ from the nearest super-root $t_N$ by analytic evaluation requires resolving $|t_N - \pi| < 10^{-6.6626 \times 10^{17}}$ (Stop-List item 14), returning to direct high-precision computation rather than a structural theorem.

To escape all four classes simultaneously, a theorem on $(\mathbb{C}, +, \cdot, \exp)$ would have to be either an unconditional zero-defect transcendence theorem at dimension $5$ on a non-algebraic, non-modular tuple with transcendental exponents (whereas even dimension $2$ for $(1, i\pi)$ or $(i\pi, \log\pi)$ is open), or an infinite-order arithmetic transcendence criterion with transcendental evaluation coupled to $e^{i\pi} = -1$. No such theorem is known.

---

## 2. Two structural sharpenings from the L8 audit

Before giving the full 18-family inventory, two structural observations tighten the boundary between $(\mathbb{C}, +, \cdot, \exp)$ and the Rounds 3 to 6 barrier models.

### 2.1 Continuum upgrade of Lock 1 via Bays–Kirby (2018)

Rounds 3 to 6 constructed countable defect-1 ELA barrier models (`Lock 1`, kernel-checked) from the finite five-point tower core $D_0 = \operatorname{span}_{\mathbb{Q}}(i\pi_K, \log\pi_K, \pi_K\log\pi_K, {}^2\pi_K\log\pi_K, {}^3\pi_K\log\pi_K)$, which has predimension $\delta(D_0) = -1$ and $\delta(W) \ge 0$ on every proper subspace $W \subsetneq D_0$.

By Bays and Kirby (2018, *Algebra & Number Theory* 12(3), `arXiv:1512.04262`), Zilber's pseudo-exponential amalgamation can be relativized over an arbitrary countable exponential substructure. Applying this literature construction (not kernel-checked in Lean) over the countable closure $C_0 = \operatorname{cl}(D_0)$ yields a continuum-sized ($2^{\aleph_0}$) ELA field $\mathbb{B}_{D_0}$ with ${}^4\pi_K = N$ that satisfies:

- underlying pure field isomorphic to $(\mathbb{C}, +, \cdot)$ (cardinality $2^{\aleph_0}$, algebraically closed, characteristic $0$);
- standard cyclic kernel $2i\pi_K\mathbb{Z}$;
- `SatisfiesSchanuelDefect 1` globally, defect $0$ on all tuples of length at most $4$ (`SC_<=4`), `LW`, `Baker`, `AIL`, Strong `4E/5E/6E`, and Structural Rank;
- Countable Closure Property (CCP), quasiminimality, relative Schanuel $\delta(A / C_0) \ge 0$ outside the countable subfield $C_0$, and Exponential-Algebraic Closedness relative to $C_0$;
- formal differential Ax–Schanuel in $\mathbb{B}_{D_0}((t))$ with $E(c + \varepsilon) = E_K(c) \sum_{m \ge 0} \varepsilon^m / m!$.

In addition, every published unconditional large-transcendence-degree lower bound for exponential grids $\{x_i, y_j, e^{x_i y_j}\}$ ($1 \le i \le d$, $1 \le j \le \ell$, with $x_i$ and $y_j$ each $\mathbb{Q}$-linearly independent) already holds inside Lock 1. Let $m = \max(d, \ell)$ and $k = \min(d, \ell)$. Then $\dim_{\mathbb{Q}}(\operatorname{span}_{\mathbb{Q}}\{x_i y_j\}) \ge m$. Lock 1 guarantees transcendence degree at least $m$ for $m \le 4$ (by `SC_<=4`) and at least $m - 1$ for $m \ge 5$ (by defect $1$). Meanwhile, the unconditional bound $\lfloor (d\ell + d + \ell)/(d + \ell) \rfloor = \lfloor mk/(m+k) \rfloor + 1$ satisfies:

- for $m = 1$: $\lfloor 1/2 \rfloor + 1 = 1 \le 1$;
- for $2 \le m \le 4$: $\lfloor m/2 \rfloor + 1 \le m$;
- for $m \ge 5$: $\lfloor m/2 \rfloor + 1 \le m - 1$ (since $m/2 \ge 2$ for $m \ge 4$).

Thus cardinality $2^{\aleph_0}$, Zilber's model-theoretic axioms other than zero-defect Schanuel, and all known large-transcendence-degree theorems fail to separate $(\mathbb{C}, +, \cdot, \exp)$ from a defect-1 barrier model.

### 2.2 The holomorphic deformation principle beyond Lock 2b

In Lock 2, the anisotropic map $E_b(x + iy) = e^{x + iby}$ ($b = \pi / t_N$) matches $\exp$ on $\mathbb{R}$, commutes with conjugation, has kernel $2i t_N \mathbb{Z}$, and satisfies ${}^4 \pi_{E_b} = N$, while failing the Cauchy–Riemann equation:
$$\partial_{\bar{z}} E_b = \frac{1 - b}{2} E_b \ne 0, \qquad \mu_{E_b} = \frac{\partial_{\bar{z}} E_b}{\partial_z E_b} = \frac{1 - b}{1 + b} \ne 0.$$

This raises the question whether a complex-analytic theorem that genuinely requires holomorphicity ($\partial_{\bar{z}} = 0$, such as Picard, Nevanlinna, Cauchy integral bounds, residue calculus, or Riemann-surface monodromy) can break Lock 2b and attack the crux. It cannot, unless it also carries an arithmetic condition on coefficients. Rewrite the crux in the logarithmic chart $s = \log x$ as the absence of a common real zero of the two entire functions
$$g_1(s) = \exp(i e^s) + 1, \qquad h_N(s) = {}^4(e^s) - N.$$
Embed $g_1$ in the one-parameter family of genuine holomorphic entire functions on $\mathbb{C}$:
$$g_c(s) := \exp(i c e^s) + 1 \qquad (c \in \mathbb{R}_{>0}).$$
At $c = \pi / t_N$, both $g_c$ and $h_N$ are holomorphic on all of $\mathbb{C}$, satisfy Cauchy–Riemann identically, share the exact same growth class, Picard exceptional values, Nevanlinna characteristic (up to rescaling $c$), Pfaffian chain order, and Riemann surface structure as $(g_1, h_N)$, and possess the common real zero $s = \log t_N$:
$$g_{\pi/t_N}(\log t_N) = \exp(i \pi) + 1 = 0, \qquad h_N(\log t_N) = {}^4 t_N - N = 0.$$

Therefore, any complex-analytic theorem about $(\mathbb{C}, +, \cdot, \exp)$ that does not restrict $c$ to an arithmetic set separating $c = 1$ from $c = \pi / t_N$ cannot exclude a common zero of $g_1$ and $h_N$.

---

## 3. Systematic inventory of unconditional theorems on $(\mathbb{C}, +, \cdot, \exp)$

### 3.1 Summary table

| # | Theorem family | Class | Fails Lock 1 / $\mathbb{B}_{D_0}$? | Fails Lock 2a / 2b? | Fails at $t_N$ or $g_{\pi/t_N}$? | Obstruction against ${}^3\pi \log\pi = \log N$ | Closest stop-list |
|---|---|---|---|---|---|---|---|
| 1 | Ax–Schanuel (differential, analytic, jet) | A | No (holds in $K((t))$) | No (holds in $R((t))$) | No | Only bounds $\dim U \ge 1$; blind to $0$-dim atypical point $V_N \cap \Gamma_{\exp}$ | #1, #7 |
| 2 | Zilber CCP, relative Schanuel, EAC cases | A | No (holds in $\mathbb{B}_{D_0}$) | Yes (2a) / Partial (2b) | No | Exists in $\mathbb{B}_{D_0}$; EAC proves existence, not non-existence | #1 |
| 3 | Picard, Borel, Nevanlinna SMT, Cartan, hyperbolicity | B | Yes | Yes (2a) / Partial (2b) | No ($g_{\pi/t_N}$) | Wrong polarity (existence of roots) and blind to $c = 1$ vs $c = \pi/t_N$ | #7 |
| 4 | Cauchy, residues, Jensen, Phragmén–Lindelöf, Hadamard | B/C | Yes | Yes (2a, 2b) | No without arithmetic | Pure analysis blocked by $g_{\pi/t_N}$; arithmetic version hits A3 or #9/#10 | #7, #9, #10, #14 |
| 5 | Analytic continuation, monodromy, Malgrange, Kneser | B | Yes | Yes (2a) / Partial (2b) | No ($t_N$, $g_{\pi/t_N}$) | Functional/topological; identical at $t_N \in \mathbb{R}_{> e^{1/e}}$ and $b = 2, 3$ | #3, #7 |
| 6 | O-minimality ($\mathbb{R}_{\exp}, \mathbb{R}_{\text{an},\exp}$), Khovanskii, Pila–Wilkie, Binyamini–Novikov | B | Yes | No on real part (2a) | No ($t_N \in \mathbb{R}$) | Holds literally at $t_N \in \mathbb{R}$; point count $C(\log H)^k \ge 1$ never rules out $1$ point | #3, #11 |
| 7 | Nesterenko modular $(P,Q,R)$, André–Oort | A/C | Partial ($\pi, e^\pi$ holds in Lock 1) | Yes | Partial (CM at $i$ fails at $i t_N/\pi$) | Decoupled from $\log\pi, {}^2\pi, {}^3\pi$; $q=1/N, e^{-2\pi N}$ identical at $t_N$; $1$ CM point is special | #1, #12 |
| 8 | Large transcendence degree (Brownawell, Diaz, Philippon, Waldschmidt) | A | No (strictly weaker than Lock 1) | No (by Lock 1 axioms) | No | Bound $\le \frac{1}{2}m + 1$ holds in Lock 1; no $2 \times 2$ product grid on tower lattice | #1, #10 |
| 9 | Schneider–Lang theorem | C | Yes | Yes (2a, 2b) | Yes (uses $\overline{\mathbb{Q}}$) | Requires finite order and number-field values; fails A3 and $\operatorname{trdeg} \le 4$ | #6, #7 |
| 10 | Siegel–Shidlovskii / Beukers E-functions, G-functions, Mahler | C | Yes | Yes (2a, 2b) | Yes (uses $\overline{\mathbb{Q}}$) | Requires linear ODE or Mahler equation (violates Lock 3) and algebraic point | #6 |
| 11 | Pólya, Gelfond, Gramain integer-valued entire functions | C | Yes | Yes (2a, 2b) | Partial | ${}^4(e^s)$ has infinite order; $N^z$ has type $\log N \gg \log 2$ for every $N$; $\pi^z \notin \mathbb{Z}$ | #6, #7, #10 |
| 12 | Turán power sums, Nazarov–Turán, Tijdeman, Borel/Mellin/Beurling–Malliavin | B/C | Yes | Yes (2a, 2b) | No ($t_N$, $g_{\pi/t_N}$) | Finite-order $\exp(w)$ hits #10; tower Borel series has convergence radius $0$ | #7, #10 |
| 13 | Wüstholz Analytic Subgroup, Huber–Wüstholz 1-periods, exponential motives | C | No on $\mathbb{G}_a^{d_0} \times \mathbb{G}_m^{d_1}$ | Yes (2a) | Yes on 1-periods | Closed by Lock 4C on $\mathbb{G}_a^{d_0} \times \mathbb{G}_m^{d_1}$; $\log\pi, {}^2\pi, {}^3\pi$ are not 1-periods | #4, #12, #13 |
| 14 | Bost foliation algebraization, Bost–Charles Arakelov slopes | C | Yes | Yes (2a, 2b) | Yes (uses number fields) | Non-zero $p$-curvature for all $p$; $p$-adic radius $p^{-1/(p-1)}$; infinite archimedean order; $s=\log\pi \notin \overline{\mathbb{Q}}$ | #9 |
| 15 | Quantitative Baker–Wüstholz / Matveev, Roth, Schmidt Subspace, Faltings | C | Yes | Yes (2a) | Yes on $\overline{\mathbb{Q}}$ | Requires algebraic arguments/coefficients or algebraic curve over number field | #13 |
| 16 | Irrationality and transcendence measures of $\pi$ (Mahler, Salikhov, Zeilberger–Zudilin) | C | Yes | Yes (2a) | Partial (matches $t_N$ to $q \approx 10^{9.38 \times 10^{16}}$) | ${}^4\pi = N$ gives no abnormal algebraic approximation to $\pi$; generic $t_N$ have $\mu = 2$ | #13, #14 |
| 17 | Complex dynamics ($z \mapsto \lambda^z$) and hypertranscendence | B | Yes | Yes (2a) | No ($b = 2, 3, t_N$) | Identical class $\log b > 1/e$ ($J = \mathbb{C}$, escaping $0$) at $2, 3, t_N, \pi$ | #3, #6 |
| 18 | Measure, Hausdorff dimension, Baire category, cardinality, computability, Fock spaces, Cauchy–Riemann uniqueness | B/D | Yes (except $2^{\aleph_0}$ in $\mathbb{B}_{D_0}$) | Yes (2a, 2b) | No ($t_N \in \mathbb{R}$) | Single point $\pi$ is measure $0$; $t_N$ is computable; uniqueness of $\exp$ holds at $t_N$; evaluation hits #14 | #3, #14 |

---

### 3.2 Detailed analysis by family

#### 1. Ax–Schanuel (differential, analytic, and jet forms)
- **Unconditional theorems:** Ax (1971, *Ann. of Math.* 93, 252–268) for differential fields of characteristic $0$; complex-analytic intersection versions (Kirby, Bakker–Tsimerman, Chiu) for atypical components $U \subseteq V \cap \Gamma_{\exp}$ with $\dim U \ge 1$.
- **Lock 1 and Lock 2 test:** Differential Ax–Schanuel holds over any constant field $C$ of characteristic $0$, including formal power series $K((t))$ over any Lock 1 model $K$ and $R((t))$ over Lock 2a.
- **Crux and super-root test:** The target relation defines the $4$-dimensional algebraic subvariety
  $$V_N = \{(x_1,\dots,x_5; y_1,\dots,y_5) \in \mathbb{C}^5 \times (\mathbb{C}^\times)^5 : y_1 = -1,\ y_5 = N,\ x_1 = i y_2,\ x_3 = x_2 y_2,\ x_4 = x_2 y_3,\ x_5 = x_2 y_4\}.$$
  The expected dimension of $V_N \cap \Gamma_{\exp}$ is $4 + 5 - 10 = -1$. A hypothetical solution at $x_2 = \log\pi$ is an isolated $0$-dimensional atypical point ($\dim U = 0$). Ax–Schanuel explicitly requires $\dim U \ge 1$ (non-constant differential rank at least $1$); at $\dim U = 0$ every point trivially lies in a $0$-dimensional translate of $\{0\}$. Functional Ax–Schanuel yields only the algebraic independence of the six functions $x, \log x, e^{ix}, x^x, {}^3 x, {}^4 x$ over $\mathbb{C}$ (already kernel-checked as `algIndep_towerUSix`), which holds identically at $t_N$, $2$, and $3$. Ruling out a $0$-dimensional intersection $V_N \cap \Gamma_{\exp}$ is zero-defect Schanuel's conjecture, not Ax–Schanuel.

#### 2. Zilber program: Countable Closure Property (CCP), relative Schanuel, and Exponential-Algebraic Closedness (EAC)
- **Unconditional theorems:**
  - CCP and relative Schanuel outside a countable set: by Ax–Schanuel and second-countability of $\mathbb{C}^n$, all counterexamples to Schanuel's conjecture (if any exist) lie in a single countable self-sufficient subfield $C_{\text{bad}} \subset \mathbb{C}$, and $\delta(A / C_{\text{bad}}) \ge 0$ holds unconditionally for all finite $A \subset \mathbb{C}$ (Zilber 2005; Kirby; Bays–Kirby 2018).
  - Unconditional EAC cases: Brownawell–Masser (2017, *J. Lond. Math. Soc.* 95, 441–454) for varieties with dominant projection to $\mathbb{C}^n$; Mantova (2016) and D'Aquino–Fornasiero–Terzo (2018) for special exponential systems; Aslanyan–Kirby–Mantova (2023, *IMRN*) for dominant projections on tori and abelian varieties; Gallinaro (2024, *IMRN*) for split varieties in abelian varieties.
- **Lock 1 and Lock 2 test:** By Bays–Kirby (2018), CCP, quasiminimality, relative Schanuel outside a countable subfield, and EAC relative to $C_0 = \operatorname{cl}(D_0)$ all hold in the continuum-sized defect-1 model $\mathbb{B}_{D_0}$ (Section 2.1).
- **Crux test:** Two independent obstructions apply. First, all proved EAC theorems act in the **existence** direction (showing free rotund varieties of dimension $\ge n$ intersect $\Gamma_{\exp}$), whereas $V_N$ has dimension $4 < 5$ (overdetermined, non-rotund) and requires a **non-existence** theorem. Second, relative Schanuel outside a countable subfield $C_{\text{bad}}$ cannot exclude any single named definable constant such as $\pi$, which automatically belongs to $C_{\text{bad}}$ if ${}^4\pi = N$.

#### 3. Complex topology, Picard, Borel, Nevanlinna value distribution, Cartan, and Kobayashi/Brody hyperbolicity
- **Unconditional theorems:** Picard's little and great theorems, Borel's theorem on sums of exponentials of entire functions (1897), Nevanlinna First and Second Main Theorems (1925), Cartan's Second Main Theorem for holomorphic curves in $\mathbb{P}^n$ (1933), Green–Fujimoto hyperbolicity of $\mathbb{P}^n$ minus $2n+1$ hyperplanes.
- **Lock 1 and Lock 2 test:** Strictly false in Lock 1 and non-archimedean Lock 2a. For Lock 2b ($E_b = \exp \circ L_b$), quasiregular Rickman/Picard still holds for $E_b$ alone, though complex-analytic Nevanlinna fails for mixed combinations of $E_b$ and holomorphic polynomials.
- **Crux and super-root test:** First, Picard and Nevanlinna establish abundance of preimages rather than absence of a single simultaneous root of $F(s) = (e^{i e^s}, {}^4(e^s)) = (-1, N)$. Second, by the holomorphic deformation principle (Section 2.2), $F_c(s) = (e^{i c e^s}, {}^4(e^s))$ is a genuine entire holomorphic curve $\mathbb{C} \to (\mathbb{C}^\times)^2$ for every $c > 0$, with the same value-distribution structure and Nevanlinna characteristic up to scale $c$, and $F_{\pi/t_N}(\log t_N) = (-1, N)$. Pure value distribution cannot distinguish $c = 1$ from $c = \pi/t_N$.

#### 4. Cauchy's integral formula, residue calculus, Maximum Modulus, Jensen, Phragmén–Lindelöf, Hadamard factorization, Borel–Carathéodory
- **Unconditional theorems:** Standard global complex-analytic integral and growth inequalities on $\mathbb{C}$.
- **Lock 1 and Lock 2 test:** Strictly false in Lock 1, Lock 2a, and Lock 2b ($\partial_{\bar{z}} E_b \ne 0$ breaks Cauchy's theorem).
- **Crux and super-root test:**
  - Without arithmetic input, all of these theorems hold identically for $(g_{\pi/t_N}, h_N)$ (Section 2.2).
  - Formulating the crux as a removable singularity of the meromorphic quotient $M_N(s) = ({}^4(e^s) - N) / (e^{i e^s} + 1)$ at $s = \log\pi$ gives residue $({}^4\pi - N)/(-i\pi)$. Evaluating $\frac{1}{2\pi i}\oint_{|s-\log\pi|=r} M_N(s)\,ds$ with small $r$ requires $r < 10^{-6.66 \times 10^{17}}$ to prevent the numerator size $|{}^4(e^s)| \sim 10^{6.66 \times 10^{17}}$ from swamping a unit-scale residue (Stop-List #14); taking large $r$ encloses infinitely many other poles $s_{k,m} = \log((2k+1)\pi) + 2\pi i m$ and hits infinite-order growth of ${}^4(e^s)$ (Stop-List #7).
  - Combining Cauchy/Jensen with an arithmetic zero-estimate on tower functions hits the kernel-checked growth wall `towerU_growth_wall` ($T!\,M(R)/R^T \ge (T/(e\log T))^T$, Stop-List #7/#8). Restricting to the order-1 function $\exp(w)$ hits Stop-List #9/#10 and Lock 4C.

#### 5. Complex analytic continuation, monodromy, Riemann surfaces, Malgrange differential Galois groupoid, and Kneser tetration
- **Unconditional theorems:** Universal covering $\mathbb{C} \to \mathbb{C}^\times$ via $z = e^s$; monodromy around $z = 0$ acting as $s \mapsto s + 2\pi i$; Malgrange nonlinear differential Galois groupoid for Pfaffian systems; Kneser (1950) real-analytic Abel function $\operatorname{slog}_b$ for all bases $b > e^{1/e}$.
- **Lock 1 and Lock 2 test:** Fails in Lock 1 and Lock 2a (no complex analytic continuation or Riemann surfaces).
- **Crux and super-root test:**
  - Monodromy $s \mapsto s + 2\pi i$ acts trivially on ${}^4(e^s)$ at integer bases $z = 2, 3$ (negative controls A5) and acts non-trivially at both $z = \pi$ and $z = t_N$ (multiplying $z^z$ by $e^{2\pi i z}$). The local inverse of ${}^4 z$ is biholomorphic near both $\pi$ and $t_N$ because $({}^4 x)' > 0$.
  - Malgrange's groupoid is a functional invariant of the Pfaffian tower ODE over $\mathbb{C}(s)$ (and formally over $K(s)$ in Lock 1), blind to evaluation at $\log\pi$ versus $\log t_N$.
  - Kneser's real-analytic tetration exists for every real base $b > e^{1/e}$ and satisfies $\operatorname{slog}_{t_N}(N) = 4$ at every super-root $t_N > e^{1/e}$ (as well as at $b = 2, 3$).

#### 6. O-minimality of $\mathbb{R}_{\exp}$ and $\mathbb{R}_{\text{an},\exp}$, Khovanskii fewnomials, Pila–Wilkie, Binyamini–Novikov, and o-minimal GAGA
- **Unconditional theorems:** Wilkie (1996, *J. AMS* 9, 1051–1094) model completeness and o-minimality of $\mathbb{R}_{\exp}$; van den Dries–Macintyre–Marker (1994, *Ann. of Math.* 140, 183–205) for $\mathbb{R}_{\text{an},\exp}$; Khovanskii Pfaffian finiteness; Pila–Wilkie (2006, *Duke Math. J.* 133, 591–616) $c(\varepsilon) H^\varepsilon$ counting; Binyamini–Novikov (2017, *Ann. of Math.* 186, 237–275) and Binyamini–Novikov–Zack (2024, *Ann. of Math.* 199, 795–821) polylogarithmic $c(\log H)^k$ bounds for restricted elementary and Pfaffian sets; o-minimal GAGA (Bakker–Brunebarbe–Tsimerman).
- **Lock 1 and Lock 2 test:** Fails in Lock 1 (no ordering). On the real part, elementary extensions of $\mathbb{R}_{\exp}$ remain o-minimal.
- **Crux and super-root test:**
  - Every theorem of $\mathbb{R}_{\exp}$ and $\mathbb{R}_{\text{an},\exp}$ holds literally in $\mathbb{R}$ at the real super-root $t_N \in (3, 4)$, where ${}^4 t_N = N$.
  - Even Binyamini–Novikov–Zack's polylogarithmic Pfaffian counting bound $c (\log H)^k$ has $c \ge 1$ and cannot exclude a single hypothetical integer point $(1, N)$ on the Pfaffian curve $y = {}^4(2\arcsin u)$ (Stop-List #11).
  - Attempting to multiply the single point via a Galois orbit fails: both $-1$ and $N$ lie in $\mathbb{Q}$, so $\operatorname{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$ fixes the relation. Using $q$-th roots of unity $\zeta_q^a = e^{2\pi i a / q}$ changes the argument $\frac{q}{2i}\log(\zeta_q^a) = a\pi$ across conjugates $a$, sending ${}^4(\pi) = N$ to ${}^4(a\pi) \ne N$.
  - O-minimal GAGA establishes algebraicity of definable complex analytic subspaces; a $0$-dimensional point is already algebraic.

#### 7. Nesterenko's modular theorem, modular evaluations, and André–Oort
- **Unconditional theorems:** Nesterenko (1996, *Sb. Math.* 187, 1319–1348): $\operatorname{trdeg}_{\mathbb{Q}}\mathbb{Q}(q, P(q), Q(q), R(q)) \ge 3$ for $0 < |q| < 1$, giving algebraic independence of $\pi, e^\pi, \Gamma(1/4)$ at $q = e^{-2\pi}$; Pila–Shankar–Tsimerman (`arXiv:2109.08788`), unconditional proof of André–Oort for all Shimura varieties.
- **Lock 1 and Lock 2 test:** Nesterenko's full theorem (involving $P, Q, R, \Gamma(1/4)$) fails in Lock 1 and Lock 2, as does the CM identity $R(e^{-2\pi}) = 0$ at $q = e^{-2 t_N}$. However, its pure $\mathbb{C}_{\exp}$-consequence $\operatorname{trdeg}_{\mathbb{Q}}(\pi, e^\pi) = 2$ **already holds in Lock 1** because $\dim_{\mathbb{Q}}\operatorname{span}_{\mathbb{Q}}(i\pi_K, \pi_K) = 2 \le 4$ and Lock 1 satisfies `SC_<=4`.
- **Crux and super-root test:**
  - The Ramanujan ring $(P, Q, R)$ at $q = e^{-2\pi}$ introduces the independent exponent $-2\pi$ and decouples from $\log\pi, \pi^\pi, {}^3\pi$ (Stop-List #12).
  - Evaluating $P, Q, R$ at $q = 1/{}^4\pi = 1/N$ gives $\operatorname{trdeg}_{\mathbb{Q}}(P(1/N), Q(1/N), R(1/N)) = 3$, consistent with ${}^4\pi = N$ and identical at $t_N$ (since $1/{}^4 t_N = 1/N$).
  - Evaluating at $\tau = i \cdot {}^4\pi = i N$ ($q = e^{-2\pi N}$) gives a singular modulus $j(i N) \in \overline{\mathbb{Q}}$ and $\operatorname{trdeg}_{\mathbb{Q}}(e^{-2\pi N}, \pi, \Gamma(1/4)) = 3$, again consistent with ${}^4\pi = N$ and identical at $t_N$. Even shifting to $\tau(z) = i z \cdot {}^4 z / \pi$ gives $\tau(t_N) = i N (t_N / \pi) = i N + O(10^{-20})$ (because $N |t_N - \pi| \le 0.5 / g'(\pi) \approx 3.21 \times 10^{-21}$, Section 4), and $j(i N) \in \overline{\mathbb{Q}}$ violates no known theorem.
  - André–Oort requires a Zariski-dense set of special points on a positive-dimensional subvariety; a single CM point $\{j(iN)\}$ is $0$-dimensional and already special.

#### 8. Large transcendence degree theorems (Brownawell, Waldschmidt, Chudnovsky, Philippon, Diaz, Roy)
- **Unconditional theorems:** Brownawell (1974) and Waldschmidt (1974) ($\operatorname{trdeg}_{\mathbb{Q}}\mathbb{Q}(x_i, y_j, e^{x_i y_j}) \ge 2$ on $2 \times 2$ grids); Chudnovsky (1974), Philippon (1986), Diaz (1989, *J. Number Theory* 31, 1–23), Roy (1992), Waldschmidt (2000, Ch. 14–15), yielding bounds up to $\lfloor (d\ell + d + \ell)/(d + \ell) \rfloor$ on $d \times \ell$ product grids.
- **Lock 1 and Lock 2 test:** As verified in Section 2.1, $\lfloor (d\ell + d + \ell)/(d + \ell) \rfloor \le \max(d, \ell)$ for $\max(d, \ell) \le 4$ and $\le \max(d, \ell) - 1$ for $\max(d, \ell) \ge 5$, so **every published unconditional large-transcendence-degree theorem holds inside Lock 1** (`SC_<=4` + `SatisfiesSchanuelDefect 1`).
- **Crux test:** In addition, the coupled tower lattice $\Sigma = \mathbb{Z}(i\pi) + \sum_{j=0}^3 \mathbb{Z}({}^j\pi\log\pi)$ contains no $2 \times 2$ product grid inside the free tower ring (Stop-List #10). Forming the $4 \times 2$ grid $(1, \pi, \pi^\pi, {}^3\pi) \times (i, \log\pi)$ introduces three new exponentials $e^i, e^{i\pi^\pi}, e^{i\cdot{}^3\pi}$, raising the upper bound on transcendence degree to $4 + 3 = 7$ while Diaz's bound yields only $\lfloor (8 + 4 + 2)/6 \rfloor = 2$.

#### 9. Schneider–Lang theorem
- **Unconditional theorem:** Schneider (1949), Lang (1962): if $f_1, \dots, f_m$ are meromorphic of finite order $\le \rho$, at least two algebraically independent, and their ring of derivatives is closed over a number field $K$, then the number of points where all $f_j$ take values in $K$ is bounded in terms of $\rho$ and $[K:\mathbb{Q}]$.
- **Lock 1 and Lock 2 test:** Strictly false in Lock 1, Lock 2a, and Lock 2b.
- **Crux test:** Blocked twice. First, the tower functions ${}^2(e^s), {}^3(e^s), {}^4(e^s)$ have infinite growth order (`A3`, Lock 3). Second, at $s = \log\pi$, the values lie in $\mathbb{Q}(i, \pi, \log\pi, \pi^\pi, {}^3\pi)$ of transcendence degree at most $4$, not in a number field $K$. Restricting to $(z, e^z)$ over a number field recovers only Lindemann–Weierstrass / Gelfond–Schneider / Six Exponentials, all of which hold in Lock 1.

#### 10. E-function, G-function, and Mahler-function theorems
- **Unconditional theorems:** Siegel–Shidlovskii (1929/1959) and Beukers (2006, *Ann. of Math.* 163, 369–379) for E-functions; Siegel, Bombieri (1981), Chudnovsky (1984), André (1989) for G-functions; Mahler (1929), Nishioka (1996), Philippon (2015), Adamczewski–Faverjon (2017) for $d$-Mahler functions.
- **Lock 1 and Lock 2 test:** Strictly false in Lock 1, Lock 2a, and Lock 2b.
- **Crux test:** Blocked on two independent requirements. First, every theorem in this family requires a linear ODE over $\mathbb{C}(z)$ or a $d$-Mahler functional equation, both ruled out for tower functions of height $\ge 2$ by infinite growth order (`A3`, Lock 3, Stop-List #6). Second, every theorem in this family evaluates exclusively at algebraic points $\alpha \in \overline{\mathbb{Q}}$ (and for G-functions, archimedean-small algebraic points), whereas $\pi$ and $\log\pi$ are transcendental.

#### 11. Integer-valued entire functions (Pólya, Gelfond, Gramain)
- **Unconditional theorems:** Pólya (1915, *Rend. Circ. Mat. Palermo* 40, 1–16): $f(\mathbb{N}) \subseteq \mathbb{Z}$ with $r^{1/2} M(r) / 2^r \to 0$ implies $f$ is a polynomial; Gelfond (1929) and Gramain (1981): $f(\mathbb{Z}[i]) \subseteq \mathbb{Z}[i]$ with $\limsup (\log M(r))/r^2 < \pi/(2e)$ implies $f$ is a polynomial; Gelfond (1933) for $f(q^n) \in \mathbb{Z}$ with $\log M(r) < (\log r)^2 / (4 \log q)$.
- **Lock 1 and Lock 2 test:** Strictly false in Lock 1, Lock 2a, and Lock 2b.
- **Crux test:**
  - The tower function ${}^4(e^s)$ has infinite order ($\log\log M(r) \ge r$), infinitely above every Pólya/Gelfond/Gramain growth threshold, and takes only isolated integer values (at $\log 2$, $\log 3$, and hypothetically $\log\pi$).
  - The finite-order function $N^z = \exp(z \cdot {}^3\pi \log\pi)$ maps $\mathbb{N}$ into $\mathbb{Z}$ for every integer $N \ge 2$ unconditionally (independent of ${}^4\pi = N$), with exponential type $\log N \approx 1.53 \times 10^{18} \gg \log 2$.
  - The function $z \mapsto \pi^z$ maps $\mathbb{N} + {}^3\pi\,\mathbb{N}$ into $\mathbb{Z}[\pi]$ (not $\mathbb{Z}$), and the same mapping into $\mathbb{Z}[\pi]$ already holds unconditionally on $\mathbb{N} + (\log N / \log\pi)\,\mathbb{N}$ for every integer $N$, as well as into $\mathbb{Z}[t_N]$ for every super-root $t_N$.

#### 12. Turán power-sum method, Nazarov–Turán lemma, Tijdeman zero-estimates, and integral transforms (Borel, Laplace, Mellin, Paley–Wiener, Beurling–Malliavin)
- **Unconditional theorems:** Turán's power-sum lower bounds; Tijdeman's zero count $N(R) \le 3n + 4R \max_k |\lambda_k|$ for exponential polynomials; Nazarov (1993, *Algebra i Analiz* 5(4), 3–66) local Remez-type inequality for exponential polynomials; Paley–Wiener and Beurling–Malliavin completeness theorems for exponential systems $\{e^{i\lambda_n t}\}$.
- **Lock 1 and Lock 2 test:** Strictly false in Lock 1, Lock 2a, and Lock 2b.
- **Crux and super-root test:**
  - Applied to exponential polynomials $\sum c_k e^{\lambda_k z}$ with $\lambda_k \in \Sigma = \mathbb{Z}(i\pi) + \sum_{j=0}^3 \mathbb{Z}({}^j\pi\log\pi)$, the polynomial couplings $w_1 = i e^{w_2}$, $w_3 = w_2 e^{w_2}$, etc. appear only through the transcendence degree $\le 4$ of the ambient field $K_0$, reducing the method to collinear $1 \times 5$ lattice zero-estimates and interpolation determinants (Stop-List #10, exponent $< 2$).
  - Applied to the tree generating functions $T_k(s) = s \cdot {}^k(e^s) = \sum_{m \ge 1} t_{k,m} s^m / m!$ ($k \ge 2$), the Borel transform $\mathcal{B}(T_k)(\zeta) = \sum_{m \ge 1} t_{k,m} \zeta^m$ has radius of convergence $0$ (Section 4: $t_{4,m}^{1/m}$ already exceeds $12.29$ at $m = 18$ and diverges as $m / \log m$ or faster), so Borel/Laplace/Paley–Wiener methods do not apply.
  - Beurling–Malliavin density criteria depend solely on asymptotic sequence density and are invariant under replacing $\pi$ by $t_N$.

#### 13. Wüstholz Analytic Subgroup Theorem, Huber–Wüstholz 1-periods, and periods / exponential motives
- **Unconditional theorems:** Wüstholz (1989) Analytic Subgroup Theorem on commutative algebraic groups over $\overline{\mathbb{Q}}$; Huber–Wüstholz (2022, *Transcendence and Linear Relations of 1-Periods*, Cambridge Tracts in Math. 227) proving the linear period conjecture for all 1-periods; Kontsevich–Zagier (2001) and Fresán–Jossen period formalisms.
- **Lock 1 and Lock 2 test:** On $\mathbb{G}_a^{d_0} \times \mathbb{G}_m^{d_1}$, the algebraic consequence of Wüstholz's theorem is already enclosed inside Universal Lock 4C (Stop-List #4), which holds in Lock 1 models. On abelian/semi-abelian extensions, Huber–Wüstholz is genuinely absent from Lock 1.
- **Crux test:** Huber–Wüstholz applies exclusively to $\overline{\mathbb{Q}}$-linear relations among 1-periods. None of $\log\pi$, $\pi^\pi$, or ${}^3\pi$ is a 1-period (indeed $\log\pi$ is conjectured by Kontsevich–Zagier not to be a period at all, because the integration domain $[1, \pi]$ is not $\mathbb{Q}$-semialgebraic). The Grothendieck Period Conjecture and Exponential Period Conjecture are open conjectures, not unconditional theorems, and exponential periods $\int e^{-f}\omega$ with algebraic $f$ still do not encompass $\log\pi$ or iterated towers.

#### 14. Bost foliation algebraization and Bost–Charles Arakelov slopes
- **Unconditional theorems:** Bost (2001, *Publ. Math. IHÉS* 93, 161–221) algebraization criterion for formal leaves of algebraic foliations over number fields under $p$-curvature closure and Liouville/archimedean-size conditions; Bost–Charles (2022) Arakelov slope inequalities for formal-analytic arithmetic surfaces.
- **Lock 1 and Lock 2 test:** Strictly false in Lock 1, Lock 2a, and Lock 2b (uses global height/capacity pairings across archimedean and $p$-adic places of number fields).
- **Crux test:**
  - The Pfaffian tower foliation $(s, e^s, {}^2(e^s), {}^3(e^s), {}^4(e^s), e^{i e^s})$ has non-zero $p$-curvature for every prime $p$ (already visible on the first coordinate $y_1' = y_1$, where $y_1^{(p)} = y_1 \not\equiv 0 \pmod p$).
  - At the arithmetic point $s = 0$, ${}^k(e^s) = \sum_{n \ge 0} F_{k-1}(n) s^n / n!$ with integer forest numbers $F_{k-1}(n) = t_{k,n+1}/(n+1)$ (Section 4), giving $p$-adic convergence radius at least $p^{-1/(p-1)}$ (and equal to $p^{-1/(p-1)}$ whenever $p \nmid F_{k-1}(n)$ infinitely often, e.g. $p = 2, 3$). Since $\sum_p (\log p)/(p-1) = \infty$, the product of $p$-adic radii is $0$, preventing Bost algebraization even for $e^s$, while archimedean growth is infinite order.
  - At $s = \log\pi$, the point does not lie over a number field ($\operatorname{trdeg} \le 4$), and product-grid Arakelov slopes are already closed in Stop-List #9.

#### 15. Quantitative Baker–Wüstholz / Matveev, Roth, Schmidt Subspace Theorem, $S$-unit theorems, and Faltings
- **Unconditional theorems:** Baker–Wüstholz (1993) and Matveev (2000) lower bounds on linear forms in logarithms of algebraic numbers; Roth (1955); Schmidt Subspace Theorem (1972); Evertse / van der Poorten–Schlickewei $S$-unit finiteness; Faltings (1983).
- **Lock 1 and Lock 2 test:** Strictly false in Lock 1 and Lock 2a.
- **Crux test:** Every theorem in this group requires algebraic numbers (as arguments, coefficients, or coordinates of an algebraic curve over a number field). In ${}^3\pi \cdot \log\pi - \log N = 0$, $\pi$ is transcendental (Lindemann) and ${}^3\pi$ is not known to be algebraic (under ${}^4\pi = N$, it is irrational, and even if it were algebraic irrational, $\pi^\alpha = N$ with $\alpha \in \overline{\mathbb{Q}} \setminus \mathbb{Q}$ violates no known theorem; Stop-List #13). No coordinate of the five-tuple $(i\pi, \log\pi, \pi\log\pi, {}^2\pi\log\pi, {}^3\pi\log\pi)$ is algebraic.

#### 16. Irrationality and transcendence measures of $\pi$
- **Unconditional theorems:** Mahler (1953), Feldman, Salikhov (2008), Zeilberger–Zudilin (2020) ($\mu(\pi) \le 7.103205334137\ldots$); Mahler–Feldman–Waldschmidt transcendence measure $\log |P(\pi)| \ge -C d(d \log H + d^2 \log(d+1))$; Philippon (1998) algebraic independence measure for $(\pi, e^\pi, \Gamma(1/4))$.
- **Lock 1 and Lock 2 test:** Strictly false in Lock 1 and Lock 2a.
- **Crux and super-root test:**
  - The relation ${}^4\pi = N$ is transcendental, not polynomial, and produces no unusually close rational or algebraic approximation to $\pi$ (polynomial approximations to ${}^4 x$ resolving the units digit require degree $\gg \log N \approx 10^{18}$, far beyond where Mahler's measure is non-trivial).
  - For the super-root $t_N$ nearest $\pi$, $|t_N - \pi| < 10^{-6.6626 \times 10^{17}}$ implies that $t_N$ inherits $\pi$'s exact irrationality bound $|t_N - p/q| \ge q^{-7.1032...}$ for all denominators $q$ up to $\log_{10} q \approx 9.38 \times 10^{16}$ (Section 4). For larger $q$, generic real super-roots $t_N$ are expected to satisfy $\mu(t_N) = 2$ (tighter than the proved bound on $\pi$).
  - Philippon's measure on $(\pi, e^\pi, \Gamma(1/4))$ excludes $\log\pi, \pi^\pi, {}^3\pi$.

#### 17. Transcendental complex dynamics and hypertranscendence
- **Unconditional theorems:** Devaney–Krych (1984), Baker (1975), Rees (1986), Lyubich (1987), McMullen (1987), Eremenko–Lyubich (1992), Rempe-Gillen on $f_\kappa(z) = e^{\kappa z}$ for $\kappa > 1/e$: Julia set $J(f_\kappa) = \mathbb{C}$, no Fatou components or wandering domains, escaping set of Hausdorff dimension $2$ arranged as a Cantor bouquet, Lebesgue-a.e. orbit accumulating on the post-singular orbit $\mathcal{O}^+(0) = \{0, 1, e^\kappa, \ldots\}$; Hölder-type hypertranscendence of solutions to transcendental difference equations.
- **Lock 1 and Lock 2 test:** Strictly false in Lock 1 and Lock 2a.
- **Crux and negative-control test:** Every base $b \in \{2, 3, t_N, \pi\}$ satisfies $\kappa = \log b > 1/e \approx 0.3679$, placing $z \mapsto b^z$ in the exact same dynamical class ($J = \mathbb{C}$, escaping singular value $0$). At the negative controls $b = 2$, $b = 3$, and every super-root $b = t_N$, the fifth point of $\mathcal{O}^+(0)$ is an integer ($65536$, ${}^4 3$, $N$). Any hypertranscendence property of $z \mapsto {}^z b$ holds equally at $b = 2, 3, t_N$.

#### 18. Measure theory, Hausdorff dimension, Baire category, cardinality, computability, Hilbert spaces, and topological/Cauchy–Riemann uniqueness of $\exp$
- **Unconditional theorems:** $|\mathbb{C}| = 2^{\aleph_0}$; Lebesgue measure $1$ / Hausdorff dimension $1$ / comeagre set of $x \in \mathbb{R}$ satisfy ${}^4 x \notin \mathbb{Z}$ (and Schanuel holds outside countable $C_{\text{bad}}$); Pontryagin (1932) and Ostrowski characterizations of $\mathbb{C}$; uniqueness of $\exp$ as the sole continuous homomorphism $(\mathbb{C}, +) \to (\mathbb{C}^\times, \cdot)$ that is $\mathbb{C}$-differentiable at $0$ with $\exp'(0) = 1$.
- **Lock 1 and Lock 2 test:** Uniqueness of $\exp$ (via local compactness, completeness, and $\partial_{\bar{z}} \exp = 0, \exp'(0) = 1$) strictly separates $(\mathbb{C}, +, \cdot, \exp)$ from every Lock 1 model (including $\mathbb{B}_{D_0}$) and every Lock 2 model (both non-archimedean $R(i)$ and anisotropic $E_b$). Cardinality $2^{\aleph_0}$ holds in $\mathbb{B}_{D_0}$ and Lock 2b.
- **Crux and super-root test:**
  - Measure, Hausdorff dimension, and Baire category cannot exclude a single definable point $\pi$ from the countable set $\{t_N\}$.
  - For every fixed integer $N \ge 2$, the super-root $t_N$ is Turing-computable by bisection (and $t_{\lfloor {}^4\pi \rfloor}$ has $O(1)$ Kolmogorov complexity), so computability does not separate $\pi$ from $t_N$.
  - Because ${}^k(e^s)$ ($k \ge 2$) has infinite growth order, it does not lie in Hardy, Bergman, Bargmann–Fock, or Paley–Wiener spaces; weighted RKHSs contain bounded evaluation functionals at both $\log\pi$ and $\log t_N$.
  - Topological and Cauchy–Riemann uniqueness of $\exp$ distinguishes $\mathbb{C}_{\exp}$ from Lock 1 and Lock 2, but holds inside $\mathbb{C}_{\exp}$ itself where every super-root $t_N$ lives and satisfies ${}^4 t_N = N$. Turning uniqueness of $\exp(z) = \sum z^n/n!$ into a proof without a new transcendence theorem reduces to direct evaluation at $> 2.213 \times 10^{18}$ bits (Stop-List #14).

---

## 4. Numerical and symbolic checks executed

Executed via `/Users/ali/workspace/iampat/proofs/pitower/.venv/bin/python` (all exited with code `0`):

1. **Diaz/Waldschmidt vs. Lock 1 inequality:** Exhaustive verification over $1 \le d, \ell < 50$ confirmed zero violations of $\lfloor (d\ell + d + \ell)/(d + \ell) \rfloor \le L_1(\max(d, \ell))$ (where $L_1(m) = m$ for $m \le 4$ and $m - 1$ for $m \ge 5$), matching the elementary proof for all $d, \ell \ge 1$.
2. **Tree coefficients, Borel divergence, and $p$-adic valuations:** Exact rational computation of $T_k(s) = s \cdot {}^k(e^s) = \sum_{m \ge 1} t_{k,m} s^m / m!$ for $k \in \{1, 2, 3, 4\}$ up to $m = 18$:
   - $t_{k,m}^{1/m}$ at $m = 5, 10, 15, 18$: $k=1 \to [1.38, 1.26, 1.20, 1.17]$; $k=2 \to [2.90, 4.43, 5.68, 6.36]$; $k=3 \to [3.47, 6.25, 8.72, 10.12]$; $k=4 \to [3.62, 7.16, 10.41, 12.29]$, confirming Borel convergence radius $0$ for $k \ge 2$.
   - Forest numbers $F_{k-1}(n) = t_{k,n+1}/(n+1)$ are exact integers for all $0 \le n \le 17$ with $v_p(F_{k-1}(n)) = 0$ occurring repeatedly for $p \in \{2, 3, 5\}$, confirming $p$-adic convergence radius at least $p^{-1/(p-1)}$ (and equal to $p^{-1/(p-1)}$ wherever $p \nmid F_{k-1}(n)$ infinitely often).
3. **Holomorphic deformation at small super-roots:** At $N = 2, 3, 10$ ($50$-digit precision), verified $g_{\pi/t_N}(\log t_N) = 0$ and $h_N(\log t_N) = 0$ to $< 10^{-48}$ while $|g_1(\log t_N)| > 1.29$:
   - $N = 2$: $t_2 \approx 1.44660143242986$, $c = \pi / t_2 \approx 2.17170575333$, $\mu_{E_b} \approx -0.36942448$.
   - $N = 3$: $t_3 \approx 1.56362790328484$, $c = \pi / t_3 \approx 2.0091689634$, $\mu_{E_b} \approx -0.33536467$.
   - $N = 10$: $t_{10} \approx 1.7343124869734$, $c = \pi / t_{10} \approx 1.81143402771$, $\mu_{E_b} \approx -0.28861927$.
4. **Scale of $N |t_N - \pi|$ and irrationality-measure threshold:** Using $g(x) = {}^3 x \log x$, computed $g'(\pi) \approx 1.55566 \times 10^{20}$ ($\log_2 g'(\pi) \approx 67.0761$), giving $N |t_N - \pi| \le 0.5 / g'(\pi) \approx 3.214 \times 10^{-21}$ for the nearest integer $N$. With $\mu(\pi) \le 7.103205334137$, the nearest super-root $t_N$ matches $\pi$'s irrationality lower bound for all denominators up to $\log_{10} q \approx 9.3797 \times 10^{16}$.

---

## 5. Controls summary (A1 to A6)

- **A1 (Complex analysis required):** Eliminates Class A (entries 1, 2, 8 and the $\mathbb{C}_{\exp}$-consequence of entry 7), all of which hold in Lock 1 and in Bays–Kirby $\mathbb{B}_{D_0}$.
- **A2 (Exact property of $\pi$ at full precision):** Eliminates Class B (entries 3, 5, 6, 17, 18 and non-arithmetic versions of 4, 12), which hold at $t_N$ or for the holomorphic deformation $(g_{\pi/t_N}, h_N)$.
- **A3 (Infinite-order growth respected):** Eliminates entries 9, 10, 11 (for ${}^4(e^s)$), 12 (Borel/Paley–Wiener), 14, and arithmetic versions of 4 on tower functions.
- **A4 (Outside commutative algebraic groups with algebraic tangent data):** Eliminates entry 13 on $\mathbb{G}_a^{d_0} \times \mathbb{G}_m^{d_1}$ and finite-order restrictions of entries 4, 8, 12.
- **A5 (Negative controls: base $2$, base $3$, super-roots $t_N$):** Entries 1, 5, 6, 17 hold at bases $2, 3$ and every $t_N$; entries 3, 4 (non-arithmetic), 12 hold for $(g_{\pi/t_N}, h_N)$; entry 16 matches $t_N$ up to $\log_{10} q \approx 9.38 \times 10^{16}$ and generic $t_N$ at all $q$.
- **A6 (Positive controls: ${}^3\pi$, ${}^4 e$):** The exact same four-class obstruction explains why no structural unconditional theorem on $\mathbb{C}_{\exp}$ currently proves even ${}^2\pi \notin \mathbb{Z}$, ${}^3\pi \notin \mathbb{Z}$, or ${}^4 e \notin \mathbb{Z}$ without digit computation.

---

## 6. Re-entry triggers for Lens L8

Lens L8 should remain closed unless a new unconditional theorem on $(\mathbb{C}, +, \cdot, \exp)$ is established matching one of two shapes:

1. **Zero-defect transcendence beyond algebraic and $n = 2$ modular inputs:** An unconditional theorem proving $\operatorname{trdeg}_{\mathbb{Q}} \mathbb{Q}(z_1, \dots, z_n, e^{z_1}, \dots, e^{z_n}) \ge n$ on a tuple with transcendental $z_i$ outside Nesterenko's modular family (even at $n = 2$, such as $(1, i\pi)$ or $(i\pi, \log\pi)$, or an unconditional improvement past the $\frac{1}{2}\dim V$ barrier on collinear exponential lattices).
2. **Infinite-order arithmetic transcendence criterion:** An unconditional criterion deducing algebraic independence or non-integrality at a transcendental point coupled to $e^{i\pi} = -1$ for infinite-order entire functions, bypassing the $o(T\log T)$ versus $T\log T$ gap of `towerU_growth_wall`.

---

## 7. Primary references

- J. Ax (1971), "On Schanuel's conjectures", *Ann. of Math.* 93(2), 252–268.
- V. Aslanyan, J. Kirby, V. Mantova (2023), "A geometric approach to some systems of exponential equations", *Int. Math. Res. Not.* (IMRN).
- M. Bays, J. Kirby (2018), "Pseudo-exponential maps, variants, and quasiminimality", *Algebra & Number Theory* 12(3), 493–535 (`arXiv:1512.04262`).
- F. Beukers (2006), "A refined version of the Siegel–Shidlovskii theorem", *Ann. of Math.* 163(1), 369–379.
- G. Binyamini, D. Novikov (2017), "Wilkie's conjecture for restricted elementary functions", *Ann. of Math.* 186(1), 237–275.
- G. Binyamini, D. Novikov, B. Zack (2024), "Wilkie's conjecture for Pfaffian structures", *Ann. of Math.* 199(2), 795–821.
- J.-B. Bost (2001), "Algebraic leaves of algebraic foliations over number fields", *Publ. Math. IHÉS* 93, 161–221.
- W. D. Brownawell, D. Masser (2017), "Zero estimates with moving targets", *J. Lond. Math. Soc.* 95(2), 441–454.
- G. Diaz (1989), "Grands degrés de transcendance pour des familles d'exponentielles", *J. Number Theory* 31(1), 1–23.
- L. van den Dries, A. Macintyre, D. Marker (1994), "The elementary theory of restricted analytic fields with exponentiation", *Ann. of Math.* 140(1), 183–205.
- F. Gallinaro (2024), "On some systems of equations in abelian varieties", *Int. Math. Res. Not.* (IMRN).
- A. Huber, G. Wüstholz (2022), *Transcendence and Linear Relations of 1-Periods*, Cambridge Tracts in Math. 227, Cambridge Univ. Press.
- H. Kneser (1950), "Reelle analytische Lösungen der Gleichung $\varphi(\varphi(x)) = e^x$ und verwandter Funktionalgleichungen", *J. Reine Angew. Math.* 187, 56–67.
- M. Kontsevich, D. Zagier (2001), "Periods", in *Mathematics Unlimited — 2001 and Beyond*, Springer, 771–808.
- F. L. Nazarov (1993), "Local estimates for exponential polynomials and their applications to inequalities of the uncertainty principle type", *Algebra i Analiz* 5(4), 3–66.
- Yu. V. Nesterenko (1996), "Modular functions and transcendence questions", *Sb. Math.* 187(9), 1319–1348.
- P. Philippon (1986), "Critères pour l'indépendance algébrique", *Publ. Math. IHÉS* 64, 5–52.
- J. Pila, A. Shankar, J. Tsimerman (`arXiv:2109.08788`), "Canonical heights on Shimura varieties and the André–Oort conjecture".
- J. Pila, A. Wilkie (2006), "The rational points of a definable set", *Duke Math. J.* 133(3), 591–616.
- G. Pólya (1915), "Über ganzwertige ganze Funktionen", *Rend. Circ. Mat. Palermo* 40, 1–16.
- M. Waldschmidt (2000), *Diophantine Approximation on Linear Algebraic Groups*, Grundlehren 326, Springer.
- A. J. Wilkie (1996), "Model completeness results for expansions of the ordered field of real numbers by restricted Pfaffian functions and the exponential function", *J. Amer. Math. Soc.* 9(4), 1051–1094.
- D. Zeilberger, W. Zudilin (2020), "The irrationality measure of $\pi$ is at most 7.103205334137...", *Mosc. J. Comb. Number Theory* 9(4), 407–419.
- B. Zilber (2005), "Pseudo-exponentiation on algebraically closed fields of characteristic zero", *Ann. Pure Appl. Logic* 132(1), 67–95.
