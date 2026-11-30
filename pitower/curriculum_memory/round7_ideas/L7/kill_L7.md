# Kill of Lens L7: Zero Recognition

- **Fallback model:** Gemini 4 Neon (xhigh), replacing Claude Fable 5.2 after provider quota error.
- **Round / Phase:** Round 7, Phase A (Generation A), Lens L7 (Zero recognition).
- **Date:** `2026-11-30`.
- **Outcome:** `KILL` (no admissible idea card exists inside Lens L7).
- **Target:** There is no integer $N$ such that ${}^4\pi = N$ (equivalently ${}^3\pi \log\pi \ne \log N$ for all $N \in \mathbb{Z}_{>0}$, or $\exp(2\pi i \cdot {}^4\pi) \ne 1$).

---

## Summary of the kill

No unconditional zero-recognition algorithm, effective separation bound, or witness theorem can decide ${}^4\pi - N = 0$, ${}^3\pi\log\pi - \log N = 0$, or $\exp(2\pi i \cdot {}^4\pi) - 1 = 0$ without falling back on either (a) Schanuel's conjecture at rank $5$ (or a strictly stronger open transcendence statement such as $\pi \notin \operatorname{ecl}_{\mathbb{R}}(\emptyset)$) or (b) numerical working precision above $p^* + 67.08 \approx 2.213 \times 10^{18}$ bits.

This obstruction splits cleanly across both architectures of zero recognition:

1. **Witness / effective-separation methods paired with numerical evaluation** fail unconditionally, even if an oracle supplies a sharp lower bound on nonzero values. On the fixed-$N$ forms (${}^4\pi - N$ and ${}^3\pi\log\pi - \log N$), the nearest integer $N_0$ already has $|{}^3\pi\log\pi - \log N_0| < 2^{-p^* - 1}$ and input bit-length $p^*$. On the parameter-free form $E_{\mathrm{F2}} = \exp(2\pi i \cdot {}^4\pi) - 1$ (syntactic size $O(1)$), any enclosure of $\pi$ of width exceeding the super-root spacing $\Delta t_N \approx 1 / f_4'(\pi) \approx 2^{-(p^* + 66.96)}$ contains a real fourth super-root $t_N$ where $E_{\mathrm{F2}}(t_N) = 0$ and maps onto the full circle $\{z \in \mathbb{C} : |z + 1| = 1\}$ containing $0$. Thus even an oracular separation bound $W(E_{\mathrm{F2}}) = 1.99$ does not reduce the required working precision below $p^* + 66.96$ bits.
2. **Symbolic zero-recognition and structural transcendence methods** stop strictly before nesting depth $1$ in $\pi$ and $e$: there is no unconditional zero test even for $\mathbb{Q}[\pi, e]$ (whether $\log\pi \in \mathbb{Q}$, i.e., $\pi^q = e^p$, is open at Schanuel rank $2$), nor for height-$2$ towers ($\pi^\pi \notin \mathbb{Q}$ and $e^e \notin \mathbb{Q}$ are open). Every unconditional lifting or constant-zero theorem known (Lindemann–Weierstrass, Baker, Wüstholz / Huber–Wüstholz 1-periods, Siegel–Shidlovskii / Beukers $E$-functions, Mahler / Adamczewski–Faverjon $M$-functions, Nesterenko CM modular values) excludes ${}^4\pi$ on structural grounds already encoded by Locks 1, 2, 3, and 4C. Every functional or Pfaffian zero test (Ax–Schanuel, Risch, Shackell, van der Hoeven, Gabrielov–Vorobjov) explicitly invokes a constant zero-test oracle. Finally, the exact overdetermined polynomial-exponential system encoding $E_{\mathrm{F2}} = 0$ is satisfiable in every Lock-1 and Lock-2 barrier model, so no symbolic zero test sound in exponential fields with Schanuel defect at most $1$ can certify $E_{\mathrm{F2}} \ne 0$.

---

## 1. Exact syntactic placement of the target

In zero-recognition theory, the target takes two syntactically distinct shapes:

1. **Fixed-$N$ forms (F1 and F4):** $E_N = {}^4\pi - N$ and $L_N = {}^3\pi\log\pi - \log N$ for a fixed integer $N \in \mathbb{Z}_{>0}$. For the critical integer $N_0 = \operatorname{round}({}^4\pi)$, writing $N_0$ in binary already requires $p^* = \lceil {}^3\pi\log_2\pi \rceil = 2{,}213{,}275{,}961{,}092{,}431{,}623$ bits, and $N_0$ is itself unknown without performing the brute-force computation (Graveyard entry 14). Hence testing $\forall N \in \mathbb{Z},\ {}^4\pi \ne N$ cannot be fed to a single-constant zero test in form F1 or F4 without first computing $N_0$.
2. **Parameter-free constant form (F2):**
   $$E_{\mathrm{F2}} := \exp(2\pi i \cdot {}^4\pi) - 1,$$
   with $i = \exp(\frac{1}{2}\log(-1))$ and $\pi = -i\log(-1)$. This eliminates the unknown integer $N$ entirely and has syntactic size $O(1)$ (fixed integer coefficients of absolute value at most $2$, nesting depth $5$ above $\log(-1)$).

Where $E_{\mathrm{F2}}$ sits in the standard formalisms:

- **Chow's field $\mathbb{E}$ of EL numbers (Chow 1999):** $E_{\mathrm{F2}} \in \mathbb{E}$ directly.
- **Richardson's elementary numbers (Richardson 1997):** $E_{\mathrm{F2}} = x_7 - 1$ is a polynomial image of an isolated non-singular solution $p = (i, i\pi, \pi, \log\pi, \pi^\pi, {}^3\pi, {}^4\pi, \exp(2\pi i \cdot {}^4\pi)) \in \mathbb{C}^8$ of the square polynomial-exponential system $F(x_0, \dots, x_7) = 0$:
  $$x_0^2 + 1 = 0,\quad e^{x_1} + 1 = 0,\quad x_0 x_2 - x_1 = 0,\quad e^{x_3} - x_2 = 0,$$
  $$e^{x_2 x_3} - x_4 = 0,\quad e^{x_4 x_3} - x_5 = 0,\quad e^{x_5 x_3} - x_6 = 0,\quad e^{2 x_1 x_6} - x_7 = 0.$$
  Direct symbolic differentiation (verified via SymPy) gives the Jacobian determinant
  $$\det J_F = 2 x_0^2 e^{x_1 + x_3} = 2\pi \ne 0.$$
  Testing $E_{\mathrm{F2}} = 0$ is equivalent to testing consistency of the overdetermined $7$-variable, $8$-equation system $F_{\mathrm{hyp}}(x_0, \dots, x_6) = 0$ obtained by replacing the last equation with $e^{2 x_1 x_6} - 1 = 0$ (whose top $7 \times 7$ minor has determinant $-2\pi \ne 0$).
- **Real exponential field $\mathbb{R}_{\exp}$ and o-minimal expansions:** $E_{\mathrm{F2}}$ is not expressible in $\mathbb{R}_{\exp}$ (or any o-minimal expansion such as $\mathbb{R}_{\exp, \sin|_{[0,4]}}$), because o-minimality precludes defining $\mathbb{Z}$ and Bianconi (1997) proved unconditionally that no restriction of $\sin$ to an open interval is definable in $\mathbb{R}_{\exp}$.
- **Pfaffian systems on $(2, 4)$:** For fixed $N$, the pair of equations $\tan(x/4) - 1 = 0$ (unique root $x = \pi$ on $(2, 4)$) and ${}^4 x - N = 0$ (unique root $x = t_N$ on $(2, 4)$) lies in a rational-coefficient Pfaffian chain of order $6$ and degree $6$ (verified symbolically via SymPy):
  $$y_{-1} = x^{-1}\ (y_{-1}' = -y_{-1}^2),\quad y_1 = \tan(x/4)\ (y_1' = \tfrac{1}{4}(1+y_1^2)),\quad y_2 = \log x\ (y_2' = y_{-1}),$$
  $$y_3 = x^x\ (y_3' = y_3(y_2 + 1)),\quad y_4 = {}^3 x\ (y_4' = y_4(y_2 y_3(y_2 + 1) + y_3 y_{-1})),$$
  $$y_5 = {}^4 x\ (y_5' = y_5(y_2 y_4(y_2 y_3(y_2 + 1) + y_3 y_{-1}) + y_4 y_{-1})).$$
  By contrast, $x \mapsto \exp(2\pi i \cdot {}^4 x) - 1$ oscillates across roughly $10^{6.66 \times 10^{17}}$ periods on $(3, 4)$ and is not globally Pfaffian on any interval containing $\pi$ with width above $\Delta t_N$.

---

## 2. Map of unconditional zero-recognition classes

The table below catalogs every known class of constants or functions with an unconditional zero test, together with the adjacent conditional and undecidable classes, and locates ${}^4\pi - N$ and $E_{\mathrm{F2}}$ relative to each boundary.

| Class | Unconditional zero test? | Governing theorem / algorithm | Exact reason ${}^4\pi - N$, ${}^3\pi\log\pi - \log N$, and $E_{\mathrm{F2}}$ lie outside |
|---|---|---|---|
| Algebraic numbers $\overline{\mathbb{Q}}$ | Yes | Minimal polynomials, Sturm / Collins CAD, Mahler separation bound | $\pi$ is transcendental (Lindemann 1882). |
| Height-1 exponentials of algebraic numbers $\overline{\mathbb{Q}}[e^{\alpha_1}, \dots, e^{\alpha_m}]$ ($\alpha_i \in \overline{\mathbb{Q}}$); outermost-exponential $\mathbb{R}_{\exp}$ fragments | Yes | Lindemann–Weierstrass (1882/1885); Achatz–McCallum–Weispfenning (2008); McCallum–Weispfenning (2012) | Requires algebraic exponents. In ${}^4\pi = \exp({}^3\pi\log\pi)$ the exponent is transcendental (height $4$ above $\pi$). Also holds inside every Lock-1 barrier model. |
| $\overline{\mathbb{Q}}$-linear forms in logarithms of algebraic numbers $\beta_0 + \sum \beta_i \log\alpha_i$; single $\alpha^\beta$ ($\alpha, \beta \in \overline{\mathbb{Q}}$) | Yes (with effective lower bound) | Baker (1966–1975); Baker–Wüstholz (1993); Gelfond–Schneider (1934) | Requires algebraic arguments $\alpha_i$ and algebraic coefficients $\beta_i$. In ${}^3\pi\log\pi - \log N$, neither $\pi$ nor ${}^3\pi$ is algebraic (Graveyard entry 13). Even quadratic relations in $\log\alpha_i$ (`AIL`) are open. Also holds in every Lock-1 model. |
| $\overline{\mathbb{Q}}$-linear relations among $1$-periods (integrals of algebraic $1$-forms on curves over $\overline{\mathbb{Q}}$) | Yes | Wüstholz Analytic Subgroup Theorem (1989); Huber–Wüstholz (2022); effective algorithm Sertöz et al. (2025) | Covers linear relations among $1$-periods only. Neither $\log\pi$ nor ${}^h\pi$ ($h \ge 2$) is a $1$-period (nor known to be a period). Commutative algebraic-group methods with algebraic tangent data are excluded in every dimension by Universal Lock 4C (Graveyard entry 4). |
| Values of Siegel $E$-functions at algebraic points | Yes (complete ideal of algebraic relations) | Siegel–Shidlovskii (1929/1959); Beukers (2006); algorithmic elimination Fischler–Rivoal | Requires linear ODE over $\overline{\mathbb{Q}}(z)$, exponential growth order at most $1$, and algebraic evaluation point. Tower functions have infinite order, satisfy no linear ODE (Lock 3, Graveyard entry 6), and $z = \pi$ is transcendental. |
| Values of Mahler $M$-functions at algebraic points | Yes (complete ideal of algebraic relations) | Mahler (1929); Nishioka (1990); Philippon (2015); Adamczewski–Faverjon (2017–2024) | Requires linear Mahler functional equation and algebraic evaluation point. Excluded by Lock 3 (Graveyard entry 6) and transcendence of $\pi$. |
| Fixed CM modular tuples $\overline{\mathbb{Q}}[\pi, e^{\pi\sqrt{d}}, \Gamma(\dots)]$ | Yes | Nesterenko (1996); Philippon (1997) | Decoupled from $\log\pi$ and iterated exponentials (Graveyard entry 12). |
| Elementary / exp-log / differential *functions* over a constant field $C$ | Yes, modulo a constant oracle for $C$ | Risch (1969, 1979); Ax–Schanuel (1971); Shackell (1989, 1993, 2004); van der Hoeven (2001, 2002) | Decides functional identity $f \equiv 0$ only (already proving `algIndep_towerUSix` in Round 5). Specialization to $x = \pi$ explicitly delegates to a constant zero-test oracle. |
| Semi-Pfaffian and o-minimal real sets ($\mathbb{R}_{\exp}$, restricted $\exp$) | Bounds on root count / Betti numbers and model completeness are unconditional; consistency / zero-testing is **not** | Khovanskii (1991); Wilkie (1996); Vorobjov (1992); Gabrielov–Vorobjov (2004); Binyamini–Novikov (2017, 2022); Berarducci–Gallinaro (2026) | Algorithmic stratification and cell decomposition require a zero-dimensional Pfaffian consistency oracle. Unconditional theorems bound the number of intersections of $\tan(x/4) - 1 = 0$ and ${}^4 x - N = 0$ on $(2, 4)$, not whether the count is $0$ or $1$. |
| General Kontsevich–Zagier periods and exponential periods | **No** (Kontsevich–Zagier Problem 1 is open) | Conditional on Period Conjecture / Exponential Period Conjecture (Kontsevich–Zagier 2001; Fresán–Jossen; Commelin–Habegger–Huber) | Even conditionally, $\log\pi$ and height-$4$ iterated exponentials are not known (and not expected) to lie in the ring of periods or exponential periods. |
| General EL numbers $\mathbb{E}$ and Richardson elementary numbers | **No** (conditional on Schanuel's conjecture) | Richardson–Fitch (1994); Richardson (1995, 1997, 2007); Macintyre–Wilkie (1996); Chow (1999); Johansson (2021) | Contains $E_{\mathrm{F2}}$ and $E_N$. Termination of symbolic zero-recognition depends on Schanuel's conjecture; practical systems (`Calcium`) fall back on ball arithmetic. |
| Unrestricted elementary functions with $\sin$ and $|x|$ | Provably undecidable | Richardson (1968); Caviness (1970); Laczkovich (2003) | Encodes Diophantine equations via periodic zeros $\sin(\pi x) = 0$. |

**How early the unconditional wall begins:** Unconditional constant zero recognition already breaks down at nesting depth $1$ on the two-generator polynomial ring $\mathbb{Q}[\pi, e]$. It is open whether $\log\pi \in \mathbb{Q}$ (equivalently $\pi^q = e^p$, a Schanuel rank-$2$ instance on $(1, i\pi)$), whether $\pi + e \in \mathbb{Q}$, whether $\pi^\pi \in \mathbb{Q}$, and whether $e^e \in \mathbb{Q}$. Non-integrality of $\pi^\pi$ and ${}^3\pi$ is proved solely by computing digits. The target ${}^4\pi \notin \mathbb{Z}$ lies three tower heights and three Schanuel ranks past the first open constant zero-recognition problem.

---

## 3. Kill of Architecture I: effective separation and witness bounds

Suppose an effective separation theorem or witness conjecture supplies a computable positive lower bound $W(E) > 0$ such that any nonzero expression $E$ in a class $\mathcal{C}$ satisfies $|E| \ge W(E)$, and a zero test decides $E = 0$ by computing an interval enclosure $[E]_p$ of width below $W(E)$. This architecture fails unconditionally on all three representations of the target, even if $W$ is supplied by an oracle:

1. **Form F1 ($E_N = {}^4\pi - N$):** The nearest integer $N_0 = \operatorname{round}({}^4\pi)$ is an unknown $p^*$-bit integer; specifying $E_{N_0}$ as input already requires computing $\lfloor {}^4\pi \rfloor$. Even given $N_0$, $|E_{N_0}| \le 1/2$, so any valid $W(E_{N_0}) \le 1/2$, and enclosing ${}^4\pi - N_0$ to absolute width below $1/2$ requires enclosing ${}^4\pi$ to relative precision $2^{-p^*}$, hence working precision above $p^* + 67.08$ bits on $\pi$.
2. **Form F4 ($L_N = {}^3\pi\log\pi - \log N$):** Since $|{}^4\pi - N_0| \le 1/2$, the mean value theorem for $\log$ gives
   $$|L_{N_0}| = \left|\log\frac{{}^4\pi}{N_0}\right| \le \frac{1/2}{\min({}^4\pi, N_0)} < 2^{-2{,}213{,}275{,}961{,}092{,}431{,}623}.$$
   Because $L_{N_0}$ genuinely lies within $2^{-(p^* + 1)}$ of $0$, every valid lower bound satisfies $W(L_{N_0}) < 2^{-(p^* + 1)}$. Any numerical evaluation to accuracy $W(L_{N_0})$ therefore requires more than $p^*$ bits unconditionally.
3. **Form F2 ($E_{\mathrm{F2}} = \exp(2\pi i \cdot {}^4\pi) - 1$, size $O(1)$):** Here $|E_{\mathrm{F2}}|$ is expected to be of order $1$ (not small), so there is no small-output obstruction. Instead, interval evaluation hits an unconditional argument-reduction wall:

   **Proposition (Interval-cover wall for $E_{\mathrm{F2}}$).** Let $f_4(x) = {}^4 x$ and $h_4(x) = \exp(2\pi i \cdot f_4(x)) - 1$. Since $f_4$ is strictly increasing and convex on $(1, \infty)$, on any real interval $I = [\pi - \delta, \pi + \delta] \subset (2, 4)$ we have $f_4(\pi + \delta) - f_4(\pi - \delta) \ge 2\delta f_4'(\pi - \delta)$. Whenever $f_4(\pi + \delta) - f_4(\pi - \delta) \ge 1$ (in particular, for every $\delta \ge \frac{1}{2 f_4'(\pi - \delta)}$, where $\log_2(2 f_4'(\pi)) = 2{,}213{,}275{,}961{,}092{,}431{,}690.96 \approx p^* + 67.96$), the image $f_4(I)$ has length at least $1$ and therefore contains an integer $N$. Consequently, $I$ contains a real fourth super-root $t_N$ with $h_4(t_N) = 0$, and $h_4(I)$ covers the entire circle $\{z \in \mathbb{C} : |z + 1| = 1\}$ of diameter $2$.

   Therefore, **even with an oracular witness bound $W(E_{\mathrm{F2}}) = 1.99$**, no interval evaluation of $h_4(\pi)$ from an enclosure of $\pi$ of width above $\Delta t_N \approx 2^{-(p^* + 66.96)}$ (working precision below $p^* + 66.96$ bits) can exclude $0$ from $h_4(I)$.

4. **Status of witness conjectures in the literature:** Independently of the quantitative wall above, Richardson and El-Sonbaty (2006) constructed explicit counterexamples refuting Richardson's Uniformity Conjecture, and Macintyre–Wilkie's (1996) Weak Schanuel separation bound remains open (known only conditionally from Real Schanuel). Moreover, in Richardson's (1997) actual semi-algorithm, the `NONZERO` branch operates purely by interval arithmetic; thus even assuming Schanuel's conjecture, Richardson's (1997) procedure requires more than $2.213 \times 10^{18}$ bits to certify $E_{\mathrm{F2}} \ne 0$.

---

## 4. Kill of Architecture II: symbolic zero tests, Pfaffian logic, and $\operatorname{ecl}_{\mathbb{R}}$

To beat $2.213 \times 10^{18}$ bits, a zero test must prove $E_{\mathrm{F2}} \ne 0$ (or ${}^4\pi \ne N$) *symbolically* rather than by interval evaluation. Four obstructions close every symbolic mechanism in Lens L7:

1. **Barrier lock-in for exponential-field zero tests (Locks 1 and 2):**
   In every Lock-1 barrier model $(K, E)$ (countable algebraically closed exponential field with standard cyclic kernel $2\pi_K i \mathbb{Z}$, satisfying Schanuel defect at most $1$, `LW`, `Baker`, `AIL`, `Strong 4E/5E/6E`, `Structural Rank`, and Schanuel for all tuples of length at most $4$; kernel-checked in Rounds 3–6), there is an integer $N$ with ${}^4\pi_K = N$, hence
   $$E(2\pi_K i \cdot {}^4\pi_K) - 1 = E(2\pi_K i N) - 1 = 0.$$
   Thus the exact overdetermined Richardson system $F_{\mathrm{hyp}}(x_0, \dots, x_6) = 0$ has a solution in $(K, E)$. The same holds in the Lock-2 ordered real-closed exponential-field barrier models $(R, <, E, Z_R)$ (with conjugation on $R(i)$ and cyclic kernel $2\pi_R i \mathbb{Z}$, lacking derivative-scale trigonometric control). Consequently:
   - No symbolic rewrite rule or algebraic elimination valid in all exponential fields of Schanuel defect at most $1$ can rewrite $E_{\mathrm{F2}}$ to a provably nonzero expression (nor reduce $2\pi i \cdot {}^4\pi$ modulo $e^{i\pi} + 1 = 0$).
   - No proof-enumeration zero test in an exponential-field theory weaker than rank-$5$ zero-defect Schanuel can derive $E_{\mathrm{F2}} \ne 0$.

2. **Functional and differential zero tests stop at the constant oracle:**
   Functional zero tests (Risch, Ax–Schanuel, Shackell, van der Hoeven) prove unconditionally that $f_N(x) = {}^4 x - N$ and $g(x) = e^{ix} + 1$ (or $g(x) = \tan(x/4) - 1$) are algebraically independent functions (`algIndep_towerUSix`). However, algebraic independence of two analytic functions never forbids an isolated common zero: for $b = 2$, $f_{65536}(x) = {}^4 x - 65536$ and $\sin(\pi x/2)$ are algebraically independent functions sharing the zero $x = 2$; for any super-root $t_N$, $f_N(x) = {}^4 x - N$ and $e^{i(\pi/t_N)x} + 1$ are algebraically independent functions sharing the zero $x = t_N$. Lifting functional independence to value independence is proved unconditionally only for linear ODEs over $\overline{\mathbb{Q}}(z)$ of exponential growth order at most $1$ ($E$-functions), linear Mahler equations ($M$-functions), and commutative algebraic groups ($1$-periods), all ruled out by Locks 3 and 4C.

3. **Pfaffian and o-minimal decidability cannot bypass the constant oracle:**
   On $(2, 4)$, the order-$6$, degree-$6$ Pfaffian system $\tan(x/4) - 1 = 0 \wedge {}^4 x - N = 0$ has unconditionally bounded root multiplicity (Khovanskii 1991; Gabrielov–Vorobjov 2004). That bound does not distinguish $0$ common roots from $1$, and every effective stratification / cell-decomposition algorithm (Vorobjov 1992; Gabrielov–Vorobjov 2004) explicitly requires an external oracle to decide consistency of zero-dimensional Pfaffian systems. Likewise, Wilkie's (1996) model completeness of $\mathbb{R}_{\exp}$ and Berarducci–Gallinaro's (2026) unconditional model completeness of $\exp|_{(-1,1)}$ do not yield decidability without Schanuel's conjecture.

4. **Real exponential-algebraic closure ($\operatorname{ecl}_{\mathbb{R}}(\emptyset)$) separates super-roots from $\pi$ only conditionally:**
   For every integer $N \ge 2$, the real fourth super-root $t_N > 1$ solves the $4$-variable real exponential system $F_{\mathrm{sr}}(x_2, x_3, x_4, x_5) = 0$:
   $$e^{x_3} - x_2 = 0,\quad e^{x_2 x_3} - x_4 = 0,\quad e^{x_4 x_3} - x_5 = 0,\quad e^{x_5 x_3} - N = 0.$$
   Symbolic computation gives
   $$\det J_{\mathrm{sr}} = -\Big(x_2 x_3^2 e^{x_2 x_3 + x_3 x_4} + x_3^3 e^{x_3 + x_2 x_3 + x_3 x_4} + x_3 x_4 e^{x_3 x_4} + x_5\Big) e^{x_3 x_5}.$$
   Since $e^{x_3} = x_2 > 0$ and ${}^4 x \le 1 < N$ for $x \in (0, 1]$, the system $F_{\mathrm{sr}} = 0$ has a unique real solution on $\mathbb{R}^4$, namely $(t_N, \log t_N, t_N^{t_N}, {}^3 t_N)$ with $t_N > 1$, $x_3 = \log t_N > 0$, $x_4 > 1$, and $x_5 > 1$. Every term inside the parentheses is strictly positive, so $\det J_{\mathrm{sr}}(t_N) < 0$. Hence **every fourth super-root $t_N$ ($N \ge 2$) belongs to $\operatorname{ecl}_{\mathbb{R}}(\emptyset)$** (and is $\emptyset$-definable in $\mathbb{R}_{\exp}$). Consequently, $\pi \notin \operatorname{ecl}_{\mathbb{R}}(\emptyset)$ would immediately imply ${}^4\pi \notin \mathbb{Z}$. However:
   - Whether $\pi \in \operatorname{ecl}_{\mathbb{R}}(\emptyset)$ (i.e., whether $\pi$ is definable in $\mathbb{R}_{\exp}$) is an open problem known only conditionally on Complex Schanuel's conjecture.
   - Proving $\pi \notin \operatorname{ecl}_{\mathbb{R}}(\emptyset)$ is strictly stronger than proving both ${}^4\pi \notin \mathbb{Z}$ and algebraic independence of $e$ and $\pi$ (since any algebraic relation $P(e, \pi) = 0$ puts $\pi \in \operatorname{ecl}_{\mathbb{R}}(\emptyset)$).
   - $\pi \notin \operatorname{ecl}_{\mathbb{R}}(\emptyset)$ fails in the Lock-2 barrier models (where ${}^4\pi_R = N$ defines $\pi_R$ inside $(R, +, \cdot, <, E)$), and fails to transplant to the positive control ${}^4 e$ because $e = \exp(1) \in \operatorname{ecl}_{\mathbb{R}}(\emptyset)$ yet ${}^4 e \notin \mathbb{Z}$.

---

## 5. Control verification (Python symbolic and interval checks)

All symbolic Jacobians, Pfaffian derivatives, and numerical controls were verified directly in `/Users/ali/workspace/iampat/proofs/pitower/.venv/bin/python` (SymPy and `mpmath` / `mpmath.iv`):

| Control | Role | Verified result |
|---|---|---|
| Base $b = 2$ | A5 (negative) | ${}^4 2 = 65536$, $L_{65536} = 0$, $t_{65536} = 2 \in \operatorname{ecl}_{\mathbb{R}}(\emptyset)$ with $\det J_{\mathrm{sr}}(2) \approx -1.078 \times 10^7 < 0$, and $E_{\mathrm{F2}}(2) = 0$. |
| Base $b = 3$ | A5 (negative) | ${}^4 3 = 3^{3^{27}} \in \mathbb{Z}$, $t_{{}^4 3} = 3 \in \operatorname{ecl}_{\mathbb{R}}(\emptyset)$ ($\det J_{\mathrm{sr}}(3) < 0$), $E_{\mathrm{F2}}(3) = 0$. |
| Super-roots $t_2, t_3, t_{10}$ | A5 (negative) | Verified $t_2 \approx 1.4466014324$, $t_3 \approx 1.5636279033$, $t_{10} \approx 1.7343124870$ with $\det J_{\mathrm{sr}} \approx -7.849,\ -20.709,\ -190.247$ (all strictly negative, confirming membership in $\operatorname{ecl}_{\mathbb{R}}(\emptyset)$) and $|E_{\mathrm{F2}}(t_N)| < 10^{-59}$ at $60$-digit working precision. |
| Height-$3$ tower ${}^3\pi$ | A6 (positive) | Nearest integer $N = 1{,}340{,}164{,}183{,}006{,}357{,}435$; $|{}^3\pi - N| \approx 0.297449$; $|L_N| \approx 2.219 \times 10^{-19}$; $|h_3(\pi)| = |\exp(2\pi i \cdot {}^3\pi) - 1| \approx 1.608561$ (order $1$). Threshold $\log_2 f_3'(\pi) = 60.217 + 6.660 = 66.877$ bits. In `mpmath.iv`, enclosing $\pi$ to half-width $2^{-p}$ for $p \in \{50, 60, 65, 66, 68\}$ yields $0 \in [h_3([\pi]_p)]$ (interval image of ${}^3 x$ contains an integer); only at $p \ge 72$ does `mpmath.iv` certify $0 \notin [h_3([\pi]_p)]$, directly confirming the interval-cover wall of Section 3. |
| Height-$4$ tower ${}^4 e$ | A6 (positive) | Using the Phase 0 certified fractional part $0.22120299979211765389\dots$, $|h_4(e)| = |\exp(2\pi i \cdot {}^4 e) - 1| \approx 1.280663$ (order $1$), while $|L_{N_0}| \le 2^{-5{,}502{,}842.55}$ and interval refutation still requires over $5.50 \times 10^6$ bits. |
| Lock-1 / Lock-2 models | A1, A2 | $F_{\mathrm{hyp}}(x_0, \dots, x_6) = 0$ ($E_{\mathrm{F2}} = 0$, ${}^4\pi_K = N$) holds in both barrier model classes. |

---

## 6. Re-entry conditions

Lens L7 should remain closed unless an external mathematical result supplies one of the following:

1. An unconditional zero-defect transcendence or algebraic-independence theorem reaching rank $5$ on $(i\pi, \log\pi, \pi\log\pi, \pi^\pi\log\pi, {}^3\pi\log\pi)$, or an unconditional proof of $\pi \notin \operatorname{ecl}_{\mathbb{R}}(\emptyset)$.
2. An unconditional functional-to-value lifting theorem (analogous to Siegel–Shidlovskii / Beukers or Adamczewski–Faverjon) that applies to nonlinear, infinite-order Pfaffian differential systems evaluated at a transcendental point such as $\pi$.
3. A symbolic argument-reduction identity for $\exp(2\pi i \cdot {}^4\pi)$ valid specifically at $\pi$ and false at nearby super-roots $t_N$ (which would arise from an analytic companion or modular mechanism in Lenses L2 or L1, not from a general zero-recognition algorithm).

---

## 7. Primary references (checked `2026-11-30`)

- M. Achatz, S. McCallum, and V. Weispfenning (2008), "Deciding polynomial-exponential problems", *Proc. ISSAC 2008*, 215–222.
- B. Adamczewski and C. Faverjon (2017–2024), Mahler's method, linear and algebraic relations of values of $M$-functions at algebraic points.
- J. Ax (1971), "On Schanuel's conjectures", *Ann. of Math.* 93(2), 252–268.
- A. Baker (1966–1975); A. Baker and G. Wüstholz (1993), effective linear forms in logarithms.
- M. Bays, J. Kirby, and A. J. Wilkie (2010), "A Schanuel property for exponentially transcendental powers".
- A. Berarducci and F. Gallinaro (2026), "On the elementary theory of the real exponential field", `arXiv:2603.08365`.
- F. Beukers (2006), Siegel–Shidlovskii lifting theorem for $E$-functions; S. Fischler and T. Rivoal, effective algebraic independence and exceptional values of $E$-functions.
- R. Bianconi (1997), "Nondefinability results for expansions of the field of real numbers by the exponential function and by the restricted sine function", *J. Symbolic Logic* 62(4), 1173–1178.
- G. Binyamini and D. Novikov (2017, 2022), Wilkie's conjecture for restricted elementary and Pfaffian structures.
- B. F. Caviness (1970), "On canonical forms and simplification".
- T. Y. Chow (1999), "What is a closed-form number?", *Amer. Math. Monthly* 106(5), 440–448.
- J. Commelin, P. Habegger, and A. Huber, *Exponential periods and o-minimality*; J. Fresán and P. Jossen, *Exponential Motives*.
- A. Gabrielov and N. Vorobjov (2004), complexity of computations with Pfaffian and Noetherian functions.
- A. Huber and G. Wüstholz (2022), *Transcendence and Linear Relations of 1-Periods*, Cambridge University Press; E. C. Sertöz et al. (2025), "Computing transcendence and linear relations of 1-periods".
- F. Johansson (2021), "Calcium: computing in exact real and complex fields", *Proc. ISSAC 2021*.
- A. Khovanskii (1991), *Fewnomials*.
- M. Kontsevich and D. Zagier (2001), "Periods", in *Mathematics Unlimited — 2001 and Beyond*, Springer, 771–808.
- M. Laczkovich (2003), "The removal of $\pi$ from some undecidable problems involving elementary functions", *Proc. Amer. Math. Soc.* 131(7), 2235–2240.
- A. Macintyre and A. J. Wilkie (1996), "On the decidability of the real exponential field", in *Kreiseliana*, A K Peters, 441–467.
- S. McCallum and V. Weispfenning (2012), "Deciding polynomial-transcendental problems", *J. Symbolic Comput.*
- Yu. V. Nesterenko (1996), "Modular functions and transcendence questions", *Sb. Math.* 187(9), 1319–1348.
- D. Richardson (1968), "Some undecidable problems involving elementary functions of a real variable", *J. Symbolic Logic*.
- D. Richardson and J. P. Fitch (1994), "The identity problem for elementary functions and constants", *Proc. ISSAC '94*, 285–290.
- D. Richardson (1995), "A simplified method of recognizing zero among elementary constants", *Proc. ISSAC '95*.
- D. Richardson (1997), "How to recognize zero", *J. Symbolic Comput.* 24(6), 627–645.
- D. Richardson and A. El-Sonbaty (2006), "Counterexamples to the uniformity conjecture", *Comput. Geom.* 33(1–2), 58–64.
- D. Richardson (2007), "Zero tests for constants in simple scientific computation", *Math. Comput. Sci.*
- J. R. Shackell (1989, 1993, 2004), zero-equivalence in differential function fields and symbolic asymptotics.
- J. van der Hoeven (2001), "Zero-testing, witness conjectures and differential diophantine approximation", Prépublications d'Orsay 2001-62; (2002), "A new zero-test for formal power series", *ISSAC 2002*.
- N. N. Vorobjov Jr. (1992), "The complexity of deciding consistency of systems of polynomial in exponent inequalities", *J. Symbolic Comput.* 13(2), 139–173.
- A. J. Wilkie (1996), model completeness of $\mathbb{R}_{\exp}$ and restricted Pfaffian expansions.
