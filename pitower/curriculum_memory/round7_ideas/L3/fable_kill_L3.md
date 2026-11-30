# Lens L3 (integer-valued functions): written kill

- **Round 7, Phase A, Generation A, Lens L3.** Deliverable `R7.2`, bearing `crux`.
- **Author:** Claude Fable 5.2 (`xhigh`), blind to every other lens file and to the other L3 run.
- **Date:** 2026-11-29. **Outcome:** `KILL`. No card is submitted.
- **Evidence class:** `LLM-audited (unrefereed)`. Numbers marked "computed" are reproduced by `fable_checks_L3.py` in this directory. Numbers marked "quoted" come from `ROUND7_CRUX_BRIEF.md`.

## 1. Verdict and scope

The lens asks for a growth theorem of Pólya or Gelfond type that the hypothesis $H(N)$: ${}^4\pi = N$ violates. The answer depends on what such a theorem may assume about the special points. There are three cases, and they do not have the same status.

| Case | What the theorem may use | Result | Status |
|---|---|---|---|
| **A** | The growth of $\pi^z$; any of the lens point sets (two generators, the tower chain, the kernel point); the values and their sizes; the position of the points in $\mathbb{C}$ (density, gaps, capacity, discreteness). No arithmetic link between points and values, and no exact Diophantine property of ${}^3\pi$ as a real number. | A proof through such a theorem does not exist. Under $H(N)$ the lens data are equal to data that exist without $H(N)$: the twin $\theta_N = \log N/\log\pi$, built with the true $\pi$. An exact Diophantine property of ${}^3\pi$ would fall outside this case, and none is on record. | Proved here (Theorem 1, Corollary 1). |
| **B** | As A, plus an arithmetic link between points and values on the tower chain (the points lie in the value ring; the function $z$ is used). No kernel point. | Not violated unless the proof uses an arithmetic property of $\mathbb{Z}[\pi, \pi^\pi, {}^3\pi]$ that every super-root ring lacks. None is on record. | Proved here (Theorem 2). |
| **C** | As B, with the kernel point $i\pi/\log\pi$. | No decoy exists in $\mathbb{C}$, and this memo does **not** prove that no theorem exists. The configuration is the one of stop-list item 10 after $w = z\log\pi$. The methods of the integer-valued literature gain an exponent below $4/3$ where more than $2$ is needed. | Reduction and count. Not a non-existence proof. |

Both objects named for this lens are statements about $\pi^z$ alone, with the points entering through their position: the lens-table object ("$\pi^z$ maps $\mathbb{N} + {}^3\pi\,\mathbb{N}$ into $\mathbb{Z}[\pi]$", tested by comparing exponential type with the density of the special points), and the mixed-semigroup statement of the task brief ($\pi^z$ takes values in $\mathbb{Z}[i, \pi, \pi^\pi, {}^3\pi]$ on $\mathbb{N} + \pi\mathbb{N} + \pi^\pi\mathbb{N} + {}^3\pi\,\mathbb{N} + \frac{i\pi}{\log\pi}\mathbb{Z}$). Both fall under Case A, and a proof through them does not exist. Once a theorem also uses that the points lie in the value ring, it is Case B or Case C. The one version that no decoy closes is Case C, and it is already on the stop-list. The lens supplies no mechanism of its own.

## 2. Notation

- $\lambda = \log\pi = 1.14473$ (computed), $\tau = {}^3\pi$, $\theta_N = \log N/\log\pi$.
- $f(z) = \pi^z = e^{\lambda z}$: entire, exponential type $\lambda$, indicator $h(\varphi) = \lambda\cos\varphi$, so $h(\pm\pi/2) = 0$. Its conjugate indicator diagram is the single point $\{\lambda\}$. Its period is $2\pi i/\lambda$.
- Point sets: $\Gamma_2 = \mathbb{N} + \tau\mathbb{N}$, $\Gamma_4 = \mathbb{N} + \pi\mathbb{N} + \pi^\pi\mathbb{N} + \tau\mathbb{N}$, $\Gamma_5 = \Gamma_4 + \frac{i\pi}{\lambda}\mathbb{Z}$.
- An **instance** is a tuple (entire functions; point set $S$; value ring $R$; value table with the degree and height of each value in fixed generators of $R$). A **growth theorem** is a true statement "every instance with property $\mathcal{H}$ has property $\mathcal{K}$". An instance violates it if it has $\mathcal{H}$ and not $\mathcal{K}$. An instance that exists violates no true theorem.

## 3. Case A: the twin

**Theorem 1.** Let $N \ge 2$ be an integer.

1. $\theta_N$ is irrational.
2. With no hypothesis, $\pi^z$ maps $S_N = \mathbb{N} + \pi\mathbb{N} + \pi^\pi\mathbb{N} + \theta_N\mathbb{N} + \frac{i\pi}{\lambda}\mathbb{Z}$ into $\mathbb{Z}[\pi, \pi^\pi, \tau]$, with
   $$\pi^{\,a_0 + a_1\pi + a_2\pi^\pi + b\,\theta_N + c\,i\pi/\lambda} = (-1)^c\,\pi^{a_0}\,(\pi^\pi)^{a_1}\,\tau^{a_2}\,N^b .$$
   In particular $\pi^z$ maps $\mathbb{N} + \theta_N\mathbb{N}$ into $\mathbb{Z}[\pi]$, and maps $\theta_N\mathbb{N} + \frac{i\pi}{\lambda}\mathbb{Z}$ into $\mathbb{Z}$.
3. $H(N)$ holds if and only if $\tau = \theta_N$.
4. Under $H(N)$, each of $\Gamma_2, \Gamma_4, \Gamma_5$, together with the function $\pi^z$, its value ring and its value table, is equal to the corresponding part of the instance in item 2.

*Proof.* (1) If $\theta_N = p/q$ then $\pi^p = N^q$, and $\pi$ would be algebraic. (2) $\pi^{\theta_N} = e^{\log N} = N$, $\pi^{i\pi/\lambda} = e^{i\pi} = -1$, $\pi^{\pi^\pi} = \tau$, and $\pi^{u+v} = \pi^u\pi^v$. (3) $\pi^\tau = N$ if and only if $\tau\lambda = \log N$. (4) Substitute $\tau = \theta_N$ in item 2. $\square$

**Corollary 1 (what a proof through this lens must contain).** Let $\mathcal{T}$ be a growth theorem, and suppose a proof of the target assumes $H(N)$ and shows that a lens instance on $\Gamma_2$, $\Gamma_4$ or $\Gamma_5$ has $\mathcal{H}$ and not $\mathcal{K}$. By Theorem 1(4) that instance is, under $H(N)$, the twin instance $I_N$ of Theorem 1(2). The twin exists and $\mathcal{T}$ is true, so $I_N$ does not have "$\mathcal{H}$ and not $\mathcal{K}$". If every fact about $\tau$ used in the proof were also true of $\theta_N$ (with the hypothesis $\pi^\tau = N$ replaced by the true statement $\pi^{\theta_N} = N$), the same proof would establish a false statement about $I_N$. Hence, for each $N \ge 2$, the proof uses a property $Q$ of real numbers with $Q(\tau)$ proved without $H(N)$ and $Q(\theta_N)$ false. Three consequences:

1. "$Q(\tau)$ and not $Q(\theta_N)$", for every $N$, is the target in form F4. The growth theorem is used only for the second half, which is a statement about the numbers $\log N/\log\pi$.
2. $Q$ is not a condition that holds on a neighbourhood of $\tau$ wider than the gap to the twin. For the integer $N$ nearest ${}^4\pi$, $|\tau - \theta_N| \le 10^{-666262452970848504.3}$ (computed, check C3). This excludes the counting function, the density, the gaps, the closure and capacity of the point set, and every property read from an enclosure of $\tau$ coarser than that gap (stop-list item 14).
3. In the instance, $\tau$ occurs in two roles: as a generator of the point set, and, on $\Gamma_4$ and $\Gamma_5$ only, as the value of $\pi^z$ at $\pi^\pi$. The first role is shared by $\theta_N$. That leaves two kinds of $Q$.
   - (a) *The second role:* an arithmetic link between the point set and the value ring (the points lie in the value ring). This is Cases B and C. On $\Gamma_2$ there is no second role: the pair $(z, \pi^z)$ maps $\mathbb{N} + \theta_N\mathbb{N}$ into $\mathbb{Z}[\pi, \theta_N]$ exactly as it maps $\Gamma_2$ into $\mathbb{Z}[\pi, \tau]$ under $H(N)$.
   - (b) *An exact Diophantine property of the generator as a real number,* such as algebraicity or an irrationality measure. This is neither a neighbourhood condition nor a link. Nothing of the kind is on record for ${}^3\pi$: not even its irrationality is known without $H(N)$. And a theorem of the general form "a generator with such a property gives no integer value" is false across bases: at $(2, \log_2 3)$, where Baker's theorem gives a measure for the exponent, and at $(e, \log 2)$. Corollary 1 does not exclude a property of this kind; it records that the lens has none to offer.

The twin uses the true $\pi$ and the true relation $e^{i\pi} = -1$. So in Case A the exact property of $\pi$ required by test A2 does not separate anything: the twin has it as well. This is the decoy $\theta_0$ of stop-list item 13, taken at base $\pi$ itself.

**The single identity.** By Theorem 1 the hypothesis differs from the unconditional situation by one equation: the point $\theta_N$ at which $\pi^z$ takes the integer value $N$ equals the value $\tau$ that $\pi^z$ takes at $\pi^\pi$. The following cannot see that equation, because they are the same on both sides of it:

| Invariant | Under $H(N)$ | Twin (unconditional) |
|---|---|---|
| Function, order, exponential type, indicator, indicator diagram | $\pi^z$; $1$; $\lambda$; $\lambda\cos\varphi$; $\{\lambda\}$ | the same |
| Value table, degrees and heights of the values | $(-1)^c\pi^{a_0}(\pi^\pi)^{a_1}\tau^{a_2}N^b$ | the same |
| Generating functions of the value table, their poles and Hankel determinants | rational, poles at $\pi^{-1}, \pi^{-\pi}, \tau^{-1}, N^{-1}$ | the same |
| Counting function, gaps, closure, capacity of the point set | generator $\tau$ | generator $\theta_N$, within $10^{-6.6\times10^{17}}$ of $\tau$ |
| Values lying in $\mathbb{Z}$ itself | $\pm N^b$ on $\tau\mathbb{N} + \frac{i\pi}{\lambda}\mathbb{Z}$ | $\pm N^b$ on $\theta_N\mathbb{N} + \frac{i\pi}{\lambda}\mathbb{Z}$ |

What can see it is only the field generated by the points and the values together: $\mathbb{Q}(i, \pi, \lambda, \pi^\pi, \tau)$ under $H(N)$, against $\mathbb{Q}(i, \pi, \lambda, \pi^\pi, \tau, \theta_N)$ for the twin. That is a transcendence-degree count, which is Case C.

Three remarks explain why the first test of the lens gives nothing.

- **One coincidence, not many.** $f(a + b\tau) = f(1)^a f(\tau)^b$. Every special value follows from the single statement $f(\tau) \in \mathbb{Z}$. Pulled back to $\mathbb{N}^2$ the function is $F(z_1, z_2) = \pi^{z_1} N^{z_2}$, which exists for every $N$ and does not contain $\tau$. Growth theorems work by showing that many independent integrality conditions overdetermine a function of small growth. Here the function is fixed and there is one condition.
- **Density does not constrain integer values.** $2^z$ maps the rank-2 semigroup $\mathbb{N} + \log_2 3\cdot\mathbb{N}$ into $\mathbb{Z}$ ($2^{a + b\log_2 3} = 2^a 3^b$). Its type is $\log 2$, the type of Pólya's extremal function, and the semigroup has $R^2/(2\log_2 3)$ points up to $R$ (computed, check C6). More generally $\pi^z$ is a positive integer at exactly $\lfloor \pi^R \rfloor$ real points of $[0, R]$, the points $\theta_N$. Jensen's bound limits zeros, not integer values. For $\Gamma_2$ the count $R^2/(2\tau)$ exceeds $R$ only for $R > 2\tau = 2.68 \times 10^{18}$ (computed, check C3), and nothing happens there either.
- **The sub-configuration with values in $\mathbb{Z}$.** Rescaling by $\theta_N$, it is $N^w$ on $\mathbb{N} + \frac{i\pi}{\log N}\mathbb{Z}$, which involves neither $\pi^z$ nor $\tau$ and holds for every integer $N$. Theorems for lattices in $\mathbb{C}$ need a full lattice. On the other half ($m < 0$) the values are $\pm N^{m}$, not integers (computed, check C8), so a function of order $1$ is not integer-valued on the full lattice, in agreement with those theorems.

## 4. Case B: the tower chain without the kernel point

**Theorem 2 (super-root twin).** Let $t > 1$ be real with ${}^4 t = N \in \mathbb{Z}$. Then $(z, t^z)$ maps $\mathbb{N} + t\mathbb{N} + {}^2t\,\mathbb{N} + {}^3t\,\mathbb{N}$ into $\mathbb{Z}[t, {}^2t, {}^3t]$. Each generator after the first is the value of $t^z$ at the previous one, and the value at the last generator is $N$. This instance exists for every super-root $t_N$, and for $t = 2$ and $t = 3$.

*Proof.* $t^1 = t$, $t^t = {}^2t$, $t^{{}^2t} = {}^3t$, $t^{{}^3t} = N$, and $t^{u+v} = t^u t^v$. $\square$

So the arithmetic link of Corollary 1(3) is present at every super-root, with the same shape as for $\pi$ under $H(N)$: the points lie in the value ring, the ring has three generators, and the type $\log t_N$ agrees with $\log\pi$ to the precision of stop-list item 14. A theorem that uses this link and is violated under $H(N)$ must have a hypothesis that is true for $\pi$ and false at every super-root. Without the kernel point as a point of the instance, such a hypothesis can only be an arithmetic property of the ring $\mathbb{Z}[\pi, \pi^\pi, \tau]$.

One such property is on record for part of the ring: a transcendence measure for $\pi$, of the shape $|P(\pi)| \ge \exp(-C\,d\,(\log H + d\log d)(1 + \log d))$ for non-zero $P \in \mathbb{Z}[X]$ of degree $d$ and height $H$ (Feldman; Waldschmidt 1978; shape written from memory, not used in any proof step here). It is proved from $e^{i\pi} = -1$, so it is an exact property of $\pi$. It does not help, for two reasons.

- It bounds elements of $\mathbb{Z}[\pi]$ only. The ring of Case B contains $\pi^\pi$ and $\tau$, for which no measure of any kind is known (framing fact 3 of the brief).
- On $\Gamma_2$, where the value ring is $\mathbb{Z}[\pi]$, the twin $\theta_N$ of Case A has the same ring and the same measure. A statement "a base with a transcendence measure and an irrational exponent $y$ never has $x^y \in \mathbb{Z}$" is false: $(x, y) = (\pi, \theta_N)$, and $(e, \log 2)$, where both numbers have known measures.

## 5. Case C: the kernel point (reduction and count; not a non-existence proof)

With the link of Corollary 1(3) and the kernel point, the lens statement is: under $H(N)$, $z \mapsto (z, e^{\lambda z})$ maps the group generated by $1, \pi, \pi^\pi, \tau, i\pi/\lambda$ into $K^2$ with $K = \mathbb{Q}(i, \pi, \lambda, \pi^\pi, \tau)$, of transcendence degree at most $4$. Put $w = \lambda z$. The points become $\mathbb{Z}(i\pi) + \sum_{j=0}^{3} \mathbb{Z}\,({}^j\pi\log\pi)$, the functions become $w$ and $e^w$, and the statement is the defect statement of the crux. This is the "mixed tower lattice" of stop-list item 10: one exponential function on a collinear lattice.

Dictionary: integer-valued function on a point set $\leftrightarrow$ one row of exponentials on a $1 \times r$ lattice; Newton or divided-difference coefficient $\leftrightarrow$ interpolation determinant; "a non-zero integer has absolute value at least 1" $\leftrightarrow$ lower bound for a non-zero element of the value ring; growth threshold $\leftrightarrow$ exponent of the determinant bound.

**Quoted (brief, item 10; source files not opened by me).** On collinear $1 \times r$ lattices the Schneider and Gelfond exponents $2r/(r+1)$ and $(2r+1)/(r+1)$ are below $2$ for every rank, and a single Laurent determinant has exponent below $4/3$, which proves transcendence degree at least $1$ and no more. The tower lattice contains no $2 \times 2$ product grid.

**My own count (unchecked by a second reader).** Take the $L = D_0 D_1$ functions $z^i e^{k\lambda z}$ ($i < D_0$, $k < D_1$) and $L$ points $\sum n_j y_j$ with $0 \le n_j < S$ in a group of rank $r$, so $L \le S^r$. The Schwarz lemma gives $\log|\Delta| \le -\tfrac12 L^2\log E + O(L\,U\,E)$ with $U = D_0\log S + D_1 S$. The determinant $\Delta$ is an integer polynomial in the generators $y_j, e^{\lambda y_j}$ of size (degree plus logarithmic height) $T \asymp L\,U$. Since $U \ge 2\sqrt{L\,S\log S}$ and $S \ge L^{1/r}$, $T \gtrsim L^{3/2 + 1/(2r)}$. The guaranteed gain is therefore at most $T^{\kappa(r)}$ up to a logarithm, with
$$\kappa(r) = \frac{4r}{3r+1} < \frac43, \qquad \kappa(5) = 1.25 .$$
A ring of transcendence degree $k$ contains non-zero elements of size $T$ as small as $\exp(-c\,T^{k+1})$ (pigeonhole), so a contradiction needs an exponent above $k + 1$. Calibration against the number-field case ($k = 0$, exponent above $1$ needed): $\kappa(1) = 1$ gives no theorem at rank $1$, as it should ($2^z$ on $\mathbb{Z}$), and $\kappa(2) = 8/7 > 1$ recovers Gelfond–Schneider. This is the only independent support the count has. Two thresholds for the lens:

| Reading | Needed exponent | Available |
|---|---|---|
| Favourable reading: the whole ring algebraic over $\mathbb{Q}(\pi)$, with a measure of the smallest exponent that transcendence degree $1$ allows | above $2$ | $1.25$ |
| The actual statement: contradict transcendence degree at most $4$ | above $5$ | $1.25$ |

The theorems for fields of finite transcendence type point the same way: the condition found for Brownawell's 1975 Theorem B is $2\tau(M + N) \le MN + M$ for two families of $M$ and $N$ numbers, with $\tau \ge 1$ the transcendence type (from a search snippet; the paper was not opened, and the snippet does not say which family is the frequencies). The inequality fails whichever of $M$, $N$ equals $1$. The lens has one frequency, $\log\pi$. A second one would need a $2 \times 2$ grid, which item 10 reports absent.

Difference from item 10: none in substance. This case re-derives that entry from the integer-valued side.

## 6. The named theorem families

No step of Sections 3 to 5 uses a constant from this table. Rows marked (m) are written from memory. The others were checked on 2026-11-29 against Waldschmidt's survey (arXiv:2002.01223) and the other sources of Section 10, through search results, not by opening the original papers.

| Family | Points; values; growth | What $H(N)$ supplies | Why it is not violated |
|---|---|---|---|
| Pólya 1915, Hardy 1917 | $\mathbb{N}$; $\mathbb{Z}$; type below $\log 2 = 0.693$ gives a polynomial | $N^w$ on $\mathbb{N}$, type $\log N \ge \log 2$ | The growth hypothesis fails. $N^w$ is the standard example. Exists for every $N$. |
| Pólya on $\mathbb{Z}$ | $\mathbb{Z}$; $\mathbb{Z}$; type below $\log\frac{3+\sqrt5}{2} = 0.962$ | nothing: $N^{-m} \notin \mathbb{Z}$ | Not integer-valued on $\mathbb{Z}$. |
| Carlson (m) | Type with $h(\pm\pi/2) < \pi$ and zeros on $\mathbb{N}$ gives $0$ | $h(\pm\pi/2) = 0$ | A uniqueness theorem. It says $\pi^z$ is fixed by its values on $\mathbb{N}$, which is the rigidity of Section 3. |
| Selberg, Pisot | $\mathbb{N}$; $\mathbb{Z}$; type at most $\log 2 + 1/1500$, at most $0.8$: $P_0 + 2^z P_1 + \dots$ | $N^w$ | $N = 2$ has the allowed form. $N \ge 3$ has type at least $\log 3 = 1.099$, outside the range. |
| Pólya–Carlson, Buck (m) | $\mathbb{N}$; $\mathbb{Z}$; image of the indicator diagram under $\exp$ of capacity below 1: sum of $P_j(z)\alpha_j^z$, the $\alpha_j$ algebraic integers closed under conjugation | diagram $\{\log N\}$, image $\{N\}$, capacity $0$ | The conclusion holds: $N$ is an algebraic integer equal to its conjugates. |
| Gelfond (geometric progressions), Bézivin, Welter | $q^n$ or related recurrence sequences; $\mathbb{Z}$ or $\mathcal{O}_K$; growth at most $\exp(c\log^2 r/\log\lvert q\rvert)$, $c < 1/4$ | the orbit $1, \pi, \pi^\pi, \tau$: four points, not a progression in a ring | $\pi^z$ has order $1$, above every threshold of this kind. The growth hypothesis fails. |
| Fukasawa, Gelfond, Gramain | $\mathbb{Z}[i]$ or a lattice; ring of integers; $\log M(r) \le \gamma r^2$, $\gamma < \pi/(2e) = 0.578$ | half lattices with values $\pm N^m$ or $\pm\pi^m$ | Needs a full lattice (Section 3). The closure of $\Gamma_5$ is a union of horizontal lines. |
| Several variables (m) | $\mathbb{N}^n$; $\mathbb{Z}$; type conditions in each variable | $\pi^{z_1} N^{z_2}$ on $\mathbb{N}^2$ | Exists for every $N$. $\tau$ does not occur. |
| Values of derivatives (Hurwitz type, Straus, Bundschuh–Zudilin) (m) | $f^{(k)}(n) \in \mathbb{Z}$ | $f^{(k)} = \lambda^k \pi^z$ | Adds $\log\pi$ to the ring. No new condition. The one-point version with all derivatives is stop-list item 7. |
| Schneider's method (Waldschmidt's proof of Pólya's theorem (m); Gelfond–Schneider) | two functions; rank-2 group; values in a number field | $(z, \pi^z)$ on $\Gamma_2, \Gamma_4, \Gamma_5$, values in a field of transcendence degree at least $1$ | Cases A, B, C. The number-field hypothesis fails. |
| Finite transcendence type (Lang (m), Brownawell) | several frequencies and points | one frequency | The numerical condition fails when either family has one member (Section 5). |

**Ring-valued versions over $\mathbb{Z}[\pi]$ (support only; no step depends on it).** Pólya's mechanism needs "non-zero implies absolute value at least 1". $\mathbb{Z}[\pi]$ is dense in $\mathbb{R}$, and its only substitute is a transcendence measure, whose cost is quadratic in the size while the gain of an exponential-type function is linear. Accordingly there is no threshold on $\mathbb{N}$ when degrees may grow linearly, as they do for $\pi^a$:

- $(\pi - 2)^z$, $(23 - 7\pi)^z$, $(356 - 113\pi)^z$ map $\mathbb{N}$ into $\mathbb{Z}[\pi]$ with types $0.1324$, $0.0088$, $0.00003$ (computed, check C7). So "type below a constant gives a polynomial" fails at every positive constant.
- **Proposition 3.** Let $u = \pi - 3$ and $s_n = 1$ if $n$ is a perfect square, $s_n = 0$ otherwise. Then $g(z) = \sum_{n \ge 0} s_n u^n \binom{z}{n}$ is entire of exponential type at most $-\log(1 - u) = 0.1527 < \log 2$; $g(m) \in \mathbb{Z}[\pi]$ has degree at most $m$ and coefficients at most $5^m$ for $m \in \mathbb{N}$; and $g$ is not an exponential polynomial. *Proof.* $|\binom{z}{n}| \le \binom{|z| + n - 1}{n}$ and $\sum_n \binom{|z|+n-1}{n} u^n = (1-u)^{-|z|}$. For $m \in \mathbb{N}$ the sum is finite, with coefficients bounded by $\sum_n \binom{m}{n} 4^n$. If $g$ were an exponential polynomial, its Newton coefficients $s_n u^n$ would satisfy a linear recurrence from some index on (the binomial transform preserves rational generating functions), hence so would $s_n$; a recurrence sequence with finitely many values is eventually periodic, and the squares are not. $\square$ Replacing $u$ by $q\pi - p$ for a convergent $p/q$ makes the type as small as wanted. (Values and growth computed, check C7.)

## 7. Controls

| Control | The lens instance there | Result |
|---|---|---|
| Base 2 | ${}^3 2 = 16$, $\mathbb{N} + 16\mathbb{N} = \mathbb{N}$, function $2^z$, type $\log 2$ | Integer-valued, Pólya's extremal function. Any theorem concluding non-integrality here is false. |
| Base 3 | ${}^3 3 = 3^{27}$, point set $\mathbb{N}$, function $3^z$, type $\log 3 = 1.0986 < \log\pi$ | Integer-valued at a type below that of $\pi^z$. |
| Rank 2 in $\mathbb{Z}$ | $2^z$ on $\mathbb{N} + \log_2 3\cdot\mathbb{N}$ | Integer-valued. So rank 2 and quadratic density do not suffice either. |
| Small super-roots | $t_2 = 1.4466014324$, $t_3 = 1.5636279033$, $t_{10} = 1.7343124870$, $t_{65536} = 2$ (computed, check C5; they agree with the brief) | $t^{a + b\,{}^3t} = t^a N^b$ to 60 digits. The instances exist. |
| Super-root nearest $\pi$ | type $\log t_N$, equal to $\log\pi$ to the precision quoted in the brief | Theorem 2: the instance exists. Any Case A or Case B argument that does not fail there is wrong. |
| ${}^3\pi$ (height 3) | "${}^3\pi = M$" is "$\pi^\pi = \theta_M$". For $M = 1340164183006357435$ and $M + 1$: $\pi^\pi - \theta_M = 1.9389 \times 10^{-19}$ and $-4.5795 \times 10^{-19}$, both certified non-zero by interval arithmetic (computed, check C2) | The lens has no access to these gaps. Digits decide. The lens does not contradict the known digits, because it concludes nothing. |
| ${}^4 e$ | $e^z$ on $\mathbb{N} + {}^3e\,\mathbb{N}$ into $\mathbb{Z}[e]$; twin $\log M$ at distance about $10^{-1656521}$ (computed from the quoted distance $0.2212$, check C4) | The same. Both $e$ and $\log M$ have known transcendence measures, and the twin still exists. |

**Positive control for the mechanism.** The argument does exclude $x^y \in \mathbb{Z}$ in the Gelfond–Schneider setting: for algebraic $\alpha \ne 0, 1$ and algebraic irrational $\beta$, Schneider's method applies to $(z, \alpha^z)$ on $\mathbb{Z} + \beta\mathbb{Z}$ and shows $\alpha^\beta$ is transcendental (for example $2^{\sqrt2} \notin \mathbb{Z}$). In the language of Corollary 1, $Q$ is "the generator is algebraic": true for $\beta$, and false for every twin $\log N/\log\alpha \notin \mathbb{Q}$ by the theorem itself. A second case is Gelfond's 1929 proof that $e^\pi$ is transcendental, which interpolates $e^{\pi z}$ on the full lattice $\mathbb{Z}[i]$. Both rest on a hypothesis that is missing here: the points and the values lie in a number field, where the lower bound for a non-zero element costs an amount linear in its size. Here $\pi$ is transcendental, so the cost is at least quadratic (Section 5), and the generator $\tau$ has no exact arithmetic property on record except through the tower chain.

## 8. Relation to the stop-list and the admissibility tests

- Item 13 names the decoy $\theta_0 = \log N_0/\log x$ for rational bases. Section 3 is the same decoy at base $\pi$, applied to functions instead of linear forms.
- Item 10 is Case C. Items 1 and 4 cover the purely algebraic reading (the value table is a semigroup character, which holds in every barrier model).
- Tests: Case A fails A2 (the twin has the true $\pi$) and A5 (the twin and base 2 are true instances). Case B fails A2 and A5 at the super-roots. Case C passes A1 and A2 in form and fails the count.

## 9. What would reopen the lens, and the weakest point of this kill

Reopening conditions, any one of which would change the count of Section 5:
1. A theorem for fields of finite transcendence type that admits a single frequency.
2. A measure of algebraic independence for $(\pi, \log\pi, \pi^\pi, {}^3\pi)$, or for a sub-tuple containing $\pi^\pi$.
3. A second frequency: a number $x$, not a rational multiple of $\log\pi$, with $e^{xy}$ in the tower field for two independent tower points $y$.

Weakest points, in my own words:
1. Case C is not a proof that no theorem exists. If the target is true there is no decoy in $\mathbb{C}$ for the full configuration, so only counts for known methods are possible. The claim "cannot exist" is proved for Cases A and B only.
2. The count in Section 5 is mine and has not been checked by a second reader. I was not allowed to open the files behind item 10, so the agreement with the quoted bound $4/3$ is a consistency check, not a verification.
3. "Growth theorem" is formalised here as a statement about an instance. Corollary 1 leaves two doors: the point-value link, treated in Cases B and C, and an exact Diophantine property of ${}^3\pi$ as a real number, which is not excluded by any argument here. It is set aside only because nothing of the kind is known.

## 10. Checks run and sources

Run on 2026-11-29: `pitower/.venv/bin/python pitower/curriculum_memory/round7_ideas/L3/fable_checks_L3.py` (about one second, exit 0, final line `ALL CHECKS PASSED`). Checks C1 to C9: types and thresholds; the height-3 twin gaps in interval arithmetic; the height-4 gap bound; the base-$e$ gap; super-root instances; the rank-2 integer-valued decoy; the $\mathbb{Z}[\pi]$-valued examples and Proposition 3; the half-lattice values; the exponent table. No other gate or test was run. No Lean was written.

Sources consulted through web search on 2026-11-29 (search results and abstracts; originals not opened):
- M. Waldschmidt, "Integer-valued functions, Hurwitz functions and related topics: a survey", arXiv:2002.01223 (Pólya, Hardy, Selberg, Pisot, Gelfond, Gramain, Masser).
- M. Waldschmidt, "Auxiliary functions in transcendence proofs", arXiv:0908.4024.
- R. M. Robinson, "Integer-valued entire functions" (threshold $\log\frac{3+\sqrt5}{2}$ on $\mathbb{Z}$).
- W. D. Brownawell, "Gelfond's method for algebraic independence", Trans. Amer. Math. Soc. 210 (1975), doi:10.1090/S0002-9947-1975-0382181-1.
- J.-P. Bézivin, Ann. Fac. Sci. Toulouse 23 (2014) 181 (statement of Gelfond's theorem on $q^n$); M. Welter, J. Théor. Nombres Bordeaux 17 (2005) 397.
- G. Pólya 1915 as cited in the brief, source 5.
