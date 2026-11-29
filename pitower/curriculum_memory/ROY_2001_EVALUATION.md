# T2.1b — Critical Mathematical Evaluation of Roy (2001) & Specialization to $(\ln r, r^r \ln r, \ln N)$

| Field | Value |
|---|---|
| Deliverable | `T2.1b` (Track II, Bronze), `pitower` Round 3 |
| Evidence class | `LLM-audited (unrefereed)` |
| Novelty tag | `routine` |
| External / human gate | `no` |
| Primary sources | D. Roy, *An arithmetic criterion for the values of the exponential function*, Acta Arith. **97** (2001), no. 2, 183–194; D. Roy, *Matrices whose entries are linear forms in logarithms*, J. Number Theory **41** (1992), 22–47; M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Grundlehren **326** (2000), Ch. 15 |

---

## 1. Statement of Roy's (2001) Criterion Equivalent to Schanuel's Conjecture

Let $\ell \ge 1$ be an integer, and let $\mathbf{x} = (x_1, \dots, x_\ell) \in \mathbb{C}^\ell$ with $\mathbf{y} = (e^{x_1}, \dots, e^{x_\ell}) \in (\mathbb{C}^\times)^\ell$. Schanuel's Conjecture at $\mathbf{x}$ asserts that if $x_1, \dots, x_\ell$ are $\mathbb{Q}$-linearly independent, then
$$\operatorname{trdeg}_{\mathbb{Q}} \mathbb{Q}(x_1, \dots, x_\ell, e^{x_1}, \dots, e^{x_\ell}) \ge \ell.$$

Roy (2001, Theorem 1.1 & Corollary 1.2) reformulates Schanuel's Conjecture into a **purely Diophantine small-value approximation criterion** involving derivations on $\mathbb{Q}[X_1, \dots, X_\ell, Y_1, \dots, Y_\ell]$ along the vector field
$$\mathcal{D} := \sum_{i=1}^\ell Y_i \Big( \frac{\partial}{\partial X_i} + Y_i \cdot 0 \Big) \quad \leadsto \quad D_{\text{exp}} := \sum_{i=1}^\ell \Big( \frac{\partial}{\partial X_i} + Y_i \frac{\partial}{\partial Y_i} \Big)$$
(encoding $\frac{d}{dz}(z) = 1$ and $\frac{d}{dz}(e^z) = e^z$, or in multi-directional form $D_i = \frac{\partial}{\partial X_i} + Y_i \frac{\partial}{\partial Y_i}$ for $1 \le i \le \ell$):

**Theorem (Roy 2001, Criterion Equivalent to Schanuel).** *Schanuel's Conjecture holds (globally over all $\ell \ge 1$) if and only if for every integer $\ell \ge 1$, every point $(\boldsymbol{\xi}, \boldsymbol{\eta}) \in \mathbb{C}^\ell \times (\mathbb{C}^\times)^\ell$ with $\xi_1, \dots, \xi_\ell$ $\mathbb{Q}$-linearly independent, and suitable scaling parameters $c_1 > c_0 > 0$: there does **not** exist an infinite sequence of non-zero integer polynomials $P_k \in \mathbb{Z}[\mathbf{X}, \mathbf{Y}]$ of bidegree $\le (D_{0,k}, D_{1,k})$ and logarithmic height $\le H_k$ simultaneously satisfying extremely high-order small-derivative bounds*
$$\max_{|\mathbf{m}| < T_k} \left| \frac{1}{\mathbf{m}!} (\mathbf{D}^{\mathbf{m}} P_k)(\boldsymbol{\xi}, \boldsymbol{\eta}) \right| \le \exp(-U_k)$$
*when $(\boldsymbol{\xi}, \boldsymbol{\eta})$ is forced to lie on an algebraic subvariety of $\mathbb{A}^\ell \times \mathbb{G}_m^\ell$ of dimension $< \ell$.*

More concretely:
- **Forward direction ($\text{Schanuel} \implies \text{Criterion}$):** Trivial once $\operatorname{trdeg}_{\mathbb{Q}} \mathbb{Q}(\boldsymbol{\xi}, e^{\boldsymbol{\xi}}) \ge \ell$, because no algebraic subvariety of dimension $< \ell$ defined over $\overline{\mathbb{Q}}$ can contain $(\boldsymbol{\xi}, e^{\boldsymbol{\xi}})$ when $\boldsymbol{\eta} = e^{\boldsymbol{\xi}}$.
- **Reverse direction ($\text{Criterion} \implies \text{Schanuel}$):** Suppose $(\mathbf{x}, e^{\mathbf{x}})$ violates Schanuel, so $\operatorname{trdeg}_{\mathbb{Q}} \mathbb{Q}(\mathbf{x}, e^{\mathbf{x}}) = d \le \ell - 1$. Using Siegel's Lemma on the coordinate ring of the $\overline{\mathbb{Q}}$-Zariski closure $V$ ($\dim V = d \le \ell - 1$) of $(\mathbf{x}, e^{\mathbf{x}}) \in \mathbb{A}^\ell \times \mathbb{G}_m^\ell$, together with Cauchy/Schwarz Taylor estimates on $f_k(z) := P_k(z x_1, \dots, z x_\ell, e^{z x_1}, \dots, e^{z x_\ell})$ at $z = 0, 1, \dots, S_k$, Roy constructs an infinite family of polynomials $P_k \in \mathbb{Z}[\mathbf{X}, \mathbf{Y}]$ (not vanishing identically on the tangent orbit if chosen minimal, or vanishing to high order along the 1-parameter subgroup $\varphi(z) = (z \mathbf{x}, e^{z \mathbf{x}})$) whose values and $D_{\text{exp}}$-derivatives at $(\mathbf{x}, e^{\mathbf{x}})$ are abnormally small.

---

## 2. Specialization to the Height-4 Rational Tower Triple $(\ln r, r^r \ln r, \ln N)$

Let $r = p/q > 1$ be a non-integer rational ($\gcd(p, q) = 1, q \ge 2$) and $N \ge 2$ an integer. Put:
$$\lambda_1 := \ln r, \qquad \alpha := r^r \in \overline{\mathbb{Q}} \setminus \mathbb{Q}, \qquad u := {}^3 r = r^\alpha \notin \overline{\mathbb{Q}}, \qquad \lambda_2 := \ln N.$$
By Round 3 Bronze theorem `T2.1a(iii)` (`PiTower.RationalTowers.t2_1a_iii`), the triple
$$\mathbf{x} = (x_1, x_2, x_3) := (\lambda_1,\ \alpha \lambda_1,\ \lambda_2)$$
is **unconditionally $\mathbb{Q}$-linearly independent** (with exponential image $\mathbf{y} = (e^{x_1}, e^{x_2}, e^{x_3}) = (r, u, N)$).

Now assume for contradiction that ${}^4 r = N$, which is equivalent to the single multiplicative relation
$$x_3 = u x_1 \qquad (\text{i.e., } \ln N = {}^3 r \cdot \ln r = e^{x_2} x_1).$$
Under ${}^4 r = N$, all six coordinates $(x_1, x_2, x_3, y_1, y_2, y_3) = (\lambda_1, \alpha\lambda_1, u\lambda_1, r, u, N)$ lie in the field $\mathbb{Q}(\alpha, \lambda_1, u)$, which is algebraic of degree $q$ over $\mathbb{Q}(\lambda_1, u)$ and therefore satisfies
$$\operatorname{trdeg}_{\mathbb{Q}} \mathbb{Q}(\mathbf{x}, \mathbf{y}) \le 2 < 3 = \ell.$$
Specifically, $(\mathbf{x}, \mathbf{y}) \in \mathbb{A}^3 \times \mathbb{G}_m^3$ lies on the explicit 2-dimensional $\overline{\mathbb{Q}}$-subvariety $V_{r,N} \subset \mathbb{A}^3 \times \mathbb{G}_m^3$ cut out by the four independent equations over $\mathbb{Q}(\alpha)$:
$$X_2 - \alpha X_1 = 0, \qquad X_3 - Y_2 X_1 = 0, \qquad Y_1 - r = 0, \qquad Y_3 - N = 0.$$

---

## 3. Exact Quantitative & Structural Obstructions Blocking Unconditional Resolution

When we attempt to turn Roy's (2001) construction at $\ell = 3$ on $V_{r,N}$ into an **unconditional** contradiction (proving ${}^4 r \ne N$), three concrete mathematical walls emerge:

### Obstruction 1 — 1-Parameter Analytic Subgroup Collapse ($z$-Ray vs. $\mathbb{A}^3 \times \mathbb{G}_m^3$)
Roy's Siegel-lemma step builds $P_k \in \mathbb{Z}[X_1, X_2, X_3, Y_1, Y_2, Y_3]$ so that the 1-variable analytic function
$$F_k(z) := P_k(z x_1,\ z x_2,\ z x_3,\ e^{z x_1},\ e^{z x_2},\ e^{z x_3})$$
has high-order zeros at $z = 0, 1, \dots, S_k - 1$ and is then extrapolated to $z = S_k$ (or differentiated at $z = 1$).
Look at what happens along the $z$-ray $\varphi(z) = (z \mathbf{x}, e^{z \mathbf{x}})$:
- At $z = 1$, the point $\varphi(1) = (\lambda_1, \alpha\lambda_1, u\lambda_1, r, u, N)$ satisfies $X_3 = Y_2 X_1$, $Y_1 = r$, $Y_3 = N$.
- **At $z = 2, 3, \dots, S_k$, the relation $X_3 = Y_2 X_1$ FAILS along $\varphi(z)$!** Indeed:
  $$X_3(\varphi(z)) = z u \lambda_1, \qquad Y_2(\varphi(z)) X_1(\varphi(z)) = e^{z \alpha \lambda_1} (z \lambda_1) = z u^z \lambda_1 \ne z u \lambda_1 \quad (z \ge 2).$$
Because $X_3 - Y_2 X_1 = 0$ is **not** a group-subvariety equation of $G = \mathbb{G}_a^3 \times \mathbb{G}_m^3$ (it mixes the additive coordinate $X_1$ multiplicatively with the multiplicative coordinate $Y_2$), the Zariski closure of the $\mathbb{Z}$-orbit $\{\varphi(s) : s \in \mathbb{Z}\}$ has **dimension $4$** ($\mathbb{G}_a^1 \times \mathbb{G}_m^3$, since $x_1, x_2, x_3$ are $\mathbb{Q}$-linearly independent so $e^{z x_1}, e^{z x_2}, e^{z x_3}$ are multiplicatively independent functions of $z$!).
- Consequently, $V_{r,N}$ is **only intersected by $\varphi(z)$ at $z = 1$** (and $z = 0$ fails $Y_1 = r$). One cannot evaluate algebraic relations of $V_{r,N}$ at $s = 2, 3, \dots, S_k$ to clear transcendental variables into $\overline{\mathbb{Q}}$!

### Obstruction 2 — Parameter Deficit in Siegel Exponent vs. Multiplicity Estimate ($\ell = 3, d = 2$)
Suppose instead we run Siegel's Lemma over the 2-transcendence-degree field $L = \mathbb{Q}(\alpha, \lambda_1, u)$ to force $F_k^{(t)}(s) = 0$ at $s = 1$ ONLY (Hermite/Baker style at $s = 0, 1$) or at $s \in \{0, 1, \dots, S-1\}$ by eliminating $(\lambda_1, u)$ algebraically:
1. At $s = 0$ and $s = 1$ only ($S = 2$): $F_k^{(t)}(0) \in \mathbb{Q}(\alpha)[x_1, x_2, x_3] = \mathbb{Q}(\alpha)[\lambda_1, u]$ and $F_k^{(t)}(1) \in \mathbb{Q}(\alpha)[\lambda_1, u]$. A polynomial $P$ of degree $\le D_0$ in $\mathbf{X}$ and $\le D_1$ in $\mathbf{Y}$ has $(D_0 + 1)^3 (D_1 + 1)^3$ coefficients, while vanishing to order $T$ at $z = 0$ and $z = 1$ requires vanishing of $2T$ bivariate polynomials in $(\lambda_1, u)$ of degrees $\le (D_0 + T,\ D_1 + T)$.
   - Number of monomial constraints in $(\lambda_1, u)$: $\asymp T \cdot (D_0 + T)(D_1 + T)$.
   - For $T \gg \max(D_0, D_1)$, the constraint count scales as **$T^3$**, matching or exceeding the parameter count $(D_0 + 1)^3 (D_1 + 1)^3$ whenever $T \gtrsim D_0 D_1$!
   - Meanwhile, Cauchy/Jensen Schwarz extrapolation on $|z| \le R$ yields only $2T \log R$ zeros against growth $\max_{|z|\le R} \log |F_k(z)| \asymp D_1 R$, while Liouville's inequality on a non-zero polynomial in $(\lambda_1, u)$ does **not** apply because $\lambda_1$ and $u$ are **not algebraic**!
2. If we restrict $P_k$ to depend **only** on variables whose values at $z = 1, \dots, S$ are algebraic — namely $(Y_1, Y_3) = (r^z, N^z)$ plus linear combinations killed at $z=1$ — we drop $X_1, X_2, X_3$ (additive factors) and $Y_2 = u^z$ (transcendental at $z = 1$), reducing to the $1\times 2$ multiplicative grid $(r^z, N^z)$ which is trivially dependent at $z=1$? No: $r$ and $N$ are multiplicatively independent rationals, and $(r^z, N^z) \in \mathbb{Q}^2$ for ALL $z \in \mathbb{Z}$ regardless of whether ${}^4 r = N$!
3. If we try a 2-row grid to absorb $u$: set $\mathbf{u} = (1, \alpha)$ or $(1, u)$ and $\mathbf{v} = (\lambda_1, \lambda_2) = (\lambda_1, u\lambda_1)$:
   - With $\mathbf{u} = (1, \alpha)$ and $\mathbf{v} = (\lambda_1, u\lambda_1)$: $e^{u_1 v_1} = r \in \mathbb{Q}$, $e^{u_2 v_1} = u \notin \overline{\mathbb{Q}}$ (already transcendental!), $e^{u_1 v_2} = N \in \mathbb{Z}$, $e^{u_2 v_2} = N^\alpha \notin \overline{\mathbb{Q}}$ — only **2** of the 4 entries are algebraic! Even the open Four Exponentials Conjecture requires all 4 entries to be algebraic, and Six Exponentials requires 6!

### Obstruction 3 — Provable Unordered Exponential-Field Barrier (`T4.1` Theorem 6)
Finally, Theorem 6 of [EXPONENTIAL_FIELD_BARRIER.md](EXPONENTIAL_FIELD_BARRIER.md) constructs an explicit countable ELA-field $(K_r, E)$ of characteristic $0$ with standard cyclic kernel satisfying **(LW)**, **(Baker)**, **(AIL)**, **(4E)**, **(6E)**, and Schanuel's conjecture $\mathrm{SC}_2$ for all pairs, in which ${}^4_\lambda r = N$, and in which the **only** minimal subspace with $\delta < 0$ is precisely the 3-dimensional span $\operatorname{span}_{\mathbb{Q}}(\lambda, r^r\lambda, \gamma\lambda)$ (`T2.2`).

Because Roy's (2001) equivalence theorem characterizes Schanuel's Conjecture **without** proving any new unconditional zero estimate or lower bound on small derivatives at $\ell = 3$, invoking Roy's criterion at $(\ln r, r^r\ln r, \ln N)$ is **strictly equivalent to assuming the unproved $\ell = 3$ Schanuel instance `T2.2`** (`PiTower.RationalTowers.t2_2`).

---

## 4. Summary Verdict for Track II & Round 4 Guidance

1. **Verdict on Roy (2001) for ${}^4 r \ne N$:** **Exact restatement of `T2.2` (zero unconditional leverage).** Roy's small-value criterion translates the geometric dimension drop $\operatorname{trdeg}_{\mathbb{Q}} \mathbb{Q}(\lambda_1, \alpha\lambda_1, \lambda_2, r, u, N) \le 2 < 3$ into the existence of small-derivative integer polynomials at the single point $z = 1$, without providing an unconditional lower bound (transcendence/zero-estimate side) capable of refuting those small values when two transcendental generators $(\lambda_1, u)$ remain present.
2. **Actionable Consequence for Search:** Any Round 4 attack on `T2.3a` / `T2.3b` (${}^4(22/7) \notin \mathbb{Z}$) MUST exploit properties of $(\mathbb{R}, <, \exp)$ that fail in the unordered barrier field $K_r$ — such as archimedean ordering coupled with $p$-adic valuations or Mourgues–Ressayre integer-part constraints (`purposes_round4.md` Track IV `R4.1b–c`).
