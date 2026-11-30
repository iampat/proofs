# Lens L3 (integer-valued functions): Generation B audit and resurrection report

- **Round / Phase:** Round 7, Phase C (Generation B — Family Rotation and Resurrection), Lens L3 (`Integer-valued functions`). Deliverable `R7.2`, bearing `crux`.
- **Author:** Gemini 4 Neon (`xhigh`).
- **Date:** `2026-11-30`.
- **Outcome:** `CONFIRMED_KILL`. No idea card survives admissibility tests A1 to A6 and quantitative exponent checks.
- **Audit verdict on `fable_kill_L3.md`:** `UPHELD WITH REFINEMENTS`. Cases A and B hold (with one minor scope tightening on Case B). Fable's unchecked Case C count ($\kappa(5) = 1.25$) is verified exact for a single derivative-free Laurent determinant, while non-Laurent auxiliary-function methods beat $1.25$ and $4/3$ (reaching $5/3$ and $11/6$) yet remain strictly below the threshold $2$ (and far below $5$).
- **Evidence class:** `LLM-audited (unrefereed)` for the analytical arguments; `certified computation` for interval checks and exact rational/symbolic checks reproduced by `genB_checks_L3.py`.

---

## 1. Plain-language summary

This Generation B review audits Claude Fable 5.2's Generation A kill of Lens L3 (`fable_kill_L3.md` and `fable_checks_L3.py`) and tests every door that kill left open. Running `fable_checks_L3.py` confirms all of its checks pass. Fable's Case A twin ($\theta_N = \log N / \log\pi$) and Case B super-root ring arguments are sound. Fable's unchecked Case C calculation ($\kappa(r) = 4r/(3r+1)$, giving $1.25$ at $r = 5$) is exact for a single derivative-free Laurent determinant and agrees with the repository's Lean-checked ceiling. However, Fable's summary remark that integer-valued methods are capped below $4/3$ understates what non-Laurent auxiliary constructions reach on the Case C lattice: confluent determinants reach $22/17$, Dirichlet small-value polynomials reach $17/12$, and Siegel–Philippon auxiliary polynomials reach $5/3$ (Schneider) and $11/6$ (Gel'fond). All of these still fall strictly short of $2$ (needed even for transcendence degree $2$) and far short of $5$ (needed to refute transcendence degree at most $4$).

Testing the open resurrection paths — non-Laurent 1-variable methods, multivariable exponential subgroups in $\mathbb{C}^n$, finite-order bilinear entire maps exploiting $u_0 u_1 = i u_2$, and Diophantine properties of ${}^3\pi$ — yields no mechanism that passes A1 to A6 and beats the required exponent. Lens L3 remains closed.

---

## 2. Adversarial audit of `fable_kill_L3.md` and `fable_checks_L3.py`

### 2.1 Execution and verification of `fable_checks_L3.py`

Running `/Users/ali/workspace/iampat/proofs/pitower/.venv/bin/python pitower/curriculum_memory/round7_ideas/L3/fable_checks_L3.py` exited with code `0` and printed `ALL CHECKS PASSED`. All nine sections (C1 through C9) reproduce the quoted constants in `fable_kill_L3.md`.

One minor precision note: C2 certifies the height-3 twin gaps in `mpmath.iv`, whereas C3 evaluates the height-4 gap bound in 90-digit floating-point `mp`. Check G1 of `genB_checks_L3.py` upgrades C3 to 100-digit `mpmath.iv` interval arithmetic and certifies the same bound $\log_{10}|\tau - \theta_N| \le -666262452970848504.317$.

### 2.2 Audit of Case A (Theorem 1, Corollary 1, Proposition 3)

- **Theorem 1 and Corollary 1:** Verified sound. Under $H(N)$ (${}^4\pi = N$), $\tau = \theta_N = \log N / \log\pi$ holds literally, so the function $\pi^z$, the point sets $\Gamma_2, \Gamma_4, \Gamma_5$, the value ring $\mathbb{Z}[\pi, \pi^\pi, \tau]$, and the value table coincide with the unconditionally existing twin instance $I_N$ built using the true $\pi$ and $e^{i\pi} = -1$. Consequently, any proof through a Case A growth theorem must supply a property $Q$ proved unconditionally for $\tau$ and false for $\theta_N$; Corollary 1 correctly splits all such $Q$ into (a) point-value arithmetic linkage (Cases B and C) and (b) an exact Diophantine property of $\tau$ as a real number.
- **Proposition 3 (Section 6):** Verified sound. For $u = \pi - 3$ and $s_n = \mathbf{1}_{n = k^2}$, $|\binom{z}{n}| \le \binom{|z|+n-1}{n}$ gives $|g(z)| \le (1 - u)^{-|z|}$ (type at most $-\log(1 - u) \approx 0.1527 < \log 2$), $g(m) \in \mathbb{Z}[\pi]$ has coefficients bounded by $\sum_{n=0}^m \binom{m}{n} 4^n = 5^m$, and the binomial transform preserves rational ordinary generating functions, so $g$ is not an exponential polynomial. Truncation at `nmax = 400` in C7 has tail below $10^{-250}$ at $R = 80$.

### 2.3 Audit of Case B (Theorem 2)

- **Theorem 2:** Verified sound. Every real fourth super-root $t_N$ (and bases $2$ and $3$) realizes the full tower chain $(z, t^z)$ mapping $\mathbb{N} + t\mathbb{N} + {}^2 t\mathbb{N} + {}^3 t\mathbb{N}$ into $\mathbb{Z}[t, {}^2 t, {}^3 t]$ with $t^{{}^3 t} = N$.
- **Scope tightening:** In Section 1 and Section 4, Fable accurately states that Case B is not violated unless a proof uses an arithmetic property of $\mathbb{Z}[\pi, \pi^\pi, {}^3\pi]$ that every super-root ring lacks. Section 9 compresses this slightly to stating that non-existence is proved for Cases A and B. Strictly, Theorem 2 proves non-existence for Case B theorems whose hypotheses do not separate $\mathbb{Z}[\pi, \pi^\pi, {}^3\pi]$ (or the type $\log\pi$) from every super-root ring $\mathbb{Z}[t_N, {}^2 t_N, {}^3 t_N]$. Adding $\log\pi$ explicitly alongside $\pi^\pi$ and ${}^3\pi$ makes the list complete: even $\log\pi \notin \mathbb{Q}$ is open, so no such separating arithmetic property is known.

### 2.4 Rigorous audit of Fable's unchecked Case C count (Section 5)

Fable flagged the Section 5 count as unchecked by a second reader and did not open the Round 4/5 files behind stop-list item 10. Checking it from first principles and against `DOUBLE_LOCK_LAURENT_TRANSCENDENCE.md` and `PiTower/Verified/LaurentAnisotropicCeiling.lean` yields five findings:

1. **Formula $\kappa(r) = 4r/(3r+1)$ confirmed exact for a single derivative-free Laurent determinant.** For $L = D_0 D_1$ functions $z^i e^{k\lambda z}$ ($i < D_0, k < D_1$) on $L \le S^r$ points $\sum n_j y_j$ ($0 \le n_j < S$), the determinant $\Delta$ (after clearing $\lambda^{\sum i}$) has degree $\asymp L(D_0 + D_1 S)$ and logarithmic height $\asymp L(D_0 \log S + D_1 S + \log L)$. Balancing $D_0 = D_1 S = \sqrt{LS} = L^{(r+1)/(2r)}$ gives size $T \asymp L^{(3r+1)/(2r)}$ (up to $\log L$) against Schwarz gain $\frac{r-1}{4r} L^2 \log L$, yielding $\kappa(r) = \frac{4r}{3r+1}$ and $\kappa(5) = \frac{5}{4} = 1.25$. This matches the Lean-checked theorem `laurent_single_det_exponent_no_deriv_le` in `PiTower/Verified/LaurentAnisotropicCeiling.lean`.
2. **Minor slack in the Schwarz growth term $O(L U E)$.** Fable writes $\log|\Delta| \le -\frac{1}{2} L^2 \log E + O(L U E)$ with $U = D_0 \log S + D_1 S$. In Laurent's interpolation determinant lemma (`laurent_interpolation_determinant_hadamard_bound`), the polynomial factors $z^i$ contribute $\frac{1}{2} L D_0 \log(E S)$ (logarithmic in $E$, not linear in $E$), while the exponential factors contribute $O(L D_1 S E)$. Tightening this raises the dilation parameter to $E^* \asymp D_0 / S$ (requiring $D_0 > c S$), but because $D_0$ remains in the polynomial size $T$ and $D_0 D_1 = L$, the asymptotic gain exponent $\kappa(r) = 4r/(3r+1)$ is unchanged.
3. **Critique of the line 16 summary cap ($< 4/3$): non-Laurent methods beat $1.25$ and $4/3$, reaching $11/6 < 2$.** Fable's Section 1 summary writes that the methods of the integer-valued literature gain an exponent below $4/3$ (though Section 5 quotes $2r/(r+1)$ and $(2r+1)/(r+1)$ from the brief). In fact, moving beyond a single derivative-free Laurent determinant raises the exponent on Case C strictly above $1.25$ and above $4/3$, as verified by exact rational linear programming in `genB_checks_L3.py` (check G2):

| Method on Case C ($1 \times r$ lattice) | Closed form | $r = 1$ (HL) | $r = 2$ (GS) | $r = 4$ | $r = 5$ | Limit ($r \to \infty$) | Needed ($\operatorname{trdeg} \ge 2$ / $\ge 5$) |
|---|---|---|---|---|---|---|---|
| Single Laurent det ($T = 1$, Fable's count) | $\frac{4r}{3r+1}$ | $1$ | $8/7$ | $16/13 \approx 1.2308$ | $5/4 = 1.2500$ | $4/3$ | $> 2$ / $> 5$ |
| Confluent Laurent det ($T = L^\theta$) | $\frac{4r+2}{3r+2}$ | $6/5$ | $5/4$ | $9/7 \approx 1.2857$ | $22/17 \approx 1.2941$ | $4/3$ | $> 2$ / $> 5$ |
| Dirichlet box at $0$ ($k = 1$, no deriv) | $\frac{3r+1}{2(r+1)}$ | $1$ | $7/6$ | $13/10 = 1.3000$ | $4/3 \approx 1.3333$ | $3/2$ | $> 2$ / $> 5$ |
| Dirichlet box at $0$ ($k = 1$, with deriv) | $\frac{3r+2}{2(r+1)}$ | $5/4$ | $4/3$ | $7/5 = 1.4000$ | $17/12 \approx 1.4167$ | $3/2$ | $> 2$ / $> 5$ |
| Siegel/Schneider auxiliary + Philippon (no deriv) | $\frac{2r}{r+1}$ | $1$ | $4/3$ | $8/5 = 1.6000$ | $5/3 \approx 1.6667$ | $2$ | $> 2$ / $> 5$ |
| Siegel/Gel'fond auxiliary + Philippon (with deriv) | $\frac{2r+1}{r+1}$ | $3/2$ | $5/3$ | $9/5 = 1.8000$ | $11/6 \approx 1.8333$ | $2$ | $> 2$ / $> 5$ |

   Every method in the table passes calibration at $r = 1$ (no-derivative methods give $1$, no theorem; derivative methods exceed $1$, recovering Hermite–Lindemann) and at $r = 2$ (all exceed $1$, recovering Gel'fond–Schneider). The auxiliary-polynomial methods beat Fable's $1.25$ because Siegel's lemma avoids summing row sizes over $L$ determinant rows; Bost's Arakelov slope inequality reformulates the same evaluation map and gives the same asymptotic exponents. Nonetheless, Fable's negative conclusion holds: every 1-variable exponent remains strictly below $2$ for all finite $r$ (`schneiderTowerExponent_lt_two` in `LaurentAnisotropicCeiling.lean`), whereas contradicting even $\operatorname{trdeg} = 1$ requires exponent above $2$, and contradicting $\operatorname{trdeg} \le 4$ requires exponent above $5$.

4. **Rank $r = 4$ vs $r = 5$ nuance.** Unconditionally, only $\operatorname{rank}_{\mathbb{Q}} \Sigma \ge 4$ is proved (`coupled_pi_tower_logs_finrank_ge_four`); $r = 5$ is equivalent to $\mathbb{Q}$-linear independence of $1, \pi, \pi^\pi, {}^3\pi$, which is open. If $r = 4$, then $\operatorname{trdeg} K \le 3$ under $H(N)$, so the required exponent drops from $> 5$ to $> 4$, while the available exponents also drop ($16/13$ to $9/5$, still strictly below $2 < 4$).
5. **Citation-independent verification of Fable's finite-transcendence-type remark (line 98).** Fable quotes $2\tau(M+N) \le MN + M$ for Brownawell (1975) from a search snippet. Even after Philippon (1986) removes the factor of $2$ and even with the additive coordinate $z$ included, the condition becomes $\tau < \frac{(M+1)N + M}{M + N}$. Because Dirichlet's box principle forces transcendence type $\tau \ge 2$ for every transcendental number, and $\frac{(M+1)N + M}{M + N} < 2$ whenever $M = 1$ or $N = 1$, no finite-transcendence-type theorem can fire on a single frequency or single point.

---

## 3. Resurrection hunt: testing the doors left open

We explicitly tested four resurrection candidates corresponding to the open doors in `fable_kill_L3.md` Section 9 and the round brief.

### 3.1 Door 1: Anisotropic degree-height balancing and Case C divided-difference LCM

**Question:** Can separating degree $D(\alpha)$ and logarithmic height $H(\alpha)$ (rather than combining them into $T = D + H$) in a Siegel/Gel'fond auxiliary polynomial — or exploiting the algebraic relation $u_0 u_1 = i u_2$ in Case C divided differences — beat the $\operatorname{trdeg} = 1$ bilinear floor $D(\alpha) H(\alpha)$?

- **Anisotropic bilinear obstruction (proved, verified in check G3):** Consider any auxiliary polynomial $F(w) = \sum_{i < D_0, k < D_1} p_{i,k}(\theta) w^i e^{kw}$ over $\mathbb{Z}[\theta]$ vanishing to order $T_0$ on $\Sigma(S_0)$ and evaluated to obtain a nonzero value $\alpha = F^{(t)}(\zeta)$ ($t < T_1$, $\zeta \in \Sigma(S_1)$) via the zero estimate $T_1 S_1^r \ge D_0 D_1$. Even on the $\mathbb{Z}$-valued sublattice $\Gamma_{\mathbb{Z}} = \mathbb{N}\tau + \mathbb{Z}(i\pi/\lambda)$ where $e^{kw} = \pm N^{k n_4} \in \mathbb{Z}$ contributes degree $0$, we still have $D(\alpha) \ge D_0$ and $H(\alpha) \ge c(D_1 S_1 + T_1 \log D_0)$, while the Schwarz gain is at most $D_0 D_1 \log(D_0 / S_1)$ (requiring $D_0 > S_1$). Taking the weighted geometric mean of $D(\alpha) H(\alpha) / (D_0 D_1) \ge c S_1$ and $D(\alpha) H(\alpha) / (D_0 D_1) \ge c (D_0 / S_1^r) \log D_0$ gives, for every choice of $(D_0, D_1, S_1, T_1)$ regardless of aspect ratio,
  $$\frac{D(\alpha)\, H(\alpha)}{D_0 D_1 \log(D_0 / S_1)} \ge c\, \frac{D_0^{1/(r+1)}}{(\log D_0)^{r/(r+1)}} \to +\infty.$$
  On the transpose $(1, m, 1)$ ($m$ exponentials at multiples of $\log\pi$), $D(\alpha) \ge D_0 + D_1 S_1$ and $H(\alpha) \ge D_0 + T_1$ with $T_1 S_1 \ge D_0 D_1^m$ similarly yield $D(\alpha) H(\alpha) / (D_0 D_1^m) \ge \max(D_1, D_0 / D_1^m) \ge D_0^{1/(m+1)} \gg \log(D_0 D_1^{m-1}) \ge \log E$. Thus no anisotropic parameter choice escapes the ceiling.
- **Case C divided-difference LCM with $u_0 u_1 = i u_2$ (proved, verified in check G6):** On a 5D box $[0, M)^5$ of $L = M^5$ nodes in $\Sigma$, a difference vector $\mathbf{v} \cdot \mathbf{u} = v_0 i\pi + \lambda(v_1 + v_2\pi + v_3\pi^\pi + v_4\tau)$ factors in $\mathbb{Z}[i][\pi, \lambda, \pi^\pi, \tau]$ only along the codimension-1 slice $v_0 = 0$ (common factor $\lambda$) or the codimension-3 slice $v_1 = v_3 = v_4 = 0$ (common factor $\pi$). Every remaining primitive difference is linear in $\lambda$ with coprime coefficients and is therefore irreducible. Counting multiplicities gives the exact closed form $(M-1)(2M-1)((2M-1)^3 - 1) \sim 16 L$, forcing $\log|D_{\text{irred}}| \ge \frac{16}{5} L\log L + O(L)$ against Cauchy decay $-L\log L$, so cleared divided differences diverge at rate at least $\exp(+2.2 L\log L)$.

### 3.2 Door 2: Multivariable exponential subgroups $\mathbb{C}^n \to \mathbb{G}_a^{d_0} \times \mathbb{G}_m^{d_1}$ of rank $n \ge 2$

`DOUBLE_LOCK_LAURENT_TRANSCENDENCE.md` Section 4 left multivariable statements (matrices $M = (\langle x_i, y_j \rangle)$ of $\mathbb{C}$-rank $n \ge 2$ with entries in $\Sigma_{\mathbb{Q}}$) unaudited. We audited them directly (check G4):

1. **Exact multivariable exponent LP:** For an $n$-parameter subgroup $\mathbb{C}^n \to \mathbb{G}_a^{d_0} \times \mathbb{G}_m^{d_1}$ with $d_0 \le n$ (any additional additive linear forms over $\mathbb{C}$ collapse into the coefficient ring without increasing the analytic dimension $n$ of the function space) and a rank-$\ell$ subgroup $Y \subset \mathbb{C}^n$, maximizing the $n$-variable Schwarz exponent $\eta = (d_0 \lambda_0 + d_1 \lambda_1)/n$ subject to $\lambda_0 \le 1$, $\lambda_1 + \rho \le 1$, $\theta \le 1$, and zero estimate $d_0 \lambda_0 + d_1 \lambda_1 \le n\theta + \ell\rho$ yields
   $$\eta_S = \frac{(d_0 + d_1)\ell}{n(d_1 + \ell)}, \qquad \eta_G = \frac{(d_0 + d_1)\ell + n d_1}{n(d_1 + \ell)} = 1 + \frac{d_1 \ell}{n(d_1 + \ell)} \ \ (\text{at } d_0 = n).$$
2. **Universal rank ceiling across every dimension $n \ge 1$ (proved):** Because $\operatorname{rank}_{\mathbb{C}}(M) = n$, pick $n$ columns $y_1, \dots, y_n \in Y$ forming a $\mathbb{C}$-basis of $\mathbb{C}^n$. The $\mathbb{Q}$-linear map $x \mapsto (\langle x, y_1 \rangle, \dots, \langle x, y_n \rangle)$ injects $X = \operatorname{span}_{\mathbb{Q}}\{x_1, \dots, x_{d_1}\}$ into $\Sigma_{\mathbb{Q}}^n$, so $d_1 \le n r$ where $r = \dim_{\mathbb{Q}} \Sigma_{\mathbb{Q}}$. Symmetrically $\ell \le n r$. Substituting $d_1, \ell \le n r$ yields, for every dimension $n \ge 1$ and every matrix $M \in M_{d_1 \times \ell}(\Sigma_{\mathbb{Q}})$,
   $$\eta_S \le \frac{r + 1}{2}, \qquad \eta_G \le 1 + \frac{r}{2}.$$
   At $r = 5$, $\eta_G \le 3.5 < 5$ (needed to refute $\operatorname{trdeg} \le 4$); at $r = 4$, $\eta_G \le 3.0 < 4$ (needed to refute $\operatorname{trdeg} \le 3$). In fact $1 + r/2 < r$ for every $r \ge 3$, so no multivariable exponential subgroup in any dimension reaches the zero-defect Schanuel threshold $r$ needed to escape Lock 1. Moreover, saturating $d_1 = \ell = nr$ forces $X \cong \Sigma_{\mathbb{Q}}^n \cong Y$, which forces $(M_0^{-1})_{1,1} \Sigma_{\mathbb{Q}} \cdot \Sigma_{\mathbb{Q}} \subseteq \Sigma_{\mathbb{Q}}$, making a scaled copy of $\Sigma_{\mathbb{Q}}$ a finite-dimensional $\mathbb{Q}$-algebra and contradicting transcendence of $\pi = u_2 / u_1$.
3. **Rank-2 free-tower matrix obstruction over $V = \mathbb{Q}(ip) \oplus l W$:** Writing $M = ip\, Q + l\, \mathbb{A}$ ($Q \in M_{d_1 \times \ell}(\mathbb{Q})$, $\mathbb{A} \in M_{d_1 \times \ell}(W)$) of rank $2$, the $l^0$- and $l^3$-terms of $3 \times 3$ minors force $\operatorname{rank}_{\mathbb{Q}}(Q) \le 2$ and $\operatorname{rank}(\mathbb{A}) \le 2$.
   - If $\operatorname{rank}_{\mathbb{Q}}(Q) = 2$ (normalized to $Q = I_2 \oplus 0$), $l^1$-terms kill $A_{ij}$ for $i, j \ge 3$, $l^2$-terms force $A_{1j} A_{i1} + A_{2j} A_{i2} = 0$, and Theorem 3.1 of `DOUBLE_LOCK_LAURENT_TRANSCENDENCE.md` forces either $d_1, \ell \le 3$ ($\eta_G \le 7/4 < 2$) or a block lower-triangular 1D subspace collapse ($A_{i2} = A_{1j} = A_{12} = 0$, checked symbolically in G4).
   - If $\operatorname{rank}_{\mathbb{Q}}(Q) = 1$ ($Q_{11} = 1$), $l^2$-terms force $\mathbb{A}_{2..d_1, 2..\ell}$ to have rank $\le 1$; applying Theorem 3.1 twice forces either $d_1 \le 3, \ell \le 2$ (or symmetric, $\eta_G < 2$) or a 1D subspace collapse (checked symbolically in G4).
   - If $Q = 0$, the stable $3 \times 3$ skew-symmetric matrix over $W$ has column space of $\mathbb{Q}$-dimension exactly $3$ in $W^3$ (verified in G4), giving $\eta_G = 7/4 = 1.75 < 2$.

   Thus the coupling relation $u_0 u_1 = i u_2$ generates no stable rank-2 grid exceeding exponent $2$, and no higher-rank multivariable grid can exceed $3.5 < 5$.

### 3.3 Door 3: Finite-order nonlinear multivariable entire maps exploiting $u_0 u_1 = i u_2$

**Candidate:** Define the order-2 entire map $\Phi(z_0, z_1) = (z_0, z_1, e^{z_0}, e^{z_1}, e^{-i z_0 z_1})$ on $\mathbb{C}^2$, and its 4-variable tower lift
$$\Phi_4(z_0, z_1, y_2, y_3) = \big(z_0, z_1, y_2, y_3,\ e^{z_0},\ e^{z_1},\ e^{-i z_0 z_1},\ e^{z_1 y_2},\ e^{z_1 y_3}\big).$$
Evaluated at $(a i\pi,\ b\log\pi,\ c\pi^\pi,\ d{}^3\pi)$ ($a \in \mathbb{Z}$, $b, c, d \in \mathbb{N}$), $\Phi_4$ outputs $((-1)^a, \pi^b, (\pi^\pi)^{ab}, ({}^3\pi)^{bc}, N^{bd})$ under $H(N)$.

- **Admissibility and calibration (A1 to A6):** It passes A1 (complex Schwarz lemma), A2 and A5 (at every super-root $t_N$ and at bases $2$ and $3$, choosing $z_0 = i t_N$ breaks $e^{z_0} = -1$ while choosing $z_0 = i\pi$ breaks $e^{-i z_0 z_1} = t_N^{t_N}$; verified numerically in check G5), A3 (finite order $2$), and A4 (the quadratic exponent $-i z_0 z_1$ leaves commutative linear algebraic groups $\mathbb{G}_a^{d_0} \times \mathbb{G}_m^{d_1}$). It also calibrates cleanly on $e^\pi$: restricting $\Phi$ to $(a i\pi, b \cdot 1)$ gives $((-1)^a, e^b, (e^\pi)^{ab})$ with Schwarz exponent $3/2 > 1$ (proving $e^\pi \notin \overline{\mathbb{Q}}$) and $< 2$ (correctly failing to prove algebraic independence of $\pi$ and $e^\pi$).
- **Exact quantitative kill (hyperbolic-cross vanishing cap, verified in check G5):** Keeping value degree and height bounded by $N$ forces $b a \le N$, $b c \le N$, and $b d \le N$, confining the point set to the hyperbolic cross $S_N = \{(a, b, c, d) \in \mathbb{Z}_{\ge 1}^4 : \max(ba, bc, bd) \le N\}$. For $B = \lfloor\sqrt{3N}\rfloor$, every point of $S_N$ satisfies either $1 \le b \le B$ or $3 \le a + c + d \le \lfloor 3N/B \rfloor$. Hence the explicit polynomial
  $$Q_B(z_0, z_1, y_2, y_3) = \prod_{k=1}^{B} (z_1 - k\log\pi) \cdot \prod_{s=3}^{\lfloor 3N/B \rfloor} \left(\frac{z_0}{i\pi} + \frac{y_2}{\pi^\pi} + \frac{y_3}{{}^3\pi} - s\right)$$
  vanishes identically on $S_N$ with total degree at most $2\sqrt{3N}$ (verified on all points of $S_N$ for $N = 10, 20, 40$ in check G5). Therefore $\omega_T(S_N) \le 2\sqrt{3}\, T \sqrt{N} \le O(N^{3/2})$ for $T \le N$, capping the multivariable Schwarz exponent at $3/2 < 2 \ll 5$ on both product grids and hyperbolic crosses (and equally under anisotropic rescalings $(E_0, E_1)$).
- **Borel/Laplace transforms of $T_4(s)$:** The ordinary generating function $\sum t_{4,m} z^m$ has convergence radius $0$ because $T_4(s)$ has infinite order ($t_{4,m}/m! \approx (\log\log m)^{-m}$); dividing by $(m!)^2$ restores finite order $1$ but breaks the evaluation identity at $s = \log\pi$, leaving no known algebraic value under $H(N)$.

### 3.4 Door 4: Exact Diophantine or analytic properties of ${}^3\pi$

Fable's Corollary 1 left open an exact Diophantine property $Q$ proved unconditionally for ${}^3\pi$ and false for $\theta_N = \log N / \log\pi$. Three obstructions close this door with current knowledge:

1. **No unconditional Diophantine input exists for ${}^3\pi$.** Beyond the digit-certified fact ${}^3\pi \notin \mathbb{Z}$, neither irrationality nor transcendence nor any continued-fraction bound is known for ${}^3\pi$ (or for $\pi^\pi$ or $\log\pi$).
2. **Mahler–Waldschmidt measure on $\pi$ gives only a sub-Liouville bound for $\theta_N$.** Writing $|\theta_N - p/q| \asymp |\pi^p - N^q| / (q N^q)$ and applying a transcendence measure for $\pi$ to $P(X) = X^p - N^q$ (degree $p \asymp q\theta_N$, log-height $q\log N \asymp p$) gives $|\theta_N - p/q| \ge \exp(-C q^2 \theta_N^2 \log^2(q\theta_N))$, which rules out only ultra-Liouville rational approximations — a condition ${}^3\pi$ is not expected to violate (and not provably violated).
3. **Negative controls kill generic Diophantine hypotheses (check G6).** Both $(e, \log 2)$ and $(2, \log_2 3)$ have proved finite irrationality measures for the exponent (Rukhadze/Marcovecchio for $\log 2$, Baker for $\log_2 3$), yet $e^{\log 2} = 2 \in \mathbb{Z}$ and $2^{\log_2 3} = 3 \in \mathbb{Z}$. Hence a good Diophantine approximation property of ${}^3\pi$ cannot contradict $\pi^{{}^3\pi} \in \mathbb{Z}$; any separating property $Q$ would have to assert an exact algebraic or structural relation between ${}^3\pi$ and $\pi$ that is incompatible with $\log N / \log\pi$, which returns to Case B or Case C.

---

## 4. Controls summary (A1 to A6)

| Candidate tested | A1 ($\mathbb{C}$ analysis) | A2 (exact $\pi$) | A3 (finite order) | A4 (outside alg. groups) | A5 (bases 2, 3, $t_N$) | A6 (${}^3\pi$, ${}^4 e$) | Quantitative outcome |
|---|---|---|---|---|---|---|---|
| 1D non-Laurent auxiliary polynomials on Case C | Pass | Pass (via $i\pi$) | Pass (order $1$) | Fails (1D $\mathbb{G}_a \times \mathbb{G}_m$) | Pass at $t_N$ | Consistent | Killed: max exponent $11/6 < 2 \ll 5$; bilinear $D\cdot H$ diverges |
| 5D Case C divided differences with $u_0 u_1 = i u_2$ | Pass | Pass | Pass | Pass | Pass | Consistent | Killed: exact irred. multiplicity $\sim 16 L$, diverges as $\exp(+2.2 L\log L)$ |
| Multivariable subgroups $\mathbb{C}^n \to \mathbb{G}_a^{d_0}\times\mathbb{G}_m^{d_1}$ ($n \ge 2$) | Pass | Pass | Pass (order $1$) | Fails (linear alg. group) | Pass at $t_N$ | Consistent | Killed: universal cap $\eta_G \le 1 + r/2 = 3.5 < 5$; rank-2 free-tower collapse |
| Order-2 bilinear map $\Phi / \Phi_4$ | Pass | Pass (separates $t_N$) | Pass (order $2$) | Pass | Pass (bases 2, 3, $t_2, t_3, t_{10}, t_{65536}$) | Consistent (calibrates on $e^\pi$) | Killed: hyperbolic-cross $\omega_T(S_N) \le O(N^{3/2})$, exponent $3/2 < 2 \ll 5$ |
| Diophantine property of ${}^3\pi$ vs $\theta_N$ | N/A | Depends on $Q$ | Pass | Pass | Fails generic measure at $(e, \log 2), (2, \log_2 3)$ | Consistent | Killed: no separating $Q$ is known for ${}^3\pi$ |

---

## 5. Minimal breakthrough required to resurrect Lens L3

Because every 1-variable method on $\Sigma$ is capped strictly below exponent $2$, every multivariable exponential-subgroup method in $\mathbb{C}^n$ is capped at $1 + r/2 = 3.5$, and the order-2 bilinear coupling $\Phi_4$ is capped at $3/2$, resurrecting Lens L3 requires a breakthrough strictly outside all of those mechanisms. Specifically, at least one of the following would have to be achieved:

1. **A genuine finite-order functional relation linking $e^{i\pi} = -1$ and the height-4 tower across a non-degenerate grid:** an entire function (or finite-order map on $\mathbb{C}^n$) whose special points under ${}^4\pi = N$ do not lie on a low-degree hypersurface or hyperbolic cross, giving Waldschmidt vanishing exponent strictly exceeding $5$ (or strictly exceeding $4$ if $\operatorname{rank}_{\mathbb{Q}}\Sigma = 4$) against value degree and height $N$, while failing at every super-root $t_N$.
2. **A new elimination / algebraic-independence lower bound beating Dirichlet's $N^{t+1}$ floor for the specific tower field $K = \mathbb{Q}(i, \pi, \log\pi, \pi^\pi, {}^3\pi)$:** an explicit structural obstruction showing that a non-zero element of $\mathbb{Z}[\pi, \log\pi, \pi^\pi, {}^3\pi]$ of size $N$ produced by a Case C auxiliary construction cannot approach $0$ faster than $\exp(-c N^{\eta})$ for some $\eta < 11/6$ (for 1D Case C) or $\eta < 3/2$ (for $\Phi_4$). Note that by Dirichlet's box principle, such a bound cannot hold for all polynomials of size $N$ in $K$; it would have to exploit a rigid Diophantine or modular/arithmetic constraint specific to the evaluated auxiliary values (analogous to how Nesterenko's modular ring $(P, Q, R)$ replaces an arbitrary transcendence-degree-3 ring with a closed differential algebra of height-controlled Taylor series).
3. **A second independent frequency inside $\Sigma_{\mathbb{Q}}$ (or a proved algebraic dependence reducing $\operatorname{trdeg} K$):** an unconditional proof that $\operatorname{trdeg}_{\mathbb{Q}} K \le 1$ (contradicted by a $2 \times 2$ grid if one existed) or an explicit nonzero $x \notin \mathbb{Q}\log\pi$ with $e^{xy} \in K$ for multiple $\mathbb{Q}$-independent $y \in \Sigma_{\mathbb{Q}}$ (which Corollary 3.2 of `DOUBLE_LOCK_LAURENT_TRANSCENDENCE.md` shows would itself imply $\operatorname{trdeg}_{\mathbb{Q}} K \le 3$, contrary to Schanuel's conjecture).

In the absence of any of (1)–(3), Lens L3 is confirmed closed.

---

## 6. Checks run and sources

- Executed `fable_checks_L3.py`: `/Users/ali/workspace/iampat/proofs/pitower/.venv/bin/python pitower/curriculum_memory/round7_ideas/L3/fable_checks_L3.py` (exit `0`, `ALL CHECKS PASSED`).
- Executed `genB_checks_L3.py`: `/Users/ali/workspace/iampat/proofs/pitower/.venv/bin/python pitower/curriculum_memory/round7_ideas/L3/genB_checks_L3.py` (exit `0`, `ALL GEN-B L3 CHECKS PASSED`), verifying G1 (100-digit `mpmath.iv` interval upgrade of C3), G2 (exact rational LP vs closed forms across six 1D Case C methods), G3 (anisotropic bilinear $D(\alpha) H(\alpha)$ obstruction for $(1, 1, r)$ and $(1, m, 1)$), G4 (multivariable LP, universal ceiling $1 + r/2$, and SymPy verification of rank-2 free-tower collapses), G5 (super-root separation for $\Phi / \Phi_4$, $e^\pi$ calibration, and exact hyperbolic-cross vanishing-degree verification for $N = 10, 20, 40$), and G6 (exact 5D irreducible LCM multiplicity $(M-1)(2M-1)((2M-1)^3 - 1)$ and Diophantine controls).
- Cross-checked against repository artifacts `pitower/curriculum_memory/DOUBLE_LOCK_LAURENT_TRANSCENDENCE.md`, `pitower/formal_lean/PiTower/Verified/LaurentAnisotropicCeiling.lean`, `pitower/formal_lean/PiTower/Verified/LaurentCellAndNoGrid.lean`, `pitower/curriculum_memory/ROUND7_CRUX_BRIEF.md`, and `pitower/curriculum_memory/round7_ideas/L3/fable_kill_L3.md`.
- No existing files were modified, no Lean files were added or edited, and no subagents were spawned.
