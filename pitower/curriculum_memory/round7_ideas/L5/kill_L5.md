# Round 7 Phase A — Kill of Lens L5: Trees and the Arithmetic Point (Form F7)

- **Lens:** L5 — Trees and the arithmetic point (Form F7; `pitower/purposes_round7.md` Section 7).
- **Outcome:** `KILL`.
- **Author:** Gemini 4 Neon (`xhigh`), blind Generation A session.
- **Date:** `2026-11-30`.
- **Bearing:** `crux` (written kill of a Round 7 lens, deliverable `R7.2`).
- **Distance before and after:** unchanged. Weakest kernel-checked hypothesis implying ${}^4\pi \notin \mathbb{Z}$ remains Schanuel's conjecture at $(i\pi, \log\pi, \pi\log\pi, \pi^\pi\log\pi, {}^3\pi\log\pi)$ together with $\mathbb{Q}$-linear independence of $1, \pi, {}^2\pi, {}^3\pi$ (Round 2).
- **Evidence class:** `LLM-audited (unrefereed)` for the all-$m$, all-$p$, and all-coordinate-change proofs; `numerical` (exact `fractions.Fraction`, `sympy`, and working-precision `mpmath` checks using read-only `tree_counts` from `pitower/prm_search/round7_controls.py`) for the finite-range verifications in Section 5. No Lean code was written and no CI gates were run.

---

## 1. Summary of the Kill

Lens L5 asks whether the integer tree-counting expansion at the arithmetic point $s = 0$ ($x = 1$),
$$T_0(s) = s, \qquad T_k(s) = s \exp(T_{k-1}(s)) = s \cdot {}^k(e^s) = \sum_{m \ge 1} t_{k,m} \frac{s^m}{m!}, \qquad {}^k(e^s) = \sum_{n \ge 0} F_{k-1}(n) \frac{s^n}{n!}$$
(with $F_{k-1}(n) = t_{k,n+1}/(n+1)$), supports a mechanism separating ${}^4\pi$ from the super-roots $t_N$ and barrier models via:
1. $p$-adic or Hurwitz-series congruences of $t_{k,m}$ and $F_{k-1}(n)$;
2. a shared arithmetic point (or coordinate change) coupling $\{T_k(s)\}$ with the Euler phase $e^{i e^s}$; or
3. a normalization or transform (Borel, Laplace, Lambert-$W$ / compositional inversion, or coordinate change) removing the $1/m!$ factorial denominators while keeping the link to $s = \log\pi$.

All three objects are obstructed unconditionally:
- **Arithmetic of $t_{k,m}$ and $F_{k-1}(n)$ (Section 2).** Every difference $e_{h,m} = t_{h,m} - t_{h-1,m}$ is divisible by $h!$ (exact $\gcd$ over $m$ equals $h!$), so $(k+1)! \mid (m^{m-1} - t_{k,m})$ for all $k \ge 0$ and $m \ge 1$. Combined with a characteristic-$p$ Hurwitz filtration, this proves that Phase 0's empirical observations for $p = 2, 3$ ($k = 2, 3, 4$) and $p = 5$ ($k = 3, 4$) are general theorems for all $m \ge 1$ ($p \mid t_{k,m} \iff p \mid m$ holds for all $m \ge 1$ whenever $p = 2, k \ge 1$ or odd $p \ge 3, k \ge p - 2$, and fails at $k = p - 3, m = p - 1$ by Wilson's theorem). These properties belong to the function $T_4$ alone; they hold identically at bases $2, 3$, every super-root $t_N$, ${}^3\pi$, ${}^4 e$, and every barrier model, failing tests A2 and A5.
- **Shared arithmetic points and coupling with $e^{i e^s}$ (Section 3).** By Lindemann–Weierstrass, no point $s_* \in \mathbb{C}$ makes both $e^{s_*}$ and $e^{i e^{s_*}}$ algebraic, and $s_* = 0$ is the unique point in $\mathbb{C}$ where the five tower functions are algebraic. At $s = 0$, every polynomial $P \in \overline{\mathbb{Q}}[X_1, \dots, X_6]$ in $(s, e^s, {}^2(e^s), {}^3(e^s), {}^4(e^s), e^{i e^s})$ vanishing to order $T$ decouples unconditionally across powers of $e^{i e^s}$ into pure tower polynomials $P_j$ that each vanish to order $T$ at $s = 0$ independently, erasing $e^{i\pi} = -1$ and failing A2 and A5. Replacing $e^{i e^s}$ by $E_0(s) = e^{i(e^s - 1)}$ restores $\mathbb{Z}[i]$-coupling at $s = 0$ but shifts the value at $s = \log\pi$ to $-e^{-i}$, raising the value-field transcendence degree to at most $5$, identical to every super-root $t_N$. Under Schanuel's conjecture, no point $s_* \ne 0$ in $\mathbb{C}$ has value-field transcendence degree at most $1$.
- **Factorial denominators and transforms (Section 4).** By Hadamard's order formula, infinite order ($\rho = \infty$) is equivalent to $\limsup_{m \to \infty} (\log t_{k,m})/(m \log m) = 1$: even in the Hurwitz basis where no denominators are cleared, the integer coefficients $t_{k,m}$ carry factorial-scale growth. For every number field $K$ and every formal coordinate change $s = \psi(u) \in u K[[u]]$ with $\psi'(0) \ne 0$, an elementary $p$-adic obstruction proves that at every unramified prime $\mathfrak{p} \mid p$ not dividing $\psi'(0)$, $\min(r_{\mathfrak{p}}(e^{\psi}), r_{\mathfrak{p}}(\exp(\psi e^{\psi}))) \le p^{-1/(p+1)}$ and $\mathfrak{p}$ divides a denominator by degree $p + 1$; consequently no coordinate change over $\overline{\mathbb{Q}}$ yields an integer/bounded-denominator normalization (as in Nesterenko's $q$-series) or a pair of G-functions (global Bombieri–André defect $\sigma = \infty$). Borel, Laplace, double-Borel, Lambert-$W$ / compositional inversion, super-root inversion, and conformal slit-plane mapping all fail to remove the $1/m!$ wall while preserving analytic access to $s = \log\pi$. An explicit count for the Round 5 unaudited architecture (vanish at $s = 0$, evaluate at $s = \log\pi$) misses Philippon's threshold at transcendence degree $4$ by a factor of $D^3$ even under hypothetical full coupling.

---

## 2. Exact Arithmetic Structure of $t_{k,m}$ and $F_{k-1}(n)$

### 2.1 Exact Factorial Divisibility and $p$-adic Limit to Cayley's Tree Function

Let $e_{h,m} = t_{h,m} - t_{h-1,m}$ ($h \ge 1$, $t_{0,m} = \delta_{m,1}$) be the number of labelled rooted trees on $m$ nodes of height exactly $h$, so that $\sum_{h \ge 0} e_{h,m} = m^{m-1}$ (Cayley's count of all labelled rooted trees).

**Theorem 2.1 (Factorial divisibility by height).** *For every $h \ge 1$ and $m \ge 1$, $h! \mid e_{h,m}$, with $\gcd_{m \ge 1} e_{h,m} = h!$. Consequently, for every $k \ge 0$ and $m \ge 1$,*
$$(k+1)! \;\Big|\; \big(m^{m-1} - t_{k,m}\big),$$
*and $T(s) - T_k(s) \in (k+1)! \, \mathbb{Z}[[s]]_{\text{Hurwitz}}$, where $T(s) = -W(-s) = \sum_{m \ge 1} m^{m-1} s^m/m!$.*

*Proof.* Partitioning the $m$ labelled vertices by depth $0, 1, \dots, h$ gives nonempty level sizes $n_0 = 1$ and $n_1, \dots, n_h \ge 1$ with $1 + n_1 + \dots + n_h = m$. Every vertex at depth $d + 1$ chooses one of the $n_d$ vertices at depth $d$ as its parent, so
$$e_{h,m} = \sum_{\substack{n_1, \dots, n_h \ge 1 \\ 1 + n_1 + \dots + n_h = m}} \frac{m!}{1! \, n_1! \cdots n_h!} \prod_{d=1}^{h-1} n_d^{n_{d+1}}.$$
Since $n_{d+1} \ge 1$ for $1 \le d \le h - 1$, each factor $n_d$ cancels from $n_d!$, leaving $(n_d - 1)!$ in the denominator. Because $h + \sum_{d=1}^{h-1} (n_d - 1) + n_h = 1 + \sum_{d=1}^h n_d = m$, each individual summand rewrites as
$$h! \cdot \binom{m}{h, \, n_1 - 1, \, \dots, \, n_{h-1} - 1, \, n_h} \prod_{d=1}^{h-1} n_d^{n_{d+1} - 1} \in h! \, \mathbb{Z}.$$
Thus $h! \mid e_{h,m}$ for all $m \ge 1$. For $k \ge 0$, $m^{m-1} - t_{k,m} = \sum_{h \ge k+1} e_{h,m}$ is a sum of multiples of $(k+1)!$. To see that $\gcd_{m \ge 1} e_{h,m} = h!$, fix any prime $p$ and choose $p^R > h$, setting $m = h + p^R$. Writing $a_d = n_d - 1 \ge 0$ ($1 \le d \le h - 1$), each summand of $e_{h, h+p^R}/h!$ carries the multinomial factor
$$\binom{h + p^R}{h, \, a_1, \, \dots, \, a_{h-1}, \, n_h} = \binom{h + p^R}{h} \binom{p^R}{a_1, \, \dots, \, a_{h-1}, \, n_h}, \qquad a_1 + \dots + a_{h-1} + n_h = p^R.$$
Since $n_h \ge 1$, the multinomial coefficient $\binom{p^R}{a_1, \dots, a_{h-1}, n_h}$ is divisible by $p$ unless $n_h = p^R$ and $a_1 = \dots = a_{h-1} = 0$. The unique surviving summand equals $\binom{h + p^R}{h} \cdot 1^{p^R - 1}$, which is congruent to $1 \pmod p$ by Lucas's theorem because $p^R > h$. Hence $e_{h, h+p^R}/h! \equiv 1 \pmod p$ for every prime $p$, proving $\gcd_{m \ge 1} e_{h,m} = h!$. $\square$

### 2.2 Complete Resolution of Phase 0's Divisibility Observations

Phase 0 (`phase0_controls_benchmark.md` Section 5.3) observed for $m \le 30$ that $2 \mid t_{k,m} \iff 2 \mid m$ and $3 \mid t_{k,m} \iff 3 \mid m$ for $k \in \{2, 3, 4\}$, that $5 \mid t_{k,m} \iff 5 \mid m$ for $k \in \{3, 4\}$ (failing at $k = 2, m = 4$), and that $7 \mid t_{k,6}$ for $k \in \{2, 3, 4\}$. All of these are governed by one sharp theorem.

**Theorem 2.2 (Prime divisibility threshold for $t_{k,m}$).** *Let $p$ be a prime and $D_k = T_k - T_{k-1} \in \mathbb{F}_p[[s]]_{\text{Hurwitz}}$ (with basis $s^{[m]} = s^m/m!$, product $s^{[a]} s^{[b]} = \binom{a+b}{a} s^{[a+b]}$, and divided powers $f^{[j]} = f^j/j!$). Then:*
1. *For all $k \ge p - 1$ and all $m \ge 1$, $t_{k,m} \equiv m^{m-1} \pmod p$, and in particular for $k = 4$, $t_{4,m} \equiv m^{m-1} \pmod{120}$ for all $m \ge 1$.*
2. *For every odd prime $p \ge 3$ and $k = p - 2$,*
   $$t_{p-2, m} \equiv \begin{cases} m^{m-1} \pmod p & \text{if } m \not\equiv p - 1 \pmod p, \\ -(-2)^N \pmod p & \text{if } m = p N + p - 1 \;\; (N \ge 0). \end{cases}$$
3. *Consequently, the equivalence $p \mid t_{k,m} \iff p \mid m$ holds for all $m \ge 1$ whenever $p = 2, k \ge 1$, or $p \ge 3$ odd and $k \ge p - 2$ (as well as trivially for $k = 1$, where $t_{1,m} = m$). For every odd prime $p \ge 5$ and $k = p - 3$, it fails at $m = p - 1$.*

*Proof.* Part 1 is immediate from Theorem 2.1, since $p \mid (k+1)!$ whenever $k \ge p - 1$, and $5! = 120$ for $k = 4$.

For Part 2, let $I_r = \operatorname{span}_{\mathbb{F}_p}\{s^{[m]} : m \bmod p \ge r\}$ and $J_r = \operatorname{span}_{\mathbb{F}_p}\{s^{[m]} : m \ge 2,\; m \bmod p \ge r\}$ in $\mathbb{F}_p[[s]]_{\text{Hurwitz}}$, with $I_p = J_p = \{0\}$. By Lucas's theorem, $s^{[a]} s^{[b]} = \binom{a+b}{a} s^{[a+b]} \equiv 0 \pmod p$ whenever $(a \bmod p) + (b \bmod p) \ge p$, so $I_r \cdot I_t \subseteq I_{r+t}$ and $I_r \cdot J_t \subseteq J_{r+t}$. For every $a \ge 2$ with $a \bmod p \ge 1$, the base-$p$ digit sum satisfies $s_p(a) \ge 2$. Since $s_p(j a) \le s_p(j) s_p(a)$ for all $j, a \ge 0$, Legendre's formula gives
$$v_p\!\left(\frac{(ja)!}{(a!)^j j!}\right) = \frac{j(s_p(a) - 1) + s_p(j) - s_p(ja)}{p - 1} \ge \frac{(j - s_p(j))(s_p(a) - 1)}{p - 1} = v_p(j!)(s_p(a) - 1).$$
Hence $(s^{[a]})^{[j]} \equiv 0 \pmod p$ for all $j \ge p$ when $s^{[a]} \in J_1$, while for $1 \le j < p$ Lucas's theorem gives $(s^{[a]})^{[j]} \in J_{j r}$ when $s^{[a]} \in J_r$. Thus for any $f \in J_r$ ($r \ge 1$), $\exp(f) - 1 - f = \sum_{j \ge 2} f^{[j]} \in J_{2r} \subseteq J_{r+1}$.

Now $T_k = s \exp(T_{k-1}) \in I_1$ for all $k \ge 0$, $D_1 = T_1 - T_0 = \sum_{m \ge 2} m s^{[m]} \in J_1$, and
$$D_{k+1} = T_{k+1} - T_k = s \exp(T_{k-1}) \big(\exp(D_k) - 1\big) = T_k \big(\exp(D_k) - 1\big).$$
By induction, $D_k \in J_k$ for all $k \ge 1$. Moreover, $T_k - T_1 = \sum_{r=2}^k D_r \in J_2 \subseteq I_2$, so $T_k \equiv T_1^{(1)} \pmod{I_2}$ where $T_1^{(1)} = \sum_{q \ge 0} s^{[pq + 1]}$. Since $I_2 \cdot J_k \subseteq J_{k+2}$ and $I_1 \cdot J_{k+1} \subseteq J_{k+2}$, we have $D_{k+1} \equiv T_1^{(1)} D_k \pmod{J_{k+2}}$. Starting from $D_1 \equiv D_1^{(1)} = T_1^{(1)} - s \pmod{J_2}$ and setting $k = p - 1$ (where $J_p = \{0\}$) yields the exact equality in $\mathbb{F}_p[[s]]_{\text{Hurwitz}}$:
$$D_{p-1} = \big(T_1^{(1)}\big)^{p-2} \big(T_1^{(1)} - s\big).$$
For $m = p N + p - 1$, Lucas's theorem and Wilson's theorem $(p-1)! \equiv -1 \pmod p$ give
$$[s^{[pN + p - 1]}] D_{p-1} \equiv (p - 1)! \sum_{\substack{q_1, \dots, q_{p-2} \ge 0,\; q_{p-1} \ge 1 \\ q_1 + \dots + q_{p-1} = N}} \binom{N}{q_1, \dots, q_{p-1}} \equiv -\big((p-1)^N - (p-2)^N\big) \equiv (-2)^N - (-1)^N \pmod p.$$
Since $p$ is odd, $t_{p-1, pN + p - 1} \equiv (pN + p - 1)^{pN + p - 2} \equiv (-1)^{N+1} = -(-1)^N \pmod p$. Subtracting $[s^{[pN+p-1]}] D_{p-1}$ yields $t_{p-2, pN+p-1} \equiv -(-2)^N \not\equiv 0 \pmod p$. For $m \not\equiv p - 1 \pmod p$, $D_{p-1} \in J_{p-1}$ has zero coefficient at $s^{[m]}$, so $t_{p-2, m} \equiv t_{p-1, m} \equiv m^{m-1} \pmod p$.

For Part 3, when $p \ge 5$ and $k = p - 3$, the anchor identity $t_{k, k+2} = (k+2)^{k+1} - (k+2)!$ (`phase0_controls_benchmark.md` Section 5.1) gives at $m = p - 1$:
$$t_{p-3, p-1} = (p - 1)^{p-2} - (p - 1)! \equiv (-1) - (-1) = 0 \pmod p$$
by Wilson's theorem, while $p \nmid (p - 1)$ (giving $5 \mid t_{2,4} = 40$ and $7 \mid t_{4,6} = 7056$). $\square$

### 2.3 Periodicity of Forest Numbers Mod $p$ and $p$-adic Convergence Radius

For the forest numbers $F_{k-1}(n) = t_{k, n+1}/(n+1)$:
- **Mod-$p$ periodicity of $F_1(n)$.** From $F_1(n) = \sum_{j=0}^n \binom{n}{j} j^{n-j}$, writing $n = p N + n_0$ ($0 \le n_0 < p$) and $j = p q + r$, Lucas's theorem and Fermat's little theorem give for every $n \ge 1$:
  $$F_1(p N + n_0) \equiv \mathbf{1}_{n_0 = 0} + \sum_{r=1}^{n_0} \binom{n_0}{r} r^{n - r} (1 + r^{-1})^N \pmod p.$$
  Since $1 + r^{-1} \in \mathbb{F}_p^\times$ for $1 \le r \le p - 2$ and $1 + (p - 1)^{-1} \equiv 0 \pmod p$, this proves $F_1(n + p(p-1)) \equiv F_1(n) \pmod p$ for all $n \ge p$, with $n = p - 1$ ($N = 0, n_0 = p - 1$) as the unique non-periodic index (because $0^0 = 1$ while $0^{p-1} = 0$).
- **Characteristic-$p$ Hurwitz derivation.** In $\mathbb{F}_p[[s]]_{\text{Hurwitz}}$, $D^p$ is a derivation with $D^p(s) = 0$, every element $H$ satisfies $H^p = H(0)^p$, and Jacobson's identity gives $D^p(\exp(A)) = (D^p A + (D A)^p)\exp(A)$. Applying this inductively to $F_k = \exp(s F_{k-1})$ yields $D^p F_k = A_k F_k$ with $A_k = 1 + T_k + T_k T_{k-1} + \dots + T_k \cdots T_1$. Because $T_j \in I_1$ and $I_1^p = \{0\}$, $A_k$ truncates after $p - 1$ terms modulo $p$; for $k = 2, 3, 4$ and $p \in \{2, 3, 5, 7, 11\}$, numerical checks confirm period $p(p-1)$ for all $n \ge p$.
- **$p$-adic radius of convergence.** By Theorem 2.2, for every prime $p$ and $k \ge 1$, $v_p(t_{k,m}) = 0$ on an infinite arithmetic progression ($m \equiv 1 \pmod p$, since $t_{k,m} \equiv t_{1,m} = m \equiv 1 \pmod p$). Thus the $p$-adic radius of convergence of $T_k(s) = \sum_{m \ge 1} t_{k,m} s^m/m!$ is $r_p(T_k) = p^{-1/(p-1)}$ for every $k \ge 1$ and every prime $p$, identical to $\exp(s)$. By Theorem 2.1, $T_k(s) \to T(s) = -W(-s)$ $p$-adically on $D_p(0, p^{-1/(p-1)})$.

### 2.4 Why Congruences and $p$-adic Hurwitz Structure Fail A2, A5, and Stop-list Items 6 and 14

1. **Base invariance (A2, A5).** Theorems 2.1–2.2 and the $p$-adic convergence of $T_k(s)$ are properties of the formal series $T_4(s)$ alone. They say nothing about $s = \log\pi$ that does not hold identically at $s = \log 2$ (${}^4 2 = 65536$), $s = \log 3$ (${}^4 3 = 3^{3^{27}}$), every real super-root $s = \log t_N$ (${}^4 t_N = N$), ${}^3\pi$, ${}^4 e$, and every Lock-1/Lock-2 barrier model.
2. **Archimedean divergence of the congruence decomposition.** Writing $T_4(s) = T(s) - 120 \sum_{m \ge 6} c_m s^m/m!$ ($c_m \in \mathbb{Z}_{\ge 1}$) gives two series that both diverge at $s = \log\pi \approx 1.1447 > 1/e \approx 0.3679$. Even in the convergent series $T_4(\log\pi) = \sum_{m \ge 1} t_{4,m} (\log\pi)^m/m!$, the bound $t_{4,m}/m! \le m^{m-1}/m! < e^m$ implies each term is below $(e \log\pi)^m \approx 3.112^m$, so partial sums do not reach the magnitude ${}^4\pi \approx 10^{6.66 \times 10^{17}}$ until $m \gtrsim 1.35 \times 10^{18}$ (Stop-list item 14).
3. **No $p$-adic bridge to $\pi$ (Stop-list item 6).** Because $\pi$ is transcendental over $\mathbb{Q}$, $\mathbb{Q}(\pi) \cong \mathbb{Q}(t_N)$ as abstract fields, so no field embedding into $\mathbb{C}_p$ distinguishes $\pi$ from a super-root $t_N$, and even for rational bases $r \in \mathbb{Q}$ the $p$-adic tower contraction on $|r - 1|_p < p^{-1/(p-1)}$ is disconnected from archimedean ${}^3_{\mathbb{R}} r$ (Stop-list item 6).

---

## 3. Shared Arithmetic Points with $e^{i e^s}$ and Unconditional Decoupling at $s = 0$

Let $\mathcal{F}(s) = (s, e^s, {}^2(e^s), {}^3(e^s), {}^4(e^s), e^{i e^s})$ and let $K(s_*) = \mathbb{Q}(i, s_*, e^{s_*}, {}^2(e^{s_*}), {}^3(e^{s_*}), {}^4(e^{s_*}), e^{i e^{s_*}})$. Because $\mathcal{F}$ generates a differential ring closed under $d/ds$ (`WAVE3_HANKEL_AND_ITERATED_EXP_AUDIT.md` Section 4.2), all $s$-derivatives of all six functions at $s_*$ lie in $K(s_*)$.

### 3.1 Exhaustive Classification of Base Points

**Theorem 3.1 (No shared algebraic point; uniqueness of $s = 0$).**
1. *(Unconditional.)* For every $s_* \in \mathbb{C}$, $\operatorname{trdeg}_{\mathbb{Q}} K(s_*) \ge 1$. In particular, no point $s_* \in \mathbb{C}$ makes both $e^{s_*}$ and $e^{i e^{s_*}}$ algebraic, and no coordinate change $u = \phi(s)$ alters this fact because values at $s_*$ are coordinate-invariant.
2. *(Unconditional.)* The point $s_* = 0$ ($x_* = 1$) is the unique point in $\mathbb{C}$ where the five tower functions $(s, e^s, {}^2(e^s), {}^3(e^s), {}^4(e^s))$ all take algebraic values.
3. *(Conditional on Schanuel's conjecture.)* The point $s_* = 0$ is the unique point in $\mathbb{C}$ with $\operatorname{trdeg}_{\mathbb{Q}} K(s_*) \le 1$.

*Proof.* (1) Put $x_* = e^{s_*} \ne 0$. If $x_* \in \overline{\mathbb{Q}}$, then $i x_* \in \overline{\mathbb{Q}} \setminus \{0\}$, so $e^{i x_*}$ is transcendental by Lindemann–Weierstrass. (2) If $s_* \in \overline{\mathbb{Q}}$ and $e^{s_*} \in \overline{\mathbb{Q}}$, then $s_* = 0$ by Lindemann–Weierstrass. (3) Let $V = \operatorname{span}_{\mathbb{Q}}\{s_*, s_* x_*, s_* {}^2 x_*, s_* {}^3 x_*, i x_*\}$. Schanuel's conjecture implies $\operatorname{trdeg}_{\mathbb{Q}} K(s_*) \ge \dim_{\mathbb{Q}} V$. If $\operatorname{trdeg}_{\mathbb{Q}} K(s_*) \le 1$, then since $i x_* \ne 0$ we have $V = \mathbb{Q} \cdot (i x_*)$, so $s_* = r i x_*$ and $s_* x_* = q i x_*$ for some $r, q \in \mathbb{Q}$. If $r = 0$ then $s_* = 0$. If $r \ne 0$, dividing by $x_* \ne 0$ gives $s_* = q i \in \overline{\mathbb{Q}} \setminus \{0\}$ and $x_* = q/r \in \mathbb{Q}$, contradicting Lindemann–Weierstrass on $e^{q i} = x_*$. $\square$

### 3.2 Unconditional Lindemann–Weierstrass Decoupling at $s = 0$

At $s = 0$, $K(0) = \mathbb{Q}(i, e^i)$ has transcendence degree $1$, and the shifted Euler phase
$$E_0(s) := e^{-i} e^{i e^s} = e^{i(e^s - 1)} = \sum_{n=0}^\infty B_n(i) \frac{s^n}{n!}$$
(where $B_n(x)$ is the $n$-th Touchard/Bell polynomial) has Gaussian-integer Hurwitz coefficients $B_n(i) \in \mathbb{Z}[i]$. This produces an exact dilemma:

**Theorem 3.2 (Unconditional decoupling of $e^{i e^s}$ at $s = 0$).** *Let $P(X_1, \dots, X_6) = \sum_{j=0}^{D_6} P_j(X_1, \dots, X_5) X_6^j \in \overline{\mathbb{Q}}[X_1, \dots, X_6]$, and put $F(s) = P(s, e^s, {}^2(e^s), {}^3(e^s), {}^4(e^s), e^{i e^s})$. For every integer $T \ge 1$,*
$$\operatorname{ord}_{s=0} F \ge T \iff \forall j \in \{0, \dots, D_6\}, \quad \operatorname{ord}_{s=0} P_j(s, e^s, {}^2(e^s), {}^3(e^s), {}^4(e^s)) \ge T.$$

*Proof.* Write $F(s) = \sum_{j=0}^{D_6} e^{i j} \cdot G_j(s)$, where $G_j(s) = P_j(s, e^s, {}^2(e^s), {}^3(e^s), {}^4(e^s)) \cdot E_0(s)^j$. For every $m \ge 0$, the derivative $G_j^{(m)}(0)$ belongs to $\overline{\mathbb{Q}}$ because $P_j$ has algebraic coefficients and every derivative of $(s, e^s, {}^2(e^s), {}^3(e^s), {}^4(e^s), E_0(s))$ at $s = 0$ lies in $\mathbb{Z}[i]$. By Lindemann–Weierstrass, $e^i$ is transcendental over $\mathbb{Q}$, so $1, e^i, \dots, e^{i D_6}$ are linearly independent over $\overline{\mathbb{Q}}$. Hence $F^{(m)}(0) = \sum_{j=0}^{D_6} e^{i j} G_j^{(m)}(0) = 0$ if and only if $G_j^{(m)}(0) = 0$ for every $j$. Therefore $\operatorname{ord}_{s=0} F \ge T$ if and only if $\operatorname{ord}_{s=0} G_j \ge T$ for every $j$. Since $E_0(0) = 1 \ne 0$, multiplying by $E_0(s)^j$ preserves the vanishing order at $s = 0$, giving $\operatorname{ord}_{s=0} P_j(\dots) \ge T$ for every $j$. $\square$

The consequences are fatal to both ways of handling $e^{i e^s}$ at $s = 0$:
- **Using $e^{i e^s}$ directly:** Any polynomial $P$ vanishing to order $T$ at $s = 0$ splits into pure tower polynomials $P_j$ that do not involve $e^{i e^s}$ at all; at $s = \log\pi$ where $e^{i e^s} = -1$, $P(\log\pi) = \sum_j (-1)^j P_j(\log\pi)$ is the evaluation of the single pure tower polynomial $Q = \sum_j (-1)^j P_j$, which already vanishes to order $T$ at $s = 0$ and cannot distinguish $\pi$ from any super-root $t_N$ (`WAVE3_HANKEL_AND_ITERATED_EXP_AUDIT.md` Section 4.4; fails A2 and A5).
- **Normalizing to $E_0(s) = e^{i(e^s - 1)}$:** Vanishing at $s = 0$ now couples over $\mathbb{Z}[i]$, but at $s = \log\pi$, $E_0(\log\pi) = -e^{-i}$ introduces the transcendental generator $e^{-i}$. Under ${}^4\pi = N$, the value field $\mathbb{Q}(i, \log\pi, \pi, \pi^\pi, {}^3\pi, e^{-i})$ has transcendence degree at most $5$, which is identical to the transcendence degree bound $\le 5$ of $\mathbb{Q}(i, \log t_N, t_N, t_N^{t_N}, {}^3 t_N, e^{i(t_N - 1)})$ at every super-root $t_N$ (fails A2 and A5).

### 3.3 Other Candidate Base Points and Coordinate Changes Mapping $1$ and $\pi$

- **Boundary point $x = 0$ ($s \to -\infty$).** As $x \to 0^+$, $(x, e^{ix}, x^x, {}^3 x, {}^4 x) \to (0, 1, 1, 0, 1)$, all integers, and the expansions in $x^a (\log x)^b$ have rational coefficients. However, $x = 0$ is an infinitely-sheeted logarithmic branch point. Vanishing to order $x^T$ requires $\asymp T^2$ equations (for powers $b \le 2a$ of $\log x$) with factorial denominators up to $T!$, and along the branch cut $x = -r \pm i 0$ ($r > 0$) the jump of $F(x)/x^T$ at $r \sim 1$ is bounded below by $O(1)$ rather than $M(R)/R^T$, eliminating Schwarz decay across the slit disc $\mathbb{D}_R \setminus (-R, 0]$.
- **Half-period lattice $s_n = n \pi i$ ($n \in \mathbb{Z} \setminus \{0\}$).** At $s_n = n\pi i$, $e^{s_n} = (-1)^n$ and ${}^k(e^{s_n}) = (-1)^n$, so all tower jets lie in $\mathbb{Z}[n\pi i]$ (`WAVE3` Section 4.3 extended to odd $n$) and $K(s_n) = \mathbb{Q}(i, \pi, e^i)$ has transcendence degree at most $2$. Notably, $\pi$ itself enters through $s_1 = i\pi$, and $E_0(i\pi) = e^{-2i} = E_0(\log\pi)^2$ distinguishes $\pi$ from $t_N$. However, any auxiliary construction vanishing at $s_n$ for $|n| \le L$ requires a disc of radius $R > \pi L$, on which $\log \max_{|s|=R} |{}^4(e^s)| \ge {}^3(e^{\pi L})$ grows tetrationally in $L$ while the number of zeros grows linearly in $L$; even for fixed $L = 1$, the Hurwitz derivatives at $s = i\pi$ have factorial size and polynomial degree $m$ in $i\pi$, falling under the growth and height walls of Section 4.4 and Stop-list items 7–8.
- **Coordinate changes mapping $1$ and $\pi$ to $\overline{\mathbb{Q}}$.** No algebraic relation $P(x, u) = 0$ over $\overline{\mathbb{Q}}$ can send $\pi$ to $u_\pi \in \overline{\mathbb{Q}}$ (Lindemann). Affine maps such as $u = s/\log\pi$ ($0 \mapsto 0$, $\log\pi \mapsto 1$) multiply the $m$-th Taylor coefficient of $T_k$ at $u = 0$ by $(\log\pi)^m$, destroying arithmeticity at $u = 0$. Any holomorphic map $\phi \in \overline{\mathbb{Q}}[[s]]$ with $\phi(0) = 0$ that distinguishes $\phi(\log\pi) \in \overline{\mathbb{Q}}$ from $\phi(\log t_N)$ by an exact property of $\pi$ must encode $e^{i e^s} = -1$ and hits Theorem 3.1/3.2.

---

## 4. Factorial-Denominator Obstruction and Exhaustion of Transforms

### 4.1 Hadamard Equivalence Between Infinite Order and Factorial Growth of $t_{k,m}$

**Proposition 4.1.** *For any entire function $f(s) = \sum_{m \ge 0} c_m s^m/m!$ of order $\rho \in [0, \infty]$,*
$$\limsup_{m \to \infty} \frac{\log |c_m|}{m \log m} = 1 - \frac{1}{\rho}.$$
*In particular, because $T_k(s)$ has infinite order ($\rho = \infty$) for every $k \ge 2$ (`phase0_controls_benchmark.md` Section 5.4), $\limsup_{m \to \infty} (\log t_{k,m})/(m \log m) = 1$.*

*Proof.* By Hadamard's formula and Stirling's asymptotic $\log(m!) = m \log m - m + O(\log m)$,
$$\frac{1}{\rho} = \liminf_{m \to \infty} \frac{-\log |c_m / m!|}{m \log m} = \liminf_{m \to \infty} \frac{\log(m!) - \log |c_m|}{m \log m} = 1 - \limsup_{m \to \infty} \frac{\log |c_m|}{m \log m}. \quad \square$$

By contrast with $e^s$ ($\rho = 1$, $c_m = 1$), passing from the Taylor basis $\{s^m\}$ to the Hurwitz basis $\{s^m/m!\}$ does not remove the $m \log m$ cost for $k \ge 2$: it converts $1/m!$ denominators into integer coefficients $t_{k,m}$ of size $\exp(m \log m - m \log^{(k)} m + O(m))$.

### 4.2 Universal $p$-adic No-Normalization Theorem Over All Coordinate Changes

A natural attempt in Lens L5 is to seek a formal or analytic coordinate change $s = \psi(u)$ ($\psi(0) = 0, \psi'(0) \ne 0$) that eliminates factorial denominators from the tower functions, turning them into integer power series (like Nesterenko's $P(q), Q(q), R(q) \in \mathbb{Z}[[q]]$) or G-functions (finite global $p$-adic defect $\sigma < \infty$). This is unconditionally impossible already at height $2$.

**Theorem 4.2 (Dieudonné–Dwork / $p$-adic no-normalization theorem).** *Let $K$ be a number field, let $\psi(u) = \sum_{m \ge 1} c_m u^m \in u K[[u]]$ with $c_1 \ne 0$, and define*
$$F_2(u) := \exp(\psi(u)) = 1 + \sum_{m \ge 1} a_m u^m, \qquad F_3(u) := \exp\big(\psi(u) F_2(u)\big) = 1 + \sum_{m \ge 1} d_m u^m.$$
*Let $\mathfrak{p}$ be any prime ideal of $\mathcal{O}_K$ lying over a rational prime $p$ that is unramified in $K$ ($v_{\mathfrak{p}}(p) = 1$) and satisfies $v_{\mathfrak{p}}(c_1) = 0$ (all but finitely many primes). Then:*
1. *(Finite-degree denominator obstruction.)* *At least one coefficient $a_m$ or $d_m$ with $1 \le m \le p + 1$ satisfies $v_{\mathfrak{p}} \le -1$; in particular, for $K = \mathbb{Q}$, $p$ divides $D_{p+1} := \operatorname{lcm}_{1 \le m \le p+1}(\operatorname{denom}(a_m), \operatorname{denom}(d_m))$, forcing $D_n \ge c \prod_{p \le n-1} p = e^{(1-o(1))n}$ and ruling out any ring $\mathcal{O}_K[1/M][[u]]$.*
2. *($p$-adic radius obstruction.)* *$\min\big(r_{\mathfrak{p}}(F_2),\, r_{\mathfrak{p}}(F_3)\big) \le p^{-\frac{1}{p+1}}$.*
3. *(Infinite Bombieri–André G-function defect.)* *Summing over all unramified primes $\mathfrak{p}$ with $v_{\mathfrak{p}}(c_1) = 0$,*
   $$\sigma_K(F_2) + \sigma_K(F_3) := \sum_{\mathfrak{p}} \Big(\max(0, -\log r_{\mathfrak{p}}(F_2)) + \max(0, -\log r_{\mathfrak{p}}(F_3))\Big) \ge \sum_{\text{good } p} \frac{\log p}{p + 1} = +\infty.$$
   *Hence no coordinate change over $\overline{\mathbb{Q}}$ makes $(F_2, F_3)$ a pair of G-functions.*

*Proof.* First establish a finite-degree valuation lemma: suppose $v \in [0, \frac{1}{p+1})$ satisfies $v_{\mathfrak{p}}(a_m) \ge -m v$ and $v_{\mathfrak{p}}(d_m) \ge -m v$ for all $1 \le m \le p + 1$. Note that $a_1 = d_1 = c_1$ has $v_{\mathfrak{p}}(c_1) = 0$. Compute $\psi(u) = \log F_2(u) = \sum_{k \ge 1} \frac{(-1)^{k-1}}{k} (F_2(u) - 1)^k$:
- For $1 \le m \le p - 1$: every summand has $k < p$, so $v_{\mathfrak{p}}(k) = 0$ and $v_{\mathfrak{p}}(c_m) \ge -m v$.
- For $m = p$: all terms with $k < p$ have $v_{\mathfrak{p}} \ge -p v > -1$, while the unique $k = p$ term is $\frac{(-1)^{p-1} c_1^p}{p}$ of valuation $-1$. Thus $c_p = \frac{(-1)^{p-1} c_1^p}{p} + \beta_p$ with $v_{\mathfrak{p}}(\beta_p) \ge -p v > -1$.
- For $m = p + 1$: terms with $k \ne p$ have $v_{\mathfrak{p}}(k) = 0$ and valuation $\ge -(p+1) v$. The $k = p$ term is $\frac{(-1)^{p-1}}{p} [u^{p+1}] (F_2(u) - 1)^p = \frac{(-1)^{p-1}}{p} \cdot p a_1^{p-1} a_2 = (-1)^{p-1} c_1^{p-1} a_2$, where $p$ cancels, giving valuation $\ge -2 v \ge -(p+1) v$. Hence $v_{\mathfrak{p}}(c_{p+1}) \ge -(p+1) v$.

Now extract $h_{p+1} = [u^{p+1}] (\psi(u) F_2(u)) = c_{p+1} + c_p a_1 + \sum_{j=2}^p c_{p+1-j} a_j$. Every term except $\frac{(-1)^{p-1} c_1^{p+1}}{p}$ in $c_p a_1$ has valuation at least $-(p+1) v > -1$, so by the ultrametric inequality $v_{\mathfrak{p}}(h_{p+1}) = -1$. On the other hand, $h(u) = \log F_3(u) = \sum_{k \ge 1} \frac{(-1)^{k-1}}{k} (F_3(u) - 1)^k$; repeating the $m = p + 1$ calculation for $F_3$ gives $v_{\mathfrak{p}}(h_{p+1}) \ge -(p+1) v > -1$, a contradiction.

Taking $v = 0$ proves Part 1 immediately (if all $a_m, d_m$ for $m \le p + 1$ are $\mathfrak{p}$-integral, $v = 0 < \frac{1}{p+1}$ gives the contradiction).

For Part 2, suppose to the contrary that $\min(r_{\mathfrak{p}}(F_2), r_{\mathfrak{p}}(F_3)) > p^{-\frac{1}{p+1}}$. Choose $\rho = p^{-v}$ with $0 < v < \frac{1}{p+1}$ and $\rho < \min(r_{\mathfrak{p}}(F_2), r_{\mathfrak{p}}(F_3))$, so both $F_2$ and $F_3$ are analytic on the closed disc $\overline{D}_{\mathfrak{p}}(0, \rho) \subset \mathbb{C}_p$. From the formal identities $\psi' = F_2'/F_2$ and $F_3'/F_3 = F_2'(1 + \psi)$, the meromorphic function $L(u) := \frac{F_3'(u)}{F_3(u) F_2'(u)} - 1$ on $\overline{D}_{\mathfrak{p}}(0, \rho)$ agrees with $\psi(u)$ near $0$, so $L'(u) = F_2'(u)/F_2(u)$ as meromorphic functions on $\overline{D}_{\mathfrak{p}}(0, \rho)$. If $F_2$ had a zero of order $d \ge 1$ at $u_0 \in \overline{D}_{\mathfrak{p}}(0, \rho)$, then $F_2'/F_2$ would have a simple pole with nonzero residue $d$ at $u_0$, whereas the derivative $L'$ of any meromorphic function in characteristic $0$ has residue $0$ at every pole. Thus $F_2$ has no zeros in $\overline{D}_{\mathfrak{p}}(0, \rho)$. Since $F_2(0) = 1$, the Newton polygon of $F_2$ on $\overline{D}_{\mathfrak{p}}(0, \rho)$ has no segment of slope $\le -v$, forcing $|a_m|_{\mathfrak{p}} \rho^m < 1$ (hence $v_{\mathfrak{p}}(a_m) > -m v$) for all $m \ge 1$. Because $\sup_{m \ge 1} |a_m|_{\mathfrak{p}} \rho^m < 1$, $\psi(u) = \log(1 + (F_2(u) - 1))$ converges and is analytic on $\overline{D}_{\mathfrak{p}}(0, \rho)$, so $F_3'/F_3 = F_2'(1 + \psi)$ is analytic there as well. Hence $F_3$ also has no zeros in $\overline{D}_{\mathfrak{p}}(0, \rho)$, forcing $v_{\mathfrak{p}}(d_m) > -m v$ for all $m \ge 1$. The finite-degree lemma now gives a contradiction. Part 3 follows from Part 2 and Mertens's theorem $\sum_{p \le X} (\log p)/p = \log X + O(1)$, since all but finitely many rational primes $p$ are unramified in $K$ and satisfy $v_{\mathfrak{p}}(c_1) = 0$ for every prime ideal $\mathfrak{p} \mid p$, so each contributes at least $(\log p)/(p+1)$ to $\sigma_K(F_2) + \sigma_K(F_3)$. $\square$

For the natural chart $u = x - 1 = e^s - 1$ ($\psi(u) = \log(1 + u)$, $F_2(u) = 1 + u$, $F_3(u) = (1+u)^{1+u}$), the exact $p$-adic radius of $F_3$ is $r_p(F_3) = p^{-p/(p^2 - 1)} < p^{-1/(p+1)}$, verified in Section 5 alongside five other charts including $F_3(u) = 1 + u$ ($\psi(u) = W(\log(1+u))$) and the $p = 2$ Artin–Hasse exponential.

### 4.3 Exhaustion of Transforms and Inversions

| Transform / Normalization | Exact behavior for $T_k(s)$ ($k \ge 2$) | Reason it fails Lens L5 |
|---|---|---|
| **Ordinary Borel transform** $\mathcal{B}[T_k](w) = \sum_{m \ge 1} t_{k,m} w^m$ | By Prop. 4.1, $\lim (t_{k,m})^{1/m} = \infty$. | Radius of convergence is $0$; purely formal Gevrey-1 divergent series. |
| **Positive-axis Laplace transform** $\int_0^\infty T_k(s) e^{-zs}\, ds$ | $T_k(s) \ge s \exp(s e^s)$ outgrows every $e^{C s}$. | Diverges for every $z \in \mathbb{C}$. |
| **Negative-axis Laplace / Mellin transform** $L_k(z) = \int_0^\infty T_k(-u) e^{-zu}\, du$ | Since $-u \le T_k(-u) < 0$ for all $u > 0$, $L_k(z)$ converges for $\operatorname{Re} z > 0$ with asymptotic series $\sum (-1)^m t_{k,m} z^{-m-1}$ (for $k=2$: $L_2(z) = -\sum_{j \ge 0} (-1)^j (j+1)/(z+j)^{j+2}$). | Causal on $u > 0$: inverse Laplace vanishes identically for $u = -\log\pi < 0$; analytic continuation via residues recovers the original $1/j!$ series. |
| **Double-Borel transform** $\tilde{T}_k(w) = \sum_{m \ge 1} \frac{t_{k,m}}{(m!)^2} w^m$ | Entire of order $1$ and exponential type $0$ ($\log \tilde{T}_k(x) \sim x/\log^{(k-1)} x$); $T_k(s) = \int_0^\infty e^{-t} \tilde{T}_k(s t)\, dt$ converges for all $s \in \mathbb{C}$. | Squares the factorial denominators; satisfies no finite ODE (nonlinear convolution exponential); integral saddle at $s = \log\pi$ lies at $t \sim {}^4\pi$; blind to $\pi$ vs $t_N$ (A2, A5). |
| **Lambert-$W$ / compositional inverse** $S_k(y) = T_k^{-1}(y)$ | Still a Hurwitz series with full factorial denominators: $S_4(y) \equiv y e^{-y} \pmod{120 \mathbb{Z}[[y]]_{\text{Hurwitz}}}$, $\operatorname{denom}([y^m] S_4) = (m-1)!$ for $m \le 11$. | Branch point from $T_4'(s_c) = 0$ caps convergence radius at $|y_c| \le 0.55953 < \log\pi \ll T_4(\log\pi)$. |
| **Super-root inverse** $\operatorname{ssrt}_4(1 + v)$ (${}^4(\operatorname{ssrt}_4(1+v)) = 1+v$) | Critical point of ${}^4(e^s)$ is the critical point $s_c \approx -1.29211$ of $T_3(s)$, giving $v_c = {}^4(e^{s_c}) - 1 \approx -0.40676$. | Convergence radius at most $0.40676 < 1$; diverges even at $N = 2$ ($v = 1$). |
| **Conformal slit-plane map** $w = \frac{\sqrt{x}-1}{\sqrt{x}+1}$ | Maps $\mathbb{C} \setminus (-\infty, 0]$ onto $|w| < 1$, sending $1 \mapsto 0$ and $\pi \mapsto w_\pi \approx 0.27862$ inside the convergence disc. | Still obeys Theorem 4.2 ($\psi'(0) = 4$, unit at all odd $p$); still decouples $e^{i x}$ at $w = 0$ (Theorem 3.2); caps Schwarz gain at $T \log(1/w_\pi) = O(T)$ against $T \log T$ denominator cost. |

### 4.4 Quantitative Audit of the Round 5 Unaudited Architecture and Controls (A5, A6)

Section 5 of `ROUND7_CRUX_BRIEF.md` (and `WAVE3_HANKEL_AND_ITERATED_EXP_AUDIT.md` Section 4.7) notes the unaudited Nesterenko-style architecture: construct $F(s) = P(s, e^s, {}^2(e^s), {}^3(e^s), {}^4(e^s), E_0(s))$ of total degree $D$ ($M \asymp D^6$ monomials) vanishing to order $T < M$ at the arithmetic point $s = 0$, and evaluate at $s = \log\pi$. Even granting hypothetical coupling at $s = 0$ and transcendence degree $t = 4$ at $s = \log\pi$ (ignoring Theorem 3.2):
1. **Siegel height scale from factorial Hurwitz growth.** On $|s| = 1/e$, $T_4(1/e) < 1$ and every generator is bounded by $e$, so the $m$-th Hurwitz coefficient of any degree-$D$ monomial is an integer of size at most $m! e^{m + D}$, and by Proposition 4.1 the generic row norm at index $m$ is $\exp(m \log m - o(m \log m))$. On $M \asymp D^6$ variables and $T$ equations, the Siegel-lemma and Dirichlet pigeonhole height scale is
   $$h := \log H(P) \asymp \frac{\sum_{m=0}^{T-1} m \log m}{M - T} \asymp \frac{T^2 \log T}{D^6}.$$
   (This is the Siegel/pigeonhole scale of the Hurwitz linear system, not an unconditional lower bound on $H(P)$ if the matrix had non-generic arithmetic rank drop; note that Theorem 3.2 already kills $e^{i e^s}$-coupling at $s = 0$ unconditionally before the height count is reached.)
2. **Schwarz gain under infinite order.** On $|s| \le R$ ($R > \log\pi$), $\log M_4(R) \asymp \exp(\exp(R e^R))$, so keeping $D \log M_4(R) \le o(T \log R)$ caps $R \lesssim \log\log\log(T/D)$, yielding a Schwarz gain of at most $T \log R \lesssim T \log\log\log\log D$.
3. **Failure against Philippon's criterion.** To exclude transcendence degree $t$ via Philippon's criterion (`ROUND7_CRUX_BRIEF.md` Section 6, source 4), the smallness $-\log |F(\log\pi)|$ must dominate $D^t (D + h)$, requiring both
   $$T \log R \gg D^{t+1} \qquad \text{and} \qquad T \log R \gg D^t \cdot \frac{T^2 \log T}{D^6}.$$
   Combining these forces
   $$D^{2t - 5} \ll \frac{(\log R)^2}{\log T} = o(1).$$
   At the target $t = 4$, the left side is $D^3$ (failing by three powers of $D$ even if the tower functions had finite order, where $(\log R)^2/\log T = O(\log D)$); at $t = 3$ it already fails by $D^1$.
4. **Control check on Base 2 ($t = 1$, $n = 5$ functions, $M \asymp D^5$, test A5).** At $s = \log 2$, $(\log 2, 2, 4, 16, 65536)$ has transcendence degree $t = 1$, where $D^{2t - 4} = D^{-2} \to 0$ with $T = D^3$ and $h \asymp D \log D$. This does not contradict $\operatorname{trdeg} = 1$: because $T = D^3 \ll D^5$, the linear space of degree-$D$ polynomials vanishing to order $D^3$ at $s = 0$ has dimension $\asymp D^5$, whereas vanishing identically on the line $(X_1, 2, 4, 16, 65536)$ costs only $D + 1$ equations. Thus Siegel's lemma is free to choose $P$ with $F(\log 2) = 0$; passing to the first nonzero derivative $F^{(k)}(\log 2) \ne 0$ ($k \le C D^5$ by Gabrielov's bound, `WAVE3` Section 4.2) introduces Cauchy's factor $k! \approx \exp(k \log k)$, which dominates the gain $T \log R$ whenever $k \gtrsim T$. In Nesterenko's $(q, P, Q, R)$ proof, integer Taylor coefficients of polynomial growth allow $T \asymp D^4$ (matching the zero-estimate scale) with $h = O(D \log D)$; Theorem 4.2 proves that no coordinate change gives the tower functions that property.
5. **Controls A5 and A6 and Stop-list alignment.** Every identity at $s = 0$ holds identically for base $2$, base $3$, every super-root $t_N$, ${}^3\pi$, and ${}^4 e$ (agreeing with the certified non-integrality of ${}^3\pi$ and ${}^4 e$ trivially because no non-integrality conclusion is drawn at any base). This closes Lens L5 alongside Stop-list items 6, 7, 12, and 14.

---

## 5. Checks Run and Re-Entry Conditions

All computational checks were run read-only using `/Users/ali/workspace/iampat/proofs/pitower/.venv/bin/python` (importing `tree_counts` from `pitower/prm_search/round7_controls.py`, without modifying any repository file):
- **Theorem 2.1 verification:** Checked $(k+1)! \mid (m^{m-1} - t_{k,m})$ for $1 \le k \le 6, 1 \le m \le 100$ (all true), $h! \mid e_{h,m}$ for $1 \le h \le 7, 1 \le m \le 100$ (all true), exact $\gcd_{h+1 \le m \le 40} e_{h,m} = h!$ for $1 \le h \le 8$, and $h! \mid \text{every level-profile summand}$ for $h \in \{2, 3, 4, 5\}$.
- **Theorem 2.2 verification:** Checked $t_{k,m} \equiv m^{m-1} \pmod p$ for $p \in \{2, 3, 5, 7, 11\}$, $k \le p + 1$, $m \le 80$ (exact threshold $k = p - 1$); checked $t_{p-2, pN+p-1} \equiv -(-2)^N \pmod p$ and zero exceptions to $p \mid t_{p-2, m} \iff p \mid m$ for $p \in \{3, 5, 7, 11\}$, $m \le 100$.
- **Proposition 2.3 verification:** Checked the closed-form formula for $F_1(pN + n_0) \bmod p$ for $p \in \{2, 3, 5, 7, 11\}$, $1 \le n \le 119$ (zero mismatches); checked period $p(p-1)$ of $F_{k-1}(n) \bmod p$ for $k \in \{2, 3, 4\}$, $p \in \{2, 3, 5, 7\}$, $n \le 160$ and $k = 4, p = 11, n \le 260$.
- **Theorem 4.2 verification:** Computed exact rational Taylor coefficients of $F_2(u) = e^{\psi(u)}$ and $F_3(u) = \exp(\psi(u) e^{\psi(u)})$ up to degree $35$ for six charts: $\psi(u) = u$, $\log(1+u)$, $u/(1-u)$, $\log(1+u+u^2)$, $W(\log(1+u))$ ($F_3 = 1+u$), and the $p = 2$ Artin–Hasse series. In all six charts, $v_p(D_{p+1}) \ge 1$ for $p \in \{2, 3, 5, 7\}$ and $\log(D_{35})/35 \in [1.94, 2.63]$ (against $\log(35!)/35 = 2.6325$). For $F_3(u) = (1+u)^{1+u}$ up to degree $44$, $\max(-v_p(c_n)/n)$ tracks $p/(p^2 - 1)$ ($0.625$ vs $0.667$ at $p=2$; $0.361$ vs $0.375$ at $p=3$; $0.200$ vs $0.208$ at $p=5$; $0.136$ vs $0.146$ at $p=7$).
- **Section 4.3 verification:** Computed exact rational inverses $S_k(y) = T_k^{-1}(y)$ to degree $14$ (confirming Hurwitz integrality and $\operatorname{denom}([y^m] S_4) = (m-1)!$ for $m \le 11$) and 50-digit `mpmath` critical points $|y_c| \approx 0.559531$ for $T_4$ and $|v_c| \approx 0.406763$ for ${}^4(e^s) - 1$.

**Re-entry condition.** Lens L5 can reopen only if a mechanism bypasses all three walls simultaneously: (i) couples $e^{i e^s} = -1$ without triggering Theorem 3.2's Lindemann–Weierstrass decoupling or adding a fifth transcendental value generator at $s = \log\pi$, (ii) overcomes Theorem 4.2's $p$-adic denominator obstruction without using a power-series expansion of both $e^{\psi}$ and $\exp(\psi e^{\psi})$ at $s = 0$, and (iii) replaces Schwarz-lemma smallness on discs around $s = 0$ with an analytic bound unaffected by infinite order. No object within Form F7's arithmetic-point framework meets these criteria.
