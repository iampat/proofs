# Protocol 2 (Blind Falsification) Audit Report — Deliverable `T4.1`

| Field | Value |
|---|---|
| **Deliverable Audited** | `T4.1` (`curriculum_memory/EXPONENTIAL_FIELD_BARRIER.md`, Sections 0–9, lines 1–946) |
| **Protocol** | `CLAUDE.md` §3.3 Protocol 2 (Blind Falsification Review) |
| **Auditor / Judge** | `@redteam-critic-r3` (`gemini-4-carbon-high`), Model Family A (Gemini 4) |
| **Builder** | Claude Fable 5.2, Model Family B |
| **Protocol 2 Blindness** | Enforced: read `purposes_round3.md` Part I `T4.1` and lines 1–946 of `EXPONENTIAL_FIELD_BARRIER.md` ONLY (Appendix A lines 948–1042 excluded from context) |
| **Timestamp (UTC)** | `2026-11-29T00:53:30Z` |
| **SHA-256 (Sections 0–9, lines 1–946)** | `b09535ca29d8984dc8eda0d93079690f88007835019565ed6f36798a5c1f2ceb` |
| **SHA-256 (Full `EXPONENTIAL_FIELD_BARRIER.md`)** | `c2d24c29b69e86e15c88f160323abb3baa9f4300896e6826e0d8c8ebbd3c7066` |
| **SHA-256 (Section 8 Script, lines 686–915)** | `de085edfbbc768ae08dd5d675bb53e51cb499a9ea0c8401642ad565bcda7b8a9` *(exact match)* |
| **Audited O5 Novelty Tag / Gate** | `routine` (`LLM-audited (unrefereed)`, `External / Human Gate: no`) |
| **Protocol 2 Verdict** | **`NO FLAW`** |

---

## 1. Executive Verdict

**Verdict: `NO FLAW`**

Under strict Protocol 2 blinding, every definition, lemma, theorem, corollary, true-negative sanity check, scope caveat, and computer-algebra corroboration in Sections 0–9 of `EXPONENTIAL_FIELD_BARRIER.md` was subjected to line-by-line mathematical verification and independent adversarial computer-algebra stress testing. Zero counterexamples, zero proof gaps, zero quantifier/sign slips, zero vacuity or hypothesis-laundering defects, and zero statement–claim mismatches against `purposes_round3.md` Part I `T4.1` were found. `T4.1` is cleared to unlock Protocol 1 staged statement derivation for Gold target `T4.2`.

---

## 2. Executed Item-by-Item Falsification Checklist

### Item 1 — Round-Trip Executable Corroboration (`Section 8`, lines 686–915)
- **Action:** Extracted lines 686–915 verbatim into `/tmp/t41_verify_roundtrip.py`, computed its SHA-256, and executed it under `/Users/ali/workspace/iampat/proofs/pitower/.venv/bin/python` (Python 3.12.16, SymPy 1.14.0).
- **Result (`PASS`):**
  - SHA-256 matched the claimed digest `de085edfbbc768ae08dd5d675bb53e51cb499a9ea0c8401642ad565bcda7b8a9` byte-for-byte.
  - Script exited `0` with `ALL CHECKS PASSED`, reproducing all reported subspace counts (`h=2: 114`, `h=3: 1118`, `h=4: 2662 + 1500 random`, `h=5: 56630`; rational towers `r=3/2, 4/3, 22/7: 1119` each with $\delta = -1$ on the exact 2 subspaces containing $T = \langle x_1, x_2, x_3 \rangle$; symbolic verification of $\alpha$, its image, and $\beta \circ \alpha^{-1}$ for $h=4$).

### Item 2 — Theorem 1(a), Fact 2.3 & Theorem 1(b) (Subspace Predimensions $\delta(W) \ge 0$ for $W \subsetneq D_0$)
- **Proof Audit (`PASS`):**
  - **Theorem 1(a):** $\mathbb{Q}(D_0 \cup E_0(D_0)) \subseteq \Omega$ gives $\operatorname{td} \le h$; inclusion of $y_1 = \ell$ and $E_0(y_j) = w_j$ ($1 \le j \le h-1$, non-empty since $h \ge 2$) gives $\operatorname{td} \ge h$, hence $\delta(D_0) = h - (h+1) = -1$.
  - **Fact 2.3:** Minimal-degree polynomial relation $P(f_1, \dots, f_k) = 0$ over $\mathbb{Q}$ in characteristic $0$ has some $\partial P / \partial X_j \neq 0$ of strictly smaller total degree, hence $\frac{\partial P}{\partial X_j}(f) \neq 0$ in $\Omega$, yielding a non-trivial $\Omega$-linear dependency among rows $\nabla f_j$. Contrapositive gives $\operatorname{td}(f_1, \dots, f_r) \ge \operatorname{rank}_\Omega(\nabla f_1, \dots, \nabla f_r)$.
  - **Theorem 1(b) Step 1 & Step 2:**
    - Verified logarithmic derivatives $\partial_\ell e(q) = 0$, $\partial_{w_m} e(q) = e(q) q_m / w_m$ ($1 \le m \le h-1$) from $e(q)^M = (-1)^{a_0} N^{a_h} \prod_{m=1}^{h-1} w_m^{a_m}$ ($a_m = M q_m \in \mathbb{Z}$, $M \ge 1$, $\operatorname{char}\Omega = 0$, $e(q) \neq 0$).
    - Verified exact index alignment in $\alpha(v) = (i v_1,\ v_\ell,\ w_1 v_\ell + \ell v_1,\ \dots,\ w_{h-1} v_\ell + \ell v_{h-1})$ and $\beta(v) = (0,\ v_1/w_1,\ \dots,\ v_{h-1}/w_{h-1},\ 0)$ for coordinates $0 \dots h$, and injectivity of $\alpha$ ($\ell \neq 0$).
    - **Step 1:** If $\dim_\Omega \mathcal{N} = u$, then $\alpha(\mathcal{N}) = U_\Omega$, so every *rational* $x \in U \subseteq \mathbb{Q}^{h+1}$ satisfies $x = \alpha(v)$ with $\beta(v) \in U_\Omega$. Coordinates $0, 1, 2$ give $x_2 \cdot 1 - x_1 \cdot w_1 + (i x_0) \cdot \ell = 0$ with coefficients in $\mathbb{Q}(i) \subseteq \overline{\mathbb{Q}}$. Since $\ell, w_1$ are algebraically independent over $\overline{\mathbb{Q}}$, $1, w_1, \ell$ are $\mathbb{Q}(i)$-linearly independent, forcing $x_0 = x_1 = x_2 = 0$ on $U$ and hence on $U_\Omega = \operatorname{span}_\Omega(U)$. For $h = 2$, $U = 0$ contradicts $u = h + 1 - k \ge 1$.
    - **Step 2 ($h \ge 3$):** Minimal index $m_0$ with $\exists x \in U, x_{m_0} \neq 0$ satisfies $3 \le m_0 \le h$, so $2 \le m_0 - 1 \le h - 1$ lies strictly inside $\{1, \dots, h-1\}$ where $\beta$ is supported. With $v_1 = v_\ell = 0$, $x_{m_0} = \alpha_{m_0}(v) = \ell v_{m_0 - 1}$, so $\beta_{m_0 - 1}(v) = \frac{x_{m_0}}{\ell w_{m_0 - 1}} \neq 0$, whereas every vector in $U_\Omega$ vanishes at coordinate $m_0 - 1 < m_0$. Contradiction! (Even $k = 0$ holds with $u = h + 1$ and $\dim_\Omega \mathcal{N} = h = u - 1$; Remark 2.4's division by $y_1$ is valid because $E(y_4) = N \ge 2 \neq 1 = E(0) \implies y_1 \neq 0$.)
- **Independent Stress Test (`PASS`):** Symbolic verification of $\alpha$, $\beta$, and Step 2 shift across $h \in \{2, 3, 4, 5, 6\}$; exact symbolic rank check on boundary subspaces $W \subseteq \operatorname{span}_{\mathbb{Q}}(y_0, y_h)$ where $\nabla e \equiv 0$; and exact `QQ_I` Jacobian rank verification across `4,796` adversarial proper subspaces (including all Step-2 critical hyperplanes $x_0 = x_1 = x_2 = 0$ with entries in $\{-3..3\}$ and random subspaces with numerators/denominators up to $10^{12}$ mixing $y_0 = i w_1$ with higher $y_j$). Zero violations.

### Item 3 — Lemmas 1.6, 1.7 & 1.8 (`(LW)`, `(Baker)`, `(AIL) => (4E) => (6E)`)
- **Proof Audit (`PASS`):**
  - Verified $\Lambda = \{x \in F : E(x) \in \overline{\mathbb{Q}}\}$ is a $\mathbb{Q}$-vector space since $F$ is algebraically closed ($E(qx)^m = E(x)^p \in \overline{\mathbb{Q}}$).
  - Verified all edge cases in Lemma 1.6 ($n = 0$; nonzero kernel elements $\lambda_j \in \ker E \subseteq \Lambda$; inhomogeneous constant term $\beta_0 \neq 0$ in `(AIL) => (Baker)` since $\overline{\mathbb{Q}}/\mathbb{Q}$ is algebraic).
  - **Lemma 1.7 (Singular $2\times 2$ subspaces):** Verified $\mathrm{GL}_2(k) \times \mathrm{GL}_2(k)$ reduction of $M_0 \neq 0$ to $\operatorname{diag}(1, 0)$; $\det(M_0 + B) = b_{22} + \det B = 0 \implies b_{22} = 0$ and $\det B = -b_{12} b_{21} = 0$; linearity rules out simultaneous $b_{12} \neq 0$ and $b'_{21} \neq 0$, forcing either $M e_2 = 0$ or $e_2^{\mathsf{T}} M = 0$ on all of $\mathcal{M}$.
  - **Lemma 1.8:** Verified edge case $d = \dim_{\mathbb{Q}} \operatorname{span}(x_i y_j) = 0$ ($x_1 y_1 = 0$ contradicts $\mathbb{Q}$-linear independence), polynomial vanishing of $\det(\sum_{k=1}^d T_k M_k)$ via algebraic independence of $t_1, \dots, t_d \in \Lambda$ under `(AIL)`, and restriction `(4E) => (6E)`.
- **Independent Stress Test (`PASS`):** Tested `1,927` pairs of non-zero rank-1 matrices in $M_2(\mathbb{Q})$, isolating `151` 2-dimensional singular subspaces and verifying every single one possesses a non-zero common right or left rational kernel vector.

### Item 4 — Lemmas 2.1, 2.2 & Divisible Group Homomorphisms $c_0, \dots, c_h$
- **Proof Audit (`PASS`):**
  - **Lemma 2.1:** $1, w_1, \ell, \ell w_1, \dots, \ell w_{h-1}$ are $h+2$ distinct monomials in $\overline{\mathbb{Q}}$-algebraically independent indeterminates, establishing $\overline{\mathbb{Q}}$-linear independence of $1, y_0, \dots, y_h$, $\dim_{\mathbb{Q}} D_0 = h+1$, and $D_0 \cap \overline{\mathbb{Q}} = 0$.
  - **Divisibility & $c_0$:** $\Omega^\times$ is divisible because $\Omega$ is algebraically closed. In characteristic $0$, $\mu(\Omega) \cong \mathbb{Q}/\mathbb{Z}$, and the unique order-2 element $1/2 + \mathbb{Z}$ maps to the unique order-2 root of unity $-1$ under *every* isomorphism $\mathbb{Q}/\mathbb{Z} \xrightarrow{\sim} \mu$; hence $c_0(q) := \phi(q/2 + \mathbb{Z})$ is surjective onto $\mu$ with $c_0(1) = -1$ and $\ker c_0 = 2\mathbb{Z}$.
  - **Lemma 2.2(i)–(iii):** Raising $E_0(y) = 1$ to $m \ge 1$ ($a_j = m q_j \in \mathbb{Z}$) gives $(-1)^{a_0} N^{a_h} \prod_{j=1}^{h-1} w_j^{a_j} = 1$, forcing $a_1 = \dots = a_{h-1} = 0$, then $N^{2 a_h} = 1 \implies a_h = 0$ for every integer $N \ge 2$ (including powers of $2$), and substituting $q_1 = \dots = q_h = 0$ back into $E_0(y) = 1$ (preserving $m$-torsion!) gives $c_0(q_0) = 1 \iff q_0 \in 2\mathbb{Z}$.
- **Independent Stress Test (`PASS`):** Exhaustively verified $(-1)^{a_0} N^{a_h} = 1 \iff (a_h = 0 \land 2 \mid a_0)$ across $N \in \{2, 3, 4, 8, 16, 64, 1024\}$ and $a_0, a_h \in [-10, 10]$.

### Item 5 — Lemmas 3.1, 3.2 & Proposition 3.3 (Free Kernel-Preserving ELA-Closure)
- **Proof Audit (`PASS`):**
  - **Lemma 3.1(e) & (l):** Direct sums $D \oplus \mathbb{Q} a$ ($a \in F \setminus D$) and $D \oplus \mathbb{Q} s$ ($s \notin F \supseteq D$) are well-defined. Kernel preservation in `(e)` holds for all $p \in \mathbb{Z}$ ($t^p = E(md)^{-1} \in F \implies p = 0$). Kernel preservation in `(l)` holds for **both $p > 0$ and $p < 0$**: $b^p = E(-md) \implies (b \cdot E(\frac{m}{p} d))^p = b^p E(md) = 1$ (valid for negative integer exponents $p$ in the abelian group $F^\times$ since $(E(u))^p = E(p u)$ for all $p \in \mathbb{Z}$), so $b \cdot E(\frac{m}{p} d) = \zeta \in \mu \subseteq E(D)$, contradicting $b \notin E(D)$.
  - **Lemma 3.2:** At limit ordinals, finite-dimensional $V$ lands in a single earlier stage $D_{\nu'}$. At successor stages $D_{\nu+1} = D_\nu \oplus \mathbb{Q} z$, any $x' = d' + q z \in V \setminus D_\nu$ ($q \in \mathbb{Q}^\times$) scales in the $\mathbb{Q}$-space $V$ to $x = q^{-1} d' + z = d + z \in V$ ($d \in D_\nu$). Since $L_1 = F_0(V_1 \cup E(V_1)) \subseteq F_\nu$ and $F_\nu(x, E(x)) = F_\nu(z, E(z))$ has $\operatorname{td}/F_\nu = 1$, $\operatorname{td}(x, E(x)/L_1) \ge 1$, establishing (2) by additivity.
  - **Proposition 3.3:** $\Omega$ is countable; algebraic closures of single-transcendental extensions and countable unions preserve countability and algebraic closedness; alternating `(e)`/`(l)` over an enumeration of $F$ gives $F \subseteq D^*$ and $F^\times \subseteq E^*(D^*)$, and iterating $\omega$ times yields a continuous $\omega \cdot \omega$ chain whose union $(K, E)$ is an ELA-field with $D = K$, $E(K) = K^\times$, and $\ker E = \ker E_0$.
- **Independent Stress Test (`PASS`):** Verified exponent cancellation for all $p \in [-12, 12] \setminus \{0\}$, and simulated a 2-step `(e)`+`(l)` free extension over $(\Omega, D_0, E_0)$ ($h=4$), confirming $\delta(V) \ge 0$ when $V \not\supseteq D_0$ and $\delta(V) \ge -1$ when $V \supseteq D_0$ across `300` random subspaces mixing fractional multiples $q \neq 1$ of new generators.

### Item 6 — Theorems 2, 3, 5, 6, Corollaries 4, 7, 8 & Section 6 True Negatives
- **Proof Audit (`PASS`):**
  - **Theorem 3 Inequality Direction:** With $V_0 = V \cap D_0$ and $L_0 = \mathbb{Q}(V_0 \cup E(V_0)) \subseteq \Omega \cap \mathbb{Q}(V \cup E(V))$, tower additivity gives $\operatorname{td}(V \cup E(V)) = \operatorname{td}(L_0) + \operatorname{td}(V \cup E(V) / L_0)$. Because $L_0 \subseteq \Omega$, any subset of $V \cup E(V)$ algebraically independent over $\Omega$ is *a fortiori* algebraically independent over the smaller field $L_0$, so $\operatorname{td}(V \cup E(V) / L_0) \ge \operatorname{td}(V \cup E(V) / \Omega)$ holds in the **strictly valid direction**.
  - **Theorem 5 & Corollary 8 (including $\varpi = -\pi_K$, $c$ odd):** Verified Theorem 5 induction ($j = 0 \implies \varpi$ transcendental; $j = 1$ via $\varpi^m = (-1)^p$; $j \ge 2$ via monomial independence over $\mathbb{Q}(i)$). In Corollary 8, $E(i(\pm \pi_K)) = E(\pm i \pi_K) = -1$ in both sign cases; when $\varpi = -\pi_K$, $E(\lambda - \ell) = -1 = E(i\pi_K)$ forces $\lambda = \ell + c i \pi_K$ with $c \in 2\mathbb{Z}+1$ odd, giving $y'_2 = \varpi \lambda = -(w_1 \ell + c i w_1^2)$. Membership in $D_0$ forces the coefficient $-\varepsilon c i$ of $w_1^2$ to vanish ($c = 0$), which both excludes $\varpi = -\pi_K$ (since $0$ is not odd) and pins $\lambda = \ell$ when $\varpi = +\pi_K$.
  - **Section 5.1 & Theorem 6 (Rational bases $r = p/q > 1$, $\beta = c_r(r)$ across all homomorphisms $c_r$):** Regardless of which divisible extension $c_r : \mathbb{Q} \to \Omega_r^\times$ with $c_r(1) = r$ is chosen (differing on $r = p/q$ by any $q$-th root of unity $\zeta \in \mu_q$), $\beta = c_r(p/q)$ satisfies $\beta^q = c_r(p) = r^p$. Thus $\beta \in \overline{\mathbb{Q}}$, and if $\beta \in \mathbb{Q}$ (even allowing $\beta < 0$ when $q$ is even!), $q v_\rho(\beta) = p v_\rho(r)$ for every prime $\rho \implies q \mid v_\rho(r)$; since $r > 0$ itself is positive, $r = (a/b)^q$ with $a/b > 0$ in lowest terms, forcing $b^q = q$, impossible for $q \ge 2$. Moreover, Theorem 6(a)'s proof uses *only* $\beta \in \overline{\mathbb{Q}} \setminus \mathbb{Q}$ (never requiring $X^q - r^p$ to be irreducible of degree $q$).
  - **Section 6 True Negatives:** Verified all three mandatory rejections: $E(1) = N$ ($\delta(\mathbb{Q} \cdot 1) = -1$, violates `(LW)`), $E(\pi_F) = N$ ($\delta(\operatorname{span}_{\mathbb{Q}}(i\pi_F, \pi_F)) = -1$, violates `(AIL)` and `(Baker)` via $\pi_F + i \cdot (i\pi_F) = 0$), and ${}^3_\lambda r = N$ ($\delta(\operatorname{span}_{\mathbb{Q}}(\lambda, \beta\lambda)) \le -1$, violates `(AIL)` and `(Baker)` via $\beta\lambda - \beta \cdot \lambda = 0$).
- **Independent Stress Test (`PASS`):** Verified `76` `(h, eps, c)` branch configurations in Corollary 8, and tested Theorem 6(a) on the reducible case $r = 9/4$ ($p = 9, q = 4$, where $X^4 - (9/4)^9 = (X^2 - \frac{19683}{512})(X^2 + \frac{19683}{512})$ splits into degree-2 factors) across **all four roots** $\beta \in \{\pm \frac{81\sqrt{6}}{32}, \pm i\frac{81\sqrt{6}}{32}\}$ (`4,476` subspace evaluations in exact `QQ(i, sqrt(6))` domain arithmetic), confirming $\delta = -1$ exclusively on the 2 subspaces containing $T$ and $\delta \ge 0$ on all 1,117 others for every root choice.

### Item 7 — Statement–Claim Alignment & Guardrails (`purposes_round3.md` Part I `T4.1`)
- **Alignment (`PASS`):**
  - Establishes existence of a characteristic-$0$ ELA-field $(K, E)$ with standard cyclic kernel $2 i \pi_K \mathbb{Z}$ satisfying `(LW)`, `(Baker)`, `(AIL)`, `(4E)`, and `(6E)` over all of $K$ while admitting a branch with ${}^4\pi_K = N \in \mathbb{Z}_{\ge 2}$.
  - Assigns the honest O5 novelty tag `routine` (`External / human gate: no`), matching Part I's explicit expectation since `(4E)` and `(6E)` follow routinely from `(AIL)` over any algebraically closed E-field.
  - Explicitly documents in Section 7 that the algebraic E-field barrier does **not** rule out order-theoretic ($\mathbb{R}$-monotonicity / interval enclosures, which settle $h = 2, 3$ in $\mathbb{C}$ despite E2!), complex-analytic (entire growth, Schwarz lemma, zero estimates), or metric Diophantine approximation arguments.
