# T4.1 — The exponential-field barrier for towers of height 4

| Field | Value |
|---|---|
| Deliverable | `T4.1` (Track IV, Silver), `pitower` Round 3 |
| Evidence class | `LLM-audited (unrefereed)` |
| Novelty tag | `routine` (see Appendix A.5 for the dated check) |
| External / human gate | `no` |
| Author | Claude Fable 5.2 (Builder for `T4.1`), 2026-11-28 |
| Judge | Gemini `@redteam-critic`, Protocol 2 (not yet run) |
| Machine check | Section 8: exact computer-algebra corroboration of Theorems 1 and 6. The proofs do not depend on it. |

Sections 1 to 8 contain only definitions, statements, proofs and one executable check.
Commentary on the task brief, on Part I and on later deliverables is confined to Appendix A.

---

## 0. Statements proved

Notation is fixed in Section 1. $N$ is an integer $\ge 2$ and $h \ge 2$ is the height; the case
asked for in `T4.1` is $h = 4$.

**Core claims.**

| # | Claim | Where |
|---|---|---|
| C1 | In the tower configuration $(\Omega, D_0, E_0)$ of height $h$ the $h+1$ tower points span a space $D_0$ with $\delta(D_0) = -1$, and $\delta(W) \ge 0$ for every $\mathbb{Q}$-subspace $W \subsetneq D_0$. | Theorem 1 |
| C2 | $(\Omega, D_0, E_0)$ extends to a countable ELA-field $(K, E)$ with the same kernel $2 i \pi_K \mathbb{Z}$, such that $\operatorname{td}(V \cup E(V) / \Omega) \ge \dim V - \dim (V \cap D_0)$ for every finite-dimensional $V \subseteq K$. | Theorem 2 |
| C3 | In $K$: $\delta(V) \ge \delta(V \cap D_0)$ for every finite-dimensional $V$. Hence $\delta(V) \ge -1$ always, and $\delta(V) \ge 0$ unless $V \supseteq D_0$. | Theorem 3 |
| C4 | $K$ satisfies Lindemann–Weierstrass, Baker's theorem, Algebraic Independence of Logarithms, and Four and Six Exponentials over all of $K$. | Corollary 4 |
| C5 | In $K$ the tower of height $h$ over $\pi_K$ along the branch $\ell$ equals $N$. For $h = 4$: an ELA-field with standard kernel satisfying all statements of C4 has a branch with ${}^4\pi_K = N$. | Theorem 2, Corollary 4 |
| C6 | Conversely, in every exponential field the Schanuel property on the flag of the $h+1$ tower points forces the tower value to be transcendental. So the failure in C1 is forced, and full Schanuel excludes ${}^h\pi_F \in \overline{\mathbb{Q}}$ on every branch. | Theorem 5 |

**Extensions** (each with a complete proof; none is needed for C1–C6).

| # | Claim | Where |
|---|---|---|
| E1 | $K$ satisfies Schanuel's statement for every tuple of length $n \le h$. | Corollary 7 |
| E2 | C1–C6 hold for every height $h \ge 2$, in particular for $h = 2, 3$, where non-integrality of ${}^h\pi$ in $\mathbb{C}$ is known. | Sections 2–4, Section 7 |
| E3 | The analogue for rational bases: an ELA-field with standard kernel satisfying C4 and Schanuel for $n \le 2$ in which ${}^4 r = N$, for every non-integer rational $r > 1$. | Theorem 6 |
| E4 | In $K$ the pair (sign of $\pi_K$, branch of the logarithm) for which the tower of height $h$ is algebraic is unique. | Corollary 8 |

---

## 1. Definitions and formal lemmas

All fields have characteristic $0$. For a field $L$ and a subset $S$ of an extension field,
$\operatorname{td}(S/L)$ is the transcendence degree of $L(S)$ over $L$, and
$\operatorname{td}(S) = \operatorname{td}(S/\mathbb{Q})$. $\dim$ is dimension over $\mathbb{Q}$.
In an algebraically closed field $F$, $\overline{\mathbb{Q}}$ is the algebraic closure of
$\mathbb{Q}$ in $F$ and $\mu$ is its group of roots of unity.

### 1.1 Partial exponential fields

**Definition 1.1** (Kirby [K13], Definition 2.1). A *partial E-field* is a triple $(F, D, E)$:
a field $F$, a $\mathbb{Q}$-linear subspace $D \subseteq F$, and a group homomorphism
$E \colon (D, +) \to (F^\times, \cdot)$. It is an *E-field* (exponential field) if $D = F$.
An *extension* $(F, D, E) \subseteq (F', D', E')$ has $F \subseteq F'$, $D \subseteq D'$ and
$E'|_D = E$. It is *kernel-preserving* if $\ker E' = \ker E$.

**Definition 1.2** ([K13], Definition 2.10; [Z05], Section 2). An *ELA-field* is an E-field
$(F, E)$ with $F$ algebraically closed and $E \colon F \to F^\times$ surjective. A partial E-field
has *standard kernel* if $\ker E = \tau \mathbb{Z}$ with $\tau$ transcendental over $\mathbb{Q}$,
and *full kernel* if $\mu \subseteq E(D)$.

If $(F, D, E)$ has standard kernel $\tau\mathbb{Z}$, $F$ is algebraically closed and
$\mathbb{Q}\tau \subseteq D$, fix $i \in F$ with $i^2 = -1$ and put $\pi_F := \tau / (2i)$.
Then $E(i\pi_F) = E(\tau/2)$ has square $1$ and is not $1$ (as $\tau/2 \notin \tau\mathbb{Z}$),
so $E(i \pi_F) = -1$. Changing the sign of $\tau$ or of $i$ changes the sign of $\pi_F$: the set
$\{\pi_F, -\pi_F\}$ is canonical, a single element of it is not.

### 1.2 Predimension and the Schanuel property

**Definition 1.3** ([Z05], Section 2; [K13], Section 2). For a finite-dimensional
$\mathbb{Q}$-subspace $V \subseteq D$,

$$\delta(V) := \operatorname{td}\big(V \cup E(V)\big) - \dim V .$$

If $v_1, \dots, v_k$ is a basis of $V$ then
$\operatorname{td}(V \cup E(V)) = \operatorname{td}(v_1, \dots, v_k, E(v_1), \dots, E(v_k))$,
because $E(\sum_j \tfrac{p_j}{m} v_j)$ is an $m$-th root of $\prod_j E(v_j)^{p_j}$.

$(F, D, E)$ has the *Schanuel property at* $V$ if $\delta(V) \ge 0$, and the *Schanuel
property* (SP) if this holds for all finite-dimensional $V \subseteq D$. $\mathrm{SC}_n$ is the
Schanuel property at all $V$ with $\dim V \le n$. In $\mathbb{C}$ with the usual exponential, SP
is Schanuel's conjecture and $\mathrm{SC}_n$ is its restriction to tuples of length at most $n$.

### 1.3 Towers along a branch

**Definition 1.4.** Let $(F, D, E)$ be a partial E-field and $\varpi, \lambda \in F$ with
$\lambda \in D$ and $E(\lambda) = \varpi$ ("$\lambda$ is a logarithm of $\varpi$"; a *branch*).
Put $w_0 := 1$, $w_1 := \varpi$, and $w_{j+1} := E(w_j \lambda)$ as long as $w_j \lambda \in D$.
The *tower of height $h$ over $\varpi$ along $\lambda$* is ${}^h_\lambda\varpi := w_h$.

In $\mathbb{C}$ with $\varpi = \pi$ and $\lambda = \log \pi \in \mathbb{R}$ this is the usual
tetration: $w_2 = \pi^\pi$, $w_3 = \pi^{\pi^\pi}$, $w_4 = {}^4\pi$.

The *tower points* are $y_0 := i\varpi$ and $y_j := w_{j-1}\lambda$ for $1 \le j \le h$, so that
$E(y_j) = w_j$ for $1 \le j \le h$. When $E(i\varpi) = -1$ these are the five points
$i\pi_F,\ \ell_1,\ \pi_F \ell_1,\ w_2 \ell_1,\ w_3 \ell_1$ of the task statement for $h = 4$
(with $\ell_1 = \lambda$). Write $Y_j := \operatorname{span}_{\mathbb{Q}}(y_0, \dots, y_j)$.

### 1.4 The classical statements as properties of an E-field

Let $(F, E)$ be an E-field with $F$ algebraically closed, and let

$$\Lambda := \{ x \in F : E(x) \in \overline{\mathbb{Q}} \},$$

the $\mathbb{Q}$-vector space of *logarithms of algebraic numbers* of $(F, E)$.

**Definition 1.5.** $(F, E)$ satisfies

* **(LW)** if for $\mathbb{Q}$-linearly independent $\alpha_1, \dots, \alpha_n \in \overline{\mathbb{Q}}$
  the elements $E(\alpha_1), \dots, E(\alpha_n)$ are algebraically independent over $\mathbb{Q}$;
* **(Baker)** if for $\mathbb{Q}$-linearly independent $\lambda_1, \dots, \lambda_n \in \Lambda$
  the elements $1, \lambda_1, \dots, \lambda_n$ are linearly independent over $\overline{\mathbb{Q}}$;
* **(AIL)** if $\mathbb{Q}$-linearly independent $\lambda_1, \dots, \lambda_n \in \Lambda$ are
  algebraically independent over $\mathbb{Q}$;
* **(4E)** if for $\mathbb{Q}$-linearly independent $x_1, x_2 \in F$ and $\mathbb{Q}$-linearly
  independent $y_1, y_2 \in F$ at least one of $E(x_i y_j)$ is transcendental over $\mathbb{Q}$;
* **(6E)** the same with three $\mathbb{Q}$-linearly independent $y_1, y_2, y_3$.

For $\mathbb{C}_{\exp}$: (LW) is the Lindemann–Weierstrass theorem, (Baker) is Baker's theorem
(homogeneous and inhomogeneous, qualitative form), (6E) is the Six Exponentials Theorem;
(AIL) and (4E) are open conjectures ([W04], Conjecture 3.3 and the Four Exponentials
Conjecture in §3.1).

Edge cases covered by (Baker) as stated: $n = 0$ is trivial; the $\lambda_j$ may be elements of
the kernel (then $E(\lambda_j) = 1$); the hypothesis is $\mathbb{Q}$-linear independence of the
logarithms, which is the correct form when several logarithms of the same number are allowed.

### 1.5 Formal implications

**Lemma 1.6.** In any E-field with $F$ algebraically closed:
(a) (LW) holds iff SP holds at every finite-dimensional $V \subseteq \overline{\mathbb{Q}}$;
(b) (AIL) holds iff SP holds at every finite-dimensional $V \subseteq \Lambda$;
(c) (AIL) implies (Baker).

*Proof.* (a) For a basis $\alpha$ of $V \subseteq \overline{\mathbb{Q}}$,
$\operatorname{td}(\alpha, E(\alpha)) = \operatorname{td}(E(\alpha))$, so $\delta(V) \ge 0$ iff
the $E(\alpha_j)$ are algebraically independent. (b) For a basis $\lambda$ of $V \subseteq \Lambda$,
$\operatorname{td}(\lambda, E(\lambda)) = \operatorname{td}(\lambda)$. (c) If the $\lambda_j$ are
algebraically independent over $\mathbb{Q}$ they are so over $\overline{\mathbb{Q}}$, and a
non-trivial relation $\beta_0 + \sum \beta_j \lambda_j = 0$ with $\beta_j \in \overline{\mathbb{Q}}$
would be a non-zero polynomial relation over $\overline{\mathbb{Q}}$. $\square$

**Lemma 1.7** (singular $2 \times 2$ spaces). Let $k$ be a field and $\mathcal{M} \subseteq M_2(k)$
a linear subspace all of whose elements have determinant $0$. Then there is a non-zero
$c \in k^2$ with $Mc = 0$ for all $M \in \mathcal{M}$, or a non-zero $c$ with $c^{\mathsf T} M = 0$
for all $M \in \mathcal{M}$.

*Proof.* If $\mathcal{M} = 0$ take any $c$. Otherwise pick $M_0 \ne 0$ in $\mathcal{M}$; it has
rank $1$, so after invertible row and column operations over $k$ (which preserve hypothesis and
conclusion) $M_0 = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$. For $B = (b_{ij}) \in \mathcal{M}$,
$0 = \det(M_0 + B) = b_{22} + \det B = b_{22}$, and then $0 = \det B = -b_{12} b_{21}$.
If some $B$ had $b_{12} \ne 0$ and some $B'$ had $b'_{21} \ne 0$, then $b_{21} = 0 = b'_{12}$ and
$B + B' \in \mathcal{M}$ would have $(1,2)$-entry $b_{12}$ and $(2,1)$-entry $b'_{21}$, both
non-zero: a contradiction. So either all second columns vanish ($M e_2 = 0$) or all second rows
vanish ($e_2^{\mathsf T} M = 0$). $\square$

**Lemma 1.8.** In any E-field with $F$ algebraically closed, (AIL) implies (4E), and (4E)
implies (6E).

*Proof.* Let $x_1, x_2$ and $y_1, y_2$ be as in (4E) and suppose all $x_i y_j \in \Lambda$.
Let $V \subseteq \Lambda$ be their $\mathbb{Q}$-span, with basis $t_1, \dots, t_d$; by (AIL) the
$t_k$ are algebraically independent over $\mathbb{Q}$. Write the matrix $M = (x_i y_j)$ as
$M = \sum_k t_k M_k$ with $M_k \in M_2(\mathbb{Q})$. Since
$\det M = x_1 y_1 x_2 y_2 - x_1 y_2 x_2 y_1 = 0$, the polynomial
$\det(\sum_k T_k M_k) \in \mathbb{Q}[T_1, \dots, T_d]$ vanishes at the algebraically independent
point $(t_k)$, so it is the zero polynomial, and every matrix of
$\mathcal{M} := \operatorname{span}_{\mathbb{Q}}(M_k)$ is singular. By Lemma 1.7 there is a
non-zero $c \in \mathbb{Q}^2$ with $M_k c = 0$ for all $k$, or with $c^{\mathsf T} M_k = 0$ for
all $k$. In the first case $x_i (c_1 y_1 + c_2 y_2) = 0$ for $i = 1, 2$; as
$c_1 y_1 + c_2 y_2 \ne 0$, this gives $x_1 = x_2 = 0$, contradicting independence of the $x_i$.
The second case is symmetric. (If $d = 0$ then $x_1 y_1 = 0$, which is impossible.)
(6E) follows from (4E) applied to $y_1, y_2$. $\square$

---

## 2. The tower configuration

Fix $h \ge 2$ and an integer $N \ge 2$.

### 2.1 Construction

Let $\Omega$ be an algebraic closure of the rational function field
$\mathbb{Q}(\ell, w_1, \dots, w_{h-1})$ in $h$ variables. Put $w_0 := 1$, $w_h := N$, and fix
$i \in \Omega$ with $i^2 = -1$. Define

$$y_0 := i w_1, \qquad y_j := w_{j-1}\,\ell \quad (1 \le j \le h), \qquad D_0 := \operatorname{span}_{\mathbb{Q}}(y_0, \dots, y_h).$$

For $h = 4$: $y_0 = i w_1$, $y_1 = \ell$, $y_2 = w_1 \ell$, $y_3 = w_2 \ell$, $y_4 = w_3 \ell$.

**Lemma 2.1.** $1, y_0, \dots, y_h$ are linearly independent over $\overline{\mathbb{Q}}$.
In particular $\dim D_0 = h + 1$ and $D_0 \cap \overline{\mathbb{Q}} = 0$.

*Proof.* Up to the factor $i$ they are the pairwise distinct monomials
$1, w_1, \ell, \ell w_1, \dots, \ell w_{h-1}$ in the algebraically independent elements
$\ell, w_1, \dots, w_{h-1}$. $\square$

The multiplicative group $\Omega^\times$ is divisible, so every homomorphism
$\mathbb{Z} \to \Omega^\times$ extends to $\mathbb{Q}$. Choose group homomorphisms
$c_j \colon (\mathbb{Q}, +) \to \Omega^\times$ with $c_j(1) = w_j$ for $1 \le j \le h$, and
$c_0 \colon \mathbb{Q} \to \mu$ with $c_0(1) = -1$ and $\ker c_0 = 2\mathbb{Z}$ (compose
$q \mapsto q/2 + \mathbb{Z}$ with an isomorphism $\mathbb{Q}/\mathbb{Z} \cong \mu$; then $c_0$ is
onto $\mu$). Define

$$E_0\Big(\sum_{j=0}^{h} q_j y_j\Big) := \prod_{j=0}^{h} c_j(q_j) \qquad (q_j \in \mathbb{Q}).$$

By Lemma 2.1 this is a well-defined homomorphism $D_0 \to \Omega^\times$, with $E_0(y_0) = -1$,
$E_0(y_j) = w_j$ for $1 \le j \le h - 1$, and $E_0(y_h) = N$.

**Lemma 2.2.** For $y = \sum q_j y_j \in D_0$:
(i) $E_0(y) \in \overline{\mathbb{Q}}$ iff $q_1 = \dots = q_{h-1} = 0$;
(ii) $\ker E_0 = 2 y_0 \mathbb{Z} = 2 i w_1 \mathbb{Z}$: the kernel is standard, with
$\pi_{\Omega} = w_1$;
(iii) $\mu \subseteq E_0(D_0)$ (full kernel).

*Proof.* Choose $m \ge 1$ with $a_j := m q_j \in \mathbb{Z}$. Then
$E_0(y)^m = (-1)^{a_0} N^{a_h} \prod_{j=1}^{h-1} w_j^{a_j}$. As $w_1, \dots, w_{h-1}$ are
algebraically independent, this is algebraic iff $a_1 = \dots = a_{h-1} = 0$: (i).
If $E_0(y) = 1$ then, by (i), $(-1)^{a_0} N^{a_h} = 1$, so $N^{2 a_h} = 1$ and $a_h = 0$ because
$N \ge 2$. Hence $y = q_0 y_0$ and $c_0(q_0) = 1$, i.e. $q_0 \in 2\mathbb{Z}$: (ii), and
$2 i w_1$ is transcendental. (iii): $E_0(\mathbb{Q} y_0) = c_0(\mathbb{Q}) = \mu$. $\square$

So $(\Omega, D_0, E_0)$ is a partial E-field with standard and full kernel in which $\ell$ is a
logarithm of $\pi_\Omega = w_1$ and, in the notation of Definition 1.4 with $\lambda = \ell$,

$${}^{j}_{\ell}\pi_\Omega = w_j \ (j < h), \qquad {}^{h}_{\ell}\pi_\Omega = E_0(w_{h-1}\ell) = N .$$

### 2.2 The predimension of every subspace

**Theorem 1.** In $(\Omega, D_0, E_0)$:

* (a) $\operatorname{td}(D_0 \cup E_0(D_0)) = h$, hence $\delta(D_0) = h - (h+1) = -1$;
* (b) $\delta(W) \ge 0$ for every $\mathbb{Q}$-subspace $W \subsetneq D_0$.

*Proof of (a).* The field $\mathbb{Q}(D_0 \cup E_0(D_0))$ lies in $\Omega$, of transcendence
degree $h$, and contains the $h$ algebraically independent elements $y_1 = \ell$ and
$E_0(y_j) = w_j$, $1 \le j \le h-1$. $\square$

The proof of (b) uses derivations. The partial derivations $\partial_\ell, \partial_{w_1}, \dots,
\partial_{w_{h-1}}$ of $\mathbb{Q}(\ell, w_1, \dots, w_{h-1})$ extend uniquely to derivations of
the algebraic extension $\Omega$, and vanish on $\overline{\mathbb{Q}}$. For $f \in \Omega$ write
$\nabla f := (\partial_\ell f, \partial_{w_1} f, \dots, \partial_{w_{h-1}} f) \in \Omega^{h}$.

**Fact 2.3.** If $f_1, \dots, f_r \in \Omega$ and the matrix with rows $\nabla f_1, \dots, \nabla f_r$
has rank $\rho$ over $\Omega$, then $\operatorname{td}(f_1, \dots, f_r) \ge \rho$.

*Proof.* It suffices to show that algebraically dependent $f_1, \dots, f_k$ have linearly
dependent gradients. Let $P \in \mathbb{Q}[X_1, \dots, X_k]$ be non-zero of least total degree with
$P(f) = 0$. Applying each derivation gives $\sum_j \tfrac{\partial P}{\partial X_j}(f)\, \nabla f_j = 0$.
$P$ is not constant, so some $\partial P / \partial X_j$ is a non-zero polynomial of smaller
degree, and by minimality it does not vanish at $f$. $\square$

*Proof of (b).* For $q = (q_0, \dots, q_h) \in \mathbb{Q}^{h+1}$ put $y(q) := \sum q_j y_j$ and
$e(q) := E_0(y(q))$. From $y(q) = q_0 i w_1 + \ell \sum_{j=1}^{h} q_j w_{j-1}$:

$$\partial_\ell\, y(q) = \sum_{j=1}^{h} q_j w_{j-1}, \qquad \partial_{w_1} y(q) = q_0 i + q_2 \ell, \qquad \partial_{w_m} y(q) = q_{m+1} \ell \ \ (2 \le m \le h-1).$$

From $e(q)^m = (-1)^{a_0} N^{a_h} \prod_{j=1}^{h-1} w_j^{a_j}$ (proof of Lemma 2.2), logarithmic
differentiation gives

$$\partial_\ell\, e(q) = 0, \qquad \partial_{w_m} e(q) = e(q)\, \frac{q_m}{w_m} \ \ (1 \le m \le h-1).$$

For $v = (v_\ell, v_1, \dots, v_{h-1}) \in \Omega^{h}$ define $\alpha(v), \beta(v) \in \Omega^{h+1}$,
with coordinates indexed by $0, \dots, h$:

$$\alpha(v) := \big(\, i v_1,\ \ v_\ell,\ \ w_1 v_\ell + \ell v_1,\ \ w_2 v_\ell + \ell v_2,\ \dots,\ w_{h-1} v_\ell + \ell v_{h-1} \big),$$
$$\beta(v) := \big(\, 0,\ \ v_1 / w_1,\ \ v_2 / w_2,\ \dots,\ v_{h-1} / w_{h-1},\ \ 0 \,\big).$$

So $\alpha_0 = i v_1$, $\alpha_1 = v_\ell$, $\alpha_j = w_{j-1} v_\ell + \ell v_{j-1}$ for
$2 \le j \le h$, and $\beta_j = v_j / w_j$ for $1 \le j \le h-1$, $\beta_0 = \beta_h = 0$.
Collecting the formulas above, with $\langle\cdot,\cdot\rangle$ the standard bilinear pairing,

$$\langle \nabla y(q), v \rangle = \sum_{j=0}^{h} q_j\, \alpha_j(v), \qquad \langle \nabla e(q), v \rangle = e(q) \sum_{j=0}^{h} q_j\, \beta_j(v). \tag{1}$$

The map $\alpha \colon \Omega^h \to \Omega^{h+1}$ is injective: $\alpha(v) = 0$ gives $v_1 = 0$
(coordinate $0$), $v_\ell = 0$ (coordinate $1$), and then $\ell v_{j-1} = 0$ for $2 \le j \le h$.

Let $W \subsetneq D_0$ have dimension $k$, let $W_{\mathbb{Q}} \subseteq \mathbb{Q}^{h+1}$ be the
space of coordinate vectors of its elements, and let $q^{(1)}, \dots, q^{(k)}$ be a basis of
$W_{\mathbb{Q}}$. Let $M_W$ be the $2k \times h$ matrix with rows $\nabla y(q^{(s)})$ and
$\nabla e(q^{(s)})$. By Fact 2.3, $\operatorname{td}(W \cup E_0(W)) \ge \operatorname{rank} M_W = h - \dim \mathcal{N}$,
where $\mathcal{N} := \{ v \in \Omega^h : M_W v = 0 \}$. Let
$U := \{ x \in \mathbb{Q}^{h+1} : x \cdot q = 0 \text{ for all } q \in W_{\mathbb{Q}} \}$, of
dimension $u := h + 1 - k \ge 1$, and let $U_\Omega \subseteq \Omega^{h+1}$ be its $\Omega$-span,
which is the set of $x \in \Omega^{h+1}$ with $x \cdot q = 0$ for all $q \in W_{\mathbb{Q}}$.
By (1), and because $e(q) \ne 0$,

$$\mathcal{N} = \{ v \in \Omega^h : \alpha(v) \in U_\Omega \ \text{and}\ \beta(v) \in U_\Omega \}.$$

**Claim.** $\dim_\Omega \mathcal{N} \le u - 1$.

Granting the claim, $\operatorname{td}(W \cup E_0(W)) \ge h - (u - 1) = k$, i.e. $\delta(W) \ge 0$.

*Proof of the claim.* Since $\alpha$ is injective and $\alpha(\mathcal{N}) \subseteq U_\Omega$,
$\dim \mathcal{N} \le u$, with equality only if $\alpha(\mathcal{N}) = U_\Omega$. Suppose equality.
Then every $x \in U$ is $\alpha(v)$ for some $v \in \mathcal{N}$, and for that $v$,
$\beta(v) \in U_\Omega$.

*Step 1.* Let $x = \alpha(v) \in U$. Then $x_0 = i v_1$, $x_1 = v_\ell$ and
$x_2 = w_1 v_\ell + \ell v_1 = w_1 x_1 - i \ell x_0$. As $x_0, x_1, x_2 \in \mathbb{Q}$ and
$1, w_1, \ell$ are linearly independent over $\mathbb{Q}(i)$, this forces $x_0 = x_1 = x_2 = 0$.
So every element of $U$, and hence of $U_\Omega$, has coordinates $0, 1, 2$ equal to $0$.
If $h = 2$ this says $U = 0$, contradicting $u \ge 1$.

*Step 2* ($h \ge 3$). For $x = \alpha(v) \in U$ we now have $v_1 = 0$, $v_\ell = 0$ and
$x_j = \ell v_{j-1}$ for $3 \le j \le h$, hence $\beta_j(v) = x_{j+1} / (\ell w_j)$ for
$2 \le j \le h-1$ and $\beta_0(v) = \beta_1(v) = \beta_h(v) = 0$. Let $m_0$ be the least index
for which some $x \in U$ has $x_{m_0} \ne 0$; by Step 1 and $U \ne 0$, $3 \le m_0 \le h$. Take
such an $x$ and its $v$. Then $\beta_{m_0 - 1}(v) = x_{m_0} / (\ell w_{m_0 - 1}) \ne 0$, with
$2 \le m_0 - 1 \le h - 1$. But every element of $U_\Omega$ vanishes in all coordinates below
$m_0$. So $\beta(v) \notin U_\Omega$, a contradiction. $\square$

**Remark 2.4** (the case $h = 4$ in the notation of the task). In any partial E-field in which
the five points exist with $E(y_0) = -1$ and $E(y_4) = N$,

$$y_2 = -i\, y_0 y_1, \qquad E(y_1) = -i\, y_0, \qquad E(y_2) = y_3 / y_1, \qquad E(y_3) = y_4 / y_1,$$

so all ten elements $y_j, E(y_j)$ lie in $\mathbb{Q}(i, y_0, y_1, y_3, y_4)$ and
$\operatorname{td} \le 4$, whatever the field. Hence $\delta(Y_4) \le 4 - \dim Y_4$, which is
negative exactly when the five points are $\mathbb{Q}$-linearly independent. Theorem 1 adds that
in the free configuration nothing else goes wrong: for example, each of the five coordinate
hyperplanes $\operatorname{span}(y_j : j \ne s)$ has transcendence degree exactly $4$.

---

## 3. Free extensions

**Lemma 3.1** (one step). Let $(F, D, E)$ be a partial E-field with $F$ algebraically closed
and $\mu \subseteq E(D)$.

* **(e)** Let $a \in F \setminus D$. Let $F'$ be an algebraic closure of $F(t)$ with $t$
  transcendental over $F$, $D' := D \oplus \mathbb{Q} a$, $c \colon \mathbb{Q} \to F'^\times$ a
  homomorphism with $c(1) = t$, and $E'(d + q a) := E(d)\, c(q)$.
* **(l)** Let $b \in F^\times \setminus E(D)$. Let $F'$ be an algebraic closure of $F(s)$ with
  $s$ transcendental over $F$, $D' := D \oplus \mathbb{Q} s$, $c \colon \mathbb{Q} \to F^\times$
  a homomorphism with $c(1) = b$, and $E'(d + q s) := E(d)\, c(q)$.

In both cases $(F', D', E')$ is a partial E-field extending $(F, D, E)$, $F'$ is algebraically
closed, $\mu \subseteq E'(D')$, $\ker E' = \ker E$, and the new basis element $z$ ($z = a$,
resp. $z = s$) satisfies: exactly one of $z, E'(z)$ lies in $F$, and
$\operatorname{td}(z, E'(z) / F) = 1$.

*Proof.* The sums are direct: in (e) because $D$ is a $\mathbb{Q}$-space not containing $a$, in
(l) because $s \notin F \supseteq D$. So $E'$ is a well-defined homomorphism extending $E$.
The statements about $z$ are clear ($E'(a) = t$; $E'(s) = b$).

Kernel in (e): let $E(d)\, c(p/m) = 1$. Raising to the power $m$, $E(md)\, t^{p} = 1$, so
$t^p \in F$ and $p = 0$; then $d \in \ker E$.

Kernel in (l): let $E(d)\, c(p/m) = 1$ and suppose $p \ne 0$. Raising to the power $m$,
$b^p = E(-md)$. Then $\big(b \cdot E(md/p)\big)^p = b^p E(md) = 1$, so $b\, E(md/p) = \zeta \in \mu$.
By hypothesis $\zeta = E(d_\zeta)$ for some $d_\zeta \in D$, whence
$b = E(d_\zeta - md/p) \in E(D)$, contrary to the choice of $b$. So $p = 0$ and $d \in \ker E$. $\square$

**Lemma 3.2** (relative Schanuel property along a chain). Let $\theta$ be an ordinal and
$(F_\nu, D_\nu, E_\nu)_{\nu \le \theta}$ an increasing chain of partial E-fields which is
continuous (unions at limit ordinals) and in which every successor step is trivial or of type
(e) or (l) of Lemma 3.1. Then for every $\nu \le \theta$ and every finite-dimensional
$\mathbb{Q}$-subspace $V \subseteq D_\nu$,

$$\operatorname{td}\big(V \cup E_\nu(V) \,/\, F_0\big) \ \ge\ \dim V - \dim (V \cap D_0). \tag{2}$$

*Proof.* Induction on $\nu$. For $\nu = 0$ the right side is $0$. If $\nu$ is a limit, a
finite-dimensional $V \subseteq D_\nu$ lies in some $D_{\nu'}$, $\nu' < \nu$. Let
$D_{\nu+1} = D_\nu \oplus \mathbb{Q} z$ as in Lemma 3.1 and $V \subseteq D_{\nu+1}$. Put
$V_1 := V \cap D_\nu$. If $V = V_1$ use the induction hypothesis. Otherwise
$V = V_1 \oplus \mathbb{Q} x$ with $x = d + z$, $d \in D_\nu$ (after scaling). Since
$d, E(d) \in F_\nu$, the pair $(x, E(x)) = (d + z,\ E(d) E(z))$ generates the same field over
$F_\nu$ as $(z, E(z))$, of transcendence degree $1$. The field
$L_1 := F_0(V_1 \cup E(V_1))$ is contained in $F_\nu$, so $x, E(x)$ are not both algebraic over
$L_1$. Therefore

$$\operatorname{td}(V \cup E(V) / F_0) \ \ge\ \operatorname{td}(L_1 / F_0) + 1 \ \ge\ \dim V_1 - \dim(V_1 \cap D_0) + 1 \ =\ \dim V - \dim (V \cap D_0),$$

using $\dim V = \dim V_1 + 1$ and $V \cap D_0 = V_1 \cap D_0$ (as $D_0 \subseteq D_\nu$). $\square$

**Proposition 3.3** (free ELA-closure; compare [K13], Construction 2.13 and Lemma 2.14).
Let $(F_0, D_0, E_0)$ be a partial E-field with $F_0$ countable and algebraically closed and
$\mu \subseteq E_0(D_0)$. Then there is a countable ELA-field $(K, E)$ extending it, with
$\ker E = \ker E_0$, which is the union of a chain as in Lemma 3.2 starting at
$(F_0, D_0, E_0)$. In particular (2) holds for every finite-dimensional $V \subseteq K$.

*Proof.* Call a countable partial E-field *good* if its field is algebraically closed and
$\mu$ lies in the image. Given a good $(F, D, E)$, enumerate $F = \{x_0, x_1, \dots\}$ and build
an $\omega$-chain of good partial E-fields starting from it: at step $2n$, if $x_n$ is not in the
current domain apply (e) with $a = x_n$; at step $2n+1$, if $x_n \ne 0$ is not in the current
image apply (l) with $b = x_n$; otherwise do nothing. Lemma 3.1 keeps everything good and the
kernel fixed. Let $(F^*, D^*, E^*)$ be the union: it is good, has the same kernel,
$F \subseteq D^*$ and $F^\times \subseteq E^*(D^*)$. Iterate:
$F_0 \subseteq F_0^* \subseteq F_0^{**} \subseteq \cdots$, and let $(K, D, E)$ be the union.
Every element of $K$ lies in some stage, hence in the domain of the next: $D = K$. Likewise
$E(K) = K^\times$. $K$ is an increasing union of algebraically closed fields, so it is
algebraically closed. A kernel element lies in the domain of some stage, so $\ker E = \ker E_0$.
Concatenating the $\omega$ chains gives a continuous chain indexed by $\omega \cdot \omega$
of the kind required. $\square$

---

## 4. The barrier field

**Theorem 2.** Let $(\Omega, D_0, E_0)$ be the tower configuration of height $h$ (Section 2).
There is a countable ELA-field $(K, E)$ of characteristic $0$ extending it such that

* (a) $\ker E = 2 i \pi_K \mathbb{Z}$ with $\pi_K := w_1$ transcendental (standard kernel), and
  $E(i\pi_K) = -1$;
* (b) $\ell$ is a logarithm of $\pi_K$ and ${}^{h}_{\ell}\pi_K = N$;
* (c) for every finite-dimensional $\mathbb{Q}$-subspace $V \subseteq K$,
  $\operatorname{td}(V \cup E(V) / \Omega) \ge \dim V - \dim(V \cap D_0)$.

*Proof.* $\Omega$ is countable and algebraically closed and, by Lemma 2.2, the configuration
has full kernel $2 i w_1 \mathbb{Z}$. Apply Proposition 3.3. (b) holds because $E$ extends
$E_0$. $\square$

In the terminology of [K13] (Definition 2.2), (c) says that $K$ is a *strong* extension of the
tower configuration: $\Omega$ is algebraic over $D_0 \cup E_0(D_0)$, so transcendence degree over
$\Omega$ equals transcendence degree over $D_0 \cup E_0(D_0)$.

**Theorem 3** (the only obstruction). In the field $K$ of Theorem 2, for every
finite-dimensional $\mathbb{Q}$-subspace $V \subseteq K$:

$$\delta(V) \ \ge\ \delta(V \cap D_0).$$

Consequently $\delta(V) \ge 0$ unless $V \supseteq D_0$; $\delta(V) \ge -1$ in all cases; and
$\delta(D_0) = -1$.

*Proof.* Put $V_0 := V \cap D_0$ and $L_0 := \mathbb{Q}(V_0 \cup E(V_0)) \subseteq \Omega$. Then

$$\operatorname{td}(V \cup E(V)) = \operatorname{td}(L_0) + \operatorname{td}(V \cup E(V) / L_0) \ \ge\ \operatorname{td}(L_0) + \operatorname{td}(V \cup E(V) / \Omega) \ \ge\ \operatorname{td}(L_0) + \dim V - \dim V_0,$$

the first inequality because $L_0 \subseteq \Omega$, the second by Theorem 2(c). Subtracting
$\dim V$ gives $\delta(V) \ge \delta(V_0)$. If $V \not\supseteq D_0$ then $V_0 \subsetneq D_0$ and
$\delta(V_0) \ge 0$ by Theorem 1(b); if $V \supseteq D_0$ then $V_0 = D_0$ and
$\delta(V_0) = -1$ by Theorem 1(a). $\square$

**Corollary 4.** The ELA-field $K$ satisfies (LW), (AIL), (Baker), (4E) and (6E).

*Proof.* By Lemma 2.1, $D_0 \cap \overline{\mathbb{Q}} = 0$, so no subspace of
$\overline{\mathbb{Q}}$ contains $D_0$; by Theorem 3 SP holds at all of them, which is (LW) by
Lemma 1.6(a). By Lemma 2.2(i), $y_1 \in D_0 \setminus \Lambda$ (as $E(y_1) = w_1$ is
transcendental), so no subspace of $\Lambda$ contains $D_0$; SP holds at all of them, which is
(AIL) by Lemma 1.6(b). (Baker) follows by Lemma 1.6(c), and (4E), (6E) by Lemma 1.8. $\square$

Theorem 2 and Corollary 4 with $h = 4$ answer the question of `T4.1` affirmatively: there is an
algebraically closed exponential field of characteristic $0$ with surjective exponential and
standard cyclic kernel $2 i \pi_K \mathbb{Z}$ which satisfies the statements of
Lindemann–Weierstrass, of Baker's theorem, of the conjecture on algebraic independence of
logarithms of algebraic numbers, and Four and Six Exponentials over the whole field, and in
which ${}^4\pi_K = N$ along one branch of the logarithm.

**Theorem 5** (the failure is forced). Let $(F, D, E)$ be a partial E-field containing $i$ with
$i^2 = -1$. Let $\varpi, \lambda \in F$ with $i\varpi, \lambda \in D$, $E(i\varpi) = -1$ and
$E(\lambda) = \varpi$, and suppose the tower $w_1, \dots, w_h$ along $\lambda$ is defined
(Definition 1.4), $h \ge 1$. If $\delta(Y_j) \ge 0$ for all $0 \le j \le h$, then
$\lambda, w_1, \dots, w_h$ are algebraically independent over $\mathbb{Q}$. In particular
${}^{h}_{\lambda}\varpi = w_h$ is transcendental.

*Proof.* $\varpi = E(\lambda) \ne 0$, so $\dim Y_0 = 1$, and $\delta(Y_0) \ge 0$ gives
$\operatorname{td}(i\varpi, -1) \ge 1$: $w_1 = \varpi$ is transcendental. Let $1 \le j \le h$ and
assume: $w_1$ is transcendental if $j = 1$; $\lambda, w_1, \dots, w_{j-1}$ are algebraically
independent if $j \ge 2$.

*The points $y_0, \dots, y_j$ are $\mathbb{Q}$-linearly independent.* For $j = 1$: if
$a\, i\varpi + b \lambda = 0$ with rational $(a, b) \ne 0$ then $b \ne 0$, so $m\lambda = p\, i\varpi$
with integers $m \ne 0$ and $p$, and applying $E$ gives $\varpi^m = (-1)^p$: $\varpi$ would be
algebraic. For $j \ge 2$: a relation $a_0 i w_1 + \lambda (a_1 + a_2 w_1 + \dots + a_j w_{j-1}) = 0$
is a linear relation over $\mathbb{Q}(i)$ between the distinct monomials
$w_1, \lambda, \lambda w_1, \dots, \lambda w_{j-1}$ in algebraically independent elements, so all
$a_s = 0$.

Hence $\dim Y_j = j + 1$ and $\delta(Y_j) \ge 0$ gives $\operatorname{td}(Y_j \cup E(Y_j)) \ge j + 1$.
That field is algebraic over $\mathbb{Q}(\lambda, w_1, \dots, w_j)$, so these $j + 1$ elements are
algebraically independent. This is the hypothesis for $j + 1$, and for $j = h$ the conclusion. $\square$

So an exponential field with standard kernel that satisfies SP (for instance any of Zilber's
pseudo-exponential fields, where SP is an axiom: [K13], Definition 6.3) has ${}^{h}_{\lambda}(\pm\pi_F)$
transcendental for every branch $\lambda$ and every $h$. In $K$ the Schanuel property fails, and
by Theorem 3 it fails only at the spaces containing $D_0$.

---

## 5. Extensions

**Corollary 7** (E1). $K$ satisfies $\mathrm{SC}_n$ for all $n \le h$. For $h = 4$: Schanuel's
statement holds in $K$ for all tuples of length at most $4$.

*Proof.* A space of dimension $\le h$ cannot contain $D_0$, of dimension $h + 1$. Apply
Theorem 3. $\square$

Each of the following is an instance of $\mathrm{SC}_n$ with $n \le 3$, or of (LW) or (AIL), so
it holds in $K$ when $h \ge 3$ (the first three when $h = 2$):

* $E(\alpha)$ is transcendental for algebraic $\alpha \ne 0$ ($\mathrm{SC}_1$; Hermite–Lindemann);
* for $\lambda \in \Lambda \setminus \{0\}$ and algebraic irrational $\beta$, $E(\beta\lambda)$ is
  transcendental ((Baker): otherwise $\lambda$ and $\beta\lambda$ would be $\mathbb{Q}$-independent
  elements of $\Lambda$ with a $\overline{\mathbb{Q}}$-linear relation; Gel'fond–Schneider);
* $\pi_K$ and $E(\pi_K)$ are algebraically independent ($\mathrm{SC}_2$ at $(i\pi_K, \pi_K)$);
* for $\lambda \in \Lambda \setminus \{0\}$ and cubic irrational $\beta$, the elements
  $\lambda, E(\beta\lambda), E(\beta^2\lambda)$ are algebraically independent ($\mathrm{SC}_3$).

**E2** (other heights). Sections 2 to 4 were carried out for every $h \ge 2$. For $h = 2$ they
give an ELA-field with standard kernel satisfying (LW), (Baker), (AIL), (4E), (6E) and
$\mathrm{SC}_2$ in which $\pi_K^{\pi_K} = E(\pi_K \ell) = N$; for $h = 3$, one satisfying also
$\mathrm{SC}_3$ in which ${}^3_\ell \pi_K = N$.

**Corollary 8** (E4: the branch is unique). In $K$, let $\varpi \in \{\pi_K, -\pi_K\}$ and let
$\lambda \in K$ be any logarithm of $\varpi$. Then ${}^{h}_{\lambda}\varpi$ is algebraic over
$\mathbb{Q}$ iff $(\varpi, \lambda) = (\pi_K, \ell)$.

*Proof.* "If" is Theorem 2(b). Let ${}^{h}_{\lambda}\varpi$ be algebraic, with tower points
$y'_0, \dots, y'_h$ and flag $Y'_j$. Here $E(i\varpi) = E(\pm i\pi_K) = -1$, so Theorem 5
applies: $\delta(Y'_j) < 0$ for some $j \le h$. By Theorem 3, $Y'_j \supseteq D_0$; as
$\dim Y'_j \le j + 1 \le h + 1 = \dim D_0$, we get $j = h$ and $Y'_h = D_0$. In particular
$y'_2 = \varpi\lambda \in D_0$. Since $E(\lambda - \ell) = \pm 1$ and
$\ker E = 2 i \pi_K \mathbb{Z}$, $\lambda = \ell + c\, i \pi_K$ with $c \in \mathbb{Z}$, and
$c$ is even iff $\varpi = \pi_K$. So $\varpi\lambda = \pm (w_1 \ell + c\, i\, w_1^2)$. Every element
of $D_0$ is $q_0 i w_1 + \ell (q_1 + q_2 w_1 + \dots + q_h w_{h-1})$; comparing coefficients of
the monomial $w_1^2$ in the algebraically independent $\ell, w_1, \dots, w_{h-1}$ gives $c = 0$.
Then $\lambda = \ell$ and $\varpi = E(\ell) = \pi_K$. $\square$

### 5.1 Rational bases (E3)

Let $r = p/q > 1$ be a rational number in lowest terms with $q \ge 2$, and $N \ge 2$ an integer.

Let $\Omega_r$ be an algebraic closure of $\mathbb{Q}(\tau, \lambda, \gamma)$ (three variables).
Choose homomorphisms $c_\tau \colon \mathbb{Q} \to \mu$ onto $\mu$ with kernel $\mathbb{Z}$, and
$c_r, c_\gamma, c_N \colon \mathbb{Q} \to \Omega_r^\times$ with $c_r(1) = r$,
$c_\gamma(1) = \gamma$, $c_N(1) = N$. Put

$$\beta := c_r(r), \qquad x_0 := \tau, \quad x_1 := \lambda, \quad x_2 := \beta\lambda, \quad x_3 := \gamma\lambda, \qquad D_r := \operatorname{span}_{\mathbb{Q}}(x_0, x_1, x_2, x_3).$$

$\beta$ is a $q$-th root of $r^p$, hence algebraic. *It is irrational*: if $\beta \in \mathbb{Q}$
then $r^p$ is a $q$-th power in $\mathbb{Q}$, so $q \mid p\, v_\rho(r)$ for every prime $\rho$,
so $q \mid v_\rho(r)$ (as $\gcd(p, q) = 1$), so $r = (a/b)^q$ with $a/b > 0$ in lowest terms, and the
denominator of $r$ is $b^q = q$; this is impossible, because $b \ge 2$ gives $b^q \ge 2^q > q$ and
$b = 1$ gives $q = 1$. Hence $1, \beta, \gamma$ are $\mathbb{Q}$-linearly independent, the $x_j$
are $\mathbb{Q}$-linearly independent, and $D_r \cap \overline{\mathbb{Q}} = 0$. Define

$$E_r(q_0 x_0 + q_1 x_1 + q_2 x_2 + q_3 x_3) := c_\tau(q_0)\, c_r(q_1)\, c_\gamma(q_2)\, c_N(q_3).$$

Then $E_r(x_1) = r$, $E_r(r \lambda) = \beta$, $E_r(\beta\lambda) = \gamma$ and
$E_r(\gamma\lambda) = N$: along the branch $\lambda$ of the logarithm of $r$,
${}^2_\lambda r = \beta$, ${}^3_\lambda r = \gamma$ and ${}^4_\lambda r = N$.

*Kernel.* Let $E_r(y) = 1$, $y = \sum q_j x_j$, and $a_j = m q_j \in \mathbb{Z}$. Then
$1 = E_r(y)^m = r^{a_1} \gamma^{a_2} N^{a_3}$ (as $c_\tau(a_0) = 1$), so $a_2 = 0$ ($\gamma$ is
transcendental) and $r^{a_1} N^{a_3} = 1$. Then $a_1 = a_3 = 0$: if $a_1 \ne 0$, say $a_1 > 0$
after inverting, then either $p^{a_1} N^{a_3} = q^{a_1}$ with $a_3 \ge 0$, so $p \mid q^{a_1}$ and
$p = 1$, or $p^{a_1} = q^{a_1} N^{-a_3}$ with $a_3 < 0$, so $q \mid p^{a_1}$ and $q = 1$; both
contradict $p > q \ge 2$, $\gcd(p,q) = 1$; and $a_1 = 0$ forces $N^{a_3} = 1$, $a_3 = 0$. So
$y = q_0 \tau$ with $c_\tau(q_0) = 1$, i.e. $q_0 \in \mathbb{Z}$: $\ker E_r = \tau \mathbb{Z}$,
standard, and the kernel is full because $c_\tau$ is onto $\mu$. The same computation shows
$E_r(y) \in \overline{\mathbb{Q}}$ iff $q_2 = 0$.

Let $T := \operatorname{span}_{\mathbb{Q}}(x_1, x_2, x_3) = \lambda \cdot \operatorname{span}_{\mathbb{Q}}(1, \beta, \gamma)$.

**Theorem 6.** (a) In $(\Omega_r, D_r, E_r)$, a $\mathbb{Q}$-subspace $W \subseteq D_r$ has
$\delta(W) < 0$ iff $W \supseteq T$, and then $\delta(W) = -1$.
(b) There is a countable ELA-field $(K_r, E)$ extending $(\Omega_r, D_r, E_r)$ with kernel
$\tau\mathbb{Z}$ such that $\delta(V) \ge \delta(V \cap D_r)$ for all finite-dimensional
$V \subseteq K_r$; in particular $\delta(V) \ge 0$ unless $V \supseteq T$.
(c) $K_r$ satisfies (LW), (AIL), (Baker), (4E), (6E) and $\mathrm{SC}_2$, and
${}^4_\lambda r = N$ in $K_r$.

*Proof.* (a) If $W \supseteq T$ then $W = T$ or $W = D_r$. The field of $T$ is algebraic over
$\mathbb{Q}(\lambda, \gamma)$ and contains $\lambda = x_1$ and $\gamma = E_r(x_2)$: transcendence
degree $2$, dimension $3$. The field of $D_r$ contains also $\tau$: degree $3$, dimension $4$.

Conversely let $W \not\supseteq T$, of dimension $k$, and argue as for Theorem 1 with the
derivations $\partial_\tau, \partial_\lambda, \partial_\gamma$. For $q \in \mathbb{Q}^4$,
$y(q) = q_0 \tau + \lambda (q_1 + q_2 \beta + q_3 \gamma)$ and
$e(q)^m = \zeta\, r^{a_1} \gamma^{a_2} N^{a_3}$ with $\zeta \in \mu$, so
$\nabla y(q) = (q_0,\ q_1 + q_2\beta + q_3\gamma,\ q_3\lambda)$ and
$\nabla e(q) = e(q)\,(0, 0, q_2/\gamma)$. For $v = (v_\tau, v_\lambda, v_\gamma) \in \Omega_r^3$ put

$$A(v) := (v_\tau,\ v_\lambda,\ \beta v_\lambda,\ \gamma v_\lambda + \lambda v_\gamma), \qquad B(v) := (0,\ 0,\ v_\gamma / \gamma,\ 0);$$

then $\langle \nabla y(q), v\rangle = q \cdot A(v)$ and $\langle \nabla e(q), v \rangle = e(q)\, q \cdot B(v)$,
and $A$ is injective. With $U$, $U_\Omega$, $u = 4 - k$ and $\mathcal{N}$ as before,
$\operatorname{td}(W \cup E_r(W)) \ge 3 - \dim\mathcal{N}$ and
$\mathcal{N} = \{ v : A(v), B(v) \in U_\Omega \}$, so it suffices to show
$\dim \mathcal{N} \le u - 1$. Note $W \supseteq T$ iff $U \subseteq \mathbb{Q} e_0$; so here
$U \not\subseteq \mathbb{Q} e_0$, and $u \ge 1$. Suppose $\dim\mathcal{N} = u$; then every
$x \in U$ is $A(v)$ with $B(v) \in U_\Omega$. From $x_1 = v_\lambda$ and $x_2 = \beta v_\lambda = \beta x_1$
with $x_1, x_2$ rational and $\beta$ irrational, $x_1 = x_2 = 0$; so $U_\Omega$ lies in
$\{x_1 = x_2 = 0\}$. Then $v_\lambda = 0$, $v_\gamma = x_3 / \lambda$ and
$B(v) = (0, 0, x_3/(\lambda\gamma), 0) \in U_\Omega$ forces $x_3 = 0$. So $U \subseteq \mathbb{Q} e_0$,
a contradiction.

(b) $\Omega_r$ is countable and algebraically closed with full kernel: apply Proposition 3.3 and
repeat the proof of Theorem 3 with (a) in place of Theorem 1.

(c) $T \cap \overline{\mathbb{Q}} = 0$ and $x_2 \in T \setminus \Lambda$, so no subspace of
$\overline{\mathbb{Q}}$ or of $\Lambda$ contains $T$; spaces of dimension $\le 2$ do not contain
$T$. Apply (b) and Lemmas 1.6 and 1.8. $\square$

In $\mathbb{C}$, Schanuel's statement at the triple $(\log r, r^r \log r, \log N)$ excludes
${}^4 r = N$ (deliverable `T2.2`). Theorem 6 says that in $K_r$ this triple is the only
instance of Schanuel's statement that fails, up to enlarging the span.

---

## 6. True negatives: configurations the method must reject, and does

The construction produces a model with (LW) and (AIL) only when no subspace of
$\overline{\mathbb{Q}}$ or of $\Lambda$ has negative predimension. Three configurations where
the classical theorems forbid the conclusion, and the obstruction that appears:

| Configuration | Subspace $W$ | $\delta(W)$ | Statement violated |
|---|---|---|---|
| $E(1) = N$ ("$e$ algebraic") | $\mathbb{Q}\cdot 1 \subseteq \overline{\mathbb{Q}}$ | $\operatorname{td}(1, N) - 1 = -1$ | (LW) |
| $E(\pi_F) = N$ ("$e^\pi$ algebraic") | $\operatorname{span}(i\pi_F, \pi_F) \subseteq \Lambda$, dimension $2$ | $\operatorname{td}(\pi_F) - 2 = -1$ | (AIL) and (Baker): $\pi_F + i \cdot (i\pi_F) = 0$ |
| ${}^3_\lambda r = N$, $r$ rational non-integer | $\operatorname{span}(\lambda, \beta\lambda) \subseteq \Lambda$, dimension $2$ | $\operatorname{td}(\lambda) - 2 \le -1$ | (AIL) and (Baker): $\beta\lambda - \beta \cdot \lambda = 0$ with $\beta$ algebraic irrational |

In each case the negative subspace lies inside $\overline{\mathbb{Q}}$ or inside $\Lambda$, so no
E-field satisfying (LW) and (Baker) realises the configuration. For the towers of Sections 2 and
5.1 the negative subspace contains a point whose exponential is transcendental ($y_1$, resp.
$x_2$), which is why (LW) and (AIL) survive.

---

## 7. Scope

1. **The barrier is about proof methods, not about truth.** By E2 the same construction gives
   fields with $\pi_K^{\pi_K} = N$ and with ${}^3\pi_K = N$. In $\mathbb{C}$ the numbers $\pi^\pi$
   and $\pi^{\pi^\pi}$ are known not to be integers, by enclosing them between consecutive
   integers. So the existence of $K$ is no evidence that ${}^4\pi \in \mathbb{Z}$ is possible
   in $\mathbb{C}$.
2. **What is excluded.** Any argument that uses only: the field axioms, the functional equation
   of $E$, surjectivity, algebraic closedness, the kernel being $2 i\pi\mathbb{Z}$, and any
   collection of instances of Schanuel's statement none of whose spans contains the $h + 1$
   tower points (in particular (LW), (Baker), (AIL), (4E), (6E) and $\mathrm{SC}_n$ for
   $n \le h$). Such an argument is valid in $K$, where its conclusion fails.
3. **What is not excluded.** $K$ carries no order, no topology and no absolute value compatible
   with $E$. Arguments that use the ordering of $\mathbb{R}$ (enclosures, monotonicity of the
   real exponential, the choice of the real branch of the logarithm), complex analysis (growth
   of entire functions, zero estimates, the Schwarz lemma), or the arithmetic of approximation
   (heights, Liouville-type inequalities) are not statements about the E-field structure alone
   and are untouched. The proofs of the classical theorems in $\mathbb{C}$ are of this kind; only
   their *statements* hold in $K$.
4. **What is not claimed about $K$.** $K$ is the free ELA-closure of a finite configuration. It
   is not claimed to be exponentially-algebraically closed, to have the countable closure
   property, to be unique, or to share any property of $\mathbb{C}_{\exp}$ beyond those proved
   above. It does not satisfy the Schanuel property and is not one of Zilber's fields.
5. **Branches.** $\pi_K$ is defined only up to sign and the logarithm only up to the kernel. By
   Corollary 8 exactly one of these choices gives an algebraic tower of height $h$.

---

## 8. Executable corroboration

The script below checks, in exact arithmetic:

1. for $h = 2, 3, 4, 5$: $\operatorname{td}(D_0 \cup E_0(D_0)) = h$, and $\delta(W) \ge 0$ for every
   proper subspace $W$ whose reduced echelon basis has entries of absolute value at most
   $3, 2, 1, 1$ respectively (60 524 subspaces), and for 1500 random subspaces with $h = 4$;
2. for $r = 3/2, 4/3, 22/7$: among all 1119 subspaces of $D_r$ with echelon entries of absolute
   value at most $2$, the ones with $\delta < 0$ are exactly the two that contain $T$;
3. the formulas for $\alpha$, its image and $\beta \circ \alpha^{-1}$ used in the proof of
   Theorem 1, symbolically, for $h = 4$.

A rank computed at a rational point of the parameter space is a lower bound for the generic
rank, hence (Fact 2.3) for the transcendence degree; upper bounds are parameter counts. The
gradients are obtained by symbolic differentiation of the explicit generators, not from the
formulas of Section 2.

Run on 2026-11-28 with Python 3.12.16 and SymPy 1.14.0 (about 11 s). SHA-256 of the script
text: `de085edfbbc768ae08dd5d675bb53e51cb499a9ea0c8401642ad565bcda7b8a9`. Output:

```text
pi tower h=2: td(D_0)=2, dim=3, delta(D_0)=-1; 114 proper subspaces: all delta >= 0
pi tower h=3: td(D_0)=3, dim=4, delta(D_0)=-1; 1118 proper subspaces: all delta >= 0
pi tower h=4: td(D_0)=4, dim=5, delta(D_0)=-1; 2662 proper subspaces: all delta >= 0
pi tower h=5: td(D_0)=5, dim=6, delta(D_0)=-1; 56630 proper subspaces: all delta >= 0
pi tower h=4: 1500 random proper subspaces with entries in [-9, 9]: all delta >= 0
rational tower r=3/2 (deg beta = 2): 1119 subspaces; delta = -1 exactly on the 2 that contain <x1,x2,x3>, delta >= 0 on all others
rational tower r=4/3 (deg beta = 3): 1119 subspaces; delta = -1 exactly on the 2 that contain <x1,x2,x3>, delta >= 0 on all others
rational tower r=22/7 (deg beta = 7): 1119 subspaces; delta = -1 exactly on the 2 that contain <x1,x2,x3>, delta >= 0 on all others
uniform-proof identities (alpha, its image, tau) verified symbolically for h=4
ALL CHECKS PASSED
```

```python
#!/usr/bin/env python3
"""Exact corroboration of Theorems 1 and 6 of EXPONENTIAL_FIELD_BARRIER.md (T4.1).

Run:  python t41_verify.py        (needs sympy; exact arithmetic only; about 15 s)

Principle.  For elements f_1, ..., f_m of a field Omega = alg. closure of Q(t_1, ..., t_d), with
t_1..t_d algebraically independent over Q, the transcendence degree of Q(f_1..f_m) over Q equals
the rank over Omega of the Jacobian (d f_i / d t_j) (characteristic 0).  The rank at one rational
point of the parameter space can only be smaller than the generic rank, so it is a rigorous LOWER
bound for the transcendence degree.  Upper bounds used below are trivial (number of parameters).

Part 1: tower over pi_F of height h (h = 2, 3, 4, 5).  Parameters l (= ell_1), w_1 (= pi_F),
        w_2, ..., w_{h-1}.  Points y_0 = i*w_1, y_j = w_{j-1}*l (w_0 = 1), E(y_0) = -1,
        E(y_j) = w_j for j < h and E(y_h) = N.
Part 2: tower over a rational base r of height 4.  Parameters tau, lam, gam; beta = r^r is a
        fixed algebraic irrational with beta^d = a.  Points x_0 = tau, x_1 = lam, x_2 = beta*lam,
        x_3 = gam*lam;  E = 1, r, gam, N.
        (Theorem 6: delta < 0 exactly for the subspaces containing <x_1, x_2, x_3>.)
Part 3: the identities used in the proof of Theorem 1, checked symbolically for h = 4.
"""
import itertools
import random
from fractions import Fraction

from sympy import I, Matrix, Rational, diff, log, simplify, symbols
from sympy.polys.domains import QQ_I
from sympy.polys.matrices import DomainMatrix

random.seed(20261128)


def rank_qqi(rows):
    return DomainMatrix.from_Matrix(Matrix(rows), field=True).convert_to(QQ_I).rank()


def echelon_subspaces(n, k, height):
    """Every k-dimensional subspace of Q^n whose reduced row echelon basis, scaled to pivots 1,
    has all free entries in {-height, ..., height}; each such subspace exactly once."""
    vals = range(-height, height + 1)
    for piv in itertools.combinations(range(n), k):
        free = [(r, c) for r, p in enumerate(piv) for c in range(p + 1, n) if c not in piv]
        for choice in itertools.product(vals, repeat=len(free)):
            basis = [[0] * n for _ in range(k)]
            for r, p in enumerate(piv):
                basis[r][p] = 1
            for (r, c), v in zip(free, choice):
                basis[r][c] = v
            yield basis


# ----------------------------------------------------------------------------------- Part 1
def pi_tower_rows(h):
    """Rows d y_j and d log E(y_j) (j = 0..h) at a random rational point, from explicit formulas."""
    l = symbols("l")
    w = symbols("w1:%d" % h) if h > 2 else (symbols("w1"),)
    wfull = (1,) + tuple(w)                                  # w_0 = 1, w_1, ..., w_{h-1}
    ys = [I * wfull[1]] + [wfull[j - 1] * l for j in range(1, h + 1)]
    logE = [0] + [log(wfull[j]) for j in range(1, h)] + [0]  # log(-1), log N are constants
    params = (l,) + tuple(w)
    pt = {p: Rational(random.randint(2, 97), random.randint(2, 89)) for p in params}
    dy = [[diff(y, p).subs(pt) for p in params] for y in ys]
    de = [[diff(e, p).subs(pt) if e != 0 else 0 for p in params] for e in logE]
    return dy, de


def part1():
    for h in (2, 3, 4, 5):
        n = h + 1
        pts = [pi_tower_rows(h) for _ in range(2)]

        def td_lower(basis):
            best = 0
            for dy, de in pts:
                rows = []
                for q in basis:
                    rows.append([sum(q[j] * dy[j][c] for j in range(n)) for c in range(h)])
                    rows.append([sum(q[j] * de[j][c] for j in range(n)) for c in range(h)])
                best = max(best, rank_qqi(rows))
                if best >= len(basis):
                    break
            return best

        full = [[int(i == j) for j in range(n)] for i in range(n)]
        r = td_lower(full)
        assert r == h, (h, r)      # td >= h (certified) and td <= h (h parameters): td = h
        height = {2: 3, 3: 2, 4: 1, 5: 1}[h]
        count = 0
        for k in range(1, n):
            for basis in echelon_subspaces(n, k, height):
                assert td_lower(basis) >= k, ("delta < 0 ?", h, basis)
                count += 1
        print("pi tower h=%d: td(D_0)=%d, dim=%d, delta(D_0)=-1; %d proper subspaces: all delta >= 0"
              % (h, h, n, count))
    # a second, random family for h = 4 with larger entries
    dy, de = pi_tower_rows(4)
    trials = 0
    while trials < 1500:
        k = random.randint(1, 4)
        basis = [[random.randint(-9, 9) for _ in range(5)] for _ in range(k)]
        if Matrix(basis).rank() < k:
            continue
        rows = []
        for q in basis:
            rows.append([sum(q[j] * dy[j][c] for j in range(5)) for c in range(4)])
            rows.append([sum(q[j] * de[j][c] for j in range(5)) for c in range(4)])
        assert rank_qqi(rows) >= k, ("delta < 0 ?", basis)
        trials += 1
    print("pi tower h=4: 1500 random proper subspaces with entries in [-9, 9]: all delta >= 0")


# ----------------------------------------------------------------------------------- Part 2
class Rad:
    """Element of Q[b]/(b^d - a): exact arithmetic in Q(beta), beta^d = a, b^d - a irreducible."""

    def __init__(self, d, a, coeffs):
        self.d, self.a = d, a
        self.c = [Fraction(x) for x in coeffs] + [Fraction(0)] * (d - len(coeffs))

    def __add__(self, o):
        return Rad(self.d, self.a, [x + y for x, y in zip(self.c, o.c)])

    def __sub__(self, o):
        return Rad(self.d, self.a, [x - y for x, y in zip(self.c, o.c)])

    def __mul__(self, o):
        out = [Fraction(0)] * self.d
        for i, x in enumerate(self.c):
            if x:
                for j, y in enumerate(o.c):
                    if y:
                        e = i + j
                        out[e % self.d] += x * y * (self.a if e >= self.d else 1)
        return Rad(self.d, self.a, out)

    def is_zero(self):
        return all(x == 0 for x in self.c)


def det(M):
    if len(M) == 1:
        return M[0][0]
    total = None
    for c in range(len(M)):
        minor = [row[:c] + row[c + 1:] for row in M[1:]]
        term = M[0][c] * det(minor)
        if total is None:
            total = term
        elif c % 2 == 0:
            total = total + term
        else:
            total = total - term
    return total


def rank_at_least(rows, k):
    if k == 0:
        return True
    ncols = len(rows[0])
    for rs in itertools.combinations(range(len(rows)), k):
        for cs in itertools.combinations(range(ncols), k):
            if not det([[rows[r][c] for c in cs] for r in rs]).is_zero():
                return True
    return False


def part2():
    # (name, d, a): beta = r^r is the positive real root of b^d = a
    cases = [("r=3/2", 2, Fraction(27, 8)), ("r=4/3", 3, Fraction(256, 81)),
             ("r=22/7", 7, Fraction(22, 7) ** 22)]
    for name, d, a in cases:
        lam = Fraction(random.randint(2, 97), random.randint(2, 89))
        gam = Fraction(random.randint(2, 97), random.randint(2, 89))
        one = lambda x: Rad(d, a, [x])
        beta = Rad(d, a, [0, 1])

        def rows_of(basis):
            rows = []
            for q in basis:
                # d y(q)      = q0 dtau + (q1 + q2*beta + q3*gam) dlam + q3*lam dgam
                rows.append([one(q[0]), one(q[1] + q[3] * gam) + one(q[2]) * beta, one(q[3] * lam)])
                # d log E(q)  = q2 dgam / gam          (E ~ r^q1 * gam^q2 * N^q3)
                rows.append([one(0), one(0), one(Fraction(q[2]) / gam)])
            return rows

        def contains_tower(basis):
            k = Matrix(basis).rank()
            return all(Matrix(basis + [[int(j == t) for j in range(4)]]).rank() == k for t in (1, 2, 3))

        count = neg = 0
        for k in range(1, 5):
            for basis in echelon_subspaces(4, k, 2):
                nonneg = rank_at_least(rows_of(basis), k)
                if contains_tower(basis):
                    # td <= k - 1 trivially (parameters lam, gam, and tau iff tau is in the span)
                    assert not nonneg and rank_at_least(rows_of(basis), k - 1), basis
                    neg += 1
                else:
                    assert nonneg, ("delta < 0 ?", name, basis)
                count += 1
        print("rational tower %s (deg beta = %d): %d subspaces; delta = -1 exactly on the %d that "
              "contain <x1,x2,x3>, delta >= 0 on all others" % (name, d, count, neg))


# ----------------------------------------------------------------------------------- Part 3
def part3():
    l, w1, w2, w3 = symbols("l w1 w2 w3")
    vl, v1, v2, v3 = symbols("v_l v1 v2 v3")
    x0, x1, x2, x3, x4 = symbols("x0:5")
    params, v = (l, w1, w2, w3), (vl, v1, v2, v3)
    ys = [I * w1, l, w1 * l, w2 * l, w3 * l]
    logE = [0, log(w1), log(w2), log(w3), 0]
    alpha = [sum(c * diff(y, p) for c, p in zip(v, params)) for y in ys]
    beta = [sum(c * diff(e, p) for c, p in zip(v, params)) if e != 0 else 0 for e in logE]
    assert [simplify(a - b) for a, b in zip(alpha, [I * v1, vl, w1 * vl + l * v1, w2 * vl + l * v2,
                                                    w3 * vl + l * v3])] == [0] * 5
    assert [simplify(a - b) for a, b in zip(beta, [0, v1 / w1, v2 / w2, v3 / w3, 0])] == [0] * 5
    inv = {v1: -I * x0, vl: x1, v2: (x3 - w2 * x1) / l, v3: (x4 - w3 * x1) / l}
    img = [simplify(a.subs(inv)) for a in alpha]
    assert [simplify(a - b) for a, b in zip(img, [x0, x1, w1 * x1 - I * l * x0, x3, x4])] == [0] * 5
    tau = [simplify(b.subs(inv)) if b != 0 else 0 for b in beta]
    assert [simplify(a - b) for a, b in zip(tau, [0, -I * x0 / w1, (x3 - w2 * x1) / (l * w2),
                                                  (x4 - w3 * x1) / (l * w3), 0])] == [0] * 5
    print("uniform-proof identities (alpha, its image, tau) verified symbolically for h=4")


if __name__ == "__main__":
    part1()
    part2()
    part3()
    print("ALL CHECKS PASSED")
```

---

## 9. Sources

Read in full or in the cited parts on 2026-11-28:

* **[K13]** J. Kirby, *Finitely presented exponential fields*, Algebra & Number Theory 7 (2013),
  no. 4, 943–980; arXiv:0912.4019v4. Numbering above is that of arXiv v4: Definition 2.1
  (partial E-field), Definition 2.2 (strong extension), Lemma 2.3, Definition 2.10 (ELA-field),
  Construction 2.11 ($CK_\tau$, $SK$), Construction 2.13 ($F^{ELA}$), Lemma 2.14
  ($F \lhd F^{ELA}$), Theorem 2.18 (uniqueness of $F^{ELA}$), Definition 6.3 (Zilber's axioms),
  Definition 6.5 and Example 6.7 (ASP), Theorem 9.2.
* **[K10]** J. Kirby, *Exponential algebraicity in exponential fields*, Bull. London Math. Soc.
  42 (2010), no. 5, 879–890; arXiv:0810.4285v2 (Theorems 1.1–1.4; "essential counterexample").
* **[Z05]** B. Zilber, *Pseudo-exponentiation on algebraically closed fields of characteristic
  zero*, Ann. Pure Appl. Logic 132 (2005), 67–95. Read in the author's preprint dated
  16 July 2003 (`people.maths.ox.ac.uk/zilber/expf.pdf`), Section 2: predimension, standard and
  full kernel, Lemma 2.11. Numbering of the published version was not checked.
* **[W04]** M. Waldschmidt, *Open Diophantine Problems*, Moscow Math. J. 4 (2004);
  arXiv:math/0312440v2, §3.1.

Neither [K13] nor [K10] nor the part of [Z05] that was read states Baker's theorem or the Six
Exponentials Theorem for abstract exponential fields; [K13], Section 9, notes that Four
Exponentials follows from Schanuel's conjecture. The statements of Definition 1.5 and their
derivation from the Schanuel property (Lemmas 1.6 to 1.8) are therefore given here in full.
The attributions "Lindemann–Weierstrass", "Baker" (A. Baker, Mathematika 13 (1966), 204–216,
and sequels), "Six Exponentials" (Lang; Ramachandra) and "Gel'fond–Schneider" are the standard
ones and were not re-read.

---
---

# Appendix A — Commentary (not part of the claims above)

## A.1 The predimension question in the task brief

The brief asks to prove that "no negative-predimension obstruction arises" on any
$\mathbb{Q}$-subspace of the span of the five points, for the absolute predimension and for a
predimension relative to $\overline{\mathbb{Q}}$. As worded this is false, and the brief's own
"critical check" is right:

* $\delta(D_0) = 4 - 5 = -1$ (Theorem 1(a), Remark 2.4). Passing to $\overline{\mathbb{Q}}$ does
  not help, since transcendence degree over $\overline{\mathbb{Q}}$ equals that over $\mathbb{Q}$
  and $D_0 \cap \overline{\mathbb{Q}} = 0$.
* What is true: every *proper* subspace has $\delta \ge 0$ (Theorem 1(b)); the extension $K$ of
  the configuration is strong (Theorem 2(c)); and in $K$ the predimension is $\ge 0$ on every
  space not containing $D_0$, in particular on all spaces of algebraic numbers and of logarithms
  of algebraic numbers (Theorem 3, Corollary 4).

So the answers to the two alternatives of the brief are: (a) in the free configuration the five
points are $\mathbb{Q}$-linearly independent, and in any field where the Schanuel property holds
on the flag $Y_0 \subset \dots \subset Y_4$ they are independent and the tower is transcendental
(Theorem 5; this is the Round 1 Lean theorem `schanuel_implies_transcendental_tet4` in abstract
form); (b) a field that omits exactly the instances of Schanuel containing the five points does
admit ${}^4\pi_K = N$, and still satisfies (LW), (Baker), (AIL), (4E), (6E) and Schanuel for all
tuples of length at most $4$.

$K$ is a strong extension of the five-point configuration, not of the standard-kernel field
$SK$ of [K13]: being strong over $SK$ is equivalent to the Schanuel property, which fails.
In the language of [K13], Definition 6.5, $K$ has "almost the Schanuel property" (ASP).

## A.2 Part I, `T4.1`

The existence question is answered "yes" (Theorem 2, Corollary 4). As Part I anticipated, the
full-field Four and Six Exponentials statements follow from algebraic independence of logarithms
(Lemma 1.8); no separate construction is needed.

## A.3 Part I, `T4.2`: wording to settle at the staged freeze

Part I describes the minimum content of `T4.2` as an embedding "into a free kernel-preserving
extension preserving non-negativity of Zilber's predimension $\delta$ over $\overline{\mathbb{Q}}$".
For the five-point configuration itself the predimension is $-1$, so this phrase can be met
only in the sense of Theorems 2(c) and 3. A statement that asserts $\delta \ge 0$ for the
five-point span would be false and should not be frozen. In mathematical terms (no formal
signature is proposed here, to keep the Protocol 1 derivation blind), the candidates are:

* **S1** (finite, algebraic): Theorem 1 for $h = 4$: transcendence degree $4$ for the span and
  $\delta \ge 0$ for all proper subspaces.
* **S2** (one step): Lemma 3.1: adjoining one exponential or one logarithm freely preserves the
  kernel and adds exactly one to the transcendence degree over the base.
* **S3** (chain): Lemma 3.2: inequality (2) along any chain of such steps.
* **S4** (closure): Proposition 3.3 and Theorem 2: existence of the ELA-field.

S1 to S3 involve only finite-dimensional linear algebra, transcendence degree and derivations.
S4 needs a countable transfinite construction and algebraic closures.

## A.4 Track II

Theorem 6 is the same barrier for `T2.3a` and `T2.3b`: no combination of (LW), (Baker), (AIL),
(4E), (6E) and Schanuel for pairs proves ${}^4 r \ne N$ for a non-integer rational $r > 1$; the
only failing instance in $K_r$ is the triple $(\log r, r^r \log r, \log N)$ of `T2.2`. By
Section 7 this does not touch arguments that use the real ordering or the arithmetic of
approximation. The companion note `ROY_2001_EVALUATION.md` looks at one such approach.

## A.5 O5 row and dated literature check

| ID | Novelty tag | Evidence class | External / human gate | Dated check |
|---|---|---|---|---|
| `T4.1` | `routine` | `LLM-audited (unrefereed)` | `no` | 2026-11-28 |

*Why `routine`.* The method is the standard one: free extensions of partial exponential fields
and the predimension inequality ([Z05], Section 2; [K13], Section 2), applied to one explicit
finite configuration. [K13], Section 9, already states the principle that a transcendence
statement which fails in the free object cannot follow from the exponential-field axioms.
The specific computation (Theorem 1, and the resulting list in Corollary 4 and Corollary 7) was
not found in the literature, but it is a direct calculation and no `new mathematics` claim is
made. Corollary 7 goes beyond the list in Part I; if the Coordinator or the human owner regards
"consistent with Schanuel for $n \le 4$" as a separated stronger property, the tag would need
the human gate that Part I attaches to `new mathematics`.

*Searches run on 2026-11-28.* Web searches for exponential fields with failing Schanuel property
together with "tetration", "power tower" or "iterated exponential", and for predimension
treatments of $\pi^\pi$: no result on tower configurations. Related work found: [K13]
(Example 6.7: $\mathbb{C}$ with $2^x$ fails the Schanuel property but has ASP) and
arXiv:1202.4022 (a pseudo-exponentiation-like structure on the algebraic numbers; seen only as a
search result, not read). Lean prior art for `T4.2` is recorded in
`contracts/frozen_round3.json` (2026-11-28: none found) and was not repeated here.

## A.6 Citation corrections to the task brief

* `arXiv:0903.3053` is an unrelated paper (Monte Carlo simulations on GPUs). Kirby's
  *Exponential algebraicity in exponential fields* is arXiv:0810.4285, Bull. London Math. Soc.
  42 (2010), 879–890, as Part I and the manifest already say.
* Kirby's *Finitely presented exponential fields* is Algebra & Number Theory 7 (2013), 943–980
  (arXiv:0912.4019), not Selecta Math. 19.
