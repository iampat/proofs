# R4.1c — Ordered exponential fields, integer parts and height-4 towers

| Field | Value |
|---|---|
| Deliverable | `R4.1c` exploration (Track IV, Gold), `pitower` Round 4 |
| Evidence class | `LLM-audited (unrefereed)`; finite parts corroborated in `prm_search/ordered_field_probe.py` |
| Novelty tag | `routine` (see §10; the dichotomy of §7 may merit the human gate) |
| External / human gate | `no` (see §10) |
| Author | `@opus-ordered-barrier` (Claude Opus), 2026-11-29 |
| Depends on | `EXPONENTIAL_FIELD_BARRIER.md` (Round 3, cited as [R3]): Theorem 1, Lemmas 3.1–3.2, Proposition 3.3, Theorems 2–3, Corollaries 4, 7 |

---

## 0. Results

$t_N$ is the unique real number in $(3,4)$ with ${}^4 t_N = N$. It exists exactly for the integers
$N$ with ${}^4 3 = 3^{3^{27}} < N < {}^4 4 = 4^{4^{256}}$, because $t \mapsto {}^4 t$ is continuous
and strictly increasing on $[1, \infty)$.

| # | Statement | Where |
|---|---|---|
| Q1a | Every set of properties that is true in $(\mathbb{R},+,\cdot,<,\exp,\mathbb{Z})$ and holds for the base $c$ when $c = t_N$ is consistent with $3 < c < 4$ and ${}^4 c = N$. In particular, no true statement about the real exponential (o-minimality, Khovanskii bounds, any true instance of real Schanuel) can refute ${}^4 c \in \mathbb{Z}$ using only properties that $t_N$ also has. | Thm 1.1 |
| Q1b | The four real tower points $\ell, w_1\ell, w_2\ell, w_3\ell$ satisfy $\operatorname{td} \le 4$ in every E-field, so $\delta \le 0$ when they are $\mathbb{Q}$-independent. In the free configuration $\delta = 0$ and every subspace has $\delta \ge 0$. Adding $y_0 = i\varpi$ (with $E(y_0) = -1$) forces $\delta \le -1$. | Prop 1.2 |
| Q1c | Order plus real exp plus rational bounds $a < c < b$ refute ${}^4 c \in \mathbb{Z}$ **iff** $({}^4a, {}^4b) \cap \mathbb{Z} = \emptyset$. Around $\pi$ this takes $b - a \approx 10^{-6.66 \times 10^{17}}$, i.e. about $2.2133 \times 10^{18}$ bits, which equals the Round 3 Track V budget $p^*$. | Thm 1.3 |
| Q1d | **Correction to the brief.** It is **false** that no real axiom involving $\mathbb{Z}$ can exclude ${}^4\pi \in \mathbb{Z}$ without $e^{i\pi} = -1$. The structure $(\mathbb{R},+,\cdot,\mathbb{Z})$ defines $\pi$ without parameters, so its complete theory decides ${}^4\pi \in \mathbb{Z}$. What is true: any refutation must use a property of $\pi$ that **no** super-root $t_N$ has. | Rem 1.4 |
| Q2 | For **every** integer part $Z_R$ of **every** ordered field $R$: $Z_R \cap \operatorname{Fin}(R) = \mathbb{Z}$. If $E$ is an increasing homomorphism $R \to R_{>0}$ and $3 < \varpi < 4$, then ${}^4 3 < {}^4\varpi < {}^4 4$ (standard integers; no Taylor bounds needed). So ${}^4\varpi \in Z_R \iff {}^4\varpi = N$ for a standard $N$. | Thm 2.1, Cor 2.2 |
| S | **Standard-part forcing.** In any ordered field with an increasing exponential, $3 < \varpi < 4$ and ${}^4\varpi = N$ imply $\operatorname{st}(\varpi) = t_N$, and $\operatorname{st}({}^j\varpi) = {}^j t_N$. | Lemma 3.1 |
| A | **Collapse.** Add the single first-order trigonometric axiom $(\mathrm{T}_{\mathrm{trig}})$: $\lvert E(ix) - 1 - ix\rvert \le x^2$ for real $\lvert x\rvert \le 1$. Then $\operatorname{st}(\pi_R) = \pi$. Hence ${}^4\pi_R \in Z_R \implies {}^4\pi \in \mathbb{Z}$. Also, ${}^4\pi \notin \mathbb{Z}$ **iff** the first-order theory $T^{\mathrm{trig}}_{\mathrm{ord}}$ proves ${}^4\pi_R \notin Z_R$. With this axiom, ordered models give neither a barrier nor a shortcut: they are equivalent to the original problem. | Thm 4.1, Cor 4.2 |
| B | **Ordered involutive barrier (unconditional).** Fix any $N \in ({}^43, {}^44) \cap \mathbb{Z}$. There is a countable real closed field $R$ with an exponential $E$ on $F = R(i)$ such that: $F$ is ELA with kernel $2i\pi_R\mathbb{Z}$; $3 < \pi_R < 4$; $E(R) = R_{>0}$ and $E$ is strictly increasing on $R$ with the strict real Taylor bound $E(x) > 1+x$ for $x \ne 0$; $E(\bar z) = \overline{E(z)}$; $F$ satisfies LW, Baker, AIL, 4E, 6E and $\mathrm{SC}_{\le 4}$; and ${}^4\pi_R = N \in \mathbb{Z} \subseteq Z_R$ for every integer part $Z_R$. Necessarily $\operatorname{st}(\pi_R) = t_N$, $R$ is non-archimedean, and $(\mathrm{T}_{\mathrm{trig}})$ fails (unless ${}^4\pi \in \mathbb{Z}$). | Thm 6.1 |
| D | **Dichotomy.** Order, integer parts, monotonicity and real Taylor bounds add **nothing** to the Round 3 barrier. The one ingredient that removes it is the analytic normalisation of the trigonometric part, $E(ix) = 1 + ix + O(x^2)$, i.e. $\sin x \sim x$. | §7 |

Answer to Question 3: **both.** A construction exists for the axioms as listed in the brief (Theorem B). An
archimedean obstruction appears as soon as one trigonometric Taylor axiom is added (Theorem A). That
obstruction is exactly the original problem, not a proof of it.

---

## 1. Question 1: the real exponential alone

Notation: ${}^1 t = t$ and ${}^{j+1} t = t^{({}^j t)}$ for real $t > 0$. $\operatorname{Th}_\mathbb{Z}$ is the complete theory of
$(\mathbb{R}, +, \cdot, <, 0, 1, \exp, \mathbb{Z})$, and $c$ is a new constant. ${}^4 c$ is the term
$\exp({}^3c \cdot \log c)$ with ${}^{j+1}c = \exp({}^jc \log c)$. Here $\log$ is definable as the inverse of $\exp$.

**Theorem 1.1.** Let $\Sigma(c)$ be any set of formulas such that $(\mathbb{R}, \ldots, \mathbb{Z}) \models \Sigma(t_N)$
for some integer $N$. Then $\operatorname{Th}_\mathbb{Z} \cup \Sigma(c) \cup \{3 < c < 4,\ {}^4c = N\}$ is satisfiable.
In particular $\operatorname{Th}_\mathbb{Z} \cup \{3 < c < 4\} \nvdash \neg\,\mathbb{Z}({}^4 c)$.

*Proof.* Interpret $c$ as $t_N$ in $\mathbb{R}$. By the intermediate value theorem $t_N$ exists for every integer
$N \in ({}^43, {}^44)$, and there are such $N$. $\square$

Theorem 1.1 covers every *true* statement about the real exponential: Wilkie's model completeness and
o-minimality, Khovanskii's fewnomial bounds, Rolle-type arguments, and every instance of Schanuel's
conjecture on real tuples **that holds in $\mathbb{R}$**. The point is that $t_N$ is a real number, so whatever is
true at $\pi$ for "real-exponential reasons" is also true at $t_N$, unless the reason singles out $\pi$.

**Proposition 1.2** (predimension of the real configuration). Let $(F, D, E)$ be a partial E-field containing
$\ell, w_1, w_2, w_3$ with $y_1 = \ell$, $y_{j} = w_{j-1}\ell$ for $j \le 4$, $E(y_j) = w_j$ for $j \le 3$ and $E(y_4) = N$. Put
$D_\mathbb{R} := \operatorname{span}_\mathbb{Q}(y_1, \ldots, y_4)$.

1. $\operatorname{td}(D_\mathbb{R} \cup E(D_\mathbb{R})) \le 4$, so $\delta(D_\mathbb{R}) \le 0$ whenever $\dim D_\mathbb{R} = 4$.
2. In the free configuration of [R3] §2.1 ($\ell, w_1, w_2, w_3$ algebraically independent):
   $\delta(D_\mathbb{R}) = 0$, and $\delta(W) \ge 0$ for every subspace $W \subseteq D_\mathbb{R}$.
3. If moreover $y_0 = i w_1 \in D$ and $E(y_0) = -1$, then $\delta(\operatorname{span}(y_0, \ldots, y_4)) \le -1$ whenever the five
   points are $\mathbb{Q}$-independent.

*Proof.* (1) All eight elements lie in $\mathbb{Q}(\ell, w_1, w_2, w_3)$. (2) $D_\mathbb{R}$ is a proper subspace of the
five-point span $D_0$, so [R3] Theorem 1(b) gives $\delta \ge 0$ on it and on all its subspaces. Combined with
(1), $\delta(D_\mathbb{R}) = 0$. (3) [R3] Remark 2.4: adding $y_0$ adds one dimension and no transcendence degree,
because $y_0 = i w_1$ and $E(y_0) = -1$. $\square$

For the actual real numbers at $t_N$, only $\delta(D_\mathbb{R}) \le 0$ is unconditional. Schanuel's conjecture
predicts $\operatorname{td}(\ln t_N, t_N, {}^2t_N, {}^3t_N) = 4$, i.e. $\delta = 0$. That is *consistent*: it is exactly what
the free configuration realises. The brief writes "generic td $= 4 \implies \delta = 0$"; this is correct as a statement
about the free configuration and conditional (on SC) for the actual $t_N$.

Moral: on real points alone, Schanuel's inequality is **saturated, not violated**. The negative
predimension comes only from the fifth point $i\pi$, i.e. from coupling the base to $E(i\varpi) = -1$.
In [R3]'s field $K$, every Schanuel instance whose span avoids $D_0$ holds, and that includes all instances
built from real tower points alone.

**Theorem 1.3** (rational enclosures). Let $3 \le a < b \le 4$ be rational. Then
$\operatorname{Th}_\mathbb{Z} \cup \{a < c < b\} \vdash \neg\mathbb{Z}({}^4 c)$ iff $({}^4a, {}^4b) \cap \mathbb{Z} = \emptyset$.

*Proof.* Suppose $N \in ({}^4a, {}^4b)$ is an integer. Then $t_N \in (a,b)$ by monotonicity, and $c := t_N$ is a model
of the left side together with $\mathbb{Z}({}^4c)$. Conversely, suppose the interval contains no integer. Then the
sentence $\forall x\,(a < x < b \to \neg\mathbb{Z}({}^4x))$ is true in $\mathbb{R}$, so it belongs to $\operatorname{Th}_\mathbb{Z}$. $\square$

Size (probe, `super_root_lattice_at_pi`): $\log_{10}{}^4\pi = 6.66262452971 \times 10^{17}$. The gap
$t_{N+1} - t_N$ near $\pi$ is $\approx 10^{-6.6626 \times 10^{17}}$, so isolating $\pi$ from all super-roots
needs $2.213276 \times 10^{18}$ bits, which is exactly Track V's $p^* = \lceil {}^3\pi \log_2\pi \rceil$. The interval
$(3.14159, 3.14160)$ contains about $10^{6.6676 \times 10^{17}}$ super-roots. So *order + real exp + bounds* is the
brute-force method, and nothing more.

**Remark 1.4** (correction: $\mathbb{Z}$ makes $\pi$ definable). $(\mathbb{R}, +, \cdot, \mathbb{Z})$ interprets second-order
arithmetic, and the Dedekind cut $\{r \in \mathbb{Q} : r < \pi\}$ is computable. So $\pi$ is $\emptyset$-definable in
$(\mathbb{R},+,\cdot,<,\mathbb{Z})$. Hence $\operatorname{Th}_\mathbb{Z}$ contains $\mathbb{Z}({}^4\pi_{\mathrm{def}})$ or its negation,
whichever is true. The brief's sentence "no real-exponential axiom (… and standard $\mathbb{Z}$) can ever exclude
${}^4\varpi \in \mathbb{Z}$ unless $\varpi$ is coupled to $e^{i\varpi} = -1$" is therefore false as stated. The correct form is
Theorem 1.1: an argument must use a property $P$ with $P(\pi)$ and $\neg P(t_N)$ for every $N$ in the relevant
range. Examples of such properties:

- $e^{i\pi} = -1$ together with *analytic* control of $E(ix)$ (§4);
- a series or integral definition of $\pi$;
- a $2.2 \times 10^{18}$-bit enclosure.

The coupling $E(i\varpi) = -1$ **alone**, with no analytic control, does not suffice (§6).

---

## 2. Question 2: integer parts collapse on bounded sets

An *integer part* of an ordered field $R$ is a subring $Z_R \subseteq R$ such that for each $r \in R$ there is a
unique $z \in Z_R$ with $z \le r < z+1$ (Shepherdson 1964; Mourgues–Ressayre 1993). Put
$\operatorname{Fin}(R) := \{ r : |r| < n \text{ for some } n \in \mathbb{N}\}$.

**Theorem 2.1.** $Z_R \cap \operatorname{Fin}(R) = \mathbb{Z}$. In particular $Z_R \cap [-M, M] = \mathbb{Z} \cap [-M, M]$ for every
standard $M \in \mathbb{N}$, e.g. $M = 4^{4^{256}} = {}^44$.

*Proof.* $\mathbb{Z} \subseteq Z_R$, since $Z_R$ is a subring with $1$ (and $R$ has characteristic $0$).

$Z_R \cap (0,1) = \emptyset$: suppose $u \in Z_R$ with $0 < u < 1$. Then $z = 0$ and $z = -u$ both satisfy
$z \le 0 < z + 1$, which contradicts uniqueness at $r = 0$.

Now let $z \in Z_R$ with $|z| < M$, $M \in \mathbb{N}$. Among the finitely many integers $-M, \ldots, M$, let $n$ be
the largest with $n \le z$. Then $n \le z < n + 1$, so $z - n \in Z_R \cap [0, 1) = \{0\}$, and $z = n$. $\square$

**Corollary 2.2.** Let $R$ be an ordered field and $E\colon (R,+) \to (R_{>0}, \cdot)$ an increasing surjective
homomorphism with inverse $L$. Let $3 < \varpi < 4$ and ${}^1\varpi = \varpi$, ${}^{j+1}\varpi = E({}^j\varpi\, L(\varpi))$. Then
${}^43 < {}^4\varpi < {}^44$, where ${}^43 = 3^{3^{27}}$ and ${}^44 = 4^{4^{256}}$ are standard integers. Consequently,
${}^4\varpi \in Z_R$ iff ${}^4\varpi = N$ for a standard integer $N \in ({}^43, {}^44)$.

*Proof.* For a standard positive integer $a$ and $n \in \mathbb{N}$: $E(n L(a)) = E(L(a))^n = a^n$. So the towers over
$3$ and $4$ computed in $R$ are the standard integers. For $1 < x < x'$ and $0 < u < u'$:
$E(uL(x)) < E(u'L(x'))$, because $L$ is increasing with $L(x) > 0$ and $E$ is increasing. Induction on the height
gives ${}^j3 < {}^j\varpi < {}^j4$. Apply Theorem 2.1. $\square$

The brief asked for "standard rational Taylor bounds on $[0, 4^{256}]$". Corollary 2.2 shows that only the
homomorphism property and monotonicity are needed. (Taylor bounds matter in §4, where they identify the
residue maps.)

---

## 3. Standard-part forcing

For finite $r \in R$, $\operatorname{st}(r) \in \mathbb{R}$ is its standard part: the residue field of $\operatorname{Fin}(R)$ is
archimedean and embeds uniquely into $\mathbb{R}$.

**Lemma 3.1.** Let $R$ be an ordered field and $E\colon R \to R_{>0}$ an increasing homomorphism. Let
$1 < \varpi$ be finite with $\operatorname{st}(\varpi) > 1$, $\ell \in R$ with $E(\ell) = \varpi$, and
$w_0 = 1$, $w_1 = \varpi$, $w_{j+1} = E(w_j\ell)$. If $w_4 = N$ is a standard integer, then
$\operatorname{st}(\varpi) = t_N$ (the real solution of ${}^4t = N$), and $\operatorname{st}(w_j) = {}^jt_N$ for $j \le 3$.

*Proof.* $\ell > 0$ because $E(0) = 1 < \varpi$. By induction $1 < w_1 < w_2 < w_3 < w_4 = N$: if
$w_{j-1} < w_j$ then $w_{j-1}\ell < w_j\ell$, so $w_j < w_{j+1}$. Hence all $w_j$ are finite.

*$E$ is infinitesimally close to $1$ on $\{\delta : |\delta| \ll \ell\}$.* If $0 < n\delta < \ell$ for all
$n \in \mathbb{N}$, then $E(\delta)^n = E(n\delta) < \varpi$ for all $n$. So $1 \le E(\delta) \le \varpi^{1/n}$ for all $n$,
and $\operatorname{st}E(\delta) = 1$. Negative $\delta$ follow by inversion.

Let $G := \{\operatorname{st}(y/\ell) : y \in \operatorname{span}_\mathbb{Q}(w_0\ell, \ldots, w_3\ell)\} = \operatorname{span}_\mathbb{Q}(1, \operatorname{st}w_1, \operatorname{st}w_2, \operatorname{st}w_3) \subseteq \mathbb{R}$.
For $y$ in the span, $E(y)$ lies between $\varpi^{-n}$ and $\varpi^{n}$ for some $n$, so it is finite and not
infinitesimal. Define $\chi(\operatorname{st}(y/\ell)) := \operatorname{st}E(y)$. This is well defined: if
$\operatorname{st}(y/\ell) = \operatorname{st}(y'/\ell)$ then $|y - y'| \ll \ell$ and $\operatorname{st}E(y - y') = 1$. The map $\chi$ is a
non-decreasing homomorphism $G \to \mathbb{R}_{>0}$, and $G \supseteq \mathbb{Q}$ is dense. Hence
$\chi(g) = e^{cg}$: $\log\chi$ is additive and monotone, and squeezing between rationals gives linearity. Also
$c = \log\operatorname{st}w_1 > 0$.

From $E(w_{j-1}\ell) = w_j$ we get $\operatorname{st}w_j = e^{c\,\operatorname{st}w_{j-1}}$ for $j = 1, \ldots, 4$. With
$T := \operatorname{st}w_1 = e^c$ this reads $\operatorname{st}w_2 = T^T$, $\operatorname{st}w_3 = T^{T^T}$ and $N = {}^4T$.
Since ${}^4$ is injective on $[1,\infty)$, $T = t_N$. $\square$

Lemma 3.1 uses no Taylor bound, no real closedness and no integer part. It shows that the archimedean shadow
of **any** ordered model with ${}^4\varpi = N$ is the actual real super-root.

---

## 4. Theorem A: the trigonometric Taylor axiom collapses ordered models onto $\mathbb{R}$

**Setting.** $R$ is a real closed field, $F = R(i)$ and $|z|^2 := z\bar z$. $E\colon (F,+) \to (F^\times,\cdot)$ is a
homomorphism with $E(R) = R_{>0}$, $E|_R$ increasing and $E(iR) \subseteq S^1(F) := \{z : |z| = 1\}$.
$\pi_R \in R$ satisfies $3 < \pi_R < 4$ and $E(i\pi_R) = -1$.

$(\mathrm{T}_{\mathrm{trig}})$: $|E(ix) - 1 - ix|^2 \le x^4$ for all $x \in R$ with $|x| \le 1$. This is a single first-order
axiom in the language of ordered rings with the two real functions $\operatorname{Re}E(i\cdot)$ and $\operatorname{Im}E(i\cdot)$.

**Theorem 4.1.** Assume $(\mathrm{T}_{\mathrm{trig}})$.

1. $\operatorname{st}(\pi_R) = \pi$.
2. If ${}^4\pi_R = N \in \mathbb{Z}$ (along the real logarithm), then ${}^4\pi = N$ in $\mathbb{R}$.
3. If $Z_R$ is an integer part of $R$ and ${}^4\pi_R \in Z_R$, then ${}^4\pi \in \mathbb{Z}$.

*Proof.* (1) For infinitesimal $\varepsilon$, $|E(i\varepsilon) - 1| \le |\varepsilon| + \varepsilon^2$, so
$\operatorname{st}E(i\varepsilon) = 1$. Hence $\bar\chi(\operatorname{st}x) := \operatorname{st}E(ix)$ is a well-defined homomorphism
$k \to S^1 \subseteq \mathbb{C}$ on the residue field $k \subseteq \mathbb{R}$. Taking standard parts in
$(\mathrm{T}_{\mathrm{trig}})$ gives $|\bar\chi(x) - 1 - ix| \le x^2$ for $x \in k$, $|x| \le 1$. So $\bar\chi$ is continuous at $0$,
hence uniformly continuous, and it extends to a continuous character $\mathbb{R} \to S^1$, so
$\bar\chi(x) = e^{ibx}$. Then $|e^{ibx} - 1 - ix| = |b - 1||x| + O(x^2) \le x^2$ on $\mathbb{Q} \cap [-1,1]$ forces $b = 1$.
Let $p = \operatorname{st}\pi_R \in [3,4]$. Then $e^{ip} = \operatorname{st}E(i\pi_R) = -1$, so $p \in \pi(2\mathbb{Z}+1) \cap [3,4] = \{\pi\}$.

(2) Lemma 3.1 gives $\operatorname{st}\pi_R = t_N$. By (1), $t_N = \pi$.

(3) Corollary 2.2 gives ${}^4\pi_R = N$ standard. Apply (2). $\square$

**Corollary 4.2** (exact equivalence). Let $T^{\mathrm{trig}}_{\mathrm{ord}}$ be the first-order theory consisting of:

- RCF;
- the axioms of the Setting with a constant $c$ for $\pi_R$;
- $(\mathrm{T}_{\mathrm{trig}})$;
- the integer-part axioms for a predicate $Z_R$.

Any further axioms true in $(\mathbb{R}, \mathbb{C}, \exp, \mathbb{Z})$ may be added, e.g. real Taylor bounds, LW, Baker, 6E.
Then

$${}^4\pi \notin \mathbb{Z} \iff T^{\mathrm{trig}}_{\mathrm{ord}} \vdash \neg Z_R({}^4c).$$

*Proof.* ($\Rightarrow$) By Theorem 4.1(3), every model satisfies $\neg Z_R({}^4c)$; apply Gödel completeness.
($\Leftarrow$) If ${}^4\pi = N$, then $(\mathbb{R}, \mathbb{C}, \exp, \mathbb{Z}, c = \pi)$ is a model of $Z_R({}^4c)$. $\square$

If ${}^4\pi = N$ were true, $\mathbb{R}$ itself would satisfy all the axioms of the brief: LW, Baker and 6E are
theorems, while AIL, 4E and $\mathrm{SC}_{\le4}$ hold in $\mathbb{R}$ iff those conjectures are true. So with
$(\mathrm{T}_{\mathrm{trig}})$:

- **no** ordered barrier model can be built without proving ${}^4\pi \in \mathbb{Z}$;
- **every** obstruction is a proof of ${}^4\pi \notin \mathbb{Z}$.

The ordered integer-part formulation of `R4.1c` is equivalent to `R4.4d`; it is neither easier nor
provably barren.

**Remark 4.3** (continuity alone is not enough; the scale matters). Replace $(\mathrm{T}_{\mathrm{trig}})$ by mere
continuity, $|E(ix) - 1| \le C|x|$. The proof of (1) then yields $\bar\chi(x) = e^{ibx}$ with an unknown $b > 0$, so
$\operatorname{st}\pi_R = \pi/b$. The structure $E_b(z) := \exp(\operatorname{Re}z + ib\operatorname{Im}z)$ on $\mathbb{C}$ shows this is
sharp:

- it is an E-field with $E_b(\bar z) = \overline{E_b(z)}$;
- $E_b|_\mathbb{R} = \exp$, so the real Taylor bounds hold;
- its kernel is $2i(\pi/b)\mathbb{Z}$.

With $b = \pi/t_N$ it has $\pi_{E_b} = t_N$ and ${}^4\pi_{E_b} = N$ (probe: `decoupled_exp`, checked at height 2).
Its transcendence properties are not known unconditionally (e.g. is $E_b(i) = e^{i\pi/t_N}$ transcendental?), so it
is **not** offered as a barrier. It only isolates what $(\mathrm{T}_{\mathrm{trig}})$ contributes: the normalisation
$E(ix) = 1 + ix + O(x^2)$, i.e. $\sin x \sim x$.

---

## 5. Lemma: the real span of the tower has dimension $\ge 3$

Let $W_0 = 1$, $W_j = {}^jt_N$ for $j = 1,2,3$, $\Lambda = \ln t_N$, and

$$V_{\mathrm{rel}} := \{q \in \mathbb{Q}^4 : q_1 + q_2W_1 + q_3W_2 + q_4W_3 = 0\}, \qquad r := \dim_\mathbb{Q} V_{\mathrm{rel}}.$$

So $r = 4 - \dim_\mathbb{Q}\operatorname{span}(1, t_N, {}^2t_N, {}^3t_N)$. Whether $r = 0$ is open: it would follow from
Schanuel. For instance, $t_N \in \mathbb{Q}$ is the open problem `R4.4a`, and it would give $r = 1$.

**Lemma 5.1.** $r \le 1$ (unconditionally).

*Proof.* Suppose $\dim\operatorname{span}_\mathbb{Q}(1, W_1, W_2, W_3) \le 2$.

*Case $W_1 \in \mathbb{Q}$.* Then $W_1 = p/q \in (3,4)$ is not an integer, and $W_2 = W_1^{W_1}$ is algebraic and irrational
([R3] §5.1). By Gelfond–Schneider, $W_3 = W_1^{W_2}$ is transcendental. So $1, W_2, W_3$ are $\mathbb{Q}$-independent,
a contradiction.

*Case $W_1 \notin \mathbb{Q}$.* Then $W_2 = a + bW_1$ and $W_3 = c + dW_1$ with $a, b, c, d \in \mathbb{Q}$. If $W_1$ were
algebraic, Gelfond–Schneider would make $W_2$ transcendental, contradicting $W_2 = a + bW_1$; so $W_1$ is
transcendental. Now
$W_3 = W_1^{a + bW_1} = W_1^a (W_1^{W_1})^b = f(W_1)$ with $f(t) := t^a(a + bt)^b$. Clearing denominators in
$f(W_1)^m = (c + dW_1)^m$ gives a polynomial over $\mathbb{Q}$ vanishing at the transcendental $W_1$, so it vanishes
identically. Hence $f(t) = c + dt$ on an interval around $W_1$ (by sign continuity), so $f'' \equiv 0$ there.
Computing,

$$\frac{f''}{f}\,t^2(a+bt)^2 = -a(a+bt)^2 - b^3t^2 + \big(a(a+bt) + b^2t\big)^2 .$$

All its coefficients vanish iff $(a,b) \in \{(0,0), (0,1), (1,0)\}$: the constant term $a^3(a-1)$ forces $a \in \{0,1\}$,
then $b^3(b-1)$ (for $a = 0$) or $2b^2$ (for $a = 1$) fixes $b$. Exact check: `second_derivative_identity_solutions`.
The three cases give $W_2 = a + bW_1 \in \{0, W_1, 1\}$, but $W_2 = W_1^{W_1} > W_1 > 1$. $\square$

---

## 6. Theorem B: the Round 3 barrier extends to ordered involutive E-fields

**Theorem 6.1.** Let $N$ be an integer with ${}^43 < N < {}^44$. There is a countable real closed field $R$ and a
map $E\colon F \to F^\times$, where $F = R(i)$, such that:

- (a) $(F, E)$ is an ELA-field with $\ker E = 2i\pi_R\mathbb{Z}$, $\pi_R \in R$, $3 < \pi_R < 4$, $E(i\pi_R) = -1$;
- (b) $E(R) = R_{>0}$, and $E(x) > 1 + x$ for $0 \ne x \in R$; in particular $E|_R$ is strictly increasing;
- (c) $E(iR) = S^1(F)$, and $E(\bar z) = \overline{E(z)}$ (involution $\sigma(i) = -i$, $\sigma|_R = \mathrm{id}$);
- (d) $(F, E)$ satisfies LW, Baker, AIL, 4E, 6E and $\mathrm{SC}_n$ for all $n \le 4$;
- (e) with $\ell := L(\pi_R) \in R$ the real logarithm, ${}^4_\ell\pi_R = N$. Every integer part $Z_R$ (one exists by
  Mourgues–Ressayre) contains $N$, so ${}^4\pi_R \in Z_R$;
- (f) $\operatorname{st}(\pi_R) = t_N$; $R$ is non-archimedean; and $(\mathrm{T}_{\mathrm{trig}})$ fails unless ${}^4\pi \in \mathbb{Z}$.

(f) follows from (a), (b), (e) by Lemma 3.1 and Theorem 4.1. The rest of this section proves (a)–(e).

### 6.1 The ordered tower configuration

Fix an $\aleph_1$-saturated elementary extension $\mathbb{R}^*$ of $\mathbb{R}_{\mathrm{an},\exp}$, which is o-minimal (van den
Dries–Macintyre–Marker 1994). Write $\exp^*, \ln^*$ for its exponential and logarithm. Coordinates near the base point
are $\eta = (\eta_0, \eta_1, \eta_2, \eta_3)$, with $\ell = \Lambda + \eta_0$ and $w_j = W_j + \eta_j$ ($j = 1,2,3$). Put
$w_0 = 1$ and $w_4 = N$. For $q \in \mathbb{Q}^4$ define

$$y(q) := \ell\sum_{j=1}^4 q_jw_{j-1}, \qquad \nu_q(\eta) := \sum_{j=1}^3 q_j\ln w_j + q_4\ln N - y(q).$$

Note $\nu_q(0) = \Lambda\sum q_jW_{j-1} - \Lambda\sum q_jW_{j-1} = 0$, using $\ln W_j = W_{j-1}\Lambda$ and $\ln N = W_3\Lambda$.
Let $q^{(1)}, \ldots, q^{(r)}$ be a basis of $V_{\mathrm{rel}}$, with $r \le 1$ by Lemma 5.1, and define the germ at $0$

$$S := \{\eta : \nu_{q^{(k)}}(\eta) = 0,\ k \le r\}.$$

**Claim 1.** $S$ is a real-analytic submanifold of dimension $4 - r$ through $0$, definable in $\mathbb{R}_{\mathrm{an}}$.

*Proof.* $\partial\nu_q/\partial\eta_0 = -\sum q_jW_{j-1} = 0$ at $0$ for $q \in V_{\mathrm{rel}}$, and
$\partial\nu_q/\partial\eta_j = q_j/W_j - \Lambda q_{j+1}$ for $j = 1,2,3$. The linear map
$q \mapsto (q_1/W_1 - \Lambda q_2,\ q_2/W_2 - \Lambda q_3,\ q_3/W_3 - \Lambda q_4)$ has kernel
$\mathbb{R}\cdot(\Lambda^3W_1W_2W_3, \Lambda^2W_2W_3, \Lambda W_3, 1)$. That vector pairs with $(1, W_1, W_2, W_3)$ to a sum
of positive terms, so the kernel meets $V_{\mathrm{rel}} \otimes \mathbb{R}$ only in $0$, and the Jacobian has rank $r$.
Apply the implicit function theorem. (Exact check: `vrel_linearisation_kernel`.) $\square$

Pick $\eta \in S(\mathbb{R}^*)$ infinitesimal and *generic*: outside every $\mathbb{R}$-definable subset of $S$ of dimension
$< 4 - r$. Such an $\eta$ exists by saturation, since finitely many lower-dimensional sets do not cover
$S \cap (-1/n, 1/n)^4$.

**Claim 2.** $\ell, w_1, w_2, w_3$ are algebraically independent over $\mathbb{R}$.

*Proof.* Suppose $P(\ell, w) = 0$ with $0 \ne P \in \mathbb{R}[X_0, \ldots, X_3]$. Then $Z(P) \cap S$ is $\mathbb{R}$-definable and
contains the generic $\eta$, so it has dimension $4 - r$. Hence $P$ vanishes on an open subset of $S$, and therefore
on the connected germ $S$ (identity theorem).

- If $r = 0$, $S$ is open in $\mathbb{R}^4$: a contradiction.
- If $r = 1$, let $q = q^{(1)}$ and $V$ an irreducible component of $Z(P)_\mathbb{C}$ containing $S$. Then $\dim V = 3$, and
  $S$ is not contained in $\operatorname{Sing}V$, whose real points have dimension $\le 2$. Near a smooth point of $S$,
  the holomorphic function $\nu_q$ vanishes on the maximal totally real $S$, hence on $V$. With $m$ a common
  denominator, $g := \prod_{j\le3}w_j^{mq_j} \in \mathbb{C}(V)$ and $h := m\ell A$, where $A := q_1 + q_2w_1 + q_3w_2 + q_4w_3$,
  we get $e^{h} = N^{mq_4}g$ locally on $V$.
  - *$h$ is constant on $V$.* Otherwise restrict to an irreducible curve $\Gamma \subseteq V$ on which $h$ is
    non-constant. On the normalisation, $e^h = \mathrm{const}\cdot g$ continues analytically. But $h \in \mathbb{C}(\Gamma)$
    has a pole, where $e^h$ has an essential singularity and $g$ is meromorphic.
  - So $h \equiv h(0) = m\Lambda\sum q_jW_{j-1} = 0$ on $V$, and $\ell A \equiv 0$. Since $\ell = \Lambda \ne 0$ at $0 \in V$,
    we get $V = \{A = 0\} = \mathbb{C}_\ell \times \Pi$ with $\Pi$ the plane $\{q_2w_1 + q_3w_2 + q_4w_3 = -q_1\}$, and $g$ is
    constant on $\Pi$. Lemma M below rules this out. $\square$

**Lemma M.** For $0 \ne q \in V_{\mathrm{rel}}$, the monomial $w_1^{q_1}w_2^{q_2}w_3^{q_3}$ is not constant on
$\Pi \cap \{w_j > 0\}$.

*Proof.* $(q_2, q_3, q_4) \ne 0$, because $(q_1, 0, 0, 0) \in V_{\mathrm{rel}}$ forces $q_1 = 0$. If the monomial were
constant, its log-gradient $g = (q_1/w_1, q_2/w_2, q_3/w_3)$ would be parallel to $n = (q_2, q_3, q_4)$ on $\Pi$.

- If $q_2 \ne 0$: then $(g \times n)_3 = 0$ reads $q_1q_3w_2 = q_2^2w_1$ on the 2-dimensional plane $\Pi$. So $\Pi$ is
  that plane through $0$: $q_1 = 0$ and $(q_2, q_3, q_4) \parallel (q_2^2, 0, 0)$. Then $q = (0, q_2, 0, 0)$ with
  $q_2W_1 = 0$, a contradiction.
- If $q_2 = 0$: then $(g \times n)_1 = -q_3^2/w_3 = 0$ gives $q_3 = 0$; next $(g \times n)_2 = -q_1q_4/w_1 = 0$ with
  $q_4 \ne 0$ gives $q_1 = 0$. So $q = (0, 0, 0, q_4)$ with $q_4W_3 = 0$, a contradiction. $\square$

(Randomised check: `monomial_constant_on_plane`.)

Let $R_\Omega$ be the real closure of $\mathbb{Q}(\ell, w_1, w_2, w_3)$ inside $\mathbb{R}^*$, and $\Omega := R_\Omega(i)$, an algebraic
closure of $\mathbb{Q}(\ell, w)$. With the points of [R3] §2.1,

$$y_0 = iw_1, \qquad y_j = w_{j-1}\ell \ (1 \le j \le 4), \qquad D_0 = \operatorname{span}_\mathbb{Q}(y_0, \ldots, y_4),$$

define $E_0(\sum q_jy_j) := e^{i\pi q_0}\prod_{j\le3}w_j^{q_j}N^{q_4}$, using positive real roots in $R_\Omega$. Here
$e^{i\pi q_0} = \cos\pi q_0 + i\sin\pi q_0$ is a root of unity with coordinates in $R_\Omega \cap \overline{\mathbb{Q}}$; it is
onto $\mu$, with kernel $2\mathbb{Z}$.

This is literally the tower configuration of [R3] §2.1, since $\ell, w$ are algebraically independent. So [R3]
Theorem 1 holds: $\delta(D_0) = -1$, and $\delta(W) \ge 0$ for all $W \subsetneq D_0$. In addition:

**Claim 3.** On $D_{0,\mathbb{R}} := \operatorname{span}(y_1, \ldots, y_4)$: $E_0(y) > 1 + y$ for $y \ne 0$. Also $E_0(D_{0,\mathbb{R}}) \subseteq R_{>0}$,
$E_0(\mathbb{Q}y_0) = \mu \subseteq S^1$, and $3 < w_1 < 4$.

*Proof.* In $\mathbb{R}^*$, $E_0(y(q)) = \exp^*(y(q) + \nu_q(\eta))$. Each $\nu_q(\eta)$ is infinitesimal: it is a standard
continuous function vanishing at $0$, evaluated at an infinitesimal point.

- If $q \notin V_{\mathrm{rel}}$, then $\operatorname{st}y(q) = \Lambda\sum q_jW_{j-1} \ne 0$, and
  $\operatorname{st}E_0(y) = e^{\operatorname{st}y} > 1 + \operatorname{st}y$ (strict, with a standard gap).
- If $0 \ne q \in V_{\mathrm{rel}}$, then $\nu_q(\eta) = 0$ because $\eta \in S$, so $E_0(y) = \exp^*(y) > 1 + y$ by elementarity
  (and $y \ne 0$ by Claim 2).

Finally $\operatorname{st}w_1 = t_N \in (3,4)$. $\square$

### 6.2 Ordered free steps

Call $(R_F, D_\mathbb{R}, D_I, E)$ an *ordered involutive partial E-field* if:

- $R_F$ is real closed, $F = R_F(i)$, and $D = D_\mathbb{R} \oplus iD_I$ with $D_\mathbb{R}, D_I \subseteq R_F$ $\mathbb{Q}$-subspaces;
- $E\colon D \to F^\times$ is a homomorphism with $E(D_\mathbb{R}) \subseteq R_{F,>0}$ and $E(iD_I) \subseteq S^1(F)$;
- $E(x) > 1 + x$ for $0 \ne x \in D_\mathbb{R}$;
- $\mu \subseteq E(D)$.

Then $E(\bar z) = \overline{E(z)}$ automatically, and $E|_{D_\mathbb{R}}$ is increasing:
$E(y) - E(x) = E(x)(E(y - x) - 1) > E(x)(y - x)$.

Note that $E(D) \cap R_{>0} = E(D_\mathbb{R})$ and $E(D) \cap S^1 = E(iD_I)$. Indeed, a unimodular positive real number is
$1$, and $\ker E \cap R = 0$ because the kernel is $2i\pi_R\mathbb{Z} \subseteq iR$. Each step below is an instance of [R3]
Lemma 3.1, with $F' = R'(i)$ an algebraic closure of $F(\text{new element})$ and $R'$ a real closure of $R_F(\text{new element})$:

- **($e_\mathbb{R}$)** For $a \in R_F \setminus D_\mathbb{R}$: adjoin $t$ realising the cut
  $\{t > ((1 + d + qa)/E(d))^{1/q}\}_{q>0,\ 1+d+qa>0} \cup \{t < (E(d)/(1 + d - pa))^{1/p}\}_{p>0,\ 1+d-pa>0}$ ($d \in D_\mathbb{R}$),
  with $t \notin R_F$, hence transcendental over $F$. Put $E(d + qa) := E(d)t^q$ (positive roots). The strict Taylor
  bound for $d + qa$ is exactly the cut condition. *The cut is non-empty and has no repeated endpoint:* for a lower
  bound $(d, q)$ and an upper bound $(d', p)$, put $u = 1 + d + qa$, $v = 1 + d' - pa$. Weighted AM–GM and the Taylor
  bound on $D_\mathbb{R}$ give
  $u^pv^q \le \big(\tfrac{pu + qv}{p+q}\big)^{p+q} = \big(1 + \tfrac{pd + qd'}{p+q}\big)^{p+q} \le E\big(\tfrac{pd+qd'}{p+q}\big)^{p+q} = E(pd + qd')$.
  Equality throughout would force $\tfrac{pd+qd'}{p+q} = 0$ and $u = v = 1$, hence $a = -d/q \in D_\mathbb{R}$. So every lower
  bound is strictly below every upper bound. By compactness the type of $t$, including "$t \ne \alpha$" for all
  $\alpha \in R_F$, is realised in an elementary extension. Note that $a$ cancels in $pu + qv$.
- **($e_I$)** For $y \in R_F \setminus D_I$: adjoin $c \in (-1,1)$, $c \notin R_F$ (any cut). Put
  $E(iy) := c + i\sqrt{1 - c^2}$ and extend to $\mathbb{Q}iy$ by a coherent system of roots in $S^1(F')$, which is divisible
  (an $n$-th root of a unimodular element is unimodular). $\operatorname{td}(E(iy)/F) = 1$, since
  $c = (E + \bar E)/2$ and $\bar E = E^{-1}$.
- **($l_\mathbb{R}$)** For $b \in R_{F,>0} \setminus E(D_\mathbb{R})$ (so $b \notin E(D)$): adjoin $s \notin R_F$ realising
  $\{s < (E(d)b^q - 1 - d)/q\}_{q>0} \cup \{s > (1 + d - E(d)b^{-p})/p\}_{p>0}$, and put $E(d + qs) := E(d)b^q$. The
  strict Taylor bound is the cut condition. *Non-empty:* $q(1 + d' - E(d')b^{-p}) < p(E(d)b^q - 1 - d)$ is equivalent to
  $(p+q) + pd + qd' < pX + qY$ with $X = E(d)b^q$, $Y = E(d')b^{-p}$. AM–GM gives
  $pX + qY \ge (p+q)(X^pY^q)^{1/(p+q)} = (p+q)E(\tfrac{pd+qd'}{p+q}) \ge (p+q)(1 + \tfrac{pd+qd'}{p+q})$. Equality
  would force $X = Y = 1$, i.e. $b = E(-d/q) \in E(D_\mathbb{R})$.
- **($l_I$)** For $u \in S^1(F) \setminus E(iD_I)$ (so $u \notin E(D)$): adjoin $s \notin R_F$ (any cut), put $E(is) := u$
  and extend by coherent unimodular roots of $u$ in $F$.

In ($e_\mathbb{R}$) and ($l_\mathbb{R}$) the new $E$-values are positive reals; in ($e_I$) and ($l_I$) they are unimodular. Kernel
and $\mu \subseteq E(D)$ are preserved by [R3] Lemma 3.1. (The AM–GM inequalities are sanity-checked numerically
by `amgm_cut_ok` and `amgm_log_cut_ok`.)

### 6.3 Closure and conclusion

Run [R3] Proposition 3.3 with these steps. For $x = a + ib \in F$:

- apply ($e_\mathbb{R}$) to $a$ if $a \notin D_\mathbb{R}$, and ($e_I$) to $b$ if $b \notin D_I$;
- if $x \ne 0$, write $x = |x|\cdot u$ and apply ($l_\mathbb{R}$) to $|x|$ and ($l_I$) to $u$ when needed.

The union $(R, E)$ has these properties:

- $R$ is real closed (a union of real closed fields), and $F = R(i)$ is algebraically closed;
- $D = F$ and $E(F) = F^\times$;
- $E(R) = R_{>0}$ and the strict Taylor bound holds on $R$;
- the kernel is $2iw_1\mathbb{Z}$, so $\pi_R = w_1$ (a).

The chain consists of steps of type (e) and (l) starting at $(\Omega, D_0, E_0)$. So [R3] Lemma 3.2 and Theorem 2(c)
give $\operatorname{td}(V \cup E(V)/\Omega) \ge \dim V - \dim(V \cap D_0)$. [R3] Theorem 3 gives $\delta(V) \ge \delta(V \cap D_0)$,
and [R3] Corollaries 4 and 7 give (d). Finally $\ell \in R$ is the unique real logarithm of $\pi_R$ (as $E|_R$ is
injective), and ${}^4_\ell\pi_R = E_0(w_3\ell) = N$ (e). $\blacksquare$

**Remarks.**

1. The construction needs the non-archimedean $\eta$. An archimedean $R \subseteq \mathbb{R}$ would force
   $E|_R = \exp$ and $w_1 = t_N$ exactly (Lemma 3.1). Claim 2 would then become the open statement that
   $\ln t_N, t_N, {}^2t_N, {}^3t_N$ are algebraically independent.
2. Lemma 5.1 is what makes the construction unconditional. Without it, the case $r = 2$ would need a separate
   functional-independence argument on a surface.
3. [R3] Corollary 8 also carries over: in $R(i)$, the only (sign, branch) pair with an algebraic height-4 tower is
   $(\pi_R, \ell)$, the real branch.

---

## 7. Dichotomy and consequences for the search

| Axioms in addition to the algebraic list (LW, Baker, AIL, 4E, 6E, $\mathrm{SC}_{\le4}$) | ${}^4\pi_R = N$ possible? | Reference |
|---|---|---|
| none (Round 3, unordered) | yes | [R3] Thm 2 |
| $<$, real closed $R$, $F = R(i)$, involution, $E(R) = R_{>0}$ increasing, $3 < \pi_R < 4$, integer part $Z_R$, strict real Taylor bound $E(x) > 1 + x$ | **yes**, unconditionally, with $\operatorname{st}\pi_R = t_N$ | Thm 6.1 |
| the above + continuity of $E(i\cdot)$ at $0$ (no scale) | no barrier claimed; the decoupled $E_b$ shows order/continuity alone cannot pin $\operatorname{st}\pi_R$ | Rem 4.3 |
| the above + $(\mathrm{T}_{\mathrm{trig}})$: $\lvert E(ix) - 1 - ix\rvert \le x^2$ | iff ${}^4\pi \in \mathbb{Z}$ (exact equivalence) | Thm 4.1, Cor 4.2 |

Consequences:

1. **Stop-list addition (proved barren).** Do not search ordered or real-closed exponential-field arguments
   whose only coupling to $\pi$ is the algebraic identity $E(i\pi_R) = -1$, even with integer parts, monotonicity,
   real Taylor bounds, the enclosure $3 < \pi < 4$, and any instances of Schanuel avoiding the five-point span.
   Theorem 6.1 is a model of all of them with ${}^4\pi_R = N$.
2. **What must be used.** A proof of ${}^4\pi \notin \mathbb{Z}$ has to use the analytic normalisation of the circular
   exponential near $0$ (e.g. $\sin x/x \to 1$, or its consequences: Taylor bounds, series and integral formulas for
   $\pi$, zero estimates). It must use this jointly with the real tower, because Lemma 3.1 shows the real tower alone
   pins only $\operatorname{st}\varpi = t_N$. The live mechanisms are therefore those that *quantify* the difference
   $\pi - t_N$:
   - transcendence-measure / Liouville-type arguments (how close can $\pi$ be to the super-root $t_N$?);
   - holonomy and Padé methods for $\pi$ (Track I);
   - analytic zero-counting in a neighbourhood of $(\pi, {}^4\pi)$.
   This matches the "double-lock" region (#99): $<$, $\mathbb{Z}$, and $e^{i\pi} = -1$ *with analytic control*.
3. **R4.1c finite core for Lean** (mathematical content, no signatures here):
   - (i) Theorem 2.1, integer parts are standard on bounded sets: elementary, a good Bronze/Silver Lean target;
   - (ii) Lemma 3.1, standard-part forcing: formalise for archimedean-class residue maps, or in the special case
     $R \subseteq \mathbb{R}$, where it says an increasing homomorphism $\mathbb{R} \to \mathbb{R}_{>0}$ with ${}^4\varpi = N$ is
     $e^{cx}$ with $e^c = t_N$;
   - (iii) Theorem 4.1(1) in the archimedean special case: a character $\chi\colon\mathbb{R} \to S^1$ with
     $|\chi(x) - 1 - ix| \le x^2$ near $0$ is $e^{ix}$;
   - (iv) Lemma 5.1.

---

## 8. Three ways we might fool ourselves

1. *"Order is outside the Round 3 barrier, so it must help."* Theorem 6.1 shows order, integer parts and real
   Taylor bounds are compatible with the barrier. Only the trigonometric scale removes it, and then the question is
   equivalent to the original (Cor 4.2). Any claimed ordered obstruction that does not visibly use $\sin x \sim x$ is
   wrong.
2. *"Generic td $= 4$ at $t_N$."* For the actual real super-root this is Schanuel's prediction, not a theorem. The
   unconditional statement is $\delta \le 0$ (Prop 1.2), and the free-configuration statement is $\delta = 0$.
3. *"$\mathbb{Z}$ can never help."* With $\mathbb{Z}$ in the language, $\pi$ is definable (Rem 1.4), so "no axiom can exclude"
   is false. The defensible statement is relative: arguments that use only properties shared with some $t_N$ cannot
   exclude.

---

## 9. Executable corroboration

`prm_search/ordered_field_probe.py` (run time $< 1$ s) and `prm_search/test_ordered_probe.py` check:

- exact Jacobian ranks for Prop 1.2(2): rank $4$ for the full real configuration, and $\operatorname{rank} \ge \dim$ for all
  1119 subspaces with echelon entries of absolute value $\le 2$;
- the super-root lattice numbers of Theorem 1.3, with an `mpmath.iv` monotone enclosure of $\log\log{}^4t$ on
  $[3.14159, 3.14160]$;
- Theorem 2.1 in a toy Hahn-type ordered ring with an explicit integer part;
- the tower bounds of Corollary 2.2;
- the second-derivative identity of Lemma 5.1, solved exactly;
- the Claim 1 kernel computation, done symbolically;
- Lemma M, by random rational plane points;
- the AM–GM cut inequalities, on random rational data;
- $(\mathrm{T}_{\mathrm{trig}}) \Rightarrow b = 1$, and its violation for $b = \pi/3.5$;
- the decoupled model $E_b$, at height 2 ($t^t = 30$, $\pi_{E_b} = t$).

Probe output (2026-11-29, Python 3.12, SymPy 1.14.0, mpmath 1.3.0):

```text
[Q1] real 4-point config: td <= 4, generic td >= 4  =>  delta(D_R) = 0; 1119 subspaces, min(rank - dim) = 0 (all delta >= 0)
[Q1] with y0 = i*pi: delta(D_0) <= -1 in every E-field
[Q1] log10(4^^pi) = 6.66262452971e+17, log10 gap(t_N) = -6.66262452971e+17, bits to isolate pi = 2.213276e+18 (Track V p* = 2.213276e+18)
[Q1] log10 #super-roots in (3.14159, 3.14160) ~ 6.667589778e+17
[Q2] log10: 4^^3 = 3.6383346e+12 < 4^^pi = 6.6626245e+17 < 4^^4 = 8.0723047e+153
[Q3] f''=0 identity solutions (a,b): [{a: 0, b: 0}, {a: 0, b: 1}, {a: 1, b: 0}]; formula check 0
[Q3] T_trig violated for b = pi/3.5 at x = 0.0625; b = 1: None
```

---

## 10. Sources, O5 row and dated check

**Sources.**

- **[R3]** `curriculum_memory/EXPONENTIAL_FIELD_BARRIER.md` (Round 3), Theorems 1–3, Lemmas 3.1–3.2, Proposition 3.3,
  Corollaries 4, 7, 8.
- M.-H. Mourgues, J.-P. Ressayre, *Every real closed field has an integer part*, J. Symbolic Logic 58 (1993), no. 2,
  641–647. **Citation correction:** `purposes_round4.md` §3 gives the title as "Every real closed *exponential* field
  has an integer part"; the published title has no "exponential" (checked 2026-11-29).
- J. C. Shepherdson, *A non-standard model for a free variable fragment of number theory*, Bull. Acad. Polon. Sci. 12
  (1964), 79–86 (integer parts and open induction; not re-read).
- L. van den Dries, A. Macintyre, D. Marker, *The elementary theory of restricted analytic fields with exponentiation*,
  Ann. of Math. 140 (1994), 183–205 (o-minimality of $\mathbb{R}_{\mathrm{an},\exp}$; used only for the existence of a
  saturated o-minimal $\mathbb{R}^*$ with $\exp^*$ and dimension theory); A. Wilkie, J. AMS 9 (1996).
- Gelfond–Schneider theorem (standard attribution).

| ID | Novelty tag | Evidence class | External / human gate | Dated check |
|---|---|---|---|---|
| `R4.1c` (this note: Thm 2.1, Lemma 3.1, Thm 4.1, Lemma 5.1, Thm 6.1) | `routine` | `LLM-audited (unrefereed)` | `no` | 2026-11-29 |

*Why `routine`.* All methods are standard:

- residue fields of ordered fields and continuous characters (§§2–4);
- Gelfond–Schneider and Liouville-type function-field arguments (§5);
- Kirby/Zilber free extensions, with an order-respecting cut-realisation step via AM–GM (§6).

No literature search found ordered exponential fields studied together with tetration. The dichotomy of §7, that
order is harmless and only the trigonometric scale matters, is a new observation about this specific problem.
If the coordinator or the human owner regards Theorem 6.1 together with Corollary 4.2 as `new mathematics`, the
human gate applies.
