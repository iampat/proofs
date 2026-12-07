# Three questions about ${}^4\pi = \pi^{\pi^{\pi^\pi}}$ and exponential fields

*Draft of 2026-12-07, prepared with the help of language models. Each paragraph that makes a claim ends with a mark. "Lean kernel": it paraphrases one theorem proved in Lean 4 with Mathlib and claims nothing beyond it (formal statements on request). "Language models only": checked by language models, not refereed by a person (`LLM-audited (unrefereed)`). Nothing here is claimed to be new.*

**Notation.** $\log$ is the real logarithm, $\ell = \log\pi$, $v = \pi^\pi$, $u = \pi^v = {}^3\pi$, so ${}^4\pi = e^{u\ell}$; $\mathbb{C}_{\exp} = (\mathbb{C}, \exp)$. Here an *exponential field* $(K, E)$ is a full one (an ELA-field, [BK, §9.1]): an algebraically closed field of characteristic $0$ with a surjective homomorphism $E: (K, +) \to (K^\times, \cdot)$. For a finite-dimensional $\mathbb{Q}$-subspace $V \subseteq K$, $\delta(V) = \operatorname{trdeg}_\mathbb{Q}\mathbb{Q}(V \cup E(V)) - \dim_\mathbb{Q}V$; Schanuel's conjecture says $\delta \ge 0$ in $\mathbb{C}_{\exp}$. Let $x = (i\pi, \ell, \pi\ell, v\ell, u\ell)$, with $e^{x_j} = -1, \pi, v, u, {}^4\pi$, and $V_4 = \mathrm{span}_\mathbb{Q}(x_1, \dots, x_5)$.

## 1. The problem

To prove: ${}^4\pi \notin \mathbb{Z}$. Reduction: if $1, \pi, v, u$ are linearly independent over $\mathbb{Q}$, and if $\operatorname{trdeg}_\mathbb{Q}\mathbb{Q}(x_1, \dots, x_5, e^{x_1}, \dots, e^{x_5}) \ge 5$ holds whenever $x_1, \dots, x_5$ are linearly independent over $\mathbb{Q}$ (Schanuel's inequality at this one tuple), then ${}^4\pi$ is not an integer. *Lean kernel.*

In terms of $\delta$: the first hypothesis gives $\dim V_4 = 5$. If ${}^4\pi = N \in \mathbb{Z}$, then $\mathbb{Q}(V_4 \cup e^{V_4})$ is algebraic over $\mathbb{Q}(\pi, \ell, v, u)$, so $\delta(V_4) \le 4 - 5$. Both hypotheses follow from Schanuel's conjecture. Neither is known; as far as we know, even the irrationality of $\pi^\pi$ is open. *Language models only.*

## 2. The bridge

> **(B)** If ${}^4\pi \in \mathbb{Z}$, then $\pi, \log\pi, \pi^\pi, {}^3\pi$ are algebraically dependent over $\mathbb{Q}$.

Equivalently, the algebraic independence of these four numbers (which follows from Schanuel's conjecture) implies ${}^4\pi \notin \mathbb{Z}$. (B$_N$) is the case ${}^4\pi = N$. We know no proof. *Language models only.*

**A comparison model.** For every integer $N \ge 2$ there is a countable exponential field $(K, E)$ with elements $i_K, \pi_K, \ell_K$ such that $i_K^2 = -1$, $\pi_K$ is transcendental, $E(i_K\pi_K) = -1$, $E(\ell_K) = \pi_K$ and, for $v_K = E(\pi_K\ell_K)$ and $u_K = E(v_K\ell_K)$, $E(u_K\ell_K) = N$; in it the analogue of $V_4$ has dimension 5, the span of its first four generators has dimension 4, Schanuel's inequality holds for every linearly independent tuple of length at most 4, and $\delta \ge -1$ everywhere (transcendence degree over $\overline{\mathbb{Q}}$ in the formal statement). *Lean kernel.*

Hence $\pi_K, \ell_K, v_K, u_K$ are algebraically independent, and the polynomials over $\mathbb{Q}$ vanishing at $(\pi_K, \ell_K, v_K, u_K, N)$ are the multiples of $X_5 - N$. So a Boolean combination of polynomial equations over $\mathbb{Q}$, true at $(\pi, \ell, v, u, {}^4\pi)$ and false at that 5-tuple, implies (B$_N$): no such statement is a smaller step than (B). At height 2 the analogue of (B) is: if $\pi^\pi$ is algebraic, then $\pi$ and $\log\pi$ are algebraically dependent. A theorem excluding $\delta(V) = -1$ in $\mathbb{C}$ whenever $V$ has a $\mathbb{Q}$-basis linearly independent over $\overline{\mathbb{Q}}$ would give both forms and also, at $\mathbb{Q} + \mathbb{Q}i\pi$ and $\mathbb{Q}i\pi + \mathbb{Q}\ell$, the algebraic independence of $e$ and $\pi$ and the transcendence of $\log\pi$, both open as far as we know (for $\log\pi$ see [Wal]). *Language models only.*

## 3. The remark of [BK, §9.2] at the tower base

$K$ need not solve exponential equations such as $E(z) = z$ (solvable in $\mathbb{C}$), so it does not control sentences with quantifiers; for those the comparison structure comes from [BK]. Let $L$ be the language of rings with a unary function $E$ and constants $i, p, \lambda$; if ${}^4\pi = N$, $(\mathbb{C}, \exp; i, \pi, \ell)$ satisfies (E1) $E(ip) = -1$, (E2) $E(\lambda) = p$ and (E3) $E(E(E(p\lambda)\lambda)\lambda) = N$. Fix an integer $N \ge 2$. Let $\pi_0, \ell_0, v_0, u_0$ be algebraically independent over $\overline{\mathbb{Q}} \subset \mathbb{C}$, $D = \mathrm{span}_\mathbb{Q}(i\pi_0, \ell_0, \pi_0\ell_0, v_0\ell_0, u_0\ell_0)$, and $F_N$ the partial exponential field [BK, §9.2] on $D$ with field $\mathbb{Q}(D \cup E(D))$, where the generators have exponentials $-1, \pi_0, v_0, u_0, N$, with principal values $E(qi\pi_0) = e^{q\pi i}$ and $E(qu_0\ell_0) = N^q > 0$ for $q \in \mathbb{Q}$, and any division sequences of $\pi_0, v_0, u_0$. It has standard kernel, $\delta(D) = -1$, and $\delta \ge 0$ on proper subspaces of $D$. [BK, §9.2] gives over $F_N$ an exponential field $\mathbb{M}(F_N)$: the model of cardinality continuum, unique up to isomorphism over $F_N$ [BK, Theorem 1.7], of the axioms of [BK, Theorem 8.2], which include strong exponential-algebraic closedness and the countable closure property. *Language models only.*

> **Statement Q** (the closing remark of [BK, §9.2] written out at $F_N$, with [BK, Theorems 1.7 and 8.2] and [BK, §10]). Let $N \ge 2$ be an integer with ${}^4\pi = N$. Then at least one holds:
> - (a) $\pi, \ell, v, u$ are algebraically dependent;
> - (b) some finite-dimensional $\mathbb{Q}$-subspace $V \supseteq V_4$ of $\mathbb{C}$ has $\delta(V) < \delta(V_4)$;
> - (c) $\mathbb{C}_{\exp}$ is not strongly exponentially-algebraically closed ([BK, Theorem 8.2, axiom 4], trivial base): for some $n \ge 1$, some irreducible, free and rotund $W \subseteq \mathbb{G}_a^n \times \mathbb{G}_m^n$ of dimension $n$ over $\mathbb{C}$ and some finite tuple $a$ from $\mathbb{C}$, no $x \in \mathbb{C}^n$ with $(x, e^x) \in W$ is $\mathbb{Q}$-linearly independent over $\mathrm{span}_\mathbb{Q}(a)$;
> - (d) $(\mathbb{C}, \exp; i, \pi, \ell) \cong (\mathbb{M}(F_N), E; i, \pi_0, \ell_0)$.

(c) mentions neither the tower nor $N$. *Reason:* if (a) fails, $\mathbb{Q}(V_4 \cup e^{V_4})$ with $\exp$ on $V_4$ is a copy of $F_N$; if (b) also fails, it is strong in $\mathbb{C}$ (predimension axiom, full atomic diagram); if (c) fails, closedness holds over it (put a basis of $V_4$ into $a$); the countable closure property holds in $\mathbb{C}$ over a countable base [BK, §10]; uniqueness gives (d). So if ${}^4\pi = N$, a sentence of $L$ (first-order, or in $L_{\omega_1,\omega}(Q)$ with $Q$ for "uncountably many") proved in $\mathbb{C}$ and false in $\mathbb{M}(F_N)$ forces (a), (b) or (c). Every case of that closedness holds in $\mathbb{M}(F_N)$, and so does Schanuel's inequality on every span $U \not\supseteq D$ (as $\delta(U) \ge \delta(U \cap D) \ge 0$). *Language models only: four readings of [BK] against its arXiv source, by models of two families.*

## 4. Two analytic remarks

$\mathbb{M}(F_N)$ has no order or topology, so it does not test statements of analysis. Two standard observations, for an integer $N \ge 2$:

- **Super-roots.** A unique real $t_N > 1$ has ${}^4t_N = N$, with $|t_N - \pi| < 10^{-6.6 \times 10^{17}}$ if $|N - {}^4\pi| < 1$ (floating-point estimate). $(\mathbb{C}, \exp; i, t_N, \log t_N)$ satisfies (E2) and (E3), so a proof must use a property of $\pi$ that $t_N$ lacks; in $L$ that is (E1).
- **Rescaled exponential.** With $\alpha = \pi/t_N$, $(\mathbb{C}, e^{\alpha z}; i, t_N, \log(t_N)/\alpha)$ satisfies (E1) to (E3), and $e^{\alpha z}$ is a holomorphic homomorphism, real on $\mathbb{R}$. Among holomorphic homomorphisms $\mathbb{C} \to \mathbb{C}^\times$ only $\exp$ has derivative 1 at 0, so a proof must use that normalisation.

*Language models only.*

## 5. Questions

1. **A second relation.** If ${}^4\pi = N$ and $\dim V_4 = 5$, then $\delta(V_4) \le -1$, and (B$_N$) says $\delta(V_4) \le -2$. Is a theorem known, for $\exp$ or an analogous function and for any class of finite-dimensional $V \subset \mathbb{C}$ on which $\delta \ge 0$ is not already proved, that derives $\delta(V) \le -2$ from $\delta(V) \le -1$: one that turns a single algebraic relation forbidden by Schanuel's conjecture into a second, independent one, without excluding the first? (The results we know prove $\delta \ge 0$ on a class (Lindemann–Weierstrass for $V \subset \overline{\mathbb{Q}}$; [Nes]; Ax's theorem [Ax] for functions, silent at constant points), or need an algebraic point with a linear differential or Mahler system or modular structure [Sch, Beu, Phi, AF].)
2. **The model over the tower base.** Is Statement Q a correct reading of [BK, §9.2]? Is any sentence of $L$ proved in $(\mathbb{C}, \exp; i, \pi, \log\pi)$ that is false in $(\mathbb{M}(F_N), E; i, \pi_0, \ell_0)$ for every integer $N \ge 2$, or at least for both $N = \lfloor {}^4\pi \rfloor$ and $N = \lceil {}^4\pi \rceil$? (Not meant: the immediate separations by Hermite's theorem, from a model over a base with $E(1)$ algebraic, and by a numerical estimate of ${}^4\pi$, from $\mathbb{M}(F_N)$ for any other $N$.)
3. **Equality at rank 2.** Is $\delta(\mathbb{Q}i\pi + \mathbb{Q}z) = 0$, that is $\operatorname{trdeg}_\mathbb{Q}\mathbb{Q}(\pi, z, e^z) = 2$, proved for one explicitly given $z \notin \mathbb{Q}i\pi$ with $z$ or $e^z$ algebraic over $\mathbb{Q}(\pi)$ (so the degree is at most 2), outside the family $z \in (\mathbb{Q}^\times\sqrt{d} + \mathbb{Q}i)\pi$, $d$ a positive integer, of Nesterenko's theorem [Nes]? We ask for a named $z$: Lindemann–Weierstrass gives the equality for some $z \in \{1, \sqrt2\}$ and for some $z \in \{\pi + 1, \pi + \sqrt2, \pi + \sqrt3\}$, without saying which. For $z = 1$ and $z = \log\pi$ it is open as far as we know.

*Every assertion in this section: language models only. "As far as we know" and "the results we know" rest on web searches, without MathSciNet or zbMATH.*

## References

- [AF] B. Adamczewski, C. Faverjon, Méthode de Mahler : relations linéaires, transcendance et applications aux nombres automatiques, Proc. London Math. Soc. (3) 115 (2017), 55–90.
- [Ax] J. Ax, On Schanuel's conjectures, Ann. of Math. (2) 93 (1971), 252–268.
- [BK] M. Bays, J. Kirby, Pseudo-exponential maps, variants, and quasiminimality, Algebra Number Theory 12 (2018), 493–549; arXiv:1512.04262. Theorem numbers as in arXiv v3.
- [Beu] F. Beukers, A refined version of the Siegel–Shidlovskii theorem, Ann. of Math. (2) 163 (2006), 369–379.
- [Nes] Yu. V. Nesterenko, Modular functions and transcendence questions, Sb. Math. 187 (1996), 1319–1348.
- [Phi] P. Philippon, Groupes de Galois et nombres automatiques, J. London Math. Soc. (2) 92 (2015), 596–614.
- [Sch] Th. Schneider, Arithmetische Untersuchungen elliptischer Integrale, Math. Ann. 113 (1937), 1–13.
- [Wal] M. Waldschmidt, Open Diophantine problems, Mosc. Math. J. 4 (2004), 245–305; arXiv:math/0312440.
