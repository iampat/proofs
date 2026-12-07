# A question about ${}^4\pi = \pi^{\pi^{\pi^\pi}}$ and exponential fields

*Draft, 2026-12-07, prepared with the help of language models. Each paragraph that makes a claim ends with one of two marks: "checked by the Lean kernel" or "checked only by language models, not refereed". Nothing here is claimed to be new.*

**Notation.** $\ell = \log\pi$, $v = \pi^\pi$, $u = \pi^v = {}^3\pi$, so ${}^4\pi = e^{u\ell}$. An *exponential field* $(K, E)$ is an algebraically closed field of characteristic $0$ with a surjective homomorphism $E: (K, +) \to (K^\times, \cdot)$. For a finite-dimensional $\mathbb{Q}$-subspace $V \subseteq K$, $\delta(V) = \operatorname{trdeg}_\mathbb{Q}\mathbb{Q}(V \cup E(V)) - \dim_\mathbb{Q}V$; Schanuel's conjecture says $\delta \ge 0$ in $\mathbb{C}_{\exp}$. Let $V_4 = \mathrm{span}_\mathbb{Q}(i\pi, \ell, \pi\ell, v\ell, u\ell)$, with exponentials $-1, \pi, v, u, {}^4\pi$.

## 1. The problem

To prove: ${}^4\pi \notin \mathbb{Z}$. If ${}^4\pi = N \in \mathbb{Z}$, then $\mathbb{Q}(V_4 \cup e^{V_4}) \subseteq \mathbb{Q}(i, \pi, \ell, v, u)$, so $\delta(V_4) \le 4 - \dim V_4$. Hence Schanuel's inequality for $V_4$, with the $\mathbb{Q}$-linear independence of $1, \pi, v, u$, implies ${}^4\pi \notin \mathbb{Z}$. *Checked by the Lean kernel.*

## 2. The bridge

> **(B)** If ${}^4\pi = N \in \mathbb{Z}$, then $\pi, \log\pi, \pi^\pi, {}^3\pi$ are algebraically dependent over $\mathbb{Q}$.

Equivalently, the algebraic independence of $\pi, \ell, v, u$ (a consequence of Schanuel's conjecture) implies ${}^4\pi \notin \mathbb{Z}$. We know no proof. *Checked only by language models, not refereed.*

**A free model.** Fix $N \ge 2$. There is a countable exponential field $(K, E)$ with $E(i\pi_K) = -1$, $E(\ell_K) = \pi_K$ and, for $v_K = E(\pi_K\ell_K)$ and $u_K = E(v_K\ell_K)$, $E(u_K\ell_K) = N$; in it the analogues of $V_4$ and of its first four generators have dimensions 5 and 4, Schanuel's inequality holds for tuples of length at most 4, and $\delta \ge -1$ everywhere. *Checked by the Lean kernel.*

Hence $\pi_K, \ell_K, v_K, u_K$ are algebraically independent, and the polynomials over $\mathbb{Q}$ vanishing at $(\pi_K, \ell_K, v_K, u_K, N)$ are the multiples of $X_5 - N$. So a Boolean combination of polynomial equations over $\mathbb{Q}$ in $(\pi, \ell, v, u, {}^4\pi)$ true in $\mathbb{C}$ and false in $K$ implies (B) for that $N$ (else the complex 5-tuple would have the same ideal), so it is no smaller a step. At height 2, (B) reads: if $\pi^\pi$ is algebraic, then $\pi$ and $\log\pi$ are algebraically dependent. A theorem excluding $\delta(V) = -1$ in $\mathbb{C}$ whenever $V$ has a basis no two elements of which are proportional over $\overline{\mathbb{Q}}$ would give both forms, and on the way (at $\mathbb{Q} + \mathbb{Q}i\pi$ and $\mathbb{Q}i\pi + \mathbb{Q}\ell$) the algebraic independence of $e$ and $\pi$ and the transcendence of $\log\pi$, both open as far as we know. *Checked only by language models, not refereed.*

## 3. The quantifier question

Let $L$ be the language of rings with a unary function $E$ and constants $i, p, \lambda$. If ${}^4\pi = N$, $(\mathbb{C}, \exp; i, \pi, \ell)$ satisfies (E1) $E(ip) = -1$, (E2) $E(\lambda) = p$ and (E3) $E(E(E(p\lambda)\lambda)\lambda) = N$. Quantified sentences escape this: $\exists z\, E(z) = z$ holds in $\mathbb{C}$, fails in $K$, and says nothing about ${}^4\pi$. So let $F_N$ be the partial exponential field [BK, §9] on $D = \mathrm{span}_\mathbb{Q}(i\pi_0, \ell_0, \pi_0\ell_0, v_0\ell_0, u_0\ell_0)$, with $\pi_0, \ell_0, v_0, u_0$ algebraically independent, exponentials $-1, \pi_0, v_0, u_0, N$, principal values on the algebraic part, $E(qi\pi_0) = e^{q\pi i}$ and $E(qu_0\ell_0) = N^q > 0$ ($q \in \mathbb{Q}$, values in $\overline{\mathbb{Q}} \subset \mathbb{C}$), and any coherent systems of roots of $\pi_0, v_0, u_0$. It has standard kernel and $\delta(D) = -1$. Over it, [BK, §9.2] builds an exponential field $\mathbb{M}(F_N)$, the unique model of cardinality continuum [BK, Theorem 1.7] of the axioms of [BK, Theorem 8.2], which include strong exponential-algebraic closedness and the countable closure property. (Other roots separate trivially, e.g. $E(u_0\ell_0/2) = -2$ for $N = 4$.) *Checked only by language models, not refereed.*

> **Proposition Q.** Fix $N \ge 2$ and suppose ${}^4\pi = N$. Then at least one holds:
> - (a) $\pi, \ell, v, u$ are algebraically dependent;
> - (b) some finite-dimensional $V \supseteq V_4$ has $\delta(V) < \delta(V_4)$;
> - (c) $\mathbb{C}_{\exp}$ is not strongly exponentially-algebraically closed: for some irreducible, free and rotund $W \subseteq \mathbb{G}_a^n \times \mathbb{G}_m^n$ of dimension $n$ [BK] and finite tuple $a$, no $x$ with $(x, e^x) \in W$ is $\mathbb{Q}$-linearly independent over $a$;
> - (d) $(\mathbb{C}, \exp; i, \pi, \ell) \cong (\mathbb{M}(F_N), E; i, \pi_0, \ell_0)$.

Branch (c) mentions neither the tower nor $N$. *Sketch:* not (a) makes the field of $V_4 \cup e^{V_4}$, with $\exp$ on $V_4$, a copy of $F_N$; not (b) gives the predimension axiom and the full atomic diagram; not (c) gives closedness (put a basis of $V_4$ into $a$); the other axioms hold in $\mathbb{C}$ [BK, §10]; uniqueness gives (d). With the standard base and no hypothesis, the argument returns [BK, Theorem 1.4]: $\mathbb{C}_{\exp}$ is isomorphic to Zilber's field [Zil] if and only if Schanuel's conjecture and strong exponential-algebraic closedness hold. So if ${}^4\pi = N$, a sentence of $L$ (first-order or $L_{\omega_1,\omega}(Q)$) proved true in $\mathbb{C}$ and false in $\mathbb{M}(F_N)$ forces (a), (b) or (c). The proved closedness results for $\mathbb{C}$ that we checked hold in $\mathbb{M}(F_N)$, and so do the classical transcendence theorems, as far as they are instances of Schanuel's inequality on spans not containing $D$. *Checked only by language models (for Proposition Q, two readings of [BK] by one model family), not refereed.*

## 4. Two analytic constraints

For statements of analysis, which $\mathbb{M}(F_N)$ cannot express, two constraints bear on proofs.

- **Super-roots.** For each integer $N \ge 2$ some real $t_N > 1$ has ${}^4t_N = N$; if $|N - {}^4\pi| < 1$, $t_N$ agrees with $\pi$ to about $6.7 \times 10^{17}$ digits. $(\mathbb{C}, \exp; i, t_N, \log t_N)$ satisfies (E2) and (E3), so a proof must use $e^{i\pi} = -1$.
- **Rescaled exponential.** $E(z) = e^{\alpha z}$, $\alpha = \pi/t_N$, is entire and real on $\mathbb{R}$, and $(\mathbb{C}, E; i, t_N, \log(t_N)/\alpha)$ satisfies (E1) to (E3). It differs from $\exp$ only in $E'(0) = \alpha$, which is not 1 when $t_N \ne \pi$, so a proof must use $E'(0) = 1$; as a change of rate on the real axis is absorbed into $\lambda$, it must use the rate on the imaginary axis.

*Checked only by language models, not refereed.*

## 5. Questions

1. Is a theorem known, in any setting, that turns one algebraic value of $\exp$ at a point with transcendental coordinates into a second algebraic relation, with linearly independent exponents? (Known analogues need an algebraic point with a linear differential or Mahler system, or modular structure [Sch, Beu, Phi, AF].)
2. Is Proposition Q correct, and is it known (compare the closing remark of [BK, §9.2] on soft methods)? Is any property of $\mathbb{C}_{\exp}$ proved that fails in a Bays–Kirby model over a base with a failure of Schanuel's inequality?
3. Is a defect-0 statement known at rank 2 with the exponent $i\pi$, outside the modular family of Nesterenko [Nes]? That is, a proof of $\operatorname{trdeg}\mathbb{Q}(\pi, z, e^z) = 2 = \dim_\mathbb{Q}(\mathbb{Q}i\pi + \mathbb{Q}z)$ for some $z$ with the degree evidently at most 2, other than cases of Nesterenko's theorem such as $z = \pi$. For $z = 1$ and $z = \log\pi$ this is open as far as we know.

*Parenthetical remarks and statements of what is open: checked only by language models, not refereed.*

## References

- [AF] B. Adamczewski, C. Faverjon, Méthode de Mahler : relations linéaires, transcendance et applications aux nombres automatiques, Proc. London Math. Soc. (3) 115 (2017), 55–90.
- [BK] M. Bays, J. Kirby, Pseudo-exponential maps, variants, and quasiminimality, Algebra Number Theory 12 (2018), 493–549; arXiv:1512.04262. Theorem numbers as in arXiv v3.
- [Beu] F. Beukers, A refined version of the Siegel–Shidlovskii theorem, Ann. of Math. (2) 163 (2006), 369–379.
- [Nes] Yu. V. Nesterenko, Modular functions and transcendence questions, Sb. Math. 187 (1996), 1319–1348.
- [Phi] P. Philippon, Groupes de Galois et nombres automatiques, J. London Math. Soc. (2) 92 (2015), 596–614.
- [Sch] Th. Schneider, Arithmetische Untersuchungen elliptischer Integrale, Math. Ann. 113 (1937), 1–13.
- [Zil] B. Zilber, Pseudo-exponentiation on algebraically closed fields of characteristic zero, Ann. Pure Appl. Logic 132 (2005), 67–95.
