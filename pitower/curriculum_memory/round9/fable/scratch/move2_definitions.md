# Round 9, Move 2: addendum to the definitions, for every Move 2 work order

Written by the strategist (Claude Fable 5.2), 2026-12-07 (UTC). Read `pitower/curriculum_memory/round9/fable/scratch/move1_definitions.md` first: it holds the notation, the numbers, the decoys M1($N$), M2($N$), $t_N$, $E_{(\alpha)}$, the controls, the statements (SR), (SR+), (SN), (SR$_2$) and Proposition W. This file adds what Move 2 needs. Mathematics here is `LLM-audited (unrefereed)` unless a line names a Lean declaration.

**One override.** Where the Move 1 file says `round9/move1/<order-id>/`, read `pitower/curriculum_memory/round9/move2/<order-id>/`. All other rules of its §6 apply unchanged: no git command (not even a read-only one), no subagent, write only in your output folder, `report.md` within 30 minutes, plain language, no exclamation mark, evidence marks, a list of checks run and checks not run.

## 1. The language and the sentences

- $L$: the language of rings with a unary function $E$ and three constants $i$, $p$ (the base, in the role of $\pi$) and $\lambda$ (its logarithm). A *sentence* is a closed formula of $L$, of any quantifier depth. Unless an order says otherwise, "sentence" also covers infinitary sentences ($L_{\omega_1,\omega}$, with or without the quantifier "there are uncountably many"): any statement whose truth is preserved by isomorphisms of $L$-structures.
- $\tau_N$ is the quantifier-free sentence $E(ip) = -1 \wedge E(\lambda) = p \wedge E(E(E(p\lambda)\lambda)\lambda) = N$. In $(\mathbb{C}, \exp; i, \pi, \log\pi)$ it is H.
- $L^+$: $L$ with a predicate for the real numbers (equivalently, with the order on the reals, or complex conjugation and the absolute value). Statements of analysis live in $L^+$ or beyond it.

## 2. The decoys, and how to read a quantified sentence at each

The first four structures below satisfy $\tau_N$. A sentence $\sigma$ can help only if it is true in $\mathbb{C}$ and false in each of them; otherwise $\sigma \wedge \tau_N$ is consistent as far as that decoy can tell. The last two rows are tests of a proof, explained under the table.

| Decoy | Structure | Satisfies | Lacks |
|---|---|---|---|
| M1($N$) | Lean, `lock1_t42_kills_lattice_without_pureRelativeStep` | field axioms, surjective $E$, kernel $2i\pi_K\mathbb{Z}$, defect at most 1, $\pi_K, \ell, w_2, w_3$ independent | solutions of $E(z) = f(z)$ (Move 1 breaker §1.3): it is the free closure, not an exponentially-algebraically closed field |
| $\mathbb{M}_N$ | the Bays–Kirby model $\mathbb{M}(F_N)$ over the tower base $F_N$ (the partial exponential field on $D_0 = \mathrm{span}_\mathbb{Q}(i\pi_K, \ell, \pi_K\ell, w_2\ell, w_3\ell)$ with $\ell, \pi_K, w_2, w_3$ algebraically independent, $E(w_3\ell) = N$, and the root data of M1) | all of the above, and: strong exponential-algebraic closedness, the countable closure property, quasiminimality, cardinality continuum, Schanuel's inequality over the base | nothing on Zilber's list except Schanuel's inequality on spans that contain $D_0$ |
| $E_{(\alpha)}$, $\alpha = \pi/t_N$ | $(\mathbb{C}, e^{\alpha z};\ i,\ t_N,\ \log(t_N)/\alpha)$ | everything analysis proves about an entire exponential $e^{\alpha z}$ with real $\alpha$: holomorphy, order 1, real on the reals, conjugation, kernel $2it_N\mathbb{Z}$ | only the normalisation $E'(0) = 1$ |
| $E_b$, $b = \pi/t_N$ | $(\mathbb{C},\ x + iy \mapsto e^{x + iby};\ i,\ t_N,\ \log t_N)$ | the real exponential exactly, a continuous homomorphism, kernel $2it_N\mathbb{Z}$ | holomorphy |
| $t_N$ alone | $(\mathbb{C}, \exp;\ i,\ t_N,\ \log t_N)$ | everything true of $\exp$ | the conjunct $E(ip) = -1$ of $\tau_N$ |
| non-integer value | $(\mathbb{C}, \exp;\ i,\ \pi,\ \log\pi)$ with the real number $y = {}^4\pi$ in place of $N$ | everything | integrality of the value |

- Sources for $\mathbb{M}_N$: `pitower/curriculum_memory/round7_ideas/L8/fable_kill_L8.md` §2.2 (the proposal), `pitower/curriculum_memory/round7_ideas/L8/genB_resurrection_L8.md` §1.2 and §1.3 (a clause-by-clause check against the TeX source of Bays and Kirby, arXiv:1512.04262v3, by a Gemini 4 Neon worker), and line 39 of `pitower/curriculum_memory/obstruction_log.jsonl`. Evidence class: `LLM-audited (unrefereed)`. It is not a Lean object.
- The last two rows are not models of a different theory. They are the true structure with one hypothesis removed. They test a *proof*: a proof that never uses $e^{i\pi} = -1$ would run at $t_N$, and a proof that never uses that $N$ is an integer would run at $y$.
- In $L^+$ there is no Lock 1 model: M1 and $\mathbb{M}_N$ have no real subfield and no topology. "Cannot be stated there" is not "false there".
- **Reading rule.** For a sentence $\sigma$ of $L$ or $L^+$, report five truth values: in $\mathbb{C}$; in M1($N$); in $\mathbb{M}_N$; under $E_{(\alpha)}$; under $E_b$. Then say whether the proof of $\sigma$ in $\mathbb{C}$ uses $e^{i\pi} = -1$ (would it run at $t_N$?) and whether it uses that $N$ is an integer.

## 3. Proposition Q (the claim Move 2 tests)

**Statement (`LLM-audited (unrefereed)`; a corollary of the Round 7 audit and of the uniqueness theorem of Bays and Kirby, not checked against the source in this session).** Fix $N \ge 2$ and suppose H holds in $\mathbb{C}$. Then at least one of the following holds.

- **(a)** $\pi, \log\pi, \pi^\pi, {}^3\pi$ are algebraically dependent. This is the conclusion of (SR).
- **(b)** Some finite tuple of complex numbers has negative predimension over the tower span: there is a finite-dimensional $V \supseteq V_4$ with $\delta(V) < \delta(V_4)$. This is (SR+).
- **(c)** $\mathbb{C}$ fails the closedness axiom over the tower base (axiom 4 of Theorem 8.2 of Bays and Kirby): some free and rotund system of exponential-polynomial equations over a finitely generated extension of the tower field has no solution of the required kind in $\mathbb{C}$.
- **(d)** $(\mathbb{C}, \exp; i, \pi, \log\pi)$ is isomorphic to $\mathbb{M}_N$ with its constants. Then every sentence of $L$ has the same truth value in both.

**Corollary.** Under H, a sentence of $L$ that is true in $\mathbb{C}$ and false in $\mathbb{M}_N$ forces (a), (b) or (c).

**Proof sketch.**
1. If (a) fails, the complex tower base under H has transcendence degree 4, the same linear relations and the same exponential values as $F_N$, so it is isomorphic to $F_N$. (To check: the root data. In $\mathbb{C}$ the values $e^{q\pi i}$ and $N^q$ are the principal ones; the Move 1 breaker §1.2 reports that M1 takes the same ones.)
2. $\mathbb{C}$ is algebraically closed, $\exp$ is surjective, and the kernel is $2\pi i\mathbb{Z}$: axioms 1 and 2. The countable closure property holds in $\mathbb{C}$ (Zilber 2005; row 6 of `pitower/curriculum_memory/round7_ideas/L8/fable_kill_L8.md` §3 records it as read through Bays–Kirby §1.1): axiom 5.
3. If (b) fails, the base is strong in $\mathbb{C}$: axiom 3. If (c) fails: axiom 4.
4. Theorem 1.7 of Bays and Kirby: the model of these five axioms of cardinality continuum is unique. So (d).

**Open points, for the workers.**
- Whether the uniqueness theorem needs the strong form of closedness (generic solutions) or the plain form (solutions). If (b) fails, a solution that is linearly independent over a strong base is generic by a predimension count, so the two forms should agree for such solutions. A solution may still be linearly dependent over the base, and whether that case is harmless is the point to check (from recall, Kirby and Zilber 2014 needed an extra hypothesis for it, and Bays and Kirby 2018 treat it differently). Not checked.
- Whether axiom 5 is proved for $\mathbb{C}$ in the relative form the theorem needs.
- **Positive control.** With the standard base (kernel only) in place of the tower base, and no hypothesis H, the same argument must give the known statement: $\mathbb{C}_{\exp}$ is isomorphic to Zilber's field $\mathbb{B}$ if and only if Schanuel's conjecture and (strong) exponential-algebraic closedness hold in $\mathbb{C}$. If it does not, Proposition Q is wrong.

**What it means.** The fixed-point sentence of the Move 1 breaker is false in M1 and true in $\mathbb{M}_N$. If Proposition Q holds, no sentence of $L$, with any quantifiers, is a smaller step than the bridge, apart from a refutation of closedness in $\mathbb{C}$. Every proved case of closedness asserts that solutions exist and holds in $\mathbb{M}_N$.

## 4. Proposition N (statements about $N$)

(SN) says: H implies $N \in \mathcal{S}$. For every integer $N \ge 2$ the super-root $t_N$ and the structure $E_{(\pi/t_N)}$ satisfy $\tau_N$ or all of it but one conjunct. So a proof of (SN) with $\mathcal{S}$ a proper set of integers is a proof of the target for every $N \notin \mathcal{S}$, and it must use the kernel point, the normalisation and integrality exactly as a proof of the target must. The arithmetic of $N$ can help only if some method reads it. The data H supplies about $N$ are its powers $N^r$ at the points $ru$ (Move 1 second-fact, §0 and §1), and under H the top digits of $N$ are computable while every residue of $N$ is out of reach (`pitower/curriculum_memory/round7_ideas/L10/genB_resurrection_L10.md` §3.4). Claim: no proved theorem turns this into a set $\mathcal{S}$ that a computation can exclude.

## 5. What counts as a find in Move 2

- **G1.** Any sentence of $L$, proved in $\mathbb{C}$ with the source opened, that is false in $\mathbb{M}_N$ for every $N \ge 2$, after the anti-restatement clause below. This is the main find. By Proposition Q it gives "H implies (a), (b) or (c)"; say which of the three its proof gives. Proposition Q is an implication from H, so no fact about $\mathbb{C}$ refutes it; only its derivation can fail. Do not discard such a sentence as a "refutation".
- **G2.** A proved theorem of analysis that, under H, gives (a) or (b), where the tuple may contain points that analysis supplies (zeros of exponential polynomials over the tower field, fixed points of $\exp$ or of $z \mapsto \pi^z$). Its proof must fail under $E_{(\alpha)}$, under $E_b$ and at $t_N$.
- **G3.** A proved statement that, under H, some named system has no solution in $\mathbb{C}$ although it has one in $\mathbb{M}_N$.
- **Not a find:** an open statement; a sentence true in $\mathbb{C}$ whether or not H holds that never meets $\tau_N$ in a proof; a sentence that fails at the analytic decoys only because it states the normalisation (for example "$E(x) \ge 1 + x$ for every real $x$"); a statement false in M1 only; the anti-restatement clause of the Move 1 file, §5, applies in full.
- **Transplant test**, as in the Move 1 file: height 2, bases 2 and 3, the height-3 scale model.

Any find is `LLM-audited (unrefereed)` until a breaker of another model family has attacked it.
