# Round 9, Move 1: definitions and rules for every work order

Written by the decider (Claude Fable 5.2), 2026-12-07 (UTC). Every Move 1 order names this file. Read it first. Mathematics here is `LLM-audited (unrefereed)` unless a line names a Lean declaration.

## 1. Setting

- **Repository:** `/Users/ali/workspace/iampat/proofs`. All paths below are relative to it.
- **Python:** `pitower/.venv/bin/python` (it has `mpmath`, `gmpy2`, `sympy`, `numpy`; it has no `flint`, `fpylll` or `scipy`; install nothing). Run scripts with `-I`.
- **Target.** ${}^4\pi = \pi^{\pi^{\pi^\pi}}$ is not an integer. The owner will not change or park this problem.
- **Clock.** All new work in the round ends at `2026-12-08T00:33:50Z`.

## 2. Numbers

- $\ell = \log\pi \approx 1.1447298858$; $v = {}^2\pi = \pi^\pi \approx 36.4621596072$.
- $u = {}^3\pi = \pi^v$, with integer part $1340164183006357435$ and fractional part $0.29744912964\ldots$
- $\theta = u\ell \approx 1.534 \times 10^{18}$ and $w = {}^4\pi = e^\theta$, a number with about $6.66 \times 10^{17}$ decimal digits.
- **H** is the hypothesis $w = N$ for an integer $N$. Equivalently $u\ell = \log N$.
- **The tuple.** $x = (i\pi,\ \ell,\ \pi\ell,\ v\ell,\ u\ell)$, with exponentials $(-1,\ \pi,\ v,\ u,\ w)$.
- **Spans.** $V_3 = \mathrm{span}_\mathbb{Q}(i\pi, \ell, \pi\ell, v\ell)$ and $V_4 = V_3 + \mathbb{Q}\,u\ell$.
- **Predimension.** $\delta(V) = \mathrm{trdeg}_\mathbb{Q}\,\mathbb{Q}(V \cup \exp V) - \dim_\mathbb{Q} V$. Schanuel's conjecture says $\delta(V) \ge 0$ for every finite-dimensional $V$. "Defect at most $k$" means $\delta(V) \ge -k$ for every $V$.
- **Distance (unchanged since Round 2).** The Round 2 reduction R: Schanuel's inequality at the tuple $x$, with $1, \pi, v, u$ linearly independent over $\mathbb{Q}$. R implies the target (kernel-checked).
- **(P), the pure step:** $\delta(V_4) - \delta(V_3) \ge 0$ (Lean: `PureRelativePredimStep4`).
- **(C):** if $u$ is irrational then $\mathrm{trdeg}\,\mathbb{Q}(\pi, v, u, w) \ge 2$.

## 3. Decoys and controls

All Lean names are in `pitower/formal_lean/PiTower/Verified/Round8Tet4WeakeningChain.lean`. The definitions of the predicates are at lines 57 to 151.

- **M1($N$)**, for every integer $N \ge 2$: theorem `lock1_t42_kills_lattice_without_pureRelativeStep` (statement at lines 1826 to 1844).
  - A countable algebraically closed field $K$ with a surjective homomorphism $E$ from $(K, +)$ to $(K^\times, \cdot)$, and elements with $E(i_K\pi_K) = -1$, $E(\ell) = \pi_K$, $E(\pi_K\ell) = w_2$, $E(w_2\ell) = w_3$, $E(w_3\ell) = N$.
  - Exported: $\pi_K$ transcendental; $\dim V_3 = 4$ and $\dim V_4 = 5$; Schanuel's inequality for every tuple of length at most 4 (`ExpFieldSchanuelLe K E 4`); defect at most 1 (`SatisfiesSchanuelDefectSubspace K E 1`); (P) fails.
  - Derived, not kernel-checked as a statement: $\pi_K, \ell, w_2, w_3$ are algebraically independent over $\mathbb{Q}$. Reason: Schanuel's inequality at the 4-tuple that spans $V_3$, whose field is algebraic over $\mathbb{Q}(\pi_K, \ell, w_2, w_3)$. The proof builds M1 from `tower_barrier_core` (`pitower/formal_lean/PiTower/Verified/HeightUniformBarrierAndNivenExp.lean`, line 1872), whose generators are this independent family.
  - So M1($N$) is generic apart from the one relation ${}^4\pi_K = N$.
- **M2($N$)**: theorem `lock1_degenerate_kills_pureRelativeStep_alone` (statement at lines 1991 to 2004).
  - Exported: $\dim V_3 = \dim V_4 = 4$; (P) holds; $w_3$ is irrational; the meet of (P) and (C) fails. No defect bound is exported.
  - As built (lines 2017 and 2018): $\ell$ and $w_2$ are generic, $\pi_K = N/w_2 - w_2$ and $w_3 = N/w_2 = \pi_K + w_2$. So $\mathrm{trdeg}\,\mathbb{Q}(\pi_K, \ell, w_2, w_3) = 2$ and $\delta(V_3) = -2$.
  - **M2 is not a defect-1 field.** Its defect is at least 2. The round spec, Part I §2, says defect 1; an erratum is pending with the owner. A statement that is false only in M2 may simply follow from defect at most 1, which M1 satisfies. Treat "false in M2 only" as scouting.
- **$t_N$**: the real number above 1 with ${}^4t_N = N$. Examples: $t_2 \approx 1.4466014324$, $t_3 \approx 1.5636279033$, $t_{10} \approx 1.7343124870$, $t_{65536} = 2$. The super-root nearest $\pi$ agrees with $\pi$ to about $6.66 \times 10^{17}$ digits; no computation reaches it.
- **$E_{(\alpha)}(z) = e^{\alpha z}$ with $\alpha = \pi/t_N$**: an entire exponential with kernel $2it_N\mathbb{Z}$. Its "$\pi$" is $t_N$, and the fourth tower of $t_N$ is $N$. It differs from $\exp$ only in $E'(0) = \alpha \ne 1$.
- **Negative controls:** base 2 (${}^42 = 65536$) and base 3 (${}^43 = 3^{3^{27}}$, with $3^{27} = 7625597484987$). No argument may conclude non-integrality there.
- **Height-3 scale model.** ${}^3\pi$ is not an integer (digits above). Let $s$ be the real number just below $\pi$ with ${}^3s = 1340164183006357435$. Then $\pi - s \approx 2.19 \times 10^{-21}$ (reported by two earlier checks; recompute before use). An argument that claims to separate $\pi$ from the nearest fourth super-root by structure, not by digits, must also separate $\pi$ from $s$ at height 3, where the truth is known.

## 4. The sub-problem of Move 1

- **$\mathrm{AI}_4$:** $\pi, \log\pi, \pi^\pi, {}^3\pi$ are algebraically independent over $\mathbb{Q}$. It follows from Schanuel's inequality at the first four entries of the tuple. It is open.
- **(SR), the bridge:** in $(\mathbb{C}, \exp)$, if ${}^4\pi = N$ for an integer $N$, then $\pi, \log\pi, \pi^\pi, {}^3\pi$ are algebraically dependent over $\mathbb{Q}$.
  - Equivalent forms: "$\mathrm{AI}_4$ implies the target"; "the target, or not $\mathrm{AI}_4$".
  - False in M1($N$) for every $N \ge 2$ (hypothesis true, four values independent). True in M2($N$). True at bases 2 and 3 (there the four numbers are dependent).
- **(SR+), the general form:** if ${}^4\pi = N$, then some finite tuple of complex numbers containing the tower tuple satisfies an algebraic relation, between its entries and their exponentials, that the corresponding tuple of M1($N$) does not satisfy. In short: the hypothesis forces defect at least 2, or a configuration different from the free one.
- **(SN):** if ${}^4\pi = N$, then $N$ lies in a named set $\mathcal{S}$ of integers that a computation of feasible size can exclude.
- **Height-2 form (SR$_2$):** if $\pi^\pi$ is algebraic, then $\pi$ and $\log\pi$ are algebraically dependent. It has the same shape two levels down. It holds in M1, so it is scouting only, but a method for (SR) that does not use the height or the integrality of $N$ would prove it.
- **Proposition W** (`LLM-audited (unrefereed)`; it sharpens `pitower/curriculum_memory/round7_ideas/L8/fable_kill_L8.md` §2.1). Fix $N \ge 2$. Let $S$ be a Boolean combination of polynomial equations over $\mathbb{Q}$ in the five values $(\pi, \ell, v, u, w)$. If $S$ is true in $\mathbb{C}$ and false in M1($N$), then $S$ implies (SR) for that $N$.
  - Proof. The truth of $S$ depends only on the ideal of polynomials over $\mathbb{Q}$ that vanish at the tuple. In M1($N$) that ideal is generated by $X_5 - N$. If $w = N$ in $\mathbb{C}$ and the first four values were independent, the complex tuple would have the same ideal, and $S$ would be false in $\mathbb{C}$.
  - Consequence. Every such statement that is false in M1($N$) for every $N \ge 2$ implies (SR). A first lemma of this kind cannot be a smaller step than (SR).
  - Not covered: statements with quantifiers; statements with further named terms (they lead to (SR+)); analytic statements, which cannot be written in M1 and must be tested at $t_N$ and under $E_{(\alpha)}$.

## 5. What counts as a find

A find is one of:

- **F1.** A theorem proved in the literature, with the source opened, whose hypotheses H supplies in full (together with $e^{i\pi} = -1$ and proved facts), and whose conclusion has shape (SR), (SR+) or (SN).
- **F2.** A statement proved in $\mathbb{C}$ (by a cited theorem or by a complete argument in your report) about the tower configuration that is false in M1($N$) for every $N \ge 2$.
- **F3.** A statement of a shape other than (SR), (SR+) and (SN) that meets F2 and bears on the target: together with proved theorems it implies something about ${}^4\pi$.

**Anti-restatement clause.** None of the following is a find:

- an open statement, however natural. "${}^4\pi$ is transcendental", "${}^4\pi$ is irrational", and the target itself are false in M1 and in M2 and are not finds (Line 2, `pitower/curriculum_memory/round9/line2/candidates.md`, rows C10 to C12);
- a statement whose failure at the decoys is carried only by the value of ${}^4\pi$;
- a statement that is false in M2 only;
- an analytic statement that is true at $\pi$ whether or not H holds, and so never uses H;
- a statement checked at M1 but not at $t_N$ and $E_{(\alpha)}$, or the reverse. Give the truth value at each: "true", "false", or "cannot be stated there". "Cannot be stated" is not "false".

**Transplant test for any candidate.** Before reporting a find, state the same argument (i) at height 2, where it would prove (SR$_2$) or a statement about $\pi^\pi$ or $\log\pi$, and say whether that is a known theorem, an open problem, or false; (ii) at bases 2 and 3, where it must conclude nothing false; (iii) on the height-3 scale model. A candidate that would settle a standing open problem at height 2 needs its proof written out in full.

Any find is `LLM-audited (unrefereed)` until a breaker of another model family has attacked it.

## 6. Rules for workers

- Run no git command, not even a read-only one. Start no subagent or delegate.
- Write only inside your output folder `pitower/curriculum_memory/round9/move1/<order-id>/`. Create it. Your main file is `report.md` there.
- Write `report.md` within your first 30 minutes and update it as you go, so that a run that ends early still leaves a usable file.
- Plain language. No exclamation mark (write factorials in words). No superlatives.
- Mark every mathematical claim not checked by the Lean kernel or by a certified computation as `LLM-audited (unrefereed)`. A certified computation uses intervals or exact rationals and two independent methods.
- Put a find, a failed control, or a surprise at the top of `report.md`.
- End with the list of checks you ran, with their results, and the list of checks you did not run. Never describe a check that did not run or did not finish as passed.
- For each kill, draft one line for `pitower/curriculum_memory/obstruction_log.jsonl` in your report. Do not edit the log; the coordinator does.
