# Round 9, Move 1: strategy memo (seat `fable`)

- **Author:** Claude Fable 5.2, blind to the other two seats. Written 2026-12-07 (UTC).
- **Distance:** unchanged. It is the Round 2 reduction.
- **Verdict in one line:** I found no sub-problem on the crux whose first lemma passes A7 for every $N$ and can be proved by a known method. This memo takes the brief's fallback branch: tests, kills, literature checks and scouting, with no Lean.
- **One optional side order** (W4, bearing `none`) certifies a by-product that is false at the decoys for a thin set of $N$. It does not move the distance.
- **Evidence class:** every mathematical claim here is `LLM-audited (unrefereed)` unless a line names the computation or kernel check behind it.

**Notation.** $\ell = \log\pi$, $v = \pi^\pi$, $u = {}^3\pi$, $w = {}^4\pi$, $\theta = u\ell = \log w \approx 1.534 \times 10^{18}$. H is the hypothesis $w = N$ for an integer $N$. M1($N$) and M2($N$) are the two Round 8 models with ${}^4\pi_K = N$. $t_N$ is the real fourth super-root of $N$. $E_{(\alpha)}(z) = e^{\alpha z}$ with $\alpha = \pi/t_N$.

## Part A. Diagnosis

**What the dead attempts share.** They fall into four groups, and each group dies at one place.

1. **Algebra of the tuple** (obstruction log 3, 4, 12, 15, 17, 38 to 41, 59; lenses L7, L8, L10; rows R8.1 and R8.2).
   - M1($N$) is generic apart from the single relation $w = N$.
   - So a statement about $(\pi, \ell, v, u, w)$ that is false in M1($N$) must say: "if $w = N$, then $\pi, \ell, v, u$ satisfy a second algebraic relation". Call this shape (SR).
   - No attempt had a lemma of shape (SR). Each proved lower bounds on transcendence degree, and the models satisfy every such bound up to defect 1.
   - `round7_ideas/L8/fable_kill_L8.md` §5 item 1 and `round7_ideas/L10/genB_resurrection_L10.md` §3.1 record the same fact in other words.
2. **Analysis of a family in the base** (log 35, 44 to 46, 48, 49, 51, 53; lens L4; the Round 8 Mellin, Borel, Koenigs and Nevanlinna entries).
   - The objects depend continuously on the base, or on the scale $E'(0)$.
   - Their output is a real number, never an integer and never a relation. Nothing in them changes between $\pi$ and the nearest super-root.
3. **Auxiliary functions** (stop-list items 7 to 10; log 1, 2, 10, 13, 34, 42, 47, 60 to 62; lenses L3, L11). This is the only group that mixes arithmetic and analysis.
   - Under H the hypothesis supplies one algebraic value, $N$, at one point. Every other value lies in $\mathbb{Q}(\pi, \ell, v, u)$, a field with no known lower bound for its non-zero elements, so there is no Liouville step.
   - A theorem uniform in the base is capped by base 2, where the tuple has transcendence degree 1 (Wave 12, item 3).
   - The Schwarz gain is $o(T\log T)$ against a cost of $T\log T$ (item 7).
4. **Digits and companions** (log 6 to 9, 14, 32, 33, 36, 37, 63; lenses L1, L2, L5, L6).
   - A digit method must resolve $\pi$ past the nearest super-root, which is stop-list item 14.
   - A companion needs a second exact description of ${}^4\pi$, and none is known.
   - Counting finds only finitely many candidate points, so it excludes none.

Not placed one by one: entries 5 and 11 (rules for candidates), 16, 18 to 31 (the stop-list items themselves), and the mixed Round 8 probes 50, 52 and 54 to 58, whose log entries give no reason beyond "decoy survival".

**The assumption a working proof must drop.** Every attempt treated H as one inert datum: one relation, one value at one point, with $N$ a symbol about which nothing more is asked.
- One relation is exactly what each decoy can absorb. M1($N$) and M2($N$) absorb it in the algebra, $t_N$ in the base, $E_{(\alpha)}$ in the scale.
- A proof has to make H yield a second fact that the decoy cannot also absorb: a second relation on the tuple (shape (SR)), or an arithmetic property of $N$ (shape (SN): "H implies $N \in \mathcal{S}$" for a set $\mathcal{S}$ that digits can exclude).
- L10 looked for consequences of H and found fields, identities and jets. It found no second relation, and its Section 3.4 found that the algebra constrains $N$ in no way. That is the gap.

**Answer to the brief's question on the decoy table.**
- The entries that broke a Lock 1 model (`w1_a1_subspace_schanuel`, `w2_a1_ipi_necessity_and_weakening`, `w3_a1_pure_relative_and_classical`, `w4_a2_weakening_lattice_tet4`) are statements about the transcendence degree of the tuple. They carry no size and no scale.
- The entries that broke $E_{(\alpha)}$ or a far super-root (`w1_a2`, `w1_a3_exp_deriv_pinning`, `w2_a2_n6_mellin_pin`, `w2_a3_borel_coupling_probe`, `w3_a2`, `w3_a6`, `w6_a1`) are identities for functions. They mention no integer, so they are continuous in the base and hold at $t_{N_0}$ to any precision one can check.
- The one object shared by all four decoy families is the integer $N$. A statement "$w \notin \mathcal{S}$", for a set $\mathcal{S}$ of integers, is false at M1($N$), M2($N$), $t_N$ and $E_{(\pi/t_N)}$ together, for every $N \in \mathcal{S}$. The target is the case $\mathcal{S} = \mathbb{Z}$.
- No entry in the table states an arithmetic property of $N$. The one entry about consequences of H, `w3_a3_tet4_int_consequences`, derives identities in which $N$ stays a free integer (read from its title and theorem names in `eval_log.jsonl`, not from the file). Round 7 has one statement about $N$ (L10, Generation B, §3.4), filed with bearing `none`.

## Part B. The next move

**B0. Verdict.** No sub-problem passes A7 with a provable first lemma that covers every $N$.
- **Algebraic side.** A7 forces shape (SR). Known methods give lower bounds on transcendence degree. (SR) needs an upper bound, and an upper bound comes only from an identity. Field operations and $\exp$ give none, as M1 shows. So the identity must come from analysis, and I know no analytic theorem that turns one integrality fact into a relation.
- **Analytic side.** A first lemma must be exact at $t_{N_0}$. The exact property that every $t_N$ has and $\pi$ should lack is definability in the real exponential field. That route is recorded dead in `round7_ideas/L8/fable_kill_L8.md` §4.1: non-definability of $\pi$ implies that $e$ and $\pi$ are algebraically independent.
- **Heights 2 and 3.** Results there hold in M1, so they are scouting only.

**B1. The sub-problem with a direct falsification route: the second-fact lemma.**
- **Statement (SR).** If ${}^4\pi = N$ for an integer $N$, then $\pi, \log\pi, \pi^\pi, {}^3\pi$ are algebraically dependent over $\mathbb{Q}$.
- **Bearing.** It attacks (P). It is false in M1($N$) for every $N \ge 2$: the Lean statement `lock1_t42_kills_lattice_without_pureRelativeStep` gives Schanuel's inequality up to four points and $\dim V_3 = 4$, so the four elements are independent there, and $w = N$. In M2($N$) it holds, as a (P)-side lemma should.
- **Where it sits.** (P) implies (SR): under H the field does not grow, so (P) forces $V_4 = V_3$, and then ${}^3\pi = a + b\pi + c\pi^\pi$ with rational $a, b, c$ is a relation. The target implies (SR) vacuously. So (SR) is weaker than (P) and no easier than the target.
- **Payoff if proved.** With (SR), the target follows from $R''$: "$\pi, \log\pi, \pi^\pi, {}^3\pi, {}^4\pi$ have transcendence degree at least 4". The Round 2 reduction implies $R''$, and the converse is not known. The open part would shrink from defect 0 to defect 1 at the same tuple.
- **Overlap with Line 2.** (SR) with $R''$ is the same two-model meet as (P) with (C): (SR) holds in M2 and $R''$ holds in M1. As a conjunction of hypotheses it is a decoy under §2 item 1 of the round spec. It counts only if (SR) is proved, and then the owner rules on whether M1 is retired as a decoy.
- **The exact test it fails.** As a statement it passes A5 and A7. What it lacks is a proof step that meets A2: no known argument uses an exact property of $\pi$ to produce a relation among $\ell, v, u$. At every $t_N$ the same hypothesis holds and nothing suggests a second relation, so a proof must use $e^{i\pi} = -1$, and no known theorem links the kernel to those values. There is no first lemma for (SR).
- **A8.** Nearest entries: L10 (hypothesis mining) and the Round 8 engines (stop-list 4, second bullet). The ingredient they lack is any source of an upper bound on transcendence degree.
- **What would repair it.** A theorem, from any field, of the form "one arithmetic coincidence plus an analytic normalisation forces a second one". Orders W1 and W2 look for one. Order W3 tries to show that (SR) is not the only shape.
- **Odds, stated once.** That this move yields a mechanism for (SR) or (SN): below 1 in 100.

**B2. Optional side row, at the chooser's discretion, bearing `none`: the smooth stratum.**
- **Statement $S_B$.** ${}^4\pi$ is not an integer all of whose prime factors are at most $B$. Equivalently, there are no integers $e_p \ge 0$ with $\sum_{p \le B} e_p\log p = \theta$. The case ordered is $B = 100$ (25 primes).
- **Prior record (A8).** `round7_ideas/L10/genB_resurrection_L10.md` §3.4 has this for the primes up to 29, by PSLQ, as evidence only, with bearing `none`. What is new here is a certificate and the reading against the decoy table. It is the same by-product, certified.
- **Bearing.** It is the target on the stratum $\mathcal{S}_B$ of $B$-smooth integers. It is false in M1($N$), in M2($N$), at $t_N$ and under $E_{(\pi/t_N)}$ for every $N \in \mathcal{S}_B$, and true at each of them for $N \notin \mathcal{S}_B$.
- **Which $N$, and how thin.** Among integers of the size of ${}^4\pi$, the share that is $100$-smooth is about $10^{-6.6 \times 10^{17}}$. The lemma excludes a negligible share of the candidates.
- **Nearest decoy broken.** A probe (see Checks) found a $100$-smooth integer $N$, with all 25 exponents between $10^{16}$ and $9 \times 10^{16}$, such that $|\log N - \theta| \approx 10^{-385.5}$ and so $|t_N - \pi| \approx 10^{-405.7}$. So the lemma separates $\pi$ from a decoy that agrees with it to about 405 digits. A count by hand suggests the nearest one is a little closer, near $10^{-420}$. The nearest super-root overall agrees to $6.6 \times 10^{17}$ digits and is untouched.
- **Mechanism.** $\theta$ is a real number of ordinary size and can be enclosed to thousands of digits. The exponents are integers in a box of side $\theta/\log 2 \approx 2.2 \times 10^{18}$. So $S_B$ is a closest-vector problem in dimension 25, settled by lattice reduction at about 600 digits. No lower bound for linear forms in logarithms is used.
- **Tests.**
  - A1: a certified enclosure and a lattice distance bound.
  - A2: it uses about 600 digits of $\pi$. It is a digit method on a stratum, not a structural property.
  - A3, A4: no growth order and no algebraic group enters.
  - A5: at base 2 the search must return $65536 = 2^{16}$, at base 3 it must return $3^{3^{27}}$, and at $t_N$ with $N$ smooth it returns $N$.
  - A6: at ${}^3\pi$ and ${}^4e$ it agrees with the known digits, since neither is an integer.
  - A7: as under Bearing.
  - A8: stop-list 2 (L10, consequence mining: its Generation B file §3.4 is this statement, uncertified); 14 (its reason stands: an enclosure coarser than $p^*$ contains super-roots, but only of non-smooth $N$); 13 (no Baker bound is used; the unknowns are bounded integer exponents); 7 (a bounded-precision exclusion is the genre of a Farey floor, which is why this order is capped at one hour).
- **First lemma.** $S_{100}$, by certified computation with an independent certificate checker. It is false at the decoy $t_{65536} = 2$ and at every $t_N$ with $N$ $100$-smooth.
- **Probe already run** (one method, not certified; see Checks): the lattice bound excludes base $\pi$ for $B = 29$ and $B = 100$, and does not exclude bases 2 and 3.
- **Payoff.** A certified statement on the target that is false at an algebraic and an analytic decoy together, and a working control for the breaker. Nothing more: the bearing tag stays `none`, as Round 7 filed it, and the distance is unchanged. Enlarging $B$ is volume and is not to be continued.
- **Odds, stated once.** That $S_{100}$ is certified inside the time box: about 85 in 100.

## Part C. Work orders

Three orders, W1 to W3, to run in parallel, and one optional order, W4, for the chooser to issue or drop. Each order is issued together with block D0, which the workers need because they do not see this memo. Suggested output folder for order W$k$: `pitower/curriculum_memory/round9/move1/W<k>/`.

### D0. Definitions and rules (include verbatim in every order)

- **Repository:** `/Users/ali/workspace/iampat/proofs`. **Python:** `/Users/ali/workspace/iampat/proofs/pitower/.venv/bin/python` (it has `mpmath` 1.3.0, `gmpy2` 2.3.2, `sympy` 1.14.0, `numpy`; it has no `flint`, `fpylll` or `scipy`; install nothing).
- **Target.** ${}^4\pi = \pi^{\pi^{\pi^\pi}}$ is not an integer.
- **Numbers.** $\ell = \log\pi$; $v = \pi^\pi \approx 36.4622$; $u = {}^3\pi = \pi^v$, with integer part $1340164183006357435$ and fractional part $0.29744912964\ldots$; $\theta = u\ell \approx 1.534 \times 10^{18}$; ${}^4\pi = e^\theta$. With $g(x) = {}^3x\log x$, $\log_2 g'(\pi) \approx 67.0761$.
- **H** is the hypothesis ${}^4\pi = N$ for an integer $N$.
- **Decoys.**
  - M1($N$) and M2($N$): for every integer $N \ge 2$, countable algebraically closed exponential fields with ${}^4\pi_K = N$. Their exact statements are the theorems `lock1_t42_kills_lattice_without_pureRelativeStep` (M1) and `lock1_degenerate_kills_pureRelativeStep_alone` (M2) in `pitower/formal_lean/PiTower/Verified/Round8Tet4WeakeningChain.lean`. In M1 the elements $\pi_K, \log\pi_K, {}^2\pi_K, {}^3\pi_K$ are algebraically independent. In M2, ${}^3\pi_K = \pi_K + {}^2\pi_K$.
  - $t_N$: the real number above 1 with ${}^4t_N = N$. Examples: $t_2 \approx 1.4466014324$, $t_3 \approx 1.5636279033$, $t_{10} \approx 1.7343124870$, $t_{65536} = 2$.
  - $E_{(\alpha)}(z) = e^{\alpha z}$ with $\alpha = \pi/t_N$: an entire exponential whose kernel generator is $2it_N$.
  - Negative controls: base 2 (${}^42 = 65536$) and base 3 (${}^43 = 3^{3^{27}}$, with $3^{27} = 7625597484987$).
- **Shape (SR):** "if ${}^4\pi = N$ for an integer $N$, then $\pi, \log\pi, \pi^\pi, {}^3\pi$ are algebraically dependent over $\mathbb{Q}$". **Shape (SN):** "if ${}^4\pi = N$, then $N$ lies in a named set $\mathcal{S}$ of integers".
- **Rules.** Run no git command. Start no subagent. Write only in your output folder. Write the main file within 30 minutes and update it. Plain language, no exclamation mark (write factorials in words), no superlatives. Mark every mathematical claim not checked by a certified computation as `LLM-audited (unrefereed)`. End with the list of checks you ran and their results, and of checks you did not run.

### W1. Literature: the frontier around the crux, 2024 to 2026

- **Goal.** Find out, with dated primary sources, whether any result published from 2024-01 to 2026-12 changes what can be proved about the relation ${}^3\pi\cdot\log\pi = \log N$.
- **Inputs.** Block D0. Read first, so as not to repeat them: `pitower/purposes_round9.md` §8; `pitower/curriculum_memory/round7_ideas/phase0_sources_and_log.md` Part A; `pitower/curriculum_memory/round8_swarm/track1c_2a_prior_art_report_2026-12-02.md` (a Lean prior-art sweep, not a sweep on the target); `pitower/curriculum_memory/round7_ideas/L8/fable_kill_L8.md` §3 (a table of 32 known theorems with their verdicts in the models).
- **Questions, one table row or more for each.**
  1. An unconditional instance of Schanuel's inequality with defect 0 on a tuple that contains a transcendental exponent, other than Nesterenko 1996 for $(\pi, i\pi)$.
  2. An unconditional arithmetic result on any of: $\log\pi$; $\pi^\pi$; $\pi^e$; $e^e$; $e^{\pi^2}$; $2^{2^{\sqrt2}}$; $e$ and $\pi$ jointly; any tower of height 2 or more whose exponent is transcendental.
  3. A "second-fact" theorem: one that derives a second algebraic relation, or an arithmetic property of the value, from one integrality or algebraicity hypothesis on an exponential expression. Include unlikely intersections of Zilber–Pink type with a transcendental base point, arithmetic holonomy bounds (Calegari, Dimitrov, Tang and later work), and integer values of iterated exponentials.
  4. A result on definability or exponential transcendence of a named constant in the real exponential field or another o-minimal structure; any explicit real number proved exponentially transcendental.
  5. An algebraic independence criterion or measure that gives more than half of Schanuel's bound for values of the exponential function alone.
  6. The September 2026 preprint on the irrationality exponent of $\pi$ named in `pitower/curriculum_memory/ROUND8_DISCOVERY_REPORT.md` (section "24-Month Literature and Lean Prior-Art Sweep"): its status, and whether its method says anything about $\log\pi$ or about $\pi^s$ at an irrational $s$.
  7. Preprints of the period that claim Schanuel's conjecture or the algebraic independence of $e$ and $\pi$: list them with their refereed status and rely on none.
- **Deliverable.** A dated literature check, `W1_literature.md`. One table: question; source (authors, title, venue or arXiv number, date); the statement, with its location in the source; "opened" or "secondary"; three verdicts: true in M1($N$)? false at $t_N$? does it have shape (SR) or (SN), or supply a hypothesis for one? Then the list of searches run, with dates.
- **Pass.** A row that is false in M1($N$), or a second-fact theorem whose hypothesis H can supply. Put it at the top as a trigger candidate, with the source opened.
- **Kill.** No such row after the listed searches. Then write one line: "frontier unchanged as of" the date, and what was not reached.
- **Time box.** 2.5 hours.

### W2. Second-fact audit: a candidate or a written kill

- **Goal.** Decide whether any known theorem can turn H into a second fact of shape (SR) or (SN).
- **Inputs.** Block D0. Prior work to cite and not to repeat: `pitower/curriculum_memory/round7_ideas/L10/genB_resurrection_L10.md` §3.1 (Proposition 3.1) and §3.4; `pitower/curriculum_memory/round7_ideas/L8/fable_kill_L8.md` §3 and §5; `pitower/curriculum_memory/round7_ideas/L3/` and `L2/` (the kill files there); `pitower/curriculum_memory/round8_swarm/councils/wave12_r1_fable.md` §1, the row on `w12_b3` (failure of the one-polynomial form of Gelfond's criterion in two variables).
- **What H supplies, exactly.** The function $z \mapsto \pi^z$ takes the integer value $N$ at $z = u$, the values $N^m$ at $z = mu$, the algebraic values $N^r$ at $z = ru$ for rational $r$, and values in the multiplicative group generated by $\pi, v, u, N$ at the points of $\mathbb{Z} + \mathbb{Z}\pi + \mathbb{Z}v + \mathbb{Z}u$. Nothing else.
- **Method.** For each family below, one row: the exact hypothesis of the theorem; which part of it H supplies and which part is missing; whether its conclusion is a relation among $\pi, \ell, v, u$ (an upper bound on transcendence degree) or a property of $N$; the verdict at M1($N$), at $t_{10}$, at base 2 and at base 3.
  1. Gelfond–Schneider and Schneider–Lang through the group law.
  2. The six exponentials theorem and the proved cases of five and four exponentials.
  3. Integer-valued entire functions (Pólya, Gelfond, Buck).
  4. Rationality criteria for power series with integer coefficients (Fatou, Pólya–Carlson, Borel–Dwork).
  5. Theorems of Pisot type on the distance of $\lambda\alpha^n$ to the integers.
  6. Skolem–Mahler–Lech and the Hadamard quotient theorem.
  7. Proved cases of unlikely intersections in powers of the multiplicative group (Bombieri–Masser–Zannier, Habegger, Pila–Zannier counting).
  8. Ax–Schanuel and its uniform corollaries.
  9. Gelfond's criterion in one variable (very small values force algebraicity) and its failure in two variables.
  10. Arithmetic holonomy bounds (Calegari, Dimitrov, Tang).
  11. Nesterenko's theorem on $P, Q, R$.
  12. Bays–Kirby–Wilkie on exponentially transcendental powers.
- **Deliverable.** `W2_second_fact_audit.md`: the table, then either a candidate (the theorem, how H feeds it, a first lemma, and that lemma's truth value at M1($N$) and at $t_{10}$) or a written kill with the one reason common to all rows.
- **Pass.** A row in which H supplies the whole hypothesis and the conclusion has shape (SR) or (SN).
- **Kill.** No such row. State whether every known theorem that outputs a relation needs at least two coincidences as input, and name any exception.
- **Time box.** 2.5 hours.

### W3. Breaker: attack the diagnosis and both statements of Part B

- **Goal.** Break the claim that (SR) is the only shape, break (SR) and $S_B$ at the decoys, and run the negative controls at bases 2 and 3.
- **Inputs.** Block D0; `pitower/formal_lean/PiTower/Verified/Round8Tet4WeakeningChain.lean` (the two model theorems); `pitower/formal_lean/PiTower/Verified/HeightUniformBarrierAndNivenExp.lean` (the theorem `tower_barrier_core`, near line 1872, from which M1 is built); `pitower/purposes_round7.md` §13 (breaking order and verdict words); `pitower/curriculum_memory/round7_ideas/L10/genB_resurrection_L10.md` §3.4.
- **Task 1, the dichotomy.** Claim D: "Let $S$ be a Boolean combination of polynomial equations over $\mathbb{Q}$ in $(\pi, \ell, v, u, w)$. If $S$ is true in $\mathbb{C}$ and false in M1($N$), then $S$ implies a statement of shape (SR) for that $N$." Try to refute it: look for an $S$ that a known theorem proves in $\mathbb{C}$, that is false in M1($N$) for every $N \ge 2$, and that has another shape. Then allow quantifiers: decide whether "there is $z$ with $E(z) = z$" is false in the model as built in Lean, and give the line that decides it, or answer "unknown".
- **Task 2, (SR) at the controls and decoys.** At 600 digits, by two methods (`mpmath.iv` and `gmpy2`):
  - bases 2 and 3: confirm that H holds and exhibit explicit relations among the four numbers;
  - $t_2$, $t_3$, $t_{10}$: compute $(t, \log t, t^t, {}^3t)$ and search by lattice reduction for an integer polynomial relation of total degree at most 3 (35 monomials) with coefficients up to $10^{10}$. That needs about 350 digits, so 600 leaves a margin; do not raise the coefficient bound without raising the precision in step. Expected: none, which is evidence that the analogue of (SR) fails at super-roots, so that a proof must use $e^{i\pi} = -1$.
  - A relation counts only if it survives recomputation at 1200 digits. If one survives, stop and report it at the top.
- **Task 3, $S_B$ on a small case.** Write your own test for the primes 2, 3, 5, 7: is $\theta$ equal to $e_2\log 2 + e_3\log 3 + e_5\log 5 + e_7\log 7$ with integers $0 \le e_p \le \theta/\log p$? Do not read any other seat's script. Required behaviour: base 2 ($\theta = 16\log 2$) returns $e_2 = 16$; base 3 ($\theta = 3^{27}\log 3$) returns $e_3 = 7625597484987$; a planted vector with entries near $10^{17}$ is recovered; base $\pi$ is excluded.
- **Task 4, the claims of B2.** Check, to the order of magnitude: the share of integers near ${}^4\pi$ that are $100$-smooth; the distance from $\pi$ to the nearest $100$-smooth super-root (a probe found one at about $10^{-406}$; a count by hand suggests the nearest is near $10^{-420}$). Say whether $S_B$ is the by-product of the L10 file §3.4 and whether its bearing should stay `none`.
- **Deliverable.** `W3_breaker.md` with one verdict for each of Claim D, (SR) and $S_B$ (`KILLED`, `WOUNDED` or `ALIVE`), and the scripts.
- **Pass (for the move).** Claim D stands, the controls behave, and no relation appears at a super-root.
- **Kill.** A control fails. Or Claim D is refuted by an $S$ of another shape: that $S$ is then a candidate first lemma and goes to the top of the report.
- **Time box.** 3 hours.

### W4. Optional side order, bearing `none`: certify $S_{100}$

- **Status.** The chooser may drop this order. It certifies a by-product that Round 7 filed with bearing `none` (`round7_ideas/L10/genB_resurrection_L10.md` §3.4). It does not move the distance.
- **Goal.** A certified computation that ${}^4\pi$ is not a $100$-smooth integer.
- **Inputs.** Block D0. An uncertified probe exists at `pitower/curriculum_memory/round9/fable/scratch/smooth_stratum_probe.py`; the main script may start from it, and the checker must be written from the statement below without reading it.
- **Set-up.** Let $p_1 < \dots < p_k$ be the primes up to $B = 100$, so $k = 25$. Take $D = 600$ and $C = 10^D$.
  - Enclose $\theta$ and each $\log p_i$ in intervals of width at most $10^{-(D+20)}$, by two methods: `mpmath.iv`, and `gmpy2` with directed rounding. The two enclosures of each number must overlap.
  - Choose integers $a_i$, $t$ with $|a_i - C\log p_i| \le 1$ and $|t - C\theta| \le 1$, and $X_i = \lfloor\theta^+/\log p_i\rfloor + 1$, where $\theta^+$ is the upper end.
  - Let $\Gamma \subset \mathbb{Z}^k$ be spanned by the rows $r_i = \mathbf{e}_i + a_i\mathbf{e}_k$ for $i < k$ and $r_k = a_k\mathbf{e}_k$. Let $y = t\,\mathbf{e}_k$. For an integer vector $e$, the point $\sum e_i r_i - y$ is $(e_1, \dots, e_{k-1}, \Lambda_C)$ with $\Lambda_C = \sum e_i a_i - t$.
- **Certificate.** A reduced basis $R$ of $\Gamma$ and an integer matrix $U$ with $R = UM$, where $M$ has rows $r_i$.
- **Checker, in exact rational arithmetic, as a separate script.**
  1. $\det U = \pm 1$ and $UM = R$.
  2. Gram–Schmidt on the rows of $R$; let $b^*_k$ be the last vector, $s_k = \langle y, b^*_k\rangle/\langle b^*_k, b^*_k\rangle$ and $\varphi$ the distance from $s_k$ to the nearest integer. Require $\varphi > 0$.
  3. $d^2 = \varphi^2\langle b^*_k, b^*_k\rangle$. Every point of $\Gamma$ is at distance at least $d$ from $y$, because its coordinate along $b^*_k$ differs from $s_k$ by at least $\varphi$.
  4. $S = \sum_{i<k} X_i^2$ and $T = 1 + \sum_i X_i$. Require $d^2 > S + T^2$.
  5. Conclusion: for every integer vector with $|e_i| \le X_i$, $|\sum e_i\log p_i - \theta| \ge \varepsilon$, where $\varepsilon = (\sqrt{d^2 - S} - T)/C$ rounded down. Require $\varepsilon$ to exceed the width of the enclosure of $\theta$.
  - If $\varphi$ is too small, change $D$ by a few units and rerun.
- **Controls, which must not be excluded.** $\theta = 16\log 2$; $\theta = 3^{27}\log 3$; a planted $\theta = \sum e^*_i\log p_i$ with $e^*$ drawn from a fixed seed in $[0, 10^{17}]$. In each case recover the exponent vector by rounding in the reduced basis and confirm it exactly.
- **Report.** $B$, $k$, $D$, $\varphi$, $\varepsilon$, the enclosure widths, run times; the smooth candidate nearest $\theta$ that rounding finds, with its $|\Lambda|$ and the implied distance $|\Lambda|/g'(\pi)$ in the base. State that this is the target on a stratum of negligible share and that the distance is unchanged.
- **Pass.** The checker accepts for base $\pi$, and all three controls return their vectors.
- **Kill.** A control is excluded, or the checker rejects for every $D$ up to 1200.
- **Time box.** 1 hour (the probe runs in about one minute). Do not raise $B$.

## Part D. Stop rule for this move

**The move is dead if all of these hold.**
- W1 returns no row that is false in M1($N$) and no second-fact theorem that H can feed.
- W2 returns a written kill.
- W3 leaves Claim D standing.

Then (SR) and (SN) go to the obstruction log as one entry, with the reason: no source of an upper bound on transcendence degree or of a constraint on $N$; frontier unchanged on the date of W1. $S_{100}$ is recorded as a side row, certified or not, and is not extended.

**Results that change the move.**
- W3 refutes Claim D with a statement of another shape: that statement becomes the card, and Fable writes it.
- W3 finds a relation at a super-root: stop and report; the defect at the decoys would then be 2, which nobody has assumed.
- W1 or W2 finds a theorem that H can feed: one card, one breaker of the other family, and the first lemma tested on the height-3 scale model (the super-root just below $\pi$ at height 3 differs from $\pi$ by $2.19 \times 10^{-21}$; check B4 of the L10 Generation B file).

**The next move if this one dies.** One constrained generation, at most 6 hours.
- Three blind seats. A card is read only if its first lemma has shape (SR) or (SN) and names the analytic theorem that produces the second fact. Every other shape is rejected unread, since A7 with Claim D leaves no other.
- The breaker tests each first lemma at bases 2 and 3, at $t_{10}$, and on the height-3 scale model, where the nearest decoy is 21 digits away and can be resolved.
- If no card survives, generation stops. The remaining hours go to the report: the graveyard with Claim D and the two audits, the side row, and the owner brief. The brief should say that the crux needs a theorem of a kind the literature does not have, and name the two outside events that would change this: a defect-0 theorem with transcendental exponents, or a computation of about $2.2 \times 10^{18}$ bits.

## Notes for the chooser

- **A7 can be passed by a statement with no bearing.** "There is $z$ with $e^z = z$" is true in $\mathbb{C}$ by analysis and may fail in a free model. A7 should be read only for statements about the tower tuple or about $N$. Order W3, Task 1, checks this.
- **Line 2's four conditions are met by a restatement.** $R'$ = "${}^4\pi$ is irrational" is implied by the Round 2 reduction, implies the target, drops (P), and is false in M1 and in M2. It is the target made stronger, which `CLAUDE.md` §1.4 bans. Line 2 needs a fifth condition, for the owner to word. One option: $R'$ is an instance of a named statement (Schanuel's inequality with a stated defect, a named rank or independence conjecture), not a property of ${}^4\pi$ alone.
- **Worker time.** W1 to W3 take at most 3 hours in parallel. W4, if issued, takes 1 hour.

## Checks run

- **Read.** The brief; `purposes_round9.md` Part I; `ROUND8_PARK_MEMO.md`; `ROUND8_DISCOVERY_REPORT.md` (Ideas Tried, both cases for stopping); `ROUND7_CRUX_BRIEF.md`; `purposes_round7.md` §1 to §8; `obstruction_log.jsonl` (all 63 entries, as summaries); the definitions and the statements of the two model theorems in `Round8Tet4WeakeningChain.lean` (no proof bodies); `wave12_r1_fable.md`; the decoy-break table; `briefs/line2_weaken_pure_step.md`; `L8/fable_kill_L8.md` §3 to §6; `L10/genB_resurrection_L10.md` §0, §1 and §3.
- **Graveyard search** (grep over `curriculum_memory` and the round specs, with `round9/` excluded). Terms: "exponentially transcendental", "Bianconi", "definable in", "not definable", "o-minimal", "Khovanskii system", "exponential derivation", "smooth", "S-unit", "prime factor", "perfect power", "LLL", "de Weger", "closest vector". Results: real definability of $\pi$ is dead (L8 §4.1, L7); the sparse-family exclusion exists as an uncertified by-product (L10 Generation B §3.4); no certified lattice exclusion exists.
- **Probe** (`fable/scratch/smooth_stratum_probe.py`; one method: `mpmath` rounding, `sympy` lattice reduction, exact Gram–Schmidt; no intervals and no independent checker, so not a certified computation).
  - $B = 29$, $k = 10$, $D = 270$: base $\pi$ excluded, with a lower bound of about $10^{-244}$ for $|\theta - \sum e_p\log p|$ over the box; bases 2 and 3 not excluded. One second.
  - $B = 100$, $k = 25$, $D = 600$: base $\pi$ excluded, lower bound about $10^{-576}$; bases 2 and 3 not excluded. About 20 seconds for each reduction.
- **Second probe** (`fable/scratch/nearest_smooth_probe.py`; one method, not certified). It embeds the target in the lattice and reads a close vector from the reduced basis. Result at scale $10^{400}$: a $100$-smooth $N$ with non-negative exponents, $\log_{10}|\log N - \theta| = -385.5$, hence $\log_{10}|t_N - \pi| \approx -405.7$. It also returned $\log_2 g'(\pi) = 67.0761$, which matches the Round 7 control value.
- **Repository lookups.** The `eval_log.jsonl` record of `w3_a3_tet4_int_consequences` (title and theorem names only). The location of `tower_barrier_core` (`HeightUniformBarrierAndNivenExp.lean`, line 1872). The existence of every file named in the orders.
- **Not run.** Any Lean check. Any literature search: every attribution in this memo is from recall or from the repository's own files. The figure $10^{-420}$ and the share $10^{-6.6 \times 10^{17}}$ were estimated by hand. Claim D, and the statement that (P) implies (SR), were checked only by the arguments written here.
- **Rules.** No git command was run. No subagent was started. Nothing under `round9/` was read except `briefs/` and this seat's folder.
