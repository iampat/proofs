# Round 9, Move 1: strategy memo (seat `opus`, Claude Opus 5.5)

- **Status:** draft 5, 2026-12-07 about 01:58Z. Complete in all four parts.
- **Distance:** unchanged (the Round 2 reduction).
- **Evidence class:** every mathematical claim below is `LLM-audited (unrefereed)` unless the line names a kernel-checked declaration or calls the fact standard. No Lean was written, no gate was run, no git command was run.

## Part A. Diagnosis

**A.1 Three classes of dead attempt.**

1. **Exponential-field algebra on the exact tuple.**
   - Entries: the Round 2 reduction; the Round 8 chain (W1-A1, W2-A1, W3-A1, W4-A2, R8.1); Locks 1, 1B, 1C, 2 and 4 (log 17 to 22); Roy 2001 (log 15).
   - These keep $e^{i\pi} = -1$ as a field relation. They have no analytic engine, so they prove only what defect at most 1 and the known theorems give. M1 satisfies all of that.
2. **Analysis of the tower functions in the base $b$ or in $s = \log b$.**
   - Entries: auxiliary functions at one point (log 1, 2, 10, 13, 24, 25); trees and the arithmetic point (36, 42); iteration (35); digits and expansions (6 to 9, 16, 31, 32, 37); the Round 8 probes (44 to 58).
   - These use $E'(0) = 1$, so they break $E_{(\alpha)}$. But they are continuous in $b$, so they also hold at $t_{N_0}$.
   - Where they carry the exact configuration (F6, the $h_r$ of L11), infinite order caps the gain at $o(T\log T)$ against a cost of $T\log T$.
3. **Classical engines: $\exp$ or $e^{xy}$ at lattice points, then Siegel, Schwarz and an independence criterion.**
   - Entries: the R8.3 engines (W4-A1, W5-A2, W6-A2, W7-A2, W9 to W12); log 21, 26, 27, 34, 59, 60.
   - These have the right shape: an analytic proof normalised by $E'(0) = 1$, with an exponential-algebraic conclusion (transcendence degree at least 3 for families containing ${}^4\pi = N$).
   - They fail on the count. The coupled lattice has no $2 \times 2$ product grid (log 27), so the exponents stay below 2 where trdeg 5 is needed, and M1 satisfies every bound they give.

**A.2 Why no entry broke both kinds of decoy.**

- **M1 is free.** M1 comes from `tower_barrier_core 2 N`, whose kernel-checked statement gives two facts:
  - the generators $(\ell, \pi_K, w_2, w_3)$ are algebraically independent;
  - every finite-dimensional $V \not\supseteq V_4$ has $\delta_{\overline{\mathbb{Q}}}(V) \ge 0$.

  So a statement fails in M1, other than for lack of order or size, only if it concerns all five exponents at once.
- **$E_{(\alpha)}$.** Every holomorphic exponential on $\mathbb{C}$ is $z \mapsto e^{\alpha z}$ (standard). So the analytic decoys are exactly $E_{(\pi/t)}$: the half-period is $t$, and the tower tuple spans a field of transcendence degree at most 4 with five exponents. To fail there, a proof must use $E'(0) = 1$, that is, the rational Taylor coefficients of $\exp$.
- **$t_{N_0}$.** It agrees with $\pi$ to about $6.6 \times 10^{17}$ digits, so a functional continuous in the base cannot separate the two. The decisive step must be discontinuous in the base; in practice that means integrality of values that are exact only at $\pi$.
- **Each class lacked one ingredient.** Class 1 had no engine. Class 2 had exact values at one point only, and lost to infinite order. Class 3 had everything except the count.
- **Only direct computation has broken both kinds, and only at heights 2 and 3.** For example, "$\pi^\pi \notin \mathbb{Z}$" is false in the height-2 Lock 1 model. At height 4 the same computation costs about $2.2 \times 10^{18}$ bits.

**A.3 The assumption to drop, read off class 3.** Every engine took $\exp$ as the only finite-order arithmetic function, and fed it the tower as *products* of points. The tower is a *composition*, $x_{k+1} = e^{x_k\log\pi}$.

- **Under ${}^4\pi = N$ the configuration closes up.** $M = \mathbb{Z} + \mathbb{Z}\pi + \mathbb{Z}\,{}^2\pi + \mathbb{Z}\,{}^3\pi$ lies in $K = \mathbb{Q}(\pi, {}^2\pi, {}^3\pi)$, and $\pi^M \subset K^\times$. As a grid this is only $4 \times 1$.
- **The same closed shape holds exactly at every super-root** ($M'$, $K'$ built from $t_N$, by ${}^4t_N = N$), and at base 2 ($M = \mathbb{Z}$, $K = \mathbb{Q}$).
- **Shape transfer.** Take an argument that uses only the closed shape, plus properties that are also provable for $t_N$. It cannot exclude the hypothesis, because $t_N$ realises the shape exactly.
  - This assumes $1, t_N, {}^2t_N, {}^3t_N$ are $\mathbb{Q}$-independent. That is expected, and was checked to small height at $t_2, t_3, t_{10}$.
  - What $\pi$ has beyond the shape comes from $e^{i\pi} = -1$: directly, or through theorems proved from it, such as the transcendence of $\pi$ and the measures of $\pi$.
- **What $\pi$ adds is one coupled point:** $\pi \in M$ with $e^{i\pi} = -1$. M1 has that point too.
- **So a proof must make one exact point worth a full unit of transcendence degree, and must do it by analysis.**
  - Product-grid engines value one point at far less than a unit.
  - The theorems where one point is worth a full unit (Hermite–Lindemann, Siegel–Shidlovskii, Nesterenko at one $q$) need arithmetic functions satisfying a differential equation. The first two also need an algebraic point; Nesterenko's theorem on $P, Q, R$ does not. The tower functions satisfy no such equation (Lock 3).
  - In the chart $z = e^{ix}$ the coupled point is algebraic ($z = -1$), but there the tower functions have infinite order.

## Part B. The next move

**B.0 Verdict, stated plainly.** I found no sub-problem that passes A7 with a first lemma that is non-vacuous, testable in an hour and not the crux restated. The reason is structural, not lack of time:

> **Observation B.0** (`LLM-audited (unrefereed)`). M1 is the free closure of the configuration with ${}^4\pi_K = N$. A candidate first lemma that is "false in M1" is false there in one of two ways.
> - **(i) Vacuously.** It is an analytic or size statement, such as bounds on $N$ from the digits of ${}^4\pi$, and fails in M1 only because M1 has no order or size.
> - **(ii) Because of the $V_3 \to V_4$ relation.** In $\mathbb{C}$ it then reads "the target, or an exponential-algebraic relation that M1 lacks". Any such relation is a further failure of Schanuel's conjecture, beyond the one that ${}^4\pi = N$ forces.
>
> A third way exists but does not help.
> - **(iii) Because M1 is exponentially-algebraically closed.** The lemma says some exponential system over the configuration has no solution. A proof in $\mathbb{C}$ would refute Zilber's closedness conjecture for $\mathbb{C}$ and would say nothing about ${}^4\pi$.
>
> So an honest (P)-side first lemma is a proof of the target from a Schanuel input of rank at most 4: an analytic bridge across Lock 1. That is a piece of the crux, not an hour's test. Line 2 reached the matching conclusion for weakenings of (P), through a free-completion lemma (obstruction log entry 64, added during this session; I read only that log line). Heights 2 and 3 show the pattern. There the bridge is true in $\mathbb{C}$ because the height-$h$ target is true by digits; it is not an easier statement. The (C)-side is scouting only: (C) holds in M1, and each condition of the meet alone is on the stop-list (§5 item 4).

**B.1 The sub-problem named for its falsification route: the analytic bridge across Lock 1.**

- **Statement.** In $(\mathbb{C}, \exp)$: if ${}^4\pi \in \mathbb{Z}$, then $\pi, \log\pi, {}^2\pi, {}^3\pi$ are algebraically dependent over $\mathbb{Q}$. Equivalently, $\mathrm{AI}_4 \to$ target, where $\mathrm{AI}_4$ says those four numbers are algebraically independent. $\mathrm{AI}_4$ follows from Schanuel at the 4-tuple $(i\pi, \log\pi, \pi\log\pi, {}^2\pi\log\pi)$, so from the Round 2 reduction.
- **Bearing.** It attacks (P). It is false in M1 non-vacuously. In the proof of `lock1_t42_kills_lattice_without_pureRelativeStep`, the four generators $(\ell, \pi_K, w_2, w_3)$ of `tower_barrier_core 2 N` are algebraically independent while ${}^4\pi_K = N$. It holds in M2, where $\mathrm{trdeg}\,\mathbb{Q}(\pi_K, \ell, w_2, w_3) \le 2$.
- **Controls.**
  - Bases 2 and 3: premise and conclusion are both true (${}^3 2 = 16$, ${}^3 3 = 3^{27}$), so it concludes nothing false.
  - Heights 2 and 3: the analogues are proved in $\mathbb{C}$ by digits ($\pi^\pi$ and ${}^3\pi$ are not integers), and they are false in the height-2 and height-3 Lock 1 models. They are calibration rows, not mechanisms.
- **Mechanism.** None known; that is the point of naming it. Against each test:
  - **A1:** must use analysis, because M1 refutes any algebraic proof.
  - **A2:** must use $e^{i\pi} = -1$, by the shape transfer of A.3.
  - **A3:** no engine with finite order and arithmetic is known that reaches the tower.
  - **A4:** Lock 4C rules out algebraic-tangent group arguments.
  - **A5:** the base 2 and 3 controls pass. At $t_N$ the analogous conclusion is expected false, but only under Schanuel at $t_N$, so the super-root test is conditional.
  - **A6:** consistent with the digits of ${}^3\pi$ and ${}^4 e$; untested beyond that.
  - **A7:** passes, false in M1 for the reason above.
  - **A8:** nearest entries are log 27 and log 60 (the count) and log 42 (one point, infinite order). The ingredient they lack is a way to make the single coupled point worth one full unit.
- **The exact test it fails.**
  - **The survivor definition of §4.** It has no first lemma that the kernel or a certified computation can settle in an hour; as a lemma it is the crux with a rank-4 input.
  - **The count.** The class-3 engines give transcendence degree at least 3 for these families (R8.3), and the bridge needs the step from 4 to 5.
  - **A5 at $t_N$** holds only conditionally.
  - **Nearest stop-list items:** §5 item 1 (Round 7 items 7 and 10), item 4 (transcendence-degree engines with ${}^4\pi = N$), and item 5 (six and five exponentials fed back; Lang over $\overline{\mathbb{Q}}(\theta)$).
- **Payoff.**
  - **For this move:** a closed route if the orders of Part C all fail, or a survivor candidate if any passes.
  - **For the bridge itself, if it were ever proved:** a break of Lock 1 by analysis, which nothing in the record does.
  - **Rule issue, for the owner.** Under the letter of purposes §2 item 1, $\mathrm{AI}_4$ holds in M1 and would count as a decoy, so "no movement". CLAUDE.md §6.3 allows a chain that contains a statement false in the model, and the proved bridge is that statement. Recommendation: apply the decoy rule to the unproved conditions of a chain after a proved analytic bridge is in it.
- **Odds, stated once.** Below 1% that the bridge is proved in this round. About 3% that this move's orders turn up a non-vacuous first lemma that passes A7 (a counterexample to Observation B.0, or a 2024 to 2026 result that fails in M1).

**B.2 A correction to the spec that bears on A7.**

This is not new mathematics. Round 8 recorded the fact; the Round 9 spec does not reflect it.

- **M2 is not a defect-1 field.**
  - `lock1_degenerate_kills_pureRelativeStep_alone` states $\dim_\mathbb{Q} V_3 = 4$, that (P) holds, and that $w_3$ is irrational.
  - It also states that the conditional transcendence-degree conjunct fails. With (P) and $w_3 \notin \mathbb{Q}$, that forces $\mathrm{trdeg}\,\mathbb{Q}(\pi_K, w_2, w_3, N) \le 1$.
  - So $\mathbb{Q}(V_3 \cup E V_3)$ has transcendence degree at most 2, and $\delta(V_3) \le -2$. Under `SatisfiesSchanuelDefectSubspace K E 1` (`BarrierSchanuelDefectAndEulerGs.lean`), defect 1 means $\dim V \le \mathrm{trdeg} + 1$ for every $V$. M2 violates this at $V_3$.
  - Round 8 Wave 3 recorded the same count: `unconditional_degenerate_tet4_model_pureRelative_holds_defect_minus_two`, with $\delta(V_4) = -2$, in `round8_swarm/wave3/w3_a1_pure_relative_and_classical.lean`.
  - Purposes §2 nevertheless calls both models "Schanuel defect 1", and the ledger row R8.2 calls both "Lock 1 countermodels". For M2 neither is what the modules prove.
- **Why (P) is the whole crux inside Lock 1.** Take a field with the tower relations ending in $E(w_3\ell) = N$ and with $\dim V_3 = 4$. There (P) forces $V_4 = V_3$, and then $\delta(V_3) \le -2$. Over $\mathbb{C}$ the key step is kernel-checked, as `isAlgebraic_tet2_over_pi_of_tet3_linear_and_tet4_int` (private, `Round8Tet4WeakeningChain.lean`), The general-field version is a short count, `LLM-audited (unrefereed)`; the W3-A1 model shows that it is attained.
  - So in every field with defect at most 1 and $\dim V_3 = 4$, the relation ${}^4\pi_K = N$ violates (P), and M1 is the representative barrier.
  - This is also why Round 8's `PiTowerRelativeSchanuel4`, $\delta(V_4) \ge -1 \wedge$ (P), implies the target. Nothing new follows for the distance.
- **Consequence for A7.** The M2 half of A7 is a defect-2 test. A (C)-side first lemma can be "false in M2" merely because it follows from defect-1 Schanuel at $V_3$. Such a lemma holds in M1, so it counts as scouting only.

## Part C. Work orders (tests, kills, literature, scouting; no Lean)

**Block D. Paste this block into each order; the workers see only their order and the files it names.**

- **Rules.** No git command of any kind, not even a read-only one. No subagents or delegates. Write only the output path given, plus scratch under the same folder. Mark unchecked mathematics `LLM-audited (unrefereed)`, and report exactly which checks ran, with their results.
- **Definitions:**
  - **The target.** ${}^4\pi = \pi^{\pi^{\pi^\pi}}$ is not an integer.
  - **The subspaces.** $V_3 = \mathrm{span}_\mathbb{Q}(i\pi, \log\pi, \pi\log\pi, {}^2\pi\log\pi)$ and $V_4 = V_3 + \mathbb{Q}\,{}^3\pi\log\pi$. The predimension is $\delta(V) = \mathrm{trdeg}_\mathbb{Q}\,\mathbb{Q}(V \cup e^V) - \dim_\mathbb{Q} V$.
  - **(P),** `PureRelativePredimStep4`: $\delta(V_4) - \delta(V_3) \ge 0$.
  - **(C):** if ${}^3\pi$ is irrational, then $\mathrm{trdeg}\,\mathbb{Q}(\pi, {}^2\pi, {}^3\pi, {}^4\pi) \ge 2$.
  - **M1.** `lock1_t42_kills_lattice_without_pureRelativeStep` in `pitower/formal_lean/PiTower/Verified/Round8Tet4WeakeningChain.lean`. It is a countable algebraically closed exponential field with Schanuel defect 1 and ${}^4\pi_K = N$. There $\ell, \pi_K, w_2, w_3$ are algebraically independent, (C) holds and (P) fails.
  - **M2.** `lock1_degenerate_kills_pureRelativeStep_alone`, same file. Here $w_3 = \pi_K + w_2$, $w_2 w_3 = N$ and $V_4 = V_3$, so (P) holds and (C) fails. The theorem proves no defect bound. With $\dim V_3 = 4$ and $\mathrm{trdeg}\,\mathbb{Q}(\pi_K, w_2, w_3, N) = 1$, M2 has $\delta(V_3) \le -2$, so it is not a defect-1 field.
  - **$t_N$:** the real number with ${}^4 t_N = N$. The one nearest $\pi$ agrees with it to about $6.6 \times 10^{17}$ digits.
  - **$E_{(\alpha)}(z) = e^{\alpha z}$** with $\alpha = \pi/t_N$. Its half-period is $t_N$ and its fourth tower is $N$.
  - **Negative controls:** ${}^4 2 = 65536$ and ${}^4 3 = 3^{3^{27}}$.

**W1. Breaker: attack Observation B.0 and the bridge.** Deliverable: written kill or counter-card. Time box 3 h. Output `pitower/curriculum_memory/round9/move1/W1_breaker.md`.
- **Goal.** Refute Observation B.0 by producing a first lemma that it says cannot exist, or confirm B.0 with the cases checked.
- **Inputs.** `pitower/curriculum_memory/round9/opus/move1_strategy.md`, Parts A and B. The Lean file above (statements and the use of `tower_barrier_core`). `pitower/curriculum_memory/obstruction_log.jsonl`, entries 17 to 31 and 59 to 63.
- **Tasks.**
  1. Look for a statement $S$ with four properties. (a) $S$ is exponential-algebraic about $(i\pi, \log\pi, \pi\log\pi, {}^2\pi\log\pi, {}^3\pi\log\pi)$ and their exponentials. (b) $S$ is false in M1 because of the $V_3 \to V_4$ relation, not because M1 lacks order or size. (c) $S$ is provable or refutable in $\mathbb{C}$ within an hour. (d) $S$ is not equivalent in $\mathbb{C}$, modulo Schanuel at rank 4 or less, to "target or a relation absent from M1".
  2. Check the shape-transfer claim of A.3 at $t_2, t_3, t_{10}$ with certified numerics (`mpmath.iv` and exact rationals for the closed module $M'$). Check it at $t_{N_0}$ by an exact argument. Check the bridge at bases 2 and 3, in M1 and in M2.
  3. Verify or refute B.2 of the memo: that M2 has $\delta(V_3) \le -2$, and that in any field with $\dim V_3 = 4$, (P) and ${}^4\pi_K = N$ force $\delta(V_3) \le -2$. Work on paper from the Lean statements, case by case over $(a, b, c, d)$. Compare with Round 8 Wave 3 (`pitower/curriculum_memory/round8_swarm/wave3/w3_a1_pure_relative_and_classical.lean`, header).
- **Pass (B.0 dies).** An $S$ meeting (a) to (d). Write it as a one-page card with its first lemma and the decoy where it fails. This becomes the move's first lemma.
- **Kill (B.0 stands).** List each candidate tried and the property it failed. Draft one obstruction-log line per kill, for the coordinator.

**W2. Literature, 2024 to 2026.** Deliverable: dated literature check with sources. Time box 3 h. Output `pitower/curriculum_memory/round9/move1/W2_literature.md`.
- **Goal.** Find any result dated 2024 to 2026 that bears on the bridge, or record that none was found, with the searches.
- **Questions.**
  1. Any unconditional result on $\pi^\pi$, $\log\pi$ (irrationality or transcendence), $\pi$ and $\log\pi$ together, towers with a transcendental base, or Gelfond's power-tower conjecture (follow-ups to Marques–Sondow, arXiv:1212.6931).
  2. Any unconditional zero-defect Schanuel instance for a tuple containing a transcendental number and its logarithm, such as $(i\pi, \log\pi)$. Also any specialisation theorem that turns functional Ax–Schanuel into a statement about specific numbers.
  3. Any proved exponential-algebraic property of $(\mathbb{C}, \exp)$ known to fail in some countable exponentially-algebraically-closed field with Schanuel defect at most 1. That is, anything separating $\mathbb{C}_{\exp}$ from pseudo-exponential models beyond cardinality and topology. Start from Kirby, Zilber, Bays, Aslanyan, Mantova, Gallinaro, and D'Aquino–Fornasiero–Terzo.
  4. Any transcendence method for orbits of $x \mapsto b^x$ with transcendental $b$, or for iterated exponentials.
  5. Any algebraic-independence criterion improving the exponent for $1 \times r$ point sets past $2r/(r+1)$. Also any result making one exact point worth a full unit of transcendence degree for functions without a differential equation.
- **For each hit.** Give the citation, the date, the exact statement quoted from the source, whether it holds in M1, M2, at $t_N$ and under $E_{(\alpha)}$, and a bearing tag (`step`, `reduction`, `crux`, `barrier`, `tool` or `none`).
- **Pass.** A theorem that holds in $\mathbb{C}$ unconditionally and fails in M1 non-vacuously. Report it at once.
- **Kill.** None found. Record "none known as of the search date", with every query and every source that could not be reached.

**W3. Repair check: can one exact point be worth a full unit?** Deliverable: written kill or lead. Time box 2.5 h. Output `pitower/curriculum_memory/round9/move1/W3_one_point_unit.md`.
- **Goal.** Decide whether any known mechanism makes the single coupled point $\pi \cdot i \mapsto -1$ count for one full unit of transcendence degree in the closed configuration of A.3.
- **Inputs.** A.3 of the memo. Log entries 24, 27, 36 and 42. `pitower/curriculum_memory/ROUND7_CRUX_BRIEF.md` §4 items 7 to 10 and §5.
- **Tasks.**
  1. List the theorems in which one exact point gives a full unit: Hermite–Lindemann, Lindemann–Weierstrass, Siegel–Shidlovskii, Nesterenko at one $q$ (any $0 < |q| < 1$, no algebraic point needed), and any other. For each, state the hypothesis that makes one point count: an algebraic point, an arithmetic function, a differential equation.
  2. Test whether the coupled point can meet that hypothesis in some chart, for example $z = e^{ix}$ where it becomes $z = -1$. Count the cost of infinite order there, using the kernel-checked rate statements `log_gain_cap` and `towerU_growth_wall` in `pitower/formal_lean/PiTower/Verified/IteratedExpGrowthWall.lean`.
- **Pass (lead).** A chart and an arithmetic function of finite order in which the coupled point is algebraic and the tower values are controlled. Write it as a card with a first lemma false in M1.
- **Kill.** For each theorem, the hypothesis that fails. Draft an obstruction-log line.

**W4. Test the diagnosis on the Round 8 archive.** Deliverable: written test, a calibration table. Time box 2 h. Output `pitower/curriculum_memory/round9/move1/W4_diagnosis_calibration.md`.
- **Goal.** Check whether the three classes and the shape transfer of the memo's Part A predict which decoys each Round 8 entry broke.
- **Inputs.**
  - The memo's Part A.
  - `pitower/curriculum_memory/round9/briefs/round8_decoy_break_table.md`.
  - `pitower/curriculum_memory/round8_swarm/eval_log.jsonl`: the 33 entries in that table, plus any entry that claims a broken decoy.
  - `pitower/curriculum_memory/obstruction_log.jsonl`, entries 44 to 63.
- **Tasks.** For each entry:
  1. Assign class 1, 2 or 3 of Part A, or "none".
  2. State the decoys Part A predicts the entry can break.
  3. Compare with the decoys recorded as broken.
- **Pass (diagnosis stands).** Every entry fits a class, and no entry broke a decoy that its class cannot break.
- **Kill (diagnosis wrong, or a lead).** An entry that broke an algebraic and an analytic decoy together, or that broke $t_{N_0}$, or that fits no class.
  - Report it at once, with the entry's own files.
  - Either the diagnosis is wrong, or the entry is a lead that Round 8 missed.

**W5 (optional, scouting only). The bridge at height 2.** Deliverable: written kill or scouting note. Time box 2 h. Output `pitower/curriculum_memory/round9/move1/W5_height2_scout.md`.
- **Goal.** Test whether any mechanism proves the open instance of the bridge at height 2: "if $\pi^\pi \in \mathbb{Q}$, then $\pi$ and $\log\pi$ are algebraically dependent".
- **Inputs.** The height-2 Lock 1 model in `pitower/formal_lean/PiTower/Verified/HeightUniformBarrierAndNivenExp.lean`, or the rational-base model in `RationalTowerBarrier.lean`. Confirm which of the two applies before using it.
- **Bearing.** None for the target. This holds in M1 (there $\pi_K^{\pi_K}$ is transcendental), so it is scouting under CLAUDE.md §6.3: it only asks whether a method could reach the five-point tuple.
- **Pass.** A mechanism with a first lemma false in the height-2 model and at a height-2 super-root. Then run the scouting check of whether it reaches height 4.
- **Kill.** The test each candidate failed.

## Part D. Stop rule for this move

- **What kills the move.** All four of:
  - W1 confirms Observation B.0 with no counter-card;
  - W2 finds no 2024 to 2026 result that holds in $\mathbb{C}$ and fails in M1 non-vacuously;
  - W3 closes the "one point, one unit" repair;
  - W4 finds no Round 8 entry outside the three classes.

  W5 does not count either way; it is scouting.

  The bridge route is then closed for this round. The coordinator records the kills in the obstruction log and runs a stop/go review (CLAUDE.md §6.7) before more compute is spent.
- **What saves it.** A pass of W1, W2 or W3, or a lead from W4, gives a first lemma that passes A7. It then goes to a breaker of the other family, or a second Claude model marked "same family".
- **Next move if it dies (same target, no PARK).** A Line 1 lens generation briefed with this memo's gates. Every lens must name one of two things:
  - **(a)** an arithmetic function of finite order through which the tower enters by *composition*, not by products of points;
  - **(b)** a proved property of $(\mathbb{C}, \exp)$ that M1 lacks.

  A lens that names neither is dropped before a card is written. The next move does not reopen Line 2. Its logged verdict (obstruction log entry 64) closes predimension and Schanuel-type weakenings of (P) up to height 4.

## Checks run

- **Read in full:** the brief; `purposes_round9.md`; the park memo; the Round 8 report's Ideas Tried and Case for Stopping; the Round 7 crux brief; `wave12_r1_fable.md` §2; the decoy-break table and the Line 2 brief in `briefs/`.
- **Read in part:**
  - `purposes_round7.md`: §2, §3 and §7 only. §4 to §6 were not opened; their content (F1 to F8, A1 to A6, the stop-list) was read in the Round 7 crux brief.
  - The obstruction log: entries 1 to 38 as summaries truncated to 600 characters of each kill reason; entries 39 to 63 with their detail field.
  - The Lean file: definitions, the statements of the two countermodel theorems, the opening of the M1 proof, and the statements of two private lemmas.
- **Not read:** `STRATEGY.md`. Under `round9/`, nothing outside `briefs/` and this seat folder was opened.
  - A `find` and a `stat` listed `round9/INDEX.md` and `briefs/move1_decider.md` by name and modification time only.
  - A final `find`, run to confirm that I wrote only in this seat folder, also listed file names and times under the other seats' folders and `round9/line2/`. No content was opened.
  - Files written: this memo, `scratch/shape_transfer_check.py` and `scratch/shape_transfer_check.out`. Nothing else.
- **Read for B.2:** the definition of `SatisfiesSchanuelDefectSubspace`, and the header of `round8_swarm/wave3/w3_a1_pure_relative_and_classical.lean`.
- Keyword searches over `pitower/curriculum_memory` for earlier uses of the ideas above. One early file-count search scanned `round9/` before its output was filtered; no content from other seats was shown. Later searches excluded `round9/`.
- Read the statement of `tower_barrier_core` (`HeightUniformBarrierAndNivenExp.lean`) and the opening of the M1 proof, to confirm that M1's generators $(\ell, \pi_K, w_2, w_3)$ are the algebraically independent family `g` of that theorem.
- **60-second falsification check, run.** Script: `scratch/shape_transfer_check.py`; output: `scratch/shape_transfer_check.out`. Method A is `mpmath.iv` at 60 digits; method B is `mpmath` at 80 digits. Results at $N = 2, 3, 10$:
  - **Super-roots.** Certified brackets of $t_N$ of width $2 \times 10^{-50}$: $t_2 = 1.44660143242986\ldots$, $t_3 = 1.56362790328484\ldots$, $t_{10} = 1.7343124869734\ldots$. These agree with the Round 7 controls.
  - **Closed shape.** $t^{{}^3 t}$ encloses $N$ on each bracket.
  - **No coupling.** $|e^{it} + 1| \ge 1.29$ on each bracket.
  - **$E_{(\pi/t_N)}$.** The fourth tower of its half-period equals $N$ to about $10^{-79}$ (method B).
  - **PSLQ** at 60 digits finds no relation among $1, t, {}^2t, {}^3t$ with coefficients up to $10^5$. This part is not certified.
  - **Base 2.** ${}^4 2 = 65536$.

  The check confirms the decoy side of A.3 at the far super-roots only. At $t_{N_0}$ the shape holds by the exact argument in A.3; no computation reaches it.
- Re-read one obstruction-log line added during this session (entry 64, Line 2's verdict). It is cited in B.0. I did not open the Line 2 files themselves.
- No Lean, no gate, no git command.
