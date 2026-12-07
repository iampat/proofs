# Round 9, Move 1: decision (Claude Fable 5.2, decider)

- **Written:** 2026-12-07; skeleton at 02:10Z, full text from 02:18Z, by `date -u` on this machine. The times in `round9/INDEX.md` run later than this clock; I did not reconcile them.
- **Distance:** unchanged. It is the Round 2 reduction.
- **Verdict:** no sub-problem passes A7 with a first lemma that can be tested in an hour. The move takes the fallback branch of the brief: tests, kills, literature and scouting, with no Lean (`CLAUDE.md` §6.3).
- **The move:** a find-or-kill on the bridge (SR), the one sub-problem that the Fable and Opus seats named independently. Four orders, at most 3 hours each, run in parallel.
- **Evidence class:** every mathematical claim here is `LLM-audited (unrefereed)` unless a line names a kernel check or a certified computation.
- **Memos received:** all three (`fable`, `opus`, `neon`), and the Line 2 file. None is missing.

## 1. Comparison

| | Fable seat | Opus seat | Neon seat |
|---|---|---|---|
| **Sub-problem** | (SR): if ${}^4\pi = N$ then $\pi, \log\pi, \pi^\pi, {}^3\pi$ are algebraically dependent. Side row $S_{100}$: ${}^4\pi$ is not a 100-smooth integer. | The same statement, called the analytic bridge. Also the M2 defect correction. | (1) Roy's 2001 criterion with multidegree elimination: the exponent a construction reaches against the exponent elimination needs. (2) A conditional holomorphic barrier, the M2 audit, relative predimensions on $V_4$. |
| **Bearing under A7** | Attacks (P). False in M1($N$) for every $N \ge 2$; true in M2. $S_{100}$: `none`. | The same. | (1) Its conclusion is the Round 2 reduction. Its first lemma compares parameters of a method and is not false at any decoy. (2) `barrier` by its own tag. |
| **Weakest point** | No first lemma. Claim D is unproved. The pass lines of its orders admit open restatements. | No first lemma. Observation B.0 (iii) assumes M1 is exponentially-algebraically closed; the Lean statement does not export that. Orders W4 and W5 cannot find anything. | By its own text the elimination half is equivalent to Schanuel at $V_4$ and the construction half never uses H. Its own odds: under 1% for a find. 13.5 worker-hours. Its arXiv identifiers come from search summaries. |
| **Repeats, by search** | (SR) is route 1 of `round7_ideas/L10/genB_resurrection_L10.md` §5, and `round7_ideas/L8/fable_kill_L8.md` §2.1 and §5. Log entry 41 allows it only with an analytic theorem that fails in Lock 1 and at $t_N$; none is named. $S_{100}$ is the by-product of L10 §3.4 (entry 41), next to stop-list item 7. | (SR): as for the Fable seat. The repair question overlaps entries 14, 42 and 61 and stop-list §5 item 5; a search for "full unit" and "one point worth" found no earlier file that asks it in that form. | (1) repeats entries 15, 4, 12 and 27 (Round 7 stop-list item 10); the Round 8 report also records Roy's missing-generator obstruction. "Ghidelli" and "Nguyen" occur nowhere outside `round9/`: the refinement is new to the record, the gap it must close is not. Order 4 repeats entry 64. (2) $E_{(\alpha)}$ is entry 39. |

**Where the memos agree.**

- No sub-problem passes A7 with a testable first lemma. All three take the fallback branch, with no Lean.
- The Fable and Opus seats, blind to each other, name the same statement for the same reason: M1 is generic apart from ${}^4\pi_K = N$.
- All three, and Line 2, find $\delta(V_3) = -2$ in M2. I read the Lean: M2 exports no defect bound, and its construction sets $w_3 = N/w_2$ and $\pi_K = N/w_2 - w_2$ (lines 2017 and 2018).
- A proof must join $e^{i\pi} = -1$ with $E'(0) = 1$ to archimedean analysis, and must use H for more than one inert relation.

**Where they differ.** Neon funds a certified measurement of a known gap. The other two fund a search for a kind of theorem. Only the second can find a first lemma.

**What the search adds.** The shared sub-problem was named in Round 7. Round 9 adds three things: two blind seats reach it again, Line 2 closes the weakenings of (P), and the M2 erratum.

## 2. The move

**2.1 Sub-problem: the bridge (SR).** In $(\mathbb{C}, \exp)$: if ${}^4\pi = N$ for an integer $N$, then $\pi, \log\pi, \pi^\pi, {}^3\pi$ are algebraically dependent over $\mathbb{Q}$.

- Equivalent forms: "$\mathrm{AI}_4$ implies the target", where $\mathrm{AI}_4$ says the four numbers are algebraically independent; and "the target, or not $\mathrm{AI}_4$".
- General form (SR+): H forces some algebraic relation, on a finite tuple containing the tower tuple, that M1($N$) lacks. In short, H forces defect at least 2.
- No second sub-problem is chosen.

**2.2 Bearing.** It attacks (P).

- False in M1($N$) for every $N \ge 2$. The Lean statement exports Schanuel's inequality for tuples of length at most 4 and $\dim V_3 = 4$; these give the independence of $\pi_K, \ell, w_2, w_3$, and ${}^4\pi_K = N$. The independence is a short derivation, not a kernel-checked statement; the breaker checks it.
- True in M2($N$), as a (P)-side statement should be.
- True at bases 2 and 3, where the four numbers are dependent.
- At $t_N$ and under $E_{(\alpha)}$ its conclusion is expected to fail: it does under Schanuel's conjecture whenever $1, t_N, {}^2t_N, {}^3t_N$ are linearly independent over $\mathbb{Q}$. So a proof must use $e^{i\pi} = -1$ with $E'(0) = 1$.

**2.3 Why no smaller first lemma exists (Proposition W).** Fix $N \ge 2$. Let $S$ be a Boolean combination of polynomial equations over $\mathbb{Q}$ in the five tower values. If $S$ is true in $\mathbb{C}$ and false in M1($N$), then $S$ implies (SR) for that $N$.

- Proof. The truth of $S$ depends only on the ideal of polynomials vanishing at the tuple. In M1($N$) that ideal is generated by $X_5 - N$. If H held in $\mathbb{C}$ with the first four values independent, the complex tuple would have the same ideal, and $S$ would be false in $\mathbb{C}$.
- So every statement of this kind that is false in M1($N$) for every $N \ge 2$ implies (SR). This settles, for quantifier-free statements in the five values, the case that L8 §2.1 left open. Fable's Claim D and Opus's Observation B.0 (ii) are this proposition.
- Not covered: quantified statements (L8 §2.2 proposes a barrier model for them), statements with further named terms (they give (SR+)), and analytic statements, which cannot be written in M1.
- Consequence for the round's method. The card format asks for a first lemma that is false in M1 and can be tested in an hour. For statements about the tower values, that lemma is the whole bridge. Together with Line 2's trichotomy, this is why three rounds of lenses and cards produced no survivor.

**2.4 Mechanism.** None is known. A proof of (SR) must do three things at once:

1. use H for more than one relation, by producing an upper bound on a transcendence degree; known methods produce only lower bounds;
2. use $e^{i\pi} = -1$ with $E'(0) = 1$, since the conclusion is expected to fail at every $t_N$ and under every $E_{(\alpha)}$;
3. count the one coupled point for a full unit of transcendence degree. The theorems that do this (Hermite–Lindemann, Gelfond–Schneider, Nesterenko) need an algebraic point, an algebraic ratio of exponents, or a differential system with arithmetic coefficients. The tower gives none of these.

**Calibration.** The same shape two levels down is (SR$_2$): if $\pi^\pi$ is algebraic, then $\pi$ and $\log\pi$ are dependent. Nothing of this kind is proved at any height, and the irrationality of $\log\pi$ is open (from recall and from L8 §5; the literature order rechecks it). A transcendence method that does not see the height or the integrality of $N$ would prove (SR$_2$) on the way.

**Odds, stated once.** Below 1 in 100 that this move finds a first lemma. The likely result is a written kill of the bridge route, with its reason, in about 3 hours of wall-clock time.

**2.5 First lemma.** None. In its place the orders use a fixed definition of a find (F1 to F3) with an anti-restatement clause and a transplant test. They are in `round9/fable/scratch/move1_definitions.md` §5. In short:

- F1: a proved theorem whose hypotheses H supplies in full and whose conclusion has shape (SR), (SR+) or (SN).
- F2: a statement proved in $\mathbb{C}$ about the tower configuration that is false in M1($N$) for every $N$.
- F3: a statement of another shape that meets F2 and bears on the target.
- Not a find: an open statement; a statement that fails at the decoys only through the value of ${}^4\pi$; a statement false in M2 only; an analytic statement that never uses H.

**Relation to the re-entry triggers of `ROUND8_PARK_MEMO.md`**, which the round treats as success criteria.

- A find written as a card is trigger 2 (a crux card, read first by the outside reader the owner names).
- A refereed theorem that gives $\delta(V_4/V_3) \ge 0$ at $\pi$ is the Carbon trigger; question 1 of the literature order looks for it.
- A find of shape (SN) with a feasible computation is the trigger on certifying the fractional part of ${}^4\pi$ below about $2.2 \times 10^{18}$ bits.
- A digit-free result at height 2 or 3 is the scouting-only trigger.
- Trigger 1 and the Opus trigger (a weaker reduction) are closed by Line 2 for statements about the tower up to height 4.

**2.6 Which orders can find, and which can only kill.** A statement "H implies X" is true in $\mathbb{C}$ whatever X is, if the target is true. So no computation can discover a first lemma; a computation can only refute a proposed proof step at a decoy or a control. A first lemma can come only from a theorem. Hence:

- can find: the literature order, the two audits, and the breaker's hunt for a statement of another shape;
- can only kill or calibrate: every numerical task.

**2.7 What is not funded, and why.**

- **Neon, sub-problem 1** (Roy and Ghidelli exponent comparison, polynomial-exponent ceilings). It re-measures a gap that log entries 15 and 27 record, with a known outcome. Roy's criterion enters the audit as one row, read from the primary source, so that entry 15 can be corrected.
- **Neon, sub-problem 2.** $M_{\mathrm{hol}}(N)$ is conditional on Schanuel's conjecture and is a `barrier` row with no movement. The breaker keeps using $E_{(\alpha)}$ as a decoy. The $V_4$ classification is done (log entry 64). The M2 audit is one task of the breaker.
- **Fable, $S_{100}$.** Bearing `none`; it covers a share of about $10^{-6.6 \times 10^{17}}$ of the candidates. Not issued.
- **Opus, W4 and W5.** W4 re-reads `briefs/round8_decoy_break_table.md`. W5 is the height-2 form, which is a required field of both audits instead of an order.

**2.8 The two facts named in the task, and what each changed.**

- **Two blind seats named the same sub-problem and found no first lemma.** I read this as evidence that (SR) is forced, not that it is within reach. Proposition W gives the reason for the agreement. It changed the move from a choice among sub-problems to one find-or-kill, and it fixed where a first lemma can come from: a theorem, so the literature order and the audits.
- **M2 has defect at least 2, and trivial restatements meet Line 2's literal goal.** This changed three things. "False in M2 only" is scouting in every order. A find must be a proved statement, under the anti-restatement clause. No (C)-side sub-problem is chosen; the breaker checks the claim that in a field of defect at most 1 the hypothesis forces (P) to fail, which would make M1 the only algebraic decoy that matters.

**2.9 Graveyard test for the orders (A8).** The nearest stop-list entry is §5 item 3, "the classical and 2024 to 2026 theorem audit" (log entry 54), with the Round 8 separators killed in writing. Those asked which theorems separate $\pi$ from the decoys. The two audits here ask a question the record asks only in part: which theorems output a relation, or a property of $N$, from one coincidence. L10 mined the consequences of H and found no second relation (log entry 41), but it did not go through the theorem families one by one. Each audit cites the earlier kills and does not redo them. The literature order is required by the brief.

**2.10 Items for the owner (no action taken here).**

- Part I §2 erratum: M2 has defect at least 2. Already pending.
- A7: read the M2 half as scouting only, and read A7 only for statements about the tower configuration or about $N$. Line 2 §4 proposes a clause in the same direction.
- If (SR) were ever proved, the owner would rule on whether $\mathrm{AI}_4$, which holds in M1, may then stand in a chain (`CLAUDE.md` §6.3 allows a chain that contains a statement false in the model).

## 3. Work orders

**Common to all four orders.**

- Each worker first reads `pitower/curriculum_memory/round9/fable/scratch/move1_definitions.md`. It holds the notation, the decoys with their Lean names, the statements (SR), (SR+), (SN), (SR$_2$), Proposition W, the definition of a find, and the rules (no git, no subagents, write only in the output folder, `report.md` within 30 minutes, plain language, evidence marks, list of checks run and not run).
- Output folder: `pitower/curriculum_memory/round9/move1/<order-id>/`, main file `report.md`.
- Model: Claude Opus 5.5. No Lean in any order.

| Order | Can find? | Time box | Output folder |
|---|---|---|---|
| `breaker` | Task 1 only; the rest kills or calibrates | 3 h | `round9/move1/breaker/` |
| `literature` | yes | 3 h | `round9/move1/literature/` |
| `second-fact` | yes | 2.5 h | `round9/move1/second-fact/` |
| `one-point` | yes | 2.5 h | `round9/move1/one-point/` |

**Budget.** In parallel: 3 hours of wall-clock time and 11 worker-hours. If the coordinator must hold the whole move to 6 worker-hours: `breaker` Tasks 1 and 2 only (1.5 h), `literature` (2 h), and `second-fact` merged with `one-point` in one order (2.5 h).

### Order `breaker`

- **Worker, output and rules.** Claude Opus 5.5. Write only in `pitower/curriculum_memory/round9/move1/breaker/`; the main file is `report.md` there. No Lean, no git command, no subagent. The rules and every definition are in the first input file.
- **Goal.** Break Proposition W, the bridge (SR) and their claimed truth values at the decoys, and run the negative controls at bases 2 and 3.
- **Inputs.**
  - `pitower/curriculum_memory/round9/fable/scratch/move1_definitions.md` (read first).
  - `pitower/formal_lean/PiTower/Verified/Round8Tet4WeakeningChain.lean`: lines 57 to 151 (definitions), 1826 to 1990 (M1), 1991 to 2255 (M2).
  - `pitower/formal_lean/PiTower/Verified/HeightUniformBarrierAndNivenExp.lean`: the statement of `tower_barrier_core` (line 1872).
  - `pitower/curriculum_memory/round7_ideas/L8/fable_kill_L8.md` §2.1 and §2.2.
  - `pitower/curriculum_memory/round7_ideas/L10/genB_resurrection_L10.md` §3.1 and §5.
  - `pitower/curriculum_memory/round9/line2/candidates.md` §3 (the trichotomy).
  - `pitower/purposes_round7.md` §13 (breaking order and verdict words).
- **Task 1, Proposition W and other shapes (about 75 minutes; this task can find).**
  1. Check the proof of Proposition W. Decide whether it still holds with coefficients in $\mathbb{Q}(i)$.
  2. Extend it or refute it for statements with further named terms, such as $e^\pi$ or $\log 2$: does every such statement that is true in $\mathbb{C}$ and false in M1($N$) imply (SR+)?
  3. Quantifiers. Decide whether "there is $z$ with $E(z) = z$", or another existence statement proved for $\mathbb{C}$ by analysis, is false in M1 as built in Lean. Give the line that decides it, or answer "unknown". Say whether any such statement bears on ${}^4\pi$. Compare L8 §2.2.
  4. Hunt for a find of type F3: a statement about the tower configuration, proved in $\mathbb{C}$ with a cited theorem, false in M1($N$) for every $N \ge 2$, and not of shape (SR), (SR+) or (SN).
- **Task 2, the models (about 30 minutes).** From the Lean statements, on paper:
  1. derive that $\pi_K, \ell, w_2, w_3$ are algebraically independent in M1, so that (SR) is false there;
  2. confirm that the conclusion of (SR) holds in M2;
  3. confirm or refute $\delta(V_3) = -2$ in M2, with line numbers;
  4. confirm or refute: in every exponential field with defect at most 1, $\pi_K$ transcendental, $\dim V_3 = 4$ and ${}^4\pi_K = N$, the step (P) fails.
- **Task 3, controls and far decoys (about 45 minutes; certified numerics; this task cannot find).**
  1. Bases 2 and 3: confirm H and write explicit algebraic relations among $(b, \log b, b^b, {}^3b)$.
  2. At $t_2$, $t_3$ and $t_{10}$: enclose $(t, \log t, t^t, {}^3t)$ to 600 digits by two methods (`mpmath.iv`, and `gmpy2` with directed rounding). Search for an integer polynomial relation of total degree at most 3 (35 monomials) with coefficients up to $10^{10}$, by `mpmath.pslq` or by lattice reduction in `sympy`. Expected: none. A relation counts only if it survives at 1200 digits.
  3. Recompute the height-3 scale model: the integer part of ${}^3\pi$ and $\pi - s$, by the same two methods.
- **Deliverable.** `report.md` with one verdict (`KILLED`, `WOUNDED` or `ALIVE`) for each of: Proposition W within its stated scope; (SR) with its truth values at M1, M2, bases 2 and 3; the claim that no statement of another shape exists. Scripts and their outputs in the folder.
- **Pass (the move stands).** Proposition W holds in its scope, the controls behave, no relation appears at a far super-root, and Task 1 finds no statement of another shape.
- **Kill or change.** Put any of these at the top of the report:
  - a control fails: the affected result is void;
  - a find of type F3: it becomes the candidate first lemma;
  - a relation at a super-root that survives 1200 digits: stop and report, since the decoys would then have defect 2, which nobody has assumed;
  - Proposition W is false: give the counterexample statement.
- **Time box.** 3 hours.

### Order `literature`

- **Worker, output and rules.** Claude Opus 5.5. Write only in `pitower/curriculum_memory/round9/move1/literature/`; the main file is `report.md` there. No Lean, no git command, no subagent. The rules and every definition are in the first input file.
- **Goal.** Find, with dated primary sources, any result published from 2024-01 to 2026-12 that is a find under §5 of the definitions file, or record that none was found, with the searches. This order needs web search; if you have no web tool, write that in `report.md` and stop.
- **Inputs.**
  - `pitower/curriculum_memory/round9/fable/scratch/move1_definitions.md` (the definitions file; read first).
  - Do not repeat these: `pitower/purposes_round9.md` §8; `pitower/curriculum_memory/round7_ideas/phase0_sources_and_log.md` Part A; `pitower/curriculum_memory/round8_swarm/track1c_2a_prior_art_report_2026-12-02.md`; `pitower/curriculum_memory/round7_ideas/L8/fable_kill_L8.md` §3 (32 known theorems with their verdicts in the models); `pitower/curriculum_memory/ROUND8_DISCOVERY_REPORT.md`, section "24-Month Literature and Lean Prior-Art Sweep".
  - Leads from another seat, taken from search summaries only. Confirm that each exists before using it: arXiv 2611.11404 (Shapiro and Schanuel conjectures); 2603.08365 (elementary theory of the real exponential field); 2510.04156 (arithmetic holonomy bounds); 2504.14048 and 2509.08700 (Schanuel-type conjectures for elliptic functions and 1-motives); 2502.17992, 2604.20332, 2609.17641, 2610.16603.
- **Questions. Give at least one table row for each, even if the row says "nothing found".**
  1. An unconditional instance of Schanuel's inequality with defect 0 on a tuple with a transcendental exponent, other than Nesterenko 1996. Any result on a tuple that contains a transcendental number and its logarithm, such as $(i\pi, \log\pi)$.
  2. An unconditional arithmetic result on any of: $\log\pi$, $\pi^\pi$, $\pi^e$, $e^e$, $e^{\pi^2}$, $e$ and $\pi$ jointly, a tower of height 2 or more with a transcendental exponent, Gelfond's power tower conjecture (after Marques and Sondow, arXiv:1212.6931).
  3. A second-fact theorem: one integrality or algebraicity hypothesis on an exponential expression gives a second algebraic relation, or an arithmetic property of the value. Include unlikely intersections of Zilber–Pink type with a transcendental base point, specialisations of functional Ax–Schanuel to numbers, arithmetic holonomy bounds, and integer values of iterated exponentials.
  4. A proved property of $(\mathbb{C}, \exp)$ known to fail in some exponential field of defect at most 1, beyond cardinality and topology. Start from Kirby, Zilber, Bays, Aslanyan, Mantova, Gallinaro, D'Aquino, Fornasiero, Terzo and Eterović.
  5. An explicit real number proved not definable in the real exponential field or in another o-minimal structure; any result on exponential transcendence of a named constant.
  6. An algebraic independence criterion or measure that gives more than half of Schanuel's bound for values of the exponential function alone, or that improves the exponent $2r/(r+1)$ for $1 \times r$ point sets. Any progress from 2024 to 2026 on Roy's criterion (2001) and its refinements (Nguyen 2009, Nguyen and Roy 2016, Ghidelli 2019).
  7. The September 2026 preprint on the irrationality exponent of $\pi$ named in the Round 8 report: its status, and whether its method says anything about $\log\pi$ or about $\pi^s$ at an irrational $s$.
  8. Preprints of the period that claim Schanuel's conjecture or the algebraic independence of $e$ and $\pi$: list them with their refereed status and rely on none.
  9. Confirm or correct: the irrationality of $\log\pi$ is open, and no result is known on (SR$_2$).
- **Deliverable.** `report.md` with one table: question; source (authors, title, venue or arXiv number, date); the statement, quoted with its location; "full text", "abstract only" or "unreachable"; truth value in M1($N$); truth value at $t_N$ and under $E_{(\alpha)}$; shape ((SR), (SR+), (SN), or "supplies a hypothesis for one", or none); bearing tag. Then every search query with its date.
- **Pass (a find).** A row of type F1 or F2 with the source read in full text. Apply the anti-restatement clause and the transplant test before reporting it. Put it at the top.
- **Kill.** No such row. Write one line: "frontier unchanged as of" the date, and list what could not be reached.
- **Time box.** 3 hours.

### Order `second-fact`

- **Worker, output and rules.** Claude Opus 5.5. Write only in `pitower/curriculum_memory/round9/move1/second-fact/`; the main file is `report.md` there. No Lean, no git command, no subagent. The rules and every definition are in the first input file.
- **Goal.** Decide whether any known theorem turns H into a second fact of shape (SR), (SR+) or (SN): a candidate with its first lemma, or a written kill with the reason common to all families.
- **Inputs.**
  - `pitower/curriculum_memory/round9/fable/scratch/move1_definitions.md` (the definitions file; read first).
  - Earlier audits asked whether these theorems separate $\pi$ from the decoys: `pitower/curriculum_memory/round8_swarm/wave5/w5_a5_classical_theorem_audit.py`, and the bullet "Separators killed in writing" in the section "Ideas Tried" of `pitower/curriculum_memory/ROUND8_DISCOVERY_REPORT.md`. For a family killed there, cite the kill and answer only what that audit did not ask: what H supplies of the hypothesis, and what shape the conclusion has.
  - Prior work to cite and not to repeat: `pitower/curriculum_memory/round7_ideas/L10/genB_resurrection_L10.md` §3.1, §3.4 and §5; `pitower/curriculum_memory/round7_ideas/L8/fable_kill_L8.md` §3 and §5; the kill files in `pitower/curriculum_memory/round7_ideas/L3/` and `pitower/curriculum_memory/round7_ideas/L2/`; `pitower/curriculum_memory/round8_swarm/councils/wave12_r1_fable.md` §1 (the row on `w12_b3`) and §2; `pitower/curriculum_memory/ROY_2001_EVALUATION.md`.
- **What H supplies, exactly.** The function $z \mapsto \pi^z$ takes the value $N$ at $z = u$, the values $N^m$ at $z = mu$, the algebraic values $N^r$ at $z = ru$ for rational $r$, and values in the multiplicative group generated by $\pi, v, u, N$ at the points of $\mathbb{Z} + \mathbb{Z}\pi + \mathbb{Z}v + \mathbb{Z}u$. In addition $e^{i\pi} = -1$. Nothing else.
- **Method.** One row for each family: the exact hypothesis of the theorem; the part H supplies and the part that is missing; whether the conclusion is a lower bound on a transcendence degree, a linear dependence of exponents, an algebraic relation among $\pi, \ell, v, u$, or a property of $N$; the verdict at M1($N$), at $t_{10}$, at base 2 and at base 3; the height-2 transplant.
  1. Gelfond–Schneider and Schneider–Lang through the group law.
  2. The six exponentials theorem and the proved cases of five and four exponentials.
  3. Integer-valued entire functions (Pólya, Gelfond, Buck).
  4. Rationality criteria for power series with integer coefficients (Fatou, Pólya–Carlson, Borel–Dwork).
  5. Theorems of Pisot type on the distance from $\lambda\alpha^n$ to the integers.
  6. Skolem–Mahler–Lech and the Hadamard quotient theorem.
  7. Proved cases of unlikely intersections in powers of the multiplicative group (Bombieri–Masser–Zannier, Habegger, Pila–Zannier counting).
  8. Ax–Schanuel and its uniform corollaries.
  9. Gelfond's criterion in one variable, and Philippon's criterion in several: can very small values force an exact relation at this point?
  10. Arithmetic holonomy bounds (Calegari, Dimitrov, Tang).
  11. Bays–Kirby–Wilkie on exponentially transcendental powers.
  12. Roy's criterion (2001). State it from the primary source if it can be reached, otherwise from a named secondary source, and mark which. Say what `ROY_2001_EVALUATION.md` and log entry 15 got wrong, if anything, and whether the corrected statement changes the verdict. Do not compute exponent regions.
  13. The object named in L10 §5, route 2: a function $\Psi$ that takes values in a class with a proved separation bound at every integer, with a proof, not by evaluation, that $0 < \lvert\Psi({}^4\pi)\rvert$ is below that bound. Is any candidate $\Psi$ known since Round 7?
- **A question to answer in one paragraph.** Every theorem above turns "too little transcendence" into a linear dependence of exponents. Is there any proved theorem, in any setting, that turns one coincidence into a further algebraic relation with linearly independent exponents? Name it, or say that none was found and where you looked.
- **Deliverable.** `report.md`: the table; then a candidate (the theorem, how H feeds it, a first lemma, and its truth value at M1($N$) and at $t_{10}$), or a written kill.
- **Pass (a find).** A row in which H supplies the whole hypothesis and the conclusion has shape (SR), (SR+) or (SN). Type F1. Apply the anti-restatement clause and the transplant test.
- **Kill.** No such row. State the one reason common to the rows, and name any exception.
- **Time box.** 2.5 hours.

### Order `one-point`

- **Worker, output and rules.** Claude Opus 5.5. Write only in `pitower/curriculum_memory/round9/move1/one-point/`; the main file is `report.md` there. No Lean, no git command, no subagent. The rules and every definition are in the first input file.
- **Goal.** Decide whether any known mechanism makes the single coupled point $i\pi \mapsto -1$ count for a full unit of transcendence degree in the configuration that H creates.
- **Inputs.**
  - `pitower/curriculum_memory/round9/fable/scratch/move1_definitions.md` (the definitions file; read first).
  - `pitower/curriculum_memory/round9/opus/move1_strategy.md`, Part A.3 only.
  - `pitower/curriculum_memory/obstruction_log.jsonl`, entries 14, 24, 27, 36, 42 and 61 (one JSON object per line; the entry number is the line number).
  - `pitower/curriculum_memory/ROUND7_CRUX_BRIEF.md` §4.2 and §5.
  - Earlier kills to cite and not to redo: the bullet "Separators killed in writing" in the section "Ideas Tried" of `pitower/curriculum_memory/ROUND8_DISCOVERY_REPORT.md`; `pitower/curriculum_memory/round8_swarm/wave3/w3_a5_basis_buium_khovanskii_probe.py` (modular forms at $q = \pi^{-\pi}$); `pitower/curriculum_memory/round8_swarm/wave4/w4_a4_siegel_efunc_lambertw_probe.py`.
  - `pitower/formal_lean/PiTower/Verified/IteratedExpGrowthWall.lean`: the statements of `log_gain_cap` (line 697) and `towerU_growth_wall` (line 820).
- **The configuration.** Under H the module $M = \mathbb{Z} + \mathbb{Z}\pi + \mathbb{Z}v + \mathbb{Z}u$ lies in $K = \mathbb{Q}(\pi, v, u)$, and $\pi^M \subset K^\times$. The same closed shape holds exactly at every super-root $t_N$ and at base 2. What $\pi$ adds is one more point: $e^{i\pi} = -1$. M1 has that point too.
- **Task 1.** List the proved theorems in which one exact point gives a full unit: Hermite–Lindemann, Lindemann–Weierstrass, Gelfond–Schneider for $e^\pi$, Siegel–Shidlovskii, Nesterenko at one $q$ (including $q = \pi^{-\pi}$, which is $e^{2\pi i\tau}$ at $\tau = i\log\pi/2$), Chudnovsky for $\Gamma(1/4)$, and any other. For each, state the hypothesis that makes the point count: an algebraic point, an algebraic ratio of exponents, complex multiplication, a differential system with arithmetic coefficients.
- **Task 2.** For each, test whether the coupled point of the tower can meet that hypothesis in some chart. Example: in $z = e^{ix}$ the point becomes $z = -1$, which is algebraic; count the cost of infinite order there with the two Lean statements. The chart $q = \pi^{-\pi}$, where Nesterenko's theorem gives three independent numbers among $q, E_2(q), E_4(q), E_6(q)$, was killed in Round 8 (Wave 3, and log entry 14): cite it, and reopen it only if you find a relation between those Eisenstein values and the tower.
- **Task 3.** The defect gap. (SR+) says that at $\pi$ a tower configuration of defect exactly 1 cannot occur. Is any theorem known, for numbers, for functions, or in the elliptic, modular or $p$-adic settings, that excludes defect exactly 1 for a configuration whose exponents are linearly independent and not algebraic multiples of each other? State the height-2 transplant of any candidate: would it prove (SR$_2$), or the transcendence of $\log\pi$?
- **Deliverable.** `report.md`: one row per theorem, then a lead or a written kill.
- **Pass (a lead).** A chart and an arithmetic function of finite order in which the coupled point meets the hypothesis and the tower values are controlled. Write it as one page with a first lemma, its truth value in M1($N$), at $t_{10}$ and under $E_{(\alpha)}$, and the transplant test. Type F1 or F2.
- **Kill.** For each theorem, the hypothesis that fails.
- **Time box.** 2.5 hours.

## 4. Stop rule

**The move is dead if all four hold.**

1. `breaker`: Proposition W stands in its scope, the controls behave, and no statement of another shape is found.
2. `literature`: no row of type F1 or F2.
3. `second-fact`: a written kill.
4. `one-point`: a written kill.

Then the bridge route, (SR) with (SR+) and (SN), is closed for this round. The coordinator records one obstruction-log entry, with the reason the audits give, and the dated line "frontier unchanged". Proposition W goes into the graveyard as the reason the card format returns nothing for statements about the tower values. If the coordinator records Proposition W or the bridge kill as a new `barrier` row, `CLAUDE.md` §6.6 requires a stop/go review (§6.7) before more compute is spent; otherwise the review falls at the round end. That is a rule of the playbook, not a recommendation of this file.

**Results that change the move.**

- **A find (F1, F2 or F3).** Fable writes it as one card. It is tested on the height-3 scale model and at bases 2 and 3, and a breaker of another model family attacks it. Only after that is it called a first lemma, and only then is Lean allowed for it.
- **A relation at a far super-root that survives 1200 digits.** Stop and report. The analogue of (SR) would then be true at a real super-root, and the route would need a real-analytic reading.
- **Proposition W refuted.** The counterexample statement is examined as a candidate first lemma.
- **A failed control.** The affected result is void and that task is rerun.
- **A partial hit** (a theorem that supplies part of a hypothesis). It is the input of the next move, below.

**The next move if this one dies.** Fable reads the four reports and sets Move 2. My default for it is below. It is not another blind generation of lenses: three rounds of them, and now Proposition W and Line 2, give the reason they return nothing. It is also not a pause and not another problem; the owner has ruled on both.

1. **With a partial hit:** one constrained generation of at most 6 hours, as in the Fable memo, Part D. A card is read only if its first lemma has shape (SR), (SR+) or (SN) and names the proved theorem that produces the second fact. The breaker uses bases 2 and 3, $t_{10}$ and the height-3 scale model.
2. **With no partial hit:** one order of at most 3 hours, in place of a generation: an Opus worker drafts, and Fable revises, a statement of the bridge problem for an outside reader. `pitower/ADMISSION.md` says that no outside referee is arranged and that the owner names the reader. In the files I searched (`STRATEGY.md`, `ADMISSION.md`, both park memos, the Round 9 briefs) an outside reader appears only as the first reader of a survivor; I found no record that a question was put to one, or that the owner declined it. The document would be two pages: (SR) and (SR+); M1 and $E_{(\alpha)}$ as the two things a proof must fail in; Proposition W and Line 2's trichotomy; the height-2 form; and the question from order `second-fact`, whether any theorem turns one coincidence into a further relation with independent exponents. This is my recommendation, and the owner decides whether to send it. The project has run nine rounds on its own models; the kind of theorem the bridge needs is not in the record, and a specialist in transcendence or in exponential fields may know one. Work on the target continues while the document is out: Fable sets the following move from the four reports and from any partial hit the document's drafting turns up.
3. In both cases the last 4 hours before the limit stay with the report, the case for stopping, the gates and the sign-off.

**Clock.** By `date -u` the full text was written about 22 hours before `2026-12-08T00:33:50Z`. The four orders need 3 hours in parallel.

## 5. What I read and checked

- **Read in full:** the decider brief; the strategist brief; the three strategy memos; `round9/line2/candidates.md`; `round9/INDEX.md`; `purposes_round9.md`; `round9/briefs/round8_decoy_break_table.md`; lines 57 to 151 and the two model statements of `Round8Tet4WeakeningChain.lean` (lines 1826 to 1847 and 1991 to 2022).
- **Read in part:**
  - `ROUND8_PARK_MEMO.md`: the reasons and the re-entry triggers.
  - `ROUND8_DISCOVERY_REPORT.md`: "Ideas Tried", "Three Ways We Fooled Ourselves", the Claude case for stopping, and the Carbon case up to its section 3.
  - `round8_swarm/councils/wave12_r1_fable.md` §2, with long lines cut at about 1100 characters.
  - `obstruction_log.jsonl`: all 64 entry names; the constraint and detail fields of entries 4, 12, 14, 15, 27, 31, 32, 39, 41, 42, 54, 59 to 62 and 64, some truncated.
  - `round7_ideas/L10/genB_resurrection_L10.md`: §1.2 to §1.4, the start of §3.1, §3.4, §5.
  - `round7_ideas/L8/fable_kill_L8.md`: §2.1, §2.2, §4, §5.
  - The theorem names of `round8_swarm/wave3/w3_a3_tet4_int_consequences.lean`, and the header of `round8_swarm/wave38/w38_a1_analytic_bridges.lean` (it concerns $E$-functions and is unrelated to the bridge here).
- **Not read**, although the strategist brief lists them: `ROUND7_CRUX_BRIEF.md` and `purposes_round7.md` beyond their headings, and `STRATEGY.md` beyond a search. I relied on the three memos for their content.
- **Searches run** (grep over `pitower/curriculum_memory` and the round specs, with `round9/` excluded): "Roy"; "Ghidelli" and "Nguyen" (no hit anywhere, the round specs and `STRATEGY.md` included); "second relation", "algebraically dependent", "second fact", "analytic bridge"; "smooth", "S-unit"; "unlikely intersection", "Zilber–Pink", "Ax–Schanuel"; "full unit", "one point worth"; "by composition"; the forms of $E_{(\alpha)}$; "outside reader", "referee", "specialist" in `STRATEGY.md`, `ADMISSION.md`, the two park memos and the Round 9 briefs.
- **Paths.** Every input path named in the orders was checked to exist. The section numbers and Lean line numbers cited in the orders were checked with grep. For `ROUND7_CRUX_BRIEF.md` §4.2 and §5 and `purposes_round7.md` §13 I checked the headings only.
- **Not run:** no Lean, no gate, no numerical script, no literature search. Every attribution to the literature is from recall or from the repository's files. Proposition W was checked only by the argument written here.
- **Rules.** No git command. No subagent. Files written: this file and `round9/fable/scratch/move1_definitions.md`. A `find -newer` against a marker file, created when the skeleton was written and removed at the end, lists these two files and nothing else in the repository.
