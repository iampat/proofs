# Round 9, Move 2: decision (Claude Fable 5.2, strategist)

- **Written:** 2026-12-07; skeleton at 03:09Z, full text at 03:15Z, revised at 03:20Z, by `date -u` on this machine.
- **Distance:** unchanged. It is the Round 2 reduction.
- **Verdict:** no sub-problem passes A7 with a first lemma that can be tested in an hour. The move is limited to tests, kills and scouting, with no Lean.
- **The move:** test one claim, Proposition Q (a sentence with quantifiers that fails at the algebraic decoy is the bridge again, or a refutation of closedness in $\mathbb{C}$), and write the two-page question for an outside reader. Four orders in three stages, 10 worker-hours.
- **Evidence class:** every mathematical claim here is `LLM-audited (unrefereed)` unless a line names a kernel check or a certified computation.
- **Definitions for the workers:** `pitower/curriculum_memory/round9/fable/scratch/move2_definitions.md` (the addendum). It extends the Move 1 definitions file.

## 1. What Move 1 changed

- **Closed.** The bridge (SR), with (SR+) and (SN), as a route for this round. Thirteen theorem families, seventeen one-point theorems and the 2024 to 2026 literature hold no theorem that H feeds and that returns a second relation or a usable property of $N$. Proposition W stands: for quantifier-free statements about the tower values, a first lemma that is false in M1 is the bridge.
- **No partial hit**, in the sense of my Move 1 stop rule, so case 2 of Move 1 §4 applies: an outside-reader statement in place of a generation. The three candidates:
  - Gelfond's criterion and Roy 2013: the hypothesis is never met at a point $(\xi, e^\xi)$ (second-fact, row 9).
  - Massold's bound: true at $\pi$ whether or not H holds (literature, row 2a).
  - Beukers's lifting and Schneider on $j$: they need a linear differential system or the modular structure, at an algebraic point (second-fact §4).
- **New, and narrower than it looks.** M1 as built is not a decoy for sentences with quantifiers: it has no fixed point of $E$. The decoy for those has been in the record since Round 7. It is the Bays–Kirby model over the tower base, written $\mathbb{M}_N$ here (log entry 39; L8 §2.2; a clause-by-clause check in L8 Generation B §1.2, so the breaker's "base check unchecked" is out of date). $\mathbb{M}_N$ has the exact point $E(i\pi_K) = -1$, the standard kernel, and a solution of every system that closedness provides. The fixed-point sentence is true in it. The question left open is therefore: which sentences are false in $\mathbb{M}_N$.
- **Two facts that explain the plateau.** The algebraic data H supplies are those of $N$ and $-1$ (second-fact §0). No theorem excludes defect exactly 1 at a transcendental exponent, and one that did would prove $\log\pi$ transcendental (one-point §3).

## 2. The move

### 2.1 The change of strategy, in one sentence

Put Proposition Q under attack first, and if it survives Stage 1, stop testing statements against the decoys, because Propositions W and Q together then say that every statement of the exponential-field language that fails at the algebraic decoy, with or without quantifiers, is the bridge or a refutation of closedness in $\mathbb{C}$; in either case carry one precise question to people who work on the kind of theorem that is missing.

I do not have a strategy that makes a proof likely, and I will not dress one up. Nine rounds searched for a statement. What is missing is a method: a theorem that counts a transcendental exponent in full. Methods of that kind are not found by listing statements, and nothing in the record shows that the question was ever put to a specialist (Move 1 §4).

### 2.2 A7

- **No sub-problem passes A7 with a first lemma testable in an hour.**
- By its letter, A7 is now passed by "there is $z$ with $E(z) = z$": proved in $\mathbb{C}$, false in M1 and in M2. That sentence does not bear on ${}^4\pi$. So the letter of A7 is too weak for sentences with quantifiers.
- The reading I use: for such sentences, $\mathbb{M}_N$ replaces M1; the sentence must also fail under $E_{(\alpha)}$; and its proof must not run at $t_N$ (addendum §2). Under this reading nothing found so far passes.
- I do not edit Part I. The stricter reading is an item for the owner (§2.8).

### 2.3 The quantifier question (Q)

**Statement.** Is there a sentence of the exponential-field language, with any quantifiers, that is proved in $\mathbb{C}$, false in $\mathbb{M}_N$ for every $N \ge 2$, and a smaller step than the bridge?

**Proposed answer: no. Proposition Q** (`LLM-audited (unrefereed)`; full statement, proof sketch and open points in the addendum, §3). Fix $N \ge 2$ and suppose H. Then one of four things holds:

- **(a)** $\pi, \log\pi, \pi^\pi, {}^3\pi$ are algebraically dependent: the conclusion of (SR).
- **(b)** Some finite tuple has negative predimension over the tower span: (SR+).
- **(c)** $\mathbb{C}$ fails the closedness axiom over the tower base: some free and rotund system over the tower field has no solution of the required kind.
- **(d)** $(\mathbb{C}, \exp)$ with its tower is isomorphic to $\mathbb{M}_N$, and then no sentence separates them.

So under H, a sentence that is true in $\mathbb{C}$ and false in $\mathbb{M}_N$ forces (a), (b) or (c).

- **Reason.** If (a) fails, the complex tower base is a copy of the abstract one. $\mathbb{C}$ has the standard kernel, surjective $\exp$ and the countable closure property. If (b) and (c) fail as well, $\mathbb{C}$ satisfies the five axioms of Theorem 8.2 of Bays and Kirby, and their Theorem 1.7 says the model of cardinality continuum is unique.
- **Branch (c) is not a route, as far as I can see.** Analysis proves that solutions exist (Hadamard, and the closedness theorems listed in second-fact §4 and L8 rows 4 to 6). I know no method that proves a rotund system has no solution. If (b) fails, a solution independent over a strong base is generic by a predimension count (unchecked). The conjecture in the literature is that (c) is false.
- **What the quantifier observation adds.** In (b) the tuple may contain points that only analysis supplies: zeros of exponential polynomials over the tower field, fixed points of $\exp$ or of $z \mapsto \pi^z$. (SR+) as written in Move 1 already allowed any complex numbers, so this is a wider place to look and not a new shape. None of those points has a known algebraic coordinate, so the common reason of the second-fact audit applies to them unchanged.
- **Status.** A reduction, not a kill. It rests on the Round 7 audit and on three points not checked against the source: the root data of the base; strong against plain closedness in the uniqueness theorem; the countable closure property in relative form. Its positive control: with the standard base and no H, the argument must return the known statement that $\mathbb{C}_{\exp}$ is Zilber's field exactly when Schanuel's conjecture and closedness hold.
- **Bearing under A7.** (Q) is a test, not a lemma. Proposition Q is an implication from H, so no fact about $\mathbb{C}$ refutes it; only its derivation can fail. If the derivation holds, any proved sentence that is false in $\mathbb{M}_N$ gives "H implies (a), (b) or (c)": it attacks (P) through (SR+), and it would be the first lemma. If the derivation fails at a step, the sentences that the uniqueness theorem then does not control are the place to look.
- **Mechanism.** None. **First lemma.** None. In its place the orders use the definition of a find, G1 to G3, in the addendum §5.
- **Not new in its parts.** L8 Generation B §4 states one direction: every sentence that holds in $\mathbb{M}(F_{\mathrm{base}})$ is a decoy. The converse use of uniqueness, that a sentence which fails there must be (a), (b) or (c), I did not find. Searches over `pitower/curriculum_memory` outside `round9/`: "categoric" (4 files), "isomorphi" (10), "quasiminimal" (7), "Bays" (14); I read the hits in L8, L8 Generation B and log entry 39 only.

### 2.4 The analytic side: sentences that name the reals

- M1 and $\mathbb{M}_N$ have no real subfield and no topology. For a sentence of analysis there is no Lock 1 model, and "cannot be stated there" is not "false there".
- A sentence can fail under $E_{(\alpha)}$ just by stating the normalisation. Example: "$E(x) \ge 1 + x$ for every real $x$" is true for $\exp$ and false for $e^{\alpha x}$ with $\alpha \ne 1$. It costs nothing and proves nothing.
- Once normalisation and holomorphy are stated, the structure is $(\mathbb{C}, \exp, \mathbb{R})$ itself. The integers are definable in it and every $t_N$ is one of its points. A separating sentence is then a definable set of reals that contains $\pi$ and no $t_N$. Such a set exists exactly when the target is true. Logic gives no constraint there, and no help (L8 Generation B, row R2, says the same of topological uniqueness).
- So on the analytic side the decoys test proofs, not sentences. A proof must use four things together, and each has a test: the normalisation $E'(0) = 1$ ($E_{(\alpha)}$); holomorphy ($E_b$); the exact point $e^{i\pi} = -1$ (run the proof at $t_N$); the integrality of $N$ (run it at the real number $y = {}^4\pi$). Log entry 39 records the first three. Round 7's ordered models (Lock 2) are the decoys for proofs that use only first-order real axioms.
- The first two tests overlap. $E_{(\alpha)}$ changes the rate of $E$ on both axes and stays holomorphic; $E_b$ keeps the real exponential and changes only the rate on the imaginary axis. A proof that uses the exact rate on the imaginary axis (that $t \mapsto e^{it}$ has speed 1) fails at both. The breaker checks this on the known proof at height 1.
- **Answer to the brief's question.** Formally yes: the target and the bridge are such sentences. I know no such sentence that is a smaller step. The zero set of $e^{iz} + 1$ and the fixed-point set of $\exp$ do pin $\pi$ exactly, but joining either of them to the tower by an algebraic relation is branch (b) again, and joining them by size or position is a statement of analysis, to which the four tests apply.

### 2.5 Statements about $N$: rejected

- For every integer $N \ge 2$ there is a base $t_N$ and a structure $E_{(\pi/t_N)}$ with fourth tower $N$. So a proof of "H implies $N \in \mathcal{S}$" is a proof of the target for every $N \notin \mathcal{S}$, and it needs the same four ingredients (addendum §4, Proposition N).
- The arithmetic of $N$ helps only if a method reads it. Under H the top digits of $N$ can be computed and every residue of $N$ is out of reach (L10 Generation B §3.4, verdict "no mechanism"). The data H supplies about $N$ are the powers $N^r$, which every integer has.
- My Move 1 diagnosis named "arithmetic of $N$" as one of two possible second facts. Move 1 found no theorem that reads it, and I withdraw it as a direction. The breaker attacks this.

### 2.6 Considered and not funded

| Idea | Earlier record | Why not |
|---|---|---|
| Transplant to function fields (Carlitz module), where independence of logarithms is a theorem | L9 neighbour table F2a to F2c; L9 Generation B, S1; L12 Generation B, F3 | The tower analogue is open there too, and the Carlitz logarithm does not converge at the period. Bearing `none` |
| An integer-valued analytic quantity (zero count, index) whose formula contains $\pi^s$ at irrational $s$ | L8 §5 item 4; L8 Generation B, row R6 | Closed with a structural reason: indices carry $(2\pi i)^k$ with integer $k$ |
| Integer-valued entire functions and the critical type $\pi$ (Pólya, Carlson) | L3 kills; second-fact row 3 | H gives $N^z$, which exists without the tower |
| A new exactness theorem at rank 2, for $(1, i\pi)$ or $(i\pi, \log\pi)$, as a template for a method | L8 Generation B §4 item 1; L8 §5 item 2 | Open problems of long standing, and decoys under `CLAUDE.md` §6.3. See §2.8 item 4 |
| Neon's certified exponent comparison (Roy, Ghidelli) | Move 1 §2.7 | Nothing changed; second-fact row 12 corrected the record and kept the verdict |

### 2.7 Odds, stated once

Below 1 in 100 that this move produces a first lemma (a find G1, G2 or G3). I give no figure for a proof.

### 2.8 Items for the owner (no action taken here)

1. **A7.** Its letter is passed by a fixed-point sentence that does not bear (§2.2). Proposed reading: for sentences with quantifiers, $\mathbb{M}_N$ in place of M1, plus the two analytic tests.
2. **Part I §2 erratum** (M2 has defect at least 2): still pending.
3. **The outside statement.** The owner decides whether it is sent, and to whom. The orders only draft it.
4. **The decoy rule and method-building.** Every Schanuel-type inequality on a span that does not contain the tower tuple holds in $\mathbb{M}_N$. So §6.3 bars funding a new exactness theorem at lower rank, which is where a method of the missing kind would first show itself. I do not ask for a change in this round. I raise it because it bounds what any later round may do.
5. If the coordinator records Proposition Q as a `barrier` row, `CLAUDE.md` §6.6 calls for a stop/go review before more compute is spent. That is a rule of the playbook, not a recommendation of this file.

## 3. Work orders

**Common to all four orders.**

- Model: Claude Opus 5.5. No Lean in any order. No git command, not even a read-only one. No subagent.
- Each worker first reads `pitower/curriculum_memory/round9/fable/scratch/move1_definitions.md` and then `pitower/curriculum_memory/round9/fable/scratch/move2_definitions.md` (the addendum), except `referee`, which reads neither.
- Output folder: `pitower/curriculum_memory/round9/move2/<order-id>/`; main file `report.md`, written within the first 30 minutes and updated. Write nowhere else.
- Every report ends with the checks run and the checks not run. Unchecked mathematics is marked `LLM-audited (unrefereed)`. Plain language, no exclamation mark (write factorials in words), no superlatives.

| Stage | Order | Can find? | Time box | Starts |
|---|---|---|---|---|
| 1 | `quantifier` | yes (G1 to G3) | 3 h | at once |
| 1 | `breaker` | only by breaking the derivation of Proposition Q or the rulings of §1 and §2.5 | 2.5 h | at once, in parallel |
| 2 | `outside-statement` | no | 3 h | when both Stage 1 reports exist, or 3.5 hours after Stage 1 began, whichever comes first |
| 3 | `referee` | yes, by answering a question with a theorem | 1.5 h | when `statement.md` exists |

**Budget.** 10 worker-hours and about 7.5 hours of wall-clock time. If the coordinator must cut: drop Task 4 of `quantifier` and Task 5 of `breaker`. Do not drop `referee`. If a Stage 1 report is missing when Stage 2 starts, the statement presents Proposition Q as unverified and says so. After Stage 3, Fable revises the statement from the referee's numbered edits (about 30 minutes).

### Order `quantifier`

- **Worker, output and rules.** Claude Opus 5.5. Write only in `pitower/curriculum_memory/round9/move2/quantifier/`; the main file is `report.md` there. No Lean, no git command (not even a read-only one), no subagent. The other rules and every definition are in the two definitions files.
- **Goal.** Decide Proposition Q from the sources: its derivation stands, stands with a correction, or fails at a named step. Hunt for a find G1, G2 or G3.
- **Inputs.**
  - The two definitions files (read first), and §2.3 and §2.4 of `pitower/curriculum_memory/round9/fable/move2_decision.md`.
  - `pitower/curriculum_memory/round9/move1/breaker/report.md` §1.2 to §1.4.
  - `pitower/curriculum_memory/round7_ideas/L8/fable_kill_L8.md` §2.2 and §3 (rows 1 to 6).
  - `pitower/curriculum_memory/round7_ideas/L8/genB_resurrection_L8.md` §1 and §4.
  - `pitower/curriculum_memory/obstruction_log.jsonl`, line 39.
  - `pitower/curriculum_memory/EXPONENTIAL_FIELD_BARRIER.md` (the tower base).
  - `pitower/curriculum_memory/round9/move1/second-fact/report.md` §4 (the paragraph on existence theorems).
  - External, to fetch; this order needs web access. M. Bays and J. Kirby, "Pseudo-exponential maps, variants, and quasiminimality", arXiv:1512.04262v3: the TeX source, Theorems 1.5 to 1.7 and 8.2, and §9.2. B. Zilber, "Pseudo-exponentiation on algebraically closed fields of characteristic zero" (2005), for the countable closure property of $\mathbb{C}$. If a source cannot be reached, say so and mark the step as not checked.
- **Task 1, the proof (about 75 minutes).** Quote Theorems 1.7 and 8.2 with their locations. Check the four steps of the proof sketch in the addendum §3. Settle its three open points. Run the positive control (standard base, no H). Give a corrected statement if one is needed.
- **Task 2, branch (c) (about 30 minutes).** List the proved closedness results for $\mathbb{C}$ and say of each whether it holds in $\mathbb{M}_N$. Search for a proved statement that a named exponential-polynomial system has no solution in $\mathbb{C}$ for a reason that algebra does not give. That would be a find G3.
- **Task 3, the hunt (about 45 minutes).** For each sentence below give the five truth values of the reading rule (addendum §2), with a reason for each, and say whether it bears.
  1. Every fixed point of $E$ is algebraically independent of the tower values.
  2. Two named exponential polynomials over the tower field with a common zero (the shape of Shapiro's conjecture), in a form that H would affect.
  3. A counting sentence with the quantifier "there are uncountably many".
  4. "There is an automorphism of order 2 that fixes $p$ and $\lambda$ and sends $i$ to $-i$."
  5. Two sentences of your own choice about the zero set of $E(ip z) + 1$ or about the kernel.
  6. Two sentences of $L^+$ of your own choice that use H in their proof.
- **Task 4, dated sources, 2024-01 to 2026-12 (about 30 minutes).** The status of Zilber's closedness and quasiminimality conjectures for $\mathbb{C}_{\exp}$. Any paper that compares $\mathbb{C}_{\exp}$ with a model over a base that carries a failure of Schanuel's inequality, or that proves $\mathbb{C}_{\exp}$ not isomorphic to such a model. Give authors, title, identifier, date, the statement quoted with its location, and "full text" or "abstract only".
- **Deliverable.** `report.md`: at the top one of `STANDS`, `STANDS WITH CORRECTION` (with the corrected statement) or `DERIVATION FAILS AT STEP k` (naming the step and the sentences that the uniqueness theorem then does not control); the table of Task 3; the sources opened; one draft line for `obstruction_log.jsonl`.
- **Pass (a find).** A sentence or theorem of type G1, G2 or G3 with its source opened, after the anti-restatement clause and the transplant test. Put it at the top. A proved sentence that is false in $\mathbb{M}_N$ is a find, not a refutation of Proposition Q: do not discard it.
- **Kill.** The derivation of Proposition Q stands, with or without a correction, and there is no find. Write one line: "under H, a sentence of the exponential-field language that fails in the Bays–Kirby model over the tower base is the bridge or a refutation of closedness in $\mathbb{C}$; none was found proved", with the date.
- **Time box.** 3 hours.

### Order `breaker`

- **Worker, output and rules.** Claude Opus 5.5. Write only in `pitower/curriculum_memory/round9/move2/breaker/`; the main file is `report.md` there. No Lean, no git command (not even a read-only one), no subagent. The other rules and every definition are in the two definitions files.
- **Goal.** Break the new claims of this file: Proposition Q, the claim that branch (c) is no route, the four tests of §2.4, Proposition N, and the ruling "no partial hit".
- **Inputs.**
  - The two definitions files (read first), and §1 and §2 of `pitower/curriculum_memory/round9/fable/move2_decision.md`.
  - `pitower/curriculum_memory/round9/move1/breaker/report.md` (all), and the Lean lines it cites for M1.
  - `pitower/curriculum_memory/round7_ideas/L8/genB_resurrection_L8.md` §1.3 and §3.1.
  - `pitower/curriculum_memory/round7_ideas/L10/genB_resurrection_L10.md` §3.4.
  - `pitower/curriculum_memory/round9/move1/second-fact/report.md` §0, row 9 and §4.
  - `pitower/curriculum_memory/ROUND7_CRUX_BRIEF.md` §4.1, item 3 (the ordered models, Lock 2).
- **Task 1, Proposition Q on paper (about 50 minutes).** Attack each step. In particular:
  - Does the failure of (a) give an isomorphism of bases, with $i$ and the root data? Could the complex base differ from $F_N$ in a way H does not exclude?
  - Is "a finite-dimensional $V \supseteq V_4$ with $\delta(V) < \delta(V_4)$" the right form of "the base is not strong"?
  - Is it true that, if (b) fails, branch (c) means "no solution at all"?
  - Write down one candidate system whose solvability in $\mathbb{C}$ under H you would question before the others, and say why it is or is not in doubt.
- **Task 2, the truth table (about 30 minutes).** Five truth values and a reason for each sentence: "there is $z$ with $E(z) = z$"; "there is a fixed point of $E$ algebraic over the tower field"; "every $z$ with $E(z) = 1$ is an integer multiple of $2ip$"; "$E(x) \ge 1 + x$ for every real $x$"; "$E$ maps the reals onto the positive reals and is increasing"; "the set of fixed points of $E$ is infinite". Say which of them bear, and at which decoy each one dies.
- **Task 3, the analytic side (about 30 minutes).** Attack §2.4. Try to build a structure that satisfies $\tau_N$, the normalisation and holomorphy in some first-order form. State which axioms of analysis it lacks. Decide whether the four tests are independent of each other: for each, name an argument that passes the other three and fails it.
- **Task 4, positive control (about 20 minutes).** Height 1: the proof that $\pi$ is not an integer (Lindemann, or Niven's proof of irrationality). Show where it uses each ingredient of §2.4 (at height 1 there is no tower, so the rate on the imaginary axis, the exact point and integrality), and that it does not run under $E_{(\alpha)}$, under $E_b$, at a non-zero real number that is not a multiple of $\pi$, or with a non-integer in place of the integer. If the known proof runs at one of these, §2.4 is wrong.
- **Task 5, the rulings (about 20 minutes).** Try to feed Gelfond's criterion or Roy 2013 with H plus the kernel point. Try to derive from H any property of $N$ that some integer lacks. Controls: at bases 2 and 3 nothing false may follow.
- **Deliverable.** `report.md` with one verdict (`KILLED`, `WOUNDED` or `ALIVE`) for each of the five claims in the goal, the truth table, and any counterexample at the top.
- **Pass (the move stands).** No claim is `KILLED`.
- **Kill or change.** Put any of these at the top: the derivation of Proposition Q fails at a named step; a system for branch (c) with a real argument that it has no solution; a known proof that passes a test without the ingredient; a property of $N$ derived from H.
- **Time box.** 2.5 hours.

### Order `outside-statement`

- **Worker, output and rules.** Claude Opus 5.5. Write only in `pitower/curriculum_memory/round9/move2/outside-statement/`; the files are `statement.md` and `report.md` there. No Lean, no git command (not even a read-only one), no subagent. The other rules and every definition are in the two definitions files.
- **Goal.** Draft a statement of at most two pages that a professional in transcendence theory or in the model theory of exponential fields can read and answer without the repository. It states the bridge and the quantifier question. It is a draft: the owner decides whether it is sent, and to whom.
- **Inputs.**
  - The two definitions files (read first), and all of `pitower/curriculum_memory/round9/fable/move2_decision.md`.
  - `pitower/purposes_round9.md` §1 to §3 (the target, the distance, the crux), for exact statements.
  - The Stage 1 reports: `pitower/curriculum_memory/round9/move2/quantifier/report.md` and `pitower/curriculum_memory/round9/move2/breaker/report.md`. Use the corrected form of Proposition Q if there is one. If its derivation failed at a step, state it as a question and say which step is open. If a Stage 1 report does not exist yet, present Proposition Q as unverified and say so.
  - `pitower/curriculum_memory/round9/move1/second-fact/report.md` §0 and §4; `pitower/curriculum_memory/round9/move1/one-point/report.md` §0 and §3; `pitower/curriculum_memory/round9/move1/literature/report.md`, the top section.
  - `pitower/curriculum_memory/round7_ideas/L8/genB_resurrection_L8.md` §1 and §4.
  - `pitower/curriculum_memory/ROUND8_DISCOVERY_REPORT.md`, the section "O5 Claims Ledger", to find which statements are checked by the Lean kernel.
- **Content, in this order.**
  1. The problem, in three lines: ${}^4\pi$ is not an integer; the known reduction to Schanuel's inequality at one 5-tuple.
  2. The bridge: if ${}^4\pi = N$ then $\pi, \log\pi, \pi^\pi, {}^3\pi$ are algebraically dependent. Why nothing smaller can be a first step (Proposition W, stated with the free model, in standard terms). Its form at height 2, and what a proof would give on the way ($\log\pi$ transcendental; $e$ and $\pi$ independent).
  3. The quantifier question: Proposition Q in standard terms, with the Bays–Kirby model over a base that carries the failure.
  4. The two analytic constraints: the rescaled exponential $e^{\alpha z}$, and the fourth super-roots of integers.
  5. At most four numbered questions. They must include:
     - Is a theorem known, in any setting, that turns one algebraic value of $\exp$ at a point with transcendental coordinates into a second algebraic relation, with linearly independent exponents?
     - Is Proposition Q correct, and is it known? Is any property of $\mathbb{C}_{\exp}$ proved that fails in a Bays–Kirby model over a base with a failure of Schanuel's inequality?
     - Is a defect-0 statement known at rank 2 with the exponent $i\pi$, outside the modular family of Nesterenko?
  6. References, checked to exist.
- **Rules for the text.**
  - Standard notation and no repository vocabulary: no "Lock", "M1", "decoy", "card", "A7", "move", "round", no file names.
  - Each claim carries one of two marks in plain words: "checked by the Lean kernel", or "checked only by language models, not refereed". Say in one line that the text was prepared with language models.
  - No names, no email address and no personal details of anyone on the project. No claim of novelty.
  - No exclamation mark, no superlatives.
- **Deliverable.** `statement.md` (at most 1,000 words before the references), and `report.md` with a table: each claim of the statement, its source file and section, its evidence class, and anything left out on purpose.
- **Pass.** Every claim of `statement.md` is in the table with a source, and the text meets the rules.
- **Fail.** A claim without a source, a claim stated above its evidence class, or more than two pages.
- **Time box.** 3 hours.

### Order `referee`

- **Worker, output and rules.** Claude Opus 5.5, fresh context. Write only in `pitower/curriculum_memory/round9/move2/referee/`; the main file is `report.md` there, written within the first 30 minutes and updated. No Lean, no git command (not even a read-only one), no subagent. Plain language, no exclamation mark, no superlatives. Mark unchecked mathematics `LLM-audited (unrefereed)`. End with the checks run and the checks not run.
- **Goal.** Read the statement as its intended reader would, with nothing else, and try to answer it.
- **Inputs.** Only `pitower/curriculum_memory/round9/move2/outside-statement/statement.md`. Do not open any other file of the repository. Web access is allowed, to check references and to look for theorems.
- **Task 1.** Restate the problem and each question in your own words, in ten lines. If you cannot, say which sentence stops you.
- **Task 2.** For each mathematical claim: correct, wrong, or unclear, with a reason. Check each reference exists and says what is claimed.
- **Task 3.** Try to answer each question with a known theorem. Give the source, and say whether you opened it. Say plainly if you find none.
- **Task 4.** List what a specialist would object to: non-standard terms, missing hypotheses, a statement that is folklore and should be cited, anything that reads as a claim of novelty.
- **Deliverable.** `report.md` with the verdict `SEND-READY` or `REVISE`, and numbered edits.
- **Pass.** `SEND-READY`, or `REVISE` with edits that do not change the mathematics.
- **Kill or change.** A wrong claim: the statement goes back with the error at the top. A theorem that answers a question: it is put at the top and is tested as a find.
- **Time box.** 1.5 hours.

## 4. Stop rule

**The search part of the move is dead if all three hold.**

1. `quantifier`: the derivation of Proposition Q stands, with or without a correction, and there is no find.
2. `breaker`: no claim is `KILLED`.
3. `referee`: no theorem that answers a question.

Then the coordinator records one obstruction-log line: under H, a sentence of the exponential-field language that fails in $\mathbb{M}_N$ is the bridge or a refutation of closedness in $\mathbb{C}$, and none was found proved; the Lock 1 decoy for such sentences is $\mathbb{M}_N$ and not M1; on the analytic side the decoys test proofs. The inside search over statements ends for this round. The statement for the outside reader is the product of the move. The last 4 hours before the limit stay with the report, the case for stopping, the gates and the sign-off, as in Move 1.

**Results that change the move.**

- **A find (G1, G2 or G3).** Fable writes it as one card. It is tested on the height-3 scale model and at bases 2 and 3, and a breaker of another model family attacks it. Only then is it called a first lemma, and only then is Lean allowed for it.
- **The derivation of Proposition Q fails at a step.** The sentences that the uniqueness theorem then does not control are named, and one more order of at most 3 hours hunts among them for a sentence proved in $\mathbb{C}$ and false in $\mathbb{M}_N$, under the same tests.
- **A known proof passes one of the four tests without its ingredient** (`breaker`, Task 4). Then §2.4 is wrong, and the analytic side is reopened with the corrected list.
- **A failed control.** The affected result is void and that task is rerun.

**What would justify asking the owner for more rounds after `2026-12-08T04:33:50Z`.** Any one of these:

1. A find that survives the breaker and the transplant tests. Under `CLAUDE.md` §6.11 it is a mechanism, and grounds for asking for one more round.
2. A written reply from an outside reader that names a theorem, a method, or a reformulation with a first lemma that passes the tests of the addendum §2. Waiting for it costs no compute.
3. A failure of the derivation of Proposition Q that leaves a named class of sentences outside the uniqueness theorem, with at least one member proved in $\mathbb{C}$ and false in $\mathbb{M}_N$.
4. A dated primary source for a new defect-0 theorem at a transcendental exponent outside the modular family.

**What would not.** Proposition Q confirmed (a closure, not movement); a finished statement that has not been answered; further audits of the kind already run. If none of items 1 to 4 occurs, this move gives no ground for the request, and the round report should say so in those words. What follows is the owner's decision; this file makes no recommendation on it.

**Clock.** By `date -u` this text was written about 21 hours before `2026-12-08T00:33:50Z`. The three stages need about 7.5 hours.

## 5. What I read and checked

- **Read in full:** the Move 2 brief; my Move 1 decision; `round9/INDEX.md`; `round9/move1/breaker/report.md`; `round9/fable/scratch/move1_definitions.md`.
- **Read in part:**
  - `round9/move1/second-fact/report.md`: §0, §1, the table, §3, §4. Not the row-by-row sections.
  - `round9/move1/one-point/report.md`: §0, the table of §1 (rows 1 to 17), §3. Not §2 and §4.
  - `round9/move1/literature/report.md`: the top section and rows 1a to 2a.
  - `round9/line2/candidates.md`: §3 and §4.
  - `round7_ideas/L8/fable_kill_L8.md`: §1, §2, §4, §5.
  - `round7_ideas/L8/genB_resurrection_L8.md`: §1.2, the start of §1.3, §3.2, §4, §5, with long lines cut.
  - `round7_ideas/L10/genB_resurrection_L10.md`: §3.4, §3.5, §4, §5.
  - `obstruction_log.jsonl`: line 39.
  - `purposes_round9.md`: §2 and the table rows A6 to A8.
- **Not read:** the Bays–Kirby paper or any other outside source; the Lean files; `ROUND7_CRUX_BRIEF.md` beyond one grep hit; the L9 and L12 files beyond the grep lines quoted in §2.6.
- **Searches run** (grep, case-insensitive, over `pitower/curriculum_memory`, `STRATEGY.md` and the round specs, with `round9/` excluded; the number is the count of files): "Carlitz" 6, "Drinfeld" 0, "Papanikolas" 6, "function field" 5, "t-motive" 0, "quasiminimal" 7, "Bays" 14, "categoric" 4, "isomorphi" 10, "exponentially-algebraically closed" or "EAC" 6, "fixed point" 25, "Hadamard fact" 4, "quantifier" 11, "outside reader" 9, "Carlson" 9, "E'(0)" 10, "holomorph" 42. I opened only the hits named in this file.
- **Paths.** Every input path named in the orders was checked to exist. Section numbers were checked with grep for the Move 1 reports, both L8 files, L10 Generation B and `purposes_round9.md`. For `ROUND7_CRUX_BRIEF.md` §4.1 item 3 and the heading "O5 Claims Ledger" of `ROUND8_DISCOVERY_REPORT.md` I checked the heading only.
- **Not run:** no Lean, no gate, no numerical script, no literature search. Every attribution to the literature is from recall or from the repository's files. Proposition Q was checked only by the argument written in the addendum.
- **Rules.** No git command. No subagent. Files written: this file and `round9/fable/scratch/move2_definitions.md`. A `find -newer` against a marker file, created before the skeleton and removed at the end, lists these two files and nothing else in the repository.
