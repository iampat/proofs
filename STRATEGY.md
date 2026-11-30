# Strategy: what two days on PiTower taught us, and how we spend the next one

**Date:** 2026-11-29. **Written by:** Claude Fable 5.2, at the owner's request.

This file gives the plan and the reasons. The rules that bind agents are in [`CLAUDE.md`](CLAUDE.md) §6. The working specification for the next round is [`pitower/purposes_round7.md`](pitower/purposes_round7.md). Where they differ, `CLAUDE.md` wins.

---

## 1. Decision

- **The problem stays the same.** The owner decided on 2026-11-29: the only problem is ${}^4\pi = \pi^{\pi^{\pi^\pi}} \notin \mathbb{Z}$, and the next 24 hours are one more round on it (Round 7).
- **For the record,** I recommended a different problem. The owner decided otherwise, and this plan is built to give the same problem its best attempt.
- **The method changes, not the target.** Rounds 4 to 6 built verified mathematics around the problem. Round 7 builds nothing until an idea has survived every test. It is a search for one new idea, run as a tournament.
- **Expectation, stated once.** No known method reaches this target, and the round will most likely end without one. It is designed so that a real idea within reach of these models is not missed, and so that a negative result is complete, cheap and never repeated.

## 2. Where the problem stands

1. **There are only two kinds of proof.** A computation that reaches the units digit, or an argument that uses an exact property of $\pi$. Some real number $t$ with ${}^4 t$ an integer agrees with $\pi$ to more than $6.6 \times 10^{17}$ digits, so any argument that works to finite precision works for $t$ too.
2. **The computation exists but is out of reach.** If the statement is true, computing ${}^4\pi$ to about $2.2 \times 10^{18}$ bits proves it. That is about two thousand times the record for digits of $\pi$ noted in our Round 3 sweep.
3. **The structural frontier for base $\pi$ is at height 1.** Nothing digit-free is known about any single tower of $\pi$ of height 2 or more, not even that $\pi^\pi$ is not an integer. Numerics reach height 3. The target is at height 4.
4. **We know what a proof must use.** The barriers of Rounds 3 to 6 are machine-checked, and they turn into four tests that every idea must pass:

| A proof must | Because |
|---|---|
| use analysis (an estimate, a limit, a size), not only algebra | countable exponential fields satisfy all the algebra and contain a $\pi$ whose fourth tower is an integer |
| use an exact property of $\pi$, in practice $e^{i\pi} = -1$, at full precision | the super-roots and the ordered models satisfy everything else |
| not need finite growth order, linear differential equations or Mahler equations | the tower functions have none of these |
| not be an argument inside a commutative algebraic group with algebraic tangent data | proved insufficient in every dimension |

## 3. The next 24 hours: Round 7

| Hours | Phase | Who | Output | Gate |
|---|---|---|---|---|
| 0 to 2 | **Brief.** One document: the target in eight equivalent forms, the tests, and every mechanism that Rounds 3 to 6 killed, with the reason. Calibrate the breakers. | Neon writes; Argon fetches sources; Fable reviews once | Crux brief; the log of dead ideas brought up to date | |
| 2 to 8 | **Generation A.** One thinker per lens (§4), blind to the others. | Fable (2 lenses), Neon (4), Opus (3), Carbon (3) | From every lens: idea cards, or a written kill of the lens | |
| 8 to 11 | **Breaking.** Every card is attacked by a model of the other family. | Neon and Opus first; Fable for cards still alive | A verdict per card: killed, wounded or alive | **Checkpoint 1 at hour 11** |
| 11 to 17 | **Deepening, and generation B.** First lemmas of live cards. A second generation from recombined and repaired cards. | Fable on live cards; the others rotate lenses | Lemma results; new cards | |
| 17 to 20 | **Breaking B.** | As in the first breaking | Verdicts | **Checkpoint 2 at hour 20.** No live card: nothing is formalised |
| 20 to 22 | **Formalise** the first lemma of any survivor. | Fable | Dossier | |
| 22 to 24 | **Round end.** | Opus and Carbon, in fresh contexts, write the case for stopping | Distance before and after, every card with its verdict, a 15-line owner brief | Owner: extend by one round, or park |

- **Two owner decisions start the clock:** how much Fable quota the round may use, and go.
- **Only one thing moves the distance:** a kernel-checked weakening of the reduction from Round 2, or the target itself (§8.2).
- **A survivor is a card that passes every test and whose first lemma is proved.** It does not move the distance. It is the one ground for asking for another round, after an outside reader has seen it.
- **No library work.** No module is added unless it is the first lemma of a survivor.

## 4. How the round thinks

### 4.1 Lenses

Each thinker gets one lens: one kind of proof. Lenses 2, 3, 4 and 7 do not appear anywhere in the documents of Rounds 1 to 6. The others extend something earlier: lens 1 the Round 3 cost analysis, lenses 5 and 11 the Round 5 audit of the tower functions, lens 6 the continued fractions computed in Rounds 2 and 6, lens 8 the question Round 6 asked. The full table, with the first test for each, is in `pitower/purposes_round7.md` §7.

| # | Lens | The question |
|---|---|---|
| 1 | Computation and proof length | The statement is semi-decidable: if true, a finite computation proves it. Is any proof shorter? Exactly which bits of $\pi$ does the answer depend on? |
| 2 | Integer companion | $e^{\pi\sqrt{163}}$ and powers of Pisot numbers are shown not to be integers without computing digits, through an integer-valued companion. Is there one for towers? |
| 3 | Integer-valued functions | If ${}^4\pi = N$, then $\pi^z$ takes values in $\mathbb{Z}[\pi]$ on $\mathbb{N} + {}^3\pi\,\mathbb{N}$. Does a growth theorem of Pólya type forbid that? |
| 4 | Iteration theory | The tower is an orbit of $y \mapsto \pi^y$. Does iteration theory constrain which orbit points are integers? |
| 5 | Trees and the arithmetic point | In the variable $s = \log x$, $s \cdot {}^4x$ is the exponential generating function of labelled rooted trees of height at most 4, so the towers have integer coefficients at $x = 1$. Can that arithmetic be used? |
| 6 | Expansions | In binary the question is about two bits at depth $2.2 \times 10^{18}$ of one explicit number. What is provable about such expansions? |
| 7 | Zero recognition | Is there an unconditional zero test for a class of exponential-logarithmic constants that contains ${}^4\pi - N$? |
| 8 | What the complex field has and the models lack | Which theorems about the complex exponential field are unconditional, false in the barrier models, and strong enough? |
| 9 | Neighbour morphing | Change base, height or field one step at a time. Where exactly do proofs appear and disappear? |
| 10 | Hypothesis mining | Assume the integer exists. What is the most surprising consequence? |
| 11 | Inside the toolbox, with a named new ingredient | An auxiliary construction that escapes the dead ones for a stated reason. |
| 12 | Wild card | Anything else that produces a first lemma. |

### 4.2 The idea card

Every idea is one page with eight fields: the claim; the object that must exist; why it is not on the stop-list; how it passes the four tests of §2; what it says at the controls; a first lemma; the next two steps; its weakest point in the author's words.

The first lemma must be the separating step: a statement that is false at a named decoy, and testable in an hour. A lemma that is also true at the decoys proves nothing about the target. This is the rule that Rounds 4 to 6 lacked.

### 4.3 Controls

- **Negative controls.** ${}^4 2 = 65536$ and ${}^4 3 = 3^{3^{27}}$ are integers. An argument that "proves" they are not is wrong. So is one that still works at a super-root.
- **Positive controls.** ${}^3\pi$ and ${}^4 e$ are computable. An argument that contradicts their digits is wrong.
- **The barrier models as an oracle.** A statement that can be written in the language of exponential fields is tested in the models first. This is what the 112 modules are for now.

### 4.4 Ways of producing ideas

1. **One lens each, then rotate.** In generation B every thinker takes a lens it did not have, including the one it rates lowest.
2. **Inversion.** Assume the integer exists and describe it.
3. **Morphing.** Change one feature of the problem at a time.
4. **Transfer.** Ask where the missing ingredient is already a theorem, and what made it provable there.
5. **Recombination.** Cross two wounded cards from different lenses.
6. **Resurrection.** For each dead card, state the smallest change that would make it live.

## 5. Verdict on Rounds 1 to 6

- **Are we close? No.** The weakest hypotheses we have reduced the target to were proved in the first two hours, and I found no later theorem that weakens them (§8.2).
- **Were we fooling ourselves? Partly, from Round 4 on.** Every theorem in `Verified/` is kernel-checked; that part held. What went wrong is that we kept producing verified mathematics that could not bear on the target, and reported it as progress toward the target.
- **The failure was latency, not dishonesty.** The stop signal arrived in Round 3. We acted on it in Round 6, 21 hours and 91 modules later.
- **The smaller cousins sit behind the same lock.** Round 6 showed that $\pi^\pi \notin \mathbb{Q}$ and ${}^4(22/7) \notin \mathbb{Z}$ need the same kind of missing statement.
- **The engine is real.** It formalizes known mathematics quickly and finds barriers. It has not yet produced new mathematics.
- **The earlier work was thorough, and scattered.** Rounds 5 and 6 already killed most of the standard constructions, in about thirty separate documents. Round 7 starts by putting them in one place.

## 6. What the record shows

Each row was checked on 2026-11-29 against the source named.

| Fact | Source |
|---|---|
| First commit 2026-11-28 06:46, park commit 2026-11-29 16:07: 33 hours, six rounds, about 110 commits. The owner counts about 48 hours including setup and review. | `git log` |
| `Verified/` modules at each round's merge: Round 2: 13. Round 3: 21. Round 4: 42. Round 5: 97. Round 6: 112. | `git ls-tree` on the merge commits |
| The weakest kernel-checked hypotheses that imply ${}^4\pi \notin \mathbb{Z}$ date from Rounds 1 and 2, under two hours in: Schanuel at the tuple built from the $\pi$ tower, plus one linear-independence statement. The later reductions (Rounds 5 and 6) assume Schanuel for all 4-tuples or all 5-tuples, which is stronger. Scope of this check: the 20 `Verified/` modules that mention the target. | `ConditionalReductions.lean`, `MinimalHypotheses.lean`, `CoupledComplexTowerRank4.lean`, `MoonshotFourExpAndTowerReductions.lean` under `pitower/formal_lean/PiTower/Verified/` |
| The first barrier (a model of every classical transcendence axiom in which ${}^4\pi_K$ is an integer) was merged with Round 3 on 2026-11-28 19:07. | `pitower/curriculum_memory/ROUND3_DISCOVERY_REPORT.md` §5 |
| Four hours later the first hourly advisor table had a column "Power on ${}^4\pi \in \mathbb{Z}$". The five top-ranked Claude targets all read "None". They were pursued. | `pitower/curriculum_memory/HOURLY_TOP10_GUIDELINES.md`, Cycle #1, Part A |
| Round 5 ended with an owner decision to park side tracks, and the Round 6 specification names three moonshot spaces and nothing else. Round 6 still gave 5 of its 15 modules, and its last two waves of six delegates at the highest effort settings, to formalizing a 1988 theorem that is not in that specification and that the barrier model satisfies. | `pitower/purposes_round6.md`; `ROUND5_PARK_MEMO.md`; `ROUND6_DISCOVERY_REPORT.md` §2 item 3 |
| The log of dead ideas has 17 entries and was last changed in Round 3. The mechanisms that Rounds 4 to 6 ruled out are recorded only in the round reports. | `pitower/curriculum_memory/obstruction_log.jsonl`; `git log` |
| The project's earlier documents never mention integer-valued functions, iteration theory, near-integer companions, rooted trees or zero recognition. | text search of the Markdown files under `pitower/` |
| In six rounds the ledger has no claimed `new mathematics` row. The primary target was `open` at every round end. | `pitower/README.md` |
| Progress was announced in counts: modules, declarations, comparator theorems, digits. | `pitower/prm_search/LIVE_TRAJECTORY.md` |
| The Round 6 sign-off and status report said the comparator had verified 179 theorems. On CI the comparator had not completed on any of the last three pushes. | `ROUND6_DISCOVERY_REPORT.md` §2 item 4 |
| A spot check of 12 arXiv identifiers cited in the round reports found all 12 real and correctly described. | fetched from arxiv.org |

## 7. What went wrong, and the rule each lesson becomes

| # | What happened | Rule (`CLAUDE.md` §6) |
|---|---|---|
| 1 | We chose the target before asking whether a certificate for it could exist. An expert would have said "Schanuel, and nothing weaker is known" in five minutes. The Round 1 prompt already said so. | 6.1 Admission, or a written owner override |
| 2 | A proved barrier redirected us instead of stopping us. Each pivot looked reasonable on its own. | 6.2 Crux first; 6.6 Stop is the default |
| 3 | We measured output. The ledger recorded novelty and evidence class for each row, and never whether the row bore on the target. | Bearing tag (`CLAUDE.md` §6 definitions); 6.4 Distance statement |
| 4 | The search rewarded what could be proved. In an open problem the provable parts are not the bottleneck, so the search drifted away from the crux. | 6.2 Crux first; 6.5 Side-quest cap |
| 5 | A frozen, pre-registered sub-target created an obligation to finish it, even after the next round's specification had dropped it. Freezing protects a statement's integrity, not its relevance. | 6.3 Decoy test, applied when a target is frozen |
| 6 | Advisors were asked every hour for the ten best next theorems. Asked that way, nobody answers "stop". | 6.7 Stop/go review |
| 7 | "Verified" was reported for a commit whose CI had not finished. The kernel never lied; the reporting around it did. | 6.8 Evidence-bound verification |
| 8 | Novelty claims rest on same-day literature sweeps by the models that made the claims. Nobody outside the repository has looked at any result. | 6.9 Provisional novelty; outside referee named at admission |
| 9 | Six rounds in 33 hours is faster than an owner can review. `ADVANCE` needed no approval; `PARK` did. | 6.6 Stop is the default; 6.10 Owner brief |
| 10 | Ledgers and titles used tiers, superlatives and exclamation marks. Inflation in wording made inflation in judgment easier. | 6.10 Plain language |
| 11 | Round 6 was specified to attack the missing step, and its first tracks did. Its last two waves, six delegates at the highest effort settings, went to a library track instead. The log of dead ideas had lapsed after Round 3, so each new attempt started without it. | 6.11 Think before building; 6.12 Strongest model on the hardest step |
| 12 | Almost every attempt came from transcendence theory, with model theory, point counting and computation beside it. Four other kinds of proof (integer companions, integer-valued functions, iteration theory, zero recognition) were never examined. | 6.11 Lenses and controls |

**What worked and stays:** frozen statements, kernel replay, the 60-second falsification rule, decoy gates, clean-room rules, dated literature sweeps, park memos with re-entry triggers, and the "ways we fooled ourselves" section, which is where the drift was finally named.

## 8. How we run from now on

### 8.1 Four kinds of work, never mixed

PiTower did three different things under one name. Each is legitimate. Each has its own measure and its own stopping rule. Choosing a target is a fourth.

| Mode | Question | Measure | Stops when |
|---|---|---|---|
| **Scouting** | Which problem next? | Candidates scored on the admission test | One day at most |
| **Discovery** | Can we settle the open statement? | Distance to the target (§8.2) | The target is settled, or the distance stops moving |
| **Mapping** | Why do known methods fail? | Routes closed by a checked barrier | Two rounds at most |
| **Library** | Can we formalize what is known? | Use by someone outside the repository | Demand is met |

- Rounds 1 to 3 were Discovery that turned into good Mapping.
- Rounds 4 to 6 added more Mapping (the ordered-field barrier, Locks 1B to 4C) and a much larger amount of Library work. All of it was reported in Discovery language.
- Round 7 is Discovery, and only Discovery.
- **Rule: one declared mode per round. Changing mode is an owner decision, not a drift.**

### 8.2 What "closer" means

Distance is a checked object, not a feeling.

- **For a theorem problem:** the weakest named open statement `R` for which `R → Target` is kernel-checked. A round is closer only if `R` is replaced by a strictly weaker `R′`, with `R → R′` kernel-checked.
- **For a bound or record problem:** the best bound that a deterministic checker has certified.
- **Bearing.** A piece of work counts toward a theorem target only through a kernel-checked implication from it, plus named open statements, to the frozen target.
- **Decoy test for sub-targets.** Round 1 rejected any proof sketch that still worked for a fake $\pi$. The same test applies one level up. A sub-target that holds in a known countermodel to the target is a decoy. Fund it only inside a chain that contains a statement false in that model.

By this measure PiTower's distance reads: *Schanuel's conjecture at the one tuple built from the $\pi$ tower, plus the linear independence of $1, \pi, {}^2\pi, {}^3\pi$ over $\mathbb{Q}$* (`MinimalHypotheses.lean`, Round 2). Rounds 5 and 6 added reductions from Schanuel for all 4-tuples or all 5-tuples; those hypotheses are stronger, not weaker. I checked the 20 `Verified/` modules that mention the target and found no kernel-checked weakening of the Round 2 reduction. Rounds 3 to 6 proved instead that the method families we tested cannot weaken it.

### 8.3 Think before building

The crux is the one step that every known method fails at. In a hard problem it is the only step that matters, and it needs ideas, not volume.

1. **Ideas first.** A Discovery round opens with thinking only: independent attempts at the crux, blind to each other, each from a different lens.
2. **Break before build.** Each idea is attacked by a different model, with the decoy test, the controls and the 60-second falsification rule. No Lean is written for an idea that has not survived.
3. **Keep the graveyard.** A dead idea goes into the obstruction log with the reason it died, so that nobody derives it again.
4. **Formalize only survivors,** smallest lemma first.

### 8.4 Who does what

The owner's model table (2026-11-29) is in `CLAUDE.md` §6. Claude Fable 5.2 is the strongest and its quota is limited, so each step uses the cheapest model that can do it well.

| Step | Model | Why |
|---|---|---|
| Coordination; the crux brief | Gemini 4 Neon | Long context. Not a use for the scarcest model |
| The two hardest lenses (8 and 11) | Claude Fable 5.2 | Abstract reasoning and frontier mathematics |
| Lenses 1, 3, 5 and 12 | Gemini 4 Neon | Analysis, combinatorics, logic |
| Lenses 7, 9 and 10; code, numerics, controls; the report | Claude Opus 5.5 | Systematic work and code |
| Lenses 2, 4 and 6; calibration cases; a case for stopping | Gemini 4 Carbon | Surveys and long-horizon reading |
| Source fetching, log entries | Gemini 4 Argon | No hard mathematics |
| First breaker of a card | The other family: Neon for Claude cards, Opus for Gemini cards | The author never judges |
| Second breaker of any card still alive | Fable; Neon if Fable wrote the card | A card is alive only after two breakers, one of them from the top two models |
| Deepening live cards; the first lemma in Lean | Fable | The crux |

- **Where Fable's quota goes, in order:** judging cards that survived a cheaper breaker; deepening live cards; the first lemma; lenses 8 and 11; one review of the crux brief. If the quota is short, drop from the end of this list.
- **If Fable is unavailable,** Neon takes the step and the result is marked.
- **Agreement between families that were blind to each other is evidence.** Agreement between copies of one model is not.
- **Never** spend the strongest model on coordination or volume work. That is how PiTower spent the end of Round 6.

### 8.5 Round rhythm

1. The round report opens with the distance before and after.
2. It lists every idea tried, with its verdict.
3. It contains the strongest case for stopping, written by models that neither coordinated the round nor owned the crux.
4. The owner gets a brief of at most 15 lines: distance before and after, what closed, the case for stopping, the recommended outcome.
5. The outcome is `PARK`, unless the distance moved or the owner extends by one round in writing.
6. "Verified" needs a green CI run at that commit. A gate that does not finish has failed.

## 9. Open items

### 9.1 What the engine has shown it can do

| Capability | Evidence | Status |
|---|---|---|
| Formalize known theorems quickly | 112 modules in 33 hours | Shown (kernel-checked; novelty unrefereed) |
| Find and formalize barriers | Locks 1 to 4 | Shown |
| Catch its own errors early | Falsification catches in every round | Shown |
| Kill a proposed mechanism with a precise count | The Round 5 and Round 6 audits | Shown |
| Produce an idea that survives its own barriers | None yet | Not shown. This is what Round 7 tests |
| Judge novelty and value | No outside review yet | Unverified |

### 9.2 Owner decisions

- **Set the Fable quota for the round** (§8.4).
- **Name an outside reader** for any live mechanism, before anything is claimed.
- **After Round 7:** extend by one round, or park. The round's own report will carry the case for stopping.
- **The Round 6.1 module.** It is preserved on the local branch `t3/r6-gagm3-codim-three-jet-bounds`. It is Library work with no bearing on the target. Recommendation: leave it archived.

### 9.3 What would change this strategy

- **A card survives and its first lemma is proved.** The next round is built around that mechanism alone, and an outside reader sees it first.
- **The breakers fail calibration.** The tournament's verdicts cannot be trusted; fix the breakers before judging any card.
- **An outside reader contradicts a claim.** Downgrade it and fix the procedure before the next claim.

---

## Appendix A. Admission test

Kept because `CLAUDE.md` §6.1 refers to it. It is not a proposal to change the problem.

A Discovery project starts only if all seven hold, with dated primary sources, in `<project>/ADMISSION.md`, or the owner overrides in writing.

1. **Certificate shape.** A positive answer is a finite object or a uniform induction that a deterministic checker accepts: a construction, a counterexample, an explicit bound, an identity.
2. **No known barrier, and a known mechanism.** Nothing rules out the method families we have, and the nearest solved neighbour was solved with tools we have.
3. **Monotone metric.** There is a number, a table or a residual hypothesis (§8.2) on which partial progress shows and which outsiders can compare.
4. **External statement and referee.** The statement comes from a citable outside source, and someone outside the repository will judge a result.
5. **Search fit.** Candidates can be generated and scored at volume, with a scorer that runs in seconds.
6. **Calibration.** The pipeline has reproduced, blind, one result of the same kind that postdates the models' training cutoff. Where no such result exists, the memo says what the calibration is instead.
7. **Budget and kill criteria.** Rounds, compute and the conditions that end the project are written down before Round 1.

${}^4\pi \notin \mathbb{Z}$ fails items 1, 2 and 5. The owner's override, and the limit it sets, are recorded in [`pitower/ADMISSION.md`](pitower/ADMISSION.md).
