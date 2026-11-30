# Strategy: what two days on PiTower taught us, and how we spend the next one

**Date:** 2026-11-29. **Written by:** Claude Fable 5.2, at the owner's request.

This file gives the plan and the reasons. The rules that bind agents are in [`CLAUDE.md`](CLAUDE.md) §6. Where the two differ, `CLAUDE.md` wins.

---

## 1. Recommendation

1. **Do not spend the next 24 hours on ${}^4\pi$.** Better execution cannot reach it. The missing step is a statement nobody knows how to prove for any numbers of this kind, and we hold machine-checked proofs that each method family we tested is consistent with the opposite answer (§3, §4).
2. **Spend them on a problem that can be finished:** one where a single found object settles the question and a checker confirms it (§7).
3. **Run it differently.** Think before building. Put the strongest model on the hardest step. Stop by default (§6).
4. **If you want one more attempt at the $\pi$ family,** it is four hours of thinking only, limited to mechanisms that Round 6 did not already test. I expect it to return nothing. There is no Round 7 (§8.3).

## 2. The next 24 hours

| Hours | Block | Who | Output | Gate |
|---|---|---|---|---|
| 0 to 1 | Read this document. Choose between items 2 and 4 above. Name the lead model. | Owner | Three decisions | Merge PR #8 |
| 1 to 5 | **Scouting.** Fifteen or so candidate problems, each scored on the admission test (§7.1) from primary sources. In parallel, rung 1 of the ladder (§7.2) on the two best-looking candidates. | Lead model and one model of another family, blind to each other. Fast models fetch sources. | Ranked shortlist of five, each with a draft admission memo | Owner picks one |
| 5 to 6 | **Admission.** The chosen problem's memo: the crux, the metric, the budget, what ends the project. Rung 1 for the chosen problem, if scouting did not already run it. | Lead model | `<project>/ADMISSION.md` | Owner approves |
| 6 to 9 | **Think first** (§6.3). At least three independent attempts at the crux. Each idea is attacked before anything is built. | Lead model and others, blind to each other. Different models attack. | Surviving ideas, each with a first lemma that can be tested in an hour | No survivor: go to the next candidate |
| 9 to 20 | **Build.** Rung 2 (certify a published record) is the floor. Rung 3 (improve it) is the search. | Lead model on the crux. Fast models on harness code, routine lemmas, wiring. | A kernel-checked or exact-arithmetic certificate, and whatever the search finds | Stop/go check at hour 14 |
| 20 to 22 | **Round end.** | Models other than the lead write the case for stopping. | Distance before and after, the case for stopping, a 15-line owner brief | Owner: advance, park, or next candidate |
| 22 to 24 | **Outside check.** Whatever rung was reached goes to someone outside the repository. | Lead drafts. Owner sends. | A submission, or a request for an outside read | Owner |

- **If item 4 is chosen,** the sprint of §8.3 takes hours 1 to 5, and the table then runs from scouting, four hours later.
- **A round that ends at rung 2 has moved the distance** (§6.2): a published record that was unverified is now certified. A round that ends at rung 1 has not.

## 3. Verdict on PiTower

- **Are we close to ${}^4\pi \notin \mathbb{Z}$? No.** The weakest hypotheses we have reduced it to were proved in the first two hours, and I found no later theorem that weakens them (§6.2). The only known route is a Schanuel-type statement (zero defect, rank at least 3) that no current method proves.
- **Were we fooling ourselves? Partly, from Round 4 on.** Every theorem in `Verified/` is kernel-checked; that part held. What went wrong is that we kept producing verified mathematics that could not bear on the target, and reported it as progress toward the target.
- **The failure was latency, not dishonesty.** The stop signal arrived in Round 3. We acted on it in Round 6, 21 hours and 91 modules later.
- **The smaller cousins sit behind the same lock.** Round 6 showed that $\pi^\pi \notin \mathbb{Q}$ and ${}^4(22/7) \notin \mathbb{Z}$ need the same kind of missing statement.
- **The engine is real.** It formalizes known mathematics quickly and finds barriers. It has not yet produced new mathematics.

## 4. What the record shows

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
| In six rounds the ledger has no claimed `new mathematics` row. The primary target was `open` at every round end. | `pitower/README.md` |
| Progress was announced in counts: modules, declarations, comparator theorems, digits. | `pitower/prm_search/LIVE_TRAJECTORY.md` |
| The Round 6 sign-off and status report said the comparator had verified 179 theorems. On CI the comparator had not completed on any of the last three pushes. | `ROUND6_DISCOVERY_REPORT.md` §2 item 4 |
| A spot check of 12 arXiv identifiers cited in the round reports found all 12 real and correctly described. | fetched from arxiv.org |
| Our own search for irrationality-measure records (Round 4, about 10,400 rays) reproduced known values and beat none. | `ROUND4_DISCOVERY_REPORT.md` §2.2 |

## 5. What went wrong, and the rule each lesson becomes

| # | What happened | Rule (`CLAUDE.md` §6) |
|---|---|---|
| 1 | We chose the target before asking whether a certificate for it could exist. An expert would have said "Schanuel, and nothing weaker is known" in five minutes. The Round 1 prompt already said so. | 6.1 Admission before Round 1 |
| 2 | A proved barrier redirected us instead of stopping us. Each pivot looked reasonable on its own. | 6.2 Crux first; 6.6 Stop is the default |
| 3 | We measured output. The ledger recorded novelty and evidence class for each row, and never whether the row bore on the target. | Bearing tag (§6 definitions); 6.4 Distance statement |
| 4 | The search rewarded what could be proved. In an open problem the provable parts are not the bottleneck, so the search drifted away from the crux. | 6.2 Crux first; 6.5 Side-quest cap |
| 5 | A frozen, pre-registered sub-target created an obligation to finish it, even after the next round's specification had dropped it. Freezing protects a statement's integrity, not its relevance. | 6.3 Decoy test, applied when a target is frozen |
| 6 | Advisors were asked every hour for the ten best next theorems. Asked that way, nobody answers "stop". | 6.7 Stop/go review |
| 7 | "Verified" was reported for a commit whose CI had not finished. The kernel never lied; the reporting around it did. | 6.8 Evidence-bound verification |
| 8 | Novelty claims rest on same-day literature sweeps by the models that made the claims. Nobody outside the repository has looked at any result. | 6.9 Provisional novelty; outside referee named at admission |
| 9 | Six rounds in 33 hours is faster than an owner can review. `ADVANCE` needed no approval; `PARK` did. | 6.6 Stop is the default; 6.10 Owner brief |
| 10 | Ledgers and titles used tiers, superlatives and exclamation marks. Inflation in wording made inflation in judgment easier. | 6.10 Plain language |
| 11 | Round 6 was specified to attack the missing step, and its first tracks did. Its last two waves, six delegates at the highest effort settings, went to a library track instead. The log of dead ideas had lapsed after Round 3, so each new attempt started without it. | 6.11 Think before building; 6.12 Lead model |

**What worked and stays:** frozen statements, kernel replay, the 60-second falsification rule, decoy gates, clean-room rules, dated literature sweeps, park memos with re-entry triggers, and the "ways we fooled ourselves" section, which is where the drift was finally named.

## 6. How we run from now on

### 6.1 Four kinds of work, never mixed

PiTower did three different things under one name. Each is legitimate. Each has its own measure and its own stopping rule. Choosing the next target is a fourth.

| Mode | Question | Measure | Stops when |
|---|---|---|---|
| **Scouting** | Which problem next? | Candidates scored on the admission test | One day at most |
| **Discovery** | Can we settle the open statement? | Distance to the target (§6.2) | The target is settled, or the distance stops moving |
| **Mapping** | Why do known methods fail? | Routes closed by a checked barrier | Two rounds at most |
| **Library** | Can we formalize what is known? | Use by someone outside the repository | Demand is met |

- Rounds 1 to 3 were Discovery that turned into good Mapping.
- Rounds 4 to 6 added more Mapping (the ordered-field barrier, Locks 1B to 4C) and a much larger amount of Library work. All of it was reported in Discovery language.
- **Rule: one declared mode per round. Changing mode is an owner decision, not a drift.**

### 6.2 What "closer" means

Distance is a checked object, not a feeling.

- **For a bound or record problem:** the best bound that a deterministic checker has certified. Certifying a published but unverified record moves it. So does improving the record.
- **For a theorem problem:** the weakest named open statement `R` for which `R → Target` is kernel-checked. A round is closer only if `R` is replaced by a strictly weaker `R′`, with `R → R′` kernel-checked.
- **Bearing.** A piece of work counts toward a theorem target only through a kernel-checked implication from it, plus named open statements, to the frozen target. It counts toward a bound or record target by being a certified bound, or the certificate behind one.
- **Decoy test for sub-targets.** Round 1 rejected any proof sketch that still worked for a fake $\pi$. The same test applies one level up. A sub-target that holds in a known countermodel to the target is a decoy. Fund it only inside a chain that contains a statement false in that model.

By this measure PiTower's distance reads: *Schanuel's conjecture at the one tuple built from the $\pi$ tower, plus the linear independence of $1, \pi, {}^2\pi, {}^3\pi$ over $\mathbb{Q}$* (`MinimalHypotheses.lean`, Round 2). Rounds 5 and 6 added reductions from Schanuel for all 4-tuples or all 5-tuples; those hypotheses are stronger, not weaker. I checked the 20 `Verified/` modules that mention the target and found no kernel-checked weakening of the Round 2 reduction. Rounds 3 to 6 proved instead that the method families we tested cannot weaken it.

### 6.3 Think before building

The crux is the one step that every known method fails at. In a hard problem it is the only step that matters, and it needs ideas, not volume.

1. **Ideas first.** A Discovery round opens with a thinking-only block: at least three independent attempts at the crux, blind to each other. Each attempt is one page: the mechanism, why it escapes each known barrier, and a first lemma small enough to test in an hour.
2. **Break before build.** Each idea is attacked by a different model, using the decoy test and the 60-second falsification rule. No Lean is written for an idea that has not survived.
3. **Change the problem on purpose.** Specialize it. Generalize it. Weaken the conclusion. Move it to another field or category. Work backwards from the certificate. Ask where the missing ingredient is already a theorem, and what made it provable there.
4. **Keep the graveyard.** A dead idea goes into the obstruction log with the reason it died, so that nobody derives it again.
5. **Formalize only survivors,** smallest lemma first.

### 6.4 Who does what

- **Lead model.** One model leads each round: the strongest reasoning model available, at its highest effort. It owns the admission memo, the crux and the owner brief. The owner names it. The working assumption for the next round is Claude Fable 5.2; confirm before launch.
- **Second family.** A model of another family attempts the crux independently and writes the case for stopping. Agreement between families that were blind to each other is evidence. Agreement between copies of one model is not.
- **Fast models.** Source fetching, harness code, routine lemmas, wiring.
- **Never** spend the lead model's effort on volume work. That is how PiTower spent Round 6.

### 6.5 Round rhythm

1. The round report opens with the distance before and after.
2. It contains the strongest case for stopping, written by a model that did not lead the round.
3. The owner gets a brief of at most 15 lines: distance before and after, what closed, the case for stopping, the recommended outcome.
4. The outcome is `PARK`, unless the distance moved or the owner extends by one round in writing.
5. "Verified" needs a green CI run at that commit. A gate that does not finish has failed.

## 7. Choosing the problem

### 7.1 Admission test

A Discovery project starts only if all seven hold, with dated primary sources, in `<project>/ADMISSION.md`:

1. **Certificate shape.** A positive answer is a finite object or a uniform induction that a deterministic checker accepts: a construction, a counterexample, an explicit bound, an identity. Not "no relation exists".
2. **No known barrier, and a known mechanism.** Nothing rules out the method families we have, and the nearest solved neighbour (last five years or so) was solved with tools we have.
3. **Monotone metric.** There is a number, a table or a residual hypothesis (§6.2) on which partial progress shows and which outsiders can compare.
4. **External statement and referee.** The statement comes from a citable outside source, and someone outside the repository will judge a result.
5. **Search fit.** Our engines can generate and score candidates at volume, with a scorer that runs in seconds.
6. **Calibration.** The pipeline has reproduced, blind, one result in the same arena that postdates the models' training cutoff. Where no such result exists, the memo says why the chosen benchmark cannot simply be recalled.
7. **Budget and kill criteria.** Rounds, compute and the conditions that end the project are written down before Round 1.

A problem that fails 1 or 2 may still be run as a Mapping study: labelled as such, two rounds at most.

${}^4\pi \notin \mathbb{Z}$ fails items 1, 2 and 5. It would not have been admitted.

### 7.2 The ladder

Pick arenas where every rung has value on its own:

1. **Reproduce** a published record from its certificate.
2. **Certify** it in the kernel or in exact arithmetic. This is a contribution wherever the public record is marked unverified.
3. **Improve** it.
4. **Settle** the problem.

Rungs 1 and 2 are also the calibration of §7.1 item 6. PiTower aimed at rung 4 with no rungs beneath it: nothing proved about ${}^3\pi$ leads to ${}^4\pi$.

### 7.3 Arenas, as read on 2026-11-29

| Arena | Fit | Concern | Reading |
|---|---|---|---|
| **A. Optimization constants and extremal constructions.** Bounds improved by an explicit object. A public table exists: [`teorth/optimizationproblems`](https://github.com/teorth/optimizationproblems), about 90 constants, entries dated through 2026-11-29, some marked unverified, some carrying Lean 4 checks. | All four rungs exist. Certifying an unverified record is useful before any discovery. | Active and competitive. Gains are small. | **Scout first** |
| **B. Open-problem lists with formal statements.** [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) exists (checked). erdosproblems.com was not checked today: the site refused automated fetches. | Outside statements and referees. Many problems ask for a construction or a counterexample. | Well-resourced groups have been working these lists. What is still open is harder. | **Scout with the admission test.** Choose by fit, not fame |
| **C. Irrationality-measure records.** | Looks certificate-shaped. | On our own stop-list: Round 3 found the family saturated, Round 4 found no record. Crowded: arXiv:2610.27799 reports new $\zeta(2)$ and $\zeta(3)$ bounds from a systematic search of this kind; arXiv:2610.10192 claims $\mu(\log r) = 2$ (unrefereed). | **Reject** |
| **D. First formalizations of recent theorems.** | Our shown strength. Progress is close to certain. | Not new mathematics. Worth only what outsiders take up. | **Library track**, chosen by outside demand |
| **E. Statements of the form "no relation exists":** $\pi^\pi \notin \mathbb{Q}$, $\gamma \notin \mathbb{Q}$, and the like. | None. | The PiTower shape again. | **Reject** as Discovery |

Nothing in this table is a commitment. Every candidate is checked again against primary sources during scouting, because the models' knowledge stops months before today.

## 8. Open items

### 8.1 What the engine has shown it can do

| Capability | Evidence | Status |
|---|---|---|
| Formalize known theorems quickly | 112 modules in 33 hours | Shown (kernel-checked; novelty unrefereed) |
| Find and formalize barriers | Locks 1 to 4 | Shown |
| Catch its own errors early | Falsification catches in every round | Shown |
| Reproduce published numerical records from parameters | Round 3 benchmarks | Shown |
| Beat a published record | Rounds 3 and 4: none | Not shown |
| Settle an open problem | None in six rounds | Not shown |
| Judge novelty and value | No outside review yet | Unverified |

### 8.2 Owner decisions

- **The target for the next 24 hours** (§1, items 2 and 4).
- **The lead model** (§6.4).
- **Harvest PiTower?** One page indexing the reusable results, and one request for an outside read. One day at most. It is outward-facing, so it is the owner's call.
- **The Round 6.1 module.** It is preserved on the local branch `t3/r6-gagm3-codim-three-jet-bounds`. It is Library work with no bearing on the target. Recommendation: leave it archived.

### 8.3 One more attempt at the $\pi$ family

Round 6 already was that attempt. Its three moonshot spaces aimed at the missing step, and each ended in a barrier:

- in the Round 6 probe, two-variable interpolation determinants, $\bar\partial$ estimates and Arakelov slopes all fall short of the needed exponent (Lock 4);
- adjoining every Galois-conjugate branch of a rational base leaves the defect at 1 (Lock 1B);
- every named rank conjecture tested, up to Roy's structural rank and the analytic subgroup theorem with multiplicities, holds inside the barrier models (Lock 1C).

A further attempt is admissible only in this form. It is the one way PiTower reopens without a re-entry trigger.

- **First hour: write the graveyard.** List every mechanism that Rounds 4 to 6 ruled out, each with the lock that kills it, in the obstruction log.
- **Then three hours of thinking only,** limited to mechanisms not on that list. No Lean, no harness, no delegates building anything.
- **Who:** the lead model and one model of another family, blind to each other.
- **Output, per attempt:** one page naming the property of the real or complex numbers that the mechanism uses and the barrier models lack; why the mechanism fails in each barrier model; and a first lemma that can be tested in an hour.
- **Gate:** a different model tries to break each page. If one survives, the owner decides whether to open a project for it through admission. If none survives, PiTower stays parked and the sprint is not repeated.
- **Expectation:** nothing survives. The value of the sprint is that the answer is then on record against a named list of mechanisms.

### 8.4 What would change this strategy

- **Calibration fails twice in an arena.** The premise that we can discover there is wrong. Run only Library work in that arena.
- **An outside reader contradicts a novelty claim.** Downgrade the tag and fix the sweep procedure before the next claim.
- **A PiTower re-entry trigger fires** (`pitower/curriculum_memory/ROUND6_PARK_MEMO.md` §3). PiTower reopens through admission, like any new project.
