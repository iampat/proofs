# PiTower Round 7 Park Memo

- **Date:** 2026-11-30 (UTC).
- **Branch / PR:** `pitower/round-7`, [PR #9](https://github.com/iampat/proofs/pull/9).
- **Distance:** unchanged. The weakest named open statement with a kernel-checked implication to ${}^4\pi \notin \mathbb{Z}$ is still the Round 2 reduction: Schanuel's conjecture at $(i\pi, \log\pi, \pi\log\pi, \pi^\pi\log\pi, {}^3\pi\log\pi)$ together with the linear independence of $1, \pi, {}^2\pi, {}^3\pi$ over $\mathbb{Q}$ (`MinimalHypotheses.linIndep_tet3_and_step5_implies_not_int_tet4`).
- **Recommended outcome:** `PARK`, pending the owner's confirmation under `CLAUDE.md` §4.2 item 5. This memo takes effect when the owner confirms it.
- **Report:** [`ROUND7_DISCOVERY_REPORT.md`](ROUND7_DISCOVERY_REPORT.md), with the ledger, the ideas tried and both cases for stopping.

## Why PiTower Returns to PARK After Round 7

**Rounds 1 to 6.** The reduction dates from Round 2. Rounds 3 to 6 did not move it; they proved barriers instead. Locks 1, 1B, 1C, 2 and 4A to 4C show that exponential-field algebra up to Schanuel defect 1, the named rank conjectures, Galois branches of a rational base, ordered exponential fields without control at the scale of the derivative, and commutative algebraic groups with algebraic tangent data cannot exclude a model in which the fourth tower of $\pi$ is an integer. Lock 3 shows that the tower functions satisfy no linear differential or Mahler equation. The Locks are kernel-checked except two parts in prose: the end-to-end ordered model behind Lock 2, and the last step of Lock 3. Written analyses closed stop-list items 7 to 14. PiTower was parked after Round 6 ([`ROUND6_PARK_MEMO.md`](ROUND6_PARK_MEMO.md)), and no re-entry trigger of that memo had fired when the owner reopened it.

**Round 7.** The owner reopened the project for one 24-hour `Discovery` round, overriding a failed admission in writing ([`../ADMISSION.md`](../ADMISSION.md)). The round attacked the crux, an argument valid in $\mathbb{C}$ that excludes ${}^3\pi \cdot \log\pi = \log N$ and fails in every barrier model and at every super-root $t_N$, as a tournament of ideas.

- A crux brief, reviewed by the other family before use.
- Three breakers, each certified on a disguised calibration deck.
- Twelve lenses, each run blind in Generation A and handed to the other family for audit and resurrection in Generation B.

**What came out.** No idea card, in either generation. Every lens ended in a written kill, and the other family confirmed each kill in the sense of "no card found in this session". Nothing was formalised and no freeze was cut. The breaking phases had no input.

**Why the outcome is `PARK`.**

1. **Stop is the default** (`CLAUDE.md` §6.6). `ADVANCE` needs movement of the distance; there was none.
2. **The admission override allowed one round.** A further round needs movement or a new written extension (`ADMISSION.md`).
3. **The one named ground for an extension does not exist.** Part I §8 of `purposes_round7.md` names it: a survivor whose first lemma is proved, after an outside reader has seen it. There is no card at all.
4. **Both cases for stopping recommend `PARK`.** Opus and Carbon wrote them in fresh contexts from the ledger alone (`CLAUDE.md` §6.7).
5. **What remains is not progress toward the target** (`CLAUDE.md` §1 item 4). It is by-products with bearing `none`, such as the neighbour table and the exclusion of ${}^4\pi = m^k$ for $2 \le m \le 1000$, and Library work such as the five exponentials formalisation.

The kills are `LLM-audited (unrefereed)`. The decision does not depend on every kill being right: there is no card to continue from.

## Concrete Re-entry Triggers

PiTower stays parked unless one of the following happens outside the repository. Each trigger names its source. Handling recommended by the assembler, not a rule: a trigger opens a `Scouting` round of at most one day, which applies the decoy test (`CLAUDE.md` §6.3) and the admission questions before any `Discovery` round.

1. **A weaker reduction.** A published proof that weakens either half of the Round 2 reduction (Opus case, item 1). The distance moves only when a kernel-checked implication to the target is in `PiTower/Verified/` (`CLAUDE.md` §6, definition of distance).
2. **A zero-defect method that reaches the five-point tuple.** A refereed or checkable method that proves unconditional zero-defect algebraic independence for three or more coupled exponentials involving $\pi$ and $\log\pi$ (Carbon case; Round 6 trigger 1), or an analytic identity that couples $\exp'(0) = 1$ to iterated exponentials without factorial-denominator or infinite-order Schwarz loss (Carbon case).
   - **Decoy test (assembler's reading under `CLAUDE.md` §6.3).** The Lock 1 model with ${}^4\pi_K = N$ satisfies Schanuel's conjecture for every tuple of length at most 4 (`lock1_strongFourExp_insufficient_for_tet4_pi_cyclic_kernel`; review finding M11).
   - A rank-3 instance, such as the one at $(i\pi, \log\pi, \pi\log\pi)$ that gives $\pi^\pi \notin \mathbb{Q}$, therefore settles a cousin, not the target. The same holds for a refereed digit-free proof about a tower of $\pi$ of height 2 or 3 (Opus case, item 2).
   - In the assembler's reading, such a result opens only a `Scouting` check of whether its method reaches the five-point tuple, not a `Discovery` round.
3. **A computation within reach.** Either of the following.
   - **An algorithm that meets all three conditions of the L1 Generation B memo (§4, item 3).** (a) Given block access to a real $r \in [0, \log 2)$, a certified enclosure of $\{2^n e^r\}$ of width $1/8$ in time $n \cdot \operatorname{polylog}(n)$ and space $n^{1-\varepsilon}$. (b) The same resources for streaming all bits of ${}^3\pi$ and of $\pi^\pi$. (c) Constants small enough that the total falls at least three orders of magnitude below the low end of the cost model of Phase 0. The Carbon case asks for $o(p^*)$ time with feasible memory, and the Opus case for time well below full-precision evaluation.
   - **Hardware.** Hardware and out-of-core arithmetic able to run about $10^{20}$ to $10^{22}$ bit operations with at least 1 EB of persistent storage for one computation (L1 Generation A kill, trigger 2; Carbon case; Opus case, item 3).
   - **This replaces Round 6 trigger 3**, which asked for low space only. Procedures with small space already exist; they take infeasible time (L1). Even an algorithm that meets (a) to (c) yields a plan for a computation of at least $10^{18}$ to $10^{20}$ operations, not a proof within a round (L1 Generation B memo).
4. **An outside mechanism.** A mechanism from outside the repository that passes tests A1 to A6, with a first lemma that is false at a super-root $t_N$ or in a Lock 1 model (Opus case, item 4), read first by the outside reader whom the owner names (`ADMISSION.md`, question 4).

### What Is Not a Re-entry Trigger

- **Library work.** Mathlib support for the five exponentials theorem, or finishing `T_R5_five_exponentials`. This was Round 6 trigger 2; it has no bearing on the target (Opus case).
- **Neighbour results.** A settled row of the neighbour table, such as a proof that the fourth super-root of 2 is irrational, unless its method passes A1 to A6 for the target, in which case trigger 4 applies (Opus case; R7.4 has bearing `none`).
- **A rerun with the same models** (Opus case).
- **Low space alone**, without the time conditions of trigger 3 (L1; Opus case).
- **A Schanuel instance on four or fewer points, as grounds for a `Discovery` round.** It holds in the Lock 1 model; under the assembler's reading of trigger 2 it opens only a `Scouting` check of its method.
- **Side lemmas and sparse-set exclusions** with no bearing on the target, such as ${}^4\pi \ne m^k$ for small $m$ (Carbon case; L10).

## What a Future Round Inherits

- The crux brief, with the corrections of its review ([`ROUND7_CRUX_BRIEF.md`](ROUND7_CRUX_BRIEF.md)).
- The obstruction log, now with entries for Rounds 4 to 7 ([`obstruction_log.jsonl`](obstruction_log.jsonl)).
- The neighbour table with its errata (`round7_ideas/L9/neighbour_table.md`).
- The Phase 0 controls and benchmark (`prm_search/round7_controls.py`, `round7_ideas/phase0_controls_benchmark.md`).
- The calibration deck and its answer key (`round7_ideas/calibration/`).
- For each lens, the Generation B memo states the smallest change that would reopen it (`round7_ideas/L1/` to `round7_ideas/L12/`).

## Verification Note

- Claude Opus 5.5 assembled this memo on 2026-11-30 from the Round 7 files named in the report, some read in full and some in part (the report's Verification Note lists which); no number was recomputed. Gemini 4 Neon (`xhigh`) reviewed it on 2026-11-30.
- No Lean build, pytest suite, gate or CI job was run while assembling this prose memo. No commit is called verified in this prose (`CLAUDE.md` §6.8); local gates and CI run on the audited commit before sign-off.
- Text checks run on this file: no exclamation mark, and a scan for a fixed list of ranking labels and superlatives found none.
