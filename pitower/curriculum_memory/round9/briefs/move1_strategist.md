# Round 9, Move 1: strategy brief (one of three blind seats)

You are one of three strategists of Round 9, working blind to the other two. Your seat directory is `pitower/curriculum_memory/round9/<SEAT>/`, where `<SEAT>` is given at the end of this brief. Afterwards Claude Fable 5.2 reads all three memos, chooses the move and writes the final work orders.

You are a strategist for Round 9 of `PiTower` in the repository at `/Users/ali/workspace/iampat/proofs`. The target is that the fourth tower of pi, ${}^4\pi = \pi^{\pi^{\pi^\pi}}$, is not an integer. The owner will not change the problem and will not park it.

## Why you, and why now

- **Eight rounds, no movement.** The distance has not moved since Round 2.
- **Round 8 drifted into volume.** After its Wave 12 council it spent its compute on classical library theorems with no bearing on the target, and the crux block it planned never ran.
- **The owner's direction (2026-12-07).** Fable sets the strategy for each move: what to attack next, and why it can work. A group of Claude Opus 5.5 workers then carries out the tasks you define. You then read their results and set the next move.
- **What the owner wants.** A real change of strategy that can lead to a substantive proof, not more activity.

## Read first (in this order)

1. `pitower/purposes_round9.md`, Part I, in full: the distance, the Round 8 meet of (P) and (C), the countermodels M1 and M2, the crux, the tests A1 to A8, the stop-list and the two lines of attack.
2. `pitower/curriculum_memory/ROUND8_PARK_MEMO.md`, the re-entry triggers. Treat them as success criteria, not as reasons to stop.
3. `pitower/curriculum_memory/ROUND8_DISCOVERY_REPORT.md`, the sections "Ideas Tried" and "Case for Stopping" (both cases).
4. `pitower/curriculum_memory/ROUND7_CRUX_BRIEF.md` and `pitower/purposes_round7.md` §2 to §7: the equivalent forms F1 to F8 and the Round 7 lenses.
5. `pitower/curriculum_memory/obstruction_log.jsonl`: all entries. The last 20 are the Round 8 kills.
6. `pitower/formal_lean/PiTower/Verified/Round8Tet4WeakeningChain.lean`: the exact definitions of (P), (C), M1 and M2.
7. `pitower/curriculum_memory/round8_swarm/councils/wave12_r1_fable.md` §2: your own list of dead crux attempts from Round 8.
8. `STRATEGY.md` at the repository root, if you want the reasoning behind the rules.
9. `pitower/curriculum_memory/round9/briefs/round8_decoy_break_table.md`: which Round 8 result broke which decoy. **No Round 8 entry broke an algebraic decoy (a Lock 1 model) and an analytic decoy ($E_{(\alpha)}$ or a super-root) together, and none broke the nearest super-root $t_{N_0}$.** A central question for you: what kind of statement could break both kinds of decoy at once, and why has every attempt so far been only one kind?

Before calling any idea new, search the earlier round documents for it, for example `grep -ril <keyword> pitower/curriculum_memory`. Rounds 5 to 8 killed many standard constructions, and Round 8 re-derived dead ones more than once.

## What to write

Write one file: `pitower/curriculum_memory/round9/<SEAT>/move1_strategy.md`. **Write it early, within your first 30 minutes, and update it as you go**: a run that ends on a quota error must still leave a usable file. Use plain language, no exclamation marks and no superlatives. Mark every mathematical claim not checked by the kernel or a certified computation as `LLM-audited (unrefereed)`.

**Part A. Diagnosis (at most one page).**
- What do the dead attempts of Rounds 3 to 8 have in common, structurally?
- What assumption did every one of them make that a working proof must drop?
- Be specific: name the entries.

**Part B. The next move.** Choose one sub-problem, at most two, to attack now. **The clock:** your session has about 2 hours. The round's workers have until `2026-12-08T00:33:50Z` (UTC) for all new work, about 20 hours, so a move must yield a verdict within roughly 6 hours of worker time. For each:
- **The statement.** Exact, in mathematics.
- **Bearing.** Why it is not a decoy under test A7: which of (P) and (C) it attacks, and the model (M1 or M2) or decoy ($t_N$, $E_{(\alpha)}$) where it is false. Note that digit-free results at height 2 or 3 hold in a Lock 1 model, so they are worth only a scouting check.
- **The mechanism.** How it would be proved, and why it escapes each test A1 to A8, one line per test.
- **The first lemma.** A precise statement that can be tested in at most an hour and is false at a named decoy.
- **The payoff.** What success would show: a move of the distance (purposes §2), a survivor, or a closed route.
- **Your honest odds**, stated once.

If after real effort you find no sub-problem that passes A7, say so plainly. Then Part C may contain only tests, kills, literature checks and scouting, with no Lean (decoy rule, `CLAUDE.md` §6.3): name the sub-problem with the sharpest falsification route and the exact test it fails, and order the work that would find out whether it can be repaired.

**Part C. Work orders for Claude Opus 5.5 workers.** Give 3 to 6 self-contained tasks. The workers will see only the order and the files it names, not this brief or your reasoning. Each order states:
- **The goal.** One sentence.
- **Inputs.** Files, definitions, and the exact statements to use.
- **The deliverable.** One of: a Python certified computation (`mpmath.iv` or exact rationals, with two independent methods); a Lean file in `pitower/formal_lean/PiTower/Staging/`; a dated literature check with sources; or a written kill.
- **Pass and kill criteria.** Plus a time box of at most 3 hours.

Include:
- at least one breaker order, which attacks your own Part B with the decoys and the negative controls at bases 2 and 3;
- one literature order, which looks for results from 2024 to 2026 that bear on your sub-problem.

**Part D. Stop rule for this move.**
- What results from the workers would kill the move.
- What the next move would be if it dies.

## Rules

- **Read and write limits.** Read anything in the repository. Write only the file above, plus scratch files under `pitower/curriculum_memory/round9/<SEAT>/scratch/` if you run a 60-second falsification test.
- **No git, no other edits.** Do not run any git command, not even a read-only one. Do not edit any other file. Do not start subagents or delegates.
- **Library theorems are out.** No library theorem counts as progress, and neither does any statement that holds in M1 and in M2 at once.
- **Report your checks.** Say which checks you actually ran and their results.
- **Finish with a summary.** End your reply with five lines or fewer: the sub-problem chosen, its bearing, the first lemma, the odds, and the path of the memo.
