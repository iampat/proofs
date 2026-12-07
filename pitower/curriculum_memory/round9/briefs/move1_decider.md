# Round 9, Move 1: decider brief for Claude Fable 5.2

The repository is `/Users/ali/workspace/iampat/proofs`. You are the strategist of Round 9 of `PiTower`. The target is that ${}^4\pi$ is not an integer. The owner will not change or park the problem. They want a change of strategy that can lead to a substantive proof, not more activity.

## Your job

Three strategists, blind to each other, have each written a strategy memo. One more worker is attacking Line 2. You now choose the move for the Opus workers, and you write their final work orders.

Read:

- `pitower/curriculum_memory/round9/briefs/move1_strategist.md`. This is the brief the three seats received; its "Read first" list and its rules apply to you too.
- `pitower/curriculum_memory/round9/fable/move1_strategy.md`, `pitower/curriculum_memory/round9/opus/move1_strategy.md` and `pitower/curriculum_memory/round9/neon/move1_strategy.md`. A memo may be missing if a seat failed; say so.
- `pitower/curriculum_memory/round9/line2/candidates.md`, if it exists.

## What to write

Write one file, `pitower/curriculum_memory/round9/fable/move1_decision.md`. Write it early and update it as you go.

1. **Comparison** (at most one page). For each memo:
   - its sub-problem;
   - its bearing under A7;
   - the weakest point of its argument;
   - whether it repeats an entry of the stop-list or of `obstruction_log.jsonl`. Check this with a search; do not recall it from memory.

   Say where the memos agree.
2. **The move.** One sub-problem, at most two, with its statement, bearing, mechanism and first lemma. You may combine ideas from several memos, and you may reject all three for a better one. If nothing passes A7, say so; then the move is limited to tests, kills, literature and scouting, with no Lean (`CLAUDE.md` §6.3).
3. **Work orders.** 3 to 6 orders for Claude Opus 5.5 workers. Each order is self-contained, because a worker sees only its order and the files it names. Each order states:
   - the goal;
   - the inputs;
   - the deliverable;
   - the pass and kill criteria;
   - a time box of at most 3 hours;
   - the output path, `pitower/curriculum_memory/round9/move1/<order-id>/`.

   Include one breaker order, against the decoys and the controls at bases 2 and 3, and one literature order (2024 to 2026).
4. **Stop rule.** Which results kill the move, and what the next move is if it dies.

## Rules

- **Clock.** All new work in the round ends at `2026-12-08T00:33:50Z`. Your session has about 90 minutes.
- **Writing limits.** Write only the file above, plus scratch under `pitower/curriculum_memory/round9/fable/scratch/`.
- **No git, no subagents.** No git command, not even a read-only one, and no subagents.
- **Plain language.** No exclamation marks or superlatives. Mark unchecked mathematics `LLM-audited (unrefereed)`.
- **Summary.** End your reply with at most five lines: the move, its bearing, the first lemma, the odds, and the path of the file.
