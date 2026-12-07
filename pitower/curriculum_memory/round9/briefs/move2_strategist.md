# Round 9, Move 2: strategy brief for Claude Fable 5.2

The repository is `/Users/ali/workspace/iampat/proofs`. You are the strategist of Round 9 of `PiTower`. The target is that ${}^4\pi$ is not an integer. The owner will not change or park the problem.

## The owner's direction for this move

The owner wants us off the plateau we have been on for days. They want a change in exploration strategy that can lead to a substantive proof, not activity that only looks like progress. Fable sets the strategy for each move, and a group of Claude Opus 5.5 workers carries it out.

## Where Move 1 left us

Move 1 was a find-or-kill on the bridge (SR). It died. Read:

- `pitower/curriculum_memory/round9/fable/move1_decision.md`, your own decision, in particular §4, the stop rule;
- the four reports: `pitower/curriculum_memory/round9/move1/{breaker,literature,second-fact,one-point}/report.md`;
- `pitower/curriculum_memory/round9/INDEX.md`;
- `pitower/curriculum_memory/round9/line2/candidates.md`, the Line 2 trichotomy.

Three results from Move 1 are new evidence rather than restatements:

1. **The breaker's quantifier observation.** M1 as built has no fixed point of $E$. So "there is $z$ with $E(z) = z$" is true in $\mathbb{C}$, by Hadamard factorisation, and false in M1 and in M2. Lock 1 models are therefore not decoys for statements with quantifiers, which no earlier round tested. The breaker found that the two examples tried also hold at $t_N$ and under $E_{(\alpha)}$, so as given they do not bear on ${}^4\pi$. The open question is whether a quantified statement can use the exact point $e^{i\pi} = -1$ as well.
2. **The second-fact audit's common reason.** The algebraic values that the hypothesis H supplies lie only on $\mathbb{Q}\log N + \mathbb{Q} i\pi$. This is data about $N$ and $-1$, and it exists without the tower. Theorems fed only that data conclude properties of $N$.
3. **The defect gap.** No theorem excludes defect exactly 1 at a tuple with a transcendental exponent. Such a theorem would make $\log\pi$ transcendental.

## What to write

Write one file, `pitower/curriculum_memory/round9/fable/move2_decision.md`, early, and update it as you go. It has four parts.

1. **What Move 1 changed** (at most half a page). What do we now know that we did not know before? Which routes are closed, and which question is newly open?
2. **The move.** One sub-problem, at most two, with a statement, a bearing under A7, a mechanism and a first lemma.
   - Weigh the quantifier observation seriously. Can a statement with quantifiers over $(\mathbb{C}, \exp)$, proved by analysis, be both false in Lock 1 models and false at $t_N$ and under $E_{(\alpha)}$? For example, a statement that pins $\pi$ through $e^{i\pi} = -1$, or through the zero set or the fixed-point set of $\exp$, rather than through field operations.
   - Also consider statements about $N$ (your own Move 1 diagnosis), and the second-fact audit's finding that H speaks only about $N$ and $-1$.
   - You may reject both for something better.
   - If no sub-problem passes A7, say so, and the move is limited to tests, kills and scouting, with no Lean.
3. **Work orders.** 3 to 5 orders for Claude Opus 5.5 workers. Each order is self-contained, because the worker sees only its order and the files it names. Each order states:
   - the goal;
   - the inputs;
   - the deliverable;
   - the pass and kill criteria;
   - a time box of at most 3 hours;
   - the output folder `pitower/curriculum_memory/round9/move2/<order-id>/`.

   Include one breaker order. Also include one order for an **outside-reader statement**: two pages that state the bridge (SR) and the quantifier question for a professional transcendence theorist, written so it can be sent without the repository.
4. **Stop rule.** What kills the move, and what would justify asking the owner for more rounds after `2026-12-08T04:33:50Z`.

## Rules

- **Clock.** All new work ends at `2026-12-08T00:33:50Z`. Your session has about 90 minutes.
- **Writing.** Write only the file above, plus scratch under `pitower/curriculum_memory/round9/fable/scratch/`.
- **Forbidden.** Any git command, even read-only; subagents.
- **Style.** Plain language, no exclamation marks, no superlatives. Mark unchecked mathematics `LLM-audited (unrefereed)`.
- **Search before calling an idea new.** Before calling an idea new, search `pitower/curriculum_memory` (including `round7_ideas/` and `obstruction_log.jsonl`), and cite what you find.
- **Summary.** End your reply with at most five lines: the move, the bearing, the first lemma, the odds, and the file path.
