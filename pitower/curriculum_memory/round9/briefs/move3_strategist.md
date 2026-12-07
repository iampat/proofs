# Round 9, Move 3: strategy brief for Claude Fable 5.2

The repository is `/Users/ali/workspace/iampat/proofs`. You are the strategist of Round 9 of `PiTower`. The target is that ${}^4\pi$ is not an integer. The owner will not change or park the problem. They want a real change of strategy, not activity.

## Where we are

- Moves 1 and 2 are closed. Read `pitower/curriculum_memory/round9/INDEX.md`, your decisions `fable/move1_decision.md` and `fable/move2_decision.md`, and `move2/outside-statement/statement_v2.md` with its `revision_log.md`.
- Your Move 2 diagnosis: what is missing is a *method*, a theorem that counts a transcendental exponent in full, and listing statements will not find one. The three questions of `statement_v2.md` name the missing method in three forms (Q1 deficit amplification; Q2 a sentence separating ℂ from 𝕄(F_N); Q3 a rank-2 defect-0 result at one named z outside Nesterenko's family).
- **Time.** It is about `2026-12-07T05:30Z`. New work ends at `2026-12-08T00:33:50Z`, so about 19 hours remain. The round-end report needs the last 4 hours.
- The statement goes to an outside reader only if the owner approves; do not plan on a reply this round.

## The question for Move 3

Can the workers attack the method gap directly, as mathematicians would, rather than search for statements?

- **Q3 as a test bed.** Choose the most promising named $z$ for Q3, or for a variant one rank smaller. Ask whether any construction can work there: an auxiliary function, an interpolation determinant, a modular or hypergeometric parametrisation, or a differential system with $e^{i\pi} = -1$ built in. A method that proves Q3 for one named $z$ is new mathematics and the first instance of the missing tool, even though its bearing on ${}^4\pi$ is `none` until it is extended.
- **Q1 in a toy setting.** Take a setting where the answer is known: function fields, power series, $p$-adic, or exponential polynomials with algebraic exponents. Check whether "one forbidden relation forces a second" is ever true there, and why. A toy theorem with a proof that transfers is worth more than another kill.
- **Or something better.** If you see one, say why it beats both.

The decoy rules still apply. Name the bearing honestly. A Q3 result is `none` or `scouting` for the target unless you show how the method extends to the tower tuple. Under `CLAUDE.md` §6.5, rows tagged `none` may take at most 10% of compute unless the owner extends that. Say whether your move needs that extension, so I can ask for it.

## What to write

Write one file, `pitower/curriculum_memory/round9/fable/move3_decision.md`, early, and update it as you go.

1. **The move.** One target with a statement, a bearing, a mechanism, a first lemma testable in an hour, and honest odds, stated once.
2. **Work orders.** 3 to 5 orders for Claude Opus 5.5 workers, under the same rules as Move 2.
   - Each order is self-contained, with a time box of at most 3 hours.
   - Each writes to its own output folder, `pitower/curriculum_memory/round9/move3/<order-id>/`.
   - One order is a breaker. Its breaker should come from another model family if possible; say so, and I will try Gemini 4 Neon.
   - Lean is allowed only in `pitower/formal_lean/PiTower/Staging/`, and only for a first lemma that survives the breaker.
3. **Stop rule.**

## Rules

- **Time:** about 90 minutes for your session.
- **Files:** write only the file above, plus scratch under `pitower/curriculum_memory/round9/fable/scratch/`.
- **Forbidden:** git commands of any kind, even read-only; subagents.
- **Writing:** plain language, no exclamation marks, no superlatives. Mark unchecked mathematics `LLM-audited (unrefereed)`.
- **Novelty:** search `pitower/curriculum_memory` before calling anything new.
- **Final reply:** end with at most five lines: the move, the bearing, the first lemma, the odds, and the file path.
