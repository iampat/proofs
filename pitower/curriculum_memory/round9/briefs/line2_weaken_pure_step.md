# Round 9, Line 2 brief: weakening the pure step (Claude Opus 5.5)

The repository is `/Users/ali/workspace/iampat/proofs`. The target is that ${}^4\pi = \pi^{\pi^{\pi^\pi}}$ is not an integer.

## Goal

Find a statement $R'$ such that:

1. the Round 2 reduction implies $R'$;
2. $R'$ implies the target;
3. $R'$ drops or strictly weakens the pure step (P) of Round 8;
4. $R'$ is false in both countermodels M1 and M2, and so is each condition that $R'$ is a conjunction of.

If you find none, give a written argument for why every candidate of a stated form fails.

## Read

- `pitower/purposes_round9.md` Part I §2, §3 and §6 (Line 2).
- `pitower/formal_lean/PiTower/Verified/Round8Tet4WeakeningChain.lean`: the exact definitions of the lattice nodes, of `PureRelativePredimStep4` and of the meet `H_min`, and the two Lock 1 audits `lock1_t42_kills_lattice_without_pureRelativeStep` (M1) and `lock1_degenerate_kills_pureRelativeStep_alone` (M2).
- `pitower/formal_lean/PiTower/Verified/MinimalHypotheses.lean`: the Round 2 reduction `linIndep_tet3_and_step5_implies_not_int_tet4`.
- `pitower/curriculum_memory/ROUND8_DISCOVERY_REPORT.md`, "Case for Stopping": the Opus case names this goal as a re-entry trigger.

## Method

- **Model check first.** For each candidate $R'$, first decide on paper whether each of its conditions holds or fails in M1 and in M2, using the constructions in the Lean file. A candidate with a condition true in either model is dropped at once, with a one-line reason.
- **Then Lean, only for a candidate that fails in both models.** Write the implications $R \to R'$ and $R' \to$ target in `pitower/formal_lean/PiTower/Staging/Round9Line2.lean`, and the two model failures if the existing model API allows it. Check the file with `pitower/scripts/fast_staging_check.py`.
- **Kinds of candidate to try.**
  - (P) replaced by a statement about a different subspace, or a different pair of heights.
  - (P) replaced by a non-Schanuel analytic statement, such as a size or growth condition, which the algebraic models cannot express.
  - A disjunction whose disjuncts each fail in M1 and M2.
  - Conditions on the tuple with $i\pi$ removed, which Round 8 showed is necessary in one form; check whether that holds for all forms.

## Deliverable

Write `pitower/curriculum_memory/round9/line2/candidates.md`, containing:

- **A candidate table.** For each $R'$: the statement, its verdict in M1, its verdict in M2, the status of $R \to R'$, the status of $R' \to$ target, and whether it is known to imply $R$.
- **The Lean file,** if any candidate reaches that stage, with the output of the fast check.
- **A summary.** At most 5 lines: the best candidate and its status, or the argument that this form of weakening is closed.

Write the file early and update it as you go.

## Rules and time box

- **Time box: 3 hours.**
- **Writes.** Only the files named above, plus scratch under `pitower/curriculum_memory/round9/line2/scratch/`.
- **Forbidden.** Any git command, even a read-only one; edits to `Verified/`; subagents.
- **Honesty.** Mark unchecked mathematics `LLM-audited (unrefereed)`, and report exactly which checks you ran.
- **Payoff.** A kernel-checked $R'$ that meets all four conditions of the goal moves the distance. Nothing less does.
