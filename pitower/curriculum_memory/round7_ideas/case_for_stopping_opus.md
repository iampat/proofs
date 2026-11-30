### PiTower after Round 7: the argument for PARK (Claude family)

- **Author:** Claude Opus 5.5, fresh context, under `CLAUDE.md` §6.7. I neither coordinated Round 7 nor owned the crux. **Date:** 2026-11-30.
- **Read only:** `CLAUDE.md` §0, §1, §4, §6; `STRATEGY.md`; `pitower/ADMISSION.md`; `pitower/purposes_round7.md`; `ROUND7_CRUX_BRIEF.md`; `round7_ideas/INDEX.md`; `obstruction_log.jsonl`; `ROUND6_PARK_MEMO.md`.
- **Checks run:** none. I ran no build, test, gate or CI job. "Kernel-checked" below reports what the ledger records.

**Recommendation: PARK PiTower.** The distance has not moved since Round 2, Round 7 produced no idea card, and the ledger offers no ground for an extension.

#### 1. Distance

Before and after Round 7: Schanuel's conjecture at the one tuple $(i\pi, \log\pi, \pi\log\pi, \pi^\pi\log\pi, {}^3\pi\log\pi)$, plus the linear independence of $1, \pi, {}^2\pi, {}^3\pi$ over $\mathbb{Q}$ (`MinimalHypotheses.linIndep_tet3_and_step5_implies_not_int_tet4`, Round 2, recorded as kernel-checked). `INDEX.md` records no change and nothing added to `PiTower/Verified/`.

#### 2. What the ledger shows

- **Rounds 1 to 6.** The reduction dates from the first two hours; later rounds added barriers instead: Locks 1 to 4, kernel-checked except two parts in prose, and the written analyses behind stop-list items 7 to 14. No ledger row claims new mathematics. Round 7 reopened the target with no Round 6 trigger fired.
- **Round 7** tested whether the owner's first two models, Fable and Neon, can produce an idea that survives the known barriers. Twelve lenses ran, four of them new to the project, with calibrated breakers. In Generation A every lens ended in a written kill; no idea card was emitted. In Generation B the other family tried to resurrect each lens and confirmed every kill, with corrections. The breaking phases had no input.
- **Limits.** The Claude family worked blind only on L2, L3, L4, L7, L8 and L11; on the other six lenses its result started from the Gemini kill. Generation B on those first six went to Neon, which had already run them as fallback. All kills are written analyses, LLM-audited and unrefereed. PARK does not depend on every kill being right: there is no card to continue from.

#### 3. Why no realistic lever is in reach

The kills reach the crux from different directions.

- **Analytic invariants do not see $\pi$.** Iteration invariants vary continuously with the base and cannot tell $\pi$ from a super-root $t_N$ (L4). The properties of the complex exponential field that L8 examined, and holomorphy, hold in models where the fourth tower is an integer, one of them an entire exponential that fails only $E'(0) = 1$. The consequences L10 derived from ${}^4\pi = N$ also hold in the Lock 1 models or at $t_N$.
- **Zero tests, expansions and bit extraction** assume Schanuel's conjecture, need ${}^4\pi$ to the units digit, or take infeasible time (L1, L6, L7).
- **Constructions fall short.** Integer-valued-function bounds stay below the needed exponent (L3). The arithmetic point $s = 0$ brings factorial denominators, and the one new coupling found in Generation B cannot tell base $\pi$ from base 2 (L5, L11). Integer companions need structure the tower lacks, or must already separate $\pi$ from $t_N$ (L2).
- **Neighbours do not transfer** (L9). Even the rationality of the number whose fourth tower is 2 is open.

This matches tests A1 to A4: a proof must tie complex analysis to $\exp'(0) = 1$ and $e^{i\pi} = -1$ at full precision, and no known theorem does so for any tower of $\pi$ of height 2 or more. Computation offers no known route: direct evaluation needs about two thousand times the precision of the record computation of $\pi$.

I see no realistic chance that a rerun with the same models moves the distance.

#### 4. Why an eighth round goes against the rules

- **PARK is the default (`CLAUDE.md` §6.6).** The target fails admission questions 1, 2 and 5. `ADMISSION.md` limited the override to one round, expected no survivor and then PARK, and requires movement or a new written extension for another round.
- **The named ground for an extension is absent.** The rules give one: a survivor with a proved first lemma, seen by an outside reader (`purposes_round7.md` §8). There is no card at all. A ground found afterwards would repeat `STRATEGY.md` §7 item 2: a barrier that redirects instead of stopping.
- **Subgoal displacement (`CLAUDE.md` §1, item 4).** What remains is by-products with bearing `none` (the neighbour table, the L10 exclusion of ${}^4\pi = m^k$ for small $m$) and Library work (the unfinished five exponentials formalisation). Rounds 4 to 6 show the result: kernel-checked work around the target, reported as progress toward it (`STRATEGY.md` §5).

#### 5. What would justify reopening

A change from outside the repository:

1. **A weaker reduction:** a published proof that weakens either half of the Round 2 reduction. My own inference, not the ledger's: the linear-independence half alone implies $\pi^\pi \notin \mathbb{Q}$, which is open.
2. **A sign that the crux is reachable:** a refereed, digit-free proof about a tower of $\pi$ of height 2 or 3, such as $\pi^\pi \notin \mathbb{Q}$, or one of the rank-3 zero-defect Schanuel instances of Round 6 trigger 1. These settle cousins, not the target.
3. **Computation:** an algorithm that decides whether $\exp(\theta)$ is an integer in time well below full-precision evaluation, or hardware that makes that evaluation feasible. Low space alone, as in Round 6 trigger 3, is not enough (L1).
4. **An outside mechanism** that passes tests A1 to A6, with a first lemma false at a super-root or in a Lock 1 model.

Not triggers: Mathlib support for the five exponentials theorem (Library work), neighbour results, or a rerun with the same models.

#### 6. Decision

PARK PiTower after Round 7, pending the owner's confirmation (`CLAUDE.md` §4.1).
