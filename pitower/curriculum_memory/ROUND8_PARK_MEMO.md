# PiTower Round 8 Park Memo

- **Date:** 2026-12-04 (UTC).
- **Branch / PR:** `pitower/round-8-part2`, [PR #11](https://github.com/iampat/proofs/pull/11); Part 1 merged in [PR #10](https://github.com/iampat/proofs/pull/10).
- **Distance:** unchanged. The weakest named open statement with a kernel-checked implication to ${}^4\pi \notin \mathbb{Z}$ is still the Round 2 reduction: Schanuel's conjecture at $(i\pi, \log\pi, \pi\log\pi, \pi^\pi\log\pi, {}^3\pi\log\pi)$ together with the linear independence of $1, \pi, {}^2\pi, {}^3\pi$ over $\mathbb{Q}$ (`MinimalHypotheses.linIndep_tet3_and_step5_implies_not_int_tet4`).
- **Owner decision (2026-12-04, 11:09Z):** `PARK` **not confirmed**. The owner declined to park `PiTower` and directed work on the same target to continue; this memo does not take effect. It is kept as the record of the recommendation, and its re-entry triggers serve as the success criteria of Round 9 ([`../purposes_round9.md`](../purposes_round9.md)).
- **Recommended outcome (superseded):** `PARK`, pending the owner's confirmation under `CLAUDE.md` §4.2 item 5. The owner chose on 2026-12-04 (UTC) to close Round 8 early and merge PR #11.
- **Report:** [`ROUND8_DISCOVERY_REPORT.md`](ROUND8_DISCOVERY_REPORT.md), with the ideas tried and both cases for stopping. Ledger: [`../README.md`](../README.md), rows R8.0 to R8.15.

## Why PiTower Returns to PARK After Round 8

**Before Round 8.** The reduction dates from Round 2. Rounds 3 to 6 proved barriers (Locks 1 to 4) rather than moving it, and Round 7, a tournament of twelve lenses on the crux, produced no idea card ([`ROUND7_PARK_MEMO.md`](ROUND7_PARK_MEMO.md)).

**Round 8.** The owner extended the project in writing for one hybrid `Discovery` + `Library` round ([`../ADMISSION.md`](../ADMISSION.md)).

- **Waves 1 to 12** attacked the target directly: reformulations of the reduction, Lock 1 audits, the analytic structure of the tower functions, and transcendence-degree engines. Many separators were killed in writing.
- **The one conditional result** is the weakening chain below Round 2 with meet `H_min`. The owner ruled it no movement on 2026-12-02, and the same module proves that each branch of `H_min` alone fails in a Lock 1 model.
- **From Wave 13 on, the crux received no compute.** Fable reported no mechanism at the Wave 12 council, and the conditional crux block was never launched.
- **After the owner's reset of 2026-12-02,** eight `Library` strikes formalized classical transcendence theory, all `bearing: none`.

**Why the outcome is `PARK`.**

1. **Stop is the default** (`CLAUDE.md` §6.6). `ADVANCE` needs movement of the distance; there was none.
2. **Nothing in the round bears on the target beyond R8.1 and R8.2.** R8.1 is ruled no movement. R8.2 is a barrier: it closes the route of proving one branch of `H_min` at a time.
3. **The library cannot reach the target.** It covers $E$-function theory, Mahler's method and Diophantine approximation. No tower of $\pi$ of height 2 or more is known to be a value of an $E$-function or a Mahler function at an algebraic point, so none of these theorems applies to it. The barrier models satisfy every transcendence-degree bound the round proved.
4. **Both cases for stopping** are in the report, written in fresh contexts from the ledger alone (`CLAUDE.md` §6.7).

The kills of Waves 3 to 7 are `LLM-audited (unrefereed)`. The decision does not depend on every kill being right: no candidate mechanism exists to continue from.

## Concrete Re-entry Triggers

The triggers of [`ROUND7_PARK_MEMO.md`](ROUND7_PARK_MEMO.md) stand unchanged, with the handling recommended there: a trigger opens a `Scouting` round of at most one day, which applies the decoy test (`CLAUDE.md` §6.3) and the admission questions before any `Discovery` round. Round 8 adds the following.

1. **A weaker reduction that survives Lock 1.** A published, or kernel-checked, implication to the target from a statement `R′` that is false in every Lock 1 model, including the two of row R8.2. A statement that holds in either model is a decoy, whatever its form.
2. **A crux card.** A one-page mechanism, from inside or outside the repository, that passes tests A1 to A6 of `purposes_round7.md` Part I §5, with a first lemma false at a super-root $t_N$ or in a Lock 1 model. It is read first by the outside reader the owner names. This is the crux block of the Wave 13 council, which never ran.
3. **From the cases for stopping** (union, attributed; the report's assembler's notes apply).
   - A kernel-checked $R'$, implied by the Round 2 reduction, that drops or strictly weakens `PureRelativePredimStep4` and is false in both Lock 1 models of R8.2 (Opus case). This is a sharper form of trigger 1.
   - A refereed zero-defect Schanuel or multiplicity theorem implying $\delta(V_4/V_3) \ge 0$ at $\pi$ (Carbon case).
   - An externally reviewed analytic construction with a separating lemma that holds at $\pi$ and fails in both R8.2 models, at fourth super-roots $t_N$ and under $E_{(\alpha)}$ (both cases). This is trigger 2.
   - A method that certifies the fractional part of ${}^4\pi$ well below the direct computation of about $2.2 \times 10^{18}$ bits (both cases). The conditions of Round 7 trigger 3 apply.
   - **Scouting only.** A digit-free result on a tower of $\pi$ of height 2 or 3, such as $\pi$ and $\pi^\pi$ algebraically independent (Opus case), or rank-3 zero-defect Schanuel for a cousin (Carbon case). These hold in the `T4.2` Lock 1 model, so under `CLAUDE.md` §6.3 they open only a `Scouting` check of whether the method reaches the five-point tuple.
   - Both cases add that further library work, if any, belongs under its own admission, outside PiTower. That is the owner's decision.

### What Is Not a Re-entry Trigger

- **More library strikes.** Further $E$-function, Mahler, Siegel or Diophantine theorems, including Nishioka's general matrix theorem, Beukers' lifting for wide-sense $E$-functions, or André's theory of $E$-operators. They have no bearing on the target (rows R8.5a to R8.13).
- **Engines with more exponentials or another constant,** and anything on the Wave 12 banned list.
- **A new rerun of horizontal waves with the same models.**
- **Further reformulations of `H_min`** that keep one branch true in a Lock 1 model.

## What a Future Round Inherits

- The weakening chain and its Lock 1 countermodels (`Round8Tet4WeakeningChain`).
- The Round 8 library in `PiTower/Verified/`, with provisional novelty tags and the dated prior-art report (`round8_swarm/track1c_2a_prior_art_report_2026-12-02.md`).
- The wave log, the stepping-stone archive and the council memos (`round8_swarm/`).
- The strike workflow and its tools: `scripts/promo_audit.py`, `scripts/fast_staging_check.py`, `prm_search/round8_archive.py`.
- Round 7's crux brief, obstruction log and calibration deck, unchanged.

## Verification Note

- Claude Opus 5.5 assembled this memo on 2026-12-04 (UTC) from the Round 8 files named in the report; no number was recomputed.
- No Lean build, pytest suite, gate or CI job was run while assembling this prose memo. No commit is called verified in this prose (`CLAUDE.md` §6.8); local gates and CI run on the audited commit before sign-off.
- Text checks run on this file: no exclamation mark.
