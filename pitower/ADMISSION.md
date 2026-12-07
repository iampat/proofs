# PiTower: admission memo (Rounds 7 to 9)

**Round 9 Extension (owner decision, 2026-12-04):**
- **Decision (owner, 2026-12-04T11:09Z):** do **not** park `PiTower`. The Round 8 recommendation of `PARK` ([`curriculum_memory/ROUND8_PARK_MEMO.md`](curriculum_memory/ROUND8_PARK_MEMO.md)) is not confirmed. Work on the same target continues in **Round 9** ([`purposes_round9.md`](purposes_round9.md)), `Discovery` mode. This is the written extension of `CLAUDE.md` §6.6.
- **Scope:** all compute on the crux (Line 1, crux cards; Line 2, weakening the pure step). No `Library` strikes. The 10% cap on `none` rows (`CLAUDE.md` §6.5) applies again.
- **Go (owner, 2026-12-07T01:06Z, by message):** break the plateau with a change of exploration strategy. Claude Fable 5.2 sets the strategy for each move (what to attack next, and why it can work); a group of Claude Opus 5.5 workers carries out the tasks; Fable reads the results and sets the next move. Recorded as approval of the spec, with Part II §9 and §10 changed to this structure; Part I unchanged.
- **Limit:** from the go to `2026-12-08T04:33:50Z`, the end of the window granted in writing on 2026-12-01, the limit proposed with the spec; the owner did not set another. No new work after `2026-12-08T00:33:50Z`.
- **Admission questions:** unchanged. The target still fails questions 1, 2 and 5 of the Round 7 record below; Round 9 runs under this written owner override.
- **SHA-256 of Part I of `purposes_round9.md` (draft of 2026-12-04):** `6ec89b4cb3e698463f0b6426ef8b9660c7469c0505b07e3c1dd34c7bf2e289cc` (11607 bytes, `extract_generic_purposes_part1_bytes`). A change to Part I after the owner's approval needs the owner's written approval and a new hash here.


**Round 8 Extension (owner decision, 2026-11-30):**
- **Decision (owner, 2026-11-30):** merge PR #9 (Round 7), do **not** park `PiTower`, and grant a written extension (`CLAUDE.md` §6.6) for **Round 8** ([`purposes_round8.md`](purposes_round8.md)) in `Discovery` mode.
- **Limit set by the Round 8 extension:** originally **12 hours** wall-clock (`2026-11-30T14:53:53Z` to `2026-12-01T02:53:53Z`); extended in writing by the owner at `2026-11-30T22:02:55Z` to 24 hours; **extended in writing by the owner at `2026-12-01T04:33:50Z` for the next 7 days** (new wall-clock cap **`2026-12-08T04:33:50Z`**; no new discovery waves launched after **`2026-12-08T00:33:50Z`**, leaving 4 hours for final selective `Verified/` promotion, fresh-context `Case for stopping`, Round 8 report, and full CI sign-off).
- **Model & Steering Governance (updated in writing by the owner at `2026-12-01T11:51Z`; superseded by the `2026-12-02T18:14Z` Plateau-Breaking Reset below):**
  - **Plateau-Breaking Governance Reset (owner decision, `2026-12-02T18:14Z`, following the blind three-agent Fable 5.2 / Opus 5.5 / Neon think tank):**
    1. **Automated mechanical audit + lightweight statement check:** Move unused-binder analysis, dead-import checks, Gate 4 regex, plain-language scans, docstring presence, and short-name collision checks into `scripts/promo_audit.py` run by workers before submission. Retire the mandatory two-round per-wave Fable + Carbon Council; replace it with mechanical checks + one ~15-minute statement-only audit (`Claude Opus 5.5`) + single-round steering (Round 2 only on a concrete written disagreement). Promotion and CI trail rather than blocking the next strike step.
    2. **Freeze `gemini-4-carbon` quota:** Remove `gemini-4-carbon` from routine post-wave councils immediately; reserve its remaining 15% quota strictly for the mandatory end-of-round `Case for stopping` (`CLAUDE.md` §6.7) and at most one O1 specification check.
    3. **Stateful Fable Bottleneck Seat (48-hour kill gate):** Move `Claude Fable 5.2` from reviewer-only into a standing, stateful multi-wave execution seat (`Gemini 4 Neon` `xhigh` fallback) attacking the single indivisible mathematical crux of a Strike target (no one-wave line cap), subject to a hard 48-hour kill gate on checked progress.
    4. **Strike-Team topology & declared tracks (retiring 6-slot horizontal waves and sweep/module counts):** Focus remaining time before the `2026-12-08T00:33:50Z` cutoff on **Track 1 (`Library` mode — `bearing: none` on `⁴π ∉ ℤ`)**: (a) Mahler's 1933 Thue-Mahler equation, (b) Fable-led Chudnovsky strike (`algIndep ℚ π (Γ(1/4))`, 48h schedule/multiplicity gate, falling back to lemniscate `ϖ` and `Γ(1/4)²/√π` transcendence), and (c) external benchmark audit (`leanprover/lean-eval`, authorized to read and prepare ports; never submit externally without explicit owner sign-off) plus overdue §6.9 prior-art searches; paired with **Track 2a (bounded 24-hour `Scouting` sprint)**: triage `google-deepmind/formal-conjectures` against the verified stack and audit the pending Sept 2026 `μ(π) = 2` preprint on Tao's table.
    5. **Owner `H_min` Ruling (`Round8Tet4WeakeningChain.lean`):** Confirmed — `PiTowerPureStepAndConditionalTowerTrdeg2` (`H_min`) counts as **no distance movement** on `⁴π ∉ ℤ` (recorded as the exact wording of the crux; `⁴π ∉ ℤ` remains parked in place at the Round 2 distance `MinimalHypotheses.linIndep_tet3_and_step5_implies_not_int_tet4`).
  - *(Historical `2026-12-01T11:51Z`–`2026-12-02T18:14Z` governance: Hybrid Mode Approach 2 + Approach 3 with two-round Fable + Carbon Councils governed Waves 13–23 and Promos 7–15; Approach 3 promotions remain explicitly authorized tagged `bearing: none` with zero distance claim, overriding the 10% `none` cap in `CLAUDE.md` §6.5 while leaving Part I §4 standards unchanged.)*
- **Balanced target scope:** 50% direct ${}^4\pi \notin \mathbb{Z}$, 50% size-free barrier cousins ($t_2 \notin \mathbb{Q}$, $\pi^\pi \notin \mathbb{Q}$, $2^{2^{\sqrt{2}}} \notin \mathbb{Q}$), using a three-bucket Quality-Diversity stepping-stone archive (Bucket 0 reject, Bucket 1 niche-capped `Staging/` + JSONL archive, Bucket 2 promote to `Verified/` on kernel-checked distance movement, Part I decoy-breaking separation, or council-approved Approach 3 library pillars tagged `bearing: none`).
- **Admission questions:** unchanged — the primary target still fails questions 1, 2, and 5 below; Round 8 runs under this written owner override.
- **Round 8 closed early (owner decision, 2026-12-04 UTC):** after Strike 8, the owner chose to close Round 8 and merge PR #11. Distance unchanged. Recommended outcome `PARK` ([`curriculum_memory/ROUND8_PARK_MEMO.md`](curriculum_memory/ROUND8_PARK_MEMO.md)); the owner declined it the same day (Round 9 extension above).
- **SHA-256 of Part I of `purposes_round8.md`:** `a1cd993b85ea60d02cc39fb815fa7448a0dcb07b0f25ede9a9f60d9b75856163` (10958 bytes, `extract_generic_purposes_part1_bytes`).

---

## Round 7 Admission Record (Historical, 2026-11-29)

**Date:** 2026-11-29. **Mode:** `Discovery`. **Target:** ${}^4\pi = \pi^{\pi^{\pi^\pi}} \notin \mathbb{Z}$, unchanged.

## Owner decision

- **Decision (owner, 2026-11-29):** keep working on the same problem. It is the only problem. One 24-hour round follows: Round 7 ([`purposes_round7.md`](purposes_round7.md)).
- **This is an override.** The target fails questions 1, 2 and 5 below. `CLAUDE.md` §6.1 lets the owner override a failed admission in writing; this memo is that record.
- **Limit set by the override:** one round of 24 hours. A further round needs the distance to have moved, or a new written extension (`CLAUDE.md` §6.6).
- **PiTower was parked after Round 6.** No re-entry trigger of the Round 6 park memo has fired. Round 7 is owner-directed.

## The seven questions

| # | Question | Answer | Passes |
|---|---|---|---|
| 1 | **Certificate shape.** What finite object would settle the target, and which checker accepts it? | One is known: a computation of ${}^4\pi$ to about $2.2 \times 10^{18}$ bits. It is far out of reach. No structural certificate is known. | No |
| 2 | **No known barrier, and a known mechanism.** | Four families of barriers are proved (Locks 1 to 4). No mechanism is known. Nothing digit-free is known about any single tower of $\pi$ of height 2 or more. | No |
| 3 | **Monotone metric.** | The weakest kernel-checked hypothesis that implies the target. It has not moved since Round 2, and Round 6 proved that the named rank conjectures cannot move it. This round is not expected to move it. | Weakly |
| 4 | **External statement and referee.** | The statement is a standard open example in transcendental number theory. No outside referee is arranged. Any live mechanism goes to an outside reader before anything is claimed; the owner names that reader. | Partly |
| 5 | **Search fit.** Can candidates be generated and scored at volume, with a scorer that runs in seconds? | Ideas can be generated at volume. The scorers exist: the barrier models, the super-root decoys, and the controls at bases 2 and 3. No search space of certificates exists. | No |
| 6 | **Calibration.** | The breakers are calibrated in Phase 0 on disguised cases: three dead mechanisms restated in another lens's vocabulary, and one correct classical argument with and without a planted error (`purposes_round7.md` §13). There is no solved neighbour of the same shape to reproduce. | Partly |
| 7 | **Budget and kill criteria.** | 24 hours, one round. Checkpoints at hours 11 and 20. No live card at hour 20: nothing is formalised and the round ends with its report. | Yes |

## What the round may and may not claim

- **Only one thing moves the distance:** a kernel-checked weakening of the Round 2 reduction, or the target itself.
- **A survivor** is a card that passes every test of `purposes_round7.md` §5 and whose first lemma, the separating step, is proved by the kernel or by a certified computation. A survivor does not move the distance. It is reported as a mechanism, and it is grounds only for asking the owner for one more round, after an outside reader has seen it.
- **The expected outcome is no survivor.** In that case the round reports what was tried, and the outcome is `PARK` unless the owner extends.

## Part I is pinned

- **SHA-256 of Part I of `purposes_round7.md`:** `4577f5c56e76bceb250d95b57d519f3f79aac7a52c1f41e33f6f81b60983caf3`
- Computed with the project's Part I extractor (`extract_generic_purposes_part1_bytes` in `scripts/verify_round_integrity.py`), 15050 bytes.
- The tests, the stop-list and the definition of a survivor are in Part I. Changing any of them during the round needs the owner's written approval and a new hash here.

## Dependencies

No new external package or dataset is planned. Any that a card needs passes the owner's dependency-origin and licence review before it is used, and is recorded here.
