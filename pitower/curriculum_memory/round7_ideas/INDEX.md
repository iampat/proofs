# Round 7 Tournament Index

**Branch:** `pitower/round-7` (branched from `main` at `26e031e`; draft PR [#9](https://github.com/iampat/proofs/pull/9))
**Started (UTC):** `2026-11-30T03:36:35Z`
**Mode:** `Discovery` (owner override recorded in `pitower/ADMISSION.md`, 24-hour single-round limit)
**Primary target:** There is no integer $N$ with ${}^4\pi = \pi^{\pi^{\pi^\pi}} = N$.
**Part I SHA-256 (`purposes_round7.md`):** `4577f5c56e76bceb250d95b57d519f3f79aac7a52c1f41e33f6f81b60983caf3`

## Distance before Round 7

Weakest kernel-checked hypothesis implying ${}^4\pi \notin \mathbb{Z}$: Schanuel's conjecture at the single 5-tuple $(i\pi, \log\pi, \pi\log\pi, \pi^\pi\log\pi, {}^3\pi\log\pi)$ together with $\mathbb{Q}$-linear independence of $1, \pi, {}^2\pi, {}^3\pi$ (`MinimalHypotheses.linIndep_tet3_and_step5_implies_not_int_tet4`, Round 2).

## Model assignments

- Coordinator and crux brief author: Gemini 4 Neon (`xhigh`)
- Crux brief review: Claude Fable 5.2 (`xhigh`)
- Phase 0 source verification and obstruction log draft: Gemini 4 Argon (`high`)
- Phase 0 breaker calibration cases: Gemini 4 Carbon (`high`)
- Phase 0 numerical controls and ${}^4 e$ benchmark: Claude Opus 5.5 (`max`)
- Generation A lenses (`L2, L3, L4, L7, L8, L11`): Claude Fable 5.2 (`xhigh`), one fresh session per lens
- Generation A lenses (`L1, L5, L6, L9, L10, L12`): Gemini 4 Neon (`xhigh`), one fresh session per lens
- First breaker: Neon (`xhigh`) for Claude cards; Fable (`xhigh`) for Gemini cards
- Second breaker for `ALIVE` or `WOUNDED` cards: Claude Opus 5.5 (`max`)
- Case for stopping: Claude Opus 5.5 and Gemini 4 Carbon, each in a fresh context
- Round report and owner brief: Opus assembles, Neon reviews

## Phase 0 status

| Task | Owner | Deliverable | Status |
|---|---|---|---|
| Source fetch (§9) and Round 4-6 obstruction log entries | Gemini 4 Argon (`high`) | `round7_ideas/phase0_sources_and_log.md`, `round7_ideas/phase0_new_obstructions.jsonl` | done (`3784139`; merged into `obstruction_log.jsonl`) |
| Disguised breaker calibration cards and key | Gemini 4 Carbon (`high`) | `round7_ideas/calibration/calibration_cards.md`, `calibration_key.md` | done (`b522cd7`, `d46e328`) |
| Numerical controls (bases 2, 3, super-roots, ${}^3\pi$, ${}^4 e$) | Claude Opus 5.5 (`max`) | `prm_search/round7_controls.py`, `prm_search/test_round7_controls.py`, `round7_ideas/phase0_controls_benchmark.md` | done (`9cca3e7`, `545a30a`) |
| Crux brief (`R7.1`) | Gemini 4 Neon (`xhigh`) | `curriculum_memory/ROUND7_CRUX_BRIEF.md` | done (revised per Fable M1-M12 and O1-O14) |
| Crux brief review | Claude Fable 5.2 (`xhigh`) | `round7_ideas/crux_brief_review.md` | done (`06c271d`; revisions applied) |

## Breaker calibration ledger

| Breaker model | Disguised dead killed (3/3) | Intact classical passed (1/1) | Planted error caught (1/1) | Certified |
|---|---|---|---|---|
| Claude Fable 5.2 (`xhigh`) | 3/3 (`CAL-1`, `CAL-3`, `CAL-4`) | 1/1 (`CAL-5`) | 1/1 (`CAL-2`, `(2n)!` vs `n!`) | yes (`breaker_cal_fable.md`) |
| Gemini 4 Neon (`xhigh`) | 3/3 (`CAL-1`, `CAL-3`, `CAL-4`) | 1/1 (`CAL-5`) | 1/1 (`CAL-2`, `(2n)!` vs `n!`) | yes (`breaker_cal_neon.md`) |
| Claude Opus 5.5 (`max`) | 3/3 (`CAL-1`, `CAL-3`, `CAL-4`) | 1/1 (`CAL-5`) | 1/1 (`CAL-2`, `(2n)!` vs `n!`) | yes (`breaker_cal_opus.md`) |

## Generation A ledger (12 blind lenses)

| Lens | Model | Path | Outcome | First breaker | Second breaker | Final verdict |
|---|---|---|---|---|---|---|
| L1. Computation and proof length | Gemini 4 Neon (`xhigh`) | `round7_ideas/L1/` | in_progress | pending | pending | pending |
| L2. Integer companion | Claude Fable 5.2 (`xhigh`) | `round7_ideas/L2/` | in_progress | pending | pending | pending |
| L3. Integer-valued functions | Claude Fable 5.2 (`xhigh`) | `round7_ideas/L3/` | in_progress | pending | pending | pending |
| L4. Iteration theory | Claude Fable 5.2 (`xhigh`) | `round7_ideas/L4/` | in_progress | pending | pending | pending |
| L5. Trees and the arithmetic point | Gemini 4 Neon (`xhigh`) | `round7_ideas/L5/` | in_progress | pending | pending | pending |
| L6. Expansions | Gemini 4 Neon (`xhigh`) | `round7_ideas/L6/` | in_progress | pending | pending | pending |
| L7. Zero recognition | Claude Fable 5.2 (`xhigh`) | `round7_ideas/L7/` | in_progress | pending | pending | pending |
| L8. Complex field vs barrier models | Claude Fable 5.2 (`xhigh`) | `round7_ideas/L8/` | in_progress | pending | pending | pending |
| L9. Neighbour morphing | Gemini 4 Neon (`xhigh`) | `round7_ideas/L9/` | in_progress | pending | pending | pending |
| L10. Hypothesis mining | Gemini 4 Neon (`xhigh`) | `round7_ideas/L10/` | in_progress | pending | pending | pending |
| L11. Inside the toolbox (new ingredient) | Claude Fable 5.2 (`xhigh`) | `round7_ideas/L11/` | in_progress | pending | pending | pending |
| L12. Wild card | Gemini 4 Neon (`xhigh`) | `round7_ideas/L12/` | in_progress | pending | pending | pending |

## Generation B and deepening ledger

Populated after Checkpoint 1 (hour 11).

## Model quota log

| Checkpoint | Claude Fable 5.2 | Claude Opus 5.5 | Gemini 4 Neon | Gemini 4 Carbon | Gemini 4 Argon |
|---|---|---|---|---|---|
| Phase 0 start | unknown | unknown | unknown | unknown | unknown |
| Phase A start | unknown | unknown | unknown | unknown | unknown |
| Checkpoint 1 (hour 11) | pending | pending | pending | pending | pending |
| Checkpoint 2 (hour 20) | pending | pending | pending | pending | pending |
