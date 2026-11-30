# Round 8 Evolutionary Swarm Index

- **Branch:** `pitower/round-8` (branched from `main` at `9c7036e`)
- **Started (UTC):** `2026-11-30T14:53:53Z`
- **12-Hour Wall-Clock Cap (UTC):** `2026-12-01T02:53:53Z` (no new discovery waves after `2026-12-01T01:23:53Z`, hour 10.5)
- **Mode:** `Discovery` (owner written 12-hour extension in `pitower/ADMISSION.md`, Gemini 4 family only)
- **Part I SHA-256 (`purposes_round8.md`):** `a1cd993b85ea60d02cc39fb815fa7448a0dcb07b0f25ede9a9f60d9b75856163`
- **Targets (50/50 split):**
  - **Track A (50%):** Primary target ${}^4\pi = \pi^{\pi^{\pi^\pi}} \notin \mathbb{Z}$
  - **Track B (50%):** Size-free barrier cousins $t_2 \notin \mathbb{Q}$, $\pi^\pi \notin \mathbb{Q}$, $2^{2^{\sqrt{2}}} \notin \mathbb{Q}$

## Distance before Round 8

Weakest named open statement with a kernel-checked implication to ${}^4\pi \notin \mathbb{Z}$: Schanuel's conjecture at $(i\pi, \log\pi, \pi\log\pi, \pi^\pi\log\pi, {}^3\pi\log\pi)$ together with $\mathbb{Q}$-linear independence of $1, \pi, {}^2\pi, {}^3\pi$ (`MinimalHypotheses.linIndep_tet3_and_step5_implies_not_int_tet4`, Round 2).

## Phase 0 Infrastructure (`R8.1`)

- Local Lake artifact cache enabled (`enableArtifactCache = true` in `pitower/formal_lean/lakefile.toml`, populated 4.3 GB under `~/.elan/toolchains/leanprover--lean4---v4.36.0/lake/cache`).
- Worktree copy-on-write hydration script (`pitower/scripts/hydrate_lean_cache.sh`).
- Fast cached single-file Staging checker (`pitower/scripts/fast_staging_check.py`, tested in `pitower/scripts/test_fast_staging_check.py`: ~1.5s elaboration + `#print axioms` importing `PiTower.Verified.MinimalHypotheses`, ~150ms on `Scratch.lean`).
- CI Lake artifact cache wired in `.github/workflows/verify.yml` alongside `leanprover/lean-action@v1` (`use-github-cache: true`).
- MAP-Elites stepping-stone archive & `<5s` Bucket 0/1/2 scorer (`pitower/prm_search/round8_archive.py`, pending Step 3).

## Wave Log

| Wave | UTC Start | Workers (models) | Track A / B split | Bucket 0 (rejected) | Bucket 1 (archived) | Bucket 2 (candidates) | Notes |
|---|---|---|---|---:|---:|---:|---|
| Phase 0 | `2026-11-30T14:53:53Z` | Neon | setup | 0 | 0 | 0 | Cache fix, spec, admission, draft PR, archive harness |
| Wave 1 | `2026-11-30T14:57:41Z` | 4 Carbon, 4 Argon, 2 Hydrogen, 2 Flash | 6 A / 6 B | 2 | 5 | 5 | All 7 Lean modules passed `fast_staging_check` in 1.5–7.0s (162 theorems); `W1-A1` proved `PiTowerSubspaceSchanuel4 ↔ Round 2`; `W1-A3` formalized L8 `E_alpha`; `W1-B1` collapsed $t_2$ to 1 subspace + $p$-adic double-log bridge; `W1-A4` proved single-moment Mellin scale-blindness; `W1-B6` found Bell-polynomial parity split |
| Wave 2 | `2026-11-30T15:30:00Z` | 3 Carbon, 4 Argon, 3 Hydrogen, 2 Flash | 6 A / 6 B | pending | pending | pending | N6 cross-niche recombinations (`W1-A3+A4`, `W1-B3+B6` Six/Four Exp, `W1-B1+B4`, `W1-A2+A6`), `i*pi` necessity, 7-adic $2^{2^{\sqrt{2}}}$, complex roots of ${}^4 z = 2$, nonlinear ODE / zeta-gamma probes |

## Model Quota Log

| Checkpoint | Gemini 4 Neon | Gemini 4 Carbon | Gemini 4 Argon | Gemini 4 Hydrogen | Gemini 3.8 Flash |
|---|---|---|---|---|---|
| Phase 0 start | unknown | unknown | unknown | unknown | unknown |
