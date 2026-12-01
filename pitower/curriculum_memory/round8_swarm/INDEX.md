# Round 8 Evolutionary Swarm Index

- **Branch:** `pitower/round-8` (branched from `main` at `9c7036e`)
- **Started (UTC):** `2026-11-30T14:53:53Z`
- **24-Hour Wall-Clock Cap (UTC, extended by owner at `2026-11-30T22:02:55Z` from 12 h):** `2026-12-01T14:53:53Z` (no new discovery waves after `2026-12-01T12:53:53Z`, hour 22.0)
- **Mode:** `Discovery` (owner written 24-hour extension in `pitower/ADMISSION.md`, Gemini 4 family only)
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
- MAP-Elites stepping-stone archive & `<5s` Bucket 0/1/2 scorer (`pitower/prm_search/round8_archive.py`, tested in `pitower/prm_search/test_round8_archive.py`, including `E_alpha_base4` integer decoy guard).

## Wave Log

| Wave | UTC Start | Workers (models) | Track A / B split | Bucket 0 (rejected) | Bucket 1 (archived) | Bucket 2 (candidates) | Notes |
|---|---|---|---|---:|---:|---:|---|
| Phase 0 | `2026-11-30T14:53:53Z` | Neon | setup | 0 | 0 | 0 | Cache fix, spec, admission, draft PR, archive harness |
| Wave 1 | `2026-11-30T14:57:41Z` | 4 Carbon, 4 Argon, 2 Hydrogen, 2 Flash | 6 A / 6 B | 2 | 5 | 5 | All 7 Lean modules passed `fast_staging_check` in 1.5–7.0s (162 theorems); `W1-A1` proved `PiTowerSubspaceSchanuel4 ↔ Round 2`; `W1-A3` formalized L8 `E_alpha`; `W1-B1` collapsed $t_2$ to 1 subspace + $p$-adic double-log bridge; `W1-A4` proved single-moment Mellin scale-blindness; `W1-B6` found Bell-polynomial parity split |
| Wave 2 | `2026-11-30T15:30:00Z` | 3 Carbon, 4 Argon, 3 Hydrogen, 2 Flash | 6 A / 6 B | 2 | 6 | 4 | All 6 Lean modules passed `fast_staging_check` (158 theorems, clean axioms; 1 MAP-Elites eviction of `w1_a6`); `W2-A1` proved exact `i*pi` necessity, `SubspaceSchanuel4 ↔ algIndep5`, and strict Zilber `RelativeSchanuel4` weakening with height-2/3 model separations; `W2-A2` formalized Mellin scale-blindness + two-moment pin; `W2-A3` discovered `f_k(i*pi) = -1` for all `k >= 1` + Borel-Laplace pinning; `W2-B1` formalized pure-binomial `minpoly` / negative $p$-adic cliff + `2^k` Lock-1 barrier for $t_2$; `W2-B2` proved unconditional Six Exponentials transcendence triples on $2^{2^{\pm\sqrt{2}}}, 2^{4^{\pm\sqrt{2}}}$ |
| Wave 3 | `2026-11-30T19:25:00Z` | 4 Carbon, 4 Argon, 2 Hydrogen, 2 Flash | 6 A / 6 B | 2 | 4 | 6 | All 7 Lean modules passed `fast_staging_check` (306 theorems, clean axioms); `W3-A1` proved strict weakening `PiTowerPureStepAndThreeTuple4`, degenerate `δ = -2` Lock-1 model, and unified classical Lock-1 barrier (`SchanuelLe 4 + Strong 4E/6E/AIL + algIndep(e, π) + Defect-1`); `W3-B2` formalized new pure-exponential `5 × 4` Waldschmidt `gm_trdeg_two_five_four` engine proving unconditional `trdeg ≥ 2` on $\{\pi^\pi,\dots,\pi^{\pi^8}\}$ excluding $\pi$; `W3-B1` proved infinite-family Six-Exp (`card ≤ 2`) + `trdeg ≥ 2` on $y_k = 2^{2^{k\sqrt{2}}}$ + Strong 4E/5E barrier; `W3-A3` proved unconditional consequences of ${}^4\pi = N$ and Nesterenko Lock-1 barrier; `W3-A2`/`W3-A6` formalized $f_k(i\pi) = -1$ derivatives, Wronskian $2\pi^2 + i\pi^3$, removable singularity, and Borel monotonicity; `W3-A5`/`W3-B5` cleanly killed weighted bases, Buium $p$-derivations, Khovanskii Pfaffian bounds, Stirling-Binet, and modular forms at $q = \pi^{-\pi}$ |
| Wave 4 | `2026-11-30T20:43:00Z` | 4 Carbon, 4 Argon, 2 Hydrogen, 2 Flash | 6 A / 6 B | 1 | 4 | 7 | All 8 Lean modules passed `fast_staging_check` (335 theorems, clean axioms); `W4-A2` proved the complete weakening diamond below Round 2 with non-disjunctive meet `H_min` (`δ(V₄/V₃) ≥ 0 ∧ (^3 π ∉ ℚ → trdeg ≥ 2)`) and dual Lock-1 (`T4.2` & degenerate) countermodels; `W4-B1` proved pure `5 × 4` `trdeg ≥ 2` on 7 `yTower` values (zero $2^{\sqrt{2}}$ or $\log 2$) + symmetric invariants; `W4-A1` proved pure `5 × 4` `trdeg ≥ 2` on $\{N^\pi,\dots,N^{\pi^7}\}$ under ${}^4\pi=N$ and unconditionally on $\{e^\pi,\dots,e^{\pi^8}\}$ & ${}^3\pi$; `W4-B2` proved `2^(r^r) = (^3 r)^(^3 r)` transcendence, 2-val 6E, 6-val pure `trdeg ≥ 2`, and exact `n = 3` Lock-1 minimality for $t_2$; `W4-B3` proved `PureRelativePredim_PiPowPi` (no degenerate branch) and Lock-1 barrier at $\pi^\pi=36$; `W4-B6` formalized Euler-Shell-Thron $\sqrt{2} < e^{1/e} < t_2 < s_2$ and exact $k \le 4$ boundary; `W4-A4`/`W4-A5`/`W4-B5` eliminated Siegel $E$-functions (rank 25/25), Lambert $W$, Waldschmidt measures, Kontsevich-Zagier periods, and Lucas-Chebyshev Padé |
| Wave 5 | `2026-11-30T21:30:00Z` | 4 Carbon, 4 Argon, 2 Hydrogen, 2 Flash | 6 A / 6 B | 0 | 4 | 8 | All 8 Lean modules passed `fast_staging_check` (362 theorems, clean axioms); `W5-A1` proved unconditional functional Ax-Schanuel (`trdeg_ℂ = 6` on `(s, e^{is}, f_1..f_4)` and arbitrary height `r`); `W5-A2` built unified zero-duplication `PureGmTrdegTwo` (`5 × 4`) engine across 10 exponential families; `W5-A3` & `W5-B3` proved unconditional all-order non-holonomicity for `f_2`, `f_3`, and `x^x` formally closing Siegel-Shidlovskii; `W5-A6` gave complete unconditional height-2 & height-3 rational super-root classification `∀ N ≥ 2`; `W5-B1` formalized general `^4 r = N` duality + Lean Lock-3 $p$-adic non-transfer barrier; `W5-B2` proved complex identity-theorem functional independence of `(z, 2^z, 2^(2^z), 2^(2^{-z}))`, uniform `a^(a^(k√d))`, and exact `n = 3` Lock-1 minimality at `2^(2^√2) = 6`; `W5-A5` completed 15-theorem classical/2024-2026 audit (CDT holonomy, Bai 2026) and proved the Diaz `≤ 1/4` isolation ceiling; `W5-B4`/`W5-B5`/`W5-A4` verified concrete $p$-adic Lock 3 on 124 pairs, `q > 9.78 × 10^{298}` for $\pi^\pi$, and ruled out CM elliptic, Devaney, Pila-Wilkie, and resurgence |
| Wave 6 | `2026-12-01T03:20:00Z` | 4 Carbon, 4 Orchestrator-Argon, 4 Hydrogen | 6 A / 6 B | pending | pending | pending | Zilber rotundity / exponential-variety codimension unification (`dim V = 4 < 5` vs `dim V = 2 < 3` vs rotund decoys), new `5 × 2` (`𝔾_a × 𝔾_m²`) `trdeg ≥ 2` engine (`4` values for `t_2`), Lean metatheorem proving the Diaz/Waldschmidt `≤ 1/4` isolation ceiling (`d·ℓ > t(d+ℓ) → |A+B| ≥ 4t`), `CoupledPiTowerTrdegTwo` (`3 × 2`) on `π^π` (3 values), `e^e` (3 values), and `t_2` (2 exponentials), unconditional `[ℚ(r^r):ℚ] ≥ r.den / log₂(r.den) ≥ 5 × 10^{10}` lower bound for `t_2`, height-4 non-holonomicity `f_4` & `2^(2^z)`, plus LMN/monodromy/600-dps `mpmath.iv` & simultaneous Type-II Hermite-Padé probes |

## Model Quota Log

| Checkpoint | Gemini 4 Neon | Gemini 4 Carbon | Gemini 4 Argon / Orch-Argon | Gemini 4 Hydrogen | Gemini 3.8 Flash |
|---|---|---|---|---|---|
| Phase 0 start (`14:53Z`) | available | available | available | available | available |
| Hour 4.4 (`19:25Z`, post-restart) | active (orchestrator) | active (7 completed) | active (8 completed) | active (5 completed) | active (4 completed) |
| Hour 5.8 (`20:43Z`, post-Wave 3) | active (orchestrator) | active (11 completed) | active (12 completed) | active (7 completed) | active (6 completed) |
| Hour 6.6 (`21:30Z`, post-Wave 4) | active (orchestrator) | active (15 completed, 1 timeout retried) | active (16 completed) | active (9 completed) | active (8 completed) |
| Hour 12.4 (`03:20Z`, post-Wave 5 & 24h extension) | active (orchestrator) | active (19 completed) | `gemini-pro-orchestrator-argon` active (20 completed prior) | active (11 completed) | removed from live catalog after restart (10 completed prior) |
