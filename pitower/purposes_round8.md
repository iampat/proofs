# PART I — MATHEMATICAL PROBLEM, SEARCH SPACES & GUARDRAILS

## 1. Targets, Owner Extension, and Stance

**Primary target (unchanged).** There is no integer $N$ with ${}^4\pi = \pi^{\pi^{\pi^\pi}} = N$.

**Balanced size-free cousin targets (50% of search budget).** Three open statements on the other side of the same defect-1 exponential-field barrier without the $2.2 \times 10^{18}$-bit computational wall:
1. **$t_2 \notin \mathbb{Q}$:** for every rational $r > 0$ that is not an integer, ${}^4 r \ne 2$ (all values at most $2$; height 3 is proved structurally, height 4 is open).
2. **$\pi^\pi \notin \mathbb{Q}$:** height 2 on base $\pi$ (requires rank-3 zero-defect complex Schanuel rather than rank 5).
3. **$2^{2^{\sqrt{2}}} \notin \mathbb{Q}$:** purely real nested power with algebraic base and algebraic inner exponent (requires rank-3 zero-defect real Schanuel).

**Owner decision (2026-11-30).** Do not park `PiTower`. Extend `Discovery` mode by one 12-hour round (Round 8) using the Gemini 4 model family: a strong orchestrator driving waves of short-lived, fast, smaller models with prompt diversity, backed by mechanical verification and a three-bucket Quality-Diversity stepping-stone archive so partial improvements can survive and recombine without crowding permanent theorems.

**Expectation, stated once.** These problems sit at the level of Schanuel's conjecture, and the round may finish without settling any of them. The round is designed so that stepping stones are kept for recombination without self-deception, every negative result is logged, and only verified distance movement or decoy-breaking lemmas enter the permanent corpus.

## 2. Current Distance

The weakest named open statement with a kernel-checked implication to ${}^4\pi \notin \mathbb{Z}$ remains the Round 2 reduction: Schanuel's conjecture at the single tuple $(i\pi, \log\pi, \pi\log\pi, \pi^\pi\log\pi, {}^3\pi\log\pi)$, together with the $\mathbb{Q}$-linear independence of $1, \pi, {}^2\pi, {}^3\pi$.

A Round 7 note (Lens L12, prose only, not kernel-checked) observed that stating Schanuel's inequality in subspace predimension form on the $\mathbb{Q}$-span of that 5-tuple drops the explicit linear-independence premise. Formalizing and testing whether genuinely weaker or structurally distinct backward reductions exist is an immediate Round 8 task.

## 3. Crux

**The crux is one statement:** an argument, valid in the complex (or real) numbers, that excludes at least one of the four target relations

$${}^3\pi \cdot \log\pi = \log N \quad (N \in \mathbb{Z}), \qquad {}^3 r \cdot \log r = \log 2 \quad (r \in \mathbb{Q}_{>0}\setminus\mathbb{Z}),$$
$$\pi \cdot \log\pi = \log(a/b) \quad (a, b \in \mathbb{Z}_{>0}), \qquad 2^{\sqrt{2}} \cdot \log 2 = \log(a/b) \quad (a, b \in \mathbb{Z}_{>0}),$$

and that fails in every known barrier model (Locks 1–4), at every fourth super-root $t_N$, and under the isotropic holomorphic rescaling $E_{(\alpha)}(z) = \exp(\alpha z)$ at $\alpha = \pi/t_N$.

## 4. Admissibility Tests and Three-Bucket Quality-Diversity Rule

Every candidate produced in Round 8 is evaluated mechanically against six admissibility tests (A1–A6, carried forward from Round 7) and sorted into three buckets:

- **A1 (Complex/real analysis):** uses an analytic estimate, limit, or size bound false in countable and continuum defect-1 exponential-field models.
- **A2 (Exact base pinning):** uses an exact property of the base ($\exp'(0) = 1$ coupled with $e^{i\pi} = -1$ for $\pi$, or exact rationality / algebraicity for $r$ and $2^{\sqrt{2}}$) that fails at decoys (super-roots $t_N$ and rescaled exponentials $E_{(\alpha)}$).
- **A3 (Infinite-order safe):** does not assume finite growth order, linear differential equations, or Mahler functional equations for iterated exponentials.
- **A4 (Outside algebraic-group tangent bounds):** is not a commutative algebraic-group homomorphism with algebraic tangent data in any dimension.
- **A5 (Negative controls):** must not conclude non-integrality at base $2$ (${}^4 2 = 65536$) or base $3$ (${}^4 3 \in \mathbb{Z}$), and must fail at real fourth super-roots $t_N$ (and rational approximations matching a cousin value).
- **A6 (Positive controls):** transplanted to ${}^3\pi$, ${}^4 e$, or rational towers ${}^4(5/2)$, must agree with certified values.

**Three-Bucket Sorting:**

| Bucket | Criterion | Disposition |
|---|---|---|
| **0. Reject** | Fails mechanical verification, fails a negative control (`A5`), contains an unproved assumption hidden as an axiom, or duplicates an existing entry | Discarded immediately; failure reason logged if novel |
| **1. Stepping-Stone Archive** | Mechanically verified partial lemma, unusual analytic or algebraic identity, or partial backward reduction $P \to Q$ on the backward tree from a target, even if it does not yet break a decoy alone | Retained in the niche-capped Quality-Diversity archive (at most 3 entries per `(target, niche)` cell) so later workers can recombine stepping stones without flooding prompts or permanent builds |
| **2. Promote** | Either (a) a kernel-checked backward reduction strictly weakening or restructuring a sufficient condition $R' \to T$, (b) a separating lemma proved to hold at the target and fail at a named decoy (`t_N` or Lock 1 / $E_{(\alpha)}$), or (c) a proof settling one of the four targets | Promoted to the permanent verified library and reported under its exact bearing tag |

## 5. Cumulative Stop-List (Rounds 3–7)

Do not repeat closed dead ends verbatim without naming a concrete new ingredient or recombination:

1. **Rounds 3–6 Locks 1–4 & Stop-list 1–14:** defect-1 exponential-field algebra (LW, GS, Baker, AIL, Strong 4E/5E/6E), Diaz–Roy Structural Rank, ordered real-closed exponential fields without derivative-scale trig control, commutative algebraic groups $\mathbb{G}_a^{d_0} \times \mathbb{G}_m^{d_1}$ with algebraic tangent data, rational-base Galois-conjugate torus branches, D-finite / Mahler equations, 1- and several-variable auxiliary polynomials at $\pi$ or $(\pi,\dots,\pi)$, 2-variable Kronecker / $\bar\partial$ / Arakelov slopes, coupled Laurent determinants, Pila–Wilkie single-point counting, Padé / hypergeometric / CMF constructions for $\pi$-constants, linear forms in logarithms / $abc$ / $p$-adic logs at convergents, and direct computation below $2.213 \times 10^{18}$ bits.
2. **Round 7 Lenses L1–L12 (written kills, LLM-audited):** bit-window / low-space streaming feasibility without $o(p^*)$-time algorithms (`L1`); CM, non-CM modular, Pisot, Rademacher, and locally constant integer companions (`L2`); Pólya / Gelfond / Buck integer-valued functions and order-2 bilinear maps (`L3`); Kneser / Abel / Schröder / Écalle / Ruelle iteration invariants (`L4`); $s = 0$ rooted-tree congruences and chart changes to remove factorial denominators (`L5`); classical digit and series expansions (`L6`); Richardson / Macintyre–Wilkie zero tests (`L7`); complex exponential-field axioms and properties surviving $E_{(\alpha)}(z) = e^{\alpha z}$ (`L8`); one-step neighbour bridges across mechanisms M1–M6 (`L9`); pure consequence mining (`L10`); $s = 0 \to \log\pi$ auxiliary constructions including the base-blind family $h_r(s)$ and base-dependent variants R1–R6 (`L11`); and analogies lacking a decoy-breaking first lemma (`L12`).

## 6. Evolutionary Search Niches

Each wave splits compute evenly between **Track A** (direct ${}^4\pi \notin \mathbb{Z}$) and **Track B** (size-free cousins $t_2 \notin \mathbb{Q}$, $\pi^\pi \notin \mathbb{Q}$, $2^{2^{\sqrt{2}}} \notin \mathbb{Q}$), across six complementary niches:

| Niche | Goal of micro-workers in this niche |
|---|---|
| **N1. Backward reductions** | Prove formal implications $P \to T$ (or $P \to Q$ along an existing backward chain), testing subspace Schanuel forms, analytic-rigidity hypotheses, transcendence-degree drops, and non-Schanuel sufficient conditions |
| **N2. Derivative-pinning & archimedean coupling** | Search for identities or inequalities that genuinely break under the rescaling $E_{(\alpha)}(z) = e^{\alpha z}$ ($\alpha \ne 1$) and at super-roots $t_N$ |
| **N3. Integral, contour, & functional-equation probes** | Propose explicit analytic integrals, residues, Mellin/Laplace transforms, or functional identities evaluated numerically on $\pi$, $t_N$, $2$, $3$, ${}^3\pi$, ${}^4 e$, and cousin constants |
| **N4. Diophantine, Padé, & approximation structure on cousins** | Attack the size-free targets $t_2 \notin \mathbb{Q}$, $\pi^\pi \notin \mathbb{Q}$, and $2^{2^{\sqrt{2}}} \notin \mathbb{Q}$ with explicit approximation, height, or zero-multiplicity constructions testable at full precision |
| **N5. Algebraic-analytic hybrids & transcendence criteria** | Explore non-group / non-linear auxiliary families, exponential polynomials with coupled differential/shift operators, and criteria escaping the $1/\Gamma(M' + 1)$ Jensen pincer |
| **N6. Cross-niche recombination** | Sample 2–4 archived Bucket-1 stepping stones from different niches and attempt to combine them into a stronger reduction or a decoy-breaking lemma |

## 7. Deliverables

| ID | Deliverable | Bearing |
|---|---|---|
| R8.1 | Caching and fast verification infrastructure for high-volume short-lived probes | `tool` (consumer: R8.2, R8.3) |
| R8.2 | Niche-capped Quality-Diversity stepping-stone archive and multi-wave telemetry | `crux` |
| R8.3 | Promoted backward reductions or separating lemmas verified by the kernel or dual-method computation | `reduction` or `crux` (only when mechanically verified) |
| R8.4 | Primary target ${}^4\pi \notin \mathbb{Z}$ and size-free cousins ($t_2 \notin \mathbb{Q}$, $\pi^\pi \notin \mathbb{Q}$, $2^{2^{\sqrt{2}}} \notin \mathbb{Q}$) | `open` (`new mathematics` only after outside review and owner approval) |

## 8. Sources

Checked on 2026-11-30 against Rounds 2–7 reports and Round 7 lens records:
- S. Lang, *Introduction to Transcendental Numbers*, 1966.
- M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, 2000.
- P. Philippon, "Critères pour l'indépendance algébrique", 1986.
- Yu. V. Nesterenko, "Modular functions and transcendence questions", 1996.
- B. Zilber, "Pseudo-exponentiation on algebraically closed fields of characteristic zero", 2005.
- J. Kirby, "Exponential algebraicity in exponential fields", *Bull. London Math. Soc.* 42 (2010), arXiv:0810.4285.
- M. Bays and J. Kirby, "Pseudo-exponential maps, variants, and quasiminimality", *Algebra & Number Theory* 12 (2018), arXiv:1512.04262.
- J. Sondow and D. Marques, "Algebraic and transcendental solutions of some exponential equations", *Ann. Math. Inform.* 37 (2010), arXiv:1108.6096.
- D. Marques and J. Sondow, "The Schanuel Subset Conjecture implies Gelfond's Power Tower Conjecture", 2012, arXiv:1212.6931.
- F. Calegari, V. Dimitrov, and Y. Tang, arithmetic holonomy bounds (2024–2025, arXiv:2408.15403, arXiv:2510.04156).

# PART II — MULTI-MODEL EVOLUTIONARY SWARM & EXECUTION INSTRUCTIONS

## 9. Mode, Time Cap, and Gemini 4 Model Roster

- **Mode:** `Discovery` (owner written extension recorded in `pitower/ADMISSION.md`, 2026-11-30).
- **Time Cap:** **12 hours** wall-clock from Phase 0 start (recorded in UTC in `pitower/curriculum_memory/round8_swarm/INDEX.md`). Stop launching new discovery waves no later than hour 10.5 so round-end reporting, fresh-context stopping review, Gates 1–6, CI, and sign-off finish within the 12-hour window.
- **Model Family:** **Gemini 4 family only** (`antigravity` provider), per owner direction (2026-11-30). Single-family execution uses Lean's C++ kernel, automated decoy filters, and CI Gates 1–6 + `lake comparator` as the authoritative verifier (`CLAUDE.md` §3.2).

| Role | Model | Effort (`thought_level`) | Purpose |
|---|---|---|---|
| Orchestrator, synthesizer, promoter | `gemini-4-neon` | `xhigh` | Curates the MAP-Elites archive, mutates prompts between waves, evaluates survivors, promotes verified reductions/lemmas to `Verified/` |
| Strong micro-workers (backward reductions & hard Lean proofs) | `gemini-4-carbon` | `high` / `medium` | Short-lived Lean `Staging/` backward reductions and non-trivial analytic probes |
| High-volume micro-workers (diverse exploratory probes) | `gemini-4-argon` | `high` / `medium` | Fast short-lived probes across Niches N1–N6 with randomized prompt perturbations |
| High-randomness micro-workers (lateral guesses & recombination) | `gemini-4-hydrogen` / `gemini-3.8-flash` | `medium` / `high` | High-variance short-lived guesses, formula proposals, and cross-niche combinations filtered mechanically in `<5s` |
| End-of-round `Case for stopping` | `gemini-4-carbon` (fresh context) | `high` | Writes the unedited case for `PARK` from the Round 8 ledger alone (`CLAUDE.md` §6.7) |

## 10. Caching and Fast Verification Pipeline (`R8.1`)

- **Local Lake artifact cache:** `enableArtifactCache = true` in `pitower/formal_lean/lakefile.toml` populates the shared content-addressed cache under `~/.elan/toolchains/leanprover--lean4---v4.36.0/lake/cache`.
- **Worktree hydration:** `pitower/scripts/hydrate_lean_cache.sh` clones `.lake/{packages,build,config}` via copy-on-write (`cp -cR` on macOS APFS, `cp --reflink=auto -R` on Linux) and caches `pitower/formal_lean/.lake/lean_env.json`.
- **Fast `<5s` Staging verifier:** `pitower/scripts/fast_staging_check.py` elaborates a single `PiTower/Staging/*.lean` probe using the cached `LEAN_PATH`, runs a hardened forbidden-token check, and executes `#print axioms` on every declared theorem/lemma (~1.5–4 seconds per probe, zero Gate 5 slowdown).
- **CI caching:** `.github/workflows/verify.yml` caches `~/.elan/toolchains/*/lake/cache` via `actions/cache@v4` alongside `leanprover/lean-action@v1` (`use-github-cache: true`), while still running Gates 4, 5a, 5b (`lake comparator`), and 6 from scratch.
- **MAP-Elites archive & filter:** `pitower/prm_search/round8_archive.py` (tested by `pitower/prm_search/test_round8_archive.py`) scores Python decoy probes and Lean `Staging/` probes, enforces Bucket 0/1/2 sorting with a per-niche cap of 3 entries in `pitower/curriculum_memory/round8_swarm/archive.jsonl`, and samples compact prompt bundles (2 frontier items + 2 cross-niche stepping stones + 1 mutated prompt) for the next wave.

## 11. 12-Hour Multi-Wave Schedule

| Hours | Phase | Activity |
|---|---|---|
| 0.0 to 1.0 | **Phase 0** | Caching fix (`R8.1`), `ADMISSION.md` update, `purposes_round8.md`, draft PR on `pitower/round-8`, MAP-Elites archive + automated decoy/Lean scorer (`round8_archive.py`) |
| 1.0 to 4.0 | **Waves 1–2 (Seed & Baseline)** | Launch 10–16 parallel short-lived Gemini 4 micro-workers per wave (50% Track A, 50% Track B). Wave 1 includes testing/formalizing the L12 §5 subspace-Schanuel backward reduction in `Staging/` alongside diverse N1–N5 probes. **Checkpoint 1 at Hour 4** |
| 4.0 to 8.0 | **Waves 3–5 (Mutation & Cross-Pollination)** | Neon curates Bucket 1 stepping stones, runs automated decoy checks, mutates prompts around the highest-novelty cells, and launches N6 cross-niche recombination waves alongside fresh high-variance `hydrogen`/`flash`/`argon` waves. **Checkpoint 2 at Hour 8** |
| 8.0 to 10.5 | **Waves 6+ (Deepening & Promotion)** | Deepen any Bucket 1 survivor that broke a decoy or weakened a backward reduction; promote only clean, kernel-verified Bucket 2 results into `PiTower/Verified/` (zero `Staging/` leaks). **Checkpoint 3 at Hour 10.5** |
| 10.5 to 12.0 | **Round End** | Clean `Staging/` (keep only clean archived summaries or `Scratch.lean` if unpromoted), fresh-context `Case for stopping` by `gemini-4-carbon`, `ROUND8_DISCOVERY_REPORT.md` + `README.md` update, local Gates 1–6, CI, commit-bound sign-off, and pause for owner review |

## 12. Disjoint Worker Rules, Promotion, and Gates

- **Worker isolation:** Each short-lived `delegate_task` micro-worker either runs read-only/JSON proposal mode (returning explicit Lean code or Python probe code in its message, which the orchestrator evaluates centrally via `round8_archive.py` and `fast_staging_check.py` using the pre-warmed main `.lake` cache with zero worktree overhead) or runs in an isolated worktree hydrated via `hydrate_lean_cache.sh`. Central evaluation of worker-returned Lean/Python snippets in `Staging/` gives a 100% cache hit rate (~1.5s per Lean check) with zero merge conflicts.
- **No `Verified/` bloat:** Workers NEVER edit `PiTower/Verified/` directly. Only the orchestrator promotes verified Bucket 2 theorems into `PiTower/Verified/` after full checks, and `PiTower/Verified/` must never import `Staging/` (Gate 5).
- **Part I hash pin:** Part I of `pitower/purposes_round8.md` is pinned by SHA-256 in `pitower/ADMISSION.md`.
- **End-of-round gates:** All 6 gates in `CLAUDE.md` §5, draft CI green at `audited_commit_sha`, commit-bound `pitower/contracts/signoff_gemini.json`, local Gate 6 `--mode final`, ready PR final-mode CI green, and pause for owner decision before merge if `PARK` or `new mathematics` applies (`CLAUDE.md` §4.2).
