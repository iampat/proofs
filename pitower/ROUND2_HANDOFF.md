# PiTower Round 2 Agent Handoff & Swarm Execution Playbook

This handoff gives the next coding agent (acting as **Swarm Coordinator**) everything needed to execute [`ROUND2_PROPOSAL.md`](ROUND2_PROPOSAL.md) effectively, flexibly, and without repeating Round 1 bottlenecks. Treat this as a **living operational playbook**: adapt tactic strategies, track priorities, and model assignments whenever empirical evidence or Lean compiler feedback reveals a better path.

---

## 1. Starting State & Environment Bootstrap

### Repository & Toolchain Snapshot
- **Git repo root:** `/Users/ali/workspace/iampat/proofs` (remote: `https://github.com/iampat/proofs.git`, branch `main`, starting after commit `4797e52`).
- **Project subdirectory:** `/Users/ali/workspace/iampat/proofs/pitower` (all relative paths below are inside `pitower/`).
- **Lean 4 / Lake / Elan:** Installed at `/Users/ali/.elan/bin` (`lean 4.36.0`, `lake 5.0.0`, `elan 4.4.0`), already sourced via `~/.zshenv` so non-login tool shells find `lean` and `lake` directly.
- **Mathlib pin:** `formal_lean/lean-toolchain` = `leanprover/lean4:v4.36.0`, `formal_lean/lakefile.toml` requires `mathlib` at `rev = "v4.36.0"`.
- **Current verified baseline:** 58 Lean 4 theorems (`47` unconditional, `11` conditional, `0` `sorry`/`axiom`/`admit`) across 6 modules in `formal_lean/PiTower/Verified/`; 32/32 Python tests passing; 22 candidates & verdicts; 9 obstructions in `curriculum_memory/obstruction_log.jsonl`.

### First-Turn Bootstrap Commands (Run Before Spawning Workers)
Because `.venv/` and `formal_lean/.lake/` are gitignored inside `iampat/proofs/pitower/`, initialize them cleanly on Turn 1 (takes ~30–60s total; **never compile Mathlib from scratch**—always fetch prebuilt oleans via `lake exe cache get`):

```bash
cd /Users/ali/workspace/iampat/proofs/pitower

# 1. Python 3.12 virtual environment
uv venv --python 3.12 .venv
uv pip install --python .venv/bin/python mpmath sympy numpy pydantic pytest
# Optional speedup for Track IV 50k-digit scans (gracefully skip if wheel unavailable):
uv pip install --python .venv/bin/python gmpy2 || true

# 2. Fetch prebuilt Mathlib v4.36.0 oleans and verify baseline Lean build
(cd formal_lean && lake exe cache get && lake build)

# 3. Verify baseline green
make verify
```

> **Tip:** If `/Users/ali/workspace/pitower/formal_lean/.lake` still exists locally from Round 1, you can either run `lake exe cache get` (fast and clean) or verify `lake build` finishes in a few seconds with cached oleans.

---

## 2. Swarm Roster, Ownership & Model Strategy (`carbon`, `neon`, `hydrogen`, `argon`)

### Core Philosophy: Intentional Multi-Model Diversity
Round 1 used only `neon` and `carbon`. For Round 2, deliberately pair **all four Gemini 4 model families** to maximize both **mathematical breakthrough probability** (cognitive diversity prevents single-model proof deadlocks) and **quota efficiency**:

- **`gemini-4-carbon`** (`carbon-high`, `carbon-medium`): **Strategic reasoning, mathematical judgment, architectural synthesis, and adversarial soundness auditing.** Best at spotting subtle circularities, designing minimal conditional hypotheses, and deciding when to pivot vs. push deeper.
- **`gemini-4-neon`** (`neon-high`, `neon-xhigh`): **Heavyweight Lean 4 + Mathlib theorem proving and high-precision engineering.** `neon-xhigh` is your premier proof engine for Gelfond–Schneider, Lindemann–Weierstrass, and verified interval arithmetic in Lean 4.
- **`gemini-4-hydrogen`** (`hydrogen-high`, `hydrogen-xhigh`): **High-throughput creative exploration, AST/program synthesis, adversarial red-teaming, and second-opinion proof dead-end breaking.** Running evolutionary search on `hydrogen` while formalizing on `neon` gives genuine cross-family diversity.
- **`gemini-4-argon`** (`argon-high`): **Fast, quota-light numerical/data engineering, curation, and routine test/gate execution.** Ideal for 50k-digit CF/PSLQ scripts, append-only obstruction logging, lemma indexing, and routine verification sweeps.

### Recommended 7-Worker Swarm Roster (Strict Disjoint Directory Ownership)

Every worker may **read** any file in `pitower/`, writes **only** inside its owned directory (plus its designated immutable JSON output folder under `contracts/`), and **never** runs `git commit` or touches Coordinator-owned files.

| Swarm Role | Owned Directory / Files | Phase 1 Model (Rungs 5–6) | Peak / Escalation Model (Rungs 7–8) | Primary Responsibility |
|---|---|---|---|---|
| **Coordinator** *(you)* | `contracts/`, `README.md`, `Makefile`, `.github/` | `gemini-4-carbon-high` *(or `neon-high` during initial setup, then switch to `carbon-high`)* | `gemini-4-carbon-high` | Schema evolution, frontier steering, git milestone commits after `@verifier` PASS, model switching, deadlock resolution |
| **`lean-numerical`** | `formal_lean/PiTower/Verified/IntervalBounds.lean`, `Tet2Tet3NonInt.lean` *(+ `contracts/lean_results/r2_num_*.json`)* | `gemini-4-neon-high` | `gemini-4-neon-xhigh` *(escalate for ${}^3\pi$ 25-digit enclosure)* | Machine-checked `tet2_pi_not_int` ($36 < {}^2\pi < 37$), stretch `tet3_pi_not_int`, and exact $6.66 \times 10^{17}$-digit height bounds in Lean 4 |
| **`lean-transcendence`** | `formal_lean/PiTower/Verified/HermiteLindemann.lean`, `GelfondSchneider.lean`, `MinimalHypotheses.lean`, `ObstructionTheory.lean`, `PiTower/Staging/` *(+ `contracts/lean_results/r2_tr_*.json`)* | `gemini-4-neon-xhigh` | `gemini-4-neon-xhigh` *(spawn `hydrogen-xhigh` helper if stalled on Gelfond–Schneider)* | Full Hermite–Lindemann, Gelfond–Schneider formalization, weaker conditional lattice (`LinearIndependent`, $(\pi, {}^5\pi)$, 2/3-tuple Schanuel), and formal sharpness/impossibility meta-theorems |
| **`program-evolver`** | `witness_search/` *(+ `contracts/candidates/`)* | `gemini-4-hydrogen-high` | `gemini-4-hydrogen-xhigh` | True AST / symbolic-program MAP-Elites synthesis across Tracks A/B/C and Track V (Nesterenko / elliptic / modular $\pi$-identities) |
| **`diophantine-lab`** | `diophantine_lab/` *(+ `contracts/diophantine/`)* | `gemini-4-argon-high` | `gemini-4-neon-high` *(if custom high-precision LLL/modular algorithms need tuning)* | 10k–50k-digit CF scans of ${}^3\pi$ & $\ln \pi$, 2,000-digit PSLQ/LLL relation bounds (including $\{1,\pi,{}^2\pi,{}^3\pi,e^\pi,\Gamma(1/4)\}$), prime-power diagnostics |
| **`redteam-critic`** | `redteam_filter/` *(+ `contracts/verdicts/`)* | `gemini-4-hydrogen-high` | `gemini-4-carbon-high` *(ONLY if a candidate claims a major breakthrough!)* | Subprocess sandbox gate (`< 5s`), hardened 18-decoy suite including odd-multiple $(2k+1)\pi$ branch decoys and $10^{-100}$ super-roots, 2,000-dps `mpmath.iv` audit |
| **`obstruction-curator`** | `curriculum_memory/` | `gemini-4-argon-high` | `gemini-4-carbon-medium` *(for drafting `ROUND2_DISCOVERY_REPORT.md`)* | Append-only `obstruction_log.jsonl` (never truncate Round 1's 9 entries!), `verified_lemmas.json`, synthesis of negative constraints, `ROUND2_DISCOVERY_REPORT.md` |
| **`verifier`** | *(Strictly read-only across repo)* | `gemini-4-argon-high` *(routine Rung 5–7 checks)* | `gemini-4-carbon-high` *(final merge & adversarial Lean/math soundness audit)* | Runs all 5 acceptance gates, `#print axioms` audit, zero-`sorry`/`native_decide` scan, contract & report cross-verification |

> **Important `formal_lean/` File-Ownership Rule:** Because both `lean-numerical` and `lean-transcendence` work inside `formal_lean/PiTower/Verified/`, give them **strictly disjoint `.lean` filenames** (as listed above) and have **only `lean-transcendence` (or Coordinator)** update `formal_lean/PiTower.lean` imports at merge points—and avoid running two simultaneous `lake build` invocations in the same `.lake` directory at the exact same second (or serialize `lake build` calls cleanly via board handoffs).

---

## 3. Dynamic Model-Switching & Escalation Playbook

Use `swarm(action="model", name="<worker>", model="<model>")` while a worker is `waiting` to switch models **without losing conversation context** (never `kill` and re-`add` just to change models):

1. **Lean Deadlock Breaker (`neon-xhigh` ↔ `hydrogen-xhigh` / `carbon-high`):**  
   If `lean-transcendence` fails 2 consecutive tactic attempts on a deep proof (e.g., Gelfond–Schneider's Schwarz lemma or Siegel's lemma over number fields):
   - Do **not** let it loop on the same tactic path.
   - Either switch a fresh helper (or `lean-transcendence` itself) to `gemini-4-hydrogen-xhigh` or ask Coordinator (`gemini-4-carbon-high`) to decompose the proof into 3–4 cleaner, self-contained helper lemmas in `PiTower/Staging/` with explicit mathematical statements, then hand back to `gemini-4-neon-xhigh` to discharge them one by one.
2. **Quota Guardrail (Keep `argon-high` & `hydrogen-high` doing the bulk compute):**  
   - Keep `diophantine-lab`, `obstruction-curator`, and routine `verifier` runs on `gemini-4-argon-high`.
   - Keep `program-evolver` and `redteam-critic` on `gemini-4-hydrogen-high` during initial architecture build, escalating `program-evolver` to `gemini-4-hydrogen-xhigh` only when running the Rung 7–8 open-ended AST synthesis and Track V Nesterenko/modular discovery batches.
3. **Breakthrough Skepticism Escalation:**  
   If any worker claims an unconditional proof (or major new unconditional exclusion) for ${}^4\pi \notin \mathbb{Z}$:
   - Immediately switch `redteam-critic` AND `verifier` to `gemini-4-carbon-high`;
   - Require passing ALL 18 decoys (especially $(2k+1)\pi$ and $|t_N - \pi| < 10^{-100}$), 2,000-dps interval checks, and a zero-`sorry` Lean 4 proof whose `#print axioms` shows **only** `[propext, Classical.choice, Quot.sound]` and whose theorem statement is audited line-by-line against vacuous/misstated hypotheses.

---

## 4. Flexible Phased Execution Guide (Parallel-First, Not Rigid Waterfall)

Do **not** serialize independent tracks unnecessarily. Launch parallel tracks immediately after Turn-1 bootstrap:

### Phase A — Parallel Kickoff (Rung 5 + Track III/IV Foundations)
1. **Coordinator (`carbon-high`)**:
   - Extend `contracts/schemas.py` cleanly (backward-compatible with all 22 Round 1 JSON files!) with:
     - Optional `DiophantineReport` schema (`contracts/diophantine/`);
     - `REJECTED_AMBIGUOUS_PERIOD_BRANCH` in `VerdictStatus` and `odd_multiple_pi` in `DecoyTestOutcome.decoy_family`;
     - Optional `synthesized_program_source: str | None` and `pi_identity_family` on `CandidateRecord`.
   - Add `.github/workflows/verify.yml` (CI running `pytest`, `redteam_filter.self_test`, Lean cache + `lake build`, zero-`sorry` audit).
   - Write the Swarm UI Overview plan file to `<appData>/brain/<conversation-id>/.system_generated/swarm/plan.json` (read `swarm_pane/SKILL.md` first!).
   - Commit the backward-compatible contract upgrade cleanly before workers write new artifacts.
2. **Spawn in parallel:**
   - `lean-numerical` (`neon-high`): Start immediately on `IntervalBounds.lean` + `Tet2Tet3NonInt.lean` (`tet2_pi_not_int` first; once verified, push for `tet3_pi_not_int` and exact digit bounds!).
   - `lean-transcendence` (`neon-xhigh`): Start with quick high-value wins FIRST before the big Gelfond–Schneider climb:
     1. `MinimalHypotheses.lean` (`LinearIndependent ℚ ![1, π, ²π, ³π] + SchanuelAtPiTower 4`, 2-element $(\pi, {}^5\pi)$ reduction, 2/3-tuple Schanuel consequences, prime-power splitting);
     2. `ObstructionTheory.lean` (`dense_fourth_super_roots_near_pi`, Schanuel dim-5 sharpness rank-gap theorem, Exponential-Matrix Vacuum Lemma);
     3. `HermiteLindemann.lean` (generalize Round 1's `PiTranscendental.lean` & `LogTranscendence.lean` to arbitrary nonzero algebraic $\alpha$);
     4. `GelfondSchneider.lean` (decompose cleanly in `Staging/`, promote each verified component to `Verified/`).
   - `redteam-critic` (`hydrogen-high`): Upgrade `decoy_bases.py` with odd-multiple $(2k+1)\pi$ branch decoys and $10^{-100}$ super-roots, build `sandbox_gate.py` (`< 5s` isolated subprocess runner), upgrade `interval_audit.py` to support 2,000 dps, and expand `self_test.py` to catch BOTH omitted-$e^{i\pi}$ AND ambiguous-$(2k+1)\pi$ planted proofs!
   - `diophantine-lab` (`argon-high`): Build `cf_scanner.py` (10k–50k digits of ${}^3\pi$ and $\ln \pi$, top partial quotients, finite-denominator exclusion radius), `pslq_bounds.py` (2,000-dps PSLQ/LLL norm lower bounds on $\{1, \pi, {}^2\pi, {}^3\pi\}$ and Nesterenko constants), and `modular_probes.py`, saving structured reports to `contracts/diophantine/`.
   - `obstruction-curator` (`argon-high`): Extend `memory.py` and `runner.py` to support Rungs 5–8 without breaking Rungs 1–4 tests, and preserve all 9 existing Round 1 rows in `obstruction_log.jsonl`.
   - `verifier` (`argon-high`): Confirm environment and park until Phase A milestone audit.

### Phase B — Rung 7 Closed-Loop AST Program Synthesis (`hydrogen-xhigh` + `carbon-high`)
Once `redteam-critic`'s hardened `sandbox_gate.py` and `diophantine-lab`'s deep CF/PSLQ bounds are ready (and Phase A Lean theorems are verified & committed):
1. Escalate `program-evolver` to `gemini-4-hydrogen-xhigh`.
2. Build `witness_search/ast_synthesizer.py` & `program_pool.py` (MAP-Elites archive of executable symbolic proof kernels).
3. Run **3 bounded closed-loop evolutionary batches (`<= 25` generations each)**:
   - **Batch 1 (Boundary & Novel-Kernel Exploration):** Probe novel auxiliary integral kernels, higher-order exponential matrices (seeking non-vacuous trdeg $\ge 2$ formulations), and effective Baker–Mahler Diophantine bounds informed by `diophantine-lab`'s top convergents of ${}^3\pi$. Include at least one ambiguous-$(2k+1)\pi$ boundary probe to verify live catching by `redteam-critic`.
   - **Batch 2 (Constraint-Guided Refinement):** Feed updated `obstruction_log.jsonl` constraints + `diophantine-lab` PSLQ bounds back into mutations to sharpen valid reductions and minimize required hypotheses.
   - **Batch 3 (Track V Moonshot — Nesterenko, Elliptic Periods & Modular Algebras):** Systematically synthesize and test bridges between Ramanujan/Eisenstein series ($E_2, E_4, E_6$ at $q = e^{-2\pi}$), $\Gamma(1/4)$, $\Gamma(1/2)^2 = \pi$, and ${}^4\pi = N$.
4. Route every surviving negative-margin symbolic reduction to `lean-transcendence` (`PiTower/Staging/` → `PiTower/Verified/`). Any candidate whose Lean proof fails gets logged in `obstruction_log.jsonl` as `LEAN_PROOF_BLOCKED` with the exact missing mathematical lemma!

### Phase C — Final Audit, Report Synthesis & Ship
1. Switch `obstruction-curator` to `gemini-4-carbon-medium` to generate [`curriculum_memory/ROUND2_DISCOVERY_REPORT.md`](curriculum_memory/ROUND2_DISCOVERY_REPORT.md) (summarizing the complete Rung 1–8 Frontier Map, all Lean 4 theorems, 50k-digit CF/PSLQ results, AST-synthesis curves, and formal + empirical obstructions).
2. Switch `verifier` to `gemini-4-carbon-high` for the **full final acceptance audit** (all 5 gates in `ROUND2_PROPOSAL.md`, `#print axioms` check across every public theorem in `PiTower/Verified/`, strict backward compatibility of Round 1 artifacts, and adversarial mathematical review of every claim in `ROUND2_DISCOVERY_REPORT.md`).
3. Coordinator updates `README.md`, commits cleanly to `main` (and pushes to `origin/main` if requested), and cleanly kills all parked workers once landed.

---

## 5. Tactical Flexibility & Pitfalls Learned from Round 1

Keep these hard-won operational lessons front-of-mind:

1. **Lean 4.36.0 + Mathlib `v4.36.0` practical tips:**
   - Do **not** use `native_decide` in `PiTower/Verified/`—it adds `Lean.ofReduceBool` to `#print axioms` and violates our kernel-trust gate (`[propext, Classical.choice, Quot.sound]` only!). Use `norm_num`, `positivity`, `linarith`, `nlinarith`, `decide`, or explicit rational arithmetic certificates.
   - If you hit Lean 4.36 module-system import warnings (`consider adding 'module' to the start of this file`), treat them as benign unless you explicitly opt in; don't break Mathlib compatibility chasing warnings.
   - Reuse Round 1's proven Lean building blocks: `PiTower.exists_subset_sum_poly` ([`PiTranscendental.lean`](formal_lean/PiTower/Verified/PiTranscendental.lean)), `PiTower.algIndep_of_card_le_trdeg_adjoin` and `PiTower.trdeg_adjoin_insert_I_le` ([`SchanuelImpliesTet4.lean`](formal_lean/PiTower/Verified/SchanuelImpliesTet4.lean)), and `PiTower.tet4_pi_eq_int_iff_log` ([`ConditionalReductions.lean`](formal_lean/PiTower/Verified/ConditionalReductions.lean)).
   - For **Gelfond–Schneider** (`GelfondSchneider.lean`), be pragmatic: prioritize shipping 100% verified standalone pillars (Siegel's lemma, Liouville inequality, Schwarz lemma / maximum modulus, algebraic integer norms) in `Verified/` before stitching the final contradiction. If full Gelfond–Schneider proves too large for one session, leave the remaining assembly cleanly in `PiTower/Staging/GelfondSchneiderAssembly.lean` with exact documented subgoals—**never compromise the zero-`sorry` invariant of `PiTower/Verified/`**.
   - For **`tet3_pi_not_int`** in Lean 4: computing $1340164183006357435 < \pi^{\pi^\pi} < 1340164183006357436$ requires ~22 digits of precision in $\pi$, $\ln \pi$, and $\exp(\cdot)$—totally feasible in Lean 4 via verified rational/dyadic Taylor polynomials + `norm_num`, provided you keep intermediate exponents small via range reduction (`exp(x) = exp(x / 2^k)^(2^k)` or `exp(a + b) = exp(a) * exp(b)` using `e` bounds!). Start with `tet2_pi_not_int` first to prove out the interval library, then scale to `tet3_pi_not_int`.
2. **Strict JSON & Schema Hygiene:**
   - Never emit raw `Infinity` / `NaN` in JSON files (`allow_nan=False` is enforced in `contracts/schemas.py`; use `margin=None` + `is_infinite_penalty=True`).
   - Keep `contracts/schemas.py` 100% backward-compatible so all 22 existing Round 1 JSON files in `contracts/candidates/` and `contracts/verdicts/` continue to validate cleanly!
3. **Board Discipline & Clean Git History:**
   - Workers post on the Swarm Board only on state transitions (`CANDIDATE_READY`, `REDTEAM_PASSED`, `REDTEAM_REJECTED`, `LEAN_PROVED`, `LEAN_BLOCKED`, `DIOPHANTINE_READY`, `VERIFY_PASS`, `VERIFY_FAIL`) and immediately park with `swarm_wait`.
   - Never stage `formal_lean/` for a git commit while `lean-numerical` or `lean-transcendence` is actively editing or building. Wait for `waiting` state + `@verifier` PASS, then make clean milestone commits per Rung (Rung 5, Rung 6, Rung 7, Rung 8).
4. **How to Know When to Pivot vs. Double Down:**
   - **Double down** when a Lean tactic goal is algebraic/combinatorial or an interval bound needs tighter Taylor degree—these always yield with decomposition and `neon-xhigh`.
   - **Pivot early** when an analytic Track A/C/V construction shows positive asymptotic margin across 2+ parameter regimes: log the exact asymptotic obstruction in `obstruction_log.jsonl`, formalize the obstruction if structurally interesting (`ObstructionTheory.lean`), and redirect `program-evolver` toward an orthogonal family rather than burning generations on a provably closed wall.

---

## 6. Quick-Start Prompt for Launching the Round 2 Agent

To start Round 2 in a fresh session (optionally prefixed with `/goal` for overnight autonomous execution):

```text
/goal Read /Users/ali/workspace/iampat/proofs/pitower/ROUND2_PROPOSAL.md and
/Users/ali/workspace/iampat/proofs/pitower/ROUND2_HANDOFF.md.
Bootstrap the Python venv and Mathlib v4.36.0 cache inside
/Users/ali/workspace/iampat/proofs/pitower, launch the Round 2 /swarm roster
using the carbon/neon/hydrogen/argon model strategy in ROUND2_HANDOFF.md,
and execute Rungs 5–8 through full @verifier acceptance gates and
curriculum_memory/ROUND2_DISCOVERY_REPORT.md.
```
