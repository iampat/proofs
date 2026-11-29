# CLAUDE.md — Repository Playbook for Multi-Model Exploration, Extended PRM Search & Formal Proving

This document governs **all** formal theorem-proving and mathematical discovery projects in `iampat/proofs` (parametrized below by project directory `<project>/` and Lean library root `<Lib>`). Multiple heterogeneous models (**Gemini 4** variants via `/swarm` and **Claude Fable 5.2** / peer models via `delegate_task`, as specified in `<project>/purposes_round{N}.md` Part II) are orchestrated under a **Search-First + Extended PRM + Deterministic Prover** architecture: **~90% of multi-model compute goes into parallel path exploration and PRM-guided tree search, ~10% goes into lightweight specification integrity (`O1`/`O3`), and 0% is wasted on redundant LLM prose-verification of machine-checked artifacts.** See also [`AGENTS.md`](AGENTS.md) and [`GEMINI.md`](GEMINI.md).

---

## 0. If You Are Running as a Delegated Child / Subagent

If you are executing inside a delegated task or subagent context:
- Do the assigned work yourself; **do not** call `delegate_task`, start a `/swarm`, or spawn nested subagents unless your task brief explicitly instructs you to.
- Write **only** inside your explicitly assigned paths:
  - Read-only exploration / brainstorm / deadlock delegates (`isolation: "shared"`): **edit nothing** outside designated scratch/report paths.
  - Sign-off delegates (`isolation: "worktree"`): write **only** `<project>/contracts/signoff_<family>.json` and commit it on your worktree branch.
  - Authoring / search delegates (`isolation: "worktree"`): write only your explicitly assigned deliverables and commit them on your worktree branch.
- In `shared` mode, never run `git commit` unless you are the Coordinator.

---

## 1. Core Principles

1. **Explore Broadly with Multiple Models; Verify Mechanically:**
   - Use multiple models and model families **in parallel to expand the mathematical search space** (divergent proof strategies, matrix/holonomy ansatzes, sub-lemma decompositions, counterexample hunts) — **never** burn frontier LLM quota re-auditing proofs or computations that deterministic software (`Lean.Kernel.Environment.replay`, `lake comparator`, exact `gmpy2.mpq`, `mpmath.iv` dual-guard intervals, `<2s` O3 decoy filters) already certifies mechanically.
2. **Extended PRM + Deterministic Process-Reward Pruning:**
   - Every open mathematical or formalization search runs a **3-Stage Search-and-Prove Loop**:
     - **Stage A — Parallel Multi-Model Branch Expansion:** Heterogeneous models propose competing candidate trajectories, auxiliary constructions, or 3–5-step Lean subgoal decompositions in `Staging/` or Python search harnesses.
     - **Stage B — Extended PRM + `<5s` Deterministic Step Scoring:** Score and prune intermediate steps *before* deep formalization using dense process rewards combining:
       1. *Hard O3 True-Negative Filter:* `<2s` numerical decoy / boundary falsification (`reward = -∞` on decoy survival);
       2. *Quantitative Analytic / Algebraic Reward:* exact rational `mpq` / SymPy Jacobian rank checks and `mpmath.iv` asymptotic margin ($\log|\text{upper}| - \log|\text{lower}|$) or irrationality exponent ($\mu = 1 + \sigma/\tau$);
       3. *Incremental Prover + PRM Step Ranking:* Lean elaborator typechecking on intermediate subgoal signatures + lightweight PRM plausibility/progress scoring (`low`/`medium` effort) driving best-first / beam expansion.
     - **Stage C — Deterministic Prover Certification (Sole Final Judge):** Lean's C++ kernel (`audit_axioms.lean` + `lake comparator`) for formal theorems, and automated dual-precision interval + $p$-adic suites (`pytest`) for certified computations, are the **sole final verifiers**.
3. **Claims Ledger First & Strict Separation of Math and Execution:**
   - Every `<project>/README.md` MUST lead with an **O5 Claims Ledger** assigning every deliverable exactly one novelty tag and one evidence class.
   - Every round specification `<project>/purposes_round{N}.md` MUST be strictly split into:
     - **Part I — Mathematical Problem, Search Spaces & Guardrails:** Pure mathematics, baseline claims ledger, provably barren spaces (stop-list), canonical deliverables table, and dated primary sources. Zero file paths, zero CI mechanics, zero tool names, and zero Lean signatures.
     - **Part II — Multi-Model Search Pipeline, PRM Harness & Execution Instructions:** Model rosters, PRM/prover search budgets, disjoint file ownership, Phase 0–D workflow, automated CI gates, and PR/merge rules.
4. **No Self-Deception & Search Outside Proven Barriers:**
   - Ban **hypothesis laundering** (ad hoc hypotheses trivially implying the conclusion, or ungrounded non-standard conjectures). Named open conjectures (e.g., explicit Schanuel instances) are permitted only when tagged `restatement (conditional)` with zero unconditional tier credit.
   - **Barrier-Aware Search:** Never allocate search compute inside a class of arguments already ruled out by a proved barrier theorem (e.g., pure unordered exponential-field algebra for height-4 towers). Point multi-model + PRM search strictly at mechanisms outside proven barriers.
   - **60-Second Falsification Rule:** Spend up to 60 seconds attempting numerical/symbolic falsification before investing prover compute in any new intermediate lemma or ansatz.

---

## 2. Lean 4 + Mathlib & Five Uncheatable Oracle Rules (`O1–O5`)

### 2.1 Directory & Build Hygiene (`Verified/` vs. `Staging/`)
- **`<project>/formal_lean/<Lib>/Verified/`:** Strictly kernel-verified modules only. Every `.lean` file in `Verified/` MUST be transitively imported by `<Lib>.lean` (enforced in Gate 5).
- **`<project>/formal_lean/<Lib>/Staging/`:** PRM/prover tree-search arena for competing subgoal decompositions and candidate proofs. `Verified/` MUST NEVER import `Staging/` (enforced in Gate 5), and `Staging/` files are cleaned up or promoted before final certification.
- **Explicit Conditional Parameters Only:** Unproved assumptions enter ONLY as explicit `Prop` parameters (never `axiom`s). Fetch Mathlib oleans via `lake exe cache get` before `lake build`.

### 2.2 Five Uncheatable Oracle Rules (`O1–O5`)

Lean's kernel guarantees *proof-matches-statement*, so human/LLM specification care focuses strictly on **statement integrity (`O1`)** and **non-vacuity (`O3`)**:

| Oracle | Name | Mandatory Rule & Automated Enforcement |
|---|---|---|
| **O1** | **Frozen Statements & Append-Only Tag Chain** | `<Lib>/Verified/FrozenRound{N}.lean` imports **Mathlib ONLY** and defines `def T_<id> : Prop` for every Lean target plus `def W_<id>_<tag> : Prop` for O3 witnesses. `<project>/contracts/frozen_round{N}.json` pins SHA-256 hashes of `FrozenRound{N}.lean`, `lean-toolchain`, `lake-manifest.json`, and Part I of `purposes_round{N}.md`, anchored to immutable git tag `freeze/<project>-round-{N}` (`freeze/**` protected by GitHub ruleset). `FrozenRound{N}Check.lean` holds `theorem frozen_<id> : T_<id> := <proof_symbol>` for `status == "proved"` targets ONLY. Staged freezes (`freeze/<project>-round-{N}-staged-<id>`) and refutation amendments (`freeze/<project>-round-{N}-amend-<k>`) are strictly **byte-for-byte prefix extensions** of `FrozenRound{N}.lean`, verified automatically by Gate 6, while Gate 5 replays all declarations in the C++ kernel and verifies `frozen_<id> : T_<id>`. |
| **O2** | **Uniformity ("Floor-Free")** | Structural non-integrality theorems count ONLY when stated and proved as `∀`-theorems over an infinite family with unbounded values. **Exempt:** irrationality or transcendence of a single named constant. |
| **O3** | **True-Negative & Hypothesis-Necessity Testing** | Search scorers (`prm_scorer` / `redteam_filter`) MUST reject any candidate surviving provable **true negatives** (e.g., exact real super-roots $t_N$). Lean targets compile hypothesis-necessity witnesses in `O3Witnesses.lean` (or record `necessity: "open"` with a dated citation when necessity is itself open). |
| **O4** | **Parameter-Only Benchmark Reproduction** | Numerical, Diophantine, and CMF/holonomy search engines MUST reproduce published benchmark records from method parameters alone using **two independent calculation methods** in interval arithmetic (`mpmath.iv` / `gmpy2`) plus exact rational / $p$-adic denominator checks in automated tests (no separate LLM re-implementation required once dual-method deterministic tests pass). |
| **O5** | **Dated Novelty Tags & Evidence Classes** | Every deliverable row carries **exactly one** novelty tag from `{new mathematics, first formalization, re-formalization (prior: <source>), routine, restatement (conditional), numerical}`, **exactly one** evidence class from `{Lean kernel, certified computation, LLM-audited (unrefereed)}`, an `External / Human Gate` flag (`yes` / `no`), and a dated literature check (`YYYY-MM-DD`). |

---

## 3. Multi-Model Search & Non-Blocking Verification Governance

1. **90/10 Resource Rule (Parallel Exploration Over Redundant Auditing):**
   - Deploy `/swarm` workers (across diverse Gemini 4 reasoning profiles: `neon-xhigh` for Lean proving, `hydrogen-xhigh` for analytic/CMF ansatz discovery, `carbon-high` for structural synthesis & barrier analysis) alongside `delegate_task` peers (`claude-fable-5-2`) **in parallel on distinct search branches**.
   - **Lightweight Spec Check (`~10%`):** Cross-check `FrozenRound{N}.lean` target statements (`O1`) and any unformalized `LLM-audited` analytical note for vacuity or statement–claim mismatch. Once a target is formalized in Lean or certified by dual-method interval software, **do not run redundant cross-model prose audits**.
2. **Non-Blocking Provider Availability & Commit-Bound Gate Sign-Off:**
   - If an external provider (`delegate_task`) hits API quota/rate limits mid-round, **never stall search, freezing, or PR merges**. Active `/swarm` models continue exploration and formalization without interruption, relying on **automated Gates 1–6 + Linux `lake comparator`** as the authoritative truth.
   - Before marking a PR ready for merge, record a commit-bound verification manifest (`<project>/contracts/signoff_<family>.json`, naming `audited_commit_sha`, `frozen_manifest_sha256`, and `"verdict": "NO FLAW"` after Gates 1–5 + Gate 6 `--mode draft` exit `0`). When both model families are available, both may record keys; when only one family is online due to quota limits, one commit-bound key + green automated Gates 1–6 & `lake comparator` satisfies `--mode final`. `git diff --no-renames <audited_commit_sha> HEAD` MUST contain ONLY `contracts/signoff_*.json`.
3. **Dispatch, Worktree & Clean-Room License Rules:**
   - Query `orchestrator_capabilities` once before the first cross-provider `delegate_task`; use a fresh `delegate_task` per independent task and checkpoint-commit before `isolation: "worktree"`.
   - Enforce disjoint file ownership in shared checkouts and strict **clean-room** implementation (never copy from unlicensed repos, and never vendor licensed code without explicit human-owner approval and attribution).
   - **Lean Deadlock Breaker (PRM/Beam Fallback):** If a prover stalls after **2 distinct strategies OR 30 minutes** on a subgoal (logged in `contracts/deadlock_log.jsonl`), fan out a parallel subgoal decomposition search (or cross-family deadlock prompt if available) scored by Lean elaboration + fast numerical falsification.

---

## 4. Mandatory Round Lifecycle: Draft PR, Post-Mortem (`N → N+1` / `PARK`), CI & Merge

Every round runs on feature branch `<project>/round-{N}` branched from `main` with a **Draft PR** opened in Phase 0 so CI runs Gates 1–6 from Day 1.

### 4.1 End-of-Round Outcomes
1. **`SOLVED`:** Primary frozen open problem unconditionally proved in `Verified/`, passing `O1–O5`, all 6 CI gates (`lake comparator`), and **explicit human-owner approval** (mandatory for any `new mathematics` or `Breakthrough` claim).
2. **`ADVANCE` (Unsolved ⇒ Fast Post-Mortem & `purposes_round{N+1}.md`):**
   - Synthesize `<project>/curriculum_memory/ROUND{N}_DISCOVERY_REPORT.md` containing: (i) verified **O5 Claims Ledger**, (ii) **"Three Ways We Fooled Ourselves"**, (iii) **24-Month Literature & Lean Prior-Art Sweep**, (iv) **Search-Space Pruning & PRM Telemetry Summary** (what spaces are now closed vs. high-reward next), and (v) **Unresolved Dissent** (if any).
   - Update `<project>/README.md` to lead with the verified **O5 Claims Ledger**, and author `<project>/purposes_round{N+1}.md` (strict `# PART I` / `# PART II` split, retiring dead spaces and focusing next-round multi-model + PRM search on the highest-leverage open frontier).
3. **`PARK / STOP`:** If all realistic mathematical and computational levers are exhausted, write `<project>/curriculum_memory/ROUND{N}_PARK_MEMO.md` (with concrete re-entry triggers) and pause for **human-owner confirmation**.
4. **`PARTIAL`:** Never merge red CI or unverified claims into `main`.

### 4.2 PR, CI Verification & Merge Sequence
1. Verify **Gates 1–5 + Gate 6 `--mode draft`** exit `0` locally at `audited_commit_sha`.
2. Commit `contracts/signoff_<family>.json` (`"verdict": "NO FLAW"`, naming `audited_commit_sha` and `frozen_manifest_sha256`, touching zero non-signoff files after `audited_commit_sha`).
3. Verify **Gate 6 `--mode final`** exits `0` locally.
4. Push, run `gh pr ready` (triggering CI `ready_for_review` in `--mode final`), link via `link_pull_request`, and monitor via `watch_pull_request`.
5. Pause for **human-owner approval** ONLY if claiming `new mathematics` / `Breakthrough` or recommending `PARK`. Otherwise, once all GitHub Actions checks (`Gates 1-2` and `Gates 3-6` including `lake comparator`) pass green, merge into `main` (`gh pr merge --merge --delete-branch`), call `unwatch_pull_request`, sync local `main`, and launch the next round cleanly.

---

## 5. Standard Automated Acceptance Gates (All 6 Wired in CI)

- **GitHub Actions Rules:** `on.pull_request.types: [opened, synchronize, reopened, ready_for_review]`; checkout `ref: ${{ github.event.pull_request.head.sha || github.sha }}` with `fetch-depth: 0`; pass `lake-package-directory: <project>/formal_lean` to `leanprover/lean-action@v1`; select `--mode draft` on draft PRs and `--mode final` on ready PRs and `main`.

```bash
# Gate 1: Project test suites (dual-precision intervals, exact mpq/p-adic checks, PRM/search unit tests)
.venv/bin/pytest <test_dirs> -v

# Gate 2: O3 True-negative / decoy self-test
.venv/bin/python -m <o3_self_test_module>

# Gate 3: Lean 4 + Mathlib build (including FrozenRound{N}Check.lean & O3Witnesses.lean)
(cd formal_lean && lake build)

# Gate 4: Hardened forbidden-token grep across Verified/ (fails on BOTH match=0 AND error=2!)
set +e
grep -rnE "\b(sorry|sorryAx|axiom|admit|admitGoal|unsafe|native_decide|implemented_by|ofReduceBool|skipKernelTC|extern|opaque|run_cmd|run_tac|by_elab|addDecl|addDeclCore|addDeclWithoutChecking|setEnv|modifyEnv)\b|^\s*(local\s+|scoped\s+)?(elab|elab_rules|macro|macro_rules|syntax|notation|infix|infixl|infixr|prefix|postfix|#eval|#eval!)\b|decide\s*\+\s*native" formal_lean/<Lib>/Verified/
rc=$?
set -e
test "$rc" -eq 1

# Gate 5: Lean environment & C++ kernel replay audit (`Lean.Kernel.Environment.replay` + `lake comparator` in Linux CI)
(cd formal_lean && lake env lean ../scripts/audit_axioms.lean)

# Gate 6: O1 Freeze-tag prefix chain, hash pinning, commit-bound sign-off & end-of-round completeness check
.venv/bin/python scripts/verify_round_integrity.py --mode <draft|final>
```
