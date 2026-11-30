# CLAUDE.md — Repository Playbook for Multi-Model Exploration, Extended PRM Search & Formal Proving

This document governs **all** formal theorem-proving and mathematical discovery projects in `iampat/proofs` (parametrized below by project directory `<project>/` and Lean library root `<Lib>`). Multiple heterogeneous models (**Gemini 4** variants via `/swarm` and **Claude Fable 5.2** / peer models via `delegate_task`, as specified in `<project>/purposes_round{N}.md` Part II) are orchestrated under a **Search-First + Extended PRM + Deterministic Prover** architecture: **~90% of multi-model compute goes into parallel path exploration and PRM-guided tree search, ~10% goes into lightweight specification integrity (`O1`/`O3`), and 0% is wasted on redundant LLM prose-verification of machine-checked artifacts.** See also [`AGENTS.md`](AGENTS.md) and [`GEMINI.md`](GEMINI.md).

**Status (2026-11-29).** `pitower/` was parked after Round 6 and reopened the same day by owner decision for one 24-hour `Discovery` round on the same target (Round 7: [`pitower/purposes_round7.md`](pitower/purposes_round7.md), admission override in [`pitower/ADMISSION.md`](pitower/ADMISSION.md)). Every round started after that date is also bound by §6 (admission, goal distance and stop rules). The reasoning behind §6, and the plan for Round 7, are in [`STRATEGY.md`](STRATEGY.md).

---

## 0. If You Are Running as a Delegated Child / Subagent

If you are executing inside a delegated task or subagent context:
- Do the assigned work yourself; **do not** call `delegate_task`, start a `/swarm`, or spawn nested subagents unless your task brief explicitly instructs you to.
- Write **only** inside your explicitly assigned paths:
  - Read-only exploration / brainstorm / deadlock delegates (`isolation: "shared"`): **edit nothing** outside designated scratch/report paths.
  - Sign-off delegates (`isolation: "worktree"`): write **only** `<project>/contracts/signoff_<family>.json` and commit it on your worktree branch.
  - Authoring / search delegates (`isolation: "worktree"`): write only your explicitly assigned deliverables and commit them on your worktree branch.
- In `shared` mode, never run `git commit` unless you are the Coordinator.
- Report exactly which gates and checks you ran, and their results. Never describe a check that was not run, or did not finish, as passed (§6.8).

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
       4. *Bearing Filter (`Discovery` mode, §6.3):* a sub-target that holds in a known countermodel to the primary target scores `-∞`, unless the chain that contains it includes a statement that is false in that model.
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
   - **No Subgoal Displacement:** Verified output that does not bear on the primary target is not progress toward it. Report it under its own mode (`Mapping` or `Library`, §6), never in the language of the primary target.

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
| **O5** | **Dated Novelty Tags & Evidence Classes** | Every deliverable row carries **exactly one** novelty tag from `{new mathematics, first formalization, re-formalization (prior: <source>), routine, restatement (conditional), numerical}`, **exactly one** evidence class from `{Lean kernel, certified computation, LLM-audited (unrefereed)}`, an `External / Human Gate` flag (`yes` / `no`), and a dated literature check (`YYYY-MM-DD`). Projects started after 2026-11-29 add exactly one bearing tag per row (§6). |

---

## 3. Multi-Model Search & Non-Blocking Verification Governance

1. **90/10 Resource Rule (Parallel Exploration Over Redundant Auditing):**
   - Deploy `/swarm` workers (Gemini 4) alongside `delegate_task` peers (Claude) **in parallel on distinct search branches**. The model for each step is chosen from the owner's model table in §6: the strongest model that makes sense for the step, then the next available one when its quota runs out (§6.12).
   - **Lightweight Spec Check (`~10%`):** Cross-check `FrozenRound{N}.lean` target statements (`O1`) and any unformalized `LLM-audited` analytical note for vacuity or statement–claim mismatch. Once a target is formalized in Lean or certified by dual-method interval software, **do not run redundant cross-model prose audits**.
2. **Non-Blocking Provider Availability & Commit-Bound Gate Sign-Off:**
   - If an external provider (`delegate_task`) hits API quota/rate limits mid-round, **never stall search, freezing, or PR merges**. Active `/swarm` models continue exploration and formalization without interruption, relying on **automated Gates 1–6 + Linux `lake comparator`** as the authoritative truth.
   - Before marking a PR ready for merge, record a commit-bound verification manifest (`<project>/contracts/signoff_<family>.json`, naming `audited_commit_sha`, `frozen_manifest_sha256`, and `"verdict": "NO FLAW"` after Gates 1–5 + Gate 6 `--mode draft` exit `0`). The sign-off cites the URL of a green CI run at `audited_commit_sha` and claims only what was actually run (§6.8). When both model families are available, both may record keys; when only one family is online due to quota limits, one commit-bound key + green automated Gates 1–6 & `lake comparator` satisfies `--mode final`. `git diff --no-renames <audited_commit_sha> HEAD` MUST contain ONLY `contracts/signoff_*.json`.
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
   - Allowed only when the round moved the distance (§6.6). Without movement the outcome is `PARK`, unless the owner grants a written extension of one round.
   - Synthesize `<project>/curriculum_memory/ROUND{N}_DISCOVERY_REPORT.md` containing: (i) verified **O5 Claims Ledger**, (ii) **"Three Ways We Fooled Ourselves"**, (iii) **24-Month Literature & Lean Prior-Art Sweep**, (iv) **Search-Space Pruning & PRM Telemetry Summary** (what spaces are now closed vs. high-reward next), (v) **Unresolved Dissent** (if any), and, for rounds bound by §6, (vi) the opening **distance statement**, the **ideas tried** and the **case for stopping** (§6.4, §6.7, §6.11).
   - Update `<project>/README.md` to lead with the verified **O5 Claims Ledger**, and author `<project>/purposes_round{N+1}.md` (strict `# PART I` / `# PART II` split, retiring dead spaces and focusing next-round multi-model + PRM search on the highest-leverage open frontier).
3. **`PARK / STOP`:** If all realistic mathematical and computational levers are exhausted, write `<project>/curriculum_memory/ROUND{N}_PARK_MEMO.md` (with concrete re-entry triggers) and pause for **human-owner confirmation**.
4. **`PARTIAL`:** Never merge red CI or unverified claims into `main`.

### 4.2 PR, CI Verification & Merge Sequence
1. Verify **Gates 1–5 + Gate 6 `--mode draft`** exit `0` locally at `audited_commit_sha`, push it while the PR is still a draft, and wait for a green CI run at that SHA. CI is the only place the sandboxed `lake comparator` runs.
2. Commit `contracts/signoff_<family>.json` (`"verdict": "NO FLAW"`, naming `audited_commit_sha`, `frozen_manifest_sha256` and the URL of that CI run, touching zero non-signoff files after `audited_commit_sha`). Sign only for your own model family. If the other family's sign-off names an older commit, delete it in the same commit.
3. Verify **Gate 6 `--mode final`** exits `0` locally.
4. Push, run `gh pr ready` (triggering CI `ready_for_review` in `--mode final`), link via `link_pull_request`, and monitor via `watch_pull_request`. Do not merge, and do not ask the owner to merge, before that final-mode run is green: a PR merged without its sign-off commit leaves `main` failing Gate 6.
5. Pause for **human-owner approval** ONLY if claiming `new mathematics` / `Breakthrough`, recommending `PARK`, or asking for an extension under §6.6. Otherwise, once all GitHub Actions checks (`Gates 1-2` and `Gates 3-6` including `lake comparator`) pass green, merge into `main` with a merge commit (`gh pr merge --merge --delete-branch`; squashing or rebasing breaks the sign-off's commit binding), call `unwatch_pull_request`, and sync local `main`. Opening another round is a separate decision under §6.6.

---

## 5. Standard Automated Acceptance Gates (All 6 Wired in CI)

- **GitHub Actions Rules:** `on.pull_request.types: [opened, synchronize, reopened, ready_for_review]`; checkout `ref: ${{ github.event.pull_request.head.sha || github.sha }}` with `fetch-depth: 0`; pass `lake-package-directory: <project>/formal_lean` to `leanprover/lean-action@v1`; select `--mode draft` on draft PRs and `--mode final` on ready PRs and `main`; set `timeout-minutes` on every job and a `concurrency` group that cancels superseded runs.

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

---

## 6. Project Admission, Goal Distance & Stop Rules

Adopted 2026-11-29 after PiTower. The reasoning is in [`STRATEGY.md`](STRATEGY.md). These rules bind every project and round started after that date. Where a rule names a Gate 6 check, the project's Phase 0 scaffold MUST implement that check before Round 1 opens. Until it exists, the owner checkpoint named beside it is the enforcer.

**Definitions.**
- **Mode.** Every round declares exactly one: `Scouting` (choose the next target; nothing changes outside scratch space, and small reproduction probes are allowed; one day at most), `Discovery` (settle the target), `Mapping` (prove why known methods fail; two rounds at most), or `Library` (formalize known results chosen by outside demand). Changing mode is an owner decision.
- **Distance.** For a bound or record target: the best bound that a deterministic checker has certified; certifying a published but unverified record moves it, and so does improving the record. For a theorem target: the weakest named open statement `R` with a kernel-checked `R → T_primary`. A round *moved the distance* only if that certified bound improved, or `R` was replaced by `R′` with `R → R′` kernel-checked and `R′` not known to imply `R`.
- **Bearing.** Every ledger row carries exactly one tag: `step` or `reduction` (a kernel-checked implication `bearing_<id>` from the row, plus named open statements, to `T_primary` exists), `crux` (a direct attempt at the crux, whether it lives or dies), `barrier` (closes a route), `tool` (used by a named `step`, `reduction` or `crux` row), or `none`. For a bound or record target, `step` means a certified bound or the certificate behind it.
- **Crux.** The statement on the path to the target that is false in every known countermodel, or beyond every known method.

| # | Rule | Enforced by |
|---|---|---|
| **6.1** | **Admission before Round 1.** `<project>/ADMISSION.md` answers, with dated primary sources, the seven questions of `STRATEGY.md` Appendix A: certificate shape; no known barrier and a known mechanism; monotone metric; external statement and referee; search fit; calibration; budget and kill criteria. It also records the dependency-origin and licence review of every external package or dataset the project would use. A `Mapping` or `Library` project answers only the questions on external referee and on budget. The owner may override a failed admission in writing; the memo then lists the questions that fail and the limit the owner sets. | Owner approval or override written into the memo; Gate 6 requires the file and its headings |
| **6.2** | **Crux first.** Part I of every `Discovery` round spec names the crux. The round attacks the crux before anything downstream of it. If no candidate crux can be named, the outcome is `PARK`. | Part I heading `Crux`; owner approval of the spec |
| **6.3** | **Decoy test for sub-targets.** A sub-target that holds in a known countermodel to the target is a decoy. It may be frozen or funded only inside a chain that contains a statement false in that model. Bearing is assigned when a target is frozen, not after it is proved. | `bearing_<id>` certificates replayed in Gate 5; Gate 6 ledger check |
| **6.4** | **Distance statement.** Every round report opens with the distance before and after the round. Counts of modules, declarations, digits or tests never appear in a title, headline or summary. | Gate 6 heading check; reviewer |
| **6.5** | **Side-quest cap.** Rows tagged `none`, and `tool` rows without a named consumer, receive at most 10% of a round's compute. | Budget table in Part II; stop/go review |
| **6.6** | **Stop is the default.** `ADVANCE` requires that the round moved the distance. Without movement the outcome is `PARK`, unless the owner grants a written extension of one round. A new `barrier` row triggers a stop/go review before further compute is spent. | Gate 6 `--mode final`; owner |
| **6.7** | **Stop/go review.** At every round end and after every barrier, one fresh-context model per available family, neither the coordinator nor the model that owns the crux, writes the strongest case for `PARK` from the ledger alone. The report carries that case unedited, with the decision. An advisor is never asked only what to do next. | Report heading `Case for stopping` |
| **6.8** | **Evidence-bound verification.** A commit may be called verified only with the URL of a green CI run at that SHA. A sign-off cites that run and claims only what was run. A gate that does not finish has failed. | Sign-off field `ci_run_url`; workflow `timeout-minutes` |
| **6.9** | **Provisional novelty.** `first formalization` and `new mathematics` stay `LLM-audited` until someone outside the repository confirms them. The row records the searches that were run. | Ledger; the external referee named under 6.1 |
| **6.10** | **Plain language and owner brief.** No tiers, superlatives or exclamation marks in ledgers, reports, PR titles or commit subjects. Each round ends with an owner brief of at most 15 lines: distance before and after, what closed, the case for stopping, the recommended outcome. | Reviewer |
| **6.11** | **Think before building.** A `Discovery` round opens with a thinking-only block: at least three independent attempts at the crux, blind to each other, spread across model families where available and across different lenses (kinds of proof), not only one toolbox. Each attempt is one page: the mechanism, why it escapes each known barrier, and a first lemma that can be tested in an hour and is itself false at a named decoy. A different model attacks each page with the decoy test, negative controls (cases where the claim is false), positive controls (cases where the truth is known) and the 60-second falsification rule. No Lean is written for an idea that has not survived. An idea that survives is reported as a mechanism: it does not move the distance, and it is grounds only for asking the owner for one more round. Dead ideas go to the obstruction log with the reason. | Schedule in Part II; report heading `Ideas tried` |
| **6.12** | **Strongest model that makes sense.** Part II of the round spec carries a model table: for each step, the strongest model whose profile fits the step, chosen from the owner's table below, and its fallbacks. When the provider returns a quota error for a model, the next available model in the ranking takes the step, and the result is marked. Coordination, long reading and volume work go to the model whose profile fits them, not to the model that is strongest at mathematics. | Model table in Part II; at each checkpoint the coordinator reports what the provider shows about remaining quota, or "unknown" |

**Model table (supplied by the owner, 2026-11-29).** The index column is copied as supplied; the first row uses a different scale from the others.

| Rank | Model | Highest effort | Index | Profile | Use for |
|---|---|---|---|---|---|
| 1 | Claude Fable 5.2 | `xhigh` | #1 overall (ECI 173) | Best-in-class formal proofs (Lean), abstract reasoning, frontier mathematics | First choice for hard mathematics: lenses, breaking, deepening, first lemmas. Limited quota |
| 2 | Gemini 4 Neon | `xhigh` | 61 | Nearly tied with Fable 5.2; applied STEM, long-context logic, competition mathematics | First choice for coordination, long-context synthesis and the lenses that fit its profile. First fallback for Fable. Breaker of Claude-authored ideas |
| 3 | Claude Opus 5.5 | `high` / `max` | 59 | Strong general and coding intelligence; a ceiling on deep formal mathematics | First choice for code, numerics, controls and reports. Next fallback for mathematics |
| 4 | Gemini 4 Carbon | `high` | 59 | Solid STEM and long-horizon reasoning; outperformed by Neon | Calibration cases and the case for stopping. Next fallback |
| 5 | Gemini 4 Argon | `high` | 51–53 | Upper-mid tier; well behind the top four on hard mathematics | Source fetching, log entries, formatting. No hard mathematics |
