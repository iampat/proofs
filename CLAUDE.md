# CLAUDE.md — Repository Playbook for Formal Theorem Proving & Dual-Model Collaboration

This document governs **all** formal theorem-proving and mathematical discovery projects in `iampat/proofs` (parametrized below by project directory `<project>/` and Lean library root `<Lib>`). **Model Family A** and **Model Family B** (exact rosters and model IDs are defined in each round's `<project>/purposes_round{N}.md` Part II) collaborate as equal peers across every stage. See also [`AGENTS.md`](AGENTS.md) and [`GEMINI.md`](GEMINI.md), which point non-Claude agent harnesses directly to this playbook.

---

## 0. If You Are Running as a Delegated Child / Subagent

If you are executing inside a delegated task or subagent context:
- Do the assigned work yourself; **do not** call `delegate_task`, start a `/swarm`, or spawn nested subagents unless your task brief explicitly instructs you to.
- Write **only** inside your explicitly assigned paths:
  - Read-only review / brainstorm / deadlock delegates (`isolation: "shared"`): **edit nothing**.
  - Two-Keys sign-off delegates (`isolation: "worktree"`): write **only** `<project>/contracts/signoff_<family>.json` and commit it on your worktree branch.
  - Authoring delegates (`isolation: "worktree"`): write only your explicitly assigned deliverables and commit them on your worktree branch.
- In `shared` mode, never run `git commit` unless you are the Coordinator.

---

## 1. Core Principles

1. **Claims Ledger First:** Never judge progress by raw theorem count or line count. Every `<project>/README.md` MUST lead with an **O5 Claims Ledger** assigning every deliverable exactly one novelty tag and one evidence class.
2. **Strict Separation of Math and Execution:** Every round specification `<project>/purposes_round{N}.md` MUST be strictly split into:
   - **Part I — Mathematical Problem, Frontier & Guardrails:** Pure mathematics, honest baseline claims ledger, stop-list, canonical deliverables table with IDs and evidence classes, and dated primary sources. Zero file paths, zero CI mechanics, zero tool names, zero execution timings, and zero Lean signatures (preserving Protocol 1 blinding).
   - **Part II — Dual-Model Pipeline, Ownership & Execution Instructions:** Concrete model rosters, exhaustive disjoint file ownership, Phase 0–D workflow, enforceable CI gates, and PR/merge rules.
3. **No Self-Deception:** Ban **hypothesis laundering** — defined precisely as (a) an ad hoc hypothesis whose derivation of the target conclusion is a trivial algebraic/logical rearrangement or contrapositive, or (b) an ad hoc non-standard conjecture stronger than the conclusion with no independent standing in the literature. (Named open conjectures such as explicit Schanuel instances are permitted only when tagged `restatement (conditional)` and never counted toward unconditional tiers.) Ban ungrounded heuristic margins and calling any problem "open" or any bound a "record" without a dated literature check covering journals, arXiv, Mathlib `master`, open Mathlib PRs, and GitHub.
4. **60-Second Falsification Rule:** Before investing formalization effort in any new non-trivial intermediate lemma or conjecture, spend up to 60 seconds trying to falsify it numerically or symbolically on random and edge-case inputs.

---

## 2. Lean 4 + Mathlib Verification Discipline

### 2.1 Directory & Build Hygiene (`Verified/` vs. `Staging/`)
- **`<project>/formal_lean/<Lib>/Verified/`:** Strictly kernel-verified modules only. Every `.lean` file in `Verified/` MUST be transitively imported by `<Lib>.lean` (enforced automatically in Gate 5 so no module can silently go unbuilt).
- **`<project>/formal_lean/<Lib>/Staging/`:** Work-in-progress proofs and subgoal decompositions. `Verified/` MUST NEVER import `Staging/` (checked directly on compiled module imports in Gate 5), and `Staging/` declarations NEVER count toward verified claims.
- **Explicit Conditional Parameters Only:** Every conditional theorem MUST take its unproved assumptions as explicit `Prop` parameters (never custom `axiom`s).
- **Prebuilt Cache & Concurrency:** Fetch Mathlib oleans via `lake exe cache get` before `lake build` (never compile Mathlib from scratch). Serialize `lake build` across agents sharing one checkout, or isolate editing agents via separate worktrees.

### 2.2 Five Uncheatable Oracle Rules (`O1–O5`)

Every project enforces all five oracles. For projects where a domain-specific oracle (such as `O2` or `O4`) does not mathematically apply, Phase 0 may record `N/A` **only with Two-Keys written justification** in the frozen manifest.

| Oracle | Name | Mandatory Rule & Enforcement |
|---|---|---|
| **O1** | **Frozen Statements & Append-Only Tag Chain** | Before proving starts (Phase 0), the **non-proving** model family authors `<Lib>/Verified/FrozenRound{N}.lean` importing **Mathlib ONLY** (inlining any needed helper definitions so no unhashed project file can alter statement semantics) and holding `def T_<id> : Prop := ...` for every target, including the primary open problem. An Oracle-owned manifest `<project>/contracts/frozen_round{N}.json` lists `{id, tier, evidence_class, status: "open" \| "proved" \| "refuted" \| "staged_freeze", proof_symbol, necessity}` plus SHA-256 hashes of `FrozenRound{N}.lean`, `lean-toolchain`, `lake-manifest.json`, and Part I of `purposes_round{N}.md`, anchored to a pushed git tag `freeze/<project>-round-{N}` (protected via GitHub tag ruleset on `freeze/**` disallowing deletion and force-update; no force-push on the round branch after tagging). An Oracle-owned `FrozenRound{N}Check.lean` holds `theorem frozen_<id> : T_<id> := <proof_symbol>` for `status == "proved"` targets ONLY. **Staged freezes & amendments** are strictly **append-only**: staged targets (`status: "staged_freeze"`) are frozen after their prerequisite passes Protocol 2 via Protocol 1 and tag `freeze/<project>-round-{N}-staged-<id>`; refuted targets stay marked `status: "refuted"` with a counterexample artifact and append `T_<id>_v2` under tag `freeze/<project>-round-{N}-amend-<k>` logged in the Claims Ledger. Gate 6 walks the ordered freeze tag chain and verifies that each successive `FrozenRound{N}.lean` is a **byte-for-byte prefix extension** of the previous tag's frozen file, while Gate 5 verifies in Lean that every `proved` manifest ID has a compiled declaration `frozen_<id>` with definitionally equal type `T_<id>`. |
| **O2** | **Uniformity ("Floor-Free")** | A claimed "floor-free" or "structural" **non-integrality** theorem counts ONLY when stated and proved as a `∀`-theorem over an infinite family with unbounded values (preventing smuggled finite-precision floors). **Exempt:** irrationality or transcendence of a single named constant (where no finite floor calculation can settle the claim). |
| **O3** | **True-Negative & Hypothesis-Necessity Testing** | Every proof method, search criterion, or conjecture MUST fail on **true negatives** (instances where the conclusion is provably *false*, never rejecting a method merely because it holds on sibling true positives). For **Lean theorems**, O3 is enforced by compiling one Lean witness per non-trivial hypothesis (`O3Witnesses.lean`) showing the conclusion fails when that hypothesis is dropped — **where a counter-instance is provable**; where necessity of a hypothesis is itself an open problem, the frozen manifest records `necessity: "open"` with a dated citation, approved under Two Keys. |
| **O4** | **Blind Reproduction** | Every numerical, Diophantine, or optimization engine MUST reproduce peer-reviewed benchmark records from method parameters alone, independently re-computed (blind) by the opposite model family via two independent calculation methods in interval arithmetic plus exact rational / $p$-adic sanity checks where applicable. |
| **O5** | **Dated Novelty Tags & Evidence Classes** | Every claimed deliverable row carries **exactly one** novelty tag from `{new mathematics, first formalization, re-formalization (prior: <source>), routine, restatement (conditional), numerical}`, **exactly one** evidence class from `{Lean kernel, certified computation, LLM-audited (unrefereed)}`, a separate `External / Human Gate` indicator (`yes` / `no`), and a dated literature check (`YYYY-MM-DD` + primary citation). Split multi-part deliverables into sub-rows rather than combining tags. `re-formalization` receives zero `first formalization` credit. |

---

## 3. Dual-Model Peer Collaboration Architecture

### 3.1 Governance: Commit-Bound Two Keys & Author-Is-Never-Judge
1. **Two Keys (Commit-Bound):** Nothing enters a frozen `O1` manifest, `Verified/` promotions, trust-critical infrastructure (`.github/`, `Makefile`, `lakefile.*`, `lean-toolchain`, `lake-manifest.json`, axiom/integrity audit scripts, `redteam_filter/`), or a README Claims Ledger without explicit sign-off from **both** model families.
   - Each Key is a committed JSON file (`<project>/contracts/signoff_<family>.json`) authored by that family (via a `worktree` delegate whose ONLY writable path is that sign-off file, or by the Coordinator for its own family) recording: `audited_commit_sha`, `frozen_manifest_sha256`, `verdict`, and `artifact_checklist`.
   - **Formal Sign-Off Commit Rule (checked by Gate 6 `--mode final`):**
     1. Both sign-off files MUST record the **exact same `audited_commit_sha`** and **`"verdict": "NO FLAW"`**.
     2. `git diff --name-only <audited_commit_sha> HEAD` MUST be a subset of `{<project>/contracts/signoff_<family_A>.json, <project>/contracts/signoff_<family_B>.json}`. Any later code, proof, CI, or doc commit automatically voids both Keys and forces a fresh Two-Keys review.
   - Any veto MUST cite a concrete artifact (counterexample, failing test/Lean error, vacuity derivation, or dated source) and is lifted ONLY by a concrete counter-artifact.
2. **Author-Is-Never-Judge:** On every track, one model family acts as **Builder** and the opposite family acts as **Statement (`O1`) & Oracle Owner** (swapping across tracks within a round and rotating across rounds).
   - *Lean kernel clarification:* Because the Lean 4 kernel independently checks proof terms, Author-Is-Never-Judge for Lean tracks governs **frozen statements (`O1`), O3 hypothesis-necessity witnesses / `necessity: "open"` entries, axiom/gate integrity, and O5 novelty tags** — not re-writing kernel-checked tactics.
3. **Failure & Unavailable-Provider Defaults:**
   - Unresolved Two-Keys disagreement ⇒ deliverable is **not promoted**, recorded in **Unresolved Dissent**, and escalated to the human owner.
   - Required second model family unavailable ⇒ **HALT** and notify the human owner; never silently drop Two Keys or fall back to single-family approval.

### 3.2 Dispatch, Worktree & License Rules
- Query `orchestrator_capabilities` once per coordinator thread before the first cross-provider `delegate_task`.
- **Fresh Context Per Review:** Every new review, re-check, or deadlock handoff MUST launch a **new `delegate_task`** (never `t3_thread_send` to an older delegate thread). Never poll a running delegate; wait reactively for completion.
- **Worktree Checkpoint Rule:** Because `isolation: "worktree"` branches from parent `HEAD` (excluding uncommitted edits), the Coordinator MUST create a clean checkpoint commit before spawning any `worktree` delegate. The delegate commits its deliverable onto its isolated branch; the Coordinator reviews and integrates it cleanly onto the round branch.
- **Strict Disjoint Ownership:** Every worker writes ONLY inside its explicitly owned paths in Part II and exchanges structured outputs via backward-compatible JSON/JSONL in `<project>/contracts/` (no raw `NaN`/`Infinity`).
- **Clean-Room & Third-Party License Rule:** Any `re-formalization` MUST be strictly **clean-room** (no copying from external repos) unless the Coordinator performs an origin & license check, obtains explicit human-owner approval, and explicitly tags the work as an attributed port (never copy from unlicensed repositories).

### 3.3 Four Mandatory Dual-Model Protocols

#### Protocol 1 — Blind Double Derivation (Phase 0 & Staged Statement Freezes)
1. Using a fixed, neutral, **math-only brief** (from Part I, containing zero pre-written Lean code), Model Family A and Model Family B (`effort: max`) independently write: (a) exact Lean 4 signatures importing Mathlib only, (b) open-vs-proved and Lean prior-art status sweeping Mathlib `master`, open Mathlib PRs, and GitHub with dated sources, and (c) kill criteria.
2. **Both** independent drafts are saved/committed before either family reads the other's draft.
3. Diff both drafts, resolve every discrepancy against primary sources, commit `FrozenRound{N}.lean` + manifest, and push the immutable freeze tag.

#### Protocol 2 — Blind Falsification Review (Adversarial Red-Team)
1. The reviewing model receives **only** the stated claim, frozen signature, and executable code/proof artifacts — **never** the author's persuasive narrative.
2. The reviewer MUST return one explicit verdict from:
   - `COUNTEREXAMPLE`, `VACUITY / HYPOTHESIS LAUNDERING`, `TRUE-NEGATIVE FAILURE`, `PROOF GAP`, `STATEMENT–CLAIM MISMATCH`, `UNVERIFIED`, or `NO FLAW` (accompanied by the exact executed checklist).
3. Any missing or ambiguous verdict counts as **NO KEY**.

#### Protocol 3 — Lean Deadlock Breaker
1. **Trigger:** Automatically invoked if a prover fails **2 distinct proof strategies OR 45 minutes** (tracked with start/stop timestamps in `<project>/contracts/deadlock_log.jsonl`) on one named Lean theorem/lemma.
2. Package a minimal self-contained `.lean` reproduction (imports, exact goal, failed approaches, compiler errors) and send via a fresh `delegate_task` (`effort: max`, `shared`, no nested recursion) to the opposite model family.
3. **Cap:** At most **3** `effort: max` deadlock handoffs per track without Coordinator + human-owner approval.
4. **Valid Responses:** ONLY (a) a compiling proof, (b) at most 4 compiling intermediate sub-lemma signatures, or (c) a refutation/counterexample triggering an O1 append-only amendment.

#### Protocol 4 — Dual-Model Critical Post-Mortem (`Round N → N+1` or `PARK`)
Executed automatically at the end of Round $N$ whenever the primary open problem remains unsolved (Section 4).

---

## 4. Mandatory Round Lifecycle: Draft PR, Post-Mortem (`N → N+1` / `PARK`), CI & Merge

Every round runs on a dedicated feature branch `<project>/round-{N}` branched from `main`. Never push unverified commits directly to `main`.

### 4.1 Phase 0 Draft PR & Early CI Wiring
- Build and wire ALL six automated gates (Section 5) in **Phase 0**, NOT at the end of the round.
- Immediately after pushing the Phase 0 freeze tag `freeze/<project>-round-{N}`, open a **Draft PR** targeting `main` so CI runs Gates 1–5 + Gate 6 `--mode draft` on every push from Day 1.

### 4.2 Hard End-of-Round Decision Gate
At the close of Round $N$'s technical phases, classify the round into one of four outcomes:

1. **`SOLVED`:** Primary frozen open problem unconditionally proved in `Verified/` passing `O1–O5`, all CI gates, Two Keys, AND **explicit human-owner approval** before merging any `new mathematics` or `Breakthrough` claim.
2. **`ADVANCE` (Unsolved ⇒ Author `purposes_round{N+1}.md`):** Round $N$ is **NOT COMPLETE** until both model families execute **Protocol 4** on `<project>/round-{N}` BEFORE recording final Two Keys:
   - Each family independently writes: (i) an **O5 Claims Ledger** confirming/refuting every `new mathematics` and `first formalization` claim of the other, (ii) **"Three Ways We Fooled Ourselves"**, (iii) a **24-Month Literature & Lean Prior-Art Sweep** (arXiv, journals, Mathlib `master`, open Mathlib PRs, GitHub) per track with exact dates/links, and (iv) a **Referee-Style Frontier Diagnosis**.
   - Merge into `<project>/curriculum_memory/ROUND{N}_DISCOVERY_REPORT.md` with an explicit **Unresolved Dissent** section, and have the Coordinator update `<project>/README.md` to lead with the verified **O5 Claims Ledger**.
   - One designated drafting family authors `<project>/purposes_round{N+1}.md` (Part I / Part II split, retiring dead ends, fixing machinery flaws, rotating Builder/Oracle roles, recalibrating or raising targets toward the true mathematical wall).
   - The **opposite** model family reviews `purposes_round{N+1}.md` via a fresh `delegate_task` (`role: "review"`, `effort: "max"`, `shared`). Repeat revision + fresh re-review until **zero `[BLOCKING]` findings remain** (the drafter never unilaterally declares findings resolved).
3. **`PARK / STOP`:** If both models (or the human owner) conclude that the remaining wall exceeds current mathematical/computational reach with no realistic next-round lever, write `<project>/curriculum_memory/ROUND{N}_PARK_MEMO.md` (with explicit re-entry triggers) alongside `ROUND{N}_DISCOVERY_REPORT.md` and pause for the **human owner** to confirm `PARK` vs. launching Round $N+1$.
4. **`PARTIAL / MISSED BRONZE`:** Never merge red CI or unverified claims into `main`. Either fix on the branch or strip unverified work into an honest `PARTIAL` post-mortem PR (green CI only) with `purposes_round{N+1}.md` or `ROUND{N}_PARK_MEMO.md`.

### 4.3 Mandatory End-of-Round PR, CI Verification & Merge Sequence
Execute in this exact order (so Two Keys never collide with `--mode final`):
1. At the candidate `audited_commit_sha`, run **Gates 1–5 + Gate 6 `--mode draft`** locally — every gate MUST exit `0`.
2. Record commit-bound **Two Keys** (`signoff_<family_A>.json` and `signoff_<family_B>.json`, both naming `audited_commit_sha` and `"verdict": "NO FLAW"`).
3. Run **Gate 6 `--mode final`** locally — MUST exit `0`.
4. Push, mark the Draft PR ready (`gh pr ready`, triggering CI `ready_for_review` in `--mode final`), ensure it is linked via `link_pull_request`, and watch CI via `watch_pull_request` (never `sleep` loops or `gh --watch`).
5. Obtain **human-owner approval** whenever a PR claims `new mathematics` or `Breakthrough`, or recommends `PARK` (enable GitHub branch protection with required checks on `main` and tag ruleset protecting `freeze/**`).
6. Once ALL GitHub Actions checks are green and required approvals are satisfied, merge into `main` (`gh pr merge --merge --delete-branch`), call `unwatch_pull_request`, and sync local `main`.

---

## 5. Standard Automated Acceptance Gates & CI Reference

Every project's `<project>/Makefile` (`make verify`) and `.github/workflows/` MUST wire all six gates in **Phase 0**:

- **GitHub Actions Trigger & Checkout Rules:**
  - `on.pull_request`: MUST specify `types: [opened, synchronize, reopened, ready_for_review]` so `gh pr ready` triggers `--mode final`.
  - Checkout MUST use `ref: ${{ github.event.pull_request.head.sha || github.sha }}` (the PR head commit, NOT GitHub's synthetic merge commit) with `fetch-depth: 0` (full commit history and `freeze/**` tags).
  - Mode selection: `--mode draft` when `github.event_name == 'pull_request' && github.event.pull_request.draft == true`; `--mode final` on non-draft `pull_request` events and on `push` to `main`.
  - Pass `lake-package-directory: <project>/formal_lean` to `leanprover/lean-action@v1` (not `project-path`).

```bash
# Gate 1: Project test suites (all required deps installed strictly, no silent `|| true`)
.venv/bin/pytest <test_dirs> -v

# Gate 2: O3 True-negative / red-team self-test (where applicable)
.venv/bin/python -m <o3_self_test_module>

# Gate 3: Lean 4 + Mathlib build (including FrozenRound{N}Check.lean & O3Witnesses.lean)
(cd formal_lean && lake build)

# Gate 4: Hardened forbidden-token grep across Verified/ (fails on BOTH match=0 AND error=2!)
set +e
grep -rnE "\b(sorry|sorryAx|axiom|admit|admitGoal|unsafe|native_decide|implemented_by|ofReduceBool|skipKernelTC)\b|decide\s*\+\s*native" formal_lean/<Lib>/Verified/
rc=$?
set -e
test "$rc" -eq 1

# Gate 5: Lean environment audit (`collectAxioms`, imports, root coverage & manifest proof types)
(cd formal_lean && lake env lean ../scripts/audit_axioms.lean)
# Must verify in the compiled Lean Environment:
#   (a) enumerating declarations BY MODULE (`env.const2ModIdx` across every `<Lib>.Verified.*` module,
#       NOT by declaration namespace prefix!), audited count > 0, and every declaration uses ONLY
#       axioms in `[propext, Classical.choice, Quot.sound]`;
#   (b) every `Verified/*.lean` file on disk is transitively imported by `<Lib>.lean`;
#   (c) zero `<Lib>.Staging.*` modules appear in `env.header.moduleNames` (closing guillemet import bypasses);
#   (d) every `status == "proved"` ID in `contracts/frozen_round{N}.json` exists as `frozen_<id>` in
#       `FrozenRound{N}Check` with definitionally equal type `T_<id>`.
# In Linux CI (where `bwrap` is available), ALSO run `lake check` / `lake comparator` to independently
# re-verify kernel proof terms beyond `collectAxioms`.

# Gate 6: O1 Freeze-tag chain, Two-Keys commit binding & end-of-round completeness check
.venv/bin/python scripts/verify_round_integrity.py --mode <draft|final>
# Always checked (`--mode draft` and `--mode final`):
#   (a) walks the ordered `freeze/<project>-round-{N}*` tag chain, verifying hashes of `FrozenRound{N}.lean`,
#       `lean-toolchain`, `lake-manifest.json`, and Part I, and asserting each successive `FrozenRound{N}.lean`
#       is a byte-for-byte prefix extension of the previous tag's file;
#   (b) manifest `proved` IDs match Gate 5's Lean-verified set.
# Enforced in `--mode final`:
#   (c) both `contracts/signoff_<family_A>.json` and `contracts/signoff_<family_B>.json` exist, carry
#       `"verdict": "NO FLAW"`, name the exact same `audited_commit_sha`, and
#       `git diff --name-only <audited_commit_sha> HEAD` contains ONLY those sign-off file(s);
#   (d) if primary target is not `status == "proved"`, `curriculum_memory/ROUND{N}_DISCOVERY_REPORT.md`
#       and either `purposes_round{N+1}.md` or `curriculum_memory/ROUND{N}_PARK_MEMO.md` exist.
```
