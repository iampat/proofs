/swarm Advance the PiTower neuro-symbolic discovery system (Round 2: Rungs 5–8) to push both the unconditional Lean 4 frontier and the minimal conditional / obstruction frontier for whether the fourth tetration of pi (pi^(pi^(pi^pi)), evaluated top-down) is an integer.

---

# PART I — MATHEMATICAL PROBLEM, FRONTIER & GUARDRAILS

## 1. Round 1 Baseline & Why Round 2 Exists
In Round 1 (`4797e52`), PiTower proved **58** Lean 4 + Mathlib theorems (`47` unconditional, `11` conditional on explicit `Prop` hypotheses, `0` `sorry`/`axiom`/`admit`):
- Unconditional `Transcendental ℚ Real.pi` (from Lindemann–Weierstrass + `exp(i*pi) = -1`) and `Transcendental ℚ (Real.log N)` for `N >= 2`.
- Unconditional consecutive exclusion: for all `n : ℕ`, `tetration Real.pi n` and `tetration Real.pi (n + 1)` cannot both be integers (nor can `tet_n(pi) in Q` while `tet_{n+1}(pi)` is algebraic).
- Conditional `SchanuelConjecture → Transcendental ℚ (tetration Real.pi 4)` and `→ ¬ ∃ N : ℤ, tetration Real.pi 4 = N`, plus strictly weaker `TowerSchanuelUpTo4` and single-step `AlgebraicIndependent ℚ ![pi, tet2, tet3] + SchanuelAtPiTower 4` reductions.
- Unconditional consequences of `tet4_pi = N in Z`: `Irrational (tet3_pi)`, `Transcendental ℚ (tet3_pi * ln pi)`, and `3^(3^27) < N`.
- 500-digit `mpmath.iv` proof of `36 < tet2_pi < 37` and `1340164183006357435 < tet3_pi < 1340164183006357436` (certifying `N = tet4_pi` has `666,262,452,970,848,504` decimal digits), plus 9 empirical obstructions in `curriculum_memory/obstruction_log.jsonl`.

**Round 1 Gaps to Close in Round 2:**
1. `tet2_pi ∉ ℤ` and `tet3_pi ∉ ℤ` are verified only in Python (`mpmath.iv`), not yet in Lean 4 (`3^(3^27)` is far weaker than `10^(6.66e17)`).
2. `GelfondSchneiderProp` in `exists_transcendental_tet2_eq_two` is still an unproved `Prop` hypothesis, and `algIndep_tet3_and_step5_implies_not_int_tet4` assumes multivariate algebraic independence where only `ℚ`-linear independence of `![1, pi, tet2, tet3]` is needed.
3. The 9 mapped obstructions are empirical logs, not yet machine-checked Lean 4 sharpness/impossibility meta-theorems.
4. `witness_search/` mutated fixed numeric templates rather than synthesizing open-ended symbolic programs, and did not yet test odd-multiple period decoys `(2k + 1)*pi` or non-classical `pi` identities (Nesterenko modular algebras, elliptic periods).

## 2. Mandatory Mathematical Guardrails
1. **Strict `pi`-ness & Branch-Uniqueness Guardrail:**
   - No valid proof for `tet4_pi ∉ ℤ` may treat `pi` merely as an arbitrary transcendental number (since `T^T = 2` is transcendental, and dense fourth super-roots `t_N` solving `tetration t_N 4 = N` exist arbitrarily close to `pi`).
   - Every candidate proof MUST explicitly invoke a defining analytic identity of `pi` AND distinguish `pi` from odd-multiple period decoys `(2k + 1)*pi` (which also satisfy `exp(i*alpha) + 1 = 0`!). Thus `exp(i*pi) + 1 = 0` must be paired with branch-pinning (e.g., `3 < pi < 4` / minimal positive half-period) or a unique identity of `pi` (such as Nesterenko's `(pi, e^pi, Gamma(1/4))` modular relation at `q = e^(-2*pi)`).
2. **Counter-Assumption Discipline:** Every candidate proof branch starts explicitly from `tetration Real.pi 4 = N` (`N : ℤ`, equivalently `tetration Real.pi 3 * Real.log Real.pi = Real.log N`).
3. **No Vacuous or Axiom-Smuggling Proofs:** All conditional hypotheses in Lean 4 must be explicit `Prop` parameters (`0` custom `axiom`s, `0` `sorry`/`admit`/`unsafe`/`native_decide`/`implemented_by`).

## 3. Five Mathematical Frontier Tracks (Rungs 5–8)

### Track I (Rung 5): Complete Unconditional Closure in Lean 4
1. **Verified Interval Bounds (`IntervalBounds.lean`, `Tet2Tet3NonInt.lean`):**
   - Build kernel-checked rational/dyadic Taylor enclosures for `Real.log` and `Real.exp` (with range reduction).
   - **Mandatory:** Prove `tet2_pi_bounds : (36 : ℝ) < tetration Real.pi 2 ∧ tetration Real.pi 2 < 37` and `tet2_pi_not_int : ¬ ∃ N : ℤ, tetration Real.pi 2 = N`.
   - **Stretch Target:** Using a verified ≥25-digit Machin enclosure of `Real.pi`, prove `tet3_pi_bounds` (`1340164183006357435 < tet3_pi < 1340164183006357436`), `tet3_pi_not_int`, and `tet4_pi_exact_digit_bounds` (`1340164183006357435 * ln(pi) < ln(N) < 1340164183006357436 * ln(pi)`).
2. **General Hermite–Lindemann & Unconditional Gelfond–Schneider (`HermiteLindemann.lean`, `GelfondSchneider.lean`):**
   - Generalize Round 1's Lindemann–Weierstrass machinery to prove `transcendental_exp_of_isAlgebraic_ne_zero` (`α` nonzero algebraic `⇒ Transcendental ℚ (Complex.exp α)`).
   - Modularly formalize Gelfond–Schneider (Siegel's lemma, Liouville height lower bound, Schwarz lemma / maximum modulus, zero estimate) in `Verified/`, keeping any unfinished assembly in `Staging/`. Once complete, discharge `GelfondSchneiderProp` to make `exists_transcendental_tet2_eq_two : ∃ T : ℝ, 1 < T ∧ Transcendental ℚ T ∧ tetration T 2 = 2` unconditional.

### Track II (Rung 6): Minimal Hypothesis Lattice & Formal Obstruction Meta-Theorems
1. **Tightening Conditional Reductions (`MinimalHypotheses.lean`):**
   - **Linear-Independence Downgrade:** Prove `linIndep_tet3_and_step5_implies_transcendental_tet4` assuming only `LinearIndependent ℚ ![1, Real.pi, tetration Real.pi 2, tetration Real.pi 3]` + `SchanuelAtPiTower 4` (strictly weaker than `AlgebraicIndependent ℚ ![pi, tet2, tet3]`).
   - **2-Element Collapse:** Prove `tet4_not_int_of_tet5_not_mem_poly_pi` (`tet5_pi ∉ ℚ[pi] ⇒ tet4_pi ∉ ℤ`) and `tet4_not_rat_of_algIndep_pi_tet5`.
   - **2/3-Tuple Schanuel Consequences:** Prove that under `tet4_pi = N in ℤ`, `![i*pi, ln(pi), tet3_pi * ln(pi)]` is unconditionally `ℚ`-linearly independent, so 3-tuple Schanuel alone forces `AlgebraicIndependent ℚ ![pi, ln(pi), tet3_pi]`.
   - **Effective Linear-Form & Prime-Power Reductions:** Formalize explicit Baker–Mahler threshold conditions on `|q*ln(N) - p*ln(pi)|` vs. continued-fraction partial quotients of `tet3_pi`, plus prime-power splitting `tet4_pi = m^k ↔ (tet3_pi / k) * ln(pi) = ln(m)`.
2. **Formal Obstruction & Sharpness Meta-Theorems (`ObstructionTheory.lean`):**
   - **Dense Fourth-Super-Root Barrier (Unconditional):** Prove `dense_fourth_super_roots_near_pi : ∀ ε > 0, ∃ t N, 1 < t ∧ |t - Real.pi| < ε ∧ tetration t 4 = N` (proving no finite-precision approximation of `pi` alone can exclude `tet4_pi ∈ ℤ`).
   - **Schanuel Dimension-5 Sharpness:** Prove generator-minus-exponent deficit is `0` for `k ∈ {1, 2, 3}` and hits `-1` for the first time at `k = 4`.
   - **Exponential-Matrix Vacuum Lemma:** Define `FourExponentialsConjecture` and `SixExponentialsTheorem` and prove that any exponential matrix containing `ln(pi)` has its existential transcendence conclusion vacuously satisfied by `transcendental_pi` without constraining `tet4_pi`.

### Track III (Rung 7): Open-Ended AST Witness Synthesis
- Upgrade `witness_search/` from numeric parameter mutation to an **island-based MAP-Elites archive of executable Python/SymPy proof-kernel programs** parameterized by free variable `x` (so decoys substitute cleanly), synthesizing novel auxiliary functions, differential/integral kernels, exponential matrices, and Diophantine bounds.

### Track IV (Rung 7): Deep 10,000–50,000-Digit Diophantine & PSLQ Laboratory
- Compute `tet2_pi`, `tet3_pi`, `ln(pi)`, and `tet3_pi * ln(pi)` to `10,000–50,000` decimal digits; extract `10,000+` partial quotients of `tet3_pi` (Khinchin/Lévy diagnostics, sharpest convergents `p_k/q_k`, finite-denominator exclusion radius `Q_max`).
- Run `2,000`-digit PSLQ/LLL searches certifying integer-relation norm lower bounds among `{1, pi, tet2, tet3}` and `{1, pi, ln(pi), tet2, tet3, exp(pi), Gamma(1/4)}`.

### Track V (Rung 8): Moonshot Beyond `exp(i*pi) = -1`
- Probe **Nesterenko's theorem** (`AlgebraicIndependent ℚ {pi, exp(pi), Gamma(1/4)}` via Eisenstein series `E_2, E_4, E_6` at `q = exp(-2*pi)`), Gauss's AGM / elliptic integral `K(1/sqrt(2))`, and Padé–Legendre integral kernels to either discover an orthogonal conditional reduction or formally characterize why `ln(pi)` decouples `tet4_pi` from `q = exp(-2*pi)` modular orbits.

## 4. Tiered Mathematical Success Criteria
- **Bronze (Floor):** Lean 4 `tet2_pi_not_int`, full Hermite–Lindemann, `LinearIndependent` downgrade, `(pi, tet5)` collapse, `dense_fourth_super_roots_near_pi` + dim-5 sharpness, hardened 18-decoy gate with `(2k+1)*pi`, 10k-digit CF/PSLQ lab, CI workflow.
- **Silver (Primary Target):** Bronze + Lean 4 `tet3_pi_not_int` & exact `6.66e17`-digit height bound, open-ended AST synthesis loop (`>= 3` batches) with Lean staging feedback, Exponential-Matrix Vacuum + 2/3-tuple Schanuel theorems.
- **Gold (High Ambition):** Silver + unconditional Lean 4 proof of Gelfond–Schneider + formal Nesterenko/modular orthogonal reduction or proved modular obstruction.
- **Breakthrough (Moonshot):** Zero-`sorry` Lean 4 proof of a new unconditional exclusion of a major class of `N = tet4_pi` or a strictly weaker hypothesis orthogonal to Schanuel.

---

# PART II — SWARM PIPELINE, OWNERSHIP & EXECUTION INSTRUCTIONS

## 5. Turn-1 Environment Bootstrap (Coordinator Runs Before Spawning)
Working directory: `/Users/ali/workspace/iampat/proofs/pitower` (git root: `/Users/ali/workspace/iampat/proofs`).
Because `.venv/` and `formal_lean/.lake/` are gitignored in `iampat/proofs`:
1. Create `.venv` with `uv venv --python 3.12 .venv` and install `mpmath sympy numpy pydantic pytest` (plus `gmpy2 || true`).
2. Fetch prebuilt Mathlib `v4.36.0` oleans via `cd formal_lean && lake exe cache get && lake build` (never compile Mathlib from scratch).
3. Run `make verify` to confirm the Round 1 baseline passes cleanly.
4. Load `swarm_pane/SKILL.md` and write `plan.json` once workers are added.

## 6. Swarm Roster, Strict Directory Ownership & Multi-Model Strategy
Workers may read any directory, write **only** inside their owned directory (plus their designated `contracts/` output folder), and never run `git commit`. Exchange data strictly via backward-compatible JSON/JSONL under `contracts/` (keep all 22 Round 1 JSONs valid; never emit raw `Infinity`/`NaN`).

| Swarm Role | Owned Directory / Files | Initial Model | Escalation / Peak Model | Responsibility |
|---|---|---|---|---|
| **Coordinator** | `contracts/`, `README.md`, `Makefile`, `.github/` | `gemini-4-carbon-high` | `gemini-4-carbon-high` | Backward-compatible schema updates, CI, frontier steering, model switching, git milestone commits |
| `@lean-numerical` | `formal_lean/PiTower/Verified/IntervalBounds.lean`, `Tet2Tet3NonInt.lean` *(+ `contracts/lean_results/r2_num_*.json`)* | `gemini-4-neon-high` | `gemini-4-neon-xhigh` *(for `tet3_pi` 25-digit enclosure)* | Verified dyadic/Taylor interval engine, `tet2_pi_not_int`, stretch `tet3_pi_not_int` & exact digit bounds |
| `@lean-transcendence` | `formal_lean/PiTower/Verified/HermiteLindemann.lean`, `GelfondSchneider.lean`, `MinimalHypotheses.lean`, `ObstructionTheory.lean`, `PiTower/Staging/` *(+ `contracts/lean_results/r2_tr_*.json`)* | `gemini-4-neon-xhigh` | `gemini-4-neon-xhigh` *(use `hydrogen-xhigh` helper if stalled)* | Hermite–Lindemann, Gelfond–Schneider, minimal conditional lattice, formal sharpness/impossibility meta-theorems |
| `@program-evolver` | `witness_search/` *(+ `contracts/candidates/`)* | `gemini-4-hydrogen-high` | `gemini-4-hydrogen-xhigh` *(Rung 7–8 AST & Track V)* | Open-ended AST/program MAP-Elites synthesizer across Tracks A/B/C and Track V |
| `@diophantine-lab` | `diophantine_lab/` *(+ `contracts/diophantine/`)* | `gemini-4-argon-high` | `gemini-4-neon-high` *(if custom LLL tuning needed)* | 10k–50k-digit CF scans, 2,000-dps PSLQ/LLL norm bounds, prime-power diagnostics |
| `@redteam-critic` | `redteam_filter/` *(+ `contracts/verdicts/`)* | `gemini-4-hydrogen-high` | `gemini-4-carbon-high` *(if any breakthrough claimed)* | `<5s` subprocess sandbox gate, 18-decoy suite (incl. `(2k+1)*pi` & `10^-100` super-roots), 2,000-dps `mpmath.iv` audit |
| `@obstruction-curator` | `curriculum_memory/` | `gemini-4-argon-high` | `gemini-4-carbon-medium` *(for final report)* | Append-only `obstruction_log.jsonl` (preserve Round 1's 9 rows!), `verified_lemmas.json`, constraint synthesis, `ROUND2_DISCOVERY_REPORT.md` |
| `@verifier` | *(Strictly read-only across repo)* | `gemini-4-argon-high` | `gemini-4-carbon-high` *(final adversarial audit)* | Runs all 5 acceptance gates, `#print axioms` audit, zero-`sorry`/`native_decide` check, report cross-check |

**Lean Build Concurrency Rule:** `@lean-numerical` and `@lean-transcendence` own strictly disjoint `.lean` files; serialize `lake build` calls via Coordinator/board coordination so they don't race on `.lake/`, and only update `PiTower.lean` imports at verified merge points.

## 7. Dynamic Model-Switching & Pivot Rules
Use `swarm(action="model", name="<worker>", model="<model>")` on `waiting` workers (never `kill` + `add` just to switch models):
1. **Lean Deadlock Breaker:** If `@lean-transcendence` fails 2 consecutive tactic attempts on a deep lemma, do not loop. Ask Coordinator (`carbon-high`) to split the lemma into 3–4 clean subgoals in `PiTower/Staging/` or bring in a `gemini-4-hydrogen-xhigh` helper for an alternate proof angle, then return to `neon-xhigh` to discharge.
2. **Quota Discipline:** Keep `@diophantine-lab`, `@obstruction-curator`, and routine `@verifier` runs on `argon-high`; keep `@program-evolver` / `@redteam-critic` on `hydrogen-high` during scaffolding, escalating `@program-evolver` to `hydrogen-xhigh` for Rung 7–8 synthesis batches.
3. **Breakthrough Skepticism Escalation:** On any claimed unconditional breakthrough for `tet4_pi`, switch both `@redteam-critic` and `@verifier` to `gemini-4-carbon-high` and require passing all 18 decoys, 2,000-dps intervals, and a zero-`sorry` Lean proof with `[propext, Classical.choice, Quot.sound]` axioms only.
4. **Pivot Early on Closed Analytic Walls:** If an analytic Track A/C/V family shows positive margin across 2+ parameter regimes, log the exact asymptotic obstruction to `obstruction_log.jsonl`, formalize it if structurally general, and pivot `@program-evolver` to an orthogonal track.

## 8. Execution Phases & Swarm Board Protocol
- **Phase A (Parallel Kickoff):** Coordinator updates `contracts/schemas.py` + `.github/workflows/verify.yml` and commits; simultaneously launch `@lean-numerical`, `@lean-transcendence` (quick wins `MinimalHypotheses.lean` & `ObstructionTheory.lean` first, then `HermiteLindemann.lean` & `GelfondSchneider.lean`), `@redteam-critic` (18-decoy + `sandbox_gate.py`), `@diophantine-lab`, and `@obstruction-curator` (Rungs 5–8 runner support).
- **Phase B (Rung 7–8 Closed-Loop AST Discovery):** Escalate `@program-evolver` to `hydrogen-xhigh`; run 3 bounded batches (`<= 25` gens each: Batch 1 exploratory + `(2k+1)*pi` boundary probe, Batch 2 obstruction + PSLQ-guided refinement, Batch 3 Track V Nesterenko/modular moonshot). Route passing `margin < 0` reductions to `@lean-transcendence` (`Staging/` → `Verified/`), logging any Lean failures as `LEAN_PROOF_BLOCKED`.
- **Phase C (Final Report & Merge):** Switch `@obstruction-curator` to `carbon-medium` to generate `curriculum_memory/ROUND2_DISCOVERY_REPORT.md` (complete Rung 1–8 Frontier Map); switch `@verifier` to `carbon-high` for final audit; Coordinator commits and pushes to `origin/main`.
- **Board Discipline:** Post only on state transitions (`CANDIDATE_READY`, `REDTEAM_PASSED`, `REDTEAM_REJECTED`, `DIOPHANTINE_READY`, `LEAN_PROVED`, `LEAN_BLOCKED`, `VERIFY_PASS`, `VERIFY_FAIL`) and park immediately with `swarm_wait`.

## 9. Mandatory `@verifier` Acceptance Gates
All 5 gates must pass before merging any Rung or closing Round 2:
1. `pytest witness_search/ redteam_filter/ curriculum_memory/ contracts/ diophantine_lab/ -v`
2. `python -m redteam_filter.self_test` (must catch BOTH an omitted-`exp(i*pi)` broken proof AND an ambiguous-`(2k+1)*pi` planted proof)
3. `cd formal_lean && lake build`
4. `! grep -rnE "\b(sorry|axiom|admit|unsafe|native_decide|implemented_by)\b" formal_lean/PiTower/Verified/`
5. Kernel `#print axioms` audit on every public theorem in `PiTower/Verified/` confirming ONLY `[propext, Classical.choice, Quot.sound]`.
