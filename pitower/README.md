# PiTower: Neuro-Symbolic Discovery System for ${}^4\pi = \pi^{\pi^{\pi^\pi}}$

## Summary

**Question:** Is ${}^4\pi = \pi^{\pi^{\pi^\pi}}$ (evaluated top-down) an integer?

- **Status:** Still **open** unconditionally—direct computation is out of reach (${}^4\pi$ has **666,262,452,970,848,504 digits**), and our evolutionary search mapped the exact analytic, exponential-matrix, and continued-fraction barriers blocking existing techniques.
- **What we proved (58 Lean 4 theorems, 0 `sorry`):**
  - **Unconditionally:** ${}^n\pi$ and ${}^{n+1}\pi$ can never both be integers (using our Lean proof of $\pi$'s transcendence); if ${}^4\pi = N \in \mathbb{Z}$, then ${}^3\pi$ is irrational, ${}^3\pi \ln \pi$ is transcendental, and $N > 3^{3^{27}}$.
  - **Conditionally:** Schanuel's Conjecture—and a strictly weaker 4-tuple restriction (`TowerSchanuelUpTo4`)—implies ${}^4\pi$ is transcendental and not an integer.
- **Guardrail & Numerics:** 500-digit interval arithmetic certifies $36 < {}^2\pi < 37$ and $1340164183006357435 < {}^3\pi < 1340164183006357436$, while a fake-$\pi$ decoy filter rejects any argument that omits $e^{i\pi} = -1$.

---

A neuro-symbolic mathematical discovery repository investigating whether the fourth tetration of $\pi$ (${}^4\pi = \pi^{\pi^{\pi^\pi}}$, evaluated top-down / right-associatively) belongs to $\mathbb{Z}$, combining evolutionary witness search, adversarial fake-$\pi$ decoy & 500-digit interval filtering, formal Lean 4 + Mathlib verification, and an append-only 4-rung curriculum memory.

See [curriculum_memory/DISCOVERY_REPORT.md](curriculum_memory/DISCOVERY_REPORT.md) for the Round 1 report, and [ROUND2_PROPOSAL.md](ROUND2_PROPOSAL.md) + [ROUND2_HANDOFF.md](ROUND2_HANDOFF.md) for the Round 2 frontier plan and multi-model swarm execution playbook.

## Key Results Summary

- **Rung 1 (500-Digit Interval & Squeeze Calibration)**:
  - Certified $36 < \pi^\pi < 37$ and $1340164183006357435 < \pi^{\pi^\pi} < 1340164183006357436$ at 500 decimal digits via `mpmath.iv` (`redteam_filter/prove_tet3_nonint.py`).
  - Rediscovered 6 Euler-anchored Track A & Track C auxiliary squeezes (`best_margin = -22.2885`), all breaking on all 12 fake-$\pi$ decoys ($T^T=2$, $s_M$, $t_N$, near-$\pi$ $t_{2^K}$).
- **Rung 2 (Unconditional Consecutive-Tetration Exclusion in Lean 4)**:
  - Proved `PiTower.transcendental_pi : Transcendental ℚ Real.pi` unconditionally from Mathlib's Lindemann–Weierstrass theorem and $e^{i\pi} = -1$ (`formal_lean/PiTower/Verified/PiTranscendental.lean`).
  - Proved unconditionally that for all $n \in \mathbb{N}$, ${}^n\pi$ and ${}^{n+1}\pi$ cannot both be integers (`consecutive_tetration_pi_not_both_int`), nor can ${}^n\pi \in \mathbb{Q}$ while ${}^{n+1}\pi$ is algebraic (`formal_lean/PiTower/Verified/ConsecutiveExclusion.lean`).
- **Rung 3 (Conditional Schanuel Proof in Lean 4)**:
  - Defined `SchanuelConjecture : Prop` as an explicit hypothesis parameter (not a global axiom) and proved `SchanuelConjecture → Transcendental ℚ (tetration Real.pi 4)` and `SchanuelConjecture → ¬ ∃ N : ℤ, tetration Real.pi 4 = N` (`formal_lean/PiTower/Verified/SchanuelImpliesTet4.lean`).
- **Rung 4 (Open Discovery, Obstruction Mapping & Weaker Formal Reductions)**:
  - Executed two bounded evolutionary batches (18-gen exploratory boundary mapping + 25-gen constraint-guided discovery), logging 9 mathematical obstructions in `curriculum_memory/obstruction_log.jsonl` and driving mean population margin from $+5.45 \times 10^{19}$ down to $-0.8226$ with zero infinite-penalty failures in Batch 2.
  - Machine-verified **58** total Lean 4 theorems (**47 unconditional**, **11 conditional** on explicit `Prop` hypotheses) across 6 modules in `formal_lean/PiTower/Verified/` with zero `sorry`/`axiom`/`admit`/`unsafe`, including:
    - Unconditional log-transcendence `transcendental_log_int` ($N \ge 2 \implies \operatorname{Transcendental}\,\mathbb{Q}(\ln N)$) and `${}^4\pi = N \implies \operatorname{Irrational}({}^3\pi) \wedge \operatorname{Transcendental}\,\mathbb{Q}({}^3\pi \ln \pi) \wedge 3^{3^{27}} < N$.
    - Strictly weaker pointwise `TowerSchanuelUpTo4` and single-step `AlgebraicIndependent ℚ ![π, ²π, ³π] + SchanuelAtPiTower 4` reductions.
    - Unconditional fake-$\pi$ decoy separation (`exists_irrational_tet2_eq_two : ∃ T > 1, Irrational T ∧ T^T = 2` + conditional Gelfond–Schneider lift) and Diophantine / linear-form-in-logarithms exclusion bridges.

## Directory Ownership

| Swarm Role | Owned Directory | Responsibility |
|---|---|---|
| Coordinator | `contracts/`, `README.md`, `Makefile` | JSON schemas, curriculum board management, verified milestone merges |
| `@witness-evolver` | `witness_search/` | Evolutionary search engine & scalar margin evaluator |
| `@redteam-critic` | `redteam_filter/` | Fake-$\pi$ decoy gate & 500-digit `mpmath.iv` interval fuzzer |
| `@lean-formalizer` | `formal_lean/` | Lean 4 + Mathlib formalization (`Staging/` and `Verified/`) |
| `@obstruction-curator` | `curriculum_memory/` | Append-only `obstruction_log.jsonl`, verified lemma index, 4-rung runner, `DISCOVERY_REPORT.md` |
| `@verifier` | Read-only across repo | Runs `pytest`, `redteam_filter.self_test`, `lake build`, and zero-sorry audits |

## Verification Suite

```bash
make verify
```

Or run the four mandatory acceptance gates directly inside `.venv`:

```bash
source .venv/bin/activate
pytest witness_search/ redteam_filter/ curriculum_memory/ -v
python -m redteam_filter.self_test
(cd formal_lean && lake build)
! grep -rnE "\b(sorry|axiom|admit)\b" formal_lean/PiTower/Verified/
```
