# PiTower: Neuro-Symbolic Discovery System for ${}^4\pi = \pi^{\pi^{\pi^\pi}}$

## Summary

**Question:** Is ${}^4\pi = \pi^{\pi^{\pi^\pi}}$ (evaluated top-down) an integer?

- **Status:** Still **open** unconditionally—direct computation is out of reach (${}^4\pi$ has **exactly 666,262,452,970,848,504 decimal digits**, now kernel-certified in Lean 4), and our Rung 1–8 campaign both formalized the sharpest conditional reductions and machine-checked the exact structural meta-theorems explaining why classical analytic, exponential-matrix, finite-precision, and modular approaches stall.
- **What we proved in Lean 4 (**147** public theorems across **13** verified modules: **116 unconditional**, **31 Prop-conditional**, **0 `sorry`/`axiom`/`native_decide`**):**
  - **Unconditionally:**
    - Full **Hermite–Lindemann** (`transcendental_exp_of_isAlgebraic_ne_zero`, $\pi$, $e$, $\ln \alpha$) and full **Gelfond–Schneider** (`gelfond_schneider_complex`, `gelfond_schneider_real`, $2^{\sqrt{2}}$, $e^\pi$, modular nome $q = e^{-2\pi}$, and transcendental decoy $\exists T > 1,\ \operatorname{Transcendental}\,\mathbb{Q}\,T \wedge T^T = 2$).
    - Machine-checked interval enclosures **`tet2_pi_not_int`** ($36 < {}^2\pi < 37$), **`tet3_pi_not_int`** ($1340164183006357435 < {}^3\pi < 1340164183006357436$), and **`tet4_pi_decimal_digit_bounds`** ($10^{666262452970848503} < N < 10^{666262452970848504}$).
    - Consecutive exclusion ($\forall n,\ \neg({}^n\pi \in \mathbb{Z} \wedge {}^{n+1}\pi \in \mathbb{Z})$), plus consequences of ${}^4\pi = N \in \mathbb{Z}$: $\operatorname{Irrational}({}^3\pi)$, $\operatorname{Transcendental}\,\mathbb{Q}({}^3\pi \ln \pi)$, $\sin(\pi \cdot {}^4\pi) = 0$, and unconditional $\mathbb{Q}$-linear independence of $(i\pi, \ln \pi, {}^3\pi \ln \pi)$.
    - **Formal Impossibility & Sharpness Meta-Theorems:** Existence of an ultra-close fourth super-root decoy $t > \pi$ with $t - \pi < 3^{-3^{27}}$, ${}^4 t \in \mathbb{Z}$, and $e^{it} \neq -1$; odd-multiple $(2k+1)\pi$ period ambiguity + unique $(3 < x < 4)$ branch pinning; Schanuel dimension-5 rank-gap sharpness ($\operatorname{trdeg} \le 4 < 5$); Four/Six Exponentials vacuum on $\ln \pi$; and Nesterenko modular decoupling ($\operatorname{trdeg}\,\mathbb{Q}(\pi, e^\pi, \Gamma(1/4), {}^4\pi) \le 3$ under ${}^4\pi \in \mathbb{Z}$).
  - **Conditionally:** Universal `SchanuelConjecture`, 4-tuple `TowerSchanuelUpTo4`, degree-1 **`LinearIndependent ℚ ![1, π, ²π, ³π] + SchanuelAtPiTower 4`**, 2-element **`¬ (⁵π ∈ ℚ[π])`** / `AlgebraicIndependent ℚ ![π, ⁵π]`, and orthogonal **`NesterenkoModularTowerLift`** each imply ${}^4\pi \notin \mathbb{Z}$.
- **Deep Diophantine Lab & Hardened AST Search:** 36,000-digit Lehmer-certified continued fractions (**34,750** quotients of ${}^3\pi$, $Q_{\max} > 10^{18008}$), 2,000-dps PSLQ norm bounds ($\|m\|_2 \ge 10^{123.26}$ on $\{1, \pi, {}^2\pi, {}^3\pi\}$), and MAP-Elites AST proof-kernel synthesis audited against **21 fake-$\pi$ decoys** (including $(2k+1)\pi$ and $|t - \pi| < 10^{-120}$) in an isolated `<5s` subprocess sandbox.

---

See [curriculum_memory/ROUND2_DISCOVERY_REPORT.md](curriculum_memory/ROUND2_DISCOVERY_REPORT.md) for the complete Rung 1–8 Frontier Map, [`../CLAUDE.md`](../CLAUDE.md) for the repository-wide dual-model theorem-proving playbook, and [purposes_round3.md](purposes_round3.md) for the Round 3 mathematical frontier and Gemini 4 + Claude Fable 5.2 execution plan (prior specs: [purposes.md](purposes.md), [purposes_round2.md](purposes_round2.md); Round 1 report: [curriculum_memory/DISCOVERY_REPORT.md](curriculum_memory/DISCOVERY_REPORT.md)).

## Architecture & Directory Layout

| Directory | Responsibility |
|---|---|
| `formal_lean/PiTower/Verified/` | 13 strictly `sorry`/`axiom`/`native_decide`-free Lean 4 + Mathlib (`v4.36.0`) modules (147 public theorems) |
| `witness_search/` | Siegel/PSLQ/Padé evaluators, parameterized Tracks A/B/C, and Round 2 MAP-Elites AST proof-kernel synthesizer (`program_pool.py`, `ast_synthesizer.py`) |
| `redteam_filter/` | 21-decoy gate (incl. $(2k+1)\pi$ branch check), `<5s` AST-whitelisted subprocess sandbox (`sandbox_gate.py`), and 500–2,000-dps `mpmath.iv` interval fuzzer |
| `diophantine_lab/` | 36,000-digit Lehmer-certified CF scanner (`cf_scanner.py`), 2,000-dps PSLQ/FBA norm bounds (`pslq_bounds.py`), and Eisenstein/prime-power probes (`modular_probes.py`) |
| `curriculum_memory/` | Append-only `obstruction_log.jsonl` (14 obstructions), `verified_lemmas.json` (147 theorems), 8-rung curriculum runner, and `ROUND2_DISCOVERY_REPORT.md` |
| `contracts/` | Pydantic v2 schemas and validated JSON records (`40` candidates, `40` verdicts, `15` Lean certificates, `4` Diophantine reports) |

## Verification Suite

```bash
make verify
```

Or run all five mandatory acceptance gates directly inside `.venv`:

```bash
source .venv/bin/activate
pytest witness_search/ redteam_filter/ curriculum_memory/ contracts/ diophantine_lab/ -v
python -m redteam_filter.self_test
(cd formal_lean && lake build)
! grep -rnE "\b(sorry|axiom|admit|unsafe|native_decide|implemented_by)\b" formal_lean/PiTower/Verified/
```
