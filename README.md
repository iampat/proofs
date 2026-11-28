# Proofs

A collection of formal Lean 4 and neuro-symbolic mathematical proof projects.

## Governance & Dual-Model Playbook

- [`CLAUDE.md`](CLAUDE.md) (mirrored by [`AGENTS.md`](AGENTS.md) and [`GEMINI.md`](GEMINI.md)) — Repository-wide formal Lean 4 theorem-proving playbook, `O1–O5` oracle rules, Gemini 4 + Claude Fable 5.2 equal-peer collaboration protocols (Two Keys, Author-Is-Never-Judge, Blind Double Derivation, Lean Deadlock Breaker), and the mandatory Round $N \to N+1$ / `PARK` & PR/merge lifecycle.

## Projects

- [`pitower/`](pitower/README.md) — Neuro-symbolic discovery system investigating whether the fourth tetration of $\pi$ (${}^4\pi = \pi^{\pi^{\pi^\pi}}$) is an integer, featuring **147 machine-verified Lean 4 + Mathlib theorems** (`116` unconditional including full Hermite–Lindemann, Gelfond–Schneider, ${}^2\pi \notin \mathbb{Z}$, ${}^3\pi \notin \mathbb{Z}$, exact $666{,}262{,}452{,}970{,}848{,}504$-digit height bounds, and formal obstruction/sharpness meta-theorems; `31` conditional across minimal Schanuel & Nesterenko modular lattices; `0` `sorry`), 36,000-digit continued-fraction & 2,000-dps PSLQ certificates, and MAP-Elites AST synthesis under a 21-decoy adversarial sandbox. See [`pitower/curriculum_memory/ROUND2_DISCOVERY_REPORT.md`](pitower/curriculum_memory/ROUND2_DISCOVERY_REPORT.md) and the Round 3 dual-model specification in [`pitower/purposes_round3.md`](pitower/purposes_round3.md).
