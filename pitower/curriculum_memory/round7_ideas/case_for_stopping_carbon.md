# Case for Stopping — Independent Review (Gemini 4 Carbon)

## Scope and Verification Note

Written in a fresh context by Gemini 4 Carbon under `CLAUDE.md` Section 6.7 and `pitower/purposes_round7.md` Section 10, having neither coordinated Round 7 nor authored or judged any crux lens. Per `CLAUDE.md` Section 6.8, I read only the specified ledger and governance files (`CLAUDE.md`, `STRATEGY.md`, `pitower/ADMISSION.md`, `pitower/purposes_round7.md`, `pitower/curriculum_memory/ROUND7_CRUX_BRIEF.md`, `pitower/curriculum_memory/round7_ideas/INDEX.md`, `pitower/curriculum_memory/obstruction_log.jsonl`, `pitower/curriculum_memory/ROUND6_PARK_MEMO.md`), ran no builds, test suites, or gate checks, and claim no commit or gate as verified.

## Distance Before and After Round 7

- **Distance before Round 7:** Schanuel's conjecture at $(i\pi, \log\pi, \pi\log\pi, \pi^\pi\log\pi, {}^3\pi\log\pi)$ plus $\mathbb{Q}$-linear independence of $1, \pi, {}^2\pi, {}^3\pi$, implying ${}^4\pi \notin \mathbb{Z}$ via the Round 2 reduction (`MinimalHypotheses.lean`).
- **Distance after Round 7:** Unchanged. Round 7 left `Verified/` untouched, cut no freezes, and produced no conditional hypothesis weaker than Round 2.

## What the Ledger Shows Across Rounds 1 to 7

Rounds 1 and 2 established the Round 2 reduction and the binary scale of ${}^4\pi$, leaving ${}^4\pi \notin \mathbb{Z}$ open. Rounds 3 to 6 did not move the distance; later reductions assumed Schanuel on all four-tuples or five-tuples, which are stronger hypotheses. Instead, Rounds 3 to 6 recorded formal barriers (`Locks 1, 1B, 1C, 2, 3, 4A, 4B, 4C`) and stop-list audits showing that defect-one exponential-field algebra, Strong Four/Five/Six Exponentials, Diaz–Roy's Structural Rank Conjecture, ordered exponential fields without derivative-scale trigonometric control, rational-base Galois branches, linear differential or Mahler equations, commutative algebraic groups with algebraic tangent data, and standard interpolation determinants fail to exclude ${}^4\pi \in \mathbb{Z}$. Compute in Rounds 4 to 6 also drifted into surrounding formalizations holding inside the countermodels with no bearing on ${}^4\pi \notin \mathbb{Z}$, ending in the Round 6 `PARK` decision (`ROUND6_PARK_MEMO.md`).

Round 7 reopened the target under a 24-hour `Discovery` admission override (`pitower/ADMISSION.md`), noting failure on certificate shape, absence of barriers, and certificate search fit. Writing no library code, Round 7 ran a crux tournament (${}^3\pi\log\pi \ne \log N$ for $N \in \mathbb{Z}$) across twelve lenses (`L1`–`L12`): bit-window complexity (`L1`), integer companions (`L2`), integer-valued functions (`L3`), iteration theory (`L4`), rooted-tree jets and $s = 0 \to \log\pi$ polynomials (`L5`, `L11`), expansions (`L6`), zero recognition (`L7`), complex-field properties (`L8`), neighbour morphing (`L9`), hypothesis mining (`L10`), and external analogies (`L12`).

Per `round7_ideas/INDEX.md` and `obstruction_log.jsonl`, zero idea cards survived:
- **Generation A (blind):** Fresh-context sessions across all twelve lenses by Gemini 4 Neon and Claude Fable 5.2 (with independent Fable primary runs after rate-limit recovery alongside Neon fallbacks) emitted zero surviving cards; every lens ended in a written kill.
- **Generation B (rotated cross-family):** Swapping lenses between Claude Fable 5.2 and Gemini 4 Neon to audit kills and attempt repairs resurrected zero cards. Every lens closed with written kills from both model families, logged in `obstruction_log.jsonl` (`obs_r7_l1_*` through `obs_r7_l12_*`).

## Why No Realistic Lever Remains and Why Round 8 Should Not Run

1. **Computational wall:** Real fourth super-roots $t_N$ (${}^4 t_N = N$) accumulate near $\pi$ at spacing around $2^{-(p^* + 67.08)}$, with $p^* = \lceil {}^3\pi\log_2\pi \rceil \approx 2.213 \times 10^{18}$ bits. Wider enclosures straddle an integer super-root. Lenses `L1` and `L6` show that sub-window bit extraction, polylogarithmic-space streaming (incurring infeasible runtime), modular reductions on $\mathbb{Z}[\pi]$, and classical expansions give no sub-$p^*$ shortcut, while direct evaluation requires multi-exabyte memory beyond existing hardware.
2. **Structural wall:** Non-computational proofs for base $\pi$ stall already at height two ($\pi^\pi \notin \mathbb{Z}$ and $\pi^\pi \notin \mathbb{Q}$ remain open). Continuum Bays–Kirby exponential-field models (`L8`) satisfy Schanuel defect one and tuple-four Schanuel with ${}^4\pi_K = N$, while holomorphic rescaling $z \mapsto \exp((\pi/t_N)z)$ preserves complex-analytic structure and Euler's period up to $\exp'(0) = 1$. Every route tested to couple $\exp'(0) = 1$ with archimedean bounds—tree jets and $s = 0 \to \log\pi$ polynomials (`L5`, `L11`), Pólya/Gelfond lattice bounds (`L3`), Kneser/Abel invariants (`L4`), modular or topological companions (`L2`), zero-recognition procedures (`L7`), neighbour morphing (`L9`), consequence mining (`L10`), and external analogies (`L12`)—fails against infinite growth order and Dieudonné–Dwork factorial denominators, varies smoothly across $t_N$, or presupposes unproved Schanuel instances.

Under `CLAUDE.md` Section 6.6 ("Stop is the default"), `ADVANCE` requires moving the distance, and `pitower/ADMISSION.md` capped the override at one 24-hour round absent distance movement or a new written extension. With zero distance movement and zero surviving cards, an eighth round on ${}^4\pi \notin \mathbb{Z}$ would violate Section 6.6 and risk subgoal displacement (`CLAUDE.md` Section 1.4), diverting compute into provable side lemmas or sparse-set exclusions with no bearing on the target.

## External Changes Required Before Reopening

Reopening ${}^4\pi \notin \mathbb{Z}$ in `Discovery` mode requires an external advance providing one of:
- A peer-reviewed or checkable method proving unconditional zero-defect ($\delta = 0$) algebraic independence for three or more coupled exponentials involving $\pi$ and $\log\pi$ (such as $(i\pi, \log\pi, \pi\log\pi)$ for $\pi^\pi \notin \mathbb{Q}$ or the Round 2 five-tuple), or an analytic identity coupling $\exp'(0) = 1$ to iterated exponentials without factorial-denominator or infinite-order Schwarz loss.
- An unconditional algorithm deciding whether $\exp(\theta)$ lies near an integer at bit depth $p^* \approx 2.213 \times 10^{18}$ in $o(p^*)$ time and feasible memory, bypassing the `L1` window bound.
- Hardware and multi-exabyte arithmetic software capable of direct certified evaluation above $2.213 \times 10^{18}$ bits.

## Recommended Decision

**Decision: `PARK`.** Close Round 7 under `CLAUDE.md` Section 4.1 Outcome 3 and Section 6.6, keeping `pitower/` parked pending owner confirmation unless an external trigger above is met.
