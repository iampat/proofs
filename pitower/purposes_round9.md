# PART I — MATHEMATICAL PROBLEM, SEARCH SPACES & GUARDRAILS

## 1. Target and Stance

**Target (unchanged).** There is no integer $N$ with ${}^4\pi = \pi^{\pi^{\pi^\pi}} = N$.

**Owner decision (2026-12-04).** `PiTower` is not parked. Work on the same target continues. Round 9 is a `Discovery` round under a written extension.

**What Round 9 is.** Round 8 spent almost all of its compute after its twelfth wave on classical library theorems with no bearing on the target, and the crux block planned at its thirteenth wave never ran. Round 9 does the opposite. All of its compute goes to the crux, in two lines (§6). It writes no Lean for an idea that has not survived the tests of §4, and it adds no library theorem.

**Expectation, stated once.** No known method reaches this target, and the round may end without a surviving idea. It is designed so that a real idea within reach of these models is not missed, and so that every dead idea is recorded once, with its reason, and never tried again.

## 2. Distance and What Moves It

**Distance.** The weakest named open statement with a checked implication to the target is the Round 2 reduction: Schanuel's conjecture at the single tuple $(i\pi, \log\pi, \pi\log\pi, \pi^\pi\log\pi, {}^3\pi\log\pi)$, together with the linear independence of $1, \pi, {}^2\pi, {}^3\pi$ over $\mathbb{Q}$.

**Round 8's conditional chain.** Below the Round 2 reduction there is a checked chain ending in a meet of two conditions:

- **(P) the pure step:** adjoining ${}^3\pi\log\pi$ to the $\mathbb{Q}$-span of the first four entries of the tuple raises the transcendence degree of the span and its exponentials by at least the rise in dimension;
- **(C) the conditional degree bound:** a transcendence-degree condition on the lower part of the tower.

The owner ruled on 2026-12-02 that this chain is no movement: the meet is the crux restated.

**Round 8's two countermodels.** Two countable exponential fields with Schanuel defect 1 each contain a $\pi$ whose fourth tower is an integer:

- **M1:** (C) holds and (P) fails.
- **M2:** (P) holds because the height-4 span equals the height-3 span; (C) fails.

**What moves the distance.** One of the following, and nothing else:

1. A checked implication from a statement $R'$ to the target, where the Round 2 reduction implies $R'$ (also checked) and $R'$ is not known to imply the Round 2 reduction. Under the decoy rule, $R'$ must be false in M1 and in M2, and so must each condition it is a conjunction of. A conjunction one of whose conditions holds in M1 or M2 is a decoy.
2. The target itself.

A surviving idea (§4) does not move the distance. It is a mechanism, and it goes to an outside reader before anything is claimed.

## 3. Crux

**The crux is one statement:** an argument, valid in the complex numbers, that excludes the single relation

$${}^3\pi \cdot \log\pi = \log N \qquad (N \in \mathbb{Z}),$$

and that fails at each of the following decoys:

- every barrier model of Rounds 3 to 6, and M1 and M2;
- every real fourth super-root $t_N$, where ${}^4 t_N = N$;
- the rescaled exponential $E_{(\alpha)}(z) = e^{\alpha z}$ at $\alpha = \pi / t_N$.

In the language of §2 the crux is the pure step (P) at $\pi$, proved by an argument that uses analysis.

## 4. Tests Every Idea Must Pass

Tests A1 to A6 are carried over unchanged from Round 7. A7 and A8 are new in Round 9.

| # | Test | Reason |
|---|---|---|
| A1 | It uses the analysis of the complex numbers: an estimate, a limit or a size. | Countable exponential fields with defect 1 satisfy every algebraic statement of that kind and contain a $\pi$ whose fourth tower is an integer. |
| A2 | It uses an exact property of $\pi$ that the super-roots $t_N$ lack, at full precision: $e^{i\pi} = -1$ or an equivalent exact characterisation. | The ordered real-closed models and the super-roots satisfy everything else. |
| A3 | It does not need the tower functions to be of finite order, to satisfy linear differential equations, or to satisfy Mahler-type functional equations. | They are of infinite order, not holonomic, and satisfy no such equation. |
| A4 | It is not an argument inside a commutative algebraic group $\mathbb{G}_a^{d_0} \times \mathbb{G}_m^{d_1}$ with algebraic tangent data. | Proved insufficient in every dimension. |
| A5 | **Negative controls.** At bases 2 and 3, where the fourth towers are integers, it does not conclude non-integrality. At a super-root $t_N$ it fails. | An argument that proves a false statement is wrong. |
| A6 | **Positive controls.** Moved to ${}^3\pi$, or to ${}^4 e$, it agrees with the known digits. | An argument that contradicts known digits is wrong. |
| A7 | **Branch test.** It names which of (P) and (C) it attacks. Its first lemma is false in the model of §2 where that condition fails, M1 for (P) and M2 for (C). | Each condition alone holds in one of the two models, so an idea that holds in both models attacks neither. |
| A8 | **Graveyard test.** It names the nearest entry of the stop-list (§5) and the ingredient that entry lacks. | Round 8 re-derived dead constructions more than once. |

**What a survivor is.** A one-page idea that passes A1 to A8, and whose first lemma is proved by the kernel or by a certified computation. The first lemma is the separating step: a statement false at a named decoy.

## 5. Stop-List

Nothing on this list is worked on in Round 9. An idea close to an entry says which entry, and what is different (A8).

1. **Rounds 3 to 6.** Every entry of the Round 7 stop-list, items 1 to 14: exponential-field algebra up to defect 1; the named rank conjectures; ordered real-closed exponential fields; homomorphisms into $\mathbb{G}_a^{d_0} \times \mathbb{G}_m^{d_1}$; Galois-conjugate branches of a rational base; linear differential and Mahler-type equations; auxiliary polynomials at $\pi$ or at $(\pi, \dots, \pi)$ in the tower functions; two-variable interpolation determinants, $\bar\partial$ estimates and Arakelov slopes; coupled Laurent determinants; point counting on definable curves; Padé, hypergeometric and matrix-field constructions; linear forms in logarithms, $abc$ and $p$-adic logarithms; direct computation below about $2.2 \times 10^{18}$ bits.
2. **Round 7, lenses L1 to L12.** Proof length and bit windows; integer companions (CM, modular, Pisot, Rademacher); integer-valued functions of Pólya and Gelfond type; Kneser, Abel, Schröder, Écalle and Ruelle invariants; tree congruences at the arithmetic point; digit and series expansions; Richardson and Macintyre–Wilkie zero tests; properties of the complex exponential field that survive $E_{(\alpha)}$; one-step neighbour bridges; consequence mining; constructions at the arithmetic point evaluated at $\log\pi$; analogies without a first lemma.
3. **Round 8, direct attacks.**
   - Mellin, Borel–Laplace and contour pinnings of $E_{(\alpha)}$: they pin the scale but not the base, and fail at the nearest super-root.
   - Schwarzian, Riccati, Hankel and Wronskian jet determinants.
   - Multi-point interpolation, Padé–Pfaffian resultants and Carleman integrals.
   - Zeta, Gamma and theta functional equations.
   - Nevanlinna theory and Koenigs germs.
   - Weighted auxiliary bases, Buium $p$-derivations and Khovanskii bounds.
   - Siegel $E$-function growth and Lambert $W$ sheets.
   - Irrationality and transcendence measures of $\pi$, and Kontsevich–Zagier periods.
   - Devaney dynamics and resurgence.
   - The classical and 2024 to 2026 theorem audit.
   - The LMN degree bound, super-root monodromy, and the Subspace and $S$-unit theorems.
   - Hyper-order, Jensen and zero-density separators.
4. **Round 8, structure and engines.**
   - Holonomic and algebraic-differential structure of the tower functions.
   - Transcendence-degree engines over exponential families containing ${}^4\pi = N$.
   - Each condition of the Round 8 meet alone.
5. **The Round 8 council's dead crux attempts.**
   - Six and five exponentials with the hypothesis fed back.
   - Lang's method over $\overline{\mathbb{Q}}(\theta)$.
   - A Nesterenko-type theorem for the tower differential system: uniform in the base, so false at base 2.
   - Baker bounds against algebraic approximants.
   - Point counting on $[1, 2]$.
6. **Library work.** Further theorems on $E$-functions, Mahler functions, Siegel–Shidlovskii, Diophantine approximation of algebraic numbers, or transcendence of named constants other than towers of $\pi$. No tower of $\pi$ of height 2 or more is known to be a value to which these apply.
7. **Volume.** A new constant in an existing measure; mean-value wrappers; fewer exponentials in an engine; more digits in a Farey or degree floor; a parameter added to a proved theorem.

## 6. Two Lines of Attack

**Line 1: crux cards.** This is the thinking block that Round 8 planned and never ran.

- **First, lenses.** Several thinkers, blind to each other, each name kinds of proof absent from §5. A lens counts only if it names the object that would have to exist and a first test.
- **Then cards.** For each surviving lens, one page: the mechanism, why it escapes each barrier, and a first lemma that can be tested in an hour and is false at a named decoy (A7).
- **Then breaking.** A different thinker attacks each page with the decoy test, the controls and the sixty-second falsification rule.
- Cards that die are recorded with their reason. A new generation of lenses starts from the enlarged graveyard.

**Line 2: weakening the pure step.**

- **Goal.** A statement $R'$, implied by the Round 2 reduction, that drops or strictly weakens the pure step (P), still implies the target, and is false in M1 and in M2, each implication checked. This was a re-entry condition named by the Round 8 case for stopping.
- **The cheap test runs first.** Before any formal work, a candidate $R'$ is checked against M1 and M2. If any of its conditions holds in either model, it is dropped.

## 7. Deliverables

| ID | Deliverable | Bearing |
|---|---|---|
| R9.1 | Updated crux brief and graveyard: every dead idea of Rounds 3 to 8 with the reason it died | `tool` (used by R9.2 and R9.3) |
| R9.2 | Lens lists, idea cards and break verdicts, generation by generation | `crux` |
| R9.3 | Candidates $R'$ for Line 2, each with its verdict in M1 and M2 | `crux`; `reduction` only with all implications of §2 item 1 checked |
| R9.4 | Survivor dossiers, at most three, each with its first lemma proved or refuted | `crux` |
| R9.5 | The target | `open`; `new mathematics` only after outside review and owner approval |

Rows tagged `none` or `tool` without a named consumer receive at most 10% of the round's compute.

## 8. Sources

Checked on 2026-12-04 against the project's reports for Rounds 2 to 8. Standard references are cited from the literature and are confirmed before any card relies on them.

- S. Lang, *Introduction to Transcendental Numbers*, 1966.
- M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, 2000.
- Yu. V. Nesterenko, "Modular functions and transcendence questions", 1996.
- P. Philippon, "Critères pour l'indépendance algébrique", 1986.
- B. Zilber, "Pseudo-exponentiation on algebraically closed fields of characteristic zero", 2005.
- J. Kirby, "Exponential algebraicity in exponential fields", *Bull. London Math. Soc.* 42 (2010), arXiv:0810.4285.
- M. Bays and J. Kirby, "Pseudo-exponential maps, variants, and quasiminimality", *Algebra & Number Theory* 12 (2018), arXiv:1512.04262.
- D. Marques and J. Sondow, "The Schanuel Subset Conjecture implies Gelfond's Power Tower Conjecture", 2012, arXiv:1212.6931.

# PART II — MULTI-MODEL SEARCH PIPELINE & EXECUTION INSTRUCTIONS

## 9. Mode, Limit and Models

- **Mode:** `Discovery`, under the owner's written extension of 2026-12-04 (`pitower/ADMISSION.md`).
- **Limit (proposed; the owner sets it):** from the owner's go to `2026-12-08T04:33:50Z`, the end of the window the owner granted in writing on 2026-12-01. No new generation starts in the last 4 hours, which are kept for the report, the case for stopping, the gates and the sign-off.
- **Checkpoints:**
  - an owner brief of at most 15 lines every 24 hours;
  - a stop/go review (`CLAUDE.md` §6.7) after any new `barrier` row, before more compute is spent. Round 8 skipped this.
- **Quota at drafting (2026-12-04T11:30Z):**
  - `claudeAgent` lists Claude Fable 5.2 and Claude Opus 5.5; remaining quota unknown.
  - `antigravity` lists Gemini 4 Neon, but Neon returned capacity errors on 2026-12-03.
  - Gemini 4 Carbon hit its quota limit on 2026-12-04, with a reset in about 99 hours.

**Owner direction at the go (2026-12-07):** Fable sets the strategy for each move; a group of Opus workers carries it out; Fable reads the results and sets the next move.

| Step | First choice | Fallbacks |
|---|---|---|
| Move strategy (blind, three seats) | Claude Fable 5.2 `xhigh`; Gemini 4 Neon `xhigh`; Claude Opus 5.5 `max` | A second blind Fable session; then Opus |
| Choosing the move and writing work orders | Claude Fable 5.2 `xhigh`, reading the three strategy memos | Opus `max`, marked |
| Work orders (lemmas, computations, literature, written kills) | Claude Opus 5.5 workers, one order each | Sonnet 5.5 for routine orders only |
| Card writing | Claude Fable 5.2 `xhigh` | Neon `xhigh`, then Opus `max` |
| Breaking a card | A model of the other family from the author's | Another Claude model if no Gemini model is up, marked "same family" |
| Line 2 model checks and Lean | Claude Opus 5.5 `high` | Fable for a hard lemma |
| Graveyard, logs, report | Claude Opus 5.5 | Gemini 4 Argon for formatting only |
| Case for stopping (end of round) | Fresh Opus 5.5; fresh Carbon or Neon if available | — |

When a provider returns a quota error, the next model in the row takes the step and the result is marked.

## 10. Schedule

| Phase | Length | Work |
|---|---|---|
| 0 | 2 h | R9.1: crux brief updated with Round 8 (M1, M2, the meet, the graveyard of §5). Draft PR. |
| 1 (a move) | about 2 h | Three blind strategy memos: diagnosis, the sub-problem to attack, its first lemma, work orders. Fable chooses the move and writes the final orders. |
| 2 (a move) | about 4 to 6 h | Opus workers carry out the orders in parallel, including a breaker and a literature order; kills recorded in the obstruction log within the hour. Fable reads the results and sets the next move. |
| 3 | as needed | First lemma of any card that survives breaking: kernel or certified computation. A survivor's dossier goes to the owner, and to the outside reader the owner names. |
| Line 2 | at most 25% of compute, in parallel | Candidates $R'$ checked against M1 and M2 first; formal work only for a candidate that fails in both. |
| End | last 4 h | Report with the distance first, ideas tried, case for stopping; gates, CI, sign-off. |

Generations repeat until the limit. Each generation is briefed with the whole graveyard, including the previous generation's kills.

## 11. The Card and the Breaker

- **The card.** Round 7's card format (`purposes_round7.md` §12), plus A7 and A8. At most one page.
- **The breaker.** Round 7's breaking protocol (`purposes_round7.md` §13). The breaker also checks the first lemma in M1 and M2, using the formal definitions of both models in `Round8Tet4WeakeningChain`.
- **The record.** Each verdict is one line in `curriculum_memory/round9/INDEX.md` that opens with the distance ("unchanged" when it is). Each kill is one entry in `curriculum_memory/obstruction_log.jsonl`.

## 12. Round End, Gates and Files

- **Gates.** All six gates of `CLAUDE.md` §5. Draft CI green at `audited_commit_sha`, a commit-bound `pitower/contracts/signoff_claude.json`, local Gate 6 `--mode final`, and a final-mode CI run green before merge (`CLAUDE.md` §4.2).
- **Owner pause.** If the recommended outcome is anything but `ADVANCE` with movement, the owner decides before merge.
- **Files.**
  - Seats write only in `pitower/curriculum_memory/round9/<seat>/`.
  - Line 2 Lean goes in `PiTower/Staging/` until it passes.
  - Only the coordinator edits `INDEX.md`, the obstruction log, the README ledger and `Verified/`.
- **Part I hash.** Pinned in `pitower/ADMISSION.md` when the owner approves this spec.
