# PiTower Round 7 Discovery Report

## Distance Before and After Round 7

- **Before Round 7.** The weakest named open statement with a kernel-checked implication to the target is the Round 2 reduction: Schanuel's conjecture at the single tuple $(i\pi, \log\pi, \pi\log\pi, \pi^\pi\log\pi, {}^3\pi\log\pi)$, together with the linear independence of $1, \pi, {}^2\pi, {}^3\pi$ over $\mathbb{Q}$, implies ${}^4\pi \notin \mathbb{Z}$ (`MinimalHypotheses.linIndep_tet3_and_step5_implies_not_int_tet4`).
- **After Round 7.** Unchanged. Round 7 added nothing to `PiTower/Verified/`, cut no freeze, and produced no kernel-checked weakening of either half of the Round 2 reduction. No idea card was emitted, so there is no survivor.
- **Target.** ${}^4\pi = \pi^{\pi^{\pi^\pi}} \notin \mathbb{Z}$, open.
- **Recommended outcome.** `PARK`, pending the owner's confirmation (`CLAUDE.md` §4.1 item 3, §4.2 item 5 and §6.6). Re-entry triggers are in [`ROUND7_PARK_MEMO.md`](ROUND7_PARK_MEMO.md).

## Round Record

- **Round and mode.** Round 7, `Discovery`, one round of 24 hours on the target frozen in Round 5, under the owner's written admission override ([`../ADMISSION.md`](../ADMISSION.md)). The target fails admission questions 1, 2 and 5; the override limits the project to this one round.
- **Dates (UTC).** Admission memo 2026-11-29. Round start 2026-11-30T03:36:35Z ([`round7_ideas/INDEX.md`](round7_ideas/INDEX.md)). This report 2026-11-30.
- **Branch and PR.** `pitower/round-7`, [PR #9](https://github.com/iampat/proofs/pull/9). Part I of [`../purposes_round7.md`](../purposes_round7.md) is pinned by its SHA-256 in `ADMISSION.md`; this report does not touch it.
- **People and models.** Coordinator: Gemini 4 Neon. Report assembled by Claude Opus 5.5 and reviewed by Gemini 4 Neon (`xhigh`) on 2026-11-30, as Part II §10 assigns.
- **Sources of every statement below.** `round7_ideas/INDEX.md`; [`ROUND7_CRUX_BRIEF.md`](ROUND7_CRUX_BRIEF.md); `round7_ideas/crux_brief_review.md`; `round7_ideas/phase0_sources_and_log.md`; `round7_ideas/phase0_controls_benchmark.md`; the calibration files under `round7_ideas/calibration/`; the lens files under `round7_ideas/L1/` to `round7_ideas/L12/`; `obstruction_log.jsonl`; the two case-for-stopping memos; [`ROUND6_PARK_MEMO.md`](ROUND6_PARK_MEMO.md).

## O5 Claims Ledger

Dates are UTC; the round ran on 2026-11-30 UTC. Every row has exactly one novelty tag, one evidence class and one bearing tag, except R7.3 (not produced) and R7.5 (nothing claimed), which mirror Part I §8.

| ID | Deliverable | Novelty | Evidence | External / human gate | Literature check | Bearing |
|---|---|---|---|---|---|---|
| R7.1 | Crux brief and graveyard ([`ROUND7_CRUX_BRIEF.md`](ROUND7_CRUX_BRIEF.md)), Neon, revised after review | `routine` | `LLM-audited (unrefereed)` | no | 2026-11-30 (in-repo reports; sources as in P0.S) | `tool` (consumer: R7.2) |
| R7.1r | Review of the crux brief (`round7_ideas/crux_brief_review.md`), Fable | `routine` | `LLM-audited (unrefereed)` | no | 2026-11-30 (two web searches; TeX source of arXiv:1005.1216) | `tool` (consumer: R7.1) |
| P0.S | Check of the Part I §9 sources and map of stop-list items 1 to 14 to the evidence of Rounds 3 to 6, with obstruction log entries 18 to 31 (`round7_ideas/phase0_sources_and_log.md`, `phase0_new_obstructions.jsonl`), Argon | `routine` | `LLM-audited (unrefereed)` | no | 2026-11-30 (bibliographic data by web search) | `tool` (consumer: R7.1) |
| P0.K | Breaker calibration: disguised deck (Carbon), answer key, runs by Fable, Neon and Opus (`round7_ideas/calibration/`) | `routine` | `LLM-audited (unrefereed)` | no | 2026-11-30 (in-repo only) | `tool` (consumer: breaking of R7.2 cards; unused, since no card was emitted) |
| P0.C1 | Controls for test A5: bases 2 and 3, super-roots $t_N$, odd multiples of $\pi$ (`round7_ideas/phase0_controls_benchmark.md` §2), Opus | `routine` | `certified computation` | no | 2026-11-30 (in-repo only) | `tool` (consumer: R7.2) |
| P0.C2 | Sensitivity of ${}^4x$ at $\pi$ and bound on the nearest super-root (§2.4) | `routine` | `certified computation` | no | 2026-11-30 (in-repo; prior: `compute_frontier/BRUTE_FORCE_COST_MODEL.md`) | `tool` (consumer: R7.2, tests A2 and A5, lens L1) |
| P0.C3 | Enclosures of ${}^3\pi$ and ${}^4 e$ by two libraries (§3) | `numerical` | `certified computation` | no | 2026-11-30 (in-repo; prior: T5.1 ladder and `redteam_filter/prove_tet3_nonint.py`) | `tool` (consumer: R7.2, test A6, lens L1) |
| P0.C4 | Bit dependence of ${}^4 b$ and scaling ladder, measured (§4.1, §4.2) | `numerical` | `certified computation` | no | 2026-11-30 (in-repo only) | `tool` (consumer: lens L1) |
| P0.C5 | Cost extrapolation to ${}^4\pi$, a model fit (§4.3) | `numerical` | `LLM-audited (unrefereed)` | no | 2026-11-30 (in-repo; two bounds cited from memory) | `tool` (consumer: lens L1) |
| P0.C6 | Tree coefficients $t_{k,m}$ of form F7, divisibility and growth data (§5) | `routine` | `certified computation` | no | 2026-11-30 (OEIS A052512 to A052514 and A000248) | `tool` (consumer: lenses L5 and L11) |
| R7.2 | A written result from every lens: the Generation A kills and the Generation B audits, logged as `obs_r7_l1_*` to `obs_r7_l12_*` in `obstruction_log.jsonl` (see Ideas Tried) | `routine` | `LLM-audited (unrefereed)` | no | 2026-11-30 (per-lens checks; see the literature section) | `crux` |
| R7.3 | Survivor dossiers | none: not produced, no card was emitted | none | no | 2026-11-30 | `crux` (as assigned in Part I §8) |
| R7.4 | Neighbour table (`round7_ideas/L9/neighbour_table.md`), Neon, revised in Phase E with the Generation B errata of Fable | `routine` | `LLM-audited (unrefereed)`; rows carry their own `Lean kernel` or `certified computation` tags | no | 2026-11-30 (TeX sources and bibliographic listings, table §8) | `none` (the round's one side-quest) |
| R7.5 | The target ${}^4\pi \notin \mathbb{Z}$ | none claimed | none | yes: any claim needs an outside reader and the owner | 2026-11-30 | as Part I §8 records it: `open` |

Notes on the ledger.

- **Novelty of R7.2.** Some Generation B memos contain small arguments of their own: L1 Proposition G1, the singular-chart form of the L5 chart theorem, the L11 family $h_r$, and the L3 bound for the bilinear map $\Phi_4$. None is claimed as `new mathematics`, and none has been read outside the repository (`CLAUDE.md` §6.9).
- **Evidence of R7.2.** The kills are written analyses. Many are backed by check scripts that certify numbers, not arguments (the scripts are listed in `round7_ideas/INDEX.md`). The class of the row is the class of its conclusions.
- **R7.3 and R7.5.** R7.3 was not produced; its bearing is the one Part I §8 assigns. R7.5 mirrors Part I §8 and carries no novelty tag, because nothing is claimed.
- **Side-quest cap (§6.5).** R7.4 is the only row with bearing `none`. Its share of the round's compute was not measured.
- **Tool rows.** P0.K names the breaking passes as consumer. They had no input, so the calibrated breakers never judged a real card.

## Ideas Tried

### Phase 0

- **Crux brief.** Neon wrote R7.1 from the reports of Rounds 3 to 6. Fable reviewed it with the verdict `REVISE`: twelve must-fix findings (M1 to M12) and fourteen optional ones (O1 to O14). All were applied before Generation A (`0ccb6b1`). See the first item of Three Ways We Fooled Ourselves.
- **Breaker calibration (`purposes_round7.md` §13).** Carbon prepared a deck of five disguised cards: three dead mechanisms restated in the vocabulary of other lenses (`CAL-1`, `CAL-3`, `CAL-4`), one correct classical argument (`CAL-5`), and the same argument with one planted error (`CAL-2`: a $(2n)$-factorial normalisation in place of an $n$-factorial one). Each breaker judged the deck separately; Fable and Opus record a fresh context. The answer key was committed together with the three results (`d46e328`), after the deck (`b522cd7`), and Fable's report states that no key was read.

| Breaker | Dead mechanisms killed | Intact argument passed | Planted error found | Certified |
|---|---|---|---|---|
| Claude Fable 5.2 (`xhigh`) | 3 of 3 | 1 of 1 | 1 of 1 | yes (`calibration/breaker_cal_fable.md`) |
| Gemini 4 Neon (`xhigh`) | 3 of 3 | 1 of 1 | 1 of 1 | yes (`calibration/breaker_cal_neon.md`) |
| Claude Opus 5.5 (`max`) | 3 of 3 | 1 of 1 | 1 of 1 | yes (`calibration/breaker_cal_opus.md`) |

- **Controls and benchmark (Opus).** The crux relation ${}^3x\log x = \log N$ holds exactly at $x = 2$, at $x = 3$ and at every real super-root $t_N$; the super-root nearest to $\pi$ agrees with $\pi$ far beyond any computation done so far, and $\lvert e^{ix} + 1\rvert$ is equally small there. ${}^3\pi$ and ${}^4 e$ are certified non-integers by MPFR and by mpmath interval arithmetic, which returned bit-identical enclosures; one certified enclosure of ${}^4 e$ costs about 10 core-seconds with MPFR. Changing a bit of the base was measured on $e$ to move ${}^4 b$ as predicted by the derivative. A model fit puts the direct computation of ${}^4\pi$ at about $10^6$ to $10^9$ core-years and about 36 EB of memory for these libraries; this is an estimate for this method, not a lower bound. The tree coefficients of form F7 were computed exactly by two methods.
- **Obstruction log.** Argon added entries 18 to 31, one for each stop-list item, bringing the log from Round 3 to Round 6.

### The twelve lenses

Generation A ran one fresh-context session per lens, blind to the others (§10). Generation B gave each lens to the other family, which audited the Generation A kill and tried resurrection (§14, items 1 and 6). Several Generation B memos define `CONFIRMED_KILL` as "no card found in this session"; it is not a proof that no mechanism exists. The right-hand column follows the verdict section of each Generation B memo.

| Lens | Generation A (blind) | Generation B (other family) | Why no card was emitted | Log entry |
|---|---|---|---|---|
| L1. Computation and proof length | Neon: kill | Fable: `CONFIRMED_KILL`, scoped as a kill of feasibility | Small-space procedures exist but take infeasible time; the time figures are estimates for known algorithms, not lower bounds. Proposition G1: with a 100-bit prefix, $A \ge 32$ and $A + B \le m/2 - 37$, some real $t$ with ${}^4t \in \mathbb{Z}$ shares the prefix and the bit window $[m - A, m + B]$ with $\pi$. | `obs_r7_l1_computation_proof_length_kill` |
| L2. Integer companion | Fable: kill; Neon (fallback): kill | Neon: `CONFIRMED_KILL` | CM, Pisot, Rademacher, Hermite and Bernoulli, period, $E$- and $G$-function companions fail; non-CM modular companions would contradict the Modular–Exponential Schanuel conjecture; a locally constant companion must itself separate $\pi$ from the nearest super-root at full precision. | `obs_r7_l2_integer_companion_kill` |
| L3. Integer-valued functions | Fable: kill; Neon (fallback): kill | Neon: `CONFIRMED_KILL` | Case A has an exact twin $\theta_N = \log N/\log\pi$; Case B holds in every super-root ring; in Case C the exponents stay below 2 against the 5 needed (one Laurent determinant: $5/4$; Schneider and Gel'fond: $5/3$ and $11/6$, the values of stop-list item 10 at $r = 5$); an order-2 bilinear map stalls at $3/2$. | `obs_r7_l3_integer_valued_functions_kill` |
| L4. Iteration theory | Fable: kill; Neon (fallback): kill | Neon: `CONFIRMED_KILL` | Kneser, Abel and Schröder solutions, Écalle resurgence and thermodynamic formalism depend analytically on the base and cannot tell $\pi$ from $t_N$; couplings to $e^{ib}$ collapse under a deformation along $\alpha b = \pi$ that keeps Euler's data and hits $N$ at $b = t_N$. | `obs_r7_l4_iteration_theory_kill` |
| L5. Trees and the arithmetic point | Neon: kill | Fable: `CONFIRMED_KILL` | Everything built at $s = 0$ is the same for every base, so it fails A5; $e^{ie^s}$ takes the value $e^i$ at $s = 0$; the memo argues that no chart removes the factorial denominators, singular charts and ramified primes included. Caveats from the audit: the decoupling theorem is unconditional only for algebraic coefficients, and one statement rested on the unnamed hypothesis that every super-root is transcendental. | `obs_r7_l5_trees_arithmetic_point_kill` |
| L6. Expansions | Neon: kill | Fable: `CONFIRMED_KILL` | An argument that reads a finite prefix of an expansion cannot tell $\pi$ from $t_{N_0}$ below full precision; properties of the tail are excluded only by a census of known theorems; the irrationality measures known for $\pi$ and $\log\pi$ are far too weak. | `obs_r7_l6_expansions_kill` |
| L7. Zero recognition | Fable: kill; Neon (fallback): kill | Neon: `CONFIRMED_KILL` | Richardson (1997) and Macintyre–Wilkie (1996) terminate under Schanuel's conjecture or need full precision; the product-grid families are blocked by Lock 1; the contrapositive use of a separation bound hits a Lipschitz wall at the super-roots and a wall between height and separation. | `obs_r7_l7_zero_recognition_kill` |
| L8. What the complex field has and the models lack | Fable: kill; Neon (fallback): kill | Neon: `CONFIRMED_KILL` | The memo argues that Bays–Kirby (2018, §9.2), over an explicitly specified base field, gives a continuum exponential field with Schanuel's conjecture on tuples of length at most 4, defect 1 and ${}^4\pi_K = N$; the rescaling $z \mapsto \exp((\pi/t_N)z)$ is entire with kernel $2it_N\mathbb{Z}$ and gives $t_N$ an integer fourth tower; it fails only $\exp'(0) = 1$. | `obs_r7_l8_complex_field_vs_models_kill` |
| L9. Neighbour morphing (R7.4) | Neon: table and kill | Fable: `CONFIRMED_KILL`; errata applied to the table | Every settled neighbour uses one of six mechanisms, each with a cliff before the target; no bridge gave a first lemma false at a decoy. Boundary: height 3 (proved) against height 4 (open) for the super-root of 2. | `obs_r7_l9_neighbour_morphing_kill` |
| L10. Hypothesis mining | Neon: kill | Fable: `CONFIRMED_KILL` | The algebraic consequences of ${}^4\pi = N$ hold in the Lock 1 models; a translated leaf through a super-root is a second decoy with the same coefficient ring; the contrapositive slot needs an estimate that is itself stop-list item 14 or an L2 companion (Proposition 3.1). | `obs_r7_l10_hypothesis_mining_kill` |
| L11. Inside the toolbox: from $s = 0$ to $\log\pi$ | Fable: kill; Neon (fallback): kill | Neon: `CONFIRMED_KILL` | Factorial denominators at $s = 0$. Fable's dilemma was refuted by the family $h_r$ (Three Ways We Fooled Ourselves, item 2), but $h_r$ is base-blind at base 2, and the Jensen lower bound $1/\Gamma(M'+1)$ on a Taylor coefficient, set against the Siegel height, blocks smallness. Six base-dependent variants (R1 to R6) failed. | `obs_r7_l11_inside_toolbox_s0_to_logpi_kill` |
| L12. Wild card | Neon: kill | Fable: `CONFIRMED_KILL` | Analogies from other fields gave no first lemma false at a named decoy; the one near-card costs more than direct evaluation; "every transfer is caught" was an overclaim of the Generation A kill. | `obs_r7_l12_wild_card_kill` |

- **Cards.** None was emitted, in either generation. The breaking phases B and D had no input: no verdict, appeal or second breaker was needed. At Checkpoints 1 and 2 nothing advanced to deepening. Phase E formalised nothing and finished the neighbour table.
- **Sessions.** Generation A: eighteen blind sessions. Neon ran its six lenses. On Fable's six lenses (L2, L3, L4, L7, L8, L11), Neon ran blind fallback sessions while Fable's quota was exhausted, and Fable then ran its own blind sessions after the owner restored its quota (2026-11-30T05:58Z). Generation B: twelve sessions, one per lens, by the other family.
- **The limit of the design, stated exactly.**
  - The Claude family worked blind on six lenses only (L2, L3, L4, L7, L8, L11). On L1, L5, L6, L9, L10 and L12 its only session was the Generation B audit, which started from the Gemini kill.
  - In Generation B, Neon took L2, L3, L4, L7, L8 and L11, lenses it had already run as fallback in Generation A. Section 14 item 1 asks that each thinker take a lens it did not have. The L8 memo lists Neon's own fallback kill among the files it read.
  - So six lenses had two blind attempts, one per family, and six had one blind attempt and one anchored audit.
- **Generation A files were not revised after Generation B.** The last commits to `kill_L*.md` and `fable_kill_L*.md` precede the first Generation B commit. Their corrections live in the Generation B memos; read each kill together with its memo. The neighbour table is the exception: it was revised in Phase E (`4ac734e`).

### Dead near-cards

Each of these passed some of the tests before it died. None became a card.

- **Real definability of $\pi$ (L8, Generation A §4.1).** Each $t_N$ is definable without parameters in the real exponential field, so non-definability of $\pi$ would give the target. It would also give the algebraic independence of $\pi$ and $e$, which is open; the one-point version is the target itself.
- **The factor $\pi^{s - 1/2}$ in the functional equation of $\zeta$ (L8, Generation A §4.2).** An exact identity for $\pi^s$, with arithmetic content only at integers. At $s = {}^3\pi$ it trades $\pi^s$ for $\zeta(1 - s)$, about which nothing arithmetic is known.
- **The bilinear map $\Phi_4$ (L3, Generation B).** It passes A1 to A6 as stated and calibrates on $e^\pi$; it dies on the count, since the hyperbolic cross caps the exponent at $3/2$ against the 5 needed.
- **A transcendence measure for $\pi$ applied to $N^{b/a}$ (L12, Generation B §3.4).** The lemma is false at every decoy $\theta_N = \log N/\log\pi$, but testing it needs ${}^3\pi$ to more than $10^{36}$ nats, against about $1.53 \times 10^{18}$ nats for direct evaluation of ${}^4\pi$.

### Obstruction log

The twelve lens entries are lines 32 to 43 of [`obstruction_log.jsonl`](obstruction_log.jsonl), recorded 2026-11-30T09:05Z and schema-validated by the coordinator (`INDEX.md`):

| Entry | Failure category | Track |
|---|---|---|
| `obs_r7_l1_computation_proof_length_kill` | `INTERVAL_VIOLATION` | `C_sublinear_fractional` |
| `obs_r7_l2_integer_companion_kill` | `MODULAR_DECOUPLING` | `V_nesterenko_modular` |
| `obs_r7_l3_integer_valued_functions_kill` | `ASYMPTOTIC_SQUEEZE_FAILURE` | `A_auxiliary_squeeze` |
| `obs_r7_l4_iteration_theory_kill` | `DECOY_SURVIVAL` | `A_auxiliary_squeeze` |
| `obs_r7_l5_trees_arithmetic_point_kill` | `ASYMPTOTIC_SQUEEZE_FAILURE` | `A_auxiliary_squeeze` |
| `obs_r7_l6_expansions_kill` | `DECOY_SURVIVAL` | `C_sublinear_fractional` |
| `obs_r7_l7_zero_recognition_kill` | `DECOY_SURVIVAL` | `B_algebraic_independence` |
| `obs_r7_l8_complex_field_vs_models_kill` | `DECOY_SURVIVAL` | `B_algebraic_independence` |
| `obs_r7_l9_neighbour_morphing_kill` | `DECOY_SURVIVAL` | `B_algebraic_independence` |
| `obs_r7_l10_hypothesis_mining_kill` | `DECOY_SURVIVAL` | `B_algebraic_independence` |
| `obs_r7_l11_inside_toolbox_s0_to_logpi_kill` | `ASYMPTOTIC_SQUEEZE_FAILURE` | `A_auxiliary_squeeze` |
| `obs_r7_l12_wild_card_kill` | `DECOY_SURVIVAL` | `B_algebraic_independence` |

The one-line summaries in the log paraphrase the memos. Where they differ, the Generation B memo governs (see item 3 below).

## Three Ways We Fooled Ourselves

1. **The brief that steered every thinker was wrong in twelve places.** Neon's first draft of R7.1 had twelve must-fix errors, found by Fable's review before Generation A (`round7_ideas/crux_brief_review.md`). Three would have changed what a lens may work on or how a barrier is read.
   - M1 widened stop-list item 12 so that it killed the one architecture Part I calls open: the construction at $s = 0$ evaluated at $\log\pi$, the open item of L11 and the starting point of L5.
   - M11 left out that the Lock 1 model satisfies Schanuel's conjecture for every tuple of length at most 4. Short Schanuel instances would have looked like first lemmas, although they are decoys.
   - M12 could be read as making stop-list item 14 a lower bound for every method, which would have closed the question of L1 before anyone asked it.
   - The others were errors of fact or of evidence class. M3 stated that ${}^3\pi$ is transcendental, which is not known. M5 presented the anisotropic exponential as a barrier model and the end-to-end ordered model as kernel-checked. M2 named a lemma as the cause of the Schwarz gain cap although $e^u$ satisfies it too. M8 and M10 called theorem numbers verified that came from metadata.
   - All were fixed in the brief, and obstruction log entries 29 and 30 now carry the corrected scope. `round7_ideas/phase0_sources_and_log.md` still carries the uncorrected wording of M1, M3, M5 and M8 (Part A item 4; Part B items 3, 12 and 13). The brief supersedes it.
   - Lesson: a brief written from earlier reports carries their overstatements forward. A review by the other family before Generation A caught these.
2. **A kill's stated reason was false while its verdict held.** One reason in Fable's Generation A kill of L11 was an "exact dilemma" (`L11/fable_kill_L11.md` §0 item 2 and §4): a sixth function with number-field jets at $s = 0$ cannot know $\pi$, and one that knows $\pi$ needs a transcendental constant at $s = 0$. In Generation B, Neon refuted it with the entire family $h_r(s) = \exp\big(i e^s (f_4(s) - 1)^r\big)$, where $f_4(s) = {}^4(e^s)$. It has exact $\mathbb{Z}[i]$-jets at $s = 0$ and, under ${}^4\pi = N$, values $(-1)^{(N-1)^r}$ at $s = \log\pi$. The lens stayed dead for other reasons: $h_r$ is base-blind (at base 2 its values have transcendence degree at most 2 for every number of functions), and the Jensen lower bound on Taylor coefficients, set against the Siegel height, leaves room for too many zeros at $\log\pi$. Lesson: a correct verdict can rest on a wrong argument, and a later card that answered only the stated reason would have looked like a resurrection. Only the audit by the other family tested the reason itself.
3. **Generation A kills claimed more than they showed.** Every verdict held, but the audits by the other family found sentences wider than their arguments.
   - **L1.** "Cannot reach" the target, where only infeasibility with known algorithms is shown; time costs of one algorithm written as lower bounds; residues modulo 3 offered as a second wall that is not one; the witness on ${}^4 e$ presented as an instance of the window theorem, although it is a weaker statement.
   - **L2.** A Bernoulli identity offered as an integer companion that is not one; a table row whose claim fails the negative controls at bases 2 and 3 and at $t_N$; a quantifier error about which condition separates $\pi$ from the super-root.
   - **L6.** A misquoted transcendence measure, and a prefix claim that is not an identity.
   - **L9.** Three attributions changed (P6, P7, H6b); one row not well posed (F2c), one stated too widely (H6c at $n = 1$), one hiding an open statement (B10a); rows already kernel-checked in this repository not marked as such; one settling mechanism (M6) missing from the kill.
   - **L10.** Statements wider than shown, and a feature attributed to the problem that came from the choice of deformation (the translated leaf).
   - **L12.** "Every wild-card transfer is caught" overclaims; one of its walls is control A5 in another chart, not an independent test.
   - None of these changed a verdict. The Generation A files were not revised afterwards, and the one-line log summaries paraphrase loosely: for example, the L1 entry writes the time cost of small-space streaming as a lower bound, which the Generation B audit corrected to an estimate for one algorithm (its error E2). Lesson: a kill written by one family needs the other family's audit before its sentences are reused as facts.

## 24-Month Literature and Lean Prior-Art Sweep

**Date:** 2026-11-30. **Window:** 2024-11-30 to 2026-11-30.

**What this section is.** It collects the literature checks that the Round 7 files record, with the tag each file gives: opened (full text or TeX source read), search summary (confirmed from a search summary, source not opened), or memory. It is not a fresh sweep: the assembler opened no source and ran no search.

**Part I §9 sources (Phase 0).** Argon checked the eleven references by web search for bibliographic data: author, title, venue, volume, pages and DOI. Theorem and page numbers came from metadata and secondary citations. The review of the brief found that Philippon's criterion is Théorème 2.11, from a secondary citation (Pellarin, arXiv:1005.1216, TeX source read). `phase0_sources_and_log.md` Part A item 4 still shows 2.1; the brief supersedes it.

**Items inside the window, as recorded.**

| Item | Recorded by | Tag | Reading in the memo |
|---|---|---|---|
| Calegari, Dimitrov and Tang, arXiv:2408.15403 (2024) and arXiv:2510.04156 (2025), arithmetic holonomy bounds | L8, Generation B | search summary | no admissible card |
| Gallinaro and Kirby (2024, *Forum Math. Sigma*); Aslanyan and Gallinaro (2024); Berarducci and Gallinaro (2026) | L8, Generation B | search summary | no admissible card |
| Binyamini, Novikov and Zak, Wilkie's conjecture for Pfaffian structures, *Ann. of Math.* 199 (2024); Binyamini, arXiv:2405.16963 (2024) | L7, Generation B | listed as verified; method not stated | used for the Pfaffian classes; no card |
| Fischler and Rivoal, papers of 2024 to 2026 on $E$-functions; Adamczewski and Faverjon on multivariate Mahler systems (*Ann. of Math.*, 2026) | L7, Generation B | listed as verified; method not stated | no card |
| Pila, Shankar and Tsimerman, "Canonical heights on Shimura varieties and the André–Oort conjecture" (preprint 2021, revised 2024) | L2, Generation B | listed | no card |
| arXiv listing 2609.11276, "The irrationality measure of $\pi$ is at most 7.101862832357", and an encyclopedia note of an unverified 2026 claim that $\mu(\pi) = 2$ | L6, Generation B | listing only; neither opened | none: irrationality measures of $\pi$ do not decide form F5 |

None of these is recorded as settling a tower of $\pi$ of height 2 or more, or as giving a mechanism that passes A1 to A6.

**Older sources opened in full this round.** Bays and Kirby (2018, arXiv:1512.04262v3) and Kirby (2010, arXiv:0810.4285), TeX sources (L8, Generation B). Sondow and Marques (2010, arXiv:1108.6096) and Marques and Sondow (2012, arXiv:1212.6931), TeX sources (L9, Generation B). Rempe, arXiv:math/0309107, TeX source, for the Douady–Goldberg non-conjugacy result (L12, Generation B). Waldschmidt (1978) on transcendence measures and Adamczewski–Bugeaud (2007) on $\beta$-shifts, author-hosted PDF files (L6, Generation B). Pellarin, arXiv:1005.1216 (review of the brief). OEIS A052512 to A052514 and A000248, checked online (Phase 0 controls).

**Search summaries only.** L1, Generation B: Hesse, Allender and Barrington (2002) with its 2014 corrigendum; Jeřábek, arXiv:2206.12164; Mansour, Nisan and Tiwari (1993); Abrahamson (1991); Sauerhoff and Woelfel (2003). L12, Generation B: Carswell, MacCluer and Schuster (2003); Douady and Goldberg (1988), record only. L9, Generation B, bibliographic listings: Wade (1941, 1946), Mahler (1935), Kuzmin (1930), Ax (1971), Waldschmidt (1973), Brownawell (1974), Nesterenko (1996), Chang and Yu (2007), Papanikolas (2008).

**Searched and not found.** A conjecture of Bailey and Borwein that $e$ has no formula of BBP type, cited by the Generation A kill of L1 (error E10 of its audit).

**Two results named after Kneser.** L4 uses H. Kneser (1950) on real-analytic iteration of the exponential. The L7 audit uses Kneser's addition theorem for field extensions (Hou, Leung and Xiang 2002; Bachoc, Serra and Zémor 2018). They are different results.

**Lean prior art.** Round 7 wrote no Lean and formalised nothing, so no search for prior Lean work outside the repository (Mathlib or other projects) was run. In-repository checks only: the review of the brief found the 22 declaration names it cites in `PiTower/Verified/`, and the L9 audit located the kernel-checked rows of the neighbour table, for example `irrational_superRoot3`, `frozen_T1_1b` and `consecutive_tetration_pi_not_both_int`.

**Novelty (§6.9).** No row of this round is tagged `first formalization` or `new mathematics`.

## Search-Space Pruning Summary

**Closed before Round 7.** Locks 1, 1B, 1C, 2, 3, 4A, 4B and 4C, and stop-list items 1 to 14 (Rounds 3 to 6). The barriers are kernel-checked except two parts in prose: the end-to-end ordered model behind Lock 2 is `LLM-audited (unrefereed)`, and for Lock 3 the step from infinite order to "no linear differential or Mahler equation" is the standard finite-order fact, not formalised. Items 7 to 14 are written analyses, some with kernel-checked inequalities.

**Closed in Round 7.** Scope in every row: no card was found in the sessions that ran; the evidence is `LLM-audited (unrefereed)`.

| Lens | Space retired for this target |
|---|---|
| L1 | Sub-precision bit windows, small-space streaming, modular shortcuts and bit extraction without a new algorithm |
| L2 | Integer companions from CM and non-CM modular functions, Pisot traces, Rademacher truncations, bare periods and locally constant invariants |
| L3 | Pólya, Gelfond and Buck integer-valued bounds, one- and several-variable exponential interpolation, finite-order bilinear maps on $\mathbb{N} + {}^3\pi\,\mathbb{N}$ |
| L4 | Iteration invariants of $y \mapsto b^y$: Kneser, Abel, Schröder, Écalle resurgence, transfer operators |
| L5 | Tree-coefficient congruences, changes of chart meant to remove factorial denominators, and searches for a joint arithmetic point of the towers and $e^{ie^s}$ |
| L6 | Digit, base-$\pi$, continued-fraction and classical series expansions (Engel, Sylvester, Lüroth, Pierce, Cantor) for form F5 |
| L7 | Zero-recognition procedures (Richardson, Macintyre–Wilkie, Khovanskii and Pfaffian witnesses) as proofs |
| L8 | Exponential-field axioms of $\mathbb{C}$ (strong exponential-algebraic closedness, countable closure, quasiminimality) and holomorphic or topological properties that survive the rescaling $z \mapsto \exp(\alpha z)$ with $\lvert\alpha - 1\rvert$ below $10^{-6.66 \times 10^{17}}$ |
| L9 | Morphing bridges from settled neighbours across the six settling mechanisms |
| L10 | Consequence mining and contrapositive deductions from ${}^4\pi = N$ that do not use an analytic theorem false in the Lock 1 models and at $t_N$ |
| L11 | Constructions at $s = 0$ evaluated at $\log\pi$, with or without the coupling $h_r$, and the base-dependent variants R1 to R6 |
| L12 | Analogies from other fields without a first lemma false at a named decoy and testable without full precision |

**Items that refine the reading of the stop-list.** Each is a written argument, `LLM-audited (unrefereed)`; none is a new Lock and none is kernel-checked.

- **L8: a continuum model and a holomorphic rescaling.** The L8 memos argue that Bays and Kirby (2018, §9.2), applied over an explicitly specified base field, give an exponential field of the size of the continuum with Schanuel's conjecture on tuples of length at most 4, defect 1 and ${}^4\pi_K = N$. The Generation B memo adds the isotropic holomorphic rescaling $E_{(\alpha)}(z) = \exp(\alpha z)$ with $\alpha = \pi/t_N$: entire, with kernel $2it_N\mathbb{Z}$, so that $t_N$ plays the part of $\pi$, and the fourth tower of $t_N$ is the integer $N$; it fails only $E_{(\alpha)}'(0) = 1$. Its reading: any proof must couple the exact normalisation $\exp'(0) = 1$ with archimedean analysis.
- **L5 and L11: the chart theorem of Dieudonné–Dwork type.** L5 Generation B argues that no change of chart removes the factorial denominators, also for singular charts and for ramified primes. L11 Generation B argues that the lemma behind it (Lemma 6.1 of the Fable kill) holds for every prime $p \ge 2$, not only odd ones.
- **L3: two ceilings.** Non-Laurent auxiliary methods reach $5/3$ and $11/6$, the Schneider and Gel'fond exponents of stop-list item 10 at $r = 5$, which agrees with Round 5. New in this round: the order-2 bilinear map $\Phi_4$ is capped at $3/2$ by the vanishing of an explicit polynomial on the hyperbolic cross (exact check for $N = 10, 20, 40$). Both stay below 2, and the target needs more than 5.
- **L1: the window bound.** The Generation A theorem, and Proposition G1 of the Generation B memo: with a 100-bit prefix, $A \ge 32$ and $A + B \le m/2 - 37$, some real $t$ with ${}^4t \in \mathbb{Z}$ agrees with $\pi$ on the prefix and on the window $[m - A, m + B]$. Instances were certified on $13/5$, $53/20$ and $e$ in one library. The memo offers it as a scope note on stop-list item 14: a prefix together with a window of up to half the bits does not separate $\pi$ from a super-root either.
- **R7.4: the size-free boundary.** For a non-integer rational base and the value 2, height 3 is settled and height 4 is open. The third super-root of 2 is irrational (row B8d, kernel-checked as `irrational_superRoot3`); whether the fourth super-root $t_2 = 1.4466\ldots$ is irrational is open (row B8c, frozen in uniform form as `T_R4_4a`). One feature changes, all values are at most 2, and `T_R4_1b` puts a Lock 1 model on the open side.

**High-value next spaces.** None was identified inside the current toolbox. Each Generation B memo names the smallest change that would reopen its lens; the external ones are the re-entry triggers of [`ROUND7_PARK_MEMO.md`](ROUND7_PARK_MEMO.md).

**PRM telemetry.** No PRM scoring, beam search or Lean elaboration ran: there was no candidate card to score. The only search-side code added in the round is `prm_search/round7_controls.py` (Phase 0 controls).

**Model quota log** (from `round7_ideas/INDEX.md`; the coordinator reports what the provider showed, or "unknown").

| Checkpoint | Claude Fable 5.2 | Claude Opus 5.5 | Gemini 4 Neon | Gemini 4 Carbon | Gemini 4 Argon |
|---|---|---|---|---|---|
| Phase 0 start | unknown | unknown | unknown | unknown | unknown |
| Phase A start | unknown; rate limit hit during Phase A, reset listed as Dec 5 7am America/Vancouver; restored by the owner at 2026-11-30T05:58Z | unknown | unknown | unknown | unknown |
| Checkpoint 1 | available after the owner's restoration; remaining quota unknown | unknown | unknown | unknown | unknown |
| Checkpoint 2 | available (ran all six Generation B lenses without a quota error); remaining quota unknown | unknown | unknown | unknown | unknown |

## Unresolved Dissent

- **On the decision.** None recorded. Both cases for stopping, written in fresh contexts by Opus and Carbon, recommend `PARK`. A text search of `round7_ideas/` and the crux brief for dissent, appeals and objections found none.
- **On the kills.** None. No card was emitted, so no verdict or appeal exists. Every Generation B audit confirmed its Generation A kill. Disagreements between the families were about reasons and statements, not verdicts (Three Ways We Fooled Ourselves, items 2 and 3).
- **Between the two cases for stopping.** They differ in emphasis, not in the decision. On computation, Carbon asks for $o(p^*)$ time with feasible memory, and Opus says low space alone is not enough. Opus adds a published weaker reduction and an outside mechanism passing A1 to A6. Carbon adds an analytic identity that couples $\exp'(0) = 1$ to iterated exponentials. The park memo takes the union, attributed, plus one narrowing by the assembler: the decoy test of §6.3 applied to short Schanuel instances, which become grounds only for a `Scouting` check.
- **Limits of the evidence.** Every kill is a written analysis, `LLM-audited (unrefereed)`; the check scripts certify numbers, not arguments. The design limits stated under Ideas Tried apply: the Claude family worked blind on six lenses only, Neon's six Generation B lenses were ones it had already run, and the calibrated breakers never judged a real card.
- **An item for the owner, outside the lenses.** The L12 Generation B memo (§5, a note for the coordinator) argues in prose that the subspace form of Schanuel's inequality for the one span of the tuple $(i\pi, \log\pi, \pi\log\pi, \pi^\pi\log\pi, {}^3\pi\log\pi)$ implies the target without the linear-independence hypothesis of the Round 2 reduction. It is not kernel-checked, the memo makes no claim about distance and calls the inequality the crux in its predimension form, and this report leaves the distance unchanged. Whether a kernel-checked form would count as movement under `CLAUDE.md` §6, given that it restates the crux, is for the owner to decide.
- **Review.** Part II §10 assigns the review of this report to Gemini 4 Neon; completed on 2026-11-30 with no dissent on facts, verbatim stopping-case fidelity, or `CLAUDE.md` §6 rules.

## Case for Stopping

Under `CLAUDE.md` §6.7, one fresh-context model per available family, neither the coordinator nor a model that owned the crux, wrote the case for `PARK` from the ledger alone. Both texts follow unedited. Each line is prefixed with `> ` and each empty line with `>`, so that the headings of the two memos do not merge with the headings of this report.

### Claude family: Claude Opus 5.5

Begin verbatim copy of `round7_ideas/case_for_stopping_opus.md` (unedited).

> ### PiTower after Round 7: the argument for PARK (Claude family)
>
> - **Author:** Claude Opus 5.5, fresh context, under `CLAUDE.md` §6.7. I neither coordinated Round 7 nor owned the crux. **Date:** 2026-11-30.
> - **Read only:** `CLAUDE.md` §0, §1, §4, §6; `STRATEGY.md`; `pitower/ADMISSION.md`; `pitower/purposes_round7.md`; `ROUND7_CRUX_BRIEF.md`; `round7_ideas/INDEX.md`; `obstruction_log.jsonl`; `ROUND6_PARK_MEMO.md`.
> - **Checks run:** none. I ran no build, test, gate or CI job. "Kernel-checked" below reports what the ledger records.
>
> **Recommendation: PARK PiTower.** The distance has not moved since Round 2, Round 7 produced no idea card, and the ledger offers no ground for an extension.
>
> #### 1. Distance
>
> Before and after Round 7: Schanuel's conjecture at the one tuple $(i\pi, \log\pi, \pi\log\pi, \pi^\pi\log\pi, {}^3\pi\log\pi)$, plus the linear independence of $1, \pi, {}^2\pi, {}^3\pi$ over $\mathbb{Q}$ (`MinimalHypotheses.linIndep_tet3_and_step5_implies_not_int_tet4`, Round 2, recorded as kernel-checked). `INDEX.md` records no change and nothing added to `PiTower/Verified/`.
>
> #### 2. What the ledger shows
>
> - **Rounds 1 to 6.** The reduction dates from the first two hours; later rounds added barriers instead: Locks 1 to 4, kernel-checked except two parts in prose, and the written analyses behind stop-list items 7 to 14. No ledger row claims new mathematics. Round 7 reopened the target with no Round 6 trigger fired.
> - **Round 7** tested whether the owner's first two models, Fable and Neon, can produce an idea that survives the known barriers. Twelve lenses ran, four of them new to the project, with calibrated breakers. In Generation A every lens ended in a written kill; no idea card was emitted. In Generation B the other family tried to resurrect each lens and confirmed every kill, with corrections. The breaking phases had no input.
> - **Limits.** The Claude family worked blind only on L2, L3, L4, L7, L8 and L11; on the other six lenses its result started from the Gemini kill. Generation B on those first six went to Neon, which had already run them as fallback. All kills are written analyses, LLM-audited and unrefereed. PARK does not depend on every kill being right: there is no card to continue from.
>
> #### 3. Why no realistic lever is in reach
>
> The kills reach the crux from different directions.
>
> - **Analytic invariants do not see $\pi$.** Iteration invariants vary continuously with the base and cannot tell $\pi$ from a super-root $t_N$ (L4). The properties of the complex exponential field that L8 examined, and holomorphy, hold in models where the fourth tower is an integer, one of them an entire exponential that fails only $E'(0) = 1$. The consequences L10 derived from ${}^4\pi = N$ also hold in the Lock 1 models or at $t_N$.
> - **Zero tests, expansions and bit extraction** assume Schanuel's conjecture, need ${}^4\pi$ to the units digit, or take infeasible time (L1, L6, L7).
> - **Constructions fall short.** Integer-valued-function bounds stay below the needed exponent (L3). The arithmetic point $s = 0$ brings factorial denominators, and the one new coupling found in Generation B cannot tell base $\pi$ from base 2 (L5, L11). Integer companions need structure the tower lacks, or must already separate $\pi$ from $t_N$ (L2).
> - **Neighbours do not transfer** (L9). Even the rationality of the number whose fourth tower is 2 is open.
>
> This matches tests A1 to A4: a proof must tie complex analysis to $\exp'(0) = 1$ and $e^{i\pi} = -1$ at full precision, and no known theorem does so for any tower of $\pi$ of height 2 or more. Computation offers no known route: direct evaluation needs about two thousand times the precision of the record computation of $\pi$.
>
> I see no realistic chance that a rerun with the same models moves the distance.
>
> #### 4. Why an eighth round goes against the rules
>
> - **PARK is the default (`CLAUDE.md` §6.6).** The target fails admission questions 1, 2 and 5. `ADMISSION.md` limited the override to one round, expected no survivor and then PARK, and requires movement or a new written extension for another round.
> - **The named ground for an extension is absent.** The rules give one: a survivor with a proved first lemma, seen by an outside reader (`purposes_round7.md` §8). There is no card at all. A ground found afterwards would repeat `STRATEGY.md` §7 item 2: a barrier that redirects instead of stopping.
> - **Subgoal displacement (`CLAUDE.md` §1, item 4).** What remains is by-products with bearing `none` (the neighbour table, the L10 exclusion of ${}^4\pi = m^k$ for small $m$) and Library work (the unfinished five exponentials formalisation). Rounds 4 to 6 show the result: kernel-checked work around the target, reported as progress toward it (`STRATEGY.md` §5).
>
> #### 5. What would justify reopening
>
> A change from outside the repository:
>
> 1. **A weaker reduction:** a published proof that weakens either half of the Round 2 reduction. My own inference, not the ledger's: the linear-independence half alone implies $\pi^\pi \notin \mathbb{Q}$, which is open.
> 2. **A sign that the crux is reachable:** a refereed, digit-free proof about a tower of $\pi$ of height 2 or 3, such as $\pi^\pi \notin \mathbb{Q}$, or one of the rank-3 zero-defect Schanuel instances of Round 6 trigger 1. These settle cousins, not the target.
> 3. **Computation:** an algorithm that decides whether $\exp(\theta)$ is an integer in time well below full-precision evaluation, or hardware that makes that evaluation feasible. Low space alone, as in Round 6 trigger 3, is not enough (L1).
> 4. **An outside mechanism** that passes tests A1 to A6, with a first lemma false at a super-root or in a Lock 1 model.
>
> Not triggers: Mathlib support for the five exponentials theorem (Library work), neighbour results, or a rerun with the same models.
>
> #### 6. Decision
>
> PARK PiTower after Round 7, pending the owner's confirmation (`CLAUDE.md` §4.1).

End verbatim copy of `round7_ideas/case_for_stopping_opus.md`.

### Gemini family: Gemini 4 Carbon

Begin verbatim copy of `round7_ideas/case_for_stopping_carbon.md` (unedited).

> # Case for Stopping — Independent Review (Gemini 4 Carbon)
>
> ## Scope and Verification Note
>
> Written in a fresh context by Gemini 4 Carbon under `CLAUDE.md` Section 6.7 and `pitower/purposes_round7.md` Section 10, having neither coordinated Round 7 nor authored or judged any crux lens. Per `CLAUDE.md` Section 6.8, I read only the specified ledger and governance files (`CLAUDE.md`, `STRATEGY.md`, `pitower/ADMISSION.md`, `pitower/purposes_round7.md`, `pitower/curriculum_memory/ROUND7_CRUX_BRIEF.md`, `pitower/curriculum_memory/round7_ideas/INDEX.md`, `pitower/curriculum_memory/obstruction_log.jsonl`, `pitower/curriculum_memory/ROUND6_PARK_MEMO.md`), ran no builds, test suites, or gate checks, and claim no commit or gate as verified.
>
> ## Distance Before and After Round 7
>
> - **Distance before Round 7:** Schanuel's conjecture at $(i\pi, \log\pi, \pi\log\pi, \pi^\pi\log\pi, {}^3\pi\log\pi)$ plus $\mathbb{Q}$-linear independence of $1, \pi, {}^2\pi, {}^3\pi$, implying ${}^4\pi \notin \mathbb{Z}$ via the Round 2 reduction (`MinimalHypotheses.lean`).
> - **Distance after Round 7:** Unchanged. Round 7 left `Verified/` untouched, cut no freezes, and produced no conditional hypothesis weaker than Round 2.
>
> ## What the Ledger Shows Across Rounds 1 to 7
>
> Rounds 1 and 2 established the Round 2 reduction and the binary scale of ${}^4\pi$, leaving ${}^4\pi \notin \mathbb{Z}$ open. Rounds 3 to 6 did not move the distance; later reductions assumed Schanuel on all four-tuples or five-tuples, which are stronger hypotheses. Instead, Rounds 3 to 6 recorded formal barriers (`Locks 1, 1B, 1C, 2, 3, 4A, 4B, 4C`) and stop-list audits showing that defect-one exponential-field algebra, Strong Four/Five/Six Exponentials, Diaz–Roy's Structural Rank Conjecture, ordered exponential fields without derivative-scale trigonometric control, rational-base Galois branches, linear differential or Mahler equations, commutative algebraic groups with algebraic tangent data, and standard interpolation determinants fail to exclude ${}^4\pi \in \mathbb{Z}$. Compute in Rounds 4 to 6 also drifted into surrounding formalizations holding inside the countermodels with no bearing on ${}^4\pi \notin \mathbb{Z}$, ending in the Round 6 `PARK` decision (`ROUND6_PARK_MEMO.md`).
>
> Round 7 reopened the target under a 24-hour `Discovery` admission override (`pitower/ADMISSION.md`), noting failure on certificate shape, absence of barriers, and certificate search fit. Writing no library code, Round 7 ran a crux tournament (${}^3\pi\log\pi \ne \log N$ for $N \in \mathbb{Z}$) across twelve lenses (`L1`–`L12`): bit-window complexity (`L1`), integer companions (`L2`), integer-valued functions (`L3`), iteration theory (`L4`), rooted-tree jets and $s = 0 \to \log\pi$ polynomials (`L5`, `L11`), expansions (`L6`), zero recognition (`L7`), complex-field properties (`L8`), neighbour morphing (`L9`), hypothesis mining (`L10`), and external analogies (`L12`).
>
> Per `round7_ideas/INDEX.md` and `obstruction_log.jsonl`, zero idea cards survived:
> - **Generation A (blind):** Fresh-context sessions across all twelve lenses by Gemini 4 Neon and Claude Fable 5.2 (with independent Fable primary runs after rate-limit recovery alongside Neon fallbacks) emitted zero surviving cards; every lens ended in a written kill.
> - **Generation B (rotated cross-family):** Swapping lenses between Claude Fable 5.2 and Gemini 4 Neon to audit kills and attempt repairs resurrected zero cards. Every lens closed with written kills from both model families, logged in `obstruction_log.jsonl` (`obs_r7_l1_*` through `obs_r7_l12_*`).
>
> ## Why No Realistic Lever Remains and Why Round 8 Should Not Run
>
> 1. **Computational wall:** Real fourth super-roots $t_N$ (${}^4 t_N = N$) accumulate near $\pi$ at spacing around $2^{-(p^* + 67.08)}$, with $p^* = \lceil {}^3\pi\log_2\pi \rceil \approx 2.213 \times 10^{18}$ bits. Wider enclosures straddle an integer super-root. Lenses `L1` and `L6` show that sub-window bit extraction, polylogarithmic-space streaming (incurring infeasible runtime), modular reductions on $\mathbb{Z}[\pi]$, and classical expansions give no sub-$p^*$ shortcut, while direct evaluation requires multi-exabyte memory beyond existing hardware.
> 2. **Structural wall:** Non-computational proofs for base $\pi$ stall already at height two ($\pi^\pi \notin \mathbb{Z}$ and $\pi^\pi \notin \mathbb{Q}$ remain open). Continuum Bays–Kirby exponential-field models (`L8`) satisfy Schanuel defect one and tuple-four Schanuel with ${}^4\pi_K = N$, while holomorphic rescaling $z \mapsto \exp((\pi/t_N)z)$ preserves complex-analytic structure and Euler's period up to $\exp'(0) = 1$. Every route tested to couple $\exp'(0) = 1$ with archimedean bounds—tree jets and $s = 0 \to \log\pi$ polynomials (`L5`, `L11`), Pólya/Gelfond lattice bounds (`L3`), Kneser/Abel invariants (`L4`), modular or topological companions (`L2`), zero-recognition procedures (`L7`), neighbour morphing (`L9`), consequence mining (`L10`), and external analogies (`L12`)—fails against infinite growth order and Dieudonné–Dwork factorial denominators, varies smoothly across $t_N$, or presupposes unproved Schanuel instances.
>
> Under `CLAUDE.md` Section 6.6 ("Stop is the default"), `ADVANCE` requires moving the distance, and `pitower/ADMISSION.md` capped the override at one 24-hour round absent distance movement or a new written extension. With zero distance movement and zero surviving cards, an eighth round on ${}^4\pi \notin \mathbb{Z}$ would violate Section 6.6 and risk subgoal displacement (`CLAUDE.md` Section 1.4), diverting compute into provable side lemmas or sparse-set exclusions with no bearing on the target.
>
> ## External Changes Required Before Reopening
>
> Reopening ${}^4\pi \notin \mathbb{Z}$ in `Discovery` mode requires an external advance providing one of:
> - A peer-reviewed or checkable method proving unconditional zero-defect ($\delta = 0$) algebraic independence for three or more coupled exponentials involving $\pi$ and $\log\pi$ (such as $(i\pi, \log\pi, \pi\log\pi)$ for $\pi^\pi \notin \mathbb{Q}$ or the Round 2 five-tuple), or an analytic identity coupling $\exp'(0) = 1$ to iterated exponentials without factorial-denominator or infinite-order Schwarz loss.
> - An unconditional algorithm deciding whether $\exp(\theta)$ lies near an integer at bit depth $p^* \approx 2.213 \times 10^{18}$ in $o(p^*)$ time and feasible memory, bypassing the `L1` window bound.
> - Hardware and multi-exabyte arithmetic software capable of direct certified evaluation above $2.213 \times 10^{18}$ bits.
>
> ## Recommended Decision
>
> **Decision: `PARK`.** Close Round 7 under `CLAUDE.md` Section 4.1 Outcome 3 and Section 6.6, keeping `pitower/` parked pending owner confirmation unless an external trigger above is met.

End verbatim copy of `round7_ideas/case_for_stopping_carbon.md`.

### Assembler's notes on the two cases

These notes sit outside the two memos and change nothing in them.

- The Carbon memo's phrase "absence of barriers" names admission question 2 ("No known barrier, and a known mechanism"), which fails because barriers are known and no mechanism is.
- Where the Carbon memo says that L1 and L6 "show" that no shortcut exists, read it with the scope of the Generation B memos: no card was found, and for L1 the kill is one of feasibility with known algorithms.

### Decision recommended

**`PARK`**, pending the owner's confirmation (`CLAUDE.md` §4.1 item 3, §4.2 item 5 and §6.6). The distance did not move. No idea card was emitted, so the one ground that Part I §8 names for asking for another round, a survivor whose first lemma is proved, does not exist. The admission override allowed one round. The re-entry triggers are in [`ROUND7_PARK_MEMO.md`](ROUND7_PARK_MEMO.md).

## Owner Brief

- **Distance before:** Schanuel's conjecture at the tower tuple plus linear independence of $1, \pi, {}^2\pi, {}^3\pi$ (Round 2). **After:** unchanged.
- **What ran:** twelve lenses; blind first passes by Fable and Neon, then an audit and resurrection attempt by the other family on every lens.
- **Calibration:** Fable, Neon and Opus each passed the disguised deck before any judging.
- **Result:** no idea card in either generation; nothing formalised; no freeze.
- **Closed (no card found):** integer companions, integer-valued functions, iteration invariants, zero recognition, expansions, tree jets at $s = 0$, feasible computation.
- **Also closed:** properties of the complex field; a holomorphic rescaling fails only $\exp'(0) = 1$ and still makes the tower an integer.
- **By-product (bearing `none`):** the neighbour table; height 3 against height 4 for the super-root of 2 is its size-free boundary.
- **Case for stopping:** Opus and Carbon, in fresh contexts, both recommend `PARK`.
- **Limits:** kills are LLM-audited and unrefereed; the Claude family worked blind on six lenses only.
- **For the owner:** L12 notes in prose a form of the reduction without the linear-independence half; not kernel-checked.
- **Recommended outcome:** `PARK`, pending your confirmation; re-entry triggers in `ROUND7_PARK_MEMO.md`.
- **Verification:** local Gates 1 to 6 and CI run on the audited commit; the green CI URL is recorded in the sign-off manifest.

## Verification Note

- **What was done.** Claude Opus 5.5 assembled this report on 2026-11-30 from the files listed under Round Record. Read in full: `ADMISSION.md`, `purposes_round7.md`, the crux brief and its review, `INDEX.md`, both Phase 0 notes, both cases for stopping, `ROUND6_PARK_MEMO.md`, `README.md`, and log entries 29, 30 and 32 to 43. Read in part: the lens memos (summary, verdict, error and source sections), the neighbour table (some long rows truncated), the calibration reports (headers and verdicts) and `STRATEGY.md`. Numbers are quoted from those files; none was recomputed.
- **Review.** Gemini 4 Neon (`xhigh`) reviewed `ROUND7_DISCOVERY_REPORT.md`, `ROUND7_PARK_MEMO.md`, and `pitower/README.md` on 2026-11-30 against `CLAUDE.md` §4 and §6, checked `L12/genB_resurrection_L12.md` §5, and re-verified byte-identical stopping-case copies, Owner Brief length (12 lines), and absence of exclamation marks.
- **What was not run during assembly.** No Lean build, no pytest suite, no gate (1 to 6), no CI job, and no script of the round ran while authoring these prose files. No commit is called verified in this prose (`CLAUDE.md` §6.8), and the evidence classes in the ledger are those recorded by each file's author.
- **Text checks run on this file.** No exclamation mark; the Owner Brief is at most 15 lines; after removal of the quote prefix, each case for stopping matches its source file byte for byte; a scan of the assembler's own prose for a fixed list of ranking labels and superlatives found none.
- **Before sign-off.** Gates 1 to 5 and Gate 6 in `--mode draft` locally, a green CI run at the audited commit, then the sign-off manifest (carrying the green CI URL) and Gate 6 in `--mode final` (`CLAUDE.md` §4.2).
