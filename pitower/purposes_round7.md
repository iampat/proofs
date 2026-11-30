# PART I — MATHEMATICAL PROBLEM, SEARCH SPACES & GUARDRAILS

## 1. Target and stance

**Target (unchanged).** There is no integer $N$ with ${}^4\pi = \pi^{\pi^{\pi^\pi}} = N$. This is the primary target frozen in Round 5.

**Owner decision (2026-11-29).** The problem does not change. Round 7 is one 24-hour round on the same target, in `Discovery` mode, with the admission test overridden in writing.

**What Round 7 is.** A search for one new idea, run as a tournament of ideas. Rounds 4 to 6 built verified mathematics around the problem. This round builds nothing until an idea has survived every test in §5.

**Expectation, stated once.** No known method reaches this target, and the round will most likely end without one. It is designed so that a real idea within reach of these models is not missed, and so that a negative result is complete, cheap and never repeated.

## 2. Where the problem stands

| Statement | Status | How |
|---|---|---|
| $\pi$ is transcendental | proved | Lindemann |
| For every $n$, ${}^n\pi$ and ${}^{n+1}\pi$ are not both integers | proved | algebra: two integer values would make $\pi$ algebraic |
| ${}^2\pi \notin \mathbb{Z}$ and ${}^3\pi \notin \mathbb{Z}$ | proved | by computing digits (2 and 19 digits before the point) |
| ${}^4\pi$ has 666,262,452,970,848,504 digits before the point | proved | Round 2 |
| The target follows from Schanuel's conjecture at the one tuple built from the $\pi$ tower, plus the linear independence of $1, \pi, {}^2\pi, {}^3\pi$ | proved, kernel-checked | Round 2 |
| None of the named conjectures tested implies the target: algebraic independence of logarithms, the four, five and six exponentials statements in their strong forms, and the structural rank conjecture all hold in models where the fourth tower of $\pi$ is an integer | proved, kernel-checked | Rounds 3 to 6 |
| The target itself | **open** | |

Three facts frame the round.

1. **There are only two kinds of proof.** A computation that reaches the units digit, or an argument that uses an exact property of $\pi$. For every integer $N$ in range there is a real number $t_N$ with ${}^4 t_N = N$, and one of them agrees with $\pi$ to more than $6.6 \times 10^{17}$ digits. Any argument that works to finite precision works for that number too.
2. **The computation exists but is out of reach.** If the target is true, computing ${}^4\pi$ to about $2.2 \times 10^{18}$ bits proves it. That is roughly two thousand times the record for digits of $\pi$ noted in the Round 3 sweep ($3.14 \times 10^{14}$ digits), and needs hundreds of petabytes for a single operand.
3. **The structural frontier for base $\pi$ is at height 1.** Nothing digit-free is known about any single tower ${}^n\pi$ with $n \ge 2$: not even that $\pi^\pi$ is not an integer. Numerics carry us to height 3. The target is at height 4.

## 3. Crux

**The crux is one statement:** an argument, valid in the complex numbers, that excludes the single relation

$${}^3\pi \cdot \log\pi = \log N \qquad (N \in \mathbb{Z}),$$

and that fails in every barrier model and at every super-root $t_N$.

In the language of Schanuel's conjecture it is a zero-defect statement at the tuple $(i\pi,\ \log\pi,\ \pi\log\pi,\ \pi^\pi\log\pi,\ {}^3\pi\log\pi)$. Round 7 attacks this and nothing downstream of it.

## 4. Equivalent forms of the target

Each form suggests different tools. All are the same statement.

| # | Form |
|---|---|
| F1 | No integer $N$ satisfies $\pi^{\pi^{\pi^\pi}} = N$. |
| F2 | **Kernel.** $\exp(2\pi i \cdot {}^4\pi) \ne 1$. |
| F3 | **Super-root.** $\pi \ne t_N$ for every integer $N$, where $t_N > 1$ is the unique real solution of ${}^4 x = N$. |
| F4 | **Logarithm.** ${}^3\pi \cdot \log\pi$ is not the logarithm of a positive integer. |
| F5 | **Two bits.** Put $x = {}^3\pi \cdot \log_2\pi$, $n = \lfloor x \rfloor \approx 2.2 \times 10^{18}$ and $f = x - n$. The binary expansion of $2^f \in [1, 2)$ does not terminate within $n$ places. |
| F6 | **One point, all derivatives.** If ${}^4\pi = N$, the six functions $x,\ \log x,\ e^{ix},\ x^x,\ {}^3x,\ {}^4x$ (algebraically independent as functions, by the usual growth argument) have every derivative at $x = \pi$ in the field $\mathbb{Q}(i, \pi, \log\pi, \pi^\pi, {}^3\pi)$, of transcendence degree at most 4. |
| F7 | **Trees.** With $s = \log x$, ${}^4x = T_4(s)/s$, where $T_4(s) = \sum_m t_m\, s^m/m!$ and $t_m$ counts labelled rooted trees on $m$ nodes of height at most 4. The towers are entire functions of $s$ with integer coefficients of this kind, and $s = 0$, that is $x = 1$, is their arithmetic point. |
| F8 | **Decision problem.** The target is semi-decidable: if it is true, a finite computation proves it. The open question is whether any proof is shorter than that computation. |

## 5. What any proof must use

An idea is admissible only if it passes all six tests. The first four come from the barriers proved in Rounds 3 to 6.

| # | Test | Reason |
|---|---|---|
| A1 | It uses the analysis of the complex numbers: an estimate, a limit, a size. Field operations and $\exp$ as an abstract homomorphism are not enough. | Countable exponential fields satisfy every such algebraic statement, up to Schanuel with defect 1, and contain a $\pi$ whose fourth tower is an integer. |
| A2 | It uses an exact property of $\pi$ that the super-roots $t_N$ lack, at full precision. In practice this means $e^{i\pi} = -1$ or an equivalent exact characterisation. | The ordered real-closed models and the super-roots satisfy everything else. |
| A3 | It does not need the tower functions to be of finite order, to satisfy linear differential equations, or to satisfy Mahler-type functional equations. | They are of infinite order; counts that ignore growth predict contradictions that do not exist. |
| A4 | It is not an argument inside a commutative algebraic group $\mathbb{G}_a^{d_0} \times \mathbb{G}_m^{d_1}$ with algebraic tangent data. | Proved insufficient in every dimension without a zero-defect input. |
| A5 | **Negative controls.** Run on base 2 and base 3, where ${}^4 2 = 65536$ and ${}^4 3 = 3^{3^{27}}$ are integers, it must not conclude non-integrality. Run at a super-root $t_N$ it must fail. | An argument that proves a false statement is wrong. |
| A6 | **Positive controls.** Transplanted to ${}^3\pi$, or to ${}^4 e$ (about 1.7 million digits, computable), it must agree with the known digits. | An argument that contradicts known digits is wrong. |

## 6. Stop-list

Nothing on this list is worked on in Round 7. An idea close to an entry must say which entry, and what is different.

**Proved barren (kernel-checked barriers).**

1. Exponential-field algebra: any statement true in all exponential fields with Schanuel defect at most 1, including Lindemann–Weierstrass, Baker's theorem, algebraic independence of logarithms, and the four, five and six exponentials statements in their strong forms.
2. The structural rank conjecture and every named rank conjecture of that family: they hold inside the barrier models.
3. Ordered real-closed exponential fields with integer parts, convexity of $\exp$, conjugation and a cyclic kernel, without control at the scale of the derivative.
4. Homomorphisms into $\mathbb{G}_a^{d_0} \times \mathbb{G}_m^{d_1}$ with algebraic tangent data, in every dimension.
5. Galois-conjugate branches of a rational base: the defect stays 1.
6. Linear differential equations and Mahler-type functional equations for $z^z$ and iterated exponentials.

**Examined and dead (written analyses, not kernel-checked).**

7. Auxiliary polynomials in $z, \log z, e^{iz}, z^z, {}^3z, {}^4z$ with all derivatives at $z = \pi$ and Philippon's criterion: the Schwarz lemma gains $o(T\log T)$ against a cost of $T\log T$; multiplicity estimates are not the obstacle.
8. The same in several variables at $(\pi, \dots, \pi)$: more conditions for the same gain.
9. Two-variable interpolation determinants, $\bar\partial$ estimates and Arakelov slopes on product grids: all fall short of the needed exponent.
10. Laurent interpolation determinants on coupled tower lattices: growth exponent below 2 for every rank.
11. Point counting on definable curves (Pila–Wilkie): one hypothetical point cannot be excluded, and there is no Galois orbit to multiply it.
12. Padé, hypergeometric and matrix-field constructions for $\pi$-related constants: they do not reach towers.
13. Linear forms in logarithms, $abc$ and $p$-adic logarithms: the coefficient that appears is transcendental.
14. Direct computation with fewer than about $2.2 \times 10^{18}$ bits.

## 7. Lenses: where this round looks

Each lens is a different kind of proof. A lens is closed only by a written kill.

What is new and what is not:

- **L2, L3, L4 and L7** do not appear anywhere in the documents of Rounds 1 to 6.
- **L5:** the arithmetic point $x = 1$ and its integer derivatives were found in the Round 5 audit of auxiliary polynomials in the tower functions, which used them as a true negative. Only the tree form is new. Start from that audit.
- **L6:** continued fractions were computed in Rounds 2 and 6, as numerics. Using expansions as a proof is new.
- **L1** extends the Round 3 cost analysis to the question of proof length.
- **L8** asks Round 6's question from the other side: theorems about the complex field, not mechanisms.
- **L11** starts from the same Round 5 audit, which left one architecture untested.

| Lens | The object that would have to exist | First test |
|---|---|---|
| **L1. Computation and proof length** (F5, F8) | A way to decide whether $\exp(\theta)$ is an integer without holding about $2.2 \times 10^{18}$ bits, or an exact cost model for the brute-force proof. | State precisely which bits of $\pi$ the answer depends on. Benchmark the method on ${}^4 e$. |
| **L2. Integer companion** | An integer-valued arithmetic quantity $A$ with $A - {}^4\pi$ explicitly small and non-zero. This is how $e^{\pi\sqrt{163}}$ and powers of Pisot numbers are shown not to be integers without computing digits. | Catalogue every known mechanism of this type and the structure each needs. |
| **L3. Integer-valued functions** | A growth theorem of Pólya or Gelfond type that the hypothesis violates. If ${}^4\pi = N$, then $z \mapsto \pi^z$ maps $\mathbb{N} + {}^3\pi\,\mathbb{N}$ into $\mathbb{Z}[\pi]$. | Compare exponential type with the density of the special points. |
| **L4. Iteration theory** | An invariant of the map $y \mapsto \pi^y$ (Schröder, Abel, Kneser) that constrains which orbit points can be integers. | Write ${}^n\pi$ as an analytic function of the height $n$ and ask what is known about its values. |
| **L5. Trees and the arithmetic point** (F7) | A use of the integer coefficients at $x = 1$: congruences, a second arithmetic point shared with $e^{ix}$, or a normalisation without factorial denominators. | Compute the coefficient sequences and their arithmetic; look for a base point where both the towers and $e^{ix}$ are arithmetic. |
| **L6. Expansions** | A property of digits, base-$\pi$ expansions or continued fractions that forces the expansion in F5 not to terminate. | State what is provable about such expansions for any explicit transcendental number. |
| **L7. Zero recognition** | An unconditional zero test for a class of exponential-logarithmic constants that contains ${}^4\pi - N$. The general test is known only under Schanuel's conjecture. | Find the largest class with an unconditional test. |
| **L8. What the complex field has and the models lack** | A property provable for the complex exponential field, false in every barrier model, and strong enough for the crux. | List the unconditional theorems about the complex exponential field and test each in the barrier models. |
| **L9. Neighbour morphing** | The exact boundary between solvable and unsolvable neighbours: change base, height, target set or field one step at a time. | Build the table: which neighbours are settled, by which theorem or computation, and which single change breaks each proof. |
| **L10. Hypothesis mining** | A consequence of ${}^4\pi = N$ that contradicts a theorem whose proof uses analysis. | Derive everything the hypothesis gives: fields, identities, derivatives, special values. |
| **L11. Inside the toolbox, with a named new ingredient** | An auxiliary construction that escapes stop-list entries 7 to 10 for a stated reason. One open item: construct at the arithmetic point of the towers ($x = 1$) and evaluate at $\log\pi$, as in Nesterenko's method. | Redo the count with factorial denominators honestly. |
| **L12. Wild card** | Anything else. An analogy from another field counts if it produces a first lemma. | The first lemma. |

## 8. Deliverables

| ID | Deliverable | Bearing |
|---|---|---|
| R7.1 | **Crux brief and graveyard.** The target in the forms of §4, the tests of §5, and every dead mechanism of Rounds 3 to 6 with the reason it died. | `tool` (used by R7.2) |
| R7.2 | **A written result from every lens:** idea cards with verdicts, or a written kill of the lens. | `crux` |
| R7.3 | **Survivor dossiers.** At most 3. For each: the first lemma proved or refuted. | `crux`; `step` only with a kernel-checked implication chain to the target |
| R7.4 | **Neighbour table** (lens L9). | `none` (the round's one side-quest) |
| R7.5 | **The target.** | `open`; `new mathematics` if ever claimed, with outside review first |

**What moves the distance.** Only a kernel-checked weakening of the Round 2 reduction, or the target itself.

**What a survivor is.** A card that passes A1 to A6 and whose first lemma is proved. The first lemma must be the separating step: a statement that is false at a named decoy. "Proved" means kernel-checked or a certified computation, not prose.

**A survivor does not move the distance.** It is reported as a mechanism, and it is grounds for one thing: asking the owner for one more round, after an outside reader has seen it. The graveyard and the neighbour table are by-products and are reported as such.

## 9. Sources

Checked on 2026-11-29 against the project's own reports for Rounds 2 to 6. Standard references below are cited from the literature and are fetched and confirmed in Phase 0 before any card relies on them.

- S. Lang, *Introduction to Transcendental Numbers*, 1966 (Schanuel's conjecture).
- M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, 2000.
- Yu. V. Nesterenko, "Modular functions and transcendence questions", 1996.
- P. Philippon, "Critères pour l'indépendance algébrique", 1986.
- G. Pólya, "Über ganzwertige ganze Funktionen", 1915.
- H. Kneser, "Reelle analytische Lösungen der Gleichung $\varphi(\varphi(x)) = e^x$", 1950.
- D. Richardson, "How to recognize zero", 1997.
- A. Macintyre and A. Wilkie, "On the decidability of the real exponential field", 1996.
- B. Zilber, "Pseudo-exponentiation on algebraically closed fields of characteristic zero", 2005.
- J. Pila and A. Wilkie, "The rational points of a definable set", 2006.
- M. Kontsevich and D. Zagier, "Periods", 2001.

# PART II — MULTI-MODEL SEARCH PIPELINE & EXECUTION INSTRUCTIONS

## 10. Mode and models

- **Mode:** `Discovery`. The admission memo is `pitower/ADMISSION.md` (owner override).
- **Rule (owner, 2026-11-29):** use the strongest model that makes sense for each step. When its quota runs out, the next available model in the owner's ranking takes the step. The ranking is in `CLAUDE.md` §6.
- **No library work.** No module is added to `Verified/` unless it is the first lemma of a survivor.

| Step | First choice | Then | Why |
|---|---|---|---|
| Lenses L2, L3, L4, L7, L8 and L11 | Claude Fable 5.2 (`xhigh`) | Gemini 4 Neon, then Claude Opus 5.5 | Abstract reasoning and frontier mathematics |
| Lenses L1, L5, L6, L9, L10 and L12 | Neon (`xhigh`) | Opus, then Gemini 4 Carbon | Applied mathematics, long-context logic, competition mathematics. Two families generate, blind to each other |
| First breaker of a card | The strongest model of the other family: Neon for Fable's cards, Fable for Neon's cards | Opus for Gemini cards, Carbon for Claude cards | The author never judges |
| Second breaker of a card left `ALIVE` or `WOUNDED` | The strongest model that has not touched the card | | Two breakers before a card is called alive |
| Deepening live cards; the first lemma in Lean | Fable | Neon | The crux; formal proofs. If Fable wrote the card, Neon attacks the same lemma |
| Review of the crux brief | Fable | Opus | The brief steers every thinker; its author does not review it |
| Coordination: dispatch, collect, log | Neon | Carbon | Long context. Strength in mathematics does not help here |
| Phase 0: crux brief and graveyard | Neon writes; Gemini 4 Argon fetches sources and writes log entries | Carbon | Reading about thirty documents is long-context work |
| Numerics, the controls at bases 2 and 3, the ${}^4 e$ benchmark | Opus (`max`) | Carbon | Code |
| Calibration cases for the breakers | Carbon (`high`) | Opus | Prepared by a model that is not a first breaker |
| Generation B | As generation A, with the lenses swapped between the two families | | Rotation |
| Case for stopping | Opus and Carbon, each in a fresh context | | Neither coordinated the round nor owned the crux |
| Round report and owner brief | Opus assembles; Neon reviews | Carbon | |

- **Fallback.** A result produced by a fallback model is marked as such. The cross-family rule still holds under fallback: the breaker is the strongest available model of the other family. If no model of the other family is available, a fresh-context model that has not seen the author's reasoning breaks the card, and the verdict is marked single-family.
- **When fallback starts.** A model's quota has run out when the provider returns a quota error for it. Nobody predicts this in advance.
- **Quota is reported.** At both checkpoints the coordinator states what the provider shows about each model's remaining quota, or "unknown". It does not estimate.
- **One fresh-context session per lens.** A thinker is one session with one lens and the crux brief, nothing else. A model that has six lenses runs six separate sessions. No session sees another session's cards in generation A, including sessions of the same model.
- **Argon does no hard mathematics.**

## 11. Schedule and budget

| Hours | Phase | Output | Share of compute |
|---|---|---|---|
| 0 to 2 | **Phase 0. Brief.** Write R7.1 from the reports of Rounds 3 to 6. Extend the obstruction log, which stopped at Round 3. Fetch the sources of §9. Calibrate the breakers (§13). | `ROUND7_CRUX_BRIEF.md`; new log entries | 8% |
| 2 to 8 | **Phase A. Generation.** One fresh-context session per lens, blind to the others. | From every lens: cards, or a written kill of the lens | 30% |
| 8 to 11 | **Phase B. Breaking.** Every card gets a verdict. | Verdicts | 17% |
| 11 | **Checkpoint 1.** | Which cards go deeper. Each card is ranked by the strongest available model that did not write it. The coordinator reports the remaining quota | |
| 11 to 17 | **Phase C. Deepening and generation B.** First lemmas of live cards. In parallel a second generation: recombine wounded cards, and ask of each dead card what would have to change for it to live. | Lemma results; new cards | 30% |
| 17 to 20 | **Phase D. Breaking B.** | Verdicts | 8% |
| 20 | **Checkpoint 2.** No live card: nothing is formalised. The coordinator reports the remaining quota. | | |
| 20 to 22 | **Phase E.** Formalise the first lemma of any survivor. Otherwise finish the neighbour table. | Dossiers or table | 5% |
| 22 to 24 | **Round end.** | Report, case for stopping, owner brief | 2% |

The neighbour table (R7.4) is the only side-quest. Its cap is 10% of the round.

## 12. The idea card

One page. All eight fields are required.

1. **Lens and claim**, in one line.
2. **The object that must exist.**
3. **Why it is not on the stop-list.** Name the closest entries and the difference.
4. **Lock check.** (a) The property of the complex numbers it uses that the countable exponential-field models lack. (b) The exact property of $\pi$ it uses that the super-roots lack. (c) Why growth does not block it. (d) Why it is not an algebraic-group argument.
5. **Controls.** What the same argument says for base 2 and base 3, at a super-root, and at one computable neighbour.
6. **First lemma: the separating step.** A statement that is false at a named decoy (the card says which super-root or which barrier model) and can be tested within an hour, and how. A lemma that is also true at the decoys is not a first lemma.
7. **If the lemma holds:** the next two steps to the target.
8. **Weakest point,** in the author's own words.

A lens may end with a kill instead of a card: a written argument that the object of that lens cannot exist.

## 13. Breaking

- **Tests, in order:** stop-list match; A1 to A4; controls A5 and A6; whether the first lemma really fails at the decoy it names; a count of conditions against gains where the idea is quantitative; the 60-second falsification of the first lemma.
- **Use what Rounds 3 to 6 built.** A statement that can be written in the language of exponential fields is tested in the barrier models first. The red-team filter supplies the super-root decoys.
- **Verdicts:** `KILLED` (which test, with the counterexample or the count), `WOUNDED` (what is missing), `ALIVE` (passed every test; status of the first lemma).
- **Two breakers for `ALIVE`.** A card is `ALIVE` only after a second breaker has tried it: the strongest model that has not touched the card.
- **Appeals.** The author may appeal a `KILLED` verdict once, in writing. The appeal is decided by the strongest model that wrote neither the card nor the verdict.
- **Calibration, in Phase 0.** Before judging new cards, each breaker gets disguised cases: three dead mechanisms from the stop-list, each restated in the vocabulary of a different lens, and one correct classical argument in two copies, one intact and one with a single planted error. It must kill the three, pass the intact copy and find the planted error. A breaker that fails is not used.

## 14. Ways of producing ideas

1. **One lens each, then rotate.** In generation B every thinker takes a lens it did not have, including the one it rates lowest.
2. **Inversion.** Assume the integer $N$ exists and describe it. Look for the most surprising consequence.
3. **Morphing.** Change one feature of the problem at a time and watch where proofs appear and disappear (L9).
4. **Transfer.** Ask where the missing ingredient is already a theorem and what made it provable there.
5. **Recombination.** Cross two wounded cards from different lenses.
6. **Resurrection.** For each dead card, state the smallest change that would make it live.

## 15. Round end, gates and merge

- **Report:** `pitower/curriculum_memory/ROUND7_DISCOVERY_REPORT.md`, opening with the distance before and after, followed by `Ideas tried` (every card with its verdict) and `Case for stopping` (written by models that neither coordinated the round nor owned the crux).
- **Outcome:** `PARK`, unless the distance moved or the owner extends by one round in writing. Every dead card goes into the obstruction log.
- **Claims:** a live mechanism is reported as a mechanism, not as a result. Nothing is called `new mathematics` before someone outside the repository has read it.
- **Branch and PR:** `pitower/round-7` from `main`, with a draft PR opened in Phase 0. Gates and merge follow `CLAUDE.md` §4 and §5.
- **No new freeze.** The target is already frozen. A staged freeze is cut only if a survivor's first lemma is to be formalised.
- **Part I is pinned.** Its hash is recorded in `pitower/ADMISSION.md`. A change to Part I during the round needs the owner's written approval and a new hash.
- **Reading for L5 and L11:** `pitower/curriculum_memory/WAVE3_HANKEL_AND_ITERATED_EXP_AUDIT.md` §4.

## 16. File ownership

| Owner | Paths |
|---|---|
| Coordinator | `pitower/curriculum_memory/ROUND7_CRUX_BRIEF.md`, `pitower/curriculum_memory/ROUND7_DISCOVERY_REPORT.md`, `pitower/curriculum_memory/round7_ideas/INDEX.md`, `pitower/curriculum_memory/obstruction_log.jsonl` |
| Each thinker | `pitower/curriculum_memory/round7_ideas/<lens>/` |
| Each breaker | `pitower/curriculum_memory/round7_ideas/verdicts/` |
| Lean checks | `pitower/formal_lean/PiTower/Staging/` only |
