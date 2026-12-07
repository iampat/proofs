# Round 9, Move 2: revision log for the outside-reader statement

- **Written by:** Claude Fable 5.2 (strategist), 2026-12-07, 04:54Z to 05:15Z by `date -u`.
- **Output:** `statement_v2.md` in this folder. `statement.md` is unchanged.
- **Inputs:** `statement.md` and `report.md` (this folder); `../referee/report.md` (Claude Opus 5.5, `REVISE`, edits E1 to E12); `../referee_neon/report.md` (Gemini 4 Neon, `REVISE`, edits 1 to 10); `round9/fable/move2_decision.md` §3 and §4; the two Lean statements named below (read only).
- **Evidence class:** every mathematical statement in this log is `LLM-audited (unrefereed)` unless it names a Lean declaration.
- **Distance:** unchanged. It is the Round 2 reduction.

## Main changes

1. **The wrong claim is gone.** §1 no longer says $\mathbb{Q}(V_4 \cup e^{V_4}) \subseteq \mathbb{Q}(i, \pi, \ell, v, u)$. It says "algebraic over $\mathbb{Q}(\pi, \ell, v, u)$", under the language-model mark.
2. **The kernel mark covers only what Lean states.** §1 has two paragraphs: the implication in the tuple form of the Lean theorem (kernel mark), then the $\delta$ form (language-model mark). The same split is applied to the comparison model in §2.
3. **Q is presented as Bays and Kirby's remark.** §3 is titled "The remark of [BK, §9.2] at the tower base", the label is "Statement Q", and Question 2 no longer asks whether it is known.
4. **The three questions exclude their trivial answers.** Q1 has the hypothesis $\delta \le -1$ built in. Q2 asks about $\mathbb{M}(F_N)$ for every $N$, or for the two integers adjacent to ${}^4\pi$. Q3 asks for one named $z$.
5. **One unsupported claim is cut:** "the fixed-point sentence fails in $K$". The Lean statement does not say that $K$ is a free completion.

## Length

By one counter (each inline formula one word, text before the references): `statement.md` 1,060 words, `statement_v2.md` 1,301 words, so 23% longer. The Stage 2 report counted 995 for `statement.md` with a different tokenizer. By its page estimate, v2 is about 1.85 pages before the references and about 2.2 to 2.3 with them. No renderer is installed, so this is an estimate. If the coordinator needs a strict two pages, cut in this order: the last two sentences of §2 (height 2, and the theorem excluding $\delta = -1$; then drop [Wal]); the last sentence of §3; the bracket of sources in Q1.

## Edits of the Opus referee

| Edit | What it asks | Ruling |
|---|---|---|
| E1 | §1: replace the inclusion by "algebraic over $\mathbb{Q}(\pi, \ell, v, u)$"; recheck the Lean statement | **Accepted.** Lean statement re-read (below); the kernel mark now sits on the implication alone. |
| E2 | Notation: "exponential field" means a full one (ELA-field) | **Accepted**, with the term attributed to [BK, §9.1], where both referees place it, and not to Zilber. |
| E3 | Say before Q that it is the instance at $F_N$ of the closing remark of [BK, §9.2] | **Accepted** and taken further (main change 3). |
| E4 | (c): cite [BK, Theorem 8.2, axiom 4]; $W$ over $\mathbb{C}$, $a$ from $\mathbb{C}$ | **Accepted.** |
| E5 (optional) | Add: the basis hypothesis says only that $\overline{\mathbb{Q}}V$ has dimension at least 2 | **Rejected.** Superseded by Neon 10: the hypothesis is now "a $\mathbb{Q}$-basis linearly independent over $\overline{\mathbb{Q}}$", checked here at the four instances. |
| E6 | "Free completion in the sense of Kirby", cite Kirby 2013; "subspaces of dimension at most 4" | **Rejected, both parts.** The Lean statement does not say $K$ is a free completion and no one opened Kirby 2013; the sentence that needed it is cut. "Tuples of length at most 4" is the form the kernel checked, so it stays. |
| E7 | §4: "a property of $\pi$ that $t_N$ lacks; in $L$, that is (E1)" | **Accepted.** |
| E8 | §4: delete the clause on the rates on the real and imaginary axes; add no countermodel | **Accepted** (deleted). |
| E9 | Cite the folklore (Lang 1966, Waldschmidt 2004); give a source or say "our remark" for "${}^4\pi \in \mathbb{Z}$ is open" and "$\pi^\pi$ is not known to be irrational" | **Accepted in part.** [Wal] is cited for $\log\pi$. Lang 1966 is not added: no one opened it. The two unsourced statements read "as far as we know". |
| E10 | Q2: "$\mathbb{M}(F_N)$ for some $N \ge 2$", or a wording that names Hermite | **Rejected in the first wording**, which still has a trivial yes: a numerical estimate separates $\mathbb{C}$ from $\mathbb{M}(F_2)$. Neon 3 is used. The Hermite note is kept as the "not meant" bracket. |
| E11 (optional) | Q1: a sentence naming Gelfond, Brownawell and Waldschmidt | **Rejected as worded.** It names three sources that no one opened. Its content is in the rewritten Q1 and its bracket. |
| E12 | Define "the algebraic part" as $\mathrm{span}_\mathbb{Q}(i\pi_0, u_0\ell_0)$ | **Accepted.** The phrase is replaced by the two formulas for the principal values. |

## Edits of the Neon referee

| Edit | What it asks | Ruling |
|---|---|---|
| 1 (required) | Line 9: the wrong inclusion; recheck Lean; justify $\dim V_4 = 5$; say that the linear independence of $1, \pi, v, u$ is open | **Accepted.** "Neither is known" is added. The one-clause justification of the dimension was cut for length. |
| 2 (required) | Q3: one explicitly given $z$, not a disjunction; write $\delta = 0$; state Nesterenko's family | **Accepted.** Both Lindemann–Weierstrass sets are named in the question as what is not asked. |
| 3 (required) | Q2: every base, or a model that no proved theorem or bound excludes | **Accepted:** "for every integer $N \ge 2$, or at least for both $N = \lfloor {}^4\pi \rfloor$ and $N = \lceil {}^4\pi \rceil$". Tested below. |
| 4 (required) | Q1: earlier relations must force $\delta < 0$; clarify the point; say whether functional settings count | **Accepted.** Q1 now asks for a theorem that derives $\delta(V) \le -2$ from $\delta(V) \le -1$. The example $e^{\log 2} = 2$ no longer meets the hypothesis, and Ax's theorem is named as not what is asked. |
| 5 (required) | Comparison model: integer $N$, $i_K$, and either "free completion" or "$E(z) \ne z$" among its properties | **Accepted by removal.** Integer $N$ and $i_K^2 = -1$ are added (both are in the Lean statement). The Lean statement supports neither option, so the claim "fails in $K$" is cut. |
| 6 (recommended) | $F_N$: integer $N$, underlying field, $i$, division sequences, $\Gamma$-field, uniqueness over $F_N$ | **Accepted in part:** integer $N$, field $\mathbb{Q}(D \cup E(D))$, "division sequences", "unique up to isomorphism over $F_N$". Cut for length: $i = E(i\pi_0/2)$, "type (EXP)", the remark that the choice of sequences does not matter. |
| 7 (recommended) | Q: $N \in \mathbb{Z}$, $V \subseteq \mathbb{C}$, $n \ge 1$, $W$ over $\mathbb{C}$, $a$ from $\mathbb{C}$, the meaning of independence; "specialising [BK]" | **Accepted**, except the words "additively and multiplicatively" (cut for length; the axiom is cited). |
| 8 (recommended) | Sketch: countable base; define $Q$; submodularity; cite the closedness results | **Accepted in part:** "over a countable base", $Q$ defined, one clause of submodularity, "every case of that closedness" in place of "that we checked". No closedness paper is cited: none was opened here. |
| 9 (recommended) | §4: a bound on $\lvert t_N - \pi\rvert$; temper the conclusions; holomorphic homomorphisms; drop or justify the clause on the two axes | **Accepted, with "drop".** The bound reads $10^{-6.6 \times 10^{17}}$ and is marked a floating-point estimate. |
| 10 (minor) | Title; real logarithm; local convention; $\mathbb{C}_{\exp}$; (B$_N$); "false at the tuple"; a $\overline{\mathbb{Q}}$-independent basis; André beside [Beu] | **Accepted except André** (opened by no one, not needed). The change from "integer" to "algebraic" at height 2 is covered by the words "the analogue of (B)". |

## Where the referees disagree

- **E8 against Neon 9.** Opus: delete the clause, add no countermodel. Neon: delete it, or justify it with $x + iy \mapsto e^{x + i\gamma y}$. Ruling: delete. That map is in the round's definitions ($E_b$) and none of the three questions needs it.
- **E10 against Neon 3.** Ruling: Neon 3, for the reason in row E10.
- **E5 against Neon 10.** Ruling: Neon 10. E5's bracket then has nothing to attach to.

## Other objections acted on, and cuts no referee asked for

- Opus, Task 4 item 6 (what the kernel mark means): the preamble defines both marks. Item 7: §4 is titled "Two analytic remarks".
- Neon, line 35 (the model "cannot express" analysis is loose): now "has no order or topology, so it does not test statements of analysis".
- Neon, Task 4: "defect-0" is now $\delta = 0$; "coherent systems of roots" is now "division sequences".
- Cut for length: the example of a non-principal root ($N = 4$); the positive control ([BK, Theorem 1.4]) and with it the reference to Zilber 2005; the sentence on the fixed point (main change 5).

## What the two kernel marks now cover

Both statements were read in the source files. Nothing was run.

- **§1.** `MinimalHypotheses.linIndep_tet3_and_step5_implies_not_int_tet4` (`pitower/formal_lean/PiTower/Verified/MinimalHypotheses.lean`, line 247).
  - Hypotheses: `LinearIndependent ℚ` of the four-element family `1, π, tetration π 2, tetration π 3` (written with Lean's vector notation in the file), and `SchanuelAtPiTower 4`. The second unfolds (`ConditionalReductions.lean` line 108, `SchanuelImpliesTet4.lean` line 43) to: if the tuple $(i\pi, \log\pi, \pi\log\pi, \pi^\pi\log\pi, {}^3\pi\log\pi)$ is $\mathbb{Q}$-linearly independent, then the field generated over $\mathbb{Q}$ by these five numbers and their five exponentials has transcendence degree at least 5.
  - Conclusion: `¬ ∃ N : ℤ, tetration π 4 = N`.
  - The theorem mentions no span, no $\delta$, and no "algebraic over". A separate lemma, `schanuelField_le_adjoin_I_piTowerFamily`, gives an inclusion for the ten generators only; the draft's sentence stated it for the span.
- **§2.** `lock1_t42_kills_lattice_without_pureRelativeStep` (`Round8Tet4WeakeningChain.lean`, statement at lines 1826 to 1844), with `ExpFieldSchanuelLe` (line 97) and `SatisfiesSchanuelDefectSubspace` (`BarrierSchanuelDefectAndEulerGs.lean`, line 111).
  - Every property in the v2 paragraph is a conjunct of the statement. The bound $\delta \ge -1$ is stated there with the transcendence degree over $\overline{\mathbb{Q}}$; v2 says so.
  - Not in the statement, and under the language-model mark in v2: the algebraic independence of $\pi_K, \ell_K, v_K, u_K$ and the ideal.

## Q2 against the trivial separators

| Separator (source) | Why it does not answer the v2 wording |
|---|---|
| Hermite, "$E(1)$ is transcendental" (both referees) | Holds in $\mathbb{M}(F_N)$ for every $N$: the span $\mathbb{Q}$ does not contain $D$, so $\delta \ge 0$ there. |
| Nesterenko, $\pi$ and $e^\pi$ independent (Neon) | Holds in $\mathbb{M}(F_N)$: $\mathrm{span}(i\pi_0, \pi_0)$ does not contain $D$. |
| $e \ne \pi$ against $\mathbb{B}_{4x^2+y^2}$ (Neon) | Holds in $\mathbb{M}(F_N)$: $\mathrm{span}(1, i\pi_0)$ does not contain $D$. |
| ${}^4\pi \ne 2$ (Neon) | False only in $\mathbb{M}(F_2)$; true in $\mathbb{M}(F_N)$ for the two integers adjacent to ${}^4\pi$. |

## For the coordinator (no file other than the two named was edited)

- **Origin of the wrong inclusion:** the Stage 2 draft. Its claim-table row 2 put the kernel mark on a paragraph that also held the worker's own derivation. The Move 1 definitions file says "algebraic over" at the matching place (one grep; I did not audit other files).
- **My decision §2.3 is out of date on one line.** It says the converse use of uniqueness was not found in the record. The closing paragraph of [BK, §9.2] states it in words (Opus referee, source opened). Any ledger or log line should call Q "a specialisation of the closing remark of Bays–Kirby §9.2", not a result of this round.
- The obstruction-log line of decision §4 stands as written.

## Checks run

- Read in full: `statement.md`, `report.md`, both referee reports, `move2_decision.md`, `fable/scratch/move2_definitions.md`. Read in part: the tops of the two Stage 1 reports, the tail of `round9/INDEX.md`, the Lean statements above.
- Hand checks:
  - the four instances of the $\overline{\mathbb{Q}}$-independent basis ($V_4$, height 2, $\mathbb{Q} + \mathbb{Q}i\pi$, $\mathbb{Q}i\pi + \mathbb{Q}\ell$);
  - (B$_N$) is $\delta(V_4) \le -2$ when $\dim V_4 = 5$;
  - both Lindemann–Weierstrass counts named in Q3;
  - (E1) to (E3) for $e^{\alpha z}$;
  - the independence of $\pi_K, \ell_K, v_K, u_K$ from the inequality at the 4-tuple;
  - the table above.
- Python floats in the session scratchpad: $\log_{10}{}^4\pi \approx 6.6626 \times 10^{17}$; $\frac{d}{dt}\log{}^4t$ at $\pi$ is about $1.56 \times 10^{20}$. Not a certified computation.
- Crossref metadata for [Ax] and [Wal] (generic client string, no personal data): title, journal, volume and first page match.
- Text rules on `statement_v2.md`, by grep: no exclamation mark; none of the repository words of the Stage 2 list, with "referee" and "revis" added; no file path, address or URL; "est" words are only "at most", "at least", "request", "rest" and "test". The same grep on this log finds no exclamation mark.
- `find -newer` against a scratchpad marker made at 04:54Z, rerun after the last edit of this log: it lists exactly `statement_v2.md` and `revision_log.md` in this folder, and no other file of the repository.

## Checks not run

- No Lean, no gate, no git command, no subagent.
- I did not open [BK]. Every claim about it rests on the four worker readings (two Stage 1 reports, two referees).
- I opened no full text of [Ax], [Wal], [Nes], [Sch], [Beu], [Phi] or [AF]. The last page of [Ax] (268) is from the Neon report and recall; Crossref returned the first page.
- "No theorem answers Q1 or Q3" rests on the referees' web searches, without MathSciNet or zbMATH. It means "none found".
- Two claims that v2 states and I did not re-derive: "$\delta \ge 0$ on proper subspaces of $D$" (Neon report, rank computations; sketched in the Opus report, row 2.6) and "a unique real $t_N$" (Neon report, monotonicity of ${}^4t$ on $[1, \infty)$).
- No fresh reader has read `statement_v2.md`. The page count is an estimate.

## Re-assessment of the round against the stop rule (decision §4)

**The search part of the move is dead.** (1) `quantifier`: Q stands with a correction, and there is no find. (2) `breaker`: no claim is `KILLED`. (3) Referees: no theorem answers a question as intended. The theorems that answer the literal wordings were tested as finds, as the referee's kill rule requires, and none bears: the four separators of the table above hold in $\mathbb{M}(F_N)$ at the integers that matter; Lindemann–Weierstrass gives the equality of Q3 only for an unnamed member of a finite set, and the tower is one tuple; Ax's theorem says nothing at a constant point.

**The four conditions for asking the owner for another round.**

1. A find that survives the breaker and the transplant tests: **none**.
2. A written reply from an outside reader: **none**. The statement has not been sent, and the two referees are models working inside the project. This item can still occur only if the owner sends the statement; waiting costs no compute.
3. A failure of the derivation of Q: **none**. Four readings in two model families confirm it, and it is Bays and Kirby's own remark: a closure, not movement, and not new.
4. A dated primary source for a new $\delta = 0$ theorem at a transcendental exponent outside the modular family: **none found** (web searches only).

**Answer.** None of items 1 to 4 holds. This move gives no ground for the request. What follows is the owner's decision; this file makes no recommendation on it.
