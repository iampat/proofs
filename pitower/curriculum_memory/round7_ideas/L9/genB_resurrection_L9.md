# Lens L9 (neighbour morphing), Generation B: audit of the neighbour table and of the kill, and resurrection attempts

- **Deliverable:** `R7.2`, lens L9, Generation B (rotation, morphing, resurrection; `pitower/purposes_round7.md` Section 14, items 1, 3 and 6), with errata for `R7.4`. Bearing: `crux` for the audit of the kill, `none` for the table errata. Evidence class `LLM-audited (unrefereed)`.
- **Outcome:** `CONFIRMED_KILL`. No card is filed.
- **Distance before and after:** unchanged. The weakest kernel-checked hypothesis implying ${}^4\pi \notin \mathbb{Z}$ is still the Round 2 reduction (`MinimalHypotheses.linIndep_tet3_and_step5_implies_not_int_tet4`).
- **Author:** Claude Fable 5.2 (`xhigh`), one session on commit `7190b46`. **Date:** 2026-11-30.
- **Audited:** `neighbour_table.md` and `kill_L9.md` (Gemini 4 Neon, Generation A).
- **Read:** `CLAUDE.md` Sections 0 and 6.10; `pitower/purposes_round7.md`; `ROUND7_CRUX_BRIEF.md`; both audited files in full; `phase0_controls_benchmark.md` Sections 2.4, 3.1 and 4.2; the parts of `TOWER_DIOPHANTINE_FRONTIER_FABLE.md`, `MOONSHOT_ZERO_DEFECT_REPORT.md`, `README.md` and `L10/genB_resurrection_L10.md` cited below; the Lean statements named below.
- **Checks:** `genB_checks_L9.py` in this directory (Section 8).

## 0. Verdict

**On `neighbour_table.md`.** The table is usable after the corrections of Section 3.

- Every number quoted in it replays (check blocks C1 to C6).
- No row marks an open statement as proved. No row marks a proved statement as open, apart from the case $n = 1$ of H6c.
- One row is not well posed as written (F2c). One row is stated too widely (H6c at $n = 1$). One row hides an open statement behind a two-step move (B10a).
- Several attributions need changing (P6, P7, H6b) and two could not be confirmed (the theorem number in F1, the venue in F2a).
- Several rows are already kernel-checked in this repository, in whole or in part, and the table does not say so (B8a, B11a, H1, H6a, P11; the Gelfond–Schneider parts of P1 and P2).
- The table omits the neighbour that this audit finds closest in kind to the target: the form of B8b with no size in it, which the repository already carries as a frozen target (Section 5).

**On `kill_L9.md`.** The kill stands. The list of mechanisms misses one, the route through a Diophantine property of the exponent (row P6). That route was closed for rational bases in Round 4 and does not start at base $\pi$ (Section 4.1). Four sentences claim more than the document shows (Section 4.3).

**On resurrection.** The bridges and interpolations of Section 6 were tried across the cliffs. None gives a first lemma that is false at a named decoy. The statement is "none found among those tested", not "none exists".

**The boundary** (Section 5). Height 3 to height 4 at a rational base, with the target value fixed at 2: the third super-root of 2 is irrational (proved, kernel-checked here), and whether the fourth super-root of 2 is irrational is open. One feature changes, and no size is involved.

**Not claimed.** Not that the target is unprovable. Not that the list of neighbours or of bridges is complete. Nothing here moves the distance.

## 1. How each row was checked

| Code | Meaning |
|---|---|
| `R` | recomputed in `genB_checks_L9.py` (block given) |
| `D` | derived again by hand in this audit |
| `S` | source opened (TeX source or page text) and the statement read |
| `L` | listing or abstract only: bibliographic data confirmed, statement not opened |
| `K` | a kernel-checked statement was located in `PiTower/Verified/` and read; the build was not re-run in this session |
| `B` | taken from the crux brief or the Phase 0 benchmark, not rechecked |
| `N` | not confirmed |

## 2. Row-by-row verdicts

"Correct" refers to the status tag and the settling argument. Remarks on the step column are collected in Section 3.2.

The column "why the proof breaks" was read cell by cell against Locks 1 to 4 and the stop-list of the crux brief, and the Lean files and declarations it names were located (`RationalTowerBarrier.lean`, `HeightUniformBarrierAndNivenExp.lean`, `MoonshotGaloisEquivariantBarrier.lean`, `algIndep_towerUSix`, `no_2x2_product_grid_in_free_tower_height`). I found no error in it beyond the items of Sections 3.2 and 3.3. Two limits: the cells of B5b, H6c and T5 that speak of a "defect-1 relation" are correct as counts of exponents against transcendence degree, and the repository has no model for those three relations; the cell of F2b on the Frobenius twist was not checked against a source.

### 2.1 Axis 1, base

| Row | Status in table | Checked | Verdict |
|---|---|---|---|
| B1 | false | `D` | Correct. |
| B2 | false | `B` | Correct. |
| B3a | proved structurally | `D`, `R` C1 | Correct. |
| B3b | open | `D` | Correct. No theorem applies once the exponent is $\sqrt2^{\sqrt2}$. |
| B4 | by computation | `R` C1, C2 | Correct. |
| B5a | proved structurally | `D`, `R` C3 | Correct. ${}^2 i$ is real, so it lies on the edge of the box; the table handles this case separately, as it should. |
| B5b | open | `D` | Correct as far as checked. No source was opened. |
| B6 | by computation | `B` | Status correct. Evidence wording: "dual-method" holds for 5/2 (benchmark Section 1: both libraries ran on the bases 3/2 to 13/5 in the tests). For 14/5 the benchmark ran MPFR with directed rounding only (Section 4.2, two chains); its second evidence is agreement with the digits recorded by `T5.1`, the Round 3 ladder. "11,527 bits" is the working precision; $\lfloor\log_2 {}^4(5/2)\rfloor = 11{,}316$. |
| B7 | by computation | `B`, `R` C2 | Correct. |
| B8a | proved structurally | `D`, `R` C5, `S`, `K` | Correct. It is in the literature (Sondow and Marques 2010, Lemma 2.1 and the sentence after its proof) and kernel-checked here (`frozen_T1_1b`). The row cites neither. |
| B8b | open | `D`, `S` | Correct. Conditional status: follows from the Schanuel Subset Conjecture (Marques and Sondow 2012, Theorem 1, which covers an algebraic base that is not a rational integer, towers of order at least 3). The uniform form is the frozen target `T_R4_4a`. |
| B9a | by computation | `R` C1 | Correct. |
| B9b | open | `R` C2 | Correct. |
| B10a | by computation | `R` C1, C2 | Correct for ${}^2(\pi^2)$. See Section 3.1 for ${}^3(\pi^2)$. |
| B10b | open | | Correct. |
| B11a | proved structurally | `D`, `R` C1, `K` | Correct. Kernel-checked for every real base in $(0, 1)$ (`frozen_T2_1a_i`). |
| B11b | proved structurally | `D`, `R` C4 | Correct. The proof is an integer companion (${}^4 3$) with a gap below 1; see Section 4.1. |
| B11c | open | `R` C2 | Correct. |
| B12 | false | `B` | Correct. |
| Staircase | | `D` | Correct for the classes listed. Rows 2 to 4 are about transcendence. For the target set $\mathbb{Z}$ at height 4 above $e^{1/e}$, the only row in the table with a proof that uses no digits is B11b. |

### 2.2 Axis 2, height and tuples

| Row | Status in table | Checked | Verdict |
|---|---|---|---|
| H1 | proved structurally | `K` | Correct (`transcendental_pi_of_hermite_lindemann`). |
| H2a | by computation | `R` C1 | Correct. |
| H2b | open | `S` | Correct. Conditional status: $\pi^\pi \notin \overline{\mathbb{Q}}$ follows from the Schanuel Subset Conjecture (Marques and Sondow 2012, Theorem 2). |
| H3a | by computation | `R` C1, `B` | Correct. |
| H3b | open | | Correct. |
| H4 | open | `S` | Correct. Recorded as open in the tetration article of Wikipedia ("Open questions"). |
| H5 | open | | Correct. |
| H6a | proved structurally | `D`, `K` | Correct (`consecutive_tetration_pi_not_rat_and_algebraic`, `consecutive_tetration_pi_not_both_int`). |
| H6b | proved structurally | `D` | Correct. Name and year: see Section 3.3. |
| H6c | open | `D` | Correct for $n \ge 2$. At $n = 1$ the statement is proved, because $\pi$ is transcendental. |
| H7 | proved structurally | `D`, `R` C10 | Correct. |
| H8a | false | `D` | Correct. |
| H8b | proved structurally | `D`, `R` C1, C5, `S` | Correct. Sondow and Marques 2010, appendix: for rational $A \in [e^{-e}, e^{1/e}]$, $A \notin \{1/4, 1\}$, the infinite tower of $A$ is transcendental. |

### 2.3 Axis 3, target set

| Row | Status in table | Checked | Verdict |
|---|---|---|---|
| T1, T3, T4a | open | `D` | Correct. |
| T2 | open | `D` | Correct. Wording: "no finite computation can ever prove irrationality" should read "no enclosure by itself". |
| T4b | proved structurally | | Same as B5a. |
| T5 | proved structurally | `D` | Correct. |

### 2.4 Axis 4, field and characteristic

| Row | Status in table | Checked | Verdict |
|---|---|---|---|
| F1 | proved structurally | `K`, `D`, `N` | Status correct. `algIndep_towerUSix` is the independence of the six functions over $\mathbb{C}$, proved in the repository by growth, not through Ax's theorem. The argument that every exponential derivation of $\mathbb{C}$ kills $\pi$ and every $t_N$ is correct (`D`). "Thm 3" as the number of the statement in Ax's paper: `N`. |
| F2a | proved structurally | `L` | Wade 1941 and 1946 confirmed as listings. "Yu 1985": venue and year `N`. |
| F2b | proved structurally | `L` | Papanikolas 2008 and Chang and Yu 2007 confirmed as listings with abstracts. |
| F2c | open | `D`, `R` C7, `S` | Not well posed as written. See Section 3.1. |
| F3a | false (object absent) | `D` | Correct. The tag is outside the taxonomy of Section 1 of the table. |
| F3b | proved structurally | `D`, `R` C6, `L` | The derivation is correct given the $p$-adic Gelfond–Schneider theorem. Mahler 1935 confirmed as a listing; its statement was not opened. |
| F3c | open | `R` C6, `D` | Correct in the sense "no proof is known here". It is not a problem from the literature and the row should say so. |
| F4 | false | `K`, `B` | Correct (`T_R4_1b` read: every rational $r > 1$ that is not an integer, every $N \ge 2$). |
| F5 | false (model constructed) | `B` | As in the brief: the end-to-end model is `LLM-audited`. The tag is outside the taxonomy. |

### 2.5 Axis 5, operation

| Row | Status in table | Checked | Verdict |
|---|---|---|---|
| P1 | proved structurally | `K`, `B`, `S` | Correct. $e^\pi \notin \overline{\mathbb{Q}}$ is kernel-checked (`frozen_T1_3`); the algebraic independence statement of Nesterenko is `B`. Gelfond proved the case $e^\pi$ in 1929 (`S`, quoted in Marques and Sondow 2012). |
| P2 | proved structurally | `K`, `R` C1 | Correct. Proof (i) is kernel-checked (`frozen_T1_3`). Proof (ii) is not; its gap $7.4993 \times 10^{-13}$ replays (C1). |
| P3, P8, P9 | by computation; open for $\mathbb{Q}$ | `R` C1 | Correct. |
| P4 | by computation; open for $\mathbb{Q}$ | `R` C1 | Correct. These are ${}^2 e$ and ${}^3 e$, so they belong on the height axis beside B7. |
| P5 | proved; by computation; open | `R` C1, `L` | Correct. |
| P6 | proved structurally | `D`, repository | Statement correct. Attribution: see Section 3.3. |
| P7 | by computation; open | `R` C1, `S` | Status correct. Name of the conjecture and the link to B8b: see Section 3.3. |
| P10 | proved structurally | `L`, `D` | Correct. One clause of the derivation is misworded (Section 3.3). |
| P11 | proved structurally | `K`, `D` | Correct (`frozen_T1_4b`; the Six Exponentials Theorem is kernel-checked as `frozen_T1_4a`). A three-number form is available (Section 3.4). |
| P12 | proved structurally | `D` | Correct. |

### 2.6 Section 7 of the table (mechanism summary)

- Row assignments are consistent with the rows, with two remarks: P6 does not fit under M1 as M1 is described, and B11b is a companion argument (Section 4.1).
- B1, B2 and H8a are negative controls. They are listed under "settled rows" of M2, which is a matter of wording.
- B12, F3a, F4 and F5 are assigned to no mechanism. That is right, since they are negative rows, but the sentence "every settled neighbour falls into one of five mechanisms" should say "every positive row".

## 3. Errata for the Coordinator

### 3.1 Status changes

| # | Row | Change |
|---|---|---|
| S1 | F2c | Replace the example. The series $\log_C(z) = \sum_i z^{q^i}/L_i$ has radius of convergence $\lvert\tilde\pi\rvert = \lvert\theta\rvert^{q/(q-1)}$, so it diverges at $z = \tilde\pi$: with $\deg z = q/(q-1)$ and $\deg L_i = (q^{i+1} - q)/(q-1)$, every term has degree $q/(q-1)$ (check C7). $\exp_C(\tilde\pi\log_C\tilde\pi)$ therefore needs a choice of preimage, and the value depends on it. The status "open" has no source. Suggested text: "The Carlitz analogue of Schanuel's conjecture is open as far as this audit could tell (no source opened); no statement about a Carlitz tower was located." |
| S2 | H6c | Restrict to $n \ge 2$. A sufficient statement can be named: $\pi \ne \alpha^\beta$ for all algebraic $\alpha, \beta$. Marques and Sondow 2012 pose it and prove it under the Schanuel Subset Conjecture (their Theorem 3, `S`); they note that $e \ne \alpha^\beta$ is a theorem, by Hermite–Lindemann. That is the cliff H6b to H6c. |
| S3 | B10a | Add ${}^3(\pi^2) \notin \mathbb{Z}$ with status `open` (not computed; about $2.15 \times 10^{10}$ bits). On base $\pi^2$ the cliff of today is height 2 to height 3. It is a size cliff within reach of a large machine. |
| S4 | F3a, F5 | Bring the two tags inside the taxonomy, or extend the taxonomy in Section 1 of the table. |
| S5 | B8a, B11a, H1, H6a, P11; parts of P1 and P2 | Add the Lean references of Section 2. Kernel-checked in full: B8a (`frozen_T1_1b`), B11a (`frozen_T2_1a_i`), H1 (`transcendental_pi_of_hermite_lindemann`), H6a, P11 (`frozen_T1_4b`). In part: of P1 only $e^\pi \notin \overline{\mathbb{Q}}$, of P2 only proof (i), both through `frozen_T1_3`; the Nesterenko statement of P1 and the companion proof (ii) of P2 are not in the repository. For the parts named, the evidence class is `Lean kernel`, not `LLM-audited`. |

No other status tag changes.

### 3.2 Step column

| # | Row | Problem | Fix |
|---|---|---|---|
| C1 | P1 | "gives P4: $\pi^\pi$". P4 is $e^e$. | Point to H2b. |
| C2 | P3, P4, P7, P2 (second alternative) | The move is two steps or more. | Give one step each. For P7 the one-step neighbour is $a = b = r$, $c = r^r$, which is B8b (Section 3.3). |
| C3 | F3b | "Place $p \to \infty$" at height 3 lands on B8a, which is proved. It is not a cliff. | Keep only the height step. The place step is a cliff at height 4 (F3c against B6). |
| C4 | B10a | "Height 2 to 4" skips an open row. | See S3. |
| C5 | B6 | Evidence wording for 14/5 (Section 2.1). | For 14/5: "MPFR directed rounding, two chains (benchmark Section 4.2); agrees with the digits recorded by `T5.1`." For 5/2 the wording can stay. |

### 3.3 Attributions and wording

| # | Row | Finding | Status of the correction |
|---|---|---|---|
| A1 | P6 | "Gelfond–Fel'dman (1949) / Baker (1966)". The argument needs a lower bound for $\lvert b_1\log\alpha_1 - b_2\log\alpha_2\rvert$ that is polynomial in $\max\lvert b_i\rvert$. The repository already has this statement with a fetched source: `TOWER_DIOPHANTINE_FRONTIER_FABLE.md`, Corollary 4.3, from Matveev's theorem (2000), with Laurent, Mignotte and Nesterenko (1995) for two logarithms. | Cite the repository corollary and those two papers. My recollection is that the bounds of 1949 and 1966 are of the shape $\exp(-(\log B)^{\kappa})$ with $\kappa > 1$, which does not exclude Liouville numbers, and that the first polynomial bound is Fel'dman's of 1968. I could not open a source for the years: `N`. |
| A2 | P7 | "Gelfond's Power Tower Conjecture ... Marques–Sondow 2012". In that paper the Power Tower Conjecture is the case of equal entries (${}^k z$ with $z = e^\omega$ or $z$ algebraic irrational). $2^{2^{\sqrt2}}$ has unequal entries, so it is not an instance of that conjecture, and Theorem 1 of the paper does not state it. It has the shape of the second statement Gelfond announced in 1934, which the paper quotes verbatim and notes is missing an irrationality hypothesis. | `S`. Write "not known; of the shape of Gelfond's second announced statement (1934); follows from Schanuel's conjecture". Section 8 of the table lists the 2012 paper as "Sondow–Marques"; the order is Marques and Sondow. |
| A3 | P7, B8b | The family $a^{b^c}$ with $c$ algebraic irrational contains B8b: take $a = b = 22/7$ and $c = (22/7)^{22/7}$. The table does not connect the two rows. | `D`. Add the cross-reference. |
| A4 | H6b | "Lindemann–Weierstrass (1882)". The statement used is Hermite–Lindemann (Lindemann 1882); Lindemann–Weierstrass is 1885. | Stated in Sondow and Marques 2010 as Hermite–Lindemann (`S`); the year 1885 is from recall. |
| A5 | F1 | "Ax 1971, Thm 3". | `N`. The paper and its pages (Ann. of Math. 93, 252–268) are confirmed; the theorem number is not. Since $e^t$ has constant term 1, the statement needed is the differential-field form. |
| A6 | P10 | "puts $\alpha, \beta, \gamma, e^{\beta\gamma}, e^{\alpha\beta\gamma}$ inside $\mathbb{Q}(e)$". $e^{\beta\gamma} = e^e$ is not in $\mathbb{Q}(e)$. | Write: "if $e^e$ and $e^{e^2}$ are both algebraic, all eight numbers are algebraic over $\mathbb{Q}(e)$." |
| A7 | T2, kill Section 2 M5 | "no finite computation can ever prove irrationality". | "No enclosure by itself." |
| A8 | Section 7 of the table, M3 | "dense super-roots". | They are discrete with spacing about $10^{-6.66 \times 10^{17}}$. |

### 3.4 Additions

Kept few, because `R7.4` is the capped side-quest. Each is already in the repository or costs one check block.

| # | Proposed row | Status | Source |
|---|---|---|---|
| N1 | For every rational $r > 0$ that is not an integer, ${}^4 r \ne 2$. Equivalently, the root $t_2 = 1.4466014324\ldots$ of ${}^4 x = 2$ is irrational. | `open` | Wikipedia, "Tetration", "Open questions" (the sentence carries a "citation needed" tag). In the repository: frozen as `T_R4_4a` (uniform form) and listed as `R6.4` in `README.md`; kernel-checked partial results `tetration_four_ne_two_of_nonneg_rat_den_le_2406306770199` and `rational_tower_iff_superRoot4_irrational`; certified computation for denominators up to $10^{480}$ (`MOONSHOT_ZERO_DEFECT_REPORT.md`, Part 3). |
| N2 | For every integer $N \ge 2$ that is not of the form $m^{m^m}$, the root of ${}^3 x = N$ is irrational. | `proved structurally` | `irrational_superRoot3` (kernel-checked, from `frozen_T1_1b`). Wikipedia cites Ash and Tan, Math. Gazette 96 (2012); not opened. |
| N3 | The five ways to bracket $\pi^{\pi^{\pi^\pi}}$. Four of them give three distinct values, $\pi^{\pi^3}$, $\pi^{\pi^{\pi+1}}$ and $\pi^{\pi^{\pi^2}}$, with 16, 57 and 40,102 digits before the point; none is an integer. The fifth is the target. | `proved by computation` (interval enclosures at two precisions, one library; check C8) | P9 has the first value only. |
| N4 | The same for a rational base $r$ that is not an integer: $r^{r^3}$ is algebraic and irrational; $r^{r^{r+1}}$ and $r^{r^{r^2}}$ are transcendental by Gelfond–Schneider (the exponents are algebraic and irrational by the valuation argument of B8a). The right-nested bracketing is B8b. | `proved structurally` (`D`) | This audit. |
| N5 | Sparse target sets: ${}^4\pi \ne m^k$ for $2 \le m \le 1000$ and every $k$. | by enclosure, one method | `L10/genB_resurrection_L10.md` Section 3.4. Not redone here. |
| N6 | At least one of $\pi^\pi$, $\pi^{\pi^2}$, $\pi^{\pi^3}$ is transcendental (three numbers, against four in P11). | proved, by the Five Exponentials Theorem with $\gamma = i$ and $e^{i\pi} = -1$ | `pi_three_value_of_fiveExponentials` (kernel-checked implication from the statement of that theorem; the theorem itself is not proved in the repository). Statement of the theorem: `S`. |

N3 and N4 together say: on the operation axis, for both base classes, the right-nested bracketing is the only one of the five that is open. It is the only one whose top exponent is itself a tower of height 3.

## 4. Audit of `kill_L9.md`

### 4.1 The five mechanisms

M2, M4 and M5 are described correctly. Two remarks on M1 and M3.

**A sixth mechanism: a Diophantine property of the exponent.** Row P6 proves transcendence of $a^L$ for a *transcendental* exponent $L$. So the sentence in M1, "in every case at the exact height where the exponent becomes transcendental", is true for the staircase classes and not in general. P6 also does not fit the reason given for M1: "Liouville number" is a statement about approximation, it cannot be written in the language of exponential fields, and "holds in the Lock 1 model" has no meaning for it. The mechanism passes test A1 in its own setting.

The kill did not test a bridge from P6. The bridge is: show that ${}^3 r$ is approximated by rationals better than a ratio of two logarithms can be, and conclude ${}^4 r \notin \mathbb{Z}$. It was closed in Round 4 (`TOWER_DIOPHANTINE_FRONTIER_FABLE.md`, claims C4 to C8):

- every bound of this kind caps the next partial quotient from above, so a contradiction needs an abnormally good convergent of ${}^3 r$ (C4);
- the decoy $\theta_0 = \log N_0/\log r$, with $r^{\theta_0}$ an integer, shares every convergent with ${}^3 r$ up to the scale of direct evaluation (C7);
- so the route costs at least as many bits as the computation (C8). This is stop-list entry 13.

At base $\pi$ the bridge does not start: $\log\pi$ is not known to be the logarithm of an algebraic number.

**B11b belongs with M2.** Its proof is an integer companion, ${}^4 3$, with $0 < {}^4(L_{3,16}) - {}^4 3 < 1$. This is the object of lens L2. In the table it is the only proof without digits at height 4, base in $(3, 4)$, target $\mathbb{Z}$. It works because the base was built to lie within $1/({}^4x)'(3)$ of an integer. Carried to $\pi$ it asks for a base with a known tower value within $10^{-6.66 \times 10^{17}}$ of $\pi$, which is stop-list entry 14 in the base coordinate.

With these two remarks the exhaustion argument holds for the rows of the table.

### 4.2 The six bridges

| # | Bridge | Verdict of the kill | Audit |
|---|---|---|---|
| 1 | Argument principle on ${}^4 z - N$ | A2, A5, stop-list 14 | Correct. |
| 2 | Inherit the contraction of base $i$ | A1, A5 | Correct. |
| 3 | $q^N$ and $j(iN)$ | A5, stop-list 12 | Correct. $j(iN)$ is algebraic for every integer $N$, so base 2 and base 3 pass the same statement. |
| 4 | Pairs and the left-associated Six Exponentials | A1, stop-list 1, 10 | Correct. H6a holds in the Lock 1 model, because $\pi_K$ is transcendental there. |
| 5 | Ax and Papanikolas | A1, A2, A3, A5 | Correct. |
| 6 | Fixed-point collapse and the $p$-adic contraction | A1, A4, A5 | Correct. |

Bridges not in the kill, tested here: Section 6.

### 4.3 Sentences wider than what is shown

| Where | Sentence | What is shown |
|---|---|---|
| Section 1 | "No such bridge exists from any solved neighbour." | Six bridges were tested and failed. |
| Section 2, M1, item 2 | "Every M1 conclusion ... already holds inside the ... barrier model." | True for the rows that are statements about the complex exponential on at most four exponents. Not meaningful for the $p$-adic and Carlitz rows (other fields) or for P6. |
| Section 4, item 1 | "Any genuine structural proof ... must either (a) ... or (b) ..." | A heuristic. No argument is given that the two cases are exhaustive. |
| Section 4, items 2 and 3 | "Cross-characteristic confirmation of Lock 1"; "cannot come from perturbing an existing M1–M5 proof". | The first rests on F2c (Section 3.1) and on the absence of a result, which confirms nothing. The second is the summary of six tests. |

None of this changes the verdict.

## 5. The boundary

**Criterion.** A cliff is a proved statement and an open statement that differ in one feature. Among cliffs, prefer one where

1. exactly one feature changes;
2. the open side stays open when the numbers are small, so that it is not stop-list entry 14 under another name;
3. the proof on the proved side is short, so that the lost ingredient can be named;
4. the open side is few single steps from the target.

**The cliff.**

- *Proved.* For every rational $r > 0$ that is not an integer, ${}^3 r$ is transcendental. In particular ${}^3 r \ne 2$: the third super-root of 2, $1.4766843373\ldots$, is irrational. Proof: $r^r$ is algebraic and irrational (valuations), then Gelfond–Schneider. Sondow and Marques 2010; kernel-checked here (`frozen_T1_1b`, `irrational_superRoot3`).
- *Open.* For every rational $r > 0$ that is not an integer, ${}^4 r \ne 2$: the fourth super-root of 2, $1.4466014324\ldots$, is irrational.
- *Feature changed.* The height, from 3 to 4. Base class, target value, field and operation are the same.
- *Ingredient lost.* The exponent of the top exponentiation is $r^r$ at height 3 (algebraic, irrational) and ${}^3 r$ at height 4 (transcendental). Gelfond–Schneider needs an algebraic exponent. Nothing is known about ${}^3 r$ beyond its transcendence.
- *No size.* The values are at most 2. Each single $r$ is decided by a computation of microseconds. The statement is not decided, because the rationals are dense near $t_2$: the repository excludes all denominators up to $2{,}406{,}306{,}770{,}199$ in the kernel and up to $10^{480}$ by certified computation, and that is all a computation can do.
- *The barrier covers it.* `T_R4_1b` gives a Lock 1 model with ${}^4 r = N$ for every rational $r > 1$ that is not an integer and every $N \ge 2$, so for $N = 2$ as well.

**Relation to the table and to the target.** This is the cliff B8a to B8b with the quantifier changed: all rational $r$ and one small value, in place of one base and all integers. I state the change because it is not a pure single-step neighbour of B8b. B8b sits at the same cliff with a size cliff of $2.52 \times 10^{18}$ bits on top, which hides that the difficulty is not size. From the open side to the target there are two further steps: the base class (rational to $\pi$) and the quantifier.

**The same cliff at base $\pi$** is two rungs lower: $\pi \notin \overline{\mathbb{Q}}$ is proved and $\pi^\pi \notin \mathbb{Q}$ is open (H1 to H2b), also with no size in it. It fails criterion 3 more badly: two ingredients are lost at once, since the base is transcendental and $\log\pi$ is outside the logarithms of algebraic numbers. This is why the rational cliff is the one named.

**Runners-up.**

| Cliff | Why it is not the one named |
|---|---|
| H6a to H4 (pair of consecutive heights to a single height, base $\pi$) | Closest to the target in wording. The proved side is algebra that holds in the Lock 1 model, so by `CLAUDE.md` Section 6.3 it is a decoy as a sub-target. |
| H6a to H6c (lower member rational to algebraic) | One feature, no size. The open side does not bear on the target: under ${}^4\pi = N$ it would give ${}^3\pi \notin \overline{\mathbb{Q}}$, which contradicts nothing. |
| H6b to H6c (base $e$ to base $\pi$ for consecutive algebraic values) | One feature, no size. The ingredient lost is $\log e = 1$. |
| H3a to H4, B6 to B8b, B7 to H4 | Size cliffs: stop-list entry 14. |
| B11b to B11c | A size cliff in the base coordinate (Section 4.1). |

## 6. Resurrection attempts

Each attempt is a bridge across a cliff of Section 5 or an interpolation between two axes. "First failing test" follows the breaking order of `purposes_round7.md` Section 13.

| # | Attempt | Cliff | First failing test | Reason |
|---|---|---|---|---|
| G1 | Diophantine property of the exponent: prove ${}^3 r$ is too well approximable to be $\log N/\log r$ | height 3 to 4, rational base; mechanism of P6 | stop-list 13 | Section 4.1. At base $\pi$ there is no theory of the form at all. For the value 2 the height of the unknown $r$ enters every bound, so nothing is gained from the small value. |
| G2 | Carry the fixed-point collapse of H8b to height 4 | height $\infty$ to 4 | no object | The collapse is the equation $r^x = x$. For $r > 1$ the tower is strictly increasing in the height, so no finite height satisfies a fixed-point equation. |
| G3 | Compare the real and the $p$-adic tower of a rational base | field axis, F3b and F3c | stop-list 6 (Lock 3) | At height 2 the two values are the same algebraic number in two completions (check C6: the 3-adic value solves $x^7 = (22/7)^{22}$). At height 3 both are transcendental, and transcendental values in two completions have no comparison. The cliff reappears in $\mathbb{Q}_p$ at the same height. |
| G4 | Count rational points on the graph of ${}^4 x$, uniformly in $r$ | all rational $r$, value 2 | stop-list 11 | The statement concerns one point, $(t_2, 2)$. A count cannot exclude one point (noted already in the Round 4 study, Section 7). |
| G5 | Transfer from the four settled bracketings to the fifth (N3, N4) | operation axis | no object | The settled bracketings have top exponents $b^3$, $b^{b+1}$, $b^{b^2}$; the open one has ${}^3 b$. No identity relates them. |
| G6 | Thicken a sparse target set to $\mathbb{Z}$ (N5) | target axis | stop-list 14 | A set $S$ is excluded with $P$ bits beyond the leading $2.2 \times 10^{18}$ exactly when $S$ has no member within relative distance $2^{-P}$ of ${}^4\pi$. For $S = \mathbb{Z}$ that is the full computation. |
| G7 | From the pair statement H6a to the single height | pair to single | A1 | H6a holds in the Lock 1 model. Under ${}^4\pi = N$ it gives ${}^3\pi \notin \mathbb{Q}$ and ${}^5\pi \notin \overline{\mathbb{Q}}$, both true there. |
| G8 | Prove H6c through "$\pi \ne \alpha^\beta$ for algebraic $\alpha, \beta$" | lower member rational to algebraic | bearing | Known only under the Schanuel Subset Conjecture (Section 3.1, S2). No unconditional mechanism is known. If proved it would not bear on the target (Section 5). |
| G9 | Companion by proximity: a base $b_0$ near $\pi$ with ${}^4 b_0$ known modulo 1 | base axis, B11b | stop-list 14; A5 | Needs $\lvert\pi - b_0\rvert < 10^{-6.66 \times 10^{17}}$. The super-root $t_N$ is such a base, and the argument cannot tell it from $\pi$. |
| G10 | Use the conditional results as a route: the Schanuel Subset Conjecture gives B8b and $\pi^\pi \notin \overline{\mathbb{Q}}$ | named conjecture | hypothesis laundering (`CLAUDE.md` Section 1.4) | A named conjecture carries no unconditional credit. On the rational instance it is not weaker than the Schanuel instance already recorded (Round 4 study, claim C9). Recorded as an attribution only. |

**Controls for G1**, the one attempt with a quantitative argument.

- Base 2 and base 3: ${}^3 b$ is an integer and the linear form vanishes. The argument concludes nothing. Passes A5.
- At a super-root: $u = \log N/\log t_N$ exactly, and every cap holds. Passes A5.
- Computable neighbour: for $r = 5/2$ and $r = 22/7$ the Round 4 study certified 20,002 partial quotients of ${}^3 r$ and found no cap broken (its rows N1, N2). Not rerun here.

- The controls named in the brief. At ${}^3\pi$ the bridge does not start: the form is $\pi^\pi\log\pi - \log N$, and $\log\pi$ is not known to be the logarithm of an algebraic number. At ${}^4 e$ the form is ${}^3 e - \log N$, since $\log e = 1$; the decoy $\theta_0 = \log N_0$ lies within $1/(2N_0 - 1)$ of ${}^3 e$ by the same mean-value estimate, so the bridge concludes nothing there. It does not contradict the certified fraction of ${}^4 e$, and it cannot reproduce it. The bases 5/2 and 22/7 are used above because the bridge is defined in full only for a base whose logarithm is the logarithm of an algebraic number.

So G1 passes the controls and proves nothing. That is what stop-list entry 13 says. The other attempts stop before they produce an argument, so there is nothing to run on the controls.

## 7. Why no card is filed

The decision rests on field 6 of the card: a first lemma that is false at a named decoy and can be tested in an hour.

- G2 and G5 have no object, so there is no lemma.
- G3, G4, G6, G9 and G1 end at stop-list entries 6, 11, 14, 14 and 13.
- G7 gives lemmas that are true in the Lock 1 model. They are decoys, not first lemmas.
- G8 and G10 give statements that do not bear on the target or carry no unconditional credit.

**What would have to change.** The proved rows of the table whose proofs use analysis and an exact property, and fail at their own decoys, are of two kinds: an integer companion (P2 second proof, P12, B11b) and a Diophantine property of the exponent (P6). A live card from this lens would need one of the two for ${}^3\pi$ or for ${}^3 r$: an integer within distance less than 1 of the tower, or an arithmetic property of ${}^3 r$, provable without digits, that no number $\log N/\log r$ has. The first is the object of lens L2. The second is the restatement at the end of the L10 Generation B memo (its Section 3.5). Morphing does not supply either; it shows where each is missing.

## 8. Checks run, and limits

**Run (2026-11-30).** `/Users/ali/workspace/iampat/proofs/pitower/.venv/bin/python pitower/curriculum_memory/round7_ideas/L9/genB_checks_L9.py`: all blocks pass, about 2 seconds.

| Block | Content | Result |
|---|---|---|
| C1 | enclosures of rows B3a, B4, B9a, B10a, B11a, H2a, H3a, H8b, P2 to P5, P7 to P9 (interval arithmetic, two precisions) | every floor and every quoted digit agrees |
| C2 | sizes quoted for B4, B7, B8b, B9, B10, B11c, H4 | agree |
| C3 | B5a: orbit of base $i$ up to height 61; multiplier $0.891514$ | agree |
| C4 | B11b: $16!$, derivative bound at $3.0001$, the gap | agree |
| C5 | B8a and H8b: the two rational exclusions on small cases | no exception |
| C6 | F3b, F3c: 3-adic towers modulo $3^8$, with the integer base 4 as control | 2716 and 3697 as in the table; control 121 |
| C7 | F2c: degrees of the terms of $\log_C$ at $\deg z = q/(q-1)$ | constant, for $q = 2, 3, 4, 5, 7$ |
| C8 | N3: the three other bracketings | fractions $0.5214\ldots$, $0.1588\ldots$, $0.6393\ldots$ |
| C9 | N1, N2: the two super-roots of 2 | agree with the Round 6 report |
| C10 | H7: the identity behind the triple statement | holds |

**Not run.** Lean builds, `pytest`, CI gates. The rung 14/5 of the benchmark and the partial quotients of the Round 4 study were not rerun. ${}^3(\pi^2)$ was not computed.

**Limits.**

- C8 uses one library at two precisions. It is an enclosure, not a certified computation in the sense of O4.
- Rows marked `D` rest on my derivations, and rows marked `K` on reading Lean statements, not on a build.
- The literature was checked by web search and by opening sources where that was possible. Items marked `L` and `N` in Sections 2 and 3 were not opened.

**Sources opened (`S`).**

- J. Sondow, D. Marques, "Algebraic and transcendental solutions of some exponential equations", Ann. Math. Inform. 37 (2010), 151–164, arXiv:1108.6096 (TeX source): Lemma 2.1, the sentence after its proof, and the corollary on the infinite tower in the appendix.
- D. Marques, J. Sondow, "The Schanuel Subset Conjecture implies Gelfond's Power Tower Conjecture", arXiv:1212.6931 (TeX source): the two conjectures of Gelfond as quoted there, Theorems 1, 2 and 3.
- Wikipedia, "Tetration", page text fetched 2026-11-30: sections "Other super-roots" and "Open questions".
- The Five Exponentials Theorem: statement as given in Waldschmidt's lecture slides and in the Wikipedia article "Six exponentials theorem" (search result text), matching the statement in `FiveExponentialsTheorem.lean`.
- Radius of convergence of the Carlitz logarithm, $\lvert\tilde\pi\rvert = \lvert\theta\rvert^{q/(q-1)}$: search result text quoting arXiv:2206.14931.

**Listings only (`L`).** Wade (Duke Math. J. 8, 1941; 13, 1946); Mahler (Compositio Math. 2, 1935, 259–275); Waldschmidt (J. Number Theory 5, 1973, 191–202); Brownawell (J. Number Theory 6, 1974, 22–31); Papanikolas (Invent. Math. 171, 2008, 123–174); Chang and Yu (Adv. Math. 216, 2007, 321–345); Kuzmin 1930.

**Not confirmed (`N`).** The theorem number in Ax 1971; the venue of "Yu 1985"; the years in the attribution of P6; the open status of any Carlitz analogue.

## 9. Proposed obstruction-log entry (text only; the Coordinator owns the log)

> **L9, Generation B (2026-11-30).** Neighbour morphing, audit and resurrection. The Generation A kill stands. A sixth settling mechanism was missing from its list (a Diophantine property of the exponent, row P6); it was closed for rational bases in Round 4 (stop-list 13) and does not start at base $\pi$. Bridges and interpolations tested, none of which gives a first lemma that fails at a decoy: Diophantine exponent (stop-list 13), fixed-point collapse (no object), real against $p$-adic towers (stop-list 6), point counting uniform in the base (stop-list 11), bracketings (no object), sparse targets (stop-list 14), pair to single (A1), $\log\pi$ against algebraic multiples of logarithms (no bearing), companion by proximity (stop-list 14), named conjectures (no unconditional credit). Boundary recorded: height 3 to 4 at a rational base with target value 2 (third super-root of 2 irrational, proved; fourth super-root of 2 irrational, open), a cliff with no size in it. Re-entry: an arithmetic property of ${}^3 r$ or ${}^3\pi$, provable without digits, that no number $\log N/\log r$ has; or an integer companion.
