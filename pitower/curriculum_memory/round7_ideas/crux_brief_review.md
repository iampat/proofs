# Review of the Round 7 crux brief

- **Step:** review of the crux brief (`purposes_round7.md` §10). Model: Claude Fable 5.2 (`xhigh`), the first choice for this step; not produced under fallback.
- **Reviewed file:** `pitower/curriculum_memory/ROUND7_CRUX_BRIEF.md` at commit `7c188c2`. Line numbers below refer to that commit.
- **Bearing:** `tool` (consumer: `R7.1`, and through it `R7.2`).
- **Distance before and after:** unchanged. It is the Round 2 reduction (`MinimalHypotheses.linIndep_tet3_and_step5_implies_not_int_tet4`). Nothing in this review bears on the target.
- **Date:** 2026-11-30 (UTC).

## Verdict

**`REVISE`.** Three findings change what a lens may work on or how a barrier is read (M1, M11, M12). Nine more are factual or verification-claim errors. Each fix is one or two sentences. With M1 to M12 applied as written below, the brief is ready for generation A; I do not ask for a second review.

| # | Line | Finding | Why it matters |
|---|---|---|---|
| M1 | 134 | Stop-list item 12 kills the open item of L11 and L5 | Section 5 and Part I call the same construction open. A thinker who obeys "nothing on this list is worked on" drops it |
| M2 | 114 | Item 7 names Lemma 4.1 as the cause of the gain cap. That inequality also holds for $e^u$ | A breaker who uses it as a test kills sound finite-order arguments |
| M3 | 138 | Item 13 states that ${}^3\pi$ is transcendental. That is not known | Contradicts line 23; a thinker may use it as a lemma |
| M4 | 150 | $B_2, B_3, B_4$ are never defined | Section 5 is the required reading for L5 and L11 |
| M5 | 93 | Item 3 says the anisotropic exponential fails "only" differentiability; the source declines to call it a barrier. The end-to-end ordered model is not kernel-checked | Overstates a barrier and its evidence class |
| M6 | 97–98 | "Rule A1" and "Rule A2" collide with tests A1 and A2; "requires dropping Rule A2" reads as dropping the test | Steering hazard; also the two sources record the escape differently |
| M7 | 122 | "$4 \times 4$ grid" is a $2 \times 2$ grid; the quoted threshold belongs to $\pi^\pi \in \mathbb{Q}$ | Factual |
| M8 | 162 | Philippon's criterion is Théorème 2.11, not 2.1 | Wrong theorem number under a heading that says "verified" |
| M9 | 71 | $\log\log T_k(r) \ge r$ fails for $r < 1$; "5 has extra divisors" holds only for $k = 2$ | Factual; data row for L5 and L11 |
| M10 | 155 | "Confirmed primary sources, verified" claims more than Phase 0 did | `CLAUDE.md` §6.8: claim only what was run |
| M11 | 82 | Item 1 omits that the countermodel satisfies Schanuel's conjecture for every tuple of length at most 4 | Understates a barrier: a Schanuel instance on four or fewer points is a decoy |
| M12 | 142 | Item 14 can be read as a lower bound for every method | Overstates a barrier: it would close the question of L1 |

## 1. Must-fix findings, with replacement text

### M1. Line 134: item 12 puts the open item of L11 on the stop-list

- **What the brief says.** "Padé approximation to tower functions at $x = 1$ ($s = 0$) evaluated at transcendental $x = \pi$ fails integer denominator clearing and infinite-order functions are not D-finite."
- **What Part I says.** Stop-list entry 12 covers "Padé, hypergeometric and matrix-field constructions for $\pi$-related constants: they do not reach towers." Lens L11: "One open item: construct at the arithmetic point of the towers ($x = 1$) and evaluate at $\log\pi$, as in Nesterenko's method." Lens L5 starts from the same point.
- **What the Round 5 audit says** (§4.7): such methods "are not covered; that one fails earlier, because $\pi$ is not algebraic." One line, in a section titled "What is not claimed".
- **The problem.** The sentence turns that one line into a kill and widens entry 12 beyond Part I. It contradicts Section 5 of the brief (lines 149 to 151), which calls the construction unaudited.
- **Reviewer's reading, not the audit's words.** The audit's reason fits linear forms with rational coefficients. It does not settle the construction of Section 5: a criterion for algebraic independence takes integer polynomials evaluated at a transcendental point, and Nesterenko's own point $q = e^{-2\pi}$ is transcendental. "Not D-finite" does not separate the cases either: $P, Q, R$ are not D-finite; they satisfy a polynomial differential system, as the tower functions do. Whether the construction works is for L11 to decide. The brief should not decide it in the stop-list.
- **Fix.** Replace the second sentence of the kill reason on line 134 with:

  > Scope: this entry covers constructions for $\pi$-related constants (periods and modular values). It does not cover the construction of Section 5 (vanish at $s = 0$, evaluate at $s = \log\pi$, conclude through a criterion for algebraic independence), which is the open item of L11 and the starting point of L5. The Round 5 audit (§4.7) lists "Padé approximation at a rational point followed by evaluation at $\pi$" as not covered and gives one line of reason ("$\pi$ is not algebraic"). It did not audit the Section 5 count.

- **Same clause elsewhere (not mine to edit).** `obstruction_log.jsonl` entry 29 ("Pade approximants at z=1 evaluated at transcendental z=pi fail integer denominator clearing") and `phase0_sources_and_log.md` Part B item 12, reason 2. A breaker who matches cards against the log will hit it. The Coordinator should append a correcting log entry.

### M2. Line 114: Lemma 4.1 is not the reason the gain is capped

- **What the brief says.** "Lemma 4.1 … (`towerU_no_smallness`) proves $\Gamma(T+1) R^{-T} \max |z^z| \ge 1$ for all $T \ge 1, R > 0$, capping Schwarz gain at $O(T\log\log T)$."
- **What the Lean module says** (`IteratedExpGrowthWall.lean`, header, item 5): "this inequality alone is NOT order-sensitive": the finite-order function $e^u$ satisfies the same inequality (`o3_exp_no_smallness`). For $e^u$ the minimum over $R$ of $T!\,e^R/R^T$ is about $\sqrt{2\pi T}$. The order-sensitive statements are the rates.
- **Reviewer's remark.** The classical proofs for $e^u$ (Hermite–Lindemann) succeed although $e^u$ satisfies the inequality, so the inequality cannot be the test.
- **Fix.** Replace the clause from "while Lemma 4.1" to "$= o(T\log T)$" with:

  > while an infinite-order function allows only a radius $R = O(\log T)$. Two kernel-checked rate statements carry this. `log_gain_cap`: a gain $S\log R$ set against a growth term $D e^R$, with $D > 0$ and $S/D \ge e$, satisfies $S\log R - D e^R \le S\log\log(S/D)$ for every $R > 0$. `towerU_growth_wall`: with $M(R) = \max_{|u - \log\pi| \le R}|z^z|$, $T!\,M(R)/R^T \ge (T/(e\log T))^T$ for every $R > 0$ and $T \ge 3$. So the Schwarz gain is $O(T\log\log T) = o(T\log T)$. Lemma 4.1 of the audit (`towerU_no_smallness`) is true but is not the reason: $e^u$ satisfies the same inequality (`o3_exp_no_smallness`). A breaker must not use it as a kill test.

### M3. Line 138: transcendence of ${}^3\pi$ is not a theorem

- **What the brief says.** "the coefficient $u = {}^3 x$ is transcendental (even for rational bases like $22/7$, by Gelfond–Schneider)."
- **The problem.** For $x = 22/7$ this is Gelfond–Schneider. For $x = \pi$ nothing of the kind is proved; line 23 of the brief says so. The Lean statement behind the claim is about ${}^3(22/7)$ (`nonAlgTangent_gm3_escapes_lock1`).
- **Fix.** Replace that sentence with:

  > In ${}^3 x \log x = \log N$ the coefficient $u = {}^3 x$ is not a known algebraic number. For a rational base such as $22/7$ it is transcendental by Gelfond–Schneider. For $x = \pi$ nothing is proved about ${}^3\pi$ beyond ${}^3\pi \notin \mathbb{Z}$ (digits) and, under the hypothesis ${}^4\pi = N$, ${}^3\pi \notin \mathbb{Q}$ (if ${}^3\pi = a/b$ then $\pi^a = N^b$). In addition $\log\pi$ is not the logarithm of an algebraic number, so for base $\pi$ the form lies outside Baker's theory before the coefficient is considered.

### M4. Lines 149 to 150: undefined symbols, and one attribution

- **Line 150.** "$s, e^s, B_2, B_3, B_4$": $B_k$ appears nowhere else. Replace with "$s,\ e^s,\ {}^2(e^s),\ {}^3(e^s),\ {}^4(e^s)$ (equivalently $s$ and $T_1, \dots, T_4$)".
- **Line 149.** The audit does not contain $T_k$ or the counts $t_{k,m}$. It proves that every $u$-derivative of $z, z^z, {}^3z, {}^4z$ at $u \in 2\pi i\mathbb{Z}$ is an integer polynomial in $u$ (§4.3, kernel-checked as `towerU_jet_at_period`) and uses this as a true negative. The tree form is Part I form F7, computed in `phase0_controls_benchmark.md` §5. Replace "proved that at $s = 0$ … have integer numerators $t_{k,m}$ (with $m!$ denominators)" with "proved that all $u$-derivatives of $z, z^z, {}^3z, {}^4z$ at $u = 0$ are integers (§4.3, used there as a true negative). In the notation of F7 the $n$-th derivative of ${}^k(e^s)$ at $0$ is $t_{k,n+1}/(n+1)$, the forest number of `phase0_controls_benchmark.md` §5.3; $t_{k,m}$ itself is the $m$-th derivative of $T_k(s) = s \cdot {}^k(e^s)$". Check: the audit's values $1, 1, 3, 10$ for $z^z$ are $t_{2,m}/m$ for $t_{2,m} = 1, 2, 9, 40$.

### M5. Line 93: item 3 overstates the anisotropic exponential and the evidence class

- **Anisotropic exponential.** The brief says $E_b$ "satisfies every real-exponential and cyclic-kernel property …, failing only Cauchy–Riemann complex differentiability". The source (`ORDERED_EXP_BARRIER_STUDY.md`, Remark 4.3): "Its transcendence properties are not known unconditionally (e.g. is $E_b(i) = e^{i\pi/t_N}$ transcendental?), so it is **not** offered as a barrier." Replace the sentence with:

  > On $\mathbb{C}$, the map $E_b(x + iy) = e^{x + iby}$ with $b = \pi/t_N$ is a homomorphism that agrees with $\exp$ on $\mathbb{R}$, commutes with conjugation, has kernel $2i t_N\mathbb{Z}$ and gives ${}^4\pi_{E_b} = N$. It is not complex differentiable (`hasDerivAt_anisoExp_iff`). Whether it satisfies Lindemann–Weierstrass or Baker is not known, so the study does not offer it as a barrier model (Remark 4.3). It shows what the derivative scale contributes.

- **Evidence class.** Item 3 sits under "Kernel-checked barriers". The model of Theorem 6.1 with `LW + Baker + AIL + 4E + 6E + SC_≤4` is `LLM-audited (unrefereed)` (header of the study). `ROUND5_DISCOVERY_REPORT.md` §4.2 item 3 lists the end-to-end theorem (Claim 2 and the countable union) as work still to do. I found no `Verified/` module that adds it: the four files that mention Theorem B hold the finite ingredients and the base step. Add one line to item 3:

  > *Evidence:* kernel-checked are $Z_R \cap \operatorname{Fin}(R) = \mathbb{Z}$, standard-part forcing, the trigonometric collapse, $\dim \ge 3$, the base step (a generic tower germ in $\mathbb{R}^*$, `ordered_theoremB_base_step_unconditional`) and the statement about $E_b$. The end-to-end model of Theorem 6.1 is `LLM-audited (unrefereed)`.

- **Relation to Part I.** The heading "kernel-checked barriers" for entries 1 to 6 is Part I's own (§6), and Part I is pinned. The brief can carry the more exact evidence line without any change to Part I, and the entry stays on the stop-list either way.
- **Item 6, same kind.** The kernel checks infinite order and the growth walls. The step from infinite order to "no linear differential equation, no Mahler equation" is the standard finite-order fact and is prose; no `Verified/` growth-wall module states it. Add "(the kernel checks the growth statements; the step to D-finite and Mahler is the standard finite-order fact, not formalised)".

### M6. Lines 97 to 98: rule names collide with tests A1 and A2

- **The problem.** "(Rule A1)", "(Rule A2)" and "requires dropping Rule A2" sit one section below tests A1 and A2. Read quickly, the last sentence says an escape requires dropping the test "exact property of $\pi$".
- **Second problem.** "Requires" is stronger than the sources, and they differ. `MOONSHOT_BEYOND_LOCK4_REPORT.md` §2.2 records an escape with the lattice rule dropped (`O3_Schanuel_n3_GaGm_RuleA2_dropped`). The Lean docstring of `nonAlgTangent_gm3_escapes_lock1` records tangent directions with a transcendental coordinate, "so Rule A1 fails", conditional on `RealSchanuelAt`.
- **Fix.** Rename to "tangent rule" (tangent space defined over $\overline{\mathbb{Q}}$) and "lattice rule" (lattice maps into $G(\overline{\mathbb{Q}})$), mention once that the Round 6 report calls them Rules A1 and A2, and replace the last sentence of the kill reason with:

  > The only escapes recorded take a pointwise zero-defect Schanuel instance as an explicit hypothesis (rank 3 for $\pi^\pi$ and ${}^4(22/7)$, rank 5 for ${}^4\pi$): the report's control drops the lattice rule, and `nonAlgTangent_gm3_escapes_lock1` records tangent directions with a transcendental coordinate.

### M7. Line 122: grid size and target

- "`6 -> 4` on the $4 \times 4$ grid $(1, \pi) \times (\log\pi, i)$" should read "`6 -> 4` for the $4 \times 4$ determinant on the $2 \times 2$ grid $(1, \pi) \times (\log\pi, i)$, $L = 4$" (`kronecker_order_drop_six_to_four_pi_grid`).
- "(e.g. $\eta = 5/2$ vs required $> 4$ …, gap $3/2$)": add "for the height-2 statement $\pi^\pi \in \mathbb{Q}$". The threshold 4 comes from $\operatorname{trdeg} \le 3$ under that hypothesis (`MOONSHOT_ZERO_DEFECT_REPORT.md` §4, table row 1). It is not the threshold for ${}^4\pi$.

### M8. Line 162: Philippon's theorem number

- The criterion is cited in the literature as Théorème 2.11 of the 1986 paper: F. Pellarin, "An introduction to Mahler's method for transcendence and algebraic independence", arXiv:1005.1216, cites "[Theorem 2.11]" of Philippon, *Publ. Math. IHÉS* 64 (1986), 5–52 (TeX source read 2026-11-30). I did not open Philippon's paper.
- **Fix.** "Théorème 2.11 (numbering from a secondary citation, arXiv:1005.1216)". `phase0_sources_and_log.md` Part A item 4 has the same "2.1" and says it was confirmed from Numdam and EuDML metadata, which cannot confirm a theorem number.

### M9. Line 71: two statements in the tree row

- "$\log\log T_k(r) \ge r$ for $k \ge 2$" needs $r \ge 1$. At $r = 1/2$, $T_2(r) = \tfrac12\exp(\tfrac12 e^{1/2}) \approx 1.14$ and $\log\log T_2(r) \approx -2.03$. At $r = 1$ it is an equality for $k = 2$. Add "for $r \ge 1$". The same omission is in `phase0_controls_benchmark.md` §5.4.
- "while $5$ and $7$ have extra divisors": for 5 this holds only at $k = 2$ ($m = 4, 19, 24$). Phase 0 §5.3: "For $k = 3, 4$, $5 \mid t_{k,m}$ exactly when $5 \mid m$ in this range." Replace with "the same fails for 7 at every $k \in \{2, 3, 4\}$ (e.g. $7 \mid t_{k,6}$) and for 5 at $k = 2$ (e.g. $5 \mid t_{2,4}$)".

### M10. Line 155: what "verified" covers

- Phase 0 checked the eleven references by web search. For print-only works, page and theorem numbers came from secondary citations (`phase0_sources_and_log.md`, opening of Part A). Its verification notes name metadata sources (Numdam, EuDML, Springer, Project Euclid, Math-Net.Ru), not full texts. M8 shows the check did not reach theorem numbers.
- **Fix.** Retitle to "Primary sources (Section 9; bibliographic data checked by web search on 2026-11-30)" and add: "Theorem and page numbers come from metadata and secondary citations. A card that relies on a statement opens the source first."

### M11. Line 82: item 1 leaves out a proved property of the countermodel

- **What is proved.** In the kernel-checked model with ${}^4\pi_K = N$, Schanuel's conjecture holds for every $\mathbb{Q}$-independent tuple of length at most 4: transcendence degree at least $n$ for every $n \le 4$ (`lock1_strongFourExp_insufficient_for_tet4_pi_cyclic_kernel`, last conjunct; also log entry 17 and item 3 of the brief, which lists `SC_≤4` for the ordered model only).
- **Why it matters.** A thinker who reads item 1 as written may propose, as a first lemma, a Schanuel instance on two, three or four points of the tower. It holds in the countermodel, so it is a decoy (`CLAUDE.md` §6.3).
- **Fix.** Add to the "Ruled out" bullet of item 1:

  > The model with ${}^4\pi_K = N$ also satisfies Schanuel's conjecture for every tuple of length at most 4 (`lock1_strongFourExp_insufficient_for_tet4_pi_cyclic_kernel`). A sub-target that is a Schanuel instance on four or fewer points holds in the countermodel. It is a decoy unless its chain contains a statement that is false there.

### M12. Line 142: item 14 is about enclosure-based evaluation, not about every method

- **The problem.** The kill reason is correct for a method whose only input about $\pi$ is an enclosure. Read alone, it looks like a lower bound on any computation or proof. Lens L1 asks for "a way to decide whether $\exp(\theta)$ is an integer without holding about $2.2 \times 10^{18}$ bits", and form F8 asks whether a shorter proof exists. `phase0_controls_benchmark.md` §4.3 says of its own estimate: "It is not a lower bound for every method".
- **Fix.** Add to item 14:

  > Scope: this bounds the precision of $\pi$ that a method working from an enclosure of $\pi$ must use. It is not a bound on the memory a method must hold, and not a lower bound on the length of a proof. Those are the questions of L1 and F8 and they are open.

## 2. Optional tightening

| # | Line | Suggestion |
|---|---|---|
| O1 | 77 | The graveyard maps only the 14 stop-list entries. Log entries 1 to 17 (Rounds 1 to 3) are not mentioned. One of them is a named mechanism a thinker in L8, L10 or L11 may rebuild: Roy's 2001 arithmetic criterion equivalent to Schanuel (`ROY_2001_EVALUATION.md` §4: "Exact restatement of `T2.2` (zero unconditional leverage)"; log entry 15). Add one pointer line |
| O2 | 25 | "a defect-1 configuration": the hypothesis gives transcendence degree at most 4, so defect at least 1 (exactly 1 in the barrier models). Part I calls the crux "a zero-defect statement at the tuple"; say both |
| O3 | 31 | "All eight forms are equivalent statements": F1 to F5 are equivalent. F6 is a consequence of the negation (refuting it proves the target), F7 is an identity, F8 is a framing. Part I's wording is looser; the brief can be exact without changing Part I |
| O4 | 40 | F6: Part I says "by the usual growth argument". The brief can cite the kernel-checked statement instead: `algIndep_towerUSix` (in the chart $u = \log x$) |
| O5 | 52 | A1: "satisfy every such algebraic statement" is wider than what is proved. Use the wording of item 1: "every statement true in all exponential fields with Schanuel defect at most 1". Nothing beyond that class is claimed for the models |
| O6 | 93 | Last sentence of item 3: $(\mathbb{C}, E_\sigma)$ is isomorphic to $(\mathbb{C}, \exp)$, so it is not a countermodel to the target. It shows that the isomorphism type does not see the metric position of $\pi$. The Round 6 report files it under Lock 4A, not Lock 2 |
| O7 | 107–108 | $T_x(z) = \sum_h ({}^h x) z^h$ clashes with $T_k(s)$ of F7. Rename the series, for example $G_x(z)$ |
| O8 | 126 | $\kappa_{\max}(r) = r/(r-1) < 2$ needs $r \ge 3$; at $r = 2$ it equals 2. Harmless here ($r \ge 4$) |
| O9 | 151 | The comparison with Nesterenko stresses $\lvert q\rvert \ll 1$ and $\log\pi > 1$. Nesterenko's theorem holds at every $0 < \lvert q\rvert < 1$, so smallness of $q$ is not the feature that matters. The features that differ are the ones the paragraph already lists: factorial denominators, infinite order, and no shared arithmetic point with $e^{ie^s}$. Drop "$\ll 1$" and "$> 1$" or say why they matter |
| O10 | 69 | Times and memory are those of guard 128 (guard 256: 10.8 s and 109 MiB; 55.9 s and 204 MiB) |
| O11 | 65 | Say that $t_2, t_3, t_{10}$ lie in $(1, 2)$; the decoys in $(3, 4)$ are the ones in the red-team suite |
| O12 | 88 | "all matrix-rank conjectures": Part I says "every named rank conjecture of that family". Prefer "every rank statement about such matrices that follows from `AIL`" |
| O13 | 114 | "NOT" in capitals: plain "not" (`CLAUDE.md` §6.10) |
| O14 | 186 | The appeal rule of §13 and "Lean checks in `Staging/` only" (§16) are not in the brief. Add them if thinkers see only the brief |

## 3. What was checked and found correct

- **Distance statement (line 7).** Matches the Lean statement: `LinearIndependent ℚ ![1, π, ^2π, ^3π]` and `SchanuelAtPiTower 4` imply the target. Matches `INDEX.md` and Part I §2.
- **Crux and framing facts (lines 16 to 25).** Faithful to Part I §2 and §3. The brief's "$6.66 \times 10^{17}$ digits" is supported by Phase 0 §2.4 (Part I says $6.6 \times 10^{17}$).
- **F1 to F8.** Each matches Part I §4. F5: $n = 2{,}213{,}275{,}961{,}092{,}431{,}622$ recomputed. F7: $T_k(s) = s\exp(T_{k-1}(s)) = s \cdot {}^k(e^s)$ checked by hand for $k = 1$ and by induction.
- **A1 to A6.** Each matches Part I §5. The addition "pinned to $3 < \pi < 4$" in A2 is supported by Phase 0 §2.5 and log entry 11.
- **Control table (lines 63 to 71).** Every number matches `phase0_controls_benchmark.md`, except the two statements of M9 and the note O10. The model estimates are marked as estimates. Recomputed with mpmath at 80 digits (not a certificate): $\lfloor{}^3\pi\log_2\pi\rfloor$, $p^*$, $\log_2 g'(\pi) = 67.0761$, $\log_2 f'(\pi) \approx \ldots 689.96$, $\log_{10} f'(\pi) = \ldots 524.15$, the integer and fractional part of ${}^3\pi$, the digit count of ${}^4 3$, $T! > (4\pi)^T$ from $T = 32$, $e^{-2\pi} = 0.001867$, $\log\pi = 1.14473$, $t_2 > e^{1/e}$.
- **Stop-list titles 1 to 14.** Each matches Part I §6 in scope, except item 12 (M1).
- **Kill reasons.** Every item was compared with `phase0_sources_and_log.md` Part B, and the sentences named in Section 1 with the underlying reports and Lean headers. Items 1, 2, 5, 8, 10, 11 and 14 match. Items 3, 4, 6, 7, 9, 12 and 13 match except as listed above. Items 5, 10 and 11 were compared with Part B only, apart from the two numbers below. The count 132,496 is claim N3 of `DOUBLE_LOCK_LAURENT_TRANSCENDENCE.md`. The figure $2.52 \times 10^{18}$ bits is claim C8 of `TOWER_DIOPHANTINE_FRONTIER_FABLE.md`. The red-team suite has super-roots within $10^{-100}$ of $\pi$ (`decoy_bases.py`, family `ultra_near_pi_fourth_super_root`).
- **Lean names.** These 22 are declarations in `Verified/`. Thirteen cited by the brief or by Phase 0, with the meaning given there: `linIndep_tet3_and_step5_implies_not_int_tet4`, `SatisfiesSchanuelDefect`, `structuralRank_of_ail`, `lock1c_structuralRank_insufficient_all_targets`, `universal_lock4c_holds_in_lock1_models`, `nonAlgTangent_gm3_escapes_lock1`, `metric_separation_theorem`, `hasDerivAt_anisoExp_iff`, `ordered_trig_collapse_shepherdson`, `towerU_jet_at_period_mem_adjoin`, `algIndep_towerUSix`, `no_2x2_product_grid_in_free_tower_height`, `coupled_pi_tower_logs_finrank_ge_four`. One whose statement is as cited but whose role the brief misreads (M2): `towerU_no_smallness`. Eight used in the replacement text of Section 1: `log_gain_cap`, `schwarz_gain_cap`, `towerU_growth_wall`, `o3_exp_no_smallness`, `towerU_jet_at_period`, `ordered_theoremB_base_step_unconditional`, `kronecker_order_drop_six_to_four_pi_grid`, `lock1_strongFourExp_insufficient_for_tet4_pi_cyclic_kernel`. Other names in the brief were not checked.
- **Obstruction log.** 31 entries; entries 18 to 31 are stop-list items 1 to 14 in order.
- **Section 5.** Consistent with Part I §7 (L5, L11) and audit §4.7, except M4. The honesty check is the first test of L11.
- **Section 6.** Authors, titles, venues, volumes and pages match `phase0_sources_and_log.md` Part A. Pólya's Satz I ($r^{1/2}M(r)/2^r \to 0$) agrees with two secondary surveys found by web search. Theorem numbers other than Philippon's were not checked.
- **Section 7.** Matches Part II §12 and §13.
- **Governance.** No exclamation marks and no tier words in the prose (tier words occur only inside file names). No count in a title or headline. The distance statement is accurate. The verification claims that needed correction are M5, M8 and M10.

## 4. Checks run, and their results

- Read in full: `CLAUDE.md` §0 and §6, `purposes_round7.md`, `ROUND7_CRUX_BRIEF.md`, `WAVE3_HANKEL_AND_ITERATED_EXP_AUDIT.md`, `phase0_sources_and_log.md`, `phase0_controls_benchmark.md`, `INDEX.md`, `ADMISSION.md`.
- Read in part, to check specific sentences: `ORDERED_EXP_BARRIER_STUDY.md`, `MOONSHOT_BEYOND_LOCK4_REPORT.md`, `MOONSHOT_ZERO_DEFECT_REPORT.md`, `DOUBLE_LOCK_LAURENT_TRANSCENDENCE.md`, `TOWER_DIOPHANTINE_FRONTIER_FABLE.md`, `ROY_2001_EVALUATION.md`, the Round 5 and Round 6 reports and park memos, `obstruction_log.jsonl`, and the headers or cited statements of nine `Verified/` modules.
- Searched `Verified/` for the 22 names above: all found. For these the statement was read, not only the name: `log_gain_cap`, `schwarz_gain_cap`, `towerU_growth_wall`, `o3_exp_no_smallness`, `linIndep_tet3_and_step5_implies_not_int_tet4`, `SatisfiesSchanuelDefect`, `metric_separation_theorem`, `nonAlgTangent_gm3_escapes_lock1`, `lock1_strongFourExp_insufficient_for_tet4_pi_cyclic_kernel`, and the first part of `universal_lock4c_holds_in_lock1_models`.
- Recomputed the numbers listed in Section 3 with mpmath at 80 digits, using the main checkout's interpreter. This is a plain evaluation, not an interval certificate.
- Two web searches (Philippon's theorem number; Pólya's Satz I) and one download (TeX source of arXiv:1005.1216).
- **Not run:** pytest, Gates 1 to 6, any Lean build, CI. This review touches no code, Lean file, contract or freeze. No commit is called verified in the sense of `CLAUDE.md` §6.8.
- **Not opened:** the original papers of Section 6. The other dead-mechanism reports named in the brief's source lines were not read beyond the sentences checked.

## 5. Notes for other owners

- **Owner:** Part I §6 heads entries 1 to 6 "Proved barren (kernel-checked barriers)". For entry 3 the end-to-end ordered model is `LLM-audited (unrefereed)`, and for entry 6 the last step is prose (M5). Part I is pinned; only the owner can change it. No change is needed for generation A if the brief carries the evidence lines of M5.
- **Coordinator:** `obstruction_log.jsonl` entry 29 carries the clause of M1; entry 30 says "the coefficient tet3(r) is transcendental" with target "tet4_rational or tet4_pi" (M3).
- **Phase 0 sources (`phase0_sources_and_log.md`):** Part A item 4 (M8); Part B item 12 reason 2 (M1); Part B item 10 says $\kappa_{\max}(r) < 2$ "for all $r \ge 2$" (O8); Part B item 3 presents the end-to-end ordered model as kernel-checked (M5).
- **Phase 0 controls (`phase0_controls_benchmark.md`):** §5.4, "$\log\log T_k(r) \ge r$" needs $r \ge 1$ (M9).

## 6. Ledger row (O5)

| Row | Novelty | Evidence | External / human gate | Literature check | Bearing |
|---|---|---|---|---|---|
| Review of the crux brief | `routine` | `LLM-audited (unrefereed)` | no | two web searches and one arXiv source, 2026-11-30 | `tool` (consumer: `R7.1`) |
