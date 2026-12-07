# Round 9, Move 3: decision (Claude Fable 5.2, strategist)

- **Written:** 2026-12-07; skeleton at 05:30Z, full text at 05:42Z, revised until 05:53Z, by `date -u` on this machine. The brief's clock ("about 05:30Z") ran ahead of this one by about 15 minutes at the start.
- **Distance:** unchanged. It is the Round 2 reduction. Nothing in this move can change it.
- **Answer to the brief.** Yes, the workers can attack the method gap directly, at one place: the first open case above Hermite–Lindemann where the answer is known on both sides. I expect a written account of what the missing method must contain, and not a proof.
- **The move:** a test bed, not a step. Target (T): $\pi$ and $e^{i\pi\sqrt2}$ are algebraically independent. Four orders in two stages, 10.5 worker-hours, about 6 hours of wall-clock time.
- **Bearing on ${}^4\pi$:** `none`, for every row of the move. It needs the owner's written extension (§2.9).
- **Evidence class:** every mathematical claim here is `LLM-audited (unrefereed)` unless a line names a source opened today or a computation.
- **Definitions for the workers:** `pitower/curriculum_memory/round9/fable/scratch/move3_definitions.md`.

## 1. What the brief asks, and what I answer

| Option in the brief | Ruling | Reason |
|---|---|---|
| Q3 as a test bed | **Taken**, at $z = i\pi\sqrt2$ | The one candidate with controls of the same shape on both sides (§2.3) |
| Q1 in a toy setting | **Taken as one order** (`toy`), not as the target | My paper check shows that a symmetry which moves the relation is enough to force a second one, and the tower relation has no known symmetry that moves it (§2.6). That it is also the only proved source is my expectation from recall. A worker should confirm or break it against the sources |
| Something better | **None found.** | I looked for one and say what I tried in §2.8 |

## 2. The move

### 2.1 The shape of the missing theorem (a restatement, not a result)

Moves 1 and 2 described the gap as "no theorem excludes defect exactly 1". The same gap reads differently along a curve.

- Take the six functions $t, \log t, t^t, {}^3t, {}^4t, e^{it}$. They are algebraically independent as functions (Ax). At $t = \pi$, the hypothesis ${}^4\pi = N$ gives two algebraic relations at one point: ${}^4t = N$ and $e^{it} = -1$. This system is not new to the record: Round 7 audited an auxiliary construction on it (`round7_ideas/L11/fable_kill_L11.md`, §3, §4 and §6). What I add is only the reading below.
- Consider an **all-points theorem**: at every point of the curve where the five exponents are $\mathbb{Q}$-linearly independent, at most one algebraic relation holds among the six values. The target follows from it **together with** the linear independence of $1, \pi, \pi^\pi, {}^3\pi$ over $\mathbb{Q}$, which is what makes the theorem apply at $t = \pi$ and is not known (`statement_v2.md` §1). This is Schanuel's inequality on the tower tuple, read as one fibre of a family. It is the Round 2 reduction in other words, with both of its hypotheses, and moves nothing.
- Theorems of exactly this shape exist. Hermite–Lindemann is the all-points theorem for $(z, e^z)$. Nesterenko 1996 is the all-points theorem for $(q, P, Q, R)$: for every $q$ in the punctured disc, at least three of the four values are independent.
- No all-points theorem is known to me for two E-like functions. The ladder:

| Rung | System | Status |
|---|---|---|
| 0 | $(z, e^z)$ | proved (Hermite–Lindemann) |
| 1 | $(z, e^z, e^{\beta z})$, $\beta$ quadratic | open. Proved at algebraic points (Lindemann–Weierstrass) and, for imaginary quadratic $\beta$, at $\xi \in \mathbb{Q}^\times i\pi$ (Nesterenko, by a modular detour) |
| 2 | $(z, e^z, e^{e^z})$ | open; at $\xi = i\pi$ it is the independence of $e$ and $\pi$. I know no named $\xi \ne 0$ at which it is proved (recall) |
| 4 | the tower system above | open; it gives the target only with the linear independence of $1, \pi, \pi^\pi, {}^3\pi$, also open |

The method that is missing is the one that climbs from rung 0 to rung 1. Rung 1 is where I place the test bed.

### 2.2 The target

> **(T)** $\pi$ and $e^{i\pi\sqrt2}$ are algebraically independent over $\mathbb{Q}$.

- This is Q3 of `statement_v2.md` at $z = i\pi\sqrt2$: $\delta(\mathbb{Q}i\pi + \mathbb{Q}i\pi\sqrt2) = 0$. It is outside Nesterenko's family, which needs $z/\pi \in \mathbb{Q}^\times\sqrt{d} + \mathbb{Q}i$.
- It is a named open problem, not ours: the case $\alpha = -1$, $\beta = \sqrt2$ of the conjecture attributed to Gel'fond that $\log\alpha$ and $\alpha^\beta$ are algebraically independent (Waldschmidt, Open Diophantine problems, arXiv:math/0312440; I opened the TeX source today and read that passage). Whether anything was proved on it after 2004 is Task 1 of order `sources`.
- Scope of a method: the all-points form of rung 1 for real quadratic $\beta$ (definitions file, §3).
- A 60-second probe found no cheap refutation: PSLQ at 400 digits finds no integer relation of total degree at most 5 with coefficients up to $10^6$ between $\pi$ and $\cos(\pi\sqrt2)$; a planted relation was recovered; the same search on $(\pi, e^\pi)$ finds none, as it must (`fable/scratch/move3_target_probe.py`, about 9 seconds, not a certified computation).

### 2.3 Why this $z$

One criterion: the test bed must have a place where the same statement is a theorem, so that a construction can be run where the answer is known before it is run where it is not.

| Candidate $z$ | Numbers | Positive control of the same shape | What fails today |
|---|---|---|---|
| $i\pi\sqrt2$ | $\pi$, $e^{i\pi\sqrt2}$ | yes, two: $\beta = -i$ (Nesterenko) and algebraic $\xi$ (Lindemann–Weierstrass) | Classical route (functions $z, e^z, e^{\beta z}$ on the points $\mathbb{Z}[\beta]\,i\pi$): a quantitative shortfall, it gives degree 1. Modular route: a missing structure, since $q = e^{2\pi i\tau}$ with real $\tau$ lies on $\lvert q\rvert = 1$ |
| $1$ | $\pi$, $e$ | none | Exponents with a transcendental ratio. The grid $(1, i\pi) \times (1, i\pi)$ creates a third number: by Brownawell and Waldschmidt, $e$ and $\pi$ are independent or $e^{\pi^2}$ is transcendental (as read by the Opus referee; originals not opened) |
| $\pi^2$ | $\pi$, $e^{\pi^2}$ | none | The same theorem, with $e$ as the extra number. Even the transcendence of $e^{\pi^2}$ is open ([Wal], source opened) |
| $\log\pi$ | $\pi$, $\log\pi$ | none | Nothing: the irrationality of $\log\pi$ is open (Move 1, order `one-point` §3) |

- **The tension, stated plainly.** The candidate with a method nearby is far from the tower: its two exponents have an algebraic ratio, and the tower has none. The candidates close to the tower ($z = 1$, $z = \log\pi$) have no method and no control. I choose the first, because a test bed without a control cannot tell a correct construction from a wrong one.
- **The variant one rank smaller** is not taken: at rank 1 the statement is Hermite–Lindemann, which is proved.

### 2.4 Bearing

- **`none`.** (T) holds in the Bays–Kirby model over the tower base for every $N$, because its span does not contain the tower span (`statement_v2.md` §3, last sentence). Under `CLAUDE.md` §6.3 it is a decoy sub-target. Nothing is frozen and no Lean target is created.
- **Would a proof of (T) extend to the tower?** Not as far as I can see. A method at rung 1 may use the ring $\mathbb{Z}[\beta]$ acting on the exponents. The tower has transcendental ratios and nested exponents (rungs 2 and above). So even full success here is the first instance of a tool and not a step. The breaker is asked to name the first place where an extension would stop.

### 2.5 Mechanism

None is proved. Two mechanisms are known to count a transcendental quantity in full, and (T) has neither.

1. **At algebraic points:** linear forms and the Galois conjugates of the point (Lindemann–Weierstrass). Here $\xi = i\pi$ is transcendental.
2. **At CM points:** functions of $q$ with integer coefficients of polynomial growth, a ring closed under $q\,d/dq$, and a multiplicity estimate (Nesterenko). Here $\lvert q\rvert = 1$.

**Why the exponential function alone falls short.** The record has the count for the tower system (`round7_ideas/L11/fable_kill_L11.md` §3.2, `LLM-audited`): with $n$ functions whose Taylor coefficients carry $n$ factorial, an order of vanishing $M$ costs about $M\log M$ in logarithmic height and buys smallness of the same order, and the criterion (degree at least $k + 1$ needs smallness far above $D^k(D + \log H)$) gives $k + 1 < (n+1)/2$. For $P, Q, R$ the entries are integers of polynomial growth and the count gives $n - 1$. At rung 1, $n = 3$ and the one-point count gives degree 1 and no more. So the feature to replace is "height far below smallness" (F1 of the definitions file).

**Where the denominators sit (not in the record in this form; small; `LLM-audited`).** Lemma D of §2.6 says that no change of variable removes them for the pair $(e^z, e^{\beta z})$, and that they sit exactly at the primes that are inert in $\mathbb{Q}(\beta)$. In the chart $e^z = 1 + q$ the second function is $(1+q)^\beta$, and there the statement is the classical integrality criterion for the binomial series. An exact check agrees: for $\beta = \sqrt2$ the coefficient of $q^n$ carries the full power of $p$ in $n$ factorial at $p = 3, 5, 11, 13$ and no $p$ at $p = 7, 17, 23$; for $\beta = i$ the same with $3, 7, 11$ against $5, 13, 17$; for $\beta = 3/2$ no odd prime occurs (`fable/scratch/move3_chart_check.py`, exact, one implementation). The control P1 has the same obstruction as the target, and there the theorem is true.

**How the modular proof avoids them (from recall of the proof's shape; `structure` Task 1 checks it).** It never expands the pair of exponentials. Its functions $P, Q, R$ have integer coefficients in $q$ whatever $\beta$ is, and the theorem holds at every $q$. The number $e^{\pi\sqrt{d}}$ enters only as the evaluation point $q$, and $\pi$ enters only as a value, through a period of a CM curve. So the arithmetic of the proof is unrelated to the inert primes; complex multiplication is used at the evaluation step alone.

**The question the move asks.** For real quadratic $\beta$ the same recipe needs functions with arithmetic expansions that can be evaluated at a point given by $\theta$, which lies on $\lvert q\rvert = 1$, and whose values there are given by $\pi$ and at most one further named number. Is there such an object? Candidates I can name from recall, none with a transcendence theorem known to me: Shintani's double sine function, whose difference equations have the coefficients $2\sin(\pi z)$ and $2\sin(\pi z/\beta)$; Faddeev's quantum dilogarithm, which is defined on $\lvert q\rvert = 1$; expansions of quantum modular type at roots of unity. A speculation of mine, unverified and not to be taken as a premise: in the multiplicative group, multiplication by $\beta$ is integral only at the split primes, while on the formal group of a CM curve it is integral at the inert primes too; a one-dimensional formal group over $\mathbb{Z}$ with multiplication by a real quadratic $\beta$ may exist (Honda's classification), with no known analytic tie to $e^z$.

### 2.6 First lemma, testable in an hour

There is no first lemma towards a proof of (T): no proof route is known. What can be tested in an hour is a pair of statements about the control. They say what a route must do, and they decide whether a construction is read at all.

> **Lemma C (the control separates the known routes).** At the control P1, where the conclusion is a theorem ($\pi$ and $e^\pi$ are independent):
> - (C1) the one-point construction (an auxiliary polynomial in $z, e^z, e^{-iz}$ that vanishes to high order at $0$ and is evaluated at $i\pi$) does not reach degree 2 by Gel'fond's or Philippon's criterion for any choice of its parameters, and the reason is F1;
> - (C2) Nesterenko's proof reaches it only together with a third number, a period of the CM curve, and yields no sequence of polynomials in $\pi$ and $e^\pi$ alone;
> - (C3) no proof of the independence of $\pi$ and $e^\pi$ that uses the exponential function alone is in the literature (recall).
>
> **Lemma D (no arithmetic chart at rung 1).** Let $\beta$ be a quadratic irrational, $s(q) = s_mq^m + \dots \in q\mathbb{Q}[[q]]$ with $s_m \ne 0$, and $p$ an odd prime that is inert in $\mathbb{Q}(\beta)$, with $s_m$ and the discriminant of $\mathbb{Z}[\beta]$ prime to $p$ and $\beta$ integral at $p$. Then $e^{s(q)}$ and $e^{\beta s(q)}$ are not both $p$-integral.

- **Proof sketch of Lemma D** (on the model of Lemma 6.1 of the L11 file; `LLM-audited`). Let $\sigma$ be the Frobenius of the unramified quadratic extension of $\mathbb{Q}_p$. By the Dieudonné–Dwork lemma (standard, not opened; needed here over that extension), integrality of $u = e^s$ gives $s(q^p) - p\,s(q) = p\,a(q)$ with $a$ integral, and integrality of $e^{\beta s}$ gives $\beta^\sigma p\,a(q) + p(\beta^\sigma - \beta)s(q) \in p\,q\,\mathcal{O}[[q]]$. Since $\beta^\sigma - \beta$ is a unit, $s$ is $p$-integral. But $s = \log u$ has the coefficient $s_m^p/p$ plus an integral number at $q^{mp}$. Contradiction. At a split prime $\beta^\sigma = \beta$ and nothing follows; for rational $\beta$ likewise.
- **How the two lemmas are tested in an hour.** (C1): apply the table of L11 §3.2 at $n = 3$, in one paragraph. Whether interpolation on the points $\mathbb{Z}[i]\,i\pi$ changes the count is a separate question, asked of the worker with L11 §6.7 as the starting point; C1 does not claim it. (C2): a reading of Nesterenko's corollary. (C3): a search. Lemma D: check the proof and the form of the Dieudonné–Dwork lemma used, and extend the exact check to one more chart. Each is true or false today.
- **Decoys of the test bed.** Lemma D is false for rational $\beta$ (control N1), as it must be: $(1+q)^2$ and $(1+q)^3$ are both integral. Any construction for (T) must also fail under the rescaled exponential $e^{\pi z/3}$ at the point $3i$ (control N2).
- **What they buy.** If C1 to C3 and D hold, a new idea for (T) has a fixed, cheap entrance test: reprove the independence of $\pi$ and $e^\pi$ without the period, and say how it avoids the denominators at the inert primes. If C3 is false, the exponential-only proof is the method, and it is read at $\sqrt2$ at once.
- **I own one overlap.** (C1) is an exponent comparison, the kind of task I declined in Move 1 §2.7. Here it is one paragraph taken from the record, at a point where the theorem is true and proved by another route, and no order may extend it.

**Paper check of the Q1 toy, done here** (the order `toy` confirms or breaks it). $\delta$ is submodular: $\delta(A + B) + \delta(A \cap B) \le \delta(A) + \delta(B)$. Hence:

- If $\delta \ge -1$ everywhere, $\delta(D) = -1$ and $\delta \ge 0$ on proper subspaces of $D$, then every $V$ with $\delta(V) = -1$ contains $D$. So $D$ is unique and every automorphism of the exponential field maps it to itself.
- In the other direction: an automorphism $\sigma$ with $\sigma D \ne D$ gives $\delta(D + \sigma D) \le -2$. This is "one forbidden relation forces a second", and it needs something that moves the relation.
- In $\mathbb{C}$ the known automorphisms of $(\mathbb{C}, \exp)$ are the identity and complex conjugation, and conjugation maps the tower span to itself. So this route gives nothing for the tower, and the question for the toy settings is what does the moving there.

### 2.7 Odds, stated once

Below 1 in 1,000 that this move proves (T). Below 1 in 100 that it produces a structure that passes the four controls on paper. About 1 in 2 that order `sources` corrects at least one statement that the record holds from recall. I give no figure for the target of the project.

### 2.8 What I looked for under "something better", and did not find

- **A statement near the tower with a control.** None: every named instance at rungs 2 and above is open at every named point I know.
- **A symmetry that moves the tower relation.** None (§2.6). Other branches of the logarithm create new numbers; multiples of the exponent stay in the same span; ${}^5\pi = \pi^N$ re-enters $\mathbb{Q}(\pi)$, but the hypothesis says nothing about the next value ${}^6\pi$. The Galois group fixes the relation because $-1$ and $N$ are rational (`round7_ideas/L8/kill_L8.md`, line 136).
- **The unit of $\mathbb{Z}[\sqrt2]$ as a Mahler-type symmetry.** Multiplication by $1 + \sqrt2$ maps the point lattice to itself and acts on $(e^z, e^{\beta z})$ by a monomial map. It leaves the field $\mathbb{Q}(\pi, \theta)$ unchanged, so it transports no relation; and the functional equation alone holds for every rescaled exponential, so it fails control N2.
- **Definability.** If ${}^4\pi = N$ then $\pi$ is definable without parameters in the real exponential field. This is in the record (`round7_ideas/L12/kill_L12.md`, line 92), and no named real number is proved undefinable there (Move 1, order `literature`, row 5c).

### 2.9 What changed since Move 2, and what the owner must grant

- In Move 2 §2.6 I did not fund "a new exactness theorem at rank 2 as a template for a method", and in §2.8 item 4 I said `CLAUDE.md` §6.3 bars it. **The mathematics has not changed.** What changed is the question: the coordinator now asks whether the gap can be attacked directly and accepts bearing `none`. The choice of $z$ also differs from the two I named then, for the reason in §2.3.
- **The move needs the owner's written word on two rules.**
  1. **§6.5.** Every row is `none`. The move costs 10.5 worker-hours, and 13.5 if the conditional order runs. The cap is 10% of the round's compute. By my estimate from the budgets of Moves 1 and 2 (about 21 worker-hours, plus the strategy seats; not measured), the cap allows between 3 and 4 worker-hours.
  2. **§6.3.** (T) is a decoy sub-target with no chain to the target. The move freezes nothing and writes only reports, which is what the `Scouting` mode allows; naming the mode is the owner's decision.
- **Without the extension:** run order `sources` alone (2 hours). It fits under the cap by my estimate and corrects the record whatever else happens. I have no move with a bearing to offer in its place: Moves 1 and 2 closed the search over statements.

### 2.10 Not new

- (T) is Gel'fond's problem. The all-points reading in §2.1 is Schanuel's inequality on a family, and the Round 2 reduction is one fibre of it.
- Methods at transcendental points have a classical name: fields of finite transcendence type (Lang) and Gel'fond's method. The record has them in `round7_ideas/L3/fable_kill_L3.md` §5 (line 98) and `round7_ideas/L7/fable_kill_L7.md` (line 58), both from recall or search snippets. Staged statements of small transcendence degree on a $2 \times 3$ grid are in `HOURLY_TOP10_GUIDELINES.md` (lines 383 and 438).
- The height count, the base-blindness of a construction at an arithmetic point, and a chart lemma of Dieudonné–Dwork type for $e^s$ and $e^{se^s}$ are in `round7_ideas/L11/fable_kill_L11.md` (§3.2, §5, Lemma 6.1), in the L5 files, in log entries 36 and 42 and in `ROUND7_DISCOVERY_REPORT.md` (line 196). They concern the tower system and killed the construction there. Lemma D uses the same method for the pair $(e^s, e^{\beta s})$ and adds where the denominators sit. I do not call it new: in the chart $1 + q$ it is the classical criterion for the binomial series. It is not in the record: "p-curvature", "formal group" and "Honda" have no hit, and "inert" has no hit about primes.
- "Amplification needs a group orbit" is recorded for two methods: `round8_swarm/wave5/w5_a4_devaney_pilawilkie_probe.py` (lines 613 to 617: one Galois conjugate, so no amplification) and `round7_ideas/L8/kill_L8.md` (line 136). The submodularity argument of §2.6 is standard for predimensions; `statement_v2.md` §3 uses it.
- The function-field neighbours are in `round7_ideas/L9/neighbour_table.md` (rows F2a to F2c). They concern the Carlitz tower and logarithms of algebraic points. The question of order `toy`, Task 3, is a different one: the Carlitz exponential at a quadratic multiple of the period.
- Searches are listed in §5.

## 3. Work orders

**Common to all four orders.**

- Model: Claude Opus 5.5, except `breaker` (see there). No git command, not even a read-only one. No subagent. No Lean.
- Each worker first reads `pitower/curriculum_memory/round9/fable/scratch/move3_definitions.md`. It holds the rules, the target (T), the four controls, the feature list F1 to F4 and the definition of a find (H1 to H3).
- Output folder: `pitower/curriculum_memory/round9/move3/<order-id>/`; main file `report.md`, written within the first 30 minutes and updated. Write nowhere else.
- Every report ends with the checks run and the checks not run. No sentence may say or suggest that the work bears on ${}^4\pi$.

| Stage | Order | Can find? | Time box | Starts |
|---|---|---|---|---|
| 1 | `sources` | yes (H1) | 2 h | at once |
| 1 | `structure` | yes (H2) | 3 h | at once, in parallel |
| 1 | `toy` | yes (H3, or the function-field theorem) | 3 h | at once, in parallel |
| 2 | `breaker` | only by breaking a claim or a candidate | 2.5 h | when the three Stage 1 reports exist, or 3.25 hours after Stage 1 began |

**Budget.** 10.5 worker-hours, about 6 hours of wall-clock time. If the coordinator must cut: drop Task 3 of `structure` and Task 4 of `toy`. Do not drop `sources` or `breaker`. All orders must end by `2026-12-07T20:30Z`.

### Order `sources`

- **Worker, output and rules.** Claude Opus 5.5. Write only in `pitower/curriculum_memory/round9/move3/sources/`; main file `report.md`. This order needs web access; if you have none, write that in `report.md` and stop. The rules and every definition are in the definitions file.
- **Goal.** Replace recall by sources for every theorem this move leans on, and decide whether (T) or a neighbour of it is proved.
- **Inputs.**
  - The definitions file (read first), and §2 of `pitower/curriculum_memory/round9/fable/move3_decision.md`.
  - `pitower/curriculum_memory/round9/move2/referee/report.md`, lines 58 to 80 (what the referee read on Brownawell and Waldschmidt, and what it did not open).
  - `pitower/curriculum_memory/round9/move1/second-fact/report.md`, rows 1, 2, 9 and 12; `pitower/curriculum_memory/round9/move1/one-point/report.md`, the table of §1.
  - `pitower/curriculum_memory/round7_ideas/L3/fable_kill_L3.md`, §5 (a condition quoted from a search snippet).
  - External, to fetch. Titles marked (r) are from recall: confirm that each exists before you use it.
    - M. Waldschmidt, Open Diophantine problems, arXiv:math/0312440 (the passage on Gel'fond's and Schneider's problems, and the paragraph on the "technical hypothesis").
    - W. D. Brownawell, J. Number Theory 6 (1974) 22–31; M. Waldschmidt, J. Number Theory 5 (1973) 191–202.
    - Yu. V. Nesterenko, Sb. Math. 187 (1996) 1319–1348; Nesterenko and Philippon (eds.), Introduction to Algebraic Independence Theory, Lecture Notes in Math. 1752 (r), chapters 3, 13 and 14.
    - P. Philippon, Indépendance algébrique et K-fonctions, J. reine angew. Math. 497 (1998) (r).
    - M. Waldschmidt, Hardy–Ramanujan J. 21 (1998) 27–34.
- **Task 1, the target (about 30 minutes).** Is (T) open as of today? Quote the conjecture from the source. List every proved case of "$\log\alpha$ and $\alpha^\beta$ are independent" for quadratic $\beta$, and anything after 2004 on real quadratic $\beta$.
- **Task 2, the $2 \times 2$ theorem (about 40 minutes).** State the theorem of Brownawell and of Waldschmidt with every hypothesis, from the papers or from a source that quotes them in full. Then decide: on the grid $x = (1, \beta)$, $y = (i\pi, \beta i\pi)$ with $\beta$ quadratic, which hypothesis fails? My inference: a statement with no further hypothesis would have proved the independence of $\pi$ and $e^\pi$ in 1973, so one must fail. Name it, or show that the inference is wrong. State the conditions $d\ell \ge 2(d + \ell)$ and its two variants exactly, with what each concludes.
- **Task 3, all-points theorems (about 30 minutes).** State Nesterenko's theorem and Philippon's criterion for K-functions with their hypotheses. Is any theorem of this shape proved for a system that contains two algebraically independent E-like functions, or for Mahler functions at transcendental points? Is the transcendental-point form of Siegel–Shidlovskii (at least $m$ of the $m + 1$ numbers $\xi, f_1(\xi), \dots, f_m(\xi)$ independent) stated anywhere as a theorem or as a conjecture?
- **Task 4, claim C3 (about 20 minutes).** Find a statement by a specialist on whether the independence of $\pi$ and $e^\pi$ has a proof that uses the exponential function alone. Quote it with its date, or say none was found and where you looked.
- **Deliverable.** `report.md`: at the top any find H1; then one table (statement, source, location, "full text", "abstract only", "secondary" or "recall", and whether this file's wording was right); then the list of corrections to `move3_decision.md` and to the record.
- **Pass (a find).** A statement of type H1 with the source read in full text.
- **Kill.** No such statement. Write one line: "(T) is open as of" the date, the proved neighbours, and what could not be reached.
- **Time box.** 2 hours.

### Order `structure`

- **Worker, output and rules.** Claude Opus 5.5. Write only in `pitower/curriculum_memory/round9/move3/structure/`; main file `report.md`. Web access is needed for Task 2. The rules and every definition are in the definitions file.
- **Goal.** Decide Lemmas C and D, and decide whether any known object for real quadratic $\beta$ can take the place that the CM curve and its modular forms hold for imaginary quadratic $\beta$.
- **Inputs.**
  - The definitions file (read first), and §2.5 and §2.6 of `pitower/curriculum_memory/round9/fable/move3_decision.md`.
  - `pitower/curriculum_memory/round7_ideas/L11/fable_kill_L11.md`: §3.2 (the count), §5 (base-blindness), Lemma 6.1 in §6.1 (the chart lemma), §6.7. Cite it; do not redo it.
  - `pitower/curriculum_memory/round9/fable/scratch/move3_chart_check.py` (the exact check of Lemma D in one chart).
  - `pitower/curriculum_memory/round9/move1/one-point/report.md`, §2.3 (the modular chart) and §3 (the paragraph on Nesterenko's count).
  - `pitower/curriculum_memory/round7_ideas/L2/genB_resurrection_L2.md`, the table row C-RM (line 173): a real-multiplication object that lives in $\mathbb{C}_p$, already set aside.
  - `pitower/curriculum_memory/round9/move3/sources/report.md` if it exists when you need a statement; otherwise fetch the source yourself and say so.
  - External, all from recall; confirm that each exists before you use it: T. Shintani, On a Kronecker limit formula for real quadratic fields (1977); N. Kurokawa and S. Koyama, Multiple sine functions (2003); L. Faddeev, Discrete Heisenberg–Weyl group and modular group (1995); D. Zagier, Quantum modular forms (2010); Yu. Manin, Real multiplication and noncommutative geometry (2004).
- **Task 1, Lemmas C and D (about 75 minutes).** Decide them on paper.
  - C1 (10 minutes): apply the table of L11 §3.2 at $n = 3$ and the control P1, in one paragraph. Then say in three lines whether interpolation on the points $\mathbb{Z}[i]\,i\pi$ changes the count, starting from L11 §6.7. Do not optimise it and do not run it at any other point.
  - C2 (25 minutes): from Nesterenko's theorem and its corollary, say how $\pi$ and $e^\pi$ enter (as a value and as the evaluation point), which third number enters with them, and why it cannot be removed inside the proof. Confirm or correct the paragraph "How the modular proof avoids them" of §2.5.
  - D (30 minutes): check the proof sketch line by line, with the exact form of the Dieudonné–Dwork lemma over an unramified extension, from a source. Extend the exact check to the chart $e^s = 1/(1-q)$ at $p = 3, 5, 7$. The breaker recomputes; do not go further.
  - (10 minutes) Correct the feature list F1 to F4 of the definitions file: which features does the modular proof use, and which does the exponential function alone lack?
- **Task 2, candidates at $\lvert q\rvert = 1$ (about 75 minutes).** For each object below give one row: definition; its functional or differential equations; F1, F2, F3, F4 (yes, no or unknown, with a reason); whether a special value lies in the algebraic closure of $\mathbb{Q}(\pi, \theta)$ with at most one further named number; the two negative controls N1 and N2; any transcendence result on its values. About ten minutes a row; write "unknown" where a row needs more.
  1. The double sine function with periods $(1, \beta)$, and Shintani's products over a fundamental domain of the unit group.
  2. Faddeev's quantum dilogarithm at $q = e^{i\pi b^2}$ with $b^2$ real quadratic.
  3. Quantum modular forms and expansions at roots of unity.
  4. Hilbert modular forms for $\mathbb{Q}(\sqrt2)$ and their expansions at a cusp.
  5. The monomial map given by the unit $1 + \sqrt2$ on $(e^z, e^{\beta z})$. My claim in §2.8 is that it fails N2; confirm or refute.
  6. A one-dimensional formal group over $\mathbb{Z}$, or over $\mathbb{Z}[\sqrt2]$ with finitely many primes inverted, with multiplication by $\beta$ (Honda's classification; recall, and a speculation of mine). Does one exist? Is its exponential an analytic function with any tie to $e^z$ and $e^{\beta z}$?
  7. One object of your own choice.
  - For every row, add one column: how does the object avoid the denominators of Lemma D? By never expanding the second exponential, as I read the modular proof, or in another way, or not at all?
- **Task 3, a first lemma (about 30 minutes, only if a row has F1 and F2).** Write the first statement a proof would need (a multiplicity estimate, or the non-vanishing of one determinant), and run the same recipe at the control P1, where the modular answer is known.
- **Deliverable.** `report.md`: a verdict on Lemma C and one on Lemma D (`HOLDS`, `HOLDS WITH CORRECTION` or `FAILS AT` a named clause or step); the table of Task 2; a find H2 at the top if there is one. Scripts and outputs in the folder.
- **Pass (a find).** A row with F1 to F4 that passes the four controls on paper. It is a candidate mechanism in the sense of `CLAUDE.md` §6.11 and nothing more.
- **Kill.** No such row. For each object, name the feature that fails. Write one line: "no known object for real quadratic $\beta$ has the arithmetic feature that the modular proof uses", with the date, or the corrected form of that line.
- **Time box.** 3 hours.

### Order `toy`

- **Worker, output and rules.** Claude Opus 5.5. Write only in `pitower/curriculum_memory/round9/move3/toy/`; main file `report.md`. Web access is needed for Tasks 2 and 3. The rules and every definition are in the definitions file.
- **Goal.** Decide, in settings where the answer is known, when one algebraic relation forces a second, and why. Decide whether the reason can exist for the exponential function at a transcendental point.
- **Inputs.**
  - The definitions file (read first), and §2.6 of `pitower/curriculum_memory/round9/fable/move3_decision.md` (the paper check).
  - `pitower/curriculum_memory/round9/move2/outside-statement/statement_v2.md`, Question 1 and §3.
  - `pitower/curriculum_memory/round9/move1/second-fact/report.md`, §4; `pitower/curriculum_memory/round9/move1/one-point/report.md`, §3.
  - Earlier work to cite and not to repeat: `pitower/curriculum_memory/round7_ideas/L9/neighbour_table.md`, rows F2a to F2c and M4; `pitower/curriculum_memory/round8_swarm/wave5/w5_a4_devaney_pilawilkie_probe.py`, lines 605 to 620.
  - External, from recall unless marked; confirm each: F. Beukers, Ann. of Math. 163 (2006) 369–379 (in the references of `statement_v2.md`); M. Papanikolas, Invent. Math. 171 (2008) 123–174; C.-Y. Chang and J. Yu, Adv. Math. 216 (2007) 321–345; C.-Y. Chang and M. Papanikolas, J. Amer. Math. Soc. 25 (2012); V. Bosser and F. Pellarin on Drinfeld quasi-modular forms (2008, 2009); M. Ably, L. Denis and F. Recher on the Drinfeld modular invariant (1999).
- **Task 1, the paper check (about 30 minutes).** Prove or refute the two bullets of §2.6: submodularity of $\delta$; uniqueness of a minimal subspace with $\delta = -1$ when $\delta \ge -1$ everywhere; the statement for an automorphism that moves it. Say whether "$\delta \ge -1$ everywhere" can be weakened.
- **Task 2, the table (about 60 minutes).** One row for each setting in which "one relation forces more" is a theorem. Give the statement with its source, what moves the relation, whether the group is commutative, and the hypothesis that a point with transcendental coordinates lacks.
  1. Lindemann–Weierstrass (conjugates of the exponents).
  2. Values of E-functions at algebraic points: transcendence degree equal to the dimension of the differential Galois group (Siegel–Shidlovskii; Beukers 2006).
  3. Mahler functions (Philippon; Adamczewski–Faverjon).
  4. Periods and quasi-periods of Drinfeld modules: with and without complex multiplication (Chang–Papanikolas), and the general theorem of Papanikolas.
  5. Periods of elliptic curves: what is proved (Chudnovsky) against what is conjectured.
  6. Counting with Galois orbits (Pila–Zannier).
  7. Ax's theorem for functions.
  - Then answer: is there a row in which nothing moves the relation? Is there a row with a commutative group in which a relation that is not linear in the exponents forces a second one?
- **Task 3, the function-field control for (T) (about 60 minutes).** Let $\tilde\pi$ be the Carlitz period, $e_C$ the Carlitz exponential, and $\beta$ quadratic over $\mathbb{F}_q(\theta)$.
  - Is "$\tilde\pi$ and $e_C(\beta\tilde\pi)$ are algebraically independent" proved? Answer separately for the case where the place at infinity does not split in $\mathbb{F}_q(\theta, \beta)$ (the analogue of imaginary quadratic) and the case where it splits (the analogue of real quadratic, with $\beta$ in the completion at infinity).
  - Is the Drinfeld analogue of Nesterenko's all-points theorem proved?
  - If the split case is proved, write its mechanism in ten lines and say which step has no analogue in characteristic 0. This would be a find.
- **Task 4, verdict (about 30 minutes).** One sentence of the form "a second relation is forced exactly when …", tested against every row. Then its height-2 transplant: what would have to move the relation "$\pi^\pi$ is algebraic"?
- **Deliverable.** `report.md`: any find at the top; the verdict on the paper check; the table; the answers of Task 3 with sources; the sentence of Task 4.
- **Pass (a find).** H3, or a proved split case in Task 3 with its mechanism.
- **Kill.** Every row has a group that moves the relation, and none acts at a transcendental point of the exponential function. Write one line: "amplification is proved only where a group moves the relation; the tower relation has no known symmetry that moves it", with the date.
- **Time box.** 3 hours.

### Order `breaker`

- **Worker, output and rules.** **Gemini 4 Neon `xhigh` if it is available**, so that the breaker is of another model family than the author of this file and the Stage 1 workers. If Neon is not available: Claude Opus 5.5 in a fresh context, and the report says so on its first line. Write only in `pitower/curriculum_memory/round9/move3/breaker/`; main file `report.md`. Scripts and their outputs go in the same folder. The rules and every definition are in the definitions file.
- **Goal.** Break the claims of this file and whatever Stage 1 found.
- **Inputs.**
  - The definitions file (read first), and all of `pitower/curriculum_memory/round9/fable/move3_decision.md`.
  - The three Stage 1 reports under `pitower/curriculum_memory/round9/move3/` (`sources`, `structure`, `toy`). If one is missing when you start, say so and attack this file's version of its claims.
  - `pitower/curriculum_memory/round9/fable/scratch/move3_target_probe.py` (the 60-second probe).
  - `pitower/curriculum_memory/round9/move2/outside-statement/statement_v2.md`, §3 (why a span that does not contain the tower span has $\delta \ge 0$ in the model).
- **Task 1, the target and the controls (about 40 minutes).**
  - Try to prove (T) from known theorems, or to find it proved. Check that it is outside Nesterenko's family.
  - Check each of the four controls: is the stated truth right, and does N2 really make the claim false?
  - Recompute the probe by a second method (`mpmath.iv` or `gmpy2` with directed rounding, 600 digits, total degree at most 6), with a planted relation as positive control. A relation that survives 1,200 digits goes to the top of the report.
- **Task 2, the ladder and the bearing (about 30 minutes).** Attack §2.1 and §2.4.
  - Is the all-points reading of the tower correct, with the right exceptional points? Is rung 2 really unproved at every named point?
  - Is (T) true in the Bays–Kirby model over the tower base, so that the bearing is `none`?
  - Suppose (T) were proved by a method with features F1 to F4. Name the first step at which the same method stops for $(z, e^z, e^{e^z})$, and for the tower system.
- **Task 3, Lemmas C and D and the candidates (about 40 minutes).** Attack each clause of Lemma C. Attack Lemma D: look for a chart, a prime or a $\beta$ at which it fails, and recompute the exact check with your own code. Run every candidate row of `structure` through the four controls yourself. Propose one candidate that `structure` did not list and run it through the same test.
- **Task 4, the toy (about 30 minutes).** Attack the paper check of §2.6 and the verdict sentence of `toy`. Look for a proved amplification in which nothing moves the relation. Check the function-field answers against their sources.
- **Deliverable.** `report.md` with one verdict (`KILLED`, `WOUNDED` or `ALIVE`) for each of: (T) as an open problem outside the known family; the four controls; the ladder; the bearing `none`; Lemma C; Lemma D; each candidate; the verdict of `toy`. Any counterexample at the top.
- **Pass (the move stands).** No claim is `KILLED`.
- **Kill or change.** Put any of these at the top: (T) is proved or false; a control is wrong; a candidate passes the four controls after your attack; an amplification without a group; a wrong statement about a source.
- **Time box.** 2.5 hours.

### Conditional order `first-lemma` (not launched by default)

Only if a candidate of `structure`, or a mechanism from `toy` Task 3, is `ALIVE` after the breaker. One Opus 5.5 worker, at most 3 hours, states the first lemma of that candidate and checks it at the control P1. Lean is allowed for that lemma only, and only in `pitower/formal_lean/PiTower/Staging/`. I write the order when the case arises.

## 4. Stop rule

**The move is dead if all four hold.**

1. `sources`: (T) is open, and no statement of type H1.
2. `structure`: Lemmas C and D hold, with or without a correction, and no object has F1 to F4.
3. `toy`: every proved amplification has a group that moves the relation, and the split function-field case is not proved or has no step that transfers.
4. `breaker`: no claim `KILLED`, and no candidate `ALIVE`.

Then the coordinator records one obstruction-log line: the method gap is the step from Hermite–Lindemann to an all-points theorem for two E-like functions; its first open case with controls is Gel'fond's problem at $(-1, \sqrt2)$; the feature the exponential function lacks is F1 (or its corrected form), and for a quadratic ratio the denominators sit at the inert primes in every chart (Lemma D, if it stands); amplification is proved only where a group moves the relation. No further order on Q1 or Q3 is issued in this round. The round-end report starts no later than `2026-12-07T20:30Z`.

**If Lemma D fails,** its place in this file is void and §2.5 goes back to the count of L11 alone. The rest of the move does not depend on it.

**Results that change the move.**

- **A find H1** (a theorem on (T) or a neighbour). It is tested at the four controls and attacked by the breaker. Its novelty stays provisional (`CLAUDE.md` §6.9).
- **A find H2 or a mechanism from the function field, `ALIVE` after the breaker.** The conditional order runs. Under §6.11 the result is a mechanism: it does not move the distance.
- **Lemma C fails at C3** (an exponential-only proof of $\pi$, $e^\pi$ exists). One order of at most 3 hours runs that proof at $\sqrt2$ and reports the step that stops.
- **A failed control, or a wrong statement about a source.** The affected result is void and that task is rerun.

**What this move can and cannot justify.** It cannot justify `ADVANCE`: nothing in it moves the distance, by construction. A mechanism that survives the breaker is the one thing here that would be grounds to ask the owner for more time on this test bed, and the request would have to say that its bearing on ${}^4\pi$ is `none` until the method is extended beyond exponents with an algebraic ratio. A dead move gives no ground for a request. What follows is the owner's decision; this file makes no recommendation on it.

**Clock.** By `date -u`, the full text was written at 05:42Z, about 19 hours before `2026-12-08T00:33:50Z`. Stage 1 and Stage 2 need about 6 hours.

## 5. What I read and checked

- **Read in full:** the Move 3 brief; `round9/INDEX.md`; my Move 1 and Move 2 decisions; `statement_v2.md` and `revision_log.md`.
- **Read in part:** `round9/move1/one-point/report.md` §3; `round7_ideas/L11/fable_kill_L11.md` §0, §1, §3.2, §6.1, §6.2 and §6.4 to §6.6, with long lines cut; the lines matched by the searches below, cut at about 400 characters.
- **Outside source opened today:** the TeX source of arXiv:math/0312440 (Waldschmidt), fetched to the session scratchpad with a generic client string. Read: the passage with the conjectures of Gel'fond and Schneider, the paragraph on the conditions $d\ell > d + \ell$ and $d\ell \ge 2(d + \ell)$ and on the technical hypothesis, and the sentence on $e^{\pi^2}$. Nothing else was opened.
- **From recall, not checked:** the statements of Nesterenko, Philippon, Brownawell and Waldschmidt; the height and smallness orders in §2.5; claim C3; every title marked (r) or "from recall" in the orders; the objects of §2.5 and of `structure` Task 2; everything about Drinfeld modules. Order `sources` and the breaker exist to check these.
- **Searches run** (grep, case-insensitive, over `pitower/curriculum_memory`; the first number is the count of files outside `round9/`, the second inside): "Brownawell" 39 and 7; "Gelfond's conjecture" 0 and 0; "real quadratic" 3 and 0; "Tannakian", "motivic Galois" or "differential Galois" 7 and 0; "amplif" 1 and 1; "Papanikolas" 6 and 3; "small transcendence degree" 4 and 2; "transcendence type" 2 and 0; "interpolation determinant" 23 and 2; "multiplicity estimate" or "zero estimate" 47 and 1; "not definable", "dcl" or "o-minimal" (first 20 lines read); the strings for $i\pi\sqrt{\cdot}$ (no hit outside this move); "Dwork" 28 files (the chart theorem of Round 7 among them); "p-curvature" 0; "formal group" 0; "Honda" 0; "inert" 2 files, neither about primes. I opened only the hits named in §2.10 and in §2.8.
- **Computations:** `fable/scratch/move3_target_probe.py` (output quoted in §2.2; floating point, not certified) and `fable/scratch/move3_chart_check.py` (exact rational arithmetic, coefficients up to $n = 60$ in the chart $e^s = 1 + q$; output quoted in §2.5). Each was run once with the project's Python environment, with one implementation.
- **Paper checks:** the submodularity argument of §2.6; the proof sketch of Lemma D; the four controls of the definitions file; the two relations at $t = \pi$ in §2.1; that (T) is the case $(-1, \sqrt2)$ of the conjecture as quoted; that $i\pi\sqrt2$ is outside the family of `statement_v2.md`, Question 3.
- **Paths.** Every repository path named in the orders was checked to exist. Line numbers were taken from grep output today.
- **Not run:** no Lean, no gate, no git command, no subagent.
- **Repository untouched elsewhere.** A `find -newer` against a marker made in the session scratchpad at the start lists the four files below and no other file of the repository.
- **Files written:** this file; `round9/fable/scratch/move3_definitions.md`; `round9/fable/scratch/move3_target_probe.py`; `round9/fable/scratch/move3_chart_check.py`.
