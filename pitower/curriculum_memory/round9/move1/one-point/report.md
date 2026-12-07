# Round 9, Move 1, order `one-point`: report (Claude Opus 5.5)

Status: complete at 2026-12-07T02:44Z, revised after review (time box ends about 04:54Z). Every mathematical claim here is `LLM-audited (unrefereed)` unless it names a Lean declaration or a source that was opened.

## 0. Top of report: verdict, surprises, failed controls

- **Verdict: kill.** No find of type F1 or F2, and no lead.
  - Every theorem in the table of §1 in which one exact point is worth a full unit of transcendence degree needs one of four things. They are: an algebraic point; an algebraic ratio of exponents; complex multiplication; or functions of finite order with an arithmetic differential system and an arithmetic point at which to build the auxiliary function.
  - The coupled point $i\pi \mapsto -1$ meets the first condition in some chart (for example $y = e^{ix}$, where it is $y = -1$). It meets none of the others jointly with any other entry of the tower tuple.
  - Moving to a nonsingular chart in which the point is algebraic does not shrink the field that the tower jets generate. The base $x$ is itself one of the tower functions, so the jets of the chart are jets of the system (§2.1). For $y = e^{ix}$ that field is still $\mathbb{Q}(i, \pi, \ell, v, u)$.
- **Main reason, in one line.** A one-point theorem gives a *lower* bound on transcendence degree. Under H, the tower tuple has transcendence degree at most 4 on a space of dimension 5. So a one-point theorem can contradict H only if it gives defect 0 on a space containing $V_4$ (dimension 5, no algebraic exponent, no algebraic ratio), or a lower bound on a larger tuple whose extra entries are tied to the tower by known relations. §2.3 finds no such relation for the modular values. No such theorem is known even in dimension 2: the case $(1, i\pi)$ is the algebraic independence of $e$ and $\pi$ (§3).
- **Surprise 1 (citation mismatch in the order's inputs).** The order cites the Round 8 kill of the chart $q = \pi^{-\pi}$ as "Wave 3" with log entry 14. What the files contain differs:
  - `round8_swarm/wave3/w3_a5_basis_buium_khovanskii_probe.py` has no modular content, judged by a grep (not a full read). Its only "modular" hits are modular arithmetic of coefficients.
  - The evaluation at $q = \pi^{-\pi}$ is in `round8_swarm/wave3/w3_b5_pipi_binet_modular_probe.py`. That probe is Track B (height 2, $\pi^\pi$), with the decoy $q = 1/36$ (from $r_0^{r_0} = 36$). It is not about the height-4 tower.
  - Log line 14 concerns $q = e^{-2\pi}$ (the CM point $\tau = i$), not $q = \pi^{-\pi}$.
  
  Each is cited below for what it shows. The height-4 argument for the modular chart is written out in §2.3.
- **Surprise 2 (a small erratum in a cited probe).** The verdict block of `w4_a4_siegel_efunc_lambertw_probe.py` calls $f_2, f_3, f_4$ "differentially transcendental over C(s)" (line 299). That is false. The tower functions form a Pfaffian chain (for example, $y = e^{se^s}$ satisfies $y'/y = (1+s)e^s$), so they are differentially algebraic. What is true, and is all that the kill uses, is that they satisfy no *linear* differential equation over $\mathbb{C}(s)$: such solutions have finite order, and $f_k$ for $k \ge 2$ has infinite order. The kill stands.
- **Failed controls:** none. No candidate reached the control stage.

## 0.1 Inputs read

- `round9/fable/move1_decision.md`: the common block of §3 and "Order `one-point`" only.
- `round9/fable/scratch/move1_definitions.md` (all).
- `round9/opus/move1_strategy.md`: Part A.3 as ordered. I also read A.1 and A.2, which sit in the same Part A block. The report cites A.2 (M1 is free; a unit must involve all five exponents).
- `obstruction_log.jsonl` lines 14, 24, 27, 36, 42, 61.
- `ROUND7_CRUX_BRIEF.md` §4.2 and §5.
- `ROUND8_DISCOVERY_REPORT.md`: the bullet "Separators killed in writing".
- The two probes the order names, `w3_a5_basis_buium_khovanskii_probe.py` and `w4_a4_siegel_efunc_lambertw_probe.py`: headers and verdict blocks. For `w3_a5` I only grepped for modular content; I did not read it in full.
- Not in the order's list: `round8_swarm/wave3/w3_b5_pipi_binet_modular_probe.py` (header and verdict block). I opened it because it, not `w3_a5`, holds the $q = \pi^{-\pi}$ evaluation.
- `IteratedExpGrowthWall.lean`: the statements of `log_gain_cap` (line 697) and `towerU_growth_wall` (line 820).

## 1. Task 1: proved theorems in which one exact point gives a full unit

Columns:
- **Mechanism** is the hypothesis that makes one point count.
- **(a)** asks whether the coupled point $i\pi \mapsto -1$ meets that hypothesis in the best chart found.
- **(b)** asks whether the tower functions, in that chart, have finite order and an arithmetic differential system of the kind the theorem needs.
- **(c)** asks whether the tower values under H are values of the theorem's functions at admissible points.
- **Source** says whether the statement was checked against an opened source in this run, or written from memory.

| # | Theorem | Mechanism (what makes one point count) | (a) | (b) | (c) | Source |
|---|---|---|---|---|---|---|
| 1 | Hermite–Lindemann (1882) | $\exp$ is an E-function ($y' = y$ over $\mathbb{Q}$, order 1); one of $x, e^x$ algebraic | yes: $e^{i\pi} = -1$ gives $\pi \notin \overline{\mathbb{Q}}$ | only for $\exp$ itself | only $i\pi$ and, under H, $u\ell = \log N$ | Schneider–Lang special case, Waldschmidt arXiv:0908.4024 (opened) |
| 2 | Lindemann–Weierstrass (1885) | algebraic exponents, linearly independent over $\mathbb{Q}$ | no: no entry of $x$ is known to be algebraic | only $e^{\beta z}$, $\beta \in \overline{\mathbb{Q}}$ | no | memory; survey §2 (opened) names it |
| 3 | Gelfond–Schneider (1934), e.g. $e^\pi = (-1)^{-i}$ | algebraic base and algebraic irrational ratio: grid $\{1, \beta\} \times \{\log\alpha\}$ with both exponentials algebraic | partly: $i\pi$ with ratio $-i$ gives $e^\pi$ | yes ($\exp$) | no: no tower exponent is an algebraic multiple of $i\pi$ with algebraic exponential | memory |
| 4 | Gelfond (1949), Diaz, Philippon: $\alpha^\beta, \alpha^{\beta^2}$ for $\beta$ cubic; large-degree families | as 3, with $\beta$ of degree $\ge 3$ (grid $\mathbb{Z}[\beta]\log\alpha$) | as 3 | yes ($\exp$) | no | memory |
| 5 | Six exponentials (Lang, Ramachandra) | a $2 \times 3$ product grid $x_iy_j$ with all exponentials in the field | no: the coupled point adds only the cell $\{i\} \times \{\pi\}$ | yes | no: no $2\times 2$ product grid in the free tower ring (log 27) | memory; log 27 |
| 6 | Baker (1966) | logarithms of algebraic numbers; one point counts only *linearly* | yes for $i\pi$; under H also $\log N$ | yes | yes, but the conclusion is $\overline{\mathbb{Q}}$-linear: $1, i\pi, \log N$ are $\overline{\mathbb{Q}}$-independent | memory |
| 7 | Wüstholz analytic subgroup theorem (1989) | commutative algebraic group over $\overline{\mathbb{Q}}$, point $u$ with $\exp_G(u)$ algebraic | as 6 | yes | as 6: linear conclusions only | memory |
| 8 | Siegel–Shidlovskii (1929, 1959) and Beukers' lifting (2006) | E-functions with $y' = Ay$ over $\overline{\mathbb{Q}}(z)$; algebraic non-singular point; Beukers: every relation at the point lifts to a functional relation | in $y = e^{ix}$ yes ($y = -1$) | no: $f_k$ for $k \ge 2$ has super-factorial coefficients and no linear ODE (w4-a4 probe) | no: the tower point $s = \ell$ is not algebraic | Beukers, Ann. of Math. 163 (2006) 369–379; arXiv math/0405549 TeX opened: Siegel–Shidlovskii as stated there, and lifting at every algebraic $\xi$ with $\xi T(\xi) \ne 0$ (Theorem `specialisation2`) |
| 9 | Nesterenko (1996) | $0 < \lvert q\rvert < 1$ arbitrary: $\mathrm{trdeg}\,\mathbb{Q}(q, P(q), Q(q), R(q)) \ge 3$. Needs integer $q$-coefficients of polynomial growth, Ramanujan's system over $\mathbb{Q}$, Nesterenko's multiplicity estimate, and construction at the cusp $q = 0$ | no: in the $q$-chart, $-1 = e^{2\pi i\cdot 1/2}$ is the cusp $\tau = 1/2$, where $\lvert q\rvert = 1$ | yes for $P, Q, R$; nothing for the tower | only as $q$: $q \in \pi^{-M}$, e.g. $1/v$, and $1/N$ under H; no relation of $E_k$ to the tower (§2.3) | Waldschmidt arXiv:0908.4024 §"Modular functions" (opened) |
| 10 | Chudnovsky (1976) | elliptic curve over $\overline{\mathbb{Q}}$: at least 2 of $\omega_1, \omega_2, \eta_1, \eta_2$ are independent; with CM, $\pi$ and $\omega$ (e.g. $\Gamma(1/4)$, $\Gamma(1/3)$) | no: the coupled point is the period of $\mathbb{G}_m$, which has no quasi-period; its unit is Hermite–Lindemann's | no elliptic function carries the tower | no | search summary of Chudnovsky, Waldschmidt notes |
| 11 | Barré-Sirieix–Diaz–Gramain–Philibert (1996) | $J(q)$ transcendental for algebraic $q$, $0<\lvert q\rvert<1$ (complex and $p$-adic) | no (cusp, as 9) | yes for $J$ | under H, $q = \pi^{-u} = 1/N$ is algebraic, but $J(1/N)$ transcendental never uses H | Waldschmidt arXiv:0908.4024 (opened) |
| 12 | Mahler's method (Mahler 1929; Nishioka; lifting by Philippon 2015, Adamczewski–Faverjon 2017) | $f(z^d) = R(z, f(z))$ over $\overline{\mathbb{Q}}(z)$; algebraic point $0<\lvert\alpha\rvert<1$ | no | no: the tower recursion $f_{k+1}(s) = \exp(s f_k(s))$ is composition with $\exp$, not $z \mapsto z^d$ | no | Waldschmidt arXiv:0908.4024 §Mahler (opened) |
| 13 | G-functions (Siegel 1929; Bombieri; André; Chudnovsky) | G-functions, values at algebraic points close to 0 | $y = -1$ is the centre, not near a construction point | no: at the arithmetic point $x = 1$ the tower jets have factorial denominators (Dieudonné–Dwork, log 36) | no | memory; log 36 |
| 14 | Schneider–Lang criterion; Bombieri (1970) in several variables | $K$ a number field; $f_1, f_2$ algebraically independent, entire of finite order; $f_i' \in K[f_1,\dots,f_d]$; then $\#\{w : f_i(w) \in K\}$ is finite | no: under H the values lie in $K = \mathbb{Q}(\pi, v, u)$, not a number field, and $\frac{d}{dz}e^{\ell z}$ brings in $\ell$ | for $z, e^{\ell z}$ yes (order 1), but over $\mathbb{Q}(\ell)$ | the closed shape gives the points $M$ (rank 4) for one exponent $\ell$: a $1 \times 4$ grid. Algebraic-independence versions need two independent $x$'s (log 27) | Waldschmidt arXiv:0908.4024, Thm "Criterion of Schneider–Lang" (opened) |
| 15 | $p$-adic Hermite–Lindemann and Lindemann–Weierstrass (Mahler 1932) | algebraic point in the disc of convergence of $\exp_p$ | no: $\log_p(-1) = 0$, so the coupled point is invisible $p$-adically | n/a | no: $\mathbb{Z}[\pi]$ has no archimedean-compatible reduction (stop-list item 14) | memory |
| 16 | Elliptic Lindemann–Weierstrass with CM (Philippon, Wüstholz, 1983) | CM curve over $\overline{\mathbb{Q}}$; algebraic points independent over $\mathrm{End}(E)$ | no | no | no | memory |
| 17 | Ax (1971); Ax–Schanuel for $\wp$ (Brownawell–Kubota) and for $j$ (Pila–Tsimerman 2016) | functions, not numbers: no defect at all over $\mathbb{C}$ | H cannot be stated (Task 3) | n/a | n/a | Ax: statement from the Wikipedia page "Schanuel's conjecture" (raw text opened), citing Ann. of Math. 93 (1971) 252–268; the others from memory |
| 18 | "Nesterenko for the tower ODE" (Round 8 W12, log 61) | (proposed, not proved) | n/a | n/a | any version uniform in the base is false at base 2 beyond trdeg 1 | log 61 |

**What each row gives under H, and its truth at the decoys.** Rows 1, 6, 7, 9, 11 and 14 apply in some form. They give the following:
- $\pi$ transcendental. True in M1($N$): $\pi_K$ is transcendental.
- $\log N$ transcendental. This holds for every integer $N \ge 2$, so it never uses H.
- $1, i\pi, \log N$ are $\overline{\mathbb{Q}}$-linearly independent. True in M1: $\ell, \pi_K, w_3$ are algebraically independent, so $w_3\ell/\pi_K \notin \overline{\mathbb{Q}}$.
- Nesterenko or BDGP statements at $q \in \pi^{-M}$. These are true in $\mathbb{C}$ whatever $N$ is. In M1 they cannot be stated (no Eisenstein series). At $t_{10}$ the same $q = t_{10}^{-{}^3t_{10}}$ equals $1/10$ exactly, so the statement holds there as well.

None is false in M1($N$) together with true in $\mathbb{C}$ and using H. So none is F2.

**Decoy column for the coupled point itself.** $E_{(\alpha)}(i t_N) = e^{i\alpha t_N} = e^{i\pi} = -1$ with $\alpha = \pi/t_N$ (check A, §6). So the analytic decoy has the coupled point too, at $i t_N$, and M1 has it at $i_K\pi_K$. A test against $E_{(\alpha)}$ is therefore never "the point is absent". It is "the normalisation $E'(0) = 1$ is used". Among the rows, the following use $E'(0) = 1$ (the rational Taylor coefficients of $\exp$): 1 to 8, 14 and 15. Rows 9 to 11 use the arithmetic of $P, Q, R$ and $J$, which does not see the tower. None of them uses anything that is false at $t_N$.

## 2. Task 2: can the coupled point meet the hypothesis in some chart?

### 2.1 General point: algebraic charts do not change the jet field

- Let $\phi$ be a chart change whose jets at the point are algebraic. Example: $y = e^{ix}$ at $x = \pi$, where $d^ny/dx^n = i^n y = -i^n$.
- By the chain rule (Faà di Bruno with integer coefficients), the jets of any function in the new chart are polynomials over $\overline{\mathbb{Q}}$ in its jets in the old chart, and conversely.
- So the field generated by all jets of the tower functions at the point is the same in both charts. Under H it is $\mathbb{Q}(i, \pi, \ell, v, u)$.
  - The coordinate $x = \pi$ is one of those jets.
  - $\ell$ enters through $d(x^x)/dx = x^x(1 + \log x)$.
  - $1/\pi$ enters through $(\log x)' = 1/x$.
- Making the point algebraic removes nothing from the field the auxiliary values live in.
- For this system the jet field never shrinks under a nonsingular chart change $x = x(y)$, whatever the jets of the chart are.
  - The base $x$ is itself one of the tower functions. So the jets of $x(y)$ at the point are jets of the system in the new chart.
  - By the chain rule, the old jets are polynomials in the new jets of each function and in the jets of the inverse chart. With $x'(y) \ne 0$, the inverse chart's jets are rational in the jets of $x(y)$.
  - So the old jet field lies inside the new one. A chart with transcendental jets can only add generators: $s = \log x$ adds nothing ($\ell$ is already there), and $\tau$ with $q = e^{2\pi i\tau}$ adds $2\pi i$.
  - This depends on the coordinate being part of the system. In general a chart can simplify a function: $t = \log x$ makes $\log x$ linear.

### 2.2 The order's example: $y = e^{ix}$, point $y = -1$

- **(a) holds.** $y(\pi) = -1$ is algebraic.
- **(b) fails, in one of two ways.**
  1. *Stay in $y$.* With $x = -i\log y$, the tower functions $x^x, {}^3x, {}^4x$ have a logarithmic branch point at $y = 0$ (from $\log y$) and one at $y = 1$ (from $\log x$ at $x = 0$).
     - Near $y = 0$, $\lvert x^x\rvert$ grows like $\exp(\lvert\log y\rvert\log\lvert\log y\rvert)$. That is not a pole and not a singularity of finite order.
     - The disc of holomorphy at $y = -1$ has radius 1. Check C (§6): the root test on 120 Taylor coefficients of $x^x$ in $h = y+1$ gives $\lvert c_n\rvert^{1/n} = 1.0062$ at $n = 119$, decreasing towards 1.
     - With a bounded radius $R \le 1$, the Schwarz gain at the single point is at most $T\log(R/r)$, which is linear in $T$.
     - Against it stands the size of the jets. They carry factorial denominators: the Taylor coefficients of $\exp(x\log x)$ divide by $n$ factorial. So the cost is $T\log T$.
     - Nesterenko escapes the same bounded-radius situation because his coefficients are integers of polynomial size. Here they are not.
     - Building at another point does not help either. The point with integer tower jets is $x = 1$, which is $y = e^{i}$, a transcendental number. The point $y = 1$ is the singular point $x = 0$. This is the "no joint arithmetic point" of log 36, seen in this chart.
  2. *Pass to the universal cover.* This means $\log y = ix$, an affine copy of the $x$-chart; equivalently $s = \log x$, where the functions are entire. There the order is infinite, and the two Lean statements give the count:
     - `towerU_growth_wall` (line 820): for $T \ge 3$ and every $R > 0$, $(T/(e\log T))^T R^T \le T\text{ factorial} \cdot \exp((\log\pi + R)\pi e^R)$. So the Cauchy bound for the $T$-th derivative of $z^z$ at $s = \ell$ never falls below $\exp(T\log T - T\log\log T - T)$, at any radius.
     - `log_gain_cap` (line 697): for $D > 0$, $S/D \ge e$ and $R > 0$, $S\log R - De^R \le S\log\log(S/D)$. So vanishing of order $S$ against growth $\exp(De^R)$ buys at most $S\log\log(S/D)$.
     - The net is a gain of $O(T\log\log T)$ against a cost of order $T\log T$. There is no smallness, and the step fails before any criterion for algebraic independence is reached.
     - The Lean statements are about $z^z$ in the $u = \log z$ chart around $\log\pi$, which is our $s$-chart. Their transfer to ${}^3x, {}^4x$ and to the function $e^{ie^s}$ (which carries the coupled point: $e^{ie^\ell} = -1$) is `LLM-audited`. Those functions grow at least as fast, by the same argument as Stop-List item 7.
- **(c).** Under H, the tower values are values at the point. But they are the field of §2.1, not algebraic numbers, so a Liouville bound needs a criterion for algebraic independence. That criterion needs the smallness that (b) denies.
- **Verdict on this chart:** fails at (b), in both forms. In $y$ the radius is bounded and the jets have factorial denominators. On the cover the order is infinite (Lean count above).

### 2.3 The modular chart, at height 4 (the order's reopen test)

- **What was killed before.**
  - Log 14 is about $q = e^{-2\pi}$: $\ell$ does not couple to $\mathbb{Q}(\pi, e^\pi, \Gamma(1/4))$.
  - `w3_b5` evaluated $E_2, E_4, E_6$ at $q = \pi^{-\pi}$ for the height-2 question. It found no PSLQ relation at 120 digits. Its structural point was that Nesterenko's conclusion also holds at the rational decoy $q = 1/36$, so it cannot separate.
- **Height-4 version, written here.**
  - Under H the group $\pi^{-M} = \exp(-\ell M)$ lies in $K^\times \cap (0,1)$ for its positive elements. It contains $q = \pi^{-1}$, $\pi^{-\pi} = 1/v$ (that is, $\tau = i\ell/2$; check B), $\pi^{-v} = 1/u$, and $\pi^{-u} = 1/N$, where $\tau = i\log N/(2\pi)$.
  - Nesterenko gives $\mathrm{trdeg}\,\mathbb{Q}(q, E_2, E_4, E_6) \ge 3$ at each of them. BDGP gives $J(1/N) \notin \overline{\mathbb{Q}}$.
  - All of these hold in $\mathbb{C}$ whether or not H holds. H changes only which $q$ in the list is rational.
  - At the decoy $t_{10}$, the same element $t_{10}^{-{}^3t_{10}}$ equals $1/10$ exactly (check B), and the same conclusions hold. They fail the clause "never uses H".
- **Is there a relation between the Eisenstein values and the tower?**
  - A modular relation between two of these points would need $\tau' = \gamma\tau$ with $\gamma \in \mathrm{GL}_2^+(\mathbb{Q})$. For purely imaginary $\tau = i\ell m/(2\pi)$ and $\tau' = i\ell m'/(2\pi)$ with $m, m' \in M$, there are two cases:
    - $\tau' = r\tau$ with $r \in \mathbb{Q}$. This is a Hecke relation, which needs $m' \in \mathbb{Q}m$. It exists equally at $t_N$, so it is blind to H.
    - $\tau\tau' = -r$. This needs $\ell^2 m m' = 4\pi^2 r$.
    - All other $\gamma$ (entries $a, c, d$ nonzero) force $\tau^2 \in \mathbb{Q}$. This needs $\ell^2 m^2 = 4\pi^2 r$.
    - The last two are nontrivial algebraic relations among $\pi, \ell, v, u$. They are false in M1, and nothing in H supplies them.
  - So no relation is supplied by H, and the reopen condition of the order is not met.
- **Where the coupled point goes.** In the $q$-chart, $-1 = e^{2\pi i \cdot 1/2}$ is the cusp $\tau = 1/2$ on $\lvert q\rvert = 1$, where $P, Q, R$ do not converge. Through CM, the coupled point enters only as $e^{-2\pi} = (-1)^{2i}$, with algebraic ratio $2i$. That is the Gelfond–Schneider shape of row 3, and it gives $\pi, e^\pi, \Gamma(1/4)$ but not $\ell$ (log 14).

### 2.4 The remaining rows

- **Rows 2 to 5 (algebraic points or ratios).**
  - The exponents of the tuple *known* to have algebraic exponentials are, under H, those in $\mathbb{Q}i\pi + \mathbb{Q}\log N$. Their exponentials are $\pm N^{b}$. Whether some $\pi^b v^c u^d$ is algebraic is open ($\pi^\pi$ already). Any further such exponent gives an algebraic relation among $\pi, v, u$, so $\mathrm{AI}_4$ fails.
  - Gelfond–Schneider excludes $\log N/(i\pi) \in \overline{\mathbb{Q}}$: otherwise $N = (-1)^\beta$ with $\beta$ algebraic and irrational.
  - So no product grid with algebraic exponentials exists beyond the rank-1 pieces. With the field $K$ allowed, the coupled point adds the single cell $\{i\} \times \{\pi\}$ to the $\{\ell\} \times M$ grid, an L-shape. Log 27 covers L-shapes: the exponents stay below 2.
  - **An algebraic partner of $i\pi$ ends the question by itself.** If $\ell$, $\pi\ell$, $v\ell$ or $u\ell$ were an algebraic multiple of $i\pi$, or algebraic, then $\pi, \ell, v, u$ would already be dependent ($\mathrm{AI}_4$ fails). Example: $\ell = \beta i\pi$ makes $\ell$ algebraic over $\mathbb{Q}(\pi)$. So such a partner can never be found inside a configuration that satisfies $\mathrm{AI}_4$.
- **Row 9 with a CM partner.** Nesterenko gives full units for $(i\pi, \pi\sqrt d)$, that is, $\pi$ and $e^{\pi\sqrt d}$. If some tower exponent were such a partner, the gain would be $\mathrm{trdeg}\,\mathbb{Q}(\pi, v) = 2$. M1 already has 4 (the generators $\pi_K, \ell, w_2, w_3$ are independent). A unit that breaks M1 must involve all five exponents at once (strategy A.2).
- **Row 8 (relation lifting at the tower point).** Any extension of Beukers' lifting to the tower system at $s = \ell$ is false, and this has two independent causes.
  - Add $g(s) = e^{ie^s}$, the function that carries the coupled point.
    - Apply Ax's theorem (form in §3) to $(s,\ ie^s,\ se^s,\ sf_2,\ sf_3)$ minus their values at a base point. These are $\mathbb{Q}$-linearly independent modulo constants. It makes $e^s, g, f_2, f_3, f_4$ algebraically independent over $\mathbb{C}(s)$, so the six functions $s, e^s, g, f_2, f_3, f_4$ are independent over $\mathbb{C}$.
    - So the true relation $g(\ell) = -1$ has no functional lift. The coupled point is itself a relation that does not lift.
  - Drop $g$.
    - At $s = \log 2$ and at $s = \log t_N$, the relations ${}^4(e^s) \in \mathbb{Z}$ hold, and they do not lift either.
    - So a lifting statement for the tower at a transcendental point is false at the decoys. A version "modulo the relation $g + 1$" is the Schanuel-type restatement that the relations at $\ell$ are generated by $e^{i\pi} = -1$. That is open, and it implies the target directly; it is not a find.

## 3. Task 3: the defect gap

**Question.** Is any theorem known (for numbers, functions, elliptic, modular or $p$-adic) that excludes defect exactly 1 for a configuration whose exponents are linearly independent over $\mathbb{Q}$ and not algebraic multiples of each other?

**Answer: no, for numbers in every setting listed. For functions, Ax excludes every defect, but H cannot be stated there.**

- **Smallest instance with a checkable hypothesis: $(1, i\pi)$.**
  - Exponentials $(e, -1)$. The exponents are $\mathbb{Q}$-independent, and $i\pi/1$ is transcendental (Lindemann), so the hypothesis is verified.
  - $\delta = \mathrm{trdeg}\,\mathbb{Q}(e, \pi) - 2 \in \{-1, 0\}$.
  - Excluding defect exactly 1 here is the algebraic independence of $e$ and $\pi$, an open problem. Even $e + \pi$ and $e\pi$ are not known to be transcendental (search, §6).
- **Instance $(i\pi, \ell)$.**
  - Exponentials $(-1, \pi)$, and $\delta = \mathrm{trdeg}\,\mathbb{Q}(\pi, \ell) - 2 \in \{-1, 0\}$.
  - The hypothesis "not algebraic multiples" cannot be checked: $\ell \notin \overline{\mathbb{Q}}\,i\pi$ is not known to me.
  - Both cases give the same conclusion. If $\ell = \beta i\pi$ with $\beta \in \overline{\mathbb{Q}}^\times$, then $\ell$ is transcendental because $\pi$ is. Otherwise the hypothetical theorem gives $\mathrm{trdeg} = 2$.
  - So the theorem would prove **$\log\pi$ transcendental**. That is open: not even the irrationality of $\log\pi$ is known (ProofWiki "Is Log of Pi Rational?"; Lima 2013, arXiv:1310.7289; both from search, §6).
- **Height-2 transplant: $(i\pi, \ell, \pi\ell)$ under "$\pi^\pi = \alpha$ algebraic".**
  - The field is $\mathbb{Q}(i, \pi, \ell, \alpha)$, with transcendence degree at most 2. The dimension is 3: $\ell, \pi\ell$ are real and $\mathbb{Q}$-independent because $\pi$ is irrational, and $i\pi$ is imaginary. So $\delta \le -1$.
  - Excluding exactly $-1$ forces $\delta \le -2$, that is, $\mathrm{trdeg}\,\mathbb{Q}(\pi, \ell) \le 1$. This is **(SR$_2$)**.
  - The pairwise hypothesis is again uncheckable, but each failure case gives (SR$_2$) directly:
    - $\ell \in \overline{\mathbb{Q}}\,i\pi$ makes $\ell$ algebraic over $\mathbb{Q}(\pi)$.
    - $\pi\ell \in \overline{\mathbb{Q}}\,i\pi$ makes $\ell \in \overline{\mathbb{Q}}$.
    - $\pi\ell/\ell = \pi$ is transcendental, so that pair is never proportional.
- **Height-4 use.** The same case split shows that such a theorem would prove (SR). Under H, $\delta(V_4) \le -1$, since $\dim V_4 = 5$ and the transcendence degree is at most 4.
  - Each proportional pair has one of three outcomes. It makes $\pi, \ell, v, u$ dependent. Or it is excluded by Gelfond–Schneider ($\log N/(i\pi)$). Or it is excluded by Lindemann ($\ell$ and $\pi\ell$, whose ratio $\pi$ is transcendental).
  - Otherwise the theorem forces $\delta(V_4) \le -2$, which is the failure of $\mathrm{AI}_4$.
  - So the statement "defect is never exactly 1 in $\mathbb{C}$" would be an F2 statement, but it is open and at least as hard as the independence of $e$ and $\pi$.
- **Bases 2 and 3 (transplant (ii)).**
  - At base 2, $V = \mathrm{span}(i\pi, \log 2)$, because $2\log 2, 4\log 2, 16\log 2$ add nothing. Here $\delta \in \{-1, 0\}$, and the theorem would give $\pi, \log 2$ algebraically independent. That is open and believed true, not false.
  - Base 3 is the same with $\log 3$.
  - No false conclusion arises at the controls.
- **Height-3 scale model (transplant (iii)).** At the base $s$ with ${}^3s \in \mathbb{Z}$ there is no coupled point. The tuple $(\log s, s\log s, {}^2s\log s)$ has dimension 3 and a field of transcendence degree at most 3. So no defect is forced and nothing is concluded. That is consistent.
- **Settings other than numbers.**
  - *Functions.* Ax (1971), in the form on the Wikipedia page: for $f_1,\dots,f_n \in t\mathbb{C}[[t]]$ that are $\mathbb{Q}$-linearly independent, $\mathbb{C}(t, f, e^f)$ has transcendence degree at least $n$ over $\mathbb{C}(t)$. All defect is excluded. Applied to the tower as functions of $s$, it gives $s, e^s, f_2, f_3, f_4$ algebraically independent over $\mathbb{C}$. H is a statement at one point and cannot be expressed. Specialising Ax to a point is Schanuel's conjecture.
  - *Elliptic.* Chudnovsky gives at least 2 of 4 (defect up to 2 is allowed for non-CM curves). With CM the count 2 is full, but the curve must be defined over $\overline{\mathbb{Q}}$.
  - *Modular.* Pila–Tsimerman is for functions. For numbers, Nesterenko's bound of 3 on $\mathrm{trdeg}\,\mathbb{Q}(q, P, Q, R)$ is attained, at two kinds of point. This count is not the predimension $\delta$ of the definitions file, so it is an analogy, not an instance of the defect gap.
    - At the CM point $\tau = i$, the four numbers lie in $\overline{\mathbb{Q}}(e^{\pi}, \pi, \Gamma(1/4))$, which has transcendence degree exactly 3.
    - At every algebraic $q$ (for example $q = 1/N$), $P, Q, R$ are independent and $q$ is algebraic, so the degree is 3. There $\tau$ is not CM, since Gelfond–Schneider makes $e^{2\pi i\tau}$ transcendental for algebraic irrational $\tau$. At algebraic $q$, 3 is the expected count, not a deficit.
    - So a theorem raising the bound to 4 must exclude named special points. Its (SR+) analogue would read "trdeg 3 implies $\tau$ CM, or $q$ algebraic, or another named special case". I know no theorem of that shape; it is open.
  - *$p$-adic.* Only algebraic points are covered (row 15), and the coupled point has $\log_p(-1) = 0$.
- **Kill for Task 3.** The defect gap is not closed by any known theorem. A candidate would settle the transcendence of $\log\pi$ at height 2, and the independence of $e$ and $\pi$, so it would need a full proof. None is offered.

## 4. Lead or kill: the written kill, per theorem (the hypothesis that fails)

| # | Theorem | Hypothesis that fails for the coupled point in the tower configuration under H |
|---|---|---|
| 1 | Hermite–Lindemann | none fails, but its unit ($\pi$ transcendental) is already in M1; no second algebraic point couples to the tower except $\log N$, whose unit never uses H |
| 2 | Lindemann–Weierstrass | algebraic exponents |
| 3–4 | Gelfond–Schneider, Gelfond, Diaz–Philippon | algebraic ratio between two exponents with algebraic exponentials ($\log N/(i\pi) \notin \overline{\mathbb{Q}}$) |
| 5 | Six exponentials | a $2 \times 3$ product grid (log 27; the coupled point adds one cell) |
| 6–7 | Baker, Wüstholz | conclusions are linear; what they give is true in M1 |
| 8 | Siegel–Shidlovskii, Beukers | E-functions with a linear system (fails for $f_k$, $k \ge 2$) and an algebraic point of the tower functions ($s = \ell$); lifting is false at the tower point because of $g(\ell) = -1$ |
| 9 | Nesterenko | a relation of $E_2, E_4, E_6$ at the tower $q$'s to the tower; none, and H only makes $q = \pi^{-u} = 1/N$ rational; the coupled point is the cusp $\tau = 1/2$ |
| 10 | Chudnovsky | elliptic curve over $\overline{\mathbb{Q}}$ whose periods carry the tower |
| 11 | BDGP | uses H only through $q = 1/N$; the conclusion never uses H |
| 12 | Mahler's method | Mahler functional equation; algebraic point |
| 13 | G-functions | G-function denominators (fail: factorial denominators at $x = 1$); algebraic point near the construction point |
| 14 | Schneider–Lang, Bombieri | values in a number field; two independent exponents on the point set (only $\{\ell\} \times M$ and $\{i\} \times \{\pi\}$) |
| 15 | $p$-adic Hermite–Lindemann and Lindemann–Weierstrass | algebraic point; the coupled point is invisible ($\log_p(-1) = 0$) |
| 16 | Elliptic Lindemann–Weierstrass (CM) | algebraic points on a CM curve |
| 17 | Ax, Ax–Schanuel | H cannot be stated for functions |
| 18 | Nesterenko for the tower ODE | uniformity in the base (false at base 2; log 61) |

## 5. Draft lines for `obstruction_log.jsonl` (for the coordinator; not written to the log)

```json
{"asymptotic_detail": "target=tet4_pi | Round 9 Move 1 order one-point (Claude Opus 5.5, LLM-audited, unrefereed): 17 one-point theorems and one proposal (Hermite-Lindemann, Lindemann-Weierstrass, Gelfond-Schneider, Gelfond/Diaz-Philippon, six exponentials, Baker, Wustholz, Siegel-Shidlovskii/Beukers, Nesterenko, Chudnovsky, BDGP, Mahler, G-functions, Schneider-Lang/Bombieri, p-adic HL/LW, elliptic LW with CM, Ax-type; proposal: tower-ODE Nesterenko, log 61) tested against the coupled point i*pi -> -1 under H; each needs an algebraic point, an algebraic ratio, CM, or a finite-order arithmetic system with a joint arithmetic point; the tower meets the first only in charts with algebraic jets, which leave the jet field Q(i, pi, log pi, pi^pi, tet3 pi) unchanged | source: curriculum_memory/round9/move1/one-point/report.md sections 1, 2 and 4", "candidate_id": "r9_m1_one_point_full_unit", "entry_id": "obs_r9_m1_one_point_full_unit_kill", "failure_category": "DECOY_SURVIVAL", "margin": null, "negative_constraint": "Do not seek a known one-point theorem that makes e^(i*pi) = -1 worth a full unit of transcendence degree in the tower configuration: every conclusion such a theorem gives under H is true in M1(N), or never uses H.", "recorded_at": "<coordinator>", "rung": 12, "schema_version": "1.1", "track": "B_algebraic_independence"}
{"asymptotic_detail": "target=tet4_pi | Round 9 Move 1 order one-point: modular chart at height 4; under H the group pi^(-M) contains q = 1/pi, 1/v (tau = i log(pi)/2), 1/u and 1/N (tau = i log N/(2 pi)); Nesterenko trdeg >= 3 and BDGP hold at each whatever N is, and hold at t_10 where t_10^(-tet3 t_10) = 1/10 exactly; a GL2(Q) link between two such tau is Hecke (blind to H) or needs log(pi)^2 m m' = 4 pi^2 r (false in M1); the coupled point is the cusp tau = 1/2 | source: curriculum_memory/round9/move1/one-point/report.md section 2.3", "candidate_id": "r9_m1_one_point_modular_tower_q", "entry_id": "obs_r9_m1_one_point_modular_tower_q_kill", "failure_category": "DECOY_SURVIVAL", "margin": null, "negative_constraint": "Do not reopen Eisenstein or J values at q in pi^(-M) (including q = 1/N under H) without an identity linking E_2, E_4, E_6 at those q to log(pi), pi^pi or tet3(pi) beyond q itself.", "recorded_at": "<coordinator>", "rung": 12, "schema_version": "1.1", "track": "V_nesterenko_modular"}
{"asymptotic_detail": "target=tet4_pi | Round 9 Move 1 order one-point: chart y = e^(ix), coupled point y = -1 algebraic; tower functions have logarithmic branch points at y = 0 and y = 1, radius 1 at y = -1 (root test on 120 coefficients of x^x: 1.0062 at n = 119), jets with factorial denominators, no point with integer jets (x = 1 is y = e^i); the universal cover returns to the s = log x chart where towerU_growth_wall and log_gain_cap give gain O(T log log T) against cost T log T | source: curriculum_memory/round9/move1/one-point/report.md section 2.2", "candidate_id": "r9_m1_one_point_chart_e_ix", "entry_id": "obs_r9_m1_one_point_chart_e_ix_kill", "failure_category": "ASYMPTOTIC_SQUEEZE_FAILURE", "margin": null, "negative_constraint": "Do not use a chart change with algebraic jets at the point (such as y = e^(ix)) to make the coupled point algebraic: the jet field is unchanged, and the chart either bounds the radius by 1 or returns infinite order.", "recorded_at": "<coordinator>", "rung": 12, "schema_version": "1.1", "track": "A_auxiliary_squeeze"}
{"asymptotic_detail": "target=tet4_pi | Round 9 Move 1 order one-point, Task 3: no known theorem for numbers (complex, elliptic, modular, p-adic) excludes defect exactly 1 for Q-independent exponents without algebraic ratios; the instance (1, i*pi) is the algebraic independence of e and pi, the instance (i*pi, log pi) gives transcendence of log pi (irrationality open), the height-2 transplant gives (SR_2); in the modular count (Nesterenko, trdeg >= 3 of 4; not the predimension) the bound 3 is attained at CM points (tau = i) and at every algebraic q; Ax excludes all defect for functions but H cannot be stated there | source: curriculum_memory/round9/move1/one-point/report.md section 3", "candidate_id": "r9_m1_one_point_defect_gap", "entry_id": "obs_r9_m1_one_point_defect_gap_kill", "failure_category": "DECOY_SURVIVAL", "margin": null, "negative_constraint": "Do not seek a known theorem excluding defect exactly 1 in the tower configuration: any such theorem would prove log pi transcendental and e, pi algebraically independent.", "recorded_at": "<coordinator>", "rung": 12, "schema_version": "1.1", "track": "B_algebraic_independence"}
{"asymptotic_detail": "target=tet4_pi | Round 9 Move 1 order one-point: relation lifting (Beukers 2006 type) for the tower system at s = log pi is false: with g(s) = exp(i e^s), Ax makes s, e^s, g, f_2, f_3, f_4 algebraically independent over C(s), so the true relation g(log pi) = -1 has no functional lift; without g, lifting is false at s = log 2 and s = log t_N; lifting modulo g + 1 is a Schanuel-type restatement | source: curriculum_memory/round9/move1/one-point/report.md section 2.4", "candidate_id": "r9_m1_one_point_lifting_at_tower_point", "entry_id": "obs_r9_m1_one_point_lifting_at_tower_point_kill", "failure_category": "DECOY_SURVIVAL", "margin": null, "negative_constraint": "Do not propose a Siegel-Shidlovskii or Beukers-type lifting principle for the tower functions at a transcendental point: it is false at the decoys, and false at log pi once the coupled relation is included.", "recorded_at": "<coordinator>", "rung": 12, "schema_version": "1.1", "track": "B_algebraic_independence"}
```

## 6. Checks run, with results

All three checks use floating-point `mpmath` at 60 digits, one method each. They are **not certified computations**. Script: `pitower/curriculum_memory/round9/move1/one-point/one_point_checks.py` (a copy of the scratch file that was run), run with `pitower/.venv/bin/python -I`.

- **A.** $t_{10} = 1.7343124869734\ldots$ (230 bisection steps on ${}^3t\log t = \log 10$). ${}^4t_{10}$ evaluates to 10.0. $\lvert E_{(\alpha)}(i t_{10}) + 1\rvert = 1.1 \times 10^{-61}$ with $\alpha = \pi/t_{10}$. This is an identity ($e^{i\pi}$); the check only guards against a misreading of the decoy.
- **B.** $\lvert e^{2\pi i\tau} - \pi^{-\pi}\rvert = 2.4 \times 10^{-63}$ at $\tau = i\log\pi/2$. $\lvert t_{10}^{-{}^3t_{10}} - 1/10\rvert = 1.1 \times 10^{-61}$. $e^{2\pi i/2} = -1$.
- **C.** Taylor coefficients of $x^x$ and $\log x$ in $h = y + 1$, with $x = \pi + i\sum_{n \ge 1} h^n/n$, computed by power-series arithmetic to order 119. The constant term is $\pi^\pi = 36.4621596072079$. Root test for $x^x$: 1.492 ($n = 10$), 1.178 (20), 1.061 (40), 1.030 (60), 1.017 (80), 1.010 (100), 1.0062 (119). For $\log x$: 0.690, 0.796, 0.874, 0.907, 0.926, 0.938, 0.946. Both are consistent with radius 1, from the branch point at $y = 0$.
- **Sources opened:** Waldschmidt, "Auxiliary functions in transcendence proofs", arXiv:0908.4024 (TeX source fetched with curl). From it: the statement of the Schneider–Lang criterion, Nesterenko's theorem ($0 < \lvert q\rvert < 1$, trdeg at least 3), BDGP, and the Mahler example.
- **Sources opened (2):** Beukers, "A refined version of the Siegel–Shidlovskii theorem", arXiv math/0405549 (TeX source fetched with curl). From it: Siegel–Shidlovskii as stated there, and the lifting theorem at every algebraic $\xi$ with $\xi T(\xi) \ne 0$ (Theorem `specialisation2`). Also the Wikipedia page "Schanuel's conjecture" (raw text), for the statement of Ax's theorem (1971).
- **Web searches (mathematical terms only):**
  - Nesterenko 1996: the statement was confirmed in several summaries.
  - "log pi irrational": open (ProofWiki; Lima arXiv:1310.7289).
  - Chudnovsky 1976: summaries only.
  - Beukers 2006: Ann. of Math. 163, 369–379 (then opened as above).

## 7. Checks not run

- No Round 8 probe (`w3_a5`, `w3_b5`, `w4_a4`) was run. Only the headers and verdict blocks of `w3_b5` and `w4_a4` were read. The statement "`w3_a5` has no modular content" rests on a grep for modular terms, not on a full read.
- No certified (interval, two-method) computation was run. Checks A to C are floating-point only.
- I did not open the original papers of Nesterenko (1996), Chudnovsky (1976), Wüstholz (1989), Nishioka, or Ax (1971). Nesterenko's statement comes from Waldschmidt's survey and Ax's from Wikipedia. The rows marked "memory" were not checked against a source in this run.
- I did not check $\ell \notin \overline{\mathbb{Q}}\,i\pi$ or $\ell \notin \overline{\mathbb{Q}}$. Both are taken as unknown. The report does not rely on either: §3 handles both cases.
- The transfer of `towerU_growth_wall` from $z^z$ to ${}^3x$, ${}^4x$ and $e^{ie^s}$ is argued, not kernel-checked.
- No Lean was written. No git command and no subagent were used.
