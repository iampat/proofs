# Phase 0 Reference Verification and Stop-List Evidence Mapping

- **Round:** Round 7, Phase 0
- **Verification Date:** `2026-11-30` (UTC)
- **Scope:** Part A documents confirmed bibliographic details and theorem or definition statements for the 11 primary references in `pitower/purposes_round7.md` Section 9. Part B maps each of the 14 stop-list entries in `pitower/purposes_round7.md` Section 6 to repository reports from Rounds 3 to 6, verified Lean 4 declarations in `pitower/formal_lean/PiTower/Verified/`, and quantitative or structural kill reasons.

---

## Part A — Confirmed Section 9 Bibliography

All 11 references below were checked via web search on `2026-11-30` (UTC). Where an internal page number or theorem numbering in a print-only monograph was verified through secondary citations rather than a direct page scan of the original print volume, that status is noted explicitly.

### 1. S. Lang (1966) — Schanuel's Conjecture
- **Author:** Serge Lang
- **Title:** *Introduction to Transcendental Numbers*
- **Year:** 1966
- **Publisher / Series:** Addison-Wesley Publishing Company, Reading, Mass.–Palo Alto–London (Addison-Wesley Series in Mathematics), vi + 105 pp.
- **Location of Relevant Statement:** Chapter III, Historical Note, pp. 30–31.
- **Statement (Schanuel's Conjecture):** If $z_1, \dots, z_n \in \mathbb{C}$ are linearly independent over $\mathbb{Q}$, then the field extension $\mathbb{Q}(z_1, \dots, z_n, e^{z_1}, \dots, e^{z_n})$ has transcendence degree at least $n$ over $\mathbb{Q}$:
  $$\operatorname{trdeg}_{\mathbb{Q}} \mathbb{Q}(z_1, \dots, z_n, e^{z_1}, \dots, e^{z_n}) \ge n.$$
- **Verification Note (`2026-11-30`):** Bibliographic details (author, title, publisher, year, total pagination vi + 105 pp., Chapter III pp. 30–31) and the mathematical statement are confirmed. The exact typographic line breaks on pp. 30–31 of the 1966 print edition were confirmed via bibliographic databases and citing articles rather than a direct scan of the 1966 physical book.

### 2. M. Waldschmidt (2000) — Linear Algebraic Groups and Structural Rank
- **Author:** Michel Waldschmidt
- **Title:** *Diophantine Approximation on Linear Algebraic Groups: Transcendence Properties of the Exponential Function in Several Variables*
- **Year:** 2000
- **Series / Volume:** Grundlehren der mathematischen Wissenschaften, Vol. 326
- **Publisher:** Springer-Verlag, Berlin, Heidelberg, xxiv + 633 pp.
- **ISBN / DOI:** ISBN `978-3-540-66785-8` (print), `978-3-662-11569-5` (eBook); DOI: `10.1007/978-3-662-11569-5`
- **Location of Relevant Statements:** Chapter 1 (Conjecture 1.13, Strong Four Exponentials), Chapter 11 (Theorem 11.5, Linear Subgroup Theorem; Theorem 11.15, sharp rank bound; Corollary 11.16, Strong Six Exponentials; Conjecture 11.17), Chapter 12 (§12.4, Structural Rank Conjecture), Chapter 14–15 (Conjectures 14.25 / 15.31 and Roy's small-value criteria).
- **Statement (Linear Subgroup Theorem, Theorem 11.5, and Structural Rank Conjecture, §12.4):**
  - *Linear Subgroup Theorem (Theorem 11.5):* For a vector subspace $V \subseteq \mathbb{C}^d$ defined over $\overline{\mathbb{Q}}$ and a finitely generated subgroup $\Gamma \subseteq \mathbb{C}^d$ of rank $l$ with $\Gamma \subseteq V$ and $\exp(\Gamma) \subseteq (\overline{\mathbb{Q}}^\times)^d$, the dimension and rank satisfy the linear subgroup inequality unless a non-trivial algebraic subgroup obstructs it.
  - *Structural Rank Conjecture (§12.4, after Diaz 1989 and Roy 1992):* Let $M = (L_{ij})$ be a $d \times l$ matrix whose entries are $\overline{\mathbb{Q}}$-linear combinations of logarithms of algebraic numbers (elements of $\widetilde{\mathcal{L}}$). Write $M = \sum_{k=1}^r \lambda_k A_k$ with $\lambda_1, \dots, \lambda_r \in \mathcal{L}$ linearly independent over $\mathbb{Q}$ and $A_k \in M_{d \times l}(\overline{\mathbb{Q}})$, and let $M_{\text{str}} = \sum_{k=1}^r X_k A_k$ in independent indeterminates $X_1, \dots, X_r$. Then $\operatorname{rank}_{\mathbb{C}}(M) = \operatorname{rank}_{\overline{\mathbb{Q}}(X_1, \dots, X_r)}(M_{\text{str}})$.
- **Verification Note (`2026-11-30`):** Full bibliographic data (ISBN, DOI, volume, chapters, and theorem/conjecture numbering) confirmed from Springer metadata and repository cross-checks in `pitower/curriculum_memory/MOONSHOT_BEYOND_LOCK4_REPORT.md` §1.3.

### 3. Yu. V. Nesterenko (1996) — Algebraic Independence of Modular Values
- **Author:** Yuri Valentinovich Nesterenko
- **Title:** "Modular functions and transcendence questions" (Russian original: "Модулярные функции и вопросы трансцендентности")
- **Year:** 1996
- **Journal:** *Sbornik: Mathematics* (English translation of *Matematicheskii Sbornik*)
- **Volume / Issue / Pages:** Vol. 187, No. 9, pp. 1319–1348 (Russian original: *Mat. Sb.*, Vol. 187, No. 9, 1996, pp. 65–96)
- **DOI:** `10.1070/SM1996v187n09ABEH000158`
- **Location of Relevant Statements:** Theorem 1, Theorem 2, Corollaries on $\pi, e^\pi, \Gamma(1/4)$, and Lemmas 3.1–3.2 (Darboux invariance in $\mathbb{C}[P, Q, R]$).
- **Statement (Theorem 1 and Corollary):** For every complex number $q \in \mathbb{C}$ with $0 < |q| < 1$, at least three of the four numbers
  $$q, \quad P(q), \quad Q(q), \quad R(q)$$
  are algebraically independent over $\mathbb{Q}$, where $P, Q, R$ are Ramanujan's weight-2, weight-4, and weight-6 Eisenstein series
  $$P(q) = 1 - 24\sum_{n=1}^\infty \sigma_1(n) q^n, \quad Q(q) = 1 + 240\sum_{n=1}^\infty \sigma_3(n) q^n, \quad R(q) = 1 - 504\sum_{n=1}^\infty \sigma_5(n) q^n$$
  satisfying Ramanujan's differential system $q\frac{dP}{dq} = \frac{P^2 - Q}{12}$, $q\frac{dQ}{dq} = \frac{PQ - R}{3}$, $q\frac{dR}{dq} = \frac{PR - Q^2}{2}$. Specializing to CM points ($\tau = i$, $q = e^{-2\pi}$) yields that $\pi, e^\pi, \Gamma(1/4)$ are algebraically independent over $\mathbb{Q}$.
- **Verification Note (`2026-11-30`):** All bibliographic metadata, DOI, page numbers (both English and Russian editions), and Theorem 1 / Lemma 3.1–3.2 statements confirmed via Math-Net.Ru and DOI metadata.

### 4. P. Philippon (1986) — Criteria for Algebraic Independence
- **Author:** Patrice Philippon
- **Title:** "Critères pour l'indépendance algébrique"
- **Year:** 1986
- **Journal:** *Publications Mathématiques de l'IHÉS*
- **Volume / Pages:** Tome 64, pp. 5–52
- **DOI / URL:** `10.1007/BF02699191` (Numdam persistent identifier: `PMIHES_1986__64__5_0`)
- **Location of Relevant Statements:** Théorème 2.1 (and single-variable transcendence degree criterion specialized in Waldschmidt 2000, Ch. 15 / Waldschmidt 2001, Proposition 3.2).
- **Statement (Algebraic Independence Criterion, Théorème 2.1):** Let $\underline{\omega} = (\omega_1, \dots, \omega_m) \in \mathbb{C}^m$. Suppose there exist growing parameter sequences of degree bounds $D_N$, height bounds $H_N$, and small-value bounds $\exp(-U_N)$ with $U_N / (D_N + H_N) \to \infty$ according to growth exponents such that for each $N$ there is a family of polynomials $P \in \mathbb{Z}[X_1, \dots, X_m]$ of degree at most $D_N$ and logarithmic height at most $H_N$ without common zeros in a ball around $\underline{\omega}$ satisfying $0 < |P(\underline{\omega})| \le \exp(-U_N)$ (or with $k$ redundant variables, $(k+1)\eta > k\,\text{cost} + 1$). Then the transcendence degree $t = \operatorname{trdeg}_{\mathbb{Q}} \mathbb{Q}(\omega_1, \dots, \omega_m)$ satisfies $t + 1 > a$ (where $U_N \asymp (D_N + H_N)^a$ in the single-polynomial case, or $t > \eta - 1$).
- **Verification Note (`2026-11-30`):** Author, title, journal, volume (64), pages (5–52), and Théorème 2.1 framework confirmed via Numdam and EuDML metadata.

### 5. G. Pólya (1915) — Integer-Valued Entire Functions
- **Author:** Georg Pólya
- **Title:** "Über ganzwertige ganze Funktionen"
- **Year:** 1915
- **Journal:** *Rendiconti del Circolo Matematico di Palermo*
- **Volume / Pages:** Vol. 40, pp. 1–16
- **DOI:** `10.1007/BF03014836`
- **Location of Relevant Statement:** Satz I (pp. 1–5).
- **Statement (Satz I):** Let $f(z)$ be an entire function that takes integer values $f(n) \in \mathbb{Z}$ at all non-negative integers $n = 0, 1, 2, \dots$, and let $M(r) = \max_{|z|=r} |f(z)|$. If
  $$\lim_{r \to \infty} \frac{r^{1/2} M(r)}{2^r} = 0$$
  (in particular, if $f$ has exponential type strictly less than $\log 2$, so $\limsup_{r \to \infty} r^{-1} \log M(r) < \log 2$), then $f(z)$ is a polynomial. (The function $2^z = e^{z \log 2}$ shows that exponential type $\log 2$ is the sharp threshold.)
- **Verification Note (`2026-11-30`):** Full bibliographic data (volume 40, pp. 1–16, year 1915) and exact statement of Satz I (including the $r^{1/2} M(r) / 2^r \to 0$ threshold) confirmed.

### 6. H. Kneser (1950) — Real Analytic Fractional Iterates of the Exponential
- **Author:** Hellmuth Kneser
- **Title:** "Reelle analytische Lösungen der Gleichung $\varphi(\varphi(x)) = e^x$ und verwandter Funktionalgleichungen"
- **Year:** 1950
- **Journal:** *Journal für die reine und angewandte Mathematik* (Crelle's Journal)
- **Volume / Pages:** Vol. 187, pp. 56–67
- **DOI:** `10.1515/crll.1950.187.56`
- **Location of Relevant Statement:** Full title notes the suffix "und verwandter Funktionalgleichungen"; main existence result for the Abel function $\psi(e^x) = \psi(x) + 1$ (Satz 9) and conjugation $\varphi(x) = \psi^{-1}(\psi(x) + 1/2)$.
- **Statement:** There exists a strictly increasing real-analytic function $\psi : \mathbb{R} \to \mathbb{R}$ satisfying Abel's functional equation
  $$\psi(e^x) = \psi(x) + 1 \qquad (x \in \mathbb{R}),$$
  constructed by Riemann-mapping / Schröder-coordinate conjugation at the complex conjugate fixed points $c, \bar{c}$ of $e^z = z$ in the upper and lower half-planes. Consequently, $\varphi(x) = \psi^{-1}(\psi(x) + 1/2)$ is a real-analytic solution of $\varphi(\varphi(x)) = e^x$ on $\mathbb{R}$, and $\psi^{-1}(\psi(1) + s)$ gives a real-analytic interpolation of the exponential tower.
- **Verification Note (`2026-11-30`):** Author, full German title (including "und verwandter Funktionalgleichungen"), journal, volume 187, pages 56–67, DOI, and the Abel-equation construction confirmed via EuDML and Crelle metadata.

### 7. D. Richardson (1997) — Zero Recognition for Elementary Constants
- **Author:** Daniel Richardson
- **Title:** "How to recognize zero"
- **Year:** 1997
- **Journal:** *Journal of Symbolic Computation*
- **Volume / Issue / Pages:** Vol. 24, No. 6, pp. 627–645
- **DOI:** `10.1006/jsco.1997.0157`
- **Location of Relevant Statement:** Main algorithm and termination theorem conditional on Schanuel's conjecture.
- **Statement:** Let $\mathcal{E}$ be the class of constant expressions built from rational numbers using $+, -, \times, \div$, $\exp$, and $\log$ (avoiding zero denominators and $\log 0$). There is an explicit semi-algorithm that takes an expression $E \in \mathcal{E}$ and searches in parallel for (i) a high-precision numerical enclosure proving $E \ne 0$, or (ii) a proof that $E = 0$ by expressing the exponential-logarithmic generators in terms of a $\mathbb{Q}$-linearly independent tuple $(z_1, \dots, z_n)$, finding an algebraic relation of transcendence degree $\le n$ via lattice reduction / elimination, and verifying that $E$ vanishes identically on the resulting irreducible variety via a Cauchy–Riemann / differential condition. Whenever the procedure terminates, its output is unconditionally correct; if Schanuel's conjecture holds, the procedure terminates on every input $E \in \mathcal{E}$.
- **Verification Note (`2026-11-30`):** Author, title, journal, volume 24, issue 6, pages 627–645, DOI, and conditional termination theorem confirmed.

### 8. A. Macintyre and A. Wilkie (1996) — Decidability of the Real Exponential Field
- **Authors:** Angus Macintyre and Alex J. Wilkie
- **Title:** "On the decidability of the real exponential field"
- **Year:** 1996
- **Book / Collection:** *Kreiseliana: About and Around Georg Kreisel*, edited by Piergiorgio Odifreddi
- **Publisher / Pages:** A K Peters, Wellesley, Mass., pp. 441–467
- **ISBN:** `978-1-56881-061-4`
- **Location of Relevant Statement:** Main decidability theorem under the Real Schanuel Conjecture.
- **Statement:** Let $\mathbb{R}_{\exp} = (\mathbb{R}, +, \cdot, <, 0, 1, \exp)$ be the real exponential field, and let the Real Schanuel Conjecture ($\mathrm{RSC}$) be the statement that for any $\alpha_1, \dots, \alpha_n \in \mathbb{R}$ linearly independent over $\mathbb{Q}$, $\operatorname{trdeg}_{\mathbb{Q}} \mathbb{Q}(\alpha_1, \dots, \alpha_n, e^{\alpha_1}, \dots, e^{\alpha_n}) \ge n$. Assuming $\mathrm{RSC}$, the first-order theory $\operatorname{Th}(\mathbb{R}_{\exp})$ is recursively axiomatizable and decidable.
- **Verification Note (`2026-11-30`):** Authors, title, volume editor (P. Odifreddi), publisher (A K Peters), year (1996), page range (pp. 441–467), and conditional decidability statement confirmed.

### 9. B. Zilber (2005) — Pseudo-Exponentiation
- **Author:** Boris Zilber
- **Title:** "Pseudo-exponentiation on algebraically closed fields of characteristic zero"
- **Year:** 2005
- **Journal:** *Annals of Pure and Applied Logic*
- **Volume / Issue / Pages:** Vol. 132, No. 1, pp. 67–95
- **DOI:** `10.1016/j.apal.2004.07.001`
- **Location of Relevant Statements:** Section 2 (axioms of pseudo-exponentiation: ELA-field, standard cyclic kernel $\tau\mathbb{Z}$, Schanuel predimension property $\delta(\bar{z}) = \operatorname{trdeg}_{\mathbb{Q}}(\bar{z}, E(\bar{z})) - \operatorname{ldim}_{\mathbb{Q}}(\bar{z}) \ge 0$, Strong Exponential-Algebraic Closedness, Countable Closure Property) and Section 5 (Categoricity Theorem).
- **Statement:** Let $\mathcal{K}$ be the class of strongly exponentially-algebraically closed fields $(F, +, \cdot, E)$ of characteristic zero with standard cyclic kernel $\ker E = \tau\mathbb{Z}$ ($\tau$ transcendental), satisfying the Schanuel property $\delta(V) \ge 0$ for all finite-dimensional $\mathbb{Q}$-subspaces $V \subseteq F$ and the Countable Closure Property. Then for every uncountable cardinal $\kappa$, there is up to isomorphism a unique model in $\mathcal{K}$ of cardinality $\kappa$.
- **Verification Note (`2026-11-30`):** Author, title, journal, volume 132, issue 1, pages 67–95, DOI, axiom list, and uncountable categoricity theorem confirmed.

### 10. J. Pila and A. Wilkie (2006) — Rational Points of a Definable Set
- **Authors:** Jonathan Pila and Alex J. Wilkie
- **Title:** "The rational points of a definable set"
- **Year:** 2006
- **Journal:** *Duke Mathematical Journal*
- **Volume / Issue / Pages:** Vol. 133, No. 3, pp. 591–616
- **DOI:** `10.1215/S0012-7094-06-13336-7`
- **Location of Relevant Statement:** Section 1, Theorem 1.8 (and uniform family version Theorem 1.9).
- **Statement (Theorem 1.8):** Let $X \subset \mathbb{R}^n$ be a set definable in an o-minimal structure over $\mathbb{R}$, let $X^{\text{alg}}$ be the algebraic part of $X$ (the union of all connected semialgebraic subsets of $X$ of positive dimension), and let $N(X - X^{\text{alg}}, T)$ be the number of rational points in $X - X^{\text{alg}}$ of multiplicative height at most $T$. Then for every $\varepsilon > 0$ there is a constant $c(X, \varepsilon) > 0$ such that
  $$N(X - X^{\text{alg}}, T) \le c(X, \varepsilon)\, T^\varepsilon.$$
- **Verification Note (`2026-11-30`):** Authors, title, journal, volume 133, issue 3, pages 591–616, DOI, and exact wording of Theorems 1.8 and 1.9 confirmed via Project Euclid metadata.

### 11. M. Kontsevich and D. Zagier (2001) — Periods
- **Authors:** Maxim Kontsevich and Don Zagier
- **Title:** "Periods"
- **Year:** 2001
- **Book / Collection:** *Mathematics Unlimited — 2001 and Beyond*, edited by Björn Engquist and Wilfried Schmid
- **Publisher / Pages:** Springer-Verlag, Berlin, Heidelberg, pp. 771–808
- **ISBN / DOI:** ISBN `978-3-642-63114-6` (print), `978-3-642-56478-9` (eBook); DOI: `10.1007/978-3-642-56478-9_39`
- **Location of Relevant Statement:** Section 1.1, Definition of a period (p. 772).
- **Statement (Definition of a Period):** "A period is a complex number whose real and imaginary parts are values of absolutely convergent integrals of rational functions with rational coefficients, over domains in $\mathbb{R}^n$ given by polynomial inequalities with rational coefficients." (Equivalently, rational functions and rational coefficients may be replaced by algebraic functions and algebraic coefficients.)
- **Verification Note (`2026-11-30`):** Authors, title, book title, editors, publisher, year, page range (pp. 771–808), DOI, and verbatim definition of a period confirmed.

---

## Part B — Complete Mapping of Stop-List Items 1 to 14 to Rounds 3 to 6 Evidence

Every Lean module and theorem name cited below has been verified to exist in `pitower/formal_lean/PiTower/Verified/`.

---

### Kernel-Checked Barriers (Stop-List Items 1 to 6)

#### Stop-List Item 1: Exponential-Field Algebra (Defect at Most 1)
- **Stop-List Statement:** Exponential-field algebra: any statement true in all exponential fields with Schanuel defect at most 1, including Lindemann–Weierstrass, Baker's theorem, algebraic independence of logarithms, and the four, five and six exponentials statements in their strong forms.
- **Repository Report Paths and Sections:**
  - `pitower/curriculum_memory/EXPONENTIAL_FIELD_BARRIER.md` §0 (Claims C1–C6, E1–E4), §1.4–1.5 (Lemmas 1.6–1.8), §2 (Theorem 1), §3 (Lemmas 3.1–3.2, Proposition 3.3), §4 (Theorems 2–3, Corollary 4), §5 (Corollaries 7–8, Theorem 6)
  - `pitower/curriculum_memory/ROUND3_DISCOVERY_REPORT.md` §1 (`T4_1`, `T4_2`), §2 Track IV, §3.1, §5.1
  - `pitower/curriculum_memory/ROUND4_DISCOVERY_REPORT.md` §1 (`R4.1a`, `R4.1b`)
  - `pitower/curriculum_memory/ROUND5_DISCOVERY_REPORT.md` §1 (`R5.7a / R5.13b`), §4.1 item 1
  - `pitower/curriculum_memory/ROUND6_DISCOVERY_REPORT.md` §1 (`R6.M3a`, `R6.M3c`), §4.1 item 1
  - `pitower/curriculum_memory/MOONSHOT_BEYOND_LOCK4_REPORT.md` §1 (`Mission 1 — Lock 1C Conjecture Taxonomy`)
- **Verified Lean Modules and Theorems (`pitower/formal_lean/PiTower/Verified/`):**
  - `ExponentialFieldBarrier.lean`: `fivePointConfig_trdeg_eq_four`, `fivePointConfig_predim_proper`, `fivePointConfig_predim`, `S1_five_point_tower_config`, `S2_free_exp_extension`, `S2_free_log_extension`, `S3_relative_predim_chain`, `S4_countable_ela_barrier`, `t4_2`
  - `RationalTowerBarrier.lean`: `predim_of_not_T`, `r4_1b`
  - `AbstractExpImplications.lean`: `baker_of_ail`, `fourExp_of_ail`, `sixExp_of_fourExp`, `r4_1a`
  - `BarrierSchanuelDefectAndEulerGs.lean`: `SatisfiesSchanuelDefect`, `satisfiesSchanuelDefect_one_of_predim_avoiding`, `t4_2_barrier_schanuel_defect_one`, `r4_1b_barrier_schanuel_defect_one`, `schanuel_defect_zero_vs_one_contrast`
  - `HeightUniformBarrierAndNivenExp.lean`: `tower_predim_proper`, `ela_predim_avoiding`, `tower_barrier_core`, `height_uniform_barrier_schanuel_defect_one`, `height_two_barrier_schanuel_defect_one`, `height_three_barrier_schanuel_defect_one`
  - `MoonshotFourExpAndTowerReductions.lean`: `strongFourExpFull_of_ail`, `strongFourExp_of_ail`, `lock1_strongFourExp_insufficient_for_height_uniform_pi_tower`, `lock1_strongFourExp_insufficient_for_tet2_pi`, `lock1_strongFourExp_insufficient_for_tet4_pi_cyclic_kernel`, `lock1_strongFourExp_insufficient_for_tet4_rat`, `lock1_strongFourExp_insufficient_for_tet4_22_div_7`
  - `MoonshotStructuralRankAndUniversalLock4c.lean`: `sharpSixExp_of_strongFourExpFull`, `strongSixExp_of_sharpSixExp`, `strongFiveExpFull_of_ail`, `lock1c_suite_of_ail`
- **Structural Kill Reason:** For every tower height $h \ge 2$ and every integer $N \ge 2$, the $(h+1)$-dimensional tower configuration $D_0 = \operatorname{span}_{\mathbb{Q}}(i\pi_K, \ell, \pi_K\ell, \dots, w_{h-1}\ell)$ has $\operatorname{trdeg}_{\mathbb{Q}}(D_0 \cup E_0(D_0)) = h$ ($\delta(D_0) = -1$) while every proper subspace $W \subsetneq D_0$ satisfies $\delta(W) \ge 0$ by partial-derivation Jacobian rank. Free kernel-preserving Kirby–Zilber ELA-closure produces a countable algebraically closed exponential field $(K, E)$ with standard cyclic kernel $2i\pi_K\mathbb{Z}$ and ${}^h_\ell\pi_K = N$ (and similarly $(K_r, E_r)$ with ${}^4_\lambda r = N$ for any non-integer rational $r > 1$) in which $\delta(V) \ge \delta(V \cap D_0) \ge -1$ (`SatisfiesSchanuelDefect K E 1`) holds for all finite-dimensional subspaces $V \subseteq K$. Because $D_0 \cap \overline{\mathbb{Q}} = \{0\}$ and $D_0 \not\subseteq \Lambda$, every subspace of $\overline{\mathbb{Q}}$ or $\Lambda$ has $\delta \ge 0$, so $(K, E)$ satisfies Lindemann–Weierstrass, Baker's theorem, Algebraic Independence of Logarithms (`AIL`), and therefore Strong Four, Strong Five, Sharp Six, and Strong Six Exponentials.

---

#### Stop-List Item 2: The Structural Rank Conjecture and Named Rank Conjectures
- **Stop-List Statement:** The structural rank conjecture and every named rank conjecture of that family: they hold inside the barrier models.
- **Repository Report Paths and Sections:**
  - `pitower/curriculum_memory/MOONSHOT_BEYOND_LOCK4_REPORT.md` Executive Summary item 1, §1 (`Mission 1 — Lock 1C Conjecture Taxonomy`, Tables 1.1–1.3)
  - `pitower/curriculum_memory/ROUND6_DISCOVERY_REPORT.md` §1 (`R6.M3b`, `R6.M3c`), §4.1 item 1 (`Lock 1C`)
  - `pitower/curriculum_memory/ROUND6_PARK_MEMO.md` §1 item 2 (`Lock 1C`)
- **Verified Lean Modules and Theorems (`pitower/formal_lean/PiTower/Verified/`):**
  - `MoonshotStructuralRankAndUniversalLock4c.lean`: `SatisfiesStructuralRank`, `structuralRank_of_ail`, `MatrixObeysStructuralRank`, `lock1c_suite_of_ail`, `rankOne_grid_structural_data`, `two_tower_grid_no_structural_contradiction`, `lock1c_structuralRank_insufficient_for_tet2_pi`, `lock1c_structuralRank_insufficient_for_tet4_pi`, `lock1c_structuralRank_insufficient_for_tet4_22_div_7`, `lock1c_structuralRank_insufficient_all_targets`, `o3_structuralRank_fails_without_ail`
  - `MoonshotFourExpAndTowerReductions.lean`: `o3_fourExp_pi_pow_pi_grid_vacuous`, `o3_fourExp_two_sqrt2_grid_vacuous`, `o3_fourExp_two_tower_grid_vacuous`, `o3_fourExp_rat_tower_grid_vacuous`
- **Structural Kill Reason:** In any characteristic-0 exponential field $(K, E)$ satisfying Algebraic Independence of Logarithms (`SatisfiesAIL K E`), any $\mathbb{Q}$-linearly independent basis $u_1, \dots, u_r \in \Lambda$ of logarithms of algebraic numbers is algebraically independent over $\overline{\mathbb{Q}}$. Therefore, the specialization map $\overline{\mathbb{Q}}[X_1, \dots, X_r] \to K$ sending $X_k \mapsto u_k$ is injective, so a minor determinant of a matrix $M = c_0 + \sum_{k=1}^r u_k A_k$ vanishes in $K$ if and only if the corresponding formal polynomial minor determinant of $M_{\text{str}} = c_0 + \sum_{k=1}^r X_k A_k$ vanishes identically in $\overline{\mathbb{Q}}(X_1, \dots, X_r)$. Thus `AIL` unconditionally implies Diaz–Roy's Structural Rank Conjecture (`structuralRank_of_ail`) as well as Strong 4E/5E/6E and the sharp rank bound $dl/(d+l)$, so all of them hold inside the Lock-1 barrier models where $\pi_K^{\pi_K} = N$, ${}^4\pi_K = N$, and ${}^4_\lambda(22/7) = N$.

---

#### Stop-List Item 3: Ordered Real-Closed Exponential Fields Without Derivative-Scale Control
- **Stop-List Statement:** Ordered real-closed exponential fields with integer parts, convexity of $\exp$, conjugation and a cyclic kernel, without control at the scale of the derivative.
- **Repository Report Paths and Sections:**
  - `pitower/curriculum_memory/ORDERED_EXP_BARRIER_STUDY.md` §0 (Claims Q1a–Q1d, Q2, S, A, B, D), §1 (Theorems 1.1, 1.3, Proposition 1.2, Remark 1.4), §2 (Theorem 2.1, Corollary 2.2), §3 (Lemma 3.1), §4 (Theorem 4.1, Corollary 4.2, Remark 4.3), §5 (Lemma 5.1), §6 (Theorem 6.1, Claims 1–3, Lemma M), §7 (Dichotomy table)
  - `pitower/curriculum_memory/ROUND4_DISCOVERY_REPORT.md` §1 (`R4.1c`, `RealSuperRootBarrier.lean`, `OrderedTrigCollapse.lean`, `CauchyRiemannAndDim3.lean`, `OrderedFourPointPredim.lean`), §2.1, §4.1
  - `pitower/curriculum_memory/ROUND5_DISCOVERY_REPORT.md` §1 (`R5.14c / R5.17c`), §4.2 item 3
  - `pitower/curriculum_memory/ROUND6_DISCOVERY_REPORT.md` §1 (`R6.M1a`), §4.1 item 2 (`Lock 2`) and item 4 (`Lock 4A`)
- **Verified Lean Modules and Theorems (`pitower/formal_lean/PiTower/Verified/`):**
  - `OrderedExpBarrier.lean`: `archimedean_iff_integerPart_eq_intCast`, `nonarchimedean_iff_exists_nonstandard_integer`, `ordered_tower_separation_and_consecutive_exclusion`, `r4_1c`
  - `OrderedTrigCollapse.lean`: `shepherdson_fin_eq_int_cast`, `tower_three_four_shepherdson_iff_int_cast`, `ordered_barrier_standard_part_collapse`, `standard_part_forcing_of_monotone_exp`, `trig_taylor_forces_st_eq_exp`, `trig_taylor_forces_st_pi_eq_real_pi`, `ordered_trig_collapse_int`, `ordered_trig_collapse_shepherdson`, `decoupled_trig_model_without_T_trig`
  - `CauchyRiemannAndDim3.lean`: `dim_span_superroot_ge_three`, `dim_span_superroot_in_three_four_ge_three`, `hasDerivAt_anisoExp_iff`, `anisotropic_cauchy_riemann_barrier`
  - `OrderedFourPointPredim.lean`: `ordered_cut_exp_consistency`, `ordered_cut_log_consistency`, `generic_real_tower_predim_nonneg`, `generic_real_tower_full_trdeg_eq_four`
  - `RealSuperRootBarrier.lean`: `existsUnique_superroot_in_three_four`, `superroot_real_schanuel_transcendental`, `existsUnique_transcendental_superroot_in_three_four`
  - `OrderedTheoremBLemma51AndClaim1.lean`: `finrank_vRel_le_one`, `finrank_vRel_superroot_le_one`, `ker_jacL_inf_relR`, `affine_fPow_study_classification`, `OrderedGenericTowerGermProp`, `ordered_theoremB_base_step_conditional`
  - `OrderedExpBarrierTheoremB.lean`: `orderedGenericTowerGerm_nonempty`, `ordered_generic_tower_germ_unconditional`, `ordered_generic_tower_germ_superroot`, `ordered_theoremB_base_step_unconditional`, `orderedGenericTowerGermProp_iff`
  - `MoonshotZeroDefectAnalyticRigidity.lean`: `analytic_pinning`, `metric_separation_theorem`
- **Structural Kill Reason:** In any ordered field $R$ with a Shepherdson / Mourgues–Ressayre integer part $Z_R$ and monotone exponential $E$, $Z_R \cap \operatorname{Fin}(R) = \mathbb{Z}$, and ${}^4\pi_R = N \in \mathbb{Z}$ with $3 < \pi_R < 4$ forces the archimedean standard part $\operatorname{st}(\pi_R)$ to equal the real fourth super-root $t_N \in (3, 4)$ (${}^4 t_N = N$). Because $\dim_{\mathbb{Q}}\operatorname{span}_{\mathbb{Q}}\{1, t_N, {}^2 t_N, {}^3 t_N\} \ge 3$ unconditionally (`dim_span_superroot_ge_three`), the relation space $V_{\text{rel}}$ has dimension $r \le 1$, and an infinitesimal generic sequence in the hyperreals $\mathbb{R}^*$ (`ordered_theoremB_base_step_unconditional`) yields a 4-point real tower germ with $\ell, w_1, w_2, w_3$ algebraically independent over $\mathbb{Q}$, strict real Taylor convexity $E(x) > 1 + x$ ($x \ne 0$), and $3 < w_1 < 4$. Extending by order-preserving AM–GM real cuts $(e_{\mathbb{R}}), (l_{\mathbb{R}})$ and unimodular circle cuts $(e_I), (l_I)$ produces a real-closed exponential field $R$ with $F = R(i)$ satisfying conjugation invariance, cyclic kernel $2i\pi_R\mathbb{Z}$, `LW + Baker + AIL + 4E + 6E + SC_≤4`, Shepherdson integer part $Z_R$, and ${}^4\pi_R = N \in \mathbb{Z} \subseteq Z_R$. On $\mathbb{C}$ itself, the smooth anisotropic homomorphism $E_b(x + iy) = e^{x + iby}$ with $b = \pi/t_N$ satisfies all real-exponential and cyclic-kernel properties with ${}^4\pi_{E_b} = N$, failing only Cauchy–Riemann complex differentiability $E'(0) = 1$ (`hasDerivAt_anisoExp_iff`), while adding the derivative-scale trigonometric Taylor axiom $|E(ix) - 1 - ix| \le x^2$ forces $\operatorname{st}(\pi_R) = \pi$ and collapses the ordered model back to the original problem in $\mathbb{R}$ (`ordered_trig_collapse_shepherdson`).

---

#### Stop-List Item 4: Homomorphisms into $\mathbb{G}_a^{d_0} \times \mathbb{G}_m^{d_1}$ with Algebraic Tangent Data
- **Stop-List Statement:** Homomorphisms into $\mathbb{G}_a^{d_0} \times \mathbb{G}_m^{d_1}$ with algebraic tangent data, in every dimension.
- **Repository Report Paths and Sections:**
  - `pitower/curriculum_memory/MOONSHOT_BEYOND_LOCK4_REPORT.md` Executive Summary item 2, §2 (`Mission 2 — Universal Lock 4C Across G = G_a^{d_0} x G_m^{d_1}`)
  - `pitower/curriculum_memory/MOONSHOT_ZERO_DEFECT_REPORT.md` Executive Summary item 4, §4 (`Part 4 — Complex-Analytic 2 x 2 Kronecker / Hörmander d-bar / Arakelov Slope Probe`)
  - `pitower/curriculum_memory/ROUND6_DISCOVERY_REPORT.md` §1 (`R6.M1a`, `R6.M1c`, `R6.M3b`, `R6.M3c`), §4.1 item 4 (`Lock 4A / 4B / 4C`)
  - `pitower/curriculum_memory/ROUND6_PARK_MEMO.md` §1 item 3 (`Locks 4A, 4B & Universal Lock 4C`)
- **Verified Lean Modules and Theorems (`pitower/formal_lean/PiTower/Verified/`):**
  - `MoonshotDerivativeObstructionAndKroneckerDrop.lean`: `lock4b_gm2_no_algebraic_tangent_derivation`, `lock4b_ga_gm2_no_algebraic_point_and_tangent`, `lock4b_pi_pow_pi_instance`, `lock4b_one_pi_tangent_unconditional`, `lock4b_two_tower_sqrt2_instance`, `lock4b_i_pi_log_two_instance`
  - `MoonshotStructuralRankAndUniversalLock4c.lean`: `SatisfiesRuleA2`, `universal_lock4c_entries_mem_qbarSpanLogs`, `universal_lock4c_obeys_structuralRank`, `universal_lock4c_injective_additive_kills_mult`, `SatisfiesUniversalLock4C`, `universal_lock4c_of_ail`, `universal_lock4c_injective_kills_mult_complex`, `universal_lock4c_holds_in_lock1_models`, `nonAlgTangent_gm3_escapes_lock1`
  - `MoonshotZeroDefectAnalyticRigidity.lean`: `kronecker_stall`, `fourExp_no_derivative_stall`, `lock4_kronecker_exponent_balance`
- **Structural Kill Reason:** For any analytic subgroup homomorphism $\phi : \mathbb{C}^m \to G(\mathbb{C}) = \mathbb{G}_a^{d_0} \times \mathbb{G}_m^{d_1}$ and lattice $\Gamma \subseteq \mathbb{C}^m$ satisfying Rule A1 (the tangent Lie subalgebra $W = d\phi_0(\mathbb{C}^m) = \ker(H_a \mid H_m)$ is defined over $\overline{\mathbb{Q}}$) and Rule A2 ($\phi(\Gamma) \subseteq G(\overline{\mathbb{Q}})$, so $d\phi_0(\gamma_s) = (x_s, Q_s u)$ with $x_s \in \overline{\mathbb{Q}}^{d_0}$ and $u \in \Lambda^r$), the equation $H_a x_s + H_m Q_s u = 0$ has entries in $\overline{\mathbb{Q}} + \operatorname{span}_{\overline{\mathbb{Q}}}(\Lambda)$. Under `AIL` (`SatisfiesAIL K E`), $1$ and a $\mathbb{Q}$-basis of $\Lambda$ are linearly independent over $\overline{\mathbb{Q}}$ (by Baker's theorem), forcing the additive equation $H_a x_s = 0$ and the multiplicative equation $H_m Q_s = 0$ to decouple completely (`universal_lock4c_of_ail`). Furthermore, if $H_a$ is injective on the additive tangent projection, $x_s \in \overline{\mathbb{Q}}^{d_0}$ forces all lattice points to be algebraic, which by Hermite–Lindemann forces the multiplicative logarithm coordinates $Q_s u$ to vanish (`universal_lock4c_injective_additive_kills_mult`); and on $\mathbb{G}_m^2$ or $\mathbb{G}_a \times \mathbb{G}_m^2$ at a single lattice point, Gelfond–Schneider rules out any nonzero $\overline{\mathbb{Q}}$-tangent derivation (`lock4b_gm2_no_algebraic_tangent_derivation`, `lock4b_ga_gm2_no_algebraic_point_and_tangent`). Thus Universal Lock 4C holds in all Lock-1 models across all dimensions $(d_0, d_1, m, l)$ (`universal_lock4c_holds_in_lock1_models`).

---

#### Stop-List Item 5: Galois-Conjugate Branches of a Rational Base
- **Stop-List Statement:** Galois-conjugate branches of a rational base: the defect stays 1.
- **Repository Report Paths and Sections:**
  - `pitower/curriculum_memory/MOONSHOT_ZERO_DEFECT_REPORT.md` Executive Summary item 2, §2 (`Part 2 — Multi-Branch Galois-Conjugate Torus for ^4(a/p) = N`)
  - `pitower/curriculum_memory/MOONSHOT_BEYOND_LOCK4_REPORT.md` §1.1, §1.2
  - `pitower/curriculum_memory/ROUND6_DISCOVERY_REPORT.md` §1 (`R6.M1b`, `R6.M2a`, `R6.M2b`), §2.1, §4.1 item 1 (`Lock 1B`)
  - `pitower/curriculum_memory/ROUND6_PARK_MEMO.md` §1 item 1 (`Lock 1B`)
- **Verified Lean Modules and Theorems (`pitower/formal_lean/PiTower/Verified/`):**
  - `MoonshotGaloisEquivariantBarrier.lean`: `irreducible_X_pow_sub_C_eisenstein_rat`, `finrank_adjoin_beta_eq_prime`, `galois_cyclotomic_linearIndependent`, `sum_betaConj_eq_zero`, `prod_gammaConj_eq_one`, `galois_conjugate_torus_law_in_rat_barrier`, `ratConfig_ela_galois_model`, `lock1b_galois_conjugate_torus_defect_one`, `lock1b_22_div_7_seven_branch_defect_one`, `o3_galois_torus_without_top_rung_zero_defect`
  - `MoonshotRationalTowerGaloisAndBounds.lean`: `minpoly_tetration_two_div_prime`, `finrank_adjoin_tetration_two_div_prime`, `minpoly_tetration_two_22_div_7`, `sum_galois_conjugates_eq_zero`, `prod_exp_galois_branches_eq_one`, `barrier_realizes_galois_branches`, `barrier_galois_branches_free`, `galois_branches_22_div_7`, `barrier_22_div_7_galois_branches_free`
- **Structural Kill Reason:** For a reduced rational base $r = a/p > 1$ with prime denominator $p$ (such as $r = 22/7$, $p = 7$), the second tower rung $\beta_0 = (a/p)^{a/p}$ has minimal polynomial $X^p - (a/p)^a$ by Eisenstein's criterion (`irreducible_X_pow_sub_C_eisenstein_rat`), generating a degree-$p$ radical extension whose $p$ Galois conjugates $\beta_j = \zeta_p^j \beta_0$ ($0 \le j < p$) satisfy the zero-trace relation $\sum_{j=0}^{p-1} \beta_j = 0$ and span a $(p-1)$-dimensional $\mathbb{Q}$-subspace. While the exponential values $\gamma_j = E(\beta_j \lambda)$ along $\lambda = \log(a/p)$ satisfy the multiplicative torus constraint $\prod_{j=0}^{p-1} \gamma_j = 1$, that single multiplicative relation reduces $\operatorname{trdeg}_{\mathbb{Q}}$ by 1 and simultaneously matches the single additive linear dependence $\sum_{j=0}^{p-1} \beta_j \lambda = 0$ reducing $\dim_{\mathbb{Q}}$ by 1. Adjoining the top rung $\gamma_0 \lambda = \log N$ under ${}^4(a/p) = N$ adds 1 to $\dim_{\mathbb{Q}} V_p$ (from $p+1$ to $p+2$ in the unsplit base, or $9$ to $10$ for $r = 22/7$) while leaving $\operatorname{trdeg}_{\mathbb{Q}} = p + 1$ ($8$ for $r = 22/7$), so the Schanuel defect remains $\delta = (p+2) - (p+1) = 1$ across all $p$ branches (`lock1b_galois_conjugate_torus_defect_one`, `lock1b_22_div_7_seven_branch_defect_one`).

---

#### Stop-List Item 6: Linear Differential Equations and Mahler-Type Functional Equations
- **Stop-List Statement:** Linear differential equations and Mahler-type functional equations for $z^z$ and iterated exponentials.
- **Repository Report Paths and Sections:**
  - `pitower/curriculum_memory/MAHLER_HOLONOMY_TOWER_STUDY.md` §1 (Core Findings 1–2), §2 (Tables 2.1–2.2, $p$-adic vs. archimedean branch disconnection), §3.1 (Inapplicability of Mahler's method), §4 (Redteam 23-decoy falsification ledger)
  - `pitower/curriculum_memory/WAVE3_HANKEL_AND_ITERATED_EXP_AUDIT.md` §4 (`Part 3: auxiliary polynomials in the tower functions`, Lemma 4.1)
  - `pitower/curriculum_memory/ROUND5_DISCOVERY_REPORT.md` §1 (`R5.7b / R5.15d`), §4.1 item 3
  - `pitower/curriculum_memory/ROUND6_DISCOVERY_REPORT.md` §4.1 item 3 (`Lock 3`)
- **Verified Lean Modules and Theorems (`pitower/formal_lean/PiTower/Verified/`):**
  - `IteratedExpGrowthWall.lean`: `algIndep_towerUSix`, `algIndep_towerU`, `towerU_at_period`, `towerU_jet_at_period`, `towerU_jet_superroot_indistinguishable`, `towerU_no_smallness`, `schwarz_gain_cap`, `towerU_growth_wall`, `towerU_no_smallness_uniform`, `o3_wall_separates_finite_order`
  - `IteratedExpGrowthWallClosure.lean`: `multiTermTet_eventually_ge_exp_exp`, `towerUPolyEval_eventually_ge_exp_exp`, `multiTermTet_infinite_order`, `multiTerm_towerU_infinite_order`, `towerUPolyEval_infinite_order`, `entire_infinite_order_cauchy_wall_uniform`, `multiTermTet_growth_wall_uniform`, `multiTerm_towerU_growth_wall_uniform`, `towerUPolyEval_growth_wall_uniform`, `entire_infinite_order_schwarz_cap_uniform`, `multiTerm_towerU_schwarz_deficit`, `multiTerm_towerU_schwarz_extrapolation_wall`, `towerUPolyEval_schwarz_deficit`, `o3_multiTerm_separates_all_finite_orders`
- **Structural Kill Reason:** In the logarithmic chart $u = \log z$, the iterated exponential functions $u, e^u, z^z = e^{u e^u}, {}^3 z, {}^4 z$ are entire functions of infinite order: for any non-constant polynomial combination in $\mathbb{C}[u, e^u, z^z, {}^3 z, {}^4 z]$ involving height $\ge 2$, the maximum modulus on a disk of radius $R$ grows at least doubly exponentially, $\max_{|u - \log\pi| \le R} |f(u)| \ge \exp(\exp(c R))$ (`towerUPolyEval_eventually_ge_exp_exp`, `towerUPolyEval_infinite_order`), violating the finite-order / polynomial-exponential growth bound of solutions to linear differential equations with polynomial coefficients (D-finite / holonomic functions). Likewise, for any base $x > e^{1/e}$, the tower generating series $T_x(z) = \sum_{h=0}^\infty ({}^h x) z^h$ has archimedean convergence radius $R_{\text{arch}} = 0$ and coefficient growth $\log({}^h x) = {}^{h-1} x \log x$ violating the $O(h)$ bit-length growth of any $d$-Mahler functional equation $\sum_{j=0}^m P_j(z) f(z^{d^j}) = 0$ and the $O(h\log h)$ Gevrey bound of any D-finite series; moreover, every real fourth super-root $t_N \in (3, 4)$ shares the exact same non-D-finite, non-Mahler divergence while satisfying ${}^4 t_N = N \in \mathbb{Z}$.

---

### Examined and Dead Written Analyses (Stop-List Items 7 to 14)

*(Note: While items 7 to 14 are categorized in `pitower/purposes_round7.md` Section 6 under written analyses, several of their underlying inequalities were also kernel-checked in `Verified/`; those companion Lean declarations are listed alongside the written reports below.)*

#### Stop-List Item 7: Auxiliary Polynomials in $z, \log z, e^{iz}, z^z, {}^3z, {}^4z$ at $z = \pi$
- **Stop-List Statement:** Auxiliary polynomials in $z, \log z, e^{iz}, z^z, {}^3z, {}^4z$ with all derivatives at $z = \pi$ and Philippon's criterion: the Schwarz lemma gains $o(T\log T)$ against a cost of $T\log T$; multiplicity estimates are not the obstacle.
- **Repository Report Paths and Sections:**
  - `pitower/curriculum_memory/WAVE3_HANKEL_AND_ITERATED_EXP_AUDIT.md` §0 (`W3.T1`, `W3.T2`), §1 (row 6, "Gabrielov–Khovanskii multiplicity wall"), §4.1–4.6 (`Part 3: auxiliary polynomials in the tower functions`, Lemma 4.1, Tables in §4.2, §4.5, §4.6)
  - `pitower/curriculum_memory/ROUND5_DISCOVERY_REPORT.md` §1 (`R5.7b / R5.15d`), §4.1 item 3
- **Companion Lean Modules and Theorems (`pitower/formal_lean/PiTower/Verified/`):**
  - `IteratedExpGrowthWall.lean`: `towerU_at_period`, `towerU_jet_at_period`, `towerU_no_smallness`, `schwarz_gain_cap`, `towerU_growth_wall`, `towerU_no_smallness_uniform`
  - `IteratedExpGrowthWallClosure.lean`: `entire_infinite_order_cauchy_wall_uniform`, `towerUPolyEval_growth_wall_uniform`, `multiTerm_towerU_schwarz_deficit`, `towerUPolyEval_schwarz_deficit`
- **Quantitative and Structural Kill Reason:**
  1. *Multiplicity is available and is not the bottleneck:* In the logarithmic chart $u = \log z$, the six functions $u, e^u, e^{u e^u}, {}^3z, {}^4z, e^{i e^u}$ form an explicit triangular Gabrielov–Vorobjov Pfaffian chain of order $r = 5$ and degree $\alpha = 7$, whose zero-multiplicity bound at degree $D$ is $2^{10} D(D+7)^5 \asymp D^6$, matching the parameter count exponent $\binom{D+6}{6} \asymp D^6$ (and at $D = 1$ the exact maximal multiplicity is $6$).
  2. *Infinite-order growth defeats Schwarz smallness:* To bound the $T$-th derivative at $u = \log\pi$ via Cauchy's integral formula and the Schwarz lemma on a disk of radius $R$, Cauchy's factorial factor $\Gamma(T+1) / R^T$ costs $T\log T - T\log R$. However, on $|u - \log\pi| \le R$, $|z^z|$ already reaches $\exp((L+R)\pi e^R)$ ($L = \log\pi$). By Lemma 4.1 of `WAVE3_HANKEL_AND_ITERATED_EXP_AUDIT.md` (`towerU_no_smallness`), for every $T \ge 1$ and $R > 0$,
     $$\frac{\Gamma(T+1)}{R^T} \max_{|u - \log\pi| \le R} |z^z| \ge 1.$$
     Balancing $\exp(c e^R)$ against $T\log T$ forces $R \le O(\log T)$, so the Schwarz gain $T\log R = O(T\log\log T) = o(T\log T)$ cannot overcome Cauchy's $T\log T$ derivative factorial cost and produces zero smallness for Philippon's criterion (which requires decay $\exp(-N^a)$ with $a > 5$). In the $z$-chart directly, the branch point at $z = 0$ restricts any simply connected domain around $\pi$ to Koebe conformal radius at most $4\pi$, and $\Gamma(T+1) > (4\pi)^T$ for all $T \ge 32$.
  3. *True-negative confirmation at $u_k = 2\pi i k$:* At the infinite group of points $u_k = 2\pi i k$ ($k \in \mathbb{Z}$, corresponding to $z = 1$), the five algebraically independent entire functions $u, e^u, z^z, {}^3z, {}^4z$ and all of their $u$-derivatives take values in $\mathbb{Z}[2\pi i k] \subset \mathbb{Q}(i\pi)$, a field of transcendence degree $1$ (`towerU_jet_at_period_mem_adjoin`), proving that any parameter-vs-multiplicity count that ignores infinite growth order predicts a false contradiction.

---

#### Stop-List Item 8: Several-Variable Auxiliary Polynomials at $(\pi, \dots, \pi)$
- **Stop-List Statement:** The same in several variables at $(\pi, \dots, \pi)$: more conditions for the same gain.
- **Repository Report Paths and Sections:**
  - `pitower/curriculum_memory/WAVE3_HANKEL_AND_ITERATED_EXP_AUDIT.md` §4.5 (final paragraph: "Several variables $z_1, \dots, z_m$ do not help"), §4.6 (Stage B gate table, row 5: "Several variables at $(\pi, \dots, \pi)$")
- **Quantitative and Structural Kill Reason:** Passing to $m$ complex variables $(z_1, \dots, z_m)$ in the tower functions still provides only the single diagonal evaluation point $(\pi, \dots, \pi)$ where the tower values lie in the hypothetical transcendence-degree-4 field $\mathbb{Q}(i, \pi, \log\pi, \pi^\pi, {}^3\pi)$. Forcing total-order-$T$ partial derivatives to vanish at a single point in $\mathbb{C}^m$ imposes $\binom{T+m}{m} \asymp T^m$ linear conditions in Siegel's lemma, while restricting to a complex line through $(\pi, \dots, \pi)$ on a polydisk of radius $R$ yields the exact same 1-dimensional Schwarz gain $T\log R = o(T\log T)$ against Cauchy's $T\log T$ factorial cost and doubly exponential growth $\exp((L+R)\pi e^R)$. Thus increasing $m$ multiplies the number of linear constraints from $T$ to $T^m$ for the exact same $o(T\log T)$ Schwarz gain.

---

#### Stop-List Item 9: Two-Variable Interpolation Determinants, $\bar\partial$ Estimates and Arakelov Slopes on Product Grids
- **Stop-List Statement:** Two-variable interpolation determinants, $\bar\partial$ estimates and Arakelov slopes on product grids: all fall short of the needed exponent.
- **Repository Report Paths and Sections:**
  - `pitower/curriculum_memory/MOONSHOT_ZERO_DEFECT_REPORT.md` Executive Summary item 4, §4 (`Part 4 — Complex-Analytic 2 x 2 Kronecker / Hörmander d-bar / Arakelov Slope Probe`)
  - `pitower/curriculum_memory/ROUND6_DISCOVERY_REPORT.md` §1 (`R6.M1a`, `R6.M1c`), §4.1 item 4 (`Lock 4A / 4B`)
  - `pitower/curriculum_memory/ROUND6_PARK_MEMO.md` §1 item 3
- **Companion Lean Modules and Theorems (`pitower/formal_lean/PiTower/Verified/`):**
  - `MoonshotZeroDefectAnalyticRigidity.lean`: `kronecker_gain_le`, `kronecker_stall`, `fourExp_no_derivative_stall`, `kronecker_escape_of_eight_le`, `balanceMargin_fourExp`, `balanceMargin_one_variable`, `lock4_kronecker_exponent_balance`
  - `MoonshotDerivativeObstructionAndKroneckerDrop.lean`: `kroneckerPolyMat4_det`, `kroneckerExpMat4_tendsto`, `oneVar_twoSqrt2_grid_det_eq_zero`, `twoSqrt2_grid_kronecker_det_ne_zero`, `vandermonde4_order_six`, `kronecker_order_drop_six_to_four_pi_grid`
  - `LaurentAnisotropicCeiling.lean`: `real2dVanishingOrder_lt_holomorphic1dOrder`, `real2dVanishingOrder_sq_le_eight_mul_monomialCount_cube`
- **Quantitative and Structural Kill Reason:**
  1. *Taylor vanishing-order drop ($L^2/2 \to \frac{2\sqrt{2}}{3}L^{3/2}$, $6 \to 4$ on $4 \times 4$):* In $\mathbb{C}^2$, the number of degree-$\le k$ monomials in two variables is $\binom{k+2}{2}$, so the dilated $L \times L$ 2-variable interpolation determinant vanishes at $s = 0$ only to order $\Theta_2(L) \sim \frac{2\sqrt{2}}{3} L^{3/2}$ instead of the 1-variable Vandermonde–Wronskian order $\Theta_1(L) = L(L-1)/2 \sim L^2/2$. On the $2 \times 2$ Kronecker grid $(1, \pi) \times (\log\pi, i)$ with basis $\{1, z_1, z_2, e^{z_1 z_2}\}$ ($L = 4$), the vanishing order drops from $L(L-1)/2 = 6$ to $4$ (`kronecker_order_drop_six_to_four_pi_grid`), and for multiplicity $T \le 7$ with $T S^2 \le L^2$, the Schwarz gain $\sqrt{T} S \log\rho$ cannot even beat the Cauchy radius expansion $L\rho$ because $\sqrt{7} < e$ (`kronecker_stall`).
  2. *Exact LP exponent shortfall across all product grids:* Solving the exact rational linear programs for 1-variable and 2-variable interpolation determinants and Bombieri–Hörmander $L^2$ $\bar\partial$ / Arakelov Bost–Charles slope inequalities (where a 2D product grid $\Gamma$ lies on degree-$S$ algebraic curves so $\omega_T(\Gamma) \lesssim T S^{\ell/2}$) gives:
     - On $(1, \pi) \times (\log\pi, i)$ (target $\operatorname{trdeg}$ threshold $> 4$, since $\operatorname{trdeg} \le 3$ under $\pi^\pi \in \mathbb{Q}$): 2-variable determinant reaches $\eta = 12/11$ (plain) and $15/13$ (with derivatives), and 2-variable Hörmander $\bar\partial$ auxiliary reaches $\eta = 2$ (Schneider) and $5/2$ (Gel'fond), leaving an exponent gap of $4 - 5/2 = 3/2 > 0$.
     - On $(1, \sqrt{2}) \times (\log 2, \sqrt{2}\log 2, 2^{\sqrt{2}}\log 2)$ (target threshold $> 3$ under $2^{2^{\sqrt{2}}} \in \mathbb{Q}$): 2-variable determinant reaches $\eta = 18/17$ (plain) and $8/7$ (with derivatives), and 2-variable Hörmander $\bar\partial$ reaches $\eta = 16/7$, leaving an exponent gap of $3 - 16/7 = 5/7 > 0$.
     - Across all ranks, the 2-variable determinant exponent supremum is $6/5$ (for $d_1 = 2$) and $9/8$ (for $d_1 = 1$), strictly below the threshold needed to refute height-2 or height-4 integrality.

---

#### Stop-List Item 10: Laurent Interpolation Determinants on Coupled Tower Lattices
- **Stop-List Statement:** Laurent interpolation determinants on coupled tower lattices: growth exponent below 2 for every rank.
- **Repository Report Paths and Sections:**
  - `pitower/curriculum_memory/DOUBLE_LOCK_LAURENT_TRANSCENDENCE.md` §0 (Claims C1–C10, N1–N7), §1 (Lemma 1.1), §2 (Proposition 2.1), §3 (Theorem 3.1, Corollaries 3.2–3.3), §4 (Table of published theorems, Proposition 4.1), §5 (Propositions 5.1, 5.3, Corollaries 5.2, 5.5, Remark 5.4), §6 (Lemma 6.1, Propositions 6.2–6.3), §7 (Proposition 7.1), §8 (Certified numbers)
  - `pitower/curriculum_memory/ROUND5_DISCOVERY_REPORT.md` §1 (`R5.1b`, `R5.7b / R5.15d`), §4.1 item 2
  - `pitower/curriculum_memory/ROUND6_DISCOVERY_REPORT.md` §1 (`R6.M2e`: `anisotropic_one_point_jet_violates_laurent_rank`)
- **Companion Lean Modules and Theorems (`pitower/formal_lean/PiTower/Verified/`):**
  - `LaurentAnisotropicCeiling.lean`: `anisotropicMixedOrder_lt_holomorphic1dOrder`, `anisotropicPhilipponExponent_lt_one`, `schneiderTowerExponent_lt_two`, `laurent_single_det_universal_ceiling`, `laurent_single_det_exponent_no_deriv_le`, `laurent_single_det_exponent_with_deriv_le`, `free_tower_height_matrix_det_ne_zero`, `no_2x2_product_grid_in_free_tower_height`, `no_AxK_product_grid_in_free_tower_height`, `product_grid_AxK_in_coupled_pi_tower_height_implies_algDep`, `product_grid_AxK_in_coupled_pi_tower_height_implies_trdeg_le`
  - `CoupledComplexTowerRank4.lean`: `coupled_pi_tower_logs_finrank_ge_four`
  - `MoonshotTrillionDenomAndSuperExpRationals.lean`: `anisotropic_one_point_jet_violates_laurent_rank`
- **Quantitative and Structural Kill Reason:**
  1. *Absence of any $2 \times 2$ product grid in the mixed tower lattice:* The coupled tower lattice $\Sigma = \mathbb{Z}(i\pi) + \mathbb{Z}\log\pi + \mathbb{Z}(\pi\log\pi) + \mathbb{Z}(\pi^\pi\log\pi) + \mathbb{Z}({}^3\pi\log\pi)$ has $\mathbb{Q}$-rank $r \ge 4$ (`coupled_pi_tower_logs_finrank_ge_four`), but in the free tower ring $\mathbb{Q}(i)[\pi, \log\pi, \pi^\pi, {}^3\pi]$ every $2 \times 2$ matrix with entries in $\Sigma_{\mathbb{Q}}$ and $\mathbb{Q}$-linearly independent rows and columns has non-zero determinant (Theorem 3.1 of `DOUBLE_LOCK_LAURENT_TRANSCENDENCE.md`, kernel-checked for all heights and $(A, K) \ge (2, 2)$ in `no_2x2_product_grid_in_free_tower_height` and `no_AxK_product_grid_in_free_tower_height`). Consequently, $\Sigma_{\mathbb{Q}}$ contains only $1 \times r$ or $m \times 1$ collinear grids ($r, m \le 5$).
  2. *Growth exponent strictly below 2 for every rank $r$:* On a $1 \times r$ configuration $(d_0, d_1, \ell) = (1, 1, r)$ (or its transpose $(1, m, 1)$), the Philippon–Waldschmidt auxiliary-function exponent with $k \to \infty$ redundant variables is
     $$x_S = \frac{2r}{r+1} < 2 \quad (\text{Schneider; } \tfrac{5}{3} \text{ at } r = 5), \qquad x_G = \frac{2r+1}{r+1} < 2 \quad (\text{Gel'fond; } \tfrac{11}{6} \text{ at } r = 5)$$
     (`schneiderTowerExponent_lt_two`), and for an anisotropic $(A, K)$ Laurent grid the growth-to-rank ratio is bounded by $\kappa_{\max}(r) = \frac{r}{r-1} < 2$ for all $r \ge 2$. For a single Laurent interpolation determinant $\Delta = \det(z_\mu^a e^{k z_\mu})$, the Philippon exponent $a = 2/\nu$ is at most $\frac{4r}{3r+1} < \frac{4}{3}$ without derivatives and $\frac{4r+2}{3r+2} < \frac{4}{3}$ with derivatives (`laurent_single_det_universal_ceiling`, `laurent_single_det_exponent_with_deriv_le`). Since Philippon's criterion yields $\operatorname{trdeg} > x - 1$ (so $\operatorname{trdeg} \ge \lfloor x \rfloor = 1$, or $a > t + 1$ requiring $a > 5$ to contradict $t \le 4$), a single Laurent determinant ($a < 4/3$) only refutes $t = 0$ (already excluded by Lindemann's theorem) and never reaches $t \ge 2$, let alone the $t \ge 5$ required to refute ${}^4\pi = N$.

---

#### Stop-List Item 11: Point Counting on Definable Curves (Pila–Wilkie)
- **Stop-List Statement:** Point counting on definable curves (Pila–Wilkie): one hypothetical point cannot be excluded, and there is no Galois orbit to multiply it.
- **Repository Report Paths and Sections:**
  - `pitower/curriculum_memory/DOUBLE_LOCK_COUPLING_FRONTIER.md` §1, §2.1 (Explicit Order-6 Triangular Pfaffian Chain on $[2, 4]$), §2.2 (The Single-Point Pila–Wilkie Non-Effectiveness Obstruction), §4 (Redteam 23-decoy falsification ledger)
  - `pitower/curriculum_memory/TOWER_DIOPHANTINE_FRONTIER_FABLE.md` §7 Remark 7.2 (p. 11, line 439)
- **Quantitative and Structural Kill Reason:** On $I = [2, 4]$, the system $(f_1, \dots, f_6) = (\tan(x/4), 1/x, \ln x, {}^2 x, {}^3 x, {}^4 x)$ is an order-6, degree-6 triangular Pfaffian chain in the o-minimal structure $\mathbb{R}_{\text{an},\exp}$, and the curve $\mathcal{Z}_2 = \{(u, y) \in [1/2, 1] \times \mathbb{R} : y = {}^4(2\arcsin u)\}$ is a 1-dimensional definable transcendental curve ($\mathcal{Z}_2^{\text{alg}} = \emptyset$) passing through $(1, {}^4\pi)$. While Pila–Wilkie (2006) and Binyamini–Novikov–Zack Pfaffian counting bound the number of rational points of height at most $H$ on $\mathcal{Z}_2$ by $N(\mathcal{Z}_2, H) \le C(\varepsilon) H^\varepsilon$ (or $O((\log H)^\kappa)$), this bound cannot exclude the single hypothetical integer point $(1, N) \in \mathcal{Z}_2(\mathbb{Q})$ for two reasons:
  1. *Bombieri–Pila interpolation floor ($C(\varepsilon) H^\varepsilon \ge 1$):* A degree-$D$ bivariate auxiliary polynomial has $\binom{D+2}{2} \ge 3$ coefficients, so the Bombieri–Pila interpolation determinant on a single real-analytic chart vanishes only when at least $\binom{D+2}{2} \ge 3$ points lie in the chart; 1 point can always be interpolated by a degree-1 line, so the upper bound is never below $1$.
  2. *Trivial Galois orbit ($[\mathbb{Q}(1, N) : \mathbb{Q}] = 1$):* In André–Oort or Masser–Zannier applications of Pila–Wilkie, a single hypothetical special point $P$ of height $H$ is excluded because its Galois conjugates generate an orbit of size $[\mathbb{Q}(P) : \mathbb{Q}] \ge c_1 H^\delta$ all lying on the definable set, contradicting $c_1 H^\delta \le C(\varepsilon) H^\varepsilon$. Here the hypothetical point $(1, N) \in \mathbb{Z}^2$ has rational coordinates and is fixed by $\operatorname{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$, so its Galois orbit has size $1 \le C(\varepsilon) N^\varepsilon$.

---

#### Stop-List Item 12: Padé, Hypergeometric and Matrix-Field Constructions for $\pi$-Related Constants
- **Stop-List Statement:** Padé, hypergeometric and matrix-field constructions for $\pi$-related constants: they do not reach towers.
- **Repository Report Paths and Sections:**
  - `pitower/curriculum_memory/ROUND3_DISCOVERY_REPORT.md` §1 (`T3_1`, `T3_2a`, `T3_2b`, `T3_3`), §2 Track III, §5.1 item 2
  - `pitower/curriculum_memory/ROUND4_DISCOVERY_REPORT.md` §1 (`R4.2a / R4.2b`, `R4.3a`, `R4.3b`), §2.2
  - `pitower/curriculum_memory/CMF_EXPLORATION_CLAUDE.md` §0 (Summary of 9,758 CMF trajectories across 1,370 fields), §1–2 (Stop-list additions 1–5)
  - `pitower/curriculum_memory/WZ_CMF_FRONTIER_FABLE.md` §1–2, §5–10 (Scale obstruction on $G$ and $L(2, \chi_{-3})$), §12
  - `pitower/curriculum_memory/WAVE3_HANKEL_AND_ITERATED_EXP_AUDIT.md` §2 (Rank-2 Koebe Hankel route for $\pi$), §4.7 ("Padé approximation at a rational point followed by evaluation at $\pi$ ... fails earlier, because $\pi$ is not algebraic")
  - `pitower/curriculum_memory/ROUND5_DISCOVERY_REPORT.md` §1 (`R5.5b`, `R5.12c / R5.15c / R5.17b`, `R5.13a / R5.15a`, `R5.16d / R5.18a`)
  - `pitower/curriculum_memory/ROUND5_PARK_MEMO.md` §1 item 3 and item 4
- **Quantitative and Structural Kill Reason:**
  1. *Target mismatch and algebraic decoupling from ${}^4\pi = \exp({}^3\pi \log\pi)$:* Hypergeometric box integrals (Beukers, Rhin–Viola, Salikhov–Zeilberger–Zudilin–Bai `ZZ(2,2,3)`), Wilf–Zeilberger cocycles, Conservative Matrix Fields (CMF, `9,758` trajectories + `676` WZ rays audited), Calegari–Dimitrov–Tang arithmetic holonomy pullbacks (such as the rank-2 Koebe pullback at $w = 1 - i$ yielding $\log(1-w) = i\pi/2$), and Nesterenko's Ramanujan $(P, Q, R)$ Eisenstein series at $q = e^{-2\pi}$ produce linear forms or algebraic independence measures for periods ($\pi, \log 2, \zeta(2), \zeta(3), G, L(2, \chi_{-3})$) and modular values ($\pi, e^\pi, \Gamma(1/4)$). None of these rings contains $\log\pi$ or the iterated exponential rungs $\pi^\pi, {}^3\pi, {}^4\pi$ (`MODULAR_DECOUPLING` in `obstruction_log.jsonl` entry 14; `ROUND5_PARK_MEMO.md` §1 item 4).
  2. *Failure of Padé / G-function / D-finite holonomy on the tower functions themselves:* Constructing Padé approximants to $z^z, {}^3z, {}^4z$ at an arithmetic point (such as $z = 1$, $u = \log z = 0$) and evaluating at $z = \pi$ ($u = \log\pi$) fails for two reasons: (a) the evaluation point $z = \pi$ (or $u = \log\pi$) is transcendental rather than algebraic, so G-function / Siegel–Shidlovskii / Borel–Dwork linear-form denominator clearing at $z = \pi$ introduces powers of $\pi$ or $\log\pi$ rather than rational integers (`WAVE3_HANKEL_AND_ITERATED_EXP_AUDIT.md` §4.7); and (b) the tower functions have infinite order $\log\log M(R) \asymp R$ (`IteratedExpGrowthWallClosure.lean`) and are not D-finite, so they admit no finite-rank Conservative Matrix Field or linear differential operator.

---

#### Stop-List Item 13: Linear Forms in Logarithms, $abc$ and $p$-adic Logarithms
- **Stop-List Statement:** Linear forms in logarithms, $abc$ and $p$-adic logarithms: the coefficient that appears is transcendental.
- **Repository Report Paths and Sections:**
  - `pitower/curriculum_memory/TOWER_DIOPHANTINE_FRONTIER_FABLE.md` §0 (Claims C1–C9, N1–N5), §1 (Lemma 1.1), §2 (Lemmas 2.1–2.2, Corollary 2.3), §3.1 (`abc` cap, Proposition 3.1, Remark 3.2), §3.2 (LMN and Matveev two-logarithm caps, Proposition 3.3), §3.3 ($p$-adic bounds of Yu and Bugeaud–Laurent), §4 (Proposition 4.1, Theorem 4.2, Corollary 4.3), §5 (Decoy theorem: Lemmas 5.1–5.2, Theorem 5.3, Corollary 5.4), §6–8
  - `pitower/curriculum_memory/MAHLER_HOLONOMY_TOWER_STUDY.md` §1 Core Finding 2, §2.1–2.2 (Archimedean–$p$-adic branch disconnection for $r = 22/7$)
  - `pitower/curriculum_memory/ROUND4_DISCOVERY_REPORT.md` §1 (`RationalTowerDiophantineGap.lean`), §2.2
- **Companion Lean Modules and Theorems (`pitower/formal_lean/PiTower/Verified/`):**
  - `RationalTowerDiophantineGap.lean`: `pow_ne_pow_mul_pow`, `rational_pow_int_linear_form_gap`, `rational_pow_irrational_of_int`, `tet4_rational_not_int_of_superexp_approx`, `tet4_22_div_7_not_int_of_superexp_approx`
- **Quantitative and Structural Kill Reason:**
  1. *Transcendental coefficient forces rational-convergent approximation:* In the hypothetical relation ${}^3 x \cdot \log x = \log N$ (for $x = \pi$, or even for a rational base $x = r = p/q > 1$ such as $22/7$ where $\log r$ and $\log N$ are logarithms of rational integers), the coefficient $u = {}^3 x$ is transcendental (for $r = p/q$, ${}^2 r = r^r$ is algebraic irrational of degree $q$, so $u = r^{r^r}$ is transcendental by Gelfond–Schneider). Because linear forms in logarithms (Baker, Laurent–Mignotte–Nesterenko, Matveev), $p$-adic logarithm bounds (Yu, Bugeaud–Laurent), and the $abc$ conjecture apply only to integer linear combinations $\Lambda(a, b) = b\log N - a\log r = (bu - a)\log r$ ($a, b \in \mathbb{Z}$), one must replace the transcendental coefficient $u$ by its continued-fraction convergents $a_k / b_k$.
  2. *Wrong direction of bounds and unknown $\operatorname{rad}(N)$ in $abc$:* At a convergent $a_k / b_k$ of $u$, every lower bound on $|\Lambda(a_k, b_k)|$ translates into an *upper* bound $\ln b_{k+1} < \mathcal{C}_k + \ln\ln r$ on the next partial quotient (Proposition 4.1 of `TOWER_DIOPHANTINE_FRONTIER_FABLE.md`). For $abc$ applied to $p^{a_k} - q^{a_k} N^{b_k}$, the radical is $\operatorname{rad}(pqN)$, which depends on the unknown integer $N$ and can only be bounded unconditionally by $\ln\operatorname{rad}(N) \le \ln N = u\ln r \approx 1.744 \times 10^{18}$ (`TOWER_DIOPHANTINE_FRONTIER_FABLE.md` Remark 3.2); in fact, the unconditional two-logarithm LMN bound is strictly smaller than the $abc$ cap from $k = 9$ onward.
  3. *Decoy coincidence theorem up to brute-force precision:* By Lemma 5.1 (`rational_pow_int_linear_form_gap`) and Theorem 5.3 of `TOWER_DIOPHANTINE_FRONTIER_FABLE.md`, if $N_0$ is the integer nearest to ${}^4 r$, the true-negative exponent $\theta_0 = \ln N_0 / \ln r$ satisfies $r^{\theta_0} = N_0 \in \mathbb{Z}$ and $|u - \theta_0| \le \frac{1}{(2N_0 - 1)\ln r}$, so $\theta_0$ shares every partial quotient $c_0, \dots, c_k$ and convergent $a_k / b_k$ with $u = {}^3 r$ whenever $4 b_{k+1} b_{k+2} \le (2N_0 - 1)\ln r$ (about $7.35 \times 10^{17}$ partial quotients for $r = 22/7$). Because $r^{\theta_0} = N_0$ is an actual integer, every true universal inequality about integers (elementary integer gap, LMN, Matveev, $abc$ in any form, and $p$-adic valuation caps) holds at every convergent in that range; separating $u$ from $\theta_0$ requires $> \log_2(2N_0 - 1) + \log_2\ln r \approx 2.52 \times 10^{18}$ bits (Corollary 5.4). Furthermore, direct $p$-adic tower iteration $u_{h+1}^{(p)} = \exp_p(u_h^{(p)} \ln_p(22/7))$ at $p \in \{3, 5\}$ converges to a $p$-adic limit in $\mathbb{Z}_p$ along a branch disconnected from the archimedean transcendental value ${}^3_{\mathbb{R}}(22/7)$ (`MAHLER_HOLONOMY_TOWER_STUDY.md` §2).

---

#### Stop-List Item 14: Direct Computation with Fewer Than About $2.2 \times 10^{18}$ Bits
- **Stop-List Statement:** Direct computation with fewer than about $2.2 \times 10^{18}$ bits.
- **Repository Report Paths and Sections:**
  - `pitower/compute_frontier/BRUTE_FORCE_COST_MODEL.md` §1 (Executive Summary table), §2.1–2.2 (Integer bit budget $p^*$ and the $67.08$-bit Jacobian sensitivity & 64-bit FFT/NTT gap), §3.1–3.2 (Memory footprint $276.66\text{ PB}$/operand, $2.2\text{--}3.3\text{ EB}$ working RAM, $2{,}122\times$ scale vs. $3.14 \times 10^{14}$-digit $\pi$ record), §4.1–4.2 (Failure of modular arithmetic and Table-Maker's Dilemma / fourth super-root spacing), §5 (Four-rung calibration ladder)
  - `pitower/curriculum_memory/ROUND3_DISCOVERY_REPORT.md` §1 (`T5_1`), §2 Track V, §5.1 item 3
  - `pitower/curriculum_memory/ORDERED_EXP_BARRIER_STUDY.md` §1 Theorem 1.3
- **Companion Lean Modules and Theorems (`pitower/formal_lean/PiTower/Verified/`):**
  - `RealSuperRootBarrier.lean`: `existsUnique_superroot_in_three_four`
  - `MoonshotFiveHalvesTowerNonIntegrality.lean`: `tetration_five_div_two_four_not_int`, `frozen_tetration_five_div_two_four_not_int`
- **Quantitative and Structural Kill Reason:**
  1. *Exact bit budget and fourth super-root spacing:* The binary logarithm of ${}^4\pi$ is $\log_2({}^4\pi) = {}^3\pi \log_2\pi \approx 2.21327596109243162288 \times 10^{18}$, requiring a minimum integer bit budget of
     $$p^* = \lceil {}^3\pi \log_2\pi \rceil = 2{,}213{,}275{,}961{,}092{,}431{,}623\text{ bits}$$
     ($666{,}262{,}452{,}970{,}848{,}504$ decimal digits before the point) plus $\Delta p = \log_2\left|\frac{d({}^4 x)}{dx}\right|_{x=\pi} - \log_2({}^4\pi) \approx 67.076092$ bits of Jacobian condition-number headroom. By the Intermediate Value Theorem and Mean Value Theorem, consecutive real fourth super-roots $t_N \in (3, 4)$ (${}^4 t_N = N \in \mathbb{Z}$) near $\pi$ are spaced by $\Delta t_N = t_{N+1} - t_N \approx 2^{-(p^* + 67.08)} \approx 10^{-6.6626 \times 10^{17}}$. Any interval enclosure $[\pi - \delta, \pi + \delta]$ computed with fewer than $p^* + 67.08$ bits of precision has width $2\delta > \Delta t_N$, so it contains at least one real super-root $t_N$ with ${}^4 t_N = N \in \mathbb{Z}$ and its image under $x \mapsto {}^4 x$ has width $> 1$, straddling an integer (`ORDERED_EXP_BARRIER_STUDY.md` Theorem 1.3; `BRUTE_FORCE_COST_MODEL.md` §4.2).
  2. *Failure of modular reduction and exascale storage barrier:* Because $\pi$ is transcendental, $\mathbb{Z}[\pi] \cong \mathbb{Z}[X]$ admits no archimedean-compatible ring homomorphism to $\mathbb{Z}/m\mathbb{Z}$, and $\exp(y)$ has no real period, so ${}^4\pi = 2^K e^u$ cannot be reduced modulo 1 without computing $u = ({}^3\pi \log_2\pi - K)\ln 2$ to $p^*$ bits (`BRUTE_FORCE_COST_MODEL.md` §4.1). Holding a single $p^*$-bit dense operand requires $\lceil p^*/8 \rceil \approx 276.66\text{ PB}$ ($245.72\text{ PiB}$), and Newton/AGM evaluation requires $2.21\text{--}3.32\text{ EB}$ of active working memory, which is $2{,}122\times$ the precision scale of the $3.14 \times 10^{14}$-digit $\pi$ computation record.
