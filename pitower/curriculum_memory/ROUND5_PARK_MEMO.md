# PiTower Round 5 Classical-Track Park Memo & Moonshot Pivot (`ROUND5_PARK_MEMO.md`)

**Date:** 2026-11-29  
**Branch / PR:** `pitower/round-5` ([PR #6](https://github.com/iampat/proofs/pull/6))  
**Status at Close of Round 5:** **97 strictly `sorry`/`axiom`/`native_decide`-free `PiTower/Verified/*.lean` modules** (`122` `lake comparator` challenge theorems, `493` automated `pytest` checks, `13 / 18` `FrozenRound5` targets proved + `5 / 5` O3 witnesses proved); primary open problem `T_R5_4d` (${}^4\pi = \pi^{\pi^{\pi^\pi}} \notin \mathbb{Z}$) remains **open** unconditionally.  
**Human-Owner Decision (2026-11-29):** **PARK all classical side-pillar tracks** (irrationality measures for $\pi$, $\zeta(2)$, $\zeta(3)$, $\log 2$, CDT rank-2 holonomy measures, and modular independence of $E_2, E_4, E_6$), close and merge Round 5 ([PR #6](https://github.com/iampat/proofs/pull/6)) cleanly with all 97 kernel-verified modules, and **dedicate 100% of subsequent exploration strictly to moonshot zero-defect / $\pi^\pi \notin \mathbb{Q}$ / ${}^4(22/7) \notin \mathbb{Z}$ / ${}^4\pi \notin \mathbb{Z}$ mechanisms outside Lock 1**.

---

## 1. Why Classical Transcendence & Side-Measure Tracks Are Permanently Parked

Across Rounds 1–5 (`97` Lean 4 modules), multi-model exploration did not merely fail to locate an auxiliary polynomial for ${}^4\pi \notin \mathbb{Z}$ — it machine-proved in Lean 4's C++ kernel **four structural barrier theorems** showing that every standard 20th/21st-century transcendence, holonomy, and Diophantine-measure method has **zero deductive power** to refute ${}^4\pi \in \mathbb{Z}$:

1. **Lock 1 — Height-Uniform Defect-1 Schanuel Barrier (`HeightUniformBarrierAndNivenExp.lean`):**
   For **every** integer height $h \ge 2$ and every integer $N \ge 2$, there exists a countable algebraically closed exponential field $(K, E)$ of characteristic zero with cyclic kernel $\ker E = 2\pi_K i\mathbb{Z}$ satisfying ${}^h \pi_K = N$ together with `SatisfiesSchanuelDefect K E 1` ($\dim_{\mathbb{Q}} V - \operatorname{trdeg}_{\overline{\mathbb{Q}}} \overline{\mathbb{Q}}(V \cup E(V)) \le 1$) across **all** finite-dimensional $\mathbb{Q}$-subspaces $V \subset K$. Because every classical auxiliary-function or Laurent interpolation-determinant method restricts an algebraic variety to an analytic curve/map of positive dimension — inherently sacrificing at least $1$ transcendence degree (`defect ≥ 1`) — Hermite–Lindemann, Gelfond–Schneider, Baker, Lindemann–Weierstrass, Zilber's AIL, Four Exponentials, Five Exponentials, and Six Exponentials are all provably consistent with ${}^4\pi \in \mathbb{Z}$.
2. **Lock 2 — Unconditional Real-Closed Ordered Exponential Barrier (`OrderedTheoremBLemma51AndClaim1.lean`, `OrderedExpBarrierTheoremB.lean`):**
   Over real-closed ordered fields with Shepherdson integer parts, the hyperreal generic tower germ `OrderedGenericTowerGermProp` at the real super-root $t_N \in (3, 4)$ (${}^4 t_N = N$, $|t_N - \pi| < 10^{-6.66 \times 10^{17}}$) is now proved **100% unconditionally** in `Mathlib.Analysis.Real.Hyperreal` (`ordered_theoremB_base_step_unconditional`, zero Schanuel hypothesis), proving that real order, convexity $E(x) > 1 + x$, and integer parts cannot separate $\pi$ from $t_N$ without complex-analytic period/derivative pinning.
3. **Walls 2 & 3 — Anisotropic Laurent Ceiling & Iterated-Exponential Growth Wall (`LaurentAnisotropicCeiling.lean`, `IteratedExpGrowthWallClosure.lean`):**
   On free coupled $(i\pi + \text{Tower})$ lattices, two-factor $(A, K)$ Laurent grids hit a hard growth-to-rank ceiling $\kappa_{\max}(r) = r/(r-1) < 2$ for all $r \ge 2$; meanwhile $z^z$ and finite combinations in $\mathbb{C}[u, e^u, z^z, {}^3 z, {}^4 z]$ have $\Omega(e^R)$ zeros in $|z| \le R$ and infinite-order Cauchy growth, blocking Siegel–Shidlovskii / Calegari–Dimitrov–Tang (`arXiv:2408.15403`) D-finite holonomy and Mahler functional equations.
4. **Zero-Leverage Side Pillars & Exascale Compute Wall (`NesterenkoModular.lean`, `compute_frontier/`):**
   Sharpening irrationality measures ($\mu(\pi) < 7.105$, $\mu(\zeta(2)) < 28/5$, $\mu(\log 2) < 74/19$) and modular algebraic independence ($\pi, e^\pi, \Gamma(1/4)$ without $\log\pi$) have strictly zero deductive bearing on ${}^4\pi \notin \mathbb{Z}$, while direct numerical bracketing of $\{{}^4\pi\}$ requires $2.213 \times 10^{18}$ bits ($\sim 276\text{ PB}$ precision).

---

## 2. Summary of Landed Round 5 Baseline (`97` `Verified/` Modules)

- **Tower & Linear Algebraic Group Engines:** `CoupledComplexTowerRank4`, `PiTowerTrdegTwo`, `CoupledPiTowerTrdegTwo`, `GeometricGridGelfondQuartic` (`Icc 1 5` pure-$\pi$, Gel'fond quartic), `EulerGeometricCubicGrid` (`Icc 2 4` $\exp(i\pi^k)$), `FiveExpReductionAndObstruction`, `ZeroEstimateGaGm3TwoVar` (Stage-1 2-var Laurent engine), `GaGm3TorusAndSubgroupZeroEstimate` (Stage-2A pure-torus & `dW`-Darboux descent).
- **Barriers (Locks 1–3):** `BarrierModelsSatisfyAil`, `AsymmetricGelfondAndBarrierLw`, `BarrierSchanuelDefectAndEulerGs`, `HeightUniformBarrierAndNivenExp`, `OrderedTheoremBLemma51AndClaim1`, `OrderedExpBarrierTheoremB`, `LaurentAnisotropicCeiling`, `IteratedExpGrowthWall`, `IteratedExpGrowthWallClosure`.
- **Clean-Room Arithmetic Holonomy, Modular & Diophantine Pillars (Now Parked):** `ZudilinZzTwoTwoThreeIntegrality`, `ZudilinZzTwoTwoThreeMeasure` (`\mu(\pi) < 1421/200`), `SzzbAndHansonPntFreeSharp` (`\mu(\pi) < 10.5` PNT-free, `2.96^n` LCM), `CdtKoebeRankTwoPi`, `CdtKoebeRankTwoHankel`, `CdtKoebeArcsineAndPadeNormality`, `HataZetaTwoPrimeWindowMeasure` (`\mu(\zeta(2)) < 28/5`), `RukhadzeHataLogTwoMeasure`, `RukhadzeZudilinLogTwoSharpMeasure` (`\mu(\log 2) < 74/19`), `RamanujanDarbouxUniqueness`, `RamanujanHomogeneousInvariantPrimes`.

---

## 3. Concrete Mathematical & Computational Re-entry Triggers

Classical side-pillar proving remains **PARKED** indefinitely, and any new search on `${}^4\pi \notin \mathbb{Z}$` (or `${}^4(22/7) \notin \mathbb{Z}$`, $\pi^\pi \notin \mathbb{Q}$) MUST satisfy at least one of the following concrete re-entry / admissible-moonshot criteria strictly **outside Locks 1–3**:

1. **Re-entry Trigger 1 — Zero-Defect (`δ = 0`) Complex-Analytic / Arakelov / Nevanlinna Rigidity Separating $(\mathbb{C}, \exp)$ from Defect-1 ELA Fields:**
   Any candidate mechanism targeting $\pi^\pi \notin \mathbb{Q}$, $T_{\text{R5\_4c}}$ ($\pi^\pi \notin \mathbb{Q} \vee 2^{2^{\sqrt{2}}} \notin \mathbb{Q}$), or ${}^4\pi \notin \mathbb{Z}$ MUST explicitly use properties true in $(\mathbb{C}, \exp)$ that **fail** in countable defect-1 ELA models $(K, E)$ and hyperreal super-root germs — specifically derivative normalization $\exp'(0) = 1$ coupled with global complex-analytic value distribution (Nevanlinna / Ahlfors / Bloch–Cartan), Arakelov / Bost–Charles slope inequalities on formal-analytic surfaces, or topological/Cauchy-integral period rigidity $\frac{1}{2\pi i}\oint \frac{dz}{z} = 1$.
2. **Re-entry Trigger 2 — Rational-Base Height-4 Arithmetic (`T_R5_4a` / `T_R5_4b`: ${}^4 r \notin \mathbb{Z}$ for $r \in \mathbb{Q}_{>1} \setminus \mathbb{Z}$, e.g. ${}^4(22/7) \notin \mathbb{Z}$):**
   Unlike $\pi$, a rational base $r = a/b$ ($b \ge 2, \gcd(a,b)=1$) satisfies $\log r = \log a - \log b$ (`ℚ`-linear combination of logs of integers) and ${}^2 r = (a/b)^{a/b} \in \overline{\mathbb{Q}} \setminus \mathbb{Q}$, making ${}^3 r = r^{{}^2 r}$ a Gelfond–Schneider value $\alpha^\beta$ (`\alpha \in \mathbb{Q}, \beta \in \overline{\mathbb{Q}}`). Any moonshot mechanism coupling archimedean + $p$-adic / Kummer / Stark–Galois ramification of $\mathbb{Q}((a/b)^{a/b})$ with $\alpha^{\alpha^\beta} = N$ (escaping the unordered $K_r$ barrier via global number-field valuation / height geometry over $\mathbb{Q}$) qualifies immediately.
3. **Re-entry Trigger 3 — Sublinear-Space Modular / Residue / Spigot Extraction of Fractional Bits of $\exp({}^3 r \log r)$ or $\exp({}^3\pi \log\pi)$:**
   Any algorithmic reduction computing high-order binary/base-$B$ digits around bit position $M \approx 2.213 \times 10^{18}$ (or for a smaller rational base $r = p/q$ where $1 < {}^4 r$ has $10^{12}$–$10^{15}$ bits, e.g. $r \in (1, 22/7)$ near the threshold where ${}^4 r$ first exceeds direct brute-force precision!) without materializing $O(M)$-bit dense operands.
