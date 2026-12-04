# PiTower Round 8 Discovery Report

## Distance Before and After Round 8

- **Before Round 8.** The weakest named open statement with a kernel-checked implication to the target is the Round 2 reduction: Schanuel's conjecture at the single tuple $(i\pi, \log\pi, \pi\log\pi, \pi^\pi\log\pi, {}^3\pi\log\pi)$, together with the linear independence of $1, \pi, {}^2\pi, {}^3\pi$ over $\mathbb{Q}$, implies ${}^4\pi \notin \mathbb{Z}$ (`MinimalHypotheses.linIndep_tet3_and_step5_implies_not_int_tet4`).
- **After Round 8.** Unchanged. Round 8 proved, in the kernel, a lattice of conditional hypotheses below the Round 2 reduction, each still sufficient for the target, with a meet `H_min` (`Round8Tet4WeakeningChain`). By the owner's ruling of 2026-12-02T18:14Z ([`../ADMISSION.md`](../ADMISSION.md), item 5) this is no movement: `H_min` restates the crux, and the same module proves Lock 1 countermodels in which each of its two branches holds alone while ${}^4\pi_K \in \mathbb{Z}$.
- **Target.** ${}^4\pi = \pi^{\pi^{\pi^\pi}} \notin \mathbb{Z}$, open.
- **Recommended outcome.** `PARK`, pending the owner's confirmation (`CLAUDE.md` §4.1 item 3, §4.2 item 5 and §6.6). Re-entry triggers are in [`ROUND8_PARK_MEMO.md`](ROUND8_PARK_MEMO.md).
- **Owner decision (2026-12-04).** `PARK` declined; work on the same target continues in Round 9 ([`../purposes_round9.md`](../purposes_round9.md)).

## Round Record

- **Round and mode.** Round 8, `Discovery` + `Library` hybrid, under the owner's written extension ([`../ADMISSION.md`](../ADMISSION.md)). The target fails admission questions 1, 2 and 5; the extension is the owner's override. The cap was extended in writing from 12 hours to 24 hours and then to 2026-12-08T04:33:50Z.
- **Dates (UTC).** Start 2026-11-30T14:53:53Z ([`round8_swarm/INDEX.md`](round8_swarm/INDEX.md)). Owner reset of governance 2026-12-02T18:14Z. Closed by owner decision on 2026-12-04 (UTC), after Strike 8 and four days before the cap; this report is dated 2026-12-04.
- **Branches and PRs.** `pitower/round-8`, checkpoint-merged in [PR #10](https://github.com/iampat/proofs/pull/10) on 2026-12-01; `pitower/round-8-part2`, [PR #11](https://github.com/iampat/proofs/pull/11). Part I of [`../purposes_round8.md`](../purposes_round8.md) is pinned by its SHA-256 in `ADMISSION.md`; this report does not touch it.
- **Phases.**
  - Waves 1 to 12 (2026-11-30 to 2026-12-01): horizontal waves of up to twelve Gemini 4 workers, half on the target (Track A) and half on the three size-free cousins $t_2$, $\pi^\pi$, $2^{2^{\sqrt2}}$ (Track B). Promos 1 to 4.
  - Waves 13 to 23 (2026-12-01 to 2026-12-02): after each wave a two-round Strategy Council of Claude Fable 5.2 and Gemini 4 Carbon steered the next one, mixing direct attacks with classical library pillars. Promos 5 to 15.
  - Strikes 1 to 8 (2026-12-02 to 2026-12-03), under the owner's governance reset: `Library` mode, `bearing: none`, a stateful Fable seat on each strike's mathematical crux, leaves proved by other seats, an automated `scripts/promo_audit.py` and a statement-only audit before promotion. Promos 16 to 36.
- **People and models.** Coordinator: Gemini 4 Neon until Strike Wave 37; Claude Opus 5.5 from Strike Wave 38 (2026-12-03), after Neon returned capacity errors. Claude Fable 5.2 owned the strike cruxes. Statement audits: Claude Opus 5.5 (Promos 16 to 31), Gemini 4 Carbon (Promos 32 to 36). Report assembled by Claude Opus 5.5.
- **Sources of every statement below.** `round8_swarm/INDEX.md`; `round8_swarm/archive.jsonl` and `eval_log.jsonl`; the council memos in `round8_swarm/councils/`; `round8_swarm/track1c_2a_prior_art_report_2026-12-02.md`; the module headers in `formal_lean/PiTower/Verified/Round8*.lean`; the two cases for stopping in `round8_swarm/stopping/`; [`ROUND7_PARK_MEMO.md`](ROUND7_PARK_MEMO.md).

## O5 Claims Ledger

The same ledger heads [`../README.md`](../README.md). Module names omit the `Round8` prefix; each `Round8*` module in `PiTower/Verified/` appears in exactly one row. Rows R8.5, R8.6 and R8.10 were split into `a` and `b` after the two cases for stopping were written, so that each row carries one novelty tag; the other IDs are those the cases cite.

| ID | Deliverable | Modules (`Round8` prefix omitted) | Novelty | Evidence | External / human gate | Literature check | Bearing |
|---|---|---|---|---|---|---|---|
| R8.0 | Round tooling: Lake artifact cache, `scripts/fast_staging_check.py`, `prm_search/round8_archive.py`, `scripts/promo_audit.py`; unit tests in Gate 1 | — | `routine` | `LLM-audited (unrefereed)` | no | 2026-11-30 | `tool` (consumer: R8.1) |
| R8.1 | Weakening chain below the Round 2 reduction: `PiTowerSubspaceSchanuel4`, the weakening diamond and its meet `H_min` (`weakening_diamond_tet4_pi`, `subspace_schanuel4_implies_both_branches`, `round2_hypotheses_imply_subspace_schanuel4`) | `Tet4WeakeningChain` | `restatement (conditional)` | `Lean kernel` | no | 2026-12-01 | `reduction`, zero distance movement (owner ruling 2026-12-02T18:14Z) |
| R8.2 | Lock 1 countermodels in which each branch of `H_min` holds alone and ${}^4\pi_K \in \mathbb{Z}$ (`lock1_t42_kills_lattice_without_pureRelativeStep`, `lock1_degenerate_kills_pureRelativeStep_alone`; theorems of the R8.1 module) | — | `routine` | `Lean kernel` | no | 2026-12-01 | `barrier` |
| R8.3 | Tower structure and engines, Waves 1 to 12: non-holonomic towers, minimal algebraic ODE order, super-roots, transcendence degree at least 3 for ten exponential families, isolation, missing-generator and alternating-Liouville obstructions | `TowerNonHolonomic`, `MinimalAlgOdeOrder`, `AllHeightMinimalAlgOde`, `RealTetrationAlgOde`, `Height2SuperRootTranscendence`, `AllHeightSuperRootConvergence`, `UnconditionalTrdegThree`, `ScaleSteppingTrdegThree`, `PureGmTrdegTwo`, `GaGm2FiveTwo`, `GaGm4ThreeFourAndEuler`, `BivarSiegelGmGeneral`, `BivariateGelfondResultant`, `SharpDegree293B`, `QuintillionFareyAndDegree`, `DiazIsolationCeiling`, `RoyMissingGeneratorObstruction`, `AlternatingLiouvilleBarrier` | `routine` | `Lean kernel` | no | none run | `none` |
| R8.4 | Effective measures and irrationality exponents: $e$, $e^{a/b}$, $\pi$, $\log 2$, $2^{\sqrt2}$, two-logarithm bounds, Popken–Mahler, independence against Liouville and super-Liouville numbers | `ElementaryEMeasure`, `CijsouwSharpEMeasure`, `EffectivePiAndLogTwoMeasures`, `EffectiveTwoLogAndS2SuperLiouville`, `EffectiveTwoSqrt2MeasureAndTrdegThree`, `S2U2EffectiveBounds`, `ExpRatIrrationalityExponent`, `PopkenMahlerExpOne`, `SuperLiouvilleIndependence` | `routine` | `Lean kernel` | no | none run | `none` |
| R8.5a | Roth, Ridout and Thue–Mahler with their lemmas; sparse-series corollaries | `RothTheorem`, `RothIndexTheoremMVar`, `RothLemmaBivariate`, `RothLemmaMVar`, `RothSlabIndex`, `RothSlabIndexRootFree`, `RothWronskianStructure`, `RothThueAndPrimePowerNorm`, `GeneralizedWronskian`, `ThreeBaseRothShiftDivisibility`, `PadicRootCentreDivisibility`, `RidoutFiniteSet`, `RidoutPrimePower`, `RidoutThreeTermCore`, `RidoutTwoSidedCore`, `ThueMahlerCore`, `ThueMahlerEquation`, `HenselLocalisationAndPadicLiouville`, `SparsePrimeBaseSeries` | `re-formalization (prior: TauCeti Roth and Lacunary; claimed prior for Ridout and Thue–Mahler: rwst/Subspace-Theorems, unreplayed)` | `Lean kernel` | no | 2026-12-02 (section 2, Addendum 1) | `none` |
| R8.5b | Thue 1909, Thue equations, Dyson–Gel'fond approximation, $S$-units and Pillai | `ThueApproximation`, `ThueEquationFiniteness`, `DysonGelfondApproximation`, `SUnitPillaiAndGreatestPrimeFactor` | `routine` | `Lean kernel` | no | none run | `none` |
| R8.6a | Classical transcendence: qualitative Baker, Gel'fond 1949, Brownawell–Waldschmidt, Schneider's elliptic theorems, Schneider–Lang in one variable, with their analytic lemmas | `BakerGeneralN`, `BakerGeneralCorollaries`, `BakerCorollariesAndComplexSuite`, `GelfondCubicBoundary`, `BrownawellWaldschmidtExpExp`, `BrownawellWaldschmidtGeneralPair`, `SchneiderEllipticExponential`, `SchneiderEllipticFoundation`, `SchneiderJetArithmetic`, `SchneiderLangCardBound`, `SchneiderLangJetArithmetic`, `SchneiderLatticePeriods`, `SchneiderPeriodTheorem`, `SchneiderQuasiPeriodsAndZeta`, `SchneiderTauAndJInvariant`, `SchneiderTauExtrapolation`, `SchneiderTauJetArithmetic`, `EllipticMultiplicitySchwarz`, `EllipticValenceAndComplexMultiplication`, `MeromorphicExtrapolation`, `PolynomialVectorFieldJets` | `first formalization` | `Lean kernel`; novelty `LLM-audited (unrefereed)` | yes: outside reader for novelty | 2026-12-02 (section 2) | `none` |
| R8.6b | Lindemann–Weierstrass; Weierstrass $\wp$, $\zeta$, addition, Legendre's relation and the differential ring | `LindemannWeierstrass`, `WeierstrassZetaAndLegendre`, `WeierstrassAdditionAndDuplication`, `WeierstrassDifferentialRing` | `re-formalization (prior: Mathlib Lindemann; TauCeti and Isabelle AFP Elliptic_Functions)` | `Lean kernel` | no | 2026-12-02 (section 2) | `none` |
| R8.7 | Mahler's method and digit expansions: A/S/T/U classes, invariance, 1932 metric theorem, $\lVert (p/q)^n \rVert$, order-one Mahler series (Thue–Morse, paperfolding, Fermat), Champernowne, Sturmian and Fibonacci words | `MahlerClassification`, `MahlerInvarianceAndLeveque`, `MahlerMetricAlmostEveryS`, `MahlerCompositePowAndRidoutThue`, `ChampernowneTwoAndMahlerPow`, `ChampernowneTranscendence`, `SturmianWordTranscendence`, `StammeringAndFibonacciWord`, `ThueMorseMahler`, `MahlerOrderOneAndPaperfolding`, `MahlerPolyGrowthAndFermat` | `first formalization` | `Lean kernel`; novelty `LLM-audited (unrefereed)` | yes: outside reader for novelty | 2026-12-02 (section 2, Addendum 3) | `none` |
| R8.8 | Strike 2, Chudnovsky 1976: $\pi$ with $\Gamma(1/4)$, $\Gamma(1/3)$, $\Gamma(1/6)$; lemniscate period and beta integrals | `ChudnovskyPiGammaQuarter`, `ChudnovskyPiGammaThird`, `ChudnovskyRowExtrapolation`, `ChudnovskyRowJets`, `ChudnovskySiegelStep`, `ChudnovskySummedMultiplicity`, `CMQuasiPeriodsAndChudnovskyReduction`, `LemniscatePeriodIntegral`, `BetaIntegralsAndGammaQuarter` | `first formalization` | `Lean kernel`; novelty `LLM-audited (unrefereed)` | yes: outside reader for novelty | 2026-12-02 (Addendum 1) | `none` |
| R8.9 | Strikes 3 and 5, Siegel–Shidlovskii over $\mathbb{Q}$ and Siegel 1929: Bessel $J_0, J_1$ and their ratio, rational-parameter $K_\lambda$; $e^\alpha$ with Bessel, iterated $\mathrm{Ein}$, $\mathrm{Si}$, $\mathrm{Cin}$; the $E$-function engine | `SiegelShidlovskiiAndBessel`, `SiegelBesselKernelAndOrder`, `SiegelBesselLinearIndependence`, `BesselRatioIrrationalityExponent`, `BesselEFunAndCorollaries`, `BesselFunctionAlgIndep`, `SiegelKesselRationalParameter`, `KesselEFunAndOde`, `RiccatiInfinityTranscendence`, `ExpBesselTripleAlgIndep`, `IteratedExpIntegralAlgIndep`, `ExpEinSiCinAlgIndep`, `ShidlovskiiLemma`, `SiegelPadeForms`, `RowwiseLiouvilleAndExchange`, `DopHeightsAndTails`, `EFunAlgebra`, `MonomialSystemAndCount` | `first formalization` (partial prior for the method: `open-math-agents` Rivoal 2012 file, one system over $\mathbb{Q}$) | `Lean kernel`; novelty `LLM-audited (unrefereed)` | yes: outside reader for novelty | 2026-12-04 (section 2, Addenda 2, 3, 5, 6, 8) | `none` |
| R8.10a | Strike 4A, Ball–Rivoal: the dimension of the span of odd zeta values grows; Nesterenko's sandwich criterion | `BallRivoalKernelBounds`, `BallRivoalLagrangeBrick`, `BallRivoalLcmBddAndLagrangeCoeffs`, `BallRivoalLogRank`, `BallRivoalPartialFractionsAndSymmetry`, `BallRivoalSandwichAndWrappers`, `BallRivoalTsumPartialFractions`, `BallRivoalOddZeta` | `first formalization` | `Lean kernel`; novelty `LLM-audited (unrefereed)` | yes: outside reader for novelty | 2026-12-03 (Addenda 3, 4) | `none` |
| R8.10b | Ball–Rivoal: infinitely many odd zeta values are irrational (`infinite_irrational_at_odd`, `infinite_irrational_zeta_odd_real`; theorems of the R8.10a modules) | — | `re-formalization (claimed prior: CoolRmal/odd-zeta-irrationality, unreplayed)` | `Lean kernel` | no | 2026-12-03 (Addendum 4) | `none` |
| R8.11 | Strike 6, power-diagonal Mahler systems: algebraic independence of values, with the auxiliary function, orbit and Fredholm lemmas | `MahlerPowerDiagonalAlgIndep`, `MahlerAuxAndDeg`, `MahlerDiscEval`, `MahlerFredholm`, `MahlerGapSeriesNotRational`, `MahlerOrbitIdealAndBaseChange`, `MahlerOrbitLiouville`, `MahlerOrbitNonvanishing`, `MahlerSysAlgDep`, `MahlerUpperAndFamilies` | `first formalization` | `Lean kernel`; novelty `LLM-audited (unrefereed)` | yes: outside reader for novelty | 2026-12-03 (Addendum 7) | `none` |
| R8.12 | Strike 7, Siegel–Shidlovskii over a number field $K$; algebraic independence of $e^{\sqrt2}, e^{\sqrt3}, J_0(\sqrt5), J_1(\sqrt5)$ and mixed exp–Bessel families | `NfEFunAlgebra`, `NfDopHousesAndTails`, `NfSiegelAndPade`, `NfMonomialAndBaseChange`, `NfSiegelShidlovskiiRank`, `NfSiegelShidlovskiiAndMixed`, `MixedExpKesselFunAndO3`, `ExpKesselAlgIndepFun` | `first formalization` | `Lean kernel`; novelty `LLM-audited (unrefereed)` | yes: outside reader for novelty | 2026-12-04 (Addendum 8) | `none` |
| R8.13 | Strike 8, Shidlovskii 1959 for dependent families and Beukers 2006 lifting over $K$: equality of transcendence degrees, primality of the specialised relation ideal, linear independence of values over $K$ and $\overline{\mathbb{Q}}$ | `NfDependentRank`, `FinrankSpanMonomials`, `IndependentSubmonomials`, `NfDependentValues`, `HomogeneousMonomialSystem`, `NfEFunAnalyticBridges`, `IrreducibleAndTensorDomain`, `RegularExtensionTensor`, `FormalLinearSystems`, `GrowthTrick`, `NfShidlovskiiTrdegAndLifting`, `NfSpecRelPrime`, `NfLiftingK` | `first formalization` | `Lean kernel`; novelty `LLM-audited (unrefereed)` | yes: outside reader for novelty | 2026-12-04 (Addendum 8) | `none` |
| R8.14 | Scouting report: `lean-eval` ports (no-go), `formal-conjectures` triage, second-party check of the September 2026 $\mu(\pi) = 2$ preprint (`curriculum_memory/round8_swarm/track1c_2a_prior_art_report_2026-12-02.md`) | — | `routine` | `LLM-audited (unrefereed)` | no | 2026-12-02 | `none` |
| R8.15 | The target ${}^4\pi \notin \mathbb{Z}$ | — | none claimed | none | yes: any claim needs an outside reader and the owner | 2026-11-30 (Part I §8 sources of `purposes_round8.md`); no new search at closeout | open |

In summary:

- **`reduction`, zero distance (R8.1).** The weakening chain below Round 2, `restatement (conditional)`.
- **`barrier` (R8.2).** Lock 1 countermodels for each branch of `H_min` alone.
- **`tool` (R8.0).** Round tooling: cache, fast staging check, archive scorer, promotion audit.
- **`none` (R8.3 to R8.14, including the `a` and `b` rows).** Everything else: tower structure and transcendence-degree engines from Waves 1 to 12, effective measures, and the classical library of Waves 13 to 23 and Strikes 1 to 8.
- **The target (R8.15).** Open; nothing claimed.

Every `first formalization` row stays `LLM-audited (unrefereed)` for its novelty until an outside reader confirms it (`CLAUDE.md` §6.9).

## Ideas Tried

### Direct attacks, Waves 1 to 12 (Track A)

Each item names the wave that ran it; the outcome is as recorded in `INDEX.md` and the council memos.

- **Reformulations of the Round 2 reduction.** Subspace Schanuel at the tower tuple is equivalent to the Round 2 reduction (W1-A1) and to algebraic independence of five numbers (W2-A1); the factor $i\pi$ is necessary (W2-A1); strict weakenings through relative Schanuel and a pure step (W2-A1, W3-A1); the weakening diamond and its meet `H_min` (W4-A2). Outcome: row R8.1, no movement. Each branch of `H_min` alone holds in a Lock 1 model with ${}^4\pi_K \in \mathbb{Z}$ (row R8.2).
- **Lock 1 audits.** A unified classical barrier: Schanuel up to rank 4, strong four and six exponentials, algebraic independence of $e$ and $\pi$, defect 1, all hold in a Lock 1 model (W3-A1, W3-A3); minimality $n = h + 1$ of the Lock 1 dimension at every height (W7-A3); the missing-generator obstruction for Roy's strong six and five exponentials (W7, W8-A2).
- **Analytic structure of the tower.** Mellin scale-blindness (W1-A4, W2-A2); the values $f_k(i\pi) = -1$ and Borel–Laplace pinning (W2-A3, W3-A2); functional Ax–Schanuel for the tower functions (W5-A1); towers of height at least 2 are not holonomic (W5-A3, W6-A3, W7-A1); exact minimal algebraic ODE order $h$ (W8-A1, W9-A3). Outcome: true statements about functions; none separates $\pi$ from a super-root $t_N$.
- **Transcendence-degree engines.** Pure $\mathbb{G}_m$ and $\mathbb{G}_a \times \mathbb{G}_m^k$ engines giving transcendence degree at least 2 or 3 for exponential families that include the hypothesis ${}^4\pi = N$ (W4-A1, W5-A2, W6-A2, W7-A2, W9 to W12). Outcome: unconditional degree at least 3 for ten families (row R8.3). The barrier models satisfy these bounds, so they do not bear on the target.
- **Separators killed in writing.** Weighted bases, Buium $p$-derivations, Khovanskii Pfaffian bounds, Stirling–Binet, modular forms at $q = \pi^{-\pi}$ (W3-A5); Siegel $E$-functions, Lambert $W$, Waldschmidt measures, Kontsevich–Zagier periods, Lucas–Chebyshev Padé (W4); CM elliptic, Devaney, Pila–Wilkie, resurgence (W5-A4); LMN, Subspace and $S$-unit, type II Hermite–Padé (W6); hyper-order and Jensen separators, and a PSLQ search at 150 digits with no relation found (W7). These kills are `LLM-audited (unrefereed)`. They are recorded in `INDEX.md` and the wave staging files, not in `obstruction_log.jsonl`, which has no Round 8 entries.
- **Codimension count.** All four targets are overdetermined exponential varieties of dimension $n - 1$, against rotund decoys of dimension $n$ (W6-A1). A framing, not a mechanism.

### The crux after Wave 12

- In the Wave 12 council, Fable stated that it had looked for a mechanism on the crux and found none, and listed five dead attempts ([`round8_swarm/councils/wave12_r1_fable.md`](round8_swarm/councils/wave12_r1_fable.md) §2): six and five exponentials with the hypothesis fed back; Lang's method over $\overline{\mathbb{Q}}(\theta)$; a Nesterenko-type theorem for the tower ODE system; Baker bounds against algebraic approximants; point counting on $[1, 2]$.
- The Wave 13 council made a "crux block" conditional: three blind one-page cards, launched only if three lenses absent from Round 7's L1 to L12 and from the Wave 12 list could be named ([`round8_swarm/councils/wave13_r2_fable.md`](round8_swarm/councils/wave13_r2_fable.md)). It was never launched, and no such list of lenses was written. After Wave 12, no compute in this round went to the crux of the target.

### Strikes 1 to 8 (`Library`, `bearing: none`)

Chosen at the owner's reset of 2026-12-02 for classical theorems absent from Lean, not for bearing. Each strike opened with a Fable gate on its own mathematical crux.

- **Strike 1:** Thue–Mahler equation, unconditional.
- **Strike 2:** Chudnovsky 1976, $\pi$ with $\Gamma(1/4)$, $\Gamma(1/3)$, $\Gamma(1/6)$.
- **Strike 3:** Siegel–Shidlovskii over $\mathbb{Q}$ and Siegel 1929 for Bessel $J_0$, $J_1$.
- **Strike 4A:** Ball–Rivoal.
- **Strike 5:** Siegel 1929, rational-parameter Bessel $K_\lambda$.
- **Strike 6:** power-diagonal Mahler systems. The gate declined Nishioka's 1990 general matrix theorem as out of reach in 48 hours.
- **Strike 7:** Siegel–Shidlovskii over a number field. The gate declined Beukers' lifting theorem at that time.
- **Strike 8:** Shidlovskii for dependent families and Beukers' lifting over a number field. The crux was primality of the specialised relation ideal, proved by Fable with a tensor-domain argument. Closed on 2026-12-03, two days inside its kill gate.

None of these bears on the target. Each is a theorem about values of given $E$-functions or Mahler functions at algebraic points, or about approximation of algebraic numbers. No tower of $\pi$ of height 2 or more is known to be such a value, so none of these theorems applies to it.

## Three Ways We Fooled Ourselves

1. **Volume stood in for progress.** The wave log reports clean sweeps, theorem counts, "crown-jewel" modules and strike "landmarks". `CLAUDE.md` §6.4 and §6.10 forbid exactly this in headlines. The distance did not move once in the round, and from Wave 13 on almost all compute went to rows tagged `none`; the owner's written extension overrode the 10% cap of §6.5 for this. Lesson: the wave log should open each row with the distance, and say "unchanged" when it is.
2. **Local checks were reported as gates.** Waves reported "clean axioms" and zero forbidden tokens from the fast staging check, while CI's Gate 4 grep failed on forbidden words in comments in ten promoted modules. Fable found this at the Wave 12 council, and the fix landed at `f929b14`. Lesson: only a green CI run at the SHA counts as verified (`CLAUDE.md` §6.8). The promotion audit (`scripts/promo_audit.py`) now applies the Gate 4 pattern to the raw file, comments included.
3. **Novelty was claimed before it was searched.** Ridout, Thue–Mahler and Ball–Rivoal were first logged as first formalizations. Later searches found claimed priors (`rwst/Subspace-Theorems`, `CoolRmal/odd-zeta-irrationality`, neither replayed here), and the rows were relabelled `re-formalization` (prior-art report, Addenda 1 and 4). Strikes 7 and 8 had no search until this closeout (Addendum 8). Lesson: run the §6.9 search before the ledger row is written, not after.

## 24-Month Literature and Lean Prior-Art Sweep

- **Searches run.** The dated sweep of 2026-12-02 and its Addenda 1 to 8 ([`round8_swarm/track1c_2a_prior_art_report_2026-12-02.md`](round8_swarm/track1c_2a_prior_art_report_2026-12-02.md)). They cover Mathlib, TauCeti, `lean-pool`, `formal-conjectures`, `lean-eval`, Isabelle AFP, Coq/Rocq through web search, and arXiv. Each addendum lists what was and was not reached.
- **Priors found.**
  - TauCeti has Roth, Lindemann, Gel'fond–Schneider, and Weierstrass $\zeta$ and Legendre.
  - Mathlib master has Lindemann–Weierstrass (landed 2026-12-01).
  - Isabelle AFP has elliptic functions.
  - Claimed, unreplayed priors exist for Ridout, Thue–Mahler and the infinitude half of Ball–Rivoal.
- **No prior found** for the rows marked `first formalization` in the ledger, as of the dates recorded. These rows stay provisional (`CLAUDE.md` §6.9).
- **On the target.** No dated search for new results on the target ran in Round 8 beyond the check of the Part I sources on 2026-11-30 (`purposes_round8.md` §8). The scouting report of 2026-12-02 checked the September 2026 $\mu(\pi) = 2$ preprint, which concerns $\pi$ alone. This report does not claim that no result weakening the Round 2 reduction appeared in the period; it claims only that none is known to the round.
- **Not searched.** Lean Zulip full text and GitHub code search (authentication), as recorded in the report.

## Search-Space Pruning Summary

- **Closed for the target, in addition to Round 7's stop-list.**
  - Conditional weakenings of the Round 2 reduction: either branch of `H_min` alone fails in Lock 1 (R8.2).
  - Transcendence-degree engines over exponential families containing ${}^4\pi = N$: barrier models satisfy them.
  - Holonomic and algebraic-ODE structure of the tower functions.
  - The separators killed in writing in Waves 3 to 7.
  - The Wave 12 banned list: a new constant in an existing measure, mean-value wrappers, fewer exponentials in an engine, more digits in a Farey or degree floor, a parameter added to a promoted theorem.
- **Closed as library, no bearing.** $E$-function theory through Beukers' lifting over a number field; Mahler's method for power-diagonal systems; Thue, Roth, Ridout, Thue–Mahler; Schneider's elliptic theorems; Chudnovsky; Ball–Rivoal.
- **Open.** The crux itself: an argument valid in $\mathbb{C}$ that excludes ${}^3\pi \log\pi = \log N$ and fails in every barrier model and at every super-root $t_N$. No candidate mechanism was written in this round.
- **Telemetry.** Bucket counts per wave are in `INDEX.md`. No Bucket 2 entry was of kind (a) with distance movement, (b) a separating lemma at a named decoy, or (c) a settled target. Every promotion was a library pillar or the conditional chain of R8.1.

## Unresolved Dissent

- **On `H_min`.** The councils of Waves 13 and 14 tagged the weakening chain `reduction` and wrote that the §6.6 decision at round end turns on it. The owner ruled it no movement on 2026-12-02. The report follows the ruling. The disagreement was about whether the chain counted as progress; no one disputed the kernel-checked content.
- **On the crux block.** Fable's Wave 13 proposal asked that, if the block was not launched, the report say so under Ideas Tried. It does. No one argued for launching it.
- **No stop/go review after the Wave 4 barrier.** Raised by the Opus case for stopping; see the assembler's notes.
- **On spending Carbon.** `ADMISSION.md` reserved Carbon's remaining quota for this round's case for stopping. The coordinator used Carbon for five cross-family statement audits on 2026-12-03 (Promos 32 to 36) before asking it for the case. The case was still obtained (below); the provider ended that run with a quota error after the file was written.
- **Between the two cases for stopping.** See the assembler's notes under Case for Stopping.

## Case for Stopping

Under `CLAUDE.md` §6.7, one fresh-context model per available family, neither the coordinator nor a model that owned the crux, wrote the case for `PARK` from the ledger alone. Both texts follow unedited. Each line is prefixed with `> ` and each empty line with `>`, so that the headings of the two memos do not merge with the headings of this report.

### Claude family: Claude Opus 5.5

Source: [`round8_swarm/stopping/case_claude.md`](round8_swarm/stopping/case_claude.md). Fresh-context Claude Opus 5.5 subagent, 2026-12-04 UTC.

> #### Claude Opus 5.5: case for stopping, Round 8 (written from the ledger, 2026-12-03)
>
> Sources read: the Round 8 ledger in `pitower/README.md`, `round8_swarm/INDEX.md`, `ADMISSION.md`, `purposes_round8.md` sections 2 and 3, `CLAUDE.md` §6, and `Verified/Round8Tet4WeakeningChain.lean` (to check R8.1 and R8.2). Recommended outcome: `PARK`.
>
> **1. The distance did not move.**
> - Before and after the round it is the Round 2 reduction: Schanuel at $(i\pi, \log\pi, \pi\log\pi, \pi^\pi\log\pi, {}^3\pi\log\pi)$ plus $\mathbb{Q}$-linear independence of $1, \pi, {}^2\pi, {}^3\pi$. It has not moved since Round 2 (admission question 3).
> - The one candidate is R8.1: `H_min` = `PureRelativePredimStep4` ∧ (${}^3\pi$ irrational → trdeg$_\mathbb{Q}\,\mathbb{Q}(\pi, {}^2\pi, {}^3\pi, {}^4\pi) \ge 2$). The owner ruled it no movement (2026-12-02T18:14Z).
> - The Lean file explains why the ruling is right on substance. In `conditionalTowerTrdeg2_implies_not_int_tet4`, the main case (${}^3\pi \notin \mathrm{span}_\mathbb{Q}(1, \pi, {}^2\pi)$) uses only the first conjunct, $\delta(V_4/V_3) \ge 0$. R8.2 (`lock1_t42_kills_lattice_without_pureRelativeStep`) then exhibits, for every $N \ge 2$, a Lock-1 model with ${}^4\pi_K = N$ in which every second-conjunct condition holds and only that step fails.
> - So the whole Lock-1 separation sits in one Schanuel-type inequality at the exact tuple. That inequality is the crux of §3 (excluding ${}^3\pi \log\pi = \log N$) in predimension form. The owner's ruling in `ADMISSION.md` records `H_min` "as the exact wording of the crux". It states the crux more sharply; it does not bring it closer.
> - Weak point, stated plainly: under the letter of the §6 definition, a kernel-checked $R \to R'$ with $R'$ not known to imply $R$ is movement. `round2_hypotheses_imply_conditionalTowerTrdeg2` is kernel-checked, and the ledger records no proof of the converse. The zero-movement verdict therefore rests on the owner's ruling, not on the rule text. If the owner reversed that ruling, `ADVANCE` would be formally open. I argue it should not be, for the reason above.
>
> **2. Almost none of the round bears on the target, by the ledger's own tags.**
> - Of the rows R8.0 to R8.14, only three carry a bearing other than `none`: R8.0 (`tool`, consumer R8.1), R8.1 (`reduction`, zero movement) and R8.2 (`barrier`). R8.3 to R8.14 are `none`; R8.15 (the target) is open.
> - No row is tagged `crux` or `step`. The wave log does record direct attempts that died (for example `W3-A5`/`W3-B5` and `W4-A4`/`W4-A5`/`W4-B5`), but none reached the ledger as a `crux` row, so §6.2 (crux first) leaves no trace in the ledger.
> - Timing: the content of R8.1 and R8.2 was in place by Wave 4 (2026-11-30T20:43Z; Waves 1 and 3 contributed), about six hours into a round of about 70 hours. Wave 14 only extracted it verbatim; R8.0 tooling such as `promo_audit.py` came later. Waves 5 to 8 also produced barrier-type results (general-height Lock-1 minimality, Lock-3 non-transfer, the missing-generator obstruction), but the ledger tags them `none` under R8.3. By the ledger's tags, no output after Wave 4 bears on the target.
> - The ledger gives rows and timestamps, not compute, so I give no percentage. The §6.5 cap of 10% for `none` work was overridden in writing by the owner; this is a fact of the round, not a violation. The round also ran as a `Discovery` + `Library` hybrid, although §6 asks each round to declare exactly one mode.
> - The 50% Track B share (the cousins $t_2 \notin \mathbb{Q}$, $\pi^\pi \notin \mathbb{Q}$, $2^{2^{\sqrt2}} \notin \mathbb{Q}$) produced no ledger row that settles any cousin.
>
> **3. No open route is recorded outside the proved barriers.**
> - R8.2 and the degenerate model (`lock1_degenerate_kills_pureRelativeStep_alone`) show that no node of the Round 8 weakening lattice crosses Lock 1 without the relative-predimension step. Any route through that lattice must therefore prove a transcendence statement about the π tower itself, at the exact tuple.
> - Admission question 2 still fails: no mechanism is known, and nothing digit-free is known about any single tower of π of height 2 or more. Questions 1 and 5 also still fail: the only known certificate is a computation of about $2.2 \times 10^{18}$ bits, and no search space of certificates exists.
> - The Library strikes (R8.6 to R8.13) formalize Siegel–Shidlovskii, Mahler's method, Chudnovsky, Baker, Gel'fond and Schneider–Lang. None has a named consumer on the target. The wave log records that `W4-A4`/`W4-A5`/`W4-B5` had already eliminated Siegel $E$-functions (with Lambert $W$, Waldschmidt measures and Kontsevich–Zagier periods), before Strikes 3, 5, 7 and 8 formalized Siegel–Shidlovskii theory.
> - Limit of this point: Lock 1 rules out pure exponential-field algebra only. I have not read the content of Locks 2 to 4, so I do not characterize them. Analytic routes are not barred by a theorem in the ledger. The claim is only that the ledger records no route that escapes the barriers, not that none exists.
>
> **4. Procedure.** R8.2 is a new `barrier` row; §6.6 requires a stop/go review before further compute. I found no entry for such a review in the wave log; Wave 5 began 47 minutes after Wave 4. The governance reset of 2026-12-02 was named "plateau-breaking", a name that concedes the target line had stalled.
>
> **5. What is weak in this case.**
> - The R8.1 point above: the formal rule text, unlike the owner's ruling, could be read as movement.
> - The round closed five days before its cap by owner decision. Unused time is not proof that the levers are exhausted. But everything produced after Wave 4, roughly nine-tenths of the round's wall-clock time, is tagged `none`, so more time on the same plan would most likely produce more of the same.
> - The Library rows are kernel-checked and may have value of their own once an outside reader confirms novelty (§6.9). That argues for a separate `Library` project with its own admission, not for another PiTower `Discovery` round.
>
> **6. Re-entry triggers (any one, each checkable).**
> - A kernel-checked $R'$ implied by the Round 2 reduction that drops or strictly weakens `PureRelativePredimStep4`, and that is false in the Lock-1 models of R8.2. That is, the separation is carried by something other than the crux itself.
> - A one-page mechanism that excludes one of the four relations in spec §3, fails in Locks 1 to 4, at every super-root $t_N$ and under $E_{(\alpha)}$ at $\alpha = \pi/t_N$, has a first lemma kernel-checked, and has been seen by an outside reader the owner names.
> - A published unconditional, digit-free result on any tower of π of height 2 or more (for example $\pi^\pi \notin \mathbb{Q}$, or algebraic independence of $\pi$ and $\pi^\pi$), or a proof of Schanuel's conjecture for a family that contains the Round 2 tuple.
> - A certified computation of ${}^4\pi$ to enough precision becomes feasible (admission question 1).
>
> Without one of these, I recommend `PARK`, with the Library output handled, if at all, as a separate project.

### Gemini family: Gemini 4 Carbon

Source: [`round8_swarm/stopping/case_gemini.md`](round8_swarm/stopping/case_gemini.md). Fresh-context Gemini 4 Carbon (`high`), 2026-12-04 UTC. The provider ended the run with a quota error (individual quota reached, reset in about 99 hours) after the file was written; the file has all five sections the brief asked for and is reproduced as written.

> #### Gemini 4 Carbon
>
> **Recommendation: `PARK`.** Round 8 ran under a written owner override after Rounds 6 and 7 both ended in `PARK` recommendations (`ADMISSION.md`), and closed five days before its 7-day cap with ${}^4\pi \notin \mathbb{Z}$ (`R8.15`) and its three cousins ($t_2 \notin \mathbb{Q}$, $\pi^\pi \notin \mathbb{Q}$, $2^{2^{\sqrt{2}}} \notin \mathbb{Q}$) still open. Under `CLAUDE.md` §6.6, `PARK` is the default outcome whenever distance does not move.
>
> **1. Distance did not move.**
> Before Round 8, the sufficient named open statement with a kernel-checked implication to ${}^4\pi \notin \mathbb{Z}$ was the Round 2 reduction: Schanuel's conjecture at $(i\pi, \log\pi, \pi\log\pi, \pi^\pi\log\pi, {}^3\pi\log\pi)$ together with $\mathbb{Q}$-linear independence of $1, \pi, {}^2\pi, {}^3\pi$. Distance after Round 8 is unchanged:
> - `PiTowerSubspaceSchanuel4` ($\delta(V_4) \ge 0$, `R8.1`) drops the linear-independence premise syntactically, but `Round8Tet4WeakeningChain` proves that on $(\mathbb{C}, \exp)$ it implies $\mathbb{Q}$-linear independence of $1, \pi, {}^2\pi, {}^3\pi$ and hence implies the Round 2 hypothesis. Because each implies the other, it does not move distance (`CLAUDE.md` §6).
> - Below `PiTowerSubspaceSchanuel4`, the conditional diamond (`R8.1`) meets at `H_min` (`PiTowerPureStepAndConditionalTowerTrdeg2`): $\delta(V_4/V_3) \ge 0$ together with ${}^3\pi \notin \mathbb{Q} \to \mathrm{trdeg}_{\mathbb{Q}}\,\mathbb{Q}(\pi, {}^2\pi, {}^3\pi, {}^4\pi) \ge 2$. Under `CLAUDE.md` §1.4 and §6, distance requires a named open statement rather than a bespoke conditional slice tailored to the conclusion; per the owner's 2026-12-02T18:14Z ruling (`ADMISSION.md`), `H_min` records the wording of the crux and counts as zero movement.
>
> **2. Share of work bearing on the target.**
> Across the 15 completed rows of the Round 8 ledger (`R8.0`–`R8.14`, with `R8.15` open and unclaimed):
> - **12 of 15 rows (80%, `R8.3`–`R8.14`) carry `bearing: none`:** unconditional tower differential-algebraic and approximation results from Waves 1–12 (`R8.3`–`R8.4`), classical Diophantine and transcendence formalizations (`R8.5`–`R8.13`), and scouting (`R8.14`).
> - **0 of 15 rows carry `bearing: step` or `bearing: crux`:** no decoy-breaking lemma survived Waves 1–12 or the Wave 13 Five Exponentials probe (`W13-A1`, held unpromoted at `hirr`).
> - **3 of 15 rows (20%) carry non-`none` tags:** `R8.0` (`tool` for `R8.1`), `R8.1` (`reduction`, zero movement), and `R8.2` (`barrier`).
> Apart from extracting `R8.1`–`R8.2` in Wave 14, Waves 13–23 (under the 2026-12-01 hybrid waiver of the 10% `CLAUDE.md` §6.5 cap) and Strike Waves 24–40 (after the 2026-12-02 reset) produced `Library` formalization with `bearing: none`. By `CLAUDE.md` §1.4, verified `bearing: none` work is not progress toward ${}^4\pi \notin \mathbb{Z}$.
>
> **3. Open routes versus proved barriers (Locks 1–4 and `R8.2`).**
> Locks 1–4 rule out unordered defect-1 exponential-field algebra including Strong Four/Five/Six Exponentials and Diaz–Roy Structural Rank (Lock 1/1B/1C), ordered exponential fields without analytic trigonometric pinning (Lock 2), $p$-adic transfer (Lock 3), and commutative algebraic-group / Laurent / Kronecker methods with algebraic tangent data (Lock 4A/4B/4C). In Round 8, `R8.3` closed $D$-finite / $E$-function routes for towers of height 2 or more via all-order non-holonomicity, Diaz's $1/4$ isolation ceiling, and Roy's missing-generator obstruction, while `R8.2` closed splitting `H_min` into either conjunct alone:
> - `lock1_t42_kills_lattice_without_pureRelativeStep`: in `T4.2`, ${}^4\pi_K = N$ holds alongside algebraic independence of $(\pi_K, w_2)$ and $(\pi_K, w_3)$, $\mathrm{trdeg} \ge 2$, and zero-defect Schanuel up to tuple size 4; only $\delta(V_4/V_3) \ge 0$ fails. Even proving $\pi$ and $\pi^\pi$ algebraically independent cannot settle ${}^4\pi \notin \mathbb{Z}$ without the rank-5 relative predimension step.
> - `lock1_degenerate_kills_pureRelativeStep_alone`: $\delta(V_4/V_3) \ge 0$ holds trivially ($V_4 = V_3$) in a degenerate exponential field where $w_3 = \pi_K + w_2 \notin \mathbb{Q}$ and ${}^4\pi_K = N$, because $\mathrm{trdeg}_{\mathbb{Q}}\,\mathbb{Q}(\pi_K, w_2, w_3, N) = 1$.
> No live structural mechanism outside these barriers exists in the record, and `ADMISSION.md` questions 1, 2, and 5 (certificate shape, mechanism, search fit) still fail.
>
> **4. Honest limits of the case for `PARK`.**
> Two points prevent `PARK` from being a mathematical impossibility claim. First, over abstract exponential fields `H_min` is strictly weaker than full rank-5 Schanuel at $V_4$ (permitting $\delta(V_4) = -1$ when $\delta(V_4/V_3) \ge 0$ and omitting $\log\pi$ from the second conjunct), so `R8.1`–`R8.2` sharpened the conditional boundary even without moving `CLAUDE.md` §6 distance. Second, Locks 1–4 and `R8.2` bind algebraic, ordered, local, and group-tangent theories rather than full complex analysis: global analytic constructions pinned by $\exp'(0) = 1$ and $e^{i\pi} = -1$ (probed via Mellin and Borel–Laplace identities in Waves 1–3) are not proved impossible in $(\mathbb{C}, \exp)$, and the round stopped five days before its cap. Even so, twelve blind lenses in Round 7 and twelve evolutionary waves in Round 8 produced zero candidates surviving infinite-order growth (`A3`) and super-root / rescaling decoys (`A5`), and the project itself pivoted to `Library` strikes after Wave 13 once active `Discovery` ideas ran dry.
>
> **5. Concrete re-entry triggers.**
> Do not reopen `Discovery` on `PiTower` unless one of the following is in hand beforehand:
> 1. **External zero-defect theorem:** A refereed or independently verified result proves a zero-defect Schanuel or non-algebraic-tangent multiplicity theorem implying $\delta(V_4/V_3) \ge 0$ at $\pi$ (with pairwise tower algebraic independence) or rank-3 zero-defect Schanuel for $t_2$, $\pi^\pi$, or $2^{2^{\sqrt{2}}}$.
> 2. **Checked decoy-breaking lemma:** An externally reviewed analytic construction arrives with a verified separating lemma holding at $\pi$ (or a cousin base), failing in both `R8.2` Lock-1 models, at fourth super-roots $t_N$, and under $E_{(\alpha)}(z) = e^{\alpha z}$, and respecting infinite growth order (`A3`).
> 3. **Sub-exabit algorithm:** A sub-linear bit-extraction method lowers fractional-part certification of ${}^4\pi$ well below the $2.2 \times 10^{18}$-bit direct computation barrier.
> 4. **Separate `Library` project:** Classical transcendence formalization (`R8.5`–`R8.13`) should continue, if desired, only under a separate `Library`-mode admission (`CLAUDE.md` §6.1), leaving `PiTower` parked.

### Assembler's notes on the two cases

These notes sit outside the two memos and change nothing in them.

- **Both cases recommend `PARK`.** They agree that the distance did not move, that only R8.0 to R8.2 carry a bearing other than `none`, and that no recorded route escapes the barriers.
- **They differ on the letter of §6 for R8.1.** The Opus case says that under the rule text a kernel-checked $R \to R'$ with $R'$ not known to imply $R$ is movement, so the zero-movement verdict rests on the owner's ruling. The Carbon case says the definition needs a named open statement, and `H_min` is a conditional slice. This report follows the owner's ruling of 2026-12-02. Whether the rule text should be amended to match the ruling is for the owner.
- **The Opus case's procedural point is correct as far as the record shows.** The Lock 1 countermodels of R8.2 were proved in Wave 4. `INDEX.md` records no stop/go review before Wave 5, which `CLAUDE.md` §6.6 requires after a new barrier. This report records it under Unresolved Dissent.
- **Some named triggers are decoys for the target.** The Opus case's third trigger (for example $\pi$ and $\pi^\pi$ algebraically independent) and the rank-3 part of the Carbon case's first trigger hold in the `T4.2` Lock 1 model, where ${}^4\pi_K = N$. The Carbon case's own section 3 says so. Under `CLAUDE.md` §6.3, such a result opens only a `Scouting` check of its method, as in the Round 7 park memo.
- **Read "zero candidates surviving A3 and A5" in the Carbon case as "no candidate recorded".** Round 8 did not run the tests A1 to A6 on idea cards.
- **Both cases put further library work outside PiTower,** under its own admission. The park memo records this as their view; it is the owner's decision.

### Decision recommended

**`PARK`**, pending the owner's confirmation (`CLAUDE.md` §4.1 item 3, §4.2 item 5 and §6.6).

- The distance did not move.
- The one conditional weakening is ruled no movement by the owner.
- After Wave 12 no compute went to the crux.

The re-entry triggers are in [`ROUND8_PARK_MEMO.md`](ROUND8_PARK_MEMO.md).

**Decision (owner, 2026-12-04, 11:09Z):** `PARK` declined. Work on the same target continues in Round 9 ([`../purposes_round9.md`](../purposes_round9.md)), under a written extension recorded in [`../ADMISSION.md`](../ADMISSION.md). The two cases above are kept unedited.

## Owner Brief

- **Distance before:** Schanuel at the tower tuple plus linear independence of $1, \pi, {}^2\pi, {}^3\pi$ (Round 2). **After:** unchanged.
- **Direct attacks (Waves 1 to 12):** reformulations of the reduction, Lock 1 audits, tower structure, transcendence-degree engines; none separates $\pi$ from a super-root.
- **Conditional chain below Round 2 (`H_min`):** kernel-checked; your ruling counts it as no movement; each branch alone fails in Lock 1.
- **Crux after Wave 12:** Fable found no mechanism; the conditional crux block never ran.
- **Library (Strikes 1 to 8):** classical transcendence theory through Beukers' lifting; `bearing: none`.
- **Novelty:** provisional; Strikes 7 and 8 searched at closeout (Addendum 8).
- **Fooled ourselves:** volume as progress; local checks as gates; novelty before search.
- **Case for stopping:** Opus and Carbon, in fresh contexts, both recommend `PARK`; Opus notes that the rule text alone could count `H_min` as movement, so that verdict rests on your ruling.
- **Recommended outcome:** `PARK`, pending your confirmation; re-entry triggers in `ROUND8_PARK_MEMO.md`. Declined by the owner on 2026-12-04; Round 9 follows.
- **Verification:** local Gates 1 to 6 and CI on the audited commit; the green CI URL is in the sign-off manifest.

## Verification Note

- **What was done.** Claude Opus 5.5 assembled this report on 2026-12-04 (UTC) from the files listed under Round Record.
  - Read in full: `ADMISSION.md`, both cases for stopping, the Round 7 park memo.
  - Read in part: `INDEX.md` (each row cut at 400 characters, plus a scan of the Track A results of Waves 1 to 10 and of every mention of the crux); the Round 7 report (headings and five sections); the council memos of Waves 12 and 13 (the passages on the crux); the prior-art report (section 2 and the addenda); `purposes_round8.md` (headings and the round-end lines of Part II); the titles of the Round 8 modules.
  - The ledger's module assignment was generated by a script that checks each `Round8*` module appears in exactly one row.
  - Numbers are quoted from those files; none was recomputed.
- **What the two stoppers were given.** The same brief: the README ledger section, `INDEX.md`, `ADMISSION.md`, `purposes_round8.md` §2 and §3, `CLAUDE.md` §6, and leave to open Lean files to check a row. The README section they read carried the assembler's status line "Recommended outcome: `PARK`, pending owner confirmation", so they were not blind to the assembler's recommendation. They read the ledger before rows R8.5, R8.6 and R8.10 were split.
- **What was not run during assembly.** No Lean build, pytest suite, gate or CI job ran while authoring these prose files. No commit is called verified in this prose (`CLAUDE.md` §6.8).
- **Text checks run on this file.**
  - No exclamation mark.
  - The Owner Brief is at most 15 lines.
  - After removal of the quote prefix, each case for stopping matches its source file byte for byte.
- **Before sign-off.**
  1. Gates 1 to 5 and Gate 6 in `--mode draft` locally.
  2. A green CI run at the audited commit.
  3. The sign-off manifest, carrying the green CI URL.
  4. Gate 6 in `--mode final` (`CLAUDE.md` §4.2).
