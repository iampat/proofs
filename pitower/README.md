# PiTower: Formal Transcendence, Irrationality & Barrier Discovery for ${}^4\pi = \pi^{\pi^{\pi^\pi}}$

## Round 4 Verified O5 Claims Ledger (Cumulative Rounds 1–4)

Per [`../CLAUDE.md`](../CLAUDE.md), `PiTower` leads with a machine-audited **O5 Claims Ledger** rather than raw line or theorem counts. Zero `new mathematics` or `Breakthrough` claims are asserted; every `Lean kernel` claim across **38 strictly `sorry`/`axiom`/`native_decide`-free `PiTower/Verified/*.lean` modules** is replayed from scratch through Lean 4's C++ kernel (`scripts/audit_axioms.lean` via `Lean.Kernel.Environment.replay`) and verified by `lake comparator` against immutable `O1`-frozen target statements (`FrozenRound3.lean` & `FrozenRound4.lean`).

**Round 4 Tier Attainment:** **Bronze + Silver + Gold** (`5 / 5` Frozen Round 4 Lean Targets `R4.1a–c`, `R4.3a–b` + `3 / 3` O3 Witnesses + `10` Gold+ Bonus Modules = **15 New Round 4 Modules, 213+ Proved Theorems**; primary Breakthrough target `T2.3d` / `R4.4d` `${}^4\pi \notin \mathbb{Z}$` remains **open**).

### Round 4 Targets & Bonus Formalizations (`freeze/pitower-round-4`)

| ID / Module | Deliverable Summary | Tier | Status | Evidence Class | O5 Novelty Tag | Human Gate | Dated Check |
|---|---|---|---|---|---|---|---|
| **R4.1a** | `(AIL) ⇒ (Baker) ∧ (4E) ∧ (6E)` over char-0 alg-closed exp fields (`AbstractExpImplications.lean`) | Bronze | `proved` | `Lean kernel` | `first formalization` | `no` | 2026-11-28 |
| **R4.1b** | Theorem 6 ($K_r$ rational-base non-integer tower barrier for all $r \in \mathbb{Q}_{>1}\setminus\mathbb{Z}$, `RationalTowerBarrier.lean`) | Silver | `proved` | `Lean kernel` | `first formalization` | `no` | 2026-11-28 |
| **R4.1c** | Shepherdson integer-part discreteness, `Archimedean R ↔ Z = ℤ`, and ordered tower separation (`OrderedExpBarrier.lean`) | **Gold** | `proved` | `Lean kernel` | `first formalization` | `no` | 2026-11-28 |
| **R4.3a** | Unique Ramanujan derivation $D$ on $\mathbb{Q}[P,Q,R]$ & $D(Q^3-R^2) = P(Q^3-R^2)$ (`RamanujanDifferentialRing.lean`) | Silver | `proved` | `Lean kernel` | `first formalization` | `no` | 2026-11-28 |
| **R4.3b** | Explicit Borel–Dwork overconvergent cutoff & holonomy subspace `finrank ≤ B` (`HolonomyDimensionBound.lean`) | **Gold** | `proved` | `Lean kernel` | `first formalization` | `no` | 2026-11-28 |
| **Holonomy Suite** | `BorelDworkRationality.lean` (`102` decls), `CalegariDimitrovTangPi.lean` (`161` decls, CDT §3.3 pullbacks & $\tau_k = H_k - \frac{k}{2(k+1)}$; general-map `S4` open), `ArcsinDenominatorAndS6.lean` (`93` decls, sharp `S6` denominator type) | Gold+ (bonus) | `proved` | `Lean kernel` | `first formalization` | `no` | 2026-11-28 |
| **Ordered / CR Suite** | `RealSuperRootBarrier.lean` (`98` decls), `OrderedTrigCollapse.lean` (`100` decls, $T_{\text{trig}}$ standard-part collapse), `CauchyRiemannAndDim3.lean` (unconditional $\dim_{\mathbb{Q}}\operatorname{span}\{1,t,t^t,t^{t^t}\}\ge 3$ & anisotropic CR barrier) | Gold+ (bonus) | `proved` | `Lean kernel` | `first formalization` | `no` | 2026-11-28 |
| **Eisenstein / CMF / Gap** | `EisensteinQSeries.lean` (prime $D$-invariant $\Delta$ ideal & `∃!` formal Ramanujan solution), `IrrationalityMeasureCertificate.lean` ($2\times 2$ Wronskian $\mu \le 1+\sigma/\tau$ bridge), `RationalTowerDiophantineGap.lean` | Bonus | `proved` | `Lean kernel` | `routine` | `no` | 2026-11-28 |
| **R4.2a / R4.2b** | `9,758`-ray CMF sweep, 5D PRM beam, `1,342`-ray `RV01` odd-zeta (`5.51389`), 2-adic/3-adic reciprocity barrier on $L(2,\chi_{-3})$, Wachs Table 1 + positive residual proof on $G$ | Gold (search) | `explored` | `certified computation` | `numerical` | `no` | 2026-11-28 |
| **R4.4a–d** (`T2.3d`) | Unconditional transcendence of $\pi^\pi$ & non-integrality of ${}^4(22/7)$, ${}^4\pi$ | Breakthrough | `open` | `Lean kernel` | `new mathematics` *(unclaimed)* | `yes` | 2026-11-28 |

### Round 3 Baseline Ledger (`freeze/pitower-round-3`)

| ID | Deliverable Summary | Tier | Status | Evidence Class | O5 Novelty Tag | Human Gate |
|---|---|---|---|---|---|---|
| **T1.1a–c** | Rational tower irrationality/transcendence & uniform $h \in \{1,2,3\}$ non-integrality | Bronze | `proved` | `Lean kernel` | `routine` | `no` |
| **T1.2–T1.3** | Conditional $\pi^{a\pi}$ & unconditional $e^{a\pi}$ transcendence | Bronze | `proved` | `Lean kernel` | `routine` | `no` |
| **T1.4a–b** | Clean-room Six Exponentials & $\pi^{a\pi^k}$ ($1\le k\le 4$) transcendence disjunction | Silver | `proved` | `Lean kernel` | `re-formalization` / `routine` | `no` |
| **T2.1a–T2.2** | Unconditional $\mathbb{Q}$-linear independence of $(\ln r, r^r\ln r, \ln N)$, Roy (2001) audit & Schanuel reference | Bronze / Ref | `proved` | `Lean kernel` / `LLM-audited` | `routine` / `restatement` | `no` |
| **T3.1–T3.2b** | Hata, Salikhov, Zeilberger–Zudilin, Bai ($\mu(\pi)\le 7.1018628\dots$, 2,784 intervals) & Giraudin ($Q=3714$) | Bronze / Silver | `proved` | `certified computation` | `numerical` / `routine` | `no` |
| **T4.1–T4.2** | Countable unordered ELA-field barrier (`ExponentialFieldBarrier.lean`, 24 O3 witnesses) | **Gold** | `proved` | `Lean kernel` | `first formalization` | `no` |
| **T5.1** | Brute-force cost model ($2.213\times 10^{18}$ bits) & 4-rung calibration ladder up to ${}^4(14/5)$ ($43.6\text{M}$ digits) | Bronze | `proved` | `certified computation` | `numerical` | `no` |

---

## Executive Summary (Rounds 1–4)

**Question:** Is ${}^4\pi = \pi^{\pi^{\pi^\pi}}$ (evaluated top-down, **666,262,452,970,848,504 decimal digits**) an integer?

- **Status:** **Open** unconditionally.
- **What Rounds 3–4 Proved:**
  1. **The Complete Ordered / Cauchy–Riemann Dichotomy (`ExponentialFieldBarrier.lean`, `RationalTowerBarrier.lean`, `OrderedExpBarrier.lean`, `OrderedTrigCollapse.lean`, `CauchyRiemannAndDim3.lean`, `ORDERED_EXP_BARRIER_STUDY.md`):**
     - *Without* the derivative-scale axiom $T_{\text{trig}}: |E(ix)-1-ix| \le x^2$, even a **real closed field $R$** (`F = R(i)` ELA-field) with Shepherdson integer part $Z_R$, strict real Taylor inequality $E(x) > 1+x$, $E(\bar{z}) = \overline{E(z)}$, $3 < \pi_R < 4$, AND `LW + Baker + AIL + 4E + 6E + SC_≤4` admits an **unconditional** model where ${}^4\pi_R = N \in \mathbb{Z} \subseteq Z_R$ (powered by our unconditional Lean 4 proof that $\dim_{\mathbb{Q}}\operatorname{span}\{1, t, t^t, t^{t^t}\} \ge 3$ for all non-integer $t > 1$).
     - *With* $T_{\text{trig}}$, `OrderedTrigCollapse.lean` proves $\operatorname{st}(\pi_R) = \pi_{\mathbb{R}}$ is forced and every ordered barrier model collapses directly to ${}^4\pi \in \mathbb{Z}$ in standard $\mathbb{R}$.
  2. **Complete Pruning of Standard Shortcuts (`TOWER_DIOPHANTINE_FRONTIER_FABLE.md`, `HOLONOMY_TRANSCENDENCE_BLUEPRINT.md`, `DOUBLE_LOCK_COUPLING_FRONTIER.md`):** `abc`, explicit `abc`, Baker/LMN/Matveev (`20,002` CF quotients of ${}^3(22/7)$ certified at `74,270` bits), Yu $p$-adic logarithms, Mahler equations, arithmetic holonomy, and single-point Pila–Wilkie are all proved mathematically blocked on ${}^4(22/7)$ and ${}^4\pi$.
  3. **Arithmetic Holonomy, Modular ODEs & CMF Bridge (`BorelDworkRationality.lean`, `CalegariDimitrovTangPi.lean`, `ArcsinDenominatorAndS6.lean`, `EisensteinQSeries.lean`, `IrrationalityMeasureCertificate.lean`):** Machine-checked 4 of the 6 core subgoals of Calegari–Dimitrov–Tang (`arXiv:2510.04156` §3.3), Nesterenko's prime $D$-invariant $\Delta = Q^3 - R^2$ ideal and unique formal Ramanujan solution, and the $2\times 2$ CMF Wronskian $\mu(\theta) \le 1 + \sigma/\tau$ bridge.

See [curriculum_memory/ROUND4_DISCOVERY_REPORT.md](curriculum_memory/ROUND4_DISCOVERY_REPORT.md), [prm_search/LIVE_TRAJECTORY.md](prm_search/LIVE_TRAJECTORY.md), [curriculum_memory/ROUND3_DISCOVERY_REPORT.md](curriculum_memory/ROUND3_DISCOVERY_REPORT.md), [`../CLAUDE.md`](../CLAUDE.md), and [purposes_round4.md](purposes_round4.md).

---

## Automated Verification Suite (All 6 Gates)

```bash
make verify          # Draft mode (Gates 1-5 + Gate 6 --mode draft)
```

1. `.venv/bin/pytest witness_search/ redteam_filter/ curriculum_memory/ contracts/ diophantine_lab/ irrationality_lab/ compute_frontier/ prm_search/ -v`
2. `.venv/bin/python -m redteam_filter.self_test`
3. `(cd formal_lean && lake build)` *(38 `PiTower/Verified/*.lean` modules)*
4. Hardened forbidden-token grep across `formal_lean/PiTower/Verified/` (`test "$rc" -eq 1`)
5. `(cd formal_lean && lake env lean ../scripts/audit_axioms.lean)` *(C++ kernel replay + `lake comparator`)*
6. `.venv/bin/python scripts/verify_round_integrity.py --mode draft` *(Round 3 & Round 4 freeze-tag chains, SHA-256 pinning, manifest/O3 witness alignment, and comparator check)*
